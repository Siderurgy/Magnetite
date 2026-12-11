import Magnetite.Rv32i.Encode

/-!
# RV32I Operational Semantics

Models an RV32I architectural machine state (`x0..x31` with `x0` hardwired to `0`,
32-bit `pc`, byte-addressed 32-bit memory `UInt32 → UInt8`, executed instruction counter)
and fetch-decode-execute semantics directly on raw `.text` machine-code bytes.
Explicitly traps on unaligned loads/stores, unaligned instruction fetches/targets,
out-of-bounds code fetches, and illegal instruction encodings.
-/

namespace Magnetite.Rv32i.Semantics

open Magnetite.Rv32i
open Magnetite.Rv32i.Encode

abbrev Memory := UInt32 → UInt8

/-- Sign-extend an 8-bit byte to 32 bits. -/
def sext8 (b : UInt8) : UInt32 :=
  let v := b.toUInt32
  if (v &&& 0x80) != 0 then v ||| 0xFFFFFF00 else v

/-- Sign-extend a 16-bit halfword to 32 bits. -/
def sext16 (h : UInt32) : UInt32 :=
  let v := h &&& 0xFFFF
  if (v &&& 0x8000) != 0 then v ||| 0xFFFF0000 else v

/-- Read a 2-byte little-endian halfword; returns `none` if unaligned. -/
def readHalfLE (mem : Memory) (addr : UInt32) : Option UInt32 :=
  if addr.toNat % 2 == 0 then
    some ((mem addr).toUInt32 ||| ((mem (addr + 1)).toUInt32 <<< 8))
  else
    none

/-- Write a single byte to byte-addressed memory. -/
def writeByte (mem : Memory) (addr : UInt32) (val : UInt32) : Memory :=
  fun a => if a == addr then (val &&& 0xFF).toUInt8 else mem a

/-- Write a 2-byte little-endian halfword; returns `none` if unaligned. -/
def writeHalfLE (mem : Memory) (addr : UInt32) (val : UInt32) : Option Memory :=
  if addr.toNat % 2 == 0 then
    some (fun a =>
      if a == addr then (val &&& 0xFF).toUInt8
      else if a == addr + 1 then ((val >>> 8) &&& 0xFF).toUInt8
      else mem a)
  else
    none

/-- Read a 4-byte little-endian word from byte-addressed memory; returns `none` if unaligned. -/
def readWordLE (mem : Memory) (addr : UInt32) : Option UInt32 :=
  if addr.toNat % 4 == 0 then
    some (bytes4ToWordLE (mem addr) (mem (addr + 1)) (mem (addr + 2)) (mem (addr + 3)))
  else
    none

/-- Write a 4-byte little-endian word to byte-addressed memory; returns `none` if unaligned. -/
def writeWordLE (mem : Memory) (addr : UInt32) (val : UInt32) : Option Memory :=
  if addr.toNat % 4 == 0 then
    some (fun a =>
      if a == addr then (val &&& 0xFF).toUInt8
      else if a == addr + 1 then ((val >>> 8) &&& 0xFF).toUInt8
      else if a == addr + 2 then ((val >>> 16) &&& 0xFF).toUInt8
      else if a == addr + 3 then ((val >>> 24) &&& 0xFF).toUInt8
      else mem a)
  else
    none

/-- Signed 32-bit less-than on two's-complement `UInt32` bit patterns. -/
def slt32 (a b : UInt32) : Bool :=
  (a ^^^ 0x80000000) < (b ^^^ 0x80000000)

/-- Arithmetic right shift by `shamt % 32` on two's-complement `UInt32` bit patterns. -/
def sra32 (a b : UInt32) : UInt32 :=
  let sh := b &&& 31
  if sh == 0 then a
  else if (a &&& 0x80000000) != 0 then
    (a >>> sh) ||| (0xFFFFFFFF <<< (32 - sh))
  else
    a >>> sh

structure MachineState where
  regs  : Reg → UInt32
  pc    : UInt32
  mem   : Memory
  steps : Nat

def readReg (st : MachineState) (r : Reg) : UInt32 :=
  if r == 0 then 0 else st.regs r

def writeReg (st : MachineState) (r : Reg) (v : UInt32) : Reg → UInt32 :=
  if r == 0 then st.regs else fun k => if k == r then v else st.regs k

inductive TrapReason where
  | unalignedFetch
  | outOfBoundsFetch
  | illegalInstruction
  | unalignedMemoryAccess
  | unalignedBranchTarget
  deriving Repr, DecidableEq

inductive ExecOutcome where
  | ok (st : MachineState)
  | trap (reason : TrapReason)
  | outOfFuel

/-- Execute a single decoded RV32I instruction on `st`. -/
def stepInstr (st : MachineState) (instr : Instr) : ExecOutcome :=
  let nextPc := st.pc + 4
  let nextSteps := st.steps + 1
  match instr with
  | .add rd rs1 rs2 =>
      .ok { st with regs := writeReg st rd (readReg st rs1 + readReg st rs2), pc := nextPc, steps := nextSteps }
  | .sub rd rs1 rs2 =>
      .ok { st with regs := writeReg st rd (readReg st rs1 - readReg st rs2), pc := nextPc, steps := nextSteps }
  | .sll rd rs1 rs2 =>
      .ok { st with regs := writeReg st rd (readReg st rs1 <<< (readReg st rs2 &&& 31)), pc := nextPc, steps := nextSteps }
  | .slt rd rs1 rs2 =>
      let v : UInt32 := if slt32 (readReg st rs1) (readReg st rs2) then 1 else 0
      .ok { st with regs := writeReg st rd v, pc := nextPc, steps := nextSteps }
  | .sltu rd rs1 rs2 =>
      let v : UInt32 := if readReg st rs1 < readReg st rs2 then 1 else 0
      .ok { st with regs := writeReg st rd v, pc := nextPc, steps := nextSteps }
  | .xor rd rs1 rs2 =>
      .ok { st with regs := writeReg st rd (readReg st rs1 ^^^ readReg st rs2), pc := nextPc, steps := nextSteps }
  | .srl rd rs1 rs2 =>
      .ok { st with regs := writeReg st rd (readReg st rs1 >>> (readReg st rs2 &&& 31)), pc := nextPc, steps := nextSteps }
  | .sra rd rs1 rs2 =>
      .ok { st with regs := writeReg st rd (sra32 (readReg st rs1) (readReg st rs2)), pc := nextPc, steps := nextSteps }
  | .or rd rs1 rs2 =>
      .ok { st with regs := writeReg st rd (readReg st rs1 ||| readReg st rs2), pc := nextPc, steps := nextSteps }
  | .and rd rs1 rs2 =>
      .ok { st with regs := writeReg st rd (readReg st rs1 &&& readReg st rs2), pc := nextPc, steps := nextSteps }
  | .addi rd rs1 imm =>
      .ok { st with regs := writeReg st rd (readReg st rs1 + sext12 imm), pc := nextPc, steps := nextSteps }
  | .slti rd rs1 imm =>
      let v : UInt32 := if slt32 (readReg st rs1) (sext12 imm) then 1 else 0
      .ok { st with regs := writeReg st rd v, pc := nextPc, steps := nextSteps }
  | .sltiu rd rs1 imm =>
      let v : UInt32 := if readReg st rs1 < sext12 imm then 1 else 0
      .ok { st with regs := writeReg st rd v, pc := nextPc, steps := nextSteps }
  | .xori rd rs1 imm =>
      .ok { st with regs := writeReg st rd (readReg st rs1 ^^^ sext12 imm), pc := nextPc, steps := nextSteps }
  | .ori rd rs1 imm =>
      .ok { st with regs := writeReg st rd (readReg st rs1 ||| sext12 imm), pc := nextPc, steps := nextSteps }
  | .andi rd rs1 imm =>
      .ok { st with regs := writeReg st rd (readReg st rs1 &&& sext12 imm), pc := nextPc, steps := nextSteps }
  | .slli rd rs1 shamt =>
      .ok { st with regs := writeReg st rd (readReg st rs1 <<< (UInt32.ofNat shamt &&& 31)), pc := nextPc, steps := nextSteps }
  | .srli rd rs1 shamt =>
      .ok { st with regs := writeReg st rd (readReg st rs1 >>> (UInt32.ofNat shamt &&& 31)), pc := nextPc, steps := nextSteps }
  | .srai rd rs1 shamt =>
      .ok { st with regs := writeReg st rd (sra32 (readReg st rs1) (UInt32.ofNat shamt)), pc := nextPc, steps := nextSteps }
  | .lb rd rs1 imm =>
      let addr := readReg st rs1 + sext12 imm
      .ok { st with regs := writeReg st rd (sext8 (st.mem addr)), pc := nextPc, steps := nextSteps }
  | .lbu rd rs1 imm =>
      let addr := readReg st rs1 + sext12 imm
      .ok { st with regs := writeReg st rd (st.mem addr).toUInt32, pc := nextPc, steps := nextSteps }
  | .lh rd rs1 imm =>
      let addr := readReg st rs1 + sext12 imm
      match readHalfLE st.mem addr with
      | some v => .ok { st with regs := writeReg st rd (sext16 v), pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .lhu rd rs1 imm =>
      let addr := readReg st rs1 + sext12 imm
      match readHalfLE st.mem addr with
      | some v => .ok { st with regs := writeReg st rd v, pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .lw rd rs1 imm =>
      let addr := readReg st rs1 + sext12 imm
      match readWordLE st.mem addr with
      | some v => .ok { st with regs := writeReg st rd v, pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .sb rs1 rs2 imm =>
      let addr := readReg st rs1 + sext12 imm
      .ok { st with mem := writeByte st.mem addr (readReg st rs2), pc := nextPc, steps := nextSteps }
  | .sh rs1 rs2 imm =>
      let addr := readReg st rs1 + sext12 imm
      match writeHalfLE st.mem addr (readReg st rs2) with
      | some m' => .ok { st with mem := m', pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .sw rs1 rs2 imm =>
      let addr := readReg st rs1 + sext12 imm
      match writeWordLE st.mem addr (readReg st rs2) with
      | some m' => .ok { st with mem := m', pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .jalr rd rs1 imm =>
      let target := (readReg st rs1 + sext12 imm) &&& 0xFFFFFFFE
      if target.toNat % 4 == 0 then
        .ok { st with regs := writeReg st rd nextPc, pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget
  | .beq rs1 rs2 imm =>
      let target := if readReg st rs1 == readReg st rs2 then st.pc + sext13 imm else nextPc
      if target.toNat % 4 == 0 then
        .ok { st with pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget
  | .bne rs1 rs2 imm =>
      let target := if readReg st rs1 != readReg st rs2 then st.pc + sext13 imm else nextPc
      if target.toNat % 4 == 0 then
        .ok { st with pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget
  | .blt rs1 rs2 imm =>
      let target := if slt32 (readReg st rs1) (readReg st rs2) then st.pc + sext13 imm else nextPc
      if target.toNat % 4 == 0 then
        .ok { st with pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget
  | .bge rs1 rs2 imm =>
      let target := if !slt32 (readReg st rs1) (readReg st rs2) then st.pc + sext13 imm else nextPc
      if target.toNat % 4 == 0 then
        .ok { st with pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget
  | .bltu rs1 rs2 imm =>
      let target := if readReg st rs1 < readReg st rs2 then st.pc + sext13 imm else nextPc
      if target.toNat % 4 == 0 then
        .ok { st with pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget
  | .bgeu rs1 rs2 imm =>
      let target := if !(readReg st rs1 < readReg st rs2) then st.pc + sext13 imm else nextPc
      if target.toNat % 4 == 0 then
        .ok { st with pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget
  | .lui rd imm =>
      .ok { st with regs := writeReg st rd imm, pc := nextPc, steps := nextSteps }
  | .auipc rd imm =>
      .ok { st with regs := writeReg st rd (st.pc + imm), pc := nextPc, steps := nextSteps }
  | .jal rd imm =>
      let target := st.pc + sext21 imm
      if target.toNat % 4 == 0 then
        .ok { st with regs := writeReg st rd nextPc, pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget

/-- Single fetch-decode-execute step directly on raw `.text` machine-code bytes loaded at `basePc`. -/
def stepBytes (basePc : UInt32) (codeBytes : List UInt8) (st : MachineState) : ExecOutcome :=
  if st.pc.toNat % 4 != 0 then
    .trap .unalignedFetch
  else if st.pc.toNat < basePc.toNat then
    .trap .outOfBoundsFetch
  else
    let off := st.pc.toNat - basePc.toNat
    if off + 4 > codeBytes.length then
      .trap .outOfBoundsFetch
    else
      match fetchWordAt codeBytes off with
      | none => .trap .unalignedFetch
      | some w =>
          match decodeInstr w with
          | none => .trap .illegalInstruction
          | some instr => stepInstr st instr

/-- Run directly on raw `.text` bytes loaded at `basePc` for at most `fuel` steps,
    stopping as soon as `st.pc == stopPc`. -/
def runUntilPc (basePc : UInt32) (codeBytes : List UInt8) (stopPc : UInt32) :
    Nat → MachineState → ExecOutcome
  | fuel, st =>
      if st.pc == stopPc then
        .ok st
      else
        match fuel with
        | 0 => .outOfFuel
        | fuel' + 1 =>
            match stepBytes basePc codeBytes st with
            | .ok st' => runUntilPc basePc codeBytes stopPc fuel' st'
            | .trap r => .trap r
            | .outOfFuel => .outOfFuel

/-- Execute `n` consecutive steps directly on raw `.text` bytes. -/
def runSteps (basePc : UInt32) (codeBytes : List UInt8) : Nat → MachineState → ExecOutcome
  | 0, st => .ok st
  | n + 1, st =>
      match stepBytes basePc codeBytes st with
      | .ok st' => runSteps basePc codeBytes n st'
      | .trap r => .trap r
      | .outOfFuel => .outOfFuel

/-- `codeBytes` is stored byte-for-byte in unified RAM `mem` starting at `basePc`. -/
def CodeLoaded (mem : Memory) (basePc : UInt32) (codeBytes : List UInt8) : Prop :=
  ∀ i (hi : i < codeBytes.length), mem (basePc + UInt32.ofNat i) = codeBytes[i]

/--
  Unified von Neumann fetch-decode-execute step: instruction fetch reads directly from
  the same mutable byte-addressed memory `st.mem` that `lw` and `sw` access (no separate
  immutable instruction store). Traps on unaligned fetch, illegal instruction, unaligned
  load/store, or unaligned branch/jump target.
-/
def stepUnified (st : MachineState) : ExecOutcome :=
  match readWordLE st.mem st.pc with
  | none => .trap .unalignedFetch
  | some w =>
      match decodeInstr w with
      | none => .trap .illegalInstruction
      | some instr => stepInstr st instr

/-- Execute directly on unified RAM `st.mem` for at most `fuel` steps, stopping when `st.pc == stopPc`. -/
def runUntilPcUnified (stopPc : UInt32) : Nat → MachineState → ExecOutcome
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

end Magnetite.Rv32i.Semantics
