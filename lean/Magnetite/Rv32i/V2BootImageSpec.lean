import Magnetite.MiniIRv2.Spec
import Magnetite.MiniIRv2.OptValidatorSpec
import Magnetite.Rv32i.Syntax
import Magnetite.Rv32i.Encode
import Magnetite.Rv32i.V2ValidatorSpec

/-!
# Bootable RV32I Flat Image Specification (`V2BootImageSpec`)

Pure, structurally recursive Lean 4 specification mirroring
`crates/magnetite-v2-validator/src/rv32i_image.rs`.

A bootable flat image has the exact layout `startup_stub ++ verified_text` loaded at
`cfg.imageBase` (the reset PC, `pc = cfg.imageBase`). The startup stub:
1. Initializes `sp := cfg.stackTop` (`lui` + `addi`).
2. If `argWords > 0`, materializes `t0 := cfg.argsBase` and loads the flattened 32-bit
   entry argument words from `[cfg.argsBase, cfg.argsBase + 4 * argWords)` into
   `a0..a7` (when `orig.memSize = 0`) or `a1..a7` (when `orig.memSize > 0`).
3. If `orig.memSize > 0`, initializes `a0 := cfg.memBase` (`lui` + `addi`).
4. Calls `orig.entryFunc` via `jal ra, 4 * (2 + entryIdx)` (setting `ra := haltPc`).
5. Parks cleanly at `haltPc = cfg.imageBase + haltOffset` via `jal x0, 0`.

Every region alignment, 32-bit non-wraparound bound, static acyclic peak-stack bound,
and pairwise disjointness requirement is checked fail-closed before emitting any bytes.
-/

namespace Magnetite.Rv32i.V2BootImageSpec

open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.Rv32i
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.V2ValidatorSpec

/-- Explicit memory-map configuration for a standalone bootable RV32I flat image. -/
structure BootImageConfig where
  imageBase   : UInt32
  stackTop    : UInt32
  stackBudget : UInt32
  memBase     : UInt32
  argsBase    : UInt32
  deriving Repr, DecidableEq

/-- Verified standalone bootable RV32I flat image (`startup_stub ++ verified_text`). -/
structure BootImage where
  imageBytes      : List UInt8
  stubBytesLen    : Nat
  haltOffset      : Nat
  staticPeakStack : Nat
  argWords        : Nat
  deriving Repr, DecidableEq

/-- Count flattened 32-bit ILP32 argument words for a parameter list, rejecting > 8 words. -/
def countArgWords (valueTypes : List IntTy) : List Nat → Option Nat
  | [] => some 0
  | p :: ps =>
      match valueTypes[p]?, countArgWords valueTypes ps with
      | some ty, some rest =>
          if rest > 8 then none
          else some ((if ty.is64 then 2 else 1) + rest)
      | _, _ => none

/-- Count flattened 32-bit entry argument words for function `fi` of `orig`. -/
def funcEntryArgWords (orig : ModuleV2) (fi : Nat) : Option Nat :=
  match orig.functions[fi]? with
  | none => none
  | some f =>
      match f.blocks[0]? with
      | none => none
      | some b0 => countArgWords f.valueTypes b0.params

/-- Per-function stack frame size (in bytes) from `plan`, defaulting to `1024`. -/
def bootPlanFrameWeight (plan : Rv32iPlan) (fi : Nat) : Nat :=
  match plan.funcs[fi]? with
  | some fplan => fplan.frameBytes
  | none => 1024

/-- Computable disjointness test for two half-open byte intervals `[lo1, hi1)` and `[lo2, hi2)`. -/
def regionsDisjoint (lo1 hi1 lo2 hi2 : Nat) : Bool :=
  lo1 == hi1 || lo2 == hi2 || hi1 ≤ lo2 || hi2 ≤ lo1

/-- Number of setup instructions before the entry `jal ra, ...` instruction. -/
def bootSetupInstrCount (hasMem : Bool) (argWords : Nat) : Nat :=
  let argInstrs := if argWords > 0 then 2 + argWords else 0
  let memInstrs := if hasMem then 2 else 0
  2 + argInstrs + memInstrs

/-- Emit the 2-instruction `lui` + `addi` sequence materializing any 32-bit constant `val` into `rd`. -/
def emitConst32Instrs (rd : Reg) (val : UInt32) : List Instr :=
  let lo12 := val &&& 0xFFF
  let hi20 := (val + 0x800) &&& (0xFFFFF000 : UInt32)
  [.lui rd hi20, .addi rd rd lo12]

/-- Emit `n` consecutive `lw (startReg + k), (4 * k)(t0)` instructions starting at word index `k`. -/
def emitLoadArgsInstrs (startReg : Reg) : Nat → Nat → List Instr
  | _, 0 => []
  | k, n + 1 =>
      .lw (startReg + k) Magnetite.Rv32i.regT0 (UInt32.ofNat (k * 4)) ::
        emitLoadArgsInstrs startReg (k + 1) n

/-- Instruction list of the startup stub (ends with `jal ra, 4 * (2 + entryIdx)` and `jal x0, 0`). -/
def emitBootStubInstrs (cfg : BootImageConfig) (entryIdx : Nat) (hasMem : Bool)
    (argWords : Nat) : List Instr :=
  let spInstrs := emitConst32Instrs Magnetite.Rv32i.regSp cfg.stackTop
  let argInstrs :=
    if argWords > 0 then
      let startReg := if hasMem then Magnetite.Rv32i.regA1 else Magnetite.Rv32i.regA0
      emitConst32Instrs Magnetite.Rv32i.regT0 cfg.argsBase ++
        emitLoadArgsInstrs startReg 0 argWords
    else
      []
  let memInstrs :=
    if hasMem then emitConst32Instrs Magnetite.Rv32i.regA0 cfg.memBase else []
  let callInstr := Instr.jal Magnetite.Rv32i.regRa (UInt32.ofNat ((2 + entryIdx) * 4))
  let haltInstr := Instr.jal Magnetite.Rv32i.regZero 0
  spInstrs ++ argInstrs ++ memInstrs ++ [callInstr, haltInstr]

/-- Exact little-endian machine-code bytes of the startup stub. -/
def emitBootStubBytes (cfg : BootImageConfig) (entryIdx : Nat) (hasMem : Bool)
    (argWords : Nat) : List UInt8 :=
  encodeProgram (emitBootStubInstrs cfg entryIdx hasMem argWords)

/-- Fail-closed pure Lean specification of `magnetite_v2_validator::rv32i_image::build_rv32i_v2_boot_image`. -/
def buildRv32iV2BootImage (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan)
    (codeBytes : List UInt8) (cfg : BootImageConfig) : Option BootImage :=
  if !(validateIrOpt orig opt cert && validateRv32iV2 opt plan codeBytes) then none
  else
    let fi := orig.entryFunc
    match orig.functions[fi]?, plan.funcs[fi]? with
    | some _, some fplan =>
        let entryIdx := fplan.entryIdx
        if entryIdx * 4 ≥ codeBytes.length then none
        else
          match funcEntryArgWords orig fi with
          | none => none
          | some argWords =>
              let hasMem := orig.memSize > 0
              let maxArgWords := if hasMem then 7 else 8
              if argWords > maxArgWords then none
              else
                match staticPeakStack (bootPlanFrameWeight plan) orig fi with
                | none => none
                | some staticPeak =>
                    if staticPeak > cfg.stackBudget.toNat then none
                    else if cfg.imageBase.toNat % 4 != 0
                        || cfg.stackTop.toNat % 16 != 0
                        || cfg.memBase.toNat % 4 != 0
                        || cfg.argsBase.toNat % 4 != 0 then none
                    else if cfg.stackBudget.toNat > cfg.stackTop.toNat then none
                    else
                      let setupInstrs := bootSetupInstrCount hasMem argWords
                      let haltOffset := (setupInstrs + 1) * 4
                      let stubBytesLen := (setupInstrs + 2) * 4
                      let imgLo := cfg.imageBase.toNat
                      let imgHi := imgLo + stubBytesLen + codeBytes.length
                      let stkHi := cfg.stackTop.toNat
                      let stkLo := stkHi - cfg.stackBudget.toNat
                      let memLo := cfg.memBase.toNat
                      let memHi := memLo + orig.memSize
                      let argLo := cfg.argsBase.toNat
                      let argHi := argLo + argWords * 4
                      if imgHi > 4294967296 || memHi > 4294967296 || argHi > 4294967296 then none
                      else if !regionsDisjoint imgLo imgHi stkLo stkHi
                          || !regionsDisjoint imgLo imgHi memLo memHi
                          || !regionsDisjoint memLo memHi stkLo stkHi
                          || !regionsDisjoint argLo argHi imgLo imgHi
                          || !regionsDisjoint argLo argHi stkLo stkHi
                          || !regionsDisjoint argLo argHi memLo memHi then none
                      else
                        let stubBytes := emitBootStubBytes cfg entryIdx hasMem argWords
                        some
                          { imageBytes := stubBytes ++ codeBytes
                            stubBytesLen := stubBytesLen
                            haltOffset := haltOffset
                            staticPeakStack := staticPeak
                            argWords := argWords }
    | _, _ => none

end Magnetite.Rv32i.V2BootImageSpec
