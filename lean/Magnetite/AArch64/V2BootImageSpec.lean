import Magnetite.MiniIRv2.Spec
import Magnetite.MiniIRv2.OptValidatorSpec
import Magnetite.AArch64.Syntax
import Magnetite.AArch64.Encode
import Magnetite.AArch64.V2ValidatorSpec

/-!
# Bootable AArch64 (`A64`) Flat Image Specification (`Magnetite.AArch64.V2BootImageSpec`)

Pure, structurally recursive Lean 4 specification mirroring
`crates/magnetite-v2-validator/src/aarch64_image.rs`.
No `termination_by` is used on any `def` so kernel `rfl` works directly on certificates.
-/

namespace Magnetite.AArch64.V2BootImageSpec

open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.AArch64
open Magnetite.AArch64.Encode
open Magnetite.AArch64.V2ValidatorSpec

/-- Explicit 64-bit memory-map configuration for a standalone bootable AArch64 flat image. -/
structure AArch64BootImageConfig where
  imageBase   : UInt64
  stackTop    : UInt64
  stackBudget : UInt64
  memBase     : UInt64
  argsBase    : UInt64
  deriving Repr, DecidableEq

/-- Verified standalone bootable AArch64 flat image (`startup_stub ++ verified_text`). -/
structure AArch64BootImage where
  imageBytes      : List UInt8
  stubBytesLen    : Nat
  haltOffset      : Nat
  staticPeakStack : Nat
  argCount        : Nat
  deriving Repr, DecidableEq

def u64Max : Nat := 18446744073709551615
def u32Max : Nat := 4294967295

def staticPeakInstrsA64Step (calleePeak : Nat → Option Nat) : List InstrV2 → Option Nat
  | [] => some 0
  | instr :: rest =>
      match staticPeakInstrsA64Step calleePeak rest with
      | none => none
      | some restMax =>
          match instr with
          | .call _ callee _ =>
              match calleePeak callee with
              | none => none
              | some cPeak => some (max cPeak restMax)
          | _ => some restMax

def staticPeakBlocksA64Step (calleePeak : Nat → Option Nat) : List BlockV2 → Option Nat
  | [] => some 0
  | b :: rest =>
      match staticPeakInstrsA64Step calleePeak b.instrs,
            staticPeakBlocksA64Step calleePeak rest with
      | some bMax, some restMax => some (max bMax restMax)
      | _, _ => none

def staticPeakStackA64Aux (orig : ModuleV2) (plan : AArch64Plan) : Nat → Nat → Option Nat
  | 0, _ => none
  | limit + 1, fi =>
      match orig.functions[fi]?, plan.funcs[fi]? with
      | some f, some fplan =>
          match staticPeakBlocksA64Step (staticPeakStackA64Aux orig plan limit) f.blocks with
          | none => none
          | some subMax =>
              let frame := fplan.frameBytes
              if frame + subMax > u32Max then none
              else some (frame + subMax)
      | _, _ => none

abbrev staticPeakInstrsA64 (orig : ModuleV2) (plan : AArch64Plan) (limit : Nat) :
    List InstrV2 → Option Nat :=
  staticPeakInstrsA64Step (staticPeakStackA64Aux orig plan limit)

abbrev staticPeakBlocksA64 (orig : ModuleV2) (plan : AArch64Plan) (limit : Nat) :
    List BlockV2 → Option Nat :=
  staticPeakBlocksA64Step (staticPeakStackA64Aux orig plan limit)

/-- Compute exact static worst-case peak active call-stack bytes for `fi` in an acyclic module. -/
def aarch64StaticPeakStackV2 (orig : ModuleV2) (plan : AArch64Plan) (fi : Nat) : Option Nat :=
  staticPeakStackA64Aux orig plan orig.functions.length fi

/-- Computable disjointness test for two half-open byte intervals `[lo1, hi1)` and `[lo2, hi2)`. -/
def regionsDisjoint (lo1 hi1 lo2 hi2 : Nat) : Bool :=
  lo1 == hi1 || lo2 == hi2 || hi1 ≤ lo2 || hi2 ≤ lo1

/-- Number of setup instructions before the entry `bl` instruction. -/
def bootSetupInstrCountA64 (hasMem : Bool) (argCount : Nat) : Nat :=
  let spInstrs := 5 -- 4x movz/movk into x9 + `add sp, x9, #0`
  let argInstrs := if argCount > 0 then 4 + argCount else 0
  let memInstrs := if hasMem then 4 else 0
  spInstrs + argInstrs + memInstrs

/-- Emit the fixed 4-instruction `movz` + 3× `movk` sequence materializing any 64-bit value into `rd`. -/
def emitConst64FixedInstrs (rd : Reg) (val : UInt64) : List A64Instr :=
  [ .movz true rd (val &&& 0xFFFF).toUInt16 0
  , .movk true rd ((val >>> 16) &&& 0xFFFF).toUInt16 1
  , .movk true rd ((val >>> 32) &&& 0xFFFF).toUInt16 2
  , .movk true rd ((val >>> 48) &&& 0xFFFF).toUInt16 3 ]

/-- Emit `n` consecutive `ldr (startReg + k), [x9, #(8 * k)]` instructions starting at index `k`. -/
def emitLoadArgsA64Instrs (startReg : Reg) : Nat → Nat → List A64Instr
  | _, 0 => []
  | k, n + 1 =>
      .ldrXImm (startReg + k) regX9 (UInt16.ofNat k) ::
        emitLoadArgsA64Instrs startReg (k + 1) n

/-- Instruction list of the AArch64 startup stub (ends with `bl +(2 + entryIdx)` and `b .`). -/
def emitAArch64BootStubInstrs (cfg : AArch64BootImageConfig) (entryIdx : Nat) (hasMem : Bool)
    (argCount : Nat) : List A64Instr :=
  let spInstrs := emitConst64FixedInstrs regX9 cfg.stackTop ++ [.addImm true regSp regX9 0]
  let argInstrs :=
    if argCount > 0 then
      let startReg := if hasMem then regX1 else regX0
      emitConst64FixedInstrs regX9 cfg.argsBase ++
        emitLoadArgsA64Instrs startReg 0 argCount
    else
      []
  let memInstrs :=
    if hasMem then emitConst64FixedInstrs regX0 cfg.memBase else []
  let callInstr := A64Instr.bl (UInt32.ofNat (2 + entryIdx))
  let haltInstr := A64Instr.b 0
  spInstrs ++ argInstrs ++ memInstrs ++ [callInstr, haltInstr]

/-- Exact little-endian machine-code bytes of the AArch64 startup stub. -/
def emitAArch64BootStubBytes (cfg : AArch64BootImageConfig) (entryIdx : Nat) (hasMem : Bool)
    (argCount : Nat) : List UInt8 :=
  encodeA64Bytes (emitAArch64BootStubInstrs cfg entryIdx hasMem argCount)

/-- Fail-closed pure Lean specification of `magnetite_v2_validator::aarch64_image::build_aarch64_v2_boot_image`. -/
def buildAArch64V2BootImage (orig opt : ModuleV2) (cert : OptCert) (plan : AArch64Plan)
    (codeBytes : List UInt8) (cfg : AArch64BootImageConfig) : Option AArch64BootImage :=
  if !(validateIrOpt orig opt cert && validateAArch64V2 opt plan codeBytes) then none
  else
    let fi := orig.entryFunc
    match orig.functions[fi]?, plan.funcs[fi]? with
    | some f, some fplan =>
        match f.blocks[0]? with
        | none => none
        | some b0 =>
            let entryIdx := fplan.entryIdx
            if entryIdx * 4 ≥ codeBytes.length || entryIdx ≥ 0x01FFFFFE then none
            else
              let argCount := b0.params.length
              let hasMem := orig.memSize > 0
              let maxArgs := if hasMem then 7 else 8
              if argCount > maxArgs then none
              else
                match aarch64StaticPeakStackV2 orig plan fi with
                | none => none
                | some staticPeak =>
                    if staticPeak > cfg.stackBudget.toNat then none
                    else if cfg.imageBase.toNat % 4 != 0
                        || cfg.stackTop.toNat % 16 != 0
                        || cfg.memBase.toNat % 8 != 0
                        || cfg.argsBase.toNat % 8 != 0 then none
                    else if cfg.stackBudget.toNat > cfg.stackTop.toNat then none
                    else
                      let setupInstrs := bootSetupInstrCountA64 hasMem argCount
                      let haltOffset := (setupInstrs + 1) * 4
                      let stubBytesLen := (setupInstrs + 2) * 4
                      let imgLo := cfg.imageBase.toNat
                      let imgHi := imgLo + stubBytesLen + codeBytes.length
                      let stkHi := cfg.stackTop.toNat
                      let stkLo := stkHi - cfg.stackBudget.toNat
                      let memLo := cfg.memBase.toNat
                      let memHi := memLo + orig.memSize
                      let argLo := cfg.argsBase.toNat
                      let argBytes := argCount * 8
                      let argHi := argLo + argBytes
                      if imgHi > u64Max || memHi > u64Max || argHi > u64Max then none
                      else if !regionsDisjoint imgLo imgHi stkLo stkHi
                          || !regionsDisjoint imgLo imgHi memLo memHi
                          || !regionsDisjoint memLo memHi stkLo stkHi
                          || !regionsDisjoint argLo argHi imgLo imgHi
                          || !regionsDisjoint argLo argHi stkLo stkHi
                          || !regionsDisjoint argLo argHi memLo memHi then none
                      else
                        let stubBytes := emitAArch64BootStubBytes cfg entryIdx hasMem argCount
                        some
                          { imageBytes := stubBytes ++ codeBytes
                            stubBytesLen := stubBytesLen
                            haltOffset := haltOffset
                            staticPeakStack := staticPeak
                            argCount := argCount }
    | _, _ => none

end Magnetite.AArch64.V2BootImageSpec
