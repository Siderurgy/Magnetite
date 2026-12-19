import Magnetite.AArch64.Syntax

/-!
# A64 Binary Instruction Encoder & Decoder (`Magnetite.AArch64.Encode`)

Exact Lean 4 mirror of `crates/magnetite-v2-validator/src/aarch64_isa.rs`.
All definitions use structural recursion only (no `termination_by`).
-/

namespace Magnetite.AArch64.Encode

open Magnetite.AArch64

def sfBit (sf : Bool) : UInt32 :=
  if sf then 0x80000000 else 0

def sbfmValid (sf : Bool) (immr imms : Nat) : Bool :=
  if immr != 0 then false
  else if sf then imms == 7 || imms == 15 || imms == 31
  else imms == 7 || imms == 15

/-- Canonical well-formedness predicate for an `A64Instr` (matches what `decodeA64Word` produces). -/
def wfA64Instr : A64Instr → Bool
  | .movz sf rd _ hw => rd < 32 && (if sf then hw < 4 else hw < 2)
  | .movk sf rd _ hw => rd < 32 && (if sf then hw < 4 else hw < 2)
  | .orrReg _ rd rn rm => rd < 32 && rn < 32 && rm < 32
  | .andReg _ rd rn rm => rd < 32 && rn < 32 && rm < 32
  | .eorReg _ rd rn rm => rd < 32 && rn < 32 && rm < 32
  | .addReg _ rd rn rm => rd < 32 && rn < 32 && rm < 32
  | .subReg _ rd rn rm => rd < 32 && rn < 32 && rm < 32
  | .subsReg _ rd rn rm => rd < 32 && rn < 32 && rm < 32
  | .addExtUxtw rd rn rm => rd < 32 && rn < 32 && rm < 32
  | .addImm _ rd rn imm12 => rd < 32 && rn < 32 && imm12.toNat < 4096
  | .subImm _ rd rn imm12 => rd < 32 && rn < 32 && imm12.toNat < 4096
  | .lslv _ rd rn rm => rd < 32 && rn < 32 && rm < 32
  | .lsrv _ rd rn rm => rd < 32 && rn < 32 && rm < 32
  | .asrv _ rd rn rm => rd < 32 && rn < 32 && rm < 32
  | .csinc _ rd rn rm cond => rd < 32 && rn < 32 && rm < 32 && cond < 16
  | .sbfm sf rd rn immr imms => rd < 32 && rn < 32 && sbfmValid sf immr imms
  | .ldrb rt rn => rt < 32 && rn < 32
  | .ldrh rt rn => rt < 32 && rn < 32
  | .ldrW rt rn => rt < 32 && rn < 32
  | .ldrsbW rt rn => rt < 32 && rn < 32
  | .ldrshW rt rn => rt < 32 && rn < 32
  | .ldrsbX rt rn => rt < 32 && rn < 32
  | .ldrshX rt rn => rt < 32 && rn < 32
  | .ldrswX rt rn => rt < 32 && rn < 32
  | .strb rt rn => rt < 32 && rn < 32
  | .strh rt rn => rt < 32 && rn < 32
  | .strW rt rn => rt < 32 && rn < 32
  | .ldrXImm rt rn imm12 => rt < 32 && rn < 32 && imm12.toNat < 4096
  | .strXImm rt rn imm12 => rt < 32 && rn < 32 && imm12.toNat < 4096
  | .b imm26 => imm26.toNat < 0x04000000
  | .bl imm26 => imm26.toNat < 0x04000000
  | .cbz _ rt imm19 => rt < 32 && imm19.toNat < 0x00080000
  | .cbnz _ rt imm19 => rt < 32 && imm19.toNat < 0x00080000
  | .ret => true

/-- Encode a canonical A64 instruction into its 32-bit machine word. -/
def encodeA64Instr : A64Instr → UInt32
  | .movz sf rd imm16 hw =>
      sfBit sf ||| (0x52800000 : UInt32) ||| ((UInt32.ofNat hw &&& 0x3) <<< 21) |||
        (imm16.toUInt32 <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .movk sf rd imm16 hw =>
      sfBit sf ||| (0x72800000 : UInt32) ||| ((UInt32.ofNat hw &&& 0x3) <<< 21) |||
        (imm16.toUInt32 <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .orrReg sf rd rn rm =>
      sfBit sf ||| (0x2A000000 : UInt32) ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .andReg sf rd rn rm =>
      sfBit sf ||| (0x0A000000 : UInt32) ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .eorReg sf rd rn rm =>
      sfBit sf ||| (0x4A000000 : UInt32) ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .addReg sf rd rn rm =>
      sfBit sf ||| (0x0B000000 : UInt32) ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .subReg sf rd rn rm =>
      sfBit sf ||| (0x4B000000 : UInt32) ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .subsReg sf rd rn rm =>
      sfBit sf ||| (0x6B000000 : UInt32) ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .addExtUxtw rd rn rm =>
      (0x8B204000 : UInt32) ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .addImm sf rd rn imm12 =>
      sfBit sf ||| (0x11000000 : UInt32) ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .subImm sf rd rn imm12 =>
      sfBit sf ||| (0x51000000 : UInt32) ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .lslv sf rd rn rm =>
      sfBit sf ||| (0x1AC02000 : UInt32) ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .lsrv sf rd rn rm =>
      sfBit sf ||| (0x1AC02400 : UInt32) ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .asrv sf rd rn rm =>
      sfBit sf ||| (0x1AC02800 : UInt32) ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .csinc sf rd rn rm cond =>
      sfBit sf ||| (0x1A800400 : UInt32) ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
        ((UInt32.ofNat cond &&& 0xF) <<< 12) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .sbfm sf rd rn immr imms =>
      let nBit : UInt32 := if sf then 0x00400000 else 0
      sfBit sf ||| (0x13000000 : UInt32) ||| nBit |||
        ((UInt32.ofNat immr &&& 0x3F) <<< 16) |||
        ((UInt32.ofNat imms &&& 0x3F) <<< 10) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)
  | .strb rt rn =>
      (0x39000000 : UInt32) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .ldrb rt rn =>
      (0x39400000 : UInt32) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .ldrsbX rt rn =>
      (0x39800000 : UInt32) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .ldrsbW rt rn =>
      (0x39C00000 : UInt32) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .strh rt rn =>
      (0x79000000 : UInt32) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .ldrh rt rn =>
      (0x79400000 : UInt32) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .ldrshX rt rn =>
      (0x79800000 : UInt32) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .ldrshW rt rn =>
      (0x79C00000 : UInt32) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .strW rt rn =>
      (0xB9000000 : UInt32) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .ldrW rt rn =>
      (0xB9400000 : UInt32) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .ldrswX rt rn =>
      (0xB9800000 : UInt32) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .strXImm rt rn imm12 =>
      (0xF9000000 : UInt32) ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .ldrXImm rt rn imm12 =>
      (0xF9400000 : UInt32) ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) |||
        ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .b imm26 => (0x14000000 : UInt32) ||| (imm26 &&& 0x03FFFFFF)
  | .bl imm26 => (0x94000000 : UInt32) ||| (imm26 &&& 0x03FFFFFF)
  | .cbz sf rt imm19 =>
      sfBit sf ||| (0x34000000 : UInt32) ||| ((imm19 &&& 0x0007FFFF) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .cbnz sf rt imm19 =>
      sfBit sf ||| (0x35000000 : UInt32) ||| ((imm19 &&& 0x0007FFFF) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)
  | .ret => 0xD65F03C0

def wordToBytes4LE (w : UInt32) : List UInt8 :=
  [ (w &&& 0xFF).toUInt8
  , ((w >>> 8) &&& 0xFF).toUInt8
  , ((w >>> 16) &&& 0xFF).toUInt8
  , ((w >>> 24) &&& 0xFF).toUInt8 ]

def bytes4ToWordLE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

/-- Encode a list of A64 instructions into little-endian bytes. -/
def encodeA64Bytes : List A64Instr → List UInt8
  | [] => []
  | ins :: rest => wordToBytes4LE (encodeA64Instr ins) ++ encodeA64Bytes rest

/-- Decode a single 32-bit little-endian A64 word into the minimal canonical AST. -/
def decodeA64Word (w : UInt32) : Option A64Instr :=
  if w == 0xD65F03C0 then
    some .ret
  else
    let sf := (w &&& 0x80000000) != 0
    let rd := (w &&& 0x1F).toNat
    let rn := ((w >>> 5) &&& 0x1F).toNat
    let rm := ((w >>> 16) &&& 0x1F).toNat
    let top6 := w &&& 0xFC000000
    if top6 == 0x14000000 then
      some (.b (w &&& 0x03FFFFFF))
    else if top6 == 0x94000000 then
      some (.bl (w &&& 0x03FFFFFF))
    else
      let cbOp := w &&& 0x7F000000
      if cbOp == 0x34000000 then
        some (.cbz sf rd ((w >>> 5) &&& 0x0007FFFF))
      else if cbOp == 0x35000000 then
        some (.cbnz sf rd ((w >>> 5) &&& 0x0007FFFF))
      else
        let mwOp := w &&& 0x7F800000
        if mwOp == 0x52800000 || mwOp == 0x72800000 then
          let hw := ((w >>> 21) &&& 0x3).toNat
          if !sf && hw >= 2 then
            none
          else
            let imm16 := ((w >>> 5) &&& 0xFFFF).toUInt16
            if mwOp == 0x52800000 then
              some (.movz sf rd imm16 hw)
            else
              some (.movk sf rd imm16 hw)
        else if mwOp == 0x13000000 then
          let immr := ((w >>> 16) &&& 0x3F).toNat
          let imms := ((w >>> 10) &&& 0x3F).toNat
          if (((w >>> 31) &&& (1 : UInt32)) == ((w >>> 22) &&& (1 : UInt32))) && sbfmValid sf immr imms then
            some (.sbfm sf rd rn immr imms)
          else
            none
        else
          let aiOp := w &&& 0x7FC00000
          if aiOp == 0x11000000 then
            some (.addImm sf rd rn ((w >>> 10) &&& 0xFFF).toUInt16)
          else if aiOp == 0x51000000 then
            some (.subImm sf rd rn ((w >>> 10) &&& 0xFFF).toUInt16)
          else if (w &&& 0x00E0FC00) == 0 && (cbOp == 0x2A000000 || cbOp == 0x0A000000 ||
              cbOp == 0x4A000000 || cbOp == 0x0B000000 || cbOp == 0x4B000000 || cbOp == 0x6B000000) then
            if cbOp == 0x2A000000 then some (.orrReg sf rd rn rm)
            else if cbOp == 0x0A000000 then some (.andReg sf rd rn rm)
            else if cbOp == 0x4A000000 then some (.eorReg sf rd rn rm)
            else if cbOp == 0x0B000000 then some (.addReg sf rd rn rm)
            else if cbOp == 0x4B000000 then some (.subReg sf rd rn rm)
            else some (.subsReg sf rd rn rm)
          else if (w &&& 0xFFE0FC00) == 0x8B204000 then
            some (.addExtUxtw rd rn rm)
          else if (w &&& 0x7FE00000) == 0x1AC00000 then
            let opc := (w >>> 10) &&& 0x3F
            if opc == 0x08 then some (.lslv sf rd rn rm)
            else if opc == 0x09 then some (.lsrv sf rd rn rm)
            else if opc == 0x0A then some (.asrv sf rd rn rm)
            else none
          else if (w &&& 0x7FE00C00) == 0x1A800400 then
            let cond := ((w >>> 12) &&& 0xF).toNat
            some (.csinc sf rd rn rm cond)
          else if (w &&& 0x3F000000) == 0x39000000 then
            let sizeOpc := w &&& 0xFFC00000
            let imm12 := ((w >>> 10) &&& 0xFFF).toUInt16
            if sizeOpc == 0xF9000000 then some (.strXImm rd rn imm12)
            else if sizeOpc == 0xF9400000 then some (.ldrXImm rd rn imm12)
            else if imm12 != 0 then none
            else if sizeOpc == 0x39000000 then some (.strb rd rn)
            else if sizeOpc == 0x39400000 then some (.ldrb rd rn)
            else if sizeOpc == 0x39800000 then some (.ldrsbX rd rn)
            else if sizeOpc == 0x39C00000 then some (.ldrsbW rd rn)
            else if sizeOpc == 0x79000000 then some (.strh rd rn)
            else if sizeOpc == 0x79400000 then some (.ldrh rd rn)
            else if sizeOpc == 0x79800000 then some (.ldrshX rd rn)
            else if sizeOpc == 0x79C00000 then some (.ldrshW rd rn)
            else if sizeOpc == 0xB9000000 then some (.strW rd rn)
            else if sizeOpc == 0xB9400000 then some (.ldrW rd rn)
            else if sizeOpc == 0xB9800000 then some (.ldrswX rd rn)
            else none
          else
            none

/-- If `instr` is an unconditional branch `b imm26`, returns `some imm26`. -/
def asBImm26 : A64Instr → Option UInt32
  | .b imm26 => some imm26
  | _ => none

/-- If `instr` is `cbz` (returns `some (false, sf, rt, imm19)`) or
    `cbnz` (returns `some (true, sf, rt, imm19)`). -/
def asCbzOrCbnz : A64Instr → Option (Bool × Bool × Reg × UInt32)
  | .cbz sf rt imm19 => some (false, sf, rt, imm19)
  | .cbnz sf rt imm19 => some (true, sf, rt, imm19)
  | _ => none

/-- Structural decoder over raw little-endian bytes (returns `none` on trailing bytes or illegal words). -/
def decodeA64BytesAux : List UInt8 → Option (List A64Instr)
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: rest =>
      match decodeA64Word (bytes4ToWordLE b0 b1 b2 b3), decodeA64BytesAux rest with
      | some ins, some tail => some (ins :: tail)
      | _, _ => none
  | _ => none

/-- Decode a raw A64 `.text` byte slice directly into a sequence of canonical instructions.
    Matches `aarch64_isa::decode_a64_bytes`: rejects empty byte lists. -/
def decodeA64Bytes (bytes : List UInt8) : Option (List A64Instr) :=
  if bytes.isEmpty then none else decodeA64BytesAux bytes

/-- Fetch a 4-byte little-endian word from `bytes` starting at aligned offset `off`. -/
def fetchWordAt (bytes : List UInt8) (off : Nat) : Option UInt32 :=
  if off % 4 != 0 then none
  else
    match bytes[off]?, bytes[off + 1]?, bytes[off + 2]?, bytes[off + 3]? with
    | some b0, some b1, some b2, some b3 => some (bytes4ToWordLE b0 b1 b2 b3)
    | _, _, _, _ => none

end Magnetite.AArch64.Encode
