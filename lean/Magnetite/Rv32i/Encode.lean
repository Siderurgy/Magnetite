import Magnetite.Rv32i.Syntax

/-!
# RV32I Binary Instruction Encoder and Strict Decoder

Bit-exact 32-bit encodings and decoders for all six RV32I instruction formats
(R, I, S, B, U, J) plus little-endian 4-byte machine-code word serialization.
-/

namespace Magnetite.Rv32i.Encode

open Magnetite.Rv32i

def opLui    : UInt32 := 0x37
def opAuipc  : UInt32 := 0x17
def opJal    : UInt32 := 0x6F
def opJalr   : UInt32 := 0x67
def opBranch : UInt32 := 0x63
def opLoad   : UInt32 := 0x03
def opStore  : UInt32 := 0x23
def opImm    : UInt32 := 0x13
def opReg    : UInt32 := 0x33

def f3AddSub : UInt32 := 0x0
def f3Sll    : UInt32 := 0x1
def f3Slt    : UInt32 := 0x2
def f3Sltu   : UInt32 := 0x3
def f3Xor    : UInt32 := 0x4
def f3SrlSra : UInt32 := 0x5
def f3Or     : UInt32 := 0x6
def f3And    : UInt32 := 0x7

def f3Beq    : UInt32 := 0x0
def f3Bne    : UInt32 := 0x1
def f3Blt    : UInt32 := 0x4
def f3Bge    : UInt32 := 0x5
def f3Bltu   : UInt32 := 0x6
def f3Bgeu   : UInt32 := 0x7

def f3Byte   : UInt32 := 0x0
def f3Half   : UInt32 := 0x1
def f3Word   : UInt32 := 0x2
def f3ByteU  : UInt32 := 0x4
def f3HalfU  : UInt32 := 0x5
def f3Jalr   : UInt32 := 0x0

def f7Base   : UInt32 := 0x00
def f7Alt    : UInt32 := 0x20

def encodeR (funct7 rs2 rs1 funct3 rd opcode : UInt32) : UInt32 :=
  ((funct7 &&& 0x7F) <<< 25) |||
  ((rs2 &&& 0x1F) <<< 20) |||
  ((rs1 &&& 0x1F) <<< 15) |||
  ((funct3 &&& 0x7) <<< 12) |||
  ((rd &&& 0x1F) <<< 7) |||
  (opcode &&& 0x7F)

def encodeI (imm12 rs1 funct3 rd opcode : UInt32) : UInt32 :=
  ((imm12 &&& 0xFFF) <<< 20) |||
  ((rs1 &&& 0x1F) <<< 15) |||
  ((funct3 &&& 0x7) <<< 12) |||
  ((rd &&& 0x1F) <<< 7) |||
  (opcode &&& 0x7F)

def encodeS (imm12 rs2 rs1 funct3 opcode : UInt32) : UInt32 :=
  (((imm12 >>> 5) &&& 0x7F) <<< 25) |||
  ((rs2 &&& 0x1F) <<< 20) |||
  ((rs1 &&& 0x1F) <<< 15) |||
  ((funct3 &&& 0x7) <<< 12) |||
  ((imm12 &&& 0x1F) <<< 7) |||
  (opcode &&& 0x7F)

def encodeB (imm13 rs2 rs1 funct3 opcode : UInt32) : UInt32 :=
  (((imm13 >>> 12) &&& 0x1) <<< 31) |||
  (((imm13 >>> 5) &&& 0x3F) <<< 25) |||
  ((rs2 &&& 0x1F) <<< 20) |||
  ((rs1 &&& 0x1F) <<< 15) |||
  ((funct3 &&& 0x7) <<< 12) |||
  (((imm13 >>> 1) &&& 0xF) <<< 8) |||
  (((imm13 >>> 11) &&& 0x1) <<< 7) |||
  (opcode &&& 0x7F)

def encodeU (immHi20 rd opcode : UInt32) : UInt32 :=
  (immHi20 &&& (0xFFFFF000 : UInt32)) |||
  ((rd &&& 0x1F) <<< 7) |||
  (opcode &&& 0x7F)

def encodeJ (imm21 rd opcode : UInt32) : UInt32 :=
  (((imm21 >>> 20) &&& 0x1) <<< 31) |||
  (((imm21 >>> 1) &&& 0x3FF) <<< 21) |||
  (((imm21 >>> 11) &&& 0x1) <<< 20) |||
  (((imm21 >>> 12) &&& 0xFF) <<< 12) |||
  ((rd &&& 0x1F) <<< 7) |||
  (opcode &&& 0x7F)

/-- Encode any RV32I instruction AST into its exact 32-bit machine word. -/
def encodeInstr : Instr → UInt32
  | .add rd rs1 rs2   => encodeR f7Base (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3AddSub (UInt32.ofNat rd) opReg
  | .sub rd rs1 rs2   => encodeR f7Alt  (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3AddSub (UInt32.ofNat rd) opReg
  | .sll rd rs1 rs2   => encodeR f7Base (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Sll    (UInt32.ofNat rd) opReg
  | .slt rd rs1 rs2   => encodeR f7Base (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Slt    (UInt32.ofNat rd) opReg
  | .sltu rd rs1 rs2  => encodeR f7Base (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Sltu   (UInt32.ofNat rd) opReg
  | .xor rd rs1 rs2   => encodeR f7Base (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Xor    (UInt32.ofNat rd) opReg
  | .srl rd rs1 rs2   => encodeR f7Base (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3SrlSra (UInt32.ofNat rd) opReg
  | .sra rd rs1 rs2   => encodeR f7Alt  (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3SrlSra (UInt32.ofNat rd) opReg
  | .or rd rs1 rs2    => encodeR f7Base (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Or     (UInt32.ofNat rd) opReg
  | .and rd rs1 rs2   => encodeR f7Base (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3And    (UInt32.ofNat rd) opReg
  | .addi rd rs1 imm  => encodeI imm (UInt32.ofNat rs1) f3AddSub (UInt32.ofNat rd) opImm
  | .slti rd rs1 imm  => encodeI imm (UInt32.ofNat rs1) f3Slt    (UInt32.ofNat rd) opImm
  | .sltiu rd rs1 imm => encodeI imm (UInt32.ofNat rs1) f3Sltu   (UInt32.ofNat rd) opImm
  | .xori rd rs1 imm  => encodeI imm (UInt32.ofNat rs1) f3Xor    (UInt32.ofNat rd) opImm
  | .ori rd rs1 imm   => encodeI imm (UInt32.ofNat rs1) f3Or     (UInt32.ofNat rd) opImm
  | .andi rd rs1 imm  => encodeI imm (UInt32.ofNat rs1) f3And    (UInt32.ofNat rd) opImm
  | .slli rd rs1 shamt => encodeR f7Base (UInt32.ofNat shamt) (UInt32.ofNat rs1) f3Sll    (UInt32.ofNat rd) opImm
  | .srli rd rs1 shamt => encodeR f7Base (UInt32.ofNat shamt) (UInt32.ofNat rs1) f3SrlSra (UInt32.ofNat rd) opImm
  | .srai rd rs1 shamt => encodeR f7Alt  (UInt32.ofNat shamt) (UInt32.ofNat rs1) f3SrlSra (UInt32.ofNat rd) opImm
  | .lb rd rs1 imm    => encodeI imm (UInt32.ofNat rs1) f3Byte   (UInt32.ofNat rd) opLoad
  | .lh rd rs1 imm    => encodeI imm (UInt32.ofNat rs1) f3Half   (UInt32.ofNat rd) opLoad
  | .lw rd rs1 imm    => encodeI imm (UInt32.ofNat rs1) f3Word   (UInt32.ofNat rd) opLoad
  | .lbu rd rs1 imm   => encodeI imm (UInt32.ofNat rs1) f3ByteU  (UInt32.ofNat rd) opLoad
  | .lhu rd rs1 imm   => encodeI imm (UInt32.ofNat rs1) f3HalfU  (UInt32.ofNat rd) opLoad
  | .jalr rd rs1 imm  => encodeI imm (UInt32.ofNat rs1) f3Jalr   (UInt32.ofNat rd) opJalr
  | .sb rs1 rs2 imm   => encodeS imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Byte opStore
  | .sh rs1 rs2 imm   => encodeS imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Half opStore
  | .sw rs1 rs2 imm   => encodeS imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Word opStore
  | .beq rs1 rs2 imm  => encodeB imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Beq  opBranch
  | .bne rs1 rs2 imm  => encodeB imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Bne  opBranch
  | .blt rs1 rs2 imm  => encodeB imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Blt  opBranch
  | .bge rs1 rs2 imm  => encodeB imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Bge  opBranch
  | .bltu rs1 rs2 imm => encodeB imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Bltu opBranch
  | .bgeu rs1 rs2 imm => encodeB imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Bgeu opBranch
  | .lui rd imm       => encodeU imm (UInt32.ofNat rd) opLui
  | .auipc rd imm     => encodeU imm (UInt32.ofNat rd) opAuipc
  | .jal rd imm       => encodeJ imm (UInt32.ofNat rd) opJal

/-- Strict RV32I 32-bit instruction word decoder for all 6 formats. Returns `none` on any illegal encoding. -/
def decodeInstr (w : UInt32) : Option Instr :=
  let opcode := w &&& 0x7F
  let rd     := ((w >>> 7) &&& 0x1F).toNat
  let funct3 := (w >>> 12) &&& 0x7
  let rs1    := ((w >>> 15) &&& 0x1F).toNat
  let rs2    := ((w >>> 20) &&& 0x1F).toNat
  let funct7 := (w >>> 25) &&& 0x7F
  let immI   := (w >>> 20) &&& 0xFFF
  let immS   := (((w >>> 25) &&& 0x7F) <<< 5) ||| ((w >>> 7) &&& 0x1F)
  let immB   :=
    (((w >>> 31) &&& 0x1) <<< 12) |||
    (((w >>> 7)  &&& 0x1) <<< 11) |||
    (((w >>> 25) &&& 0x3F) <<< 5) |||
    (((w >>> 8)  &&& 0xF) <<< 1)
  let immU   := w &&& (0xFFFFF000 : UInt32)
  let immJ   :=
    (((w >>> 31) &&& 0x1) <<< 20) |||
    (((w >>> 12) &&& 0xFF) <<< 12) |||
    (((w >>> 20) &&& 0x1) <<< 11) |||
    (((w >>> 21) &&& 0x3FF) <<< 1)
  if opcode == opReg then
    if funct3 == f3AddSub && funct7 == f7Base then some (.add rd rs1 rs2)
    else if funct3 == f3AddSub && funct7 == f7Alt then some (.sub rd rs1 rs2)
    else if funct3 == f3Sll && funct7 == f7Base then some (.sll rd rs1 rs2)
    else if funct3 == f3Slt && funct7 == f7Base then some (.slt rd rs1 rs2)
    else if funct3 == f3Sltu && funct7 == f7Base then some (.sltu rd rs1 rs2)
    else if funct3 == f3Xor && funct7 == f7Base then some (.xor rd rs1 rs2)
    else if funct3 == f3SrlSra && funct7 == f7Base then some (.srl rd rs1 rs2)
    else if funct3 == f3SrlSra && funct7 == f7Alt then some (.sra rd rs1 rs2)
    else if funct3 == f3Or && funct7 == f7Base then some (.or rd rs1 rs2)
    else if funct3 == f3And && funct7 == f7Base then some (.and rd rs1 rs2)
    else none
  else if opcode == opImm then
    if funct3 == f3AddSub then some (.addi rd rs1 immI)
    else if funct3 == f3Sll && funct7 == f7Base then some (.slli rd rs1 rs2)
    else if funct3 == f3Slt then some (.slti rd rs1 immI)
    else if funct3 == f3Sltu then some (.sltiu rd rs1 immI)
    else if funct3 == f3Xor then some (.xori rd rs1 immI)
    else if funct3 == f3SrlSra && funct7 == f7Base then some (.srli rd rs1 rs2)
    else if funct3 == f3SrlSra && funct7 == f7Alt then some (.srai rd rs1 rs2)
    else if funct3 == f3Or then some (.ori rd rs1 immI)
    else if funct3 == f3And then some (.andi rd rs1 immI)
    else none
  else if opcode == opLoad then
    if funct3 == f3Byte then some (.lb rd rs1 immI)
    else if funct3 == f3Half then some (.lh rd rs1 immI)
    else if funct3 == f3Word then some (.lw rd rs1 immI)
    else if funct3 == f3ByteU then some (.lbu rd rs1 immI)
    else if funct3 == f3HalfU then some (.lhu rd rs1 immI)
    else none
  else if opcode == opJalr then
    if funct3 == f3Jalr then some (.jalr rd rs1 immI) else none
  else if opcode == opStore then
    if funct3 == f3Byte then some (.sb rs1 rs2 immS)
    else if funct3 == f3Half then some (.sh rs1 rs2 immS)
    else if funct3 == f3Word then some (.sw rs1 rs2 immS)
    else none
  else if opcode == opBranch then
    if funct3 == f3Beq then some (.beq rs1 rs2 immB)
    else if funct3 == f3Bne then some (.bne rs1 rs2 immB)
    else if funct3 == f3Blt then some (.blt rs1 rs2 immB)
    else if funct3 == f3Bge then some (.bge rs1 rs2 immB)
    else if funct3 == f3Bltu then some (.bltu rs1 rs2 immB)
    else if funct3 == f3Bgeu then some (.bgeu rs1 rs2 immB)
    else none
  else if opcode == opLui then
    some (.lui rd immU)
  else if opcode == opAuipc then
    some (.auipc rd immU)
  else if opcode == opJal then
    some (.jal rd immJ)
  else
    none

/-- Serialize a 32-bit word into 4 little-endian bytes. -/
def wordToBytesLE (w : UInt32) : List UInt8 :=
  [ (w &&& 0xFF).toUInt8,
    ((w >>> 8) &&& 0xFF).toUInt8,
    ((w >>> 16) &&& 0xFF).toUInt8,
    ((w >>> 24) &&& 0xFF).toUInt8 ]

/-- Assemble 4 little-endian bytes into a 32-bit word. -/
def bytes4ToWordLE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

/-- Encode a list of RV32I instructions into raw little-endian machine-code bytes. -/
def encodeProgram (p : List Instr) : List UInt8 :=
  p.flatMap (fun i => wordToBytesLE (encodeInstr i))

/-- Strictly decode raw little-endian machine-code bytes into a list of RV32I instructions. -/
def decodeProgram : List UInt8 → Option (List Instr)
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: rest =>
      match decodeInstr (bytes4ToWordLE b0 b1 b2 b3), decodeProgram rest with
      | some i, some is => some (i :: is)
      | _, _ => none
  | _ => none

/-- Fetch a 4-byte aligned little-endian instruction word at byte offset `off` from `code`. -/
def fetchWordAt (code : List UInt8) (off : Nat) : Option UInt32 :=
  if off % 4 == 0 then
    match code[off]?, code[off + 1]?, code[off + 2]?, code[off + 3]? with
    | some b0, some b1, some b2, some b3 => some (bytes4ToWordLE b0 b1 b2 b3)
    | _, _, _, _ => none
  else
    none

end Magnetite.Rv32i.Encode
