/-!
# RV32I Base Integer Instruction Set Syntax (RISC-V Unprivileged ISA v2.1 / 20191213)

Covers all six standard RV32I instruction formats (R, I, S, B, U, J), register names
for the ILP32 calling convention, canonical sign-extension helpers, and DAL-A branch
traceability records.
-/

namespace Magnetite.Rv32i

abbrev Reg := Nat

def regZero : Reg := 0
def regRa   : Reg := 1
def regSp   : Reg := 2
def regGp   : Reg := 3
def regTp   : Reg := 4
def regT0   : Reg := 5
def regA0   : Reg := 10
def regA1   : Reg := 11
def regA2   : Reg := 12
def regA3   : Reg := 13

/-- RISC-V ILP32 callee-saved integer registers (`s0..s11`). -/
def calleeSavedRegs : List Reg :=
  [8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- Base RV32I instruction AST covering all 6 instruction encoding formats (R, I, S, B, U, J). -/
inductive Instr where
  -- R-type (opcode 0x33)
  | add   (rd rs1 rs2 : Reg)
  | sub   (rd rs1 rs2 : Reg)
  | sll   (rd rs1 rs2 : Reg)
  | slt   (rd rs1 rs2 : Reg)
  | sltu  (rd rs1 rs2 : Reg)
  | xor   (rd rs1 rs2 : Reg)
  | srl   (rd rs1 rs2 : Reg)
  | sra   (rd rs1 rs2 : Reg)
  | or    (rd rs1 rs2 : Reg)
  | and   (rd rs1 rs2 : Reg)
  -- I-type ALU (opcode 0x13, canonical 12-bit imm field < 4096)
  | addi  (rd rs1 : Reg) (imm12 : UInt32)
  | slti  (rd rs1 : Reg) (imm12 : UInt32)
  | sltiu (rd rs1 : Reg) (imm12 : UInt32)
  | xori  (rd rs1 : Reg) (imm12 : UInt32)
  | ori   (rd rs1 : Reg) (imm12 : UInt32)
  | andi  (rd rs1 : Reg) (imm12 : UInt32)
  -- I-type Shift Immediate (opcode 0x13, shamt < 32)
  | slli  (rd rs1 : Reg) (shamt : Nat)
  | srli  (rd rs1 : Reg) (shamt : Nat)
  | srai  (rd rs1 : Reg) (shamt : Nat)
  -- I-type Load (opcode 0x03)
  | lb    (rd rs1 : Reg) (imm12 : UInt32)
  | lh    (rd rs1 : Reg) (imm12 : UInt32)
  | lw    (rd rs1 : Reg) (imm12 : UInt32)
  | lbu   (rd rs1 : Reg) (imm12 : UInt32)
  | lhu   (rd rs1 : Reg) (imm12 : UInt32)
  -- I-type Jump (opcode 0x67, funct3 = 0b000)
  | jalr  (rd rs1 : Reg) (imm12 : UInt32)
  -- S-type Store (opcode 0x23)
  | sb    (rs1 rs2 : Reg) (imm12 : UInt32)
  | sh    (rs1 rs2 : Reg) (imm12 : UInt32)
  | sw    (rs1 rs2 : Reg) (imm12 : UInt32)
  -- B-type Branch (opcode 0x63, canonical 13-bit even imm field < 8192)
  | beq   (rs1 rs2 : Reg) (imm13 : UInt32)
  | bne   (rs1 rs2 : Reg) (imm13 : UInt32)
  | blt   (rs1 rs2 : Reg) (imm13 : UInt32)
  | bge   (rs1 rs2 : Reg) (imm13 : UInt32)
  | bltu  (rs1 rs2 : Reg) (imm13 : UInt32)
  | bgeu  (rs1 rs2 : Reg) (imm13 : UInt32)
  -- U-type (opcode 0x37 / 0x17, lower 12 bits zero)
  | lui   (rd : Reg) (immHi20 : UInt32)
  | auipc (rd : Reg) (immHi20 : UInt32)
  -- J-type (opcode 0x6F, canonical 21-bit even imm field < 2097152)
  | jal   (rd : Reg) (imm21 : UInt32)
  deriving Repr, DecidableEq

/-- Well-formed canonical bit-field bounds for every RV32I instruction constructor. -/
def Instr.wf : Instr → Prop
  | .add rd rs1 rs2   => rd < 32 ∧ rs1 < 32 ∧ rs2 < 32
  | .sub rd rs1 rs2   => rd < 32 ∧ rs1 < 32 ∧ rs2 < 32
  | .sll rd rs1 rs2   => rd < 32 ∧ rs1 < 32 ∧ rs2 < 32
  | .slt rd rs1 rs2   => rd < 32 ∧ rs1 < 32 ∧ rs2 < 32
  | .sltu rd rs1 rs2  => rd < 32 ∧ rs1 < 32 ∧ rs2 < 32
  | .xor rd rs1 rs2   => rd < 32 ∧ rs1 < 32 ∧ rs2 < 32
  | .srl rd rs1 rs2   => rd < 32 ∧ rs1 < 32 ∧ rs2 < 32
  | .sra rd rs1 rs2   => rd < 32 ∧ rs1 < 32 ∧ rs2 < 32
  | .or rd rs1 rs2    => rd < 32 ∧ rs1 < 32 ∧ rs2 < 32
  | .and rd rs1 rs2   => rd < 32 ∧ rs1 < 32 ∧ rs2 < 32
  | .addi rd rs1 imm  => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .slti rd rs1 imm  => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .sltiu rd rs1 imm => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .xori rd rs1 imm  => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .ori rd rs1 imm   => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .andi rd rs1 imm  => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .slli rd rs1 shamt => rd < 32 ∧ rs1 < 32 ∧ shamt < 32
  | .srli rd rs1 shamt => rd < 32 ∧ rs1 < 32 ∧ shamt < 32
  | .srai rd rs1 shamt => rd < 32 ∧ rs1 < 32 ∧ shamt < 32
  | .lb rd rs1 imm    => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .lh rd rs1 imm    => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .lw rd rs1 imm    => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .lbu rd rs1 imm   => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .lhu rd rs1 imm   => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .jalr rd rs1 imm  => rd < 32 ∧ rs1 < 32 ∧ imm.toNat < 4096
  | .sb rs1 rs2 imm   => rs1 < 32 ∧ rs2 < 32 ∧ imm.toNat < 4096
  | .sh rs1 rs2 imm   => rs1 < 32 ∧ rs2 < 32 ∧ imm.toNat < 4096
  | .sw rs1 rs2 imm   => rs1 < 32 ∧ rs2 < 32 ∧ imm.toNat < 4096
  | .beq rs1 rs2 imm  => rs1 < 32 ∧ rs2 < 32 ∧ imm.toNat < 8192 ∧ imm.toNat % 2 = 0
  | .bne rs1 rs2 imm  => rs1 < 32 ∧ rs2 < 32 ∧ imm.toNat < 8192 ∧ imm.toNat % 2 = 0
  | .blt rs1 rs2 imm  => rs1 < 32 ∧ rs2 < 32 ∧ imm.toNat < 8192 ∧ imm.toNat % 2 = 0
  | .bge rs1 rs2 imm  => rs1 < 32 ∧ rs2 < 32 ∧ imm.toNat < 8192 ∧ imm.toNat % 2 = 0
  | .bltu rs1 rs2 imm => rs1 < 32 ∧ rs2 < 32 ∧ imm.toNat < 8192 ∧ imm.toNat % 2 = 0
  | .bgeu rs1 rs2 imm => rs1 < 32 ∧ rs2 < 32 ∧ imm.toNat < 8192 ∧ imm.toNat % 2 = 0
  | .lui rd imm       => rd < 32 ∧ imm.toNat % 4096 = 0
  | .auipc rd imm     => rd < 32 ∧ imm.toNat % 4096 = 0
  | .jal rd imm       => rd < 32 ∧ imm.toNat < 2097152 ∧ imm.toNat % 2 = 0

/-- Sign-extend a 12-bit immediate field (bits `[11:0]`) to 32 bits. -/
def sext12 (imm12 : UInt32) : UInt32 :=
  if (imm12 &&& 0x800) != 0 then
    (imm12 &&& 0xFFF) ||| 0xFFFFF000
  else
    imm12 &&& 0xFFF

/-- Sign-extend a 13-bit branch immediate field (bits `[12:0]`, bit 0 = 0) to 32 bits. -/
def sext13 (imm13 : UInt32) : UInt32 :=
  if (imm13 &&& 0x1000) != 0 then
    (imm13 &&& 0x1FFF) ||| 0xFFFFE000
  else
    imm13 &&& 0x1FFF

/-- Sign-extend a 21-bit jump immediate field (bits `[20:0]`, bit 0 = 0) to 32 bits. -/
def sext21 (imm21 : UInt32) : UInt32 :=
  if (imm21 &&& 0x100000) != 0 then
    (imm21 &&& 0x1FFFFF) ||| 0xFFE00000
  else
    imm21 &&& 0x1FFFFF

/-- Branch traceability record mapping an `Expr.ifElse` node to its emitted `beq` PC offset. -/
structure BranchTraceEntry where
  ifIndex      : Nat
  beqPcOffset  : Nat
  elsePcOffset : Nat
  joinPcOffset : Nat
  deriving Repr, DecidableEq

end Magnetite.Rv32i
