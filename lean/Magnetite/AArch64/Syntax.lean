/-!
# Minimal Armv8-A A64 Instruction Subset (`Magnetite.AArch64.Syntax`)

Mirrors `crates/magnetite-v2-validator/src/aarch64_isa.rs`.
Intentionally omits logical bitmask immediates (`N:immr:imms`) so every encoding
has simple fixed bitfields and a direct bijection between AST and 32-bit word.
-/

namespace Magnetite.AArch64

abbrev Reg := Nat

def regX0  : Reg := 0
def regX1  : Reg := 1
def regX2  : Reg := 2
def regX3  : Reg := 3
def regX4  : Reg := 4
def regX5  : Reg := 5
def regX6  : Reg := 6
def regX7  : Reg := 7
def regX8  : Reg := 8
def regX9  : Reg := 9
def regX10 : Reg := 10
def regX11 : Reg := 11
def regX12 : Reg := 12
def regX13 : Reg := 13
def regX14 : Reg := 14
def regX15 : Reg := 15
def regX16 : Reg := 16
def regX17 : Reg := 17
/-- Darwin / AAPCS64 platform register — reserved and never allocated or written. -/
def regX18 : Reg := 18
def regX19 : Reg := 19
def regX20 : Reg := 20
def regX21 : Reg := 21
def regX22 : Reg := 22
def regX23 : Reg := 23
def regX24 : Reg := 24
def regX25 : Reg := 25
def regX26 : Reg := 26
def regX27 : Reg := 27
/-- Pinned callee-saved register holding linear-memory base when `memSize > 0`. -/
def regX28 : Reg := 28
def regFp  : Reg := 29
def regLr  : Reg := 30
/-- Stack pointer (`sp`) encoding in SP-using instructions (`addImm`/`subImm`/load-store base/`addExtUxtw`). -/
def regSp  : Reg := 31
/-- Zero register (`xzr`/`wzr`) encoding in ZR-using instructions (`orrReg`/`subsReg`/`csinc`/etc.). -/
def regZr  : Reg := 31

-- A64 condition codes (Armv8-A C1.2.4).
def condEq : Nat := 0x0
def condNe : Nat := 0x1
def condHs : Nat := 0x2 -- CS / unsigned >=
def condLo : Nat := 0x3 -- CC / unsigned <
def condHi : Nat := 0x8 -- unsigned >
def condLs : Nat := 0x9 -- unsigned <=
def condGe : Nat := 0xA -- signed >=
def condLt : Nat := 0xB -- signed <
def condGt : Nat := 0xC -- signed >
def condLe : Nat := 0xD -- signed <=

/-- Minimal Armv8-A A64 instruction subset used by Gate 2 translation validation. -/
inductive A64Instr where
  | movz       (sf : Bool) (rd : Reg) (imm16 : UInt16) (hw : Nat)
  | movk       (sf : Bool) (rd : Reg) (imm16 : UInt16) (hw : Nat)
  | orrReg     (sf : Bool) (rd rn rm : Reg)
  | andReg     (sf : Bool) (rd rn rm : Reg)
  | eorReg     (sf : Bool) (rd rn rm : Reg)
  | addReg     (sf : Bool) (rd rn rm : Reg)
  | subReg     (sf : Bool) (rd rn rm : Reg)
  | subsReg    (sf : Bool) (rd rn rm : Reg)
  | addExtUxtw (rd rn rm : Reg)
  | addImm     (sf : Bool) (rd rn : Reg) (imm12 : UInt16)
  | subImm     (sf : Bool) (rd rn : Reg) (imm12 : UInt16)
  | lslv       (sf : Bool) (rd rn rm : Reg)
  | lsrv       (sf : Bool) (rd rn rm : Reg)
  | asrv       (sf : Bool) (rd rn rm : Reg)
  | csinc      (sf : Bool) (rd rn rm : Reg) (cond : Nat)
  | sbfm       (sf : Bool) (rd rn : Reg) (immr imms : Nat)
  | ldrb       (rt rn : Reg)
  | ldrh       (rt rn : Reg)
  | ldrW       (rt rn : Reg)
  | ldrsbW     (rt rn : Reg)
  | ldrshW     (rt rn : Reg)
  | ldrsbX     (rt rn : Reg)
  | ldrshX     (rt rn : Reg)
  | ldrswX     (rt rn : Reg)
  | strb       (rt rn : Reg)
  | strh       (rt rn : Reg)
  | strW       (rt rn : Reg)
  | ldrXImm    (rt rn : Reg) (imm12 : UInt16)
  | strXImm    (rt rn : Reg) (imm12 : UInt16)
  | b          (imm26 : UInt32)
  | bl         (imm26 : UInt32)
  | cbz        (sf : Bool) (rt : Reg) (imm19 : UInt32)
  | cbnz       (sf : Bool) (rt : Reg) (imm19 : UInt32)
  | ret
  deriving Repr, DecidableEq

def isCalleeSavedRegA64 (r : Reg) : Bool :=
  r >= regX19 && r <= regX28

def isCallerSavedRegA64 (r : Reg) : Bool :=
  r <= regX17

/-- Sign-extend a 19-bit signed word offset to 64 bits (two's complement `UInt64`). -/
def sext19 (imm19 : UInt32) : UInt64 :=
  let m := (imm19 &&& 0x0007FFFF).toUInt64
  if (m &&& 0x00040000) != 0 then
    m ||| 0xFFFFFFFFFFF80000
  else
    m

/-- Sign-extend a 26-bit signed word offset to 64 bits (two's complement `UInt64`). -/
def sext26 (imm26 : UInt32) : UInt64 :=
  let m := (imm26 &&& 0x03FFFFFF).toUInt64
  if (m &&& 0x02000000) != 0 then
    m ||| 0xFFFFFFFFFC000000
  else
    m

end Magnetite.AArch64
