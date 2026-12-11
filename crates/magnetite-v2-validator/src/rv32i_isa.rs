use alloc::vec::Vec;

pub const REG_ZERO: u8 = 0;
pub const REG_RA: u8 = 1;
pub const REG_SP: u8 = 2;
pub const REG_GP: u8 = 3;
pub const REG_TP: u8 = 4;
pub const REG_T0: u8 = 5;
pub const REG_T1: u8 = 6;
pub const REG_T2: u8 = 7;
pub const REG_S0: u8 = 8;
pub const REG_S1: u8 = 9;
pub const REG_A0: u8 = 10;
pub const REG_A1: u8 = 11;
pub const REG_A2: u8 = 12;
pub const REG_A3: u8 = 13;
pub const REG_A4: u8 = 14;
pub const REG_A5: u8 = 15;
pub const REG_A6: u8 = 16;
pub const REG_A7: u8 = 17;
pub const REG_S2: u8 = 18;
pub const REG_S3: u8 = 19;
pub const REG_S4: u8 = 20;
pub const REG_S5: u8 = 21;
pub const REG_S6: u8 = 22;
pub const REG_S7: u8 = 23;
pub const REG_S8: u8 = 24;
pub const REG_S9: u8 = 25;
pub const REG_S10: u8 = 26;
pub const REG_S11: u8 = 27;
pub const REG_T3: u8 = 28;
pub const REG_T4: u8 = 29;
pub const REG_T5: u8 = 30;
pub const REG_T6: u8 = 31;

/// Base RV32I computational & memory instruction set (all 6 formats R/I/S/B/U/J).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rv32iInstr {
    // R-type (opcode 0x33)
    Add { rd: u8, rs1: u8, rs2: u8 },
    Sub { rd: u8, rs1: u8, rs2: u8 },
    Sll { rd: u8, rs1: u8, rs2: u8 },
    Slt { rd: u8, rs1: u8, rs2: u8 },
    Sltu { rd: u8, rs1: u8, rs2: u8 },
    Xor { rd: u8, rs1: u8, rs2: u8 },
    Srl { rd: u8, rs1: u8, rs2: u8 },
    Sra { rd: u8, rs1: u8, rs2: u8 },
    Or { rd: u8, rs1: u8, rs2: u8 },
    And { rd: u8, rs1: u8, rs2: u8 },
    // I-type ALU (opcode 0x13, canonical 12-bit imm < 4096)
    Addi { rd: u8, rs1: u8, imm12: u32 },
    Slti { rd: u8, rs1: u8, imm12: u32 },
    Sltiu { rd: u8, rs1: u8, imm12: u32 },
    Xori { rd: u8, rs1: u8, imm12: u32 },
    Ori { rd: u8, rs1: u8, imm12: u32 },
    Andi { rd: u8, rs1: u8, imm12: u32 },
    // I-type Shift Immediate (opcode 0x13, shamt < 32)
    Slli { rd: u8, rs1: u8, shamt: u8 },
    Srli { rd: u8, rs1: u8, shamt: u8 },
    Srai { rd: u8, rs1: u8, shamt: u8 },
    // I-type Load (opcode 0x03)
    Lb { rd: u8, rs1: u8, imm12: u32 },
    Lh { rd: u8, rs1: u8, imm12: u32 },
    Lw { rd: u8, rs1: u8, imm12: u32 },
    Lbu { rd: u8, rs1: u8, imm12: u32 },
    Lhu { rd: u8, rs1: u8, imm12: u32 },
    // I-type Jump (opcode 0x67)
    Jalr { rd: u8, rs1: u8, imm12: u32 },
    // S-type Store (opcode 0x23)
    Sb { rs1: u8, rs2: u8, imm12: u32 },
    Sh { rs1: u8, rs2: u8, imm12: u32 },
    Sw { rs1: u8, rs2: u8, imm12: u32 },
    // B-type Branch (opcode 0x63, canonical 13-bit even imm < 8192)
    Beq { rs1: u8, rs2: u8, imm13: u32 },
    Bne { rs1: u8, rs2: u8, imm13: u32 },
    Blt { rs1: u8, rs2: u8, imm13: u32 },
    Bge { rs1: u8, rs2: u8, imm13: u32 },
    Bltu { rs1: u8, rs2: u8, imm13: u32 },
    Bgeu { rs1: u8, rs2: u8, imm13: u32 },
    // U-type (opcode 0x37 / 0x17, lower 12 bits zero)
    Lui { rd: u8, imm_hi20: u32 },
    Auipc { rd: u8, imm_hi20: u32 },
    // J-type (opcode 0x6F, canonical 21-bit even imm < 2097152)
    Jal { rd: u8, imm21: u32 },
}

pub fn is_callee_saved_reg(r: u8) -> bool {
    r == REG_S0
        || r == REG_S1
        || (r >= REG_S2 && r <= REG_S11)
}

pub fn is_caller_saved_reg(r: u8) -> bool {
    r == REG_RA
        || (r >= REG_T0 && r <= REG_T2)
        || (r >= REG_A0 && r <= REG_A7)
        || (r >= REG_T3 && r <= REG_T6)
}

/// Sign-extend 12-bit immediate to 32 bits.
pub fn sext12(imm12: u32) -> u32 {
    if (imm12 & 0x800) != 0 {
        (imm12 & 0xFFF) | 0xFFFF_F000
    } else {
        imm12 & 0xFFF
    }
}

/// Sign-extend 13-bit branch immediate to 32 bits.
pub fn sext13(imm13: u32) -> u32 {
    if (imm13 & 0x1000) != 0 {
        (imm13 & 0x1FFF) | 0xFFFF_E000
    } else {
        imm13 & 0x1FFF
    }
}

/// Sign-extend 21-bit jump immediate to 32 bits.
pub fn sext21(imm21: u32) -> u32 {
    if (imm21 & 0x10_0000) != 0 {
        (imm21 & 0x1F_FFFF) | 0xFFE0_0000
    } else {
        imm21 & 0x1F_FFFF
    }
}

fn encode_r(funct7: u32, rs2: u8, rs1: u8, funct3: u32, rd: u8, opcode: u32) -> u32 {
    ((funct7 & 0x7F) << 25)
        | (((rs2 as u32) & 0x1F) << 20)
        | (((rs1 as u32) & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | (((rd as u32) & 0x1F) << 7)
        | (opcode & 0x7F)
}

fn encode_i(imm12: u32, rs1: u8, funct3: u32, rd: u8, opcode: u32) -> u32 {
    ((imm12 & 0xFFF) << 20)
        | (((rs1 as u32) & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | (((rd as u32) & 0x1F) << 7)
        | (opcode & 0x7F)
}

fn encode_s(imm12: u32, rs2: u8, rs1: u8, funct3: u32, opcode: u32) -> u32 {
    let imm_hi = (imm12 >> 5) & 0x7F;
    let imm_lo = imm12 & 0x1F;
    (imm_hi << 25)
        | (((rs2 as u32) & 0x1F) << 20)
        | (((rs1 as u32) & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | (imm_lo << 7)
        | (opcode & 0x7F)
}

fn encode_b(imm13: u32, rs2: u8, rs1: u8, funct3: u32, opcode: u32) -> u32 {
    let b12 = (imm13 >> 12) & 0x1;
    let b11 = (imm13 >> 11) & 0x1;
    let b10_5 = (imm13 >> 5) & 0x3F;
    let b4_1 = (imm13 >> 1) & 0xF;
    (b12 << 31)
        | (b10_5 << 25)
        | (((rs2 as u32) & 0x1F) << 20)
        | (((rs1 as u32) & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | (opcode & 0x7F)
}

fn encode_u(imm_hi20: u32, rd: u8, opcode: u32) -> u32 {
    (imm_hi20 & 0xFFFF_F000) | (((rd as u32) & 0x1F) << 7) | (opcode & 0x7F)
}

fn encode_j(imm21: u32, rd: u8, opcode: u32) -> u32 {
    let b20 = (imm21 >> 20) & 0x1;
    let b19_12 = (imm21 >> 12) & 0xFF;
    let b11 = (imm21 >> 11) & 0x1;
    let b10_1 = (imm21 >> 1) & 0x3FF;
    (b20 << 31)
        | (b10_1 << 21)
        | (b11 << 20)
        | (b19_12 << 12)
        | (((rd as u32) & 0x1F) << 7)
        | (opcode & 0x7F)
}

/// Encode a canonical RV32I instruction into its 32-bit machine word.
pub fn encode_instr(instr: Rv32iInstr) -> u32 {
    match instr {
        Rv32iInstr::Add { rd, rs1, rs2 } => encode_r(0x00, rs2, rs1, 0, rd, 0x33),
        Rv32iInstr::Sub { rd, rs1, rs2 } => encode_r(0x20, rs2, rs1, 0, rd, 0x33),
        Rv32iInstr::Sll { rd, rs1, rs2 } => encode_r(0x00, rs2, rs1, 1, rd, 0x33),
        Rv32iInstr::Slt { rd, rs1, rs2 } => encode_r(0x00, rs2, rs1, 2, rd, 0x33),
        Rv32iInstr::Sltu { rd, rs1, rs2 } => encode_r(0x00, rs2, rs1, 3, rd, 0x33),
        Rv32iInstr::Xor { rd, rs1, rs2 } => encode_r(0x00, rs2, rs1, 4, rd, 0x33),
        Rv32iInstr::Srl { rd, rs1, rs2 } => encode_r(0x00, rs2, rs1, 5, rd, 0x33),
        Rv32iInstr::Sra { rd, rs1, rs2 } => encode_r(0x20, rs2, rs1, 5, rd, 0x33),
        Rv32iInstr::Or { rd, rs1, rs2 } => encode_r(0x00, rs2, rs1, 6, rd, 0x33),
        Rv32iInstr::And { rd, rs1, rs2 } => encode_r(0x00, rs2, rs1, 7, rd, 0x33),

        Rv32iInstr::Addi { rd, rs1, imm12 } => encode_i(imm12, rs1, 0, rd, 0x13),
        Rv32iInstr::Slti { rd, rs1, imm12 } => encode_i(imm12, rs1, 2, rd, 0x13),
        Rv32iInstr::Sltiu { rd, rs1, imm12 } => encode_i(imm12, rs1, 3, rd, 0x13),
        Rv32iInstr::Xori { rd, rs1, imm12 } => encode_i(imm12, rs1, 4, rd, 0x13),
        Rv32iInstr::Ori { rd, rs1, imm12 } => encode_i(imm12, rs1, 6, rd, 0x13),
        Rv32iInstr::Andi { rd, rs1, imm12 } => encode_i(imm12, rs1, 7, rd, 0x13),

        Rv32iInstr::Slli { rd, rs1, shamt } => encode_i((shamt as u32) & 0x1F, rs1, 1, rd, 0x13),
        Rv32iInstr::Srli { rd, rs1, shamt } => encode_i((shamt as u32) & 0x1F, rs1, 5, rd, 0x13),
        Rv32iInstr::Srai { rd, rs1, shamt } => {
            encode_i(0x400 | ((shamt as u32) & 0x1F), rs1, 5, rd, 0x13)
        }

        Rv32iInstr::Lb { rd, rs1, imm12 } => encode_i(imm12, rs1, 0, rd, 0x03),
        Rv32iInstr::Lh { rd, rs1, imm12 } => encode_i(imm12, rs1, 1, rd, 0x03),
        Rv32iInstr::Lw { rd, rs1, imm12 } => encode_i(imm12, rs1, 2, rd, 0x03),
        Rv32iInstr::Lbu { rd, rs1, imm12 } => encode_i(imm12, rs1, 4, rd, 0x03),
        Rv32iInstr::Lhu { rd, rs1, imm12 } => encode_i(imm12, rs1, 5, rd, 0x03),

        Rv32iInstr::Jalr { rd, rs1, imm12 } => encode_i(imm12, rs1, 0, rd, 0x67),

        Rv32iInstr::Sb { rs1, rs2, imm12 } => encode_s(imm12, rs2, rs1, 0, 0x23),
        Rv32iInstr::Sh { rs1, rs2, imm12 } => encode_s(imm12, rs2, rs1, 1, 0x23),
        Rv32iInstr::Sw { rs1, rs2, imm12 } => encode_s(imm12, rs2, rs1, 2, 0x23),

        Rv32iInstr::Beq { rs1, rs2, imm13 } => encode_b(imm13, rs2, rs1, 0, 0x63),
        Rv32iInstr::Bne { rs1, rs2, imm13 } => encode_b(imm13, rs2, rs1, 1, 0x63),
        Rv32iInstr::Blt { rs1, rs2, imm13 } => encode_b(imm13, rs2, rs1, 4, 0x63),
        Rv32iInstr::Bge { rs1, rs2, imm13 } => encode_b(imm13, rs2, rs1, 5, 0x63),
        Rv32iInstr::Bltu { rs1, rs2, imm13 } => encode_b(imm13, rs2, rs1, 6, 0x63),
        Rv32iInstr::Bgeu { rs1, rs2, imm13 } => encode_b(imm13, rs2, rs1, 7, 0x63),

        Rv32iInstr::Lui { rd, imm_hi20 } => encode_u(imm_hi20, rd, 0x37),
        Rv32iInstr::Auipc { rd, imm_hi20 } => encode_u(imm_hi20, rd, 0x17),
        Rv32iInstr::Jal { rd, imm21 } => encode_j(imm21, rd, 0x6F),
    }
}

fn decode_op_r(funct3: u32, funct7: u32, rd: u8, rs1: u8, rs2: u8) -> Option<Rv32iInstr> {
    match funct3 {
        0 => match funct7 {
            0x00 => Some(Rv32iInstr::Add { rd, rs1, rs2 }),
            0x20 => Some(Rv32iInstr::Sub { rd, rs1, rs2 }),
            _ => None,
        },
        1 => {
            if funct7 == 0x00 {
                Some(Rv32iInstr::Sll { rd, rs1, rs2 })
            } else {
                None
            }
        }
        2 => {
            if funct7 == 0x00 {
                Some(Rv32iInstr::Slt { rd, rs1, rs2 })
            } else {
                None
            }
        }
        3 => {
            if funct7 == 0x00 {
                Some(Rv32iInstr::Sltu { rd, rs1, rs2 })
            } else {
                None
            }
        }
        4 => {
            if funct7 == 0x00 {
                Some(Rv32iInstr::Xor { rd, rs1, rs2 })
            } else {
                None
            }
        }
        5 => match funct7 {
            0x00 => Some(Rv32iInstr::Srl { rd, rs1, rs2 }),
            0x20 => Some(Rv32iInstr::Sra { rd, rs1, rs2 }),
            _ => None,
        },
        6 => {
            if funct7 == 0x00 {
                Some(Rv32iInstr::Or { rd, rs1, rs2 })
            } else {
                None
            }
        }
        7 => {
            if funct7 == 0x00 {
                Some(Rv32iInstr::And { rd, rs1, rs2 })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn decode_op_imm(funct3: u32, funct7: u32, rd: u8, rs1: u8, rs2: u8, imm_i: u32) -> Option<Rv32iInstr> {
    match funct3 {
        0 => Some(Rv32iInstr::Addi { rd, rs1, imm12: imm_i }),
        1 => {
            if funct7 == 0x00 {
                Some(Rv32iInstr::Slli { rd, rs1, shamt: rs2 })
            } else {
                None
            }
        }
        2 => Some(Rv32iInstr::Slti { rd, rs1, imm12: imm_i }),
        3 => Some(Rv32iInstr::Sltiu { rd, rs1, imm12: imm_i }),
        4 => Some(Rv32iInstr::Xori { rd, rs1, imm12: imm_i }),
        5 => match funct7 {
            0x00 => Some(Rv32iInstr::Srli { rd, rs1, shamt: rs2 }),
            0x20 => Some(Rv32iInstr::Srai { rd, rs1, shamt: rs2 }),
            _ => None,
        },
        6 => Some(Rv32iInstr::Ori { rd, rs1, imm12: imm_i }),
        7 => Some(Rv32iInstr::Andi { rd, rs1, imm12: imm_i }),
        _ => None,
    }
}

fn decode_op_load(funct3: u32, rd: u8, rs1: u8, imm_i: u32) -> Option<Rv32iInstr> {
    match funct3 {
        0 => Some(Rv32iInstr::Lb { rd, rs1, imm12: imm_i }),
        1 => Some(Rv32iInstr::Lh { rd, rs1, imm12: imm_i }),
        2 => Some(Rv32iInstr::Lw { rd, rs1, imm12: imm_i }),
        4 => Some(Rv32iInstr::Lbu { rd, rs1, imm12: imm_i }),
        5 => Some(Rv32iInstr::Lhu { rd, rs1, imm12: imm_i }),
        _ => None,
    }
}

fn decode_op_store(funct3: u32, rs1: u8, rs2: u8, imm_s: u32) -> Option<Rv32iInstr> {
    match funct3 {
        0 => Some(Rv32iInstr::Sb { rs1, rs2, imm12: imm_s }),
        1 => Some(Rv32iInstr::Sh { rs1, rs2, imm12: imm_s }),
        2 => Some(Rv32iInstr::Sw { rs1, rs2, imm12: imm_s }),
        _ => None,
    }
}

fn decode_op_branch(funct3: u32, rs1: u8, rs2: u8, imm_b: u32) -> Option<Rv32iInstr> {
    match funct3 {
        0 => Some(Rv32iInstr::Beq { rs1, rs2, imm13: imm_b }),
        1 => Some(Rv32iInstr::Bne { rs1, rs2, imm13: imm_b }),
        4 => Some(Rv32iInstr::Blt { rs1, rs2, imm13: imm_b }),
        5 => Some(Rv32iInstr::Bge { rs1, rs2, imm13: imm_b }),
        6 => Some(Rv32iInstr::Bltu { rs1, rs2, imm13: imm_b }),
        7 => Some(Rv32iInstr::Bgeu { rs1, rs2, imm13: imm_b }),
        _ => None,
    }
}

/// Decode a 32-bit little-endian RV32I instruction word into its canonical AST.
pub fn decode_instr_word(w: u32) -> Option<Rv32iInstr> {
    let opcode = w & 0x7F;
    let rd = ((w >> 7) & 0x1F) as u8;
    let funct3 = (w >> 12) & 0x7;
    let rs1 = ((w >> 15) & 0x1F) as u8;
    let rs2 = ((w >> 20) & 0x1F) as u8;
    let funct7 = (w >> 25) & 0x7F;
    let imm_i = (w >> 20) & 0xFFF;
    let imm_s = (((w >> 25) & 0x7F) << 5) | ((w >> 7) & 0x1F);
    let imm_b = (((w >> 31) & 0x1) << 12)
        | (((w >> 7) & 0x1) << 11)
        | (((w >> 25) & 0x3F) << 5)
        | (((w >> 8) & 0xF) << 1);
    let imm_u = w & 0xFFFF_F000;
    let imm_j = (((w >> 31) & 0x1) << 20)
        | (((w >> 12) & 0xFF) << 12)
        | (((w >> 20) & 0x1) << 11)
        | (((w >> 21) & 0x3FF) << 1);

    match opcode {
        0x33 => decode_op_r(funct3, funct7, rd, rs1, rs2),
        0x13 => decode_op_imm(funct3, funct7, rd, rs1, rs2, imm_i),
        0x03 => decode_op_load(funct3, rd, rs1, imm_i),
        0x67 => {
            if funct3 == 0 {
                Some(Rv32iInstr::Jalr { rd, rs1, imm12: imm_i })
            } else {
                None
            }
        }
        0x23 => decode_op_store(funct3, rs1, rs2, imm_s),
        0x63 => decode_op_branch(funct3, rs1, rs2, imm_b),
        0x37 => Some(Rv32iInstr::Lui { rd, imm_hi20: imm_u }),
        0x17 => Some(Rv32iInstr::Auipc { rd, imm_hi20: imm_u }),
        0x6F => Some(Rv32iInstr::Jal { rd, imm21: imm_j }),
        _ => None,
    }
}

fn decode_code_bytes_at(bytes: &[u8], off: usize, mut out: Vec<Rv32iInstr>) -> Option<Vec<Rv32iInstr>> {
    if off >= bytes.len() {
        Some(out)
    } else if bytes.len() - off < 4 {
        None
    } else {
        let w = (bytes[off] as u32)
            | ((bytes[off + 1] as u32) << 8)
            | ((bytes[off + 2] as u32) << 16)
            | ((bytes[off + 3] as u32) << 24);
        let instr = match decode_instr_word(w) {
            Some(ins) => ins,
            None => return None,
        };
        out.push(instr);
        decode_code_bytes_at(bytes, off + 4, out)
    }
}

/// If `instr` is an unconditional jump `jal x0, imm21`, returns `Some(imm21)`.
pub fn as_jal_zero_imm(instr: Rv32iInstr) -> Option<u32> {
    match instr {
        Rv32iInstr::Jal { rd, imm21 } => {
            if rd == REG_ZERO {
                Some(imm21)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// If `instr` is `beq r, x0, imm13` (returns `Some((false, r, imm13))`) or
/// `bne r, x0, imm13` (returns `Some((true, r, imm13))`), checking either operand order.
pub fn as_branch_zero(instr: Rv32iInstr) -> Option<(bool, u8, u32)> {
    match instr {
        Rv32iInstr::Beq { rs1, rs2, imm13 } => {
            if rs2 == REG_ZERO {
                Some((false, rs1, imm13))
            } else if rs1 == REG_ZERO {
                Some((false, rs2, imm13))
            } else {
                None
            }
        }
        Rv32iInstr::Bne { rs1, rs2, imm13 } => {
            if rs2 == REG_ZERO {
                Some((true, rs1, imm13))
            } else if rs1 == REG_ZERO {
                Some((true, rs2, imm13))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Decode a raw RV32I `.text` byte slice directly into a sequence of canonical instructions.
pub fn decode_code_bytes(bytes: &[u8]) -> Option<Vec<Rv32iInstr>> {
    if bytes.is_empty() || (bytes.len() % 4) != 0 {
        None
    } else {
        decode_code_bytes_at(bytes, 0, Vec::new())
    }
}
