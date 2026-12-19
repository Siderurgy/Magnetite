use alloc::vec::Vec;

pub const REG_X0: u8 = 0;
pub const REG_X1: u8 = 1;
pub const REG_X2: u8 = 2;
pub const REG_X3: u8 = 3;
pub const REG_X4: u8 = 4;
pub const REG_X5: u8 = 5;
pub const REG_X6: u8 = 6;
pub const REG_X7: u8 = 7;
pub const REG_X8: u8 = 8;
pub const REG_X9: u8 = 9;
pub const REG_X10: u8 = 10;
pub const REG_X11: u8 = 11;
pub const REG_X12: u8 = 12;
pub const REG_X13: u8 = 13;
pub const REG_X14: u8 = 14;
pub const REG_X15: u8 = 15;
pub const REG_X16: u8 = 16;
pub const REG_X17: u8 = 17;
/// Darwin / AAPCS64 platform register — reserved and never allocated or written.
pub const REG_X18: u8 = 18;
pub const REG_X19: u8 = 19;
pub const REG_X20: u8 = 20;
pub const REG_X21: u8 = 21;
pub const REG_X22: u8 = 22;
pub const REG_X23: u8 = 23;
pub const REG_X24: u8 = 24;
pub const REG_X25: u8 = 25;
pub const REG_X26: u8 = 26;
pub const REG_X27: u8 = 27;
/// Pinned callee-saved register holding linear-memory base when `mem_size > 0`.
pub const REG_X28: u8 = 28;
pub const REG_FP: u8 = 29;
pub const REG_LR: u8 = 30;
/// Stack pointer (`sp`) encoding in SP-using instructions (`AddImm`/`SubImm`/load-store base/`AddExtUxtw`).
pub const REG_SP: u8 = 31;
/// Zero register (`xzr`/`wzr`) encoding in ZR-using instructions (`OrrReg`/`SubsReg`/`Csinc`/etc.).
pub const REG_ZR: u8 = 31;

// A64 condition codes (Armv8-A C1.2.4).
pub const COND_EQ: u8 = 0x0;
pub const COND_NE: u8 = 0x1;
pub const COND_HS: u8 = 0x2; // CS / unsigned >=
pub const COND_LO: u8 = 0x3; // CC / unsigned <
pub const COND_HI: u8 = 0x8; // unsigned >
pub const COND_LS: u8 = 0x9; // unsigned <=
pub const COND_GE: u8 = 0xA; // signed >=
pub const COND_LT: u8 = 0xB; // signed <
pub const COND_GT: u8 = 0xC; // signed >
pub const COND_LE: u8 = 0xD; // signed <=

/// Minimal Armv8-A A64 instruction subset used by Gate 2 translation validation.
///
/// Intentionally omits logical bitmask immediates (`N:immr:imms`) so every encoding
/// has simple fixed bitfields and a trivial bijection between AST and 32-bit word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum A64Instr {
    // Move wide (constants)
    Movz {
        sf: bool,
        rd: u8,
        imm16: u16,
        hw: u8,
    },
    Movk {
        sf: bool,
        rd: u8,
        imm16: u16,
        hw: u8,
    },
    // Logical / move shifted-register forms restricted to shift=0, N=0, imm6=0
    OrrReg {
        sf: bool,
        rd: u8,
        rn: u8,
        rm: u8,
    },
    AndReg {
        sf: bool,
        rd: u8,
        rn: u8,
        rm: u8,
    },
    EorReg {
        sf: bool,
        rd: u8,
        rn: u8,
        rm: u8,
    },
    // Add / Sub shifted-register forms restricted to shift=0, imm6=0
    AddReg {
        sf: bool,
        rd: u8,
        rn: u8,
        rm: u8,
    },
    SubReg {
        sf: bool,
        rd: u8,
        rn: u8,
        rm: u8,
    },
    SubsReg {
        sf: bool,
        rd: u8,
        rn: u8,
        rm: u8,
    },
    // Add extended register: `add xd, xn, wm, uxtw` (for linear-memory `mem_base + u32 offset`)
    AddExtUxtw {
        rd: u8,
        rn: u8,
        rm: u8,
    },
    // Add / Sub immediate (`sh = 0`)
    AddImm {
        sf: bool,
        rd: u8,
        rn: u8,
        imm12: u16,
    },
    SubImm {
        sf: bool,
        rd: u8,
        rn: u8,
        imm12: u16,
    },
    // Variable shifts (`data-processing (2 source)`)
    Lslv {
        sf: bool,
        rd: u8,
        rn: u8,
        rm: u8,
    },
    Lsrv {
        sf: bool,
        rd: u8,
        rn: u8,
        rm: u8,
    },
    Asrv {
        sf: bool,
        rd: u8,
        rn: u8,
        rm: u8,
    },
    // Conditional select increment (`cset` uses `rn = rm = 31` with inverted condition)
    Csinc {
        sf: bool,
        rd: u8,
        rn: u8,
        rm: u8,
        cond: u8,
    },
    // Signed bitfield move restricted to `sxtb`/`sxth`/`sxtw` (`immr = 0`, `N = sf`)
    Sbfm {
        sf: bool,
        rd: u8,
        rn: u8,
        immr: u8,
        imms: u8,
    },
    // Linear-memory unsigned-offset loads/stores with `imm12 = 0` (`[rn, #0]`)
    Ldrb {
        rt: u8,
        rn: u8,
    },
    Ldrh {
        rt: u8,
        rn: u8,
    },
    LdrW {
        rt: u8,
        rn: u8,
    },
    LdrsbW {
        rt: u8,
        rn: u8,
    },
    LdrshW {
        rt: u8,
        rn: u8,
    },
    LdrsbX {
        rt: u8,
        rn: u8,
    },
    LdrshX {
        rt: u8,
        rn: u8,
    },
    LdrswX {
        rt: u8,
        rn: u8,
    },
    Strb {
        rt: u8,
        rn: u8,
    },
    Strh {
        rt: u8,
        rn: u8,
    },
    StrW {
        rt: u8,
        rn: u8,
    },
    // 64-bit unsigned-offset loads/stores scaled by 8 (stack frame, spills, args, linear-memory DWord)
    LdrXImm {
        rt: u8,
        rn: u8,
        imm12: u16,
    },
    StrXImm {
        rt: u8,
        rn: u8,
        imm12: u16,
    },
    // Branches / calls / return
    B {
        imm26: u32,
    },
    Bl {
        imm26: u32,
    },
    Cbz {
        sf: bool,
        rt: u8,
        imm19: u32,
    },
    Cbnz {
        sf: bool,
        rt: u8,
        imm19: u32,
    },
    Ret,
}

pub fn is_callee_saved_reg_a64(r: u8) -> bool {
    r >= REG_X19 && r <= REG_X28
}

pub fn is_caller_saved_reg_a64(r: u8) -> bool {
    r <= REG_X17
}

/// Sign-extend a 19-bit signed word offset to 64 bits (two's complement `u64`).
pub fn sext19(imm19: u32) -> u64 {
    let m = (imm19 & 0x0007_FFFF) as u64;
    if (m & 0x0004_0000) != 0 {
        m | 0xFFFF_FFFF_FFF8_0000u64
    } else {
        m
    }
}

/// Sign-extend a 26-bit signed word offset to 64 bits (two's complement `u64`).
pub fn sext26(imm26: u32) -> u64 {
    let m = (imm26 & 0x03FF_FFFF) as u64;
    if (m & 0x0200_0000) != 0 {
        m | 0xFFFF_FFFF_FC00_0000u64
    } else {
        m
    }
}

fn sf_bit(sf: bool) -> u32 {
    if sf {
        0x8000_0000
    } else {
        0
    }
}

fn sbfm_valid(sf: bool, immr: u8, imms: u8) -> bool {
    if immr != 0 {
        false
    } else if sf {
        imms == 7 || imms == 15 || imms == 31
    } else {
        imms == 7 || imms == 15
    }
}

/// Encode a canonical A64 instruction into its 32-bit machine word.
pub fn encode_a64_instr(instr: A64Instr) -> u32 {
    match instr {
        A64Instr::Movz { sf, rd, imm16, hw } => {
            sf_bit(sf)
                | 0x5280_0000
                | (((hw as u32) & 0x3) << 21)
                | ((imm16 as u32) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::Movk { sf, rd, imm16, hw } => {
            sf_bit(sf)
                | 0x7280_0000
                | (((hw as u32) & 0x3) << 21)
                | ((imm16 as u32) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::OrrReg { sf, rd, rn, rm } => {
            sf_bit(sf)
                | 0x2A00_0000
                | (((rm as u32) & 0x1F) << 16)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::AndReg { sf, rd, rn, rm } => {
            sf_bit(sf)
                | 0x0A00_0000
                | (((rm as u32) & 0x1F) << 16)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::EorReg { sf, rd, rn, rm } => {
            sf_bit(sf)
                | 0x4A00_0000
                | (((rm as u32) & 0x1F) << 16)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::AddReg { sf, rd, rn, rm } => {
            sf_bit(sf)
                | 0x0B00_0000
                | (((rm as u32) & 0x1F) << 16)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::SubReg { sf, rd, rn, rm } => {
            sf_bit(sf)
                | 0x4B00_0000
                | (((rm as u32) & 0x1F) << 16)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::SubsReg { sf, rd, rn, rm } => {
            sf_bit(sf)
                | 0x6B00_0000
                | (((rm as u32) & 0x1F) << 16)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::AddExtUxtw { rd, rn, rm } => {
            0x8B20_4000
                | (((rm as u32) & 0x1F) << 16)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::AddImm { sf, rd, rn, imm12 } => {
            sf_bit(sf)
                | 0x1100_0000
                | (((imm12 as u32) & 0xFFF) << 10)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::SubImm { sf, rd, rn, imm12 } => {
            sf_bit(sf)
                | 0x5100_0000
                | (((imm12 as u32) & 0xFFF) << 10)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::Lslv { sf, rd, rn, rm } => {
            sf_bit(sf)
                | 0x1AC0_2000
                | (((rm as u32) & 0x1F) << 16)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::Lsrv { sf, rd, rn, rm } => {
            sf_bit(sf)
                | 0x1AC0_2400
                | (((rm as u32) & 0x1F) << 16)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::Asrv { sf, rd, rn, rm } => {
            sf_bit(sf)
                | 0x1AC0_2800
                | (((rm as u32) & 0x1F) << 16)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::Csinc {
            sf,
            rd,
            rn,
            rm,
            cond,
        } => {
            sf_bit(sf)
                | 0x1A80_0400
                | (((rm as u32) & 0x1F) << 16)
                | (((cond as u32) & 0xF) << 12)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::Sbfm {
            sf,
            rd,
            rn,
            immr,
            imms,
        } => {
            let n_bit: u32 = if sf { 0x0040_0000 } else { 0 };
            sf_bit(sf)
                | 0x1300_0000
                | n_bit
                | (((immr as u32) & 0x3F) << 16)
                | (((imms as u32) & 0x3F) << 10)
                | (((rn as u32) & 0x1F) << 5)
                | ((rd as u32) & 0x1F)
        }
        A64Instr::Strb { rt, rn } => {
            0x3900_0000 | (((rn as u32) & 0x1F) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::Ldrb { rt, rn } => {
            0x3940_0000 | (((rn as u32) & 0x1F) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::LdrsbX { rt, rn } => {
            0x3980_0000 | (((rn as u32) & 0x1F) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::LdrsbW { rt, rn } => {
            0x39C0_0000 | (((rn as u32) & 0x1F) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::Strh { rt, rn } => {
            0x7900_0000 | (((rn as u32) & 0x1F) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::Ldrh { rt, rn } => {
            0x7940_0000 | (((rn as u32) & 0x1F) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::LdrshX { rt, rn } => {
            0x7980_0000 | (((rn as u32) & 0x1F) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::LdrshW { rt, rn } => {
            0x79C0_0000 | (((rn as u32) & 0x1F) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::StrW { rt, rn } => {
            0xB900_0000 | (((rn as u32) & 0x1F) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::LdrW { rt, rn } => {
            0xB940_0000 | (((rn as u32) & 0x1F) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::LdrswX { rt, rn } => {
            0xB980_0000 | (((rn as u32) & 0x1F) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::StrXImm { rt, rn, imm12 } => {
            0xF900_0000
                | (((imm12 as u32) & 0xFFF) << 10)
                | (((rn as u32) & 0x1F) << 5)
                | ((rt as u32) & 0x1F)
        }
        A64Instr::LdrXImm { rt, rn, imm12 } => {
            0xF940_0000
                | (((imm12 as u32) & 0xFFF) << 10)
                | (((rn as u32) & 0x1F) << 5)
                | ((rt as u32) & 0x1F)
        }
        A64Instr::B { imm26 } => 0x1400_0000 | (imm26 & 0x03FF_FFFF),
        A64Instr::Bl { imm26 } => 0x9400_0000 | (imm26 & 0x03FF_FFFF),
        A64Instr::Cbz { sf, rt, imm19 } => {
            sf_bit(sf) | 0x3400_0000 | ((imm19 & 0x0007_FFFF) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::Cbnz { sf, rt, imm19 } => {
            sf_bit(sf) | 0x3500_0000 | ((imm19 & 0x0007_FFFF) << 5) | ((rt as u32) & 0x1F)
        }
        A64Instr::Ret => 0xD65F_03C0,
    }
}

/// Encode a slice of A64 instructions into little-endian bytes.
pub fn encode_a64_bytes(instrs: &[A64Instr]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < instrs.len() {
        let w = encode_a64_instr(instrs[i]);
        out.push((w & 0xFF) as u8);
        out.push(((w >> 8) & 0xFF) as u8);
        out.push(((w >> 16) & 0xFF) as u8);
        out.push(((w >> 24) & 0xFF) as u8);
        i += 1;
    }
    out
}

/// Decode a single 32-bit little-endian A64 word into the minimal canonical AST.
pub fn decode_a64_word(w: u32) -> Option<A64Instr> {
    if w == 0xD65F_03C0 {
        return Some(A64Instr::Ret);
    }

    let sf = (w & 0x8000_0000) != 0;
    let rd = (w & 0x1F) as u8;
    let rn = ((w >> 5) & 0x1F) as u8;
    let rm = ((w >> 16) & 0x1F) as u8;

    // Unconditional branches B / BL: [31:26] = 000101 / 100101
    let top6 = w & 0xFC00_0000;
    if top6 == 0x1400_0000 {
        return Some(A64Instr::B {
            imm26: w & 0x03FF_FFFF,
        });
    }
    if top6 == 0x9400_0000 {
        return Some(A64Instr::Bl {
            imm26: w & 0x03FF_FFFF,
        });
    }

    // Compare and branch CBZ / CBNZ: [30:24] = 0110100 / 0110101
    let cb_op = w & 0x7F00_0000;
    if cb_op == 0x3400_0000 {
        return Some(A64Instr::Cbz {
            sf,
            rt: rd,
            imm19: (w >> 5) & 0x0007_FFFF,
        });
    }
    if cb_op == 0x3500_0000 {
        return Some(A64Instr::Cbnz {
            sf,
            rt: rd,
            imm19: (w >> 5) & 0x0007_FFFF,
        });
    }

    // Move wide MOVZ / MOVK: [30:23] = 10100101 / 11100101
    let mw_op = w & 0x7F80_0000;
    if mw_op == 0x5280_0000 || mw_op == 0x7280_0000 {
        let hw = ((w >> 21) & 0x3) as u8;
        if !sf && hw >= 2 {
            return None;
        }
        let imm16 = ((w >> 5) & 0xFFFF) as u16;
        if mw_op == 0x5280_0000 {
            return Some(A64Instr::Movz { sf, rd, imm16, hw });
        } else {
            return Some(A64Instr::Movk { sf, rd, imm16, hw });
        }
    }

    // SBFM (restricted to sxtb / sxth / sxtw: immr = 0, N = sf)
    if (w & 0x7F80_0000) == 0x1300_0000 {
        let immr = ((w >> 16) & 0x3F) as u8;
        let imms = ((w >> 10) & 0x3F) as u8;
        if ((w >> 31) & 1) == ((w >> 22) & 1) && sbfm_valid(sf, immr, imms) {
            return Some(A64Instr::Sbfm {
                sf,
                rd,
                rn,
                immr,
                imms,
            });
        } else {
            return None;
        }
    }

    // Add / Sub immediate (sh = 0): [30:22] = 001000100 / 101000100
    let ai_op = w & 0x7FC0_0000;
    if ai_op == 0x1100_0000 {
        return Some(A64Instr::AddImm {
            sf,
            rd,
            rn,
            imm12: ((w >> 10) & 0xFFF) as u16,
        });
    }
    if ai_op == 0x5100_0000 {
        return Some(A64Instr::SubImm {
            sf,
            rd,
            rn,
            imm12: ((w >> 10) & 0xFFF) as u16,
        });
    }

    // Logical / Add / Sub shifted register (shift=0, bit21=0, imm6=0)
    if (w & 0x00E0_FC00) == 0 {
        let sr_op = w & 0x7F00_0000;
        if sr_op == 0x2A00_0000 {
            return Some(A64Instr::OrrReg { sf, rd, rn, rm });
        }
        if sr_op == 0x0A00_0000 {
            return Some(A64Instr::AndReg { sf, rd, rn, rm });
        }
        if sr_op == 0x4A00_0000 {
            return Some(A64Instr::EorReg { sf, rd, rn, rm });
        }
        if sr_op == 0x0B00_0000 {
            return Some(A64Instr::AddReg { sf, rd, rn, rm });
        }
        if sr_op == 0x4B00_0000 {
            return Some(A64Instr::SubReg { sf, rd, rn, rm });
        }
        if sr_op == 0x6B00_0000 {
            return Some(A64Instr::SubsReg { sf, rd, rn, rm });
        }
    }

    // Add extended register: `add xd, xn, wm, uxtw`
    if (w & 0xFFE0_FC00) == 0x8B20_4000 {
        return Some(A64Instr::AddExtUxtw { rd, rn, rm });
    }

    // Variable shifts LSLV / LSRV / ASRV: [30:21] = 0011010110, [15:10] = 001000..001010
    if (w & 0x7FE0_0000) == 0x1AC0_0000 {
        let opc = (w >> 10) & 0x3F;
        if opc == 0x08 {
            return Some(A64Instr::Lslv { sf, rd, rn, rm });
        }
        if opc == 0x09 {
            return Some(A64Instr::Lsrv { sf, rd, rn, rm });
        }
        if opc == 0x0A {
            return Some(A64Instr::Asrv { sf, rd, rn, rm });
        }
        return None;
    }

    // CSINC: [30:21] = 0011010100, [11:10] = 01
    if (w & 0x7FE0_0C00) == 0x1A80_0400 {
        let cond = ((w >> 12) & 0xF) as u8;
        return Some(A64Instr::Csinc {
            sf,
            rd,
            rn,
            rm,
            cond,
        });
    }

    // Unsigned-offset load/store: [29:24] = 111001
    if (w & 0x3F00_0000) == 0x3900_0000 {
        let size_opc = w & 0xFFC0_0000;
        let imm12 = ((w >> 10) & 0xFFF) as u16;
        if size_opc == 0xF900_0000 {
            return Some(A64Instr::StrXImm { rt: rd, rn, imm12 });
        }
        if size_opc == 0xF940_0000 {
            return Some(A64Instr::LdrXImm { rt: rd, rn, imm12 });
        }
        if imm12 != 0 {
            return None;
        }
        if size_opc == 0x3900_0000 {
            return Some(A64Instr::Strb { rt: rd, rn });
        }
        if size_opc == 0x3940_0000 {
            return Some(A64Instr::Ldrb { rt: rd, rn });
        }
        if size_opc == 0x3980_0000 {
            return Some(A64Instr::LdrsbX { rt: rd, rn });
        }
        if size_opc == 0x39C0_0000 {
            return Some(A64Instr::LdrsbW { rt: rd, rn });
        }
        if size_opc == 0x7900_0000 {
            return Some(A64Instr::Strh { rt: rd, rn });
        }
        if size_opc == 0x7940_0000 {
            return Some(A64Instr::Ldrh { rt: rd, rn });
        }
        if size_opc == 0x7980_0000 {
            return Some(A64Instr::LdrshX { rt: rd, rn });
        }
        if size_opc == 0x79C0_0000 {
            return Some(A64Instr::LdrshW { rt: rd, rn });
        }
        if size_opc == 0xB900_0000 {
            return Some(A64Instr::StrW { rt: rd, rn });
        }
        if size_opc == 0xB940_0000 {
            return Some(A64Instr::LdrW { rt: rd, rn });
        }
        if size_opc == 0xB980_0000 {
            return Some(A64Instr::LdrswX { rt: rd, rn });
        }
        return None;
    }

    None
}

/// If `instr` is an unconditional branch `b imm26`, returns `Some(imm26)`.
pub fn as_b_imm26(instr: A64Instr) -> Option<u32> {
    match instr {
        A64Instr::B { imm26 } => Some(imm26),
        _ => None,
    }
}

/// If `instr` is `cbz` (returns `Some((false, sf, rt, imm19))`) or
/// `cbnz` (returns `Some((true, sf, rt, imm19))`).
pub fn as_cbz_or_cbnz(instr: A64Instr) -> Option<(bool, bool, u8, u32)> {
    match instr {
        A64Instr::Cbz { sf, rt, imm19 } => Some((false, sf, rt, imm19)),
        A64Instr::Cbnz { sf, rt, imm19 } => Some((true, sf, rt, imm19)),
        _ => None,
    }
}

/// Decode a raw A64 `.text` byte slice directly into a sequence of canonical instructions.
pub fn decode_a64_bytes(bytes: &[u8]) -> Option<Vec<A64Instr>> {
    if bytes.is_empty() || (bytes.len() % 4) != 0 {
        return None;
    }
    let mut out = Vec::new();
    let mut off: usize = 0;
    let mut ok = true;
    while ok && off < bytes.len() {
        let w = (bytes[off] as u32)
            | ((bytes[off + 1] as u32) << 8)
            | ((bytes[off + 2] as u32) << 16)
            | ((bytes[off + 3] as u32) << 24);
        match decode_a64_word(w) {
            Some(ins) => {
                out.push(ins);
                off += 4;
            }
            None => {
                ok = false;
            }
        }
    }
    if ok {
        Some(out)
    } else {
        None
    }
}
