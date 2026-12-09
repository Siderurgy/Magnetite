//! Minimal pure-Rust ELF32 wrapper for unmodified RV32I `.text` bytes.
//!
//! Emits a deterministic, zero-dependency, little-endian ELF32 RISC-V (`EM_RISCV = 243`)
//! relocatable object file (`ET_REL`) containing:
//! - `.text` carrying the exact verified RV32I machine-code bytes verbatim at file offset
//!   `REL_TEXT_FILE_OFFSET` (52 bytes) with zero post-processing or relocations;
//! - `.symtab` + `.strtab` exporting the compiled function's `STB_GLOBAL | STT_FUNC` symbol;
//! - `.shstrtab` section name table.
//!
//! Because Magnetite's RV32I backend emits a position-independent ILP32 callable leaf function
//! (expecting caller-initialized `sp`, `a0..a3`, and `ra`, returning via `jalr zero, ra, 0`),
//! `ET_REL` avoids fabricating a standalone bare-metal `e_entry` reset vector and allows the
//! object file to be linked directly into a firmware or test harness.

/// Exact byte offset inside the emitted `ET_REL` ELF32 object where raw `.text` bytes begin.
pub const REL_TEXT_FILE_OFFSET: usize = 52;

const REL_SHSTRTAB: &[u8] = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";

/// Wrap raw verified RV32I `.text` bytes in a minimal linkable ELF32 relocatable object (`ET_REL`).
///
/// The emitted bytes in `[REL_TEXT_FILE_OFFSET .. REL_TEXT_FILE_OFFSET + code_bytes.len()]`
/// are byte-for-byte identical to `code_bytes`, and `symbol_name` is exported as a global
/// `STT_FUNC` symbol at offset 0 of `.text`.
pub fn wrap_rv32i_relocatable_elf32(code_bytes: &[u8], symbol_name: &[u8]) -> Vec<u8> {
    wrap_rv32i_multi_func_relocatable_elf32(code_bytes, &[(symbol_name, 0, code_bytes.len() as u32)])
}

/// Wrap raw verified multi-function RV32I `.text` bytes in a minimal linkable ELF32 relocatable
/// object (`ET_REL`), exporting each `(symbol_name, byte_offset, byte_size)` as a global
/// `STT_FUNC` symbol inside `.text`.
///
/// The emitted bytes in `[REL_TEXT_FILE_OFFSET .. REL_TEXT_FILE_OFFSET + code_bytes.len()]`
/// are byte-for-byte identical to `code_bytes`.
pub fn wrap_rv32i_multi_func_relocatable_elf32(
    code_bytes: &[u8],
    symbols: &[(&[u8], u32, u32)],
) -> Vec<u8> {
    let code_len = code_bytes.len() as u32;
    let text_off = REL_TEXT_FILE_OFFSET as u32;

    // Elf32_Sym entries (16 bytes each): STN_UNDEF, .text section symbol, plus each exported function.
    let symtab_off = align4(text_off + code_len);
    let symtab_len = (2 + symbols.len() as u32) * 16;

    // .strtab: "\0<sym0>\0<sym1>\0..."
    let strtab_off = symtab_off + symtab_len;
    let mut strtab = vec![0u8];
    let mut name_offsets = Vec::with_capacity(symbols.len());
    for (name, _, _) in symbols {
        name_offsets.push(strtab.len() as u32);
        strtab.extend_from_slice(name);
        strtab.push(0);
    }
    let strtab_len = strtab.len() as u32;

    let shstrtab_off = strtab_off + strtab_len;
    let shstrtab_len = REL_SHSTRTAB.len() as u32;

    let shoff = align4(shstrtab_off + shstrtab_len);

    let mut out = Vec::with_capacity(shoff as usize + 5 * 40);

    // --- ELF32 Header (52 bytes) ---
    out.extend_from_slice(&[
        0x7F, b'E', b'L', b'F', // e_ident[0..4]: magic
        1,    // EI_CLASS = ELFCLASS32
        1,    // EI_DATA = ELFDATA2LSB
        1,    // EI_VERSION = EV_CURRENT
        0,    // EI_OSABI = ELFOSABI_NONE
        0, 0, 0, 0, 0, 0, 0, 0, // padding
    ]);
    out.extend_from_slice(&1u16.to_le_bytes()); // e_type = ET_REL
    out.extend_from_slice(&243u16.to_le_bytes()); // e_machine = EM_RISCV
    out.extend_from_slice(&1u32.to_le_bytes()); // e_version = EV_CURRENT
    out.extend_from_slice(&0u32.to_le_bytes()); // e_entry = 0 (relocatable object)
    out.extend_from_slice(&0u32.to_le_bytes()); // e_phoff = 0 (no program headers)
    out.extend_from_slice(&shoff.to_le_bytes()); // e_shoff
    out.extend_from_slice(&0u32.to_le_bytes()); // e_flags (RV32I soft-float ABI)
    out.extend_from_slice(&52u16.to_le_bytes()); // e_ehsize
    out.extend_from_slice(&0u16.to_le_bytes()); // e_phentsize
    out.extend_from_slice(&0u16.to_le_bytes()); // e_phnum
    out.extend_from_slice(&40u16.to_le_bytes()); // e_shentsize
    out.extend_from_slice(&5u16.to_le_bytes()); // e_shnum (NULL, .text, .symtab, .strtab, .shstrtab)
    out.extend_from_slice(&4u16.to_le_bytes()); // e_shstrndx = 4 (.shstrtab)

    // --- Section 1 payload: verbatim verified .text ---
    debug_assert_eq!(out.len(), REL_TEXT_FILE_OFFSET);
    out.extend_from_slice(code_bytes);
    pad_to(&mut out, symtab_off as usize);

    // --- Section 2 payload: .symtab ---
    // [0] STN_UNDEF
    push_sym(&mut out, 0, 0, 0, 0, 0, 0);
    // [1] local section symbol for .text (STB_LOCAL=0, STT_SECTION=3)
    push_sym(&mut out, 0, 0, 0, 0x03, 0, 1);
    // [2..] global exported function symbols (STB_GLOBAL=1, STT_FUNC=2 -> 0x12)
    for ((_, offset, size), name_off) in symbols.iter().zip(name_offsets.iter()) {
        push_sym(&mut out, *name_off, *offset, *size, 0x12, 0, 1);
    }

    // --- Section 3 payload: .strtab ---
    out.extend_from_slice(&strtab);

    // --- Section 4 payload: .shstrtab ---
    out.extend_from_slice(REL_SHSTRTAB);
    pad_to(&mut out, shoff as usize);

    // --- Section Header Table (5 x 40 bytes) ---
    // [0] SHT_NULL
    out.extend_from_slice(&[0u8; 40]);
    // [1] .text (sh_name = 1)
    push_shdr(&mut out, 1, 1, 0x6, 0, text_off, code_len, 0, 0, 4, 0);
    // [2] .symtab (sh_name = 7, sh_link = 3 (.strtab), sh_info = 2 (first global sym), entsize = 16)
    push_shdr(&mut out, 7, 2, 0, 0, symtab_off, symtab_len, 3, 2, 4, 16);
    // [3] .strtab (sh_name = 15)
    push_shdr(&mut out, 15, 3, 0, 0, strtab_off, strtab_len, 0, 0, 1, 0);
    // [4] .shstrtab (sh_name = 23)
    push_shdr(&mut out, 23, 3, 0, 0, shstrtab_off, shstrtab_len, 0, 0, 1, 0);

    out
}

fn align4(n: u32) -> u32 {
    (n + 3) & !3
}

fn pad_to(out: &mut Vec<u8>, target: usize) {
    while out.len() < target {
        out.push(0);
    }
}

fn push_sym(
    out: &mut Vec<u8>,
    st_name: u32,
    st_value: u32,
    st_size: u32,
    st_info: u8,
    st_other: u8,
    st_shndx: u16,
) {
    out.extend_from_slice(&st_name.to_le_bytes());
    out.extend_from_slice(&st_value.to_le_bytes());
    out.extend_from_slice(&st_size.to_le_bytes());
    out.push(st_info);
    out.push(st_other);
    out.extend_from_slice(&st_shndx.to_le_bytes());
}

#[allow(clippy::too_many_arguments)]
fn push_shdr(
    out: &mut Vec<u8>,
    sh_name: u32,
    sh_type: u32,
    sh_flags: u32,
    sh_addr: u32,
    sh_offset: u32,
    sh_size: u32,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u32,
    sh_entsize: u32,
) {
    out.extend_from_slice(&sh_name.to_le_bytes());
    out.extend_from_slice(&sh_type.to_le_bytes());
    out.extend_from_slice(&sh_flags.to_le_bytes());
    out.extend_from_slice(&sh_addr.to_le_bytes());
    out.extend_from_slice(&sh_offset.to_le_bytes());
    out.extend_from_slice(&sh_size.to_le_bytes());
    out.extend_from_slice(&sh_link.to_le_bytes());
    out.extend_from_slice(&sh_info.to_le_bytes());
    out.extend_from_slice(&sh_addralign.to_le_bytes());
    out.extend_from_slice(&sh_entsize.to_le_bytes());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn elf32_relocatable_carries_verbatim_text_and_symbol() {
        let code = [0x13, 0x05, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00];
        let elf = wrap_rv32i_relocatable_elf32(&code, b"clamp_u32");
        assert_eq!(&elf[0..4], b"\x7FELF");
        assert_eq!(elf[4], 1); // ELFCLASS32
        assert_eq!(elf[5], 1); // ELFDATA2LSB
        assert_eq!(u16::from_le_bytes([elf[16], elf[17]]), 1); // ET_REL
        assert_eq!(u16::from_le_bytes([elf[18], elf[19]]), 243); // EM_RISCV
        assert_eq!(u32::from_le_bytes([elf[24], elf[25], elf[26], elf[27]]), 0); // e_entry = 0
        assert_eq!(
            &elf[REL_TEXT_FILE_OFFSET..REL_TEXT_FILE_OFFSET + code.len()],
            &code
        );
        // Exported symbol name appears in .strtab
        assert!(elf.windows(b"clamp_u32".len()).any(|w| w == b"clamp_u32"));
    }

    #[test]
    fn elf32_multi_func_exports_multiple_symbols_at_offsets() {
        let code = [
            0x13, 0x05, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00, // fn0 at offset 0, len 8
            0x13, 0x05, 0x10, 0x00, 0x67, 0x80, 0x00, 0x00, // fn1 at offset 8, len 8
        ];
        let elf = wrap_rv32i_multi_func_relocatable_elf32(
            &code,
            &[(b"gcd", 0, 8), (b"gcd_plus_one", 8, 8)],
        );
        assert_eq!(
            &elf[REL_TEXT_FILE_OFFSET..REL_TEXT_FILE_OFFSET + code.len()],
            &code
        );
        assert!(elf.windows(b"gcd".len()).any(|w| w == b"gcd"));
        assert!(elf
            .windows(b"gcd_plus_one".len())
            .any(|w| w == b"gcd_plus_one"));
    }
}
