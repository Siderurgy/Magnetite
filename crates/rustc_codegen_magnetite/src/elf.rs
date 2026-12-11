//! Multi-function `ET_REL` ELF32 RISC-V wrapper and SHA-256 digest for verified RV32I `.text` bytes.
//!
//! Preserves `code_bytes` verbatim at file offset `REL_TEXT_FILE_OFFSET` (52 bytes) with zero
//! post-processing or relocations, and exports every compiled function as a global `STT_FUNC`
//! symbol at its exact verified `entry_idx * 4` byte offset.

pub const REL_TEXT_FILE_OFFSET: usize = 52;

const REL_SHSTRTAB: &[u8] = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";

#[derive(Clone, Debug)]
pub struct ElfFuncSymbol {
    pub name: String,
    pub byte_offset: u32,
    pub byte_size: u32,
}

/// Wrap verbatim verified RV32I `.text` bytes in a deterministic linkable `ET_REL` ELF32 object
/// exporting all compiled crate functions.
pub fn wrap_rv32i_multi_func_elf32(code_bytes: &[u8], symbols: &[ElfFuncSymbol]) -> Vec<u8> {
    let code_len = code_bytes.len() as u32;
    let text_off = REL_TEXT_FILE_OFFSET as u32;

    let symtab_off = align4(text_off + code_len);
    let num_syms = 2u32 + (symbols.len() as u32);
    let symtab_len = num_syms * 16;

    // Build .strtab and record name offsets
    let mut strtab: Vec<u8> = vec![0];
    let mut name_offsets: Vec<u32> = Vec::with_capacity(symbols.len());
    for sym in symbols {
        name_offsets.push(strtab.len() as u32);
        strtab.extend_from_slice(sym.name.as_bytes());
        strtab.push(0);
    }

    let strtab_off = symtab_off + symtab_len;
    let strtab_len = strtab.len() as u32;

    let shstrtab_off = strtab_off + strtab_len;
    let shstrtab_len = REL_SHSTRTAB.len() as u32;

    let shoff = align4(shstrtab_off + shstrtab_len);
    let mut out = Vec::with_capacity(shoff as usize + 5 * 40);

    // ELF32 Header (52 bytes)
    out.extend_from_slice(&[
        0x7F, b'E', b'L', b'F', 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ]);
    out.extend_from_slice(&1u16.to_le_bytes()); // ET_REL
    out.extend_from_slice(&243u16.to_le_bytes()); // EM_RISCV
    out.extend_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    out.extend_from_slice(&0u32.to_le_bytes()); // e_entry
    out.extend_from_slice(&0u32.to_le_bytes()); // e_phoff
    out.extend_from_slice(&shoff.to_le_bytes()); // e_shoff
    out.extend_from_slice(&0u32.to_le_bytes()); // e_flags (RV32I soft-float ABI)
    out.extend_from_slice(&52u16.to_le_bytes()); // e_ehsize
    out.extend_from_slice(&0u16.to_le_bytes()); // e_phentsize
    out.extend_from_slice(&0u16.to_le_bytes()); // e_phnum
    out.extend_from_slice(&40u16.to_le_bytes()); // e_shentsize
    out.extend_from_slice(&5u16.to_le_bytes()); // e_shnum
    out.extend_from_slice(&4u16.to_le_bytes()); // e_shstrndx = .shstrtab

    // Section 1: verbatim verified .text
    debug_assert_eq!(out.len(), REL_TEXT_FILE_OFFSET);
    out.extend_from_slice(code_bytes);
    pad_to(&mut out, symtab_off as usize);

    // Section 2: .symtab
    push_sym(&mut out, 0, 0, 0, 0, 0, 0); // STN_UNDEF
    push_sym(&mut out, 0, 0, 0, 0x03, 0, 1); // STT_SECTION for .text
    for (sym, &name_off) in symbols.iter().zip(name_offsets.iter()) {
        // STB_GLOBAL (1) | STT_FUNC (2) = 0x12, section 1 (.text)
        push_sym(&mut out, name_off, sym.byte_offset, sym.byte_size, 0x12, 0, 1);
    }

    // Section 3: .strtab
    out.extend_from_slice(&strtab);

    // Section 4: .shstrtab
    out.extend_from_slice(REL_SHSTRTAB);
    pad_to(&mut out, shoff as usize);

    // Section Headers (5 x 40 bytes)
    out.extend_from_slice(&[0u8; 40]); // SHT_NULL
    push_shdr(&mut out, 1, 1, 0x6, 0, text_off, code_len, 0, 0, 4, 0);
    push_shdr(&mut out, 7, 2, 0, 0, symtab_off, symtab_len, 3, 2, 4, 16);
    push_shdr(&mut out, 15, 3, 0, 0, strtab_off, strtab_len, 0, 0, 1, 0);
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

/// Pure-Rust SHA-256 hex digest (FIPS 180-4) for deterministic manifest integrity.
pub fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        let delta = [a, b, c, d, e, f, g, hh];
        for i in 0..8 {
            h[i] = h[i].wrapping_add(delta[i]);
        }
    }
    let mut hex = String::with_capacity(64);
    for word in h {
        use std::fmt::Write;
        let _ = write!(&mut hex, "{word:08x}");
    }
    hex
}
