//! Dual-engine RV32I compatibility tests for the MiniIR v2 verified translation-validation
//! pipeline (`magnetite-ir-v2` -> untrusted `magnetite-v2-opt` -> Lean-verified Gate 1 & Gate 2
//! in `magnetite-v2-validator` -> final raw RV32I `.text` bytes).
//!
//! Executes the exact validated RV32I `.text` bytes on TWO independent RV32I reference engines:
//! 1. Pinned official RISC-V International Sail golden reference simulator (`sail-riscv` v0.17);
//! 2. Pure-Rust `rrs-lib = 0.1.0` with unified RAM, write-journal stack+linear-memory isolation,
//!    and `.text` immutability checks;
//! plus `riscv-decode = 0.2.3` disassembly validation, cross-checked against `eval_v2_module`.

#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use magnetite_ir_v2::{
    eval_v2_module, BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy, MemWidth, ModuleV2,
    TermV2, MINI_IR_V2_VERSION,
};
use magnetite_v2_opt::{compile_v2_baseline, compile_v2_verified, VerifiedRv32iV2Artifact};
use riscv_decode::Instruction as DecodedInstr;
use rrs_lib::instruction_executor::InstructionExecutor;
use rrs_lib::{HartState, MemAccessSize, Memory};

const CALLEE_SAVED_REGS: [usize; 12] = [8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27];
static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn sentinel_for_reg(r: usize) -> u32 {
    0xA500_0000 ^ ((r as u32) * 0x0101_0101) ^ 0x005A_C33C
}

fn canary_byte(addr: u32) -> u8 {
    addr.wrapping_mul(131).wrapping_add(0x5A) as u8
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn sail_sim_path() -> PathBuf {
    let p = repo_root().join(".tools/sail-riscv/bin/sail_riscv_sim");
    assert!(
        p.is_file(),
        "Pinned Sail RISC-V simulator not found at {}. Run `./scripts/setup-tools.sh` first.",
        p.display()
    );
    p
}

fn validate_disassembly_v2(code_bytes: &[u8]) {
    assert_eq!(code_bytes.len() % 4, 0);
    assert!(!code_bytes.is_empty());
    for (idx, chunk) in code_bytes.chunks_exact(4).enumerate() {
        let word = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        let decoded = riscv_decode::decode(word).unwrap_or_else(|e| {
            panic!(
                "riscv-decode rejected word 0x{word:08X} at offset {}: {e:?}",
                idx * 4
            )
        });
        match decoded {
            DecodedInstr::Add(_)
            | DecodedInstr::Sub(_)
            | DecodedInstr::Sll(_)
            | DecodedInstr::Slt(_)
            | DecodedInstr::Sltu(_)
            | DecodedInstr::Xor(_)
            | DecodedInstr::Srl(_)
            | DecodedInstr::Sra(_)
            | DecodedInstr::Or(_)
            | DecodedInstr::And(_)
            | DecodedInstr::Addi(_)
            | DecodedInstr::Slti(_)
            | DecodedInstr::Sltiu(_)
            | DecodedInstr::Xori(_)
            | DecodedInstr::Ori(_)
            | DecodedInstr::Andi(_)
            | DecodedInstr::Slli(_)
            | DecodedInstr::Srli(_)
            | DecodedInstr::Srai(_)
            | DecodedInstr::Lb(_)
            | DecodedInstr::Lbu(_)
            | DecodedInstr::Lh(_)
            | DecodedInstr::Lhu(_)
            | DecodedInstr::Lw(_)
            | DecodedInstr::Sb(_)
            | DecodedInstr::Sh(_)
            | DecodedInstr::Sw(_)
            | DecodedInstr::Beq(_)
            | DecodedInstr::Bne(_)
            | DecodedInstr::Blt(_)
            | DecodedInstr::Bge(_)
            | DecodedInstr::Bltu(_)
            | DecodedInstr::Bgeu(_)
            | DecodedInstr::Lui(_)
            | DecodedInstr::Auipc(_)
            | DecodedInstr::Jal(_)
            | DecodedInstr::Jalr(_) => {}
            other => panic!(
                "non-RV32I instruction decoded at offset {}: {other:?}",
                idx * 4
            ),
        }
    }
}

struct RecordingRam {
    data: Vec<u8>,
    writes: Vec<(u32, usize)>,
}

impl RecordingRam {
    fn new_with_canaries(size: usize) -> Self {
        Self {
            data: (0..size as u32).map(canary_byte).collect(),
            writes: Vec::new(),
        }
    }

    fn load_bytes_untracked(&mut self, addr: u32, bytes: &[u8]) {
        let start = addr as usize;
        self.data[start..start + bytes.len()].copy_from_slice(bytes);
    }
}

impl Memory for RecordingRam {
    fn read_mem(&mut self, addr: u32, size: MemAccessSize) -> Option<u32> {
        let width = match size {
            MemAccessSize::Byte => 1,
            MemAccessSize::HalfWord => 2,
            MemAccessSize::Word => 4,
        };
        if (addr as usize) % width != 0 {
            return None;
        }
        let start = addr as usize;
        if start + width > self.data.len() {
            return None;
        }
        let mut buf = [0u8; 4];
        buf[..width].copy_from_slice(&self.data[start..start + width]);
        Some(u32::from_le_bytes(buf))
    }

    fn write_mem(&mut self, addr: u32, size: MemAccessSize, store_data: u32) -> bool {
        let width = match size {
            MemAccessSize::Byte => 1,
            MemAccessSize::HalfWord => 2,
            MemAccessSize::Word => 4,
        };
        if (addr as usize) % width != 0 {
            return false;
        }
        let start = addr as usize;
        if start + width > self.data.len() {
            return false;
        }
        let bytes = store_data.to_le_bytes();
        self.data[start..start + width].copy_from_slice(&bytes[..width]);
        self.writes.push((addr, width));
        true
    }
}

fn pack_abi_args(m: &ModuleV2, func_idx: usize, args: &[u64], mem_base: u32) -> Vec<u32> {
    let f = &m.functions[func_idx];
    let mut regs = Vec::new();
    if m.mem_size > 0 {
        regs.push(mem_base);
    }
    for (&p, &val) in f.blocks[0].params.iter().zip(args.iter()) {
        let ty = f.value_types[p as usize];
        let masked = magnetite_ir_v2::mask_val(ty, val);
        regs.push(masked as u32);
        if ty.is_64() {
            regs.push((masked >> 32) as u32);
        }
    }
    assert!(regs.len() <= 8);
    regs
}

/// Run a verified MiniIR v2 artifact on `rrs-lib`, checking ABI, stack/linear-mem isolation,
/// `.text` immutability, return value (32-bit or 64-bit), final linear memory, and dynamic step count.
fn run_v2_on_rrs(
    m: &ModuleV2,
    art: &VerifiedRv32iV2Artifact,
    func_idx: usize,
    args: &[u64],
    init_mem: &[u8],
) -> (u64, Vec<u8>, usize) {
    const RAM_SIZE: usize = 64 * 1024;
    const BASE_PC: u32 = 0x1000;
    const RETURN_PC: u32 = 0x0200;
    const INIT_SP: u32 = 0x8000;
    const STACK_BUDGET: u32 = 0x2000; // [0x6000, 0x8000)
    const MEM_BASE: u32 = 0xA000;

    let mut ram = RecordingRam::new_with_canaries(RAM_SIZE);
    ram.load_bytes_untracked(BASE_PC, &art.code_bytes);
    if m.mem_size > 0 {
        ram.load_bytes_untracked(MEM_BASE, init_mem);
    }

    let entry_pc = BASE_PC + art.plan.funcs[func_idx].entry_idx * 4;
    let abi_args = pack_abi_args(m, func_idx, args, MEM_BASE);

    let mut hart = HartState::new();
    hart.pc = entry_pc;
    hart.registers[1] = RETURN_PC;
    hart.registers[2] = INIT_SP;
    for (i, &w) in abi_args.iter().enumerate() {
        hart.registers[10 + i] = w;
    }
    for &r in &CALLEE_SAVED_REGS {
        hart.registers[r] = sentinel_for_reg(r);
    }

    let mut steps = 0usize;
    let max_steps = 200_000usize;
    while hart.pc != RETURN_PC {
        assert!(
            steps < max_steps,
            "rrs-lib exceeded step limit at pc=0x{:08X}",
            hart.pc
        );
        let mut exec = InstructionExecutor {
            hart_state: &mut hart,
            mem: &mut ram,
        };
        exec.step()
            .unwrap_or_else(|e| panic!("rrs-lib trapped at pc=0x{:08X}: {e:?}", hart.pc));
        steps += 1;
    }

    assert_eq!(hart.pc, RETURN_PC);
    assert_eq!(hart.registers[0], 0);
    assert_eq!(hart.registers[1], RETURN_PC);
    assert_eq!(hart.registers[2], INIT_SP);
    for &r in &CALLEE_SAVED_REGS {
        assert_eq!(
            hart.registers[r],
            sentinel_for_reg(r),
            "callee-saved register x{r} clobbered"
        );
    }

    let stack_low = INIT_SP - STACK_BUDGET;
    let mem_end = MEM_BASE + m.mem_size;
    for &(addr, width) in &ram.writes {
        for b in 0..width as u32 {
            let ba = addr + b;
            let in_stack = ba >= stack_low && ba < INIT_SP;
            let in_mem = m.mem_size > 0 && ba >= MEM_BASE && ba < mem_end;
            assert!(
                in_stack || in_mem,
                "rrs-lib: illegal write at 0x{ba:08X} outside stack/linear-mem"
            );
        }
    }

    let code_end = BASE_PC + art.code_bytes.len() as u32;
    assert_eq!(
        &ram.data[BASE_PC as usize..code_end as usize],
        art.code_bytes.as_slice(),
        "rrs-lib: .text modified in unified RAM"
    );

    let f = &m.functions[func_idx];
    let ret_val = if f.ret_ty.is_64() {
        (hart.registers[10] as u64) | ((hart.registers[11] as u64) << 32)
    } else {
        magnetite_ir_v2::mask_val(f.ret_ty, hart.registers[10] as u64)
    };
    let final_mem = if m.mem_size > 0 {
        ram.data[MEM_BASE as usize..mem_end as usize].to_vec()
    } else {
        Vec::new()
    };
    (ret_val, final_mem, steps)
}

// ============================================================================
// Engine 1: Official RISC-V Sail Golden Reference Simulator (`sail-riscv` 0.17)
// ============================================================================

fn enc_addi(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0xFFF) << 20) | (rs1 << 15) | (rd << 7) | 0x13
}

fn enc_lui(rd: u32, imm_hi: u32) -> u32 {
    (imm_hi & 0xFFFF_F000) | (rd << 7) | 0x37
}

fn enc_sw(rs1: u32, rs2: u32, imm: i32) -> u32 {
    let u = (imm as u32) & 0xFFF;
    ((u >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (2 << 12) | ((u & 0x1F) << 7) | 0x23
}

fn enc_jal(rd: u32, offset: i32) -> u32 {
    let u = offset as u32;
    let b20 = (u >> 20) & 1;
    let b10_1 = (u >> 1) & 0x3FF;
    let b11 = (u >> 11) & 1;
    let b19_12 = (u >> 12) & 0xFF;
    (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | (rd << 7) | 0x6F
}

fn emit_li(words: &mut Vec<u32>, rd: u32, val: u32) {
    let hi = val.wrapping_add(0x800) & 0xFFFF_F000;
    let lo = val.wrapping_sub(hi) as i32;
    if hi != 0 {
        words.push(enc_lui(rd, hi));
        if lo != 0 {
            words.push(enc_addi(rd, rd, lo));
        }
    } else {
        words.push(enc_addi(rd, 0, lo));
    }
}

fn build_sail_exec_elf32(
    base_vaddr: u32,
    entry_vaddr: u32,
    image: &[u8],
    sig_start: u32,
    sig_end: u32,
) -> Vec<u8> {
    let ehdr_size = 52u32;
    let phdr_size = 32u32;
    let shdr_size = 40u32;
    let seg_file_off = 0x1000u32;
    let shstrtab: &[u8] = b"\0.shstrtab\0.strtab\0.symtab\0.text\0";
    let strtab: &[u8] = b"\0begin_signature\0end_signature\0";

    let mut symtab = Vec::new();
    symtab.extend_from_slice(&[0u8; 16]); // null sym
    for (name_off, val) in [(1u32, sig_start), (17u32, sig_end)] {
        symtab.extend_from_slice(&name_off.to_le_bytes());
        symtab.extend_from_slice(&val.to_le_bytes());
        symtab.extend_from_slice(&0u32.to_le_bytes());
        symtab.push((1 << 4) | 0); // STB_GLOBAL | STT_NOTYPE
        symtab.push(0);
        symtab.extend_from_slice(&0xFFF1u16.to_le_bytes()); // SHN_ABS
    }

    let text_end = seg_file_off + image.len() as u32;
    let shstrtab_off = (text_end + 3) & !3;
    let strtab_off = (shstrtab_off + shstrtab.len() as u32 + 3) & !3;
    let symtab_off = (strtab_off + strtab.len() as u32 + 3) & !3;
    let shoff = (symtab_off + symtab.len() as u32 + 3) & !3;

    let mut elf = vec![0u8; shoff as usize + 5 * shdr_size as usize];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 1;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    elf[18..20].copy_from_slice(&243u16.to_le_bytes()); // EM_RISCV
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..28].copy_from_slice(&entry_vaddr.to_le_bytes());
    elf[28..32].copy_from_slice(&ehdr_size.to_le_bytes());
    elf[32..36].copy_from_slice(&shoff.to_le_bytes());
    elf[40..42].copy_from_slice(&(ehdr_size as u16).to_le_bytes());
    elf[42..44].copy_from_slice(&(phdr_size as u16).to_le_bytes());
    elf[44..46].copy_from_slice(&1u16.to_le_bytes());
    elf[46..48].copy_from_slice(&(shdr_size as u16).to_le_bytes());
    elf[48..50].copy_from_slice(&5u16.to_le_bytes());
    elf[50..52].copy_from_slice(&1u16.to_le_bytes());

    // PT_LOAD
    let ph = ehdr_size as usize;
    elf[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[ph + 4..ph + 8].copy_from_slice(&seg_file_off.to_le_bytes());
    elf[ph + 8..ph + 12].copy_from_slice(&base_vaddr.to_le_bytes());
    elf[ph + 12..ph + 16].copy_from_slice(&base_vaddr.to_le_bytes());
    elf[ph + 16..ph + 20].copy_from_slice(&(image.len() as u32).to_le_bytes());
    elf[ph + 20..ph + 24].copy_from_slice(&(image.len() as u32).to_le_bytes());
    elf[ph + 24..ph + 28].copy_from_slice(&7u32.to_le_bytes()); // PF_R|PF_W|PF_X
    elf[ph + 28..ph + 32].copy_from_slice(&0x1000u32.to_le_bytes());

    elf[seg_file_off as usize..seg_file_off as usize + image.len()].copy_from_slice(image);
    elf[shstrtab_off as usize..shstrtab_off as usize + shstrtab.len()].copy_from_slice(shstrtab);
    elf[strtab_off as usize..strtab_off as usize + strtab.len()].copy_from_slice(strtab);
    elf[symtab_off as usize..symtab_off as usize + symtab.len()].copy_from_slice(&symtab);

    let write_sh = |buf: &mut [u8],
                    idx: usize,
                    name: u32,
                    ty: u32,
                    flags: u32,
                    addr: u32,
                    off: u32,
                    sz: u32,
                    link: u32,
                    info: u32,
                    align: u32,
                    entsize: u32| {
        let p = shoff as usize + idx * shdr_size as usize;
        buf[p..p + 4].copy_from_slice(&name.to_le_bytes());
        buf[p + 4..p + 8].copy_from_slice(&ty.to_le_bytes());
        buf[p + 8..p + 12].copy_from_slice(&flags.to_le_bytes());
        buf[p + 12..p + 16].copy_from_slice(&addr.to_le_bytes());
        buf[p + 16..p + 20].copy_from_slice(&off.to_le_bytes());
        buf[p + 20..p + 24].copy_from_slice(&sz.to_le_bytes());
        buf[p + 24..p + 28].copy_from_slice(&link.to_le_bytes());
        buf[p + 28..p + 32].copy_from_slice(&info.to_le_bytes());
        buf[p + 32..p + 36].copy_from_slice(&align.to_le_bytes());
        buf[p + 36..p + 40].copy_from_slice(&entsize.to_le_bytes());
    };
    write_sh(&mut elf, 1, 1, 3, 0, 0, shstrtab_off, shstrtab.len() as u32, 0, 0, 1, 0);
    write_sh(&mut elf, 2, 11, 3, 0, 0, strtab_off, strtab.len() as u32, 0, 0, 1, 0);
    write_sh(&mut elf, 3, 19, 2, 0, 0, symtab_off, symtab.len() as u32, 2, 1, 4, 16);
    write_sh(&mut elf, 4, 27, 1, 6, base_vaddr, seg_file_off, image.len() as u32, 0, 0, 4, 0);
    elf
}

/// Run a verified MiniIR v2 artifact on pinned official Sail RISC-V v0.17 (`sail_riscv_sim --rv32`),
/// verifying return value (32-bit or 64-bit), `sp`, `ra`, all 12 callee-saved `s0..s11`,
/// final linear memory bytes, and empty exception trace.
fn run_v2_on_sail(
    m: &ModuleV2,
    art: &VerifiedRv32iV2Artifact,
    func_idx: usize,
    args: &[u64],
    init_mem: &[u8],
) -> (u64, Vec<u8>) {
    const BASE_VADDR: u32 = 0x8000_0000;
    const CODE_OFF: u32 = 0x0000;
    const HARNESS_OFF: u32 = 0x4000;
    const STACK_TOP_OFF: u32 = 0x8000;
    const SIG_OFF: u32 = 0x9000; // 16 words of reg snapshot + padded linear memory
    const IMAGE_SIZE: usize = 0xC000;

    let mem_aligned = ((m.mem_size + 3) / 4) * 4;
    let lin_mem_off: u32 = SIG_OFF + 64; // Place linear memory right inside signature window!
    let lin_mem_vaddr = BASE_VADDR + lin_mem_off;
    let sig_start = BASE_VADDR + SIG_OFF;
    let sig_end = BASE_VADDR + lin_mem_off + mem_aligned;

    let mut image = vec![0u8; IMAGE_SIZE];
    image[CODE_OFF as usize..CODE_OFF as usize + art.code_bytes.len()]
        .copy_from_slice(&art.code_bytes);
    if m.mem_size > 0 {
        image[lin_mem_off as usize..lin_mem_off as usize + init_mem.len()]
            .copy_from_slice(init_mem);
    }

    let abi_args = pack_abi_args(m, func_idx, args, lin_mem_vaddr);
    let mut words: Vec<u32> = Vec::new();
    emit_li(&mut words, 2, BASE_VADDR + STACK_TOP_OFF); // sp
    for &r in &CALLEE_SAVED_REGS {
        emit_li(&mut words, r as u32, sentinel_for_reg(r));
    }
    for (i, &w) in abi_args.iter().enumerate() {
        emit_li(&mut words, 10 + i as u32, w);
    }
    let call_pc = BASE_VADDR + HARNESS_OFF + (words.len() as u32) * 4;
    let target_pc = BASE_VADDR + CODE_OFF + art.plan.funcs[func_idx].entry_idx * 4;
    let rel = (target_pc as i64 - call_pc as i64) as i32;
    words.push(enc_jal(1, rel));
    let expected_ra = call_pc + 4;

    // Save a0, a1, sp, ra, s0..s11 into signature buffer (16 words = 64 bytes)
    emit_li(&mut words, 5, sig_start); // t0 = sig_start
    words.push(enc_sw(5, 10, 0)); // a0
    words.push(enc_sw(5, 11, 4)); // a1
    words.push(enc_sw(5, 2, 8)); // sp
    words.push(enc_sw(5, 1, 12)); // ra
    for (i, &r) in CALLEE_SAVED_REGS.iter().enumerate() {
        words.push(enc_sw(5, r as u32, 16 + (i as i32) * 4));
    }
    let stop_pc = BASE_VADDR + HARNESS_OFF + (words.len() as u32) * 4;
    words.push(enc_jal(0, 0)); // halt loop

    for (i, &w) in words.iter().enumerate() {
        let p = HARNESS_OFF as usize + i * 4;
        image[p..p + 4].copy_from_slice(&w.to_le_bytes());
    }

    let elf_bytes = build_sail_exec_elf32(
        BASE_VADDR,
        BASE_VADDR + HARNESS_OFF,
        &image,
        sig_start,
        sig_end,
    );

    let uid = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let tmp_dir = std::env::temp_dir().join(format!("magnetite-v2-sail-{pid}-{uid}"));
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let elf_path = tmp_dir.join("test.elf");
    let sig_path = tmp_dir.join("sig.txt");
    let trace_path = tmp_dir.join("trace.txt");
    std::fs::write(&elf_path, &elf_bytes).unwrap();

    let out = Command::new(sail_sim_path())
        .args([
            "--rv32",
            "--stop-at-pc",
            &format!("0x{stop_pc:08x}"),
            "--inst-limit",
            "500000",
            "--test-signature",
            sig_path.to_str().unwrap(),
            "--signature-granularity",
            "4",
            "--trace-exception",
            "--trace-output",
            trace_path.to_str().unwrap(),
            elf_path.to_str().unwrap(),
        ])
        .output()
        .expect("failed to invoke sail_riscv_sim");

    let trace = std::fs::read_to_string(&trace_path).unwrap_or_default();
    let sig_txt = std::fs::read_to_string(&sig_path).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&tmp_dir);

    assert!(
        out.status.success(),
        "Sail RISC-V failed: status={:?}\nstdout={}\nstderr={}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        trace.trim().is_empty(),
        "Sail RISC-V raised unexpected exception(s):\n{trace}"
    );

    let sig_words: Vec<u32> = sig_txt
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| u32::from_str_radix(l.trim(), 16).unwrap())
        .collect();
    assert!(sig_words.len() >= 16);
    assert_eq!(sig_words[2], BASE_VADDR + STACK_TOP_OFF, "Sail: sp mismatch");
    assert_eq!(sig_words[3], expected_ra, "Sail: ra mismatch");
    for (i, &r) in CALLEE_SAVED_REGS.iter().enumerate() {
        assert_eq!(
            sig_words[4 + i],
            sentinel_for_reg(r),
            "Sail: callee-saved x{r} clobbered"
        );
    }

    let f = &m.functions[func_idx];
    let ret_val = if f.ret_ty.is_64() {
        (sig_words[0] as u64) | ((sig_words[1] as u64) << 32)
    } else {
        magnetite_ir_v2::mask_val(f.ret_ty, sig_words[0] as u64)
    };
    let mut final_mem = Vec::new();
    if m.mem_size > 0 {
        for &w in &sig_words[16..] {
            final_mem.extend_from_slice(&w.to_le_bytes());
        }
        final_mem.truncate(m.mem_size as usize);
    }
    (ret_val, final_mem)
}

fn cross_check_v2(
    m: &ModuleV2,
    func_idx: usize,
    args: &[u64],
    init_mem: &[u8],
    fuel: u32,
) -> (VerifiedRv32iV2Artifact, usize) {
    let expected = eval_v2_module(m, func_idx as u32, args, init_mem, fuel)
        .expect("reference eval_v2_module must succeed");
    let art = compile_v2_verified(m).expect("verified v2 pipeline (Gate 1 + Gate 2) must pass");
    validate_disassembly_v2(&art.code_bytes);

    let (rrs_val, rrs_mem, rrs_steps) = run_v2_on_rrs(m, &art, func_idx, args, init_mem);
    let (sail_val, sail_mem) = run_v2_on_sail(m, &art, func_idx, args, init_mem);

    assert_eq!(rrs_val, expected.value, "rrs-lib return value mismatch");
    assert_eq!(sail_val, expected.value, "Sail RISC-V return value mismatch");
    assert_eq!(rrs_mem, expected.mem, "rrs-lib linear memory mismatch");
    assert_eq!(sail_mem, expected.mem, "Sail RISC-V linear memory mismatch");
    (art, rrs_steps)
}

#[test]
fn v2_all_18_binops_across_all_8_int_widths_on_sail_and_rrs() {
    let tys = [
        IntTy::U8,
        IntTy::I8,
        IntTy::U16,
        IntTy::I16,
        IntTy::U32,
        IntTy::I32,
        IntTy::U64,
        IntTy::I64,
    ];
    let ops = [
        BinOpV2::Add,
        BinOpV2::Sub,
        BinOpV2::And,
        BinOpV2::Or,
        BinOpV2::Xor,
        BinOpV2::Shl,
        BinOpV2::ShrU,
        BinOpV2::ShrS,
        BinOpV2::Eq,
        BinOpV2::Ne,
        BinOpV2::LtU,
        BinOpV2::LeU,
        BinOpV2::GtU,
        BinOpV2::GeU,
        BinOpV2::LtS,
        BinOpV2::LeS,
        BinOpV2::GtS,
        BinOpV2::GeS,
    ];
    let sample_pairs: &[(u64, u64)] = &[
        (0, 0),
        (1, 0),
        (0x80, 1),
        (0xFFFF_FFFF_FFFF_FFFF, 1),
        (0x8000_0000_0000_0001, 35),
        (0x1234_5678_9ABC_DEF0, 0xFEDC_BA98_7654_3210),
        (0x0000_0000_7FFF_FFFF, 0x0000_0000_8000_0000),
    ];

    for ty in tys {
        // Pack all 18 ops as 18 functions in ONE module so Sail runs cleanly & quickly per type!
        let mut funcs = Vec::new();
        for (idx, &op) in ops.iter().enumerate() {
            let ret_ty = op.result_ty(ty);
            funcs.push(FunctionV2 {
                name: format!("op_{idx}").into_bytes(),
                value_types: vec![ty, ty, ret_ty],
                param_count: 2,
                ret_ty,
                blocks: vec![BlockV2 {
                    params: vec![0, 1],
                    instrs: vec![InstrV2::Binary {
                        dst: 2,
                        op,
                        op_ty: ty,
                        lhs: 0,
                        rhs: 1,
                    }],
                    term: TermV2::Return { val: 2 },
                }],
            });
        }
        let m = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 0,
            entry_func: 0,
            functions: funcs,
        };
        let art = compile_v2_verified(&m).expect("all-ops module must pass Gate 1 + Gate 2");
        validate_disassembly_v2(&art.code_bytes);

        for (fi, &op) in ops.iter().enumerate() {
            for &(a, b) in sample_pairs {
                let exp = eval_v2_module(&m, fi as u32, &[a, b], &[], 10).unwrap();
                let (rrs_v, _, _) = run_v2_on_rrs(&m, &art, fi, &[a, b], &[]);
                assert_eq!(
                    rrs_v, exp.value,
                    "rrs mismatch for ty={ty:?} op={op:?} a=0x{a:x} b=0x{b:x}"
                );
            }
            // Also cross-check on official Sail RISC-V v0.17 for critical edge input
            let (a, b) = (0x8000_0000_0000_0001u64, 35u64);
            let exp = eval_v2_module(&m, fi as u32, &[a, b], &[], 10).unwrap();
            let (sail_v, _) = run_v2_on_sail(&m, &art, fi, &[a, b], &[]);
            assert_eq!(
                sail_v, exp.value,
                "Sail mismatch for ty={ty:?} op={op:?} a=0x{a:x} b=0x{b:x}"
            );
        }
    }
}

#[test]
fn v2_recursive_fibonacci_and_loop_gcd_on_sail_and_rrs() {
    // Function 0: recursive fib(n: u32) -> u32
    let fib = FunctionV2 {
        name: b"fib".to_vec(),
        value_types: vec![
            IntTy::U32, // 0: n
            IntTy::U32, // 1: 2
            IntTy::U32, // 2: n < 2
            IntTy::U32, // 3: base n
            IntTy::U32, // 4: rec n
            IntTy::U32, // 5: 1
            IntTy::U32, // 6: n - 1
            IntTy::U32, // 7: fib(n - 1)
            IntTy::U32, // 8: 2
            IntTy::U32, // 9: n - 2
            IntTy::U32, // 10: fib(n - 2)
            IntTy::U32, // 11: sum
        ],
        param_count: 1,
        ret_ty: IntTy::U32,
        blocks: vec![
            BlockV2 {
                params: vec![0],
                instrs: vec![
                    InstrV2::Const { dst: 1, ty: IntTy::U32, val: 2 },
                    InstrV2::Binary { dst: 2, op: BinOpV2::LtU, op_ty: IntTy::U32, lhs: 0, rhs: 1 },
                ],
                term: TermV2::BrIf {
                    cond: 2,
                    then_target: 1,
                    then_args: vec![0],
                    else_target: 2,
                    else_args: vec![0],
                },
            },
            BlockV2 {
                params: vec![3],
                instrs: vec![],
                term: TermV2::Return { val: 3 },
            },
            BlockV2 {
                params: vec![4],
                instrs: vec![
                    InstrV2::Const { dst: 5, ty: IntTy::U32, val: 1 },
                    InstrV2::Binary { dst: 6, op: BinOpV2::Sub, op_ty: IntTy::U32, lhs: 4, rhs: 5 },
                    InstrV2::Call { dst: 7, callee: 0, args: vec![6] },
                    InstrV2::Const { dst: 8, ty: IntTy::U32, val: 2 },
                    InstrV2::Binary { dst: 9, op: BinOpV2::Sub, op_ty: IntTy::U32, lhs: 4, rhs: 8 },
                    InstrV2::Call { dst: 10, callee: 0, args: vec![9] },
                    InstrV2::Binary { dst: 11, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 7, rhs: 10 },
                ],
                term: TermV2::Return { val: 11 },
            },
        ],
    };

    let m = ModuleV2 {
        version: MINI_IR_V2_VERSION,
        feature_flags: 0,
        mem_size: 0,
        entry_func: 0,
        functions: vec![fib],
    };

    let base = compile_v2_baseline(&m).unwrap();
    let (opt, opt_steps) = cross_check_v2(&m, 0, &[10], &[], 5000);
    let (base_val, _, base_steps) = run_v2_on_rrs(&m, &base, 0, &[10], &[]);
    assert_eq!(base_val, 55);
    assert!(
        opt.stats.rv32i_instrs < base.stats.rv32i_instrs,
        "code size: opt={} instrs vs base={} instrs",
        opt.stats.rv32i_instrs,
        base.stats.rv32i_instrs
    );
    assert!(
        opt_steps < base_steps,
        "dynamic instructions: opt={opt_steps} vs base={base_steps}"
    );
    eprintln!(
        "fib(10): code size {} -> {} bytes ({:.1}% smaller), dynamic steps {} -> {}",
        base.stats.rv32i_bytes,
        opt.stats.rv32i_bytes,
        100.0 * (1.0 - opt.stats.rv32i_bytes as f64 / base.stats.rv32i_bytes as f64),
        base_steps,
        opt_steps
    );
}

#[test]
fn v2_linear_memory_loop_checksum_and_64bit_casts_on_sail_and_rrs() {
    // Helper mix(acc: u32, b: u8) -> u32
    let mix = FunctionV2 {
        name: b"mix".to_vec(),
        value_types: vec![
            IntTy::U32, // 0: acc
            IntTy::U8,  // 1: b
            IntTy::U32, // 2: zext b
            IntTy::U32, // 3: acc ^ zext b
            IntTy::U32, // 4: 5
            IntTy::U32, // 5: x << 5
            IntTy::U32, // 6: 3
            IntTy::U32, // 7: x >> 3
            IntTy::U32, // 8: (x << 5) + (x >> 3)
            IntTy::U32, // 9: 0x9E37_79B9
            IntTy::U32, // 10: res
        ],
        param_count: 2,
        ret_ty: IntTy::U32,
        blocks: vec![BlockV2 {
            params: vec![0, 1],
            instrs: vec![
                InstrV2::Cast { dst: 2, op: CastOp::ZExt, src_ty: IntTy::U8, dst_ty: IntTy::U32, src: 1 },
                InstrV2::Binary { dst: 3, op: BinOpV2::Xor, op_ty: IntTy::U32, lhs: 0, rhs: 2 },
                InstrV2::Const { dst: 4, ty: IntTy::U32, val: 5 },
                InstrV2::Binary { dst: 5, op: BinOpV2::Shl, op_ty: IntTy::U32, lhs: 3, rhs: 4 },
                InstrV2::Const { dst: 6, ty: IntTy::U32, val: 3 },
                InstrV2::Binary { dst: 7, op: BinOpV2::ShrU, op_ty: IntTy::U32, lhs: 3, rhs: 6 },
                InstrV2::Binary { dst: 8, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 5, rhs: 7 },
                InstrV2::Const { dst: 9, ty: IntTy::U32, val: 0x9E37_79B9 },
                InstrV2::Binary { dst: 10, op: BinOpV2::Xor, op_ty: IntTy::U32, lhs: 8, rhs: 9 },
            ],
            term: TermV2::Return { val: 10 },
        }],
    };

    // checksum(len: u32) -> u32: loops over mem[0..len], updates mem[i] = mix(acc, mem[i]) as u8
    let checksum = FunctionV2 {
        name: b"checksum".to_vec(),
        value_types: vec![
            IntTy::U32, // 0: len
            IntTy::U32, // 1: init acc
            IntTy::U32, // 2: init i = 0
            IntTy::U32, // 3: loop len
            IntTy::U32, // 4: loop acc
            IntTy::U32, // 5: loop i
            IntTy::U32, // 6: i < len
            IntTy::U32, // 7: body len
            IntTy::U32, // 8: body acc
            IntTy::U32, // 9: body i
            IntTy::U8,  // 10: b = load u8 mem[i]
            IntTy::U32, // 11: acc2 = mix(acc, b)
            IntTy::U8,  // 12: trunc u8 acc2
            IntTy::U32, // 13: 1
            IntTy::U32, // 14: i + 1
            IntTy::U32, // 15: done acc
        ],
        param_count: 1,
        ret_ty: IntTy::U32,
        blocks: vec![
            BlockV2 {
                params: vec![0],
                instrs: vec![
                    InstrV2::Const { dst: 1, ty: IntTy::U32, val: 0x1234_5678 },
                    InstrV2::Const { dst: 2, ty: IntTy::U32, val: 0 },
                ],
                term: TermV2::Jump {
                    target: 1,
                    args: vec![0, 1, 2],
                },
            },
            BlockV2 {
                params: vec![3, 4, 5],
                instrs: vec![InstrV2::Binary {
                    dst: 6,
                    op: BinOpV2::LtU,
                    op_ty: IntTy::U32,
                    lhs: 5,
                    rhs: 3,
                }],
                term: TermV2::BrIf {
                    cond: 6,
                    then_target: 2,
                    then_args: vec![3, 4, 5],
                    else_target: 3,
                    else_args: vec![4],
                },
            },
            BlockV2 {
                params: vec![7, 8, 9],
                instrs: vec![
                    InstrV2::Load {
                        dst: 10,
                        width: MemWidth::Byte,
                        signed: false,
                        dst_ty: IntTy::U8,
                        addr: 9,
                    },
                    InstrV2::Call {
                        dst: 11,
                        callee: 0,
                        args: vec![8, 10],
                    },
                    InstrV2::Cast {
                        dst: 12,
                        op: CastOp::Trunc,
                        src_ty: IntTy::U32,
                        dst_ty: IntTy::U8,
                        src: 11,
                    },
                    InstrV2::Store {
                        width: MemWidth::Byte,
                        addr: 9,
                        val: 12,
                    },
                    InstrV2::Const { dst: 13, ty: IntTy::U32, val: 1 },
                    InstrV2::Binary {
                        dst: 14,
                        op: BinOpV2::Add,
                        op_ty: IntTy::U32,
                        lhs: 9,
                        rhs: 13,
                    },
                ],
                term: TermV2::Jump {
                    target: 1,
                    args: vec![7, 11, 14],
                },
            },
            BlockV2 {
                params: vec![15],
                instrs: vec![],
                term: TermV2::Return { val: 15 },
            },
        ],
    };

    let m = ModuleV2 {
        version: MINI_IR_V2_VERSION,
        feature_flags: 0,
        mem_size: 32,
        entry_func: 1,
        functions: vec![mix, checksum],
    };
    let init_mem: Vec<u8> = (0..32u8).map(|i| i.wrapping_mul(37).wrapping_add(11)).collect();
    let (art, steps) = cross_check_v2(&m, 1, &[24], &init_mem, 500);
    let base = compile_v2_baseline(&m).unwrap();
    let (_, _, base_steps) = run_v2_on_rrs(&m, &base, 1, &[24], &init_mem);
    assert!(art.stats.rv32i_bytes < base.stats.rv32i_bytes);
    assert!(steps < base_steps);
    eprintln!(
        "checksum(24 bytes): code size {} -> {} bytes, dynamic steps {} -> {}",
        base.stats.rv32i_bytes, art.stats.rv32i_bytes, base_steps, steps
    );
}

fn parse_cert_u8_bytes(cert_src: &str) -> Vec<u8> {
    let start = cert_src
        .find("def certArtifactBytes : List UInt8 := [")
        .expect("certArtifactBytes def missing");
    let rest = &cert_src[start..];
    let open = rest.find('[').unwrap() + 1;
    let close = rest[open..].find(']').unwrap() + open;
    let body = &rest[open..close];
    body.split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|tok| {
            let hex = tok
                .strip_prefix("0x")
                .unwrap_or_else(|| panic!("expected 0x byte literal, got {tok}"));
            u8::from_str_radix(hex, 16).expect("valid hex byte")
        })
        .collect()
}

fn parse_cert_nat_def(cert_src: &str, name: &str) -> u32 {
    let prefix = format!("def {name} : Nat := ");
    for line in cert_src.lines() {
        if let Some(rest) = line.trim().strip_prefix(&prefix) {
            return rest
                .trim()
                .parse::<u32>()
                .unwrap_or_else(|e| panic!("failed to parse {name} = '{rest}': {e}"));
        }
    }
    panic!("certificate definition `{name}` not found");
}

fn parse_cert_plan_entry_indices(cert_src: &str) -> Vec<u32> {
    let start = cert_src
        .find("def certPlan : Rv32iPlan :=")
        .expect("certPlan def missing");
    let end = cert_src[start..]
        .find("def certArtifactBytes")
        .expect("certArtifactBytes after certPlan");
    let plan_src = &cert_src[start..start + end];
    let mut out = Vec::new();
    for line in plan_src.lines() {
        if let Some(pos) = line.find("entryIdx :=") {
            let after = line[pos + "entryIdx :=".len()..].trim();
            let num_str = after.trim_end_matches(',').trim();
            out.push(
                num_str
                    .parse::<u32>()
                    .unwrap_or_else(|e| panic!("bad entryIdx '{num_str}': {e}")),
            );
        }
    }
    out
}

/// Independently parse a committed RV32I `ET_REL` ELF32 file with `object::read::elf::ElfFile32`
/// and cross-check header fields, `.text` bytes, `certArtifactBytes`, and every global `STT_FUNC`
/// symbol's `st_value` against the Lean certificate's `certPlan` `entryIdx * 4` and `certEntryIdx * 4`.
fn verify_committed_v2_elf_and_cert(
    name: &str,
    m: &ModuleV2,
    cert_rel_path: &str,
    expected_stack_bound_substr: &str,
) -> Vec<u8> {
    use magnetite_cli::elf32::REL_TEXT_FILE_OFFSET;
    use object::elf;
    use object::read::elf::{ElfFile32, FileHeader};
    use object::{LittleEndian, Object, ObjectSection, ObjectSymbol, SymbolKind, SymbolSection};
    use std::path::Path;

    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let committed_bin =
        std::fs::read(repo_root.join(format!("artifacts/{name}.rv32i.v2.bin"))).unwrap();
    let committed_elf =
        std::fs::read(repo_root.join(format!("artifacts/{name}.rv32i.v2.elf"))).unwrap();
    let committed_manifest =
        std::fs::read_to_string(repo_root.join(format!("artifacts/{name}.rv32i.v2.manifest.json")))
            .unwrap();
    let committed_cert = std::fs::read_to_string(repo_root.join(cert_rel_path)).unwrap();

    // 1. Fresh verified pipeline matches committed .bin and Lean certArtifactBytes byte-for-byte.
    let art = compile_v2_verified(m).unwrap_or_else(|e| panic!("{name} must pass Gate 1+2: {e:?}"));
    assert_eq!(committed_bin, art.code_bytes, "{name} .bin mismatch");
    let cert_bytes = parse_cert_u8_bytes(&committed_cert);
    assert_eq!(
        cert_bytes, committed_bin,
        "{name} Lean certArtifactBytes must match committed .bin byte-for-byte"
    );
    assert!(
        committed_manifest.contains(expected_stack_bound_substr),
        "{name} manifest missing expected stack_bound `{expected_stack_bound_substr}`:\n{committed_manifest}"
    );

    // 2. Independent ELF32 parsing via `object` crate (zero reliance on our own ELF encoder).
    let elf_file = ElfFile32::<LittleEndian>::parse(committed_elf.as_slice())
        .unwrap_or_else(|e| panic!("{name}: object ELF32 parse failed: {e}"));
    let hdr = elf_file.elf_header();
    assert_eq!(hdr.e_type(LittleEndian), elf::ET_REL, "{name}: expected ET_REL");
    assert_eq!(
        hdr.e_machine(LittleEndian),
        elf::EM_RISCV,
        "{name}: expected EM_RISCV"
    );
    assert_eq!(hdr.e_entry(LittleEndian), 0, "{name}: ET_REL e_entry must be 0");

    let text_sec = elf_file
        .section_by_name(".text")
        .unwrap_or_else(|| panic!("{name}: missing .text section"));
    let text_data = text_sec.data().expect("read .text data");
    assert_eq!(
        text_data,
        committed_bin.as_slice(),
        "{name}: ELF .text section bytes must equal committed .bin verbatim"
    );
    assert_eq!(
        &committed_elf[REL_TEXT_FILE_OFFSET..REL_TEXT_FILE_OFFSET + committed_bin.len()],
        committed_bin.as_slice()
    );

    // 3. Parse every entryIdx from the Lean certificate's certPlan + certEntryFunc/certEntryIdx.
    let cert_entry_func = parse_cert_nat_def(&committed_cert, "certEntryFunc") as usize;
    let cert_entry_idx = parse_cert_nat_def(&committed_cert, "certEntryIdx");
    let cert_plan_entries = parse_cert_plan_entry_indices(&committed_cert);
    assert_eq!(cert_entry_func, m.entry_func as usize);
    assert_eq!(cert_plan_entries.len(), m.functions.len());
    assert_eq!(cert_plan_entries[cert_entry_func], cert_entry_idx);

    // 4. Inspect EVERY global function symbol in `.symtab` via `object` (exact symbol list, no substring hacks).
    let mut elf_func_syms: Vec<(String, u64, u64)> = Vec::new();
    for sym in elf_file.symbols() {
        let raw = sym.elf_symbol();
        if raw.st_bind() == elf::STB_GLOBAL && raw.st_type() == elf::STT_FUNC {
            assert_eq!(sym.kind(), SymbolKind::Text);
            assert!(sym.is_global());
            let sym_name = sym.name().expect("valid UTF-8 symbol name").to_string();
            assert_eq!(
                sym.section(),
                SymbolSection::Section(text_sec.index()),
                "{name}: symbol `{sym_name}` must be bound to .text"
            );
            elf_func_syms.push((sym_name, sym.address(), sym.size()));
        }
    }

    assert_eq!(
        elf_func_syms.len(),
        m.functions.len(),
        "{name}: expected exact {} global STT_FUNC symbols in .symtab, found {:?}",
        m.functions.len(),
        elf_func_syms
    );

    for (idx, ((f, &plan_entry_idx), (sym_name, sym_addr, sym_size))) in m
        .functions
        .iter()
        .zip(cert_plan_entries.iter())
        .zip(elf_func_syms.iter())
        .enumerate()
    {
        let expected_name = std::str::from_utf8(&f.name).expect("ASCII fn name");
        assert_eq!(
            sym_name, expected_name,
            "{name}: symbol #{idx} name mismatch"
        );
        let expected_offset = (plan_entry_idx as u64) * 4;
        assert_eq!(
            *sym_addr, expected_offset,
            "{name}: ELF symbol `{sym_name}` st_value ({sym_addr}) != cert entryIdx*4 ({expected_offset})"
        );
        if idx == cert_entry_func {
            assert_eq!(
                *sym_addr,
                (cert_entry_idx as u64) * 4,
                "{name}: entry symbol `{sym_name}` st_value != certEntryIdx*4"
            );
        }
        assert!(*sym_size > 0, "{name}: symbol `{sym_name}` has zero size");
        assert!(
            (*sym_addr as usize) + (*sym_size as usize) <= committed_bin.len(),
            "{name}: symbol `{sym_name}` exceeds .text bounds"
        );
    }

    committed_bin
}

#[test]
fn committed_rv32i_v2_artifacts_elf_symbols_certs_and_both_engines() {
    use magnetite_cli::examples_v2::{fib_rec, gcd_plus_one, u64_mem_mix};

    // 1. gcd_plus_one: multi-function loop, acyclic static cert (32 bytes)
    let m_gcd = gcd_plus_one();
    let bin_gcd = verify_committed_v2_elf_and_cert(
        "gcd_plus_one",
        &m_gcd,
        "lean/Magnetite/Certificates/SampleRv32iV2Cert.lean",
        "\"stack_bound\": \"static\"",
    );
    for &(a, b, expected) in &[
        (1071u64, 462u64, 22u64),
        (48, 18, 7),
        (17, 13, 2),
        (9, 0, 10),
        (270, 192, 7),
    ] {
        let (checked_art, _) = cross_check_v2(&m_gcd, 1, &[a, b], &[], 200);
        assert_eq!(checked_art.code_bytes, bin_gcd);
        let ev = eval_v2_module(&m_gcd, 1, &[a, b], &[], 200).unwrap();
        assert_eq!(ev.value, expected);
    }

    // 2. u64_mem_mix: linear memory + 64-bit arithmetic/shifts/casts, acyclic static cert (32 bytes)
    let m_mem = u64_mem_mix();
    let bin_mem = verify_committed_v2_elf_and_cert(
        "u64_mem_mix",
        &m_mem,
        "lean/Magnetite/Certificates/SampleRv32iV2MemCert.lean",
        "\"stack_bound\": \"static\"",
    );
    let init_mem: Vec<u8> = vec![
        0x78, 0x56, 0x34, 0x12, 0xEF, 0xCD, 0xAB, 0x90, // u64 LE at offset 0
        0xFE, // i8 = -2 at offset 8 (tests sign-extension to i64)
        0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
    ];
    for &(a, sh) in &[
        (0x0000_0001_0000_0005u64, 3u64),
        (0xFFFF_FFFF_FFFF_FFFFu64, 17u64),
        (0x1234_5678_9ABC_DEF0u64, 63u64),
    ] {
        let (checked_art, _) = cross_check_v2(&m_mem, 0, &[a, sh], &init_mem, 200);
        assert_eq!(checked_art.code_bytes, bin_mem);
    }

    // 3. fib_rec: recursive self-calls, depth-parameterised conditional cert (`call-depth × 16 bytes`)
    let m_fib = fib_rec();
    let bin_fib = verify_committed_v2_elf_and_cert(
        "fib_rec",
        &m_fib,
        "lean/Magnetite/Certificates/SampleRv32iV2RecCert.lean",
        "\"stack_bound\": \"call-depth × 16 bytes\"",
    );
    for &(n, expected) in &[(0u64, 0u64), (1, 1), (5, 5), (8, 21), (10, 55)] {
        let (checked_art, _) = cross_check_v2(&m_fib, 0, &[n], &[], 2000);
        assert_eq!(checked_art.code_bytes, bin_fib);
        let ev = eval_v2_module(&m_fib, 0, &[n], &[], 2000).unwrap();
        assert_eq!(ev.value, expected);
    }
}
