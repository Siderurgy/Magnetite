//! Dual-engine RV32I runtime compatibility, ABI/stack-isolation, disassembly,
//! and DAL-A branch-traceability tests.
//!
//! Executes the exact unmodified RV32I `.text` machine-code bytes emitted by
//! `magnetite_rv32i_core::compile_module_with_config` on TWO independent RV32I
//! reference engines:
//! 1. The pinned official RISC-V International Sail golden reference simulator
//!    (`riscv/sail-riscv` v0.17, `.tools/sail-riscv/bin/sail_riscv_sim --rv32`);
//! 2. `rrs-lib = 0.1.0` (pure-Rust RV32I ISS with unified byte-addressed RAM,
//!    write-journal stack-isolation checks, and dynamic branch PC tracing);
//! plus a third independent RV32I decoder (`riscv-decode = 0.2.3`), cross-checked
//! against `magnetite_ir::eval_module`.

#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use magnetite_cli::elf32::{wrap_rv32i_relocatable_elf32, REL_TEXT_FILE_OFFSET};
use magnetite_cli::examples::{all_examples, find_example};
use magnetite_ir::{eval_module, BinOp, Expr, Function, Module, MINI_IR_VERSION};
use magnetite_rv32i_core::{
    compile_module, compile_module_with_config, CompiledRv32i, Rv32iCompileError, Rv32iConfig,
};
use riscv_decode::Instruction as DecodedInstr;
use rrs_lib::instruction_executor::InstructionExecutor;
use rrs_lib::{HartState, MemAccessSize, Memory};

/// The 12 ILP32 callee-saved register indices (`s0..s11`: `x8`, `x9`, `x18..x27`).
const CALLEE_SAVED_REGS: [usize; 12] = [8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27];

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn sentinel_for_reg(r: usize) -> u32 {
    0xA500_0000 ^ ((r as u32) * 0x0101_0101) ^ 0x005A_C33C
}

fn canary_byte(addr: u32) -> u8 {
    addr.wrapping_mul(131).wrapping_add(0x5A) as u8
}

fn repo_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir.parent().unwrap().parent().unwrap().to_path_buf()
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

/// Validate every emitted 32-bit word with `riscv-decode` and check every DAL-A
/// `BranchTraceEntry` against the decoded `beq` and join `jal` instructions.
fn validate_disassembly_and_branch_table(compiled: &CompiledRv32i) {
    assert_eq!(
        compiled.code_bytes.len() % 4,
        0,
        "RV32I code length must be a multiple of 4"
    );
    assert!(
        !compiled.code_bytes.is_empty(),
        "RV32I code must be non-empty"
    );
    assert_eq!(
        compiled.frame_bytes % 16,
        0,
        "frame_bytes must be 16-byte aligned"
    );
    assert!(
        compiled.frame_bytes <= 336,
        "frame_bytes must be within profile bound (<= 336)"
    );

    for (idx, chunk) in compiled.code_bytes.chunks_exact(4).enumerate() {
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
            | DecodedInstr::Lw(_)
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

    for (idx, entry) in compiled.branch_table.iter().enumerate() {
        assert_eq!(entry.if_index, idx as u32);
        assert_eq!(entry.beq_pc_offset % 4, 0);
        assert_eq!(entry.else_pc_offset % 4, 0);
        assert_eq!(entry.join_pc_offset % 4, 0);
        assert!(entry.beq_pc_offset + 8 <= entry.else_pc_offset);
        assert!(entry.else_pc_offset <= entry.join_pc_offset);
        assert!((entry.join_pc_offset as usize) <= compiled.code_bytes.len());

        let beq_off = entry.beq_pc_offset as usize;
        let beq_word = u32::from_le_bytes(
            compiled.code_bytes[beq_off..beq_off + 4]
                .try_into()
                .unwrap(),
        );
        match riscv_decode::decode(beq_word).expect("decode beq") {
            DecodedInstr::Beq(b) => {
                assert_eq!(b.rs1(), 10, "beq rs1 must be a0 (x10)");
                assert_eq!(b.rs2(), 0, "beq rs2 must be zero (x0)");
                assert_eq!(
                    b.imm(),
                    entry.else_pc_offset - entry.beq_pc_offset,
                    "beq offset must match else_pc_offset - beq_pc_offset"
                );
            }
            other => panic!("expected Beq at beq_pc_offset={beq_off}, got {other:?}"),
        }

        let jal_off = (entry.else_pc_offset - 4) as usize;
        let jal_word = u32::from_le_bytes(
            compiled.code_bytes[jal_off..jal_off + 4]
                .try_into()
                .unwrap(),
        );
        match riscv_decode::decode(jal_word).expect("decode jal") {
            DecodedInstr::Jal(j) => {
                assert_eq!(j.rd(), 0, "join jal rd must be zero (x0)");
                assert_eq!(
                    j.imm(),
                    entry.join_pc_offset - (entry.else_pc_offset - 4),
                    "join jal offset must match join_pc_offset - (else_pc_offset - 4)"
                );
            }
            other => panic!("expected Jal at else_pc_offset-4={jal_off}, got {other:?}"),
        }
    }
}

// ============================================================================
// Engine 2: Pure-Rust `rrs-lib` 0.1.0 with unified RAM + write-journal tracking
// ============================================================================

struct RecordingRam {
    data: Vec<u8>,
    writes: Vec<(u32, usize)>,
}

impl RecordingRam {
    fn new_with_canaries(size: usize) -> Self {
        let data = (0..size as u32).map(canary_byte).collect();
        Self {
            data,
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

/// Execute raw RV32I `.text` bytes directly in unified RAM on `rrs-lib = 0.1.0`.
/// Verifies return address, ILP32 ABI preservation (`sp`, `ra`, `s0..s11`),
/// exact bounded write-journal stack isolation, `.text` non-modification, canary
/// integrity, bounded step count, and dynamic branch PC transitions.
fn run_on_rrs(compiled: &CompiledRv32i, args: &[u32]) -> (u32, Vec<u32>) {
    const RAM_SIZE: usize = 64 * 1024;
    const BASE_PC: u32 = 0x1000;
    const RETURN_PC: u32 = 0x0200;
    const INIT_SP: u32 = 0x8000;

    let mut ram = RecordingRam::new_with_canaries(RAM_SIZE);
    ram.load_bytes_untracked(BASE_PC, &compiled.code_bytes);

    let mut hart = HartState::new();
    hart.pc = BASE_PC;
    hart.registers[1] = RETURN_PC; // ra
    hart.registers[2] = INIT_SP; // sp
    for (i, &arg) in args.iter().enumerate() {
        hart.registers[10 + i] = arg; // a0..a3
    }
    for &r in &CALLEE_SAVED_REGS {
        hart.registers[r] = sentinel_for_reg(r);
    }

    let max_steps = compiled.code_bytes.len() / 4;
    let mut visited_pcs = Vec::with_capacity(max_steps + 1);
    visited_pcs.push(hart.pc);

    let mut steps = 0usize;
    while hart.pc != RETURN_PC {
        assert!(
            steps < max_steps,
            "rrs-lib exceeded instruction budget ({max_steps}) at pc=0x{:08X}",
            hart.pc
        );
        let mut exec = InstructionExecutor {
            hart_state: &mut hart,
            mem: &mut ram,
        };
        exec.step()
            .unwrap_or_else(|e| panic!("rrs-lib trapped unexpectedly at pc=0x{:08X}: {e:?}", hart.pc));
        steps += 1;
        visited_pcs.push(hart.pc);
    }

    assert_eq!(hart.pc, RETURN_PC, "rrs-lib: final pc must equal ra");
    assert_eq!(hart.registers[0], 0, "rrs-lib: x0 must remain zero");
    assert_eq!(hart.registers[1], RETURN_PC, "rrs-lib: ra must be preserved");
    assert_eq!(hart.registers[2], INIT_SP, "rrs-lib: sp must be restored");
    for &r in &CALLEE_SAVED_REGS {
        assert_eq!(
            hart.registers[r],
            sentinel_for_reg(r),
            "rrs-lib: callee-saved register x{r} was clobbered"
        );
    }

    // Verify EVERY recorded write stayed strictly inside [INIT_SP - frame_bytes, INIT_SP).
    let frame_low = INIT_SP - compiled.frame_bytes;
    for &(addr, width) in &ram.writes {
        for b in 0..width as u32 {
            let byte_addr = addr + b;
            assert!(
                byte_addr >= frame_low && byte_addr < INIT_SP,
                "rrs-lib: out-of-frame write at 0x{byte_addr:08X} (allowed: [0x{frame_low:08X}, 0x{INIT_SP:08X}))"
            );
        }
    }

    // Verify .text bytes in unified RAM were never modified and all canaries outside frame hold.
    let code_end = BASE_PC + compiled.code_bytes.len() as u32;
    assert_eq!(
        &ram.data[BASE_PC as usize..code_end as usize],
        compiled.code_bytes.as_slice(),
        "rrs-lib: .text in unified RAM was modified"
    );
    for addr in 0..(RAM_SIZE as u32) {
        let in_code = addr >= BASE_PC && addr < code_end;
        let in_frame = addr >= frame_low && addr < INIT_SP;
        if !in_code && !in_frame {
            assert_eq!(
                ram.data[addr as usize],
                canary_byte(addr),
                "rrs-lib: memory outside frame corrupted at 0x{addr:08X}"
            );
        }
    }

    // Verify dynamic branch PC transitions match the DAL-A branch traceability table.
    for pair in visited_pcs.windows(2) {
        let (cur_pc, next_pc) = (pair[0], pair[1]);
        for entry in &compiled.branch_table {
            if cur_pc == BASE_PC + entry.beq_pc_offset {
                assert!(
                    next_pc == BASE_PC + entry.beq_pc_offset + 4
                        || next_pc == BASE_PC + entry.else_pc_offset,
                    "rrs-lib: beq at 0x{cur_pc:08X} jumped to unexpected 0x{next_pc:08X}"
                );
            }
            if cur_pc == BASE_PC + entry.else_pc_offset - 4 {
                assert_eq!(
                    next_pc,
                    BASE_PC + entry.join_pc_offset,
                    "rrs-lib: join jal at 0x{cur_pc:08X} jumped to unexpected 0x{next_pc:08X}"
                );
            }
        }
    }

    (hart.registers[10], visited_pcs)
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

fn enc_lw(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0xFFF) << 20) | (rs1 << 15) | (0b010 << 12) | (rd << 7) | 0x03
}

fn enc_sw(rs1: u32, rs2: u32, imm: i32) -> u32 {
    let u = (imm as u32) & 0xFFF;
    ((u >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (0b010 << 12) | ((u & 0x1F) << 7) | 0x23
}

fn enc_jal(rd: u32, offset: i32) -> u32 {
    let imm = offset as u32;
    let b20 = (imm >> 20) & 0x1;
    let b10_1 = (imm >> 1) & 0x3FF;
    let b11 = (imm >> 11) & 0x1;
    let b19_12 = (imm >> 12) & 0xFF;
    (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | (rd << 7) | 0x6F
}

fn emit_li_harness(words: &mut Vec<u32>, rd: u32, val: u32) {
    let low = (val & 0xFFF) as i32;
    let low_signed = if low >= 2048 { low - 4096 } else { low };
    let hi = val.wrapping_sub(low_signed as u32);
    words.push(enc_lui(rd, hi));
    words.push(enc_addi(rd, rd, low_signed));
}

/// Build a minimal standalone `ET_EXEC` ELF32 test harness image for `sail_riscv_sim --rv32`
/// with two `PT_LOAD` segments (caller trampoline at `trampoline_addr` + unmodified compiled
/// `.text` at `code_addr`) and `begin_signature`/`end_signature` symbols for structured output.
fn build_sail_harness_elf32(
    trampoline_bytes: &[u8],
    trampoline_addr: u32,
    code_bytes: &[u8],
    code_addr: u32,
    sig_start: u32,
    sig_end: u32,
) -> Vec<u8> {
    let tramp_off = 52 + 2 * 32u32;
    let code_off = tramp_off + trampoline_bytes.len() as u32;
    let sym_off = (code_off + code_bytes.len() as u32 + 3) & !3;
    let sym_len = 3 * 16u32;
    let strtab = b"\0begin_signature\0end_signature\0";
    let str_off = sym_off + sym_len;
    let shstrtab = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    let shstr_off = str_off + strtab.len() as u32;
    let shoff = (shstr_off + shstrtab.len() as u32 + 3) & !3;

    let mut out = Vec::with_capacity(shoff as usize + 5 * 40);
    // ELF32 header (ET_EXEC, EM_RISCV)
    out.extend_from_slice(&[
        0x7F, b'E', b'L', b'F', 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ]);
    out.extend_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    out.extend_from_slice(&243u16.to_le_bytes()); // EM_RISCV
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&trampoline_addr.to_le_bytes()); // e_entry
    out.extend_from_slice(&52u32.to_le_bytes()); // e_phoff
    out.extend_from_slice(&shoff.to_le_bytes()); // e_shoff
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&52u16.to_le_bytes());
    out.extend_from_slice(&32u16.to_le_bytes());
    out.extend_from_slice(&2u16.to_le_bytes()); // 2 PT_LOAD segments
    out.extend_from_slice(&40u16.to_le_bytes());
    out.extend_from_slice(&5u16.to_le_bytes());
    out.extend_from_slice(&4u16.to_le_bytes());

    // PT_LOAD 0: trampoline
    for v in [
        1u32,
        tramp_off,
        trampoline_addr,
        trampoline_addr,
        trampoline_bytes.len() as u32,
        trampoline_bytes.len() as u32,
        5,
        4,
    ] {
        out.extend_from_slice(&v.to_le_bytes());
    }
    // PT_LOAD 1: unmodified verified .text
    for v in [
        1u32,
        code_off,
        code_addr,
        code_addr,
        code_bytes.len() as u32,
        code_bytes.len() as u32,
        5,
        4,
    ] {
        out.extend_from_slice(&v.to_le_bytes());
    }

    out.extend_from_slice(trampoline_bytes);
    out.extend_from_slice(code_bytes);
    while out.len() < sym_off as usize {
        out.push(0);
    }

    // .symtab: STN_UNDEF, begin_signature, end_signature (SHN_ABS = 0xFFF1)
    let mut push_sym = |name: u32, val: u32, info: u8, shndx: u16| {
        out.extend_from_slice(&name.to_le_bytes());
        out.extend_from_slice(&val.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.push(info);
        out.push(0);
        out.extend_from_slice(&shndx.to_le_bytes());
    };
    push_sym(0, 0, 0, 0);
    push_sym(1, sig_start, 0x10, 0xFFF1);
    push_sym(17, sig_end, 0x10, 0xFFF1);

    out.extend_from_slice(strtab);
    out.extend_from_slice(shstrtab);
    while out.len() < shoff as usize {
        out.push(0);
    }

    let mut push_shdr = |vals: [u32; 10]| {
        for v in vals {
            out.extend_from_slice(&v.to_le_bytes());
        }
    };
    push_shdr([0; 10]);
    push_shdr([
        1,
        1,
        6,
        trampoline_addr,
        tramp_off,
        trampoline_bytes.len() as u32,
        0,
        0,
        4,
        0,
    ]);
    push_shdr([7, 2, 0, 0, sym_off, sym_len, 3, 1, 4, 16]);
    push_shdr([15, 3, 0, 0, str_off, strtab.len() as u32, 0, 0, 1, 0]);
    push_shdr([23, 3, 0, 0, shstr_off, shstrtab.len() as u32, 0, 0, 1, 0]);

    out
}

/// Run a batch of argument vectors against the unmodified compiled `.text` on the pinned
/// official RISC-V Sail reference simulator (`sail-riscv` v0.17, `--rv32`).
/// For every test vector, verifies:
/// - zero architectural exceptions (`--trace-exception` empty),
/// - bounded total instruction count (`--inst-limit`),
/// - exact return address `ra`, restored `sp`, all 12 callee-saved registers `s0..s11`,
/// - untouched guard canaries immediately below `[INIT_SP - frame_bytes, INIT_SP)` and at `INIT_SP`,
/// - returns the list of `a0` results.
fn run_batch_on_sail(compiled: &CompiledRv32i, test_cases: &[Vec<u32>]) -> Vec<u32> {
    const TRAMPOLINE_ADDR: u32 = 0x8000_0000;
    const CODE_ADDR: u32 = 0x8001_0000;
    const INIT_SP: u32 = 0x8002_0000;
    const SIG_BASE: u32 = 0x8003_0000;
    const CANARY_BELOW_VAL: u32 = 0xDEAD_C0DE;
    const CANARY_ABOVE_VAL: u32 = 0xBEEF_F00D;
    // Per test case signature record: [a0, sp, ra, s0..s11 (12 words), canary_below, canary_above] = 17 words.
    const WORDS_PER_CASE: usize = 17;

    let canary_below_addr = INIT_SP - compiled.frame_bytes - 4;
    let canary_above_addr = INIT_SP;

    let mut words: Vec<u32> = Vec::new();
    let mut expected_ret_pcs: Vec<u32> = Vec::with_capacity(test_cases.len());

    // Keep signature cursor in t6 (x31) across cases — note caller-saved, so reload after each call.
    for (case_idx, args) in test_cases.iter().enumerate() {
        // Initialize stack guard canaries outside [INIT_SP - frame_bytes, INIT_SP).
        emit_li_harness(&mut words, 5, canary_below_addr); // t0
        emit_li_harness(&mut words, 6, CANARY_BELOW_VAL); // t1
        words.push(enc_sw(5, 6, 0));
        emit_li_harness(&mut words, 5, canary_above_addr);
        emit_li_harness(&mut words, 6, CANARY_ABOVE_VAL);
        words.push(enc_sw(5, 6, 0));

        // Initialize sp, s0..s11 sentinels, and a0..a3 arguments.
        emit_li_harness(&mut words, 2, INIT_SP);
        for &r in &CALLEE_SAVED_REGS {
            emit_li_harness(&mut words, r as u32, sentinel_for_reg(r));
        }
        for (i, &arg) in args.iter().enumerate() {
            emit_li_harness(&mut words, (10 + i) as u32, arg);
        }

        // Call exact unmodified verified .text at CODE_ADDR.
        let call_pc = TRAMPOLINE_ADDR + (words.len() as u32) * 4;
        let call_offset = (CODE_ADDR as i32) - (call_pc as i32);
        words.push(enc_jal(1, call_offset)); // jal ra, CODE_ADDR
        let ret_pc = TRAMPOLINE_ADDR + (words.len() as u32) * 4;
        expected_ret_pcs.push(ret_pc);

        // Record [a0, sp, ra, s0..s11, canary_below, canary_above] into signature buffer.
        let rec_addr = SIG_BASE + ((case_idx * WORDS_PER_CASE * 4) as u32);
        emit_li_harness(&mut words, 5, rec_addr); // t0 = rec_addr
        words.push(enc_sw(5, 10, 0)); // a0
        words.push(enc_sw(5, 2, 4)); // sp
        words.push(enc_sw(5, 1, 8)); // ra
        for (j, &r) in CALLEE_SAVED_REGS.iter().enumerate() {
            words.push(enc_sw(5, r as u32, ((3 + j) * 4) as i32));
        }
        // Read back both guard canaries and store into signature.
        emit_li_harness(&mut words, 6, canary_below_addr);
        words.push(enc_lw(7, 6, 0)); // t2 = *canary_below_addr
        words.push(enc_sw(5, 7, 15 * 4));
        emit_li_harness(&mut words, 6, canary_above_addr);
        words.push(enc_lw(7, 6, 0)); // t2 = *canary_above_addr
        words.push(enc_sw(5, 7, 16 * 4));
    }

    let stop_pc = TRAMPOLINE_ADDR + (words.len() as u32) * 4;
    words.push(0x0000_0013); // nop at stop_pc

    let harness_instrs = words.len();
    let max_fn_instrs = compiled.code_bytes.len() / 4;
    let inst_limit = harness_instrs + test_cases.len() * max_fn_instrs + 16;

    assert!(
        (words.len() * 4) < (CODE_ADDR - TRAMPOLINE_ADDR) as usize,
        "Sail harness exceeded trampoline region"
    );

    let mut tramp_bytes = Vec::with_capacity(words.len() * 4);
    for w in words {
        tramp_bytes.extend_from_slice(&w.to_le_bytes());
    }

    let sig_end = SIG_BASE + ((test_cases.len() * WORDS_PER_CASE * 4) as u32);
    let elf_bytes = build_sail_harness_elf32(
        &tramp_bytes,
        TRAMPOLINE_ADDR,
        &compiled.code_bytes,
        CODE_ADDR,
        SIG_BASE,
        sig_end,
    );

    let uniq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = std::env::temp_dir().join(format!(
        "magnetite-sail-{}-{uniq}",
        std::process::id()
    ));
    std::fs::create_dir_all(&tmp_dir).expect("create temp dir for Sail");
    let elf_path = tmp_dir.join("harness.elf");
    let sig_path = tmp_dir.join("sig.txt");
    let trace_path = tmp_dir.join("exceptions.txt");
    std::fs::write(&elf_path, &elf_bytes).expect("write Sail harness ELF");

    let output = Command::new(sail_sim_path())
        .arg("--rv32")
        .arg("--stop-at-pc")
        .arg(format!("0x{stop_pc:08x}"))
        .arg("--inst-limit")
        .arg(inst_limit.to_string())
        .arg("--test-signature")
        .arg(&sig_path)
        .arg("--signature-granularity")
        .arg("4")
        .arg("--trace-exception")
        .arg("--trace-output")
        .arg(&trace_path)
        .arg(&elf_path)
        .output()
        .expect("invoke pinned sail_riscv_sim");

    let sig_text = std::fs::read_to_string(&sig_path).unwrap_or_default();
    let exc_trace = std::fs::read_to_string(&trace_path).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&tmp_dir);

    assert!(
        output.status.success(),
        "sail_riscv_sim exited with {:?}\nstdout: {}\nstderr: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        exc_trace.trim().is_empty(),
        "sail_riscv_sim recorded architectural exception(s):\n{exc_trace}"
    );

    let sig_words: Vec<u32> = sig_text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| u32::from_str_radix(l.trim(), 16).expect("parse hex signature word"))
        .collect();
    assert_eq!(
        sig_words.len(),
        test_cases.len() * WORDS_PER_CASE,
        "unexpected Sail signature length"
    );

    let mut results = Vec::with_capacity(test_cases.len());
    for (case_idx, expected_ra) in expected_ret_pcs.iter().enumerate() {
        let rec = &sig_words[case_idx * WORDS_PER_CASE..(case_idx + 1) * WORDS_PER_CASE];
        let a0 = rec[0];
        let sp = rec[1];
        let ra = rec[2];
        assert_eq!(sp, INIT_SP, "sail: sp not restored on case {case_idx}");
        assert_eq!(ra, *expected_ra, "sail: ra not preserved on case {case_idx}");
        for (j, &r) in CALLEE_SAVED_REGS.iter().enumerate() {
            assert_eq!(
                rec[3 + j],
                sentinel_for_reg(r),
                "sail: callee-saved register x{r} clobbered on case {case_idx}"
            );
        }
        assert_eq!(
            rec[15], CANARY_BELOW_VAL,
            "sail: stack underflow canary corrupted on case {case_idx}"
        );
        assert_eq!(
            rec[16], CANARY_ABOVE_VAL,
            "sail: stack overflow canary corrupted on case {case_idx}"
        );
        results.push(a0);
    }

    results
}

/// Compile `module` to RV32I, validate disassembly + branch table with `riscv-decode`,
/// and cross-check official Sail RISC-V v0.17, `rrs-lib`, and `magnetite_ir::eval_module`
/// on every input vector.
fn verify_module_on_both_engines(module: &Module, test_cases: &[Vec<u32>]) -> CompiledRv32i {
    let compiled = compile_module_with_config(module, &Rv32iConfig::milestone2())
        .expect("module should compile under Rv32iConfig::milestone2");
    validate_disassembly_and_branch_table(&compiled);

    let sail_results = run_batch_on_sail(&compiled, test_cases);
    for (idx, args) in test_cases.iter().enumerate() {
        let expected = eval_module(module, args).expect("MiniIR eval_module should succeed");
        let (rrs_res, _) = run_on_rrs(&compiled, args);
        assert_eq!(
            sail_results[idx], expected,
            "Sail RISC-V mismatch on args {args:?}: got {}, expected {expected}",
            sail_results[idx]
        );
        assert_eq!(
            rrs_res, expected,
            "rrs-lib mismatch on args {args:?}: got {rrs_res}, expected {expected}"
        );
    }

    compiled
}

fn single_fn_module(name: &[u8], param_count: u32, local_count: u32, body: Expr) -> Module {
    Module {
        version: MINI_IR_VERSION,
        feature_flags: 0,
        functions: vec![Function {
            name: name.to_vec(),
            param_count,
            local_count,
            result_count: 1,
            body,
        }],
    }
}

#[test]
fn all_cli_examples_cross_engine_rv32i() {
    for (name, module) in all_examples() {
        let p = module.functions[0].param_count;
        let cases: Vec<Vec<u32>> = match p {
            0 => vec![vec![]],
            1 => vec![
                vec![0],
                vec![1],
                vec![42],
                vec![0x7FFF_FFFF],
                vec![0x8000_0000],
                vec![0xFFFF_FFFF],
            ],
            2 => vec![
                vec![0, 0],
                vec![1, 2],
                vec![2, 1],
                vec![0xFFFF_FFFF, 1],
                vec![0x8000_0000, 0x7FFF_FFFF],
                vec![0x1234_5678, 0x9ABC_DEF0],
            ],
            3 => vec![
                vec![0, 0, 0],
                vec![10, 20, 30],
                vec![30, 20, 10],
                vec![0xFFFF_FFFF, 0x8000_0000, 31],
                vec![0xDEAD_BEEF, 0xCAFE_BABE, 37],
            ],
            4 => vec![
                vec![5, 10, 20, 0],
                vec![10, 10, 20, 7],
                vec![15, 10, 20, 99],
                vec![20, 10, 20, 123],
                vec![25, 10, 20, 0xFFFF_FFFF],
                vec![10, 30, 20, 1],
                vec![0, 0, 0, 0],
                vec![0x8000_0000, 0x7FFF_FFFF, 0xFFFF_FFFF, 0x1234_5678],
                vec![0xFFFF_FFFF, 0xFFFF_FFFF, 0xFFFF_FFFF, 0xFFFF_FFFF],
            ],
            _ => unreachable!("example {name} has unexpected param_count {p}"),
        };
        let compiled = verify_module_on_both_engines(&module, &cases);
        assert!(
            compiled.code_bytes.len() <= 4096,
            "example {name} exceeded 4096 bytes"
        );
    }
}

#[test]
fn all_13_supported_binops_and_shift_masking() {
    let ops = [
        ("op_add", BinOp::Add),
        ("op_sub", BinOp::Sub),
        ("op_and", BinOp::And),
        ("op_or", BinOp::Or),
        ("op_xor", BinOp::Xor),
        ("op_shl", BinOp::Shl),
        ("op_shru", BinOp::ShrU),
        ("op_eq", BinOp::Eq),
        ("op_ne", BinOp::Ne),
        ("op_ltu", BinOp::LtU),
        ("op_leu", BinOp::LeU),
        ("op_gtu", BinOp::GtU),
        ("op_geu", BinOp::GeU),
    ];

    let pairs: Vec<Vec<u32>> = vec![
        vec![0, 0],
        vec![0, 1],
        vec![1, 0],
        vec![1, 1],
        vec![7, 3],
        vec![3, 7],
        vec![0x7FFF_FFFF, 0x8000_0000],
        vec![0x8000_0000, 0x7FFF_FFFF],
        vec![0xFFFF_FFFF, 0],
        vec![0xFFFF_FFFF, 1],
        vec![0xFFFF_FFFF, 0xFFFF_FFFF],
        vec![0xA5A5_5A5A, 31],
        vec![0xA5A5_5A5A, 32],
        vec![0xA5A5_5A5A, 33],
        vec![0xA5A5_5A5A, 63],
        vec![0x8000_0001, 0xFFFF_FFFF],
    ];

    for (name, op) in ops {
        let m = single_fn_module(
            name.as_bytes(),
            2,
            0,
            Expr::Binary {
                op,
                lhs: Box::new(Expr::LocalGet(0)),
                rhs: Box::new(Expr::LocalGet(1)),
            },
        );
        verify_module_on_both_engines(&m, &pairs);
    }
}

#[test]
fn const_materialization_edge_cases() {
    let constants: [u32; 21] = [
        0,
        1,
        2047,
        2048,
        2049,
        4095,
        4096,
        0x0000_F000,
        0x0000_F800,
        0x1234_5000,
        0x1234_5678,
        0x1234_5800,
        0x7FFF_F7FF,
        0x7FFF_F800,
        0x7FFF_FFFF,
        0x8000_0000,
        0x8000_0800,
        0xDEAD_BEEF,
        0xFFFF_F000,
        0xFFFF_F7FF,
        0xFFFF_F800,
    ];

    for (idx, &c) in constants.iter().enumerate() {
        let name = format!("const_{idx}");
        let m = single_fn_module(name.as_bytes(), 0, 0, Expr::Const(c));
        verify_module_on_both_engines(&m, &[vec![]]);
    }

    // Explicitly verify 0xFFFF_FFFF (-1, signed imm12 fast path: 4 instructions = 16 bytes).
    let m_neg1 = single_fn_module(b"const_neg1", 0, 0, Expr::Const(0xFFFF_FFFF));
    let compiled_neg1 = verify_module_on_both_engines(&m_neg1, &[vec![]]);
    assert_eq!(compiled_neg1.code_bytes.len(), 16);
}

#[test]
fn max_locals_zero_init_and_nested_branch_trace_coverage() {
    let body = Expr::LocalLet {
        index: 4,
        value: Box::new(Expr::Binary {
            op: BinOp::Add,
            lhs: Box::new(Expr::LocalGet(19)), // must be 0
            rhs: Box::new(Expr::LocalGet(0)),
        }),
        body: Box::new(Expr::IfElse {
            cond: Box::new(Expr::Binary {
                op: BinOp::LtU,
                lhs: Box::new(Expr::LocalGet(4)),
                rhs: Box::new(Expr::LocalGet(1)),
            }),
            then_branch: Box::new(Expr::IfElse {
                cond: Box::new(Expr::Binary {
                    op: BinOp::Eq,
                    lhs: Box::new(Expr::LocalGet(2)),
                    rhs: Box::new(Expr::Const(0)),
                }),
                then_branch: Box::new(Expr::LocalGet(3)),
                else_branch: Box::new(Expr::Binary {
                    op: BinOp::Xor,
                    lhs: Box::new(Expr::LocalGet(2)),
                    rhs: Box::new(Expr::LocalGet(3)),
                }),
            }),
            else_branch: Box::new(Expr::Binary {
                op: BinOp::Sub,
                lhs: Box::new(Expr::LocalGet(4)),
                rhs: Box::new(Expr::LocalGet(1)),
            }),
        }),
    };

    let m = single_fn_module(b"max_locals_branch", 4, 16, body);
    let cases = vec![
        vec![1, 10, 0, 0x1234_5678],
        vec![1, 10, 5, 0x1234_5678],
        vec![20, 10, 0, 99],
    ];
    let compiled = verify_module_on_both_engines(&m, &cases);
    assert_eq!(compiled.branch_table.len(), 2);

    let mut visited_all = HashSet::new();
    for args in &cases {
        let (_, pcs) = run_on_rrs(&compiled, args);
        visited_all.extend(pcs);
    }
    const BASE_PC: u32 = 0x1000;
    for entry in &compiled.branch_table {
        assert!(visited_all.contains(&(BASE_PC + entry.beq_pc_offset)));
        assert!(visited_all.contains(&(BASE_PC + entry.beq_pc_offset + 4)));
        assert!(visited_all.contains(&(BASE_PC + entry.else_pc_offset)));
        assert!(visited_all.contains(&(BASE_PC + entry.join_pc_offset)));
    }
}

#[test]
fn committed_rv32i_bin_and_elf_match_and_run_on_both_engines() {
    let root = repo_root();
    let bin_path = root.join("artifacts/clamp_u32.rv32i.bin");
    let elf_path = root.join("artifacts/clamp_u32.rv32i.elf");

    let committed_bin = std::fs::read(&bin_path).expect("read artifacts/clamp_u32.rv32i.bin");
    let committed_elf = std::fs::read(&elf_path).expect("read artifacts/clamp_u32.rv32i.elf");

    let module = find_example("clamp_u32").expect("clamp_u32 example");
    let compiled = compile_module(&module).expect("compile clamp_u32 to RV32I");

    assert_eq!(
        committed_bin, compiled.code_bytes,
        "committed .bin must match fresh magnetite-rv32i-core output byte-for-byte"
    );
    // Validate ET_REL ELF32 header, verbatim .text payload, and exported global symbol `clamp_u32`.
    assert_eq!(&committed_elf[0..4], b"\x7FELF");
    assert_eq!(committed_elf[4], 1); // ELFCLASS32
    assert_eq!(committed_elf[5], 1); // ELFDATA2LSB
    assert_eq!(u16::from_le_bytes([committed_elf[16], committed_elf[17]]), 1); // ET_REL
    assert_eq!(u16::from_le_bytes([committed_elf[18], committed_elf[19]]), 243); // EM_RISCV
    assert_eq!(
        u32::from_le_bytes(committed_elf[24..28].try_into().unwrap()),
        0,
        "ET_REL object must have e_entry = 0"
    );
    let elf_text = &committed_elf[REL_TEXT_FILE_OFFSET..REL_TEXT_FILE_OFFSET + committed_bin.len()];
    assert_eq!(
        elf_text,
        committed_bin.as_slice(),
        "committed ET_REL .elf must carry verbatim .text bytes with zero post-processing"
    );
    assert_eq!(
        committed_elf,
        wrap_rv32i_relocatable_elf32(&committed_bin, b"clamp_u32"),
        "committed .elf must reproduce byte-for-byte"
    );

    // Independently parse committed ET_REL ELF32 via `object` and verify `.text` and symbol offset.
    {
        use object::elf;
        use object::read::elf::{ElfFile32, FileHeader};
        use object::{LittleEndian, Object, ObjectSection, ObjectSymbol, SymbolKind, SymbolSection};

        let elf_file = ElfFile32::<LittleEndian>::parse(committed_elf.as_slice())
            .expect("independent ELF32 parse of clamp_u32.rv32i.elf");
        let hdr = elf_file.elf_header();
        assert_eq!(hdr.e_type(LittleEndian), elf::ET_REL);
        assert_eq!(hdr.e_machine(LittleEndian), elf::EM_RISCV);
        assert_eq!(hdr.e_entry(LittleEndian), 0);
        let text_sec = elf_file.section_by_name(".text").expect(".text section");
        assert_eq!(text_sec.data().expect(".text data"), committed_bin.as_slice());

        let global_funcs: Vec<(String, u64, u64)> = elf_file
            .symbols()
            .filter(|s| {
                let raw = s.elf_symbol();
                raw.st_bind() == elf::STB_GLOBAL && raw.st_type() == elf::STT_FUNC
            })
            .map(|s| {
                assert_eq!(s.kind(), SymbolKind::Text);
                assert_eq!(s.section(), SymbolSection::Section(text_sec.index()));
                (s.name().unwrap().to_string(), s.address(), s.size())
            })
            .collect();
        assert_eq!(
            global_funcs,
            vec![("clamp_u32".to_string(), 0, committed_bin.len() as u64)]
        );
    }

    // Execute the exact .text bytes extracted from committed .elf on BOTH Sail RISC-V and rrs-lib.
    let artifact_compiled = CompiledRv32i {
        code_bytes: elf_text.to_vec(),
        frame_bytes: compiled.frame_bytes,
        branch_table: compiled.branch_table.clone(),
    };
    validate_disassembly_and_branch_table(&artifact_compiled);
    let cases = vec![
        vec![5, 10, 20, 7],
        vec![15, 10, 20, 7],
        vec![25, 10, 20, 7],
        vec![15, 30, 20, 7],
    ];
    let sail_res = run_batch_on_sail(&artifact_compiled, &cases);
    for (idx, args) in cases.iter().enumerate() {
        let expected = eval_module(&module, args).unwrap();
        let (rrs_res, _) = run_on_rrs(&artifact_compiled, args);
        assert_eq!(sail_res[idx], expected);
        assert_eq!(rrs_res, expected);
    }
}

#[test]
fn all_unsupported_rv32i_inputs_explicitly_rejected() {
    let valid = find_example("clamp_u32").unwrap();

    let mut bad_cfg = Rv32iConfig::milestone2();
    bad_cfg.profile_id = 1;
    assert_eq!(
        compile_module_with_config(&valid, &bad_cfg),
        Err(Rv32iCompileError::UnsupportedConfig)
    );

    let mut m = valid.clone();
    m.version = 2;
    assert_eq!(
        compile_module(&m),
        Err(Rv32iCompileError::UnsupportedIrVersion)
    );

    let mut m = valid.clone();
    m.feature_flags = 1;
    assert_eq!(
        compile_module(&m),
        Err(Rv32iCompileError::UnsupportedModuleFeatures)
    );

    let mut m = valid.clone();
    m.functions.clear();
    assert_eq!(
        compile_module(&m),
        Err(Rv32iCompileError::InvalidFunctionCount)
    );

    let mut m = valid.clone();
    m.functions[0].name = vec![];
    assert_eq!(
        compile_module(&m),
        Err(Rv32iCompileError::InvalidExportName)
    );
    m.functions[0].name = vec![0x80];
    assert_eq!(
        compile_module(&m),
        Err(Rv32iCompileError::InvalidExportName)
    );
    m.functions[0].name = vec![b'a'; 65];
    assert_eq!(
        compile_module(&m),
        Err(Rv32iCompileError::InvalidExportName)
    );

    let mut m = valid.clone();
    m.functions[0].param_count = 5;
    assert_eq!(compile_module(&m), Err(Rv32iCompileError::TooManyParams));
    let mut m = valid.clone();
    m.functions[0].local_count = 17;
    assert_eq!(compile_module(&m), Err(Rv32iCompileError::TooManyLocals));
    let mut m = valid.clone();
    m.functions[0].result_count = 0;
    assert_eq!(
        compile_module(&m),
        Err(Rv32iCompileError::UnsupportedResultCount)
    );

    let m = single_fn_module(b"oob", 1, 0, Expr::LocalGet(1));
    assert_eq!(
        compile_module(&m),
        Err(Rv32iCompileError::LocalIndexOutOfBounds)
    );

    let m = single_fn_module(
        b"divs",
        2,
        0,
        Expr::Binary {
            op: BinOp::DivS,
            lhs: Box::new(Expr::LocalGet(0)),
            rhs: Box::new(Expr::LocalGet(1)),
        },
    );
    assert_eq!(compile_module(&m), Err(Rv32iCompileError::UnsupportedBinOp));

    let m = single_fn_module(b"unsupp", 0, 0, Expr::Unsupported(42));
    assert_eq!(compile_module(&m), Err(Rv32iCompileError::UnsupportedExpr));

    let mut big = Expr::Const(1);
    for _ in 0..130 {
        big = Expr::Binary {
            op: BinOp::Add,
            lhs: Box::new(big),
            rhs: Box::new(Expr::Const(1)),
        };
    }
    let m = single_fn_module(b"too_many_nodes", 0, 0, big);
    assert_eq!(
        compile_module(&m),
        Err(Rv32iCompileError::ExprNodeLimitExceeded)
    );

    let mut deep_stack = Expr::Const(1);
    for _ in 0..65 {
        deep_stack = Expr::Binary {
            op: BinOp::Add,
            lhs: Box::new(Expr::Const(1)),
            rhs: Box::new(deep_stack),
        };
    }
    let m = single_fn_module(b"deep_stack", 0, 0, deep_stack);
    assert_eq!(
        compile_module(&m),
        Err(Rv32iCompileError::StackDepthLimitExceeded)
    );

    let mut deep_ctrl = Expr::Const(1);
    for _ in 0..33 {
        deep_ctrl = Expr::IfElse {
            cond: Box::new(Expr::Const(1)),
            then_branch: Box::new(deep_ctrl),
            else_branch: Box::new(Expr::Const(0)),
        };
    }
    let m = single_fn_module(b"deep_ctrl", 0, 0, deep_ctrl);
    assert_eq!(
        compile_module(&m),
        Err(Rv32iCompileError::ControlDepthLimitExceeded)
    );
}
