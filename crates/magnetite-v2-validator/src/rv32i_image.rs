use alloc::vec::Vec;
use magnetite_ir_v2::{BlockV2, FunctionV2, InstrV2, IntTy, ModuleV2};

use crate::ir_opt::OptCert;
use crate::rv32i_isa::{encode_instr, Rv32iInstr, REG_A0, REG_A1, REG_RA, REG_SP, REG_T0, REG_ZERO};
use crate::rv32i_val::Rv32iPlan;
use crate::validate_v2_pipeline;

/// Explicit memory-map configuration for a standalone bootable RV32I flat image.
///
/// The flat image is laid out as `startup_stub ++ verified_text` starting at `image_base`
/// (which is also the reset PC). All regions are explicitly checked for alignment, 32-bit
/// non-wraparound, static stack sufficiency, and pairwise disjointness before any bytes are emitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BootImageConfig {
    /// 4-byte-aligned base address where `image_bytes` is loaded, and reset PC (`pc = image_base`).
    pub image_base: u32,
    /// 16-byte-aligned initial stack top (`sp` after stub setup).
    /// Stack occupies `[stack_top - stack_budget, stack_top)`.
    pub stack_top: u32,
    /// Reserved stack budget in bytes (`static_peak_stack <= stack_budget <= stack_top`).
    pub stack_budget: u32,
    /// 4-byte-aligned linear-memory base address (`[mem_base, mem_base + orig.mem_size)` when `mem_size > 0`).
    pub mem_base: u32,
    /// 4-byte-aligned entry-argument block base address (`[args_base, args_base + 4 * arg_words)` when `arg_words > 0`).
    pub args_base: u32,
}

/// Verified standalone bootable RV32I flat image (`startup_stub ++ verified_text`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BootImage {
    /// Final deployed flat image bytes: `startup_stub ++ code_bytes` (zero post-processing or relocations).
    pub image_bytes: Vec<u8>,
    /// Byte length of the startup stub (`code_base = image_base + stub_bytes_len`).
    pub stub_bytes_len: u32,
    /// Byte offset of the halt instruction `jal x0, 0` (`halt_pc = image_base + halt_offset`).
    pub halt_offset: u32,
    /// Statically verified peak active call-stack bytes for `orig.entry_func` under `plan`.
    pub static_peak_stack: u32,
    /// Number of flattened 32-bit entry argument words loaded from `args_base` (`0..=8`).
    pub arg_words: u32,
}

fn count_arg_words_at(value_types: &[IntTy], params: &[u32], i: usize) -> Option<u32> {
    if i >= params.len() {
        Some(0)
    } else {
        let p = params[i] as usize;
        if p >= value_types.len() {
            None
        } else {
            let w: u32 = if value_types[p].is_64() { 2 } else { 1 };
            match count_arg_words_at(value_types, params, i + 1) {
                Some(rest) => {
                    if rest > 8 {
                        None
                    } else {
                        Some(w + rest)
                    }
                }
                None => None,
            }
        }
    }
}

/// Count flattened 32-bit argument words for entry function `fi` of `orig`.
pub fn func_entry_arg_words(orig: &ModuleV2, fi: usize) -> Option<u32> {
    if fi >= orig.functions.len() {
        None
    } else {
        let f = &orig.functions[fi];
        if f.blocks.is_empty() {
            None
        } else {
            count_arg_words_at(&f.value_types, &f.blocks[0].params, 0)
        }
    }
}

fn max_u32(a: u32, b: u32) -> u32 {
    if a >= b {
        a
    } else {
        b
    }
}

fn static_peak_instrs_at(
    orig: &ModuleV2,
    plan: &Rv32iPlan,
    limit: usize,
    instrs: &[InstrV2],
    i: usize,
) -> Option<u32> {
    if i >= instrs.len() {
        Some(0)
    } else {
        match static_peak_instrs_at(orig, plan, limit, instrs, i + 1) {
            None => None,
            Some(rest_max) => match &instrs[i] {
                InstrV2::Call { callee, .. } => {
                    match static_peak_stack_aux(orig, plan, limit, *callee as usize) {
                        None => None,
                        Some(c_peak) => Some(max_u32(c_peak, rest_max)),
                    }
                }
                _ => Some(rest_max),
            },
        }
    }
}

fn static_peak_blocks_at(
    orig: &ModuleV2,
    plan: &Rv32iPlan,
    limit: usize,
    blocks: &[BlockV2],
    bi: usize,
) -> Option<u32> {
    if bi >= blocks.len() {
        Some(0)
    } else {
        match static_peak_instrs_at(orig, plan, limit, &blocks[bi].instrs, 0) {
            None => None,
            Some(b_max) => match static_peak_blocks_at(orig, plan, limit, blocks, bi + 1) {
                None => None,
                Some(rest_max) => Some(max_u32(b_max, rest_max)),
            },
        }
    }
}

fn static_peak_stack_aux(
    orig: &ModuleV2,
    plan: &Rv32iPlan,
    limit: usize,
    fi: usize,
) -> Option<u32> {
    if limit == 0 {
        None
    } else if fi >= orig.functions.len() || fi >= plan.funcs.len() {
        None
    } else {
        let f: &FunctionV2 = &orig.functions[fi];
        let frame = plan.funcs[fi].frame_bytes;
        match static_peak_blocks_at(orig, plan, limit - 1, &f.blocks, 0) {
            None => None,
            Some(sub) => {
                if sub > u32::MAX - frame {
                    None
                } else {
                    Some(frame + sub)
                }
            }
        }
    }
}

/// Compute exact static worst-case peak active call-stack bytes for `fi` in an acyclic module.
/// Returns `None` if a recursive cycle or out-of-bounds callee is statically reachable.
pub fn static_peak_stack_v2(orig: &ModuleV2, plan: &Rv32iPlan, fi: usize) -> Option<u32> {
    static_peak_stack_aux(orig, plan, orig.functions.len(), fi)
}

fn regions_disjoint(lo1: u64, hi1: u64, lo2: u64, hi2: u64) -> bool {
    lo1 == hi1 || lo2 == hi2 || hi1 <= lo2 || hi2 <= lo1
}

fn emit_word_le(out: &mut Vec<u8>, w: u32) {
    out.push((w & 0xFF) as u8);
    out.push(((w >> 8) & 0xFF) as u8);
    out.push(((w >> 16) & 0xFF) as u8);
    out.push(((w >> 24) & 0xFF) as u8);
}

fn emit_instr_bytes(out: &mut Vec<u8>, ins: Rv32iInstr) {
    let w = encode_instr(ins);
    emit_word_le(out, w);
}

fn emit_const32(out: &mut Vec<u8>, rd: u8, val: u32) {
    let lo12 = val & 0xFFF;
    let hi20 = val.wrapping_add(0x800) & 0xFFFF_F000;
    emit_instr_bytes(out, Rv32iInstr::Lui { rd, imm_hi20: hi20 });
    emit_instr_bytes(
        out,
        Rv32iInstr::Addi {
            rd,
            rs1: rd,
            imm12: lo12,
        },
    );
}

fn emit_load_args_at(out: &mut Vec<u8>, start_reg: u8, k: u32, arg_words: u32) {
    if k < arg_words {
        emit_instr_bytes(
            out,
            Rv32iInstr::Lw {
                rd: start_reg + (k as u8),
                rs1: REG_T0,
                imm12: k * 4,
            },
        );
        emit_load_args_at(out, start_reg, k + 1, arg_words);
    }
}

fn append_bytes_at(out: &mut Vec<u8>, src: &[u8], i: usize) {
    if i < src.len() {
        out.push(src[i]);
        append_bytes_at(out, src, i + 1);
    }
}

fn boot_setup_instr_count(has_mem: bool, arg_words: u32) -> u32 {
    let arg_instrs: u32 = if arg_words > 0 { 2 + arg_words } else { 0 };
    let mem_instrs: u32 = if has_mem { 2 } else { 0 };
    2 + arg_instrs + mem_instrs
}

/// Emit the startup stub bytes:
///   1. `sp := stack_top` (`lui` + `addi`)
///   2. If `arg_words > 0`: `t0 := args_base`; `lw (start_reg + k), (4*k)(t0)` for `k = 0..arg_words`
///   3. If `has_mem`: `a0 := mem_base` (`lui` + `addi`)
///   4. `jal ra, 4 * (2 + entry_idx)` (sets `ra := halt_pc`, jumps to `code_base + 4 * entry_idx`)
///   5. `jal x0, 0` (halt self-jump at `halt_pc = image_base + halt_offset`)
pub fn emit_boot_stub_bytes(
    cfg: BootImageConfig,
    entry_idx: u32,
    has_mem: bool,
    arg_words: u32,
) -> Vec<u8> {
    let mut out = Vec::new();
    emit_const32(&mut out, REG_SP, cfg.stack_top);
    if arg_words > 0 {
        emit_const32(&mut out, REG_T0, cfg.args_base);
        let start_reg = if has_mem { REG_A1 } else { REG_A0 };
        emit_load_args_at(&mut out, start_reg, 0, arg_words);
    }
    if has_mem {
        emit_const32(&mut out, REG_A0, cfg.mem_base);
    }
    let rel_bytes = (2 + entry_idx) * 4;
    emit_instr_bytes(
        &mut out,
        Rv32iInstr::Jal {
            rd: REG_RA,
            imm21: rel_bytes,
        },
    );
    emit_instr_bytes(
        &mut out,
        Rv32iInstr::Jal {
            rd: REG_ZERO,
            imm21: 0,
        },
    );
    out
}

/// Fail-closed verified builder for a standalone bootable RV32I flat image.
///
/// Validates Gate 1 + Gate 2 (`validate_v2_pipeline`), verifies the static call graph rooted at
/// `orig.entry_func` is acyclic with `static_peak_stack <= cfg.stack_budget`, checks all alignment,
/// 32-bit address-space, and pairwise disjointness invariants on `cfg`, and emits
/// `startup_stub ++ code_bytes` verbatim (zero post-processing or relocations).
pub fn build_rv32i_v2_boot_image(
    orig: &ModuleV2,
    opt: &ModuleV2,
    cert: &OptCert,
    plan: &Rv32iPlan,
    code_bytes: &[u8],
    cfg: BootImageConfig,
) -> Option<BootImage> {
    if !validate_v2_pipeline(orig, opt, cert, plan, code_bytes) {
        return None;
    }
    let fi = orig.entry_func as usize;
    if fi >= orig.functions.len() || fi >= plan.funcs.len() {
        return None;
    }
    let entry_idx = plan.funcs[fi].entry_idx;
    if (entry_idx as u64) * 4 >= (code_bytes.len() as u64) {
        return None;
    }
    let arg_words = match func_entry_arg_words(orig, fi) {
        Some(w) => w,
        None => return None,
    };
    let has_mem = orig.mem_size > 0;
    let max_arg_words: u32 = if has_mem { 7 } else { 8 };
    if arg_words > max_arg_words {
        return None;
    }
    let static_peak = match static_peak_stack_v2(orig, plan, fi) {
        Some(p) => p,
        None => return None,
    };
    if static_peak > cfg.stack_budget {
        return None;
    }

    if cfg.image_base % 4 != 0
        || cfg.stack_top % 16 != 0
        || cfg.mem_base % 4 != 0
        || cfg.args_base % 4 != 0
    {
        return None;
    }
    if cfg.stack_budget > cfg.stack_top {
        return None;
    }

    let setup_instrs = boot_setup_instr_count(has_mem, arg_words);
    let halt_offset = (setup_instrs + 1) * 4;
    let stub_bytes_len = (setup_instrs + 2) * 4;

    let img_lo = cfg.image_base as u64;
    let img_hi = img_lo + (stub_bytes_len as u64) + (code_bytes.len() as u64);
    let stk_hi = cfg.stack_top as u64;
    let stk_lo = stk_hi - (cfg.stack_budget as u64);
    let mem_lo = cfg.mem_base as u64;
    let mem_hi = mem_lo + (orig.mem_size as u64);
    let arg_lo = cfg.args_base as u64;
    let arg_hi = arg_lo + (arg_words as u64) * 4;

    if img_hi > 4294967296u64 || mem_hi > 4294967296u64 || arg_hi > 4294967296u64 {
        return None;
    }
    if !regions_disjoint(img_lo, img_hi, stk_lo, stk_hi)
        || !regions_disjoint(img_lo, img_hi, mem_lo, mem_hi)
        || !regions_disjoint(mem_lo, mem_hi, stk_lo, stk_hi)
        || !regions_disjoint(arg_lo, arg_hi, img_lo, img_hi)
        || !regions_disjoint(arg_lo, arg_hi, stk_lo, stk_hi)
        || !regions_disjoint(arg_lo, arg_hi, mem_lo, mem_hi)
    {
        return None;
    }

    let mut image_bytes = emit_boot_stub_bytes(cfg, entry_idx, has_mem, arg_words);
    append_bytes_at(&mut image_bytes, code_bytes, 0);

    Some(BootImage {
        image_bytes,
        stub_bytes_len,
        halt_offset,
        static_peak_stack: static_peak,
        arg_words,
    })
}
