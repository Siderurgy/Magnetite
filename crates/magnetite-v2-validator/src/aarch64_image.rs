use alloc::vec::Vec;
use magnetite_ir_v2::{FunctionV2, InstrV2, ModuleV2};

use crate::aarch64_isa::{encode_a64_instr, A64Instr, REG_SP, REG_X0, REG_X1, REG_X9};
use crate::aarch64_val::AArch64Plan;
use crate::ir_opt::OptCert;
use crate::validate_v2_aarch64_pipeline;

/// Explicit 64-bit memory-map configuration for a standalone bootable AArch64 flat image.
///
/// The flat image is laid out as `startup_stub ++ verified_text` starting at `image_base`
/// (which is also the reset PC). All regions are explicitly checked for alignment, 64-bit
/// non-wraparound, static stack sufficiency, and pairwise disjointness before any bytes are emitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AArch64BootImageConfig {
    /// 4-byte-aligned base address where `image_bytes` is loaded, and reset PC (`pc = image_base`).
    pub image_base: u64,
    /// 16-byte-aligned initial stack top (`sp` after stub setup).
    /// Stack occupies `[stack_top - stack_budget, stack_top)`.
    pub stack_top: u64,
    /// Reserved stack budget in bytes (`static_peak_stack <= stack_budget <= stack_top`).
    pub stack_budget: u64,
    /// 8-byte-aligned linear-memory base address (`[mem_base, mem_base + orig.mem_size)` when `mem_size > 0`).
    pub mem_base: u64,
    /// 8-byte-aligned entry-argument block base address (`[args_base, args_base + 8 * arg_count)` when `arg_count > 0`).
    pub args_base: u64,
}

/// Verified standalone bootable AArch64 flat image (`startup_stub ++ verified_text`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AArch64BootImage {
    /// Final deployed flat image bytes: `startup_stub ++ code_bytes` (zero post-processing or relocations).
    pub image_bytes: Vec<u8>,
    /// Byte length of the startup stub (`code_base = image_base + stub_bytes_len`).
    pub stub_bytes_len: u32,
    /// Byte offset of the halt instruction `b .` (`halt_pc = image_base + halt_offset`).
    pub halt_offset: u32,
    /// Statically verified peak active call-stack bytes for `orig.entry_func` under `plan`.
    pub static_peak_stack: u32,
    /// Number of 64-bit entry arguments loaded from `args_base` (`0..=8`, or `0..=7` with linear memory).
    pub arg_count: u32,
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
    plan: &AArch64Plan,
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
    plan: &AArch64Plan,
    limit: usize,
    blocks: &[magnetite_ir_v2::BlockV2],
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
    plan: &AArch64Plan,
    limit: usize,
    fi: usize,
) -> Option<u32> {
    if limit == 0 || fi >= orig.functions.len() || fi >= plan.funcs.len() {
        None
    } else {
        let f: &FunctionV2 = &orig.functions[fi];
        let frame = plan.funcs[fi].frame_bytes;
        match static_peak_blocks_at(orig, plan, limit - 1, &f.blocks, 0) {
            None => None,
            Some(sub_max) => {
                if sub_max > u32::MAX - frame {
                    None
                } else {
                    Some(frame + sub_max)
                }
            }
        }
    }
}

/// Compute exact static worst-case peak active call-stack bytes for `fi` in an acyclic module.
/// Returns `None` if a recursive cycle or out-of-bounds callee is statically reachable.
pub fn aarch64_static_peak_stack_v2(orig: &ModuleV2, plan: &AArch64Plan, fi: usize) -> Option<u32> {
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

fn emit_a64_bytes(out: &mut Vec<u8>, ins: A64Instr) {
    emit_word_le(out, encode_a64_instr(ins));
}

fn emit_const64_fixed(out: &mut Vec<u8>, rd: u8, val: u64) {
    emit_a64_bytes(
        out,
        A64Instr::Movz {
            sf: true,
            rd,
            imm16: (val & 0xFFFF) as u16,
            hw: 0,
        },
    );
    emit_a64_bytes(
        out,
        A64Instr::Movk {
            sf: true,
            rd,
            imm16: ((val >> 16) & 0xFFFF) as u16,
            hw: 1,
        },
    );
    emit_a64_bytes(
        out,
        A64Instr::Movk {
            sf: true,
            rd,
            imm16: ((val >> 32) & 0xFFFF) as u16,
            hw: 2,
        },
    );
    emit_a64_bytes(
        out,
        A64Instr::Movk {
            sf: true,
            rd,
            imm16: ((val >> 48) & 0xFFFF) as u16,
            hw: 3,
        },
    );
}

fn append_bytes(out: &mut Vec<u8>, src: &[u8]) {
    let mut i: usize = 0;
    while i < src.len() {
        out.push(src[i]);
        i += 1;
    }
}

fn boot_setup_instr_count(has_mem: bool, arg_count: u32) -> u32 {
    let sp_instrs: u32 = 5; // 4x movz/movk into x9 + `add sp, x9, #0`
    let arg_instrs: u32 = if arg_count > 0 { 4 + arg_count } else { 0 };
    let mem_instrs: u32 = if has_mem { 4 } else { 0 };
    sp_instrs + arg_instrs + mem_instrs
}

/// Emit the AArch64 startup stub bytes (works from arbitrary reset register state):
///   1. `x9 := stack_top` (`movz` + 3x `movk`); `add sp, x9, #0`
///   2. If `arg_count > 0`: `x9 := args_base`; `ldr (start_reg + k), [x9, #(8*k)]` for `k = 0..arg_count`
///   3. If `has_mem`: `x0 := mem_base` (`movz` + 3x `movk`)
///   4. `bl +(2 + entry_idx)` (sets `x30 := halt_pc`, jumps to `code_base + 4 * entry_idx`)
///   5. `b .` (`0x1400_0000`, halt self-jump at `halt_pc = image_base + halt_offset`)
pub fn emit_aarch64_boot_stub_bytes(
    cfg: AArch64BootImageConfig,
    entry_idx: u32,
    has_mem: bool,
    arg_count: u32,
) -> Vec<u8> {
    let mut out = Vec::new();
    emit_const64_fixed(&mut out, REG_X9, cfg.stack_top);
    emit_a64_bytes(
        &mut out,
        A64Instr::AddImm {
            sf: true,
            rd: REG_SP,
            rn: REG_X9,
            imm12: 0,
        },
    );
    if arg_count > 0 {
        emit_const64_fixed(&mut out, REG_X9, cfg.args_base);
        let start_reg = if has_mem { REG_X1 } else { REG_X0 };
        let mut k: u32 = 0;
        while k < arg_count {
            emit_a64_bytes(
                &mut out,
                A64Instr::LdrXImm {
                    rt: start_reg + (k as u8),
                    rn: REG_X9,
                    imm12: k as u16,
                },
            );
            k += 1;
        }
    }
    if has_mem {
        emit_const64_fixed(&mut out, REG_X0, cfg.mem_base);
    }
    emit_a64_bytes(
        &mut out,
        A64Instr::Bl {
            imm26: 2 + entry_idx,
        },
    );
    emit_a64_bytes(&mut out, A64Instr::B { imm26: 0 });
    out
}

/// Fail-closed verified builder for a standalone bootable AArch64 flat image.
///
/// Validates Gate 1 + Gate 2 (`validate_v2_aarch64_pipeline`), verifies the static call graph
/// rooted at `orig.entry_func` is acyclic with `static_peak_stack <= cfg.stack_budget`, checks
/// all alignment (`image_base % 4`, `stack_top % 16`, `mem_base % 8`, `args_base % 8`), 64-bit
/// non-wraparound, and all 6 pairwise region disjointness invariants on `cfg`, and emits
/// `startup_stub ++ code_bytes` verbatim (zero post-processing or relocations).
pub fn build_aarch64_v2_boot_image(
    orig: &ModuleV2,
    opt: &ModuleV2,
    cert: &OptCert,
    plan: &AArch64Plan,
    code_bytes: &[u8],
    cfg: AArch64BootImageConfig,
) -> Option<AArch64BootImage> {
    if !validate_v2_aarch64_pipeline(orig, opt, cert, plan, code_bytes) {
        return None;
    }
    let fi = orig.entry_func as usize;
    if fi >= orig.functions.len() || fi >= plan.funcs.len() {
        return None;
    }
    if orig.functions[fi].blocks.is_empty() {
        return None;
    }
    let entry_idx = plan.funcs[fi].entry_idx;
    if (entry_idx as u64) * 4 >= (code_bytes.len() as u64) || entry_idx >= 0x01FF_FFFE {
        return None;
    }
    let arg_count = orig.functions[fi].blocks[0].params.len() as u32;
    let has_mem = orig.mem_size > 0;
    let max_args: u32 = if has_mem { 7 } else { 8 };
    if arg_count > max_args {
        return None;
    }
    let static_peak = match aarch64_static_peak_stack_v2(orig, plan, fi) {
        Some(p) => p,
        None => return None,
    };
    if (static_peak as u64) > cfg.stack_budget {
        return None;
    }

    if cfg.image_base % 4 != 0
        || cfg.stack_top % 16 != 0
        || cfg.mem_base % 8 != 0
        || cfg.args_base % 8 != 0
    {
        return None;
    }
    if cfg.stack_budget > cfg.stack_top {
        return None;
    }

    let setup_instrs = boot_setup_instr_count(has_mem, arg_count);
    let halt_offset = (setup_instrs + 1) * 4;
    let stub_bytes_len = (setup_instrs + 2) * 4;

    let img_lo = cfg.image_base;
    let img_size = (stub_bytes_len as u64) + (code_bytes.len() as u64);
    if img_size > u64::MAX - img_lo {
        return None;
    }
    let img_hi = img_lo + img_size;

    let stk_hi = cfg.stack_top;
    let stk_lo = stk_hi - cfg.stack_budget;

    let mem_lo = cfg.mem_base;
    let mem_size = orig.mem_size as u64;
    if mem_size > u64::MAX - mem_lo {
        return None;
    }
    let mem_hi = mem_lo + mem_size;

    let arg_lo = cfg.args_base;
    let arg_bytes = (arg_count as u64) * 8;
    if arg_bytes > u64::MAX - arg_lo {
        return None;
    }
    let arg_hi = arg_lo + arg_bytes;

    if !regions_disjoint(img_lo, img_hi, stk_lo, stk_hi)
        || !regions_disjoint(img_lo, img_hi, mem_lo, mem_hi)
        || !regions_disjoint(mem_lo, mem_hi, stk_lo, stk_hi)
        || !regions_disjoint(arg_lo, arg_hi, img_lo, img_hi)
        || !regions_disjoint(arg_lo, arg_hi, stk_lo, stk_hi)
        || !regions_disjoint(arg_lo, arg_hi, mem_lo, mem_hi)
    {
        return None;
    }

    let mut image_bytes = emit_aarch64_boot_stub_bytes(cfg, entry_idx, has_mem, arg_count);
    append_bytes(&mut image_bytes, code_bytes);

    Some(AArch64BootImage {
        image_bytes,
        stub_bytes_len,
        halt_offset,
        static_peak_stack: static_peak,
        arg_count,
    })
}
