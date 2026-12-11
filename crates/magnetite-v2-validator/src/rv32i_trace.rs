//! Verified DAL-A branch traceability across Gate 1 (`OptCert`), Gate 2 (`Rv32iPlan` + raw `.text`
//! bytes), and standalone bootable RV32I flat images (`BootImage`).
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, zero panics, extracted with Charon + Aeneas
//! into `Magnetite.Extracted.MagnetiteV2Core`, and proved sound and complete in Lean 4
//! (`Magnetite.Proofs.Rv32iV2BranchTrace` / `Magnetite.Proofs.Rv32iV2TraceRefinement`).

use alloc::vec::Vec;
use magnetite_ir_v2::{ModuleV2, TermV2};

use crate::ir_opt::{extract_ir_branch_provenance, IrBranchOutcome, IrBranchProvenance, OptCert};
use crate::rv32i_image::{build_rv32i_v2_boot_image, BootImageConfig};
use crate::rv32i_isa::{decode_code_bytes, Rv32iInstr, REG_ZERO};
use crate::rv32i_val::Rv32iPlan;
use crate::validate_v2_pipeline;

/// RV32I `.text` branch-traceability classification for a single `TermV2::BrIf` in `orig`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rv32iBranchTraceKind {
    /// Surviving branch emitted in RV32I `.text` at byte offset `branch_pc_offset`.
    Emitted {
        /// Surviving block index in `opt.functions[func_idx].blocks`.
        opt_block: u32,
        /// Byte offset of the conditional branch instruction (`beq`/`bne`) within `.text`.
        branch_pc_offset: u32,
        /// `false` = `beq cond_reg, x0, imm13`; `true` = `bne cond_reg, x0, imm13`.
        is_bne: bool,
        /// RV32I condition register (`0..32`).
        cond_reg: u8,
        /// Immediate next-PC offset in `.text` when `cond != 0` (`then` edge entry).
        then_edge_pc_offset: u32,
        /// Immediate next-PC offset in `.text` when `cond == 0` (`else` edge entry).
        else_edge_pc_offset: u32,
        /// Entry PC offset in `.text` of `opt`'s `then` basic block.
        then_block_pc_offset: u32,
        /// Entry PC offset in `.text` of `opt`'s `else` basic block.
        else_block_pc_offset: u32,
    },
    /// Eliminated by Gate 1: condition proved symbolically constant (`taken = cv != 0`).
    ConstantFolded { taken: bool },
    /// Eliminated by Gate 1: both edges resolved to the exact same target and symbolic arguments.
    SameTargetFolded,
    /// Eliminated by Gate 1: effect-free trampoline folded into predecessors via jump threading.
    JumpThreaded,
    /// Eliminated by Gate 1: block is provably unreachable from function entry (`Dead`).
    DeadBlock,
}

/// Verified DAL-A branch-traceability entry for `orig.functions[func_idx].blocks[orig_block]`
/// in an RV32I `.text` binary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rv32iBranchTraceEntry {
    pub func_idx: u32,
    pub orig_block: u32,
    pub kind: Rv32iBranchTraceKind,
}

/// Boot-image branch-traceability classification with both `.text`-relative and absolute boot PCs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rv32iBootBranchTraceKind {
    /// Surviving branch emitted in `boot_img.image_bytes` at absolute PC `branch_pc`.
    Emitted {
        opt_block: u32,
        branch_pc_offset: u32,
        /// Absolute RV32I PC in the flat image (`image_base + stub_bytes_len + branch_pc_offset`).
        branch_pc: u32,
        is_bne: bool,
        cond_reg: u8,
        then_edge_pc: u32,
        else_edge_pc: u32,
        then_block_pc: u32,
        else_block_pc: u32,
    },
    ConstantFolded { taken: bool },
    SameTargetFolded,
    JumpThreaded,
    DeadBlock,
}

/// Verified DAL-A branch-traceability entry for `orig.functions[func_idx].blocks[orig_block]`
/// in a standalone bootable RV32I flat image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rv32iBootBranchTraceEntry {
    pub func_idx: u32,
    pub orig_block: u32,
    pub kind: Rv32iBootBranchTraceKind,
}

fn choose_u32(cond: bool, a: u32, b: u32) -> u32 {
    if cond {
        a
    } else {
        b
    }
}

fn decode_branch_zero_info(ins: Rv32iInstr) -> Option<(bool, u8)> {
    match ins {
        Rv32iInstr::Beq { rs1, rs2, .. } => {
            if rs2 == REG_ZERO {
                Some((false, rs1))
            } else {
                None
            }
        }
        Rv32iInstr::Bne { rs1, rs2, .. } => {
            if rs2 == REG_ZERO {
                Some((true, rs1))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn build_rv32i_trace_entry(
    opt: &ModuleV2,
    plan: &Rv32iPlan,
    prog: &[Rv32iInstr],
    prov: IrBranchProvenance,
) -> Option<Rv32iBranchTraceEntry> {
    let kind = match prov.outcome {
        IrBranchOutcome::ConstantFolded { taken } => Rv32iBranchTraceKind::ConstantFolded { taken },
        IrBranchOutcome::SameTargetFolded => Rv32iBranchTraceKind::SameTargetFolded,
        IrBranchOutcome::JumpThreaded => Rv32iBranchTraceKind::JumpThreaded,
        IrBranchOutcome::DeadBlock => Rv32iBranchTraceKind::DeadBlock,
        IrBranchOutcome::Surviving { opt_block } => {
            let fi = prov.func_idx as usize;
            let ob = opt_block as usize;
            if fi >= opt.functions.len() || fi >= plan.funcs.len() {
                return None;
            }
            let opt_f = &opt.functions[fi];
            let fplan = &plan.funcs[fi];
            if ob >= opt_f.blocks.len() || ob >= fplan.blocks.len() {
                return None;
            }
            let (then_t, else_t) = match &opt_f.blocks[ob].term {
                TermV2::BrIf {
                    then_target,
                    else_target,
                    ..
                } => (*then_target as usize, *else_target as usize),
                _ => return None,
            };
            if then_t >= fplan.blocks.len() || else_t >= fplan.blocks.len() {
                return None;
            }
            let bplan = &fplan.blocks[ob];
            let br_idx = bplan.br_idx as usize;
            let stub2 = bplan.else_stub_idx as usize;
            if br_idx >= prog.len() || br_idx + 1 > prog.len() || stub2 > prog.len() {
                return None;
            }
            let (is_bne, cond_reg) = match decode_branch_zero_info(prog[br_idx]) {
                Some(info) => info,
                None => return None,
            };
            let branch_pc_offset = bplan.br_idx.wrapping_mul(4);
            let fall_pc_offset = (bplan.br_idx.wrapping_add(1)).wrapping_mul(4);
            let taken_pc_offset = bplan.else_stub_idx.wrapping_mul(4);
            let then_edge_pc_offset = choose_u32(is_bne, taken_pc_offset, fall_pc_offset);
            let else_edge_pc_offset = choose_u32(is_bne, fall_pc_offset, taken_pc_offset);
            let then_block_pc_offset = fplan.blocks[then_t].start_idx.wrapping_mul(4);
            let else_block_pc_offset = fplan.blocks[else_t].start_idx.wrapping_mul(4);
            Rv32iBranchTraceKind::Emitted {
                opt_block,
                branch_pc_offset,
                is_bne,
                cond_reg,
                then_edge_pc_offset,
                else_edge_pc_offset,
                then_block_pc_offset,
                else_block_pc_offset,
            }
        }
    };
    Some(Rv32iBranchTraceEntry {
        func_idx: prov.func_idx,
        orig_block: prov.orig_block,
        kind,
    })
}

fn build_rv32i_trace_at(
    opt: &ModuleV2,
    plan: &Rv32iPlan,
    prog: &[Rv32iInstr],
    provs: &[IrBranchProvenance],
    i: usize,
    mut out: Vec<Rv32iBranchTraceEntry>,
) -> Option<Vec<Rv32iBranchTraceEntry>> {
    if i >= provs.len() {
        Some(out)
    } else {
        match build_rv32i_trace_entry(opt, plan, prog, provs[i]) {
            Some(entry) => {
                out.push(entry);
                build_rv32i_trace_at(opt, plan, prog, provs, i + 1, out)
            }
            None => None,
        }
    }
}

/// Fail-closed DAL-A branch-traceability extractor for verified MiniIR v2 RV32I `.text` bytes.
///
/// Maps every `TermV2::BrIf` in `orig` either to its exact emitted RV32I `beq`/`bne` PC offset
/// and both `then`/`else` target PC offsets in `.text`, or to its verified Gate 1 elimination
/// reason (`ConstantFolded`, `SameTargetFolded`, `JumpThreaded`, or `DeadBlock`).
pub fn extract_rv32i_v2_branch_trace(
    orig: &ModuleV2,
    opt: &ModuleV2,
    cert: &OptCert,
    plan: &Rv32iPlan,
    code_bytes: &[u8],
) -> Option<Vec<Rv32iBranchTraceEntry>> {
    if !validate_v2_pipeline(orig, opt, cert, plan, code_bytes) {
        return None;
    }
    let prog = match decode_code_bytes(code_bytes) {
        Some(p) => p,
        None => return None,
    };
    let provs = match extract_ir_branch_provenance(orig, opt, cert) {
        Some(p) => p,
        None => return None,
    };
    build_rv32i_trace_at(opt, plan, &prog, &provs, 0, Vec::new())
}

fn lift_boot_trace_entry(code_base: u32, e: Rv32iBranchTraceEntry) -> Rv32iBootBranchTraceEntry {
    let kind = match e.kind {
        Rv32iBranchTraceKind::Emitted {
            opt_block,
            branch_pc_offset,
            is_bne,
            cond_reg,
            then_edge_pc_offset,
            else_edge_pc_offset,
            then_block_pc_offset,
            else_block_pc_offset,
        } => Rv32iBootBranchTraceKind::Emitted {
            opt_block,
            branch_pc_offset,
            branch_pc: code_base.wrapping_add(branch_pc_offset),
            is_bne,
            cond_reg,
            then_edge_pc: code_base.wrapping_add(then_edge_pc_offset),
            else_edge_pc: code_base.wrapping_add(else_edge_pc_offset),
            then_block_pc: code_base.wrapping_add(then_block_pc_offset),
            else_block_pc: code_base.wrapping_add(else_block_pc_offset),
        },
        Rv32iBranchTraceKind::ConstantFolded { taken } => {
            Rv32iBootBranchTraceKind::ConstantFolded { taken }
        }
        Rv32iBranchTraceKind::SameTargetFolded => Rv32iBootBranchTraceKind::SameTargetFolded,
        Rv32iBranchTraceKind::JumpThreaded => Rv32iBootBranchTraceKind::JumpThreaded,
        Rv32iBranchTraceKind::DeadBlock => Rv32iBootBranchTraceKind::DeadBlock,
    };
    Rv32iBootBranchTraceEntry {
        func_idx: e.func_idx,
        orig_block: e.orig_block,
        kind,
    }
}

fn lift_boot_trace_at(
    code_base: u32,
    entries: &[Rv32iBranchTraceEntry],
    i: usize,
    mut out: Vec<Rv32iBootBranchTraceEntry>,
) -> Vec<Rv32iBootBranchTraceEntry> {
    if i >= entries.len() {
        out
    } else {
        out.push(lift_boot_trace_entry(code_base, entries[i]));
        lift_boot_trace_at(code_base, entries, i + 1, out)
    }
}

/// Fail-closed DAL-A branch-traceability extractor for a standalone bootable RV32I flat image.
///
/// Validates the full bootable image via `build_rv32i_v2_boot_image` and translates every
/// surviving `.text` branch PC offset and target offset to its exact absolute PC in
/// `boot_img.image_bytes` loaded at `cfg.image_base`.
pub fn extract_rv32i_v2_boot_branch_trace(
    orig: &ModuleV2,
    opt: &ModuleV2,
    cert: &OptCert,
    plan: &Rv32iPlan,
    code_bytes: &[u8],
    cfg: BootImageConfig,
) -> Option<Vec<Rv32iBootBranchTraceEntry>> {
    let boot_img = match build_rv32i_v2_boot_image(orig, opt, cert, plan, code_bytes, cfg) {
        Some(img) => img,
        None => return None,
    };
    let entries = match extract_rv32i_v2_branch_trace(orig, opt, cert, plan, code_bytes) {
        Some(e) => e,
        None => return None,
    };
    let code_base = cfg.image_base.wrapping_add(boot_img.stub_bytes_len);
    Some(lift_boot_trace_at(code_base, &entries, 0, Vec::new()))
}
