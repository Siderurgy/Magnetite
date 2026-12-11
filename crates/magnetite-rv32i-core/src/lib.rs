#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::vec::Vec;
use magnetite_ir::{BinOp, Expr, Function, Module, MINI_IR_VERSION};

/// Pinned Milestone 2 RV32I profile identifier (`RV32I` unprivileged base ISA, pure leaf function).
pub const PROFILE_ID_RV32I_PURE: u32 = 2;

/// Static profile limits enforced by the RV32I compiler core and proved in Lean 4.
pub const MAX_PARAMS: u32 = 4;
pub const MAX_EXTRA_LOCALS: u32 = 16;
pub const MAX_STACK_DEPTH: u32 = 64;
pub const MAX_CONTROL_DEPTH: u32 = 32;
pub const MAX_EXPR_NODES: u32 = 256;
pub const MAX_EXPORT_NAME_LEN: u32 = 64;

/// RV32I architectural register numbers (RISC-V Unprivileged ISA, ILP32 calling convention).
pub const REG_ZERO: u32 = 0; // x0
pub const REG_RA: u32 = 1; // x1
pub const REG_SP: u32 = 2; // x2
pub const REG_T0: u32 = 5; // x5 (caller-saved scratch)
pub const REG_A0: u32 = 10; // x10 (arg 0 / return value)
pub const REG_A1: u32 = 11; // x11 (arg 1)
pub const REG_A2: u32 = 12; // x12 (arg 2)
pub const REG_A3: u32 = 13; // x13 (arg 3)

/// RV32I base opcodes (bits [6:0]).
pub const OP_LUI: u32 = 0x37;
pub const OP_JAL: u32 = 0x6F;
pub const OP_JALR: u32 = 0x67;
pub const OP_BRANCH: u32 = 0x63;
pub const OP_LOAD: u32 = 0x03;
pub const OP_STORE: u32 = 0x23;
pub const OP_IMM: u32 = 0x13;
pub const OP_REG: u32 = 0x33;

/// RV32I funct3 constants (bits [14:12]).
pub const F3_ADD_SUB: u32 = 0x0;
pub const F3_SLL: u32 = 0x1;
pub const F3_SLTU: u32 = 0x3;
pub const F3_XOR: u32 = 0x4;
pub const F3_SRL: u32 = 0x5;
pub const F3_OR: u32 = 0x6;
pub const F3_AND: u32 = 0x7;
pub const F3_BEQ: u32 = 0x0;
pub const F3_WORD: u32 = 0x2;
pub const F3_JALR: u32 = 0x0;

/// RV32I funct7 constants (bits [31:25]).
pub const F7_BASE: u32 = 0x00;
pub const F7_SUB: u32 = 0x20;

/// Explicit compiler configuration bound into manifests, certificates, and Lean proofs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rv32iConfig {
    pub profile_id: u32,
    pub max_params: u32,
    pub max_extra_locals: u32,
    pub max_stack_depth: u32,
    pub max_control_depth: u32,
    pub max_expr_nodes: u32,
    pub max_export_name_len: u32,
}

impl Rv32iConfig {
    /// Pinned Milestone 2 RV32I pure-function configuration.
    pub fn milestone2() -> Self {
        Self {
            profile_id: PROFILE_ID_RV32I_PURE,
            max_params: MAX_PARAMS,
            max_extra_locals: MAX_EXTRA_LOCALS,
            max_stack_depth: MAX_STACK_DEPTH,
            max_control_depth: MAX_CONTROL_DEPTH,
            max_expr_nodes: MAX_EXPR_NODES,
            max_export_name_len: MAX_EXPORT_NAME_LEN,
        }
    }
}

/// DAL-A structural traceability entry mapping each `Expr::IfElse` node to its
/// exact emitted RV32I `beq a0, x0, else_rel` PC byte offset and branch targets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BranchTraceEntry {
    /// Sequential emission index (`0, 1, ...`, strictly increasing by `beq_pc_offset`).
    pub if_index: u32,
    /// Byte offset of the emitted `beq a0, x0, else_rel` instruction from the start of `.text`.
    pub beq_pc_offset: u32,
    /// Byte offset of the `else` branch entry from the start of `.text`.
    pub else_pc_offset: u32,
    /// Byte offset of the join point immediately after `else` from the start of `.text`.
    pub join_pc_offset: u32,
}

/// Compiled RV32I output: raw little-endian 32-bit machine-code bytes, exact
/// stack frame size, and verified branch-traceability table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledRv32i {
    pub code_bytes: Vec<u8>,
    pub frame_bytes: u32,
    pub branch_table: Vec<BranchTraceEntry>,
}

/// Explicit, panic-free rejection reasons for unsupported inputs or configurations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rv32iCompileError {
    UnsupportedConfig,
    UnsupportedIrVersion,
    UnsupportedModuleFeatures,
    InvalidFunctionCount,
    InvalidExportName,
    TooManyParams,
    TooManyLocals,
    UnsupportedResultCount,
    LocalIndexOutOfBounds,
    UnsupportedBinOp,
    UnsupportedExpr,
    ExprNodeLimitExceeded,
    StackDepthLimitExceeded,
    ControlDepthLimitExceeded,
}

/// Saturating `u32` addition (total, panic-free, Aeneas-friendly).
pub fn sat_add_u32(a: u32, b: u32) -> u32 {
    let rem = u32::MAX - a;
    if b > rem {
        u32::MAX
    } else {
        a + b
    }
}

/// Maximum of two `u32` values.
pub fn max_u32(a: u32, b: u32) -> u32 {
    if a >= b {
        a
    } else {
        b
    }
}

/// Check that the supplied compiler configuration matches the pinned Milestone 2 RV32I profile.
pub fn is_valid_config(config: &Rv32iConfig) -> bool {
    config.profile_id == PROFILE_ID_RV32I_PURE
        && config.max_params == MAX_PARAMS
        && config.max_extra_locals == MAX_EXTRA_LOCALS
        && config.max_stack_depth == MAX_STACK_DEPTH
        && config.max_control_depth == MAX_CONTROL_DEPTH
        && config.max_expr_nodes == MAX_EXPR_NODES
        && config.max_export_name_len == MAX_EXPORT_NAME_LEN
}

/// Printable non-whitespace ASCII export name (`1..=64` bytes, `0x21..=0x7E`).
pub fn is_valid_export_name(name: &[u8]) -> bool {
    let len = name.len();
    if len == 0 || len > MAX_EXPORT_NAME_LEN as usize {
        return false;
    }
    let mut i: usize = 0;
    let mut ok = true;
    while i < len {
        let b = name[i];
        if b < 0x21 || b > 0x7E {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Check whether a `MiniIR` binary operator is supported by the RV32I pure profile.
pub fn is_supported_binop(op: BinOp) -> bool {
    match op {
        BinOp::Add
        | BinOp::Sub
        | BinOp::And
        | BinOp::Or
        | BinOp::Xor
        | BinOp::Shl
        | BinOp::ShrU
        | BinOp::Eq
        | BinOp::Ne
        | BinOp::LtU
        | BinOp::LeU
        | BinOp::GtU
        | BinOp::GeU => true,
        BinOp::DivS => false,
    }
}

/// Check that every node in `expr` uses supported constructs and in-bounds local indices.
pub fn check_expr_well_formed(expr: &Expr, total_locals: u32) -> Result<(), Rv32iCompileError> {
    match expr {
        Expr::Const(_) => Ok(()),
        Expr::LocalGet(idx) => {
            if *idx < total_locals {
                Ok(())
            } else {
                Err(Rv32iCompileError::LocalIndexOutOfBounds)
            }
        }
        Expr::LocalLet { index, value, body } => {
            if *index >= total_locals {
                return Err(Rv32iCompileError::LocalIndexOutOfBounds);
            }
            match check_expr_well_formed(value, total_locals) {
                Ok(()) => check_expr_well_formed(body, total_locals),
                Err(e) => Err(e),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            if !is_supported_binop(*op) {
                return Err(Rv32iCompileError::UnsupportedBinOp);
            }
            match check_expr_well_formed(lhs, total_locals) {
                Ok(()) => check_expr_well_formed(rhs, total_locals),
                Err(e) => Err(e),
            }
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => match check_expr_well_formed(cond, total_locals) {
            Ok(()) => match check_expr_well_formed(then_branch, total_locals) {
                Ok(()) => check_expr_well_formed(else_branch, total_locals),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Expr::Unsupported(_) => Err(Rv32iCompileError::UnsupportedExpr),
    }
}

/// Saturating AST node count for an expression.
pub fn expr_node_count(expr: &Expr) -> u32 {
    match expr {
        Expr::Const(_) => 1,
        Expr::LocalGet(_) => 1,
        Expr::LocalLet { value, body, .. } => {
            let v = expr_node_count(value);
            let b = expr_node_count(body);
            sat_add_u32(1, sat_add_u32(v, b))
        }
        Expr::Binary { lhs, rhs, .. } => {
            let l = expr_node_count(lhs);
            let r = expr_node_count(rhs);
            sat_add_u32(1, sat_add_u32(l, r))
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = expr_node_count(cond);
            let t = expr_node_count(then_branch);
            let e = expr_node_count(else_branch);
            sat_add_u32(1, sat_add_u32(c, sat_add_u32(t, e)))
        }
        Expr::Unsupported(_) => 1,
    }
}

/// Exact static operand-stack depth required to evaluate `expr` (matches MiniIR `stackDepth`).
pub fn expr_stack_depth(expr: &Expr) -> u32 {
    match expr {
        Expr::Const(_) => 1,
        Expr::LocalGet(_) => 1,
        Expr::LocalLet { value, body, .. } => {
            let v = expr_stack_depth(value);
            let b = expr_stack_depth(body);
            max_u32(v, b)
        }
        Expr::Binary { lhs, rhs, .. } => {
            let l = expr_stack_depth(lhs);
            let r = expr_stack_depth(rhs);
            max_u32(l, sat_add_u32(1, r))
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = expr_stack_depth(cond);
            let t = expr_stack_depth(then_branch);
            let e = expr_stack_depth(else_branch);
            max_u32(c, max_u32(t, e))
        }
        Expr::Unsupported(_) => 1,
    }
}

/// Exact static control-nesting depth of `expr` (matches MiniIR `controlDepth`).
pub fn expr_control_depth(expr: &Expr) -> u32 {
    match expr {
        Expr::Const(_) => 0,
        Expr::LocalGet(_) => 0,
        Expr::LocalLet { value, body, .. } => {
            let v = expr_control_depth(value);
            let b = expr_control_depth(body);
            max_u32(v, b)
        }
        Expr::Binary { lhs, rhs, .. } => {
            let l = expr_control_depth(lhs);
            let r = expr_control_depth(rhs);
            max_u32(l, r)
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = expr_control_depth(cond);
            let t = expr_control_depth(then_branch);
            let e = expr_control_depth(else_branch);
            max_u32(c, sat_add_u32(1, max_u32(t, e)))
        }
        Expr::Unsupported(_) => 0,
    }
}

/// Validate a single MiniIR function against the Milestone 2 RV32I profile.
pub fn validate_function(func: &Function) -> Result<(), Rv32iCompileError> {
    if !is_valid_export_name(&func.name) {
        return Err(Rv32iCompileError::InvalidExportName);
    }
    if func.param_count > MAX_PARAMS {
        return Err(Rv32iCompileError::TooManyParams);
    }
    if func.local_count > MAX_EXTRA_LOCALS {
        return Err(Rv32iCompileError::TooManyLocals);
    }
    if func.result_count != 1 {
        return Err(Rv32iCompileError::UnsupportedResultCount);
    }
    let total_locals = func.param_count + func.local_count;
    match check_expr_well_formed(&func.body, total_locals) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    if expr_node_count(&func.body) > MAX_EXPR_NODES {
        return Err(Rv32iCompileError::ExprNodeLimitExceeded);
    }
    if expr_stack_depth(&func.body) > MAX_STACK_DEPTH {
        return Err(Rv32iCompileError::StackDepthLimitExceeded);
    }
    if expr_control_depth(&func.body) > MAX_CONTROL_DEPTH {
        return Err(Rv32iCompileError::ControlDepthLimitExceeded);
    }
    Ok(())
}

/// Validate a MiniIR module against the Milestone 2 RV32I profile.
pub fn validate_module(module: &Module) -> Result<(), Rv32iCompileError> {
    if module.version != MINI_IR_VERSION {
        return Err(Rv32iCompileError::UnsupportedIrVersion);
    }
    if module.feature_flags != 0 {
        return Err(Rv32iCompileError::UnsupportedModuleFeatures);
    }
    if module.functions.len() != 1 {
        return Err(Rv32iCompileError::InvalidFunctionCount);
    }
    validate_function(&module.functions[0])
}

/// Pure RV32I 32-bit instruction encoders (all 6 RISC-V formats: R, I, S, B, U, J).

pub fn encode_r(funct7: u32, rs2: u32, rs1: u32, funct3: u32, rd: u32, opcode: u32) -> u32 {
    ((funct7 & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
}

pub fn encode_i(imm12: u32, rs1: u32, funct3: u32, rd: u32, opcode: u32) -> u32 {
    ((imm12 & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
}

pub fn encode_s(imm12: u32, rs2: u32, rs1: u32, funct3: u32, opcode: u32) -> u32 {
    (((imm12 >> 5) & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((imm12 & 0x1F) << 7)
        | (opcode & 0x7F)
}

pub fn encode_b(imm13: u32, rs2: u32, rs1: u32, funct3: u32, opcode: u32) -> u32 {
    (((imm13 >> 12) & 0x1) << 31)
        | (((imm13 >> 5) & 0x3F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | (((imm13 >> 1) & 0xF) << 8)
        | (((imm13 >> 11) & 0x1) << 7)
        | (opcode & 0x7F)
}

pub fn encode_u(imm_hi20: u32, rd: u32, opcode: u32) -> u32 {
    (imm_hi20 & 0xFFFF_F000) | ((rd & 0x1F) << 7) | (opcode & 0x7F)
}

pub fn encode_j(imm21: u32, rd: u32, opcode: u32) -> u32 {
    (((imm21 >> 20) & 0x1) << 31)
        | (((imm21 >> 1) & 0x3FF) << 21)
        | (((imm21 >> 11) & 0x1) << 20)
        | (((imm21 >> 12) & 0xFF) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
}

/// Append a 32-bit RV32I instruction word in little-endian byte order.
pub fn push_u32_le(word: u32, out: &mut Vec<u8>) {
    out.push((word & 0xFF) as u8);
    out.push(((word >> 8) & 0xFF) as u8);
    out.push(((word >> 16) & 0xFF) as u8);
    out.push(((word >> 24) & 0xFF) as u8);
}

/// True iff `v` fits in a signed 12-bit RV32I immediate (`[-2048, +2047]`).
pub fn fits_signed_imm12(v: u32) -> bool {
    v < 0x800 || v >= 0xFFFF_F800
}

/// Exact number of RV32I instructions emitted for constant `v` (`1` or `2`).
pub fn const_instr_count(v: u32) -> u32 {
    if fits_signed_imm12(v) {
        1
    } else if (v & 0xFFF) == 0 {
        1
    } else {
        2
    }
}

/// Exact number of RV32I instructions emitted for binary operator `op` (`1` or `2`).
pub fn binop_instr_count(op: BinOp) -> u32 {
    match op {
        BinOp::Add
        | BinOp::Sub
        | BinOp::And
        | BinOp::Or
        | BinOp::Xor
        | BinOp::Shl
        | BinOp::ShrU
        | BinOp::LtU
        | BinOp::GtU => 1,
        BinOp::Eq | BinOp::Ne | BinOp::LeU | BinOp::GeU => 2,
        BinOp::DivS => 0,
    }
}

/// Exact number of RV32I instructions emitted for a well-formed expression.
/// Allows single-pass forward emission of `beq` and `jal` offsets without backpatching.
pub fn expr_instr_count(expr: &Expr) -> u32 {
    match expr {
        Expr::Const(v) => const_instr_count(*v),
        Expr::LocalGet(_) => 1,
        Expr::LocalLet { value, body, .. } => {
            let v = expr_instr_count(value);
            let b = expr_instr_count(body);
            sat_add_u32(1, sat_add_u32(v, b))
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = expr_instr_count(lhs);
            let r = expr_instr_count(rhs);
            let op_n = binop_instr_count(*op);
            sat_add_u32(sat_add_u32(2, op_n), sat_add_u32(l, r))
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = expr_instr_count(cond);
            let t = expr_instr_count(then_branch);
            let e = expr_instr_count(else_branch);
            sat_add_u32(2, sat_add_u32(c, sat_add_u32(t, e)))
        }
        Expr::Unsupported(_) => 0,
    }
}

/// Emit 1 or 2 RV32I instructions loading the exact 32-bit constant `v` into `a0`.
pub fn emit_const_a0(v: u32, out: &mut Vec<u8>) {
    if fits_signed_imm12(v) {
        push_u32_le(encode_i(v, REG_ZERO, F3_ADD_SUB, REG_A0, OP_IMM), out);
    } else if (v & 0xFFF) == 0 {
        push_u32_le(encode_u(v, REG_A0, OP_LUI), out);
    } else {
        let hi = v.wrapping_add(0x800) & 0xFFFF_F000;
        let lo = v & 0xFFF;
        push_u32_le(encode_u(hi, REG_A0, OP_LUI), out);
        push_u32_le(encode_i(lo, REG_A0, F3_ADD_SUB, REG_A0, OP_IMM), out);
    }
}

/// Emit 1 or 2 RV32I instructions computing `a0 := op(t0, a0)`.
pub fn emit_binop_t0_a0(op: BinOp, out: &mut Vec<u8>) -> Result<(), Rv32iCompileError> {
    match op {
        BinOp::Add => {
            push_u32_le(
                encode_r(F7_BASE, REG_A0, REG_T0, F3_ADD_SUB, REG_A0, OP_REG),
                out,
            );
            Ok(())
        }
        BinOp::Sub => {
            push_u32_le(
                encode_r(F7_SUB, REG_A0, REG_T0, F3_ADD_SUB, REG_A0, OP_REG),
                out,
            );
            Ok(())
        }
        BinOp::And => {
            push_u32_le(
                encode_r(F7_BASE, REG_A0, REG_T0, F3_AND, REG_A0, OP_REG),
                out,
            );
            Ok(())
        }
        BinOp::Or => {
            push_u32_le(
                encode_r(F7_BASE, REG_A0, REG_T0, F3_OR, REG_A0, OP_REG),
                out,
            );
            Ok(())
        }
        BinOp::Xor => {
            push_u32_le(
                encode_r(F7_BASE, REG_A0, REG_T0, F3_XOR, REG_A0, OP_REG),
                out,
            );
            Ok(())
        }
        BinOp::Shl => {
            push_u32_le(
                encode_r(F7_BASE, REG_A0, REG_T0, F3_SLL, REG_A0, OP_REG),
                out,
            );
            Ok(())
        }
        BinOp::ShrU => {
            push_u32_le(
                encode_r(F7_BASE, REG_A0, REG_T0, F3_SRL, REG_A0, OP_REG),
                out,
            );
            Ok(())
        }
        BinOp::LtU => {
            push_u32_le(
                encode_r(F7_BASE, REG_A0, REG_T0, F3_SLTU, REG_A0, OP_REG),
                out,
            );
            Ok(())
        }
        BinOp::GtU => {
            push_u32_le(
                encode_r(F7_BASE, REG_T0, REG_A0, F3_SLTU, REG_A0, OP_REG),
                out,
            );
            Ok(())
        }
        BinOp::Eq => {
            push_u32_le(
                encode_r(F7_BASE, REG_A0, REG_T0, F3_XOR, REG_A0, OP_REG),
                out,
            );
            push_u32_le(encode_i(1, REG_A0, F3_SLTU, REG_A0, OP_IMM), out);
            Ok(())
        }
        BinOp::Ne => {
            push_u32_le(
                encode_r(F7_BASE, REG_A0, REG_T0, F3_XOR, REG_A0, OP_REG),
                out,
            );
            push_u32_le(
                encode_r(F7_BASE, REG_A0, REG_ZERO, F3_SLTU, REG_A0, OP_REG),
                out,
            );
            Ok(())
        }
        BinOp::LeU => {
            push_u32_le(
                encode_r(F7_BASE, REG_T0, REG_A0, F3_SLTU, REG_A0, OP_REG),
                out,
            );
            push_u32_le(encode_i(1, REG_A0, F3_XOR, REG_A0, OP_IMM), out);
            Ok(())
        }
        BinOp::GeU => {
            push_u32_le(
                encode_r(F7_BASE, REG_A0, REG_T0, F3_SLTU, REG_A0, OP_REG),
                out,
            );
            push_u32_le(encode_i(1, REG_A0, F3_XOR, REG_A0, OP_IMM), out);
            Ok(())
        }
        BinOp::DivS => Err(Rv32iCompileError::UnsupportedBinOp),
    }
}

/// Emit RV32I machine code for `expr` at temporary operand-stack depth `temp_depth`,
/// leaving the evaluated 32-bit value in `a0` and appending branch-trace entries.
pub fn emit_expr(
    expr: &Expr,
    total_locals: u32,
    temp_depth: u32,
    out: &mut Vec<u8>,
    branches: &mut Vec<BranchTraceEntry>,
) -> Result<(), Rv32iCompileError> {
    match expr {
        Expr::Const(v) => {
            emit_const_a0(*v, out);
            Ok(())
        }
        Expr::LocalGet(idx) => {
            let off = (*idx) * 4;
            push_u32_le(encode_i(off, REG_SP, F3_WORD, REG_A0, OP_LOAD), out);
            Ok(())
        }
        Expr::LocalLet { index, value, body } => {
            match emit_expr(value, total_locals, temp_depth, out, branches) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            let off = (*index) * 4;
            push_u32_le(encode_s(off, REG_A0, REG_SP, F3_WORD, OP_STORE), out);
            emit_expr(body, total_locals, temp_depth, out, branches)
        }
        Expr::Binary { op, lhs, rhs } => {
            match emit_expr(lhs, total_locals, temp_depth, out, branches) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            let temp_off = (total_locals + temp_depth) * 4;
            push_u32_le(encode_s(temp_off, REG_A0, REG_SP, F3_WORD, OP_STORE), out);
            match emit_expr(rhs, total_locals, temp_depth + 1, out, branches) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            push_u32_le(encode_i(temp_off, REG_SP, F3_WORD, REG_T0, OP_LOAD), out);
            emit_binop_t0_a0(*op, out)
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => {
            match emit_expr(cond, total_locals, temp_depth, out, branches) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            let beq_pc = out.len() as u32;
            let then_instrs = expr_instr_count(then_branch);
            let else_instrs = expr_instr_count(else_branch);
            let else_rel = (then_instrs + 2) * 4;
            let join_rel = (else_instrs + 1) * 4;
            let else_pc = beq_pc + else_rel;
            let join_pc = else_pc + (else_instrs * 4);
            let if_index = branches.len() as u32;
            branches.push(BranchTraceEntry {
                if_index,
                beq_pc_offset: beq_pc,
                else_pc_offset: else_pc,
                join_pc_offset: join_pc,
            });
            push_u32_le(
                encode_b(else_rel, REG_ZERO, REG_A0, F3_BEQ, OP_BRANCH),
                out,
            );
            match emit_expr(then_branch, total_locals, temp_depth, out, branches) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            push_u32_le(encode_j(join_rel, REG_ZERO, OP_JAL), out);
            emit_expr(else_branch, total_locals, temp_depth, out, branches)
        }
        Expr::Unsupported(_) => Err(Rv32iCompileError::UnsupportedExpr),
    }
}

/// Compute 16-byte-aligned bounded stack frame size for `total_locals` + `max_stack`.
pub fn compute_frame_bytes(total_locals: u32, max_stack: u32) -> u32 {
    let slots = total_locals + max_stack;
    let raw = slots * 4;
    ((raw + 15) / 16) * 16
}

/// Emit parameter stores into local slots `0..param_count-1`.
pub fn emit_param_stores(param_count: u32, out: &mut Vec<u8>) {
    if param_count >= 1 {
        push_u32_le(encode_s(0, REG_A0, REG_SP, F3_WORD, OP_STORE), out);
    }
    if param_count >= 2 {
        push_u32_le(encode_s(4, REG_A1, REG_SP, F3_WORD, OP_STORE), out);
    }
    if param_count >= 3 {
        push_u32_le(encode_s(8, REG_A2, REG_SP, F3_WORD, OP_STORE), out);
    }
    if param_count >= 4 {
        push_u32_le(encode_s(12, REG_A3, REG_SP, F3_WORD, OP_STORE), out);
    }
}

/// Emit zero-initialization stores for extra local slots `param_count..param_count+local_count-1`.
pub fn emit_extra_local_zeros(param_count: u32, local_count: u32, out: &mut Vec<u8>) {
    let mut j: u32 = 0;
    while j < local_count {
        let off = (param_count + j) * 4;
        push_u32_le(encode_s(off, REG_ZERO, REG_SP, F3_WORD, OP_STORE), out);
        j += 1;
    }
}

/// Compile a MiniIR v1 module directly into raw RV32I machine-code bytes and
/// branch-traceability table under the pinned Milestone 2 RV32I profile.
pub fn compile_module(module: &Module) -> Result<CompiledRv32i, Rv32iCompileError> {
    match validate_module(module) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }

    let func = &module.functions[0];
    let total_locals = func.param_count + func.local_count;
    let max_stack = expr_stack_depth(&func.body);
    let frame_bytes = compute_frame_bytes(total_locals, max_stack);

    let mut out: Vec<u8> = Vec::new();
    let mut branches: Vec<BranchTraceEntry> = Vec::new();

    // Prologue: allocate 16-byte-aligned stack frame, store args, zero extra locals.
    let neg_frame = 0u32.wrapping_sub(frame_bytes);
    push_u32_le(encode_i(neg_frame, REG_SP, F3_ADD_SUB, REG_SP, OP_IMM), &mut out);
    emit_param_stores(func.param_count, &mut out);
    emit_extra_local_zeros(func.param_count, func.local_count, &mut out);

    // Body: evaluate expression into `a0`, recording every `IfElse` `beq` PC offset.
    match emit_expr(&func.body, total_locals, 0, &mut out, &mut branches) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }

    // Epilogue: restore `sp` and return to `ra` (`jalr x0, ra, 0`).
    push_u32_le(encode_i(frame_bytes, REG_SP, F3_ADD_SUB, REG_SP, OP_IMM), &mut out);
    push_u32_le(encode_i(0, REG_RA, F3_JALR, REG_ZERO, OP_JALR), &mut out);

    Ok(CompiledRv32i {
        code_bytes: out,
        frame_bytes,
        branch_table: branches,
    })
}

/// Compile a MiniIR v1 module directly to RV32I machine-code bytes after validating
/// the explicit `Rv32iConfig`.
pub fn compile_module_with_config(
    module: &Module,
    config: &Rv32iConfig,
) -> Result<CompiledRv32i, Rv32iCompileError> {
    if !is_valid_config(config) {
        return Err(Rv32iCompileError::UnsupportedConfig);
    }
    compile_module(module)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::boxed::Box;
    use alloc::vec;

    #[test]
    fn encodes_known_rv32i_words() {
        // addi sp, sp, -16 -> 0xFF010113
        assert_eq!(
            encode_i(0u32.wrapping_sub(16), REG_SP, F3_ADD_SUB, REG_SP, OP_IMM),
            0xFF01_0113
        );
        // addi sp, sp, 16 -> 0x01010113
        assert_eq!(encode_i(16, REG_SP, F3_ADD_SUB, REG_SP, OP_IMM), 0x0101_0113);
        // jalr x0, ra, 0 (ret) -> 0x00008067
        assert_eq!(encode_i(0, REG_RA, F3_JALR, REG_ZERO, OP_JALR), 0x0000_8067);
        // add a0, t0, a0 -> 0x00A28533
        assert_eq!(
            encode_r(F7_BASE, REG_A0, REG_T0, F3_ADD_SUB, REG_A0, OP_REG),
            0x00A2_8533
        );
        // beq a0, x0, +16 -> imm13=16 -> bit[4]=1 -> 0x00050863
        assert_eq!(encode_b(16, REG_ZERO, REG_A0, F3_BEQ, OP_BRANCH), 0x0005_0863);
        // jal x0, +8 -> 0x0080006F
        assert_eq!(encode_j(8, REG_ZERO, OP_JAL), 0x0080_006F);
    }

    #[test]
    fn compiles_branch_and_records_exact_trace_offsets() {
        let m = Module {
            version: MINI_IR_VERSION,
            feature_flags: 0,
            functions: vec![Function {
                name: b"pick".to_vec(),
                param_count: 2,
                local_count: 0,
                result_count: 1,
                body: Expr::IfElse {
                    cond: Box::new(Expr::LocalGet(0)),
                    then_branch: Box::new(Expr::Const(0xDEAD_BEEF)),
                    else_branch: Box::new(Expr::LocalGet(1)),
                },
            }],
        };
        let compiled = compile_module_with_config(&m, &Rv32iConfig::milestone2()).unwrap();
        assert_eq!(compiled.frame_bytes, 16);
        assert_eq!(compiled.branch_table.len(), 1);
        let tr = compiled.branch_table[0];
        assert_eq!(tr.if_index, 0);
        // Prologue: addi sp (-16), sw a0, sw a1 (3 instrs = 12 bytes); cond: lw a0 (1 instr = 4 bytes)
        assert_eq!(tr.beq_pc_offset, 16);
        // then_branch: lui + addi (2 instrs) + beq (1) + jal (1) = 4 instrs = 16 bytes -> else at 32
        assert_eq!(tr.else_pc_offset, 32);
        // else_branch: lw a0 (1 instr = 4 bytes) -> join at 36
        assert_eq!(tr.join_pc_offset, 36);
        // Total: 36 + epilogue (2 instrs = 8 bytes) = 44 bytes
        assert_eq!(compiled.code_bytes.len(), 44);
    }
}
