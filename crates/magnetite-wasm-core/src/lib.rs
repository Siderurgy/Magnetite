#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::vec::Vec;
use magnetite_ir::{BinOp, Expr, Function, Module, MINI_IR_VERSION};

/// Pinned profile identifier for Magnetite Milestone 1 (WebAssembly Core 1.0 pure profile).
pub const PROFILE_ID_WASM10_PURE: u32 = 1;

/// Static profile limits enforced by the compiler and proved in Lean 4.
pub const MAX_PARAMS: u32 = 4;
pub const MAX_EXTRA_LOCALS: u32 = 16;
pub const MAX_STACK_DEPTH: u32 = 64;
pub const MAX_CONTROL_DEPTH: u32 = 32;
pub const MAX_EXPR_NODES: u32 = 1024;
pub const MAX_EXPORT_NAME_LEN: u32 = 64;

/// WebAssembly Core 1.0 (W3C Recommendation, 5 December 2019) binary constants.
const WASM_SECTION_TYPE: u8 = 0x01;
const WASM_SECTION_FUNCTION: u8 = 0x03;
const WASM_SECTION_EXPORT: u8 = 0x07;
const WASM_SECTION_CODE: u8 = 0x0A;

const WASM_FUNCTYPE: u8 = 0x60;
const WASM_VALTYPE_I32: u8 = 0x7F;
const WASM_EXPORT_FUNC: u8 = 0x00;

const OP_IF: u8 = 0x04;
const OP_ELSE: u8 = 0x05;
const OP_END: u8 = 0x0B;
const OP_LOCAL_GET: u8 = 0x20;
const OP_LOCAL_SET: u8 = 0x21;
const OP_I32_CONST: u8 = 0x41;

const OP_I32_EQ: u8 = 0x46;
const OP_I32_NE: u8 = 0x47;
const OP_I32_LT_U: u8 = 0x49;
const OP_I32_GT_U: u8 = 0x4B;
const OP_I32_LE_U: u8 = 0x4D;
const OP_I32_GE_U: u8 = 0x4F;
const OP_I32_ADD: u8 = 0x6A;
const OP_I32_SUB: u8 = 0x6B;
const OP_I32_AND: u8 = 0x71;
const OP_I32_OR: u8 = 0x72;
const OP_I32_XOR: u8 = 0x73;
const OP_I32_SHL: u8 = 0x74;
const OP_I32_SHR_U: u8 = 0x76;

/// Explicit backend configuration bound into compilation and per-output proof certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompileConfig {
    pub profile_id: u32,
    pub max_params: u32,
    pub max_extra_locals: u32,
    pub max_stack_depth: u32,
    pub max_control_depth: u32,
    pub max_expr_nodes: u32,
    pub max_export_name_len: u32,
}

impl CompileConfig {
    /// Pinned Milestone 1 WebAssembly Core 1.0 pure profile configuration.
    pub fn milestone1() -> Self {
        Self {
            profile_id: PROFILE_ID_WASM10_PURE,
            max_params: MAX_PARAMS,
            max_extra_locals: MAX_EXTRA_LOCALS,
            max_stack_depth: MAX_STACK_DEPTH,
            max_control_depth: MAX_CONTROL_DEPTH,
            max_expr_nodes: MAX_EXPR_NODES,
            max_export_name_len: MAX_EXPORT_NAME_LEN,
        }
    }
}

/// Explicit rejection reasons for out-of-profile MiniIR inputs or configurations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompileError {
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

/// Overflow-safe saturating addition on `u32` (never wraps, never panics).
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

/// Check whether a `CompileConfig` matches the pinned verified Milestone 1 profile.
pub fn is_valid_config(config: &CompileConfig) -> bool {
    config.profile_id == PROFILE_ID_WASM10_PURE
        && config.max_params == MAX_PARAMS
        && config.max_extra_locals == MAX_EXTRA_LOCALS
        && config.max_stack_depth == MAX_STACK_DEPTH
        && config.max_control_depth == MAX_CONTROL_DEPTH
        && config.max_expr_nodes == MAX_EXPR_NODES
        && config.max_export_name_len == MAX_EXPORT_NAME_LEN
}

/// Check whether an export name is non-empty, within `MAX_EXPORT_NAME_LEN`, and printable ASCII (`0x21..=0x7E`).
pub fn is_valid_export_name(name: &[u8]) -> bool {
    let len = name.len();
    if len == 0 || len > (MAX_EXPORT_NAME_LEN as usize) {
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

/// Map a supported `BinOp` to its WebAssembly Core 1.0 opcode byte.
pub fn binop_opcode(op: BinOp) -> Result<u8, CompileError> {
    match op {
        BinOp::Add => Ok(OP_I32_ADD),
        BinOp::Sub => Ok(OP_I32_SUB),
        BinOp::And => Ok(OP_I32_AND),
        BinOp::Or => Ok(OP_I32_OR),
        BinOp::Xor => Ok(OP_I32_XOR),
        BinOp::Shl => Ok(OP_I32_SHL),
        BinOp::ShrU => Ok(OP_I32_SHR_U),
        BinOp::Eq => Ok(OP_I32_EQ),
        BinOp::Ne => Ok(OP_I32_NE),
        BinOp::LtU => Ok(OP_I32_LT_U),
        BinOp::LeU => Ok(OP_I32_LE_U),
        BinOp::GtU => Ok(OP_I32_GT_U),
        BinOp::GeU => Ok(OP_I32_GE_U),
        BinOp::DivS => Err(CompileError::UnsupportedBinOp),
    }
}

/// Structural check of an expression: local indices in bounds, supported ops, no unsupported nodes.
pub fn check_expr_well_formed(expr: &Expr, total_locals: u32) -> Result<(), CompileError> {
    match expr {
        Expr::Const(_) => Ok(()),
        Expr::LocalGet(idx) => {
            if *idx < total_locals {
                Ok(())
            } else {
                Err(CompileError::LocalIndexOutOfBounds)
            }
        }
        Expr::LocalLet { index, value, body } => {
            if *index < total_locals {
                match check_expr_well_formed(value, total_locals) {
                    Ok(()) => check_expr_well_formed(body, total_locals),
                    Err(e) => Err(e),
                }
            } else {
                Err(CompileError::LocalIndexOutOfBounds)
            }
        }
        Expr::Binary { op, lhs, rhs } => match binop_opcode(*op) {
            Ok(_) => match check_expr_well_formed(lhs, total_locals) {
                Ok(()) => check_expr_well_formed(rhs, total_locals),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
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
        Expr::Unsupported(_) => Err(CompileError::UnsupportedExpr),
    }
}

/// Saturated AST node count of an expression.
pub fn expr_node_count(expr: &Expr) -> u32 {
    match expr {
        Expr::Const(_) => 1,
        Expr::LocalGet(_) => 1,
        Expr::LocalLet { value, body, .. } => {
            sat_add_u32(1, sat_add_u32(expr_node_count(value), expr_node_count(body)))
        }
        Expr::Binary { lhs, rhs, .. } => {
            sat_add_u32(1, sat_add_u32(expr_node_count(lhs), expr_node_count(rhs)))
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => sat_add_u32(
            1,
            sat_add_u32(
                expr_node_count(cond),
                sat_add_u32(expr_node_count(then_branch), expr_node_count(else_branch)),
            ),
        ),
        Expr::Unsupported(_) => 1,
    }
}

/// Saturated peak operand-stack depth required to evaluate `expr` above its entry stack height.
pub fn expr_stack_depth(expr: &Expr) -> u32 {
    match expr {
        Expr::Const(_) => 1,
        Expr::LocalGet(_) => 1,
        Expr::LocalLet { value, body, .. } => {
            max_u32(expr_stack_depth(value), expr_stack_depth(body))
        }
        Expr::Binary { lhs, rhs, .. } => {
            max_u32(expr_stack_depth(lhs), sat_add_u32(1, expr_stack_depth(rhs)))
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => max_u32(
            expr_stack_depth(cond),
            max_u32(expr_stack_depth(then_branch), expr_stack_depth(else_branch)),
        ),
        Expr::Unsupported(_) => 0,
    }
}

/// Saturated peak structured `if/else` control nesting depth inside `expr`.
pub fn expr_control_depth(expr: &Expr) -> u32 {
    match expr {
        Expr::Const(_) => 0,
        Expr::LocalGet(_) => 0,
        Expr::LocalLet { value, body, .. } => {
            max_u32(expr_control_depth(value), expr_control_depth(body))
        }
        Expr::Binary { lhs, rhs, .. } => {
            max_u32(expr_control_depth(lhs), expr_control_depth(rhs))
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => max_u32(
            expr_control_depth(cond),
            sat_add_u32(
                1,
                max_u32(
                    expr_control_depth(then_branch),
                    expr_control_depth(else_branch),
                ),
            ),
        ),
        Expr::Unsupported(_) => 0,
    }
}

/// Validate a single MiniIR function against the Milestone 1 profile.
pub fn validate_function(func: &Function) -> Result<(), CompileError> {
    if !is_valid_export_name(&func.name) {
        return Err(CompileError::InvalidExportName);
    }
    if func.param_count > MAX_PARAMS {
        return Err(CompileError::TooManyParams);
    }
    if func.local_count > MAX_EXTRA_LOCALS {
        return Err(CompileError::TooManyLocals);
    }
    if func.result_count != 1 {
        return Err(CompileError::UnsupportedResultCount);
    }
    let total_locals = func.param_count + func.local_count;
    match check_expr_well_formed(&func.body, total_locals) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    if expr_node_count(&func.body) > MAX_EXPR_NODES {
        return Err(CompileError::ExprNodeLimitExceeded);
    }
    if expr_stack_depth(&func.body) > MAX_STACK_DEPTH {
        return Err(CompileError::StackDepthLimitExceeded);
    }
    if expr_control_depth(&func.body) > MAX_CONTROL_DEPTH {
        return Err(CompileError::ControlDepthLimitExceeded);
    }
    Ok(())
}

/// Validate a MiniIR module against the Milestone 1 profile.
pub fn validate_module(module: &Module) -> Result<(), CompileError> {
    if module.version != MINI_IR_VERSION {
        return Err(CompileError::UnsupportedIrVersion);
    }
    if module.feature_flags != 0 {
        return Err(CompileError::UnsupportedModuleFeatures);
    }
    if module.functions.len() != 1 {
        return Err(CompileError::InvalidFunctionCount);
    }
    validate_function(&module.functions[0])
}

/// Append all bytes from `src` onto `dst`.
pub fn append_slice(dst: &mut Vec<u8>, src: &[u8]) {
    let mut i: usize = 0;
    let len = src.len();
    while i < len {
        dst.push(src[i]);
        i += 1;
    }
}

/// Canonical unsigned 32-bit LEB128 encoding (WebAssembly Core 1.0 §5.2.2, 1..=5 bytes).
pub fn encode_u32_leb(val: u32, out: &mut Vec<u8>) {
    if val < 0x80 {
        out.push(val as u8);
        return;
    }
    out.push(((val & 0x7F) as u8) | 0x80);
    let v1 = val >> 7;
    if v1 < 0x80 {
        out.push(v1 as u8);
        return;
    }
    out.push(((v1 & 0x7F) as u8) | 0x80);
    let v2 = v1 >> 7;
    if v2 < 0x80 {
        out.push(v2 as u8);
        return;
    }
    out.push(((v2 & 0x7F) as u8) | 0x80);
    let v3 = v2 >> 7;
    if v3 < 0x80 {
        out.push(v3 as u8);
        return;
    }
    out.push(((v3 & 0x7F) as u8) | 0x80);
    let v4 = v3 >> 7;
    out.push(v4 as u8);
}

/// Arithmetic right shift by 7 bits on a two's-complement 32-bit bit pattern stored in `u32`.
pub fn asr7_u32(x: u32) -> u32 {
    if (x & 0x8000_0000) != 0 {
        (x >> 7) | 0xFE00_0000
    } else {
        x >> 7
    }
}

/// Termination predicate for signed 32-bit LEB128 step.
pub fn sleb_done(byte: u8, next: u32) -> bool {
    (next == 0 && (byte & 0x40) == 0) || (next == 0xFFFF_FFFF && (byte & 0x40) != 0)
}

/// Canonical signed 32-bit LEB128 encoding (`s32`, WebAssembly Core 1.0 §5.2.2, 1..=5 bytes).
/// Encodes `bits` interpreted as a two's-complement `i32` without signed integer casts.
pub fn encode_i32_sleb(bits: u32, out: &mut Vec<u8>) {
    let b0 = (bits & 0x7F) as u8;
    let v1 = asr7_u32(bits);
    if sleb_done(b0, v1) {
        out.push(b0);
        return;
    }
    out.push(b0 | 0x80);

    let b1 = (v1 & 0x7F) as u8;
    let v2 = asr7_u32(v1);
    if sleb_done(b1, v2) {
        out.push(b1);
        return;
    }
    out.push(b1 | 0x80);

    let b2 = (v2 & 0x7F) as u8;
    let v3 = asr7_u32(v2);
    if sleb_done(b2, v3) {
        out.push(b2);
        return;
    }
    out.push(b2 | 0x80);

    let b3 = (v3 & 0x7F) as u8;
    let v4 = asr7_u32(v3);
    if sleb_done(b3, v4) {
        out.push(b3);
        return;
    }
    out.push(b3 | 0x80);

    let b4 = (v4 & 0x7F) as u8;
    out.push(b4);
}

/// Emit WebAssembly Core 1.0 bytecode instructions directly for an expression.
pub fn emit_expr(expr: &Expr, out: &mut Vec<u8>) -> Result<(), CompileError> {
    match expr {
        Expr::Const(v) => {
            out.push(OP_I32_CONST);
            encode_i32_sleb(*v, out);
            Ok(())
        }
        Expr::LocalGet(idx) => {
            out.push(OP_LOCAL_GET);
            encode_u32_leb(*idx, out);
            Ok(())
        }
        Expr::LocalLet { index, value, body } => match emit_expr(value, out) {
            Ok(()) => {
                out.push(OP_LOCAL_SET);
                encode_u32_leb(*index, out);
                emit_expr(body, out)
            }
            Err(e) => Err(e),
        },
        Expr::Binary { op, lhs, rhs } => match emit_expr(lhs, out) {
            Ok(()) => match emit_expr(rhs, out) {
                Ok(()) => match binop_opcode(*op) {
                    Ok(opcode) => {
                        out.push(opcode);
                        Ok(())
                    }
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => match emit_expr(cond, out) {
            Ok(()) => {
                out.push(OP_IF);
                out.push(WASM_VALTYPE_I32);
                match emit_expr(then_branch, out) {
                    Ok(()) => {
                        out.push(OP_ELSE);
                        match emit_expr(else_branch, out) {
                            Ok(()) => {
                                out.push(OP_END);
                                Ok(())
                            }
                            Err(e) => Err(e),
                        }
                    }
                    Err(e) => Err(e),
                }
            }
            Err(e) => Err(e),
        },
        Expr::Unsupported(_) => Err(CompileError::UnsupportedExpr),
    }
}

/// Emit a single WebAssembly binary section: `section_id`, `u32_leb(payload.len())`, `payload`.
pub fn emit_section(section_id: u8, payload: &[u8], out: &mut Vec<u8>) {
    out.push(section_id);
    encode_u32_leb(payload.len() as u32, out);
    append_slice(out, payload);
}

/// Push `param_count` (`<= 4`) copies of `i32` valtype byte `0x7F`.
pub fn emit_param_types(param_count: u32, out: &mut Vec<u8>) {
    if param_count >= 1 {
        out.push(WASM_VALTYPE_I32);
    }
    if param_count >= 2 {
        out.push(WASM_VALTYPE_I32);
    }
    if param_count >= 3 {
        out.push(WASM_VALTYPE_I32);
    }
    if param_count >= 4 {
        out.push(WASM_VALTYPE_I32);
    }
}

/// Emit the WebAssembly `vec(locals)` header for a function body.
pub fn emit_locals_header(local_count: u32, out: &mut Vec<u8>) {
    if local_count == 0 {
        out.push(0x00);
    } else {
        out.push(0x01);
        encode_u32_leb(local_count, out);
        out.push(WASM_VALTYPE_I32);
    }
}

/// Compile a MiniIR v1 module directly into final WebAssembly Core 1.0 `.wasm` bytes.
pub fn compile_module(module: &Module) -> Result<Vec<u8>, CompileError> {
    match validate_module(module) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    let func = &module.functions[0];

    let mut out = Vec::new();

    // Magic ("\0asm") + Version 1
    out.push(0x00);
    out.push(0x61);
    out.push(0x73);
    out.push(0x6D);
    out.push(0x01);
    out.push(0x00);
    out.push(0x00);
    out.push(0x00);

    // Section 1: Type section (1 function type: (i32^param_count) -> (i32))
    let mut type_payload = Vec::new();
    type_payload.push(0x01);
    type_payload.push(WASM_FUNCTYPE);
    encode_u32_leb(func.param_count, &mut type_payload);
    emit_param_types(func.param_count, &mut type_payload);
    type_payload.push(0x01);
    type_payload.push(WASM_VALTYPE_I32);
    emit_section(WASM_SECTION_TYPE, &type_payload, &mut out);

    // Section 3: Function section (1 function with typeidx 0)
    let mut func_payload = Vec::new();
    func_payload.push(0x01);
    func_payload.push(0x00);
    emit_section(WASM_SECTION_FUNCTION, &func_payload, &mut out);

    // Section 7: Export section (1 exported function at funcidx 0)
    let mut export_payload = Vec::new();
    export_payload.push(0x01);
    encode_u32_leb(func.name.len() as u32, &mut export_payload);
    append_slice(&mut export_payload, &func.name);
    export_payload.push(WASM_EXPORT_FUNC);
    export_payload.push(0x00);
    emit_section(WASM_SECTION_EXPORT, &export_payload, &mut out);

    // Section 10: Code section (1 function body)
    let mut func_body = Vec::new();
    emit_locals_header(func.local_count, &mut func_body);
    match emit_expr(&func.body, &mut func_body) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    func_body.push(OP_END);

    let mut code_payload = Vec::new();
    code_payload.push(0x01);
    encode_u32_leb(func_body.len() as u32, &mut code_payload);
    append_slice(&mut code_payload, &func_body);
    emit_section(WASM_SECTION_CODE, &code_payload, &mut out);

    Ok(out)
}

/// Compile a MiniIR v1 module under an explicit `CompileConfig`.
pub fn compile_module_with_config(
    module: &Module,
    config: &CompileConfig,
) -> Result<Vec<u8>, CompileError> {
    if !is_valid_config(config) {
        return Err(CompileError::UnsupportedConfig);
    }
    compile_module(module)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::boxed::Box;
    use alloc::vec;
    use magnetite_ir::FEATURE_MEMORY;

    #[test]
    fn sleb_boundary_vectors() {
        let cases: &[(u32, &[u8])] = &[
            (0, &[0x00]),
            (63, &[0x3F]),
            (64, &[0xC0, 0x00]),
            (0xFFFF_FFFF, &[0x7F]),                  // -1
            (0xFFFF_FFC0, &[0x40]),                  // -64
            (0xFFFF_FFBF, &[0xBF, 0x7F]),            // -65
            (0x7FFF_FFFF, &[0xFF, 0xFF, 0xFF, 0xFF, 0x07]), // i32::MAX
            (0x8000_0000, &[0x80, 0x80, 0x80, 0x80, 0x78]), // i32::MIN
        ];
        for (val, expected) in cases {
            let mut out = Vec::new();
            encode_i32_sleb(*val, &mut out);
            assert_eq!(out.as_slice(), *expected, "sleb mismatch for 0x{:08x}", val);
        }
    }

    #[test]
    fn uleb_boundary_vectors() {
        let cases: &[(u32, &[u8])] = &[
            (0, &[0x00]),
            (127, &[0x7F]),
            (128, &[0x80, 0x01]),
            (16383, &[0xFF, 0x7F]),
            (16384, &[0x80, 0x80, 0x01]),
            (0xFFFF_FFFF, &[0xFF, 0xFF, 0xFF, 0xFF, 0x0F]),
        ];
        for (val, expected) in cases {
            let mut out = Vec::new();
            encode_u32_leb(*val, &mut out);
            assert_eq!(out.as_slice(), *expected, "uleb mismatch for 0x{:08x}", val);
        }
    }

    #[test]
    fn rejects_unsupported_inputs() {
        let valid_fn = Function {
            name: b"f".to_vec(),
            param_count: 2,
            local_count: 0,
            result_count: 1,
            body: Expr::Binary {
                op: BinOp::Add,
                lhs: Box::new(Expr::LocalGet(0)),
                rhs: Box::new(Expr::LocalGet(1)),
            },
        };
        let valid_mod = Module {
            version: MINI_IR_VERSION,
            feature_flags: 0,
            functions: vec![valid_fn.clone()],
        };
        assert!(compile_module(&valid_mod).is_ok());

        let mut bad_ver = valid_mod.clone();
        bad_ver.version = 2;
        assert_eq!(compile_module(&bad_ver), Err(CompileError::UnsupportedIrVersion));

        let mut bad_feat = valid_mod.clone();
        bad_feat.feature_flags = FEATURE_MEMORY;
        assert_eq!(compile_module(&bad_feat), Err(CompileError::UnsupportedModuleFeatures));

        let mut bad_params = valid_mod.clone();
        bad_params.functions[0].param_count = 5;
        assert_eq!(compile_module(&bad_params), Err(CompileError::TooManyParams));

        let mut bad_div = valid_mod.clone();
        bad_div.functions[0].body = Expr::Binary {
            op: BinOp::DivS,
            lhs: Box::new(Expr::LocalGet(0)),
            rhs: Box::new(Expr::LocalGet(1)),
        };
        assert_eq!(compile_module(&bad_div), Err(CompileError::UnsupportedBinOp));

        let mut bad_unsup = valid_mod.clone();
        bad_unsup.functions[0].body = Expr::Unsupported(42);
        assert_eq!(compile_module(&bad_unsup), Err(CompileError::UnsupportedExpr));
    }
}
