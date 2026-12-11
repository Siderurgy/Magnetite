#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::boxed::Box;
use alloc::vec::Vec;

/// Fixed schema version for MiniIR Milestone 1.
pub const MINI_IR_VERSION: u32 = 1;

/// Feature flag bits that a MiniIR module may declare.
/// All flags must be 0 under the Milestone 1 pure profile.
pub const FEATURE_IMPORTS: u32 = 1 << 0;
pub const FEATURE_WASI: u32 = 1 << 1;
pub const FEATURE_MEMORY: u32 = 1 << 2;
pub const FEATURE_TABLES: u32 = 1 << 3;
pub const FEATURE_GLOBALS: u32 = 1 << 4;
pub const FEATURE_START: u32 = 1 << 5;
pub const FEATURE_CALLS: u32 = 1 << 6;
pub const FEATURE_LOOPS: u32 = 1 << 7;
pub const FEATURE_FLOATS: u32 = 1 << 8;
pub const FEATURE_SIMD: u32 = 1 << 9;
pub const FEATURE_THREADS: u32 = 1 << 10;
pub const FEATURE_EXCEPTIONS: u32 = 1 << 11;
pub const FEATURE_GC: u32 = 1 << 12;

/// Backend-independent 32-bit binary operators in MiniIR.
///
/// Shift amounts are masked modulo 32 (matching Rust `wrapping_shl`/`wrapping_shr`,
/// WebAssembly Core 1.0 `i32.shl`/`i32.shr_u`, RV32I `sll`/`srl`, and ARM64 32-bit shifts).
/// Comparisons return `1u32` for true and `0u32` for false.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    /// Wrapping 32-bit addition.
    Add,
    /// Wrapping 32-bit subtraction.
    Sub,
    /// Bitwise AND.
    And,
    /// Bitwise OR.
    Or,
    /// Bitwise XOR.
    Xor,
    /// Logical shift left (shift amount mod 32).
    Shl,
    /// Logical (unsigned) shift right (shift amount mod 32).
    ShrU,
    /// Equality comparison (`1` if equal, else `0`).
    Eq,
    /// Inequality comparison (`1` if not equal, else `0`).
    Ne,
    /// Unsigned less-than (`1` if `lhs < rhs`, else `0`).
    LtU,
    /// Unsigned less-than-or-equal (`1` if `lhs <= rhs`, else `0`).
    LeU,
    /// Unsigned greater-than (`1` if `lhs > rhs`, else `0`).
    GtU,
    /// Unsigned greater-than-or-equal (`1` if `lhs >= rhs`, else `0`).
    GeU,
    /// Signed division (can trap on zero / overflow; explicitly unsupported in Milestone 1).
    DivS,
}

/// Backend-independent structured expression in MiniIR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    /// 32-bit integer constant.
    Const(u32),
    /// Read parameter (`0..param_count`) or local (`param_count..param_count+local_count`).
    LocalGet(u32),
    /// Evaluate `value`, store it into local slot `index`, then evaluate `body`.
    LocalLet {
        index: u32,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    /// Evaluate `lhs`, then `rhs`, then apply `op`.
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// Evaluate `cond`; if non-zero evaluate `then_branch`, else evaluate `else_branch`.
    IfElse {
        cond: Box<Expr>,
        then_branch: Box<Expr>,
        else_branch: Box<Expr>,
    },
    /// Explicitly unsupported construct placeholder (loops, calls, memory, floats, etc.)
    /// used to represent and verify explicit rejection of out-of-profile IR nodes.
    Unsupported(u32),
}

/// A single MiniIR function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    /// Export name bytes (target-independent UTF-8/ASCII symbol name).
    pub name: Vec<u8>,
    /// Number of 32-bit parameters.
    pub param_count: u32,
    /// Number of extra zero-initialized 32-bit local variables.
    pub local_count: u32,
    /// Number of 32-bit return values.
    pub result_count: u32,
    /// Function body expression.
    pub body: Expr,
}

/// A versioned, target-independent MiniIR module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    /// MiniIR schema version (`MINI_IR_VERSION`).
    pub version: u32,
    /// Bitmask of required module-level features (must be `0` in Milestone 1).
    pub feature_flags: u32,
    /// Functions defined in the module.
    pub functions: Vec<Function>,
}

/// Errors returned by the reference MiniIR interpreter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalError {
    UnsupportedIrVersion,
    UnsupportedModuleFeatures,
    InvalidFunctionCount,
    UnsupportedResultCount,
    ArityMismatch,
    LocalIndexOutOfBounds,
    UnsupportedBinOp,
    UnsupportedExpr,
}

/// Evaluate a pure supported binary operator on two 32-bit values.
pub fn eval_binop(op: BinOp, lhs: u32, rhs: u32) -> Result<u32, EvalError> {
    match op {
        BinOp::Add => Ok(lhs.wrapping_add(rhs)),
        BinOp::Sub => Ok(lhs.wrapping_sub(rhs)),
        BinOp::And => Ok(lhs & rhs),
        BinOp::Or => Ok(lhs | rhs),
        BinOp::Xor => Ok(lhs ^ rhs),
        BinOp::Shl => Ok(lhs.wrapping_shl(rhs)),
        BinOp::ShrU => Ok(lhs.wrapping_shr(rhs)),
        BinOp::Eq => Ok(if lhs == rhs { 1 } else { 0 }),
        BinOp::Ne => Ok(if lhs != rhs { 1 } else { 0 }),
        BinOp::LtU => Ok(if lhs < rhs { 1 } else { 0 }),
        BinOp::LeU => Ok(if lhs <= rhs { 1 } else { 0 }),
        BinOp::GtU => Ok(if lhs > rhs { 1 } else { 0 }),
        BinOp::GeU => Ok(if lhs >= rhs { 1 } else { 0 }),
        BinOp::DivS => Err(EvalError::UnsupportedBinOp),
    }
}

/// Evaluate an expression in a mutable local environment.
pub fn eval_expr(expr: &Expr, locals: &mut [u32]) -> Result<u32, EvalError> {
    match expr {
        Expr::Const(v) => Ok(*v),
        Expr::LocalGet(idx) => {
            let i = *idx as usize;
            if i < locals.len() {
                Ok(locals[i])
            } else {
                Err(EvalError::LocalIndexOutOfBounds)
            }
        }
        Expr::LocalLet { index, value, body } => {
            let v = eval_expr(value, locals)?;
            let i = *index as usize;
            if i < locals.len() {
                locals[i] = v;
                eval_expr(body, locals)
            } else {
                Err(EvalError::LocalIndexOutOfBounds)
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_expr(lhs, locals)?;
            let r = eval_expr(rhs, locals)?;
            eval_binop(*op, l, r)
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = eval_expr(cond, locals)?;
            if c != 0 {
                eval_expr(then_branch, locals)
            } else {
                eval_expr(else_branch, locals)
            }
        }
        Expr::Unsupported(_) => Err(EvalError::UnsupportedExpr),
    }
}

/// Evaluate a single-function pure MiniIR v1 module on the given 32-bit arguments.
pub fn eval_module(module: &Module, args: &[u32]) -> Result<u32, EvalError> {
    if module.version != MINI_IR_VERSION {
        return Err(EvalError::UnsupportedIrVersion);
    }
    if module.feature_flags != 0 {
        return Err(EvalError::UnsupportedModuleFeatures);
    }
    if module.functions.len() != 1 {
        return Err(EvalError::InvalidFunctionCount);
    }
    let func = &module.functions[0];
    if func.result_count != 1 {
        return Err(EvalError::UnsupportedResultCount);
    }
    if args.len() != func.param_count as usize {
        return Err(EvalError::ArityMismatch);
    }
    let total_locals = (func.param_count as usize).saturating_add(func.local_count as usize);
    let mut locals = Vec::new();
    let mut i: usize = 0;
    while i < args.len() {
        locals.push(args[i]);
        i += 1;
    }
    let mut j: usize = 0;
    let extra = func.local_count as usize;
    while j < extra {
        locals.push(0);
        j += 1;
    }
    if locals.len() != total_locals {
        return Err(EvalError::LocalIndexOutOfBounds);
    }
    eval_expr(&func.body, &mut locals)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn eval_arithmetic_bitwise_if_let() {
        // let t = (a + b) ^ 0x55aa55aa; if t <u c { t - 1 } else { (t >> 3) | (a << 2) }
        let body = Expr::LocalLet {
            index: 3,
            value: Box::new(Expr::Binary {
                op: BinOp::Xor,
                lhs: Box::new(Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(Expr::LocalGet(0)),
                    rhs: Box::new(Expr::LocalGet(1)),
                }),
                rhs: Box::new(Expr::Const(0x55aa_55aa)),
            }),
            body: Box::new(Expr::IfElse {
                cond: Box::new(Expr::Binary {
                    op: BinOp::LtU,
                    lhs: Box::new(Expr::LocalGet(3)),
                    rhs: Box::new(Expr::LocalGet(2)),
                }),
                then_branch: Box::new(Expr::Binary {
                    op: BinOp::Sub,
                    lhs: Box::new(Expr::LocalGet(3)),
                    rhs: Box::new(Expr::Const(1)),
                }),
                else_branch: Box::new(Expr::Binary {
                    op: BinOp::Or,
                    lhs: Box::new(Expr::Binary {
                        op: BinOp::ShrU,
                        lhs: Box::new(Expr::LocalGet(3)),
                        rhs: Box::new(Expr::Const(3)),
                    }),
                    rhs: Box::new(Expr::Binary {
                        op: BinOp::Shl,
                        lhs: Box::new(Expr::LocalGet(0)),
                        rhs: Box::new(Expr::Const(2)),
                    }),
                }),
            }),
        };
        let module = Module {
            version: MINI_IR_VERSION,
            feature_flags: 0,
            functions: vec![Function {
                name: b"compute".to_vec(),
                param_count: 3,
                local_count: 1,
                result_count: 1,
                body,
            }],
        };

        let a: u32 = 0xffff_fffe;
        let b: u32 = 5;
        let t = a.wrapping_add(b) ^ 0x55aa_55aa;
        let expected_then = t.wrapping_sub(1);
        assert_eq!(eval_module(&module, &[a, b, t + 1]), Ok(expected_then));
        let expected_else = (t >> 3) | (a << 2);
        assert_eq!(eval_module(&module, &[a, b, t]), Ok(expected_else));
    }
}
