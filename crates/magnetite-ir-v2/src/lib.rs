#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod codec;

use alloc::vec;
use alloc::vec::Vec;

pub use codec::{
    decode_module_v2, encode_module_v2, MINI_IR_V2_FEATURE_TRAP, MINI_IR_V2_KNOWN_FEATURE_FLAGS,
    MINI_IR_V2_MAGIC_LEN,
};

/// Version tag for MiniIR v2 modules (CFG/SSA + calls + loops + linear memory + i*/u8..u64).
pub const MINI_IR_V2_VERSION: u32 = 2;

/// Scalar integer types supported by MiniIR v2.
///
/// Every runtime value is stored canonically in a `u64` with all bits above
/// `ty.bit_width()` zeroed (`val & ty.mask()`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntTy {
    U8,
    I8,
    U16,
    I16,
    U32,
    I32,
    U64,
    I64,
}

impl IntTy {
    pub fn bit_width(self) -> u32 {
        match self {
            IntTy::U8 | IntTy::I8 => 8,
            IntTy::U16 | IntTy::I16 => 16,
            IntTy::U32 | IntTy::I32 => 32,
            IntTy::U64 | IntTy::I64 => 64,
        }
    }

    pub fn is_signed(self) -> bool {
        match self {
            IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 => true,
            IntTy::U8 | IntTy::U16 | IntTy::U32 | IntTy::U64 => false,
        }
    }

    pub fn is_64(self) -> bool {
        match self {
            IntTy::U64 | IntTy::I64 => true,
            _ => false,
        }
    }

    pub fn mask(self) -> u64 {
        match self {
            IntTy::U8 | IntTy::I8 => 0x0000_0000_0000_00FF,
            IntTy::U16 | IntTy::I16 => 0x0000_0000_0000_FFFF,
            IntTy::U32 | IntTy::I32 => 0x0000_0000_FFFF_FFFF,
            IntTy::U64 | IntTy::I64 => 0xFFFF_FFFF_FFFF_FFFF,
        }
    }

    pub fn sign_bit(self) -> u64 {
        match self {
            IntTy::U8 | IntTy::I8 => 0x0000_0000_0000_0080,
            IntTy::U16 | IntTy::I16 => 0x0000_0000_0000_8000,
            IntTy::U32 | IntTy::I32 => 0x0000_0000_8000_0000,
            IntTy::U64 | IntTy::I64 => 0x8000_0000_0000_0000,
        }
    }

    pub fn shift_mask(self) -> u32 {
        match self {
            IntTy::U8 | IntTy::I8 => 7,
            IntTy::U16 | IntTy::I16 => 15,
            IntTy::U32 | IntTy::I32 => 31,
            IntTy::U64 | IntTy::I64 => 63,
        }
    }
}

/// Binary operators in MiniIR v2.
///
/// Arithmetic/bitwise/shift ops produce `op_ty`; comparison ops produce `IntTy::U32` (0 or 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOpV2 {
    Add,
    Sub,
    And,
    Or,
    Xor,
    Shl,
    ShrU,
    ShrS,
    Eq,
    Ne,
    LtU,
    LeU,
    GtU,
    GeU,
    LtS,
    LeS,
    GtS,
    GeS,
}

impl BinOpV2 {
    pub fn is_comparison(self) -> bool {
        match self {
            BinOpV2::Eq
            | BinOpV2::Ne
            | BinOpV2::LtU
            | BinOpV2::LeU
            | BinOpV2::GtU
            | BinOpV2::GeU
            | BinOpV2::LtS
            | BinOpV2::LeS
            | BinOpV2::GtS
            | BinOpV2::GeS => true,
            _ => false,
        }
    }

    pub fn result_ty(self, op_ty: IntTy) -> IntTy {
        if self.is_comparison() {
            IntTy::U32
        } else {
            op_ty
        }
    }
}

/// Explicit width/signedness integer conversion operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CastOp {
    /// Zero-extend from strictly narrower `src_ty` to `dst_ty`.
    ZExt,
    /// Sign-extend from strictly narrower `src_ty` to `dst_ty`.
    SExt,
    /// Truncate from strictly wider `src_ty` to `dst_ty`.
    Trunc,
    /// Same-width reinterpretation (`u32 <-> i32`, `u8 <-> i8`, etc.).
    Bitcast,
}

/// Little-endian linear byte memory access width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemWidth {
    Byte,
    Half,
    Word,
    DWord,
}

impl MemWidth {
    pub fn bytes(self) -> u32 {
        match self {
            MemWidth::Byte => 1,
            MemWidth::Half => 2,
            MemWidth::Word => 4,
            MemWidth::DWord => 8,
        }
    }

    pub fn bits(self) -> u32 {
        match self {
            MemWidth::Byte => 8,
            MemWidth::Half => 16,
            MemWidth::Word => 32,
            MemWidth::DWord => 64,
        }
    }

    pub fn as_int_ty(self) -> IntTy {
        match self {
            MemWidth::Byte => IntTy::U8,
            MemWidth::Half => IntTy::U16,
            MemWidth::Word => IntTy::U32,
            MemWidth::DWord => IntTy::U64,
        }
    }
}

/// Straight-line SSA instructions inside a `BlockV2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InstrV2 {
    /// `dst = const(val) : ty` (canonically masked to `ty`).
    Const { dst: u32, ty: IntTy, val: u64 },
    /// `dst = src` (same-type copy).
    Copy { dst: u32, src: u32 },
    /// `dst = lhs <op> rhs` at operand type `op_ty`.
    Binary {
        dst: u32,
        op: BinOpV2,
        op_ty: IntTy,
        lhs: u32,
        rhs: u32,
    },
    /// `dst = cast(src : src_ty -> dst_ty)`.
    Cast {
        dst: u32,
        op: CastOp,
        src_ty: IntTy,
        dst_ty: IntTy,
        src: u32,
    },
    /// Little-endian linear memory load with natural alignment and bounds checking.
    Load {
        dst: u32,
        width: MemWidth,
        signed: bool,
        dst_ty: IntTy,
        addr: u32,
    },
    /// Little-endian linear memory store with natural alignment and bounds checking.
    Store {
        width: MemWidth,
        addr: u32,
        val: u32,
    },
    /// Direct intra-module function call: `dst = functions[callee](args...)`.
    Call {
        dst: u32,
        callee: u32,
        args: Vec<u32>,
    },
}

/// Block control-flow terminator with explicit SSA block arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TermV2 {
    /// Unconditional jump to `blocks[target]` binding its block parameters to `args`.
    Jump { target: u32, args: Vec<u32> },
    /// Conditional branch: if `cond != 0` jump to `then_target(then_args)`, else `else_target(else_args)`.
    BrIf {
        cond: u32,
        then_target: u32,
        then_args: Vec<u32>,
        else_target: u32,
        else_args: Vec<u32>,
    },
    /// Return `val` from the current function.
    Return { val: u32 },
    /// Abort execution immediately with an observable trap.
    ///
    /// This is a defined abort, not an undefined result: `Trap` has no successors, no
    /// operands, no memory effect, and never yields a value. Evaluation reaching it stops
    /// with [`EvalErrorV2::Trapped`]. It exists so that a lowered checked operation
    /// (division/remainder by zero, overflow checks, `unreachable`) can express "abort
    /// here" instead of fabricating a return value.
    ///
    /// Gated by [`MINI_IR_V2_FEATURE_TRAP`] in [`ModuleV2::feature_flags`]: the binary
    /// decoder decodes `Trap` structurally (and rejects unknown feature-flag bits), while
    /// [`validate_v2_module`] rejects any module containing `Trap` without that flag set.
    Trap,
}

/// Closed-scope SSA basic block.
///
/// Every value read inside `instrs` or `term` must be defined either in `params`
/// or by a preceding instruction in `instrs`. This keeps every block self-contained
/// for both WebAssembly structured-CFG lowering and native register allocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockV2 {
    pub params: Vec<u32>,
    pub instrs: Vec<InstrV2>,
    pub term: TermV2,
}

/// Single MiniIR v2 function in closed-scope block-parameter SSA form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionV2 {
    pub name: Vec<u8>,
    pub value_types: Vec<IntTy>,
    pub param_count: u32,
    pub ret_ty: IntTy,
    pub blocks: Vec<BlockV2>,
}

/// Complete backend-independent MiniIR v2 module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleV2 {
    pub version: u32,
    pub feature_flags: u32,
    /// Linear byte-addressed memory size in bytes (`0` = pure module with no linear memory).
    pub mem_size: u32,
    /// Index of the exported entry function in `functions`.
    pub entry_func: u32,
    pub functions: Vec<FunctionV2>,
}

/// Deterministic error codes for `validate_v2_module` and `eval_v2_module`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalErrorV2 {
    InvalidModule,
    InvalidFuncIndex,
    ArityMismatch,
    MemorySizeMismatch,
    OutOfFuel,
    MemoryOutOfBounds,
    MemoryMisaligned,
    InternalInvariant,
    /// Execution reached a [`TermV2::Trap`] terminator and aborted.
    Trapped,
}

/// Successful evaluation result of a MiniIR v2 module invocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalOutcomeV2 {
    pub value: u64,
    pub mem: Vec<u8>,
}

/// Mask `val` to the canonical bit-width of `ty`.
pub fn mask_val(ty: IntTy, val: u64) -> u64 {
    val & ty.mask()
}

/// Sign-extend a value of width `ty` to 64 bits (returned as two's-complement `u64`).
pub fn sext_to_u64(ty: IntTy, val: u64) -> u64 {
    let m = val & ty.mask();
    if (m & ty.sign_bit()) != 0 {
        m | (!ty.mask())
    } else {
        m
    }
}

/// Total two's-complement signed less-than comparison at width `ty`.
pub fn signed_lt(ty: IntTy, a: u64, b: u64) -> bool {
    let sb = ty.sign_bit();
    let ma = (a & ty.mask()) ^ sb;
    let mb = (b & ty.mask()) ^ sb;
    ma < mb
}

/// Total arithmetic right shift at width `ty` with shift count masked by `ty.bit_width() - 1`.
pub fn shr_s_val(ty: IntTy, a: u64, b: u64) -> u64 {
    let sh = (b as u32) & ty.shift_mask();
    let s = sext_to_u64(ty, a);
    if sh == 0 {
        s & ty.mask()
    } else if (s & 0x8000_0000_0000_0000) != 0 {
        let shifted = s >> sh;
        let fill_shift = 64 - sh;
        let fill = (!0u64) << fill_shift;
        (shifted | fill) & ty.mask()
    } else {
        (s >> sh) & ty.mask()
    }
}

/// Evaluate a binary operator at `op_ty`.
pub fn eval_binop_v2(op: BinOpV2, op_ty: IntTy, lhs: u64, rhs: u64) -> u64 {
    let a = mask_val(op_ty, lhs);
    let b = mask_val(op_ty, rhs);
    let sh = (b as u32) & op_ty.shift_mask();
    match op {
        BinOpV2::Add => mask_val(op_ty, a.wrapping_add(b)),
        BinOpV2::Sub => mask_val(op_ty, a.wrapping_sub(b)),
        BinOpV2::And => a & b,
        BinOpV2::Or => a | b,
        BinOpV2::Xor => a ^ b,
        BinOpV2::Shl => mask_val(op_ty, a << sh),
        BinOpV2::ShrU => mask_val(op_ty, a >> sh),
        BinOpV2::ShrS => shr_s_val(op_ty, a, b),
        BinOpV2::Eq => {
            if a == b {
                1
            } else {
                0
            }
        }
        BinOpV2::Ne => {
            if a != b {
                1
            } else {
                0
            }
        }
        BinOpV2::LtU => {
            if a < b {
                1
            } else {
                0
            }
        }
        BinOpV2::LeU => {
            if a <= b {
                1
            } else {
                0
            }
        }
        BinOpV2::GtU => {
            if a > b {
                1
            } else {
                0
            }
        }
        BinOpV2::GeU => {
            if a >= b {
                1
            } else {
                0
            }
        }
        BinOpV2::LtS => {
            if signed_lt(op_ty, a, b) {
                1
            } else {
                0
            }
        }
        BinOpV2::LeS => {
            if !signed_lt(op_ty, b, a) {
                1
            } else {
                0
            }
        }
        BinOpV2::GtS => {
            if signed_lt(op_ty, b, a) {
                1
            } else {
                0
            }
        }
        BinOpV2::GeS => {
            if !signed_lt(op_ty, a, b) {
                1
            } else {
                0
            }
        }
    }
}

/// Evaluate an explicit integer conversion.
pub fn eval_cast_v2(op: CastOp, src_ty: IntTy, dst_ty: IntTy, val: u64) -> u64 {
    match op {
        CastOp::ZExt => mask_val(dst_ty, mask_val(src_ty, val)),
        CastOp::SExt => mask_val(dst_ty, sext_to_u64(src_ty, val)),
        CastOp::Trunc => mask_val(dst_ty, val),
        CastOp::Bitcast => mask_val(dst_ty, val),
    }
}

/// Check that a cast's source and destination widths match the `CastOp` kind.
pub fn cast_op_valid(op: CastOp, src_ty: IntTy, dst_ty: IntTy) -> bool {
    let sw = src_ty.bit_width();
    let dw = dst_ty.bit_width();
    match op {
        CastOp::ZExt | CastOp::SExt => sw < dw,
        CastOp::Trunc => sw > dw,
        CastOp::Bitcast => sw == dw,
    }
}

fn is_valid_ascii_name_at(name: &[u8], i: usize) -> bool {
    if i >= name.len() {
        true
    } else {
        let b = name[i];
        if b < 0x20 || b > 0x7E {
            false
        } else {
            is_valid_ascii_name_at(name, i + 1)
        }
    }
}

fn is_valid_ascii_name(name: &[u8]) -> bool {
    if name.is_empty() {
        false
    } else {
        is_valid_ascii_name_at(name, 0)
    }
}

fn check_edge_args_at(
    f: &FunctionV2,
    defined_in_block: &[bool],
    target_params: &[u32],
    args: &[u32],
    i: usize,
) -> bool {
    if i >= args.len() {
        true
    } else {
        let num_vals = f.value_types.len();
        let a = args[i] as usize;
        let p = target_params[i] as usize;
        if a >= num_vals || p >= num_vals || a >= defined_in_block.len() {
            false
        } else if !defined_in_block[a] || f.value_types[a] != f.value_types[p] {
            false
        } else {
            check_edge_args_at(f, defined_in_block, target_params, args, i + 1)
        }
    }
}

fn check_edge_args(
    f: &FunctionV2,
    defined_in_block: &[bool],
    target: u32,
    args: &[u32],
) -> bool {
    let t = target as usize;
    if t >= f.blocks.len() {
        return false;
    }
    let target_params = &f.blocks[t].params;
    if args.len() != target_params.len() {
        return false;
    }
    check_edge_args_at(f, defined_in_block, target_params, args, 0)
}

fn check_call_args_at(
    f: &FunctionV2,
    callee_fn: &FunctionV2,
    defined_in_block: &[bool],
    callee_params: &[u32],
    args: &[u32],
    k: usize,
) -> bool {
    if k >= args.len() {
        true
    } else {
        let num_vals = f.value_types.len();
        let arg_v = args[k] as usize;
        let param_v = callee_params[k] as usize;
        if arg_v >= num_vals
            || arg_v >= defined_in_block.len()
            || !defined_in_block[arg_v]
            || param_v >= callee_fn.value_types.len()
        {
            false
        } else if f.value_types[arg_v] != callee_fn.value_types[param_v] {
            false
        } else {
            check_call_args_at(f, callee_fn, defined_in_block, callee_params, args, k + 1)
        }
    }
}

fn check_call_args(
    m: &ModuleV2,
    f: &FunctionV2,
    defined_in_block: &[bool],
    callee: u32,
    args: &[u32],
    dst: u32,
) -> bool {
    let num_vals = f.value_types.len();
    let d = dst as usize;
    let c = callee as usize;
    if d >= num_vals || c >= m.functions.len() {
        return false;
    }
    let callee_fn = &m.functions[c];
    if callee_fn.blocks.is_empty() {
        return false;
    }
    let callee_params = &callee_fn.blocks[0].params;
    if args.len() != callee_fn.param_count as usize || args.len() != callee_params.len() {
        return false;
    }
    if f.value_types[d] != callee_fn.ret_ty {
        return false;
    }
    check_call_args_at(f, callee_fn, defined_in_block, callee_params, args, 0)
}

fn validate_block_instrs_at(
    m: &ModuleV2,
    f: &FunctionV2,
    instrs: &[InstrV2],
    i: usize,
    defined_globally: &mut [bool],
    defined_in_block: &mut [bool],
) -> bool {
    if i >= instrs.len() {
        return true;
    }
    let num_vals = f.value_types.len();
    if defined_globally.len() != num_vals || defined_in_block.len() != num_vals {
        return false;
    }
    match &instrs[i] {
        InstrV2::Const { dst, ty, .. } => {
            let d = *dst as usize;
            if d >= num_vals || defined_globally[d] || f.value_types[d] != *ty {
                return false;
            }
            defined_globally[d] = true;
            defined_in_block[d] = true;
        }
        InstrV2::Copy { dst, src } => {
            let d = *dst as usize;
            let s = *src as usize;
            if d >= num_vals || s >= num_vals || defined_globally[d] || !defined_in_block[s] {
                return false;
            }
            if f.value_types[d] != f.value_types[s] {
                return false;
            }
            defined_globally[d] = true;
            defined_in_block[d] = true;
        }
        InstrV2::Binary {
            dst,
            op,
            op_ty,
            lhs,
            rhs,
        } => {
            let d = *dst as usize;
            let l = *lhs as usize;
            let r = *rhs as usize;
            if d >= num_vals || l >= num_vals || r >= num_vals {
                return false;
            }
            if defined_globally[d] || !defined_in_block[l] || !defined_in_block[r] {
                return false;
            }
            if f.value_types[l] != *op_ty || f.value_types[r] != *op_ty {
                return false;
            }
            if f.value_types[d] != op.result_ty(*op_ty) {
                return false;
            }
            defined_globally[d] = true;
            defined_in_block[d] = true;
        }
        InstrV2::Cast {
            dst,
            op,
            src_ty,
            dst_ty,
            src,
        } => {
            let d = *dst as usize;
            let s = *src as usize;
            if d >= num_vals || s >= num_vals || defined_globally[d] || !defined_in_block[s] {
                return false;
            }
            if !cast_op_valid(*op, *src_ty, *dst_ty) {
                return false;
            }
            if f.value_types[s] != *src_ty || f.value_types[d] != *dst_ty {
                return false;
            }
            defined_globally[d] = true;
            defined_in_block[d] = true;
        }
        InstrV2::Load {
            dst,
            width,
            dst_ty,
            addr,
            ..
        } => {
            let d = *dst as usize;
            let a = *addr as usize;
            if m.mem_size == 0 || d >= num_vals || a >= num_vals {
                return false;
            }
            if defined_globally[d] || !defined_in_block[a] {
                return false;
            }
            if f.value_types[a] != IntTy::U32 {
                return false;
            }
            if width.bits() > dst_ty.bit_width() || f.value_types[d] != *dst_ty {
                return false;
            }
            defined_globally[d] = true;
            defined_in_block[d] = true;
        }
        InstrV2::Store { width, addr, val } => {
            let a = *addr as usize;
            let v = *val as usize;
            if m.mem_size == 0 || a >= num_vals || v >= num_vals {
                return false;
            }
            if !defined_in_block[a] || !defined_in_block[v] {
                return false;
            }
            if f.value_types[a] != IntTy::U32 {
                return false;
            }
            if width.bits() > f.value_types[v].bit_width() {
                return false;
            }
        }
        InstrV2::Call { dst, callee, args } => {
            let d = *dst as usize;
            if d >= num_vals || defined_globally[d] {
                return false;
            }
            if !check_call_args(m, f, defined_in_block, *callee, args, *dst) {
                return false;
            }
            defined_globally[d] = true;
            defined_in_block[d] = true;
        }
    }
    validate_block_instrs_at(m, f, instrs, i + 1, defined_globally, defined_in_block)
}

fn validate_block_params_at(
    params: &[u32],
    num_vals: usize,
    pi: usize,
    defined_globally: &mut [bool],
    defined_in_block: &mut [bool],
) -> bool {
    if pi >= params.len() {
        true
    } else if defined_globally.len() != num_vals || defined_in_block.len() != num_vals {
        false
    } else {
        let p = params[pi] as usize;
        if p >= num_vals || defined_globally[p] {
            false
        } else {
            defined_globally[p] = true;
            defined_in_block[p] = true;
            validate_block_params_at(params, num_vals, pi + 1, defined_globally, defined_in_block)
        }
    }
}

fn validate_single_block_v2(
    m: &ModuleV2,
    f: &FunctionV2,
    block: &BlockV2,
    defined_globally: &mut [bool],
) -> bool {
    let num_vals = f.value_types.len();
    let mut defined_in_block = vec![false; num_vals];
    if !validate_block_params_at(
        &block.params,
        num_vals,
        0,
        defined_globally,
        &mut defined_in_block,
    ) {
        return false;
    }
    if !validate_block_instrs_at(m, f, &block.instrs, 0, defined_globally, &mut defined_in_block) {
        return false;
    }
    match &block.term {
        TermV2::Jump { target, args } => check_edge_args(f, &defined_in_block, *target, args),
        TermV2::BrIf {
            cond,
            then_target,
            then_args,
            else_target,
            else_args,
        } => {
            let c = *cond as usize;
            c < num_vals
                && defined_in_block[c]
                && check_edge_args(f, &defined_in_block, *then_target, then_args)
                && check_edge_args(f, &defined_in_block, *else_target, else_args)
        }
        TermV2::Return { val } => {
            let v = *val as usize;
            v < num_vals && defined_in_block[v] && f.value_types[v] == f.ret_ty
        }
        // A trap is only valid in a module that declares trap support, so a backend or
        // decoder that does not understand traps can never be handed one by accident.
        TermV2::Trap => (m.feature_flags & MINI_IR_V2_FEATURE_TRAP) != 0,
    }
}

fn validate_blocks_at(
    m: &ModuleV2,
    f: &FunctionV2,
    bi: usize,
    defined_globally: &mut [bool],
) -> bool {
    if bi >= f.blocks.len() {
        true
    } else if !validate_single_block_v2(m, f, &f.blocks[bi], defined_globally) {
        false
    } else {
        validate_blocks_at(m, f, bi + 1, defined_globally)
    }
}

fn validate_function_v2(m: &ModuleV2, f: &FunctionV2) -> bool {
    if !is_valid_ascii_name(&f.name) || f.blocks.is_empty() {
        return false;
    }
    if f.blocks[0].params.len() != f.param_count as usize {
        return false;
    }
    let num_vals = f.value_types.len();
    let mut defined_globally = vec![false; num_vals];
    validate_blocks_at(m, f, 0, &mut defined_globally)
}

fn validate_functions_at(m: &ModuleV2, fi: usize) -> bool {
    if fi >= m.functions.len() {
        true
    } else if !validate_function_v2(m, &m.functions[fi]) {
        false
    } else {
        validate_functions_at(m, fi + 1)
    }
}

/// Validate static typing, closed-scope SSA unique-definition, CFG targets, and call signatures.
pub fn validate_v2_module(m: &ModuleV2) -> bool {
    if m.version != MINI_IR_V2_VERSION
        || (m.feature_flags & !MINI_IR_V2_KNOWN_FEATURE_FLAGS) != 0
        || m.functions.is_empty()
    {
        return false;
    }
    if (m.entry_func as usize) >= m.functions.len() {
        return false;
    }
    validate_functions_at(m, 0)
}

fn mem_load_le(mem: &[u8], addr: u32, width: MemWidth) -> Result<u64, EvalErrorV2> {
    let n = width.bytes();
    if (addr % n) != 0 {
        return Err(EvalErrorV2::MemoryMisaligned);
    }
    let n_usize = n as usize;
    let a = addr as usize;
    if n_usize > mem.len() || a > mem.len() - n_usize {
        return Err(EvalErrorV2::MemoryOutOfBounds);
    }
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    while i < n_usize {
        let byte = mem[a + i] as u64;
        let shift = (i as u32) * 8;
        acc |= byte << shift;
        i += 1;
    }
    Ok(acc)
}

fn mem_store_le(mem: &mut [u8], addr: u32, width: MemWidth, val: u64) -> Result<(), EvalErrorV2> {
    let n = width.bytes();
    if (addr % n) != 0 {
        return Err(EvalErrorV2::MemoryMisaligned);
    }
    let n_usize = n as usize;
    let a = addr as usize;
    if n_usize > mem.len() || a > mem.len() - n_usize {
        return Err(EvalErrorV2::MemoryOutOfBounds);
    }
    let mut i: usize = 0;
    while i < n_usize {
        let shift = (i as u32) * 8;
        mem[a + i] = ((val >> shift) & 0xFF) as u8;
        i += 1;
    }
    Ok(())
}

fn bind_params_at(
    value_types: &[IntTy],
    params: &[u32],
    vals: &[u64],
    i: usize,
    mut env: Vec<u64>,
) -> Result<Vec<u64>, EvalErrorV2> {
    if i >= params.len() {
        Ok(env)
    } else if i >= vals.len() {
        Err(EvalErrorV2::InternalInvariant)
    } else {
        let p = params[i] as usize;
        if p >= env.len() || p >= value_types.len() {
            Err(EvalErrorV2::InternalInvariant)
        } else {
            env[p] = mask_val(value_types[p], vals[i]);
            bind_params_at(value_types, params, vals, i + 1, env)
        }
    }
}

fn bind_params(
    num_vals: usize,
    value_types: &[IntTy],
    params: &[u32],
    vals: &[u64],
) -> Result<Vec<u64>, EvalErrorV2> {
    if params.len() != vals.len() {
        return Err(EvalErrorV2::InternalInvariant);
    }
    let env = vec![0u64; num_vals];
    bind_params_at(value_types, params, vals, 0, env)
}

fn gather_args_at(
    env: &[u64],
    arg_ids: &[u32],
    i: usize,
    mut out: Vec<u64>,
) -> Result<Vec<u64>, EvalErrorV2> {
    if i >= arg_ids.len() {
        Ok(out)
    } else {
        let id = arg_ids[i] as usize;
        if id >= env.len() {
            Err(EvalErrorV2::InternalInvariant)
        } else {
            out.push(env[id]);
            gather_args_at(env, arg_ids, i + 1, out)
        }
    }
}

fn gather_args(env: &[u64], arg_ids: &[u32]) -> Result<Vec<u64>, EvalErrorV2> {
    gather_args_at(env, arg_ids, 0, Vec::new())
}

fn eval_instrs_v2(
    m: &ModuleV2,
    f: &FunctionV2,
    instrs: &[InstrV2],
    idx: usize,
    mut env: Vec<u64>,
    mut mem: Vec<u8>,
    fuel: u32,
) -> Result<(Vec<u64>, Vec<u8>, u32), EvalErrorV2> {
    if idx >= instrs.len() {
        return Ok((env, mem, fuel));
    }
    match &instrs[idx] {
        InstrV2::Const { dst, ty, val } => {
            let d = *dst as usize;
            if d >= env.len() {
                return Err(EvalErrorV2::InternalInvariant);
            }
            env[d] = mask_val(*ty, *val);
            eval_instrs_v2(m, f, instrs, idx + 1, env, mem, fuel)
        }
        InstrV2::Copy { dst, src } => {
            let d = *dst as usize;
            let s = *src as usize;
            if d >= env.len() || s >= env.len() {
                return Err(EvalErrorV2::InternalInvariant);
            }
            env[d] = env[s];
            eval_instrs_v2(m, f, instrs, idx + 1, env, mem, fuel)
        }
        InstrV2::Binary {
            dst,
            op,
            op_ty,
            lhs,
            rhs,
        } => {
            let d = *dst as usize;
            let l = *lhs as usize;
            let r = *rhs as usize;
            if d >= env.len() || l >= env.len() || r >= env.len() {
                return Err(EvalErrorV2::InternalInvariant);
            }
            env[d] = eval_binop_v2(*op, *op_ty, env[l], env[r]);
            eval_instrs_v2(m, f, instrs, idx + 1, env, mem, fuel)
        }
        InstrV2::Cast {
            dst,
            op,
            src_ty,
            dst_ty,
            src,
        } => {
            let d = *dst as usize;
            let s = *src as usize;
            if d >= env.len() || s >= env.len() {
                return Err(EvalErrorV2::InternalInvariant);
            }
            env[d] = eval_cast_v2(*op, *src_ty, *dst_ty, env[s]);
            eval_instrs_v2(m, f, instrs, idx + 1, env, mem, fuel)
        }
        InstrV2::Load {
            dst,
            width,
            signed,
            dst_ty,
            addr,
        } => {
            let d = *dst as usize;
            let a = *addr as usize;
            if d >= env.len() || a >= env.len() {
                return Err(EvalErrorV2::InternalInvariant);
            }
            let raw = mem_load_le(&mem, env[a] as u32, *width)?;
            let loaded = if *signed {
                mask_val(*dst_ty, sext_to_u64(width.as_int_ty(), raw))
            } else {
                mask_val(*dst_ty, raw)
            };
            env[d] = loaded;
            eval_instrs_v2(m, f, instrs, idx + 1, env, mem, fuel)
        }
        InstrV2::Store { width, addr, val } => {
            let a = *addr as usize;
            let v = *val as usize;
            if a >= env.len() || v >= env.len() {
                return Err(EvalErrorV2::InternalInvariant);
            }
            mem_store_le(&mut mem, env[a] as u32, *width, env[v])?;
            eval_instrs_v2(m, f, instrs, idx + 1, env, mem, fuel)
        }
        InstrV2::Call { dst, callee, args } => {
            let d = *dst as usize;
            if d >= env.len() {
                return Err(EvalErrorV2::InternalInvariant);
            }
            let call_args = gather_args(&env, args)?;
            let (ret_val, mem2, rem_fuel) = eval_func_v2(m, *callee, &call_args, mem, fuel)?;
            env[d] = ret_val;
            eval_instrs_v2(m, f, instrs, idx + 1, env, mem2, rem_fuel)
        }
    }
}

fn eval_jump_v2(
    m: &ModuleV2,
    f: &FunctionV2,
    target: u32,
    args: &[u32],
    env2: &[u64],
    mem2: Vec<u8>,
    rem_fuel: u32,
) -> Result<(u64, Vec<u8>, u32), EvalErrorV2> {
    if rem_fuel == 0 {
        return Err(EvalErrorV2::OutOfFuel);
    }
    let ti = target as usize;
    if ti >= f.blocks.len() {
        return Err(EvalErrorV2::InternalInvariant);
    }
    let next_args = gather_args(env2, args)?;
    let next_env = bind_params(
        f.value_types.len(),
        &f.value_types,
        &f.blocks[ti].params,
        &next_args,
    )?;
    eval_block_v2(m, f, target, next_env, mem2, rem_fuel - 1)
}

fn eval_block_v2(
    m: &ModuleV2,
    f: &FunctionV2,
    block_idx: u32,
    env: Vec<u64>,
    mem: Vec<u8>,
    fuel: u32,
) -> Result<(u64, Vec<u8>, u32), EvalErrorV2> {
    let bi = block_idx as usize;
    if bi >= f.blocks.len() {
        return Err(EvalErrorV2::InternalInvariant);
    }
    let block = &f.blocks[bi];
    let (env2, mem2, rem_fuel) = eval_instrs_v2(m, f, &block.instrs, 0, env, mem, fuel)?;
    match &block.term {
        TermV2::Return { val } => {
            let v = *val as usize;
            if v >= env2.len() {
                return Err(EvalErrorV2::InternalInvariant);
            }
            Ok((mask_val(f.ret_ty, env2[v]), mem2, rem_fuel))
        }
        TermV2::Jump { target, args } => {
            eval_jump_v2(m, f, *target, args, &env2, mem2, rem_fuel)
        }
        TermV2::BrIf {
            cond,
            then_target,
            then_args,
            else_target,
            else_args,
        } => {
            let c = *cond as usize;
            if c >= env2.len() {
                return Err(EvalErrorV2::InternalInvariant);
            }
            if env2[c] != 0 {
                eval_jump_v2(m, f, *then_target, then_args, &env2, mem2, rem_fuel)
            } else {
                eval_jump_v2(m, f, *else_target, else_args, &env2, mem2, rem_fuel)
            }
        }
        // The abort is observable and immediate: no value, no memory write, no successor.
        TermV2::Trap => Err(EvalErrorV2::Trapped),
    }
}

fn eval_func_v2(
    m: &ModuleV2,
    func_idx: u32,
    args: &[u64],
    mem: Vec<u8>,
    fuel: u32,
) -> Result<(u64, Vec<u8>, u32), EvalErrorV2> {
    if fuel == 0 {
        return Err(EvalErrorV2::OutOfFuel);
    }
    let fi = func_idx as usize;
    if fi >= m.functions.len() {
        return Err(EvalErrorV2::InvalidFuncIndex);
    }
    let f = &m.functions[fi];
    if f.blocks.is_empty() {
        return Err(EvalErrorV2::InvalidModule);
    }
    let env = bind_params(f.value_types.len(), &f.value_types, &f.blocks[0].params, args)?;
    eval_block_v2(m, f, 0, env, mem, fuel - 1)
}

/// Evaluate a MiniIR v2 module by invoking `functions[func_idx]` with `args`,
/// initial linear memory `init_mem`, and explicit execution `fuel`.
pub fn eval_v2_module(
    m: &ModuleV2,
    func_idx: u32,
    args: &[u64],
    init_mem: &[u8],
    fuel: u32,
) -> Result<EvalOutcomeV2, EvalErrorV2> {
    if !validate_v2_module(m) {
        return Err(EvalErrorV2::InvalidModule);
    }
    let fi = func_idx as usize;
    if fi >= m.functions.len() {
        return Err(EvalErrorV2::InvalidFuncIndex);
    }
    let f = &m.functions[fi];
    if args.len() != f.param_count as usize {
        return Err(EvalErrorV2::ArityMismatch);
    }
    if init_mem.len() != m.mem_size as usize {
        return Err(EvalErrorV2::MemorySizeMismatch);
    }
    let mut mem = Vec::new();
    let mut i: usize = 0;
    while i < init_mem.len() {
        mem.push(init_mem[i]);
        i += 1;
    }
    let (value, final_mem, _) = eval_func_v2(m, func_idx, args, mem, fuel)?;
    Ok(EvalOutcomeV2 {
        value,
        mem: final_mem,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn eval_loop_gcd_and_calls() {
        // fn gcd(a: u32, b: u32) -> u32 {
        //   loop(a, b): if b == 0 { return a } else if a > b { loop(a - b, b) } else { loop(a, b - a) }
        // }
        let gcd = FunctionV2 {
            name: b"gcd".to_vec(),
            value_types: vec![
                IntTy::U32, // 0: entry a
                IntTy::U32, // 1: entry b
                IntTy::U32, // 2: loop a
                IntTy::U32, // 3: loop b
                IntTy::U32, // 4: zero
                IntTy::U32, // 5: b == 0
                IntTy::U32, // 6: step a
                IntTy::U32, // 7: step b
                IntTy::U32, // 8: a > b
                IntTy::U32, // 9: then a
                IntTy::U32, // 10: then b
                IntTy::U32, // 11: a - b
                IntTy::U32, // 12: else a
                IntTy::U32, // 13: else b
                IntTy::U32, // 14: b - a
                IntTy::U32, // 15: done a
            ],
            param_count: 2,
            ret_ty: IntTy::U32,
            blocks: vec![
                BlockV2 {
                    params: vec![0, 1],
                    instrs: vec![],
                    term: TermV2::Jump {
                        target: 1,
                        args: vec![0, 1],
                    },
                },
                BlockV2 {
                    params: vec![2, 3],
                    instrs: vec![
                        InstrV2::Const {
                            dst: 4,
                            ty: IntTy::U32,
                            val: 0,
                        },
                        InstrV2::Binary {
                            dst: 5,
                            op: BinOpV2::Eq,
                            op_ty: IntTy::U32,
                            lhs: 3,
                            rhs: 4,
                        },
                    ],
                    term: TermV2::BrIf {
                        cond: 5,
                        then_target: 5,
                        then_args: vec![2],
                        else_target: 2,
                        else_args: vec![2, 3],
                    },
                },
                BlockV2 {
                    params: vec![6, 7],
                    instrs: vec![InstrV2::Binary {
                        dst: 8,
                        op: BinOpV2::GtU,
                        op_ty: IntTy::U32,
                        lhs: 6,
                        rhs: 7,
                    }],
                    term: TermV2::BrIf {
                        cond: 8,
                        then_target: 3,
                        then_args: vec![6, 7],
                        else_target: 4,
                        else_args: vec![6, 7],
                    },
                },
                BlockV2 {
                    params: vec![9, 10],
                    instrs: vec![InstrV2::Binary {
                        dst: 11,
                        op: BinOpV2::Sub,
                        op_ty: IntTy::U32,
                        lhs: 9,
                        rhs: 10,
                    }],
                    term: TermV2::Jump {
                        target: 1,
                        args: vec![11, 10],
                    },
                },
                BlockV2 {
                    params: vec![12, 13],
                    instrs: vec![InstrV2::Binary {
                        dst: 14,
                        op: BinOpV2::Sub,
                        op_ty: IntTy::U32,
                        lhs: 13,
                        rhs: 12,
                    }],
                    term: TermV2::Jump {
                        target: 1,
                        args: vec![12, 14],
                    },
                },
                BlockV2 {
                    params: vec![15],
                    instrs: vec![],
                    term: TermV2::Return { val: 15 },
                },
            ],
        };
        // fn caller(a: u32, b: u32) -> u32 { gcd(a, b) + 1 }
        let caller = FunctionV2 {
            name: b"caller".to_vec(),
            value_types: vec![IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32],
            param_count: 2,
            ret_ty: IntTy::U32,
            blocks: vec![BlockV2 {
                params: vec![0, 1],
                instrs: vec![
                    InstrV2::Call {
                        dst: 2,
                        callee: 0,
                        args: vec![0, 1],
                    },
                    InstrV2::Const {
                        dst: 3,
                        ty: IntTy::U32,
                        val: 1,
                    },
                    InstrV2::Binary {
                        dst: 4,
                        op: BinOpV2::Add,
                        op_ty: IntTy::U32,
                        lhs: 2,
                        rhs: 3,
                    },
                ],
                term: TermV2::Return { val: 4 },
            }],
        };
        let module = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 0,
            entry_func: 1,
            functions: vec![gcd, caller],
        };
        assert!(validate_v2_module(&module));
        let out = eval_v2_module(&module, 1, &[1071, 462], &[], 200).unwrap();
        assert_eq!(out.value, 22); // gcd(1071, 462) = 21; +1 = 22
    }

    #[test]
    fn eval_linear_memory_and_all_int_widths() {
        // Reads an i8 at addr 0 (sign-extended to i64), adds u64 at addr 8, stores i16 at addr 2.
        let func = FunctionV2 {
            name: b"mem_widths".to_vec(),
            value_types: vec![
                IntTy::U32, // 0: addr0 = 0
                IntTy::I64, // 1: load i8 sext -> i64
                IntTy::U32, // 2: addr8 = 8
                IntTy::I64, // 3: load i64
                IntTy::I64, // 4: sum i64
                IntTy::U32, // 5: addr2 = 2
                IntTy::I16, // 6: trunc i16
            ],
            param_count: 0,
            ret_ty: IntTy::I64,
            blocks: vec![BlockV2 {
                params: vec![],
                instrs: vec![
                    InstrV2::Const {
                        dst: 0,
                        ty: IntTy::U32,
                        val: 0,
                    },
                    InstrV2::Load {
                        dst: 1,
                        width: MemWidth::Byte,
                        signed: true,
                        dst_ty: IntTy::I64,
                        addr: 0,
                    },
                    InstrV2::Const {
                        dst: 2,
                        ty: IntTy::U32,
                        val: 8,
                    },
                    InstrV2::Load {
                        dst: 3,
                        width: MemWidth::DWord,
                        signed: false,
                        dst_ty: IntTy::I64,
                        addr: 2,
                    },
                    InstrV2::Binary {
                        dst: 4,
                        op: BinOpV2::Add,
                        op_ty: IntTy::I64,
                        lhs: 1,
                        rhs: 3,
                    },
                    InstrV2::Const {
                        dst: 5,
                        ty: IntTy::U32,
                        val: 2,
                    },
                    InstrV2::Cast {
                        dst: 6,
                        op: CastOp::Trunc,
                        src_ty: IntTy::I64,
                        dst_ty: IntTy::I16,
                        src: 4,
                    },
                    InstrV2::Store {
                        width: MemWidth::Half,
                        addr: 5,
                        val: 6,
                    },
                ],
                term: TermV2::Return { val: 4 },
            }],
        };
        let module = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 16,
            entry_func: 0,
            functions: vec![func],
        };
        let mut init_mem = vec![0u8; 16];
        init_mem[0] = 0xFE; // -2 as i8
        let val64: u64 = 0x0000_0001_0000_0005;
        init_mem[8..16].copy_from_slice(&val64.to_le_bytes());

        let out = eval_v2_module(&module, 0, &[], &init_mem, 20).unwrap();
        assert_eq!(out.value, 0x0000_0001_0000_0003);
        assert_eq!(&out.mem[2..4], &[0x03, 0x00]);

        // Signed shift & comparisons across widths
        assert_eq!(eval_binop_v2(BinOpV2::ShrS, IntTy::I8, 0x80, 1), 0xC0);
        assert_eq!(eval_binop_v2(BinOpV2::ShrS, IntTy::I16, 0x8000, 15), 0xFFFF);
        assert_eq!(eval_binop_v2(BinOpV2::LtS, IntTy::I8, 0xFF, 0x01), 1);
        assert_eq!(eval_binop_v2(BinOpV2::LtU, IntTy::U8, 0xFF, 0x01), 0);
        assert_eq!(eval_cast_v2(CastOp::SExt, IntTy::I8, IntTy::I32, 0x80), 0xFFFF_FF80);
    }

    /// Two-entry-block module whose first block traps when the argument is nonzero.
    fn trap_module(feature_flags: u32) -> ModuleV2 {
        let f = FunctionV2 {
            name: b"trap_probe".to_vec(),
            value_types: vec![IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32],
            param_count: 1,
            ret_ty: IntTy::U32,
            blocks: vec![
                BlockV2 {
                    params: vec![0],
                    instrs: vec![InstrV2::Const {
                        dst: 1,
                        ty: IntTy::U32,
                        val: 0,
                    }],
                    term: TermV2::BrIf {
                        cond: 0,
                        then_target: 1,
                        then_args: vec![1],
                        else_target: 2,
                        else_args: vec![1],
                    },
                },
                BlockV2 {
                    params: vec![2],
                    instrs: Vec::new(),
                    term: TermV2::Trap,
                },
                BlockV2 {
                    params: vec![3],
                    instrs: Vec::new(),
                    term: TermV2::Return { val: 3 },
                },
            ],
        };
        ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags,
            mem_size: 0,
            entry_func: 0,
            functions: vec![f],
        }
    }

    #[test]
    fn trap_terminator_requires_its_feature_flag_and_aborts_evaluation() {
        // A trap in a module that does not declare trap support is invalid, so a backend
        // that never opted in can never be handed an unmodelled abort.
        assert!(!validate_v2_module(&trap_module(0)));

        let m = trap_module(MINI_IR_V2_FEATURE_TRAP);
        assert!(validate_v2_module(&m));

        // Nonzero argument takes the trapping edge: the abort is observable and immediate.
        assert_eq!(
            eval_v2_module(&m, 0, &[1], &[], 64),
            Err(EvalErrorV2::Trapped)
        );
        // Zero argument takes the returning edge, so traps are not unconditional.
        assert_eq!(
            eval_v2_module(&m, 0, &[0], &[], 64).map(|o| o.value),
            Ok(0)
        );

        // Unknown feature-flag bits stay fail-closed.
        assert!(!validate_v2_module(&trap_module(
            MINI_IR_V2_FEATURE_TRAP | (1 << 31)
        )));

        // Wire round-trip preserves the trap terminator exactly when the flag is declared.
        let encoded = encode_module_v2(&m);
        assert_eq!(decode_module_v2(&encoded), Some(m));

        // Decoding is structural; the trap flag gate is a validation rule that every entry
        // point (`eval_v2_module`, the verified pipeline, both gates) runs before use.
        let unflagged = trap_module(0);
        assert_eq!(
            decode_module_v2(&encode_module_v2(&unflagged)),
            Some(unflagged.clone())
        );
        assert!(!validate_v2_module(&unflagged));
        assert_eq!(
            decode_module_v2(&encode_module_v2(&trap_module(
                MINI_IR_V2_FEATURE_TRAP | (1 << 7)
            ))),
            None,
            "an unknown feature flag bit must not decode even alongside the trap bit"
        );
    }

    #[test]
    fn codec_round_trip_and_fail_closed_rejections() {
        let f0 = FunctionV2 {
            name: b"all_forms".to_vec(),
            value_types: vec![
                IntTy::U8,
                IntTy::I8,
                IntTy::U16,
                IntTy::I16,
                IntTy::U32,
                IntTy::I32,
                IntTy::U64,
                IntTy::I64,
            ],
            param_count: 2,
            ret_ty: IntTy::U64,
            blocks: vec![
                BlockV2 {
                    params: vec![4, 5],
                    instrs: vec![
                        InstrV2::Const { dst: 0, ty: IntTy::U8, val: 0xAB },
                        InstrV2::Copy { dst: 1, src: 0 },
                        InstrV2::Binary { dst: 2, op: BinOpV2::Xor, op_ty: IntTy::U16, lhs: 0, rhs: 1 },
                        InstrV2::Cast { dst: 3, op: CastOp::SExt, src_ty: IntTy::I8, dst_ty: IntTy::I16, src: 1 },
                        InstrV2::Load { dst: 6, width: MemWidth::DWord, signed: true, dst_ty: IntTy::U64, addr: 4 },
                        InstrV2::Store { width: MemWidth::Word, addr: 4, val: 5 },
                        InstrV2::Call { dst: 7, callee: 0, args: vec![4, 5] },
                    ],
                    term: TermV2::BrIf {
                        cond: 4,
                        then_target: 1,
                        then_args: vec![6],
                        else_target: 2,
                        else_args: vec![7],
                    },
                },
                BlockV2 {
                    params: vec![6],
                    instrs: vec![],
                    term: TermV2::Jump { target: 2, args: vec![6] },
                },
                BlockV2 {
                    params: vec![7],
                    instrs: vec![],
                    term: TermV2::Return { val: 7 },
                },
            ],
        };
        let m = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 32,
            entry_func: 0,
            functions: vec![f0],
        };
        let encoded = encode_module_v2(&m);
        assert_eq!(decode_module_v2(&encoded), Some(m.clone()));

        // Bad magic
        let mut bad_magic = encoded.clone();
        bad_magic[0] ^= 1;
        assert_eq!(decode_module_v2(&bad_magic), None);

        // Wrong version
        let mut bad_ver = encoded.clone();
        bad_ver[MINI_IR_V2_MAGIC_LEN] = 99;
        assert_eq!(decode_module_v2(&bad_ver), None);

        // Unknown feature_flags bit must fail closed (bit 0 is the allocated trap flag).
        let mut bad_flags = encoded.clone();
        bad_flags[MINI_IR_V2_MAGIC_LEN + 4] = 0x80;
        assert_eq!(decode_module_v2(&bad_flags), None);
        let mut m_flag = m.clone();
        m_flag.feature_flags = 1 << 7;
        assert_eq!(decode_module_v2(&encode_module_v2(&m_flag)), None);

        // Trailing garbage byte
        let mut trailing = encoded.clone();
        trailing.push(0x00);
        assert_eq!(decode_module_v2(&trailing), None);

        // Truncated at every prefix
        for cut in 0..encoded.len() {
            assert_eq!(decode_module_v2(&encoded[..cut]), None);
        }

        // Invalid instruction tag
        let mut bad_tag = encoded.clone();
        if let Some(pos) = bad_tag.windows(2).position(|w| w == [0x12, 0x07]) {
            bad_tag[pos] = 0x99;
            assert_eq!(decode_module_v2(&bad_tag), None);
        }
    }

    #[test]
    fn codec_handles_large_module_and_large_truncated_counts_in_constant_stack() {
        // 20,000 instructions + 16,384-byte name + 4,096 jump args would overflow a debug
        // host stack under per-element recursion; iterative loops handle it in O(1) stack.
        let n_instrs: u32 = 20_000;
        let mut value_types = Vec::with_capacity((n_instrs + 2) as usize);
        value_types.push(IntTy::U32);
        value_types.push(IntTy::U32);
        let mut instrs = Vec::with_capacity(n_instrs as usize);
        for i in 0..n_instrs {
            let dst = i + 2;
            value_types.push(IntTy::U32);
            let op = if i % 2 == 0 {
                BinOpV2::Xor
            } else {
                BinOpV2::Add
            };
            instrs.push(InstrV2::Binary {
                dst,
                op,
                op_ty: IntTy::U32,
                lhs: dst - 1,
                rhs: i % 2,
            });
        }
        let f0 = FunctionV2 {
            name: vec![b'f'; 16_384],
            value_types,
            param_count: 2,
            ret_ty: IntTy::U32,
            blocks: vec![
                BlockV2 {
                    params: vec![0, 1],
                    instrs,
                    term: TermV2::Jump {
                        target: 1,
                        args: vec![n_instrs + 1; 4_096],
                    },
                },
                BlockV2 {
                    params: vec![0],
                    instrs: vec![],
                    term: TermV2::Return { val: 0 },
                },
            ],
        };
        let large = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 0,
            entry_func: 0,
            functions: vec![f0],
        };

        let encoded = encode_module_v2(&large);
        assert!(encoded.len() > 250_000);
        let decoded = decode_module_v2(&encoded).expect("large module must decode cleanly");
        assert_eq!(decoded, large);

        // Truncated wire input claiming huge counts must fail closed in O(1) stack.
        let mut bogus = Vec::new();
        bogus.extend_from_slice(b"MAGNETITE-MINIIR-V2");
        bogus.extend_from_slice(&MINI_IR_V2_VERSION.to_le_bytes());
        bogus.extend_from_slice(&0u32.to_le_bytes()); // feature_flags
        bogus.extend_from_slice(&0u32.to_le_bytes()); // mem_size
        bogus.extend_from_slice(&0u32.to_le_bytes()); // entry_func
        bogus.extend_from_slice(&1u32.to_le_bytes()); // fn_count = 1
        bogus.extend_from_slice(&100_000u32.to_le_bytes()); // name_len = 100_000 (truncated)
        bogus.extend_from_slice(&[b'x'; 64]);
        assert_eq!(decode_module_v2(&bogus), None);
    }
}
