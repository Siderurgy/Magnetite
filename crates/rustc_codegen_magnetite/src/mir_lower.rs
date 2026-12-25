//! Lower a `#![no_std]` pure Rust `rustc_middle::mir` subset to backend-independent `MiniIR v2`
//! (`ModuleV2`) in closed-scope block-parameter SSA form.
//!
//! Supported Rust subset:
//! - Primitive integer types: `u8`, `i8`, `u16`, `i16`, `u32`, `i32`, `u64`, `i64`, `usize`, `isize`, `bool`.
//! - Raw pointers `*const T` / `*mut T` (for scalar `T`) lowered to `IntTy::U32` byte offsets
//!   in `MiniIR v2` linear memory, with dereference loads/stores (`*ptr`, `*ptr = v`, `ptr::read`,
//!   `ptr::write`, `ptr.wrapping_add`/`offset`).
//! - Wrapping & standard integer ops: `+`, `-`, `&`, `|`, `^`, `<<`, `>>`, `!`, unary `-`,
//!   comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`), and `as` casts between integers/bool/pointers.
//! - Multiplication (`wrapping_mul`, `unchecked_mul`, `*`) and division/remainder (`/`, `%`)
//!   are lowered to generated `MiniIR v2` helper functions (`arith_helpers`), so they stay inside
//!   both verified gates.
//! - Checked arithmetic (`AddWithOverflow`, `SubWithOverflow`, `MulWithOverflow`) and MIR
//!   `TerminatorKind::Assert` checks (overflow, divide-by-zero, signed `INT_MIN / -1`,
//!   shift-count bounds) lower to `TermV2::BrIf` branching to a per-function `TermV2::Trap`
//!   block, setting `MINI_IR_V2_FEATURE_TRAP` in `ModuleV2::feature_flags` when emitted.
//!   Modules without any `Assert` keep `feature_flags = 0`.
//! - Control flow: `if`/`else`, `while`, `loop`, `match` (`SwitchInt`), `break`, `continue`, `return`.
//! - Intra-crate function calls and recursion (up to RV32I register-argument capacity).
//! - Any unsupported construct (floats, heap allocation, unwinding, FFI calls, aggregates, etc.)
//!   fails compilation cleanly with a descriptive diagnostic rather than silently miscompiling.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use crate::arith_helpers::{unsigned_for, ArithHelpers, ArithKind};
use magnetite_ir_v2::{
    validate_v2_module, BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy, MemWidth, ModuleV2,
    TermV2, MINI_IR_V2_FEATURE_TRAP, MINI_IR_V2_VERSION,
};
use rustc_abi::Endian;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::mir::{
    self, BasicBlock, BinOp, Body, CastKind, Local, Operand, Place, ProjectionElem, Rvalue,
    StatementKind, TerminatorKind, UnOp, RETURN_PLACE, START_BLOCK,
};
use rustc_middle::ty::{self, IntTy as RustIntTy, Ty, TyCtxt, TyKind, UintTy as RustUintTy};
use rustc_target::spec::Arch;

/// Default linear memory size (bytes) when a crate uses pointer loads/stores and
/// `MAGNETITE_MEM_SIZE` is not explicitly overridden.
const DEFAULT_LINEAR_MEM_SIZE: u32 = 4096;

#[derive(Clone, Debug)]
pub struct LoweredCrate {
    pub module: ModuleV2,
    pub func_names: Vec<String>,
    pub func_param_types: Vec<Vec<IntTy>>,
    pub func_ret_types: Vec<IntTy>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ScalarInfo {
    ir_ty: IntTy,
    is_bool: bool,
    ptr_elem: Option<PtrElemInfo>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PtrElemInfo {
    width: MemWidth,
    signed: bool,
    ir_ty: IntTy,
    is_bool: bool,
}

fn is_zst_unit<'tcx>(ty: Ty<'tcx>) -> bool {
    matches!(ty.kind(), TyKind::Tuple(fields) if fields.is_empty())
}

fn lower_scalar_ty<'tcx>(ty: Ty<'tcx>) -> Result<ScalarInfo, String> {
    match ty.kind() {
        TyKind::Bool => Ok(ScalarInfo {
            ir_ty: IntTy::U32,
            is_bool: true,
            ptr_elem: None,
        }),
        TyKind::Uint(u) => {
            let ir_ty = match u {
                RustUintTy::U8 => IntTy::U8,
                RustUintTy::U16 => IntTy::U16,
                RustUintTy::U32 | RustUintTy::Usize => IntTy::U32,
                RustUintTy::U64 => IntTy::U64,
                RustUintTy::U128 => return Err("u128 is not supported in MiniIR v2".into()),
            };
            Ok(ScalarInfo {
                ir_ty,
                is_bool: false,
                ptr_elem: None,
            })
        }
        TyKind::Int(i) => {
            let ir_ty = match i {
                RustIntTy::I8 => IntTy::I8,
                RustIntTy::I16 => IntTy::I16,
                RustIntTy::I32 | RustIntTy::Isize => IntTy::I32,
                RustIntTy::I64 => IntTy::I64,
                RustIntTy::I128 => return Err("i128 is not supported in MiniIR v2".into()),
            };
            Ok(ScalarInfo {
                ir_ty,
                is_bool: false,
                ptr_elem: None,
            })
        }
        TyKind::RawPtr(elem_ty, _) => {
            let elem = lower_ptr_elem_ty(*elem_ty)?;
            Ok(ScalarInfo {
                ir_ty: IntTy::U32,
                is_bool: false,
                ptr_elem: Some(elem),
            })
        }
        other => Err(format!("unsupported MIR type for MiniIR v2: {other:?}")),
    }
}

fn lower_ptr_elem_ty<'tcx>(ty: Ty<'tcx>) -> Result<PtrElemInfo, String> {
    match ty.kind() {
        TyKind::Bool => Ok(PtrElemInfo {
            width: MemWidth::Byte,
            signed: false,
            ir_ty: IntTy::U32,
            is_bool: true,
        }),
        TyKind::Uint(RustUintTy::U8) => Ok(PtrElemInfo {
            width: MemWidth::Byte,
            signed: false,
            ir_ty: IntTy::U8,
            is_bool: false,
        }),
        TyKind::Int(RustIntTy::I8) => Ok(PtrElemInfo {
            width: MemWidth::Byte,
            signed: true,
            ir_ty: IntTy::I8,
            is_bool: false,
        }),
        TyKind::Uint(RustUintTy::U16) => Ok(PtrElemInfo {
            width: MemWidth::Half,
            signed: false,
            ir_ty: IntTy::U16,
            is_bool: false,
        }),
        TyKind::Int(RustIntTy::I16) => Ok(PtrElemInfo {
            width: MemWidth::Half,
            signed: true,
            ir_ty: IntTy::I16,
            is_bool: false,
        }),
        TyKind::Uint(RustUintTy::U32 | RustUintTy::Usize) => Ok(PtrElemInfo {
            width: MemWidth::Word,
            signed: false,
            ir_ty: IntTy::U32,
            is_bool: false,
        }),
        TyKind::Int(RustIntTy::I32 | RustIntTy::Isize) => Ok(PtrElemInfo {
            width: MemWidth::Word,
            signed: true,
            ir_ty: IntTy::I32,
            is_bool: false,
        }),
        TyKind::Uint(RustUintTy::U64) => Ok(PtrElemInfo {
            width: MemWidth::DWord,
            signed: false,
            ir_ty: IntTy::U64,
            is_bool: false,
        }),
        TyKind::Int(RustIntTy::I64) => Ok(PtrElemInfo {
            width: MemWidth::DWord,
            signed: true,
            ir_ty: IntTy::I64,
            is_bool: false,
        }),
        other => Err(format!(
            "unsupported raw pointer element type for linear memory: {other:?}"
        )),
    }
}

fn lower_checked_tuple_ty<'tcx>(ty: Ty<'tcx>) -> Option<ScalarInfo> {
    let TyKind::Tuple(fields) = ty.kind() else {
        return None;
    };
    if fields.len() != 2 || !matches!(fields[1].kind(), TyKind::Bool) {
        return None;
    }
    let elem = lower_scalar_ty(fields[0]).ok()?;
    if elem.is_bool || elem.ptr_elem.is_some() {
        return None;
    }
    Some(elem)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum LocalSlot {
    Scalar(Local),
    /// Field 0 (wrapping result) of a `(T, bool)` checked-arithmetic tuple.
    TupleVal(Local),
    /// Field 1 (overflow flag `bool`) of a `(T, bool)` checked-arithmetic tuple.
    TupleFlag(Local),
}

fn bool_scalar_info() -> ScalarInfo {
    ScalarInfo {
        ir_ty: IntTy::U32,
        is_bool: true,
        ptr_elem: None,
    }
}

fn place_read_slot<'tcx>(
    place: &Place<'tcx>,
    scalar_locals: &HashMap<Local, ScalarInfo>,
    checked_locals: &HashMap<Local, ScalarInfo>,
) -> Option<LocalSlot> {
    if place.projection.is_empty() {
        return scalar_locals
            .contains_key(&place.local)
            .then_some(LocalSlot::Scalar(place.local));
    }
    if place.projection.len() == 1 {
        if let ProjectionElem::Field(field_idx, _) = place.projection[0] {
            if checked_locals.contains_key(&place.local) {
                return match field_idx.as_u32() {
                    0 => Some(LocalSlot::TupleVal(place.local)),
                    1 => Some(LocalSlot::TupleFlag(place.local)),
                    _ => None,
                };
            }
        }
    }
    None
}

fn is_overflow_binop(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow
    )
}

struct LoweredFn {
    func: FunctionV2,
    param_tys: Vec<IntTy>,
    ret_ty: IntTy,
    uses_linear_mem: bool,
    uses_trap: bool,
}
fn is_compilable_fn<'tcx>(tcx: TyCtxt<'tcx>, local_def_id: LocalDefId) -> bool {
    let def_id = local_def_id.to_def_id();
    if tcx.def_kind(def_id) != DefKind::Fn {
        return false;
    }
    if tcx.generics_of(def_id).count() > 0 {
        return false;
    }
    // Skip `#[panic_handler]` or diverging functions (`-> !`)
    let sig = tcx.fn_sig(def_id).instantiate_identity().skip_binder();
    if matches!(sig.output().kind(), TyKind::Never) {
        return false;
    }
    true
}

/// Lower every non-generic, non-diverging `fn` in the current crate to a single `ModuleV2`.
pub fn lower_crate_to_miniir_v2<'tcx>(tcx: TyCtxt<'tcx>) -> Result<LoweredCrate, String> {
    let target = &tcx.sess.target;
    let ptr_bits = tcx.data_layout.pointer_size().bits();
    let endian = tcx.data_layout.endian;
    if target.arch != Arch::RiscV32 || ptr_bits != 32 || endian != Endian::Little {
        return Err(format!(
            "unsupported target `{}` (arch={:?}, pointer_width={}, endian={:?}); \
             rustc_codegen_magnetite requires a 32-bit little-endian RV32I target \
             (pass `--target riscv32i-unknown-none-elf`)",
            target.llvm_target, target.arch, ptr_bits, endian
        ));
    }

    let mut fn_defs: Vec<(LocalDefId, String)> = Vec::new();
    for &local_def_id in tcx.mir_keys(()) {
        if is_compilable_fn(tcx, local_def_id) {
            let name = tcx.item_name(local_def_id.to_def_id()).as_str().to_string();
            fn_defs.push((local_def_id, name));
        }
    }
    if fn_defs.is_empty() {
        return Err("crate contains no compilable non-generic functions for MiniIR v2".into());
    }
    // Deterministic ordering by function name so generated modules and manifests are reproducible.
    fn_defs.sort_by(|a, b| a.1.cmp(&b.1));

    let mut def_to_idx: HashMap<DefId, u32> = HashMap::new();
    for (idx, (local_def_id, _)) in fn_defs.iter().enumerate() {
        def_to_idx.insert(local_def_id.to_def_id(), idx as u32);
    }

    let mut functions = Vec::with_capacity(fn_defs.len());
    let mut func_names = Vec::with_capacity(fn_defs.len());
    let mut func_param_types = Vec::with_capacity(fn_defs.len());
    let mut func_ret_types = Vec::with_capacity(fn_defs.len());
    let mut uses_linear_mem = false;
    let mut uses_trap = false;
    // Helper indices start after every user function, so the MIR `DefId`-to-function-index
    // mapping and `entry_func: 0` stay unchanged.
    let mut helpers = ArithHelpers::new(fn_defs.len() as u32);

    for (local_def_id, name) in &fn_defs {
        let body = tcx.optimized_mir(local_def_id.to_def_id());
        let lowered_fn = lower_function_mir(tcx, name, body, &def_to_idx, &mut helpers)
            .map_err(|e| format!("in function `{name}`: {e}"))?;
        uses_linear_mem |= lowered_fn.uses_linear_mem;
        uses_trap |= lowered_fn.uses_trap;
        functions.push(lowered_fn.func);
        func_names.push(name.clone());
        func_param_types.push(lowered_fn.param_tys);
        func_ret_types.push(lowered_fn.ret_ty);
    }

    let (helper_functions, helper_names, helper_params, helper_rets) = helpers.finish();
    functions.extend(helper_functions);
    func_names.extend(helper_names);
    func_param_types.extend(helper_params);
    func_ret_types.extend(helper_rets);

    let mem_size = if let Ok(v) = std::env::var("MAGNETITE_MEM_SIZE") {
        v.parse::<u32>()
            .map_err(|e| format!("invalid MAGNETITE_MEM_SIZE `{v}`: {e}"))?
    } else if uses_linear_mem {
        DEFAULT_LINEAR_MEM_SIZE
    } else {
        0
    };

    let feature_flags = if uses_trap {
        MINI_IR_V2_FEATURE_TRAP
    } else {
        0
    };

    let module = ModuleV2 {
        version: MINI_IR_V2_VERSION,
        feature_flags,
        mem_size,
        entry_func: 0,
        functions,
    };

    if !validate_v2_module(&module) {
        return Err(
            "internal error: lowered MiniIR v2 module failed validate_v2_module".into(),
        );
    }

    Ok(LoweredCrate {
        module,
        func_names,
        func_param_types,
        func_ret_types,
    })
}

/// Recognize standard `core::num` wrapping methods and `core::ptr` read/write/offset calls
/// that may appear uninlined in MIR at `-C opt-level=0`.
#[derive(Clone, Copy, Debug)]
enum RecognizedIntrinsic {
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    WrappingShl,
    WrappingShr,
    WrappingNeg,
    PtrRead,
    PtrWrite,
    PtrWrappingAdd,
    PtrWrappingSub,
}

fn recognize_core_call<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Option<RecognizedIntrinsic> {
    let path = rustc_middle::ty::print::with_no_trimmed_paths!(tcx.def_path_str(def_id));
    if path == "core::intrinsics::arith_offset" || path == "core::intrinsics::offset" {
        return Some(RecognizedIntrinsic::PtrWrappingAdd);
    }
    if path.ends_with("::wrapping_add") {
        if path.contains("ptr::") || path.contains("*const") || path.contains("*mut") {
            return Some(RecognizedIntrinsic::PtrWrappingAdd);
        }
        return Some(RecognizedIntrinsic::WrappingAdd);
    }
    if path.ends_with("::wrapping_sub") {
        if path.contains("ptr::") || path.contains("*const") || path.contains("*mut") {
            return Some(RecognizedIntrinsic::PtrWrappingSub);
        }
        return Some(RecognizedIntrinsic::WrappingSub);
    }
    if path.ends_with("::wrapping_mul") {
        return Some(RecognizedIntrinsic::WrappingMul);
    }
    if path.ends_with("::wrapping_shl") {
        return Some(RecognizedIntrinsic::WrappingShl);
    }
    if path.ends_with("::wrapping_shr") {
        return Some(RecognizedIntrinsic::WrappingShr);
    }
    if path.ends_with("::wrapping_neg") {
        return Some(RecognizedIntrinsic::WrappingNeg);
    }
    if path == "core::ptr::read"
        || path == "std::ptr::read"
        || path.ends_with("::const_ptr::<impl *const T>::read")
        || path.ends_with("::mut_ptr::<impl *mut T>::read")
        || path.ends_with(">::read")
    {
        return Some(RecognizedIntrinsic::PtrRead);
    }
    if path == "core::ptr::write"
        || path == "std::ptr::write"
        || path.ends_with("::mut_ptr::<impl *mut T>::write")
        || path.ends_with(">::write")
    {
        return Some(RecognizedIntrinsic::PtrWrite);
    }
    None
}

fn collect_reachable_blocks<'tcx>(body: &Body<'tcx>) -> Vec<BasicBlock> {
    let mut visited: BTreeSet<BasicBlock> = BTreeSet::new();
    let mut order: Vec<BasicBlock> = Vec::new();
    let mut queue: VecDeque<BasicBlock> = VecDeque::new();
    visited.insert(START_BLOCK);
    queue.push_back(START_BLOCK);
    while let Some(bb) = queue.pop_front() {
        order.push(bb);
        let bb_data = &body.basic_blocks[bb];
        let term = bb_data.terminator();
        for succ in non_cleanup_successors(body, term) {
            if visited.insert(succ) {
                queue.push_back(succ);
            }
        }
    }
    order
}

fn non_cleanup_successors<'tcx>(
    body: &Body<'tcx>,
    term: &mir::Terminator<'tcx>,
) -> Vec<BasicBlock> {
    let mut succs = Vec::new();
    match &term.kind {
        TerminatorKind::Goto { target, .. } => succs.push(*target),
        TerminatorKind::SwitchInt { targets, .. } => {
            for (_, tgt) in targets.iter() {
                succs.push(tgt);
            }
            succs.push(targets.otherwise());
        }
        TerminatorKind::Call { target, .. } => {
            if let Some(t) = target {
                succs.push(*t);
            }
        }
        TerminatorKind::Drop { target, .. } => succs.push(*target),
        TerminatorKind::Assert { target, .. } => succs.push(*target),
        TerminatorKind::Return
        | TerminatorKind::Unreachable
        | TerminatorKind::UnwindResume
        | TerminatorKind::UnwindTerminate(_) => {}
        _ => {}
    }
    succs.retain(|&b| !body.basic_blocks[b].is_cleanup);
    succs
}

/// Record MIR local reads inside an operand.
fn record_operand_uses<'tcx>(
    op: &Operand<'tcx>,
    scalar_locals: &HashMap<Local, ScalarInfo>,
    checked_locals: &HashMap<Local, ScalarInfo>,
    defs: &BTreeSet<LocalSlot>,
    uses: &mut BTreeSet<LocalSlot>,
) {
    match op {
        Operand::Copy(place) | Operand::Move(place) => {
            if let Some(slot) = place_read_slot(place, scalar_locals, checked_locals) {
                if !defs.contains(&slot) {
                    uses.insert(slot);
                }
            } else if place.projection.len() == 1
                && matches!(place.projection[0], ProjectionElem::Deref)
                && scalar_locals.contains_key(&place.local)
            {
                let slot = LocalSlot::Scalar(place.local);
                if !defs.contains(&slot) {
                    uses.insert(slot);
                }
            }
        }
        Operand::Constant(_) | Operand::RuntimeChecks(_) => {}
    }
}

/// Record MIR local reads inside an rvalue.
fn record_rvalue_uses<'tcx>(
    rv: &Rvalue<'tcx>,
    scalar_locals: &HashMap<Local, ScalarInfo>,
    checked_locals: &HashMap<Local, ScalarInfo>,
    defs: &BTreeSet<LocalSlot>,
    uses: &mut BTreeSet<LocalSlot>,
) {
    match rv {
        Rvalue::Use(op, _) | Rvalue::UnaryOp(_, op) | Rvalue::Cast(_, op, _) => {
            record_operand_uses(op, scalar_locals, checked_locals, defs, uses);
        }
        Rvalue::BinaryOp(_, pair) => {
            let (lhs, rhs) = pair.as_ref();
            record_operand_uses(lhs, scalar_locals, checked_locals, defs, uses);
            record_operand_uses(rhs, scalar_locals, checked_locals, defs, uses);
        }
        Rvalue::CopyForDeref(place) => {
            if let Some(slot) = place_read_slot(place, scalar_locals, checked_locals) {
                if !defs.contains(&slot) {
                    uses.insert(slot);
                }
            } else if place.projection.len() == 1
                && matches!(place.projection[0], ProjectionElem::Deref)
                && scalar_locals.contains_key(&place.local)
            {
                let slot = LocalSlot::Scalar(place.local);
                if !defs.contains(&slot) {
                    uses.insert(slot);
                }
            }
        }
        _ => {}
    }
}

struct FnLowerCtx<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    def_to_idx: &'a HashMap<DefId, u32>,
    helpers: &'a mut ArithHelpers,
    scalar_locals: HashMap<Local, ScalarInfo>,
    checked_locals: HashMap<Local, ScalarInfo>,
    value_types: Vec<IntTy>,
    uses_linear_mem: bool,
    uses_trap: bool,
}

impl<'a, 'tcx> FnLowerCtx<'a, 'tcx> {
    fn alloc_val(&mut self, ty: IntTy) -> u32 {
        let id = self.value_types.len() as u32;
        self.value_types.push(ty);
        id
    }

    fn emit_const(&mut self, instrs: &mut Vec<InstrV2>, ty: IntTy, val: u64) -> u32 {
        let dst = self.alloc_val(ty);
        instrs.push(InstrV2::Const {
            dst,
            ty,
            val: val & ty.mask(),
        });
        dst
    }

    fn emit_cast(
        &mut self,
        instrs: &mut Vec<InstrV2>,
        src: u32,
        src_ty: IntTy,
        dst_ty: IntTy,
        signed_ext: bool,
    ) -> u32 {
        if src_ty == dst_ty {
            return src;
        }
        let op = if src_ty.bit_width() == dst_ty.bit_width() {
            CastOp::Bitcast
        } else if src_ty.bit_width() < dst_ty.bit_width() {
            if signed_ext {
                CastOp::SExt
            } else {
                CastOp::ZExt
            }
        } else {
            CastOp::Trunc
        };
        let dst = self.alloc_val(dst_ty);
        instrs.push(InstrV2::Cast {
            dst,
            op,
            src_ty,
            dst_ty,
            src,
        });
        dst
    }

    fn emit_binary(
        &mut self,
        instrs: &mut Vec<InstrV2>,
        op: BinOpV2,
        op_ty: IntTy,
        lhs: u32,
        rhs: u32,
    ) -> u32 {
        let dst = self.alloc_val(op.result_ty(op_ty));
        instrs.push(InstrV2::Binary {
            dst,
            op,
            op_ty,
            lhs,
            rhs,
        });
        dst
    }

    /// Emit a call to a generated unsigned helper, reinterpreting both operands at
    /// the unsigned type of the same width first.
    fn emit_unsigned_arith(
        &mut self,
        kind: ArithKind,
        op_ty: IntTy,
        lhs: u32,
        rhs: u32,
        instrs: &mut Vec<InstrV2>,
    ) -> u32 {
        let unsigned_ty = unsigned_for(op_ty);
        let lhs = self.emit_cast(instrs, lhs, op_ty, unsigned_ty, false);
        let rhs = self.emit_cast(instrs, rhs, op_ty, unsigned_ty, false);
        let callee = self.helpers.get_or_insert(kind, op_ty.bit_width());
        let dst = self.alloc_val(unsigned_ty);
        instrs.push(InstrV2::Call {
            dst,
            callee,
            args: vec![lhs, rhs],
        });
        dst
    }

    fn emit_mul(
        &mut self,
        op_ty: IntTy,
        lhs: u32,
        rhs: u32,
        instrs: &mut Vec<InstrV2>,
    ) -> u32 {
        // Multiplication modulo 2^N has identical bit patterns for signed and
        // unsigned operands, so one unsigned helper serves both.
        let result = self.emit_unsigned_arith(ArithKind::Mul, op_ty, lhs, rhs, instrs);
        self.emit_cast(instrs, result, unsigned_for(op_ty), op_ty, false)
    }

    fn emit_div_rem(
        &mut self,
        remainder: bool,
        op_ty: IntTy,
        lhs: u32,
        rhs: u32,
        instrs: &mut Vec<InstrV2>,
    ) -> u32 {
        let kind = if remainder {
            ArithKind::URem
        } else {
            ArithKind::UDiv
        };
        if !op_ty.is_signed() {
            return self.emit_unsigned_arith(kind, op_ty, lhs, rhs, instrs);
        }
        // `neg_x` is either zero or all-one bits at `op_ty`.
        let top_shift = self.emit_const(instrs, op_ty, op_ty.bit_width() as u64 - 1);
        let neg_lhs = self.emit_binary(instrs, BinOpV2::ShrS, op_ty, lhs, top_shift);
        let neg_rhs = self.emit_binary(instrs, BinOpV2::ShrS, op_ty, rhs, top_shift);
        // `abs(x) = (x ^ neg_x) - neg_x`, including `INT_MIN`.
        let abs_lhs = self.emit_binary(instrs, BinOpV2::Xor, op_ty, lhs, neg_lhs);
        let abs_lhs = self.emit_binary(instrs, BinOpV2::Sub, op_ty, abs_lhs, neg_lhs);
        let abs_rhs = self.emit_binary(instrs, BinOpV2::Xor, op_ty, rhs, neg_rhs);
        let abs_rhs = self.emit_binary(instrs, BinOpV2::Sub, op_ty, abs_rhs, neg_rhs);
        let unsigned_result = self.emit_unsigned_arith(kind, op_ty, abs_lhs, abs_rhs, instrs);
        let signed_result =
            self.emit_cast(instrs, unsigned_result, unsigned_for(op_ty), op_ty, false);
        // Truncating division truncates toward zero, so the quotient is negative iff
        // the operand signs differ; the remainder sign follows the dividend.
        let mask = if remainder {
            neg_lhs
        } else {
            self.emit_binary(instrs, BinOpV2::Xor, op_ty, neg_lhs, neg_rhs)
        };
        let flipped = self.emit_binary(instrs, BinOpV2::Xor, op_ty, signed_result, mask);
        self.emit_binary(instrs, BinOpV2::Sub, op_ty, flipped, mask)
    }

    fn emit_mem_load(
        &mut self,
        instrs: &mut Vec<InstrV2>,
        addr: u32,
        elem: PtrElemInfo,
    ) -> u32 {
        self.uses_linear_mem = true;
        if elem.is_bool {
            let b = self.alloc_val(IntTy::U8);
            instrs.push(InstrV2::Load {
                dst: b,
                width: MemWidth::Byte,
                signed: false,
                dst_ty: IntTy::U8,
                addr,
            });
            self.emit_cast(instrs, b, IntTy::U8, IntTy::U32, false)
        } else {
            let dst = self.alloc_val(elem.ir_ty);
            instrs.push(InstrV2::Load {
                dst,
                width: elem.width,
                signed: elem.signed,
                dst_ty: elem.ir_ty,
                addr,
            });
            dst
        }
    }

    fn emit_mem_store(
        &mut self,
        instrs: &mut Vec<InstrV2>,
        addr: u32,
        val: u32,
        elem: PtrElemInfo,
    ) {
        self.uses_linear_mem = true;
        instrs.push(InstrV2::Store {
            width: elem.width,
            addr,
            val,
        });
    }

    fn slot_info(&self, slot: LocalSlot) -> Result<ScalarInfo, String> {
        match slot {
            LocalSlot::Scalar(local) => self
                .scalar_locals
                .get(&local)
                .copied()
                .ok_or_else(|| format!("local {local:?} has unsupported non-scalar type")),
            LocalSlot::TupleVal(local) => self
                .checked_locals
                .get(&local)
                .copied()
                .ok_or_else(|| format!("local {local:?} is not a checked-arithmetic tuple")),
            LocalSlot::TupleFlag(local) => {
                if self.checked_locals.contains_key(&local) {
                    Ok(bool_scalar_info())
                } else {
                    Err(format!("local {local:?} is not a checked-arithmetic tuple"))
                }
            }
        }
    }

    fn read_slot(
        &mut self,
        slot: LocalSlot,
        env: &HashMap<LocalSlot, u32>,
        instrs: &mut Vec<InstrV2>,
    ) -> Result<(u32, ScalarInfo), String> {
        let info = self.slot_info(slot)?;
        let val = match env.get(&slot) {
            Some(&v) => v,
            None => self.emit_const(instrs, info.ir_ty, 0),
        };
        Ok((val, info))
    }

    fn read_local(
        &mut self,
        local: Local,
        env: &HashMap<LocalSlot, u32>,
        instrs: &mut Vec<InstrV2>,
    ) -> Result<(u32, ScalarInfo), String> {
        self.read_slot(LocalSlot::Scalar(local), env, instrs)
    }

    fn eval_place(
        &mut self,
        place: &Place<'tcx>,
        env: &HashMap<LocalSlot, u32>,
        instrs: &mut Vec<InstrV2>,
    ) -> Result<(u32, ScalarInfo), String> {
        if let Some(slot) = place_read_slot(place, &self.scalar_locals, &self.checked_locals) {
            return self.read_slot(slot, env, instrs);
        }
        if place.projection.is_empty() {
            return self.read_local(place.local, env, instrs);
        }
        if place.projection.len() == 1 && matches!(place.projection[0], ProjectionElem::Deref) {
            let (addr, ptr_info) = self.read_local(place.local, env, instrs)?;
            let elem = ptr_info.ptr_elem.ok_or_else(|| {
                format!("deref on non-pointer local {:?}", place.local)
            })?;
            let loaded = self.emit_mem_load(instrs, addr, elem);
            let res_info = ScalarInfo {
                ir_ty: elem.ir_ty,
                is_bool: elem.is_bool,
                ptr_elem: None,
            };
            return Ok((loaded, res_info));
        }
        Err(format!("unsupported MIR place projection: {place:?}"))
    }

    fn eval_operand(
        &mut self,
        op: &Operand<'tcx>,
        env: &HashMap<LocalSlot, u32>,
        instrs: &mut Vec<InstrV2>,
    ) -> Result<(u32, ScalarInfo), String> {
        match op {
            Operand::Copy(place) | Operand::Move(place) => self.eval_place(place, env, instrs),
            Operand::Constant(c) => {
                let ty = c.const_.ty();
                let info = lower_scalar_ty(ty)?;
                let bits = c
                    .const_
                    .try_eval_bits(self.tcx, ty::TypingEnv::fully_monomorphized())
                    .ok_or_else(|| format!("could not evaluate MIR constant `{c:?}`"))?;
                let v = self.emit_const(instrs, info.ir_ty, bits as u64);
                Ok((v, info))
            }
            Operand::RuntimeChecks(rc) => {
                let enabled = rc.value(self.tcx.sess);
                let info = ScalarInfo {
                    ir_ty: IntTy::U32,
                    is_bool: true,
                    ptr_elem: None,
                };
                let v = self.emit_const(instrs, IntTy::U32, if enabled { 1 } else { 0 });
                Ok((v, info))
            }
        }
    }

    fn eval_binop_with_overflow(
        &mut self,
        op: BinOp,
        lhs_op: &Operand<'tcx>,
        rhs_op: &Operand<'tcx>,
        env: &HashMap<LocalSlot, u32>,
        instrs: &mut Vec<InstrV2>,
    ) -> Result<(u32, u32, ScalarInfo), String> {
        let (lhs, linfo) = self.eval_operand(lhs_op, env, instrs)?;
        let (rhs, rinfo) = self.eval_operand(rhs_op, env, instrs)?;
        let op_ty = linfo.ir_ty;
        let rhs = if rinfo.ir_ty != op_ty {
            self.emit_cast(
                instrs,
                rhs,
                rinfo.ir_ty,
                op_ty,
                !rinfo.is_bool && rinfo.ir_ty.is_signed(),
            )
        } else {
            rhs
        };
        let signed = op_ty.is_signed();
        let (res, ovf) = match op {
            BinOp::AddWithOverflow => {
                let res = self.emit_binary(instrs, BinOpV2::Add, op_ty, lhs, rhs);
                let ovf = if signed {
                    let lx = self.emit_binary(instrs, BinOpV2::Xor, op_ty, lhs, res);
                    let rx = self.emit_binary(instrs, BinOpV2::Xor, op_ty, rhs, res);
                    let both = self.emit_binary(instrs, BinOpV2::And, op_ty, lx, rx);
                    let sh = self.emit_const(instrs, op_ty, op_ty.bit_width() as u64 - 1);
                    let bit = self.emit_binary(instrs, BinOpV2::ShrU, op_ty, both, sh);
                    self.emit_cast(instrs, bit, op_ty, IntTy::U32, false)
                } else {
                    self.emit_binary(instrs, BinOpV2::LtU, op_ty, res, lhs)
                };
                (res, ovf)
            }
            BinOp::SubWithOverflow => {
                let res = self.emit_binary(instrs, BinOpV2::Sub, op_ty, lhs, rhs);
                let ovf = if signed {
                    let ab = self.emit_binary(instrs, BinOpV2::Xor, op_ty, lhs, rhs);
                    let ar = self.emit_binary(instrs, BinOpV2::Xor, op_ty, lhs, res);
                    let both = self.emit_binary(instrs, BinOpV2::And, op_ty, ab, ar);
                    let sh = self.emit_const(instrs, op_ty, op_ty.bit_width() as u64 - 1);
                    let bit = self.emit_binary(instrs, BinOpV2::ShrU, op_ty, both, sh);
                    self.emit_cast(instrs, bit, op_ty, IntTy::U32, false)
                } else {
                    self.emit_binary(instrs, BinOpV2::LtU, op_ty, lhs, rhs)
                };
                (res, ovf)
            }
            BinOp::MulWithOverflow => {
                let res = self.emit_mul(op_ty, lhs, rhs, instrs);
                let zero = self.emit_const(instrs, op_ty, 0);
                let a_is_zero = self.emit_binary(instrs, BinOpV2::Eq, op_ty, lhs, zero);
                let a_is_nz = self.emit_binary(instrs, BinOpV2::Ne, op_ty, lhs, zero);
                let a_is_zero_ty = self.emit_cast(instrs, a_is_zero, IntTy::U32, op_ty, false);
                let safe_a = self.emit_binary(instrs, BinOpV2::Or, op_ty, lhs, a_is_zero_ty);
                let q = self.emit_div_rem(false, op_ty, res, safe_a, instrs);
                let q_ne_b = self.emit_binary(instrs, BinOpV2::Ne, op_ty, q, rhs);
                let div_ovf = self.emit_binary(instrs, BinOpV2::And, IntTy::U32, a_is_nz, q_ne_b);
                let ovf = if signed {
                    let neg_one = self.emit_const(instrs, op_ty, op_ty.mask());
                    let int_min = self.emit_const(instrs, op_ty, op_ty.sign_bit());
                    let a_is_neg1 = self.emit_binary(instrs, BinOpV2::Eq, op_ty, lhs, neg_one);
                    let b_is_min = self.emit_binary(instrs, BinOpV2::Eq, op_ty, rhs, int_min);
                    let neg1_min =
                        self.emit_binary(instrs, BinOpV2::And, IntTy::U32, a_is_neg1, b_is_min);
                    self.emit_binary(instrs, BinOpV2::Or, IntTy::U32, neg1_min, div_ovf)
                } else {
                    div_ovf
                };
                (res, ovf)
            }
            other => {
                return Err(format!(
                    "internal error: `{other:?}` is not a checked-overflow binary op"
                ));
            }
        };
        Ok((res, ovf, linfo))
    }

    fn eval_binop(
        &mut self,
        op: BinOp,
        lhs_op: &Operand<'tcx>,
        rhs_op: &Operand<'tcx>,
        env: &HashMap<LocalSlot, u32>,
        instrs: &mut Vec<InstrV2>,
    ) -> Result<(u32, ScalarInfo), String> {
        let (lhs, linfo) = self.eval_operand(lhs_op, env, instrs)?;
        let (rhs, rinfo) = self.eval_operand(rhs_op, env, instrs)?;

        if matches!(op, BinOp::Offset) {
            let elem = linfo
                .ptr_elem
                .ok_or_else(|| "BinOp::Offset on non-pointer".to_string())?;
            let rhs_u32 = self.emit_cast(instrs, rhs, rinfo.ir_ty, IntTy::U32, rinfo.ir_ty.is_signed());
            let scaled = match elem.width.bytes() {
                1 => rhs_u32,
                2 => {
                    let sh = self.emit_const(instrs, IntTy::U32, 1);
                    let d = self.alloc_val(IntTy::U32);
                    instrs.push(InstrV2::Binary {
                        dst: d,
                        op: BinOpV2::Shl,
                        op_ty: IntTy::U32,
                        lhs: rhs_u32,
                        rhs: sh,
                    });
                    d
                }
                4 => {
                    let sh = self.emit_const(instrs, IntTy::U32, 2);
                    let d = self.alloc_val(IntTy::U32);
                    instrs.push(InstrV2::Binary {
                        dst: d,
                        op: BinOpV2::Shl,
                        op_ty: IntTy::U32,
                        lhs: rhs_u32,
                        rhs: sh,
                    });
                    d
                }
                8 => {
                    let sh = self.emit_const(instrs, IntTy::U32, 3);
                    let d = self.alloc_val(IntTy::U32);
                    instrs.push(InstrV2::Binary {
                        dst: d,
                        op: BinOpV2::Shl,
                        op_ty: IntTy::U32,
                        lhs: rhs_u32,
                        rhs: sh,
                    });
                    d
                }
                other => return Err(format!("unsupported element byte width {other}")),
            };
            let dst = self.alloc_val(IntTy::U32);
            instrs.push(InstrV2::Binary {
                dst,
                op: BinOpV2::Add,
                op_ty: IntTy::U32,
                lhs,
                rhs: scaled,
            });
            return Ok((dst, linfo));
        }

        // `Mul`/`MulUnchecked` and `Div`/`Rem` are lowered into generated MiniIR v2
        // helper functions, so they pass through both verified gates unchanged.
        if matches!(op, BinOp::Mul | BinOp::MulUnchecked) {
            let op_ty = linfo.ir_ty;
            let rhs = if rinfo.ir_ty != op_ty {
                self.emit_cast(
                    instrs,
                    rhs,
                    rinfo.ir_ty,
                    op_ty,
                    !rinfo.is_bool && rinfo.ir_ty.is_signed(),
                )
            } else {
                rhs
            };
            let dst = self.emit_mul(op_ty, lhs, rhs, instrs);
            return Ok((dst, linfo));
        }
        if matches!(op, BinOp::Div | BinOp::Rem) {
            let op_ty = linfo.ir_ty;
            let rhs = if rinfo.ir_ty != op_ty {
                self.emit_cast(
                    instrs,
                    rhs,
                    rinfo.ir_ty,
                    op_ty,
                    !rinfo.is_bool && rinfo.ir_ty.is_signed(),
                )
            } else {
                rhs
            };
            let dst = self.emit_div_rem(op == BinOp::Rem, op_ty, lhs, rhs, instrs);
            return Ok((dst, linfo));
        }

        let op_ty = linfo.ir_ty;
        let signed = op_ty.is_signed();
        let (ir_op, rhs_val) = match op {
            BinOp::Add | BinOp::AddUnchecked => (BinOpV2::Add, rhs),
            BinOp::Sub | BinOp::SubUnchecked => (BinOpV2::Sub, rhs),
            BinOp::BitAnd => (BinOpV2::And, rhs),
            BinOp::BitOr => (BinOpV2::Or, rhs),
            BinOp::BitXor => (BinOpV2::Xor, rhs),
            BinOp::Shl | BinOp::ShlUnchecked => {
                // Rust allows heterogeneous shift count types; MiniIR v2 requires rhs_ty == op_ty.
                let r_cast = self.emit_cast(instrs, rhs, rinfo.ir_ty, op_ty, false);
                (BinOpV2::Shl, r_cast)
            }
            BinOp::Shr | BinOp::ShrUnchecked => {
                let r_cast = self.emit_cast(instrs, rhs, rinfo.ir_ty, op_ty, false);
                (if signed { BinOpV2::ShrS } else { BinOpV2::ShrU }, r_cast)
            }
            BinOp::Eq => (BinOpV2::Eq, rhs),
            BinOp::Ne => (BinOpV2::Ne, rhs),
            BinOp::Lt => (if signed { BinOpV2::LtS } else { BinOpV2::LtU }, rhs),
            BinOp::Le => (if signed { BinOpV2::LeS } else { BinOpV2::LeU }, rhs),
            BinOp::Gt => (if signed { BinOpV2::GtS } else { BinOpV2::GtU }, rhs),
            BinOp::Ge => (if signed { BinOpV2::GeS } else { BinOpV2::GeU }, rhs),
            other => {
                return Err(format!(
                    "unsupported MIR binary op `{other:?}` (compile with -C overflow-checks=off or use wrapping ops)"
                ));
            }
        };

        let rhs_coerced = if rinfo.ir_ty != op_ty && !matches!(ir_op, BinOpV2::Shl | BinOpV2::ShrU | BinOpV2::ShrS) {
            self.emit_cast(instrs, rhs_val, rinfo.ir_ty, op_ty, rinfo.ir_ty.is_signed())
        } else {
            rhs_val
        };

        let res_ty = ir_op.result_ty(op_ty);
        let dst = self.alloc_val(res_ty);
        instrs.push(InstrV2::Binary {
            dst,
            op: ir_op,
            op_ty,
            lhs,
            rhs: rhs_coerced,
        });
        let res_info = if ir_op.is_comparison() {
            ScalarInfo {
                ir_ty: IntTy::U32,
                is_bool: true,
                ptr_elem: None,
            }
        } else {
            linfo
        };
        Ok((dst, res_info))
    }

    fn eval_rvalue(
        &mut self,
        rv: &Rvalue<'tcx>,
        env: &HashMap<LocalSlot, u32>,
        instrs: &mut Vec<InstrV2>,
    ) -> Result<(u32, ScalarInfo), String> {
        match rv {
            Rvalue::Use(op, _) => self.eval_operand(op, env, instrs),
            Rvalue::CopyForDeref(place) => self.eval_place(place, env, instrs),
            Rvalue::BinaryOp(op, pair) => {
                let (lhs, rhs) = pair.as_ref();
                self.eval_binop(*op, lhs, rhs, env, instrs)
            }
            Rvalue::UnaryOp(UnOp::Not, op) => {
                let (v, info) = self.eval_operand(op, env, instrs)?;
                let mask_val = if info.is_bool { 1 } else { info.ir_ty.mask() };
                let c = self.emit_const(instrs, info.ir_ty, mask_val);
                let dst = self.alloc_val(info.ir_ty);
                instrs.push(InstrV2::Binary {
                    dst,
                    op: BinOpV2::Xor,
                    op_ty: info.ir_ty,
                    lhs: v,
                    rhs: c,
                });
                Ok((dst, info))
            }
            Rvalue::UnaryOp(UnOp::Neg, op) => {
                let (v, info) = self.eval_operand(op, env, instrs)?;
                let z = self.emit_const(instrs, info.ir_ty, 0);
                let dst = self.alloc_val(info.ir_ty);
                instrs.push(InstrV2::Binary {
                    dst,
                    op: BinOpV2::Sub,
                    op_ty: info.ir_ty,
                    lhs: z,
                    rhs: v,
                });
                Ok((dst, info))
            }
            Rvalue::Cast(
                CastKind::IntToInt
                | CastKind::PtrToPtr
                | CastKind::PointerExposeProvenance
                | CastKind::PointerWithExposedProvenance
                | CastKind::Transmute
                | CastKind::Subtype,
                op,
                dst_ty,
            ) => {
                let (v, src_info) = self.eval_operand(op, env, instrs)?;
                let dst_info = lower_scalar_ty(*dst_ty)?;
                let signed_ext = !src_info.is_bool && src_info.ir_ty.is_signed();
                let res = self.emit_cast(instrs, v, src_info.ir_ty, dst_info.ir_ty, signed_ext);
                Ok((res, dst_info))
            }
            other => Err(format!("unsupported MIR rvalue `{other:?}`")),
        }
    }
}

fn lower_function_mir<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    name: &str,
    body: &'tcx Body<'tcx>,
    def_to_idx: &'a HashMap<DefId, u32>,
    helpers: &'a mut ArithHelpers,
) -> Result<LoweredFn, String> {
    let mut scalar_locals: HashMap<Local, ScalarInfo> = HashMap::new();
    let mut checked_locals: HashMap<Local, ScalarInfo> = HashMap::new();
    for (local, decl) in body.local_decls.iter_enumerated() {
        if is_zst_unit(decl.ty) {
            continue;
        }
        // Only require return place and parameter locals to be scalar unconditionally;
        // dead or unused ZST/fn-item locals may appear in MIR local_decls.
        if let Ok(info) = lower_scalar_ty(decl.ty) {
            scalar_locals.insert(local, info);
        } else if local == RETURN_PLACE || local.as_usize() <= body.arg_count {
            let err = lower_scalar_ty(decl.ty).unwrap_err();
            return Err(format!("signature local {local:?}: {err}"));
        } else if let Some(elem_info) = lower_checked_tuple_ty(decl.ty) {
            checked_locals.insert(local, elem_info);
        }
    }

    let ret_info = *scalar_locals
        .get(&RETURN_PLACE)
        .ok_or_else(|| "function return type must be a supported scalar integer or bool".to_string())?;
    let mut param_locals: Vec<Local> = Vec::with_capacity(body.arg_count);
    let mut param_tys: Vec<IntTy> = Vec::with_capacity(body.arg_count);
    for i in 1..=body.arg_count {
        let local = Local::from_usize(i);
        let info = *scalar_locals
            .get(&local)
            .ok_or_else(|| format!("parameter {i} has unsupported type"))?;
        param_locals.push(local);
        param_tys.push(info.ir_ty);
    }

    // 1. Reachable non-cleanup MIR blocks
    let reachable = collect_reachable_blocks(body);
    let mut bb_to_ir: HashMap<BasicBlock, u32> = HashMap::new();
    for (idx, &bb) in reachable.iter().enumerate() {
        bb_to_ir.insert(bb, idx as u32);
    }

    // 2. Standard backward liveness analysis on reachable MIR CFG
    let mut use_before_def: HashMap<BasicBlock, BTreeSet<LocalSlot>> = HashMap::new();
    let mut block_defs: HashMap<BasicBlock, BTreeSet<LocalSlot>> = HashMap::new();
    for &bb in &reachable {
        let bb_data = &body.basic_blocks[bb];
        let mut defs = BTreeSet::new();
        let mut uses = BTreeSet::new();
        for stmt in &bb_data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (place, rv) = assign.as_ref();
                record_rvalue_uses(rv, &scalar_locals, &checked_locals, &defs, &mut uses);
                if place.projection.is_empty() {
                    if checked_locals.contains_key(&place.local)
                        && matches!(rv, Rvalue::BinaryOp(op, _) if is_overflow_binop(*op))
                    {
                        defs.insert(LocalSlot::TupleVal(place.local));
                        defs.insert(LocalSlot::TupleFlag(place.local));
                    } else if scalar_locals.contains_key(&place.local) {
                        defs.insert(LocalSlot::Scalar(place.local));
                    }
                } else if place.projection.len() == 1
                    && matches!(place.projection[0], ProjectionElem::Deref)
                {
                    let slot = LocalSlot::Scalar(place.local);
                    if scalar_locals.contains_key(&place.local) && !defs.contains(&slot) {
                        uses.insert(slot);
                    }
                }
            }
        }
        let term = bb_data.terminator();
        match &term.kind {
            TerminatorKind::Return => {
                let ret_slot = LocalSlot::Scalar(RETURN_PLACE);
                if !defs.contains(&ret_slot) {
                    uses.insert(ret_slot);
                }
            }
            TerminatorKind::SwitchInt { discr, .. } => {
                record_operand_uses(discr, &scalar_locals, &checked_locals, &defs, &mut uses);
            }
            TerminatorKind::Assert { cond, .. } => {
                record_operand_uses(cond, &scalar_locals, &checked_locals, &defs, &mut uses);
            }
            TerminatorKind::Call {
                args, destination, ..
            } => {
                for arg in args.iter() {
                    record_operand_uses(
                        &arg.node,
                        &scalar_locals,
                        &checked_locals,
                        &defs,
                        &mut uses,
                    );
                }
                if destination.projection.is_empty()
                    && scalar_locals.contains_key(&destination.local)
                {
                    defs.insert(LocalSlot::Scalar(destination.local));
                }
            }
            _ => {}
        }
        use_before_def.insert(bb, uses);
        block_defs.insert(bb, defs);
    }

    let mut live_in: BTreeMap<BasicBlock, BTreeSet<LocalSlot>> = BTreeMap::new();
    for &bb in &reachable {
        live_in.insert(bb, use_before_def[&bb].clone());
    }
    loop {
        let mut changed = false;
        for &bb in reachable.iter().rev() {
            let term = body.basic_blocks[bb].terminator();
            let mut out = BTreeSet::new();
            for succ in non_cleanup_successors(body, term) {
                if let Some(s_in) = live_in.get(&succ) {
                    out.extend(s_in.iter().copied());
                }
            }
            let defs = &block_defs[&bb];
            let mut new_in = use_before_def[&bb].clone();
            for &l in &out {
                if !defs.contains(&l) {
                    new_in.insert(l);
                }
            }
            if new_in != live_in[&bb] {
                live_in.insert(bb, new_in);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 3. Allocate closed-scope SSA block parameter IDs for every reachable MIR block
    let mut ctx = FnLowerCtx {
        tcx,
        def_to_idx,
        helpers,
        scalar_locals,
        checked_locals,
        value_types: Vec::new(),
        uses_linear_mem: false,
        uses_trap: false,
    };

    let mut block_param_slots: Vec<Vec<LocalSlot>> = Vec::with_capacity(reachable.len());
    let mut block_param_ids: Vec<Vec<u32>> = Vec::with_capacity(reachable.len());
    for (idx, &bb) in reachable.iter().enumerate() {
        let slots: Vec<LocalSlot> = if idx == 0 {
            param_locals.iter().copied().map(LocalSlot::Scalar).collect()
        } else {
            live_in[&bb].iter().copied().collect()
        };
        let mut ids = Vec::with_capacity(slots.len());
        for &s in &slots {
            let info = ctx.slot_info(s)?;
            ids.push(ctx.alloc_val(info.ir_ty));
        }
        block_param_slots.push(slots);
        block_param_ids.push(ids);
    }

    let mut ir_blocks: Vec<Option<BlockV2>> = vec![None; reachable.len()];
    let mut extra_blocks: Vec<BlockV2> = Vec::new();
    let mut trap_block_idx: Option<u32> = None;

    // Helper: gather SSA edge args for a reachable MIR target block
    let build_edge_args = |ctx: &mut FnLowerCtx<'_, 'tcx>,
                           target_bb: BasicBlock,
                           env: &HashMap<LocalSlot, u32>,
                           instrs: &mut Vec<InstrV2>|
     -> Result<(u32, Vec<u32>), String> {
        let target_ir = *bb_to_ir
            .get(&target_bb)
            .ok_or_else(|| format!("edge to non-reachable or cleanup block {target_bb:?}"))?;
        let mut args = Vec::with_capacity(block_param_slots[target_ir as usize].len());
        for &s in &block_param_slots[target_ir as usize] {
            let (v, _) = ctx.read_slot(s, env, instrs)?;
            args.push(v);
        }
        Ok((target_ir, args))
    };

    // 4. Lower every reachable MIR block
    for (ir_idx, &bb) in reachable.iter().enumerate() {
        let bb_data = &body.basic_blocks[bb];
        let mut env: HashMap<LocalSlot, u32> = HashMap::new();
        for (&s, &id) in block_param_slots[ir_idx]
            .iter()
            .zip(block_param_ids[ir_idx].iter())
        {
            env.insert(s, id);
        }
        let mut instrs: Vec<InstrV2> = Vec::new();

        for stmt in &bb_data.statements {
            match &stmt.kind {
                StatementKind::Assign(assign) => {
                    let (place, rv) = assign.as_ref();
                    if place.projection.is_empty() {
                        if is_zst_unit(body.local_decls[place.local].ty) {
                            continue;
                        }
                        if let Rvalue::BinaryOp(op, pair) = rv {
                            if is_overflow_binop(*op) {
                                let expected_info = *ctx
                                    .checked_locals
                                    .get(&place.local)
                                    .ok_or_else(|| {
                                        format!(
                                            "checked op `{op:?}` assigned to non-`(T, bool)` local {:?}",
                                            place.local
                                        )
                                    })?;
                                let (lhs_op, rhs_op) = pair.as_ref();
                                let (res_val, ovf_val, res_info) = ctx.eval_binop_with_overflow(
                                    *op,
                                    lhs_op,
                                    rhs_op,
                                    &env,
                                    &mut instrs,
                                )?;
                                if res_info.ir_ty != expected_info.ir_ty {
                                    return Err(format!(
                                        "checked op `{op:?}` result type {:?} mismatches local {:?} type {:?}",
                                        res_info.ir_ty, place.local, expected_info.ir_ty
                                    ));
                                }
                                env.insert(LocalSlot::TupleVal(place.local), res_val);
                                env.insert(LocalSlot::TupleFlag(place.local), ovf_val);
                                continue;
                            }
                        }
                        let dst_info = *ctx.scalar_locals.get(&place.local).ok_or_else(|| {
                            format!("assignment to unsupported local {:?}", place.local)
                        })?;
                        let (val, val_info) = ctx.eval_rvalue(rv, &env, &mut instrs)?;
                        let coerced = if val_info.ir_ty != dst_info.ir_ty {
                            ctx.emit_cast(
                                &mut instrs,
                                val,
                                val_info.ir_ty,
                                dst_info.ir_ty,
                                !val_info.is_bool && val_info.ir_ty.is_signed(),
                            )
                        } else {
                            val
                        };
                        env.insert(LocalSlot::Scalar(place.local), coerced);
                    } else if place.projection.len() == 1
                        && matches!(place.projection[0], ProjectionElem::Deref)
                    {
                        let (addr, ptr_info) = ctx.read_local(place.local, &env, &mut instrs)?;
                        let elem = ptr_info.ptr_elem.ok_or_else(|| {
                            format!("deref store on non-pointer local {:?}", place.local)
                        })?;
                        let (val, val_info) = ctx.eval_rvalue(rv, &env, &mut instrs)?;
                        let coerced = if val_info.ir_ty != elem.ir_ty {
                            ctx.emit_cast(
                                &mut instrs,
                                val,
                                val_info.ir_ty,
                                elem.ir_ty,
                                !val_info.is_bool && val_info.ir_ty.is_signed(),
                            )
                        } else {
                            val
                        };
                        ctx.emit_mem_store(&mut instrs, addr, coerced, elem);
                    } else {
                        return Err(format!("unsupported assignment place `{place:?}`"));
                    }
                }
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop
                | StatementKind::FakeRead(_)
                | StatementKind::PlaceMention(_)
                | StatementKind::Coverage(_)
                | StatementKind::ConstEvalCounter
                | StatementKind::AscribeUserType(..) => {}
                other => {
                    return Err(format!("unsupported MIR statement `{other:?}`"));
                }
            }
        }

        let term = bb_data.terminator();
        let ir_term = match &term.kind {
            TerminatorKind::Return => {
                let (ret_val, _) = ctx.read_local(RETURN_PLACE, &env, &mut instrs)?;
                TermV2::Return { val: ret_val }
            }
            TerminatorKind::Goto { target, .. } => {
                let (tgt_ir, args) = build_edge_args(&mut ctx, *target, &env, &mut instrs)?;
                TermV2::Jump {
                    target: tgt_ir,
                    args,
                }
            }
            TerminatorKind::Assert {
                cond,
                expected,
                msg: _,
                target,
                unwind: _,
            } => {
                let (cond_val, _) = ctx.eval_operand(cond, &env, &mut instrs)?;
                let (tgt_ir, tgt_args) = build_edge_args(&mut ctx, *target, &env, &mut instrs)?;
                let trap_ir = match trap_block_idx {
                    Some(idx) => idx,
                    None => {
                        let idx = (reachable.len() + extra_blocks.len()) as u32;
                        extra_blocks.push(BlockV2 {
                            params: Vec::new(),
                            instrs: Vec::new(),
                            term: TermV2::Trap,
                        });
                        trap_block_idx = Some(idx);
                        ctx.uses_trap = true;
                        idx
                    }
                };
                if *expected {
                    TermV2::BrIf {
                        cond: cond_val,
                        then_target: tgt_ir,
                        then_args: tgt_args,
                        else_target: trap_ir,
                        else_args: Vec::new(),
                    }
                } else {
                    TermV2::BrIf {
                        cond: cond_val,
                        then_target: trap_ir,
                        then_args: Vec::new(),
                        else_target: tgt_ir,
                        else_args: tgt_args,
                    }
                }
            }
            TerminatorKind::Drop { place, target, .. } => {
                let place_ty = place.ty(body, tcx).ty;
                let typing_env = ty::TypingEnv::fully_monomorphized();
                if place_ty.needs_drop(tcx, typing_env) {
                    return Err(format!(
                        "unsupported MIR Drop terminator for type `{place_ty:?}` with non-trivial drop glue"
                    ));
                }
                let (tgt_ir, args) = build_edge_args(&mut ctx, *target, &env, &mut instrs)?;
                TermV2::Jump {
                    target: tgt_ir,
                    args,
                }
            }
            TerminatorKind::SwitchInt { discr, targets } => {
                let (discr_val, discr_info) = ctx.eval_operand(discr, &env, &mut instrs)?;
                let arms: Vec<(u128, BasicBlock)> = targets.iter().collect();
                let otherwise_bb = targets.otherwise();

                if arms.len() == 1 && arms[0].0 == 0 {
                    // Fast path for `if cond` (`SwitchInt(cond) [0: else_bb, otherwise: then_bb]`)
                    let (else_ir, else_args) =
                        build_edge_args(&mut ctx, arms[0].1, &env, &mut instrs)?;
                    let (then_ir, then_args) =
                        build_edge_args(&mut ctx, otherwise_bb, &env, &mut instrs)?;
                    TermV2::BrIf {
                        cond: discr_val,
                        then_target: then_ir,
                        then_args,
                        else_target: else_ir,
                        else_args,
                    }
                } else if arms.len() == 1 {
                    let c = ctx.emit_const(&mut instrs, discr_info.ir_ty, arms[0].0 as u64);
                    let eq = ctx.alloc_val(IntTy::U32);
                    instrs.push(InstrV2::Binary {
                        dst: eq,
                        op: BinOpV2::Eq,
                        op_ty: discr_info.ir_ty,
                        lhs: discr_val,
                        rhs: c,
                    });
                    let (then_ir, then_args) =
                        build_edge_args(&mut ctx, arms[0].1, &env, &mut instrs)?;
                    let (else_ir, else_args) =
                        build_edge_args(&mut ctx, otherwise_bb, &env, &mut instrs)?;
                    TermV2::BrIf {
                        cond: eq,
                        then_target: then_ir,
                        then_args,
                        else_target: else_ir,
                        else_args,
                    }
                } else {
                    // Multi-arm `SwitchInt`: chain synthetic dispatch blocks carrying all live locals + discr.
                    let mut live_union: BTreeSet<LocalSlot> = BTreeSet::new();
                    for &(_, tgt) in &arms {
                        if let Some(&ir_t) = bb_to_ir.get(&tgt) {
                            live_union.extend(block_param_slots[ir_t as usize].iter().copied());
                        }
                    }
                    if let Some(&ir_o) = bb_to_ir.get(&otherwise_bb) {
                        live_union.extend(block_param_slots[ir_o as usize].iter().copied());
                    }
                    let carried_slots: Vec<LocalSlot> = live_union.into_iter().collect();

                    // Pre-allocate synthetic block indices for arms[1..arms.len()]
                    let base_syn_idx = (reachable.len() + extra_blocks.len()) as u32;
                    let num_syn = arms.len().saturating_sub(1);
                    let mut syn_params_slots: Vec<Vec<LocalSlot>> = Vec::with_capacity(num_syn);
                    let mut syn_discr_ids: Vec<u32> = Vec::with_capacity(num_syn);
                    let mut syn_local_ids: Vec<Vec<u32>> = Vec::with_capacity(num_syn);
                    for _ in 0..num_syn {
                        let d_id = ctx.alloc_val(discr_info.ir_ty);
                        let mut l_ids = Vec::with_capacity(carried_slots.len());
                        for &s in &carried_slots {
                            l_ids.push(ctx.alloc_val(ctx.slot_info(s)?.ir_ty));
                        }
                        syn_params_slots.push(carried_slots.clone());
                        syn_discr_ids.push(d_id);
                        syn_local_ids.push(l_ids);
                    }

                    // Populate synthetic blocks for arms[1..]
                    for k in 0..num_syn {
                        let arm_val = arms[k + 1].0;
                        let arm_bb = arms[k + 1].1;
                        let mut s_env: HashMap<LocalSlot, u32> = HashMap::new();
                        for (&s, &id) in syn_params_slots[k]
                            .iter()
                            .zip(syn_local_ids[k].iter())
                        {
                            s_env.insert(s, id);
                        }
                        let mut s_instrs = Vec::new();
                        let c = ctx.emit_const(&mut s_instrs, discr_info.ir_ty, arm_val as u64);
                        let eq = ctx.alloc_val(IntTy::U32);
                        s_instrs.push(InstrV2::Binary {
                            dst: eq,
                            op: BinOpV2::Eq,
                            op_ty: discr_info.ir_ty,
                            lhs: syn_discr_ids[k],
                            rhs: c,
                        });
                        let (then_ir, then_args) =
                            build_edge_args(&mut ctx, arm_bb, &s_env, &mut s_instrs)?;
                        let (else_ir, else_args) = if k + 1 < num_syn {
                            let mut a = vec![syn_discr_ids[k]];
                            a.extend_from_slice(&syn_local_ids[k]);
                            (base_syn_idx + (k as u32) + 1, a)
                        } else {
                            build_edge_args(&mut ctx, otherwise_bb, &s_env, &mut s_instrs)?
                        };
                        let mut params = vec![syn_discr_ids[k]];
                        params.extend_from_slice(&syn_local_ids[k]);
                        extra_blocks.push(BlockV2 {
                            params,
                            instrs: s_instrs,
                            term: TermV2::BrIf {
                                cond: eq,
                                then_target: then_ir,
                                then_args,
                                else_target: else_ir,
                                else_args,
                            },
                        });
                    }

                    // First arm in the current block
                    let c0 = ctx.emit_const(&mut instrs, discr_info.ir_ty, arms[0].0 as u64);
                    let eq0 = ctx.alloc_val(IntTy::U32);
                    instrs.push(InstrV2::Binary {
                        dst: eq0,
                        op: BinOpV2::Eq,
                        op_ty: discr_info.ir_ty,
                        lhs: discr_val,
                        rhs: c0,
                    });
                    let (then_ir, then_args) =
                        build_edge_args(&mut ctx, arms[0].1, &env, &mut instrs)?;
                    let (else_ir, else_args) = if num_syn > 0 {
                        let mut a = vec![discr_val];
                        for &s in &carried_slots {
                            let (v, _) = ctx.read_slot(s, &env, &mut instrs)?;
                            a.push(v);
                        }
                        (base_syn_idx, a)
                    } else {
                        build_edge_args(&mut ctx, otherwise_bb, &env, &mut instrs)?
                    };
                    TermV2::BrIf {
                        cond: eq0,
                        then_target: then_ir,
                        then_args,
                        else_target: else_ir,
                        else_args,
                    }
                }
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                ..
            } => {
                let func_ty = func.ty(body, tcx);
                let callee_def_id = match func_ty.kind() {
                    TyKind::FnDef(did, _) => *did,
                    other => {
                        return Err(format!(
                            "indirect or non-FnDef call `{other:?}` is not supported in MiniIR v2"
                        ));
                    }
                };
                let target_bb = target.ok_or_else(|| {
                    let path = rustc_middle::ty::print::with_no_trimmed_paths!(
                        tcx.def_path_str(callee_def_id)
                    );
                    format!("diverging call to `{path}` is not supported in MiniIR v2")
                })?;

                if let Some(&callee_idx) = ctx.def_to_idx.get(&callee_def_id) {
                    // Direct intra-crate function call
                    let mut call_args = Vec::with_capacity(args.len());
                    for arg in args.iter() {
                        let (v, _) = ctx.eval_operand(&arg.node, &env, &mut instrs)?;
                        call_args.push(v);
                    }
                    if !destination.projection.is_empty() {
                        return Err(format!(
                            "call destination with projection `{destination:?}` is unsupported"
                        ));
                    }
                    let dst_info = *ctx.scalar_locals.get(&destination.local).ok_or_else(|| {
                        format!(
                            "call destination local {:?} has unsupported type",
                            destination.local
                        )
                    })?;
                    let dst = ctx.alloc_val(dst_info.ir_ty);
                    instrs.push(InstrV2::Call {
                        dst,
                        callee: callee_idx,
                        args: call_args,
                    });
                    env.insert(LocalSlot::Scalar(destination.local), dst);
                } else if let Some(intr) = recognize_core_call(tcx, callee_def_id) {
                    match intr {
                        RecognizedIntrinsic::WrappingAdd => {
                            let (v, _) = ctx.eval_binop(
                                BinOp::Add,
                                &args[0].node,
                                &args[1].node,
                                &env,
                                &mut instrs,
                            )?;
                            env.insert(LocalSlot::Scalar(destination.local), v);
                        }
                        RecognizedIntrinsic::WrappingSub => {
                            let (v, _) = ctx.eval_binop(
                                BinOp::Sub,
                                &args[0].node,
                                &args[1].node,
                                &env,
                                &mut instrs,
                            )?;
                            env.insert(LocalSlot::Scalar(destination.local), v);
                        }
                        RecognizedIntrinsic::WrappingMul => {
                            let (v, _) = ctx.eval_binop(
                                BinOp::MulUnchecked,
                                &args[0].node,
                                &args[1].node,
                                &env,
                                &mut instrs,
                            )?;
                            env.insert(LocalSlot::Scalar(destination.local), v);
                        }
                        RecognizedIntrinsic::WrappingShl => {
                            let (v, _) = ctx.eval_binop(
                                BinOp::Shl,
                                &args[0].node,
                                &args[1].node,
                                &env,
                                &mut instrs,
                            )?;
                            env.insert(LocalSlot::Scalar(destination.local), v);
                        }
                        RecognizedIntrinsic::WrappingShr => {
                            let (v, _) = ctx.eval_binop(
                                BinOp::Shr,
                                &args[0].node,
                                &args[1].node,
                                &env,
                                &mut instrs,
                            )?;
                            env.insert(LocalSlot::Scalar(destination.local), v);
                        }
                        RecognizedIntrinsic::WrappingNeg => {
                            let (v, info) = ctx.eval_operand(&args[0].node, &env, &mut instrs)?;
                            let z = ctx.emit_const(&mut instrs, info.ir_ty, 0);
                            let dst = ctx.alloc_val(info.ir_ty);
                            instrs.push(InstrV2::Binary {
                                dst,
                                op: BinOpV2::Sub,
                                op_ty: info.ir_ty,
                                lhs: z,
                                rhs: v,
                            });
                            env.insert(LocalSlot::Scalar(destination.local), dst);
                        }
                        RecognizedIntrinsic::PtrRead => {
                            let (addr, ptr_info) =
                                ctx.eval_operand(&args[0].node, &env, &mut instrs)?;
                            let elem = ptr_info
                                .ptr_elem
                                .ok_or_else(|| "ptr::read on non-pointer".to_string())?;
                            let loaded = ctx.emit_mem_load(&mut instrs, addr, elem);
                            env.insert(LocalSlot::Scalar(destination.local), loaded);
                        }
                        RecognizedIntrinsic::PtrWrite => {
                            let (addr, ptr_info) =
                                ctx.eval_operand(&args[0].node, &env, &mut instrs)?;
                            let elem = ptr_info
                                .ptr_elem
                                .ok_or_else(|| "ptr::write on non-pointer".to_string())?;
                            let (val, val_info) =
                                ctx.eval_operand(&args[1].node, &env, &mut instrs)?;
                            let coerced = if val_info.ir_ty != elem.ir_ty {
                                ctx.emit_cast(
                                    &mut instrs,
                                    val,
                                    val_info.ir_ty,
                                    elem.ir_ty,
                                    !val_info.is_bool && val_info.ir_ty.is_signed(),
                                )
                            } else {
                                val
                            };
                            ctx.emit_mem_store(&mut instrs, addr, coerced, elem);
                        }
                        RecognizedIntrinsic::PtrWrappingAdd => {
                            let (v, _) = ctx.eval_binop(
                                BinOp::Offset,
                                &args[0].node,
                                &args[1].node,
                                &env,
                                &mut instrs,
                            )?;
                            env.insert(LocalSlot::Scalar(destination.local), v);
                        }
                        RecognizedIntrinsic::PtrWrappingSub => {
                            let (addr, ptr_info) =
                                ctx.eval_operand(&args[0].node, &env, &mut instrs)?;
                            let elem = ptr_info
                                .ptr_elem
                                .ok_or_else(|| "ptr::wrapping_sub on non-pointer".to_string())?;
                            let (cnt, cinfo) =
                                ctx.eval_operand(&args[1].node, &env, &mut instrs)?;
                            let cnt_u32 = ctx.emit_cast(
                                &mut instrs,
                                cnt,
                                cinfo.ir_ty,
                                IntTy::U32,
                                false,
                            );
                            let scaled = match elem.width.bytes() {
                                1 => cnt_u32,
                                2 | 4 | 8 => {
                                    let sh_amt = elem.width.bytes().trailing_zeros() as u64;
                                    let sh = ctx.emit_const(&mut instrs, IntTy::U32, sh_amt);
                                    let d = ctx.alloc_val(IntTy::U32);
                                    instrs.push(InstrV2::Binary {
                                        dst: d,
                                        op: BinOpV2::Shl,
                                        op_ty: IntTy::U32,
                                        lhs: cnt_u32,
                                        rhs: sh,
                                    });
                                    d
                                }
                                other => {
                                    return Err(format!("unsupported element byte width {other}"))
                                }
                            };
                            let dst = ctx.alloc_val(IntTy::U32);
                            instrs.push(InstrV2::Binary {
                                dst,
                                op: BinOpV2::Sub,
                                op_ty: IntTy::U32,
                                lhs: addr,
                                rhs: scaled,
                            });
                            env.insert(LocalSlot::Scalar(destination.local), dst);
                        }
                    }
                } else {
                    let path = rustc_middle::ty::print::with_no_trimmed_paths!(
                        tcx.def_path_str(callee_def_id)
                    );
                    return Err(format!("unsupported external call to `{path}`"));
                }

                let (tgt_ir, edge_args) = build_edge_args(&mut ctx, target_bb, &env, &mut instrs)?;
                TermV2::Jump {
                    target: tgt_ir,
                    args: edge_args,
                }
            }
            other => {
                return Err(format!("unsupported MIR terminator `{other:?}`"));
            }
        };

        ir_blocks[ir_idx] = Some(BlockV2 {
            params: block_param_ids[ir_idx].clone(),
            instrs,
            term: ir_term,
        });
    }

    let mut blocks: Vec<BlockV2> = ir_blocks
        .into_iter()
        .map(|b| b.expect("every reachable block lowered"))
        .collect();
    blocks.extend(extra_blocks);

    let func = FunctionV2 {
        name: name.as_bytes().to_vec(),
        value_types: ctx.value_types,
        param_count: body.arg_count as u32,
        ret_ty: ret_info.ir_ty,
        blocks,
    };

    Ok(LoweredFn {
        func,
        param_tys,
        ret_ty: ret_info.ir_ty,
        uses_linear_mem: ctx.uses_linear_mem,
        uses_trap: ctx.uses_trap,
    })
}
