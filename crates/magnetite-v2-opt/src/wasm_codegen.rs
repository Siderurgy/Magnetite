use magnetite_ir_v2::{
    mask_val, validate_v2_module, BinOpV2, CastOp, FunctionV2, InstrV2, MemWidth, ModuleV2, TermV2,
};
use magnetite_v2_validator::wasm_bin::{
    encode_leb_s32, encode_leb_s64, encode_leb_u32, WasmV2ValType, OP_BLOCK, OP_BR, OP_BR_TABLE,
    OP_CALL, OP_ELSE, OP_END, OP_I32_ADD, OP_I32_AND, OP_I32_CONST, OP_I32_EQ, OP_I32_GE_S,
    OP_I32_GE_U, OP_I32_GT_S, OP_I32_GT_U, OP_I32_LE_S, OP_I32_LE_U, OP_I32_LOAD, OP_I32_LOAD16_S,
    OP_I32_LOAD16_U, OP_I32_LOAD8_S, OP_I32_LOAD8_U, OP_I32_LT_S, OP_I32_LT_U, OP_I32_NE, OP_I32_OR,
    OP_I32_SHL, OP_I32_SHR_S, OP_I32_SHR_U, OP_I32_STORE, OP_I32_STORE16, OP_I32_STORE8,
    OP_I32_SUB, OP_I32_WRAP_I64, OP_I32_XOR, OP_I64_ADD, OP_I64_AND, OP_I64_CONST, OP_I64_EQ,
    OP_I64_EXTEND_I32_S, OP_I64_EXTEND_I32_U, OP_I64_GE_S, OP_I64_GE_U, OP_I64_GT_S, OP_I64_GT_U,
    OP_I64_LE_S, OP_I64_LE_U, OP_I64_LOAD, OP_I64_LOAD16_S, OP_I64_LOAD16_U, OP_I64_LOAD32_S,
    OP_I64_LOAD32_U, OP_I64_LOAD8_S, OP_I64_LOAD8_U, OP_I64_LT_S, OP_I64_LT_U, OP_I64_NE, OP_I64_OR,
    OP_I64_SHL, OP_I64_SHR_S, OP_I64_SHR_U, OP_I64_STORE, OP_I64_STORE16, OP_I64_STORE32,
    OP_I64_STORE8, OP_I64_SUB, OP_I64_XOR, OP_IF, OP_LOCAL_GET, OP_LOCAL_SET, OP_LOOP, OP_RETURN,
    OP_UNREACHABLE, WASM_BLOCKTYPE_EMPTY, WASM_EXPORT_FUNC, WASM_EXPORT_MEM, WASM_FUNCTYPE,
    WASM_LIMITS_MIN_MAX, WASM_MAGIC_0, WASM_MAGIC_1, WASM_MAGIC_2, WASM_MAGIC_3, WASM_SECTION_CODE,
    WASM_SECTION_EXPORT, WASM_SECTION_FUNCTION, WASM_SECTION_MEMORY, WASM_SECTION_TYPE,
    WASM_VALTYPE_I32, WASM_VALTYPE_I64, WASM_VERSION_0, WASM_VERSION_1, WASM_VERSION_2,
    WASM_VERSION_3,
};
use magnetite_v2_validator::{
    mem_width_align_log2, wasm_mem_pages, wasm_val_type, WasmV2FuncPlan, WasmV2Plan,
};

fn val_type_byte(vt: WasmV2ValType) -> u8 {
    match vt {
        WasmV2ValType::I32 => WASM_VALTYPE_I32,
        WasmV2ValType::I64 => WASM_VALTYPE_I64,
    }
}

fn emit_local_get(loc: u32, out: &mut Vec<u8>) {
    out.push(OP_LOCAL_GET);
    encode_leb_u32(loc, out);
}

fn emit_local_set(loc: u32, out: &mut Vec<u8>) {
    out.push(OP_LOCAL_SET);
    encode_leb_u32(loc, out);
}

fn emit_i32_const(val: u32, out: &mut Vec<u8>) {
    out.push(OP_I32_CONST);
    encode_leb_s32(val, out);
}

fn emit_i64_const(val: u64, out: &mut Vec<u8>) {
    out.push(OP_I64_CONST);
    encode_leb_s64(val, out);
}

fn emit_i32_mask(mask: u32, out: &mut Vec<u8>) {
    emit_i32_const(mask, out);
    out.push(OP_I32_AND);
}

fn emit_i32_sext(width_bits: u32, out: &mut Vec<u8>) {
    if width_bits == 16 {
        emit_i32_const(16, out);
        out.push(OP_I32_SHL);
        emit_i32_const(16, out);
        out.push(OP_I32_SHR_S);
    } else if width_bits == 8 {
        emit_i32_const(24, out);
        out.push(OP_I32_SHL);
        emit_i32_const(24, out);
        out.push(OP_I32_SHR_S);
    }
}

fn emit_memarg(width: MemWidth, out: &mut Vec<u8>) {
    encode_leb_u32(mem_width_align_log2(width), out);
    encode_leb_u32(0, out);
}

fn emit_br(depth: u32, out: &mut Vec<u8>) {
    out.push(OP_BR);
    encode_leb_u32(depth, out);
}

fn emit_call(callee: u32, out: &mut Vec<u8>) {
    out.push(OP_CALL);
    encode_leb_u32(callee, out);
}

fn i32_binop_byte(op: BinOpV2) -> u8 {
    match op {
        BinOpV2::Add => OP_I32_ADD,
        BinOpV2::Sub => OP_I32_SUB,
        BinOpV2::And => OP_I32_AND,
        BinOpV2::Or => OP_I32_OR,
        BinOpV2::Xor => OP_I32_XOR,
        BinOpV2::Shl => OP_I32_SHL,
        BinOpV2::ShrU => OP_I32_SHR_U,
        BinOpV2::ShrS => OP_I32_SHR_S,
        BinOpV2::Eq => OP_I32_EQ,
        BinOpV2::Ne => OP_I32_NE,
        BinOpV2::LtU => OP_I32_LT_U,
        BinOpV2::LeU => OP_I32_LE_U,
        BinOpV2::GtU => OP_I32_GT_U,
        BinOpV2::GeU => OP_I32_GE_U,
        BinOpV2::LtS => OP_I32_LT_S,
        BinOpV2::LeS => OP_I32_LE_S,
        BinOpV2::GtS => OP_I32_GT_S,
        BinOpV2::GeS => OP_I32_GE_S,
    }
}

fn i64_binop_byte(op: BinOpV2) -> u8 {
    match op {
        BinOpV2::Add => OP_I64_ADD,
        BinOpV2::Sub => OP_I64_SUB,
        BinOpV2::And => OP_I64_AND,
        BinOpV2::Or => OP_I64_OR,
        BinOpV2::Xor => OP_I64_XOR,
        BinOpV2::Shl => OP_I64_SHL,
        BinOpV2::ShrU => OP_I64_SHR_U,
        BinOpV2::ShrS => OP_I64_SHR_S,
        BinOpV2::Eq => OP_I64_EQ,
        BinOpV2::Ne => OP_I64_NE,
        BinOpV2::LtU => OP_I64_LT_U,
        BinOpV2::LeU => OP_I64_LE_U,
        BinOpV2::GtU => OP_I64_GT_U,
        BinOpV2::GeU => OP_I64_GE_U,
        BinOpV2::LtS => OP_I64_LT_S,
        BinOpV2::LeS => OP_I64_LE_S,
        BinOpV2::GtS => OP_I64_GT_S,
        BinOpV2::GeS => OP_I64_GE_S,
    }
}

fn emit_section(sec_id: u8, payload: &[u8], out: &mut Vec<u8>) {
    out.push(sec_id);
    encode_leb_u32(payload.len() as u32, out);
    out.extend_from_slice(payload);
}

fn build_func_plan(f: &FunctionV2) -> Result<(WasmV2FuncPlan, Vec<WasmV2ValType>), String> {
    if f.blocks.is_empty() {
        return Err("function has no basic blocks".to_string());
    }
    let pc = f.param_count as usize;
    if f.blocks[0].params.len() != pc {
        return Err("entry block param count mismatch".to_string());
    }
    let mut val_locals = vec![u32::MAX; f.value_types.len()];
    for (i, &pid) in f.blocks[0].params.iter().enumerate() {
        let p = pid as usize;
        if p >= val_locals.len() {
            return Err("entry param SSA id out of bounds".to_string());
        }
        val_locals[p] = i as u32;
    }

    let mut extra_locals: Vec<WasmV2ValType> = Vec::new();
    for (v, &ty) in f.value_types.iter().enumerate() {
        if val_locals[v] == u32::MAX {
            let loc = (pc + extra_locals.len()) as u32;
            extra_locals.push(wasm_val_type(ty));
            val_locals[v] = loc;
        }
    }

    let pc_local = (pc + extra_locals.len()) as u32;
    extra_locals.push(WasmV2ValType::I32);

    Ok((
        WasmV2FuncPlan {
            val_locals,
            pc_local,
        },
        extra_locals,
    ))
}

fn emit_local_groups(extra_locals: &[WasmV2ValType], out: &mut Vec<u8>) {
    let mut groups: Vec<(u32, WasmV2ValType)> = Vec::new();
    for &vt in extra_locals {
        if let Some(last) = groups.last_mut() {
            if last.1 == vt {
                last.0 += 1;
                continue;
            }
        }
        groups.push((1, vt));
    }
    encode_leb_u32(groups.len() as u32, out);
    for (count, vt) in groups {
        encode_leb_u32(count, out);
        out.push(val_type_byte(vt));
    }
}

fn emit_instr(
    f: &FunctionV2,
    plan: &WasmV2FuncPlan,
    ins: &InstrV2,
    out: &mut Vec<u8>,
) -> Result<(), String> {
    match ins {
        InstrV2::Const { dst, ty, val } => {
            let masked = mask_val(*ty, *val);
            if ty.is_64() {
                emit_i64_const(masked, out);
            } else {
                emit_i32_const(masked as u32, out);
            }
            emit_local_set(plan.val_locals[*dst as usize], out);
        }
        InstrV2::Copy { dst, src } => {
            emit_local_get(plan.val_locals[*src as usize], out);
            emit_local_set(plan.val_locals[*dst as usize], out);
        }
        InstrV2::Binary {
            dst,
            op,
            op_ty,
            lhs,
            rhs,
        } => {
            let l_loc = plan.val_locals[*lhs as usize];
            let r_loc = plan.val_locals[*rhs as usize];
            let d_loc = plan.val_locals[*dst as usize];
            if op_ty.is_64() {
                emit_local_get(l_loc, out);
                emit_local_get(r_loc, out);
                out.push(i64_binop_byte(*op));
            } else if op_ty.bit_width() == 32 {
                emit_local_get(l_loc, out);
                emit_local_get(r_loc, out);
                out.push(i32_binop_byte(*op));
            } else {
                let width_bits = op_ty.bit_width();
                let mask = op_ty.mask() as u32;
                let shift_mask = op_ty.shift_mask();
                match op {
                    BinOpV2::Add | BinOpV2::Sub => {
                        emit_local_get(l_loc, out);
                        emit_local_get(r_loc, out);
                        out.push(i32_binop_byte(*op));
                        emit_i32_mask(mask, out);
                    }
                    BinOpV2::And
                    | BinOpV2::Or
                    | BinOpV2::Xor
                    | BinOpV2::Eq
                    | BinOpV2::Ne
                    | BinOpV2::LtU
                    | BinOpV2::LeU
                    | BinOpV2::GtU
                    | BinOpV2::GeU => {
                        emit_local_get(l_loc, out);
                        emit_local_get(r_loc, out);
                        out.push(i32_binop_byte(*op));
                    }
                    BinOpV2::Shl => {
                        emit_local_get(l_loc, out);
                        emit_local_get(r_loc, out);
                        emit_i32_mask(shift_mask, out);
                        out.push(OP_I32_SHL);
                        emit_i32_mask(mask, out);
                    }
                    BinOpV2::ShrU => {
                        emit_local_get(l_loc, out);
                        emit_local_get(r_loc, out);
                        emit_i32_mask(shift_mask, out);
                        out.push(OP_I32_SHR_U);
                    }
                    BinOpV2::ShrS => {
                        emit_local_get(l_loc, out);
                        emit_i32_sext(width_bits, out);
                        emit_local_get(r_loc, out);
                        emit_i32_mask(shift_mask, out);
                        out.push(OP_I32_SHR_S);
                        emit_i32_mask(mask, out);
                    }
                    BinOpV2::LtS | BinOpV2::LeS | BinOpV2::GtS | BinOpV2::GeS => {
                        emit_local_get(l_loc, out);
                        emit_i32_sext(width_bits, out);
                        emit_local_get(r_loc, out);
                        emit_i32_sext(width_bits, out);
                        out.push(i32_binop_byte(*op));
                    }
                }
            }
            emit_local_set(d_loc, out);
        }
        InstrV2::Cast {
            dst,
            op,
            src_ty,
            dst_ty,
            src,
        } => {
            emit_local_get(plan.val_locals[*src as usize], out);
            let sw = src_ty.bit_width();
            let dw = dst_ty.bit_width();
            match op {
                CastOp::Bitcast => {}
                CastOp::Trunc => {
                    if sw == 64 {
                        out.push(OP_I32_WRAP_I64);
                    }
                    if dw < 32 {
                        emit_i32_mask(dst_ty.mask() as u32, out);
                    }
                }
                CastOp::ZExt => {
                    if dw == 64 {
                        out.push(OP_I64_EXTEND_I32_U);
                    }
                }
                CastOp::SExt => {
                    if sw < 32 {
                        emit_i32_sext(sw, out);
                    }
                    if dw == 64 {
                        out.push(OP_I64_EXTEND_I32_S);
                    } else if dw < 32 {
                        emit_i32_mask(dst_ty.mask() as u32, out);
                    }
                }
            }
            emit_local_set(plan.val_locals[*dst as usize], out);
        }
        InstrV2::Load {
            dst,
            width,
            signed,
            dst_ty,
            addr,
        } => {
            emit_local_get(plan.val_locals[*addr as usize], out);
            let op_byte = if dst_ty.is_64() {
                match (width, signed) {
                    (MemWidth::Byte, false) => OP_I64_LOAD8_U,
                    (MemWidth::Byte, true) => OP_I64_LOAD8_S,
                    (MemWidth::Half, false) => OP_I64_LOAD16_U,
                    (MemWidth::Half, true) => OP_I64_LOAD16_S,
                    (MemWidth::Word, false) => OP_I64_LOAD32_U,
                    (MemWidth::Word, true) => OP_I64_LOAD32_S,
                    (MemWidth::DWord, _) => OP_I64_LOAD,
                }
            } else {
                match (width, signed) {
                    (MemWidth::Byte, false) => OP_I32_LOAD8_U,
                    (MemWidth::Byte, true) => OP_I32_LOAD8_S,
                    (MemWidth::Half, false) => OP_I32_LOAD16_U,
                    (MemWidth::Half, true) => OP_I32_LOAD16_S,
                    (MemWidth::Word, _) => OP_I32_LOAD,
                    (MemWidth::DWord, _) => return Err("cannot load DWord into <=32-bit dst".into()),
                }
            };
            out.push(op_byte);
            emit_memarg(*width, out);
            if *signed && !dst_ty.is_64() && dst_ty.bit_width() < 32 {
                emit_i32_mask(dst_ty.mask() as u32, out);
            }
            emit_local_set(plan.val_locals[*dst as usize], out);
        }
        InstrV2::Store { width, addr, val } => {
            emit_local_get(plan.val_locals[*addr as usize], out);
            emit_local_get(plan.val_locals[*val as usize], out);
            let val_is_64 = f.value_types[*val as usize].is_64();
            let op_byte = if val_is_64 {
                match width {
                    MemWidth::Byte => OP_I64_STORE8,
                    MemWidth::Half => OP_I64_STORE16,
                    MemWidth::Word => OP_I64_STORE32,
                    MemWidth::DWord => OP_I64_STORE,
                }
            } else {
                match width {
                    MemWidth::Byte => OP_I32_STORE8,
                    MemWidth::Half => OP_I32_STORE16,
                    MemWidth::Word => OP_I32_STORE,
                    MemWidth::DWord => return Err("cannot store DWord from <=32-bit val".into()),
                }
            };
            out.push(op_byte);
            emit_memarg(*width, out);
        }
        InstrV2::Call { dst, callee, args } => {
            for &a in args {
                emit_local_get(plan.val_locals[a as usize], out);
            }
            emit_call(*callee, out);
            emit_local_set(plan.val_locals[*dst as usize], out);
        }
    }
    Ok(())
}

fn emit_edge(
    f: &FunctionV2,
    plan: &WasmV2FuncPlan,
    target: u32,
    args: &[u32],
    br_depth: u32,
    out: &mut Vec<u8>,
) {
    let t_params = &f.blocks[target as usize].params;
    for &a in args {
        emit_local_get(plan.val_locals[a as usize], out);
    }
    for &p in t_params.iter().rev() {
        emit_local_set(plan.val_locals[p as usize], out);
    }
    emit_i32_const(target, out);
    emit_local_set(plan.pc_local, out);
    emit_br(br_depth, out);
}

fn emit_func_body(f: &FunctionV2, plan: &WasmV2FuncPlan, extra_locals: &[WasmV2ValType]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    emit_local_groups(extra_locals, &mut out);

    // 1. Canonical entry parameter masks for narrow integer types.
    for k in 0..(f.param_count as usize) {
        let pid = f.blocks[0].params[k] as usize;
        let ty = f.value_types[pid];
        if !ty.is_64() && ty.bit_width() < 32 {
            let loc = k as u32;
            emit_local_get(loc, &mut out);
            emit_i32_mask(ty.mask() as u32, &mut out);
            emit_local_set(loc, &mut out);
        }
    }

    // 2. Canonical structured CFG dispatcher.
    let num_blocks = f.blocks.len();
    out.push(OP_LOOP);
    out.push(WASM_BLOCKTYPE_EMPTY);
    for _ in 0..num_blocks {
        out.push(OP_BLOCK);
        out.push(WASM_BLOCKTYPE_EMPTY);
    }
    emit_local_get(plan.pc_local, &mut out);
    out.push(OP_BR_TABLE);
    encode_leb_u32(num_blocks as u32, &mut out);
    for i in 0..num_blocks {
        encode_leb_u32(i as u32, &mut out);
    }
    encode_leb_u32((num_blocks - 1) as u32, &mut out);

    // 3. Emit each basic block.
    for (k, blk) in f.blocks.iter().enumerate() {
        out.push(OP_END);
        for ins in &blk.instrs {
            emit_instr(f, plan, ins, &mut out)?;
        }
        match &blk.term {
            TermV2::Jump { target, args } => {
                let depth = (num_blocks - 1 - k) as u32;
                emit_edge(f, plan, *target, args, depth, &mut out);
            }
            TermV2::BrIf {
                cond,
                then_target,
                then_args,
                else_target,
                else_args,
            } => {
                let depth = (num_blocks - k) as u32;
                emit_local_get(plan.val_locals[*cond as usize], &mut out);
                if f.value_types[*cond as usize].is_64() {
                    emit_i64_const(0, &mut out);
                    out.push(OP_I64_NE);
                }
                out.push(OP_IF);
                out.push(WASM_BLOCKTYPE_EMPTY);
                emit_edge(f, plan, *then_target, then_args, depth, &mut out);
                out.push(OP_ELSE);
                emit_edge(f, plan, *else_target, else_args, depth, &mut out);
                out.push(OP_END);
            }
            TermV2::Return { val } => {
                emit_local_get(plan.val_locals[*val as usize], &mut out);
                out.push(OP_RETURN);
            }
            TermV2::Trap => {
                out.push(OP_UNREACHABLE);
            }
        }
    }

    // 4. Dispatcher footer.
    out.push(OP_UNREACHABLE);
    out.push(OP_END);
    out.push(OP_UNREACHABLE);
    out.push(OP_END);
    Ok(out)
}

/// Untrusted MiniIR v2 -> WebAssembly Core 1.0 MVP binary generator.
///
/// Output is strictly gated by `magnetite_v2_validator::validate_wasm_v2`.
pub fn codegen_wasm_v2(m: &ModuleV2) -> Result<(WasmV2Plan, Vec<u8>), String> {
    if !validate_v2_module(m) {
        return Err("invalid MiniIR v2 module".to_string());
    }
    let mut func_plans = Vec::with_capacity(m.functions.len());
    let mut func_extras = Vec::with_capacity(m.functions.len());
    for f in &m.functions {
        let (plan, extras) = build_func_plan(f)?;
        func_plans.push(plan);
        func_extras.push(extras);
    }

    let mut wasm = vec![
        WASM_MAGIC_0,
        WASM_MAGIC_1,
        WASM_MAGIC_2,
        WASM_MAGIC_3,
        WASM_VERSION_0,
        WASM_VERSION_1,
        WASM_VERSION_2,
        WASM_VERSION_3,
    ];

    // Type section (1)
    let mut type_sec = Vec::new();
    encode_leb_u32(m.functions.len() as u32, &mut type_sec);
    for f in &m.functions {
        type_sec.push(WASM_FUNCTYPE);
        encode_leb_u32(f.param_count, &mut type_sec);
        for &pid in &f.blocks[0].params {
            type_sec.push(val_type_byte(wasm_val_type(f.value_types[pid as usize])));
        }
        encode_leb_u32(1, &mut type_sec);
        type_sec.push(val_type_byte(wasm_val_type(f.ret_ty)));
    }
    emit_section(WASM_SECTION_TYPE, &type_sec, &mut wasm);

    // Function section (3)
    let mut func_sec = Vec::new();
    encode_leb_u32(m.functions.len() as u32, &mut func_sec);
    for i in 0..m.functions.len() {
        encode_leb_u32(i as u32, &mut func_sec);
    }
    emit_section(WASM_SECTION_FUNCTION, &func_sec, &mut wasm);

    // Memory section (5) — emitted only when mem_size > 0
    if m.mem_size > 0 {
        let pages = wasm_mem_pages(m.mem_size);
        let mut mem_sec = Vec::new();
        encode_leb_u32(1, &mut mem_sec);
        mem_sec.push(WASM_LIMITS_MIN_MAX);
        encode_leb_u32(pages, &mut mem_sec);
        encode_leb_u32(pages, &mut mem_sec);
        emit_section(WASM_SECTION_MEMORY, &mem_sec, &mut wasm);
    }

    // Export section (7)
    let mut exp_sec = Vec::new();
    if m.mem_size > 0 {
        encode_leb_u32(2, &mut exp_sec);
    } else {
        encode_leb_u32(1, &mut exp_sec);
    }
    encode_leb_u32(4, &mut exp_sec);
    exp_sec.extend_from_slice(b"main");
    exp_sec.push(WASM_EXPORT_FUNC);
    encode_leb_u32(m.entry_func, &mut exp_sec);
    if m.mem_size > 0 {
        encode_leb_u32(6, &mut exp_sec);
        exp_sec.extend_from_slice(b"memory");
        exp_sec.push(WASM_EXPORT_MEM);
        encode_leb_u32(0, &mut exp_sec);
    }
    emit_section(WASM_SECTION_EXPORT, &exp_sec, &mut wasm);

    // Code section (10)
    let mut code_sec = Vec::new();
    encode_leb_u32(m.functions.len() as u32, &mut code_sec);
    for (i, f) in m.functions.iter().enumerate() {
        let body = emit_func_body(f, &func_plans[i], &func_extras[i])?;
        encode_leb_u32(body.len() as u32, &mut code_sec);
        code_sec.extend_from_slice(&body);
    }
    emit_section(WASM_SECTION_CODE, &code_sec, &mut wasm);

    Ok((WasmV2Plan { funcs: func_plans }, wasm))
}
