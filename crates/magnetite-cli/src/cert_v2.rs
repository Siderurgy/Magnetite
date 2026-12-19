//! Deterministic canonical `MiniIR v2` hashing, static peak call-stack computation,
//! JSON artifact manifest emission, and per-output Lean 4 proof certificate generation
//! for the MiniIR v2 two-gate translation-validated RV32I pipeline.

use core::fmt::Write;
use magnetite_ir_v2::{
    encode_module_v2, BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy, MemWidth, ModuleV2,
    TermV2,
};
use magnetite_v2_opt::VerifiedRv32iV2Artifact;
use magnetite_v2_validator::{
    extract_rv32i_v2_boot_branch_trace, extract_rv32i_v2_branch_trace, BootImage, BootImageConfig,
    OptBlockRule, OptCert, OptFuncCert, Rv32iBlockPlan, Rv32iBootBranchTraceEntry,
    Rv32iBootBranchTraceKind, Rv32iBranchTraceEntry, Rv32iBranchTraceKind, Rv32iFuncPlan,
    Rv32iPlan, ValLoc,
};

use crate::sha256::sha256_hex;

/// Default Sail-compatible memory-map configuration for standalone bootable RV32I flat images.
///
/// Layout in the standard RV32I RAM region starting at `0x8000_0000`:
/// - Flat image (`startup_stub ++ verified_text`): `[0x8000_0000, 0x8000_0000 + image_len)`
/// - Bounded call stack (`4 KiB`): `[0x8000_7000, 0x8000_8000)` (`sp = 0x8000_8000`)
/// - Entry arguments block (`<= 32 B`): `[0x8000_9000, 0x8000_9000 + 4 * arg_words)`
/// - Linear memory (when `mem_size > 0`): `[0x8000_A000, 0x8000_A000 + mem_size)`
pub const DEFAULT_BOOT_IMAGE_CONFIG: BootImageConfig = BootImageConfig {
    image_base: 0x8000_0000,
    stack_top: 0x8000_8000,
    stack_budget: 0x1000,
    mem_base: 0x8000_A000,
    args_base: 0x8000_9000,
};

/// Canonical deterministic binary encoding of a `MiniIR v2` module using the Lean-verified
/// wire codec (`magnetite_ir_v2::encode_module_v2`), ensuring manifest `input_ir_sha256`
/// matches `--in-ir` / `--dump-ir` `.mni2` wire files byte-for-byte.
pub fn encode_canonical_ir_v2(module: &ModuleV2) -> Vec<u8> {
    encode_module_v2(module)
}

/// Exact Rust mirror of Lean's `staticPeakStack (planFrameWeight plan) orig entry_func`.
/// Returns `Some(peak_bytes)` iff the static call graph rooted at `entry_func` is acyclic.
pub fn compute_static_peak_stack(orig: &ModuleV2, plan: &Rv32iPlan, entry_func: usize) -> Option<u32> {
    fn aux(orig: &ModuleV2, plan: &Rv32iPlan, limit: usize, fi: usize) -> Option<u32> {
        if limit == 0 {
            return None;
        }
        let f = orig.functions.get(fi)?;
        let frame = plan.funcs.get(fi).map(|fp| fp.frame_bytes).unwrap_or(0);
        let mut sub_max = 0u32;
        for b in &f.blocks {
            for ins in &b.instrs {
                if let InstrV2::Call { callee, .. } = ins {
                    let sub = aux(orig, plan, limit - 1, *callee as usize)?;
                    if sub > sub_max {
                        sub_max = sub;
                    }
                }
            }
        }
        frame.checked_add(sub_max)
    }
    aux(orig, plan, orig.functions.len(), entry_func)
}

/// Exact Rust mirror of Lean's `planMaxFrameBytes plan`.
pub fn compute_max_frame_bytes(plan: &Rv32iPlan) -> u32 {
    plan.funcs
        .iter()
        .map(|fp| fp.frame_bytes)
        .max()
        .unwrap_or(0)
}

/// Escape a string for embedding in a JSON string literal.
fn json_escape(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

/// Deterministic JSON artifact manifest tying input `MiniIR v2`, Gate 1 optimized IR,
/// Gate 2 RV32I plan, static peak stack bound, raw `.text` bytes, and optional ELF32 wrapper.
pub fn render_rv32i_v2_manifest_json(
    artifact_name: &str,
    orig: &ModuleV2,
    art: &VerifiedRv32iV2Artifact,
    static_peak_stack: Option<u32>,
    elf_bytes: Option<&[u8]>,
) -> String {
    let orig_sha256 = sha256_hex(&encode_canonical_ir_v2(orig));
    let opt_sha256 = sha256_hex(&encode_canonical_ir_v2(&art.opt_module));
    let code_sha256 = sha256_hex(&art.code_bytes);
    let entry_func = orig.entry_func as usize;
    let entry_name = orig
        .functions
        .get(entry_func)
        .and_then(|f| core::str::from_utf8(&f.name).ok())
        .unwrap_or("");
    let entry_pc_offset = art
        .plan
        .funcs
        .get(entry_func)
        .map(|fp| fp.entry_idx * 4)
        .unwrap_or(0);

    let mut lines = vec![
        "{".to_string(),
        "  \"schema\": \"magnetite-rv32i-v2-artifact-manifest-v1\",".to_string(),
        format!("  \"artifact_name\": \"{}\",", json_escape(artifact_name)),
        format!("  \"entry_func\": {},", orig.entry_func),
        format!("  \"entry_name\": \"{}\",", json_escape(entry_name)),
        format!("  \"entry_pc_offset\": {entry_pc_offset},"),
        format!("  \"mini_ir_version\": {},", orig.version),
        format!("  \"mem_size\": {},", orig.mem_size),
        "  \"isa_spec_revision\": \"RISC-V Unprivileged ISA Specification v20191213 (RV32I Base Integer ISA, ILP32 ABI)\",".to_string(),
        "  \"verification_mode\": \"two-gate-translation-validation (Gate 1 validate_ir_opt + Gate 2 validate_rv32i_v2)\",".to_string(),
        format!("  \"input_ir_sha256\": \"{orig_sha256}\","),
        format!("  \"opt_ir_sha256\": \"{opt_sha256}\","),
        format!("  \"code_sha256\": \"{code_sha256}\","),
        format!("  \"code_byte_len\": {},", art.code_bytes.len()),
        format!("  \"instr_count\": {},", art.stats.rv32i_instrs),
        format!("  \"orig_ir_instrs\": {},", art.stats.orig_ir_instrs),
        format!("  \"opt_ir_instrs\": {},", art.stats.opt_ir_instrs),
    ];

    let max_frame = compute_max_frame_bytes(&art.plan);
    match static_peak_stack {
        Some(peak) => {
            lines.push("  \"stack_bound\": \"static\",".to_string());
            lines.push(format!("  \"static_peak_stack_bytes\": {peak},"));
            lines.push(format!("  \"max_frame_bytes\": {max_frame},"));
        }
        None => {
            lines.push(format!(
                "  \"stack_bound\": \"call-depth × {max_frame} bytes\","
            ));
            lines.push("  \"static_peak_stack_bytes\": null,".to_string());
            lines.push(format!("  \"max_frame_bytes\": {max_frame},"));
        }
    }

    if let Some(elf) = elf_bytes {
        let elf_sha256 = sha256_hex(elf);
        lines.push("  \"elf_type\": \"ET_REL (linkable RV32I ELF32 relocatable object exporting all function symbols; requires caller/startup harness)\",".to_string());
        lines.push(format!("  \"elf_sha256\": \"{elf_sha256}\","));
        lines.push(format!("  \"elf_byte_len\": {},", elf.len()));
    }

    lines.push("  \"functions\": [".to_string());
    for (idx, (f, fp)) in orig.functions.iter().zip(art.plan.funcs.iter()).enumerate() {
        let fname = core::str::from_utf8(&f.name).unwrap_or("");
        let saved: Vec<String> = fp.saved_regs.iter().map(|r| r.to_string()).collect();
        let comma = if idx + 1 < orig.functions.len() { "," } else { "" };
        lines.push(format!(
            "    {{ \"index\": {idx}, \"name\": \"{}\", \"entry_pc_offset\": {}, \"frame_bytes\": {}, \"spill_slots\": {}, \"saved_regs\": [{}] }}{comma}",
            json_escape(fname),
            fp.entry_idx * 4,
            fp.frame_bytes,
            fp.spill_slots,
            saved.join(", ")
        ));
    }
    lines.push("  ],".to_string());

    let branch_trace = extract_rv32i_v2_branch_trace(
        orig,
        &art.opt_module,
        &art.opt_cert,
        &art.plan,
        &art.code_bytes,
    )
    .expect("verified v2 artifact must produce verified branch trace");
    if branch_trace.is_empty() {
        lines.push("  \"branch_trace\": [],".to_string());
    } else {
        lines.push("  \"branch_trace\": [".to_string());
        for (idx, e) in branch_trace.iter().enumerate() {
            let comma = if idx + 1 < branch_trace.len() { "," } else { "" };
            lines.push(format!("    {}{comma}", render_json_branch_trace_entry(e)));
        }
        lines.push("  ],".to_string());
    }

    lines.push(
        "  \"post_processing\": \"none (direct verified RV32I machine-code bytes; ELF wrapper carries verbatim .text)\""
            .to_string(),
    );
    lines.push("}".to_string());

    let mut out = lines.join("\n");
    out.push('\n');
    out
}

fn render_json_branch_trace_entry(e: &Rv32iBranchTraceEntry) -> String {
    match e.kind {
        Rv32iBranchTraceKind::Emitted {
            opt_block,
            branch_pc_offset,
            is_bne,
            cond_reg,
            then_edge_pc_offset,
            else_edge_pc_offset,
            then_block_pc_offset,
            else_block_pc_offset,
        } => {
            let opcode = if is_bne { "bne" } else { "beq" };
            format!(
                "{{ \"func_idx\": {}, \"orig_block\": {}, \"kind\": \"emitted\", \"opt_block\": {opt_block}, \"branch_pc_offset\": {branch_pc_offset}, \"opcode\": \"{opcode}\", \"cond_reg\": {cond_reg}, \"then_edge_pc_offset\": {then_edge_pc_offset}, \"else_edge_pc_offset\": {else_edge_pc_offset}, \"then_block_pc_offset\": {then_block_pc_offset}, \"else_block_pc_offset\": {else_block_pc_offset} }}",
                e.func_idx, e.orig_block
            )
        }
        Rv32iBranchTraceKind::ConstantFolded { taken } => format!(
            "{{ \"func_idx\": {}, \"orig_block\": {}, \"kind\": \"constant_folded\", \"taken\": {taken} }}",
            e.func_idx, e.orig_block
        ),
        Rv32iBranchTraceKind::SameTargetFolded => format!(
            "{{ \"func_idx\": {}, \"orig_block\": {}, \"kind\": \"same_target_folded\" }}",
            e.func_idx, e.orig_block
        ),
        Rv32iBranchTraceKind::JumpThreaded => format!(
            "{{ \"func_idx\": {}, \"orig_block\": {}, \"kind\": \"jump_threaded\" }}",
            e.func_idx, e.orig_block
        ),
        Rv32iBranchTraceKind::DeadBlock => format!(
            "{{ \"func_idx\": {}, \"orig_block\": {}, \"kind\": \"dead_block\" }}",
            e.func_idx, e.orig_block
        ),
    }
}

fn render_json_boot_branch_trace_entry(e: &Rv32iBootBranchTraceEntry) -> String {
    match e.kind {
        Rv32iBootBranchTraceKind::Emitted {
            opt_block,
            branch_pc_offset,
            branch_pc,
            is_bne,
            cond_reg,
            then_edge_pc,
            else_edge_pc,
            then_block_pc,
            else_block_pc,
        } => {
            let opcode = if is_bne { "bne" } else { "beq" };
            format!(
                "{{ \"func_idx\": {}, \"orig_block\": {}, \"kind\": \"emitted\", \"opt_block\": {opt_block}, \"branch_pc_offset\": {branch_pc_offset}, \"branch_pc\": \"0x{branch_pc:08x}\", \"opcode\": \"{opcode}\", \"cond_reg\": {cond_reg}, \"then_edge_pc\": \"0x{then_edge_pc:08x}\", \"else_edge_pc\": \"0x{else_edge_pc:08x}\", \"then_block_pc\": \"0x{then_block_pc:08x}\", \"else_block_pc\": \"0x{else_block_pc:08x}\" }}",
                e.func_idx, e.orig_block
            )
        }
        Rv32iBootBranchTraceKind::ConstantFolded { taken } => format!(
            "{{ \"func_idx\": {}, \"orig_block\": {}, \"kind\": \"constant_folded\", \"taken\": {taken} }}",
            e.func_idx, e.orig_block
        ),
        Rv32iBootBranchTraceKind::SameTargetFolded => format!(
            "{{ \"func_idx\": {}, \"orig_block\": {}, \"kind\": \"same_target_folded\" }}",
            e.func_idx, e.orig_block
        ),
        Rv32iBootBranchTraceKind::JumpThreaded => format!(
            "{{ \"func_idx\": {}, \"orig_block\": {}, \"kind\": \"jump_threaded\" }}",
            e.func_idx, e.orig_block
        ),
        Rv32iBootBranchTraceKind::DeadBlock => format!(
            "{{ \"func_idx\": {}, \"orig_block\": {}, \"kind\": \"dead_block\" }}",
            e.func_idx, e.orig_block
        ),
    }
}

fn lean_int_ty(ty: IntTy) -> &'static str {
    match ty {
        IntTy::U8 => ".u8",
        IntTy::I8 => ".i8",
        IntTy::U16 => ".u16",
        IntTy::I16 => ".i16",
        IntTy::U32 => ".u32",
        IntTy::I32 => ".i32",
        IntTy::U64 => ".u64",
        IntTy::I64 => ".i64",
    }
}

fn lean_binop_v2(op: BinOpV2) -> &'static str {
    match op {
        BinOpV2::Add => ".add",
        BinOpV2::Sub => ".sub",
        BinOpV2::And => ".and",
        BinOpV2::Or => ".or",
        BinOpV2::Xor => ".xor",
        BinOpV2::Shl => ".shl",
        BinOpV2::ShrU => ".shrU",
        BinOpV2::ShrS => ".shrS",
        BinOpV2::Eq => ".eq",
        BinOpV2::Ne => ".ne",
        BinOpV2::LtU => ".ltU",
        BinOpV2::LeU => ".leU",
        BinOpV2::GtU => ".gtU",
        BinOpV2::GeU => ".geU",
        BinOpV2::LtS => ".ltS",
        BinOpV2::LeS => ".leS",
        BinOpV2::GtS => ".gtS",
        BinOpV2::GeS => ".geS",
    }
}

fn lean_cast_op(op: CastOp) -> &'static str {
    match op {
        CastOp::ZExt => ".zext",
        CastOp::SExt => ".sext",
        CastOp::Trunc => ".trunc",
        CastOp::Bitcast => ".bitcast",
    }
}

fn lean_mem_width(w: MemWidth) -> &'static str {
    match w {
        MemWidth::Byte => ".byte",
        MemWidth::Half => ".half",
        MemWidth::Word => ".word",
        MemWidth::DWord => ".dword",
    }
}

fn fmt_nat_list_u32(xs: &[u32]) -> String {
    let parts: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_nat_list_u8(xs: &[u8]) -> String {
    let parts: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_u8_hex_list(xs: &[u8]) -> String {
    let parts: Vec<String> = xs.iter().map(|x| format!("0x{x:02X}")).collect();
    format!("[{}]", parts.join(", "))
}

fn render_lean_instr_v2(ins: &InstrV2) -> String {
    match ins {
        InstrV2::Const { dst, ty, val } => {
            format!(".const {dst} {} {val}", lean_int_ty(*ty))
        }
        InstrV2::Copy { dst, src } => format!(".copy {dst} {src}"),
        InstrV2::Binary {
            dst,
            op,
            op_ty,
            lhs,
            rhs,
        } => format!(
            ".binary {dst} {} {} {lhs} {rhs}",
            lean_binop_v2(*op),
            lean_int_ty(*op_ty)
        ),
        InstrV2::Cast {
            dst,
            op,
            src_ty,
            dst_ty,
            src,
        } => format!(
            ".cast {dst} {} {} {} {src}",
            lean_cast_op(*op),
            lean_int_ty(*src_ty),
            lean_int_ty(*dst_ty)
        ),
        InstrV2::Load {
            dst,
            width,
            signed,
            dst_ty,
            addr,
        } => format!(
            ".load {dst} {} {signed} {} {addr}",
            lean_mem_width(*width),
            lean_int_ty(*dst_ty)
        ),
        InstrV2::Store { width, addr, val } => {
            format!(".store {} {addr} {val}", lean_mem_width(*width))
        }
        InstrV2::Call { dst, callee, args } => {
            format!(".call {dst} {callee} {}", fmt_nat_list_u32(args))
        }
    }
}

fn render_lean_term_v2(term: &TermV2) -> String {
    match term {
        TermV2::Jump { target, args } => format!(".jump {target} {}", fmt_nat_list_u32(args)),
        TermV2::BrIf {
            cond,
            then_target,
            then_args,
            else_target,
            else_args,
        } => format!(
            ".brIf {cond} {then_target} {} {else_target} {}",
            fmt_nat_list_u32(then_args),
            fmt_nat_list_u32(else_args)
        ),
        TermV2::Return { val } => format!(".ret {val}"),
        // Trap IR is rejected by Gate 1 before certificate emission, so this rendering only
        // has to stay in step with the `MiniIRv2` spec's `trap` constructor.
        TermV2::Trap => ".trap".to_string(),
    }
}

fn render_lean_block_v2(b: &BlockV2, out: &mut String) {
    let _ = writeln!(out, "      {{ params := {},", fmt_nat_list_u32(&b.params));
    if b.instrs.is_empty() {
        let _ = writeln!(out, "        instrs := [],");
    } else {
        let _ = writeln!(out, "        instrs := [");
        for (i, ins) in b.instrs.iter().enumerate() {
            let comma = if i + 1 < b.instrs.len() { "," } else { "" };
            let _ = writeln!(out, "          {}{comma}", render_lean_instr_v2(ins));
        }
        let _ = writeln!(out, "        ],");
    }
    let _ = write!(out, "        term := {} }}", render_lean_term_v2(&b.term));
}

fn render_lean_function_v2(f: &FunctionV2, out: &mut String) {
    let vt: Vec<&str> = f.value_types.iter().map(|t| lean_int_ty(*t)).collect();
    let _ = writeln!(out, "    {{ «name» := {},", fmt_u8_hex_list(&f.name));
    let _ = writeln!(out, "      valueTypes := [{}],", vt.join(", "));
    let _ = writeln!(out, "      paramCount := {},", f.param_count);
    let _ = writeln!(out, "      retTy := {},", lean_int_ty(f.ret_ty));
    let _ = writeln!(out, "      blocks := [");
    for (i, b) in f.blocks.iter().enumerate() {
        render_lean_block_v2(b, out);
        if i + 1 < f.blocks.len() {
            out.push(',');
        }
        out.push('\n');
    }
    let _ = write!(out, "      ] }}");
}

fn render_lean_module_v2(def_name: &str, m: &ModuleV2, out: &mut String) {
    let _ = writeln!(out, "def {def_name} : ModuleV2 := {{");
    let _ = writeln!(out, "  version := {},", m.version);
    let _ = writeln!(out, "  featureFlags := {},", m.feature_flags);
    let _ = writeln!(out, "  memSize := {},", m.mem_size);
    let _ = writeln!(out, "  entryFunc := {},", m.entry_func);
    let _ = writeln!(out, "  functions := [");
    for (i, f) in m.functions.iter().enumerate() {
        render_lean_function_v2(f, out);
        if i + 1 < m.functions.len() {
            out.push(',');
        }
        out.push('\n');
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "}}");
}

fn render_lean_val_loc(loc: ValLoc) -> String {
    match loc {
        ValLoc::Reg32(r) => format!(".reg32 {r}"),
        ValLoc::Spill32(s) => format!(".spill32 {s}"),
        ValLoc::Reg64(rlo, rhi) => format!(".reg64 {rlo} {rhi}"),
        ValLoc::Spill64(s) => format!(".spill64 {s}"),
    }
}

fn render_lean_block_plan(bp: &Rv32iBlockPlan, out: &mut String) {
    let locs: Vec<String> = bp.param_locs.iter().map(|&l| render_lean_val_loc(l)).collect();
    let _ = write!(
        out,
        "      {{ startIdx := {}, endIdx := {}, brIdx := {}, elseStubIdx := {}, paramLocs := [{}] }}",
        bp.start_idx,
        bp.end_idx,
        bp.br_idx,
        bp.else_stub_idx,
        locs.join(", ")
    );
}

fn render_lean_func_plan(fp: &Rv32iFuncPlan, out: &mut String) {
    let _ = writeln!(out, "    {{ entryIdx := {},", fp.entry_idx);
    let _ = writeln!(out, "      frameBytes := {},", fp.frame_bytes);
    let _ = writeln!(out, "      spillSlots := {},", fp.spill_slots);
    let _ = writeln!(out, "      savedRegs := {},", fmt_nat_list_u8(&fp.saved_regs));
    let _ = writeln!(out, "      blocks := [");
    for (i, bp) in fp.blocks.iter().enumerate() {
        render_lean_block_plan(bp, out);
        if i + 1 < fp.blocks.len() {
            out.push(',');
        }
        out.push('\n');
    }
    let _ = write!(out, "      ] }}");
}

fn render_lean_plan(def_name: &str, plan: &Rv32iPlan, out: &mut String) {
    let _ = writeln!(out, "def {def_name} : Rv32iPlan := {{");
    let _ = writeln!(out, "  funcs := [");
    for (i, fp) in plan.funcs.iter().enumerate() {
        render_lean_func_plan(fp, out);
        if i + 1 < plan.funcs.len() {
            out.push(',');
        }
        out.push('\n');
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "}}");
}

fn render_lean_opt_block_rule(rule: &OptBlockRule) -> String {
    match rule {
        OptBlockRule::Dead => ".dead".to_string(),
        OptBlockRule::FoldedTrampoline => ".foldedTrampoline".to_string(),
        OptBlockRule::Live {
            opt_block,
            edge1_hops,
            edge2_hops,
        } => format!(
            ".live {opt_block} {} {}",
            fmt_nat_list_u32(edge1_hops),
            fmt_nat_list_u32(edge2_hops)
        ),
    }
}

fn render_lean_opt_func_cert(fc: &OptFuncCert, out: &mut String) {
    let rules: Vec<String> = fc.blocks.iter().map(render_lean_opt_block_rule).collect();
    let _ = write!(out, "    {{ blocks := [{}] }}", rules.join(", "));
}

fn render_lean_opt_cert(def_name: &str, cert: &OptCert, out: &mut String) {
    let _ = writeln!(out, "def {def_name} : OptCert := {{");
    let _ = writeln!(out, "  funcs := [");
    for (i, fc) in cert.funcs.iter().enumerate() {
        render_lean_opt_func_cert(fc, out);
        if i + 1 < cert.funcs.len() {
            out.push(',');
        }
        out.push('\n');
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "}}");
}

fn render_lean_branch_trace(
    def_name: &str,
    entries: &[Rv32iBranchTraceEntry],
    out: &mut String,
) {
    if entries.is_empty() {
        let _ = writeln!(out, "def {def_name} : List Rv32iBranchTraceEntry := []");
        return;
    }
    let _ = writeln!(out, "def {def_name} : List Rv32iBranchTraceEntry := [");
    for (i, e) in entries.iter().enumerate() {
        let comma = if i + 1 < entries.len() { "," } else { "" };
        let kind_str = match e.kind {
            Rv32iBranchTraceKind::Emitted {
                opt_block,
                branch_pc_offset,
                is_bne,
                cond_reg,
                then_edge_pc_offset,
                else_edge_pc_offset,
                then_block_pc_offset,
                else_block_pc_offset,
            } => format!(
                ".emitted {opt_block} {branch_pc_offset} {is_bne} {cond_reg} {then_edge_pc_offset} {else_edge_pc_offset} {then_block_pc_offset} {else_block_pc_offset}"
            ),
            Rv32iBranchTraceKind::ConstantFolded { taken } => format!(".constantFolded {taken}"),
            Rv32iBranchTraceKind::SameTargetFolded => ".sameTargetFolded".to_string(),
            Rv32iBranchTraceKind::JumpThreaded => ".jumpThreaded".to_string(),
            Rv32iBranchTraceKind::DeadBlock => ".deadBlock".to_string(),
        };
        let _ = writeln!(
            out,
            "  {{ funcIdx := {}, origBlock := {}, kind := {kind_str} }}{comma}",
            e.func_idx, e.orig_block
        );
    }
    let _ = writeln!(out, "]");
}

fn render_lean_boot_branch_trace(
    def_name: &str,
    entries: &[Rv32iBootBranchTraceEntry],
    out: &mut String,
) {
    if entries.is_empty() {
        let _ = writeln!(out, "def {def_name} : List Rv32iBootBranchTraceEntry := []");
        return;
    }
    let _ = writeln!(out, "def {def_name} : List Rv32iBootBranchTraceEntry := [");
    for (i, e) in entries.iter().enumerate() {
        let comma = if i + 1 < entries.len() { "," } else { "" };
        let kind_str = match e.kind {
            Rv32iBootBranchTraceKind::Emitted {
                opt_block,
                branch_pc_offset,
                branch_pc,
                is_bne,
                cond_reg,
                then_edge_pc,
                else_edge_pc,
                then_block_pc,
                else_block_pc,
            } => format!(
                ".emitted {opt_block} {branch_pc_offset} 0x{branch_pc:08X} {is_bne} {cond_reg} 0x{then_edge_pc:08X} 0x{else_edge_pc:08X} 0x{then_block_pc:08X} 0x{else_block_pc:08X}"
            ),
            Rv32iBootBranchTraceKind::ConstantFolded { taken } => {
                format!(".constantFolded {taken}")
            }
            Rv32iBootBranchTraceKind::SameTargetFolded => ".sameTargetFolded".to_string(),
            Rv32iBootBranchTraceKind::JumpThreaded => ".jumpThreaded".to_string(),
            Rv32iBootBranchTraceKind::DeadBlock => ".deadBlock".to_string(),
        };
        let _ = writeln!(
            out,
            "  {{ funcIdx := {}, origBlock := {}, kind := {kind_str} }}{comma}",
            e.func_idx, e.orig_block
        );
    }
    let _ = writeln!(out, "]");
}

/// Emit a standalone Lean 4 per-output proof certificate for a `MiniIR v2` artifact:
/// - Acyclic call graph (`static_peak_stack = Some(peak)`): instantiates
///   `v2_concrete_artifact_correct` with a static peak stack bound (`staticPeakStack`).
/// - Recursive call graph (`static_peak_stack = None`): instantiates
///   `v2_concrete_recursive_artifact_correct` with a conditional call-depth bound
///   (`evalModuleV2CallDepth * maxFrameBytes ≤ stackBudget`, dischargeable from fuel via
///   `evalModuleV2CallDepth_le_fuel`).
pub fn render_rv32i_v2_lean_certificate(
    namespace: &str,
    orig: &ModuleV2,
    art: &VerifiedRv32iV2Artifact,
    static_peak_stack: Option<u32>,
) -> String {
    let orig_sha256 = sha256_hex(&encode_canonical_ir_v2(orig));
    let opt_sha256 = sha256_hex(&encode_canonical_ir_v2(&art.opt_module));
    let code_sha256 = sha256_hex(&art.code_bytes);
    let entry_func = orig.entry_func as usize;
    let entry_idx = art.plan.funcs[entry_func].entry_idx;
    let max_frame_bytes = compute_max_frame_bytes(&art.plan);

    let mut code_list = String::new();
    for (i, b) in art.code_bytes.iter().enumerate() {
        if i > 0 {
            code_list.push(',');
        }
        code_list.push_str(if i % 12 == 0 { "\n  " } else { " " });
        let _ = write!(&mut code_list, "0x{b:02X}");
    }

    let branch_trace = extract_rv32i_v2_branch_trace(
        orig,
        &art.opt_module,
        &art.opt_cert,
        &art.plan,
        &art.code_bytes,
    )
    .expect("verified v2 artifact must produce verified branch trace");

    let mut out = String::new();
    let _ = writeln!(out, "import Magnetite.Proofs.AxiomAudit");
    let _ = writeln!(out);
    let _ = writeln!(out, "/-!");
    let _ = writeln!(out, "# Per-Output MiniIR v2 RV32I Artifact Proof Certificate");
    let _ = writeln!(out);
    let _ = writeln!(out, "Generated by `magnetite-cli compile-rv32i-v2` and bound to:");
    let _ = writeln!(
        out,
        "- Input MiniIR v{} canonical SHA-256: `{orig_sha256}`",
        orig.version
    );
    let _ = writeln!(out, "- Gate 1 optimized IR SHA-256:        `{opt_sha256}`");
    let _ = writeln!(out, "- Emitted RV32I `.text` SHA-256:      `{code_sha256}`");
    let _ = writeln!(
        out,
        "- Emitted RV32I `.text` byte length:  {} bytes ({} instructions)",
        art.code_bytes.len(),
        art.stats.rv32i_instrs
    );
    let _ = writeln!(
        out,
        "- Entry function index / PC offset:   {} / {} bytes",
        entry_func,
        entry_idx * 4
    );
    match static_peak_stack {
        Some(peak) => {
            let _ = writeln!(
                out,
                "- Stack bound:                        static ({peak} bytes peak active call stack; acyclic call graph)"
            );
        }
        None => {
            let _ = writeln!(
                out,
                "- Stack bound:                        conditional (call-depth × {max_frame_bytes} bytes; recursive call graph)"
            );
        }
    }
    let _ = writeln!(
        out,
        "- Post-processing:                    none (direct verified RV32I bytes)"
    );
    let _ = writeln!(out);
    match static_peak_stack {
        Some(_) => {
            let _ = writeln!(
                out,
                "Instantiates `v2_concrete_artifact_correct` by pure kernel reduction (`rfl`) on"
            );
            let _ = writeln!(
                out,
                "`validateIrOpt`, `validateRv32iV2`, entry offset, and `staticPeakStack`."
            );
        }
        None => {
            let _ = writeln!(
                out,
                "Instantiates `v2_concrete_recursive_artifact_correct` by pure kernel reduction (`rfl`)"
            );
            let _ = writeln!(
                out,
                "on `validateIrOpt`, `validateRv32iV2`, entry offset, and `planMaxFrameBytes`."
            );
            let _ = writeln!(
                out,
                "Because the call graph is recursive, the stack guarantee is conditional on"
            );
            let _ = writeln!(
                out,
                "`evalModuleV2CallDepth orig fi args initMem fuel * certMaxFrameBytes ≤ stackBudget`"
            );
            let _ = writeln!(
                out,
                "(dischargeable from a fuel bound via `evalModuleV2CallDepth_le_fuel`), not a static bound."
            );
        }
    }
    let _ = writeln!(
        out,
        "Both translation validators run directly inside the Lean 4 kernel and are rechecked"
    );
    let _ = writeln!(
        out,
        "by `lean4lean` on the rendered terms `certOrigModule` and `certArtifactBytes`, so"
    );
    let _ = writeln!(
        out,
        "the untrusted optimizer, Rust validator binary, and Charon/Aeneas drop out of the"
    );
    let _ = writeln!(
        out,
        "per-artifact proof (trusting `cert_v2.rs` to faithfully print the Rust `ModuleV2`"
    );
    let _ = writeln!(
        out,
        "and raw `.bin` bytes into these Lean definitions; ELF symbol tables are outside the theorem)."
    );
    let _ = writeln!(out, "-/");
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace {namespace}");
    let _ = writeln!(out);
    let _ = writeln!(out, "open Magnetite.MiniIRv2");
    let _ = writeln!(out, "open Magnetite.MiniIRv2.OptValidator");
    let _ = writeln!(out, "open Magnetite.Rv32i.V2ValidatorSpec");
    let _ = writeln!(out, "open Magnetite.Rv32i.V2BranchTraceSpec");
    let _ = writeln!(out, "open Magnetite.Proofs.Rv32iV2EndToEnd");
    let _ = writeln!(out, "open Magnetite.Proofs.Rv32iV2BranchTrace");
    let _ = writeln!(out);
    render_lean_module_v2("certOrigModule", orig, &mut out);
    let _ = writeln!(out);
    render_lean_module_v2("certOptModule", &art.opt_module, &mut out);
    let _ = writeln!(out);
    render_lean_opt_cert("certOptCert", &art.opt_cert, &mut out);
    let _ = writeln!(out);
    render_lean_plan("certPlan", &art.plan, &mut out);
    let _ = writeln!(out);
    let _ = writeln!(out, "def certArtifactBytes : List UInt8 := [{code_list}");
    let _ = writeln!(out, "]");
    let _ = writeln!(out);
    render_lean_branch_trace("certBranchTrace", &branch_trace, &mut out);
    let _ = writeln!(out);
    let _ = writeln!(out, "def certEntryFunc : Nat := {entry_func}");
    let _ = writeln!(out, "def certEntryIdx : Nat := {entry_idx}");
    match static_peak_stack {
        Some(peak) => {
            let _ = writeln!(out, "def certStaticPeakStack : Nat := {peak}");
            let _ = writeln!(out);
            let _ = writeln!(out, "set_option maxRecDepth 16384 in");
            let _ = writeln!(out, "theorem cert_artifact_verified :");
            let _ = writeln!(
                out,
                "    Rv32iV2BytesCorrect certOrigModule certEntryFunc certEntryIdx certArtifactBytes certStaticPeakStack :="
            );
            let _ = writeln!(out, "  v2_concrete_artifact_correct");
            let _ = writeln!(
                out,
                "    certOrigModule certOptModule certOptCert certPlan certArtifactBytes"
            );
            let _ = writeln!(
                out,
                "    certEntryFunc certEntryIdx certStaticPeakStack"
            );
            let _ = writeln!(out, "    rfl");
            let _ = writeln!(out, "    rfl");
            let _ = writeln!(out, "    rfl");
            let _ = writeln!(out, "    rfl");
        }
        None => {
            let _ = writeln!(out, "def certMaxFrameBytes : Nat := {max_frame_bytes}");
            let _ = writeln!(out);
            let _ = writeln!(out, "set_option maxRecDepth 16384 in");
            let _ = writeln!(out, "theorem cert_artifact_verified :");
            let _ = writeln!(
                out,
                "    Rv32iV2RecursiveBytesCorrect certOrigModule certEntryFunc certEntryIdx certArtifactBytes certMaxFrameBytes :="
            );
            let _ = writeln!(out, "  v2_concrete_recursive_artifact_correct");
            let _ = writeln!(
                out,
                "    certOrigModule certOptModule certOptCert certPlan certArtifactBytes"
            );
            let _ = writeln!(
                out,
                "    certEntryFunc certEntryIdx certMaxFrameBytes"
            );
            let _ = writeln!(out, "    rfl");
            let _ = writeln!(out, "    rfl");
            let _ = writeln!(out, "    rfl");
            let _ = writeln!(out, "    rfl");
        }
    }
    let _ = writeln!(out);
    let _ = writeln!(out, "set_option maxRecDepth 16384 in");
    let _ = writeln!(out, "theorem cert_branch_trace_verified :");
    let _ = writeln!(
        out,
        "    (∀ e ∈ certBranchTrace, Rv32iBranchTraceEntrySound certOrigModule certOptModule certOptCert certPlan certArtifactBytes e) ∧"
    );
    let _ = writeln!(
        out,
        "    (∀ fi bi origF origB c tt ta et ea,"
    );
    let _ = writeln!(
        out,
        "      certOrigModule.functions[fi]? = some origF →"
    );
    let _ = writeln!(
        out,
        "      origF.blocks[bi]? = some origB →"
    );
    let _ = writeln!(
        out,
        "      origB.term = .brIf c tt ta et ea →"
    );
    let _ = writeln!(
        out,
        "      ∃ e ∈ certBranchTrace, e.funcIdx = fi ∧ e.origBlock = bi) ∧"
    );
    let _ = writeln!(
        out,
        "    (∀ (i j : Nat) (e1 e2 : Rv32iBranchTraceEntry), i < j → certBranchTrace[i]? = some e1 → certBranchTrace[j]? = some e2 →"
    );
    let _ = writeln!(
        out,
        "      e1.funcIdx < e2.funcIdx ∨ (e1.funcIdx = e2.funcIdx ∧ e1.origBlock < e2.origBlock)) :="
    );
    let _ = writeln!(out, "  v2_concrete_branch_trace_verified");
    let _ = writeln!(
        out,
        "    certOrigModule certOptModule certOptCert certPlan certArtifactBytes certBranchTrace"
    );
    let _ = writeln!(out, "    rfl");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "#eval Magnetite.Proofs.AxiomAudit.assertStandardAxioms [``cert_artifact_verified, ``cert_branch_trace_verified]"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "end {namespace}");
    out
}

/// Deterministic JSON manifest for a standalone bootable RV32I flat image
/// (`startup_stub ++ verified_text`) emitted by the verified builder `build_rv32i_v2_boot_image`.
pub fn render_rv32i_v2_boot_manifest_json(
    artifact_name: &str,
    orig: &ModuleV2,
    art: &VerifiedRv32iV2Artifact,
    cfg: BootImageConfig,
    boot_img: &BootImage,
) -> String {
    let orig_sha256 = sha256_hex(&encode_canonical_ir_v2(orig));
    let opt_sha256 = sha256_hex(&encode_canonical_ir_v2(&art.opt_module));
    let code_sha256 = sha256_hex(&art.code_bytes);
    let image_sha256 = sha256_hex(&boot_img.image_bytes);
    let entry_func = orig.entry_func as usize;
    let entry_name = orig
        .functions
        .get(entry_func)
        .and_then(|f| core::str::from_utf8(&f.name).ok())
        .unwrap_or("");
    let code_base = cfg.image_base.wrapping_add(boot_img.stub_bytes_len);
    let halt_pc = cfg.image_base.wrapping_add(boot_img.halt_offset);
    let stack_lo = cfg.stack_top.wrapping_sub(cfg.stack_budget);

    let mut lines = vec![
        "{".to_string(),
        "  \"schema\": \"magnetite-rv32i-v2-boot-image-manifest-v1\",".to_string(),
        format!("  \"artifact_name\": \"{}\",", json_escape(artifact_name)),
        format!("  \"entry_func\": {},", orig.entry_func),
        format!("  \"entry_name\": \"{}\",", json_escape(entry_name)),
        format!("  \"mini_ir_version\": {},", orig.version),
        format!("  \"mem_size\": {},", orig.mem_size),
        "  \"isa_spec_revision\": \"RISC-V Unprivileged ISA Specification v20191213 (RV32I Base Integer ISA, ILP32 ABI)\",".to_string(),
        "  \"verification_mode\": \"bootable-flat-image (build_rv32i_v2_boot_image = startup_stub ++ Gate 1/Gate 2 verified .text)\",".to_string(),
        "  \"entry_args_abi\": \"fixed-memory-args-block (little-endian 32-bit flattened ILP32 words at args_base)\",".to_string(),
        "  \"halt_convention\": \"jal x0, 0 (0x0000006F) at halt_pc = image_base + halt_offset\",".to_string(),
        "  \"layout\": {".to_string(),
        format!("    \"image_base\": \"0x{:08x}\",", cfg.image_base),
        format!("    \"code_base\": \"0x{:08x}\",", code_base),
        format!("    \"halt_pc\": \"0x{:08x}\",", halt_pc),
        format!("    \"halt_offset\": {},", boot_img.halt_offset),
        format!("    \"stub_byte_len\": {},", boot_img.stub_bytes_len),
        format!("    \"code_byte_len\": {},", art.code_bytes.len()),
        format!("    \"image_byte_len\": {},", boot_img.image_bytes.len()),
        format!("    \"stack_top\": \"0x{:08x}\",", cfg.stack_top),
        format!("    \"stack_lo\": \"0x{:08x}\",", stack_lo),
        format!("    \"stack_budget\": {},", cfg.stack_budget),
        format!("    \"args_base\": \"0x{:08x}\",", cfg.args_base),
        format!("    \"arg_words\": {},", boot_img.arg_words),
        format!("    \"mem_base\": \"0x{:08x}\",", cfg.mem_base),
        format!("    \"mem_size\": {}", orig.mem_size),
        "  },".to_string(),
        format!("  \"input_ir_sha256\": \"{orig_sha256}\","),
        format!("  \"opt_ir_sha256\": \"{opt_sha256}\","),
        format!("  \"code_sha256\": \"{code_sha256}\","),
        format!("  \"boot_image_sha256\": \"{image_sha256}\","),
        "  \"stack_bound\": \"static (discharged inside verified config check)\",".to_string(),
        format!("  \"static_peak_stack_bytes\": {},", boot_img.static_peak_stack),
    ];

    let boot_trace = extract_rv32i_v2_boot_branch_trace(
        orig,
        &art.opt_module,
        &art.opt_cert,
        &art.plan,
        &art.code_bytes,
        cfg,
    )
    .expect("verified boot image must produce verified boot branch trace");
    if boot_trace.is_empty() {
        lines.push("  \"branch_trace\": [],".to_string());
    } else {
        lines.push("  \"branch_trace\": [".to_string());
        for (idx, e) in boot_trace.iter().enumerate() {
            let comma = if idx + 1 < boot_trace.len() { "," } else { "" };
            lines.push(format!("    {}{comma}", render_json_boot_branch_trace_entry(e)));
        }
        lines.push("  ],".to_string());
    }
    lines.push(
        "  \"post_processing\": \"none (flat image = startup_stub ++ verified .text verbatim; no linker or relocations)\"".to_string(),
    );
    lines.push("}".to_string());

    let mut out = lines.join("\n");
    out.push('\n');
    out
}

fn fmt_byte_lines(bytes: &[u8]) -> String {
    let mut s = String::new();
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(if i % 12 == 0 { "\n  " } else { " " });
        let _ = write!(&mut s, "0x{b:02X}");
    }
    s
}

/// Emit a standalone Lean 4 per-output proof certificate for a bootable RV32I flat image.
///
/// Instantiates `v2_concrete_boot_image_correct` purely via Lean kernel reduction (`rfl`) on
/// `buildRv32iV2BootImage`, yielding `Rv32iV2BootImageCorrect` directly from reset
/// (`st0.pc = certBootConfig.imageBase`, arbitrary reset registers) to `haltPc`.
pub fn render_rv32i_v2_boot_lean_certificate(
    namespace: &str,
    orig: &ModuleV2,
    art: &VerifiedRv32iV2Artifact,
    cfg: BootImageConfig,
    boot_img: &BootImage,
) -> String {
    let orig_sha256 = sha256_hex(&encode_canonical_ir_v2(orig));
    let opt_sha256 = sha256_hex(&encode_canonical_ir_v2(&art.opt_module));
    let code_sha256 = sha256_hex(&art.code_bytes);
    let image_sha256 = sha256_hex(&boot_img.image_bytes);
    let halt_pc = cfg.image_base.wrapping_add(boot_img.halt_offset);

    let code_list = fmt_byte_lines(&art.code_bytes);
    let image_list = fmt_byte_lines(&boot_img.image_bytes);
    let boot_trace = extract_rv32i_v2_boot_branch_trace(
        orig,
        &art.opt_module,
        &art.opt_cert,
        &art.plan,
        &art.code_bytes,
        cfg,
    )
    .expect("verified boot image must produce verified boot branch trace");

    let mut out = String::new();
    let _ = writeln!(out, "import Magnetite.Proofs.AxiomAudit");
    let _ = writeln!(out);
    let _ = writeln!(out, "/-!");
    let _ = writeln!(
        out,
        "# Per-Output MiniIR v2 Bootable RV32I Flat Image Proof Certificate"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Generated by `magnetite-cli compile-rv32i-v2` and bound to:"
    );
    let _ = writeln!(
        out,
        "- Input MiniIR v{} canonical SHA-256: `{orig_sha256}`",
        orig.version
    );
    let _ = writeln!(out, "- Gate 1 optimized IR SHA-256:        `{opt_sha256}`");
    let _ = writeln!(out, "- Verified RV32I `.text` SHA-256:     `{code_sha256}`");
    let _ = writeln!(out, "- Bootable flat image SHA-256:        `{image_sha256}`");
    let _ = writeln!(
        out,
        "- Flat image length / stub / `.text`: {} / {} / {} bytes",
        boot_img.image_bytes.len(),
        boot_img.stub_bytes_len,
        art.code_bytes.len()
    );
    let _ = writeln!(
        out,
        "- Reset PC (`imageBase`) / `haltPc`:  `0x{:08x}` / `0x{:08x}` (offset {})",
        cfg.image_base, halt_pc, boot_img.halt_offset
    );
    let _ = writeln!(
        out,
        "- Stack `[stackTop - budget, top)`:   `[0x{:08x}, 0x{:08x})` (static peak = {} bytes <= {} budget)",
        cfg.stack_top.wrapping_sub(cfg.stack_budget),
        cfg.stack_top,
        boot_img.static_peak_stack,
        cfg.stack_budget
    );
    let _ = writeln!(
        out,
        "- Entry args block (`argsBase`):      `0x{:08x}` ({} 32-bit words)",
        cfg.args_base, boot_img.arg_words
    );
    let _ = writeln!(
        out,
        "- Linear memory (`memBase`):          `0x{:08x}` ({} bytes)",
        cfg.mem_base, orig.mem_size
    );
    let _ = writeln!(
        out,
        "- Post-processing:                    none (`startup_stub ++ code_bytes` verbatim)"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Instantiates `v2_concrete_boot_image_correct` by pure kernel reduction (`rfl`) on"
    );
    let _ = writeln!(
        out,
        "`buildRv32iV2BootImage` (covering Gate 1, Gate 2, static peak-stack check, config"
    );
    let _ = writeln!(
        out,
        "alignment/disjointness checks, and exact startup-stub emission). Trusting `cert_v2.rs`"
    );
    let _ = writeln!(
        out,
        "to faithfully render `certOrigModule`, `certBootConfig`, and `certImageBytes`, the"
    );
    let _ = writeln!(
        out,
        "Lean 4 kernel and `lean4lean` directly verify reset-to-halt correctness on the final"
    );
    let _ = writeln!(
        out,
        "flat image bytes (hardware reset sequencing, loader, and anything before `pc = imageBase`"
    );
    let _ = writeln!(out, "remain outside the theorem).");
    let _ = writeln!(out, "-/");
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace {namespace}");
    let _ = writeln!(out);
    let _ = writeln!(out, "open Magnetite.MiniIRv2");
    let _ = writeln!(out, "open Magnetite.MiniIRv2.OptValidator");
    let _ = writeln!(out, "open Magnetite.Rv32i.V2ValidatorSpec");
    let _ = writeln!(out, "open Magnetite.Rv32i.V2BootImageSpec");
    let _ = writeln!(out, "open Magnetite.Rv32i.V2BranchTraceSpec");
    let _ = writeln!(out, "open Magnetite.Proofs.Rv32iV2BootImage");
    let _ = writeln!(out, "open Magnetite.Proofs.Rv32iV2BootEndToEnd");
    let _ = writeln!(out, "open Magnetite.Proofs.Rv32iV2BranchTrace");
    let _ = writeln!(out);
    render_lean_module_v2("certOrigModule", orig, &mut out);
    let _ = writeln!(out);
    render_lean_module_v2("certOptModule", &art.opt_module, &mut out);
    let _ = writeln!(out);
    render_lean_opt_cert("certOptCert", &art.opt_cert, &mut out);
    let _ = writeln!(out);
    render_lean_plan("certPlan", &art.plan, &mut out);
    let _ = writeln!(out);
    let _ = writeln!(out, "def certCodeBytes : List UInt8 := [{code_list}");
    let _ = writeln!(out, "]");
    let _ = writeln!(out);
    let _ = writeln!(out, "def certBootConfig : BootImageConfig := {{");
    let _ = writeln!(out, "  imageBase := 0x{:08X},", cfg.image_base);
    let _ = writeln!(out, "  stackTop := 0x{:08X},", cfg.stack_top);
    let _ = writeln!(out, "  stackBudget := 0x{:08X},", cfg.stack_budget);
    let _ = writeln!(out, "  memBase := 0x{:08X},", cfg.mem_base);
    let _ = writeln!(out, "  argsBase := 0x{:08X}", cfg.args_base);
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "def certImageBytes : List UInt8 := [{image_list}");
    let _ = writeln!(out, "]");
    let _ = writeln!(out);
    let _ = writeln!(out, "def certHaltOffset : Nat := {}", boot_img.halt_offset);
    let _ = writeln!(out);
    let _ = writeln!(out, "def certBootImage : BootImage := {{");
    let _ = writeln!(out, "  imageBytes := certImageBytes,");
    let _ = writeln!(out, "  stubBytesLen := {},", boot_img.stub_bytes_len);
    let _ = writeln!(out, "  haltOffset := certHaltOffset,");
    let _ = writeln!(out, "  staticPeakStack := {},", boot_img.static_peak_stack);
    let _ = writeln!(out, "  argWords := {}", boot_img.arg_words);
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    render_lean_boot_branch_trace("certBootBranchTrace", &boot_trace, &mut out);
    let _ = writeln!(out);
    let _ = writeln!(out, "set_option maxRecDepth 16384 in");
    let _ = writeln!(out, "theorem cert_boot_image_verified :");
    let _ = writeln!(
        out,
        "    Rv32iV2BootImageCorrect certOrigModule certBootConfig certImageBytes certHaltOffset :="
    );
    let _ = writeln!(out, "  v2_concrete_boot_image_correct");
    let _ = writeln!(
        out,
        "    certOrigModule certOptModule certOptCert certPlan certCodeBytes"
    );
    let _ = writeln!(out, "    certBootConfig certBootImage");
    let _ = writeln!(out, "    rfl");
    let _ = writeln!(out);
    let _ = writeln!(out, "set_option maxRecDepth 16384 in");
    let _ = writeln!(out, "theorem cert_boot_branch_trace_verified :");
    let _ = writeln!(
        out,
        "    (∀ e ∈ certBootBranchTrace, Rv32iBootBranchTraceEntrySound certOrigModule certOptModule certOptCert certPlan certCodeBytes certBootConfig certBootImage e) ∧"
    );
    let _ = writeln!(
        out,
        "    (∀ fi bi origF origB c tt ta et ea,"
    );
    let _ = writeln!(
        out,
        "      certOrigModule.functions[fi]? = some origF →"
    );
    let _ = writeln!(
        out,
        "      origF.blocks[bi]? = some origB →"
    );
    let _ = writeln!(
        out,
        "      origB.term = .brIf c tt ta et ea →"
    );
    let _ = writeln!(
        out,
        "      ∃ e ∈ certBootBranchTrace, e.funcIdx = fi ∧ e.origBlock = bi) ∧"
    );
    let _ = writeln!(
        out,
        "    (∀ (i j : Nat) (e1 e2 : Rv32iBootBranchTraceEntry), i < j → certBootBranchTrace[i]? = some e1 → certBootBranchTrace[j]? = some e2 →"
    );
    let _ = writeln!(
        out,
        "      e1.funcIdx < e2.funcIdx ∨ (e1.funcIdx = e2.funcIdx ∧ e1.origBlock < e2.origBlock)) :="
    );
    let _ = writeln!(out, "  v2_concrete_boot_branch_trace_verified");
    let _ = writeln!(
        out,
        "    certOrigModule certOptModule certOptCert certPlan certCodeBytes certBootConfig certBootImage certBootBranchTrace"
    );
    let _ = writeln!(out, "    rfl");
    let _ = writeln!(out, "    rfl");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "#eval Magnetite.Proofs.AxiomAudit.assertStandardAxioms [``cert_boot_image_verified, ``cert_boot_branch_trace_verified]"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "end {namespace}");
    out
}
