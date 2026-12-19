//! Deterministic JSON artifact manifest emission and per-output Lean 4 proof
//! certificate generation for the MiniIR v2 two-gate translation-validated
//! AArch64 (`A64`) pipeline (`compile-aarch64-v2`).
//!
//! Note: Lean certificate theorem/namespace names match the planned
//! `Magnetite.AArch64.*` / `Magnetite.Proofs.AArch64V2*` modules and will be
//! aligned verbatim once `@aarch64-lean-refine` finalizes them.

use core::fmt::Write;
use magnetite_ir_v2::{
    BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy, MemWidth, ModuleV2, TermV2,
};
use magnetite_v2_opt::VerifiedAArch64V2Artifact;
use magnetite_v2_validator::{
    AArch64BlockPlan, AArch64BootImage, AArch64BootImageConfig, AArch64FuncPlan, AArch64Plan,
    AArch64ValLoc, OptBlockRule, OptCert, OptFuncCert,
};

use crate::cert_v2::encode_canonical_ir_v2;
use crate::sha256::sha256_hex;

/// Default 64-bit page-aligned memory-map configuration for standalone bootable
/// AArch64 (`A64`) flat images.
///
/// Layout:
/// - Flat image (`startup_stub ++ verified_text`): `[0x4000_0000, 0x4000_0000 + image_len)`
/// - Bounded call stack (`16 KiB`):                `[0x4000_C000, 0x4001_0000)` (`sp = 0x4001_0000`)
/// - Entry arguments block (`<= 64 B`):            `[0x4002_0000, 0x4002_0000 + 8 * arg_count)`
/// - Linear memory (when `mem_size > 0`):          `[0x4003_0000, 0x4003_0000 + mem_size)`
pub const DEFAULT_AARCH64_BOOT_IMAGE_CONFIG: AArch64BootImageConfig = AArch64BootImageConfig {
    image_base: 0x4000_0000,
    stack_top: 0x4001_0000,
    stack_budget: 0x4000,
    mem_base: 0x4003_0000,
    args_base: 0x4002_0000,
};

/// Exact Rust mirror of Lean's `staticPeakStack (planFrameWeight plan) orig entry_func`
/// for AArch64 plans. Returns `Some(peak_bytes)` iff the static call graph rooted at
/// `entry_func` is acyclic.
pub fn compute_aarch64_static_peak_stack(
    orig: &ModuleV2,
    plan: &AArch64Plan,
    entry_func: usize,
) -> Option<u32> {
    magnetite_v2_validator::aarch64_static_peak_stack_v2(orig, plan, entry_func)
}

/// Maximum frame size in bytes across all functions in an AArch64 plan.
pub fn compute_aarch64_max_frame_bytes(plan: &AArch64Plan) -> u32 {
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
/// Gate 2 AArch64 plan, static peak stack bound, and raw `.text` machine-code bytes.
pub fn render_aarch64_v2_manifest_json(
    artifact_name: &str,
    orig: &ModuleV2,
    art: &VerifiedAArch64V2Artifact,
    static_peak_stack: Option<u32>,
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
        .map(|fp| (fp.entry_idx as u64) * 4)
        .unwrap_or(0);
    let orig_ir_instrs: usize = orig
        .functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .map(|b| b.instrs.len())
        .sum();
    let opt_ir_instrs: usize = art
        .opt_module
        .functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .map(|b| b.instrs.len())
        .sum();

    let mut lines = vec![
        "{".to_string(),
        "  \"schema\": \"magnetite-aarch64-v2-artifact-manifest-v1\",".to_string(),
        format!("  \"artifact_name\": \"{}\",", json_escape(artifact_name)),
        format!("  \"entry_func\": {},", orig.entry_func),
        format!("  \"entry_name\": \"{}\",", json_escape(entry_name)),
        format!("  \"entry_pc_offset\": {entry_pc_offset},"),
        format!("  \"mini_ir_version\": {},", orig.version),
        format!("  \"feature_flags\": {},", orig.feature_flags),
        format!("  \"mem_size\": {},", orig.mem_size),
        "  \"isa_spec_revision\": \"Armv8-A A64 Base Integer Subset (AAPCS64, 16B sp, x18 reserved, x28 mem_base)\",".to_string(),
        "  \"verification_mode\": \"two-gate-translation-validation (Gate 1 validate_ir_opt + Gate 2 validate_aarch64_v2)\",".to_string(),
        format!("  \"input_ir_sha256\": \"{orig_sha256}\","),
        format!("  \"opt_ir_sha256\": \"{opt_sha256}\","),
        format!("  \"code_sha256\": \"{code_sha256}\","),
        format!("  \"code_byte_len\": {},", art.code_bytes.len()),
        format!("  \"instr_count\": {},", art.code_bytes.len() / 4),
        format!("  \"orig_ir_instrs\": {orig_ir_instrs},"),
        format!("  \"opt_ir_instrs\": {opt_ir_instrs},"),
    ];

    let max_frame = compute_aarch64_max_frame_bytes(&art.plan);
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

    lines.push("  \"functions\": [".to_string());
    for (idx, (f, fp)) in orig.functions.iter().zip(art.plan.funcs.iter()).enumerate() {
        let fname = core::str::from_utf8(&f.name).unwrap_or("");
        let saved: Vec<String> = fp.saved_regs.iter().map(|r| r.to_string()).collect();
        let comma = if idx + 1 < orig.functions.len() { "," } else { "" };
        lines.push(format!(
            "    {{ \"index\": {idx}, \"name\": \"{}\", \"entry_pc_offset\": {}, \"frame_bytes\": {}, \"spill_slots\": {}, \"saved_regs\": [{}] }}{comma}",
            json_escape(fname),
            (fp.entry_idx as u64) * 4,
            fp.frame_bytes,
            fp.spill_slots,
            saved.join(", ")
        ));
    }
    lines.push("  ],".to_string());
    lines.push(
        "  \"post_processing\": \"none (direct verified AArch64 A64 machine-code bytes)\""
            .to_string(),
    );
    lines.push("}".to_string());

    let mut out = lines.join("\n");
    out.push('\n');
    out
}

/// Deterministic JSON artifact manifest for a standalone bootable AArch64 flat image
/// (`startup_stub ++ verified_text`) emitted by `build_aarch64_v2_boot_image`.
pub fn render_aarch64_v2_boot_manifest_json(
    artifact_name: &str,
    orig: &ModuleV2,
    art: &VerifiedAArch64V2Artifact,
    cfg: AArch64BootImageConfig,
    boot_img: &AArch64BootImage,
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
    let code_base = cfg.image_base.wrapping_add(boot_img.stub_bytes_len as u64);
    let halt_pc = cfg.image_base.wrapping_add(boot_img.halt_offset as u64);
    let stack_lo = cfg.stack_top.wrapping_sub(cfg.stack_budget);

    let lines = vec![
        "{".to_string(),
        "  \"schema\": \"magnetite-aarch64-v2-boot-image-manifest-v1\",".to_string(),
        format!("  \"artifact_name\": \"{}\",", json_escape(artifact_name)),
        format!("  \"entry_func\": {},", orig.entry_func),
        format!("  \"entry_name\": \"{}\",", json_escape(entry_name)),
        format!("  \"mini_ir_version\": {},", orig.version),
        format!("  \"feature_flags\": {},", orig.feature_flags),
        format!("  \"mem_size\": {},", orig.mem_size),
        "  \"isa_spec_revision\": \"Armv8-A A64 Base Integer Subset (AAPCS64, 16B sp, x18 reserved, x28 mem_base)\",".to_string(),
        "  \"verification_mode\": \"bootable-flat-image (build_aarch64_v2_boot_image = startup_stub ++ Gate 1/Gate 2 verified .text)\",".to_string(),
        "  \"entry_args_abi\": \"fixed-memory-args-block (little-endian 64-bit slots at args_base)\",".to_string(),
        "  \"halt_convention\": \"b . (0x14000000) at halt_pc = image_base + halt_offset\",".to_string(),
        "  \"layout\": {".to_string(),
        format!("    \"image_base\": \"0x{:016x}\",", cfg.image_base),
        format!("    \"code_base\": \"0x{:016x}\",", code_base),
        format!("    \"halt_pc\": \"0x{:016x}\",", halt_pc),
        format!("    \"halt_offset\": {},", boot_img.halt_offset),
        format!("    \"stub_byte_len\": {},", boot_img.stub_bytes_len),
        format!("    \"code_byte_len\": {},", art.code_bytes.len()),
        format!("    \"image_byte_len\": {},", boot_img.image_bytes.len()),
        format!("    \"stack_top\": \"0x{:016x}\",", cfg.stack_top),
        format!("    \"stack_lo\": \"0x{:016x}\",", stack_lo),
        format!("    \"stack_budget\": {},", cfg.stack_budget),
        format!("    \"args_base\": \"0x{:016x}\",", cfg.args_base),
        format!("    \"arg_count\": {},", boot_img.arg_count),
        format!("    \"mem_base\": \"0x{:016x}\",", cfg.mem_base),
        format!("    \"mem_size\": {}", orig.mem_size),
        "  },".to_string(),
        format!("  \"input_ir_sha256\": \"{orig_sha256}\","),
        format!("  \"opt_ir_sha256\": \"{opt_sha256}\","),
        format!("  \"code_sha256\": \"{code_sha256}\","),
        format!("  \"boot_image_sha256\": \"{image_sha256}\","),
        "  \"stack_bound\": \"static (discharged inside verified config check)\",".to_string(),
        format!("  \"static_peak_stack_bytes\": {},", boot_img.static_peak_stack),
        "  \"post_processing\": \"none (flat image = startup_stub ++ verified .text verbatim; no linker or relocations)\"".to_string(),
        "}".to_string(),
    ];

    let mut out = lines.join("\n");
    out.push('\n');
    out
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

fn render_lean_instr_v2(ins: &InstrV2) -> String {
    match ins {
        InstrV2::Const { dst, ty, val } => format!(".const {dst} {} {val}", lean_int_ty(*ty)),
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

fn render_lean_aarch64_val_loc(loc: AArch64ValLoc) -> String {
    match loc {
        AArch64ValLoc::Reg64(r) => format!(".reg64 {r}"),
        AArch64ValLoc::Spill64(s) => format!(".spill64 {s}"),
    }
}

fn render_lean_aarch64_block_plan(bp: &AArch64BlockPlan, out: &mut String) {
    let plocs: Vec<String> = bp
        .param_locs
        .iter()
        .copied()
        .map(render_lean_aarch64_val_loc)
        .collect();
    let _ = write!(
        out,
        "        {{ startIdx := {}, endIdx := {}, brIdx := {}, elseStubIdx := {}, paramLocs := [{}] }}",
        bp.start_idx,
        bp.end_idx,
        bp.br_idx,
        bp.else_stub_idx,
        plocs.join(", ")
    );
}

fn render_lean_aarch64_func_plan(fp: &AArch64FuncPlan, out: &mut String) {
    let _ = writeln!(out, "    {{ entryIdx := {},", fp.entry_idx);
    let _ = writeln!(out, "      frameBytes := {},", fp.frame_bytes);
    let _ = writeln!(out, "      spillSlots := {},", fp.spill_slots);
    let _ = writeln!(out, "      savedRegs := {},", fmt_nat_list_u8(&fp.saved_regs));
    let _ = writeln!(out, "      blocks := [");
    for (i, bp) in fp.blocks.iter().enumerate() {
        render_lean_aarch64_block_plan(bp, out);
        if i + 1 < fp.blocks.len() {
            out.push(',');
        }
        out.push('\n');
    }
    let _ = write!(out, "      ] }}");
}

fn render_lean_aarch64_plan(def_name: &str, plan: &AArch64Plan, out: &mut String) {
    let _ = writeln!(out, "def {def_name} : AArch64Plan := {{");
    let _ = writeln!(out, "  funcs := [");
    for (i, fp) in plan.funcs.iter().enumerate() {
        render_lean_aarch64_func_plan(fp, out);
        if i + 1 < plan.funcs.len() {
            out.push(',');
        }
        out.push('\n');
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "}}");
}

fn render_lean_aarch64_boot_config(def_name: &str, cfg: AArch64BootImageConfig, out: &mut String) {
    let _ = writeln!(out, "def {def_name} : AArch64BootImageConfig := {{");
    let _ = writeln!(out, "  imageBase := 0x{:016X},", cfg.image_base);
    let _ = writeln!(out, "  stackTop := 0x{:016X},", cfg.stack_top);
    let _ = writeln!(out, "  stackBudget := 0x{:X},", cfg.stack_budget);
    let _ = writeln!(out, "  memBase := 0x{:016X},", cfg.mem_base);
    let _ = writeln!(out, "  argsBase := 0x{:016X}", cfg.args_base);
    let _ = writeln!(out, "}}");
}

/// Emit a standalone Lean 4 per-output proof certificate for an AArch64 (`A64`) `.text` artifact.
pub fn render_aarch64_v2_lean_certificate(
    namespace: &str,
    orig: &ModuleV2,
    art: &VerifiedAArch64V2Artifact,
    static_peak_stack: Option<u32>,
) -> String {
    let orig_sha256 = sha256_hex(&encode_canonical_ir_v2(orig));
    let opt_sha256 = sha256_hex(&encode_canonical_ir_v2(&art.opt_module));
    let code_sha256 = sha256_hex(&art.code_bytes);
    let code_list = fmt_byte_lines(&art.code_bytes);

    let entry_func = orig.entry_func as usize;
    let entry_idx = art.plan.funcs[entry_func].entry_idx;
    let peak_bytes = static_peak_stack.expect(
        "AArch64 per-output certificate emission requires an acyclic call graph (static_peak_stack = Some(_))",
    );

    let mut out = String::new();
    let _ = writeln!(out, "import Magnetite.Proofs.AxiomAudit");
    let _ = writeln!(out);
    let _ = writeln!(out, "/-!");
    let _ = writeln!(
        out,
        "# Per-Output MiniIR v2 AArch64 (`A64`) Artifact Proof Certificate"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Generated by `magnetite-cli compile-aarch64-v2` and bound to:"
    );
    let _ = writeln!(
        out,
        "- Input MiniIR v{} canonical SHA-256: `{orig_sha256}`",
        orig.version
    );
    let _ = writeln!(out, "- Gate 1 optimized IR SHA-256:        `{opt_sha256}`");
    let _ = writeln!(out, "- Emitted AArch64 `.text` SHA-256:    `{code_sha256}`");
    let _ = writeln!(
        out,
        "- Emitted AArch64 byte length:        {} bytes ({} instructions)",
        art.code_bytes.len(),
        art.code_bytes.len() / 4
    );
    let _ = writeln!(out, "- Entry function index:               {}", orig.entry_func);
    let _ = writeln!(out, "- Linear memory:                      {} bytes", orig.mem_size);
    match static_peak_stack {
        Some(peak) => {
            let _ = writeln!(out, "- Static peak stack bound:            {peak} bytes");
        }
        None => {
            let _ = writeln!(out, "- Static peak stack bound:            dynamic (recursive)");
        }
    }
    let _ = writeln!(
        out,
        "- Post-processing:                    none (direct verified AArch64 A64 bytes)"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Instantiates `v2_aarch64_concrete_artifact_correct` by pure kernel reduction (`rfl`) on"
    );
    let _ = writeln!(out, "`validateIrOpt` and `validateAArch64V2`.");
    let _ = writeln!(out, "-/");
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace {namespace}");
    let _ = writeln!(out);
    let _ = writeln!(out, "open Magnetite.MiniIRv2");
    let _ = writeln!(out, "open Magnetite.MiniIRv2.OptValidator");
    let _ = writeln!(out, "open Magnetite.AArch64.V2ValidatorSpec");
    let _ = writeln!(out, "open Magnetite.Proofs.AArch64V2EndToEnd");
    let _ = writeln!(out);
    render_lean_module_v2("certOrigModule", orig, &mut out);
    let _ = writeln!(out);
    render_lean_module_v2("certOptModule", &art.opt_module, &mut out);
    let _ = writeln!(out);
    render_lean_opt_cert("certOptCert", &art.opt_cert, &mut out);
    let _ = writeln!(out);
    render_lean_aarch64_plan("certAArch64Plan", &art.plan, &mut out);
    let _ = writeln!(out);
    let _ = writeln!(out, "def certArtifactBytes : List UInt8 := [{code_list}");
    let _ = writeln!(out, "]");
    let _ = writeln!(out);
    let _ = writeln!(out, "set_option maxRecDepth 16384 in");
    let _ = writeln!(out, "theorem cert_artifact_verified :");
    let _ = writeln!(
        out,
        "    AArch64V2BytesCorrect certOrigModule {} {} certArtifactBytes {} :=",
        orig.entry_func, entry_idx, peak_bytes
    );
    let _ = writeln!(out, "  v2_aarch64_concrete_artifact_correct");
    let _ = writeln!(
        out,
        "    certOrigModule certOptModule certOptCert certAArch64Plan certArtifactBytes"
    );
    let _ = writeln!(
        out,
        "    {} {} {}",
        orig.entry_func, entry_idx, peak_bytes
    );
    let _ = writeln!(out, "    rfl");
    let _ = writeln!(out, "    rfl");
    let _ = writeln!(out, "    rfl");
    let _ = writeln!(out, "    rfl");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "#eval Magnetite.Proofs.AxiomAudit.assertStandardAxioms [``cert_artifact_verified]"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "end {namespace}");
    out
}

/// Emit a standalone Lean 4 per-output proof certificate for a bootable AArch64 flat image.
pub fn render_aarch64_v2_boot_lean_certificate(
    namespace: &str,
    orig: &ModuleV2,
    art: &VerifiedAArch64V2Artifact,
    cfg: AArch64BootImageConfig,
    boot_img: &AArch64BootImage,
) -> String {
    let orig_sha256 = sha256_hex(&encode_canonical_ir_v2(orig));
    let opt_sha256 = sha256_hex(&encode_canonical_ir_v2(&art.opt_module));
    let code_sha256 = sha256_hex(&art.code_bytes);
    let image_sha256 = sha256_hex(&boot_img.image_bytes);
    let halt_pc = cfg.image_base.wrapping_add(boot_img.halt_offset as u64);
    let code_list = fmt_byte_lines(&art.code_bytes);
    let image_list = fmt_byte_lines(&boot_img.image_bytes);

    let mut out = String::new();
    let _ = writeln!(out, "import Magnetite.Proofs.AxiomAudit");
    let _ = writeln!(out);
    let _ = writeln!(out, "/-!");
    let _ = writeln!(
        out,
        "# Per-Output MiniIR v2 Bootable AArch64 (`A64`) Flat Image Proof Certificate"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Generated by `magnetite-cli compile-aarch64-v2` and bound to:"
    );
    let _ = writeln!(
        out,
        "- Input MiniIR v{} canonical SHA-256: `{orig_sha256}`",
        orig.version
    );
    let _ = writeln!(out, "- Gate 1 optimized IR SHA-256:        `{opt_sha256}`");
    let _ = writeln!(out, "- Verified AArch64 `.text` SHA-256:   `{code_sha256}`");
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
        "- Reset PC (`imageBase`) / `haltPc`:  `0x{:016x}` / `0x{:016x}` (offset {})",
        cfg.image_base, halt_pc, boot_img.halt_offset
    );
    let _ = writeln!(
        out,
        "- Post-processing:                    none (startup_stub ++ verified .text verbatim)"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Instantiates `v2_aarch64_concrete_boot_image_correct` by pure kernel reduction (`rfl`) on"
    );
    let _ = writeln!(out, "`buildAArch64V2BootImage`.");
    let _ = writeln!(out, "-/");
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace {namespace}");
    let _ = writeln!(out);
    let _ = writeln!(out, "open Magnetite.MiniIRv2");
    let _ = writeln!(out, "open Magnetite.MiniIRv2.OptValidator");
    let _ = writeln!(out, "open Magnetite.AArch64.V2ValidatorSpec");
    let _ = writeln!(out, "open Magnetite.AArch64.V2BootImageSpec");
    let _ = writeln!(out, "open Magnetite.Proofs.AArch64V2BootImage");
    let _ = writeln!(out, "open Magnetite.Proofs.AArch64V2BootEndToEnd");
    let _ = writeln!(out);
    render_lean_module_v2("certOrigModule", orig, &mut out);
    let _ = writeln!(out);
    render_lean_module_v2("certOptModule", &art.opt_module, &mut out);
    let _ = writeln!(out);
    render_lean_opt_cert("certOptCert", &art.opt_cert, &mut out);
    let _ = writeln!(out);
    render_lean_aarch64_plan("certAArch64Plan", &art.plan, &mut out);
    let _ = writeln!(out);
    render_lean_aarch64_boot_config("certBootConfig", cfg, &mut out);
    let _ = writeln!(out);
    let _ = writeln!(out, "def certCodeBytes : List UInt8 := [{code_list}");
    let _ = writeln!(out, "]");
    let _ = writeln!(out);
    let _ = writeln!(out, "def certBootImageBytes : List UInt8 := [{image_list}");
    let _ = writeln!(out, "]");
    let _ = writeln!(out);
    let _ = writeln!(out, "def certBootImage : AArch64BootImage := {{");
    let _ = writeln!(out, "  imageBytes := certBootImageBytes,");
    let _ = writeln!(out, "  stubBytesLen := {},", boot_img.stub_bytes_len);
    let _ = writeln!(out, "  haltOffset := {},", boot_img.halt_offset);
    let _ = writeln!(out, "  staticPeakStack := {},", boot_img.static_peak_stack);
    let _ = writeln!(out, "  argCount := {}", boot_img.arg_count);
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "set_option maxRecDepth 16384 in");
    let _ = writeln!(out, "theorem cert_boot_image_verified :");
    let _ = writeln!(
        out,
        "    AArch64V2BootImageCorrect certOrigModule certBootConfig certBootImage.imageBytes certBootImage.haltOffset :="
    );
    let _ = writeln!(out, "  v2_aarch64_concrete_boot_image_correct");
    let _ = writeln!(
        out,
        "    certOrigModule certOptModule certOptCert certAArch64Plan certCodeBytes certBootConfig certBootImage"
    );
    let _ = writeln!(out, "    rfl");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "#eval Magnetite.Proofs.AxiomAudit.assertStandardAxioms [``cert_boot_image_verified]"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "end {namespace}");
    out
}
