//! Deterministic JSON artifact manifest emission and per-output Lean 4 proof
//! certificate generation for the MiniIR v2 two-gate translation-validated
//! WebAssembly Core 1.0 MVP pipeline (`compile-wasm-v2`).

use core::fmt::Write;
use magnetite_ir_v2::{
    BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy, MemWidth, ModuleV2, TermV2,
};
use magnetite_v2_opt::VerifiedWasmV2Artifact;
use magnetite_v2_validator::{wasm_mem_pages, OptBlockRule, OptCert, OptFuncCert, WasmV2FuncPlan, WasmV2Plan};

use crate::cert_v2::encode_canonical_ir_v2;
use crate::sha256::sha256_hex;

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
/// Gate 2 WebAssembly Core 1.0 plan, and raw `.wasm` binary bytes.
pub fn render_wasm_v2_manifest_json(
    artifact_name: &str,
    orig: &ModuleV2,
    art: &VerifiedWasmV2Artifact,
) -> String {
    let orig_sha256 = sha256_hex(&encode_canonical_ir_v2(orig));
    let opt_sha256 = sha256_hex(&encode_canonical_ir_v2(&art.opt_module));
    let wasm_sha256 = sha256_hex(&art.wasm_bytes);
    let entry_func = orig.entry_func as usize;
    let entry_name = orig
        .functions
        .get(entry_func)
        .and_then(|f| core::str::from_utf8(&f.name).ok())
        .unwrap_or("");
    let mem_pages = wasm_mem_pages(orig.mem_size);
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
        "  \"schema\": \"magnetite-wasm-v2-artifact-manifest-v1\",".to_string(),
        format!("  \"artifact_name\": \"{}\",", json_escape(artifact_name)),
        format!("  \"entry_func\": {},", orig.entry_func),
        format!("  \"entry_name\": \"{}\",", json_escape(entry_name)),
        "  \"wasm_export_name\": \"main\",".to_string(),
        format!("  \"mini_ir_version\": {},", orig.version),
        format!("  \"feature_flags\": {},", orig.feature_flags),
        format!("  \"mem_size\": {},", orig.mem_size),
        format!("  \"mem_pages\": {mem_pages},"),
        format!(
            "  \"memory_export\": {},",
            if orig.mem_size > 0 { "\"memory\"" } else { "null" }
        ),
        "  \"wasm_profile\": \"WebAssembly Core 1.0 MVP (strictly zero imports/tables/globals/start/elem/data/post-1.0 proposals)\",".to_string(),
        "  \"verification_mode\": \"two-gate-translation-validation (Gate 1 validate_ir_opt + Gate 2 validate_wasm_v2)\",".to_string(),
        format!("  \"input_ir_sha256\": \"{orig_sha256}\","),
        format!("  \"opt_ir_sha256\": \"{opt_sha256}\","),
        format!("  \"wasm_sha256\": \"{wasm_sha256}\","),
        format!("  \"wasm_byte_len\": {},", art.wasm_bytes.len()),
        format!("  \"orig_ir_instrs\": {orig_ir_instrs},"),
        format!("  \"opt_ir_instrs\": {opt_ir_instrs},"),
        "  \"functions\": [".to_string(),
    ];

    for (idx, (f, fp)) in orig.functions.iter().zip(art.plan.funcs.iter()).enumerate() {
        let fname = core::str::from_utf8(&f.name).unwrap_or("");
        let comma = if idx + 1 < orig.functions.len() { "," } else { "" };
        lines.push(format!(
            "    {{ \"index\": {idx}, \"name\": \"{}\", \"val_local_count\": {}, \"pc_local\": {} }}{comma}",
            json_escape(fname),
            fp.val_locals.len(),
            fp.pc_local
        ));
    }

    lines.push("  ],".to_string());
    lines.push(
        "  \"post_processing\": \"none (direct verified WebAssembly Core 1.0 MVP bytes)\""
            .to_string(),
    );
    lines.push("}".to_string());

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

fn render_lean_wasm_func_plan(fp: &WasmV2FuncPlan, out: &mut String) {
    let _ = write!(
        out,
        "    {{ valLocals := {}, pcLocal := {} }}",
        fmt_nat_list_u32(&fp.val_locals),
        fp.pc_local
    );
}

fn render_lean_wasm_plan(def_name: &str, plan: &WasmV2Plan, out: &mut String) {
    let _ = writeln!(out, "def {def_name} : WasmV2Plan := {{");
    let _ = writeln!(out, "  funcs := [");
    for (i, fp) in plan.funcs.iter().enumerate() {
        render_lean_wasm_func_plan(fp, out);
        if i + 1 < plan.funcs.len() {
            out.push(',');
        }
        out.push('\n');
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "}}");
}

/// Emit a standalone Lean 4 per-output proof certificate for a WebAssembly Core 1.0 v2 artifact.
///
/// Instantiates `v2_wasm_concrete_artifact_correct` by pure kernel reduction (`rfl`) on
/// `validateIrOpt` and `validateWasmV2` directly over the rendered `certArtifactBytes`.
pub fn render_wasm_v2_lean_certificate(
    namespace: &str,
    orig: &ModuleV2,
    art: &VerifiedWasmV2Artifact,
) -> String {
    let orig_sha256 = sha256_hex(&encode_canonical_ir_v2(orig));
    let opt_sha256 = sha256_hex(&encode_canonical_ir_v2(&art.opt_module));
    let wasm_sha256 = sha256_hex(&art.wasm_bytes);
    let mem_pages = wasm_mem_pages(orig.mem_size);
    let wasm_list = fmt_byte_lines(&art.wasm_bytes);

    let mut out = String::new();
    let _ = writeln!(out, "import Magnetite.Proofs.AxiomAudit");
    let _ = writeln!(out);
    let _ = writeln!(out, "/-!");
    let _ = writeln!(
        out,
        "# Per-Output MiniIR v2 WebAssembly Core 1.0 Artifact Proof Certificate"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Generated by `magnetite-cli compile-wasm-v2` and bound to:"
    );
    let _ = writeln!(
        out,
        "- Input MiniIR v{} canonical SHA-256: `{orig_sha256}`",
        orig.version
    );
    let _ = writeln!(out, "- Gate 1 optimized IR SHA-256:        `{opt_sha256}`");
    let _ = writeln!(out, "- Emitted `.wasm` SHA-256:            `{wasm_sha256}`");
    let _ = writeln!(
        out,
        "- Emitted `.wasm` byte length:        {} bytes",
        art.wasm_bytes.len()
    );
    let _ = writeln!(
        out,
        "- Entry function index / export:      {} / `\"main\"`",
        orig.entry_func
    );
    let _ = writeln!(
        out,
        "- Linear memory:                      {} bytes ({mem_pages} × 64 KiB pages)",
        orig.mem_size
    );
    let _ = writeln!(
        out,
        "- Post-processing:                    none (direct verified WebAssembly Core 1.0 MVP bytes)"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Instantiates `v2_wasm_concrete_artifact_correct` by pure kernel reduction (`rfl`) on"
    );
    let _ = writeln!(
        out,
        "`validateIrOpt` and `validateWasmV2`. Both translation validators run directly inside"
    );
    let _ = writeln!(
        out,
        "the Lean 4 kernel and are rechecked by `lean4lean` on `certOrigModule` and"
    );
    let _ = writeln!(
        out,
        "`certArtifactBytes`, so the untrusted optimizer, Rust validator binary, and"
    );
    let _ = writeln!(
        out,
        "Charon/Aeneas drop out of the per-artifact proof (trusting `cert_wasm_v2.rs` to"
    );
    let _ = writeln!(
        out,
        "faithfully render the Rust `ModuleV2` and raw `.wasm` bytes into these definitions)."
    );
    let _ = writeln!(out, "-/");
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace {namespace}");
    let _ = writeln!(out);
    let _ = writeln!(out, "open Magnetite.MiniIRv2");
    let _ = writeln!(out, "open Magnetite.MiniIRv2.OptValidator");
    let _ = writeln!(out, "open Magnetite.WasmV2.ValidatorSpec");
    let _ = writeln!(out, "open Magnetite.Proofs.WasmV2EndToEnd");
    let _ = writeln!(out);
    render_lean_module_v2("certOrigModule", orig, &mut out);
    let _ = writeln!(out);
    render_lean_module_v2("certOptModule", &art.opt_module, &mut out);
    let _ = writeln!(out);
    render_lean_opt_cert("certOptCert", &art.opt_cert, &mut out);
    let _ = writeln!(out);
    render_lean_wasm_plan("certWasmPlan", &art.plan, &mut out);
    let _ = writeln!(out);
    let _ = writeln!(out, "def certArtifactBytes : List UInt8 := [{wasm_list}");
    let _ = writeln!(out, "]");
    let _ = writeln!(out);
    let _ = writeln!(out, "set_option maxRecDepth 16384 in");
    let _ = writeln!(out, "theorem cert_artifact_verified :");
    let _ = writeln!(
        out,
        "    WasmV2BytesCorrect certOrigModule certArtifactBytes :="
    );
    let _ = writeln!(out, "  v2_wasm_concrete_artifact_correct");
    let _ = writeln!(
        out,
        "    certOrigModule certOptModule certOptCert certWasmPlan certArtifactBytes"
    );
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
