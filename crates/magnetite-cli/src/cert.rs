//! Deterministic canonical MiniIR hashing, JSON artifact manifest emission,
//! and per-output Lean 4 proof certificate generation bound to exact input IR,
//! compiler configuration, and emitted `.wasm` bytes.

use core::fmt::Write;
use magnetite_ir::{BinOp, Expr, Function, Module};
use magnetite_wasm_core::CompileConfig;

use crate::sha256::sha256_hex;

/// Canonical deterministic binary encoding of a `MiniIR` module for input hashing.
pub fn encode_canonical_ir(module: &Module) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"MAGNETITE-MINIIR");
    out.extend_from_slice(&module.version.to_le_bytes());
    out.extend_from_slice(&module.feature_flags.to_le_bytes());
    out.extend_from_slice(&(module.functions.len() as u32).to_le_bytes());
    for f in &module.functions {
        encode_canonical_fn(f, &mut out);
    }
    out
}

fn encode_canonical_fn(f: &Function, out: &mut Vec<u8>) {
    out.extend_from_slice(&(f.name.len() as u32).to_le_bytes());
    out.extend_from_slice(&f.name);
    out.extend_from_slice(&f.param_count.to_le_bytes());
    out.extend_from_slice(&f.local_count.to_le_bytes());
    out.extend_from_slice(&f.result_count.to_le_bytes());
    encode_canonical_expr(&f.body, out);
}

fn encode_canonical_binop(op: BinOp) -> u8 {
    match op {
        BinOp::Add => 0,
        BinOp::Sub => 1,
        BinOp::And => 2,
        BinOp::Or => 3,
        BinOp::Xor => 4,
        BinOp::Shl => 5,
        BinOp::ShrU => 6,
        BinOp::Eq => 7,
        BinOp::Ne => 8,
        BinOp::LtU => 9,
        BinOp::LeU => 10,
        BinOp::GtU => 11,
        BinOp::GeU => 12,
        BinOp::DivS => 13,
    }
}

fn encode_canonical_expr(e: &Expr, out: &mut Vec<u8>) {
    match e {
        Expr::Const(v) => {
            out.push(0x01);
            out.extend_from_slice(&v.to_le_bytes());
        }
        Expr::LocalGet(idx) => {
            out.push(0x02);
            out.extend_from_slice(&idx.to_le_bytes());
        }
        Expr::LocalLet { index, value, body } => {
            out.push(0x03);
            out.extend_from_slice(&index.to_le_bytes());
            encode_canonical_expr(value, out);
            encode_canonical_expr(body, out);
        }
        Expr::Binary { op, lhs, rhs } => {
            out.push(0x04);
            out.push(encode_canonical_binop(*op));
            encode_canonical_expr(lhs, out);
            encode_canonical_expr(rhs, out);
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push(0x05);
            encode_canonical_expr(cond, out);
            encode_canonical_expr(then_branch, out);
            encode_canonical_expr(else_branch, out);
        }
        Expr::Unsupported(tag) => {
            out.push(0xFF);
            out.extend_from_slice(&tag.to_le_bytes());
        }
    }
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

/// Deterministic JSON artifact manifest tying input IR, compiler config, and final `.wasm` bytes.
pub fn render_manifest_json(
    artifact_name: &str,
    module: &Module,
    config: CompileConfig,
    wasm_bytes: &[u8],
) -> String {
    let ir_sha256 = sha256_hex(&encode_canonical_ir(module));
    let wasm_sha256 = sha256_hex(wasm_bytes);
    let export_name = module
        .functions
        .first()
        .and_then(|f| core::str::from_utf8(&f.name).ok())
        .unwrap_or("");

    let lines = [
        "{".to_string(),
        "  \"schema\": \"magnetite-artifact-manifest-v1\",".to_string(),
        format!("  \"artifact_name\": \"{}\",", json_escape(artifact_name)),
        format!("  \"export_name\": \"{}\",", json_escape(export_name)),
        format!("  \"mini_ir_version\": {},", module.version),
        "  \"wasm_spec_revision\": \"WebAssembly Core Specification, Version 1.0 (W3C Recommendation, 5 December 2019)\",".to_string(),
        "  \"profile\": {".to_string(),
        format!("    \"profile_id\": {},", config.profile_id),
        format!("    \"max_params\": {},", config.max_params),
        format!("    \"max_extra_locals\": {},", config.max_extra_locals),
        format!("    \"max_stack_depth\": {},", config.max_stack_depth),
        format!("    \"max_control_depth\": {},", config.max_control_depth),
        format!("    \"max_expr_nodes\": {},", config.max_expr_nodes),
        format!("    \"max_export_name_len\": {}", config.max_export_name_len),
        "  },".to_string(),
        format!("  \"input_ir_sha256\": \"{ir_sha256}\","),
        format!("  \"wasm_sha256\": \"{wasm_sha256}\","),
        format!("  \"wasm_byte_len\": {},", wasm_bytes.len()),
        "  \"post_processing\": \"none (direct verified bytes; no wasm-opt or proposal lowering)\"".to_string(),
        "}".to_string(),
    ];
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

fn render_lean_binop(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "magnetite_ir.BinOp.Add",
        BinOp::Sub => "magnetite_ir.BinOp.Sub",
        BinOp::And => "magnetite_ir.BinOp.And",
        BinOp::Or => "magnetite_ir.BinOp.Or",
        BinOp::Xor => "magnetite_ir.BinOp.Xor",
        BinOp::Shl => "magnetite_ir.BinOp.Shl",
        BinOp::ShrU => "magnetite_ir.BinOp.ShrU",
        BinOp::Eq => "magnetite_ir.BinOp.Eq",
        BinOp::Ne => "magnetite_ir.BinOp.Ne",
        BinOp::LtU => "magnetite_ir.BinOp.LtU",
        BinOp::LeU => "magnetite_ir.BinOp.LeU",
        BinOp::GtU => "magnetite_ir.BinOp.GtU",
        BinOp::GeU => "magnetite_ir.BinOp.GeU",
        BinOp::DivS => "magnetite_ir.BinOp.DivS",
    }
}

fn render_lean_expr(e: &Expr, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    match e {
        Expr::Const(v) => {
            let _ = write!(out, "{pad}magnetite_ir.Expr.Const {v}#u32");
        }
        Expr::LocalGet(idx) => {
            let _ = write!(out, "{pad}magnetite_ir.Expr.LocalGet {idx}#u32");
        }
        Expr::LocalLet { index, value, body } => {
            let _ = writeln!(out, "{pad}magnetite_ir.Expr.LocalLet {index}#u32");
            let _ = write!(out, "{pad}  (");
            render_lean_expr(value, 0, out);
            let _ = writeln!(out, ")");
            let _ = write!(out, "{pad}  (");
            render_lean_expr(body, 0, out);
            let _ = write!(out, ")");
        }
        Expr::Binary { op, lhs, rhs } => {
            let _ = writeln!(out, "{pad}magnetite_ir.Expr.Binary {}", render_lean_binop(*op));
            let _ = write!(out, "{pad}  (");
            render_lean_expr(lhs, 0, out);
            let _ = writeln!(out, ")");
            let _ = write!(out, "{pad}  (");
            render_lean_expr(rhs, 0, out);
            let _ = write!(out, ")");
        }
        Expr::IfElse {
            cond,
            then_branch,
            else_branch,
        } => {
            let _ = writeln!(out, "{pad}magnetite_ir.Expr.IfElse");
            let _ = write!(out, "{pad}  (");
            render_lean_expr(cond, 0, out);
            let _ = writeln!(out, ")");
            let _ = write!(out, "{pad}  (");
            render_lean_expr(then_branch, 0, out);
            let _ = writeln!(out, ")");
            let _ = write!(out, "{pad}  (");
            render_lean_expr(else_branch, 0, out);
            let _ = write!(out, ")");
        }
        Expr::Unsupported(tag) => {
            let _ = write!(out, "{pad}magnetite_ir.Expr.Unsupported {tag}#u32");
        }
    }
}

/// Emit a supplementary Lean 4 per-output proof certificate binding the EXACT input
/// `magnetite_ir.Module`, EXACT `CompileConfig`, and EXACT emitted `.wasm` bytes to
/// `rust_backend_concrete_artifact_correct`.
pub fn render_lean_certificate(
    namespace: &str,
    module: &Module,
    config: CompileConfig,
    wasm_bytes: &[u8],
) -> String {
    let ir_sha256 = sha256_hex(&encode_canonical_ir(module));
    let wasm_sha256 = sha256_hex(wasm_bytes);
    let func = &module.functions[0];

    let mut name_u8 = String::new();
    for (i, b) in func.name.iter().enumerate() {
        if i > 0 {
            name_u8.push_str(", ");
        }
        let _ = write!(&mut name_u8, "{b}#u8");
    }

    let mut body_lean = String::new();
    render_lean_expr(&func.body, 4, &mut body_lean);

    let mut wasm_list = String::new();
    for (i, b) in wasm_bytes.iter().enumerate() {
        if i > 0 {
            wasm_list.push(',');
        }
        wasm_list.push_str(if i % 12 == 0 { "\n  " } else { " " });
        let _ = write!(&mut wasm_list, "0x{b:02X}");
    }

    let mut out = String::new();
    let _ = writeln!(out, "import Magnetite.Proofs.AxiomAudit");
    let _ = writeln!(out);
    let _ = writeln!(out, "/-!");
    let _ = writeln!(out, "# Per-Output Artifact Proof Certificate");
    let _ = writeln!(out);
    let _ = writeln!(out, "Generated by `magnetite-cli` and bound to:");
    let _ = writeln!(
        out,
        "- Input MiniIR v{} canonical SHA-256: `{ir_sha256}`",
        module.version
    );
    let _ = writeln!(out, "- Emitted `.wasm` SHA-256:            `{wasm_sha256}`");
    let _ = writeln!(
        out,
        "- Emitted `.wasm` byte length:        {} bytes",
        wasm_bytes.len()
    );
    let _ = writeln!(
        out,
        "- Post-processing:                    none (direct verified bytes)"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "This supplementary certificate instantiates `rust_backend_concrete_artifact_correct`"
    );
    let _ = writeln!(
        out,
        "by pure kernel reduction (`rfl`), binding the exact Rust input AST, exact `CompileConfig`,"
    );
    let _ = writeln!(
        out,
        "and exact final `.wasm` byte sequence to end-to-end binary decoding, profile validation,"
    );
    let _ = writeln!(
        out,
        "instantiation, termination, MiniIR semantic agreement on all admitted inputs, trap-freedom,"
    );
    let _ = writeln!(out, "zero external effects, and locals/stack/control bounds.");
    let _ = writeln!(out, "-/");
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace {namespace}");
    let _ = writeln!(out);
    let _ = writeln!(out, "open Aeneas Aeneas.Std Result");
    let _ = writeln!(out, "open magnetite_ir.magnetite_wasm_core");
    let _ = writeln!(out, "open Magnetite.Proofs.RustRefinement");
    let _ = writeln!(out, "open Magnetite.Proofs.EndToEnd");
    let _ = writeln!(out);
    let _ = writeln!(out, "def certConfig : CompileConfig := {{");
    let _ = writeln!(out, "  profile_id := {}#u32,", config.profile_id);
    let _ = writeln!(out, "  max_params := {}#u32,", config.max_params);
    let _ = writeln!(out, "  max_extra_locals := {}#u32,", config.max_extra_locals);
    let _ = writeln!(out, "  max_stack_depth := {}#u32,", config.max_stack_depth);
    let _ = writeln!(out, "  max_control_depth := {}#u32,", config.max_control_depth);
    let _ = writeln!(out, "  max_expr_nodes := {}#u32,", config.max_expr_nodes);
    let _ = writeln!(out, "  max_export_name_len := {}#u32", config.max_export_name_len);
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "def certInputFunc : magnetite_ir.Function := {{");
    let _ = writeln!(out, "  «name» := mkRustVec [{name_u8}],");
    let _ = writeln!(out, "  param_count := {}#u32,", func.param_count);
    let _ = writeln!(out, "  local_count := {}#u32,", func.local_count);
    let _ = writeln!(out, "  result_count := {}#u32,", func.result_count);
    let _ = writeln!(out, "  body :=");
    let _ = writeln!(out, "{body_lean}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "def certInputModule : magnetite_ir.Module := {{");
    let _ = writeln!(out, "  version := {}#u32,", module.version);
    let _ = writeln!(out, "  feature_flags := {}#u32,", module.feature_flags);
    let _ = writeln!(out, "  functions := mkRustVec [certInputFunc]");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "def certArtifactBytes : List UInt8 := [{wasm_list}");
    let _ = writeln!(out, "]");
    let _ = writeln!(out);
    let _ = writeln!(out, "theorem cert_artifact_verified :");
    let _ = writeln!(out, "    (∃ rustBytes,");
    let _ = writeln!(
        out,
        "      compile_module_with_config certInputModule certConfig = ok (.Ok rustBytes) ∧"
    );
    let _ = writeln!(out, "      bytesToList rustBytes.val = certArtifactBytes) ∧");
    let _ = writeln!(
        out,
        "    WasmBytesCorrect (toIRModule certInputModule) (toIRFunction certInputFunc) certArtifactBytes :="
    );
    let _ = writeln!(out, "  rust_backend_concrete_artifact_correct");
    let _ = writeln!(
        out,
        "    certInputModule certConfig (toIRFunction certInputFunc) certArtifactBytes"
    );
    let _ = writeln!(out, "    rfl");
    let _ = writeln!(out, "    (supportedModule_of_compileModuleBytes rfl)");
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
