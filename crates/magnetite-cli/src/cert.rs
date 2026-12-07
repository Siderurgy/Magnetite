//! Deterministic canonical MiniIR hashing, JSON artifact manifest emission,
//! and per-output Lean 4 proof certificate generation bound to exact input IR,
//! compiler configuration, and emitted `.wasm` bytes.

use core::fmt::Write;
use magnetite_ir::{BinOp, Expr, Function, Module};
use magnetite_rv32i_core::{CompiledRv32i, Rv32iConfig};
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

/// Deterministic JSON artifact manifest tying input IR, RV32I config, raw `.text` bytes,
/// optional ELF32 wrapper, and DAL-A branch-traceability table.
pub fn render_rv32i_manifest_json(
    artifact_name: &str,
    module: &Module,
    config: Rv32iConfig,
    compiled: &CompiledRv32i,
    elf_bytes: Option<&[u8]>,
) -> String {
    let ir_sha256 = sha256_hex(&encode_canonical_ir(module));
    let code_sha256 = sha256_hex(&compiled.code_bytes);
    let export_name = module
        .functions
        .first()
        .and_then(|f| core::str::from_utf8(&f.name).ok())
        .unwrap_or("");

    let mut lines = vec![
        "{".to_string(),
        "  \"schema\": \"magnetite-rv32i-artifact-manifest-v1\",".to_string(),
        format!("  \"artifact_name\": \"{}\",", json_escape(artifact_name)),
        format!("  \"export_name\": \"{}\",", json_escape(export_name)),
        format!("  \"mini_ir_version\": {},", module.version),
        "  \"isa_spec_revision\": \"RISC-V Unprivileged ISA Specification v20191213 (RV32I Base Integer ISA, ILP32 ABI)\",".to_string(),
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
        format!("  \"code_sha256\": \"{code_sha256}\","),
        format!("  \"code_byte_len\": {},", compiled.code_bytes.len()),
        format!("  \"instr_count\": {},", compiled.code_bytes.len() / 4),
        format!("  \"frame_bytes\": {},", compiled.frame_bytes),
    ];

    if let Some(elf) = elf_bytes {
        let elf_sha256 = sha256_hex(elf);
        lines.push("  \"elf_type\": \"ET_REL (linkable RV32I ELF32 relocatable object exporting function symbol; requires caller/startup harness)\",".to_string());
        lines.push(format!("  \"elf_sha256\": \"{elf_sha256}\","));
        lines.push(format!("  \"elf_byte_len\": {},", elf.len()));
    }

    if compiled.branch_table.is_empty() {
        lines.push("  \"branch_table\": [],".to_string());
    } else {
        lines.push("  \"branch_table\": [".to_string());
        for (idx, entry) in compiled.branch_table.iter().enumerate() {
            let comma = if idx + 1 < compiled.branch_table.len() {
                ","
            } else {
                ""
            };
            lines.push(format!(
                "    {{ \"if_index\": {}, \"beq_pc_offset\": {}, \"else_pc_offset\": {}, \"join_pc_offset\": {} }}{comma}",
                entry.if_index, entry.beq_pc_offset, entry.else_pc_offset, entry.join_pc_offset
            ));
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

/// Emit a supplementary Lean 4 per-output proof certificate binding the EXACT input
/// `magnetite_ir.Module`, EXACT `Rv32iConfig`, EXACT emitted raw RV32I `.text` bytes,
/// EXACT `frame_bytes`, and EXACT DAL-A `branch_table` to `rust_rv32i_concrete_artifact_correct`.
pub fn render_rv32i_lean_certificate(
    namespace: &str,
    module: &Module,
    config: Rv32iConfig,
    compiled: &CompiledRv32i,
) -> String {
    let ir_sha256 = sha256_hex(&encode_canonical_ir(module));
    let code_sha256 = sha256_hex(&compiled.code_bytes);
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

    let mut code_list = String::new();
    for (i, b) in compiled.code_bytes.iter().enumerate() {
        if i > 0 {
            code_list.push(',');
        }
        code_list.push_str(if i % 12 == 0 { "\n  " } else { " " });
        let _ = write!(&mut code_list, "0x{b:02X}");
    }

    let mut bt_list = String::new();
    for (i, e) in compiled.branch_table.iter().enumerate() {
        if i > 0 {
            bt_list.push(',');
        }
        let _ = write!(
            &mut bt_list,
            "\n  {{ ifIndex := {}, beqPcOffset := {}, elsePcOffset := {}, joinPcOffset := {} }}",
            e.if_index, e.beq_pc_offset, e.else_pc_offset, e.join_pc_offset
        );
    }

    let mut out = String::new();
    let _ = writeln!(out, "import Magnetite.Proofs.AxiomAudit");
    let _ = writeln!(out);
    let _ = writeln!(out, "/-!");
    let _ = writeln!(out, "# Per-Output RV32I Artifact Proof Certificate");
    let _ = writeln!(out);
    let _ = writeln!(out, "Generated by `magnetite-cli` and bound to:");
    let _ = writeln!(
        out,
        "- Input MiniIR v{} canonical SHA-256: `{ir_sha256}`",
        module.version
    );
    let _ = writeln!(out, "- Emitted RV32I `.text` SHA-256:      `{code_sha256}`");
    let _ = writeln!(
        out,
        "- Emitted RV32I `.text` byte length:  {} bytes ({} instructions)",
        compiled.code_bytes.len(),
        compiled.code_bytes.len() / 4
    );
    let _ = writeln!(
        out,
        "- Stack frame size:                   {} bytes (16-byte aligned)",
        compiled.frame_bytes
    );
    let _ = writeln!(
        out,
        "- DAL-A branch traceability entries:  {}",
        compiled.branch_table.len()
    );
    let _ = writeln!(
        out,
        "- Post-processing:                    none (direct verified RV32I bytes)"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Instantiates `rust_rv32i_concrete_artifact_correct` by pure kernel reduction (`rfl`),"
    );
    let _ = writeln!(
        out,
        "binding the exact Rust input AST, exact `Rv32iConfig`, exact final RV32I `.text` bytes,"
    );
    let _ = writeln!(
        out,
        "exact `frame_bytes`, and exact DAL-A `branch_table` to binary decoding, ILP32 ABI and"
    );
    let _ = writeln!(
        out,
        "stack-frame isolation, bounded termination, trap-freedom, and MiniIR semantic agreement."
    );
    let _ = writeln!(out, "-/");
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace {namespace}");
    let _ = writeln!(out);
    let _ = writeln!(out, "open Aeneas Aeneas.Std Result");
    let _ = writeln!(out, "open magnetite_ir.magnetite_rv32i_core");
    let _ = writeln!(out, "open Magnetite.Proofs.RustRefinement");
    let _ = writeln!(out, "open Magnetite.Proofs.Rv32iRefinement");
    let _ = writeln!(out, "open Magnetite.Proofs.EndToEnd");
    let _ = writeln!(out, "open Magnetite.Proofs.Rv32iEndToEnd");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "def certConfig : magnetite_ir.magnetite_rv32i_core.Rv32iConfig := {{"
    );
    let _ = writeln!(out, "  profile_id := {}#u32,", config.profile_id);
    let _ = writeln!(out, "  max_params := {}#u32,", config.max_params);
    let _ = writeln!(out, "  max_extra_locals := {}#u32,", config.max_extra_locals);
    let _ = writeln!(out, "  max_stack_depth := {}#u32,", config.max_stack_depth);
    let _ = writeln!(out, "  max_control_depth := {}#u32,", config.max_control_depth);
    let _ = writeln!(out, "  max_expr_nodes := {}#u32,", config.max_expr_nodes);
    let _ = writeln!(
        out,
        "  max_export_name_len := {}#u32",
        config.max_export_name_len
    );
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
    let _ = writeln!(out, "def certArtifactBytes : List UInt8 := [{code_list}");
    let _ = writeln!(out, "]");
    let _ = writeln!(out);
    let _ = writeln!(out, "def certFrameBytes : Nat := {}", compiled.frame_bytes);
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "def certBranchTable : List Magnetite.Rv32i.BranchTraceEntry := [{bt_list}"
    );
    let _ = writeln!(out, "]");
    let _ = writeln!(out);
    let _ = writeln!(out, "set_option maxRecDepth 4096 in");
    let _ = writeln!(out, "theorem cert_artifact_verified :");
    let _ = writeln!(out, "    (∃ compiled,");
    let _ = writeln!(
        out,
        "      magnetite_ir.magnetite_rv32i_core.compile_module_with_config certInputModule certConfig = ok (.Ok compiled) ∧"
    );
    let _ = writeln!(
        out,
        "      bytesToList compiled.code_bytes.val = certArtifactBytes ∧"
    );
    let _ = writeln!(
        out,
        "      compiled.frame_bytes.val = certFrameBytes ∧"
    );
    let _ = writeln!(
        out,
        "      toBranchTraceList compiled.branch_table.val = certBranchTable) ∧"
    );
    let _ = writeln!(
        out,
        "    Rv32iBytesCorrect (toIRModule certInputModule) (toIRFunction certInputFunc)"
    );
    let _ = writeln!(
        out,
        "      certArtifactBytes certFrameBytes certBranchTable :="
    );
    let _ = writeln!(out, "  rust_rv32i_concrete_artifact_correct");
    let _ = writeln!(
        out,
        "    certInputModule certConfig (toIRFunction certInputFunc)"
    );
    let _ = writeln!(
        out,
        "    certArtifactBytes certFrameBytes certBranchTable"
    );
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
