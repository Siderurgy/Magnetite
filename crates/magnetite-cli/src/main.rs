#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process;

use magnetite_cli::cert::{
    render_lean_certificate, render_manifest_json, render_rv32i_lean_certificate,
    render_rv32i_manifest_json,
};
use magnetite_cli::cert_v2::{
    compute_static_peak_stack, render_rv32i_v2_lean_certificate, render_rv32i_v2_manifest_json,
};
use magnetite_cli::elf32::{
    wrap_rv32i_multi_func_relocatable_elf32, wrap_rv32i_relocatable_elf32,
};
use magnetite_cli::examples::{all_examples, find_example};
use magnetite_cli::examples_v2::{all_examples_v2, find_example_v2};
use magnetite_rv32i_core::{
    compile_module_with_config as compile_rv32i_with_config, Rv32iConfig,
};
use magnetite_v2_opt::compile_v2_verified;
use magnetite_wasm_core::{compile_module_with_config, CompileConfig};

fn usage() -> ! {
    eprintln!(
        "magnetite-cli — Verified MiniIR v1/v2 -> WebAssembly Core 1.0 & RV32I compiler\n\
         \n\
         USAGE:\n\
           magnetite-cli list\n\
           magnetite-cli list-v2\n\
           magnetite-cli compile <example-name> --out-wasm <file.wasm> [--out-manifest <file.json>] [--emit-cert <file.lean> --cert-ns <Lean.Namespace>]\n\
           magnetite-cli compile-rv32i <example-name> [--out-bin <file.bin>] [--out-elf <file.elf>] [--out-manifest <file.json>] [--emit-cert <file.lean> --cert-ns <Lean.Namespace>]\n\
           magnetite-cli compile-rv32i-v2 <example-name> [--out-bin <file.bin>] [--out-elf <file.elf>] [--out-manifest <file.json>] [--emit-cert <file.lean> --cert-ns <Lean.Namespace>]\n"
    );
    process::exit(2);
}

fn ensure_parent_dir(path: &PathBuf) {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("create output directory");
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }

    match args[0].as_str() {
        "list" => {
            for (name, _) in all_examples() {
                println!("{name}");
            }
        }
        "list-v2" => {
            for (name, _) in all_examples_v2() {
                println!("{name}");
            }
        }
        "compile" => {
            if args.len() < 2 {
                usage();
            }
            let example_name = &args[1];
            let module = find_example(example_name).unwrap_or_else(|| {
                eprintln!("ERROR: unknown example '{example_name}'. Run `magnetite-cli list`.");
                process::exit(1);
            });

            let mut out_wasm: Option<PathBuf> = None;
            let mut out_manifest: Option<PathBuf> = None;
            let mut out_cert: Option<PathBuf> = None;
            let mut cert_ns = String::from("Magnetite.Certificates.SampleCert");

            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--out-wasm" => {
                        i += 1;
                        out_wasm = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--out-manifest" => {
                        i += 1;
                        out_manifest = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--emit-cert" => {
                        i += 1;
                        out_cert = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--cert-ns" => {
                        i += 1;
                        cert_ns = args.get(i).unwrap_or_else(|| usage()).clone();
                    }
                    other => {
                        eprintln!("ERROR: unrecognized argument '{other}'");
                        usage();
                    }
                }
                i += 1;
            }

            let config = CompileConfig::milestone1();
            let wasm_bytes = compile_module_with_config(&module, &config).unwrap_or_else(|e| {
                eprintln!("ERROR: compilation rejected with {e:?}");
                process::exit(1);
            });

            if let Some(path) = out_wasm {
                if let Some(parent) = path.parent() {
                    if !parent.as_os_str().is_empty() {
                        fs::create_dir_all(parent).expect("create output directory");
                    }
                }
                fs::write(&path, &wasm_bytes).expect("write .wasm artifact");
                println!(
                    "Wrote {} ({} bytes, sha256={})",
                    path.display(),
                    wasm_bytes.len(),
                    magnetite_cli::sha256::sha256_hex(&wasm_bytes)
                );
            }

            if let Some(path) = out_manifest {
                if let Some(parent) = path.parent() {
                    if !parent.as_os_str().is_empty() {
                        fs::create_dir_all(parent).expect("create manifest directory");
                    }
                }
                let manifest = render_manifest_json(example_name, &module, config, &wasm_bytes);
                fs::write(&path, manifest).expect("write manifest");
                println!("Wrote {}", path.display());
            }

            if let Some(path) = out_cert {
                ensure_parent_dir(&path);
                let lean_cert = render_lean_certificate(&cert_ns, &module, config, &wasm_bytes);
                fs::write(&path, lean_cert).expect("write Lean 4 certificate");
                println!("Wrote {}", path.display());
            }
        }
        "compile-rv32i" => {
            if args.len() < 2 {
                usage();
            }
            let example_name = &args[1];
            let module = find_example(example_name).unwrap_or_else(|| {
                eprintln!("ERROR: unknown example '{example_name}'. Run `magnetite-cli list`.");
                process::exit(1);
            });

            let mut out_bin: Option<PathBuf> = None;
            let mut out_elf: Option<PathBuf> = None;
            let mut out_manifest: Option<PathBuf> = None;
            let mut out_cert: Option<PathBuf> = None;
            let mut cert_ns = String::from("Magnetite.Certificates.SampleRv32iCert");

            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--out-bin" => {
                        i += 1;
                        out_bin = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--out-elf" => {
                        i += 1;
                        out_elf = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--out-manifest" => {
                        i += 1;
                        out_manifest = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--emit-cert" => {
                        i += 1;
                        out_cert = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--cert-ns" => {
                        i += 1;
                        cert_ns = args.get(i).unwrap_or_else(|| usage()).clone();
                    }
                    other => {
                        eprintln!("ERROR: unrecognized argument '{other}'");
                        usage();
                    }
                }
                i += 1;
            }

            let config = Rv32iConfig::milestone2();
            let compiled = compile_rv32i_with_config(&module, &config).unwrap_or_else(|e| {
                eprintln!("ERROR: RV32I compilation rejected with {e:?}");
                process::exit(1);
            });

            if let Some(path) = out_bin {
                ensure_parent_dir(&path);
                fs::write(&path, &compiled.code_bytes).expect("write .bin artifact");
                println!(
                    "Wrote {} ({} bytes, {} instrs, frame={} bytes, sha256={})",
                    path.display(),
                    compiled.code_bytes.len(),
                    compiled.code_bytes.len() / 4,
                    compiled.frame_bytes,
                    magnetite_cli::sha256::sha256_hex(&compiled.code_bytes)
                );
            }

            let elf_bytes = out_elf.as_ref().map(|_| {
                wrap_rv32i_relocatable_elf32(&compiled.code_bytes, &module.functions[0].name)
            });

            if let (Some(path), Some(elf)) = (out_elf, elf_bytes.as_ref()) {
                ensure_parent_dir(&path);
                fs::write(&path, elf).expect("write .elf artifact");
                println!(
                    "Wrote {} ({} bytes, sha256={})",
                    path.display(),
                    elf.len(),
                    magnetite_cli::sha256::sha256_hex(elf)
                );
            }

            if let Some(path) = out_manifest {
                ensure_parent_dir(&path);
                let manifest = render_rv32i_manifest_json(
                    example_name,
                    &module,
                    config,
                    &compiled,
                    elf_bytes.as_deref(),
                );
                fs::write(&path, manifest).expect("write RV32I manifest");
                println!("Wrote {}", path.display());
            }

            if let Some(path) = out_cert {
                ensure_parent_dir(&path);
                let lean_cert =
                    render_rv32i_lean_certificate(&cert_ns, &module, config, &compiled);
                fs::write(&path, lean_cert).expect("write RV32I Lean 4 certificate");
                println!("Wrote {}", path.display());
            }
        }
        "compile-rv32i-v2" => {
            if args.len() < 2 {
                usage();
            }
            let example_name = &args[1];
            let module = find_example_v2(example_name).unwrap_or_else(|| {
                eprintln!(
                    "ERROR: unknown MiniIR v2 example '{example_name}'. Run `magnetite-cli list-v2`."
                );
                process::exit(1);
            });

            let mut out_bin: Option<PathBuf> = None;
            let mut out_elf: Option<PathBuf> = None;
            let mut out_manifest: Option<PathBuf> = None;
            let mut out_cert: Option<PathBuf> = None;
            let mut cert_ns = String::from("Magnetite.Certificates.SampleRv32iV2Cert");

            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--out-bin" => {
                        i += 1;
                        out_bin = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--out-elf" => {
                        i += 1;
                        out_elf = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--out-manifest" => {
                        i += 1;
                        out_manifest = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--emit-cert" => {
                        i += 1;
                        out_cert = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--cert-ns" => {
                        i += 1;
                        cert_ns = args.get(i).unwrap_or_else(|| usage()).clone();
                    }
                    other => {
                        eprintln!("ERROR: unrecognized argument '{other}'");
                        usage();
                    }
                }
                i += 1;
            }

            let art = compile_v2_verified(&module).unwrap_or_else(|e| {
                eprintln!("ERROR: MiniIR v2 verified pipeline rejected compilation with {e:?}");
                process::exit(1);
            });

            let static_peak = compute_static_peak_stack(
                &module,
                &art.plan,
                module.entry_func as usize,
            );

            if let Some(path) = out_bin {
                ensure_parent_dir(&path);
                fs::write(&path, &art.code_bytes).expect("write .bin artifact");
                println!(
                    "Wrote {} ({} bytes, {} instrs, ir={}->{}, static_peak={:?}, sha256={})",
                    path.display(),
                    art.code_bytes.len(),
                    art.stats.rv32i_instrs,
                    art.stats.orig_ir_instrs,
                    art.stats.opt_ir_instrs,
                    static_peak,
                    magnetite_cli::sha256::sha256_hex(&art.code_bytes)
                );
            }

            let elf_bytes = out_elf.as_ref().map(|_| {
                let total_bytes = art.code_bytes.len() as u32;
                let mut syms: Vec<(&[u8], u32, u32)> = Vec::with_capacity(module.functions.len());
                for (idx, (f, fp)) in module.functions.iter().zip(art.plan.funcs.iter()).enumerate() {
                    let start_byte = fp.entry_idx * 4;
                    let end_byte = art
                        .plan
                        .funcs
                        .get(idx + 1)
                        .map(|next| next.entry_idx * 4)
                        .unwrap_or(total_bytes);
                    syms.push((&f.name, start_byte, end_byte.saturating_sub(start_byte)));
                }
                wrap_rv32i_multi_func_relocatable_elf32(&art.code_bytes, &syms)
            });

            if let (Some(path), Some(elf)) = (out_elf, elf_bytes.as_ref()) {
                ensure_parent_dir(&path);
                fs::write(&path, elf).expect("write .elf artifact");
                println!(
                    "Wrote {} ({} bytes, sha256={})",
                    path.display(),
                    elf.len(),
                    magnetite_cli::sha256::sha256_hex(elf)
                );
            }

            if let Some(path) = out_manifest {
                ensure_parent_dir(&path);
                let manifest = render_rv32i_v2_manifest_json(
                    example_name,
                    &module,
                    &art,
                    static_peak,
                    elf_bytes.as_deref(),
                );
                fs::write(&path, manifest).expect("write RV32I v2 manifest");
                println!("Wrote {}", path.display());
            }

            if let Some(path) = out_cert {
                let peak = static_peak.unwrap_or_else(|| {
                    eprintln!(
                        "ERROR: cannot emit static-stack Lean certificate for recursive example '{example_name}'"
                    );
                    process::exit(1);
                });
                ensure_parent_dir(&path);
                let lean_cert =
                    render_rv32i_v2_lean_certificate(&cert_ns, &module, &art, peak);
                fs::write(&path, lean_cert).expect("write RV32I v2 Lean 4 certificate");
                println!("Wrote {}", path.display());
            }
        }
        _ => usage(),
    }
}
