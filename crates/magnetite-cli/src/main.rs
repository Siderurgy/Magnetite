#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process;

use magnetite_cli::cert::{render_lean_certificate, render_manifest_json};
use magnetite_cli::examples::{all_examples, find_example};
use magnetite_wasm_core::{compile_module_with_config, CompileConfig};

fn usage() -> ! {
    eprintln!(
        "magnetite-cli — Verified MiniIR v1 -> WebAssembly Core 1.0 compiler\n\
         \n\
         USAGE:\n\
           magnetite-cli list\n\
           magnetite-cli compile <example-name> --out-wasm <file.wasm> [--out-manifest <file.json>] [--emit-cert <file.lean> --cert-ns <Lean.Namespace>]\n"
    );
    process::exit(2);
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
                if let Some(parent) = path.parent() {
                    if !parent.as_os_str().is_empty() {
                        fs::create_dir_all(parent).expect("create certificate directory");
                    }
                }
                let lean_cert = render_lean_certificate(&cert_ns, &module, config, &wasm_bytes);
                fs::write(&path, lean_cert).expect("write Lean 4 certificate");
                println!("Wrote {}", path.display());
            }
        }
        _ => usage(),
    }
}
