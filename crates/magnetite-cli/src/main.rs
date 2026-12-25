#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process;

use magnetite_cli::cert::{
    render_lean_certificate, render_manifest_json, render_rv32i_lean_certificate,
    render_rv32i_manifest_json,
};
use magnetite_cli::cert_aarch64_v2::{
    compute_aarch64_static_peak_stack, render_aarch64_v2_boot_lean_certificate,
    render_aarch64_v2_boot_manifest_json, render_aarch64_v2_lean_certificate,
    render_aarch64_v2_manifest_json, DEFAULT_AARCH64_BOOT_IMAGE_CONFIG,
};
use magnetite_cli::cert_v2::{
    compute_static_peak_stack, render_rv32i_v2_boot_lean_certificate,
    render_rv32i_v2_boot_manifest_json, render_rv32i_v2_lean_certificate,
    render_rv32i_v2_manifest_json, DEFAULT_BOOT_IMAGE_CONFIG,
};
use magnetite_cli::cert_wasm_v2::{render_wasm_v2_lean_certificate, render_wasm_v2_manifest_json};
use magnetite_cli::elf32::{
    wrap_rv32i_multi_func_relocatable_elf32, wrap_rv32i_relocatable_elf32,
};
use magnetite_cli::examples::{all_examples, find_example};
use magnetite_cli::examples_v2::{all_examples_v2, find_example_v2};
use magnetite_ir_v2::{decode_module_v2, encode_module_v2};
use magnetite_rv32i_core::{
    compile_module_with_config as compile_rv32i_with_config, Rv32iConfig,
};
use magnetite_v2_opt::{compile_v2_aarch64_verified, compile_v2_verified, compile_v2_wasm_verified};
use magnetite_v2_validator::{build_aarch64_v2_boot_image, build_rv32i_v2_boot_image};
use magnetite_wasm_core::{compile_module_with_config, CompileConfig};

fn parse_u32_flag(flag: &str, s: &str) -> u32 {
    let res = if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u32::from_str_radix(hex, 16)
    } else {
        s.parse::<u32>()
    };
    res.unwrap_or_else(|_| {
        eprintln!("ERROR: invalid u32 value '{s}' for {flag}");
        process::exit(2);
    })
}

fn parse_u64_flag(flag: &str, s: &str) -> u64 {
    let res = if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
    } else {
        s.parse::<u64>()
    };
    res.unwrap_or_else(|_| {
        eprintln!("ERROR: invalid u64 value '{s}' for {flag}");
        process::exit(2);
    })
}

fn usage() -> ! {
    eprintln!(
        "magnetite-cli — Verified MiniIR v1/v2 -> WebAssembly Core 1.0, RV32I & AArch64 compiler\n\
         \n\
         USAGE:\n\
           magnetite-cli list\n\
           magnetite-cli list-v2\n\
           magnetite-cli compile <example-name> --out-wasm <file.wasm> [--out-manifest <file.json>] [--emit-cert <file.lean> --cert-ns <Lean.Namespace>]\n\
           magnetite-cli compile-rv32i <example-name> [--out-bin <file.bin>] [--out-elf <file.elf>] [--out-manifest <file.json>] [--emit-cert <file.lean> --cert-ns <Lean.Namespace>]\n\
           magnetite-cli compile-rv32i-v2 (<example-name> | --in-ir <file.mni2>) [--dump-ir <file.mni2>] [--out-bin <file.bin>] [--out-elf <file.elf>] [--out-manifest <file.json>] [--emit-cert <file.lean> --cert-ns <Lean.Namespace>] [--out-boot-img <file.bin>] [--out-boot-manifest <file.json>] [--emit-boot-cert <file.lean> --boot-cert-ns <Lean.Namespace>] [--image-base <u32>] [--stack-top <u32>] [--stack-budget <u32>] [--mem-base <u32>] [--args-base <u32>]\n\
           magnetite-cli compile-wasm-v2 (<example-name> | --in-ir <file.mni2>) [--dump-ir <file.mni2>] [--out-wasm <file.wasm>] [--out-manifest <file.json>] [--emit-cert <file.lean> --cert-ns <Lean.Namespace>]\n\
           magnetite-cli compile-aarch64-v2 (<example-name> | --in-ir <file.mni2>) [--dump-ir <file.mni2>] [--out-bin <file.bin>] [--out-manifest <file.json>] [--emit-cert <file.lean> --cert-ns <Lean.Namespace>] [--out-boot-img <file.bin>] [--out-boot-manifest <file.json>] [--emit-boot-cert <file.lean> --boot-cert-ns <Lean.Namespace>] [--image-base <u64>] [--stack-top <u64>] [--stack-budget <u64>] [--mem-base <u64>] [--args-base <u64>]\n"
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

            let mut example_name_opt: Option<String> = None;
            let mut in_ir: Option<PathBuf> = None;
            let mut dump_ir: Option<PathBuf> = None;
            let mut out_bin: Option<PathBuf> = None;
            let mut out_elf: Option<PathBuf> = None;
            let mut out_manifest: Option<PathBuf> = None;
            let mut out_cert: Option<PathBuf> = None;
            let mut cert_ns = String::from("Magnetite.Certificates.SampleRv32iV2Cert");
            let mut out_boot_img: Option<PathBuf> = None;
            let mut out_boot_manifest: Option<PathBuf> = None;
            let mut out_boot_cert: Option<PathBuf> = None;
            let mut boot_cert_ns = String::from("Magnetite.Certificates.SampleRv32iV2BootCert");
            let mut boot_cfg = DEFAULT_BOOT_IMAGE_CONFIG;

            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--in-ir" => {
                        i += 1;
                        in_ir = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--dump-ir" => {
                        i += 1;
                        dump_ir = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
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
                    "--out-boot-img" => {
                        i += 1;
                        out_boot_img = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--out-boot-manifest" => {
                        i += 1;
                        out_boot_manifest =
                            Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--emit-boot-cert" => {
                        i += 1;
                        out_boot_cert = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--boot-cert-ns" => {
                        i += 1;
                        boot_cert_ns = args.get(i).unwrap_or_else(|| usage()).clone();
                    }
                    "--image-base" => {
                        i += 1;
                        boot_cfg.image_base =
                            parse_u32_flag("--image-base", args.get(i).unwrap_or_else(|| usage()));
                    }
                    "--stack-top" => {
                        i += 1;
                        boot_cfg.stack_top =
                            parse_u32_flag("--stack-top", args.get(i).unwrap_or_else(|| usage()));
                    }
                    "--stack-budget" => {
                        i += 1;
                        boot_cfg.stack_budget = parse_u32_flag(
                            "--stack-budget",
                            args.get(i).unwrap_or_else(|| usage()),
                        );
                    }
                    "--mem-base" => {
                        i += 1;
                        boot_cfg.mem_base =
                            parse_u32_flag("--mem-base", args.get(i).unwrap_or_else(|| usage()));
                    }
                    "--args-base" => {
                        i += 1;
                        boot_cfg.args_base =
                            parse_u32_flag("--args-base", args.get(i).unwrap_or_else(|| usage()));
                    }
                    other if !other.starts_with('-') && example_name_opt.is_none() => {
                        example_name_opt = Some(other.to_string());
                    }
                    other => {
                        eprintln!("ERROR: unrecognized argument '{other}'");
                        usage();
                    }
                }
                i += 1;
            }

            let (artifact_name, module) = match (example_name_opt, in_ir) {
                (Some(_), Some(_)) => {
                    eprintln!("ERROR: cannot specify both a built-in example name and --in-ir");
                    process::exit(2);
                }
                (None, None) => {
                    eprintln!("ERROR: expected either a built-in example name or --in-ir <file.mni2>");
                    usage();
                }
                (Some(name), None) => {
                    let m = find_example_v2(&name).unwrap_or_else(|| {
                        eprintln!(
                            "ERROR: unknown MiniIR v2 example '{name}'. Run `magnetite-cli list-v2`."
                        );
                        process::exit(1);
                    });
                    (name, m)
                }
                (None, Some(path)) => {
                    let bytes = fs::read(&path).unwrap_or_else(|e| {
                        eprintln!("ERROR: failed to read --in-ir '{}': {e}", path.display());
                        process::exit(1);
                    });
                    let m = decode_module_v2(&bytes).unwrap_or_else(|| {
                        eprintln!(
                            "ERROR: failed to decode MiniIR v2 binary '{}' (bad magic/version, unknown feature_flags, or malformed payload)",
                            path.display()
                        );
                        process::exit(1);
                    });
                    let stem = path
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .filter(|s| !s.is_empty())
                        .unwrap_or("external_ir")
                        .to_string();
                    (stem, m)
                }
            };
            let example_name = artifact_name.as_str();

            let art = compile_v2_verified(&module).unwrap_or_else(|e| {
                eprintln!("ERROR: MiniIR v2 verified pipeline rejected compilation with {e:?}");
                process::exit(1);
            });

            if let Some(path) = dump_ir {
                ensure_parent_dir(&path);
                let ir_bytes = encode_module_v2(&module);
                fs::write(&path, &ir_bytes).expect("write --dump-ir .mni2 artifact");
                println!(
                    "Wrote {} ({} bytes, sha256={})",
                    path.display(),
                    ir_bytes.len(),
                    magnetite_cli::sha256::sha256_hex(&ir_bytes)
                );
            }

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
                ensure_parent_dir(&path);
                let lean_cert =
                    render_rv32i_v2_lean_certificate(&cert_ns, &module, &art, static_peak);
                fs::write(&path, lean_cert).expect("write RV32I v2 Lean 4 certificate");
                println!("Wrote {}", path.display());
            }

            if out_boot_img.is_some() || out_boot_manifest.is_some() || out_boot_cert.is_some() {
                let boot_img = build_rv32i_v2_boot_image(
                    &module,
                    &art.opt_module,
                    &art.opt_cert,
                    &art.plan,
                    &art.code_bytes,
                    boot_cfg,
                )
                .unwrap_or_else(|| {
                    eprintln!(
                        "ERROR: verified boot-image builder rejected '{example_name}' under {boot_cfg:?}"
                    );
                    process::exit(1);
                });

                if let Some(path) = out_boot_img {
                    ensure_parent_dir(&path);
                    fs::write(&path, &boot_img.image_bytes).expect("write boot image .bin");
                    println!(
                        "Wrote {} ({} bytes = {} stub + {} code, halt_pc=0x{:08x}, static_peak={} bytes, sha256={})",
                        path.display(),
                        boot_img.image_bytes.len(),
                        boot_img.stub_bytes_len,
                        art.code_bytes.len(),
                        boot_cfg.image_base.wrapping_add(boot_img.halt_offset),
                        boot_img.static_peak_stack,
                        magnetite_cli::sha256::sha256_hex(&boot_img.image_bytes)
                    );
                }

                if let Some(path) = out_boot_manifest {
                    ensure_parent_dir(&path);
                    let manifest = render_rv32i_v2_boot_manifest_json(
                        example_name,
                        &module,
                        &art,
                        boot_cfg,
                        &boot_img,
                    );
                    fs::write(&path, manifest).expect("write boot-image manifest");
                    println!("Wrote {}", path.display());
                }

                if let Some(path) = out_boot_cert {
                    ensure_parent_dir(&path);
                    let lean_cert = render_rv32i_v2_boot_lean_certificate(
                        &boot_cert_ns,
                        &module,
                        &art,
                        boot_cfg,
                        &boot_img,
                    );
                    fs::write(&path, lean_cert).expect("write boot-image Lean 4 certificate");
                    println!("Wrote {}", path.display());
                }
            }
        }
        "compile-wasm-v2" => {
            if args.len() < 2 {
                usage();
            }

            let mut example_name_opt: Option<String> = None;
            let mut in_ir: Option<PathBuf> = None;
            let mut dump_ir: Option<PathBuf> = None;
            let mut out_wasm: Option<PathBuf> = None;
            let mut out_manifest: Option<PathBuf> = None;
            let mut out_cert: Option<PathBuf> = None;
            let mut cert_ns = String::from("Magnetite.Certificates.SampleWasmV2Cert");

            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--in-ir" => {
                        i += 1;
                        in_ir = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--dump-ir" => {
                        i += 1;
                        dump_ir = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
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
                    other if !other.starts_with('-') && example_name_opt.is_none() => {
                        example_name_opt = Some(other.to_string());
                    }
                    other => {
                        eprintln!("ERROR: unrecognized argument '{other}'");
                        usage();
                    }
                }
                i += 1;
            }

            let (artifact_name, module) = match (example_name_opt, in_ir) {
                (Some(_), Some(_)) => {
                    eprintln!("ERROR: cannot specify both a built-in example name and --in-ir");
                    process::exit(2);
                }
                (None, None) => {
                    eprintln!("ERROR: expected either a built-in example name or --in-ir <file.mni2>");
                    usage();
                }
                (Some(name), None) => {
                    let m = find_example_v2(&name).unwrap_or_else(|| {
                        eprintln!(
                            "ERROR: unknown MiniIR v2 example '{name}'. Run `magnetite-cli list-v2`."
                        );
                        process::exit(1);
                    });
                    (name, m)
                }
                (None, Some(path)) => {
                    let bytes = fs::read(&path).unwrap_or_else(|e| {
                        eprintln!("ERROR: failed to read --in-ir '{}': {e}", path.display());
                        process::exit(1);
                    });
                    let m = decode_module_v2(&bytes).unwrap_or_else(|| {
                        eprintln!(
                            "ERROR: failed to decode MiniIR v2 binary '{}' (bad magic/version, unknown feature_flags, or malformed payload)",
                            path.display()
                        );
                        process::exit(1);
                    });
                    let stem = path
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .filter(|s| !s.is_empty())
                        .unwrap_or("external_ir")
                        .to_string();
                    (stem, m)
                }
            };
            let example_name = artifact_name.as_str();

            // Fail-closed: run Gate 1 + Gate 2 BEFORE writing --dump-ir or any output.
            let art = compile_v2_wasm_verified(&module).unwrap_or_else(|e| {
                eprintln!("ERROR: MiniIR v2 verified Wasm pipeline rejected compilation with {e:?}");
                process::exit(1);
            });

            if let Some(path) = dump_ir {
                ensure_parent_dir(&path);
                let ir_bytes = encode_module_v2(&module);
                fs::write(&path, &ir_bytes).expect("write --dump-ir .mni2 artifact");
                println!(
                    "Wrote {} ({} bytes, sha256={})",
                    path.display(),
                    ir_bytes.len(),
                    magnetite_cli::sha256::sha256_hex(&ir_bytes)
                );
            }

            if let Some(path) = out_wasm {
                ensure_parent_dir(&path);
                fs::write(&path, &art.wasm_bytes).expect("write .wasm artifact");
                println!(
                    "Wrote {} ({} bytes, sha256={})",
                    path.display(),
                    art.wasm_bytes.len(),
                    magnetite_cli::sha256::sha256_hex(&art.wasm_bytes)
                );
            }

            if let Some(path) = out_manifest {
                ensure_parent_dir(&path);
                let manifest = render_wasm_v2_manifest_json(example_name, &module, &art);
                fs::write(&path, manifest).expect("write Wasm v2 manifest");
                println!("Wrote {}", path.display());
            }

            if let Some(path) = out_cert {
                ensure_parent_dir(&path);
                let lean_cert = render_wasm_v2_lean_certificate(&cert_ns, &module, &art);
                fs::write(&path, lean_cert).expect("write Wasm v2 Lean 4 certificate");
                println!("Wrote {}", path.display());
            }
        }
        "compile-aarch64-v2" => {
            if args.len() < 2 {
                usage();
            }

            let mut example_name_opt: Option<String> = None;
            let mut in_ir: Option<PathBuf> = None;
            let mut dump_ir: Option<PathBuf> = None;
            let mut out_bin: Option<PathBuf> = None;
            let mut out_manifest: Option<PathBuf> = None;
            let mut out_cert: Option<PathBuf> = None;
            let mut cert_ns = String::from("Magnetite.Certificates.SampleAArch64V2Cert");
            let mut out_boot_img: Option<PathBuf> = None;
            let mut out_boot_manifest: Option<PathBuf> = None;
            let mut out_boot_cert: Option<PathBuf> = None;
            let mut boot_cert_ns = String::from("Magnetite.Certificates.SampleAArch64V2BootCert");
            let mut boot_cfg = DEFAULT_AARCH64_BOOT_IMAGE_CONFIG;

            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--in-ir" => {
                        i += 1;
                        in_ir = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--dump-ir" => {
                        i += 1;
                        dump_ir = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--out-bin" => {
                        i += 1;
                        out_bin = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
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
                    "--out-boot-img" => {
                        i += 1;
                        out_boot_img = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--out-boot-manifest" => {
                        i += 1;
                        out_boot_manifest =
                            Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--emit-boot-cert" => {
                        i += 1;
                        out_boot_cert = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
                    }
                    "--boot-cert-ns" => {
                        i += 1;
                        boot_cert_ns = args.get(i).unwrap_or_else(|| usage()).clone();
                    }
                    "--image-base" => {
                        i += 1;
                        boot_cfg.image_base =
                            parse_u64_flag("--image-base", args.get(i).unwrap_or_else(|| usage()));
                    }
                    "--stack-top" => {
                        i += 1;
                        boot_cfg.stack_top =
                            parse_u64_flag("--stack-top", args.get(i).unwrap_or_else(|| usage()));
                    }
                    "--stack-budget" => {
                        i += 1;
                        boot_cfg.stack_budget = parse_u64_flag(
                            "--stack-budget",
                            args.get(i).unwrap_or_else(|| usage()),
                        );
                    }
                    "--mem-base" => {
                        i += 1;
                        boot_cfg.mem_base =
                            parse_u64_flag("--mem-base", args.get(i).unwrap_or_else(|| usage()));
                    }
                    "--args-base" => {
                        i += 1;
                        boot_cfg.args_base =
                            parse_u64_flag("--args-base", args.get(i).unwrap_or_else(|| usage()));
                    }
                    other if !other.starts_with('-') && example_name_opt.is_none() => {
                        example_name_opt = Some(other.to_string());
                    }
                    other => {
                        eprintln!("ERROR: unrecognized argument '{other}'");
                        usage();
                    }
                }
                i += 1;
            }

            let (artifact_name, module) = match (example_name_opt, in_ir) {
                (Some(_), Some(_)) => {
                    eprintln!("ERROR: cannot specify both a built-in example name and --in-ir");
                    process::exit(2);
                }
                (None, None) => {
                    eprintln!("ERROR: expected either a built-in example name or --in-ir <file.mni2>");
                    usage();
                }
                (Some(name), None) => {
                    let m = find_example_v2(&name).unwrap_or_else(|| {
                        eprintln!(
                            "ERROR: unknown MiniIR v2 example '{name}'. Run `magnetite-cli list-v2`."
                        );
                        process::exit(1);
                    });
                    (name, m)
                }
                (None, Some(path)) => {
                    let bytes = fs::read(&path).unwrap_or_else(|e| {
                        eprintln!("ERROR: failed to read --in-ir '{}': {e}", path.display());
                        process::exit(1);
                    });
                    let m = decode_module_v2(&bytes).unwrap_or_else(|| {
                        eprintln!(
                            "ERROR: failed to decode MiniIR v2 binary '{}' (bad magic/version, unknown feature_flags, or malformed payload)",
                            path.display()
                        );
                        process::exit(1);
                    });
                    let stem = path
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .filter(|s| !s.is_empty())
                        .unwrap_or("external_ir")
                        .to_string();
                    (stem, m)
                }
            };
            let example_name = artifact_name.as_str();

            // Fail-closed: run Gate 1 + Gate 2 BEFORE writing --dump-ir or any output.
            let art = compile_v2_aarch64_verified(&module).unwrap_or_else(|e| {
                eprintln!(
                    "ERROR: MiniIR v2 verified AArch64 pipeline rejected compilation with {e:?}"
                );
                process::exit(1);
            });

            if let Some(path) = dump_ir {
                ensure_parent_dir(&path);
                let ir_bytes = encode_module_v2(&module);
                fs::write(&path, &ir_bytes).expect("write --dump-ir .mni2 artifact");
                println!(
                    "Wrote {} ({} bytes, sha256={})",
                    path.display(),
                    ir_bytes.len(),
                    magnetite_cli::sha256::sha256_hex(&ir_bytes)
                );
            }

            let static_peak = compute_aarch64_static_peak_stack(
                &module,
                &art.plan,
                module.entry_func as usize,
            );

            if let Some(path) = out_bin {
                ensure_parent_dir(&path);
                fs::write(&path, &art.code_bytes).expect("write AArch64 .bin artifact");
                println!(
                    "Wrote {} ({} bytes, {} instrs, static_peak={:?}, sha256={})",
                    path.display(),
                    art.code_bytes.len(),
                    art.code_bytes.len() / 4,
                    static_peak,
                    magnetite_cli::sha256::sha256_hex(&art.code_bytes)
                );
            }

            if let Some(path) = out_manifest {
                ensure_parent_dir(&path);
                let manifest =
                    render_aarch64_v2_manifest_json(example_name, &module, &art, static_peak);
                fs::write(&path, manifest).expect("write AArch64 v2 manifest");
                println!("Wrote {}", path.display());
            }

            if let Some(path) = out_cert {
                ensure_parent_dir(&path);
                let lean_cert =
                    render_aarch64_v2_lean_certificate(&cert_ns, &module, &art, static_peak);
                fs::write(&path, lean_cert).expect("write AArch64 v2 Lean 4 certificate");
                println!("Wrote {}", path.display());
            }

            if out_boot_img.is_some() || out_boot_manifest.is_some() || out_boot_cert.is_some() {
                let boot_img = build_aarch64_v2_boot_image(
                    &module,
                    &art.opt_module,
                    &art.opt_cert,
                    &art.plan,
                    &art.code_bytes,
                    boot_cfg,
                )
                .unwrap_or_else(|| {
                    eprintln!(
                        "ERROR: verified AArch64 boot-image builder rejected '{example_name}' under {boot_cfg:?}"
                    );
                    process::exit(1);
                });

                if let Some(path) = out_boot_img {
                    ensure_parent_dir(&path);
                    fs::write(&path, &boot_img.image_bytes).expect("write AArch64 boot image .bin");
                    println!(
                        "Wrote {} ({} bytes = {} stub + {} code, halt_pc=0x{:016x}, static_peak={} bytes, sha256={})",
                        path.display(),
                        boot_img.image_bytes.len(),
                        boot_img.stub_bytes_len,
                        art.code_bytes.len(),
                        boot_cfg.image_base.wrapping_add(boot_img.halt_offset as u64),
                        boot_img.static_peak_stack,
                        magnetite_cli::sha256::sha256_hex(&boot_img.image_bytes)
                    );
                }

                if let Some(path) = out_boot_manifest {
                    ensure_parent_dir(&path);
                    let manifest = render_aarch64_v2_boot_manifest_json(
                        example_name,
                        &module,
                        &art,
                        boot_cfg,
                        &boot_img,
                    );
                    fs::write(&path, manifest).expect("write AArch64 boot-image manifest");
                    println!("Wrote {}", path.display());
                }

                if let Some(path) = out_boot_cert {
                    ensure_parent_dir(&path);
                    let lean_cert = render_aarch64_v2_boot_lean_certificate(
                        &boot_cert_ns,
                        &module,
                        &art,
                        boot_cfg,
                        &boot_img,
                    );
                    fs::write(&path, lean_cert)
                        .expect("write AArch64 boot-image Lean 4 certificate");
                    println!("Wrote {}", path.display());
                }
            }
        }
        _ => usage(),
    }
}
