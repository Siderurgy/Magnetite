import Magnetite.Proofs.Rv32iV2BootImage
import Magnetite.Proofs.Rv32iV2BootRefinement

/-!
# End-to-End Reset-to-Halt Verification Theorems for Bootable MiniIR v2 RV32I Flat Images

## Architecture & Trust Boundary (What is now covered, what is assumed, and what remains outside)

This file extends `Magnetite.Proofs.Rv32iV2EndToEnd` from a `.text` byte slice requiring an
unverified caller to a **standalone bootable RV32I flat image** whose proof endpoint is the
exact deployed flat image bytes (`startup_stub ++ verified_text`) starting directly at reset
(`st0.pc = cfg.imageBase`, with completely arbitrary reset registers `st0.regs`).

### What is NOW proved (inside the TCB, on the Charon+Aeneas extraction)
* **Extractable flat-image builder (`crates/magnetite-v2-validator/src/rv32i_image.rs`):**
  `#![no_std]`, `#![forbid(unsafe_code)]`, zero panics, extracted into
  `Magnetite.Extracted.MagnetiteV2Core` (`magnetite_v2_validator.rv32i_image.build_rv32i_v2_boot_image`)
  and proved to refine `Magnetite.Rv32i.V2BootImageSpec.buildRv32iV2BootImage`
  (`Magnetite.Proofs.Rv32iV2BootRefinement.build_rv32i_v2_boot_image_refines`), taking the
  untrusted Gate 1 witness `cert : OptCert` and Gate 2 register plan `plan : Rv32iPlan` and
  erasing both from all semantic conclusions.
* **Verified boot-image branch traceability (`crates/magnetite-v2-validator/src/rv32i_trace.rs`):**
  `extract_rv32i_v2_boot_branch_trace` maps every `TermV2.brIf` in `orig` either to an emitted
  RV32I conditional branch decoded directly from the flat image at absolute address
  `branchPc = cfg.imageBase + stubBytesLen + branchPcOffset` (with exact `then`/`else` edge and
  block entry PCs) or to a proved Gate 1 elimination outcome (`ConstantFolded`,
  `SameTargetFolded`, `JumpThreaded`, or unreachable `DeadBlock`), proved sound and total on the
  Aeneas extraction (`Magnetite.Proofs.Rv32iV2TraceRefinement.rust_v2_boot_branch_trace_sound_and_complete`).
* **Verified binary MiniIR v2 interchange (`crates/magnetite-ir-v2/src/codec.rs`):**
  External frontends feeding `--in-ir <path>` into `magnetite-cli compile-rv32i-v2` pass through
  the extracted fail-closed binary codec (`encode_module_v2` / `decode_module_v2`), proved
  round-trip exact and fail-closed on unknown version / `feature_flags`
  (`Magnetite.Proofs.V2CodecRefinement`).
* **Reset-to-halt execution without an unverified caller:**
  Starting from `st0.pc = cfg.imageBase` and **arbitrary** reset register contents `st0.regs`:
  1. The emitted startup stub sets `sp := cfg.stackTop` (`lui` + `addi`), loads the flattened
     32-bit ILP32 entry argument words from the fixed argument memory block
     `[cfg.argsBase, cfg.argsBase + 4 * argWords)` into `a0..a7` (when `orig.memSize = 0`) or
     `a1..a7` (when `orig.memSize > 0`), sets `a0 := cfg.memBase` when `orig.memSize > 0`, and
     calls `orig.entryFunc` via `jal ra, 4 * (2 + entryIdx)` with `ra := haltPc`.
  2. Composing directly with `v2_concrete_artifact_correct` (without reproving Gate 1 or Gate 2),
     execution under unified von Neumann memory semantics (`runUntilPcUnified haltPc`) terminates
     cleanly at `haltPc = cfg.imageBase + haltOffset` with:
     - `readReg stFinal regA0 = lo32 retVal` (and `readReg stFinal regA1 = hi32 retVal` for 64-bit);
     - `readReg stFinal regSp = cfg.stackTop`;
     - `LinearMemLoaded stFinal.mem cfg.memBase finalMem`;
     - `CodeLoaded stFinal.mem cfg.imageBase imageBytes` (the entire flat image — startup stub
       and verified `.text` verbatim — is byte-for-byte unchanged);
     - `MemEqOutside2` preserving all memory outside `[cfg.stackTop - cfg.stackBudget, cfg.stackTop)`
       and `[cfg.memBase, cfg.memBase + orig.memSize)` (including both the image and argument block);
     - clean forever-parking at `haltPc`: `stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }`
       via `jal x0, 0`.
  3. For acyclic modules, the static peak-stack bound (`staticPeakStack ≤ cfg.stackBudget`) and all
     alignment, 32-bit non-wraparound, and pairwise disjointness invariants across image, stack,
     linear memory, and argument block are discharged inside the verified config check — leaving
     no stack-budget or register-setup hypothesis for the caller.
* **No linker, no relocations, no post-processing:** `imageBytes = startup_stub ++ codeBytes`
  verbatim. Any post-processing of `imageBytes` invalidates the guarantee.

### Explicit Design Choices
* **Entry arguments via fixed memory block (`cfg.argsBase`):** Entry arguments are read from
  little-endian 32-bit words at `[cfg.argsBase, cfg.argsBase + 4 * argWords)` (`ArgsLoaded`),
  allowing a single certified flat image to execute across all admitted inputs (`∀ args ...`).
* **Halt state via `jal x0, 0` (`0x0000006F`) at `haltPc`:** Self-jump at the fixed address
  `haltPc = cfg.imageBase + haltOffset`, which is part of the modeled base RV32I ISA, never traps,
  and leaves all registers, `pc`, and memory invariant on every subsequent step.

### Assumptions & What Remains Outside These Theorems (NOT Claimed)
* **Reset state, loader, and anything before `pc = cfg.imageBase`:** Hardware reset sequencing,
  boot ROM, firmware/loader placing `imageBytes` at `cfg.imageBase`, entry argument words at
  `cfg.argsBase`, and initial linear memory `initMem` at `cfg.memBase` (and establishing `pc = cfg.imageBase`)
  are outside the theorems.
* **Hardware & ISA model fidelity:** Physical silicon, microarchitecture (caches, pipelines,
  instruction/data coherence, branch prediction), interrupts, CSRs, MMIO, and privileged modes
  are outside the hand-written base RV32I unified-memory model (`Magnetite.Rv32i.*`). Dual-engine
  boot tests on pinned official Sail RISC-V 0.17 and `rrs-lib` provide compatibility evidence,
  not proof.
* **Error runs of `evalModuleV2`:** If `evalModuleV2` returns `.error .trapped` (explicit
  `TermV2.trap`, such as lowered Rust `Assert` failures), execution IS proved to spin cleanly at
  a `.jal x0, 0` (`0x0000006F`) trap PC inside the verified `.text` section (distinct from
  `haltPc`), preserving the entire flat image and memory outside stack and linear memory
  (`rust_v2_boot_image_trapped`, `rust_v2_boot_image_trapped_of_rust_eval`,
  `v2_concrete_boot_image_trapped`). For non-trap `.error` cases (invalid module, arity mismatch,
  OOB/misaligned memory access, or insufficient fuel), machine behavior remains unconstrained.
* **Recursive modules:** `build_rv32i_v2_boot_image` is deliberately fail-closed and rejects
  recursive call graphs (`static_peak_stack_v2 = None`) rather than emitting a boot image without
  a statically discharged stack bound.
* **Per-output Lean certificate printer (`crates/magnetite-cli/src/cert_v2.rs`):** For generated
  boot-image certificates instantiating `v2_concrete_boot_image_correct` by pure kernel `rfl`,
  the Lean 4 kernel and `lean4lean` verify `buildRv32iV2BootImage` directly on the rendered Lean
  terms (`certOrigModule`, `certBootConfig`, `certImageBytes`), trusting that `cert_v2.rs`
  faithfully rendered the Rust module, config, and raw `.bin` bytes into those Lean terms.
* **Extraction, toolchain, frontend, and ELF packaging:** Charon/Aeneas extraction fidelity,
  host OOM/stack exhaustion, `rustc`/LLVM compilation of the validator binary,
  `rustc_codegen_magnetite` MIR lowering, `ET_REL` ELF headers/symbols, Lean 4 kernel soundness,
  WCET, and certification credit remain outside these theorems (see `Rv32iV2EndToEnd.lean`).
-/

namespace Magnetite.Proofs.Rv32iV2BootEndToEnd

open Aeneas Aeneas.Std Result
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.Rv32i.Semantics
open Magnetite.Rv32i.V2ValidatorSpec
open Magnetite.Rv32i.V2BootImageSpec
open Magnetite.Proofs.Rv32iV2SymAlg
open Magnetite.Proofs.Rv32iV2Lowering
open Magnetite.Proofs.Rv32iV2Validator
open Magnetite.Proofs.V2EvalRefinement
open Magnetite.Proofs.V2IrOptRefinement
open Magnetite.Proofs.Rv32iV2IsaSymRefinement
open Magnetite.Proofs.Rv32iV2BootImage
open Magnetite.Proofs.Rv32iV2BootRefinement

/--
**End-to-End Reset-to-Halt Correctness of the Extracted Rust Boot-Image Builder.**

Whenever the Charon+Aeneas-extracted Rust function
`magnetite_v2_validator::rv32i_image::build_rv32i_v2_boot_image` accepts
`(orig, opt, cert, plan, codeBytes, cfg)` and returns `ok (some rustImg)`, the emitted flat image
`rustImg.image_bytes` satisfies `Rv32iV2BootImageCorrect` starting directly from reset
(`st0.pc = cfg.image_base`, arbitrary reset registers `st0.regs`), with no unverified caller
and no residual stack-budget hypothesis.
-/
theorem rust_v2_boot_image_correct
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    (cfg : RBootConfig) (rustImg : RBootImage)
    (hBuild : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.build_rv32i_v2_boot_image
      orig opt cert plan codeBytes cfg = ok (some rustImg)) :
    Rv32iV2BootImageCorrect (liftModuleV2 orig) (liftBootImageConfig cfg)
      (bytesToList rustImg.image_bytes.val) rustImg.halt_offset.val :=
  buildRv32iV2BootImage_sound
    (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert) (liftRv32iPlan plan)
    (bytesToList codeBytes.val) (liftBootImageConfig cfg) (liftBootImage rustImg)
    (build_rv32i_v2_boot_image_refines orig opt cert plan codeBytes cfg rustImg hBuild)

/--
**End-to-End Agreement Between Rust `eval_v2_module` and the Verified Bootable Flat Image.**

Composes `rust_v2_boot_image_correct` with `eval_v2_module_spec`: whenever the extracted Rust
boot-image builder produces `rustImg` and the extracted Rust reference evaluator
`magnetite_ir_v2::eval_v2_module` produces `Ok out` on `orig` at `orig.entry_func`, booting
`rustImg.image_bytes` from `pc = cfg.image_base` (with arbitrary reset registers) reaches
`haltPc = cfg.image_base + rustImg.halt_offset` cleanly with `a0` (and `a1` for 64-bit) equal
to `out.value`, linear memory equal to `out.mem`, the entire flat image unchanged, and clean
forever-parking via `jal x0, 0`.
-/
theorem rust_v2_boot_image_correct_of_rust_eval
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    (cfg : RBootConfig) (rustImg : RBootImage)
    (args : Slice Std.U64) (initMem : Slice Std.U8) (fuel : Std.U32)
    (out : magnetite_ir_v2.EvalOutcomeV2)
    (hBuild : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.build_rv32i_v2_boot_image
      orig opt cert plan codeBytes cfg = ok (some rustImg))
    (hRustEval : magnetite_ir_v2.eval_v2_module orig orig.entry_func args initMem fuel = ok (.Ok out)) :
    ∃ fOrig b0Orig,
      (liftModuleV2 orig).functions[(liftModuleV2 orig).entryFunc]? = some fOrig ∧
      fOrig.blocks[0]? = some b0Orig ∧
      rustImg.halt_offset.val + 4 ≤ (bytesToList rustImg.image_bytes.val).length ∧
      (∀ (st0 : MachineState),
        (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
          b0Orig.params[j]? = some p → (u64sToList args.val)[j]? = some v →
          fOrig.valueTypes[p]? = some ty → maskVal ty v = v) →
        CodeLoaded st0.mem (u32ToUInt32 cfg.image_base) (bytesToList rustImg.image_bytes.val) →
        ArgsLoaded st0.mem (u32ToUInt32 cfg.args_base)
          (flattenU64Args fOrig b0Orig.params (u64sToList args.val)) →
        LinearMemLoaded st0.mem (u32ToUInt32 cfg.mem_base) (bytesToList initMem.val) →
        st0.pc = u32ToUInt32 cfg.image_base →
        let haltPc := u32ToUInt32 cfg.image_base + UInt32.ofNat rustImg.halt_offset.val
        ∃ (steps : Nat) (stFinal : MachineState),
          (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified haltPc stepFuel st0 = .ok stFinal) ∧
          stFinal.pc = haltPc ∧
          readReg stFinal regSp = u32ToUInt32 cfg.stack_top ∧
          readReg stFinal regA0 = lo32 (u64ToUInt64 out.value) ∧
          (fOrig.retTy.is64 = true → readReg stFinal regA1 = hi32 (u64ToUInt64 out.value)) ∧
          CodeLoaded stFinal.mem (u32ToUInt32 cfg.image_base) (bytesToList rustImg.image_bytes.val) ∧
          LinearMemLoaded stFinal.mem (u32ToUInt32 cfg.mem_base) (bytesToList out.mem.val) ∧
          MemEqOutside2 stFinal.mem st0.mem
            (cfg.stack_top.val - cfg.stack_budget.val) cfg.stack_top.val
            cfg.mem_base.val (cfg.mem_base.val + orig.mem_size.val) ∧
          stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }) := by
  rcases rust_v2_boot_image_correct orig opt cert plan codeBytes cfg rustImg hBuild with
    ⟨fOrig, b0Orig, hfOrig, hb0Orig, hHaltBnd, hExec⟩
  refine ⟨fOrig, b0Orig, hfOrig, hb0Orig, hHaltBnd, ?_⟩
  intro st0 hArgsMask hCode hArgsLd hLinLd hPc0
  have hEval := eval_v2_module_spec orig orig.entry_func args initMem fuel out hRustEval
  exact hExec (u64sToList args.val) (bytesToList initMem.val) (bytesToList out.mem.val)
    (u64ToUInt64 out.value) fuel.val st0 hArgsMask hEval hCode hArgsLd hLinLd hPc0

/--
**Per-Output Concrete Boot-Image Certificate Theorem (`v2_concrete_boot_image_correct`).**

Instantiated by generated per-output Lean certificates (`magnetite-cli compile-rv32i-v2 ...
--emit-boot-cert`) purely via Lean kernel reduction (`rfl`) on `buildRv32iV2BootImage`.
-/
theorem v2_concrete_boot_image_correct
    (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan) (codeBytes : List UInt8)
    (cfg : BootImageConfig) (bootImg : BootImage)
    (hBuild : buildRv32iV2BootImage orig opt cert plan codeBytes cfg = some bootImg) :
    Rv32iV2BootImageCorrect orig cfg bootImg.imageBytes bootImg.haltOffset :=
  buildRv32iV2BootImage_sound orig opt cert plan codeBytes cfg bootImg hBuild

/--
**End-to-End Reset-to-Trap Soundness of the Extracted Rust Boot-Image Builder.**

Whenever the Charon+Aeneas-extracted Rust function
`magnetite_v2_validator::rv32i_image::build_rv32i_v2_boot_image` accepts
`(orig, opt, cert, plan, codeBytes, cfg)` and returns `ok (some rustImg)`, the emitted flat image
`rustImg.image_bytes` satisfies `Rv32iV2BootImageTrapped`: any explicit `.error .trapped` run of
`orig` at `orig.entryFunc` spins cleanly at an inline `.jal x0, 0` (`0x0000006F`) trap PC inside
the verified `.text` section (distinct from `haltPc`).
-/
theorem rust_v2_boot_image_trapped
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    (cfg : RBootConfig) (rustImg : RBootImage)
    (hBuild : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.build_rv32i_v2_boot_image
      orig opt cert plan codeBytes cfg = ok (some rustImg)) :
    Rv32iV2BootImageTrapped (liftModuleV2 orig) (liftBootImageConfig cfg)
      (bytesToList rustImg.image_bytes.val) rustImg.stub_bytes_len.val rustImg.halt_offset.val :=
  buildRv32iV2BootImage_sound_trapped
    (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert) (liftRv32iPlan plan)
    (bytesToList codeBytes.val) (liftBootImageConfig cfg) (liftBootImage rustImg)
    (build_rv32i_v2_boot_image_refines orig opt cert plan codeBytes cfg rustImg hBuild)

/--
**End-to-End Trapped Agreement Between Rust `eval_v2_module` and the Verified Bootable Flat Image.**
-/
theorem rust_v2_boot_image_trapped_of_rust_eval
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    (cfg : RBootConfig) (rustImg : RBootImage)
    (args : Slice Std.U64) (initMem : Slice Std.U8) (fuel : Std.U32)
    (hBuild : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.build_rv32i_v2_boot_image
      orig opt cert plan codeBytes cfg = ok (some rustImg))
    (hRustEval : magnetite_ir_v2.eval_v2_module orig orig.entry_func args initMem fuel = ok (.Err .Trapped)) :
    ∃ fOrig b0Orig,
      (liftModuleV2 orig).functions[(liftModuleV2 orig).entryFunc]? = some fOrig ∧
      fOrig.blocks[0]? = some b0Orig ∧
      rustImg.halt_offset.val + 4 ≤ rustImg.stub_bytes_len.val ∧
      rustImg.stub_bytes_len.val ≤ (bytesToList rustImg.image_bytes.val).length ∧
      (∀ (st0 : MachineState),
        (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
          b0Orig.params[j]? = some p → (u64sToList args.val)[j]? = some v →
          fOrig.valueTypes[p]? = some ty → maskVal ty v = v) →
        CodeLoaded st0.mem (u32ToUInt32 cfg.image_base) (bytesToList rustImg.image_bytes.val) →
        ArgsLoaded st0.mem (u32ToUInt32 cfg.args_base)
          (flattenU64Args fOrig b0Orig.params (u64sToList args.val)) →
        LinearMemLoaded st0.mem (u32ToUInt32 cfg.mem_base) (bytesToList initMem.val) →
        st0.pc = u32ToUInt32 cfg.image_base →
        let haltPc := u32ToUInt32 cfg.image_base + UInt32.ofNat rustImg.halt_offset.val
        ∃ (steps : Nat) (trapPc : UInt32) (stFinal : MachineState),
          trapPc.toNat % 4 = 0 ∧
          (u32ToUInt32 cfg.image_base).toNat + rustImg.stub_bytes_len.val ≤ trapPc.toNat ∧
          trapPc.toNat + 4 ≤ (u32ToUInt32 cfg.image_base).toNat + (bytesToList rustImg.image_bytes.val).length ∧
          trapPc ≠ haltPc ∧
          (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
          stFinal.pc = trapPc ∧
          CodeLoaded stFinal.mem (u32ToUInt32 cfg.image_base) (bytesToList rustImg.image_bytes.val) ∧
          MemEqOutside2 stFinal.mem st0.mem
            (cfg.stack_top.val - cfg.stack_budget.val) cfg.stack_top.val
            cfg.mem_base.val (cfg.mem_base.val + orig.mem_size.val) ∧
          readWordLE stFinal.mem trapPc = some 0x0000006F ∧
          Magnetite.Rv32i.Encode.decodeInstr 0x0000006F = some (.jal Magnetite.Rv32i.regZero 0) ∧
          stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }) := by
  rcases rust_v2_boot_image_trapped orig opt cert plan codeBytes cfg rustImg hBuild with
    ⟨fOrig, b0Orig, hfOrig, hb0Orig, hHaltBnd, hStubBnd, hExec⟩
  refine ⟨fOrig, b0Orig, hfOrig, hb0Orig, hHaltBnd, hStubBnd, ?_⟩
  intro st0 hArgsMask hCode hArgsLd hLinLd hPc0
  have hEval := eval_v2_module_trapped_spec orig orig.entry_func args initMem fuel hRustEval
  exact hExec (u64sToList args.val) (bytesToList initMem.val) fuel.val st0
    hArgsMask hEval hCode hArgsLd hLinLd hPc0

/--
**Per-Output Concrete Boot-Image Trapped Theorem (`v2_concrete_boot_image_trapped`).**
-/
theorem v2_concrete_boot_image_trapped
    (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan) (codeBytes : List UInt8)
    (cfg : BootImageConfig) (bootImg : BootImage)
    (hBuild : buildRv32iV2BootImage orig opt cert plan codeBytes cfg = some bootImg) :
    Rv32iV2BootImageTrapped orig cfg bootImg.imageBytes bootImg.stubBytesLen bootImg.haltOffset :=
  buildRv32iV2BootImage_sound_trapped orig opt cert plan codeBytes cfg bootImg hBuild

end Magnetite.Proofs.Rv32iV2BootEndToEnd
