import Magnetite.Proofs.AArch64V2BootImage
import Magnetite.Proofs.AArch64V2Refinement

/-!
# End-to-End Reset-to-Halt Verification Theorems for Bootable MiniIR v2 AArch64 Flat Images

## Architecture & Trust Boundary (What is now covered, what is assumed, and what remains outside)

This file extends `Magnetite.Proofs.AArch64V2EndToEnd` from a `.text` byte slice requiring an
unverified caller to a **standalone bootable AArch64 (`A64`) flat image** whose proof endpoint is
the exact deployed flat image bytes (`startup_stub ++ verified_text`) starting directly at reset
(`st0.pc = cfg.imageBase`, with completely arbitrary reset registers `st0.regs`).

### What is NOW proved (inside the TCB, on the Charon+Aeneas extraction)
* **Extractable flat-image builder (`crates/magnetite-v2-validator/src/aarch64_image.rs`):**
  `#![no_std]`, `#![forbid(unsafe_code)]`, zero panics, extracted into
  `Magnetite.Extracted.MagnetiteV2Core`
  (`magnetite_v2_validator.aarch64_image.build_aarch64_v2_boot_image`) and proved to refine
  `Magnetite.AArch64.V2BootImageSpec.buildAArch64V2BootImage`
  (`Magnetite.Proofs.AArch64V2Refinement.build_aarch64_v2_boot_image_refines`), taking the
  untrusted Gate 1 witness `cert : OptCert` and Gate 2 register plan `plan : AArch64Plan` and
  erasing both from all semantic conclusions.
* **Verified binary MiniIR v2 interchange (`crates/magnetite-ir-v2/src/codec.rs`):**
  External frontends feeding `--in-ir <path>` into `magnetite-cli compile-aarch64-v2` pass
  through the extracted fail-closed binary codec (`encode_module_v2` / `decode_module_v2`), proved
  round-trip exact and fail-closed on unknown version / `feature_flags`
  (`Magnetite.Proofs.V2CodecRefinement`).
* **Reset-to-halt execution without an unverified caller:**
  Starting from `st0.pc = cfg.imageBase` and **arbitrary** reset register contents `st0.regs`:
  1. The emitted startup stub materializes `cfg.stackTop` into `x9` (fixed 4-instruction
     `movz`/`movk` sequence) and sets `sp := x9` (`add sp, x9, #0`), loads up to 8 64-bit entry
     arguments (little-endian doublewords) from the fixed argument memory block
     `[cfg.argsBase, cfg.argsBase + 8 * argCount)` into `x0..x7` (when `orig.memSize = 0`) or
     `x1..x7` (when `orig.memSize > 0`), materializes `cfg.memBase` into `x0` when
     `orig.memSize > 0`, and calls `orig.entryFunc` via `bl (2 + entryIdx)` with `x30 := haltPc`.
  2. Composing directly with `validateIrOpt_sound` and `validateAArch64V2_sound`, execution under
     64-bit unified von Neumann memory semantics (`runUntilPcUnified haltPc`) terminates cleanly
     at `haltPc = cfg.imageBase + haltOffset` with:
     - `readRegZr stFinal regX0 = retVal` (full 64-bit native return value);
     - `stFinal.sp = cfg.stackTop`;
     - `LinearMemLoaded stFinal.mem cfg.memBase finalMem`;
     - `CodeLoaded stFinal.mem cfg.imageBase imageBytes` (the entire flat image — startup stub
       and verified `.text` verbatim — is byte-for-byte unchanged);
     - `MemEqOutside2` preserving all memory outside `[cfg.stackTop - cfg.stackBudget, cfg.stackTop)`
       and `[cfg.memBase, cfg.memBase + orig.memSize)` (including both the image and argument block);
     - clean forever-parking at `haltPc`:
       `stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }` via `b .`
       (`0x14000000`).
  3. For acyclic modules, the static peak-stack bound (`aarch64StaticPeakStackV2 ≤ cfg.stackBudget`)
     and all alignment (4-byte code, 8-byte linear-memory/args, 16-byte stack), 64-bit
     non-wraparound, `bl` range, and pairwise disjointness invariants across image, stack, linear
     memory, and argument block are discharged inside the verified config check — leaving no
     stack-budget or register-setup hypothesis for the caller.
* **No linker, no relocations, no post-processing:** `imageBytes = startup_stub ++ codeBytes`
  verbatim. Any post-processing of `imageBytes` invalidates the guarantee.

### Explicit Design Choices
* **Entry arguments via fixed memory block (`cfg.argsBase`):** Entry arguments are read as
  little-endian 64-bit doublewords from `[cfg.argsBase, cfg.argsBase + 8 * argCount)`
  (`ArgsLoadedA64`), allowing a single certified flat image to execute across all admitted inputs
  (`∀ args ...`).
* **Halt state via `b .` (`0x14000000`) at `haltPc`:** Self-branch at the fixed address
  `haltPc = cfg.imageBase + haltOffset`, which is part of the modeled A64 base subset, never traps,
  and leaves all registers, `sp`, `pc`, and memory invariant on every subsequent step.
* **Platform register `x18` excluded:** Never read or written by the startup stub or validated
  code. `x28` is pinned as the callee-saved `memBase` register across calls.

### Assumptions & What Remains Outside These Theorems (NOT Claimed)
* **Reset state, loader, and anything before `pc = cfg.imageBase`:** Hardware reset sequencing,
  boot ROM, exception levels (`EL1`–`EL3`), MMU/cache enablement, firmware/loader placing
  `imageBytes` at `cfg.imageBase`, entry argument doublewords at `cfg.argsBase`, and initial linear
  memory `initMem` at `cfg.memBase` (and establishing `pc = cfg.imageBase`) are outside the
  theorems.
* **Hardware & ISA model fidelity:** Physical silicon, microarchitecture (caches, pipelines,
  instruction/data coherence, branch prediction), interrupts, system registers, MMIO, FP/SIMD, and
  privileged modes are outside the hand-written A64 unified-memory model (`Magnetite.AArch64.*`).
  Execution tests (e.g., native / Unicorn / QEMU compatibility harnesses) provide compatibility
  evidence, not proof.
* **Error runs of `evalModuleV2`:** If `evalModuleV2` returns `.error .trapped` (explicit
  `TermV2.trap`, such as lowered Rust `Assert` failures), execution IS proved to spin cleanly at
  a `b .` (`0x14000000`) trap PC inside the verified `.text` section (distinct from `haltPc`),
  preserving the entire flat image and memory outside stack and linear memory
  (`rust_v2_aarch64_boot_image_trapped`, `rust_v2_aarch64_boot_image_trapped_of_rust_eval`,
  `v2_aarch64_concrete_boot_image_trapped`). For non-trap `.error` cases (invalid module, arity
  mismatch, OOB/misaligned memory access, or insufficient fuel), machine behavior remains
  unconstrained.
* **Recursive modules:** `build_aarch64_v2_boot_image` is deliberately fail-closed and rejects
  recursive call graphs (`aarch64_static_peak_stack_v2 = None`) rather than emitting a boot image
  without a statically discharged stack bound.
* **Per-output Lean certificate printer (`crates/magnetite-cli/src/cert_aarch64_v2.rs`):** For
  generated boot-image certificates instantiating `v2_aarch64_concrete_boot_image_correct` by pure
  kernel `rfl`, the Lean 4 kernel and `lean4lean` verify `buildAArch64V2BootImage` directly on the
  rendered Lean terms (`certOrigModule`, `certBootConfig`, `certImageBytes`), trusting that
  `cert_aarch64_v2.rs` faithfully rendered the Rust module, config, and raw `.bin` bytes into
  those Lean terms.
* **Extraction, toolchain, frontend, and ELF packaging:** Charon/Aeneas extraction fidelity, host
  OOM/stack exhaustion, `rustc`/LLVM compilation of the validator binary,
  `rustc_codegen_magnetite` MIR lowering, ELF headers/symbols, Lean 4 kernel soundness, WCET, and
  certification credit remain outside these theorems (see `AArch64V2EndToEnd.lean`).
-/

namespace Magnetite.Proofs.AArch64V2BootEndToEnd

open Aeneas Aeneas.Std Result
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.AArch64
open Magnetite.AArch64.Encode
open Magnetite.AArch64.Semantics
open Magnetite.AArch64.V2ValidatorSpec
open Magnetite.AArch64.V2BootImageSpec
open Magnetite.Proofs.AArch64V2Validator
open Magnetite.Proofs.V2EvalRefinement
open Magnetite.Proofs.V2IrOptRefinement
open Magnetite.Proofs.AArch64V2BootImage
open Magnetite.Proofs.AArch64V2Refinement

/--
**End-to-End Reset-to-Halt Correctness of the Extracted Rust AArch64 Boot-Image Builder.**

Whenever the Charon+Aeneas-extracted Rust function
`magnetite_v2_validator::aarch64_image::build_aarch64_v2_boot_image` accepts
`(orig, opt, cert, plan, codeBytes, cfg)` and returns `ok (some rustImg)`, the emitted flat image
`rustImg.image_bytes` satisfies `AArch64V2BootImageCorrect` starting directly from reset
(`st0.pc = cfg.image_base`, arbitrary reset registers `st0.regs`), with no unverified caller
and no residual stack-budget hypothesis.
-/
theorem rust_v2_aarch64_boot_image_correct
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    (cfg : RA64BootConfig) (rustImg : RA64BootImage)
    (hBuild : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.build_aarch64_v2_boot_image
      orig opt cert plan codeBytes cfg = ok (some rustImg)) :
    AArch64V2BootImageCorrect (liftModuleV2 orig) (liftAArch64BootImageConfig cfg)
      (bytesToList rustImg.image_bytes.val) rustImg.halt_offset.val :=
  buildAArch64V2BootImage_sound
    (build_aarch64_v2_boot_image_refines orig opt cert plan codeBytes cfg rustImg hBuild)

/--
**End-to-End Agreement Between Rust `eval_v2_module` and the Verified AArch64 Bootable Flat Image.**

Composes `rust_v2_aarch64_boot_image_correct` with `eval_v2_module_spec`: whenever the extracted
Rust boot-image builder produces `rustImg` and the extracted Rust reference evaluator
`magnetite_ir_v2::eval_v2_module` produces `Ok out` on `orig` at `orig.entry_func`, booting
`rustImg.image_bytes` from `pc = cfg.image_base` (with arbitrary reset registers) reaches
`haltPc = cfg.image_base + rustImg.halt_offset` cleanly with `x0` equal to `out.value`, `sp`
restored to `cfg.stack_top`, linear memory equal to `out.mem`, the entire flat image unchanged, and
clean forever-parking via `b .` (`0x14000000`).
-/
theorem rust_v2_aarch64_boot_image_correct_of_rust_eval
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    (cfg : RA64BootConfig) (rustImg : RA64BootImage)
    (args : Slice Std.U64) (initMem : Slice Std.U8) (fuel : Std.U32)
    (out : magnetite_ir_v2.EvalOutcomeV2)
    (hBuild : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.build_aarch64_v2_boot_image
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
        CodeLoaded st0.mem (u64ToUInt64 cfg.image_base) (bytesToList rustImg.image_bytes.val) →
        ArgsLoadedA64 st0.mem (u64ToUInt64 cfg.args_base) (u64sToList args.val) →
        LinearMemLoaded st0.mem (u64ToUInt64 cfg.mem_base) (bytesToList initMem.val) →
        st0.pc = u64ToUInt64 cfg.image_base →
        let haltPc := u64ToUInt64 cfg.image_base + UInt64.ofNat rustImg.halt_offset.val
        ∃ (steps : Nat) (stFinal : MachineState),
          (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified haltPc stepFuel st0 = .ok stFinal) ∧
          stFinal.pc = haltPc ∧
          stFinal.sp = u64ToUInt64 cfg.stack_top ∧
          readRegZr stFinal regX0 = u64ToUInt64 out.value ∧
          CodeLoaded stFinal.mem (u64ToUInt64 cfg.image_base) (bytesToList rustImg.image_bytes.val) ∧
          LinearMemLoaded stFinal.mem (u64ToUInt64 cfg.mem_base) (bytesToList out.mem.val) ∧
          MemEqOutside2 stFinal.mem st0.mem
            (cfg.stack_top.val - cfg.stack_budget.val) cfg.stack_top.val
            cfg.mem_base.val (cfg.mem_base.val + orig.mem_size.val) ∧
          stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }) := by
  rcases rust_v2_aarch64_boot_image_correct orig opt cert plan codeBytes cfg rustImg hBuild with
    ⟨fOrig, b0Orig, hfOrig, hb0Orig, hHaltBnd, hExec⟩
  refine ⟨fOrig, b0Orig, hfOrig, hb0Orig, hHaltBnd, ?_⟩
  intro st0 hArgsMask hCode hArgsLd hLinLd hPc0
  have hEval := eval_v2_module_spec orig orig.entry_func args initMem fuel out hRustEval
  exact hExec (u64sToList args.val) (bytesToList initMem.val) (bytesToList out.mem.val)
    (u64ToUInt64 out.value) fuel.val st0 hArgsMask hEval hCode hArgsLd hLinLd hPc0

/--
**Per-Output Concrete AArch64 Boot-Image Certificate Theorem (`v2_aarch64_concrete_boot_image_correct`).**

Instantiated by generated per-output Lean certificates (`magnetite-cli compile-aarch64-v2 ...
--emit-boot-cert`) purely via Lean kernel reduction (`rfl`) on `buildAArch64V2BootImage`.
-/
theorem v2_aarch64_concrete_boot_image_correct
    (orig opt : ModuleV2) (cert : OptCert) (plan : AArch64Plan) (codeBytes : List UInt8)
    (cfg : AArch64BootImageConfig) (bootImg : AArch64BootImage)
    (hBuild : buildAArch64V2BootImage orig opt cert plan codeBytes cfg = some bootImg) :
    AArch64V2BootImageCorrect orig cfg bootImg.imageBytes bootImg.haltOffset :=
  buildAArch64V2BootImage_sound hBuild

/--
**End-to-End Reset-to-Trap Soundness of the Extracted Rust AArch64 Boot-Image Builder.**

Whenever the Charon+Aeneas-extracted Rust function
`magnetite_v2_validator::aarch64_image::build_aarch64_v2_boot_image` accepts
`(orig, opt, cert, plan, codeBytes, cfg)` and returns `ok (some rustImg)`, the emitted flat image
`rustImg.image_bytes` satisfies `AArch64V2BootImageTrapped`: any explicit `.error .trapped` run of
`orig` at `orig.entryFunc` spins cleanly at an inline `b .` (`0x14000000`) trap PC inside the
verified `.text` section (distinct from `haltPc`).
-/
theorem rust_v2_aarch64_boot_image_trapped
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    (cfg : RA64BootConfig) (rustImg : RA64BootImage)
    (hBuild : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.build_aarch64_v2_boot_image
      orig opt cert plan codeBytes cfg = ok (some rustImg)) :
    AArch64V2BootImageTrapped (liftModuleV2 orig) (liftAArch64BootImageConfig cfg)
      (bytesToList rustImg.image_bytes.val) rustImg.stub_bytes_len.val rustImg.halt_offset.val :=
  buildAArch64V2BootImage_sound_trapped
    (build_aarch64_v2_boot_image_refines orig opt cert plan codeBytes cfg rustImg hBuild)

/--
**End-to-End Trapped Agreement Between Rust `eval_v2_module` and the Verified AArch64 Bootable Flat Image.**
-/
theorem rust_v2_aarch64_boot_image_trapped_of_rust_eval
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    (cfg : RA64BootConfig) (rustImg : RA64BootImage)
    (args : Slice Std.U64) (initMem : Slice Std.U8) (fuel : Std.U32)
    (hBuild : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.build_aarch64_v2_boot_image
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
        CodeLoaded st0.mem (u64ToUInt64 cfg.image_base) (bytesToList rustImg.image_bytes.val) →
        ArgsLoadedA64 st0.mem (u64ToUInt64 cfg.args_base) (u64sToList args.val) →
        LinearMemLoaded st0.mem (u64ToUInt64 cfg.mem_base) (bytesToList initMem.val) →
        st0.pc = u64ToUInt64 cfg.image_base →
        let haltPc := u64ToUInt64 cfg.image_base + UInt64.ofNat rustImg.halt_offset.val
        ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
          trapPc.toNat % 4 = 0 ∧
          (u64ToUInt64 cfg.image_base).toNat + rustImg.stub_bytes_len.val ≤ trapPc.toNat ∧
          trapPc.toNat + 4 ≤ (u64ToUInt64 cfg.image_base).toNat + (bytesToList rustImg.image_bytes.val).length ∧
          trapPc ≠ haltPc ∧
          (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
          stFinal.pc = trapPc ∧
          CodeLoaded stFinal.mem (u64ToUInt64 cfg.image_base) (bytesToList rustImg.image_bytes.val) ∧
          MemEqOutside2 stFinal.mem st0.mem
            (cfg.stack_top.val - cfg.stack_budget.val) cfg.stack_top.val
            cfg.mem_base.val (cfg.mem_base.val + orig.mem_size.val) ∧
          readWordLE stFinal.mem trapPc = some 0x14000000 ∧
          decodeA64Word 0x14000000 = some (.b 0) ∧
          stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }) := by
  rcases rust_v2_aarch64_boot_image_trapped orig opt cert plan codeBytes cfg rustImg hBuild with
    ⟨fOrig, b0Orig, hfOrig, hb0Orig, hHaltBnd, hStubBnd, hExec⟩
  refine ⟨fOrig, b0Orig, hfOrig, hb0Orig, hHaltBnd, hStubBnd, ?_⟩
  intro st0 hArgsMask hCode hArgsLd hLinLd hPc0
  have hEval := eval_v2_module_trapped_spec orig orig.entry_func args initMem fuel hRustEval
  exact hExec (u64sToList args.val) (bytesToList initMem.val) fuel.val st0
    hArgsMask hEval hCode hArgsLd hLinLd hPc0

/--
**Per-Output Concrete AArch64 Boot-Image Trapped Theorem (`v2_aarch64_concrete_boot_image_trapped`).**
-/
theorem v2_aarch64_concrete_boot_image_trapped
    (orig opt : ModuleV2) (cert : OptCert) (plan : AArch64Plan) (codeBytes : List UInt8)
    (cfg : AArch64BootImageConfig) (bootImg : AArch64BootImage)
    (hBuild : buildAArch64V2BootImage orig opt cert plan codeBytes cfg = some bootImg) :
    AArch64V2BootImageTrapped orig cfg bootImg.imageBytes bootImg.stubBytesLen bootImg.haltOffset :=
  buildAArch64V2BootImage_sound_trapped hBuild

end Magnetite.Proofs.AArch64V2BootEndToEnd
