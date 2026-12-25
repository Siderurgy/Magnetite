#!/usr/bin/env bash
set -euo pipefail

# Extract the Rust evaluator (`magnetite-ir`) and backend cores (`magnetite-wasm-core`,
# `magnetite-rv32i-core`) into Lean 4 using pinned Charon + Aeneas.
# Pass `--check` to verify that the committed Lean extraction matches the Rust source with zero drift.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CHARON="$ROOT_DIR/.tools/aeneas/charon"
AENEAS="$ROOT_DIR/.tools/aeneas/aeneas"
OUT_FILE="$ROOT_DIR/lean/Magnetite/Extracted/MagnetiteCore.lean"
OUT_V2_FILE="$ROOT_DIR/lean/Magnetite/Extracted/MagnetiteV2Core.lean"

CHECK_MODE=0
if [[ "${1:-}" == "--check" ]]; then
  CHECK_MODE=1
fi

if [[ ! -x "$CHARON" || ! -x "$AENEAS" ]]; then
  echo "ERROR: Charon/Aeneas not found. Run ./scripts/setup-tools.sh first." >&2
  exit 1
fi

# The Rust toolchain Charon needs is the one bundled with the pinned Aeneas release.
CHARON_RUST_TOOLCHAIN="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$ROOT_DIR/.tools/aeneas/rust-toolchain")"
if [[ -z "$CHARON_RUST_TOOLCHAIN" ]]; then
  echo "ERROR: Could not read Rust toolchain channel from .tools/aeneas/rust-toolchain." >&2
  exit 1
fi

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

LLBC_FILE="$TMP_DIR/magnetite_core.llbc"
GEN_DIR="$TMP_DIR/gen"
mkdir -p "$GEN_DIR"

export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_TOOLCHAIN="$CHARON_RUST_TOOLCHAIN"

echo "==> Running Charon on crates/magnetite-ir + crates/magnetite-wasm-core + crates/magnetite-rv32i-core..."
# `--merge-crates` translates all crates as one local crate so they share one set of
# extracted `magnetite_ir` types and functions (compiler + evaluator + RV32I backend).
# Each root exists in only one crate, hence `--start-from-if-exists`; the grep
# after Aeneas checks that every root actually made it into the output.
ROOTS=(
  magnetite_ir::eval_module
  magnetite_wasm_core::compile_module_with_config
  magnetite_wasm_core::compile_module
  magnetite_wasm_core::CompileConfig::milestone1
  magnetite_rv32i_core::compile_module_with_config
  magnetite_rv32i_core::compile_module
  magnetite_rv32i_core::Rv32iConfig::milestone2
)
START_FROM=()
for root in "${ROOTS[@]}"; do
  START_FROM+=(--start-from-if-exists "$root")
done
(
  cd "$ROOT_DIR"
  # Use rustc's distributed sysroot explicitly (avoids harmless `cargo miri setup` fallback warning).
  "$CHARON" cargo --preset=aeneas --sysroot default --merge-crates "${START_FROM[@]}" \
    --dest-file "$LLBC_FILE" \
    -- -p magnetite-ir -p magnetite-wasm-core -p magnetite-rv32i-core
)

echo "==> Running Aeneas (Lean 4 backend)..."
"$AENEAS" -backend lean -use-lean-modules false -abort-on-error -warnings-as-errors \
  -dest "$GEN_DIR" "$LLBC_FILE"

GEN_FILE="$GEN_DIR/MagnetiteCore.lean"
if [[ ! -f "$GEN_FILE" ]]; then
  echo "ERROR: Expected generated file $GEN_FILE not found." >&2
  exit 1
fi

for root in "${ROOTS[@]}"; do
  # The generated namespace is `magnetite_ir`; other crates keep their name as a prefix.
  lean_name="${root//::/.}"
  lean_name="${lean_name#magnetite_ir.}"
  if ! grep -Eq "^def ${lean_name//./\\.}( |\$)" "$GEN_FILE"; then
    echo "ERROR: Extraction root $root is missing from the generated Lean file." >&2
    exit 1
  fi
done

if grep -Eq '^\s*axiom\s+' "$GEN_FILE"; then
  echo "ERROR: Extracted file contains unexpected axioms:" >&2
  grep -En '^\s*axiom\s+' "$GEN_FILE" >&2
  exit 1
fi

if [[ "$CHECK_MODE" -eq 1 ]]; then
  if [[ ! -f "$OUT_FILE" ]]; then
    echo "ERROR: Committed extraction file $OUT_FILE does not exist." >&2
    exit 1
  fi
  if ! diff -u "$OUT_FILE" "$GEN_FILE"; then
    echo "ERROR: Extracted Lean file is out of sync with Rust source! Run ./scripts/extract-rust.sh." >&2
    exit 1
  fi
  echo "==> Extraction check PASSED: lean/Magnetite/Extracted/MagnetiteCore.lean matches Rust source byte-for-byte."
else
  mkdir -p "$(dirname "$OUT_FILE")"
  cp "$GEN_FILE" "$OUT_FILE"
  echo "==> Updated $OUT_FILE ($(wc -l < "$OUT_FILE") lines, 0 axioms)."
fi

# --- MiniIR v2 + Verified Translation Validators (Gate 1 & Gate 2) ---
LLBC_V2_FILE="$TMP_DIR/magnetite_v2_core.llbc"
GEN_V2_DIR="$TMP_DIR/gen_v2"
mkdir -p "$GEN_V2_DIR"

echo "==> Running Charon on crates/magnetite-ir-v2 + crates/magnetite-v2-validator..."
V2_ROOTS=(
  magnetite_ir_v2::eval_v2_module
  magnetite_ir_v2::validate_v2_module
  magnetite_ir_v2::codec::encode_module_v2
  magnetite_ir_v2::codec::decode_module_v2
  magnetite_v2_validator::ir_opt::validate_ir_opt
  magnetite_v2_validator::ir_opt::extract_ir_branch_provenance
  magnetite_v2_validator::rv32i_val::validate_rv32i_v2
  magnetite_v2_validator::validate_v2_pipeline
  magnetite_v2_validator::rv32i_image::build_rv32i_v2_boot_image
  magnetite_v2_validator::rv32i_trace::extract_rv32i_v2_branch_trace
  magnetite_v2_validator::rv32i_trace::extract_rv32i_v2_boot_branch_trace
  magnetite_v2_validator::wasm_bin::decode_wasm_v2_module
  magnetite_v2_validator::wasm_val::validate_wasm_v2
  magnetite_v2_validator::validate_v2_wasm_pipeline
  magnetite_v2_validator::aarch64_isa::decode_a64_bytes
  magnetite_v2_validator::aarch64_val::validate_aarch64_v2
  magnetite_v2_validator::validate_v2_aarch64_pipeline
  magnetite_v2_validator::aarch64_image::build_aarch64_v2_boot_image
)
V2_START_FROM=()
for root in "${V2_ROOTS[@]}"; do
  V2_START_FROM+=(--start-from-if-exists "$root")
done
(
  cd "$ROOT_DIR"
  "$CHARON" cargo --preset=aeneas --sysroot default --merge-crates "${V2_START_FROM[@]}" \
    --dest-file "$LLBC_V2_FILE" \
    -- -p magnetite-ir-v2 -p magnetite-v2-validator
)

echo "==> Running Aeneas (Lean 4 backend) on MiniIR v2 + validators..."
"$AENEAS" -backend lean -use-lean-modules false -abort-on-error -warnings-as-errors \
  -dest "$GEN_V2_DIR" "$LLBC_V2_FILE"

GEN_V2_FILE="$GEN_V2_DIR/MagnetiteV2Core.lean"
if [[ ! -f "$GEN_V2_FILE" ]]; then
  echo "ERROR: Expected generated file $GEN_V2_FILE not found." >&2
  exit 1
fi

for root in "${V2_ROOTS[@]}"; do
  lean_name="${root//::/.}"
  lean_name="${lean_name#magnetite_ir_v2.}"
  if ! grep -Eq "^def ${lean_name//./\\.}( |\$)" "$GEN_V2_FILE"; then
    echo "ERROR: Extraction root $root is missing from the generated Lean file." >&2
    exit 1
  fi
done

if grep -Eq '^\s*axiom\s+' "$GEN_V2_FILE"; then
  echo "ERROR: Extracted V2 file contains unexpected axioms:" >&2
  grep -En '^\s*axiom\s+' "$GEN_V2_FILE" >&2
  exit 1
fi

if [[ "$CHECK_MODE" -eq 1 ]]; then
  if [[ ! -f "$OUT_V2_FILE" ]]; then
    echo "ERROR: Committed extraction file $OUT_V2_FILE does not exist." >&2
    exit 1
  fi
  if ! diff -u "$OUT_V2_FILE" "$GEN_V2_FILE"; then
    echo "ERROR: Extracted V2 Lean file is out of sync with Rust source! Run ./scripts/extract-rust.sh." >&2
    exit 1
  fi
  echo "==> Extraction check PASSED: lean/Magnetite/Extracted/MagnetiteV2Core.lean matches Rust source byte-for-byte."
else
  mkdir -p "$(dirname "$OUT_V2_FILE")"
  cp "$GEN_V2_FILE" "$OUT_V2_FILE"
  echo "==> Updated $OUT_V2_FILE ($(wc -l < "$OUT_V2_FILE") lines, 0 axioms)."
fi
