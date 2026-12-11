#!/usr/bin/env bash
set -euo pipefail

# Extract the Rust evaluator (`magnetite-ir`) and backend cores (`magnetite-wasm-core`,
# `magnetite-rv32i-core`) into Lean 4 using pinned Charon + Aeneas.
# Pass `--check` to verify that the committed Lean extraction matches the Rust source with zero drift.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CHARON="$ROOT_DIR/.tools/aeneas/charon"
AENEAS="$ROOT_DIR/.tools/aeneas/aeneas"
OUT_FILE="$ROOT_DIR/lean/Magnetite/Extracted/MagnetiteCore.lean"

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
  "$CHARON" cargo --preset=aeneas --merge-crates "${START_FROM[@]}" \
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
