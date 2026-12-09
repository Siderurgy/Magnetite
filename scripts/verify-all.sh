#!/usr/bin/env bash
# Full verification pipeline:
#   1. Rust workspace tests (unit tests, SpaceWasm/Wasmi, Sail v0.17/rrs-lib, rustc_codegen_magnetite)
#   2. Committed artifact, manifest, and Lean certificate match fresh CLI output byte-for-byte
#   3. Extraction drift check, Lean proof build, axiom audit, lean4lean recheck
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"

echo "==> Step 1/3: Running Rust workspace tests..."
(
  cd "$ROOT_DIR"
  cargo test --workspace
)

echo ""
echo "==> Step 2/3: Checking committed artifact, manifest, and Lean certificate against CLI output..."
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT
(
  cd "$ROOT_DIR"
  cargo run --quiet -p magnetite-cli -- compile clamp_u32 \
    --out-wasm "$TMP_DIR/clamp_u32.wasm" \
    --out-manifest "$TMP_DIR/clamp_u32.manifest.json" \
    --emit-cert "$TMP_DIR/SampleCert.lean" \
    --cert-ns Magnetite.Certificates.SampleCert
  cargo run --quiet -p magnetite-cli -- compile-rv32i clamp_u32 \
    --out-bin "$TMP_DIR/clamp_u32.rv32i.bin" \
    --out-elf "$TMP_DIR/clamp_u32.rv32i.elf" \
    --out-manifest "$TMP_DIR/clamp_u32.rv32i.manifest.json" \
    --emit-cert "$TMP_DIR/SampleRv32iCert.lean" \
    --cert-ns Magnetite.Certificates.SampleRv32iCert
  cargo run --quiet -p magnetite-cli -- compile-rv32i-v2 gcd_plus_one \
    --out-bin "$TMP_DIR/gcd_plus_one.rv32i.v2.bin" \
    --out-elf "$TMP_DIR/gcd_plus_one.rv32i.v2.elf" \
    --out-manifest "$TMP_DIR/gcd_plus_one.rv32i.v2.manifest.json" \
    --emit-cert "$TMP_DIR/SampleRv32iV2Cert.lean" \
    --cert-ns Magnetite.Certificates.SampleRv32iV2Cert
)

check_committed() {
  local generated="$1"
  local committed="$2"
  if [[ ! -f "$ROOT_DIR/$committed" ]]; then
    echo "ERROR: Committed file $committed is missing." >&2
    exit 1
  fi
  if ! cmp -s "$generated" "$ROOT_DIR/$committed"; then
    echo "ERROR: Generated output differs from committed $committed" >&2
    diff -u "$ROOT_DIR/$committed" "$generated" || true
    exit 1
  fi
  echo "    $committed matches CLI output byte-for-byte."
}

check_committed "$TMP_DIR/clamp_u32.wasm" "artifacts/clamp_u32.wasm"
check_committed "$TMP_DIR/clamp_u32.manifest.json" "artifacts/clamp_u32.manifest.json"
check_committed "$TMP_DIR/SampleCert.lean" "lean/Magnetite/Certificates/SampleCert.lean"
check_committed "$TMP_DIR/clamp_u32.rv32i.bin" "artifacts/clamp_u32.rv32i.bin"
check_committed "$TMP_DIR/clamp_u32.rv32i.elf" "artifacts/clamp_u32.rv32i.elf"
check_committed "$TMP_DIR/clamp_u32.rv32i.manifest.json" "artifacts/clamp_u32.rv32i.manifest.json"
check_committed "$TMP_DIR/SampleRv32iCert.lean" "lean/Magnetite/Certificates/SampleRv32iCert.lean"
check_committed "$TMP_DIR/gcd_plus_one.rv32i.v2.bin" "artifacts/gcd_plus_one.rv32i.v2.bin"
check_committed "$TMP_DIR/gcd_plus_one.rv32i.v2.elf" "artifacts/gcd_plus_one.rv32i.v2.elf"
check_committed "$TMP_DIR/gcd_plus_one.rv32i.v2.manifest.json" "artifacts/gcd_plus_one.rv32i.v2.manifest.json"
check_committed "$TMP_DIR/SampleRv32iV2Cert.lean" "lean/Magnetite/Certificates/SampleRv32iV2Cert.lean"

echo ""
echo "==> Step 3/3: Running extraction drift check, Lean proofs, axiom audit, and lean4lean recheck..."
"$ROOT_DIR/scripts/verify-proofs.sh"

echo ""
echo "==> Verification pipeline passed."
