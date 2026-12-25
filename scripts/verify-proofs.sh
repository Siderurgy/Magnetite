#!/usr/bin/env bash
# Build all Magnetite Lean 4 proofs, run programmatic axiom auditing,
# verify zero Rust-to-Lean extraction drift, and independently recheck
# every Magnetite module with the pinned `lean4lean` kernel.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"

LEAN4LEAN_BIN="$ROOT_DIR/.tools/lean4lean/.lake/build/bin/lean4lean"
if [[ ! -x "$LEAN4LEAN_BIN" ]]; then
  echo "ERROR: lean4lean binary not found at $LEAN4LEAN_BIN. Run ./scripts/setup-tools.sh first." >&2
  exit 1
fi

echo "==> [1/4] Checking Rust-to-Lean extraction drift..."
"$ROOT_DIR/scripts/extract-rust.sh" --check

echo "==> [2/4] Checking for sorry / admit / custom axioms in lean/Magnetite/..."
python3 - "$ROOT_DIR/lean/Magnetite" <<'PY'
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])
bad = []
for p in sorted(root.rglob("*.lean")):
    if p.name == "AxiomAudit.lean":
        continue
    src = p.read_text()
    # Strip /- ... -/ block comments and -- line comments
    src = re.sub(r'/-.*?-/', '', src, flags=re.S)
    src = re.sub(r'--.*', '', src)
    for m in re.finditer(r'(?<![A-Za-z0-9_])(sorry|admit)(?![A-Za-z0-9_])', src):
        bad.append(f"{p}: forbidden token '{m.group(1)}'")
    for m in re.finditer(r'(?m)^\s*axiom\s+', src):
        bad.append(f"{p}: custom axiom declaration")
if bad:
    print("ERROR: Forbidden proof constructs found:", file=sys.stderr)
    for b in bad:
        print("  " + b, file=sys.stderr)
    sys.exit(1)
print("    0 sorry, 0 admit, 0 custom axioms in lean/Magnetite/")
PY

# Discover every Magnetite.* module from lean/Magnetite/**/*.lean so no transitive
# module or additional certificate can silently skip building or lean4lean rechecking.
ALL_MODULES=()
while IFS= read -r file; do
  rel="${file#"$ROOT_DIR/lean/"}"
  mod="${rel%.lean}"
  mod="${mod//\//.}"
  ALL_MODULES+=("$mod")
done < <(find "$ROOT_DIR/lean/Magnetite" -name '*.lean' | LC_ALL=C sort)

if [[ "${#ALL_MODULES[@]}" -eq 0 ]]; then
  echo "ERROR: No Lean modules found under lean/Magnetite/." >&2
  exit 1
fi
if [[ ! -f "$ROOT_DIR/lean/Magnetite/Certificates/SampleCert.lean" ]]; then
  echo "ERROR: Expected certificate lean/Magnetite/Certificates/SampleCert.lean is missing." >&2
  exit 1
fi
if [[ ! -f "$ROOT_DIR/lean/Magnetite/Certificates/SampleRv32iCert.lean" ]]; then
  echo "ERROR: Expected certificate lean/Magnetite/Certificates/SampleRv32iCert.lean is missing." >&2
  exit 1
fi
if [[ ! -f "$ROOT_DIR/lean/Magnetite/Certificates/SampleRv32iV2Cert.lean" ]]; then
  echo "ERROR: Expected certificate lean/Magnetite/Certificates/SampleRv32iV2Cert.lean is missing." >&2
  exit 1
fi
if [[ ! -f "$ROOT_DIR/lean/Magnetite/Certificates/SampleRv32iV2MemCert.lean" ]]; then
  echo "ERROR: Expected certificate lean/Magnetite/Certificates/SampleRv32iV2MemCert.lean is missing." >&2
  exit 1
fi
if [[ ! -f "$ROOT_DIR/lean/Magnetite/Certificates/SampleRv32iV2RecCert.lean" ]]; then
  echo "ERROR: Expected certificate lean/Magnetite/Certificates/SampleRv32iV2RecCert.lean is missing." >&2
  exit 1
fi
if [[ ! -f "$ROOT_DIR/lean/Magnetite/Certificates/SampleRv32iV2BootCert.lean" ]]; then
  echo "ERROR: Expected certificate lean/Magnetite/Certificates/SampleRv32iV2BootCert.lean is missing." >&2
  exit 1
fi
if [[ ! -f "$ROOT_DIR/lean/Magnetite/Certificates/SampleWasmV2Cert.lean" ]]; then
  echo "ERROR: Expected certificate lean/Magnetite/Certificates/SampleWasmV2Cert.lean is missing." >&2
  exit 1
fi
if [[ ! -f "$ROOT_DIR/lean/Magnetite/Certificates/SampleWasmV2MemCert.lean" ]]; then
  echo "ERROR: Expected certificate lean/Magnetite/Certificates/SampleWasmV2MemCert.lean is missing." >&2
  exit 1
fi
if [[ ! -f "$ROOT_DIR/lean/Magnetite/Certificates/SampleAArch64V2Cert.lean" ]]; then
  echo "ERROR: Expected certificate lean/Magnetite/Certificates/SampleAArch64V2Cert.lean is missing." >&2
  exit 1
fi
if [[ ! -f "$ROOT_DIR/lean/Magnetite/Certificates/SampleAArch64V2BootCert.lean" ]]; then
  echo "ERROR: Expected certificate lean/Magnetite/Certificates/SampleAArch64V2BootCert.lean is missing." >&2
  exit 1
fi
if [[ ! -f "$ROOT_DIR/lean/Magnetite/Certificates/SampleAArch64V2MemCert.lean" ]]; then
  echo "ERROR: Expected certificate lean/Magnetite/Certificates/SampleAArch64V2MemCert.lean is missing." >&2
  exit 1
fi

echo "==> [3/4] Building Lean 4 proofs and running programmatic AxiomAudit..."
(
  cd "$ROOT_DIR/lean"
  lake build Magnetite "${ALL_MODULES[@]}"
)

echo "==> [3b/4] Enforcing zero Lean warnings outside lean/Magnetite/Extracted/..."
python3 - "$ROOT_DIR/lean/.lake/build/lib/lean" Magnetite "${ALL_MODULES[@]}" <<'PY'
import json, pathlib, sys
build_dir = pathlib.Path(sys.argv[1])
modules = sys.argv[2:]
bad = []
checked = 0
for mod in modules:
    if mod.startswith("Magnetite.Extracted."):
        continue
    checked += 1
    trace_path = build_dir / (mod.replace(".", "/") + ".trace")
    if not trace_path.is_file():
        bad.append(f"{mod}: missing Lake build trace {trace_path}")
        continue
    data = json.loads(trace_path.read_text())
    for entry in data.get("log", []):
        lvl = entry.get("level", "")
        msg = entry.get("message", "")
        if lvl in ("warning", "error") or "warning:" in msg:
            bad.append(f"{mod}: [{lvl}] {msg}")
if bad:
    print("ERROR: Lean warnings detected outside lean/Magnetite/Extracted/:", file=sys.stderr)
    for b in bad:
        print("  " + b, file=sys.stderr)
    sys.exit(1)
print(f"    0 warnings across {checked} non-extracted Magnetite modules.")
PY

echo "==> [4/4] Independently rechecking every Magnetite module with lean4lean..."
(
  cd "$ROOT_DIR/lean"
  for mod in "${ALL_MODULES[@]}"; do
    echo "    lean4lean checking $mod ..."
    lake env "$LEAN4LEAN_BIN" "$mod"
  done
)

echo "==> Lean proofs, axiom audit, and lean4lean recheck passed."
