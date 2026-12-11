#!/usr/bin/env bash
set -euo pipefail

# Reproducible installation of pinned formal verification tools for Magnetite Milestone 1.
# Tools are installed into .tools/ (gitignored) and ~/.elan / ~/.rustup.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TOOLS_DIR="$ROOT_DIR/.tools"
DOWNLOADS_DIR="$TOOLS_DIR/downloads"

LEAN_TOOLCHAIN="leanprover/lean4:v4.36.0"
# elan v4.5.0
ELAN_REV="36ddaff586712bd1b667caf5ee2a55137eb5a89a"
ELAN_INIT_SHA256="a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53"
# Must match the `rust-toolchain` file bundled in the Aeneas release (checked below).
CHARON_RUST_TOOLCHAIN="nightly-2026-11-25"
AENEAS_TAG="nightly-2026.12.06-7d2dc39"
LEAN4LEAN_REV="23fd0341e823a332ce5df21a1897c8afcbf34471"

AENEAS_RELEASE_URL="https://github.com/AeneasVerif/aeneas/releases/download/${AENEAS_TAG}"

# Per-platform Aeneas release archives: the Aeneas + Charon binaries, and the prebuilt
# Aeneas Lean library. SHA-256 values are those published with the release.
case "$(uname -s)/$(uname -m)" in
  Darwin/arm64)
    AENEAS_ARCHIVE_NAME="aeneas-macos-aarch64.tar.gz"
    AENEAS_ARCHIVE_SHA256="46422ac0c5bb2d4c70ab97ec31adb7a60412ce94aaf8446f55d19a68db448612"
    AENEAS_LEAN_ARCHIVE_NAME="lean-build-aeneas-arm64-apple-darwin24.6.0.tar.gz"
    AENEAS_LEAN_ARCHIVE_SHA256="566d48820242923646b5c7b3b872f9a82d2c7e444a27e0c2025495d591fb94af"
    ;;
  Linux/x86_64)
    AENEAS_ARCHIVE_NAME="aeneas-linux-x86_64.tar.gz"
    AENEAS_ARCHIVE_SHA256="c9f6cd72aa7c83dee711df34cea76002f34b03729bc60b7f74166725226c6225"
    AENEAS_LEAN_ARCHIVE_NAME="lean-build-aeneas-x86_64-unknown-linux-gnu.tar.gz"
    AENEAS_LEAN_ARCHIVE_SHA256="c15ab0001e15280387d229f8aa3273abc97a7c7edc215596d5965ab153c87b6e"
    ;;
  Linux/aarch64 | Linux/arm64)
    AENEAS_ARCHIVE_NAME="aeneas-linux-aarch64.tar.gz"
    AENEAS_ARCHIVE_SHA256="94f7589797ac381915c5b4478320ae91948d393463c877cae4c2641a07fcdfec"
    AENEAS_LEAN_ARCHIVE_NAME="lean-build-aeneas-aarch64-unknown-linux-gnu.tar.gz"
    AENEAS_LEAN_ARCHIVE_SHA256="eb3705eea468eb9b2b46815f05ad96d2174e3fa2dcfffe862736fa3be03bc56a"
    ;;
  *)
    echo "ERROR: No pinned Aeneas release for $(uname -s)/$(uname -m)." >&2
    echo "Supported: macOS arm64, Linux x86_64, Linux aarch64." >&2
    exit 1
    ;;
esac

verify_sha256() {
  local file="$1"
  local expected="$2"
  local actual
  if command -v sha256sum >/dev/null 2>&1; then
    actual="$(sha256sum "$file" | awk '{print $1}')"
  else
    actual="$(shasum -a 256 "$file" | awk '{print $1}')"
  fi
  if [[ "$actual" != "$expected" ]]; then
    echo "ERROR: SHA-256 mismatch for $file" >&2
    echo "  expected: $expected" >&2
    echo "  actual:   $actual" >&2
    exit 1
  fi
}

mkdir -p "$DOWNLOADS_DIR"

export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"

if ! command -v elan >/dev/null 2>&1; then
  echo "==> Installing elan with $LEAN_TOOLCHAIN..."
  ELAN_INIT="$DOWNLOADS_DIR/elan-init.sh"
  curl --proto '=https' --tlsv1.2 -sSfL -o "$ELAN_INIT" \
    "https://raw.githubusercontent.com/leanprover/elan/${ELAN_REV}/elan-init.sh"
  verify_sha256 "$ELAN_INIT" "$ELAN_INIT_SHA256"
  sh "$ELAN_INIT" -y --default-toolchain "$LEAN_TOOLCHAIN" --no-modify-path
fi
elan toolchain install "$LEAN_TOOLCHAIN"

if ! rustup toolchain list | grep -q "^${CHARON_RUST_TOOLCHAIN}"; then
  echo "==> Installing Rust toolchain ${CHARON_RUST_TOOLCHAIN} for Charon..."
  rustup toolchain install "$CHARON_RUST_TOOLCHAIN" --profile minimal \
    --component rustc-dev --component rust-src --component llvm-tools
fi

AENEAS_ARCHIVE="$DOWNLOADS_DIR/$AENEAS_ARCHIVE_NAME"
AENEAS_LEAN_ARCHIVE="$DOWNLOADS_DIR/$AENEAS_LEAN_ARCHIVE_NAME"
if [[ ! -f "$AENEAS_ARCHIVE" ]]; then
  echo "==> Downloading Aeneas ($AENEAS_TAG)..."
  curl -fL -o "$AENEAS_ARCHIVE" "$AENEAS_RELEASE_URL/$AENEAS_ARCHIVE_NAME"
fi
verify_sha256 "$AENEAS_ARCHIVE" "$AENEAS_ARCHIVE_SHA256"

if [[ ! -f "$AENEAS_LEAN_ARCHIVE" ]]; then
  echo "==> Downloading prebuilt Aeneas Lean library ($AENEAS_TAG)..."
  curl -fL -o "$AENEAS_LEAN_ARCHIVE" "$AENEAS_RELEASE_URL/$AENEAS_LEAN_ARCHIVE_NAME"
fi
verify_sha256 "$AENEAS_LEAN_ARCHIVE" "$AENEAS_LEAN_ARCHIVE_SHA256"

if [[ ! -x "$TOOLS_DIR/aeneas/aeneas" ]]; then
  mkdir -p "$TOOLS_DIR/aeneas"
  tar -xzf "$AENEAS_ARCHIVE" -C "$TOOLS_DIR/aeneas"
  tar -xzf "$AENEAS_LEAN_ARCHIVE" -C "$TOOLS_DIR/aeneas/backends/lean"
fi

BUNDLED_CHANNEL="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$TOOLS_DIR/aeneas/rust-toolchain")"
if [[ "$BUNDLED_CHANNEL" != "$CHARON_RUST_TOOLCHAIN" ]]; then
  echo "ERROR: Aeneas release bundles Rust toolchain '$BUNDLED_CHANNEL', expected '$CHARON_RUST_TOOLCHAIN'." >&2
  exit 1
fi

# Prebuilt Mathlib `.olean` files from Mathlib's build cache, for the Mathlib revision pinned in
# lean/lake-manifest.json. Without this, `lake build` compiles Mathlib from source. These files
# are not checked against a pinned digest here and are not rechecked by lean4lean.
echo "==> Fetching prebuilt Mathlib..."
(
  cd "$ROOT_DIR/lean"
  lake exe cache get
)

if [[ ! -x "$TOOLS_DIR/lean4lean/.lake/build/bin/lean4lean" ]]; then
  echo "==> Building lean4lean ($LEAN4LEAN_REV)..."
  rm -rf "$TOOLS_DIR/lean4lean"
  git clone https://github.com/digama0/lean4lean.git "$TOOLS_DIR/lean4lean"
  (
    cd "$TOOLS_DIR/lean4lean"
    git checkout "$LEAN4LEAN_REV"
    lake build lean4lean
  )
fi

echo "==> All pinned verification tools ready:"
echo "  Lean:      $(lean --version)"
echo "  Aeneas:    $("$TOOLS_DIR/aeneas/aeneas" -version)"
echo "  Rust:      $(rustc --version)"
echo "  Charon rs: $(rustup run "$CHARON_RUST_TOOLCHAIN" rustc --version)"
echo "  lean4lean: $TOOLS_DIR/lean4lean/.lake/build/bin/lean4lean (rev $LEAN4LEAN_REV)"
