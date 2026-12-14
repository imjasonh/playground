#!/usr/bin/env bash
# Build the browser Wasm bundle for ../diloco/wasm/ using wasm-bindgen.
set -euo pipefail

cd "$(dirname "$0")/.."

rustup target add wasm32-unknown-unknown
cargo build --profile wasm-release \
  --no-default-features \
  --features browser-wasm \
  --target wasm32-unknown-unknown

if ! command -v wasm-bindgen >/dev/null 2>&1; then
  cargo install -q "wasm-bindgen-cli@$(cargo pkgid wasm-bindgen | cut -d@ -f2)"
fi

mkdir -p ../diloco/vendor/diloco_wasm
wasm-bindgen \
  --target web \
  --out-dir ../diloco/vendor/diloco_wasm \
  target/wasm32-unknown-unknown/wasm-release/diloco_server.wasm
rm -f ../diloco/vendor/diloco_wasm/.gitignore
