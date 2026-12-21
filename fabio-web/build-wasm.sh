#!/usr/bin/env bash
# Rebuild vendor/fabio_wasm.wasm from ../fabio/crates/fabio-wasm.
#
# Requires: rustup target add wasm32-unknown-unknown
# Zero wasm-bindgen-cli dependency: uses plain C-ABI exports over linear memory.
set -euo pipefail
cd "$(dirname "$0")"

cargo build --manifest-path ../fabio/Cargo.toml \
  -p fabio-wasm \
  --release \
  --target wasm32-unknown-unknown \
  --locked

cp ../fabio/target/wasm32-unknown-unknown/release/fabio_wasm.wasm vendor/fabio_wasm.wasm
ls -lh vendor/fabio_wasm.wasm
