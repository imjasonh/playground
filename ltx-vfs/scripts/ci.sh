#!/usr/bin/env bash
# Checks that test-rust-apps.sh runs after `cargo test` for ltx-vfs: builds
# with Cargo features and targets that the default build leaves out.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

rustup target add wasm32-unknown-unknown
cargo clippy --locked --target wasm32-unknown-unknown --no-default-features -- -D warnings

# Cloudflare Workers runtime: the workers feature on wasm32, its pure logic
# natively, the Worker template, and the TypeScript client.
cargo clippy --locked --target wasm32-unknown-unknown --no-default-features --features workers -- -D warnings
cargo test --locked --features workers --lib workers
(
  cd templates/worker
  cargo clippy --locked --release -- -D warnings
  cargo build --locked --release
  target_dir="${CARGO_TARGET_DIR:-target}"
  node ../../scripts/check-wasm-imports.mjs \
    "${target_dir}/wasm32-unknown-unknown/release/ltx_vfs_worker.wasm"
)
(
  cd sdk/worker
  npm ci --no-audit --no-fund
  npm test
)

cargo clippy --locked --all-targets --features memmap2 -- -D warnings
cargo test --locked --features memmap2 --lib tier2_slab

cargo clippy --locked --all-targets --features server -- -D warnings
cargo test --locked --features server --lib server::
