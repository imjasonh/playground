#!/usr/bin/env bash
# Checks that test-rust-apps.sh runs after `cargo test` for ltx-vfs: builds
# with Cargo features and targets that the default build leaves out.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

rustup target add wasm32-unknown-unknown
cargo clippy --locked --target wasm32-unknown-unknown --no-default-features -- -D warnings

cargo clippy --locked --all-targets --features memmap2 -- -D warnings
cargo test --locked --features memmap2 --lib tier2_slab

cargo clippy --locked --all-targets --features server -- -D warnings
cargo test --locked --features server --lib server::
