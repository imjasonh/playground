#!/usr/bin/env bash
# Checks that test-rust-apps.sh runs after `cargo test` for uatu-sdk: the
# tokio feature natively and for wasm32-wasip1, where spawn_blocking runs
# inline.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
rustup target add wasm32-wasip1
cargo clippy --locked --all-targets --features tokio -- -D warnings
cargo test --locked --features tokio
cargo clippy --locked --target wasm32-wasip1 --all-targets --features tokio -- -D warnings
