#!/usr/bin/env bash
# Checks that test-rust-apps.sh runs after `cargo test` for ltx-vfs: builds
# with Cargo features and targets that the default build leaves out.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

rustup target add wasm32-unknown-unknown
cargo clippy --locked --target wasm32-unknown-unknown --no-default-features -- -D warnings
cargo clippy --locked --all-targets --features async-http -- -D warnings
cargo test --locked --features async-http --lib async_http
