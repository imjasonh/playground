#!/usr/bin/env bash
# Checks that test-rust-apps.sh runs after `cargo test` for uatu-sdk: the
# wasm32-wasip1 build at the crate's rust-version, since that target's code
# is what sets it.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
msrv=$(sed -n 's/^rust-version = "\([0-9.]*\)"$/\1/p' Cargo.toml)
rustup toolchain install "$msrv" --profile minimal --no-self-update --target wasm32-wasip1
cargo "+$msrv" check --locked --target wasm32-wasip1 --all-targets
