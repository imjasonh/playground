#!/usr/bin/env bash
# Checks that test-rust-apps.sh runs after `cargo test` for ltx-vfs: builds
# with Cargo features and targets that the default build leaves out.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

rustup target add wasm32-unknown-unknown
cargo clippy --locked --target wasm32-unknown-unknown --no-default-features -- -D warnings

features=prometheus,analytics-engine,otel
cargo clippy --locked --all-targets --features "$features" -- -D warnings
cargo clippy --locked --target wasm32-unknown-unknown --no-default-features --features "$features" -- -D warnings
cargo test --locked --features "$features" --lib metrics

cargo run --locked --bin ltx-bench -- --run-id ci --compact --txs 200 --batch-size 50 \
  --db-mb 2 --cold-samples 5 --readers 2 --reads-per-reader 20 --lease-ttl-ms 1000 \
  --failover-poll-ms 250 --hotpath-queries 5 --slo bench/slo-smoke.json --out /dev/null
