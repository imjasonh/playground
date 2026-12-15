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

# The Go example drives the server through an HTTP database/sql driver.
cargo build --locked --features server --bin ltx-vfs-server
LTX_VFS_SERVER="$(realpath -m "${CARGO_TARGET_DIR:-target}")/debug/ltx-vfs-server"
export LTX_VFS_SERVER
(
  cd examples/go
  go vet ./...
  go test -race -count=1 ./...
)

# The browser feature: native tests of its pure logic, then the wasm build and
# its tests in headless Chrome.
cargo clippy --locked --features browser --all-targets -- -D warnings
cargo test --locked --features browser --lib browser::
cargo clippy --locked --target wasm32-unknown-unknown --no-default-features --features browser -- -D warnings
cargo clippy --locked --target wasm32-unknown-unknown --no-default-features --features browser --lib --tests -- -D warnings

if [[ -z "${CHROMEDRIVER:-}" ]]; then
  if [[ -n "${CHROMEWEBDRIVER:-}" && -x "${CHROMEWEBDRIVER}/chromedriver" ]]; then
    export CHROMEDRIVER="${CHROMEWEBDRIVER}/chromedriver"
  elif command -v chromedriver >/dev/null; then
    CHROMEDRIVER="$(command -v chromedriver)"
    export CHROMEDRIVER
  elif [[ -n "${CI:-}" ]]; then
    echo "ltx-vfs: chromedriver not found; set CHROMEDRIVER" >&2
    exit 1
  else
    echo "ltx-vfs: chromedriver not found; skipping the headless Chrome tests" >&2
    exit 0
  fi
fi

# wasm-bindgen-test-runner must match the wasm-bindgen crate exactly.
wasm_bindgen_version="$(awk '/^name = "wasm-bindgen"$/ { getline; print }' Cargo.lock | cut -d'"' -f2)"
if [[ "$(wasm-bindgen-test-runner --version 2>/dev/null)" != "wasm-bindgen-test-runner ${wasm_bindgen_version}" ]]; then
  CARGO_TARGET_DIR="$(mktemp -d)" cargo install wasm-bindgen-cli --version "${wasm_bindgen_version}" --locked
fi
CARGO_TARGET_WASM32_UNKNOWN_UNKNOWN_RUNNER=wasm-bindgen-test-runner \
  cargo test --locked --target wasm32-unknown-unknown --no-default-features --features browser --lib browser::
cargo clippy --locked --all-targets --features async-http -- -D warnings
cargo test --locked --features async-http --lib async_http
