#!/usr/bin/env bash
# Format-check, lint, test, check determinism, and run a coverage-guided uatu
# exploration campaign for one uatu-enabled codebase (<app>/uatu/Cargo.toml).
#
# Usage:
#   test-uatu-app.sh APP
set -euo pipefail

app="${1:?usage: test-uatu-app.sh APP}"
repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
harness_dir="$repo_root/$app/uatu"

if [[ ! -f "$harness_dir/Cargo.toml" ]]; then
  echo "test-uatu-app.sh: no uatu harness at $harness_dir/Cargo.toml" >&2
  exit 1
fi

export CARGO_INCREMENTAL=0
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$harness_dir/target}"

cd "$harness_dir"

rustup target add wasm32-unknown-unknown
rustup component add clippy rustfmt

if [[ -f guest/Cargo.toml ]]; then
  (
    cd guest
    cargo fmt --check
    cargo clippy --locked --target wasm32-unknown-unknown -- -D warnings
  )
fi

cargo fmt --check
cargo clippy --locked --release --all-targets -- -D warnings
cargo test --locked --release
cargo run --locked --release -- check-determinism --seed 42 --steps 150

explore_args=(explore --seed 1 --branches 40 --steps 200 --workers 3)
if [[ -n "${UATU_RECIPE_PATH:-}" ]]; then
  explore_args+=(--save-recipe "$UATU_RECIPE_PATH")
fi
cargo run --locked --release -- "${explore_args[@]}"
