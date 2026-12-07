#!/usr/bin/env bash
# Run the uatu checks for one uatu-enabled codebase.
#
# An app with a Rust harness (<app>/uatu/Cargo.toml) gets format checks,
# lints, tests, a determinism check, and a coverage-guided exploration
# campaign. A Go app that requires the uatu Go SDK gets
# `GOOS=wasip1 GOARCH=wasm go test -exec 'uatu exec'` over each package whose
# tests import the SDK. A Rust app that depends on the uatu Rust SDK gets
# `cargo test --target wasm32-wasip1` with `uatu exec` as the runner, over
# each integration test that calls the SDK.
#
# Failing runs write replay recipes to the failure database UATU_DB when it
# is set.
#
# Usage:
#   test-uatu-app.sh APP
set -euo pipefail

app="${1:?usage: test-uatu-app.sh APP}"
repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
harness_dir="$repo_root/$app/uatu"
sdk=github.com/imjasonh/playground/uatu/go
rust_sdk_dep='path[[:space:]]*=[[:space:]]*"\.\./uatu/rust/?"'

export CARGO_INCREMENTAL=0
if [[ -n "${UATU_DB:-}" ]]; then
  mkdir -p "$UATU_DB"
fi

# build_uatu builds the uatu CLI and prints its path.
build_uatu() {
  export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$repo_root/uatu/target}"
  (cd "$repo_root/uatu" && cargo build --locked --release >&2)
  echo "$CARGO_TARGET_DIR/release/uatu"
}

test_go_app() {
  local mod_dir="$1"
  local uatu
  uatu=$(build_uatu)

  cd "$mod_dir"
  local listed pkgs
  # go list runs on its own so that set -e stops on its failure.
  listed=$(go list -f '{{.ImportPath}} {{join .TestImports " "}} {{join .XTestImports " "}}' ./...)
  mapfile -t pkgs < <(
    awk -v sdk="$sdk" '{ for (i = 2; i <= NF; i++) if ($i == sdk) { print $1; next } }' <<<"$listed"
  )
  if ((${#pkgs[@]} == 0)); then
    echo "test-uatu-app.sh: no package in $app has tests that import $sdk" >&2
    exit 1
  fi
  # A fixed seed keeps CI reproducible, as the Rust harnesses' --seed does.
  UATU_SEED="${UATU_SEED:-1}" GOOS=wasip1 GOARCH=wasm \
    go test -exec "$uatu exec" "${pkgs[@]}"

  if [[ -f "$mod_dir/k8ssim/go.mod" ]]; then
    (cd "$mod_dir/k8ssim" && go test -v ./...)
    (
      cd "$repo_root/uatu"
      cargo test --locked --release --test cluster_test \
        unmodified_atecontroller_runs_against_simulated_k8s_in_uatu_cluster -- --ignored --nocapture
      cargo test --locked --release --test cluster_test \
        unmodified_pool_and_atecontroller_end_to_end_in_uatu_cluster -- --ignored --nocapture
    )
  fi
}

test_rust_sdk_app() {
  local uatu
  uatu=$(build_uatu)

  cd "$repo_root/$app"
  rustup target add wasm32-wasip1
  local tests=() file
  for file in tests/*.rs; do
    if [[ -f "$file" ]] && grep -q 'uatu::' "$file"; then
      tests+=(--test "$(basename "$file" .rs)")
    fi
  done
  if ((${#tests[@]} == 0)); then
    echo "test-uatu-app.sh: no test in $app/tests calls the uatu Rust SDK" >&2
    exit 1
  fi
  UATU_SEED="${UATU_SEED:-1}" CARGO_TARGET_WASM32_WASIP1_RUNNER="$uatu exec" \
    cargo test --locked --target wasm32-wasip1 "${tests[@]}"
}

test_rust_harness() {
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

  local explore_args=(explore --seed 1 --branches 40 --steps 200 --workers 3)
  if [[ -n "${UATU_DB:-}" ]]; then
    explore_args+=(--db "$UATU_DB")
  fi
  cargo run --locked --release -- "${explore_args[@]}"
}

if [[ -f "$harness_dir/Cargo.toml" ]]; then
  test_rust_harness
elif [[ -f "$harness_dir/go.mod" ]] && grep "$sdk " "$harness_dir/go.mod" | grep -qv '// indirect'; then
  test_go_app "$harness_dir"
elif [[ -f "$repo_root/$app/go.mod" ]] && grep "$sdk " "$repo_root/$app/go.mod" | grep -qv '// indirect'; then
  test_go_app "$repo_root/$app"
elif [[ -f "$repo_root/$app/Cargo.toml" ]] && grep -Eq "$rust_sdk_dep" "$repo_root/$app/Cargo.toml"; then
  test_rust_sdk_app
else
  echo "test-uatu-app.sh: $app has no uatu harness ($harness_dir/Cargo.toml or $harness_dir/go.mod) and uses neither SDK" >&2
  exit 1
fi
