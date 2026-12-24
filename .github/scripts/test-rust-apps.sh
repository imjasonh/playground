#!/usr/bin/env bash
# Format-check, lint, build, and test the Rust apps listed in RUST_APPS as JSON.
#
# Each app's toolchain comes from its rust-toolchain.toml (rustup honors it),
# or is the stable default when it has none. A crate without one that sets
# `rust-version` in its Cargo.toml is also checked with that release.
# Cloudflare Worker apps (those with a wrangler.toml) additionally get clippy
# and a release build for the wasm32-unknown-unknown target.
#
# Every app builds into one target directory. Cargo keys each artifact by
# crate, version, features, profile, and compiler, so apps that depend on the
# same crates compile them once, and the job holds one copy of the artifacts
# instead of one for each app. A second Worker's wasm build takes seconds
# instead of the half minute a first one takes. test.yml caches this directory
# across runs. Incremental compilation is off because a CI run compiles each
# unit once, and the incremental files are large.
#
# CARGO_INSTALL_ROOT, when set, is where `cargo install` puts the tools that a
# Worker's wrangler.toml installs (worker-build). test.yml caches that
# directory, so the install is a no-op after the first run.
set -uo pipefail

export CARGO_INCREMENTAL=0
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-${RUNNER_TEMP:-/tmp}/cargo-target}"
if [ -n "${CARGO_INSTALL_ROOT:-}" ]; then
  mkdir -p "$CARGO_INSTALL_ROOT/bin"
  export PATH="$CARGO_INSTALL_ROOT/bin:$PATH"
fi

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$repo_root"

mapfile -t apps < <(printf '%s' "${RUST_APPS:-[]}" | jq -r '.[]')

if [ "${#apps[@]}" -eq 0 ]; then
  echo "No Rust apps changed. Nothing to test."
  exit 0
fi

result=0
for app in "${apps[@]}"; do
  echo "::group::Lint, build, and test ${app}"

  if (
    cd "$app"
    cargo fmt --check
  ); then
    echo "${app}: formatting ok"
  else
    echo "::error title=Rust formatting failed::${app}: cargo fmt --check"
    result=1
  fi

  if (
    cd "$app"
    cargo clippy --locked --all-targets -- -D warnings
  ); then
    echo "${app}: clippy passed"
  else
    echo "::error title=Rust clippy failed::${app}: cargo clippy --locked --all-targets -- -D warnings"
    result=1
  fi

  if (
    cd "$app"
    cargo test --locked
  ); then
    echo "${app}: tests passed"
  else
    echo "::error title=Rust tests failed::${app}: cargo test --locked"
    result=1
  fi

  # A crate that declares its minimum supported Rust version instead of
  # pinning a toolchain must keep building with that release.
  msrv=$(sed -n 's/^rust-version = "\([0-9.]*\)"$/\1/p' "$app/Cargo.toml")
  if [ -n "$msrv" ] && [ ! -f "$app/rust-toolchain.toml" ]; then
    if (
      cd "$app"
      rustup toolchain install "$msrv" --profile minimal --no-self-update
      cargo "+$msrv" check --locked --all-targets
    ); then
      echo "${app}: builds with Rust ${msrv}"
    else
      echo "::error title=Rust MSRV check failed::${app}: cargo +${msrv} check --locked --all-targets"
      result=1
    fi
  fi

  # An app with checks that the commands above don't reach, such as builds
  # with other Cargo features or targets, runs them from scripts/ci.sh.
  if [ -f "$app/scripts/ci.sh" ]; then
    if (
      cd "$app"
      bash scripts/ci.sh
    ); then
      echo "${app}: scripts/ci.sh passed"
    else
      echo "::error title=Rust app checks failed::${app}: scripts/ci.sh"
      result=1
    fi
  fi

  # Cloudflare Worker apps compile to wasm; verify the deployable artifact too.
  # Plain `cargo build --target wasm32` is not enough: deploy runs wrangler's
  # [build] command (`worker-build`) with the pinned Wrangler, after
  # wrangler-action creates a package.json in the app dir. Exercise the same
  # path here so a green Test means deploy can build.
  if [ -f "$app/wrangler.toml" ]; then
    # Bash ignores `set -e` inside an `if` condition, so run the subshell as its
    # own command and check its status afterward.
    (
      set -euo pipefail
      cd "$app"
      rustup target add wasm32-unknown-unknown
      cargo clippy --locked --target wasm32-unknown-unknown -- -D warnings
      cargo build --locked --release --target wasm32-unknown-unknown
      bash "$repo_root/.github/scripts/check-worker-deploy-build.sh"
    )
    worker_status=$?
    if [ "$worker_status" -eq 0 ]; then
      echo "${app}: wasm + wrangler deploy --dry-run passed"
    else
      echo "::error title=Rust Worker build failed::${app}: wasm32 clippy/build or wrangler deploy --dry-run"
      result=1
    fi
  fi

  echo "::endgroup::"
done

exit "$result"
