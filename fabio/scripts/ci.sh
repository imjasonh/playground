#!/usr/bin/env bash
# Extra CI checks for fabio (invoked automatically by .github/scripts/test-rust-apps.sh):
# Installs a headless slicer (prusa-slicer) on Ubuntu runners if not already present,
# then generates and slices the all-features 3MF suite end-to-end (including exhaustive
# DST + Paranoid 3MF round-trip + real G-code slicing) to catch 3MF / slicer regressions.
set -euo pipefail

if ! command -v orca-slicer >/dev/null 2>&1 && ! command -v prusa-slicer >/dev/null 2>&1; then
  if command -v apt-get >/dev/null 2>&1 && command -v sudo >/dev/null 2>&1; then
    echo "Installing prusa-slicer for headless 3MF slicing smoke tests..."
    sudo apt-get update -qq
    sudo apt-get install -y -qq --no-install-recommends prusa-slicer
  fi
fi

FABIO_REQUIRE_SLICER=1 cargo run --locked -p fabio --example all_features_3mf_suite
