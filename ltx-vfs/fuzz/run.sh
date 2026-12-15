#!/usr/bin/env bash
# Fuzzes each target for FUZZ_SECONDS seconds (default 30) with cargo-fuzz and
# the nightly toolchain in FUZZ_TOOLCHAIN (default nightly-2026-11-09),
# starting from the committed seeds. New inputs go to corpus/, which git
# ignores. Fails if any target finds an input that panics, hangs for 10
# seconds, or allocates more than 256 MB at once.
#
# Usage: fuzz/run.sh [TARGET...]

set -euo pipefail

fuzz="$(cd "$(dirname "$0")" && pwd)"
seconds="${FUZZ_SECONDS:-30}"
targets=("$@")
if ((${#targets[@]} == 0)); then
  targets=(ltx_segment metadata)
fi

cd "${fuzz}"
for t in "${targets[@]}"; do
  mkdir -p "corpus/${t}"
  echo "--- fuzzing ${t} for ${seconds}s"
  cargo "+${FUZZ_TOOLCHAIN:-nightly-2026-11-09}" fuzz run "${t}" "corpus/${t}" "seeds/${t}" -- \
    -max_total_time="${seconds}" -max_len=65536 -timeout=10 -malloc_limit_mb=256 \
    -print_final_stats=1
done
