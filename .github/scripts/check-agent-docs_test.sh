#!/usr/bin/env bash
# Tests for check-agent-docs.sh, plus a check of the real repository.
# Run: bash .github/scripts/check-agent-docs_test.sh
set -euo pipefail

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
check="$repo_root/.github/scripts/check-agent-docs.sh"

failures=0
expect() {
  local label="$1" want="$2" got="$3"
  if [[ "$got" != "$want" ]]; then
    echo "FAIL: $label (got $got, want $want)" >&2
    failures=$((failures + 1))
  fi
}

passes() {
  if bash "$check" "$@" >/dev/null 2>&1; then echo pass; else echo fail; fi
}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Missing AGENTS.md fails.
expect "missing AGENTS.md fails" fail "$(passes "$tmp" 100)"

# Under limit passes.
printf 'hello world\n' >"$tmp/AGENTS.md"
expect "AGENTS.md under budget passes" pass "$(passes "$tmp" 100)"

# Exactly at limit passes.
python3 -c 'import sys; sys.stdout.write("a" * 100)' >"$tmp/AGENTS.md"
expect "AGENTS.md at exact budget passes" pass "$(passes "$tmp" 100)"

# One byte over limit fails.
python3 -c 'import sys; sys.stdout.write("a" * 101)' >"$tmp/AGENTS.md"
expect "AGENTS.md over budget fails" fail "$(passes "$tmp" 100)"

# Real repository check.
expect "the real repository AGENTS.md is within budget" pass "$(passes "$repo_root")"

if ((failures > 0)); then
  echo "$failures test(s) failed" >&2
  exit 1
fi
echo "ok - check-agent-docs.sh"
