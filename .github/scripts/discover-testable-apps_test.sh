#!/usr/bin/env bash
# Tests for testable app discovery.
# Run: bash .github/scripts/discover-testable-apps_test.sh
set -euo pipefail

script_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
discover="$script_dir/discover-testable-apps.sh"

failures=0
assert_eq() {
  local got="$1" want="$2" label="$3"
  if [[ "$got" != "$want" ]]; then
    echo "FAIL: $label" >&2
    echo "  got:  $got" >&2
    echo "  want: $want" >&2
    failures=$((failures + 1))
  fi
}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"

app() {
  local name="$1" script="$2"
  shift 2
  mkdir -p "$name"
  printf '{"scripts":{%s}}\n' "$script" >"$name/package.json"
  for file in "$@"; do
    touch "$name/$file"
  done
}

app browser '"test":"node --test"' index.html
app browser-untested '"build":"true"' index.html
app js-worker '"test":"node --test"' wrangler.toml
app rust-worker '"test":"node --test"' wrangler.toml Cargo.toml
app library '"test":"node --test"'
app .hidden '"test":"node --test"' index.html

assert_eq "$(bash "$discover" --all)" '["browser","js-worker"]' "--all"
assert_eq "$(bash "$discover" --from-changes js-worker/src/index.js)" '["js-worker"]' "JavaScript Worker source"
assert_eq "$(bash "$discover" --from-changes rust-worker/src/lib.rs library/index.js)" '[]' "Rust Worker and library"
assert_eq "$(bash "$discover" --from-changes browser/app.js browser/style.css README.md)" '["browser"]' "browser app, deduplicated"

if ((failures > 0)); then
  echo "$failures test(s) failed" >&2
  exit 1
fi
echo "ok - discover-testable-apps.sh"
