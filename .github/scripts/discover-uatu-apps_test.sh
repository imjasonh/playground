#!/usr/bin/env bash
# Tests for discover-uatu-apps.sh.
# Run: bash .github/scripts/discover-uatu-apps_test.sh
set -euo pipefail

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$repo_root"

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

discover() {
  printf '%s\n' "$@" | bash .github/scripts/discover-uatu-apps.sh --from-changes
}

all=$(bash .github/scripts/discover-uatu-apps.sh --all)
assert_eq "$all" '["git-server","liquid","rails-server"]' "--all lists every app with a Rust harness or the Go SDK"

assert_eq "$(discover git-server/src/lib.rs)" '["git-server"]' \
  "a change in an app selects its uatu harness"
assert_eq "$(discover rails-server/uatu/src/target.rs)" '["rails-server"]' \
  "a change in an app's uatu harness selects that app"
assert_eq "$(discover liquid/internal/sim/sim.go)" '["liquid"]' \
  "a change in a Go app that requires the uatu Go SDK selects that app"
assert_eq "$(discover gitdb/main.go)" '[]' \
  "a change in a Go app without the uatu Go SDK selects nothing"
assert_eq "$(discover uatu/go/uatu.go)" "$all" \
  "a change in the uatu Go SDK selects every uatu-enabled codebase"
assert_eq "$(discover uatu/src/sim.rs)" "$all" \
  "a change in uatu/ selects every uatu-enabled codebase"
assert_eq "$(discover uatu-cf/src/lib.rs)" "$all" \
  "a change in uatu-cf/ selects every uatu-enabled codebase"
assert_eq "$(discover .github/scripts/test-uatu-app.sh)" "$all" \
  "a change to test-uatu-app.sh selects every uatu-enabled codebase"
assert_eq "$(discover .github/scripts/discover-uatu-apps.sh)" "$all" \
  "a change to discover-uatu-apps.sh selects every uatu-enabled codebase"
assert_eq "$(discover y/src/lib.rs README.md .github/workflows/test.yml)" '[]' \
  "a change outside uatu-enabled codebases selects nothing"

if ((failures > 0)); then
  echo "$failures test(s) failed" >&2
  exit 1
fi
echo "ok - discover-uatu-apps.sh"
