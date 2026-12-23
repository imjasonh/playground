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
assert_eq "$all" '["ci-substrate","git-k8s","git-server","kube","life-stl","liquid","ltx-vfs","rails-server","uatu-s3"]' \
  "--all lists every app with a Rust harness, the Go SDK, or the Rust SDK"

assert_eq "$(discover git-server/src/lib.rs)" '["git-server"]' \
  "a change in an app selects its uatu harness"
assert_eq "$(discover rails-server/uatu/src/target.rs)" '["rails-server"]' \
  "a change in an app's uatu harness selects that app"
assert_eq "$(discover kube/controller.go)" '["kube"]' \
  "a change in a Go app with uatu/go.mod selects that app"
assert_eq "$(discover kube/uatu/apiserver.go)" '["kube"]' \
  "a change in a Go app's uatu/ harness selects that app"
assert_eq "$(discover liquid/internal/sim/sim.go)" '["liquid"]' \
  "a change in a Go app that requires the uatu Go SDK selects that app"
assert_eq "$(discover gitdb/main.go)" '[]' \
  "a change in a Go app without the uatu Go SDK selects nothing"
assert_eq "$(discover uatu/go/uatu.go)" '["ci-substrate","git-k8s","kube","liquid"]' \
  "a change in the uatu Go SDK selects only the Go apps"
assert_eq "$(discover life-stl/src/mesh.rs)" '["life-stl"]' \
  "a change in a Rust app that depends on the uatu Rust SDK selects that app"
assert_eq "$(discover uatu-s3/src/lib.rs)" '["uatu-s3"]' \
  "a change in uatu-s3/ selects uatu-s3, which depends on the uatu Rust SDK"
assert_eq "$(discover uatu/rust/src/lib.rs)" '["life-stl","uatu-s3"]' \
  "a change in the uatu Rust SDK selects only the Rust SDK apps"
assert_eq "$(discover uatu/src/sim.rs)" "$all" \
  "a change in uatu/ selects every uatu-enabled codebase"
assert_eq "$(discover uatu-cf/src/lib.rs)" '["git-server","ltx-vfs","rails-server"]' \
  "a change in uatu-cf/ selects only the Rust harnesses"
assert_eq "$(discover .github/scripts/test-uatu-app.sh)" "$all" \
  "a change to test-uatu-app.sh selects every uatu-enabled codebase"
assert_eq "$(discover .github/scripts/discover-uatu-apps.sh)" "$all" \
  "a change to discover-uatu-apps.sh selects every uatu-enabled codebase"
assert_eq "$(discover y/src/lib.rs README.md .github/workflows/test.yml)" '[]' \
  "a change outside uatu-enabled codebases selects nothing"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/direct" "$tmp/indirect" "$tmp/oneline"
printf 'module direct\n\nrequire (\n\tgithub.com/imjasonh/playground/uatu/go v0.0.0\n)\n' >"$tmp/direct/go.mod"
printf 'module indirect\n\nrequire github.com/imjasonh/playground/uatu/go v0.0.0 // indirect\n' >"$tmp/indirect/go.mod"
printf 'module oneline\n\nrequire github.com/imjasonh/playground/uatu/go v0.0.0\n' >"$tmp/oneline/go.mod"
discover_in_tmp() {
  (cd "$tmp" && printf '%s\n' "$@" | bash "$repo_root/.github/scripts/discover-uatu-apps.sh" --from-changes)
}
assert_eq "$(discover_in_tmp direct/x.go indirect/x.go oneline/x.go)" '["direct","oneline"]' \
  "only a direct requirement of the Go SDK selects a Go app"

if ((failures > 0)); then
  echo "$failures test(s) failed" >&2
  exit 1
fi
echo "ok - discover-uatu-apps.sh"
