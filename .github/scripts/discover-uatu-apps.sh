#!/usr/bin/env bash
# Discover top-level apps that uatu tests and emit a JSON array. An app is
# uatu-enabled when it has a Rust harness (<app>/uatu/Cargo.toml), is a Go
# module that requires the uatu Go SDK (github.com/imjasonh/playground/uatu/go),
# or is a Rust app that depends on the uatu Rust SDK (path = "../uatu/rust").
#
# Usage:
#   discover-uatu-apps.sh --all
#     List every uatu-enabled codebase in the repo.
#
#   discover-uatu-apps.sh --from-changes [path...]
#     List uatu-enabled codebases touched by the given paths (or stdin when no
#     args). A change under uatu/, or to the uatu CI scripts, selects every
#     uatu-enabled codebase, except that a change under uatu/go/ selects only
#     the Go apps, a change under uatu/rust/ only the Rust SDK apps, and a
#     change under uatu-cf/ only the Rust harnesses.
#
# Paths are relative to the working directory, the repository root in CI.
set -euo pipefail

has_rust_harness() {
  [[ -f "$1/uatu/Cargo.toml" ]]
}

# requires_go_sdk reports whether go.mod (or uatu/go.mod) requires the Go SDK
# directly.
requires_go_sdk() {
  local mod
  for mod in "$1/go.mod" "$1/uatu/go.mod"; do
    if [[ -f "$mod" ]] &&
      grep -E '^[[:space:]]*(require[[:space:]]+)?github\.com/imjasonh/playground/uatu/go[[:space:]]' "$mod" |
      grep -qv '// indirect'; then
      return 0
    fi
  done
  return 1
}

# uses_rust_sdk reports whether Cargo.toml has a path dependency on the Rust
# SDK.
uses_rust_sdk() {
  [[ -f "$1/Cargo.toml" ]] &&
    grep -Eq 'path[[:space:]]*=[[:space:]]*"\.\./uatu/rust/?"' "$1/Cargo.toml"
}

is_uatu_app() {
  local name="$1"
  [[ "$name" != .* && "$name" != */* ]] || return 1
  has_rust_harness "$name" || requires_go_sdk "$name" || uses_rust_sdk "$name"
}

# every_uatu_app lists the uatu-enabled apps that pass the check named by $1
# (is_uatu_app, has_rust_harness, requires_go_sdk, or uses_rust_sdk).
every_uatu_app() {
  local check="${1:-is_uatu_app}" dir name
  for dir in */; do
    name="${dir%/}"
    if is_uatu_app "$name" && "$check" "$name"; then
      echo "$name"
    fi
  done
}

emit_json() {
  jq -R 'select(. != "")' | jq -cs 'unique'
}

from_changes() {
  local path name
  while IFS= read -r path; do
    case "$path" in
      uatu/go/*)
        every_uatu_app requires_go_sdk
        continue
        ;;
      uatu/rust/*)
        every_uatu_app uses_rust_sdk
        continue
        ;;
      uatu-cf/*)
        every_uatu_app has_rust_harness
        continue
        ;;
      uatu/* | .github/scripts/test-uatu-app.sh | .github/scripts/discover-uatu-apps.sh)
        every_uatu_app
        continue
        ;;
      */*) name=${path%%/*} ;;
      *) continue ;;
    esac
    if is_uatu_app "$name"; then
      echo "$name"
    fi
  done
}

mode="${1:---from-changes}"

case "$mode" in
  --all)
    every_uatu_app | emit_json
    ;;
  --from-changes)
    shift
    if (("$#" > 0)); then
      printf '%s\n' "$@" | from_changes | emit_json
    else
      from_changes | emit_json
    fi
    ;;
  *)
    echo "Usage: $0 --all | --from-changes [path...]" >&2
    exit 1
    ;;
esac
