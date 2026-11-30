#!/usr/bin/env bash
# Discover top-level apps that uatu tests and emit a JSON array. An app is
# uatu-enabled when it has a Rust harness (<app>/uatu/Cargo.toml) or is a Go
# module that requires the uatu Go SDK (github.com/imjasonh/playground/uatu/go).
#
# Usage:
#   discover-uatu-apps.sh --all
#     List every uatu-enabled codebase in the repo.
#
#   discover-uatu-apps.sh --from-changes [path...]
#     List uatu-enabled codebases touched by the given paths (or stdin when no
#     args). A change under uatu/, or to the uatu CI scripts, selects every
#     uatu-enabled codebase, except that a change under uatu/go/ selects only
#     the Go apps and a change under uatu-cf/ only the Rust harnesses.
#
# Paths are relative to the working directory, the repository root in CI.
set -euo pipefail

has_rust_harness() {
  [[ -f "$1/uatu/Cargo.toml" ]]
}

# requires_go_sdk reports whether go.mod requires the Go SDK directly.
requires_go_sdk() {
  [[ -f "$1/go.mod" ]] &&
    grep -E '^[[:space:]]*(require[[:space:]]+)?github\.com/imjasonh/playground/uatu/go[[:space:]]' "$1/go.mod" |
    grep -qv '// indirect'
}

is_uatu_app() {
  local name="$1"
  [[ "$name" != .* && "$name" != */* ]] || return 1
  has_rust_harness "$name" || requires_go_sdk "$name"
}

# every_uatu_app lists the uatu-enabled apps that pass the check named by $1
# (is_uatu_app, has_rust_harness, or requires_go_sdk).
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
