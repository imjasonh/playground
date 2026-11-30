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
#     args). A change under uatu/ or uatu-cf/, or to the uatu CI scripts,
#     selects every uatu-enabled codebase.
#
# Paths are relative to the working directory, the repository root in CI.
set -euo pipefail

is_uatu_app() {
  local name="$1"
  [[ "$name" != .* && "$name" != */* ]] || return 1
  [[ -f "$name/uatu/Cargo.toml" ]] ||
    { [[ -f "$name/go.mod" ]] && grep -q 'github.com/imjasonh/playground/uatu/go ' "$name/go.mod"; }
}

every_uatu_app() {
  local dir name
  for dir in */; do
    name="${dir%/}"
    if is_uatu_app "$name"; then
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
      uatu/* | uatu-cf/* | .github/scripts/test-uatu-app.sh | .github/scripts/discover-uatu-apps.sh)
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
