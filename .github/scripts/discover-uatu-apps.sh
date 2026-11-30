#!/usr/bin/env bash
# Discover top-level apps with a uatu harness (<app>/uatu/Cargo.toml) and emit
# a JSON array.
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
  [[ "$name" != .* && "$name" != */* ]] && [[ -f "$name/uatu/Cargo.toml" ]]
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
