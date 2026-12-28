#!/usr/bin/env bash
# Check that root AGENTS.md stays within its byte budget so agent harnesses
# load the full file without truncation.
#
# Usage:
#   check-agent-docs.sh [ROOT] [MAX_BYTES]
#     ROOT is the repository root. Default: the checkout this script is in.
#     MAX_BYTES is the byte limit for root AGENTS.md. Default: 12288 (12 KiB).
set -euo pipefail

root=${1:-$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)}
max_bytes=${2:-${MAX_AGENT_DOC_BYTES:-12288}}

doc="$root/AGENTS.md"
if [[ ! -f "$doc" ]]; then
  echo "FAIL: $doc does not exist" >&2
  exit 1
fi

size=$(wc -c <"$doc" | tr -d '[:space:]')
if ((size > max_bytes)); then
  echo "FAIL: AGENTS.md is ${size} bytes (limit: ${max_bytes} bytes)." >&2
  echo "Move CI details to .github/AGENTS.md, ecosystem rules to .cursor/rules/*.mdc, or app notes to <app>/AGENTS.md." >&2
  exit 1
fi

echo "ok - AGENTS.md is ${size}/${max_bytes} bytes"
