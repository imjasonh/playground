#!/usr/bin/env bash
# Tests for nested Go Uatu dependency updates.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/repo/.github/scripts" "$work/repo/app/uatu" "$work/bin"
cp "$root/.github/scripts/update-go-dependencies.sh" "$work/repo/.github/scripts/"
cat > "$work/repo/.github/scripts/discover-go-modules.sh" <<'EOF'
echo '["app"]'
EOF
cat > "$work/repo/.github/scripts/check-gofmt.sh" <<'EOF'
exit 0
EOF
cat > "$work/bin/go" <<'EOF'
#!/usr/bin/env bash
echo "${PWD##*/}:$*:$(basename "$(dirname "$PWD")"):${GOOS:-}:${GOARCH:-}" >> "$CALLS"
if [[ "$*" == "env GOVERSION" ]]; then
  echo go1.27.4
elif [[ "$*" == "mod edit -json" ]]; then
  echo '{"Go":"1.27.0"}'
elif [[ "$*" == "mod tidy" && "${FAIL_TIDY:-}" == 1 ]]; then
  exit 1
elif [[ "$*" == "test -exec /bin/true -run ^\$ ./..." && "${FAIL_COMPILE:-}" == "${GOOS:-host}" ]]; then
  exit 1
fi
EOF
chmod +x "$work/bin/go"
touch "$work/repo/app/uatu/go.mod"
export PATH="$work/bin:$PATH"
export GITHUB_OUTPUT="$work/output" GITHUB_STEP_SUMMARY="$work/summary" CALLS="$work/calls"

run_update() {
  : > "$GITHUB_OUTPUT"
  : > "$GITHUB_STEP_SUMMARY"
  : > "$CALLS"
  bash "$work/repo/.github/scripts/update-go-dependencies.sh" > /dev/null
}

run_update
grep -q '^result=success$' "$GITHUB_OUTPUT"
grep -q '^uatu:mod tidy:app::$' "$CALLS"
grep -q '^uatu:test -exec /bin/true -run \^\$ ./\.\.\.:app::$' "$CALLS"
grep -q '^uatu:test -exec /bin/true -run \^\$ ./\.\.\.:app:wasip1:wasm$' "$CALLS"
[[ $(grep -n '^app:get -u ./...' "$CALLS" | cut -d: -f1) -lt $(grep -n '^uatu:mod tidy:' "$CALLS" | cut -d: -f1) ]]

FAIL_TIDY=1 run_update
grep -q '^result=failure$' "$GITHUB_OUTPUT"
FAIL_COMPILE=host run_update
grep -q '^result=failure$' "$GITHUB_OUTPUT"
FAIL_COMPILE=wasip1 run_update
grep -q '^result=failure$' "$GITHUB_OUTPUT"
echo "PASS"
