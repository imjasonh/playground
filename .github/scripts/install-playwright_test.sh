#!/usr/bin/env bash
# Tests for install-playwright.sh.
# Run: bash .github/scripts/install-playwright_test.sh
set -euo pipefail

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
script="$repo_root/.github/scripts/install-playwright.sh"

failures=0
expect() {
  local label="$1" want="$2" got="$3"
  if [[ "$got" != "$want" ]]; then
    echo "FAIL: $label (got $got, want $want)" >&2
    failures=$((failures + 1))
  fi
}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

fake="$tmp/fake-playwright"
cat >"$fake" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
count_file="${FAKE_COUNT_FILE:?}"
args_file="${FAKE_ARGS_FILE:?}"
fail_times="${FAKE_FAIL_TIMES:-0}"
fail_code="${FAKE_FAIL_CODE:-1}"

count=0
if [[ -f "$count_file" ]]; then
  count=$(cat "$count_file")
fi
count=$((count + 1))
printf '%s' "$count" >"$count_file"
printf '%s\n' "$*" >>"$args_file"

if (( count <= fail_times )); then
  exit "$fail_code"
fi
EOF
chmod +x "$fake"

# 1. Missing browser arguments exits 2.
set +e
bash "$script" >/dev/null 2>&1
rc=$?
set -e
expect "no args exits 2" "2" "$rc"

# 2. Succeeds on first attempt and forwards all browser args.
count_file="$tmp/c1"
args_file="$tmp/a1"
set +e
PLAYWRIGHT_INSTALL_CMD="$fake" \
  PLAYWRIGHT_INSTALL_ATTEMPTS=3 \
  PLAYWRIGHT_INSTALL_RETRY_DELAY=0 \
  FAKE_COUNT_FILE="$count_file" \
  FAKE_ARGS_FILE="$args_file" \
  FAKE_FAIL_TIMES=0 \
  bash "$script" chromium webkit >/dev/null 2>&1
rc=$?
set -e
expect "first-try success exits 0" "0" "$rc"
expect "first-try success runs once" "1" "$(cat "$count_file")"
expect "first-try success forwards args" "chromium webkit" "$(cat "$args_file")"

# 3. Retries transient failures and succeeds on the 3rd attempt.
count_file="$tmp/c2"
args_file="$tmp/a2"
set +e
PLAYWRIGHT_INSTALL_CMD="$fake" \
  PLAYWRIGHT_INSTALL_ATTEMPTS=4 \
  PLAYWRIGHT_INSTALL_RETRY_DELAY=0 \
  FAKE_COUNT_FILE="$count_file" \
  FAKE_ARGS_FILE="$args_file" \
  FAKE_FAIL_TIMES=2 \
  FAKE_FAIL_CODE=100 \
  bash "$script" chromium >/dev/null 2>&1
rc=$?
set -e
expect "transient failure eventually succeeds" "0" "$rc"
expect "transient failure runs 3 times" "3" "$(cat "$count_file")"

# 4. Exhausting all attempts returns the last failure's exit code.
count_file="$tmp/c3"
args_file="$tmp/a3"
set +e
PLAYWRIGHT_INSTALL_CMD="$fake" \
  PLAYWRIGHT_INSTALL_ATTEMPTS=3 \
  PLAYWRIGHT_INSTALL_RETRY_DELAY=0 \
  FAKE_COUNT_FILE="$count_file" \
  FAKE_ARGS_FILE="$args_file" \
  FAKE_FAIL_TIMES=5 \
  FAKE_FAIL_CODE=100 \
  bash "$script" chromium >/dev/null 2>&1
rc=$?
set -e
expect "exhausted retries returns last exit code" "100" "$rc"
expect "exhausted retries runs max attempts" "3" "$(cat "$count_file")"

if ((failures > 0)); then
  echo "$failures test(s) failed" >&2
  exit 1
fi
echo "ok - install-playwright.sh"
