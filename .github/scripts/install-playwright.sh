#!/usr/bin/env bash
# Install Playwright browsers and their OS dependencies, retrying transient
# download or apt mirror failures.
#
# Usage:
#   install-playwright.sh BROWSER [BROWSER...]
set -euo pipefail

if [ "$#" -eq 0 ]; then
  echo "Usage: $0 BROWSER [BROWSER...]" >&2
  exit 2
fi

attempts="${PLAYWRIGHT_INSTALL_ATTEMPTS:-4}"
retry_delay="${PLAYWRIGHT_INSTALL_RETRY_DELAY:-5}"

run_install() {
  if [ -n "${PLAYWRIGHT_INSTALL_CMD:-}" ]; then
    "$PLAYWRIGHT_INSTALL_CMD" "$@"
  else
    npx playwright install --with-deps "$@"
  fi
}

attempt=1
while true; do
  if run_install "$@"; then
    exit 0
  else
    status=$?
  fi
  if [ "$attempt" -ge "$attempts" ]; then
    exit "$status"
  fi
  delay=$((retry_delay * attempt))
  echo "playwright install failed (exit ${status}); retrying in ${delay}s (attempt $((attempt + 1))/${attempts})..." >&2
  sleep "$delay"
  attempt=$((attempt + 1))
done
