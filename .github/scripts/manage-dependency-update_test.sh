#!/usr/bin/env bash
# Tests for manage-dependency-update.sh change detection. Run directly:
#   bash .github/scripts/manage-dependency-update_test.sh
set -euo pipefail

script="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/manage-dependency-update.sh"

failures=0
expect() {
  if [[ "$2" != "$3" ]]; then
    echo "FAIL: $1: want [$2], got [$3]" >&2
    failures=$((failures + 1))
  fi
}

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export GITHUB_OUTPUT="$work/output"

# No app vendors anything, so the */vendor/** glob matches no file.
cd "$work"
git init -q -b main repo
cd repo
git config user.name test
git config user.email test@example.com
mkdir -p pasta/internal/treesitter/csrc/vendor/tree-sitter
echo 'internal/treesitter/ts-core.wasm' > pasta/.gitignore
echo 'v0.1.0' > pasta/internal/treesitter/csrc/vendor/tree-sitter/VERSION
echo 'sql x src v0.3.0' > pasta/internal/treesitter/grammars.txt
echo 'v1' > pasta/internal/treesitter/ts-core.wasm.br
mkdir -p gomod libapp/go libapp/rust jsapp worker/uatu/guest git-k8s/agent/runner .github/wrangler ci-substrate/deploy/substrate
echo 'workerImage: ateworker-gvisor:v1.0.0' > ci-substrate/deploy/substrate/workerpool.yaml
echo 'kind: Deployment' > ci-substrate/deploy/substrate/pool.yaml
echo 'module gomod' > gomod/go.mod
echo 'module libapp/go' > libapp/go/go.mod
echo '# v1' > libapp/go/go.sum
echo '# v1' > libapp/rust/Cargo.lock
echo 'channel = "1.0.0"' > libapp/rust/rust-toolchain.toml
echo '{"devDependencies":{"wrangler":"4.0.0"}}' > .github/wrangler/package.json
echo '{}' > jsapp/package.json
echo '{}' > jsapp/package-lock.json
echo '{}' > git-k8s/agent/runner/package.json
echo '{}' > git-k8s/agent/runner/package-lock.json
echo '[package]' > worker/Cargo.toml
echo '# v1' > worker/Cargo.lock
echo 'channel = "1.0.0"' > worker/rust-toolchain.toml
echo '# v1' > worker/uatu/Cargo.lock
echo 'module worker/uatu' > worker/uatu/go.mod
echo '# v1' > worker/uatu/go.sum
echo '# v1' > worker/uatu/guest/Cargo.lock
echo 'package.json' > worker/.gitignore
echo 'fn main() {}' > worker/main.rs
git add -A
git commit -qm init

detect() {
  : > "$GITHUB_OUTPUT"
  bash "$script" detect-changes > /dev/null
  sed -n 's/^has_changes=//p' "$GITHUB_OUTPUT"
}
staged() {
  git diff --cached --name-status | tr '\t\n' ' ' | sed 's/ $//'
}
reset_tree() {
  git reset -q --hard
  git clean -qfdx
}

expect "clean tree" false "$(detect)"

# A source edit and the ignored package.json that worker-build needs are not
# dependency changes.
echo 'fn main() { }' > worker/main.rs
echo '{"dependencies":{"wrangler":"4.107.0"}}' > worker/package.json
expect "source edit and ignored decoy" false "$(detect)"
expect "source edit and ignored decoy staged" "" "$(staged)"
reset_tree

echo '# v2' > worker/Cargo.lock
expect "lockfile bump" true "$(detect)"
expect "lockfile bump staged" "M worker/Cargo.lock" "$(staged)"
reset_tree

echo '# v2' > libapp/go/go.sum
expect "library module in an app's go/ directory" true "$(detect)"
expect "library module in an app's go/ directory staged" "M libapp/go/go.sum" "$(staged)"
reset_tree

echo '# v2' > libapp/rust/Cargo.lock
expect "library crate in an app's rust/ directory" true "$(detect)"
expect "library crate in an app's rust/ directory staged" "M libapp/rust/Cargo.lock" "$(staged)"
reset_tree

echo '# v2' > worker/uatu/Cargo.lock
echo '# v2' > worker/uatu/guest/Cargo.lock
expect "uatu harness and guest lockfiles" true "$(detect)"
expect "uatu harness and guest lockfiles staged" "M worker/uatu/Cargo.lock M worker/uatu/guest/Cargo.lock" "$(staged)"
reset_tree

echo 'module worker/uatu/v2' > worker/uatu/go.mod
echo '# v2' > worker/uatu/go.sum
expect "uatu Go module" true "$(detect)"
expect "uatu Go module staged" "M worker/uatu/go.mod M worker/uatu/go.sum" "$(staged)"
reset_tree

echo 'channel = "1.1.0"' > worker/rust-toolchain.toml
echo 'channel = "1.1.0"' > libapp/rust/rust-toolchain.toml
expect "toolchain bump" true "$(detect)"
expect "toolchain bump staged" "M libapp/rust/rust-toolchain.toml M worker/rust-toolchain.toml" "$(staged)"
reset_tree

echo '{"lockfileVersion":3}' > git-k8s/agent/runner/package-lock.json
expect "nested npm package" true "$(detect)"
expect "nested npm package staged" "M git-k8s/agent/runner/package-lock.json" "$(staged)"
reset_tree

echo '{"devDependencies":{"wrangler":"4.1.0"}}' > .github/wrangler/package.json
expect "wrangler bump" true "$(detect)"
expect "wrangler bump staged" "M .github/wrangler/package.json" "$(staged)"
reset_tree

# The uncompressed wasm module that build.sh leaves behind is ignored.
ts=pasta/internal/treesitter
echo 'v0.2.0' > "$ts/csrc/vendor/tree-sitter/VERSION"
echo 'int x;' > "$ts/csrc/vendor/tree-sitter/lib.c"
echo 'sql x src v0.4.0' > "$ts/grammars.txt"
echo 'v2' > "$ts/ts-core.wasm.br"
echo 'v2' > "$ts/ts-core.wasm"
expect "tree-sitter update" true "$(detect)"
expect "tree-sitter update staged" "M $ts/csrc/vendor/tree-sitter/VERSION A $ts/csrc/vendor/tree-sitter/lib.c M $ts/grammars.txt M $ts/ts-core.wasm.br" "$(staged)"
reset_tree

echo 'workerImage: ateworker-gvisor:v1.1.0' > ci-substrate/deploy/substrate/workerpool.yaml
echo 'kind: ActorTemplate' > ci-substrate/deploy/substrate/pool.yaml
expect "ateworker image bump" true "$(detect)"
expect "ateworker image bump staged" "M ci-substrate/deploy/substrate/workerpool.yaml" "$(staged)"
reset_tree

mkdir newmod
echo 'module newmod' > newmod/go.mod
rm jsapp/package-lock.json
expect "added and deleted files" true "$(detect)"
expect "added and deleted files staged" "D jsapp/package-lock.json A newmod/go.mod" "$(staged)"
reset_tree

# With nothing to commit, open-success-pr must fail instead of reporting
# success.
if bash "$script" open-success-pr > /dev/null 2>&1; then
  echo "FAIL: open-success-pr succeeded with nothing staged" >&2
  failures=$((failures + 1))
fi

if [[ "$failures" -ne 0 ]]; then
  echo "$failures failure(s)" >&2
  exit 1
fi
echo "PASS"
