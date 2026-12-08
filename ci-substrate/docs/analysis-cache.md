# Cross-Commit Analysis Cache

`cas` serves a tenant-isolated analysis cache at `GET/PUT /graphs/cache/{key}`
backed by `${STORE_DIR}/graph/analysis/` (or in-memory via `graph.NewMemory`).
`PUT` enforces `AuthorizeActionCacheWrite` so read-only developer tokens receive
`403 Forbidden` while still being able to read (`200 OK`) cached analyses, and
every `Supported` Option 1 DAG is validated as acyclic before persistence.

---

## How cross-commit caching works

### 1. Build-definition hash + path manifest (`structure_key`)

In Option 1 [`GraphSpec`](../internal/graph/spec.go), source files are
referenced by path (`FromSource: true`) and resolved against the commit's
`SourceRootDigest` at execution time — source file contents are not baked into
the cached `NodeSpec`s.

[`graph.StructureKeyFromTree`](../internal/graph/structure.go) computes a
canonical length-prefixed SHA-256 key (`ci-substrate/structure-key/v1`) from a
git tree's `TreeEntry` list:

1. **Blob OIDs of build-definition & manifest files:** `MODULE.bazel`,
   `MODULE.bazel.lock`, `WORKSPACE*`, `.bazelrc`, `.bazelversion`,
   `.bazelignore`, `**/BUILD`, `**/BUILD.bazel`, `**/*.bzl`, and common
   dependency manifests (`go.mod`, `go.sum`, `Cargo.toml`, `Cargo.lock`,
   `package.json`, `pnpm-lock.yaml`, `yarn.lock`, `package-lock.json`,
   `pyproject.toml`, `poetry.lock`, `uv.lock`, `requirements*.txt`), plus any
   extra repo-relative paths passed in `StructureKeyOptions.IncludePaths` (for
   example from `bazel query 'buildfiles(deps(...))'`).
2. **Sorted list of all file paths in the tree (paths only, no blob OIDs):**
   captures file additions, deletions, and renames that can affect `glob(...)`
   expressions while ignoring edits to existing source files' contents.

[`graph.AnalysisCacheKey`](../internal/graph/cache.go) combines that
`SourceKey` with `BazelVersion`, sorted `Targets`, and sorted `Flags`.

When a commit edits `foo/app.js` without changing `BUILD.bazel`, `.bzl`, or the
set of file paths:
- `StructureKeyFromTree` produces the **same key** as the previous commit.
- `GET /graphs/cache/{key}` is an immediate hit, skipping `bazel aquery`.
- The cached DAG executes with the new commit's `SourceRootDigest`: untouched
  targets (`bar/app.js`) hit `cas`'s `ActionCache`, and only actions affected by
  `foo/app.js` run.

**Entry points:**
- **`cmd/gh-reconciler`:** Fetches the commit tree from GitHub's Git Trees API
  (`GET /repos/{owner}/{repo}/git/trees/{sha}?recursive=1`) and passes
  `StructureKeyFromTree` into `AnalysisCacheKey` before deciding whether to
  submit a cached Option 1 DAG or a `bazel-driver` fallback.
- **`cmd/rbe-graph`:** Passing `-use-cache -git-dir=<repo> [-git-rev=HEAD]`
  runs `git ls-tree -r` via [`graph.StructureKeyFromGitDir`](../internal/graph/structure.go)
  (`ParseGitLsTree` + `StructureKeyFromTree`) to look up and populate the
  cross-commit cache.

### 2. Warm `bazel-driver` Skyframe pool

When a commit touches a `BUILD.bazel` or `.bzl` file (invalidating
`structure_key`), the cache miss runs on the dedicated
`ci-substrate/env=bazel-driver` pool defined in
[`deploy/substrate/bazel-driver-template.yaml`](../deploy/substrate/bazel-driver-template.yaml).
Its `SNAPSHOT_FIDELITY_MEMORY` configuration and persistent `/var/cache/bazel`
output base keep Bazel's Skyframe JVM warm between commits so only the changed
packages are re-analyzed before populating `PUT /graphs/cache/{key}`.

### 3. Per-package subgraph merging (`MergeCachedAnalyses`)

For monorepos that cache analyses per package or target group (for example
`//foo/...` and `//bar/...` keyed by each target's `buildfiles(deps(...))`
closure), [`graph.MergeCachedAnalyses`](../internal/graph/structure.go) combines
multiple `CachedAnalysis` subgraphs into a single executable `GraphSpec`:

- If any subgraph has `Supported == false`, the merged spec falls back to
  Option 2 with all combined `FallbackReasons`.
- Otherwise, shared nodes (identical kind, outputs, arguments, and file/symlink
  content) are deduplicated across subgraphs, downstream `DependsOn` and
  `InputRef.FromNode` edges are remapped to the canonical node IDs, and the
  merged DAG is validated before submission to `POST /graphs`.
