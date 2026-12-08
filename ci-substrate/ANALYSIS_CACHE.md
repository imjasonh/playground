# Cross-Commit Analysis Caching Plan

Today, `cas` exposes a tenant-isolated analysis cache at
`GET/PUT /graphs/cache/{key}` keyed by `graph.AnalysisCacheKey(source_key, bazel_version, targets, flags)`
(see [`internal/graph/cache.go`](internal/graph/cache.go)).

When `source_key` is a raw git commit SHA (`-git-hash`), the cache only hits
when the exact commit hasn't changed (for example, re-running CI on the same
commit, or building a PR merge head and then rebuilding the same commit on
`main`). Any edit to a single source file (like `foo/app.js`) changes the commit
SHA and forces a full `bazel aquery` miss — even when the Bazel action graph
structure did not change at all.

This document lays out the 3-step plan to share analysis across commits and
minimize re-analysis on unchanged files.

---

## Step 1: Build-definition hash + path manifest (`structure_key`)

**Goal:** Make pure source-file edits (typically 80–90% of PR commits) exact
analysis cache hits across commits, with **zero changes to `cas`'s
`/graphs/cache/{key}` API**.

### Why this works

In Option 1 [`GraphSpec`](internal/graph/spec.go), source files are referenced
by path (`FromSource: true`) and resolved against the commit's
`SourceRootDigest` at execution time. Their **contents are not baked into the
cached `NodeSpec`s**.

Therefore, if commit `rev-a` modifies `foo/app.js` without changing any build
definition files or adding/removing files, `bazel aquery` produces the **exact
same action graph** as `pre-rev-a`:
- `GET /graphs/cache/{structure_key}` is an immediate hit (skipping `bazel aquery` completely).
- The cached DAG is submitted to `POST /graphs` with `rev-a`'s `SourceRootDigest`.
- Inside `cas`, all actions for untouched files (`bar/app.js`) hit `ActionCache`
  automatically; only `foo/app.js` and its downstream actions execute.

### Key computation

Compute `structure_key` from the git tree (`git ls-tree -r <sha>`) as a
canonical length-prefixed SHA-256 over:

1. **Content hashes (git blob OIDs) of build-definition & manifest files:**
   - `MODULE.bazel`, `MODULE.bazel.lock`, `WORKSPACE`, `WORKSPACE.bazel`, `WORKSPACE.bzlmod`
   - `.bazelrc`, `.bazelversion`, `.bazelignore`
   - `**/BUILD`, `**/BUILD.bazel`, `**/*.bzl`
   - Dependency manifests read by module extensions / repo rules (`go.mod`, `go.sum`, `Cargo.toml`, `Cargo.lock`, `package.json`, `pnpm-lock.yaml`, `yarn.lock`, `requirements*.txt`, etc.)
   - Any additional repo-specific files recorded as loaded by `bazel query 'buildfiles(deps(<targets>))'`
2. **Sorted list of all file paths in the git tree (paths only, no blob OIDs):**
   - Captures every file addition, deletion, or rename that could affect a `glob(...)` expression.
   - Ignores edits to existing source files' contents.
3. **Existing `AnalysisKeyInput` dimensions:** `bazel_version`, sorted `targets`, and sorted `flags`.

Pass `structure_key` as `AnalysisKeyInput.SourceKey` (for example via
`rbe-graph -use-cache -git-hash="$STRUCTURE_KEY"`).

### Soundness caveats

- **Repo rules / `repository_ctx.read(...)`**: If a Starlark module extension
  reads a non-standard file (e.g. a custom `versions.json`), its path must be
  included in the content-hashed set (either via a repo config allowlist or by
  recording loaded files from Bazel's `buildfiles` / Skyframe trace).
- **Content-dependent `FileWrite` / `TemplateExpand`**: Standard Bazel rules do
  not read source-file contents during analysis (only `BUILD`/`.bzl` attributes),
  so `FileWrite` contents depend only on build definitions and flags.

---

## Step 2: Warm `bazel-driver` Skyframe pool (fast incremental misses)

**Goal:** When a commit *does* touch a `BUILD.bazel` or `.bzl` file (causing a
Step 1 `structure_key` miss), re-analyze in 1–2 seconds instead of a cold
30–60s Bazel startup.

### Design

Bazel's own **Skyframe** already performs fine-grained incremental analysis
between commits — the reason CI rarely benefits is that ephemeral runners throw
away the Bazel server JVM after each build.

- Run a dedicated `ci-substrate/env=bazel-driver` Substrate pool with persistent
  output bases (`/var/cache/bazel` or warm actor snapshots), affinitized by
  repository (or base branch).
- On a Step 1 cache miss:
  1. The warm `bazel-driver` runs `git fetch --depth=1 origin $SHA && git checkout -f FETCH_HEAD`.
  2. Bazel's Skyframe only invalidates nodes for the files whose mtime/content
     changed since the previous commit — `bar/` stays untouched in Skyframe memory.
  3. `bazel aquery --output=proto ...` completes in seconds, compiles via
     `cmd/rbe-graph`, populates `PUT /graphs/cache/{structure_key}`, and submits
     the resulting graph.

---

## Step 3: Per-package / subgraph caching + DAG merging

**Goal:** In large monorepos where `foo/BUILD.bazel` changes frequently while
`bar/` is untouched, avoid re-analyzing `bar/` even on cold `bazel-driver`
instances.

### Design

Instead of caching one monolithic `CachedAnalysis` for `//...`, decompose the
cache by top-level package or target group (for example `//foo/...` and
`//bar/...`):

1. **Per-target closure tracking:** When populating the cache for a target group
   `T`, record its exact build-file closure (`bazel query 'buildfiles(deps(T))'`)
   and the set of packages it touches.
2. **Per-target structure key:** Hash `T`'s cache key over only:
   - Root workspace config (`MODULE.bazel`, `MODULE.bazel.lock`, `.bazelrc`, `.bazelversion`),
   - Blob OIDs of files in `T`'s `buildfiles` closure,
   - File paths inside `T`'s touched packages (for `glob()`),
   - `bazel_version`, `T`, and `flags`.
3. **Incremental lookup & splice:**
   - Given a commit `rev-a`, compute the per-target structure key for each target
     group.
   - Untouched groups (e.g. `//bar/...`) hit `GET /graphs/cache/{key_bar}`
     directly.
   - Only changed groups (e.g. `//foo/...`) and any reverse-dependencies
     (`rdeps(//..., //foo/...)`) run `bazel aquery`.
   - **Merge subgraphs**: Combine the cached and newly-compiled `NodeSpec` slices
     into a single `GraphSpec`, deduplicating shared nodes (such as toolchains
     or common libraries) by output path / action digest and rewriting `DependsOn`
     / `FromNode` references to the deduplicated node IDs before `POST /graphs`.

---

## Relationship to Bazel's remote analysis cache (Skycache)

Bazel 8+ includes an experimental remote analysis cache
(`--experimental_remote_analysis_cache`) that serializes Skyframe frontiers to
remote storage. It is complementary to this plan, but requires Bazel-internal
frontier configuration and version-coupled serialization. Steps 1–3 above work
with any Bazel version, require no Bazel fork or experimental flags, and fit
directly onto `ci-substrate`'s existing `/graphs` and `/graphs/cache/{key}` API.
