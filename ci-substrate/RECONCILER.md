# Hooking `ci-substrate` up to a GitHub Event Reconciler

This document describes the next step after PR #904 (BES CloudEvents webhooks)
and PR #907 (in-cluster DAG engine, Option 1 → Option 2 fallback, and analysis
cache): wiring a stateless GitHub App reconciler (for example on Cloud Run using
[`go-driftlessaf`](https://github.com/driftlessaf/go-driftlessaf)) to
`ci-substrate` so pull requests and pushes run Bazel builds with **no
long-running request or CI runner holding a build open**.

---

## What is already in place

| Capability | Endpoint / Mechanism |
|---|---|
| Submit a build DAG (Option 1) or fallback action (Option 2) | `POST /graphs` (`202 Accepted`, returns `GraphRecord`) |
| Poll live or persisted graph state | `GET /graphs/{graph_id}?instance=<inst>` |
| Cancel an in-flight graph (aborts all active RBE operations) | `DELETE /graphs/{graph_id}?instance=<inst>` |
| Look up / populate `(source_key, bazel_version, targets, flags)` analysis cache | `GET /graphs/cache/{key}`, `PUT /graphs/cache/{key}` |
| Read BES invocation summaries (Option 2 fallback builds) | `GET /invocations/{invocation_id}` |
| Push completion webhooks (no polling required) | CloudEvents 1.0 `dev.ci-substrate.graph.finished` and `dev.ci-substrate.bes.invocation.finished` with GCP OIDC (`BES_WEBHOOK_AUTH=gcp`) or projected Kubernetes SA JWT (`BES_WEBHOOK_AUTH=file`) |
| CLI for `aquery` compile + cache lookup/populate + submit | `cmd/rbe-graph` |

---

## End-to-end architecture

```mermaid
flowchart TB
  gh["GitHub<br/>(pull_request / push / check_run)"]

  subgraph gcp["Cloud Run (go-driftlessaf)"]
    whev["github-events<br/>(webhook -> CloudEvent)"]
    broker["CloudEvents Broker"]
    wq["workqueue<br/>(GCS-backed)"]
    rec["bazel-reconciler<br/>(githubreconciler + statusmanager)"]
    ceIn["substrate-events ingress<br/>(Cloud Run IAM -> enqueue WORKQUEUE_KEY)"]
  end

  subgraph cluster["ci-substrate Cluster (GKE + Agent Substrate)"]
    cas["cas<br/>(REAPI + BES + /graphs + /graphs/cache + CloudEvent emitter)"]
    driver["bazel-driver pool<br/>(ci-substrate/env=bazel-driver)<br/>git fetch + bazel aquery / fallback"]
    egress["atenet-egress<br/>(Actor JWT -> cas; OctoSTS -> GitHub; BCR)"]
    runners["RBE runner pool<br/>(default pool, casfs-csi)"]
  end

  gh -->|"webhook"| whev --> broker --> wq --> rec
  rec -->|"1. GET /graphs/cache/{key}<br/>2. POST /graphs (202)<br/>(DELETE /graphs/{old} on force-push)"| cas
  rec -->|"3. Check Run (in_progress / completed)"| gh
  cas -->|"Option 1: Spawn nodes"| runners
  cas -->|"Cache miss aquery / Option 2 fallback"| driver
  driver -->|"git fetch / BCR / RBE / /graphs/cache"| egress --> cas
  cas -->|"4. CloudEvent: dev.ci-substrate.graph.finished<br/>(GCP OIDC ID token)"| ceIn
  ceIn -->|"enqueue build_metadata.WORKQUEUE_KEY"| broker
  rec -.->|"5. GET /graphs/{id}<br/>(safety-net + final summary)"| cas
```

### Warm vs. cold path

1. **Warm analysis cache hit (no Bazel client spawned)**:
   - The reconciler computes `key := graph.AnalysisCacheKey(AnalysisKeyInput{SourceKey: sha, BazelVersion: ..., Targets: ..., Flags: ...})`.
   - Calls `GET /graphs/cache/{key}?instance=<inst>` on `cas`.
   - On `200 OK`, the reconciler calls `cached.ToGraphSpec(opts, fallback)` (setting `BuildMetadata["WORKQUEUE_KEY"]`, `GITHUB_REPO`, `GITHUB_SHA`) and `POST /graphs`.
   - `cas` immediately schedules the Option 1 DAG on the default RBE runner pool (or the cached Option 2 fallback on `bazel-driver`), returns `202 Accepted` with `graph_id`, and the Cloud Run handler finishes in milliseconds.
2. **Cold analysis cache miss**:
   - `GET /graphs/cache/{key}` returns `404`.
   - The reconciler submits a `POST /graphs` Option 2 fallback spec targeting `ci-substrate/env=bazel-driver` whose driver script:
     1. Shallow-fetches `$GITHUB_SHA` via OctoSTS (no static PAT in the sandbox).
     2. Uploads the source tree to CAS (producing `source_root_digest`) and runs `bazel aquery --output=proto --include_file_write_contents --include_param_files <targets>`.
     3. Invokes `rbe-graph -use-cache -git-hash="$GITHUB_SHA" -targets=... -flags=... -aquery=...` (or directly `CompileAqueryOrFallback` + `PUT /graphs/cache/{key}`), populating the analysis cache for future retries/re-runs and executing the build.
   - *(Follow-up optimizations: see [`ANALYSIS_CACHE.md`](ANALYSIS_CACHE.md) for cross-commit `structure_key` caching, warm `bazel-driver` Skyframe pools, and per-package subgraph caching; and an in-cluster git-tree-to-CAS uploader so warm cache hits populate `source_root_digest` without touching `bazel-driver`.)*

---

## Reconciler state machine

Persist minimal build state on the GitHub Check Run via `statusmanager.StatusManager[BuildDetails]`:

```go
type BuildDetails struct {
    GraphID        string             `json:"graph_id"`
    Instance       string             `json:"instance"`
    Mode           graph.Mode         `json:"mode,omitempty"`
    CacheKey       string             `json:"cache_key,omitempty"`
    StartedAt      time.Time          `json:"started_at"`
    Summary        graph.GraphSummary `json:"summary,omitempty"`
    FallbackReason string             `json:"fallback_reason,omitempty"`
}
```

On each `Reconcile(ctx, resource)`:

1. **Read observed state**: `obs, err := session.ObservedState(ctx)`.
2. **Already completed for this head SHA** (`obs.Status == "completed"` and not `check_run` `rerequested`): return `nil`.
3. **Not yet started for this head SHA**:
   - **Cancel superseded builds**: If a prior Check Run on the same PR is still `in_progress` with `old.GraphID != ""`, best-effort call `DELETE /graphs/{old.GraphID}?instance={old.Instance}`. `cas` cancels all in-flight RBE operations for both Option 1 DAGs and Option 2 fallback actions.
   - **Check analysis cache**: Compute `cacheKey := graph.AnalysisCacheKey(...)` and call `GET /graphs/cache/{cacheKey}`.
     - On hit: build `spec` with `cached.ToGraphSpec(...)`, including:
       ```json
       "build_metadata": {
         "WORKQUEUE_KEY": "<pr-url-or-workqueue-key>",
         "GITHUB_REPO": "<owner>/<repo>",
         "GITHUB_SHA": "<head-sha>"
       }
       ```
     - On miss: build a `GraphSpec` with `Fallback` targeting `ci-substrate/env=bazel-driver` carrying the same `build_metadata`.
   - **Submit**: `POST /graphs` → `202 Accepted` returns `GraphRecord{GraphID, Mode, Status: "running"}`.
   - **Record Check Run**: `session.SetActualState(ctx, in_progress, BuildDetails{GraphID, Instance, Mode, CacheKey, StartedAt})`.
   - **Safety-net requeue**: Return `workqueue.RequeueAfter(5 * time.Minute)` in case a CloudEvent is dropped or `cas` restarts.
4. **In progress for this head SHA**:
   - Call `GET /graphs/{obs.Details.GraphID}?instance={obs.Details.Instance}`.
   - **Terminal (`succeeded`, `failed`, `cancelled`)**:
     - Render Markdown summary from `rec.Summary` (`total`, `succeeded`, `cached`, `failed`, `skipped`), failing node labels/errors (or `fallback_reason`), and Cloud Trace link (trace ID derived from `graph_id`).
     - Map `StatusSucceeded` → Check Run conclusion `success`, `StatusCancelled` → `cancelled`, `StatusFailed` → `failure`.
     - Call `session.SetActualState(ctx, completed, ...)` and return `nil`.
   - **Still `running`**:
     - Optionally refresh progress counts on the Check Run and return `workqueue.RequeueAfter(5 * time.Minute)`.
   - **`404 Not Found`** (e.g. `cas` restarted before persisting a terminal record):
     - If `time.Since(obs.Details.StartedAt) > 10*time.Minute`, mark the Check Run `failure` (or resubmit once) so it never hangs indefinitely.

---

## CloudEvent wakeup ingress (`substrate-events`)

Configure `cas` with:

```bash
BES_WEBHOOK_URL=https://substrate-events-<hash>-uc.a.run.app/events
BES_WEBHOOK_AUTH=gcp
BES_WEBHOOK_AUDIENCE=https://substrate-events-<hash>-uc.a.run.app
```

Grant `cas`'s GKE Workload Identity Google Service Account `roles/run.invoker`
on the `substrate-events` Cloud Run service. No shared webhook secret is needed:
Cloud Run IAM validates the OIDC ID token before the request reaches the
handler.

The `substrate-events` handler:
1. Checks `ce-type` is `dev.ci-substrate.graph.finished` (or `dev.ci-substrate.bes.invocation.finished`).
2. Decodes `build_metadata.WORKQUEUE_KEY` from the JSON body.
3. Enqueues that key on `workqueue` (idempotent; duplicate keys coalesce) and returns `202 Accepted`.
4. Preserves the incoming W3C `traceparent` header so Cloud Trace links the Check Run update span directly to the `cas` graph execution trace.

---

## Implementation roadmap (next PRs)

1. **`bazel-driver` Substrate environment & egress policy** (in `ci-substrate/deploy/substrate/`):
   - Container image bundling `bazelisk`, `git`, `ca-certificates`, `cmd/rbe-graph`, and `cmd/runner`.
   - Dedicated Substrate tag `bazel-driver` (separate pool from default RBE runners so driver jobs cannot starve child RBE actions).
   - `EgressPolicy` allowing `cas:8980` (gRPC with Actor JWT header replacement), `cas:8981` (HTTP `/graphs` + `/graphs/cache`), GitHub via OctoSTS (`contents:read`), and BCR mirrors.
2. **GitHub event reconciler service** (new top-level Go app using `go-driftlessaf` + Terraform/OpenTofu):
   - `github-events` webhook receiver + GCS `workqueue` + `bazel-reconciler` implementing the state machine above.
   - `substrate-events` Cloud Run ingress with `roles/run.invoker` for `cas`'s Workload Identity GSA.
   - Direct VPC egress (or Internal LB + TLS/mTLS) from Cloud Run to `cas`.
3. **In-cluster source-tree CAS uploader** (follow-up):
   - Materializes a git commit tree directly into CAS as `source_root_digest` so warm Option 1 cache hits execute completely on default RBE runners without scheduling a `bazel-driver` actor at all.
