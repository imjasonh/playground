# GitHub Event Reconciler (`cmd/gh-reconciler`)

`cmd/gh-reconciler` (`internal/reconciler`) connects GitHub `pull_request`,
`push`, and `check_run` webhooks and `ci-substrate` CloudEvents to `cas`'s
`/graphs` and `/graphs/cache/{key}` HTTP APIs. Pull requests and pushes run
Bazel builds on `ci-substrate` without holding an HTTP request or CI runner
alive for the duration of the build.

---

## Architecture

```mermaid
flowchart TB
  gh["GitHub<br/>(pull_request / push / check_run)"]

  subgraph recSvc["gh-reconciler (Cloud Run / Kubernetes)"]
    wh["POST /webhooks/github<br/>(HMAC-SHA256 -> Workqueue)"]
    ce["POST /events<br/>(CloudEvents 1.0 -> Workqueue)"]
    wq["Deduplicating Workqueue<br/>(+ safety-net RequeueAfter)"]
    rec["Reconciler<br/>(GitHub Check Runs + StructureKey)"]
  end

  subgraph cluster["ci-substrate Cluster (GKE + Agent Substrate)"]
    cas["cas<br/>(REAPI + BES + /graphs + /graphs/cache + CloudEvent emitter)"]
    driver["bazel-driver pool<br/>(ci-substrate/env=bazel-driver)"]
    egress["atenet-egress<br/>(Actor JWT -> cas; GitHub; BCR)"]
    runners["RBE runner pool<br/>(default pool, casfs-csi)"]
  end

  gh -->|"webhook"| wh --> wq --> rec
  rec -->|"1. GET /repos/.../git/trees/{sha}?recursive=1"| gh
  rec -->|"2. GET /graphs/cache/{key}<br/>3. POST /graphs (202)<br/>(DELETE /graphs/{old} on force-push)"| cas
  rec -->|"4. Check Run (in_progress / completed)"| gh
  cas -->|"Option 1: Spawn nodes"| runners
  cas -->|"Cache miss / Option 2 fallback"| driver
  driver -->|"git fetch / BCR / RBE / /graphs/cache"| egress --> cas
  cas -->|"5. CloudEvent: dev.ci-substrate.graph.finished<br/>(GCP OIDC / SA JWT)"| ce --> wq
  rec -.->|"6. GET /graphs/{id}<br/>(final summary + safety net)"| cas
```

---

## How reconciliation works

`Reconciler` (`internal/reconciler/reconciler.go`) is stateless: it persists
`BuildDetails` (`graph_id`, `instance`, `mode`, `cache_key`, `structure_key`,
`cache_hit`, `started_at`, `summary`, `fallback_reason`) inside an HTML comment
in each GitHub Check Run's `output.text`.

For each enqueued `WorkItem` (`owner/repo#pr@sha` or `owner/repo@sha`):

1. **Read observed Check Run:** Lists Check Runs matching `CHECK_NAME` on the
   commit SHA.
2. **Already completed:** If the latest Check Run is `completed` and the item
   was not triggered by `check_run` `rerequested`, reconciliation is a no-op.
3. **Not yet started (or rerequested):**
   - **Force-push cancellation:** If an earlier SHA on the same PR has an active
     `graph_id`, `Reconciler` calls `DELETE /graphs/{old_graph_id}` to abort all
     in-flight RBE operations for the superseded build.
   - **Cross-commit analysis cache lookup:** Calls GitHub's Git Trees API
     (`GET /repos/{owner}/{repo}/git/trees/{sha}?recursive=1`), computes the
     build-definition `structure_key` via `graph.StructureKeyFromTree` (falling
     back to the raw commit SHA if the tree fetch fails), derives
     `graph.AnalysisCacheKey`, and queries `GET /graphs/cache/{key}` on `cas`
     (see [`analysis-cache.md`](analysis-cache.md)).
   - **Warm hit:** Materializes `cached.ToGraphSpec(...)` with `build_metadata`
     (`WORKQUEUE_KEY`, `GITHUB_REPO`, `GITHUB_SHA`, `CACHE_KEY`,
     `STRUCTURE_KEY`) and submits `POST /graphs` (`202 Accepted`). Option 1 DAGs
     run directly on the default RBE runner pool with zero `bazel-driver`
     involvement.
   - **Cold miss:** Submits an Option 2 fallback `GraphSpec` targeting
     `ci-substrate/env=bazel-driver` with the same `build_metadata` and
     environment variables so the driver fetches the commit, runs
     `bazel aquery --output=proto`, populates `PUT /graphs/cache/{key}`, and
     executes the build.
   - **Check Run creation:** Creates an `in_progress` Check Run embedding
     `BuildDetails`, and schedules a safety-net requeue (`REQUEUE_INTERVAL`,
     default `5m`).
4. **In progress:**
   - Queries `GET /graphs/{graph_id}?instance={instance}` on `cas`.
   - If terminal (`succeeded`, `failed`, `cancelled`), maps the status to the
     GitHub Check Run conclusion (`success`, `failure`, `cancelled`), formats a
     Markdown summary (mode, cache hit, node/cache counts, failing node errors,
     fallback reason), and updates the Check Run to `completed`.
   - If still `running`, schedules another safety-net requeue.
   - If `cas` returns `404` and `started_at` is older than `ORPHAN_TIMEOUT`
     (default `10m`), marks the Check Run `completed` / `failure` so builds
     cannot hang indefinitely across `cas` restarts.

---

## HTTP endpoints and CloudEvents wakeup

`cmd/gh-reconciler` serves three endpoints on `ADDR` (default `:8080`):

| Endpoint | Purpose |
|---|---|
| `POST /webhooks/github` | Verifies `X-Hub-Signature-256` (when `GITHUB_WEBHOOK_SECRET` is set) and enqueues `pull_request` (`opened`, `synchronize`, `reopened`), `push`, and `check_run` (`rerequested`) events. |
| `POST /events` | Receives CloudEvents 1.0 `dev.ci-substrate.graph.finished` and `dev.ci-substrate.bes.invocation.finished` webhooks from `cas`, extracts `build_metadata.WORKQUEUE_KEY`, and enqueues the key for immediate finalization. |
| `GET /healthz` | Liveness probe (`200 ok`). |

### Authentication

- **`cas` → `gh-reconciler` (`/events`):** Configure `cas` with
  `BES_WEBHOOK_URL=https://<reconciler-url>/events`, `BES_WEBHOOK_AUTH=gcp` (on
  GKE Workload Identity, granting `cas`'s GSA `roles/run.invoker` on Cloud Run)
  or `BES_WEBHOOK_AUTH=file` (in-cluster projected Kubernetes ServiceAccount
  JWT). No shared webhook secret is used.
- **`gh-reconciler` → `cas`:** Authenticates with `CAS_TOKEN` via the
  `x-ci-substrate-tenant` header.
- **`gh-reconciler` → GitHub:** Reads a short-lived GitHub App installation
  token (or OctoSTS token) from `GITHUB_TOKEN_FILE` on each request.

---

## Configuration

| Environment variable | Default | Description |
|---|---|---|
| `ADDR` | `:8080` | HTTP listen address. |
| `CAS_HTTP_ADDR` | *(required)* | Base URL of `cas`'s HTTP API (e.g. `http://cas.ci-substrate.svc.cluster.local:8981`). |
| `CAS_TOKEN` | *(required)* | Tenant token for `x-ci-substrate-tenant`. |
| `INSTANCE` | `tenant-a` | REAPI / `cas` tenant instance name. |
| `CHECK_NAME` | `ci-substrate` | GitHub Check Run name. |
| `TARGETS` | `//...` | Comma-separated Bazel target patterns. |
| `FLAGS` | *(empty)* | Comma-separated Bazel build flags included in the analysis cache key. |
| `BAZEL_VERSION` | *(empty)* | Bazel version included in the analysis cache key. |
| `FALLBACK_ENV` | `bazel-driver` | Substrate environment tag (`ci-substrate/env`) for cold misses and Option 2 fallbacks. |
| `FALLBACK_CMD` | `bazel-driver-run` | Command executed inside the `bazel-driver` actor. |
| `REQUEUE_INTERVAL` | `5m` | Safety-net poll interval while a build is `in_progress`. |
| `ORPHAN_TIMEOUT` | `10m` | Age after which a `404` graph on `cas` is marked `failure`. |
| `WORKERS` | `4` | Concurrent workqueue worker goroutines. |
| `GITHUB_API_BASE` | `https://api.github.com` | GitHub REST API base URL. |
| `GITHUB_TOKEN_FILE` | *(empty)* | Path to a file containing the GitHub Bearer token (re-read per request for rotation). |
| `GITHUB_WEBHOOK_SECRET` | *(empty)* | Optional HMAC-SHA256 secret for `X-Hub-Signature-256` verification. |

---

## `bazel-driver` Substrate manifests

The dedicated `ci-substrate/env=bazel-driver` pool is defined in
[`deploy/substrate/`](../deploy/substrate/):

- [`bazel-driver-template.yaml`](../deploy/substrate/bazel-driver-template.yaml):
  `ActorTemplate` with `SNAPSHOT_FIDELITY_MEMORY` and a persistent
  `/var/cache/bazel` output base so `bazel-driver` actors run in a separate pool
  from default RBE runners and keep Skyframe warm across commits.
- [`egress-bazel-driver.yaml`](../deploy/substrate/egress-bazel-driver.yaml):
  `EgressPolicy` allowing `cas:8980` and `cas:8981` with Substrate Actor JWT
  header replacement, `otel-collector:4317`, GitHub (`github.com`,
  `api.github.com`, `codeload.github.com`), and BCR mirrors.

---

## GCP Terraform deployment (`terraform/` + `gcp-deploy.json`)

[`terraform/`](../terraform/) is opted into `.github/workflows/deploy-gcp.yml`
via [`gcp-deploy.json`](../gcp-deploy.json) and deploys the full stack using
[`chainguard-dev/terraform-infra-common`](https://github.com/chainguard-dev/terraform-infra-common)
and
[`driftlessaf/terraform-infra-reconcilers`](https://github.com/driftlessaf/terraform-infra-reconcilers):

- **Shared VPC & GKE Standard cluster** ([`gke.tf`](../terraform/gke.tf)):
  `networking` and `gke` from `terraform-infra-common`, with the two-pool layout
  required by Agent Substrate (`always-on` tainted `NoSchedule` for control
  plane + `cas` + `ci-runner-base`, and spot `burst` autoscaling `0..4`).
- **In-cluster `ci-substrate` & Agent Substrate** ([`k8s.tf`](../terraform/k8s.tf),
  [`scripts/install-substrate-gke.sh`](../scripts/install-substrate-gke.sh)):
  builds `cas`, `cascache`, `casfs-csi`, `pool`, and `runner` with `ko`,
  deploys `cas` (with GKE Workload Identity, internal LoadBalancer for Cloud Run
  Direct VPC egress, and `BES_WEBHOOK_AUTH=gcp`), `cascache`, `casfs-csi`, and
  `pool`, and runs `install-substrate-gke.sh` to install `agent-substrate/substrate`,
  `WorkerPool`s, `AccessPolicy`, `CSIDriverConfig`/`StorageClass`, and the
  `ci-runner`, `ci-runner-env`, and `ci-bazel-driver` `ActorTemplate`s.
- **Cloud Run reconciler & CloudEvents** ([`main.tf`](../terraform/main.tf)):
  `cloudevent-broker`, `github-events`, and `authorize-private-service`
  (granting `cas`'s Workload Identity GSA `roles/run.invoker` on the broker
  ingress) from `terraform-infra-common`, plus `regional-go-reconciler`
  (building `cmd/gh-reconciler` with `ko` + GCS workqueue) and two
  `cloudevents-workqueue` subscriptions (`pullrequesturl` for GitHub events and
  `workqueuekey` for `dev.ci-substrate.*` completion events) from
  `terraform-infra-reconcilers`.

Both `enable_cluster` and `enable_reconciler` default to `true` (and can be
toggled independently in [`terraform/variables.tf`](../terraform/variables.tf)).


