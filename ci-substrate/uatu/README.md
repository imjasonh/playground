# ci-substrate/uatu

Deterministic simulation tests for [`ci-substrate`](../README.md) using
[`uatu`](../../uatu/README.md).

## Simulated Substrate & Kubernetes boundary

`go.ate.dev/substrate`'s control-plane servers (`cmd/ateapi`, `cmd/atecontroller`,
`cmd/atelet`) keep their implementation packages under `internal/` and require
PostgreSQL and sockets, so `ci-substrate/uatu` models the Agent Substrate and
Kubernetes boundary in-process ([`substrate_sim.go`](substrate_sim.go)) with no
TCP sockets or filesystem access (so everything runs under `GOOS=wasip1 GOARCH=wasm`):

- **Kubernetes `WorkerPool/scale` & Worker Pods (`simCluster.RoundTrip`)**:
  serves `/apis/ate.dev/v1/namespaces/{ns}/workerpools/{name}/scale` (`GET` and
  `PATCH` `application/merge-patch+json`) directly to `ci-substrate`'s real
  `workerpool.Scaler`, including ServiceAccount bearer token rotation (`401`
  recovery), transient `500`/`503` faults, asynchronous pod startup (`Pending` →
  `ACTIVE`), spontaneous worker pod preemption, and arbitrary pod selection on
  scale-down (which triggers Substrate's `DeleteWorker` semantics and crashes any
  actor bound to that pod).
- **Agent Substrate `ateapi.ControlClient` (`simControlClient`)**: models
  `GetActorTemplate`, paginated `ListActors`, `CreateActor` (including tag
  cloning with `SourceTag` and volume-free `envTemplate` enforcement),
  `CreateActorEgressPolicy` (with transient failures to exercise idempotent
  retries), asynchronous `ResumeActor` (`ResourceExhausted` when no `ACTIVE`
  worker has capacity, `RESUMING` → `RUNNING`, or mid-restore failure),
  `SuspendActor` (`SUSPENDING` → `SUSPENDED` creating a durable snapshot),
  `RevertActor` (`RUNNING`/`CRASHED` → `REVERTING` → `SUSPENDED`), `DeleteActor`
  (`DELETING` → removed, `NotFound` idempotency), spontaneous actor crashes, and
  non-owned actors in the same atespace.

## Tests

- [`pool_substrate_test.go`](pool_substrate_test.go) (`TestUatuPoolSubstrateLifecycle`):
  closed-loop simulation wiring real `actorpool.Pool`, `substrate.Actors`,
  `workerpool.Scaler`, and `exec.Scheduler` against `simCluster` and simulated
  runners across default, tag-cloned (`env=warm-go`), and clean-isolation
  (`isolation=clean`) platforms. Verifies actor bounds, non-owned actor
  preservation, egress policy attachment, burst `WorkerPool` scale-down safety
  (never scaling down while occupied), job completion during drain, and settling
  to `Warm` suspended actors + `0` burst workers.
- [`scheduler_test.go`](scheduler_test.go) (`TestUatuSchedulerMultiTenant`):
  multi-tenant `exec.Scheduler` under concurrent tenants, priority ordering,
  in-flight deduplication, `CancelOperation`, `GetOperation` isolation, lease
  expiration and retry up to `maxAttempts`, clean-isolation `Dirty` bot tracking
  and `ClearDirty`, and CAS output eviction invalidating stale `ActionCache` hits.
- [`cache_test.go`](cache_test.go) (`TestUatuCacheAndBlobEviction`):
  `cache.Cache` and `blob.Store` LRU eviction under multi-tenant reads,
  singleflight coalescing, unauthorized origin denials, origin poisoning, local
  store corruption (`OverwriteRaw`), and size-bounded eviction.
- [`substrate_adapter_test.go`](substrate_adapter_test.go)
  (`TestUatuSubstrateAdapterAndDirectory`): `substrate.Actors` and
  `substrate.Directory` under paginated `ListActors`, `PermissionDenied`
  propagation, interrupted `Create` retries, `Delete` `NotFound` idempotency,
  and transitional `ActorState` mapping.
- [`bes_webhook_test.go`](bes_webhook_test.go) (`TestUatuBESWebhookAndLifecycle`):
  multi-tenant `bes.Server` (`NewMemory`) and `bes.WebhookEmitter` with GCP
  OIDC ID token auth under colliding invocation IDs, BEP `BuildMetadata`
  persistence, trailing lifecycle deduplication, CloudEvents 1.0 headers,
  metadata-server `503` recovery, `401` forced token refresh, transient
  (`503`, `429`, timeout, transport error) vs. permanent (`400`) webhook faults,
  queue-full backpressure, and concurrent `Emit` + `Close` shutdown drain.
- [`graph_test.go`](graph_test.go) (`TestUatuGraphDAGAndFallback`):
  multi-tenant `graph.Engine` (`NewMemory`) exercising Option 1 static DAGs
  compiled from Bazel `aquery` protos (with ActionCache hits and Merkle output
  splicing), automatic Option 2 `bazel-driver` fallback on `is_tree_artifact` /
  `discovers_inputs`, fail-fast downstream skipping, mid-flight cancellation,
  and at-most-once `dev.ci-substrate.graph.finished` GCP OIDC CloudEvents.
- [`reconciler_test.go`](reconciler_test.go) (`TestUatuReconcilerCrossCommitAndForcePush`):
  end-to-end deterministic simulation of `reconciler.Reconciler` wired to
  `graph.Engine`, `exec.Scheduler`, and `bes.WebhookEmitter` (with GCP OIDC +
  `ce-workqueuekey` CloudEvent wakeups), verifying cold `bazel-driver` misses,
  cross-commit `StructureKeyFromTree` analysis cache hits on source-only edits,
  `BUILD.bazel` invalidation, and `graph.MergeCachedAnalyses` execution.

## Running

Under `uatu` (virtual clock, deterministic replay, automatic shrinking):

```bash
cargo build --release --manifest-path ../../uatu/Cargo.toml
UATU_SEED=1 GOOS=wasip1 GOARCH=wasm go test -v \
  -exec "$PWD/../../uatu/target/release/uatu exec" ./...
```

Natively with the Go race detector:

```bash
go test -race -v ./...
```
