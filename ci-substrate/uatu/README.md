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

## Multi-process Wasm cluster (`k8ssim` + `ateapisim` + unmodified binaries)

In addition to the in-process `uatu exec` tests above, `ci-substrate/uatu`
provides two simulator processes designed to run inside
[`uatu::cluster::Cluster`](../../uatu/README.md#multi-process-clusters)
alongside unmodified Go binaries compiled with `uatu/go/netoverlay/net_fake.go`:

- [`k8ssim/`](k8ssim): a real `k8s.io/apiserver` `GenericAPIServer` over a
  fault-injectable in-memory `storage.Interface` (HTTPS on `10.96.0.1:443`),
  including `workerpools/scale`, Server-Side Apply, WatchList bookmarks,
  finalizers, storage compaction (`410 Gone`), and a simulated
  `kube-controller-manager` (Deployment → ReplicaSet → Pod + GC).
- [`cmd/ateapisim/`](cmd/ateapisim): a standalone TLS/mTLS `ateapi.ControlServer`
  (gRPC on `10.96.0.2:443`), lightweight `workerv1.WorkerService` queue server
  (`10.96.0.2:8980`), and internal admin HTTP API (`10.96.0.2:8080`). Running
  `ateapisim` in its own Wasm process eliminates etcd/ateapi protobuf extension
  conflicts and enables independent `atecontroller ↔ k8ssim` vs.
  `atecontroller ↔ ateapisim` network partitions.
- [`cmd/objstoresim/`](cmd/objstoresim): a minimal Unix-socket gRPC server
  (`/run/objectstore-plugin/control.sock`) implementing `grpc.health.v1.Health`
  and `objectstore.ControlProviderServer` (plus optional `OBJSTORESIM_GCS_ADDR`
  HTTP stub) so unmodified `cmd/ateapi` boots cleanly.
- [`cmd/ateletsim/`](cmd/ateletsim): a lightweight mTLS Atelet (`:21998`) +
  `WorkerService` relay (`:8086`) simulator that registers its `Node`/`Pod` in
  `k8ssim`, mints a leaf certificate carrying the assigned Pod UID in the
  `substratex509` `PodIdentity` X.509 extension (`1.3.6.1.4.1.11129.2.12.1`),
  and serves `Run`, `Restore`, `Checkpoint`, `PromoteSnapshot`, and `Terminate`
  so unmodified `cmd/ateapi` exercises the full actor lifecycle.
- [`cmd/atefuzz/`](cmd/atefuzz): a deterministic mTLS gRPC workload driver that
  exercises concurrent multi-replica races, a `--mode=workercache-bug` live
  reproducer, an unscripted `--mode=dst` worker fuzzer, and a full
  `--mode=actor-dst` concurrent actor-lifecycle fuzzer against unmodified
  `cmd/ateapi` + `ateletsim`.
- [`../../uatu/tests/pgsim.rs`](../../uatu/tests/pgsim.rs) (`PgSim`): a
  deterministic, shared-cache in-memory SQLite-backed PostgreSQL v3 wire-protocol
  server listening on `VirtualNet` (`10.96.0.3:5432`) with virtual-clock
  `clock_timestamp()`/`now()`, `xid8` outbox functions (including `pin_xmin` for
  MVCC snapshot-horizon simulation), advisory locks, Postgres catalog views, and
  deterministic `40001` serialization-failure injection. This lets unmodified
  `go.ate.dev/substrate/cmd/ateapi` (including Goose v3 migrations, embedded
  OpenFGA, `atepg`, and `workercache`) run inside `uatu::cluster::Cluster`
  alongside `k8ssim`, `objstoresim`, and unmodified `cmd/atecontroller`.

Run the `k8ssim` Go tests natively:

```bash
(cd k8ssim && go test -v ./...)
```

Run the multi-process cluster suites from `uatu/`:

```bash
# Smoke + byte-for-byte deterministic replay (k8ssim + ateapisim + unmodified atecontroller):
cargo test --release --manifest-path ../../uatu/Cargo.toml --test cluster_test \
  unmodified_atecontroller_runs_against_simulated_k8s_in_uatu_cluster -- --ignored --nocapture

# End-to-end 4-process cluster (k8ssim + ateapisim + unmodified atecontroller + unmodified ci-substrate/cmd/pool):
cargo test --release --manifest-path ../../uatu/Cargo.toml --test cluster_test \
  unmodified_pool_and_atecontroller_end_to_end_in_uatu_cluster -- --ignored --nocapture

# Unmodified cmd/ateapi + cmd/atecontroller + k8ssim + objstoresim + PgSim (deterministic replay):
cargo test --release --manifest-path ../../uatu/Cargo.toml --test cluster_test \
  unmodified_ateapi_and_atecontroller_with_pgsim_in_uatu_cluster -- --ignored --nocapture

# Unmodified cmd/ateapi + cmd/atecontroller under PgSim 40001 + ateapi<->pgsim partition chaos:
cargo test --release --manifest-path ../../uatu/Cargo.toml --test cluster_test \
  unmodified_ateapi_and_atecontroller_pgsim_chaos -- --ignored --nocapture

# 2 concurrent unmodified cmd/ateapi replicas + atefuzz against shared PgSim:
cargo test --release --manifest-path ../../uatu/Cargo.toml --test cluster_test \
  unmodified_two_replica_ateapi_and_atefuzz_with_pgsim -- --ignored --nocapture

# Live reproducer for workercache.applyEvent UID-confusion erasure & zombie resurrection:
cargo test --release --manifest-path ../../uatu/Cargo.toml --test cluster_test \
  unmodified_ateapi_workercache_bug_repro -- --ignored --nocapture

# Unscripted seed-driven DST against unmodified cmd/ateapi (generic MVCC xmin stalls + cache==DB oracle):
cargo test --release --manifest-path ../../uatu/Cargo.toml --test cluster_test \
  unmodified_ateapi_dst_organically_finds_bug -- --ignored --nocapture

# Full actor-lifecycle DST: unmodified cmd/ateapi + unmodified fake-atelet + k8ssim + objstoresim + PgSim:
cargo test --release --manifest-path ../../uatu/Cargo.toml --test cluster_test \
  unmodified_ateapi_fake_atelet_actor_dst -- --ignored --nocapture

# Multi-seed chaos fuzzing (storage faults, 410 Gone, watch drops, k8s/ateapi partitions, cold restarts):
UATU_SEEDS=10 K8SSIM_FAULT_PCT=20 cargo test --release --manifest-path ../../uatu/Cargo.toml --test cluster_test \
  unmodified_atecontroller_chaos_invariants_multi_seed -- --ignored --nocapture

# 2-replica HA rolling-update split-brain chaos (paginated ListWorkers, tampering, multi-ns, MITM CA rotation):
UATU_SEEDS=10 K8SSIM_FAULT_PCT=25 cargo test --release --manifest-path ../../uatu/Cargo.toml --test cluster_test \
  unmodified_atecontroller_ha_rolling_update_chaos -- --ignored --nocapture
```


