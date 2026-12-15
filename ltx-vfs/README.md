# ltx-vfs

`ltx-vfs` pairs upstream C SQLite (`sqlite3.c`) with a sans-I/O Rust Virtual File System (VFS), a group-committed write sequencer, a zero-copy `xFetch` two-tier page cache, Copy-on-Write (CoW) branching, and online shadow-table schema promotion. Object storage holds the authoritative database state as immutable LTX v2 segments coordinated through conditional `If-Match` and `If-None-Match` ETag writes.

The core library and bundled `sqlite3.c` compile both natively (as a Rust library, the `ltx-vfs` CLI, and the `libltx_vfs` loadable SQLite extension) and to `wasm32-unknown-unknown` with zero OS threads or ambient clocks for deterministic simulation in [`uatu`](../uatu/README.md).

## Object storage layout

Each database tenant `<db_id>` stores its state under `<db_id>/`:

- `<db_id>/refs/<branch>.json`: Mutable branch pointer updated with `If-Match` or `If-None-Match: *`. Tracks `parent_branch`, `fork_txid`, `fork_manifest`, `head_manifest`, `lease_key`, `protected`, optional `expires_at_ms`, and `state`. A ref is a branch when `state` is `live`, which is also what a ref without `state` means. See [Copy-on-write forks and garbage collection](#copy-on-write-forks-and-garbage-collection) for the other states.
- `<db_id>/leases/<branch>.json`: Writer lease document containing `leader_id`, monotonic `epoch`, `expires_at_ms`, and optional `leader_url`. Every manifest commit checks `manifest.epoch <= local_epoch` so a stalled leader from an older epoch fails with `412 Precondition Failed` and demotes itself.
- `<db_id>/manifests/<txid>-e<epoch>-<tag>-<branch>.json`: Immutable snapshot listing `tip_txid`, `page_size`, `db_size_pages`, optional `pre_deploy_manifest`, and the active L0, L1, and L2 segment metadata (`bytes` and `index_offset`).
- `<db_id>/<branch>/l{0,1,2}/<min>-<max>-e<epoch>-<tag>.ltx`: Immutable LTX v2 segment files containing a 64-byte CRC64-checked header, sorted 4 KB page frames, a sorted page index with per-frame CRC64 checksums at `index_offset`, and a 16-byte file CRC64 trailer. A node uploads a segment with `If-None-Match: *`, so it never writes over one.
- `<db_id>/gc_lock.json`: Short-lived mark-and-sweep coordination document that names the sweep's holder and the segments it is deleting, so `ltx_create_branch` doesn't make a branch of a manifest that names one of them.

`<tag>` holds the writing node's ID, the time, and a counter, such as `snode-a-1700000000000-12`. No two objects share a key, even after GC deletes the first, so every cache, in memory or on disk, can key a segment or manifest by its object key alone.

Each `.json` object is an envelope, `{"crc64":"<16 hex digits>","doc":<document>}`, where `crc64` is the CRC64 of the document's bytes. A reader rejects an envelope whose checksum doesn't match and fetches it up to 3 times before it reports corrupt metadata.

## Copy-on-write forks and garbage collection

A `'cow'` fork copies its parent's manifest, so the new branch names the parent's segments. The parent can compact at the same time, and a GC sweep deletes the segments that compaction replaced once they're older than the grace period. A fork can't check its segments and write its ref in one request, so `ltx_create_branch` takes these steps:

1. Write the copied manifest.
1. Write `refs/<name>.json` with `state` set to `{"forking":{"until_ms":<deadline>}}`. From this write on, every sweep keeps the segments that the ref's manifests name. No node reads the ref as a branch, so nothing reads through it or commits to it.
1. Check that no sweep is deleting the copied segments. A sweep publishes its deletion batch in `gc_lock.json` before it reads the refs for the last time. So a sweep that didn't see the ref has either published a batch that the check reads, or already deleted the segments, which the check finds missing.
1. Change `state` to `live` with `If-Match`. If the check failed, change it to `abandoned` instead, and return an error.

A fork has 60 seconds to finish. After `until_ms`, a sweep changes the ref to `abandoned` with `If-Match` and stops keeping its segments. If the fork was only slow, its own `If-Match` write then fails, so a ref never becomes a branch after a sweep stopped keeping its segments.

Nothing deletes a `forking` or `abandoned` ref, because a delete can't be conditional and could remove a branch that another node had just created with the same name. An `abandoned` ref, or a `forking` ref past its deadline, stays until `ltx_create_branch` is called with the same name, which replaces it with `If-Match`.

## Cache, prefetching, and group commit

- **MVCC `PageMap`.** Each manifest compiles into a structural-sharing `Arc<PageMap>` chunked in 64-page leaves. On `xLock(SHARED)`, the VFS clones the `Arc<PageMap>` pointer without blocking concurrent compaction.
- **Tier 1 S3-FIFO RAM arena and zero-copy `xFetch`.** 4 KB-aligned `FrameSlot` buffers are keyed by `(segment_key, pgno)` so branches that share inherited segments reuse the same memory slots. Page 1 and B-tree interior pages (`0x02` and `0x05`) receive elevated S3-FIFO admission priority. SQLite `xFetch` and `xUnfetch` pin slots with an atomic borrow counter so eviction skips borrowed frames.
- **Tier 2 warm slab and coalesced prefetching.** Cold misses inspect `PageMap` across `pgno - 4 ..= pgno + 28` within the same LTX segment, fetch up to 128 KB in one `Range` request, verify per-frame CRC64 checksums, and populate Tier 2 and Tier 1.
- **Transparent WAL masking.** Reads of Page 1 offsets `18..20` mask `0x02` to `0x01` in memory so snapshots captured from WAL-mode databases open without `-shm` files.
- **Group-committed page coalescing.** `BatchBuffer` deduplicates repeated dirty page writes across queued transactions before writing one L0 segment, one immutable manifest, and one `If-Match` update on `refs/<branch>.json`.

## SQL functions and branch routing

Connections select branches through URI parameters, `ATTACH DATABASE`, or `PRAGMA ltx_branch`:

```sql
PRAGMA ltx_branch = 'feature-x';
SELECT count(*) FROM orders;

PRAGMA ltx_branch = 'main';
ATTACH DATABASE 'file:app.db?branch=feature-x' AS feat;
ATTACH DATABASE 'file:app.db?branch=main&txid=120' AS base;
```

When `PRAGMA ltx_branch` switches branches outside an active transaction, the VFS synthesizes a monotonic Page 1 `change_counter` and `schema_cookie` offset so SQLite flushes its connection page cache and reloads `sqlite_schema`. Calling `PRAGMA ltx_branch` inside an open transaction returns `SQLITE_BUSY`.

The extension registers six SQL functions on every connection:

| SQL function | Behavior |
| --- | --- |
| `ltx_create_branch(name, parent [, mode])` | Creates `refs/<name>.json` with `If-None-Match: *`, or replaces the ref that a failed fork left with `If-Match`. `mode` is `'cow'` for an `O(1)` manifest pointer copy or `'schema_only'` for a fresh `txid = 1` segment containing only `parent`'s `sqlite_schema` DDL. |
| `ltx_delete_branch(name)` | Deletes `refs/<name>.json` and `leases/<name>.json` for non-protected branches. |
| `ltx_deploy_diff(source, target)` | Table-valued function returning `(seq, change_type, object_type, object_name, ddl_sql, requires_table_copy, conflict_reason)` from a 3-way diff across `fork_txid`, `target`, and `source`, including live-row checks for new `UNIQUE`, `NOT NULL`, and `CHECK` constraints. |
| `ltx_deploy_branch(source, target)` | Runs a 4-phase Deploy Request. Category A changes run as direct DDL. Category B table rewrites create `_ltx_shadow_<T>` with live `INSERT`, `UPDATE`, and `DELETE` sync triggers, backfill rows in bounded chunks, verify `PRAGMA foreign_key_check` at cutover, and record `pre_deploy_manifest`. |
| `ltx_fast_forward(source, target)` | Swings `refs/<target>.json` to `source`'s head manifest with `If-Match` when `target` has no diverged commits since `fork_manifest`. |
| `ltx_revert_deploy(target)` | Restores `target` to `head_manifest.pre_deploy_manifest` at a bumped fencing `epoch`. |

## HTTP query protocol

`src/protocol.rs` defines how clients, edge forwarders, and the node that holds a branch's writer lease exchange queries. A client sends `POST /v1/query` with `{"sql": "...", "branch": "main"}` and gets back `{"columns", "rows", "changes", "txid", "branch"}`. A failed query returns `{"code", "message"}`, where `code` is one of `bad_request`, `not_found`, `stale_read`, `not_leader`, `loop_detected`, `conflict`, `unavailable`, or `internal`.

| Header | Direction | Meaning |
| --- | --- | --- |
| `x-ltx-txid` | Response | The branch's transaction ID after the query. |
| `x-ltx-min-txid` | Request | The highest `x-ltx-txid` the client has seen. A node whose copy of the branch is older refreshes it first, and returns `stale_read` if it can't catch up, so the client reads its own writes. |
| `x-ltx-forwarded-by` | Request | Comma-separated IDs of the nodes that forwarded the query. A node refuses a query that already names it with `loop_detected`. |
| `traceparent` | Request | W3C Trace Context. Each hop forwards a child of the span it received. |

JSON numbers can't hold every SQLite value exactly. Integers outside ±(2^53 − 1) are `{"$int": "<decimal>"}`, infinite and NaN reals are `{"$real": "inf"}`, `{"$real": "-inf"}`, or `{"$real": "nan"}`, and blobs are `{"$hex": "<hex>"}`.

A node with `NodeConfig::advertise_url` set writes that URL into the leases it holds as `leader_url`, so other nodes know where to forward writes.

## Object store authentication

Authentication is decoupled behind the `AuthProvider`, `TokenProvider`, and `S3CredentialProvider` traits in `src/auth.rs`, so custom strategies (such as presigned URL callbacks or SAS tokens) plug into `GcsObjectStore` and `S3ObjectStore` without changing the engine.

- **Google Cloud Storage (`gs://<bucket>[/<prefix>]`):** `GcsObjectStore::from_env` uses `GcsAdcAuth::from_env`, which resolves Application Default Credentials in order: `GOOGLE_OAUTH_ACCESS_TOKEN`, `GOOGLE_APPLICATION_CREDENTIALS` or `$HOME/.config/gcloud/application_default_credentials.json` (`authorized_user` refresh token or `service_account` RS256 JWT), and the GCE / Cloud Run metadata server (`GCE_METADATA_HOST` or `metadata.google.internal`). When `STORAGE_EMULATOR_HOST` is set, it uses `NoAuth`.
- **Amazon S3 and S3-compatible stores (`s3://<bucket>[/<prefix>]`):** `S3ObjectStore::from_env` uses `S3SigV4Auth::from_env`, signing requests with AWS Signature Version 4 from `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY`, optional `AWS_SESSION_TOKEN`, `AWS_REGION` (or `AWS_DEFAULT_REGION`), and optional `AWS_ENDPOINT_URL` (path-style for R2, MinIO, or Tigris).

Pass `--bucket gs://my-bucket/prefix` or `--bucket s3://my-bucket/prefix` to the CLI, or set `LTX_BUCKET` when loading `libltx_vfs` into `sqlite3`.

## Metrics and tracing

`EngineMetrics` keeps the engine's counters, the L0 segment gauge, and latency histograms, and `LtxDatabase::metrics()` returns a copy. To send the same values somewhere else as well, give the node a `MetricsSink` in `NodeConfig::telemetry` (or call `LtxDatabase::set_telemetry`). The engine calls the sink where it updates `EngineMetrics`, with static names, enum labels, and numeric values, so a sink call doesn't allocate. Latency observations for commits, Tier 3 range fetches, and store requests need a `Clock` in the same `Telemetry`. Without a clock, the engine records no latency. `InstrumentedStore` wraps any store and counts its requests by operation.

These exporters are off by default:

| Feature | What it adds |
| --- | --- |
| `prometheus` | `PrometheusExporter::render` writes `EngineMetrics` in the Prometheus text exposition format, with optional constant labels such as `node` or `db`. |
| `otel` | `OtelSink`, a `MetricsSink` that records each value on OpenTelemetry metrics API instruments from a `Meter`. |
| `analytics-engine` | `data_points` turns two `EngineMetrics` snapshots into Workers Analytics Engine data points (reads, writes, and latency), within its limits of 20 blobs, 20 doubles, and a 96-byte index. Each point serializes as the argument to `writeDataPoint`. Counters are the difference between the snapshots. |

`src/trace.rs` carries W3C Trace Context through a query without thread-local state, so it works on `wasm32`. `TraceScope` holds the current trace context for a database handle. `TracingAuth` wraps an `AuthProvider` and adds a `traceparent` header with a new child span to each object-store request. `QueryTracer::execute` runs a query under a parent context from the `traceparent` request header (or a new root), and returns a `QuerySpan` with start and end times from the injected clock, the parent span ID, and attributes such as `min_txid`, `tip_txid`, and the number of store requests. `QuerySpan` serializes to JSON. It isn't exported through OpenTelemetry, because the OpenTelemetry API can't set the span IDs that the object-store requests already carry.

## Benchmarks

`ltx-bench` measures five scenarios against any store that `--store` accepts (`memory://`, a directory, `gs://`, or `s3://`):

| Scenario | What it measures |
| --- | --- |
| `tps` | Group commit: transactions per second, batch latency, and store requests per batch. |
| `cold` | Point lookups on a 100 MB database, each from a new node with empty caches: p50 and p99 latency and store requests per lookup. `--compact` compacts the database first. |
| `fanout` | Warm point lookups from `--readers` threads, each with its own node. |
| `failover` | The leader stops without releasing its lease. A standby retries the lease every `--failover-poll-ms` until it can write, and the recovery time is the wait plus the takeover. |
| `hotpath` | Full scans with no sink and with a counting sink, and the cost of one metrics update. |

For example, to run every scenario on the memory store with the S3 latency profile:

```bash
cargo run --release --bin ltx-bench -- --latency s3 --compact --out results.json
```

`--latency gcs`, `s3`, or `r2` wraps the store in a decorator that sleeps before each request: a first-byte time for the operation, plus transfer time, with jitter and an occasional slow request. The profiles are estimates of same-region latency, not measurements. The results go to `--out` as JSON. With `--slo`, `ltx-bench` checks the results against a thresholds file, adds the checks to the report, and exits with status 1 when a check fails or a named metric is missing:

```json
{"thresholds": {"cold_lookup.p99_ms": {"max": 500}, "group_commit.tps": {"min": 100}}}
```

`bench/slo-smoke.json` is the check that `scripts/ci.sh` runs. `bench/slo-gcs.json` holds targets for a run against Cloud Storage.

### Local results

These results come from a release build on the Cloud Agent VM with `--compact` and the default sizes: 2,000 transactions in batches of 50, a 100 MB database (100,000 rows), 50 cold lookups, 4 readers with 200 lookups each, and a 3-second lease. Latencies are in milliseconds.

| Store | Latency | Commits/s | Batch p50 / p99 | Cold lookup p50 / p99 | Requests per cold lookup | Fan-out reads/s | Fan-out p50 / p99 | Failover recovery |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Memory | none | 90,385 | 0.5 / 0.7 | 4.1 / 4.9 | 6 | 45,002 | 0.07 / 0.15 | 3,000 |
| Memory | GCS | 199 | 238.1 / 485.9 | 195.9 / 332.1 | 6 | 122 | 30.16 / 37.81 | 3,334 |
| Memory | S3 | 330 | 144.3 / 289.0 | 137.4 / 227.6 | 6 | 182 | 20.09 / 25.48 | 3,202 |
| Memory | R2 | 192 | 248.3 / 496.1 | 228.9 / 386.5 | 6 | 106 | 35.04 / 43.98 | 3,348 |
| Directory | none | 35,680 | 1.4 / 1.6 | 4.2 / 4.9 | 6 | 24,925 | 0.12 / 0.20 | 3,001 |
| Directory | GCS | 199 | 238.5 / 485.8 | 197.5 / 333.2 | 6 | 125 | 30.30 / 38.04 | 3,335 |
| Directory | S3 | 328 | 145.2 / 289.8 | 138.1 / 228.5 | 6 | 187 | 20.11 / 25.96 | 3,203 |
| Directory | R2 | 192 | 248.3 / 497.0 | 229.0 / 386.4 | 6 | 104 | 35.07 / 43.95 | 3,348 |

Each group commit makes 5 store requests, 3 of them writes, and each warm read makes 1. Without `--compact`, the cold database has 26 L0 segments, and a cold lookup on the memory store with the GCS profile makes 31 requests and takes 952 ms at p50 and 1,232 ms at p99. The `hotpath` scenario measured between 232 and 239 µs per 2,000-row scan with no sink, and a counting sink changed that by between -1.9% and +2.1% across the eight runs. One metrics update takes 2.4 ns with no sink and 15.7 ns with a counting sink.

### Run against cloud storage

The cloud scenarios haven't been run yet. To run them, use a VM or job in the bucket's region so that the numbers don't include internet latency:

- **Cloud Storage:** with Application Default Credentials, run `ltx-bench --store gs://<bucket>/bench --slo bench/slo-gcs.json --out gcs.json`.
- **Amazon S3:** with the `AWS_*` variables from [Object store authentication](#object-store-authentication), run `ltx-bench --store s3://<bucket>/bench --out s3.json`.
- **Cloudflare R2:** set `AWS_ENDPOINT_URL=https://<account>.r2.cloudflarestorage.com`, `AWS_REGION=auto`, and an R2 API token's keys, then run `ltx-bench --store s3://<bucket>/bench --out r2.json`. Outside Cloudflare, this measures R2 from wherever `ltx-bench` runs, not from a Worker.

Each run writes databases under the `--run-id` prefix, which defaults to `bench-<start time>`. Delete that prefix afterward.

To measure a deployed node end to end, pass its base URL with `--endpoint`. `ltx-bench` then sends the `tps`, `cold`, and `fanout` scenarios as `POST /v1/query` requests. Each request carries a new root `traceparent` and the highest `x-ltx-txid` seen so far as `x-ltx-min-txid`, and retries the error codes that the protocol marks as retryable. The results are `remote_write`, `remote_lookup`, and `remote_fanout`, each with `count`, `per_second`, `p50_ms`, and `p99_ms`. The `failover` and `hotpath` scenarios need direct access to the store, so remote mode skips them.

- **Cloud Run with Cloud Storage or S3:** deploy a node in the bucket's region and run `ltx-bench --endpoint https://<service>.run.app --scenarios tps,cold,fanout`. To measure failover, run the `failover` scenario with `--store` against the same bucket from that region.
- **Workers with R2:** run `ltx-bench --endpoint https://<worker>.<account>.workers.dev --scenarios tps,cold,fanout`. Requests that the Worker sends to R2 don't appear in `ltx-bench`'s request counts. If the Worker writes `data_points` to Analytics Engine, read the counts there.

## Build and test

To format-check, lint, test, and run the CLI benchmark locally, execute the following commands from `ltx-vfs/`:

```bash
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo clippy --target wasm32-unknown-unknown --no-default-features -- -D warnings
cargo test
cargo run -- bench --txs 200 --batch-size 50
```

To run the deterministic multi-isolate Wasm simulation and fault-injection exploration in `ltx-vfs/uatu/`, execute the following command from the repository root:

```bash
bash .github/scripts/test-uatu-app.sh ltx-vfs
```

See [`future-work.md`](future-work.md) for items from issue #938 planned for follow-up pull requests.
