# ltx-vfs

`ltx-vfs` pairs upstream C SQLite (`sqlite3.c`) with a sans-I/O Rust Virtual File System (VFS), a group-committed write sequencer, a zero-copy `xFetch` two-tier page cache, Copy-on-Write (CoW) branching, and online shadow-table schema promotion. Object storage holds the authoritative database state as immutable LTX v2 segments coordinated through conditional `If-Match` and `If-None-Match` ETag writes.

The core library and bundled `sqlite3.c` compile both natively (as a Rust library, the `ltx-vfs` CLI, and the `ltx-vfs-server` HTTP server) and to `wasm32-unknown-unknown` with zero OS threads or ambient clocks for deterministic simulation in [`uatu`](../uatu/README.md).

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

The extension registers seven SQL functions on every connection:

| SQL function | Behavior |
| --- | --- |
| `ltx_create_branch(name, parent [, mode])` | Creates `refs/<name>.json` with `If-None-Match: *`, or replaces the ref that a failed fork left with `If-Match`. `mode` is `'cow'` for an `O(1)` manifest pointer copy or `'schema_only'` for a fresh `txid = 1` segment containing only `parent`'s `sqlite_schema` DDL. |
| `ltx_delete_branch(name)` | Deletes `refs/<name>.json` and `leases/<name>.json` for non-protected branches. |
| `ltx_deploy_diff(source, target)` | Table-valued function returning `(seq, change_type, object_type, object_name, ddl_sql, requires_table_copy, conflict_reason)` from a 3-way diff across `fork_txid`, `target`, and `source`, including live-row checks for new `UNIQUE`, `NOT NULL`, and `CHECK` constraints. |
| `ltx_deploy_branch(source, target)` | Runs a 4-phase Deploy Request. Category A changes run as direct DDL. Category B table rewrites create `_ltx_shadow_<T>` with live `INSERT`, `UPDATE`, and `DELETE` sync triggers, backfill rows in bounded chunks, verify `PRAGMA foreign_key_check` at cutover, and record `pre_deploy_manifest`. |
| `ltx_fast_forward(source, target)` | Swings `refs/<target>.json` to `source`'s head manifest with `If-Match` when `target` has no diverged commits since `fork_manifest`. |
| `ltx_deploy_cleanup(target)` | Drops the `_ltx_shadow_*` tables and `_ltx_trg_*` triggers that a failed deploy left on `target`, and returns how many it dropped. Call it after a deploy fails, with no other deploy of `target` running. |
| `ltx_revert_deploy(target)` | Restores `target` to `head_manifest.pre_deploy_manifest` at a bumped fencing `epoch`. |

## Guides

- [Use a database in GCS or S3 from your machine](docs/local.md), with the credentials already on it.
- [Use ltx-vfs from Cloudflare Workers with R2](docs/workers-r2.md).
- [Use ltx-vfs from a Go app on Cloud Run](docs/cloud-run-go.md), with a pure Go `database/sql` driver and ambient Google credentials.
- [Use ltx-vfs from a Go function on AWS Lambda](docs/lambda-go.md), with the same driver and the execution role's credentials.

## HTTP query protocol

`src/protocol.rs` defines how clients, edge forwarders, and the node that holds a branch's writer lease exchange queries. A client sends `POST /v1/query` with `{"sql": "...", "branch": "main", "idempotency_key": "..."}` and gets back `{"columns", "rows", "changes", "txid", "branch"}`. A failed query returns `{"code", "message"}`, where `code` is one of `bad_request`, `not_found`, `stale_read`, `not_leader`, `loop_detected`, `conflict`, `unavailable`, or `internal`. `ErrorCode::for_engine_error` gives every engine error the same code on Workers, the server, and the browser:
- Another node holding or taking the writer lease is `not_leader`, so the client re-routes.
- A lost commit race or a busy database is `conflict`.
- An object store or I/O failure is `unavailable`.
- Corrupt data or metadata is `internal`.
- A deploy whose schemas conflict is `bad_request`, because it fails the same way until a branch changes.

Clients retry `stale_read`, `not_leader`, `conflict`, and `unavailable`, and a request whose response never arrived when it carries an idempotency key. Each request stands alone. A request can wrap its statements in `BEGIN` and `COMMIT`, but one that ends inside a transaction is rolled back and fails with `bad_request`. The request has no bound parameters, so a client that builds SQL from user input has to quote the values itself.

### Retries and idempotency keys

A write can commit even when its response never reaches the client, so a retry without more information could apply it twice. `idempotency_key` (optional; 1 to 128 characters from `[A-Za-z0-9._:-]`) makes a retry safe. The node that holds the branch's writer lease records the key and the response in the request's own commit, in the reserved `_ltx_idempotency` table on that branch. A request that commits always has its record, and a request that fails has none. A later request with the same key on the same branch returns the recorded response, `txid` included, and runs nothing. A duplicate that races the first either finds the first's record or loses the commit race and finds the record when it retries, so the request applies once. This holds the same way on the Workers edge, through the sequencer, and on the server on Cloud Run or Lambda, because the lease holder records the key wherever the write runs.

- A key lasts 24 hours from its commit. A request with an expired key runs again. Each write that records a key also prunes up to 64 expired ones.
- A request that writes nothing records nothing, so read-only requests need no key. Sending one costs a lookup.
- A keyed request can't end inside a transaction or switch branches with `PRAGMA ltx_branch`; it fails with `bad_request`.
- A fork copies `_ltx_idempotency` with the rest of the data, but a record answers only requests on the branch that recorded it. Schema extraction, schema-only branches, and deploys skip `_ltx_` tables.
- Reverting a deploy restores the branch's earlier head, records included, so a request recorded after that head runs again when it's retried.

Generate one random key for each logical request and send the same key on each retry of it. The TypeScript client and the Go driver do this, so they also retry a request whose connection failed. Over gRPC, the key is the `idempotency_key` field of `QueryRequest`.

| Header | Direction | Meaning |
| --- | --- | --- |
| `x-ltx-txid` | Response | The branch's transaction ID after the query. |
| `x-ltx-min-txid` | Request | The highest `x-ltx-txid` the client has seen. A node whose copy of the branch is older refreshes it first, and returns `stale_read` if it can't catch up, so the client reads its own writes. |
| `x-ltx-forwarded-by` | Request | Comma-separated IDs of the nodes that forwarded the query. A node refuses a query that already names it with `loop_detected`. |
| `traceparent` | Request | W3C Trace Context. Each hop forwards a child of the span it received. |

JSON numbers can't hold every SQLite value exactly. Integers outside ±(2^53 − 1) are `{"$int": "<decimal>"}`, infinite and NaN reals are `{"$real": "inf"}`, `{"$real": "-inf"}`, or `{"$real": "nan"}`, and blobs are `{"$hex": "<hex>"}`.

A node with `NodeConfig::advertise_url` set writes that URL into the leases it holds as `leader_url`, so other nodes know where to forward writes.

## Object store authentication

Authentication is decoupled behind the `AuthProvider`, `TokenProvider`, and `S3CredentialProvider` traits in `src/auth.rs`, so custom strategies plug into the object stores without changing the engine.

- **Google Cloud Storage (`gs://<bucket>[/<prefix>]`):** `GcsObjectStore::from_env` uses `GcsAdcAuth::from_env`, which resolves Application Default Credentials in order: `GOOGLE_OAUTH_ACCESS_TOKEN`, `GOOGLE_APPLICATION_CREDENTIALS` or `$HOME/.config/gcloud/application_default_credentials.json`, and the GCE / Cloud Run metadata server (`GCE_METADATA_HOST` or `metadata.google.internal`). The credentials file can hold an `authorized_user` refresh token, a `service_account` key (RS256 JWT), or an `external_account` for Workload Identity Federation, which exchanges a subject token from a file or URL at the Security Token Service and, when the file names one, impersonates a service account. When `STORAGE_EMULATOR_HOST` is set, it uses `NoAuth`.
- **Amazon S3 and S3-compatible stores (`s3://<bucket>[/<prefix>]`):** `S3ObjectStore::from_env` uses `S3SigV4Auth::from_env`, which signs requests with AWS Signature Version 4 for `AWS_REGION` (or `AWS_DEFAULT_REGION`) and, with `AWS_ENDPOINT_URL`, sends them path-style to R2, MinIO, or Tigris. Credentials come from the chain the AWS SDKs use, in this order: `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY`, and `AWS_SESSION_TOKEN`; the `AWS_PROFILE` (or `default`) profile in the shared config and credentials files, including roles assumed through `source_profile`, `credential_source`, or `web_identity_token_file` (SSO and `credential_process` profiles aren't supported); web identity (`AWS_WEB_IDENTITY_TOKEN_FILE` and `AWS_ROLE_ARN`); ECS container credentials; and EC2 IMDSv2. Temporary credentials are cached and refreshed five minutes before they expire.
- **Presigned URLs:** `PresignedUrlAuth` sends each request to a URL from a `Presigner` callback, such as a service that signs URLs for its tenants. It caches each signed URL until shortly before it expires, never the response, so refs are always read fresh.
- **Read-only snapshots (any other `https://` or `http://` URL):** `SnapshotObjectStore` serves one SQLite database file or one LTX file over Range requests as the `main` branch of a read-only database. Every ref read sends a `HEAD`, so a replaced file is picked up, and reads of the replaced file's segment fail instead of mixing versions. Set `NodeConfig::page_size` to the file's page size (`SnapshotStore::page_size`) before opening it. A database whose page size differs from the node's fails with `PageSizeMismatch`.

With the `async-http` feature, `src/async_http.rs` adds `ReqwestTransport`, which runs the same stores over `reqwest` as `AsyncObjectStore`s inside a Tokio runtime (`AsyncGcsObjectStore`, `AsyncS3ObjectStore`, `AsyncSnapshotStore`, and `open_async_store_from_uri`). Their futures aren't `Send`, so drive them on a current-thread runtime or a `LocalSet`. Providers that might fetch a token over blocking HTTP sign on Tokio's blocking pool.

Pass `--bucket gs://my-bucket/prefix` or `--bucket s3://my-bucket/prefix` to the CLI, or set `LTX_BUCKET` for `ltx-vfs-server`.

## Metrics and tracing

`EngineMetrics` keeps the engine's counters, the L0 segment gauge, and latency histograms, and `LtxDatabase::metrics()` returns a copy. To send the same values somewhere else as well, give the node a `MetricsSink` in `NodeConfig::telemetry` (or call `LtxDatabase::set_telemetry`). The engine calls the sink where it updates `EngineMetrics`, with static names, enum labels, and numeric values, so a sink call doesn't allocate. Latency observations for commits, Tier 3 range fetches, and store requests need a `Clock` in the same `Telemetry`. Without a clock, the engine records no latency. `InstrumentedStore` wraps any store and counts its requests by operation.

These exporters are off by default:

| Feature | What it adds |
| --- | --- |
| `prometheus` | `PrometheusExporter::render` writes `EngineMetrics` in the Prometheus text exposition format, with optional constant labels such as `node` or `db`. |
| `otel` | `OtelSink`, a `MetricsSink` that records each value on OpenTelemetry metrics API instruments from a `Meter`. |
| `analytics-engine` | `data_points` turns two `EngineMetrics` snapshots into Workers Analytics Engine data points (reads, writes, and latency), within its limits of 20 blobs, 20 doubles, and a 96-byte index. Each point serializes as the argument to `writeDataPoint`. Counters are the difference between the snapshots. |
| `otlp` | `OtlpConfig::from_env` reads the standard `OTEL_*` variables, and `OtlpTelemetry` exports metrics through an `OtelSink` and query spans as a `SpanSink`, over OTLP/HTTP with protobuf bodies. The `server` feature turns it on. |

`src/trace.rs` carries W3C Trace Context through a query without thread-local state, so it works on `wasm32`. `TraceScope` holds the current trace context for a database handle. `QueryTracer::execute` runs a query under a parent context from the `traceparent` request header (or a new root), and `QueryTracer::trace` does the same for a query future that the caller runs. Both return a `QuerySpan` with start and end times from the injected clock, the parent span ID, attributes such as `min_txid`, `tip_txid`, and the number of store requests, and the store's HTTP requests as `RequestSpan`s. `UreqTransport::with_trace` (which `open_traced_store_from_uri` uses) sends each GCS or S3 request with a child `traceparent`, before auth signs it, and records the request under the query. `TracingAuth` adds the header without recording, for other transports. `QuerySpan` serializes to JSON, and a `SpanSink` receives each one. The OpenTelemetry API's span builder can't set span IDs, so `otlp` builds the SDK's span data itself and keeps the IDs that the headers carried: a client's span, the query's span, and the store's request spans join one trace.

### Export by runtime

Each runtime exports through its platform's own collection, once you configure it:

| Runtime | Metrics | Traces | Setup |
| --- | --- | --- | --- |
| Cloudflare Workers | Workers Analytics Engine, through the template's `LTX_METRICS` binding | Workers Traces records each invocation and its `fetch`, R2, and Durable Object calls | [Worker template](templates/worker/README.md#metrics-and-traces) |
| Cloud Run | OTLP to an OpenTelemetry Collector sidecar, then Cloud Monitoring | The same sidecar, then Cloud Trace | [Cloud Run guide](docs/cloud-run-go.md#metrics-and-traces) |
| AWS Lambda | OTLP to the ADOT Collector extension, then CloudWatch | The same extension, then X-Ray | [Lambda guide](docs/lambda-go.md#metrics-and-traces) |
| Browser | `Database.metrics()` | None | Not exported |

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
## Cloudflare Workers runtime

The `workers` Cargo feature, off by default, runs ltx-vfs in a Cloudflare Worker on wasm32 with R2 as the only durable state. Build it with `--no-default-features --features workers`. Everything except `src/workers/bindings.rs` is plain Rust that compiles and tests natively against fakes.

| Module | Purpose |
| --- | --- |
| `workers::r2` | `R2ObjectStore`, an `AsyncObjectStore` over an R2 binding. Puts with `If-Match` or `If-None-Match: *` map R2's failed precondition to `PreconditionFailed`. Also covers `Range` reads, `head`, `delete`, and paginated `list`. |
| `workers::segment_cache` | `SegmentCacheStore` serves `get_range` for `.ltx` segment keys from a `RangeCache`, filling it on a miss. Refs, leases, and `gc_lock.json` change in place, so they always go to the inner store. |
| `classify` | `is_read_only` sends a statement to the local node only when every statement in it is `SELECT`, a `WITH` that ends in `SELECT`, `EXPLAIN`, or a read-only `PRAGMA`. Anything else, including `ltx_*` functions other than `ltx_deploy_diff`, counts as a write. |
| `workers::edge` | `EdgeNode::handle` serves the [HTTP query protocol](#http-query-protocol). It runs reads locally and honors `x-ltx-min-txid`. It forwards writes, with `x-ltx-forwarded-by` and a child `traceparent`, to the lease holder's `leader_url` or to a sequencer, and runs a write itself when no other node holds a live lease. |
| `workers::bindings` | wasm32 only. Connects the traits above to `worker::Bucket`, `caches.default` (`CacheApi`), `fetch`, and Durable Object stubs (`WorkerForwarder`). `serve_query` turns a `worker::Request` into a response. |

Writes route one of two ways:

- **Durable Object sequencer.** `WriteRoute::Sequencer` sends every write to the Durable Object named by `idFromName(db_id)`, which runs it on its own `EdgeNode`. The Durable Object keeps nothing in its own storage: a replacement instance takes the writer lease from R2 once the old one expires.
- **Lease only.** `WriteRoute::Lease` uses no Durable Object. Isolates have no URL that other isolates can reach, so a write on an isolate that doesn't hold the lease fails with `not_leader` until the lease expires (3 seconds by default). Use this route only for a database with one writer at a time.

The Cache API is per data center and stores nothing on `workers.dev`, so `SegmentCacheStore` helps only on a custom domain. Its keys are URLs under a base you choose that encode the object key and the byte range.

SQLite can't wait on R2 inside a SQL function, so on wasm32 the `ltx_*` control functions in [SQL functions and branch routing](#sql-functions-and-branch-routing) return an error. A Worker that creates, deploys, or deletes branches calls `LtxDatabase::create_branch_async` and the other `_async` methods itself.

[`templates/worker/`](templates/worker/README.md) is a Worker crate that wires these together with an R2 bucket and an optional sequencer. [`sdk/worker/`](sdk/worker/README.md) is `@ltx-vfs/worker`, a TypeScript client that decodes `$int`, `$real`, and `$hex` values, retries retryable errors with backoff, and sends the highest `x-ltx-txid` it has seen on each branch as `x-ltx-min-txid`. `bash scripts/ci.sh` lints the feature for wasm32, runs its native tests, builds the template and checks that every wasm import is wasm-bindgen glue, and tests the client.

## Serve a database

### Choose the bucket per connection

The `bucket=` URI parameter opens a store for that connection, and takes precedence over `LTX_BUCKET`:

```sql
ATTACH DATABASE 'file:app.db?vfs=ltx&bucket=gs://my-bucket/prefix&branch=main' AS app;
```

`bucket=` takes the same URIs as `--bucket`: `gs://`, `s3://`, `memory://`, `file://<path>`, or a directory path. The database's ID in the bucket is the `db=` parameter, or the file name without its extension (`app` here). Connections that name the same file, bucket, and database share one node. A store that can't be opened fails the open with `SQLITE_CANTOPEN`. Without the `cloud` feature, only `memory://` and directories work.

`ltx-vfs-server` disables `ATTACH` (except temporary databases `''` and `':memory:'`, which `VACUUM` uses) so SQL queries can't open another bucket or a local file.

### Run the server

The `server` feature builds `ltx-vfs-server`, which serves one database on one port:

- `POST /v1/query`: the [HTTP query protocol](#http-query-protocol).
- `/ltx.v1.Query/Query`: the same call over gRPC, defined in [`proto/ltx/v1/query.proto`](proto/ltx/v1/query.proto). Request metadata carries the protocol's headers, response metadata carries `x-ltx-txid`, and a failed call carries the protocol's error code in `x-ltx-error-code`. `ltx_vfs::server::grpc::QueryClient` is a Rust client.
- `GET /healthz`: `200` while the database thread runs.

```bash
cargo run --release --no-default-features --features server --bin ltx-vfs-server -- \
  --bucket gs://my-bucket/prefix --db app --advertise-url http://10.0.0.5:8080
```

| Flag | Variable | Default | Meaning |
| --- | --- | --- | --- |
| `--bucket` | `LTX_BUCKET` | none | The bucket URI. |
| `--db` | `LTX_DB` | `app` | The database's ID in the bucket. |
| `--node-id` | `LTX_NODE_ID` | random | The node's ID, unique among the nodes that share the bucket. |
| `--advertise-url` | `LTX_ADVERTISE_URL` | none | The base URL where other nodes reach this one. The node writes it into its leases as `leader_url`. |
| `--port` | `PORT` | `8080` | The port to listen on, on every interface. |
| `--tier2-bytes` | `LTX_TIER2_BYTES` | 64 MiB | The size of the Tier 2 page cache. |
| `--tier2-slab` | `LTX_TIER2_SLAB` | none | A file to hold Tier 2 as a memory-mapped ring slab. |

A dedicated thread owns the database and runs its queries one at a time, so the object store's blocking calls never run on an async worker. When a write fails because another live node holds the branch's lease, the node forwards the query to that lease's `leader_url`, adds its ID to `x-ltx-forwarded-by`, and sends a child of the incoming `traceparent`. If the lease has no `leader_url`, or that node is unreachable, the query fails with `not_leader`.

The server has no authentication of its own: anyone who can reach its port can run any SQL on the database, including writes and branch changes. Put it behind something that authenticates callers, such as Cloud Run IAM, or on a network that only trusted clients reach. Queries may not `ATTACH` other databases or local files (only temporary `''` and `':memory:'` attachments, which `VACUUM` uses, are allowed); any other `ATTACH` or `VACUUM INTO` fails with `bad_request`.

### Export metrics and traces

`ltx-vfs-server` exports over OTLP/HTTP with protobuf bodies when the standard OpenTelemetry variables ask it to. With none of them set, it exports nothing. At startup it logs a `telemetry` line with the endpoints it uses.

| Variable | Effect |
| --- | --- |
| `OTEL_EXPORTER_OTLP_ENDPOINT` | The collector's base URL. The server appends `/v1/traces` and `/v1/metrics`. Setting it turns on both signals. |
| `OTEL_EXPORTER_OTLP_TRACES_ENDPOINT`, `OTEL_EXPORTER_OTLP_METRICS_ENDPOINT` | The full URL for one signal. Setting one turns on that signal. |
| `OTEL_TRACES_EXPORTER`, `OTEL_METRICS_EXPORTER` | `otlp` or `none`. `otlp` with no endpoint sends to `http://localhost:4318`. |
| `OTEL_EXPORTER_OTLP_PROTOCOL` and the per-signal variants | Only `http/protobuf`, the default. Any other value stops the server at startup. |
| `OTEL_EXPORTER_OTLP_HEADERS` | Headers for every export request, such as `authorization=Bearer%20TOKEN`. |
| `OTEL_EXPORTER_OTLP_TIMEOUT` | Milliseconds an export may take. The default is 10000. |
| `OTEL_SERVICE_NAME`, `OTEL_RESOURCE_ATTRIBUTES` | Resource attributes. `service.name` defaults to `ltx-vfs-server`, and `service.instance.id` to the node ID. |
| `OTEL_METRIC_EXPORT_INTERVAL` | Milliseconds between metric exports. The default is 60000. |
| `OTEL_BSP_SCHEDULE_DELAY` | Milliseconds a finished span waits to go out in a batch. The default is 5000. |
| `OTEL_SDK_DISABLED` | `true` turns off both signals. |

Each query is an `ltx.query` server span, a child of the request's `traceparent` or a new root, with `ltx.node_id`, `ltx.db_id`, `ltx.branch`, `ltx.rows`, `ltx.changes`, `ltx.store_requests`, and the transaction IDs as attributes. Under it, each GCS or S3 request is a client span named for its method, with `url.full` (without the query string) and `http.response.status_code`. Memory and directory buckets make no requests, so their queries have no child spans. The metrics are the engine's counters, gauge, and latency histograms, plus the store's requests by operation, named as in `OtelSink`.

On SIGTERM or Ctrl-C, the server finishes the requests in progress, then flushes both signals before it exits. When `AWS_LAMBDA_FUNCTION_NAME` is set, it also exports each query's span and the current metrics before it sends the reply, because Lambda freezes the environment as soon as the function returns.

### Keep Tier 2 across restarts

With the `memmap2` feature, `ltx_vfs::tier2_slab::Tier2RingSlab` keeps Tier 2 pages in a memory-mapped file: fixed-size slots that a writer fills in a ring, and an in-memory index that readers probe without a lock. Each slot holds a checksummed header and the page's CRC64. Opening the file again rebuilds the index from the slots that check out and drops torn or corrupt ones. Pass a slab to nodes through `NodeConfig::tier2_cache`. Only one process can open a slab file at a time. The slab holds only segment pages, which are immutable, never refs, leases, or `gc_lock.json`.

### Deploy to Cloud Run

[`Containerfile`](Containerfile) builds `ltx-vfs-server` on a distroless image that runs as a non-root user. Build it from the repository root:

```bash
docker build -f ltx-vfs/Containerfile -t REGION-docker.pkg.dev/PROJECT/REPO/ltx-vfs-server .
docker push REGION-docker.pkg.dev/PROJECT/REPO/ltx-vfs-server
```

Cloud Run can't address one instance, so run two services: a writer with one instance, and readers that scale out and forward writes to the writer.

1. Give a service account `roles/storage.objectUser` on the bucket.
1. Deploy the writer. `--use-http2` sends cleartext HTTP/2 to the container, which gRPC needs and the JSON protocol accepts:

    ```bash
    gcloud run deploy ltx-writer --image REGION-docker.pkg.dev/PROJECT/REPO/ltx-vfs-server \
      --service-account SA_EMAIL --max-instances 1 --use-http2 \
      --ingress internal --allow-unauthenticated \
      --set-env-vars LTX_BUCKET=gs://my-bucket/prefix,LTX_DB=app
    ```

1. Set the writer's advertised URL to its own URL:

    ```bash
    gcloud run services update ltx-writer --update-env-vars \
      LTX_ADVERTISE_URL=$(gcloud run services describe ltx-writer --format 'value(status.url)')
    ```

1. Deploy the readers with the same image, without `LTX_ADVERTISE_URL`, and with VPC egress so that their forwarded writes reach the writer's internal ingress:

    ```bash
    gcloud run deploy ltx-reader --image REGION-docker.pkg.dev/PROJECT/REPO/ltx-vfs-server \
      --service-account SA_EMAIL --use-http2 --network NETWORK --subnet SUBNET \
      --vpc-egress all-traffic --set-env-vars LTX_BUCKET=gs://my-bucket/prefix,LTX_DB=app
    ```

Forwarded queries carry no identity token, which is why the writer allows unauthenticated requests and relies on internal ingress. The server has no authentication of its own, so anything that can reach the writer from inside the VPC can run any SQL on the database. Keep the network to trusted workloads, and deploy the readers with `--no-allow-unauthenticated` so that callers authenticate with Cloud Run IAM. During a writer rollout, the new instance forwards writes to the old one until the old one's lease expires. A forwarded write that the service URL routes back to the new instance fails with `loop_detected`, so clients should retry writes for a few seconds after a rollout.

To export metrics and traces, add an OpenTelemetry Collector sidecar and set `OTEL_EXPORTER_OTLP_ENDPOINT=http://localhost:4318` on each service, as in [the Cloud Run guide](docs/cloud-run-go.md#metrics-and-traces).

Cloud Run has no local disk. A `--tier2-slab` file lives in memory, counts against the instance's memory limit, and goes away with the instance, so use a slab on hosts with local SSDs.

## Browser runtime

The `browser` feature, off by default, builds the engine for `wasm32-unknown-unknown` with a `#[wasm_bindgen]` `Database` class, so a page or a worker can query a database straight from object storage. [`examples/browser/`](examples/browser/) has a page that uses it.

```js
const db = await Database.open({
  endpoint: "http://localhost:9000",
  bucket: "ltx",
  prefix: "tenant-a",
  dbId: "app",
});
const { columns, rows, txid } = await db.query("SELECT * FROM todos", "main");
```

`query(sql, branch)` resolves to the same object as a `POST /v1/query` response, with the same encoding of large integers, special reals, and blobs. A failed query rejects with an `Error` whose `code` is a protocol error code and whose `retryable` says whether the same call may succeed later. `metrics()` returns the engine's counters and the OPFS cache's.

- **Object storage:** `src/browser/http.rs` speaks the S3 REST API over `fetch()`: `GET` with `Range`, `HEAD`, `PUT` with `If-Match` or `If-None-Match: *` (a `412` is a lost compare-and-swap), `DELETE`, and `ListObjectsV2`. `PathStyleUrls` builds each request URL as `<endpoint>/<bucket>/<prefix><key>`. A `RequestSigner` can rewrite each request, for example to a presigned URL from a server you trust; from JavaScript, pass a `sign` function that receives `{method, url, headers}` and returns `{url, headers}` or a promise of it. A `fetch` function in the config replaces the global one. The bucket's CORS rules must allow the page's origin, the `GET`, `HEAD`, `PUT`, and `DELETE` methods, and the `Content-Type`, `Range`, `If-Match`, and `If-None-Match` request headers, and expose the `ETag` response header.
- **OPFS segment cache:** `Tier2Store` keeps ranges of `*.ltx` segment objects in an Origin Private File System directory named `ltx-vfs-<dbId>`, which every tab of the origin shares, and evicts the least recently used ranges past `opfsBytes` (256 MiB by default; `0` turns the cache off). Segment keys are never reused, so a cached range never goes stale. Refs, leases, and `gc_lock.json` always go to object storage.
- **One writer per origin:** before a query that may write, `Database` takes the Web Lock `ltx-vfs:<dbId>:<branch>` and holds it until the commit finishes. Reads take no lock. The origin's tabs share one writer ID, kept in `localStorage` as `ltx-vfs:writer-id`, so the branch's object-store lease treats them as one node, and writes fail with `not_leader` while another device or server holds the lease. Set `writerId` in a worker, where `localStorage` doesn't exist. Each `query` call is one lock scope, so send a multi-statement transaction as one call.

## Build and test

To format-check, lint, and test locally, execute the following commands from `ltx-vfs/`:

```bash
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo clippy --target wasm32-unknown-unknown --no-default-features -- -D warnings
cargo test
bash scripts/ci.sh
```

`scripts/ci.sh` also lints and tests the `memmap2` and `server` features, and runs the Go tests in `examples/go` against a debug build of `ltx-vfs-server` (it needs Go). `bash scripts/ci.sh` adds the builds with other features and targets, including the `browser` feature's tests in headless Chrome. Those need `chromedriver` on `PATH` or in `CHROMEDRIVER`, and install the `wasm-bindgen-cli` version that matches `Cargo.lock`.

To run the deterministic multi-isolate Wasm simulation and fault-injection exploration in `ltx-vfs/uatu/`, execute the following command from the repository root:

```bash
bash .github/scripts/test-uatu-app.sh ltx-vfs
```

The harness also sends client requests the way the HTTP server runs them: a few statements of plain SQL, with transaction control, `SAVEPOINT`, errors, `ATTACH`, temp tables, and pragma changes, on the server's one shared connection. After each request it checks that the connection is outside a transaction, has nothing attached, holds no temp objects, and has its pragmas back at the values a new connection has. It then reads on the same connection and checks that the rows match a snapshot that a commit made durable. Acknowledged changes must also be in object storage. To make the harness catch another kind of leaked state, add it to `SessionState` in `src/engine.rs`.

A second target, `LtxVfsTarget::deploy_focused`, spends most of its operations on feature branches, their DDL, and deploys onto `main`. Some of the DDL rebuilds `orders` with a `UNIQUE` column that the shadow copy can't fill, so those deploys fail. Every commit that a deploy makes to its target must leave the rows of the head it replaced. A deploy that succeeds must leave no `_ltx_*` table, trigger, or index in its last commit. A deploy that its own SQL or plan refused, with no other deploy overlapping and no injected storage fault, must restore the schema it started from and leave none either. A writer on another isolate can take the target's lease while a deploy runs, and the deploy can't commit its cleanup then. The guest calls `remove_deploy_leftovers_async` after each failed deploy, as a server would, and the check skips a deploy whose target moved after its last commit. Leftovers that stay would make a write fail when it breaks a `CHECK` or `NOT NULL` of the new schema, because the sync triggers copy every write into the shadow table, so `ltx_deploy_cleanup` is the way to remove them.

Both targets also send keyed requests: each upserts its own `orders` row on `main` with an idempotency key, inserting it with amount 0 and adding 1 each time it applies again. Half of them send one of the six latest keys again, as a client whose response was lost does, and sometimes the first request with that key is still in flight on another isolate. Every committed head that the oracle reads must show each keyed row at amount 0, and a retry must get the transaction ID that the first request with its key returned, unless a revert of `main` landed in between and took the record with it. A third target, `LtxVfsTarget::keyed_focused`, spends most of its operations on keyed requests while isolates crash.

## Fuzzing and soak testing

Three test suites go past the unit and integration tests: coverage-guided fuzzing of the decoders, a differential suite for schema deploys, and a deterministic simulation soak at production scale. CI runs only the differential suite with `cargo test`; run the other two by hand after a change to the code they cover.

### Decoder fuzzing

`fuzz/` holds two [cargo-fuzz](https://github.com/rust-fuzz/cargo-fuzz) targets. `ltx_segment` decodes LTX v2 segments and the index tails that a cold reader fetches, and `metadata` decodes the checksummed metadata envelopes and their JSON documents. Each target recomputes checksums on some inputs, so mutations reach the structural checks behind them, and checks that anything it decodes encodes back the same. `fuzz/seed.sh` writes the committed seeds in `fuzz/seeds/` from small SQLite databases.

To fuzz both targets for five minutes each, run the following command from `ltx-vfs/`:

```bash
FUZZ_SECONDS=300 fuzz/run.sh
```

`run.sh` uses the nightly toolchain in `FUZZ_TOOLCHAIN` (default `nightly-2026-11-09`). It fails when a target finds an input that panics, runs for more than 10 seconds, or allocates more than 256 MB at once, and saves that input in `fuzz/artifacts/`. Pass target names to fuzz only those.

### Differential deploy suite

`tests/ddl_differential.rs` runs 275 schema migrations through `ltx_deploy_diff` and `ltx_deploy_branch`, and checks each against plain SQLite. A case forks `feat` from `main`, migrates `feat`, changes `main` and writes live rows on it, and then deploys `feat` onto `main`. Replaying the same migration on a plain SQLite copy of `main` gives the schema and rows the deploy must produce. A conflict that the deploy reports must be one that the replay also hits, and a deploy that fails must leave `main` unchanged.

### Simulation soak

The uatu harness in `uatu/` has a soak scale that CI doesn't run. At soak scale, `main` holds 50,000 rows, 20 writers update it while a branch that rebuilds the table (it drops a column and adds a `CHECK` constraint) deploys through a shadow table in chunks of 10,000 rows, and the deploy is reverted after cutover. The faults are rarer than at CI scale, so a deploy finishes: transient, permanent, and unknown-outcome object store errors, brownouts, bit flips, stale listings, isolate crashes, and clock jumps past the lease. Each check compares `main` with a model of the rows that the writers and the deploy committed.

The soak scale differs from CI scale in three ways that let a deploy run thousands of ticks:

- Every isolate uses the same node ID, so the writer lease moves between isolates without waiting out its TTL. Only a clock jump past the lease bumps the epoch.
- Reads of large objects are split into 32 KB ranges, and the simulated network carries bodies as base64, because uatu delivers a host call with a fixed fuel budget.
- Isolates retry reads, listings, unconditional writes, and writes of new segment keys up to three times. They never retry a write that is conditional on an ETag.

To run 100,000 forks in eight parallel jobs and save a recipe for each violation, run the following command from `ltx-vfs/uatu/`:

```bash
cargo run --release -- soak --jobs 8 --forks 100000 --fork-ticks 200 \
    --forks-per-checkpoint 24 --db /tmp/soak-db
```

A trunk runs 40,000 ticks (`--trunk-ticks`) from one seed. Every 1,000 ticks (`--checkpoint`), it takes a snapshot and runs short forks from it, each with its own fault seed. A checkpoint taken while a deploy or a revert is in flight gets `--forks-per-checkpoint` forks, and other checkpoints get a quarter as many. A job peaks at about 2.6 GB of memory. The soak prints each property that a fork violates and the command that replays its recipe. To run the other harness commands, such as `explore` and `replay`, on the soak target, set `LTX_UATU_SOAK=1`.

See [`future-work.md`](future-work.md) for items from issue #938 planned for follow-up pull requests.
