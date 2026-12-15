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

Authentication is decoupled behind the `AuthProvider`, `TokenProvider`, and `S3CredentialProvider` traits in `src/auth.rs`, so custom strategies plug into the object stores without changing the engine.

- **Google Cloud Storage (`gs://<bucket>[/<prefix>]`):** `GcsObjectStore::from_env` uses `GcsAdcAuth::from_env`, which resolves Application Default Credentials in order: `GOOGLE_OAUTH_ACCESS_TOKEN`, `GOOGLE_APPLICATION_CREDENTIALS` or `$HOME/.config/gcloud/application_default_credentials.json`, and the GCE / Cloud Run metadata server (`GCE_METADATA_HOST` or `metadata.google.internal`). The credentials file can hold an `authorized_user` refresh token, a `service_account` key (RS256 JWT), or an `external_account` for Workload Identity Federation, which exchanges a subject token from a file or URL at the Security Token Service and, when the file names one, impersonates a service account. When `STORAGE_EMULATOR_HOST` is set, it uses `NoAuth`.
- **Amazon S3 and S3-compatible stores (`s3://<bucket>[/<prefix>]`):** `S3ObjectStore::from_env` uses `S3SigV4Auth::from_env`, which signs requests with AWS Signature Version 4 for `AWS_REGION` (or `AWS_DEFAULT_REGION`) and, with `AWS_ENDPOINT_URL`, sends them path-style to R2, MinIO, or Tigris. Credentials come from the chain the AWS SDKs use, in this order: `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY`, and `AWS_SESSION_TOKEN`; the `AWS_PROFILE` (or `default`) profile in the shared config and credentials files, including roles assumed through `source_profile`, `credential_source`, or `web_identity_token_file` (SSO and `credential_process` profiles aren't supported); web identity (`AWS_WEB_IDENTITY_TOKEN_FILE` and `AWS_ROLE_ARN`); ECS container credentials; and EC2 IMDSv2. Temporary credentials are cached and refreshed five minutes before they expire.
- **Azure Blob Storage (`az://<account>/<container>[/<prefix>]` or `https://<account>.blob.core.windows.net/<container>[/<prefix>]`):** `AzureBlobObjectStore` authorizes with a shared access signature (`AzureSasAuth`) from the URL's query string or `AZURE_STORAGE_SAS_TOKEN`. `AZURE_STORAGE_BLOB_ENDPOINT` points it at another endpoint, such as Azurite. Conditional writes use `If-Match` and `If-None-Match: *`.
- **Presigned URLs:** `PresignedUrlAuth` sends each request to a URL from a `Presigner` callback, such as a service that signs URLs for its tenants. It caches each signed URL until shortly before it expires, never the response, so refs are always read fresh.
- **Read-only snapshots (any other `https://` or `http://` URL):** `SnapshotObjectStore` serves one SQLite database file or one LTX file over Range requests as the `main` branch of a read-only database. Every ref read sends a `HEAD`, so a replaced file is picked up, and reads of the replaced file's segment fail instead of mixing versions. Set `NodeConfig::page_size` to the file's page size (`SnapshotStore::page_size`) before opening it.

With the `async-http` feature, `src/async_http.rs` adds `ReqwestTransport`, which runs the same stores over `reqwest` as `AsyncObjectStore`s inside a Tokio runtime (`AsyncGcsObjectStore`, `AsyncS3ObjectStore`, `AsyncAzureBlobStore`, `AsyncSnapshotStore`, and `open_async_store_from_uri`). Their futures aren't `Send`, so drive them on a current-thread runtime or a `LocalSet`. Providers that might fetch a token over blocking HTTP sign on Tokio's blocking pool.

Pass `--bucket gs://my-bucket/prefix` or `--bucket s3://my-bucket/prefix` to the CLI, or set `LTX_BUCKET` when loading `libltx_vfs` into `sqlite3`.

## Cloudflare Workers runtime

The `workers` Cargo feature, off by default, runs ltx-vfs in a Cloudflare Worker on wasm32 with R2 as the only durable state. Build it with `--no-default-features --features workers`. Everything except `src/workers/bindings.rs` is plain Rust that compiles and tests natively against fakes.

| Module | Purpose |
| --- | --- |
| `workers::r2` | `R2ObjectStore`, an `AsyncObjectStore` over an R2 binding. Puts with `If-Match` or `If-None-Match: *` map R2's failed precondition to `PreconditionFailed`. Also covers `Range` reads, `head`, `delete`, and paginated `list`. |
| `workers::segment_cache` | `SegmentCacheStore` serves `get_range` for `.ltx` segment keys from a `RangeCache`, filling it on a miss. Refs, leases, and `gc_lock.json` change in place, so they always go to the inner store. |
| `workers::classify` | `is_read_only` sends a statement to the local node only when every statement in it is `SELECT`, a `WITH` that ends in `SELECT`, `EXPLAIN`, or a read-only `PRAGMA`. Anything else, including `ltx_*` functions other than `ltx_deploy_diff`, counts as a write. |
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

Forwarded queries carry no identity token, which is why the writer allows unauthenticated requests and relies on internal ingress. During a writer rollout, the new instance forwards writes to the old one until the old one's lease expires. A forwarded write that the service URL routes back to the new instance fails with `loop_detected`, so clients should retry writes for a few seconds after a rollout.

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

- **Object storage:** `src/browser/http.rs` speaks the S3 REST API over `fetch()`: `GET` with `Range`, `HEAD`, `PUT` with `If-Match` or `If-None-Match: *` (a `412` is a lost compare-and-swap), `DELETE`, and `ListObjectsV2`. `ObjectUrls` builds each request URL (`PathStyleUrls` for S3-compatible endpoints). A `RequestSigner` can rewrite each request, for example to a presigned URL from a server you trust; from JavaScript, pass a `sign` function that receives `{method, url, headers}` and returns `{url, headers}` or a promise of it. A `fetch` function in the config replaces the global one. The bucket's CORS rules must allow the page's origin, the `GET`, `HEAD`, `PUT`, and `DELETE` methods, and the `Content-Type`, `Range`, `If-Match`, and `If-None-Match` request headers, and expose the `ETag` and `Last-Modified` response headers.
- **OPFS segment cache:** `Tier2Store` keeps ranges of `*.ltx` segment objects in an Origin Private File System directory named `ltx-vfs-<dbId>`, which every tab of the origin shares, and evicts the least recently used ranges past `opfsBytes` (256 MiB by default; `0` turns the cache off). Segment keys are never reused, so a cached range never goes stale. Refs, leases, and `gc_lock.json` always go to object storage.
- **One writer per origin:** before a query that may write, `Database` takes the Web Lock `ltx-vfs:<dbId>:<branch>` and holds it until the commit finishes. Reads take no lock. The origin's tabs share one writer ID, kept in `localStorage` as `ltx-vfs:writer-id`, so the branch's object-store lease treats them as one node, and another device or server that holds the lease gets back `not_leader` errors. Set `writerId` in a worker, where `localStorage` doesn't exist. Each `query` call is one lock scope, so send a multi-statement transaction as one call.

## Build and test

To format-check, lint, test, and run the CLI benchmark locally, execute the following commands from `ltx-vfs/`:

```bash
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo clippy --target wasm32-unknown-unknown --no-default-features -- -D warnings
cargo test
cargo run -- bench --txs 200 --batch-size 50
bash scripts/ci.sh
```

`scripts/ci.sh` also lints and tests the `memmap2` and `server` features. `bash scripts/ci.sh` adds the builds with other features and targets, including the `browser` feature's tests in headless Chrome. Those need `chromedriver` on `PATH` or in `CHROMEDRIVER`, and install the `wasm-bindgen-cli` version that matches `Cargo.lock`.

To run the deterministic multi-isolate Wasm simulation and fault-injection exploration in `ltx-vfs/uatu/`, execute the following command from the repository root:

```bash
bash .github/scripts/test-uatu-app.sh ltx-vfs
```

See [`future-work.md`](future-work.md) for items from issue #938 planned for follow-up pull requests.
