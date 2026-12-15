# ltx-vfs

`ltx-vfs` is a Rust Virtual File System (VFS) for SQLite that stores database state in object storage as immutable LTX v2 segments, coordinated through conditional `If-Match` and `If-None-Match` ETag writes. It bundles upstream C SQLite (`sqlite3.c`) and compiles both natively and to `wasm32-unknown-unknown`.

## Install and use with SQLite

### Load into stock `sqlite3` (or Python, Ruby, Node)

Build the loadable SQLite extension (`target/release/libltx_vfs.so` on Linux, `target/release/libltx_vfs.dylib` on macOS):

```bash
cargo build --manifest-path ltx-vfs/Cargo.toml --release --lib
```

Load it into stock `sqlite3` (version 3.31.0 or later) and open a database with `vfs=ltx`:

```bash
sqlite3 :memory: \
  -cmd ".load ltx-vfs/target/release/libltx_vfs" \
  -cmd ".open 'file:app.db?vfs=ltx&bucket=.ltx-bucket'" \
  "CREATE TABLE notes (id INTEGER PRIMARY KEY, body TEXT);
   INSERT INTO notes (body) VALUES ('hello');
   SELECT * FROM notes;"
```

SQLite derives the `sqlite3_ltxvfs_init` entrypoint name from `libltx_vfs`, keeps the extension loaded permanently across `.open` and new connections, and installs the `ltx_*` branching and deploy SQL functions automatically on every `vfs=ltx` connection. When the last connection in a process closes, `ltx-vfs` releases its writer lease so the next process can write immediately.

From Python's standard-library `sqlite3` (or any driver that exposes `load_extension`):

```python
import sqlite3

boot = sqlite3.connect(":memory:")
boot.enable_load_extension(True)
boot.load_extension("./ltx-vfs/target/release/libltx_vfs")
boot.close()

conn = sqlite3.connect("file:app.db?vfs=ltx&bucket=gs://my-bucket/prefix", uri=True)
print(conn.execute("SELECT * FROM notes").fetchall())
```

URI parameters on `file:` filenames:

- `vfs=ltx` selects the `ltx-vfs` VFS.
- `bucket=` takes a `gs://`, `s3://`, `memory://`, `file://`, or directory path, and overrides the `LTX_BUCKET` environment variable. Without the `cloud` feature, only `memory://` and directories work.
- `db=` sets the database ID in the bucket. When omitted, the filename without its extension (`app` in `app.db`) is used.
- `branch=` and `txid=` select a branch or a historical read-only transaction ID.
- Connections that name the same file, bucket, and database share one node. An unopenable store fails with `SQLITE_CANTOPEN`.

You can also attach a bucket database from an existing connection:

```sql
ATTACH DATABASE 'file:app.db?vfs=ltx&bucket=gs://my-bucket/prefix&branch=main' AS app;
```

`ltx-vfs-server` disables `ATTACH` (except temporary `''` and `':memory:'` databases, which `VACUUM` uses) so remote SQL queries can't open other buckets or local files.

### Install the CLI and server

To run queries, branch commands, compaction, and GC without a separate `sqlite3` binary, install the `ltx-vfs` CLI:

```bash
cargo install --path ltx-vfs --locked
```

To also install the HTTP and gRPC query server (`ltx-vfs-server`), pass the `server` feature:

```bash
cargo install --path ltx-vfs --locked --no-default-features --features server --bin ltx-vfs-server
```

Run SQL against a local directory bucket:

```bash
ltx-vfs --bucket .ltx-bucket --db app sql "CREATE TABLE notes (id INTEGER PRIMARY KEY, body TEXT)"
ltx-vfs --bucket .ltx-bucket --db app sql "INSERT INTO notes (body) VALUES ('hello'); SELECT * FROM notes"
```

## Cloud object stores and authentication

Pass a bucket URI with `--bucket` (`ltx-vfs`), `LTX_BUCKET` (`ltx-vfs-server`), or `bucket=` in a SQLite URI. Authentication sits behind the `AuthProvider`, `TokenProvider`, and `S3CredentialProvider` traits in `src/auth.rs`, so custom providers plug in without changing the engine.

- **Google Cloud Storage (`gs://BUCKET[/PREFIX]`).** `GcsObjectStore::from_env` resolves Application Default Credentials in order:
  1. `GOOGLE_OAUTH_ACCESS_TOKEN`
  1. `GOOGLE_APPLICATION_CREDENTIALS`, or `~/.config/gcloud/application_default_credentials.json` (supports `authorized_user` refresh tokens, `service_account` RS256 keys, and `external_account` Workload Identity Federation with optional service account impersonation)
  1. The GCE and Cloud Run metadata server (`GCE_METADATA_HOST` or `metadata.google.internal`)

  When `STORAGE_EMULATOR_HOST` is set, it sends unauthenticated requests. Grant the account `roles/storage.objectUser` on the bucket.

  ```bash
  gcloud auth application-default login
  ltx-vfs --bucket gs://my-bucket/prefix --db app sql "SELECT 1"
  ```

- **Amazon S3 and S3-compatible stores (`s3://BUCKET[/PREFIX]`).** `S3ObjectStore::from_env` signs requests with AWS Signature Version 4 for `AWS_REGION` (or `AWS_DEFAULT_REGION`). Set `AWS_ENDPOINT_URL` (or `AWS_ENDPOINT_URL_S3`, which takes precedence) for path-style requests to R2, MinIO, or Tigris. Credentials resolve in AWS SDK order:
  1. `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY`, and `AWS_SESSION_TOKEN`
  1. The `AWS_PROFILE` (or `default`) profile in `~/.aws/credentials` and `~/.aws/config`, including `source_profile`, `credential_source`, and `web_identity_token_file` role assumption (SSO and `credential_process` profiles aren't supported)
  1. Web identity (`AWS_WEB_IDENTITY_TOKEN_FILE` and `AWS_ROLE_ARN`)
  1. ECS container credentials
  1. EC2 IMDSv2

  Temporary credentials are cached and refreshed five minutes before they expire. Grant `s3:GetObject`, `s3:PutObject`, `s3:DeleteObject`, and `s3:ListBucket` on the bucket and prefix.

  ```bash
  export AWS_PROFILE=my-profile
  export AWS_REGION=us-east-1
  ltx-vfs --bucket s3://my-bucket/prefix --db app sql "SELECT 1"
  ```

- **Presigned URLs.** `PresignedUrlAuth` sends each request to a URL from a `Presigner` callback and caches the signed URL (never the response) until shortly before it expires.
- **Read-only HTTP snapshots.** Any other `http://` or `https://` URL opens a single SQLite database file or LTX file over HTTP `Range` requests as a read-only `main` branch. Set `NodeConfig::page_size` to the file's page size before opening it.
- **Async Tokio clients.** The `async-http` feature provides `reqwest`-backed `AsyncObjectStore` implementations (`AsyncGcsObjectStore`, `AsyncS3ObjectStore`, `AsyncSnapshotStore`, and `open_async_store_from_uri`). Their futures aren't `Send`, so run them on a current-thread runtime or a `LocalSet`.

For step-by-step cloud setups, see the [local GCS and S3 guide](docs/local.md), the [Cloudflare Workers and R2 guide](docs/workers-r2.md), the [Cloud Run Go guide](docs/cloud-run-go.md), and the [AWS Lambda Go guide](docs/lambda-go.md).

## Benefits and expected performance

### Benefits

- **Stateless compute.** Object storage holds the authoritative database. Compute instances need no local disk or persistent volume and can start or stop at any time.
- **No separate coordination service.** Writer leases, monotonic fencing epochs, and branch refs live in the bucket and rely only on conditional `If-Match` and `If-None-Match` object writes.
- **Scale-out reads with write forwarding.** Any number of reader nodes read immutable segments directly from object storage and forward writes to the node holding the branch's lease.
- **Fast branching and online schema deploys.** Copy-on-Write branches copy only a manifest pointer, and schema deploys rewrite tables in bounded chunks while live writes continue.
- **Portable core.** The same engine runs natively (CLI, HTTP/gRPC server, Rust library) and on `wasm32-unknown-unknown` (Cloudflare Workers, browser, and deterministic simulation in [`uatu`](../uatu/README.md)).

### Expected performance characteristics

`ltx-vfs` hasn't been benchmarked against real cloud object stores yet. Its latency and throughput come directly from how many object-store round trips each path needs:

- **Warm reads.** Refreshing a branch takes 1 read (`refs/<branch>.json`). Pages already in the Tier 1 RAM arena are served zero-copy through SQLite's `xFetch`, with Page 1 and B-tree interior pages kept at higher priority. Warm misses fall back to the Tier 2 slab cache (on the heap, in an `mmap` ring file with `memmap2`, in OPFS in browsers, or in Cloudflare's Cache API on Workers).
- **Cold reads.** A cold node reads the branch ref and manifest, then coalesces nearby pages (`pgno - 4 ..= pgno + 28`, up to 128 KB) from the same segment into a single `Range` request. Keeping L0 segments compacted into L1 and L2 keeps cold-read request counts low; uncompacted L0 stacks require probing more segments.
- **Writes.** Group commit (`BatchBuffer`) coalesces duplicate dirty pages across queued transactions into one L0 segment, one immutable manifest, and one conditional `If-Match` update on `refs/<branch>.json` (5 store requests per committed batch, 3 of them writes). Commit latency is bounded by object-store round-trip latency, not local disk fsync, and only one writer holds a branch's lease at a time.
- **Writer failover.** When a writer stops cleanly, it releases its lease. When a writer crashes without releasing its lease, a standby waits out the lease TTL (3 seconds by default) before taking over.

To measure against a real bucket or deployed service, use `ltx-bench` as described in [Testing, fuzzing, and benchmarks](docs/testing.md#benchmarks).

## Branching and schema deploys

Every branch is a ref document (`refs/<branch>.json`) pointing to an immutable manifest of LTX segments. Two branch modes exist:

- `'cow'` (default): creates a branch in O(1) by copying the parent's manifest pointer. Branches share immutable segments in storage and in the Tier 1 cache.
- `'schema_only'`: creates a fresh `txid = 1` segment containing only the parent's `sqlite_schema` DDL, with no table rows.

### CLI workflow

Create a branch, run a migration, inspect the 3-way diff against `main`, and deploy it online without blocking or losing writes on `main`:

```bash
ltx-vfs --bucket gs://my-bucket/prefix --db app branch-create feat --parent main --mode cow
ltx-vfs --bucket gs://my-bucket/prefix --db app sql --branch feat \
  "ALTER TABLE notes ADD COLUMN pinned INTEGER NOT NULL DEFAULT 0"
ltx-vfs --bucket gs://my-bucket/prefix --db app deploy-diff feat --target main
ltx-vfs --bucket gs://my-bucket/prefix --db app deploy feat --target main
```

Other branch commands:

- `ltx-vfs branch-delete NAME`: deletes an unprotected branch's ref and lease.
- `ltx-vfs fast-forward SOURCE --target TARGET`: moves `TARGET` to `SOURCE`'s head when `TARGET` has no diverged commits since the fork.
- `ltx-vfs revert [TARGET]`: restores `TARGET` to `pre_deploy_manifest` at a bumped fencing epoch.
- `ltx-vfs deploy-cleanup [TARGET]`: removes leftover `_ltx_shadow_*` tables and `_ltx_trg_*` triggers if a failed deploy couldn't clean up after losing its lease.
- `ltx-vfs compact --branch NAME` and `ltx-vfs gc`: compacts L0/L1 segments and sweeps unreferenced segments past the grace period.

### SQL interface

Connections select branches through URI parameters, `ATTACH DATABASE`, `POST /v1/query` (`"branch": "feat"`), or `PRAGMA ltx_branch`:

```sql
PRAGMA ltx_branch = 'feature-x';
SELECT count(*) FROM orders;

PRAGMA ltx_branch = 'main';
ATTACH DATABASE 'file:app.db?branch=feature-x' AS feat;
ATTACH DATABASE 'file:app.db?branch=main&txid=120' AS base;
```

Switching branches with `PRAGMA ltx_branch` outside an active transaction bumps a synthetic Page 1 `change_counter` and `schema_cookie` offset so SQLite flushes its page cache and reloads `sqlite_schema`. Calling `PRAGMA ltx_branch` inside an open transaction returns `SQLITE_BUSY`.

Native connections register seven SQL control functions (marked `SQLITE_DIRECTONLY`, so views and triggers can't call them):

| SQL function | Behavior |
| --- | --- |
| `ltx_create_branch(name, parent [, mode])` | Creates `refs/<name>.json` with `If-None-Match: *`, or replaces the ref that a failed fork left with `If-Match`. `mode` is `'cow'` or `'schema_only'`. |
| `ltx_delete_branch(name)` | Deletes `refs/<name>.json` and `leases/<name>.json` for non-protected branches. |
| `ltx_deploy_diff(source, target)` | Table-valued function returning `(seq, change_type, object_type, object_name, ddl_sql, requires_table_copy, conflict_reason)` from a 3-way diff across `fork_txid`, `target`, and `source`, including live-row checks for new `UNIQUE`, `NOT NULL`, and `CHECK` constraints. |
| `ltx_deploy_branch(source, target)` | Runs a 4-phase online deploy. Category A changes run as direct DDL. Category B table rewrites create `_ltx_shadow_<T>` with live `INSERT`, `UPDATE`, and `DELETE` sync triggers, backfill rows in bounded chunks, verify `PRAGMA foreign_key_check` at cutover, and record `pre_deploy_manifest`. |
| `ltx_fast_forward(source, target)` | Moves `refs/<target>.json` to `source`'s head manifest with `If-Match` when `target` has no diverged commits since `fork_manifest`. |
| `ltx_deploy_cleanup(target)` | Drops `_ltx_shadow_*` tables and `_ltx_trg_*` triggers left on `target` by a failed deploy, and returns how many it dropped. Call only when no deploy of `target` is running. |
| `ltx_revert_deploy(target)` | Restores `target` to `head_manifest.pre_deploy_manifest` at a bumped fencing `epoch`. |

On `wasm32`, SQLite can't await async object-store calls inside a SQL function, so the `ltx_*` SQL functions return an error. Call `LtxDatabase::create_branch_async` and the other `_async` methods directly from Rust instead.

## Documentation

### Deployment guides

- [Use a database in GCS or S3 from your machine](docs/local.md)
- [Use ltx-vfs from Cloudflare Workers with R2](docs/workers-r2.md)
- [Use ltx-vfs from a Go app on Cloud Run](docs/cloud-run-go.md)
- [Use ltx-vfs from a Go function on AWS Lambda](docs/lambda-go.md)

### Reference and internals

- [Architecture and storage layout](docs/architecture.md): object keys, metadata checksums, CoW fork and GC protocol, MVCC `PageMap`, Tier 1 and Tier 2 caches, and `Tier2RingSlab`
- [HTTP and gRPC query protocol](docs/protocol.md): `/v1/query`, error codes, retries and idempotency keys, headers, and wire value encoding
- [Server and runtimes](docs/runtimes.md): `ltx-vfs-server` flags, Cloud Run writer/reader deployment, Cloudflare Workers runtime, and browser runtime
- [Metrics and tracing](docs/observability.md): `EngineMetrics`, Prometheus, OTel, Workers Analytics Engine, OTLP export (`OTEL_*` variables), and per-runtime setup
- [Testing, fuzzing, and benchmarks](docs/testing.md): build and test commands, `uatu` deterministic simulation, decoder fuzzing, differential deploy suite, simulation soak, and running `ltx-bench`
- [Planned work](future-work.md): follow-up items from issue #938
