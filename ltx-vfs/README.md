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
