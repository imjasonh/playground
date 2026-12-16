# Testing, fuzzing, and benchmarks

## Build and test

To format-check, lint, and test locally, run these commands from `ltx-vfs/`:

```bash
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo clippy --target wasm32-unknown-unknown --no-default-features -- -D warnings
cargo test
bash scripts/ci.sh
```

`scripts/ci.sh` also lints and tests the `memmap2`, `server`, `workers`, `browser`, `async-http`, `prometheus`, `analytics-engine`, and `otel` features, builds the Workers template and checks its wasm imports, tests the TypeScript client, and runs the Go tests in `examples/go` against a debug build of `ltx-vfs-server` (requires Go). Headless Chrome tests for the `browser` feature run when `chromedriver` is on `PATH` or in `CHROMEDRIVER`.

## Deterministic simulation with uatu

To run the deterministic multi-isolate Wasm simulation and fault-injection exploration in `ltx-vfs/uatu/`, run this command from the repository root:

```bash
bash .github/scripts/test-uatu-app.sh ltx-vfs
```

The harness sends client requests the way the HTTP server runs them: a few statements of plain SQL, with transaction control, `SAVEPOINT`, errors, `ATTACH`, temp tables, and pragma changes, on the server's one shared connection. After each request it checks that the connection is outside a transaction, has nothing attached, holds no temp objects, and has its pragmas back at the values a new connection has. It then reads on the same connection and checks that the rows match a snapshot that a commit made durable. Acknowledged changes must also be in object storage. To make the harness catch another kind of leaked state, add it to `SessionState` in `src/engine.rs`.

A second target, `LtxVfsTarget::deploy_focused`, spends most of its operations on feature branches, their DDL, and deploys onto `main`. Some of the DDL rebuilds `orders` with a `UNIQUE` column that the shadow copy can't fill, so those deploys fail. Every commit that a deploy makes to its target must leave the rows of the head it replaced. A deploy that succeeds must leave no `_ltx_*` table, trigger, or index in its last commit. A deploy that its own SQL or plan refused, with no other deploy overlapping and no injected storage fault, must restore the schema it started from and leave none either. A writer on another isolate can take the target's lease while a deploy runs, and the deploy can't commit its cleanup then. The guest calls `remove_deploy_leftovers_async` after each failed deploy, as a server would, and the check skips a deploy whose target moved after its last commit. Leftovers that stay make a write fail when it breaks a `CHECK` or `NOT NULL` of the new schema, because the sync triggers copy every write into the shadow table, so `ltx_deploy_cleanup` removes them.

Both targets also send keyed requests: each upserts its own `orders` row on `main` with an idempotency key, inserting it with amount 0 and adding 1 each time it applies again. Half of them send one of the six latest keys again, as a client whose response was lost does, and sometimes the first request with that key is still in flight on another isolate. Every committed head that the oracle reads must show each keyed row at amount 0, and a retry must get the transaction ID that the first request with its key returned, unless a revert of `main` landed in between and took the record with it. A third target, `LtxVfsTarget::keyed_focused`, spends most of its operations on keyed requests while isolates crash.

## Fuzzing and soak testing

Three test suites go past the unit and integration tests: coverage-guided fuzzing of the decoders, a differential suite for schema deploys, and a deterministic simulation soak at production scale. CI runs only the differential suite with `cargo test`; run the other two by hand after a change to the code they cover.

### Decoder fuzzing

`fuzz/` holds two [cargo-fuzz](https://github.com/rust-fuzz/cargo-fuzz) targets. `ltx_segment` decodes LTX v2 segments and the index tails that a cold reader fetches, and `metadata` decodes the checksummed metadata envelopes and their JSON documents. Each target recomputes checksums on some inputs, so mutations reach the structural checks behind them, and checks that anything it decodes encodes back the same. `fuzz/seed.sh` writes the committed seeds in `fuzz/seeds/` from small SQLite databases.

To fuzz both targets for five minutes each, run this command from `ltx-vfs/`:

```bash
FUZZ_SECONDS=300 fuzz/run.sh
```

`run.sh` uses the nightly toolchain in `FUZZ_TOOLCHAIN` (default `nightly-2026-11-09`). It fails when a target finds an input that panics, runs for more than 10 seconds, or allocates more than 256 MB at once, and saves that input in `fuzz/artifacts/`. Pass target names to fuzz only those.

### Differential deploy suite

`tests/ddl_differential.rs` runs 275 schema migrations through `ltx_deploy_diff` and `ltx_deploy_branch`, and checks each against plain SQLite. A case forks `feat` from `main`, migrates `feat`, changes `main` and writes live rows on it, and then deploys `feat` onto `main`. Replaying the same migration on a plain SQLite copy of `main` gives the schema and rows the deploy must produce. A conflict that the deploy reports must be one that the replay also hits, and a deploy that fails must leave `main` unchanged.

### Simulation soak

The `uatu` harness in `uatu/` has a soak scale that CI doesn't run. At soak scale, `main` holds 50,000 rows, 20 writers update it while a branch that rebuilds the table (it drops a column and adds a `CHECK` constraint) deploys through a shadow table in chunks of 10,000 rows, and the deploy is reverted after cutover. The faults are rarer than at CI scale, so a deploy finishes: transient, permanent, and unknown-outcome object store errors, brownouts, bit flips, stale listings, isolate crashes, and clock jumps past the lease. Each check compares `main` with a model of the rows that the writers and the deploy committed.

The soak scale differs from CI scale in three ways that let a deploy run thousands of ticks:

- Every isolate uses the same node ID, so the writer lease moves between isolates without waiting out its TTL. Only a clock jump past the lease bumps the epoch.
- Reads of large objects are split into 32 KB ranges, and the simulated network carries bodies as base64, because `uatu` delivers a host call with a fixed fuel budget.
- Isolates retry reads, listings, unconditional writes, and writes of new segment keys up to three times. They never retry a write that is conditional on an ETag.

To run 100,000 forks in eight parallel jobs and save a recipe for each violation, run this command from `ltx-vfs/uatu/`:

```bash
cargo run --release -- soak --jobs 8 --forks 100000 --fork-ticks 200 \
    --forks-per-checkpoint 24 --db /tmp/soak-db
```

A trunk runs 40,000 ticks (`--trunk-ticks`) from one seed. Every 1,000 ticks (`--checkpoint`), it takes a snapshot and runs short forks from it, each with its own fault seed. A checkpoint taken while a deploy or a revert is in flight gets `--forks-per-checkpoint` forks, and other checkpoints get a quarter as many. A job peaks at about 2.6 GB of memory. The soak prints each property that a fork violates and the command that replays its recipe. To run the other harness commands, such as `explore` and `replay`, on the soak target, set `LTX_UATU_SOAK=1`.

## Benchmarks

`ltx-bench` hasn't been run against real cloud object stores yet. You can run it against any store that `--store` accepts (`memory://`, a directory, `gs://`, or `s3://`), or against a deployed node with `--endpoint`.

| Scenario | What it measures |
| --- | --- |
| `tps` | Group commit: transactions per second, batch latency, and store requests per batch. |
| `cold` | Point lookups on a 100 MB database, each from a new node with empty caches: p50 and p99 latency and store requests per lookup. `--compact` compacts the database first. |
| `fanout` | Warm point lookups from `--readers` threads, each with its own node. |
| `failover` | The leader stops without releasing its lease. A standby retries the lease every `--failover-poll-ms` until it can write, and the recovery time is the wait plus the takeover. |
| `hotpath` | Full scans with no sink and with a counting sink, and the cost of one metrics update. |

The results go to `--out` as JSON. With `--slo`, `ltx-bench` checks the results against a thresholds file, adds the checks to the report, and exits with status 1 when a check fails or a named metric is missing:

```json
{"thresholds": {"cold_lookup.p99_ms": {"max": 500}, "group_commit.tps": {"min": 100}}}
```

`bench/slo-smoke.json` is the smoke check that `scripts/ci.sh` runs. `bench/slo-gcs.json` holds targets for a run against Cloud Storage.

### Run against cloud storage

Run from a VM or job in the bucket's region so the measurements don't include internet latency:

- **Cloud Storage:** with Application Default Credentials, run `ltx-bench --store gs://<bucket>/bench --slo bench/slo-gcs.json --out gcs.json`.
- **Amazon S3:** with the `AWS_*` variables from the [README](../README.md#cloud-object-stores-and-authentication), run `ltx-bench --store s3://<bucket>/bench --out s3.json`.
- **Cloudflare R2:** set `AWS_ENDPOINT_URL=https://<account>.r2.cloudflarestorage.com`, `AWS_REGION=auto`, and an R2 API token's keys, then run `ltx-bench --store s3://<bucket>/bench --out r2.json`. Outside Cloudflare, this measures R2 from wherever `ltx-vfs` runs, not from a Worker.

Each run writes databases under the `--run-id` prefix, which defaults to `bench-<start time>`. Delete that prefix afterward.

To measure a deployed node end to end, pass its base URL with `--endpoint`. `ltx-bench` sends the `tps`, `cold`, and `fanout` scenarios as `POST /v1/query` requests, carrying a new root `traceparent` and `x-ltx-min-txid`, and retrying retryable protocol error codes. The `failover` and `hotpath` scenarios need direct store access, so remote mode skips them.

- **Cloud Run with Cloud Storage or S3:** deploy a node in the bucket's region and run `ltx-bench --endpoint https://<service>.run.app --scenarios tps,cold,fanout`. To measure failover, run the `failover` scenario with `--store` against the same bucket from that region.
- **Workers with R2:** run `ltx-bench --endpoint https://<worker>.<account>.workers.dev --scenarios tps,cold,fanout`. Requests that the Worker sends to R2 don't appear in `ltx-bench`'s request counts; read them from Analytics Engine if configured.
