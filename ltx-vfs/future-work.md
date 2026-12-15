# Future work

The `ltx-vfs` engine, its Cloudflare Workers, Cloud Run, and browser runtimes,
the auth and transport providers, metrics and tracing, `ltx-bench`, the fuzz
targets, the differential deploy suite, and the soak harness are implemented.
This file lists what is still open. Everything below was found while building
those pieces.

## Run against real services

Every test and benchmark runs against in-process fakes, `wrangler dev`, or a
local S3 stand-in. Nothing has run against the real services.

- Run `ltx-bench` against GCS, S3, and R2, and through `--endpoint` against a
  deployed Cloud Run service and a deployed Worker. The latency profiles in the
  README (`--latency gcs|s3|r2`) are estimates until then.
- Build `Containerfile` and deploy it to Cloud Run. CI builds the server binary
  but not the image.
- Deploy the `templates/worker` template to Cloudflare and run it against a real
  R2 bucket and Durable Object.
- Run the GCS and S3 stores and each credential provider against the real
  service. The tests use fakes for the metadata servers, STS, and storage.

## Cloudflare Workers

- Branch functions (`ltx_create_branch`, `ltx_deploy_branch`, and the rest) fail
  inside an async Wasm guest. A Worker has to call the `LtxDatabase::*_async`
  methods. Add an admin route to the query protocol once its shape is decided.
- Without the Durable Object, isolates can't reach each other, so a contended
  write gets `not_leader` until the lease expires. The TypeScript client's default
  retries (about 750 ms of backoff) are shorter than the lease TTL.
- The SQLite build has no SQL math functions such as `pow`.

## Cloud Run

- A forwarded query carries no identity token, so the writer has to run with
  `--ingress internal --allow-unauthenticated`. Forward an identity token and
  drop that requirement.
- A writer rollout can return `loop_detected` while the lease moves. The protocol
  doesn't mark it retryable.

## Protocol

- `POST /v1/query` takes no bound parameters, so a client that builds SQL from
  user input has to quote it. Add a `params` array of wire values and bind them
  with `sqlite3_bind_*`. The Go driver in `examples/go/ltxsql` quotes values
  until then.
- The server, the Workers edge handler, and the browser API each map engine
  errors to `protocol::ErrorCode` themselves, and they disagree on
  `LeaseHeldByOther` (`conflict` on the server, `not_leader` on the other two).
  Move one mapping into `protocol.rs`.

## Auth and transport

- AWS SSO and `credential_process` profiles return an error.
- The futures of the async stores aren't `Send`, because `AsyncObjectStore` uses a
  `BoxFuture` that isn't. Drive them on a current-thread runtime or a `LocalSet`.

## Observability

- Query spans reach OpenTelemetry only from `ltx-vfs-server`. On Workers,
  the `worker` crate has no span API, so Workers Traces shows the platform's
  spans and not one per query.
- The Collector setups in the Cloud Run and Lambda guides haven't run on
  either platform.
- `ltx-bench` populates a database without compacting it unless you pass
  `--compact`. An uncompacted cold lookup makes 31 requests instead of 6.

## Soak and fuzzing

The soak stopped at 33,120 of 100,000 forks with no violations, and `cargo-fuzz`
ran 2,400 seconds per target (16.8 million LTX segment inputs and 77.8 million
metadata inputs) with no crashes. These states aren't reached yet:

- A lease handoff during a cutover. Every soak isolate uses the node ID
  `iso-leader`, so a handoff is never fenced.
- Garbage collection reclaiming a branch's segments during that branch's deploy
  or revert. Soak branches are never deleted and have no TTL.
- Branches of branches, data branches, TTL expiry, and two deploys racing.
- Cutover and revert under many fault seeds. A deploy takes about 6,500 ticks,
  so 200-tick forks rarely span a cutover. Most cutover coverage comes from the
  34 full trunks.
- The fuel-kill fault, and `PRAGMA integrity_check` outside the cutover.

Each soak job prints its `sometimes` counts only when it finishes, so a stopped
run loses them. Print them periodically.

## Loadable extension

- `libltx_vfs` can't load into a stock `sqlite3`. The library carries its own
  copy of SQLite (`libsqlite3-sys` with `bundled`) and exports only
  `sqlite3_ltxvfs_init`, so the init function ignores the host's
  `sqlite3_api_routines` and registers the `ltx` VFS and the `ltx_*` functions
  in the private copy. Loading it in Ubuntu's `sqlite3` 3.45.1 with `.load`
  ends in `SIGFPE`. Making it a real extension means building the VFS against
  `sqlite3ext.h`, or `libsqlite3-sys`'s `loadable_extension` feature, which
  routes every SQLite call through the host's function table. Until then, use
  the `ltx-vfs` CLI or `ltx-vfs-server`.
