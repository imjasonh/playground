# ltx-vfs Worker template

A Cloudflare Worker that serves `POST /v1/query` for one ltx-vfs database
stored in an R2 bucket. CI builds it, and nothing deploys it. Copy the
directory to start a Worker of your own. [Use ltx-vfs from Cloudflare Workers
with R2](../../docs/workers-r2.md) covers deploying and calling it.

In `src/lib.rs`:

- `WorkerBucket` and `R2ObjectStore` keep the database in the `LTX_BUCKET` R2
  binding.
- `SegmentCacheStore` and `CacheApi` cache segment ranges in the data
  center's Cache API, under `LTX_CACHE_URL`.
- Each isolate runs reads on its own `EdgeNode`. With the `LTX_SEQUENCER`
  Durable Object binding, it sends every write to the `LtxSequencer` instance
  for `LTX_DB_ID`. Without the binding, an isolate runs a write when no other
  node holds a live writer lease.

## Configure

1. Create the bucket: `npx wrangler r2 bucket create ltx-vfs-data`.
1. Set the token that callers send as `authorization: Bearer <token>`:
   `npx wrangler secret put LTX_AUTH_TOKEN`. For `wrangler dev`, put
   `LTX_AUTH_TOKEN=<token>` in `.dev.vars`. Until the secret exists, the
   Worker answers every request with an error.
1. In `wrangler.toml`, set `LTX_DB_ID` to the database ID and `LTX_CACHE_URL`
   to a URL on the Worker's custom domain. The Cache API stores nothing on
   `workers.dev`.
1. To run without the sequencer, delete the `[durable_objects]` and
   `[[migrations]]` tables. A write on an isolate that doesn't hold the lease
   then fails with `not_leader` until the lease expires (3 seconds by
   default), so keep the sequencer for any database that more than one
   client writes.

Outside this repository, point the `ltx-vfs` path dependency in `Cargo.toml`
at your checkout, and `C_INCLUDE_PATH` in `.cargo/config.toml` at the
checkout's `c-shim` directory.

## Run

`npx wrangler dev` runs the `[build]` command, which installs the
`worker-build` release that matches the locked `worker` crate and builds the
Worker. Then send it queries:

```bash
auth='authorization: Bearer <token>'
curl -s localhost:8787/v1/query -H "$auth" -d '{"sql": "CREATE TABLE notes (body TEXT)"}'
curl -s localhost:8787/v1/query -H "$auth" -d '{"sql": "SELECT count(*) FROM notes"}'
```

The `@ltx-vfs/worker` client in [`sdk/worker`](../../sdk/worker/README.md)
speaks the same protocol. Pass the token in its `headers` option.
