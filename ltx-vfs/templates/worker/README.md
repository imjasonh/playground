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

1. To skip metrics, delete the `[[analytics_engine_datasets]]` table. See
   [Metrics and traces](#metrics-and-traces).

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

## Metrics and traces

With the `LTX_METRICS` binding, each node counts its engine's work and its R2
requests in an `AnalyticsReporter`. After each request, the node writes what
changed since its previous request to the `ltx_vfs_metrics` dataset as up to
three data points. The dataset is created on the first write. Each point has
`LTX_DB_ID` as its index, its kind in `blob1`, and the node ID (`edge-…` or
`seq-…`) in `blob2`. Counters are deltas, so sum them; the `l0_segments`
gauge is the current value.

| `blob1` | Doubles, from `double1` |
| --- | --- |
| `reads` | `tier1_header_reads`, `tier1_interior_reads`, `tier1_leaf_reads`, `tier2_reads`, `origin_range_reads`, `xfetch_hits`, `xread_copies`, `prefetch_fetched_bytes`, `prefetch_consumed_bytes`, `checksum_failures`, `store_get`, `store_get_range`, `store_head`, `store_put`, `store_delete`, `store_list` |
| `writes` | `batches`, `batch_transactions`, `dirty_pages_in`, `unique_pages_written`, `manifest_cas_conflicts`, `lease_acquisitions`, `fenced_demotions`, `compaction_runs`, `gc_sweeps`, `gc_deleted_segments`, `l0_segments` |
| `latency` | For commits, Tier 3 range fetches, and R2 requests: the count, the total in milliseconds, and the median and 99th percentile in milliseconds |

The `store_*` columns count R2 requests. Ranges that the Cache API serves
don't count. For example, R2 reads per node over the last hour, with the
[SQL API](https://developers.cloudflare.com/analytics/analytics-engine/sql-api/):

```sql
SELECT blob2 AS node, SUM(_sample_interval * (double11 + double12)) AS r2_reads
FROM ltx_vfs_metrics
WHERE blob1 = 'reads' AND timestamp > NOW() - INTERVAL '1' HOUR
GROUP BY node
```

The Workers runtime advances `Date.now()` only across I/O, so latencies are
whole milliseconds and count waiting on R2, not CPU time.

`[observability.traces]` turns on Workers Traces, which records each
invocation with its `fetch`, R2, Cache API, and Durable Object calls. The
`worker` crate has no API for custom spans, so queries don't appear as spans
of their own. A write that a node forwards to the sequencer carries a child
of the request's `traceparent`, or a new root.
