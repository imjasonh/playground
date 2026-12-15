# Server and runtimes

`ltx-vfs` runs as a native HTTP/gRPC server (`ltx-vfs-server`), in Cloudflare Workers over R2, or directly in a browser over S3-compatible object storage.

## Run the server

The `server` feature builds `ltx-vfs-server`, which serves one database on one port:

- `POST /v1/query`: the [HTTP query protocol](protocol.md).
- `/ltx.v1.Query/Query`: the same call over gRPC, defined in [`proto/ltx/v1/query.proto`](../proto/ltx/v1/query.proto).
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

The server has no authentication of its own: anyone who can reach its port can run any SQL on the database, including writes and branch changes. Put it behind something that authenticates callers, such as Cloud Run IAM, or on a network that only trusted clients reach. Queries can't `ATTACH` other databases or local files (only temporary `''` and `':memory:'` attachments, which `VACUUM` uses, are allowed); any other `ATTACH` or `VACUUM INTO` fails with `bad_request`.

To export metrics and traces from the server, see [Observability](observability.md#export-metrics-and-traces).

## Deploy to Cloud Run

[`Containerfile`](../Containerfile) builds `ltx-vfs-server` on a distroless image that runs as a non-root user. Build it from the repository root:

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

Forwarded queries carry no identity token, which is why the writer allows unauthenticated requests and relies on internal ingress. The server has no authentication of its own, so anything that can reach the writer from inside the VPC can run any SQL on the database. Keep the network to trusted workloads, and deploy the readers with `--no-allow-unauthenticated` so that callers authenticate with Cloud Run IAM. During a writer rollout, the new instance forwards writes to the old one until the old one's lease expires. A forwarded write that the service URL routes back to the new instance fails with `loop_detected`, so clients need to retry writes for a few seconds after a rollout.

To export metrics and traces, add an OpenTelemetry Collector sidecar and set `OTEL_EXPORTER_OTLP_ENDPOINT=http://localhost:4318` on each service, as in [the Cloud Run guide](cloud-run-go.md#metrics-and-traces).

Cloud Run has no local disk. A `--tier2-slab` file lives in memory, counts against the instance's memory limit, and goes away with the instance, so use a slab on hosts with local SSDs.

## Cloudflare Workers runtime

The `workers` Cargo feature, off by default, runs `ltx-vfs` in a Cloudflare Worker on `wasm32` with R2 as the only durable state. Build it with `--no-default-features --features workers`. Everything except `src/workers/bindings.rs` is plain Rust that compiles and tests natively against fakes.

| Module | Purpose |
| --- | --- |
| `workers::r2` | `R2ObjectStore`, an `AsyncObjectStore` over an R2 binding. Puts with `If-Match` or `If-None-Match: *` map R2's failed precondition to `PreconditionFailed`. Also covers `Range` reads, `head`, `delete`, and paginated `list`. |
| `workers::segment_cache` | `SegmentCacheStore` serves `get_range` for `.ltx` segment keys from a `RangeCache`, filling it on a miss. Refs, leases, and `gc_lock.json` change in place, so they always go to the inner store. |
| `classify` | `is_read_only` sends a statement to the local node only when every statement in it is `SELECT`, a `WITH` that ends in `SELECT`, `EXPLAIN`, or a read-only `PRAGMA`. Anything else, including `ltx_*` functions other than `ltx_deploy_diff`, counts as a write. |
| `workers::edge` | `EdgeNode::handle` serves the [HTTP query protocol](protocol.md). It runs reads locally and honors `x-ltx-min-txid`. It forwards writes, with `x-ltx-forwarded-by` and a child `traceparent`, to the lease holder's `leader_url` or to a sequencer, and runs a write itself when no other node holds a live lease. |
| `workers::bindings` | `wasm32` only. Connects the traits above to `worker::Bucket`, `caches.default` (`CacheApi`), `fetch`, and Durable Object stubs (`WorkerForwarder`). `serve_query` turns a `worker::Request` into a response. |

Writes route one of two ways:

- **Durable Object sequencer.** `WriteRoute::Sequencer` sends every write to the Durable Object named by `idFromName(db_id)`, which runs it on its own `EdgeNode`. The Durable Object keeps nothing in its own storage: a replacement instance takes the writer lease from R2 once the old one expires.
- **Lease only.** `WriteRoute::Lease` uses no Durable Object. Isolates have no URL that other isolates can reach, so a write on an isolate that doesn't hold the lease fails with `not_leader` until the lease expires (3 seconds by default). Use this route only for a database with one writer at a time.

The Cache API is per data center and stores nothing on `workers.dev`, so `SegmentCacheStore` helps only on a custom domain. Its keys are URLs under a base you choose that encode the object key and the byte range.

SQLite can't wait on R2 inside a SQL function, so on `wasm32` the `ltx_*` control functions return an error. A Worker that creates, deploys, or deletes branches calls `LtxDatabase::create_branch_async` and the other `_async` methods itself.

[`templates/worker/`](../templates/worker/README.md) is a Worker crate that wires these together with an R2 bucket and an optional sequencer. [`sdk/worker/`](../sdk/worker/README.md) is `@ltx-vfs/worker`, a TypeScript client that decodes `$int`, `$real`, and `$hex` values, retries retryable errors with backoff, and sends the highest `x-ltx-txid` it has seen on each branch as `x-ltx-min-txid`. For a step-by-step setup, see [Use ltx-vfs from Cloudflare Workers with R2](workers-r2.md).

## Browser runtime

The `browser` feature, off by default, builds the engine for `wasm32-unknown-unknown` with a `#[wasm_bindgen]` `Database` class, so a page or a worker can query a database straight from object storage. [`examples/browser/`](../examples/browser/) has a page that uses it.

```js
const db = await Database.open({
  endpoint: "http://localhost:9000",
  bucket: "ltx",
  prefix: "tenant-a",
  dbId: "app",
});
const { columns, rows, txid } = await db.query("SELECT * FROM todos", "main");
```

`query(sql, branch)` resolves to the same object as a `POST /v1/query` response, with the same encoding of large integers, special reals, and blobs. A failed query rejects with an `Error` whose `code` is a protocol error code and whose `retryable` says whether the same call might succeed later. `metrics()` returns the engine's counters and the OPFS cache's.

- **Object storage.** `src/browser/http.rs` speaks the S3 REST API over `fetch()`: `GET` with `Range`, `HEAD`, `PUT` with `If-Match` or `If-None-Match: *` (a `412` is a lost compare-and-swap), `DELETE`, and `ListObjectsV2`. `PathStyleUrls` builds each request URL as `<endpoint>/<bucket>/<prefix><key>`. A `RequestSigner` can rewrite each request, for example to a presigned URL from a server you trust; from JavaScript, pass a `sign` function that receives `{method, url, headers}` and returns `{url, headers}` or a promise of it. A `fetch` function in the config replaces the global one. The bucket's CORS rules must allow the page's origin, the `GET`, `HEAD`, `PUT`, and `DELETE` methods, and the `Content-Type`, `Range`, `If-Match`, and `If-None-Match` request headers, and expose the `ETag` response header.
- **OPFS segment cache.** `Tier2Store` keeps ranges of `*.ltx` segment objects in an Origin Private File System directory named `ltx-vfs-<dbId>`, which every tab of the origin shares, and evicts the least recently used ranges past `opfsBytes` (256 MiB by default; `0` turns the cache off). Segment keys are never reused, so a cached range never goes stale. Refs, leases, and `gc_lock.json` always go to object storage.
- **One writer per origin.** Before a query that might write, `Database` takes the Web Lock `ltx-vfs:<dbId>:<branch>` and holds it until the commit finishes. Reads take no lock. The origin's tabs share one writer ID, kept in `localStorage` as `ltx-vfs:writer-id`, so the branch's object-store lease treats them as one node, and writes fail with `not_leader` while another device or server holds the lease. Set `writerId` in a worker, where `localStorage` doesn't exist. Each `query` call is one lock scope, so send a multi-statement transaction as one call.
