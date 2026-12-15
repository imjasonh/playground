# Use ltx-vfs from Cloudflare Workers with R2

A Worker can serve a database that lives in an R2 bucket. R2 holds all the
durable state. The Worker runs SQLite compiled to WebAssembly, reads pages
from R2 with range requests, and caches segment ranges in the data center's
Cache API.

[`templates/worker/`](../templates/worker/README.md) is the starting point.
CI builds it but nothing deploys it, so copy the directory and change it.

## Set up

1. Create the bucket:

    ```bash
    npx wrangler r2 bucket create ltx-vfs-data
    ```

1. Copy `ltx-vfs/templates/worker` to a new directory. In its `Cargo.toml`,
   point the `ltx-vfs` path dependency at your checkout. In
   `.cargo/config.toml`, point `C_INCLUDE_PATH` at that checkout's `c-shim`
   directory.

1. Edit `wrangler.toml`:

    | Setting | Value |
    | --- | --- |
    | `LTX_DB_ID` | The database's ID. Every object key starts with it. |
    | `LTX_CACHE_URL` | A URL on your Worker's custom domain. The Cache API stores nothing on `workers.dev`, so on `workers.dev` the cache does nothing. |
    | `[[r2_buckets]]` | Binding `LTX_BUCKET` and the bucket you created. |
    | `[durable_objects]` and `[[migrations]]` | Keep them for any database that more than one client writes. |

1. Run it locally, then deploy:

    ```bash
    npx wrangler dev
    auth='authorization: Bearer <token>'
    curl -s localhost:8787/v1/query -H "$auth" -d '{"sql": "CREATE TABLE notes (body TEXT)"}'
    curl -s localhost:8787/v1/query -H "$auth" -d "{\"sql\": \"INSERT INTO notes VALUES ('hello')\"}"
    curl -s localhost:8787/v1/query -H "$auth" -d '{"sql": "SELECT * FROM notes"}'
    npx wrangler deploy
    ```

    `wrangler dev` runs the `[build]` command, which installs the
    `worker-build` release that matches the locked `worker` crate.

No credentials are involved. The R2 binding is the Worker's access to the
bucket.

## Protect the endpoint

The template runs whatever SQL a request sends, including `DROP TABLE`, for
any caller that sends `authorization: Bearer <token>` with the
`LTX_AUTH_TOKEN` secret:

```bash
npx wrangler secret put LTX_AUTH_TOKEN
```

For `wrangler dev`, put `LTX_AUTH_TOKEN=<token>` in `.dev.vars`. Without the
secret, the Worker answers every request with an error. To keep the Worker
off the internet as well, set `workers_dev = false`, add no route, and call
it from your other Workers through a
[service binding](https://developers.cloudflare.com/workers/runtime-apis/bindings/service-bindings/).

## Writes

Writes route one of two ways.

- With the Durable Object sequencer (the template's default), every write goes
  to one `LtxSequencer` instance per database, which takes the writer lease
  and runs the write. Every isolate can accept a write and forward it. Nothing is stored in the Durable Object, so a replacement
  instance takes the lease from R2 after the old lease expires (3 seconds by
  default).
- Without it (delete the two tables above), each isolate takes the lease when
  it's free. Another isolate's write fails with `not_leader` until the lease
  expires. Use this only when one writer at a time is certain.

A write can commit even when its response is lost on the way back, for
example when the client's connection resets after an isolate forwards the
write to the sequencer. Send an `idempotency_key` with each request and the
same key on each retry: the node that runs the write records the key and the
response in the write's commit, and a retry with the key returns that response
and its `txid` without running the write again, whether it reaches the same
isolate, another one, or the sequencer. Keys last 24 hours. Read-only requests
need none. The [protocol](../README.md#retries-and-idempotency-keys) section
has the details.

Reads run on the isolate that gets the request. A client that sends the highest
`x-ltx-txid` it has seen as `x-ltx-min-txid` reads its own writes on any
isolate. If the isolate's copy is older and can't catch up, it returns
`stale_read`.

## Call it from another Worker

The `@ltx-vfs/worker` client in [`sdk/worker`](../sdk/worker/README.md) handles
the headers, the idempotency keys, and the retries. It isn't published, so copy the package or
install it from a path.

```ts
import {LtxClient} from '@ltx-vfs/worker';

export default {
  async fetch(request: Request, env: Env): Promise<Response> {
    const db = new LtxClient({
      url: 'https://ltx',
      fetch: (req) => env.LTX.fetch(req),
      headers: {authorization: `Bearer ${env.LTX_AUTH_TOKEN}`},
    });
    await db.query("INSERT INTO notes (body) VALUES ('hello')");
    const {rows} = await db.query('SELECT id, body FROM notes');
    return Response.json(rows);
  },
};
```

`LTX` is a service binding to the ltx-vfs Worker. The client remembers the
highest `txid` it has seen, so reuse one client across requests in the same
isolate when you need read-your-writes.

The protocol has no bound parameters. When you build SQL from input, quote
every value yourself.

## Metrics and traces

The template's `LTX_METRICS` binding sends each node's engine metrics and R2
request counts to Workers Analytics Engine after every request, and its
`[observability]` tables turn on Workers Logs and Workers Traces. The
[template's README](../templates/worker/README.md#metrics-and-traces) lists
the data point columns and has an example query.

## Limits

- SQLite can't wait on R2 inside a SQL function, so the `ltx_*` branch
  functions return an error on wasm32. Create, deploy, and delete branches from
  Rust with `LtxDatabase::create_branch_async` and the other `_async` methods,
  or run the `ltx-vfs` command from a machine that has S3 or R2 access.
- The Cache API is per data center. A data center with a cold cache reads each
  segment range it needs from R2.
