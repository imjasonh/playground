# @ltx-vfs/worker

A TypeScript client for the ltx-vfs query protocol (`POST /v1/query`). It
runs anywhere `fetch` does: Cloudflare Workers, Node.js 22 or later, and
browsers. The package isn't published.

```ts
import {LtxClient} from '@ltx-vfs/worker';

const db = new LtxClient({
  url: 'https://db.example.com',
  headers: {authorization: `Bearer ${token}`},
});
await db.query("INSERT INTO notes (body) VALUES ('hello')");
const {rows} = await db.query('SELECT id, body FROM notes', {branch: 'main'});
```

The client does three things on top of `fetch`:

- Decodes values: integers outside ±(2^53 − 1) (`$int`) become `bigint`,
  infinite and NaN reals (`$real`) become `number`, and blobs (`$hex`) become
  `Uint8Array`.
- Remembers the highest `x-ltx-txid` it has seen on each branch and sends it
  as `x-ltx-min-txid`, so it reads its own writes on any node.
- Retries `stale_read`, `not_leader`, `conflict`, and `unavailable` up to four
  times, with exponential backoff and full jitter, and a request that `fetch`
  rejected or whose body didn't arrive. Each query sends a new random
  idempotency key (or `options.idempotencyKey`) and the same key on each
  retry, so a write that committed before its response was lost returns its
  first result instead of running again. Keys last 24 hours. A request that
  the caller's `AbortSignal` aborted isn't retried.

To call a Worker through a service binding, pass its `fetch`:

```ts
const db = new LtxClient({
  url: 'https://ltx',
  fetch: (request) => env.LTX.fetch(request),
  headers: {authorization: `Bearer ${env.LTX_AUTH_TOKEN}`},
});
```

## Build and test

```bash
npm ci
npm test
```
