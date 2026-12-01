# Caching the receive-pack advertisement

A push runs three Durable Object (DO) requests: a state load for
`info/refs?service=git-receive-pack`, a state load in `receive-pack` before
the body is read, and the apply that merges the push's delta. The first load
only lists the repo's refs for the client. This change caches that listing
for 250 ms, which removes one DO request from each push that lands inside the
window.

## Why staleness is safe

The advertisement is the client's view of the refs, and the client sends its
old value for each ref back in the push. The apply step in the DO compares
each old value with the ref's current value and rejects the update if they
differ. A stale advertisement therefore produces a rejected update with
`fetch first` (the client fetches and retries). It never moves a ref off its
current value and never loses a commit. Within the window, a client can be
rejected for a ref that moved after the advertisement was stored. Git reports
that as a normal non-fast-forward, so no new error reaches the user.

The window bounds how often this happens. A push that starts after
`ADVERT_TTL_MS` always sees the DO's refs at the time of its load.

## Cost model

Per push, the DO requests fall from three to two whenever the GET hits the
cache. The DO serializes one repo's pushes, so each removed request shortens
the per-repo serial path. The gain in pushes per second is the fraction of
that path the load request used to take. The repo does not record the split
of serial DO time between the load and the apply, so this change does not
state a throughput figure. Measure it on production with `Server-Timing` on
a probe push before and after.

A cache hit costs one Cache API lookup in the colo. A miss costs one lookup
plus one store. The store runs before the response is sent, so it adds its
latency to the miss. Moving it to `ctx.wait_until` would take it off the path,
but the adapter does not have the request context and needs a change to
`worker_entry.rs` to pass it through.

## Freshness

The Cache API keeps entries for whole seconds, so the entry carries its store
time in `x-advert-stored-at-ms`, and `is_fresh` checks that header against the
request's start time. An entry from a future store time, which happens when
clocks disagree between isolates, is not served. The entry also has
`cache-control: max-age=1`, so the Cache API drops it within a second in any
case.

## What is tested

- `advert.rs` unit tests cover the freshness window, the future-store case,
  hit counting, replacement, and the no-op cache.
- `http.rs` tests cover: a receive-pack GET within the window skips the state
  load; upload-pack advertisements are not cached; a failed state load returns
  500 and stores nothing; a stale advertisement followed by a delete with the
  old value is rejected, and the ref stays where the other push put it.
- uatu checks that every receive-pack advertisement the harness receives
  lists refs that were a committed version of the repo's state. The
  explorer's clock skew (up to 4 s per op) rarely lets two requests share the
  250 ms window on one warm instance, so the explorer seldom takes the hit
  path. The hit path is covered by the native tests above.

## Open questions

- Whether the Cache API's per-colo lookup is cheaper than the DO round trip
  in production. The Worker adapter is compile-checked for `wasm32` but has
  not run on a deployment.
- Whether 250 ms is the right window. A longer window removes more requests
  but makes spurious `fetch first` rejections more likely under concurrent
  pushes to the same ref.
