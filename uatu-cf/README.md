# uatu-cf

Simulated Cloudflare services for [Uatu](../uatu/README.md) harnesses that
test Cloudflare Worker apps. The core `uatu` crate runs any Wasm guest and
knows nothing about Cloudflare; this crate holds the Cloudflare-specific
models.

| Type | Simulates | Faults |
|------|-----------|--------|
| `SimR2` | An R2 bucket: `put`, conditional `put` (`If-Match` / `If-None-Match`), `get`, `head`, ranged `get`, prefix `list`, `delete`, and multipart uploads | Transient `10001` errors, permanent errors, writes that commit and then report an error, abandoned requests that land later or never, brownouts of consecutive failures, read bit-flips, and stale prefix listings (`R2FaultConfig`) |
| `SimKv` | A Workers KV namespace | Errors on any call |
| `DoFaultConfig` | Errors from Durable Object storage calls | Errors before a call, and calls that commit and then report an error |

Every type keeps its state in `BTreeMap`s and derives `Clone`, so a harness
stores it in its `Target` and Uatu snapshots, forks, and replays it with the
rest of the universe. Each fault decision draws from the random source that
Uatu passes to the harness, so a recorded run replays the same faults.

The `git-server/uatu`, `rails-server/uatu`, and `ltx-vfs/uatu` harnesses use
this crate. A harness for an app that doesn't model Cloudflare services doesn't
need it.

## Abandoned requests

A client can time out on a write that R2 still applies later, after the
client has moved on. `abandoned_permille` models that: a `put`,
`put_conditional`, `delete`, or `upload_complete` returns a timeout error,
and the request is parked in `SimR2::parked`. `abandoned_retry_permille`
models an SDK retry: the first attempt is parked, and a second attempt
commits and returns success. An abandoned `upload_complete` leaves the
upload open, so the client can complete it again. A parked completion lands
only while the upload still exists, because an upload completes once.

At the start of every R2 call, each parked request may land, may be dropped
for good, or may stay parked. A harness can also call `land_parked` from its
own scheduler. A parked `If-Match` or `If-None-Match` write checks its
precondition against the bucket when it lands, not when it was sent, so a
create that lands after someone else made the key does nothing. A write
that lands during a call that passes no time gets the latest time any call
has passed in, and never a time before it was sent.

When a config has both fields at 0, the next call settles every parked
request: each one lands or is dropped. A quiet phase that turns faults off
therefore converges. `settle_parked` does the same on demand. Both fields
default to 0.

## Test

Like `uatu`, uatu-cf builds with Rust 1.88 or later and pins no toolchain.

```bash
cd uatu-cf
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo +1.88 check --locked --all-targets
```
