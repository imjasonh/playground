# uatu-cf

Simulated Cloudflare services for [Uatu](../uatu/README.md) harnesses that
test Cloudflare Worker apps. The core `uatu` crate runs any Wasm guest and
knows nothing about Cloudflare; this crate holds the Cloudflare-specific
models.

| Type | Simulates | Faults |
|------|-----------|--------|
| `SimR2` | An R2 bucket: `put`, conditional `put` (`If-Match` / `If-None-Match`), `get`, `head`, ranged `get`, prefix `list`, `delete`, and multipart uploads | Transient `10001` errors, permanent errors, writes that commit and then report an error, brownouts of consecutive failures, read bit-flips, and stale prefix listings (`R2FaultConfig`) |
| `SimKv` | A Workers KV namespace | Errors on any call |
| `DoFaultConfig` | Errors from Durable Object storage calls | Errors before a call, and calls that commit and then report an error |

Every type keeps its state in `BTreeMap`s and derives `Clone`, so a harness
stores it in its `Target` and Uatu snapshots, forks, and replays it with the
rest of the universe. Each fault decision draws from the random source that
Uatu passes to the harness, so a recorded run replays the same faults.

The `git-server/uatu`, `rails-server/uatu`, and `ltx-vfs/uatu` harnesses use
this crate. A harness for an app that doesn't model Cloudflare services doesn't
need it.

## Test

Like `uatu`, uatu-cf builds with Rust 1.88 or later and pins no toolchain.

```bash
cd uatu-cf
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo +1.88 check --locked --all-targets
```
