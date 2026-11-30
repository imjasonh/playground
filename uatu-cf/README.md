# uatu-cf

Simulated Cloudflare services for [Uatu](../uatu/README.md) harnesses that
test Cloudflare Worker apps. The core `uatu` crate runs any Wasm guest and
knows nothing about Cloudflare; this crate holds the Cloudflare-specific
models.

| Type | Simulates | Faults |
|------|-----------|--------|
| `SimR2` | An R2 bucket: `put`, `get`, ranged `get`, `delete`, and multipart uploads | Transient `10001` errors, permanent errors, writes that commit and then report an error, and brownouts of consecutive failures (`R2FaultConfig`) |
| `SimKv` | A Workers KV namespace | Errors on any call |
| `DoFaultConfig` | Errors from Durable Object storage calls | Errors before a call, and calls that commit and then report an error |

Every type keeps its state in `BTreeMap`s and derives `Clone`, so a harness
stores it in its `Target` and Uatu snapshots, forks, and replays it with the
rest of the universe. Each fault decision draws from the random source that
Uatu passes to the harness, so a recorded run replays the same faults.

The `git-server/uatu` and `rails-server/uatu` harnesses use this crate. A
harness for an app that doesn't run on Cloudflare doesn't need it.

## Test

```bash
cd uatu-cf
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
```
