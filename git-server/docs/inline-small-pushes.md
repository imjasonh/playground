# Small pushes stored inline: what the model says

Storing small packs in the Durable Object's state document saves about four
R2 writes per push. The model below says that makes a single writer's push
roughly 1.3 to 2.5 times faster. It doesn't raise the per-repository ceiling,
and if the larger state document makes the object's serial work slower, it
lowers it.

The numbers come from `cargo bench --bench push_sim`, which measures backend
operations against the native server and feeds them into a queueing model.
They're estimates, not a production run.

## What the bench measures

A real `git` client pushes 40 small commits, each changing four lines in
three of 180 files, to the native server: once with inline storage off and
once with `InlinePolicy::PRODUCTION`. Like production maintenance, the bench
repacks after every eight pushes.

| Arm | R2 Class A | R2 Class B | DO requests | State document |
|---|---|---|---|---|
| R2 only | 4.0 | 20.5 | 3 | 1.1 KB |
| Inline | 0.0 | 1.0 | 3 | 52.2 KB |

The R2-only arm's Class B count is a native-server artifact: each push reads
the first 4 MiB block of the consolidated pack about 20 times, and the count
grows with history. Production reports two Class B
reads for a small push, so the model starts from production's counts (5
Class A, 2 Class B, 3 Durable Object requests) and subtracts what the inline
arm saves. That leaves the inline arm with 1 Class A and 1 Class B.

The state document grows from about 1 KB to about 52 KB, because it holds up
to eight packs between repacks, base64 encoded, with their indexes and
file-log segments.

## The model

Writers push back to back. Each push waits for the client's share, then makes
its Durable Object requests and R2 operations in order. R2 operations take
the request's own time. Durable Object requests wait in one queue per
repository. Every latency is lognormal around its median.

The model is calibrated to the production run in
[`benchmark.md`](../benchmark.md):

* The object's service time per request is set so three requests take
  60 ms, which matches the measured ceiling of 16.6 pushes per second.
* The client's share is whatever is left of the 1.1 s single-writer median
  after the server's work.

The split between R2 time and client time isn't measured, so the bench runs
three R2 latencies. A fourth scenario charges 0.5 ms of serial object time
per KB of state, ten times the default, for parsing and writing a larger
document.

| Scenario | Writers | R2 only p50 | Inline p50 | R2 only pushes/s | Inline pushes/s |
|---|---|---|---|---|---|
| Puts 120 ms, gets 40 ms | 1 | 1,160 ms | 635 ms | 0.8 | 1.6 |
| | 8 | 1,187 ms | 697 ms | 6.6 | 11.3 |
| | 64 | 4,047 ms | 4,549 ms | 15.6 | 13.8 |
| Puts 60 ms, gets 30 ms | 1 | 1,152 ms | 885 ms | 0.8 | 1.1 |
| | 64 | 4,011 ms | 4,501 ms | 15.7 | 13.9 |
| Puts 160 ms, gets 50 ms | 1 | 1,168 ms | 458 ms | 0.8 | 2.1 |
| | 64 | 4,029 ms | 4,534 ms | 15.6 | 13.9 |
| Puts 120 ms, 0.5 ms/KB | 1 | 1,160 ms | 708 ms | 0.8 | 1.4 |
| | 8 | 1,187 ms | 1,148 ms | 6.6 | 6.9 |
| | 64 | 4,047 ms | 9,103 ms | 15.6 | 6.9 |

## What this means

* **Latency at low concurrency improves.** Removing four sequential R2 writes
  takes 270 to 700 ms off each push, depending on how slow an R2 put is from
  the Worker.
* **The ceiling doesn't move.** The repository's Durable Object was already
  the serial section, and the inline tier keeps all three requests. Every
  request now carries the inline bytes, so the ceiling drops from 15.6 to
  13.9 pushes per second at 0.05 ms per KB, and to 6.9 at 0.5 ms per KB.
* **It doesn't reach Cloudflare Artifacts' 250 ms.** The remaining time is
  the client, the three Durable Object round trips, and the R2 read. A
  faster push needs fewer object round trips (for example, answering
  `info/refs` from a cache) more than it needs fewer R2 writes.

The model also misses whatever made production's 4-to-16-writer medians 1.6
to 1.9 s when the single-writer median was 1.1 s. A run against the
deployed Worker would settle both the R2 put latency and the per-KB cost.

## What it costs

* About 1,100 added lines of Rust, not counting this bench, of which about
  400 are tests: the state model (`refs.rs`), the request overlay
  (`inline.rs`), the push path (`repo.rs`), the request wiring (`http.rs`,
  `worker_entry.rs`), and the uatu harness invariants.
* Every `Repo` built outside a request must go through `InlineOverlay`, or
  it can't read inline packs. Tests that inspect R2's contents need
  `TestServer::start_without_inline`.
* Every state load, including the one behind each `info/refs` GET, carries
  up to 256 KiB of inline objects, about 341 KB as base64 JSON. SQLite-backed
  Durable Objects allow 2 MB values. The legacy 128 KiB KV-backed limit
  would break this design.
