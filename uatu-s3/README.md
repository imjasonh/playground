# uatu-s3

A simulated S3-compatible bucket for tests that run under
[Uatu](../uatu/README.md). It runs inside the guest, next to the code under
test, and draws every fault from the [uatu Rust SDK](../uatu/rust/README.md).
Under `uatu exec`, uatu records each draw, and a failing run shrinks toward
no faults. Under plain `cargo test`, the draws come from the SDK's seeded
generator.

`SimS3` keeps its objects in a `BTreeMap`, so listings and answers are
deterministic. It has `PutObject`, `GetObject`, `HeadObject`,
`DeleteObject`, `ListObjectsV2`, and `DeleteObjects`. Set `now_ms` to control
the `LastModified` that writes record.

## S3 answers

| Request | Answer |
|---------|--------|
| `PutObject` with `If-None-Match: *` on an existing key | `412 PreconditionFailed` |
| `PutObject` with `If-Match` on a missing key | `404 NoSuchKey` |
| `PutObject` with `If-Match` and another ETag | `412 PreconditionFailed` |
| A conditional write while another conditional write to the key is in flight | `409 ConditionalRequestConflict` |
| `GetObject` or `HeadObject` on a missing key | `404 NoSuchKey` |
| `GetObject` with `If-Match` and another ETag | `412 PreconditionFailed` |
| `GetObject` with `If-None-Match` and the same ETag | `304 NotModified` |
| `DeleteObject` on a missing key | Success |
| `DeleteObject` with `If-Match` on a missing key | `404 NoSuchKey` |
| `DeleteObject` with `If-Match` and another ETag | `412 PreconditionFailed` |
| `DeleteObject` with `If-Match: *` on an existing key | Success |
| `ListObjectsV2` | Keys in lexicographic order, with every committed write visible |
| `ListObjectsV2` with a continuation token this bucket didn't return | `400 InvalidArgument` |
| `DeleteObjects` | One `Deleted` or `Error` entry per key; a missing key is `Deleted` |
| `DeleteObjects` with no keys or more than 1,000 | `400 MalformedXML` |

`ListObjectsV2` takes a prefix, `start-after`, `max-keys` (at most 1,000),
and a continuation token, which wins over `start-after`. It doesn't take a
delimiter, so it returns no common prefixes.

An ETag is a quoted 64-bit FNV-1a hash of the body, 16 hex digits, not an
MD5 digest. As with S3's ETag for a single-part object, identical bodies get
identical ETags, so an ETag doesn't change when a write stores the same
bytes again. A client that compares the ETag with the body's MD5 can't be
tested here. Comparisons ignore the quotes.

## Faults

`FaultConfig` sets each fault's chance per 1,000 calls. `FaultConfig::none()`
turns them all off and draws nothing. `FaultConfig::default()` turns on a
few of each.

| Field | Fault |
|-------|-------|
| `transient_permille` | The call fails with `500 InternalError` or `503 SlowDown` before it changes anything. |
| `response_lost_permille` | A `PutObject` or `DeleteObject` commits, and then the client times out. |
| `abandon_permille` | A `PutObject` or `DeleteObject` times out on the client, and the bucket parks the mutation. |
| `retry_permille` | The client retries a `PutObject` or `DeleteObject`. The bucket parks attempt 1, and attempt 2 runs now and returns its answer. |
| `key_error_permille` | One key in a `DeleteObjects` request fails with `InternalError`. |
| `drop_permille` | A parked mutation never lands. |
| `land_delay_calls` | The range of later calls that a parked mutation waits before it lands or is dropped. |

A client timeout is `S3Error::Timeout`, which has no status or code. The
caller can't tell whether the write happened, will happen, or never will.

A parked mutation lands at the start of a later call, before that call
reads or writes. Its `If-None-Match` or `If-Match` header is evaluated when
it lands, against the bucket at that time. So an abandoned put can land
after a delete of the same key and bring the key back, and a create-only put
can succeed at landing because the key was deleted after it was sent.
`stats.resurrected` counts puts that brought a deleted key back.

While a parked conditional write is in flight, another conditional write to
the same key gets `409 ConditionalRequestConflict`. An attempt 2 from the
retry fault doesn't conflict with its own attempt 1.

`step()` advances one call's worth of time, `land_next()` lands the parked
mutation that is due first, and `settle()` lands them all. Call `settle()`
before checking a property that needs the bucket to be quiet.

Each fault shrinks toward the simplest run. A fault draw shrinks toward no
fault, a drop draw toward landing, and a delay draw toward the shortest
delay in `land_delay_calls`. No call draws more than a fixed number of
times.

## Use it in a test

Add the crate and the SDK as dev-dependencies, and add the `wasm32-wasip1`
target to your toolchain:

```toml
[dev-dependencies]
uatu = { package = "uatu-sdk", path = "../uatu/rust" }
uatu-s3 = { path = "../uatu-s3" }
```

Build your client over a `SimS3`, draw operations with the SDK, and check
properties with `uatu::always!`. Read the bucket with `peek()`, which
doesn't land parked work or draw. [`tests/uatu.rs`](tests/uatu.rs) checks a
two-tier cache that revalidates with `If-None-Match`. The
[SDK's README](../uatu/rust/README.md) shows how to run tests under
`uatu exec`.

## How it differs from uatu-cf

[`uatu-cf`](../uatu-cf/README.md)'s `SimR2` models Cloudflare R2 for a
harness on the host, and draws from the harness's `Choices`. `SimS3` models
Amazon S3 for a test inside the guest, and draws from the SDK. Its answers
differ from `SimR2`'s in these ways:

- Every error carries an HTTP status and an S3 code.
- `If-Match` on a missing key is `404`, not `412`.
- Conditional writes can get `409 ConditionalRequestConflict`.
- Listing is strongly consistent, with no stale-list fault.
- `DeleteObjects` returns a result for each key.
- Writes can be parked and land later, with preconditions evaluated when
  they land.

## What it doesn't model

These S3 behaviors are either left out or uncertain:

- Multipart uploads, ranged reads, versioning, object metadata, and
  `ListObjectsV2`'s delimiter.
- When S3 returns `409 ConditionalRequestConflict`. AWS's conditional
  write documentation gives `409` when a delete of the key succeeds while a
  conditional write is in progress, and `412` to the losers when concurrent
  conditional writes race. It also says to retry on `409`. This model
  returns `409` only while another conditional write to the key is parked,
  which is a guess at the race, not S3's documented rule.
- `*` and weak ETags (`W/"..."`) in `GetObject`'s `If-Match` and
  `If-None-Match`, and lists of ETags. Only `DeleteObject`'s `If-Match`
  accepts `*`.
- `DeleteObjects`' quiet mode and per-key ETag conditions.
- A parked mutation that will be dropped doesn't cause a `409`, because it
  never reaches the server.
- `DeleteObject` with `If-Match` on a missing key. The model returns `404
  NoSuchKey`, but S3's documentation doesn't say which answer to expect.
- `ListObjectsV2` with `max-keys=0`. The model returns no keys and
  `IsTruncated` false.
- `LastModified` of a parked write. The model records the time it lands.
  S3 may record the time the request started.
- `HeadObject` on a missing key. S3 returns `404` with no body, so SDKs
  usually report `NotFound` rather than `NoSuchKey`.
- ETags of objects encrypted with SSE-KMS or SSE-C, which aren't MD5 hashes
  of the body in S3.

## Test

```bash
cd uatu-s3
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo build --release --manifest-path ../uatu/Cargo.toml
CARGO_TARGET_WASM32_WASIP1_RUNNER="$PWD/../uatu/target/release/uatu exec" \
  UATU_SEED=1 cargo test --target wasm32-wasip1 --test uatu
```
