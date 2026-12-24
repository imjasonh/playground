# uatu Rust SDK

Crate `uatu-sdk` lets a Rust test draw values that the [uatu](../README.md)
simulator chooses, and report properties to it. Build the tests for
`wasm32-wasip1` with `uatu exec` as Cargo's runner, and uatu runs each
test many times with different draws. When a run fails, uatu shrinks the
draws toward their smallest values and prints the output of the smallest
failing run.

## Write a test

```rust
#[test]
fn stack_len_matches() {
    let mut s = Stack::default();
    let mut n = 0;
    while uatu::bool() {
        if uatu::chance(1, 3) && n > 0 {
            s.pop();
            n -= 1;
        } else {
            s.push(uatu::range(0..100));
            n += 1;
        }
        uatu::always!("len_matches", s.len() == n, "len() = {}, want {n}", s.len());
    }
    uatu::sometimes("pushed_three", n >= 3);
}
```

| Function | Draws | Shrinks toward |
|----------|-------|----------------|
| `range(r)` | an integer in `r`, such as `0..n` or `1..=6` | the low end |
| `bool()` | a bool | `false` |
| `chance(num, den)` | `true` with probability `num`/`den` | `false` |
| `f64()` | an `f64` in [0, 1) | 0 |
| `pick(items)` | one of `items` | the first item |
| `pick_where(items, pred)` | one of the `items` that pass `pred`, or `None` | the first matching item |
| `find(tries, draw, pred)` | the first of up to `tries` calls of `draw` that passes `pred`, or `None` | what `draw` shrinks toward |
| `bytes(n)` | `n` bytes | zero bytes |
| `u64()` | any `u64` | 0 |

`always!(name, ok, format, args...)` reports a property that must hold
each time the test checks it. When `ok` is false, the run fails, and
`always!` panics with the name and the message.
`sometimes(name, ok)` reports a property that must hold in at least one
of a test's runs.

Draws shrink best when each one is small and the test decides whether to
continue before each step. The [Go SDK's README](../go/README.md) has
more on shaping draws.

Don't loop on draws. A generator that draws until a value passes a
filter works on random draws, but uatu shrinks by lowering draws toward
zero, and a replay that runs out of choices draws zero every time, so the
loop may never end. Draw from the values that pass instead: a range that
can't fail the filter, `pick_where`, or, when only a filter will do,
`find`, which gives up after a number of tries. uatu ends a shrink replay
that makes 10 times the failing run's draws, at least 1000, counts it as
passing, and says how many replays did.

## Run the tests

The crate needs Rust 1.82 or later; with the `tokio` feature, the tokio
version that Cargo picks sets the floor, which is 1.85 for tokio 1.55 and
later. On an older toolchain, pin tokio with `cargo update tokio --precise
1.53.4`. Add it as a dev-dependency named
`uatu`, as [`life-stl/Cargo.toml`](../../life-stl/Cargo.toml) does, and
add `wasm32-wasip1` to the targets in `rust-toolchain.toml`:

```toml
[dev-dependencies]
uatu = { package = "uatu-sdk", path = "../uatu/rust" }
```

Build uatu, then run the tests under it:

```bash
cargo build --release --manifest-path ../uatu/Cargo.toml
CARGO_TARGET_WASM32_WASIP1_RUNNER="$PWD/../uatu/target/release/uatu exec" \
  cargo test --target wasm32-wasip1 --test uatu
```

`uatu exec` recognizes a libtest binary, lists its tests, and runs each
one on its own, as it does a Go test binary. It prints a line for each
test and a summary in libtest's format. The
[uatu README](../README.md#rust-tests) lists the environment variables
that set the number of runs, the seed, the fuel, and the variables the
test can read with `std::env::var`. The test sees none unless
`UATU_GUEST_ENV` names them. A failing run prints
a `UATU_REPLAY=...` command that replays it, and a `UATU_EXPORT=...`
command that writes the values its draws returned and a `#[test]` that
replays them natively. Include that test with `include!` in the file that
defines the failing test, and plain `cargo test` replays the same draws,
which repeats the failure unless something else in the test differs
natively, such as hash map order, the real clock, or threads:

```rust
#[test]
fn sum_stays_small_uatu_5a9af7e3() -> impl std::process::Termination {
    uatu::replay(
        &uatu::parse_choices(include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/uatu/small_sum-5a9af7e3ab999b0e.choices"
        ))),
        sum_stays_small,
    )
}
```

`uatu::replay(choices, f)` runs `f` with the thread's draws returning
`choices` in order. Each value is reduced modulo the draw's bound, and
draws past the end return zero, as they do in a uatu replay.

On `wasm32-wasip1`, a panic aborts. The crate installs a panic hook at the
first draw or property that prints the panic and exits with status 101,
so uatu shows the message and shrinks the run. libtest reports
`#[should_panic]` tests as ignored on that target.

Plain `cargo test` runs each test once. The draws come from a
pseudo-random generator seeded from `UATU_SEED`, or from a random seed
that the crate prints, and `sometimes` does nothing. When `UATU_CHOICES`
names a file that `UATU_EXPORT` wrote, draws return its values in order
instead, across all tests, so run only the one test, for example with
`cargo test -- --exact <name>`.

## Port a crate to wasm32-wasip1

Code that runs natively can still panic on `wasm32-wasip1`, one call at a
time. Run `uatu check` on the test binary first, at the path that
`cargo test --target wasm32-wasip1 --no-run` prints. It lists the WASI
calls that uatu answers with `ENOSYS`. Most of the failures below don't
show up there, because Rust's standard library panics without calling
WASI at all.

```bash
../uatu/target/release/uatu check <path printed by --no-run>.wasm
```

| Call | On wasm32-wasip1 | Fix |
|------|------------------|-----|
| `std::process::id()` | Panics (the message varies by Rust version). ID generators that mix in the process ID call it too. | Use a constant on Wasm, behind `#[cfg(target_family = "wasm")]`, or draw the ID with `uatu::u64()` |
| `std::thread::spawn` | Panics (the message varies by Rust version) | Run the work inline, or as a task on the async runtime |
| `tokio::task::spawn_blocking` | Panics | `uatu::spawn_blocking` (below) |
| tokio's `rt-multi-thread` feature | Doesn't build: tokio supports only `sync`, `macros`, `io-util`, `rt`, and `time` on Wasm | Use a current-thread runtime, and `#[tokio::main(flavor = "current_thread")]` or `#[tokio::test]` |
| `std::env::temp_dir()` | Panics (the message varies by Rust version) | Take the directory from configuration |
| `std::net::TcpStream`, `std::process::Command` | Return an `Unsupported` error | Put the network or process behind a trait and fake it in the test |
| `std::time::Instant` | Works, but the clock stands still until the guest sleeps | Sleep, or pass time in, to make time pass |

A dependency that doesn't build for `wasm32-wasip1`, such as a database
client, keeps the whole crate out. Move it to
`[target.'cfg(not(target_family = "wasm"))'.dependencies]` and put the
code that uses it behind the same `cfg`. When a crate can't be split, the
test crate can compile the pure source files it needs on their own, with
`#[path = "../../src/model.rs"] mod model;`. Generated code, such as
protobuf types from a build script, builds for Wasm if its runtime crate
does.

With the `tokio` feature, `uatu::spawn_blocking(f)` calls
`tokio::task::spawn_blocking` natively and runs `f` inline on Wasm. It
returns a future of `f`'s result, not a `JoinHandle`: awaiting it gives
the result. A panic in `f` propagates with its payload: at the call on
Wasm, and at the await natively. Either way, `f` runs whether or not the
future is awaited, and inside `uatu::replay` it runs inline natively too, so
its draws are replayed.

```toml
[dev-dependencies]
uatu = { package = "uatu-sdk", path = "../uatu/rust", features = ["tokio"] }
```

```rust
let rows = uatu::spawn_blocking(move || db.query(&sql)).await;
```

When the code that calls `spawn_blocking` is outside the tests, make
`uatu-sdk` an optional dependency of the crate and enable it from the
test build, or copy its few lines behind
`#[cfg(target_family = "wasm")]`.

## Test

```bash
cd uatu/rust
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
bash scripts/ci.sh  # the tokio feature, and the wasm32-wasip1 build with Rust 1.82
```
