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

Add the crate as a dev-dependency named `uatu`, as
[`life-stl/Cargo.toml`](../../life-stl/Cargo.toml) does, and add
`wasm32-wasip1` to the targets in `rust-toolchain.toml`:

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
that set the number of runs, the seed, and the fuel. A failing run prints
a `UATU_REPLAY=...` command that replays it.

On `wasm32-wasip1`, a panic aborts. The crate installs a panic hook at the
first draw or property that prints the panic and exits with status 101,
so uatu shows the message and shrinks the run. libtest reports
`#[should_panic]` tests as ignored on that target.

Plain `cargo test` runs each test once. The draws come from a
pseudo-random generator seeded from `UATU_SEED`, or from a random seed
that the crate prints, and `sometimes` does nothing.

## Test

```bash
cd uatu/rust
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
```
