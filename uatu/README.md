# uatu

Uatu is a deterministic Wasm hypervisor and a coverage-guided explorer for
the systems that run in it, in the style of
[Antithesis](https://antithesis.com/). It runs many instances of a Wasm
guest on `wasmtime`, interleaves their host calls, injects faults, and
checks properties. Every run comes from a list of recorded choices, so a
failure replays exactly and shrinks to a smaller run that fails the same
way.

Uatu knows nothing about any one application. It runs any Wasm module that
speaks one of its two ABIs, built from any language. A harness crate
supplies the simulated environment and the properties. The Cloudflare
models (R2, KV, and Durable Object faults) live in
[`uatu-cf`](../uatu-cf/README.md). An S3 model for tests that use the
[Rust SDK](rust/README.md) lives in [`uatu-s3`](../uatu-s3/README.md).

## Guests

A guest is a Wasm module that speaks one of two ABIs. Uatu picks the ABI
from the module's exports.

### Poll guests

A poll guest exports `memory`, `guest_alloc`, `guest_dealloc`,
`guest_start`, `guest_deliver`, and `guest_poll`. The host starts an
operation with its bytes, polls the guest until it returns
`RawPollOutcome::Pending` with host requests or `Ready` with a result, and
delivers each response with `guest_deliver` (`src/abi.rs`). A finished
instance can be kept warm and run later operations, like a warm serverless
isolate. [`git-server/uatu/guest`](../git-server/uatu/guest) wraps a
Cloudflare Worker this way.

### Command guests

A command guest is an ordinary WASI preview1 program that exports
`_start`, for example from `wasi-sdk`, `wasm32-wasip1` Rust, TinyGo, or Go
with `GOOS=wasip1 GOARCH=wasm`. `uatu exec` runs Go and Rust test binaries
this way (see [Go tests](#go-tests) and [Rust tests](#rust-tests)). Each instance runs one operation:

- The operation's bytes are the program's stdin.
- The result is a `CommandOutput` with the exit code, stdout, and stderr.
- A trap or abort fails the `no_guest_panic` property, with the end of
  stderr in the detail.

The WASI shim (`src/wasi.rs`) is deterministic. The clocks read the
virtual clock, `random_get` draws from a generator saved in snapshots, and
`poll_oneoff` on clocks alone moves the guest's clock to the earliest
deadline and returns at once. Single-guest `uatu exec` runs start with no
files, and with only the environment variables that `UATU_GUEST_ENV`
names; multi-process [`Cluster`](#multi-process-clusters)
runs attach an in-memory `Vfs` (`src/vfs.rs`) and per-process environment
variables. Other WASI calls return `ENOSYS`. `uatu check guest.wasm` lists
the ones a guest imports, so they show up before a run.

A command guest can also draw values and report properties without
Asyncify. `uatu.draw(bound: i64) -> i64` returns a recorded choice below
`bound` (any value when `bound` is 0). `uatu.assert(kind, name_ptr,
name_len, ok, detail_ptr, detail_len)` records an `always` (kind 0) or
`sometimes` (kind 1) property.

To call the host in the middle of a run, a command guest imports
`uatu.call(ptr, len) -> len` and `uatu.read_response(dst)`. `uatu.call`
suspends the guest until the harness answers, so other instances run in
between. This needs [Asyncify](https://github.com/WebAssembly/binaryen):

```bash
wasm-opt guest.wasm --asyncify --pass-arg=asyncify-imports@uatu.call -O1 -o guest.async.wasm
```

Uatu refuses to load a guest that imports `uatu.call` without the Asyncify
exports. It grows memory for the Asyncify stack before `_start`, so the
guest's allocator must get new memory from `memory.grow`. An allocator
that takes all of memory at startup as its heap, as TinyGo's does,
overwrites that stack.

### Instrumentation

Uatu adds edge coverage to each guest before it runs it: a call to
`uatu.cov_hit` at each function entry and branch, and an export for each
mutable global so snapshots can restore it. `uatu instrument` writes the
instrumented module to a file. The file records its coverage map in a
`uatu.cov` custom section, so Uatu loads it again as is. Run Asyncify
before you instrument, because Asyncify would otherwise save and replay
the coverage calls.

## Properties

A harness records properties in a `PropertyLedger` (`src/properties.rs`):

- `always(name, ok, ...)` fails the run the first time `ok` is false.
- `sometimes(name, cond)` passes when `cond` is true in at least one run.
  An exploration reports the ones that never were.
- `eventually(name, key, within_ms, ...)` opens an obligation that
  `discharge(name, key)` closes. The simulator opens `op_completes` for
  every operation.

Each explored run ends in two phases. In the quiet phase (the last
`--quiet` ticks, 20 by default), the simulator injects no faults, and every
open obligation must close within its `within_ms` of virtual time. In the
drain phase, the simulator starts new operations only while an obligation
other than `op_completes` is open, because closing it may take more work.
It runs until every obligation closes or fails. An obligation still open
at the end of a run counts as inconclusive, not failed. `--quiet 0` skips
both phases.

## Recorded choices and shrinking

Every random decision in a run, from the simulator and the harness, is a
draw from a `Choices` stream (`src/choices.rs`). A run's `ReplayRecipe`
holds its seed and the steps where it forked, which replay the same run. A
shrunk recipe, or one saved from a replay, also holds the draws, so that the
shrinker can change them. A draw of 0 is the simplest value: no fault, the
first option, the shortest length.

`shrink`, or `explore --shrink [RUNS]`, replays variations of a failing
recipe and keeps the smallest one that fails the same property. It deletes
the choices of whole ticks, deletes and zeroes blocks of choices, and
lowers single choices. A smaller run takes fewer ticks, then fewer choices,
then smaller values.

Lowering choices can send a guest into a loop, such as a generator that
draws until a value passes a filter, which draws zeros forever once its
choices run out. So each replay after the first may make 10 times the
failing run's `uatu.draw` calls and use 10 times its fuel, and at least
1000 draws and 1e9 fuel. A replay that passes either limit counts as not
failing, and the shrinker reports how many did.

`explore --db DIR` saves each failure in `DIR` as
`<property>-<hash>.json`, once per distinct recipe. A recipe that holds
its draws replays without its seed, so the hash leaves the seed out, and
failures from different seeds that shrink to the same draws share a file. A later `explore` with
the same `--db` replays the saved failures first, and it exits with an
error while any of them still fails.

## Go tests

A Go package can write its uatu tests as ordinary Go tests with the
[Go SDK](go/README.md), and run them with `go test`:

```bash
cargo build --release --manifest-path uatu/Cargo.toml
cd liquid
GOOS=wasip1 GOARCH=wasm go test -exec "$PWD/../uatu/target/release/uatu exec" ./internal/sim/
```

`go test -exec` runs the test binary as
`uatu exec pkg.test -test.paniconexit0 -test.timeout=10m0s ...`.
Copying or linking `uatu` to `go_wasip1_wasm_exec` on your `PATH` also
works, because Go looks for that name when it runs a `wasip1` binary.
`uatu exec` lists the binary's tests and runs each one on its own, so one
test's draws don't change another's. A test that draws nothing runs once.
A test that draws runs `UATU_RUNS` times, each in a fresh universe with a
new seed. A run fails when the test fails, an `always` property fails, the
binary exits nonzero, or it runs out of fuel. uatu then shrinks the run's
choices, prints the output of the shrunk run, writes its recipe, and
prints the command that replays it. A `sometimes` property that never
holds in any run also fails the test.

`uatu exec` skips examples, because an example needs a temporary file, and
benchmarks, because the guest's clock stands still during a run. It stops
searching a test when 90% of `-test.timeout` has passed and reports the
runs it finished. A replay runs the binary with the arguments in the
recipe. Recipes go to the same failure database that `explore --db`
uses. When `UATU_DB` is set, `uatu exec` first replays the recipes there
for the same binary and test, and a test whose saved recipe still fails
fails without a search. Relative paths in `UATU_DB`, `UATU_REPLAY`,
and `UATU_EXPORT` are relative to the package directory, where `go test` and `cargo test`
run the binary.

| Variable | Default | Effect |
|----------|---------|--------|
| `UATU_RUNS` | 100 | Runs for each test that draws |
| `UATU_SEED` | random | The first run's seed; run `i` uses the seed plus `i` |
| `UATU_SEEDS` | none | A campaign's seeds, `a..b` (`b` excluded) or `a..=b`, in place of `UATU_SEED` and `UATU_RUNS` |
| `UATU_FUEL` | 1e11 (about 30 seconds) | Wasm fuel for one run; a run that uses it all fails |
| `UATU_SHRINK_RUNS` | 300 | Replays the shrinker may spend. Each may make 10 times the failing run's draws and use 10 times its fuel, at least 1000 draws and 1e9 fuel |
| `UATU_DB` | `uatu` in the temporary directory | The failure database: where recipes of failing runs go, and, when set, which run first |
| `UATU_REPLAY` | none | A recipe to replay instead of searching |
| `UATU_GUEST_ENV` | none | Comma-separated names of variables to copy into the program's environment; names that aren't set are left out |
| `UATU_EXPORT` | none | With `UATU_REPLAY`, a directory to write the replay's drawn values to, and for a libtest test, a native regression test |

The program's environment is empty unless `UATU_GUEST_ENV` names
variables, as in `UATU_GUEST_ENV=TRACE,RUST_BACKTRACE`. Every run gets
them, including the run that lists the tests. A recipe saves them, and a
replay, of `UATU_REPLAY` or of a recipe in `UATU_DB`, uses the saved
values, not the ones set when it replays.

A campaign, such as `UATU_SEEDS=0..10000`, runs each test once for each
seed and keeps going past failures. It shrinks the first 10 failing runs
of each property, groups the runs that shrink to the same draws, and saves
one recipe for each group. Then it prints one summary for each test: the
runs, each property's failures with the seeds that hit each distinct one,
and how many runs each `sometimes` held in. A campaign reports saved
recipes in `UATU_DB` that still fail and searches anyway. A test fails
when any run failed, a saved recipe still fails, or a `sometimes` never
held. Setting `UATU_SEEDS` with `UATU_SEED` or `UATU_RUNS` is an error.

A recipe's choices drive the whole simulation, not only the program's
draws, so they don't replay outside uatu. `UATU_EXPORT` replays the recipe
and writes the values that the program's draws returned, one per line, to
`<recipe>.choices`. The SDKs return those values in order when
`UATU_CHOICES` names the file, so a native `go test -run` or `cargo test
-- --exact` of the one test replays the same draws, which repeats the
failure unless something else differs natively, such as hash map order, the
real clock, or threads. For a libtest test,
`uatu exec` also writes `<recipe>.rs`, a `#[test]` that runs the test
under `uatu::replay` with the values; `include!` it in the module that
defines the test to keep the failure as a regression test. A failing run
prints the command that exports it.

`uatu exec` runs any WASI program, not only test binaries. A program
without `-test.` flags or libtest's usage text runs as one test.

These limits apply:

- Each run starts over. `uatu exec` doesn't fork runs or steer them by
  coverage, so it compiles the binary without coverage instrumentation.
- The program sees no files, so tests can't read `testdata/` or a fuzz
  corpus. Its environment holds only the variables that `UATU_GUEST_ENV`
  names.
- Go on `wasip1` has one thread and no preemption, so a goroutine that
  spins without yielding blocks the others.
- A `wasip1` binary that imports the SDK needs uatu to run, because other
  runtimes don't provide the `uatu` imports. Natively, the SDK draws from
  a pseudo-random generator and each test runs once.
- uatu compiles the binary each time it starts, which takes a few seconds
  for a Go test binary, including for a replay.

## Rust tests

A Rust crate can write its uatu tests as ordinary `#[test]` functions with
the [Rust SDK](rust/README.md), and run them with `cargo test`, using
`uatu exec` as the runner for `wasm32-wasip1`:

```bash
cargo build --release --manifest-path uatu/Cargo.toml
cd life-stl
CARGO_TARGET_WASM32_WASIP1_RUNNER="$PWD/../uatu/target/release/uatu exec" \
  cargo test --target wasm32-wasip1 --test uatu
```

`uatu exec` recognizes a libtest binary by its usage text. It lists the
tests and runs each one with `--exact --nocapture`, keeping `--ignored`
and `--include-ignored`, and searches it the way it searches a Go test,
with the same variables and limits. It prints libtest's `test ... ok`
lines and summary itself, and it shows a test's output only when the test
fails. To keep a failure as a regression test that plain `cargo test`
runs, replay it with `UATU_EXPORT` set, as the failure's output shows:

```bash
UATU_EXPORT=tests/uatu UATU_REPLAY=... uatu exec ...
```

Then include the test it writes in the file that defines the test:

```rust
include!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/uatu/small_sum-5a9af7e3ab999b0e.rs"));
```

Code that runs natively can still panic on `wasm32-wasip1`: for example,
`std::process::id()`, `std::thread::spawn`, and tokio's `spawn_blocking`
all panic there. The Rust SDK's README lists these and their fixes in
[Port a crate to wasm32-wasip1](rust/README.md#port-a-crate-to-wasm32-wasip1).

## Usage

Run these from the repository root.

```bash
# Fuzz any WASI program with generated stdin. uatu.call echoes the request.
cargo run --manifest-path uatu/Cargo.toml -- fuzz guest.wasm explore --branches 200 --shrink --db /tmp/uatu-db
cargo run --manifest-path uatu/Cargo.toml -- fuzz guest.wasm replay /tmp/uatu-db/no_guest_panic-<hash>.json

# List the imports uatu doesn't implement: WASI calls that return ENOSYS,
# and unknown functions, which trap. Exits 1 when there are any.
cargo run --manifest-path uatu/Cargo.toml -- check guest.wasm

# Instrument a guest once, ahead of time.
cargo run --manifest-path uatu/Cargo.toml -- instrument guest.wasm guest.inst.wasm

# A harness is its own binary. Explore, replay, shrink, and check it.
cargo run --release --manifest-path git-server/uatu/Cargo.toml -- explore --seed 1 --branches 60 --steps 150 --shrink
cargo run --release --manifest-path git-server/uatu/Cargo.toml -- replay /tmp/finding.json
cargo run --release --manifest-path git-server/uatu/Cargo.toml -- shrink /tmp/finding.json --out /tmp/small.json
cargo run --release --manifest-path git-server/uatu/Cargo.toml -- check-determinism --seed 42 --steps 150
cargo test --release --manifest-path git-server/uatu/Cargo.toml
```

`--help` after any subcommand lists its flags. `--cov-filter SUBSTR`
prints coverage of the matching functions, so it needs no `--cov-report`.

A harness builds its own guest by default. `--guest PATH`, or the
`UATU_GUEST` environment variable, loads a different `.wasm` file, such as
one built by another toolchain.

## Adding uatu to an app

A Go app imports the [Go SDK](go/README.md) in its tests. Add the module
with a `replace` directive to `../uatu/go`, as
[`liquid`](../liquid/go.mod) does. CI selects every Go app whose `go.mod`
requires the SDK and runs the packages that import it under
`uatu exec`. A Rust app adds the [Rust SDK](rust/README.md) as a
dev-dependency with a path to `../uatu/rust`, as
[`life-stl`](../life-stl/Cargo.toml) does, and CI runs the integration
tests that call it.

`fuzz` generates stdin and checks only that the guest doesn't trap. To
model the environment behind `uatu.call` or inject faults, write a harness: a crate in `<app>/uatu/` that implements
`uatu::target::Target` and calls `uatu::cli::run_target`.
[`git-server/uatu`](../git-server/uatu) is an example, and
`src/command.rs` is a small one for command guests.

1. Build the guest. For a Rust app, add a `wasm32-unknown-unknown`
   `cdylib` in `<app>/uatu/guest/` that wraps the app in the poll ABI.
   Other languages can build a WASI command.
2. In `<app>/uatu/Cargo.toml`, depend on
   `uatu = { path = "../../uatu" }`, plus `uatu-cf` for a Cloudflare
   Worker.
3. In `<app>/uatu/src/main.rs`, implement `Target` and pass the default
   guest path to `uatu::cli::run_target`.

The `uatu` job in CI finds each `<app>/uatu/` crate and each app that uses
the Go or Rust SDK, and runs `.github/scripts/test-uatu-app.sh` on it. For
a harness, that runs format, clippy, tests, `check-determinism`, and a
short `explore`. For a Go app, it builds `uatu` and runs
`GOOS=wasip1 GOARCH=wasm go test -exec 'uatu exec'` with `UATU_SEED=1`.
For a Rust app, it runs `cargo test --target wasm32-wasip1` with
`uatu exec` as the runner, also with `UATU_SEED=1`.

## Multi-process clusters

`uatu::cluster::Cluster` (`src/cluster.rs`) runs multiple unmodified WASI
preview1 processes cooperatively on a single shared virtual clock with
deterministic scheduling, an in-memory per-process filesystem (`src/vfs.rs`),
and a shared virtual TCP/Unix socket switchboard (`src/net.rs`):

- **`VirtualNet`** (`src/net.rs`): non-blocking in-memory socket router
  supporting `listen`/`accept`/`connect`/`read`/`write`/`shutdown`/`close`,
  symmetric process-pair network partitions (`partition(a, b)` / `heal(a, b)`),
  and abrupt crash cleanup (`drop_owner(name)`).
- **`Vfs`** (`src/vfs.rs`): deterministic in-memory filesystem exposed via
  WASI preview1 preopen `/` (`path_open`, `fd_read`, `fd_write`, `fd_readdir`,
  `fd_filestat_get`, `path_filestat_get`, etc.) for mounting TLS certs,
  ServiceAccount tokens, and config files into each process.
- **Process lifecycle**: `Cluster::spawn` starts each Wasm module on a
  Wasmtime async fiber; `Cluster::restart` drops its listeners, resets peer
  connections, and re-instantiates it from its `ProcessSpec`; `sched_yield`
  charges 1ms of virtual time so Go's idle `notetsleepg` spinners make
  deterministic clock progress.
- **Go `wasip1` `net` overlay** (`go/netoverlay/net_fake.go`): drop-in
  replacement for `$GOROOT/src/net/net_fake.go` that routes unmodified Go
  `net`, `net/http`, `crypto/tls`, and `google.golang.org/grpc` binaries over
  `VirtualNet` with no application code changes. See
  `two_go_wasm_processes_communicate_over_virtual_http` in
  [`tests/cluster_test.rs`](tests/cluster_test.rs) for an end-to-end example.

## Source layout

| File | Contents |
|------|----------|
| `src/abi.rs` | The poll ABI's payloads |
| `src/vm.rs` | `GuestVm`: fuel, the virtual clock, coverage, snapshots, and both ABIs |
| `src/wasi.rs` | The deterministic WASI preview1 shim |
| `src/vfs.rs` | Deterministic in-memory WASI filesystem for `Cluster` |
| `src/net.rs` | `VirtualNet`: deterministic in-memory TCP/Unix socket switchboard + partitions |
| `src/cluster.rs` | `Cluster`: multi-process cooperative Wasm runner with restarts and faults |
| `src/check.rs` | `uatu check`: the imports a guest VM doesn't implement |
| `src/instrument.rs` | Coverage instrumentation and the `uatu.cov` section |
| `src/choices.rs` | Recorded and replayed choice streams |
| `src/target.rs` | The `Target` trait and VM fault settings |
| `src/sim.rs` | `Universe`: the scheduler, faults, and replay |
| `src/properties.rs` | `always`, `sometimes`, and `eventually` |
| `src/explorer.rs` | Coverage-guided exploration |
| `src/shrink.rs` | The shrinker |
| `src/db.rs` | The failure database |
| `src/command.rs` | `CommandTarget`, the target behind `fuzz` and `exec` |
| `src/exec.rs` | `uatu exec`, which runs Go and Rust tests and other WASI programs |
| `src/cli.rs` | `run_target`, the CLI for harness binaries |
| `go/` | The Go SDK and `go/netoverlay/net_fake.go` |
| `rust/` | The Rust SDK |
| `src/main.rs` | The `uatu` command |

## Test

uatu builds with Rust 1.88 or later (`rust-version` in `Cargo.toml`). It
doesn't pin a toolchain, so it builds with whatever toolchain the project
that uses it has. CI lints and tests it with the newest stable release and
checks that it still builds with 1.88. `.cargo/config.toml` makes
`cargo update` keep dependencies that build with 1.88.

```bash
cd uatu
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo +1.88 check --locked --all-targets
```
