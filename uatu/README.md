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
[`uatu-cf`](../uatu-cf/README.md).

## Guests

A guest is a Wasm module that speaks one of two ABIs. Uatu picks the ABI
from the module's exports.

### Poll guests

A poll guest exports `memory`, `guest_alloc`, `guest_dealloc`,
`guest_start`, `guest_deliver`, and `guest_poll`. The host starts an
operation with its bytes, polls the guest until it returns
`RawPollOutcome::Pending` with host requests or `Ready` with a result, and
delivers each response with `guest_deliver` (`src/abi.rs`). One instance
can run many operations, like a warm serverless isolate or a long-lived
node. [`git-server/uatu/guest`](../git-server/uatu/guest) wraps a
Cloudflare Worker this way.

### Command guests

A command guest is an ordinary WASI preview1 program that exports
`_start`, for example from `wasi-sdk`, `wasm32-wasip1` Rust, TinyGo, or Go
with `GOOS=wasip1 GOARCH=wasm`. [`liquid/uatu`](../liquid/uatu) runs a Go
program this way.
Each instance runs one operation:

- The operation's bytes are the program's stdin.
- The result is a `CommandOutput` with the exit code, stdout, and stderr.
- A trap or abort fails the `no_guest_panic` property, with the end of
  stderr in the detail.

The WASI shim (`src/wasi.rs`) is deterministic. The clocks read the
virtual clock, `random_get` draws from a generator saved in snapshots, and
`poll_oneoff` returns at once. There are no files, preopens, or environment
variables. Other WASI calls return `ENOSYS`.

To call the host in the middle of a run, a command guest imports
`uatu.call(ptr, len) -> len` and `uatu.read_response(dst)`. `uatu.call`
suspends the guest until the harness answers, so other instances run in
between. This needs [Asyncify](https://github.com/WebAssembly/binaryen):

```bash
wasm-opt guest.wasm --asyncify --pass-arg=asyncify-imports@uatu.call -O1 -o guest.async.wasm
```

Uatu refuses to load a guest that imports `uatu.call` without the Asyncify
exports.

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
`--quiet` ticks, 20 by default), the simulator injects no faults and heals
partitions, and every open obligation must close within its `within_ms` of
virtual time. In the drain phase, the simulator starts no new operations
and runs until every obligation closes or fails. An obligation still open
at the end of a run counts as inconclusive, not failed. `--quiet 0` skips
both phases.

## Recorded choices and shrinking

Every random decision in a run, from the simulator and the harness, is a
draw from a `Choices` stream (`src/choices.rs`). A run records its draws in
its `ReplayRecipe`, and a recipe replays the same run. A draw of 0 is the
simplest value: no fault, the first option, the shortest length.

`uatu shrink`, or `explore --shrink`, replays variations of a failing
recipe and keeps the smallest one that fails the same property. It deletes
the choices of whole ticks, deletes and zeroes blocks of choices, and
lowers single choices. A smaller run takes fewer ticks, then fewer choices,
then smaller values.

`explore --db DIR` saves each failure in `DIR` as
`<property>-<hash>.json`, once per distinct recipe. A later `explore` with
the same `--db` replays the saved failures first, and it exits with an
error while any of them still fails.

## Usage

Run these from the repository root.

```bash
# Fuzz any WASI program with generated stdin. uatu.call echoes the request.
cargo run --manifest-path uatu/Cargo.toml -- fuzz guest.wasm explore --branches 200 --shrink --db /tmp/uatu-db
cargo run --manifest-path uatu/Cargo.toml -- fuzz guest.wasm replay /tmp/uatu-db/no_guest_panic-<hash>.json

# Instrument a guest once, ahead of time.
cargo run --manifest-path uatu/Cargo.toml -- instrument guest.wasm guest.inst.wasm

# List the apps with a harness, in <app>/uatu/.
cargo run --manifest-path uatu/Cargo.toml -- list

# Explore, replay, shrink, and check a harness.
cargo run --manifest-path uatu/Cargo.toml -- explore git-server --seed 1 --branches 60 --steps 150 --shrink
cargo run --manifest-path uatu/Cargo.toml -- replay git-server /tmp/finding.json
cargo run --manifest-path uatu/Cargo.toml -- shrink git-server /tmp/finding.json --out /tmp/small.json
cargo run --manifest-path uatu/Cargo.toml -- check-determinism git-server --seed 42 --steps 150
cargo run --manifest-path uatu/Cargo.toml -- test git-server
```

A harness builds its own guest by default. `--guest PATH`, or the
`UATU_GUEST` environment variable, loads a different `.wasm` file, such as
one built by another toolchain.

## Adding a harness to an app

`fuzz` generates stdin and checks only that the guest doesn't trap. To
model the environment behind `uatu.call` or check what the program
returns, write a harness: a crate in `<app>/uatu/` that implements
`uatu::target::Target` and calls `uatu::cli::run_target`.
[`git-server/uatu`](../git-server/uatu) is an example,
[`liquid/uatu`](../liquid/uatu) is one with a Go command guest, and
`src/command.rs` is a small one for command guests.

1. Build the guest. For a Rust app, add a `wasm32-unknown-unknown`
   `cdylib` in `<app>/uatu/guest/` that wraps the app in the poll ABI.
   Other languages can build a WASI command.
2. In `<app>/uatu/Cargo.toml`, depend on
   `uatu = { path = "../../uatu" }`, plus `uatu-cf` for a Cloudflare
   Worker.
3. In `<app>/uatu/src/main.rs`, implement `Target` and pass the default
   guest path to `uatu::cli::run_target`.

The `uatu` job in CI finds each `<app>/uatu/` crate and runs
`.github/scripts/test-uatu-app.sh` on it: format, clippy, tests,
`check-determinism`, and a short `explore`. It installs Go first when the app
has a `go.mod`.

## Source layout

| File | Contents |
|------|----------|
| `src/abi.rs` | The poll ABI's payloads |
| `src/vm.rs` | `GuestVm`: fuel, the virtual clock, coverage, snapshots, and both ABIs |
| `src/wasi.rs` | The deterministic WASI preview1 shim |
| `src/instrument.rs` | Coverage instrumentation and the `uatu.cov` section |
| `src/choices.rs` | Recorded and replayed choice streams |
| `src/target.rs` | The `Target` trait and VM fault settings |
| `src/sim.rs` | `Universe`: the scheduler, faults, topologies, and replay |
| `src/properties.rs` | `always`, `sometimes`, and `eventually` |
| `src/explorer.rs` | Coverage-guided exploration |
| `src/shrink.rs` | The shrinker |
| `src/db.rs` | The failure database |
| `src/command.rs` | `CommandTarget`, the target behind `fuzz` |
| `src/cli.rs` | `run_target`, the CLI for harness binaries |
| `src/main.rs` | The `uatu` command |

## Test

```bash
cd uatu
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
```
