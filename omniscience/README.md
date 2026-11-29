# omniscience

An Antithesis-style **general-purpose deterministic multi-VM Wasm hypervisor** and **coverage-guided multiverse explorer** built in Rust on `wasmtime`.

`omniscience/` has **zero dependencies on any target application**. Each app that wants deterministic VM testing adds a self-contained `<app>/omniscience/` crate referencing `omniscience` as a library, and the `omniscience` CLI discovers and runs it automatically.

## Library & Core Architecture

- **`src/abi.rs`** — Opaque-bytes guest ABI (`RawPollOutcome`, `RawDelivery`). Any `wasm32-unknown-unknown` guest that exports `guest_alloc`, `guest_dealloc`, `guest_start`, `guest_deliver`, and `guest_poll` can run inside `omniscience`.
- **`src/instrument.rs`** — Wasm bytecode pass (`wasmparser` + `wasm-encoder`) injecting AFL-style edge-coverage callbacks (`omniscience::cov_hit`) at function entries and `if`/`else`/`loop` branches and exporting all mutable globals (`__omni_g_*`) for exact snapshot/restore.
- **`src/vm.rs`** — Isolated `wasmtime` `WorkerVm` instances with deterministic fuel metering, canonical NaN arithmetic, virtual clock (`env::host_now_ms`), and exact linear-memory + global snapshotting.
- **`src/target.rs`** — The [`Target`](src/target.rs) trait + `VmFaultConfig` (VM-level faults: mid-op Worker crashes, fuel/CPU kills, virtual clock jumps).
- **`src/sim.rs`** — Generic `Universe<T: Target>` multi-VM scheduler, concurrent hostcall reorderer, full-universe snapshots, and compact deterministic `ReplayRecipe` replay.
- **`src/explorer.rs` & `src/properties.rs`** — Generic `PropertyLedger` (`always` / `sometimes`) and coverage + assertion-guided multiverse tree explorer (`explore<T: Target>`).
- **`src/cli.rs`** — Reusable CLI runner (`omniscience::cli::run_target`) for target harness binaries.
- **`src/main.rs`** — Discovery CLI that finds `<target>/omniscience/Cargo.toml` and runs it.

## Adding `omniscience` to an app (no changes to `omniscience/` needed)

Create `<app>/omniscience/` (see [`git-server/omniscience/`](../git-server/omniscience/) as a reference):
1. `<app>/omniscience/guest/`: a `wasm32-unknown-unknown` `cdylib` wrapping the app behind the 5-function opaque-bytes ABI.
2. `<app>/omniscience/Cargo.toml`: depends on `omniscience = { path = "../../omniscience" }` and `<app> = { path = ".." }`.
3. `<app>/omniscience/src/main.rs`: loads the guest `.wasm` and calls `omniscience::cli::run_target(...)`.

## Usage

```bash
# From the repository root:

# List all apps with an omniscience harness
cargo run --manifest-path omniscience/Cargo.toml -- list

# Verify bit-for-bit determinism for a target
cargo run --manifest-path omniscience/Cargo.toml -- check-determinism git-server --seed 42 --steps 150

# Run a coverage-guided multiverse exploration campaign
cargo run --manifest-path omniscience/Cargo.toml -- explore git-server --seed 1 --branches 60 --steps 150 --workers 4 --save-recipe /tmp/finding.json

# Deterministically replay a saved finding recipe
cargo run --manifest-path omniscience/Cargo.toml -- replay git-server /tmp/finding.json

# Run a target's omniscience test suite
cargo run --manifest-path omniscience/Cargo.toml -- test git-server

# Run omniscience's own standalone core tests
cargo test --manifest-path omniscience/Cargo.toml
```
