# omniscience

An Antithesis-style **general-purpose deterministic multi-VM Wasm hypervisor** and **coverage-guided multiverse explorer** built in Rust on `wasmtime`.

## Architecture: generic core vs. pluggable targets

The core engine has **zero dependency on any specific application**:

- **`src/abi.rs`** — Opaque-bytes guest ABI (`RawPollOutcome`, `RawDelivery`). Any `wasm32-unknown-unknown` guest that exports `guest_alloc`, `guest_dealloc`, `guest_start`, `guest_deliver`, and `guest_poll` can run inside `omniscience`.
- **`src/instrument.rs`** — Wasm bytecode pass (`wasmparser` + `wasm-encoder`) that injects AFL-style edge-coverage callbacks (`omniscience::cov_hit`) at every function entry and `if`/`else`/`loop` branch and exports all mutable globals (`__omni_g_*`) for exact snapshot/restore.
- **`src/vm.rs`** — Isolated `wasmtime` `WorkerVm` instances with deterministic fuel metering, canonical NaN arithmetic, virtual clock (`env::host_now_ms`), and exact linear-memory + global snapshotting.
- **`src/target.rs`** — The [`Target`](src/target.rs) trait + `VmFaultConfig` (VM-level faults: mid-op Worker crashes, fuel/CPU kills, virtual clock jumps).
- **`src/sim.rs`** — Generic `Universe<T: Target>` multi-VM scheduler, concurrent hostcall reorderer, full-universe snapshots, and compact deterministic `ReplayRecipe` replay.
- **`src/explorer.rs` & `src/properties.rs`** — Generic `PropertyLedger` (`always` / `sometimes`) and coverage + assertion-guided multiverse tree explorer (`explore<T: Target>`).

Concrete systems under test live under **`src/targets/`**:
- **`src/targets/git_server/`** (+ `guest/`) — Pluggable adapter testing [`git-server`](../git-server) under a simulated Cloudflare Workers/R2/Durable Objects fault model (concurrent pushes, thin `REF_DELTA` packs, multi-ref partial CAS, force-pushes, shallow/filtered fetches, file/blame/tree APIs, and bounded maintenance repacks).

### Adding another Wasm target

1. Write a small `wasm32-unknown-unknown` guest crate wrapping your app behind the 5-function opaque-bytes ABI (`guest_alloc`, `guest_dealloc`, `guest_start`, `guest_deliver`, `guest_poll`).
2. Implement `omniscience::target::Target` (workload generator + simulated environment + domain invariants).
3. Pass `DetEngine::from_raw_wasm(&wasm_bytes)` and your `Target` into `omniscience::explorer::explore`.

## Usage

```bash
cd omniscience

# Verify bit-for-bit determinism across runs
cargo run --release -- check-determinism --seed 42 --steps 150

# Run a coverage-guided multiverse exploration campaign
cargo run --release -- explore --seed 1 --branches 60 --steps 150 --workers 4 --save-recipe /tmp/finding.json

# Deterministically replay a saved finding recipe
cargo run --release -- replay /tmp/finding.json

# Run unit, determinism, snapshot/replay, and explorer tests
cargo test --release
```
