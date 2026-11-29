# omniscience

An Antithesis-style **deterministic multi-VM Wasm hypervisor** and **coverage-guided multiverse explorer**, built in Rust on `wasmtime` to test [`git-server`](../git-server) under Cloudflare Workers/R2/Durable Object fault models.

## How it works

1. **Deterministic Wasm VMs (`src/vm.rs`)**
   - Each simulated Cloudflare Worker request runs inside its own isolated `wasmtime` instance with fuel metering (`consume_fuel`), canonical NaN arithmetic (`cranelift_nan_canonicalization`), single-threaded execution, and a host-supplied virtual wall clock (`host_now_ms`).
   - The `wasm32-unknown-unknown` guest (`guest/src/lib.rs`) wraps `git-server`'s real `GitHttp` router and `maintenance::repack_with_budget` behind a poll-based async bridge. Every external I/O call (R2 `Store`/`Uploader` or Durable Object `StateStore`) suspends cleanly at the Wasm boundary, so all in-flight Rust `async fn` state lives inside Wasm linear memory.

2. **Bytecode Edge-Coverage & Full-Universe Snapshots (`src/instrument.rs`, `src/sim.rs`)**
   - At load time, `instrument.rs` parses the compiled `.wasm` guest with `wasmparser` and re-encodes it with `wasm-encoder`:
     - Injects `omniscience::cov_hit(site_id)` at every function entry and `if` / `else` / `loop` branch to populate an AFL-style edge-coverage bitmap on the host.
     - Exports every mutable Wasm global (`__omni_g_*`) so `WorkerVm::snapshot()` captures 100% of mutable Wasm state (linear memory + mutable globals).
   - A `UniverseSnapshot` clones all active Worker VMs, simulated R2 objects & in-flight multipart uploads, simulated Durable Object state & maintenance leases, the virtual clock, and the `Xoshiro256**` PRNG.

3. **Fault Injection (`src/services.rs`, `src/sim.rs`)**
   - Concurrent pushes, fetches, file/blame reads, and bounded maintenance repacks across `N` Worker VMs (interleaving R2/DO calls in arbitrary orders).
   - R2 transient `10001` internal errors (exercising `git_server::storage::retry_transient`) and permanent storage failures.
   - Durable Object backend errors.
   - Mid-operation Worker crashes (dropped mid-I/O) and fuel exhaustion (simulated Cloudflare CPU-limit kills).
   - Virtual clock jumps (exercising maintenance lease expiry and deferred pack deletion).

4. **Coverage-Guided Multiverse Exploration & Deterministic Replay (`src/explorer.rs`, `src/properties.rs`)**
   - Runs a tree search over universe snapshots, saving snapshots whenever new Wasm edges or `sometimes` assertions are hit, and forking child timelines from promising corpus snapshots.
   - Verifies `always` invariants on every state transition (manifest/R2 backing, no active pack in `retired`, full commit→tree→blob graph resolution via `git-server`'s `Odb`, acknowledged-push durability, blob content oracle, valid fetch packs, zero guest panics).
   - Records a compact `ReplayRecipe` (`root_seed` + `(step, fork_salt)` branch path) so any finding reproduces bit-for-bit without saving snapshot bytes.

## Usage

```bash
cd omniscience

# Verify bit-for-bit determinism across runs
cargo run --release -- check-determinism --seed 42 --steps 150

# Run a coverage-guided multiverse exploration campaign against git-server
cargo run --release -- explore --seed 1 --branches 40 --steps 100 --workers 3 --save-recipe /tmp/finding.json

# Deterministically replay a saved finding recipe
cargo run --release -- replay /tmp/finding.json

# Run unit & determinism/snapshot/replay tests
cargo test
```
