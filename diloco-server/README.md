# `diloco-server`

Rust model core, chunked streaming outer aggregator, Cloudflare Worker
coordinator (`RunCoordinatorDo` + R2 + Cron Trigger online `autoresearch`),
browser Wasm bridge, and Tier 1 offline `autoresearch` harness for the
[Self-Improving Crowdsourced DiLoCo](../diloco/) system.

## Layout

- `src/config.rs` — Immutable MobileLLM-inspired `ModelConfig` (~65M params production preset + `tiny_demo` preset) with WebGPU VRAM estimation, plus mutable `RecipeConfig`.
- `src/quant.rs` — Binary formats (`base_v1.bin`, `delta_i.bin`, `delta_t.bin`) with symmetric `int8` block quantization and `O(1)` byte-range offsets for R2 streaming.
- `src/model.rs` — Transformer forward/backward (GQA, SwiGLU, RoPE, RMSNorm, tied embeddings), AdamW/Lion inner steps, deterministic `val_bpb`, and autoregressive generation.
- `src/aggregator.rs` — Streaming chunked outer DiLoCo aggregator (`ChunkReader` trait, staleness weighting `1 / (1 + tau)`, trimmed mean Byzantine filter, Nesterov momentum, WSD schedule).
- `src/coordinator.rs` — Pure-Rust `RunCoordinator` state machine (90/10 `main`/`canary` routing, 5-min stale lease expiration, `K=16`/`K=4` quorums, WSD milestone checkpoints, Tier 2 online `autoresearch` cron ratchet).
- `src/worker_do.rs` — Cloudflare Worker router, SQLite-backed `RunCoordinatorDo`, native R2 streaming `PUT /v1/deltas/:lease_id`, R2 range-read chunked aggregation, and 45-minute Cron Trigger.
- `src/browser_wasm.rs` — `wasm-bindgen` exports for `../diloco`.
- `autoresearch/` — Tier 1 offline 3-file harness (`config.rs`, immutable `eval.rs`, `program.md`) runnable via `cargo run --bin autoresearch-offline -- --budget-secs 300`.

## Commands

```bash
cargo test
cargo clippy --all-targets -- -D warnings
cargo run --bin autoresearch-offline -- --budget-secs 2
```
