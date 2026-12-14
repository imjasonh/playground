//! Self-Improving Crowdsourced DiLoCo System (`diloco-server`).
//!
//! Combines:
//! - [`config`]: Immutable MobileLLM-inspired model geometry + mutable `RecipeConfig`
//! - [`quant`]: `fp16` checkpoints/patches + symmetric `int8` block quantization with range-read offsets
//! - [`model`]: Transformer forward/backward, AdamW/Lion inner optimization, `val_bpb`, generation
//! - [`aggregator`]: Streaming chunked outer Nesterov + WSD + trimmed-mean aggregator
//! - [`coordinator`]: Pure-Rust `RunCoordinator` state machine + Tier 2 online `autoresearch` ratchet
//! - `worker_do` (`wasm32` + `worker`): Cloudflare Worker, `RunCoordinatorDo`, R2 streaming, Cron Trigger
//! - `browser_wasm` (`wasm32` + `browser-wasm`): Browser Wasm bindings for `../diloco`

pub mod aggregator;
pub mod config;
pub mod coordinator;
pub mod corpus;
pub mod model;
pub mod quant;
pub mod streaming;

#[cfg(all(target_arch = "wasm32", feature = "worker"))]
pub mod worker_do;

#[cfg(all(target_arch = "wasm32", feature = "browser-wasm"))]
pub mod browser_wasm;
