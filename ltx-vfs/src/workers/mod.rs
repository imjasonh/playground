//! Cloudflare Workers runtime: R2 storage, a Cache API segment cache, a
//! query handler that sends writes to the lease holder, and metrics for
//! Workers Analytics Engine.
//!
//! Everything except [`bindings`] works on plain types and runs in native
//! tests. [`bindings`] connects those pieces to the `worker` crate and builds
//! only for `wasm32`.

pub mod analytics;
#[cfg(target_arch = "wasm32")]
pub mod bindings;
pub mod classify;
pub mod edge;
mod lock;
pub mod r2;
pub mod segment_cache;
