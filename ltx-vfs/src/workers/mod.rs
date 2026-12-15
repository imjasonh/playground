//! Cloudflare Workers runtime: R2 storage, a Cache API segment cache, and a
//! query handler that sends writes to the lease holder.

pub mod classify;
pub mod edge;
mod lock;
pub mod r2;
pub mod segment_cache;
