//! Browser runtime: `fetch()` object storage, an Origin Private File System
//! (OPFS) segment cache, Web Locks writer coordination, and the
//! `#[wasm_bindgen]` [`Database`] class.
//!
//! The modules that don't touch a Web API ([`http`], [`tier2`], [`writer`],
//! and [`api`]) build on every target so native tests cover them. The rest
//! build only for `wasm32`.

pub mod api;
pub mod http;
pub mod tier2;
pub mod writer;

#[cfg(target_arch = "wasm32")]
mod database;
#[cfg(target_arch = "wasm32")]
pub mod fetch;
#[cfg(target_arch = "wasm32")]
pub mod opfs;
#[cfg(target_arch = "wasm32")]
pub mod web_lock;

#[cfg(test)]
mod engine_tests;
#[cfg(test)]
mod mock_s3;
#[cfg(all(test, target_arch = "wasm32"))]
mod wasm_tests;

#[cfg(target_arch = "wasm32")]
pub use database::Database;
