//! Browser runtime: object storage over `fetch()`, an Origin Private File
//! System (OPFS) segment cache, and Web Locks writer coordination.
//!
//! The modules that don't touch a Web API ([`http`], [`tier2`], and
//! [`writer`]) build on every target so native tests cover them. The rest
//! build only for `wasm32`.

pub mod http;
pub mod tier2;
pub mod writer;

#[cfg(target_arch = "wasm32")]
pub mod fetch;
#[cfg(target_arch = "wasm32")]
pub mod opfs;
#[cfg(target_arch = "wasm32")]
pub mod web_lock;

#[cfg(test)]
mod mock_s3;
