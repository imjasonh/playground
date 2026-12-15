//! Browser runtime: object storage over `fetch()` and an Origin Private File
//! System (OPFS) segment cache.
//!
//! The modules that don't touch a Web API ([`http`] and [`tier2`]) build on
//! every target so native tests cover them. The rest build only for `wasm32`.

pub mod http;
pub mod tier2;

#[cfg(target_arch = "wasm32")]
pub mod fetch;
#[cfg(target_arch = "wasm32")]
pub mod opfs;

#[cfg(test)]
mod mock_s3;
