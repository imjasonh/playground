//! Browser runtime: object storage over `fetch()`.
//!
//! The modules that don't touch a Web API build on every target so native
//! tests cover them. The rest build only for `wasm32`.

pub mod http;

#[cfg(target_arch = "wasm32")]
pub mod fetch;

#[cfg(test)]
mod mock_s3;
