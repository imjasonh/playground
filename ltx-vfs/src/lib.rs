//! `ltx-vfs` — Sans-I/O object-storage-backed SQLite VFS, group-committed write
//! sequencer, zero-copy `xFetch` two-tier cache, CoW branching, and online
//! shadow-table schema promotion.

#[cfg(feature = "async-http")]
pub mod async_http;
pub mod auth;
#[cfg(feature = "cloud")]
pub mod azure_store;
pub mod cache;
#[cfg(feature = "cloud")]
pub mod cloud_store;
pub mod engine;
pub mod ltx;
pub mod pagemap;
pub mod protocol;
pub mod schema_diff;
pub mod sequencer;
#[cfg(feature = "cloud")]
pub mod snapshot_store;
pub mod sql_ext;
pub mod store;
#[cfg(all(test, feature = "cloud"))]
mod test_http;
pub mod vfs;
mod wasm_libc;
