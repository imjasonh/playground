//! `ltx-vfs` — Sans-I/O object-storage-backed SQLite VFS, group-committed write
//! sequencer, zero-copy `xFetch` two-tier cache, CoW branching, and online
//! shadow-table schema promotion.

#[cfg(feature = "async-http")]
pub mod async_http;
pub mod auth;
#[cfg(feature = "browser")]
pub mod browser;
pub mod cache;
#[cfg(any(feature = "browser", feature = "workers"))]
pub mod classify;
#[cfg(feature = "cloud")]
pub mod cloud_store;
pub mod engine;
pub mod ltx;
pub mod metrics;
#[cfg(feature = "otlp")]
pub mod otlp;
pub mod pagemap;
pub mod protocol;
pub mod schema_diff;
pub mod sequencer;
#[cfg(feature = "server")]
pub mod server;
#[cfg(feature = "cloud")]
pub mod snapshot_store;
pub mod sql_ext;
pub(crate) mod sqlite_api;
pub mod store;
#[cfg(all(test, feature = "cloud"))]
mod test_http;
#[cfg(feature = "memmap2")]
pub mod tier2_slab;
pub mod trace;
pub mod vfs;
mod wasm_libc;
#[cfg(feature = "workers")]
pub mod workers;
