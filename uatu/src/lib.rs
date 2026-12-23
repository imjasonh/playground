//! `uatu`: general-purpose deterministic multi-VM Wasm hypervisor and
//! coverage-guided multiverse explorer (Antithesis-style).
//!
//! Completely target-agnostic: any Wasm application can plug in by adding a
//! `<app>/uatu/` harness crate that implements [`target::Target`] and
//! calls [`cli::run_target`], with zero changes to `uatu` itself. A WASI
//! program needs no harness: `uatu fuzz` runs it with
//! [`command::CommandTarget`]. A `GOOS=wasip1` Go test binary needs none
//! either: `uatu exec` ([`exec`]) runs each test many times, with the same
//! target, using draws and properties from the Go SDK in `uatu/go`.

pub mod abi;
pub mod check;
pub mod choices;
pub mod cli;
pub mod cluster;
pub mod command;
pub mod db;
pub mod exec;
pub mod explorer;
pub mod instrument;
pub mod net;
pub mod properties;
pub mod rng;
pub mod shrink;
pub mod sim;
pub mod target;
pub mod vfs;
pub mod vm;
pub mod wasi;

#[cfg(test)]
mod command_tests;
#[cfg(test)]
mod tests;
