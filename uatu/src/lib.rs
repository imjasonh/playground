//! `uatu`: general-purpose deterministic multi-VM Wasm hypervisor and
//! coverage-guided multiverse explorer (Antithesis-style).
//!
//! Completely target-agnostic: any Wasm application can plug in by adding a
//! `<app>/uatu/` harness crate that implements [`target::Target`] and
//! calls [`cli::run_target`], with zero changes to `uatu` itself.

pub mod abi;
pub mod choices;
pub mod cli;
pub mod db;
pub mod explorer;
pub mod instrument;
pub mod properties;
pub mod rng;
pub mod shrink;
pub mod sim;
pub mod target;
pub mod vm;

#[cfg(test)]
mod tests;
