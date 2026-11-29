//! Reusable deterministic Cloudflare platform simulations (R2, KV, and
//! Durable Object fault injection) for any Cloudflare Worker Wasm target
//! (`git-server`, `rails-server`, `web-push`, etc.).
//!
//! All state uses `BTreeMap` and derives `Clone` so capturing and forking a
//! full-universe snapshot in [`crate::sim::Universe`] is deterministic and fast.

use crate::rng::DetRng;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

// ---------------------------------------------------------------------------
// Simulated Cloudflare R2
// ---------------------------------------------------------------------------

/// Fault-injection probabilities for simulated Cloudflare R2 (per 1000).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct R2FaultConfig {
    /// Probability (per 1000) of injecting an R2 transient `10001` internal error.
    pub transient_permille: u32,
    /// Probability (per 1000) of injecting a permanent R2 error.
    pub permanent_permille: u32,
    /// Probability (per 1000) that a mutating write (`put`, `upload_complete`)
    /// COMMITS to R2 and then returns a transient `10001` error (dropped reply /
    /// unknown outcome).
    pub unknown_outcome_permille: u32,
    /// Probability (per 1000) when healthy of entering a correlated R2 brownout
    /// (consecutive transient `10001` failures that can exhaust retry budgets).
    pub brownout_start_permille: u32,
    /// Inclusive `(min, max)` number of consecutive R2 calls affected by a brownout.
    pub brownout_len_range: (u32, u32),
}

impl Default for R2FaultConfig {
    fn default() -> Self {
        Self {
            transient_permille: 60,
            permanent_permille: 15,
            unknown_outcome_permille: 25,
            brownout_start_permille: 12,
            brownout_len_range: (4, 10),
        }
    }
}

impl R2FaultConfig {
    pub fn none() -> Self {
        Self {
            transient_permille: 0,
            permanent_permille: 0,
            unknown_outcome_permille: 0,
            brownout_start_permille: 0,
            brownout_len_range: (0, 0),
        }
    }
}

/// Counters for simulated R2 operations and injected faults.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct R2Stats {
    pub puts: u64,
    pub gets: u64,
    pub deletes: u64,
    pub uploads_started: u64,
    pub uploads_completed: u64,
    pub uploads_aborted: u64,
    pub transient_injected: u64,
    pub permanent_injected: u64,
    pub brownouts_started: u64,
    pub brownout_faults: u64,
}

#[derive(Debug, Clone)]
pub struct PendingUpload {
    pub key: String,
    pub buf: Vec<u8>,
}

/// Deterministic in-memory simulation of Cloudflare R2 (object store +
/// streaming multipart uploads + fault injection).
#[derive(Debug, Clone, Default)]
pub struct SimR2 {
    pub objects: BTreeMap<String, Vec<u8>>,
    pub uploads: BTreeMap<u64, PendingUpload>,
    pub next_upload_id: u64,
    pub brownout_remaining: u32,
    pub stats: R2Stats,
}

impl SimR2 {
    fn maybe_pre_fault(&mut self, faults: &R2FaultConfig, rng: &mut DetRng) -> Result<(), String> {
        if self.brownout_remaining > 0 {
            self.brownout_remaining -= 1;
            self.stats.transient_injected += 1;
            self.stats.brownout_faults += 1;
            return Err(
                "R2 error 10001: We encountered an internal error. Please try again. (brownout)"
                    .into(),
            );
        }
        if faults.brownout_start_permille > 0 && rng.chance(faults.brownout_start_permille, 1000) {
            let (lo, hi) = faults.brownout_len_range;
            let dur = if hi > lo {
                lo + rng.gen_range((hi - lo + 1) as usize) as u32
            } else {
                lo.max(1)
            };
            self.brownout_remaining = dur.saturating_sub(1);
            self.stats.brownouts_started += 1;
            self.stats.transient_injected += 1;
            self.stats.brownout_faults += 1;
            return Err(
                "R2 error 10001: We encountered an internal error. Please try again. (brownout)"
                    .into(),
            );
        }
        if rng.chance(faults.transient_permille, 1000) {
            self.stats.transient_injected += 1;
            return Err(
                "R2 error 10001: We encountered an internal error. Please try again.".into(),
            );
        }
        if rng.chance(faults.permanent_permille, 1000) {
            self.stats.permanent_injected += 1;
            return Err("R2 simulated permanent failure".into());
        }
        Ok(())
    }

    pub fn put(
        &mut self,
        key: &str,
        data: Vec<u8>,
        faults: &R2FaultConfig,
        rng: &mut DetRng,
    ) -> Result<(), String> {
        self.maybe_pre_fault(faults, rng)?;
        self.stats.puts += 1;
        self.objects.insert(key.to_string(), data);
        if rng.chance(faults.unknown_outcome_permille, 1000) {
            self.stats.transient_injected += 1;
            return Err("R2 error 10001: response lost after commit (unknown outcome)".into());
        }
        Ok(())
    }

    pub fn get(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        rng: &mut DetRng,
    ) -> Result<Option<Vec<u8>>, String> {
        self.maybe_pre_fault(faults, rng)?;
        self.stats.gets += 1;
        Ok(self.objects.get(key).cloned())
    }

    pub fn get_range(
        &mut self,
        key: &str,
        offset: u64,
        len: u64,
        faults: &R2FaultConfig,
        rng: &mut DetRng,
    ) -> Result<Option<Vec<u8>>, String> {
        self.maybe_pre_fault(faults, rng)?;
        self.stats.gets += 1;
        Ok(self.objects.get(key).map(|bytes| {
            let start = (offset as usize).min(bytes.len());
            let end = start.saturating_add(len as usize).min(bytes.len());
            bytes[start..end].to_vec()
        }))
    }

    pub fn size(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        rng: &mut DetRng,
    ) -> Result<Option<u64>, String> {
        self.maybe_pre_fault(faults, rng)?;
        Ok(self.objects.get(key).map(|b| b.len() as u64))
    }

    pub fn delete(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        rng: &mut DetRng,
    ) -> Result<(), String> {
        self.maybe_pre_fault(faults, rng)?;
        self.stats.deletes += 1;
        self.objects.remove(key);
        Ok(())
    }

    pub fn upload_start(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        rng: &mut DetRng,
    ) -> Result<u64, String> {
        self.maybe_pre_fault(faults, rng)?;
        self.stats.uploads_started += 1;
        self.next_upload_id += 1;
        let id = self.next_upload_id;
        self.uploads.insert(
            id,
            PendingUpload {
                key: key.to_string(),
                buf: Vec::new(),
            },
        );
        Ok(id)
    }

    pub fn upload_write(
        &mut self,
        upload_id: u64,
        chunk: &[u8],
        faults: &R2FaultConfig,
        rng: &mut DetRng,
    ) -> Result<(), String> {
        self.maybe_pre_fault(faults, rng)?;
        if let Some(u) = self.uploads.get_mut(&upload_id) {
            u.buf.extend_from_slice(chunk);
            Ok(())
        } else {
            Err(format!("unknown upload id {upload_id}"))
        }
    }

    pub fn upload_complete(
        &mut self,
        upload_id: u64,
        faults: &R2FaultConfig,
        rng: &mut DetRng,
    ) -> Result<u64, String> {
        self.maybe_pre_fault(faults, rng)?;
        if let Some(u) = self.uploads.remove(&upload_id) {
            self.stats.uploads_completed += 1;
            let len = u.buf.len() as u64;
            self.objects.insert(u.key, u.buf);
            if rng.chance(faults.unknown_outcome_permille, 1000) {
                self.stats.transient_injected += 1;
                return Err(
                    "R2 error 10001: We encountered an internal error. Please try again. (upload committed)"
                        .into(),
                );
            }
            Ok(len)
        } else {
            Err(format!("unknown upload id {upload_id}"))
        }
    }

    pub fn upload_abort(
        &mut self,
        upload_id: u64,
        faults: &R2FaultConfig,
        rng: &mut DetRng,
    ) -> Result<(), String> {
        self.maybe_pre_fault(faults, rng)?;
        self.stats.uploads_aborted += 1;
        self.uploads.remove(&upload_id);
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Simulated Cloudflare Durable Object fault helpers
// ---------------------------------------------------------------------------

/// Fault-injection probabilities for simulated Cloudflare Durable Objects
/// (per 1000).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DoFaultConfig {
    /// Probability (per 1000) of injecting a DO backend error before execution.
    pub error_permille: u32,
    /// Probability (per 1000) that a mutating DO RPC commits and then drops
    /// its reply (unknown outcome).
    pub unknown_outcome_permille: u32,
}

impl Default for DoFaultConfig {
    fn default() -> Self {
        Self {
            error_permille: 20,
            unknown_outcome_permille: 25,
        }
    }
}

impl DoFaultConfig {
    pub fn none() -> Self {
        Self {
            error_permille: 0,
            unknown_outcome_permille: 0,
        }
    }

    /// Returns `Err` if a pre-execution DO backend error should be injected.
    pub fn maybe_pre_error(&self, rng: &mut DetRng) -> Result<(), String> {
        if rng.chance(self.error_permille, 1000) {
            Err("DO simulated transient failure".into())
        } else {
            Ok(())
        }
    }

    /// Returns `Err` if a post-commit reply-lost error should be injected.
    pub fn maybe_unknown_outcome(&self, op_name: &str, rng: &mut DetRng) -> Result<(), String> {
        if rng.chance(self.unknown_outcome_permille, 1000) {
            Err(format!("DO reply lost after {op_name} committed"))
        } else {
            Ok(())
        }
    }
}

// ---------------------------------------------------------------------------
// Simulated Cloudflare KV
// ---------------------------------------------------------------------------

/// Deterministic in-memory simulation of a Cloudflare Workers KV namespace
/// (key/value store with prefix listing and fault injection).
#[derive(Debug, Clone, Default)]
pub struct SimKv {
    pub entries: BTreeMap<String, Vec<u8>>,
    pub error_permille: u32,
}

impl SimKv {
    pub fn new(error_permille: u32) -> Self {
        Self {
            entries: BTreeMap::new(),
            error_permille,
        }
    }

    pub fn get(&self, key: &str, rng: &mut DetRng) -> Result<Option<Vec<u8>>, String> {
        if rng.chance(self.error_permille, 1000) {
            return Err("KV simulated transient error".into());
        }
        Ok(self.entries.get(key).cloned())
    }

    pub fn put(&mut self, key: &str, value: Vec<u8>, rng: &mut DetRng) -> Result<(), String> {
        if rng.chance(self.error_permille, 1000) {
            return Err("KV simulated transient error".into());
        }
        self.entries.insert(key.to_string(), value);
        Ok(())
    }

    pub fn delete(&mut self, key: &str, rng: &mut DetRng) -> Result<(), String> {
        if rng.chance(self.error_permille, 1000) {
            return Err("KV simulated transient error".into());
        }
        self.entries.remove(key);
        Ok(())
    }

    pub fn list(&self, prefix: &str, rng: &mut DetRng) -> Result<Vec<String>, String> {
        if rng.chance(self.error_permille, 1000) {
            return Err("KV simulated transient error".into());
        }
        Ok(self
            .entries
            .keys()
            .filter(|k| k.starts_with(prefix))
            .cloned()
            .collect())
    }
}
