//! Deterministic simulations of Cloudflare platform services (R2, KV, and
//! Durable Object fault injection) for Uatu harnesses of Cloudflare Worker
//! apps. The core `uatu` crate knows nothing about Cloudflare.
//!
//! All state uses `BTreeMap` and derives `Clone`, so a harness can keep it in
//! its [`uatu::target::Target`] and Uatu snapshots and forks it with the rest
//! of the universe.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use uatu::choices::Choices;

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
    fn maybe_pre_fault(
        &mut self,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<(), String> {
        // A config without brownouts also ends the one in progress, so a
        // harness that turns faults off sees R2 recover on the next call.
        if faults.brownout_start_permille == 0 {
            self.brownout_remaining = 0;
        }
        if self.brownout_remaining > 0 {
            self.brownout_remaining -= 1;
            self.stats.transient_injected += 1;
            self.stats.brownout_faults += 1;
            return Err(
                "R2 error 10001: We encountered an internal error. Please try again. (brownout)"
                    .into(),
            );
        }
        if faults.brownout_start_permille > 0
            && choices.chance(faults.brownout_start_permille, 1000)
        {
            let (lo, hi) = faults.brownout_len_range;
            let dur = if hi > lo {
                lo + choices.gen_range((hi - lo + 1) as usize) as u32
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
        if choices.chance(faults.transient_permille, 1000) {
            self.stats.transient_injected += 1;
            return Err(
                "R2 error 10001: We encountered an internal error. Please try again.".into(),
            );
        }
        if choices.chance(faults.permanent_permille, 1000) {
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
        choices: &mut Choices,
    ) -> Result<(), String> {
        self.maybe_pre_fault(faults, choices)?;
        self.stats.puts += 1;
        self.objects.insert(key.to_string(), data);
        if choices.chance(faults.unknown_outcome_permille, 1000) {
            self.stats.transient_injected += 1;
            return Err("R2 error 10001: response lost after commit (unknown outcome)".into());
        }
        Ok(())
    }

    pub fn get(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<Option<Vec<u8>>, String> {
        self.maybe_pre_fault(faults, choices)?;
        self.stats.gets += 1;
        Ok(self.objects.get(key).cloned())
    }

    pub fn get_range(
        &mut self,
        key: &str,
        offset: u64,
        len: u64,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<Option<Vec<u8>>, String> {
        self.maybe_pre_fault(faults, choices)?;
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
        choices: &mut Choices,
    ) -> Result<Option<u64>, String> {
        self.maybe_pre_fault(faults, choices)?;
        Ok(self.objects.get(key).map(|b| b.len() as u64))
    }

    pub fn delete(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<(), String> {
        self.maybe_pre_fault(faults, choices)?;
        self.stats.deletes += 1;
        self.objects.remove(key);
        Ok(())
    }

    pub fn upload_start(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<u64, String> {
        self.maybe_pre_fault(faults, choices)?;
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
        choices: &mut Choices,
    ) -> Result<(), String> {
        self.maybe_pre_fault(faults, choices)?;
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
        choices: &mut Choices,
    ) -> Result<u64, String> {
        self.maybe_pre_fault(faults, choices)?;
        if let Some(u) = self.uploads.remove(&upload_id) {
            self.stats.uploads_completed += 1;
            let len = u.buf.len() as u64;
            self.objects.insert(u.key, u.buf);
            if choices.chance(faults.unknown_outcome_permille, 1000) {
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
        choices: &mut Choices,
    ) -> Result<(), String> {
        self.maybe_pre_fault(faults, choices)?;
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
    pub fn maybe_pre_error(&self, choices: &mut Choices) -> Result<(), String> {
        if choices.chance(self.error_permille, 1000) {
            Err("DO simulated transient failure".into())
        } else {
            Ok(())
        }
    }

    /// Returns `Err` if a post-commit reply-lost error should be injected.
    pub fn maybe_unknown_outcome(
        &self,
        op_name: &str,
        choices: &mut Choices,
    ) -> Result<(), String> {
        if choices.chance(self.unknown_outcome_permille, 1000) {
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

    pub fn get(&self, key: &str, choices: &mut Choices) -> Result<Option<Vec<u8>>, String> {
        if choices.chance(self.error_permille, 1000) {
            return Err("KV simulated transient error".into());
        }
        Ok(self.entries.get(key).cloned())
    }

    pub fn put(&mut self, key: &str, value: Vec<u8>, choices: &mut Choices) -> Result<(), String> {
        if choices.chance(self.error_permille, 1000) {
            return Err("KV simulated transient error".into());
        }
        self.entries.insert(key.to_string(), value);
        Ok(())
    }

    pub fn delete(&mut self, key: &str, choices: &mut Choices) -> Result<(), String> {
        if choices.chance(self.error_permille, 1000) {
            return Err("KV simulated transient error".into());
        }
        self.entries.remove(key);
        Ok(())
    }

    pub fn list(&self, prefix: &str, choices: &mut Choices) -> Result<Vec<String>, String> {
        if choices.chance(self.error_permille, 1000) {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn r2_crud_range_and_multipart_roundtrip() {
        let mut r2 = SimR2::default();
        let faults = R2FaultConfig::none();
        let mut choices = Choices::from_seed(1);

        r2.put("a/b", b"hello world".to_vec(), &faults, &mut choices)
            .unwrap();
        assert_eq!(r2.size("a/b", &faults, &mut choices).unwrap(), Some(11));
        assert_eq!(
            r2.get("a/b", &faults, &mut choices).unwrap(),
            Some(b"hello world".to_vec())
        );
        assert_eq!(
            r2.get_range("a/b", 6, 5, &faults, &mut choices).unwrap(),
            Some(b"world".to_vec())
        );
        assert_eq!(
            r2.get_range("a/b", 100, 5, &faults, &mut choices).unwrap(),
            Some(Vec::new())
        );

        // Multipart upload complete.
        let id = r2.upload_start("mp/1", &faults, &mut choices).unwrap();
        r2.upload_write(id, b"part1-", &faults, &mut choices)
            .unwrap();
        r2.upload_write(id, b"part2", &faults, &mut choices)
            .unwrap();
        assert_eq!(r2.upload_complete(id, &faults, &mut choices).unwrap(), 11);
        assert_eq!(
            r2.get("mp/1", &faults, &mut choices).unwrap(),
            Some(b"part1-part2".to_vec())
        );

        // Multipart upload abort does not publish object.
        let id2 = r2
            .upload_start("mp/aborted", &faults, &mut choices)
            .unwrap();
        r2.upload_write(id2, b"draft", &faults, &mut choices)
            .unwrap();
        r2.upload_abort(id2, &faults, &mut choices).unwrap();
        assert_eq!(r2.get("mp/aborted", &faults, &mut choices).unwrap(), None);

        // Delete removes key.
        r2.delete("a/b", &faults, &mut choices).unwrap();
        assert_eq!(r2.get("a/b", &faults, &mut choices).unwrap(), None);
    }

    #[test]
    fn r2_brownout_injects_consecutive_10001_errors_then_recovers() {
        let mut r2 = SimR2::default();
        let faults = R2FaultConfig {
            transient_permille: 0,
            permanent_permille: 0,
            unknown_outcome_permille: 0,
            brownout_start_permille: 1000,
            brownout_len_range: (5, 5),
        };
        let mut choices = Choices::from_seed(42);

        // First call starts a 5-call brownout; calls 1..=5 all return 10001.
        for i in 0..5 {
            let err = r2.get("k", &faults, &mut choices).unwrap_err();
            assert!(err.contains("10001"), "call {i} err={err}");
        }
        assert_eq!(r2.stats.brownouts_started, 1);
        assert_eq!(r2.stats.brownout_faults, 5);
        assert_eq!(r2.brownout_remaining, 0);

        // With brownout_start disabled, next call succeeds immediately.
        let ok_faults = R2FaultConfig::none();
        assert_eq!(r2.get("k", &ok_faults, &mut choices).unwrap(), None);
    }

    #[test]
    fn r2_brownout_ends_when_faults_turn_off() {
        let mut r2 = SimR2::default();
        let faults = R2FaultConfig {
            brownout_start_permille: 1000,
            brownout_len_range: (5, 5),
            ..R2FaultConfig::none()
        };
        let mut choices = Choices::from_seed(42);
        r2.get("k", &faults, &mut choices).unwrap_err();
        assert_eq!(r2.brownout_remaining, 4);

        let none = R2FaultConfig::none();
        assert_eq!(r2.get("k", &none, &mut choices).unwrap(), None);
        assert_eq!(r2.brownout_remaining, 0);
        assert_eq!(r2.stats.brownout_faults, 1);
    }

    #[test]
    fn r2_upload_complete_unknown_outcome_commits_before_erroring() {
        let mut r2 = SimR2::default();
        let mut choices = Choices::from_seed(7);
        let id = r2
            .upload_start("pack/1", &R2FaultConfig::none(), &mut choices)
            .unwrap();
        r2.upload_write(id, b"PACKDATA", &R2FaultConfig::none(), &mut choices)
            .unwrap();

        let unknown_faults = R2FaultConfig {
            transient_permille: 0,
            permanent_permille: 0,
            unknown_outcome_permille: 1000,
            brownout_start_permille: 0,
            brownout_len_range: (0, 0),
        };
        let err = r2
            .upload_complete(id, &unknown_faults, &mut choices)
            .unwrap_err();
        assert!(err.contains("10001"), "{err}");
        // Object MUST already be committed in R2 despite the 10001 reply!
        assert_eq!(
            r2.objects.get("pack/1").map(Vec::as_slice),
            Some(b"PACKDATA".as_slice())
        );
        // Retrying upload_complete with the same id now sees unknown upload id.
        let retry_err = r2
            .upload_complete(id, &R2FaultConfig::none(), &mut choices)
            .unwrap_err();
        assert!(retry_err.contains("unknown upload id"), "{retry_err}");
    }

    #[test]
    fn do_faults_and_kv_operations_are_deterministic() {
        let do_cfg = DoFaultConfig::default();
        let mut choices1 = Choices::from_seed(99);
        let mut choices2 = Choices::from_seed(99);
        let seq1: Vec<bool> = (0..200)
            .map(|_| do_cfg.maybe_pre_error(&mut choices1).is_err())
            .collect();
        let seq2: Vec<bool> = (0..200)
            .map(|_| do_cfg.maybe_pre_error(&mut choices2).is_err())
            .collect();
        assert_eq!(seq1, seq2);
        assert!(seq1.iter().any(|&b| b));

        let mut kv = SimKv::new(0);
        kv.put("sub/a", b"1".to_vec(), &mut choices1).unwrap();
        kv.put("sub/b", b"2".to_vec(), &mut choices1).unwrap();
        kv.put("other/c", b"3".to_vec(), &mut choices1).unwrap();
        assert_eq!(kv.get("sub/a", &mut choices1).unwrap(), Some(b"1".to_vec()));
        assert_eq!(
            kv.list("sub/", &mut choices1).unwrap(),
            vec!["sub/a".to_string(), "sub/b".to_string()]
        );
        kv.delete("sub/a", &mut choices1).unwrap();
        assert_eq!(kv.get("sub/a", &mut choices1).unwrap(), None);

        let flaky_kv = SimKv::new(1000);
        assert!(flaky_kv.get("sub/b", &mut choices1).is_err());
    }
}
