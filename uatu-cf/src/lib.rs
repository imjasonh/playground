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
    /// Probability (per 1000) that a mutating write (`put`, `put_conditional`,
    /// `upload_complete`) COMMITS to R2 and then returns a transient `10001`
    /// error (dropped reply / unknown outcome). Compare `abandoned_permille`,
    /// where the request lands after the error, or never.
    pub unknown_outcome_permille: u32,
    /// Probability (per 1000) when healthy of entering a correlated R2 brownout
    /// (consecutive transient `10001` failures that can exhaust retry budgets).
    pub brownout_start_permille: u32,
    /// Inclusive `(min, max)` number of consecutive R2 calls affected by a brownout.
    pub brownout_len_range: (u32, u32),
    /// Probability (per 1000) of flipping one bit in bytes returned by `get`,
    /// `get_with_meta`, or `get_range`.
    #[serde(default)]
    pub corrupt_bitflip_permille: u32,
    /// Probability (per 1000) of omitting an entry during `list_prefix` to
    /// exercise stale list visibility handling.
    #[serde(default)]
    pub stale_list_permille: u32,
    /// Probability (per 1000) that a mutating call (`put`, `put_conditional`,
    /// `delete`, `upload_complete`) times out on the client and leaves its
    /// request in flight. The call returns an error now, and the request is
    /// parked: it may land on a later call, or never. See
    /// [`SimR2::land_parked`].
    #[serde(default)]
    pub abandoned_permille: u32,
    /// Probability (per 1000) that a mutating call's first attempt is
    /// abandoned and a retry commits and returns success. The first attempt
    /// is parked and may land later, for example after a delete of the key.
    #[serde(default)]
    pub abandoned_retry_permille: u32,
}

impl Default for R2FaultConfig {
    fn default() -> Self {
        Self {
            transient_permille: 60,
            permanent_permille: 15,
            unknown_outcome_permille: 25,
            brownout_start_permille: 12,
            brownout_len_range: (4, 10),
            corrupt_bitflip_permille: 0,
            stale_list_permille: 0,
            abandoned_permille: 0,
            abandoned_retry_permille: 0,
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
            corrupt_bitflip_permille: 0,
            stale_list_permille: 0,
            abandoned_permille: 0,
            abandoned_retry_permille: 0,
        }
    }

    fn abandons_requests(&self) -> bool {
        self.abandoned_permille > 0 || self.abandoned_retry_permille > 0
    }
}

/// Chance (per 1000), on each R2 call, that a parked request lands.
const PARKED_LAND_PERMILLE: u32 = 200;
/// Chance (per 1000), on each R2 call, that a parked request is dropped and
/// never lands.
const PARKED_DROP_PERMILLE: u32 = 50;

/// Conditional write precondition for [`SimR2::put_conditional`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PutPrecondition {
    /// Overwrite unconditionally.
    Unconditional,
    /// Succeed only when the object does not exist (`If-None-Match: *`).
    IfNoneMatchStar,
    /// Succeed only when the object exists and its ETag matches (`If-Match`).
    IfMatch(String),
}

/// Metadata for a stored R2 object.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct R2ObjectMeta {
    pub key: String,
    pub etag: String,
    pub size: u64,
    pub last_modified_ms: i64,
}

/// Result of a conditional `PutObject` operation that reached R2.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PutCasOutcome {
    /// Object was written and assigned a fresh ETag (`200 OK`).
    Committed(R2ObjectMeta),
    /// Precondition did not match (`412 Precondition Failed`).
    PreconditionFailed { current_etag: Option<String> },
}

/// Counters for simulated R2 operations and injected faults.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct R2Stats {
    pub puts: u64,
    pub gets: u64,
    pub deletes: u64,
    pub lists: u64,
    pub cas_conflicts: u64,
    pub uploads_started: u64,
    pub uploads_completed: u64,
    pub uploads_aborted: u64,
    pub transient_injected: u64,
    pub permanent_injected: u64,
    pub brownouts_started: u64,
    pub brownout_faults: u64,
    pub bitflips_injected: u64,
    /// Requests parked by `abandoned_permille` or `abandoned_retry_permille`.
    pub abandoned_parked: u64,
    /// Parked requests that landed and changed the bucket.
    pub abandoned_landed: u64,
    /// Parked requests whose precondition failed when they landed.
    pub abandoned_precondition_failed: u64,
    /// Parked requests dropped without landing.
    pub abandoned_dropped: u64,
}

#[derive(Debug, Clone)]
pub struct PendingUpload {
    pub key: String,
    pub buf: Vec<u8>,
}

/// The mutation a parked request applies when it lands.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParkedOp {
    /// A `put`, `put_conditional`, or `upload_complete`. The precondition is
    /// checked against the bucket when the request lands.
    Put {
        data: Vec<u8>,
        precondition: PutPrecondition,
    },
    Delete,
    /// An `upload_complete`. It lands only while the upload still exists: a
    /// multipart upload completes once, so a late duplicate changes nothing.
    Complete {
        upload_id: u64,
    },
}

/// A request the client gave up on that R2 may still apply.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParkedMutation {
    pub key: String,
    pub op: ParkedOp,
    /// The time the request was sent. A landed write's `last_modified_ms` is
    /// never earlier than this.
    pub sent_ms: i64,
}

/// Deterministic in-memory simulation of Cloudflare R2 (object store +
/// ETag conditional writes + streaming multipart uploads + fault injection).
#[derive(Debug, Clone, Default)]
pub struct SimR2 {
    pub objects: BTreeMap<String, Vec<u8>>,
    pub etags: BTreeMap<String, String>,
    pub modified_at_ms: BTreeMap<String, i64>,
    pub next_etag_seq: u64,
    pub uploads: BTreeMap<u64, PendingUpload>,
    pub next_upload_id: u64,
    pub brownout_remaining: u32,
    /// Abandoned requests that have not landed yet, oldest first.
    pub parked: Vec<ParkedMutation>,
    /// The latest time any call has passed in. A request that lands during a
    /// call that passes no time lands at this time.
    pub clock_ms: i64,
    pub stats: R2Stats,
}

const ABANDONED_ERR: &str = "R2 request timed out; the server may still apply it";

fn precondition_matches(precondition: &PutPrecondition, current_etag: Option<&str>) -> bool {
    match precondition {
        PutPrecondition::Unconditional => true,
        PutPrecondition::IfNoneMatchStar => current_etag.is_none(),
        PutPrecondition::IfMatch(expected) => current_etag == Some(expected.as_str()),
    }
}

impl SimR2 {
    /// Gives each parked request a chance to land or to be dropped for good,
    /// oldest first. Every R2 call does this before it runs. A harness can
    /// also call it from its own scheduler so requests land between calls.
    ///
    /// When `faults` abandons no requests, every parked request settles as
    /// in [`SimR2::settle_parked`], so a harness that turns faults off for a
    /// quiet phase sees the bucket stop changing.
    pub fn land_parked(&mut self, now_ms: i64, faults: &R2FaultConfig, choices: &mut Choices) {
        let now_ms = self.advance_clock(now_ms);
        if self.parked.is_empty() {
            return;
        }
        if !faults.abandons_requests() {
            self.settle_parked(now_ms, choices);
            return;
        }
        for p in std::mem::take(&mut self.parked) {
            if choices.chance(PARKED_LAND_PERMILLE, 1000) {
                self.apply_parked(p, now_ms);
            } else if choices.chance(PARKED_DROP_PERMILLE, 1000) {
                self.stats.abandoned_dropped += 1;
            } else {
                self.parked.push(p);
            }
        }
    }

    /// Resolves every parked request now, oldest first: each one lands or is
    /// dropped, by one draw each. A draw of 0 drops it.
    pub fn settle_parked(&mut self, now_ms: i64, choices: &mut Choices) {
        let now_ms = self.advance_clock(now_ms);
        for p in std::mem::take(&mut self.parked) {
            if choices.chance(1, 2) {
                self.apply_parked(p, now_ms);
            } else {
                self.stats.abandoned_dropped += 1;
            }
        }
    }

    fn advance_clock(&mut self, now_ms: i64) -> i64 {
        self.clock_ms = self.clock_ms.max(now_ms);
        self.clock_ms
    }

    fn apply_parked(&mut self, p: ParkedMutation, now_ms: i64) {
        match p.op {
            ParkedOp::Delete => {
                if self.objects.contains_key(&p.key) {
                    self.remove_object(&p.key);
                    self.stats.abandoned_landed += 1;
                }
            }
            ParkedOp::Complete { upload_id } => {
                if let Some(u) = self.uploads.remove(&upload_id) {
                    self.stats.uploads_completed += 1;
                    self.record_write(&u.key, u.buf, now_ms.max(p.sent_ms));
                    self.stats.abandoned_landed += 1;
                }
            }
            ParkedOp::Put { data, precondition } => {
                let current_etag = self.current_etag(&p.key);
                if precondition_matches(&precondition, current_etag.as_deref()) {
                    self.record_write(&p.key, data, now_ms.max(p.sent_ms));
                    self.stats.abandoned_landed += 1;
                } else {
                    self.stats.abandoned_precondition_failed += 1;
                }
            }
        }
    }

    /// Parks the request when the client abandons it. Returns `Err` when the
    /// caller sees the timeout, and `Ok` when a retry goes on to run the call.
    fn maybe_abandon(
        &mut self,
        key: &str,
        op: impl FnOnce() -> ParkedOp,
        now_ms: i64,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<(), String> {
        let retried = if choices.chance(faults.abandoned_permille, 1000) {
            false
        } else if choices.chance(faults.abandoned_retry_permille, 1000) {
            true
        } else {
            return Ok(());
        };
        self.parked.push(ParkedMutation {
            key: key.to_string(),
            op: op(),
            sent_ms: now_ms,
        });
        self.stats.abandoned_parked += 1;
        if retried {
            Ok(())
        } else {
            Err(ABANDONED_ERR.into())
        }
    }

    fn current_etag(&self, key: &str) -> Option<String> {
        self.objects
            .get(key)
            .map(|bytes| self.meta_for(key, bytes).etag)
    }

    fn remove_object(&mut self, key: &str) {
        self.objects.remove(key);
        self.etags.remove(key);
        self.modified_at_ms.remove(key);
    }

    fn alloc_etag(&mut self) -> String {
        self.next_etag_seq += 1;
        format!("etag-{}", self.next_etag_seq)
    }

    fn meta_for(&self, key: &str, bytes: &[u8]) -> R2ObjectMeta {
        let etag = self
            .etags
            .get(key)
            .cloned()
            .unwrap_or_else(|| "etag-0".to_string());
        let last_modified_ms = self.modified_at_ms.get(key).copied().unwrap_or(0);
        R2ObjectMeta {
            key: key.to_string(),
            etag,
            size: bytes.len() as u64,
            last_modified_ms,
        }
    }

    fn record_write(&mut self, key: &str, data: Vec<u8>, now_ms: i64) -> R2ObjectMeta {
        let etag = self.alloc_etag();
        let size = data.len() as u64;
        self.objects.insert(key.to_string(), data);
        self.etags.insert(key.to_string(), etag.clone());
        self.modified_at_ms.insert(key.to_string(), now_ms);
        R2ObjectMeta {
            key: key.to_string(),
            etag,
            size,
            last_modified_ms: now_ms,
        }
    }

    fn maybe_corrupt_bytes(
        &mut self,
        mut bytes: Vec<u8>,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Vec<u8> {
        if faults.corrupt_bitflip_permille > 0
            && !bytes.is_empty()
            && choices.chance(faults.corrupt_bitflip_permille, 1000)
        {
            let idx = choices.gen_range(bytes.len());
            let bit = choices.gen_range(8) as u8;
            bytes[idx] ^= 1u8 << bit;
            self.stats.bitflips_injected += 1;
        }
        bytes
    }

    fn maybe_pre_fault(
        &mut self,
        now_ms: i64,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<(), String> {
        self.land_parked(now_ms, faults, choices);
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
        self.maybe_pre_fault(0, faults, choices)?;
        let op = || ParkedOp::Put {
            data: data.clone(),
            precondition: PutPrecondition::Unconditional,
        };
        self.maybe_abandon(key, op, 0, faults, choices)?;
        self.stats.puts += 1;
        self.record_write(key, data, 0);
        if choices.chance(faults.unknown_outcome_permille, 1000) {
            self.stats.transient_injected += 1;
            return Err("R2 error 10001: response lost after commit (unknown outcome)".into());
        }
        Ok(())
    }

    pub fn put_conditional(
        &mut self,
        key: &str,
        data: Vec<u8>,
        precondition: &PutPrecondition,
        now_ms: i64,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<PutCasOutcome, String> {
        self.maybe_pre_fault(now_ms, faults, choices)?;
        let op = || ParkedOp::Put {
            data: data.clone(),
            precondition: precondition.clone(),
        };
        self.maybe_abandon(key, op, now_ms, faults, choices)?;
        let current_etag = self.current_etag(key);
        if !precondition_matches(precondition, current_etag.as_deref()) {
            self.stats.cas_conflicts += 1;
            return Ok(PutCasOutcome::PreconditionFailed { current_etag });
        }
        self.stats.puts += 1;
        let meta = self.record_write(key, data, now_ms);
        if choices.chance(faults.unknown_outcome_permille, 1000) {
            self.stats.transient_injected += 1;
            return Err("R2 error 10001: response lost after CAS commit (unknown outcome)".into());
        }
        Ok(PutCasOutcome::Committed(meta))
    }

    pub fn get(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<Option<Vec<u8>>, String> {
        self.maybe_pre_fault(0, faults, choices)?;
        self.stats.gets += 1;
        Ok(self
            .objects
            .get(key)
            .cloned()
            .map(|b| self.maybe_corrupt_bytes(b, faults, choices)))
    }

    pub fn get_with_meta(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<Option<(Vec<u8>, R2ObjectMeta)>, String> {
        self.maybe_pre_fault(0, faults, choices)?;
        self.stats.gets += 1;
        let Some(raw) = self.objects.get(key).cloned() else {
            return Ok(None);
        };
        let meta = self.meta_for(key, &raw);
        let out = self.maybe_corrupt_bytes(raw, faults, choices);
        Ok(Some((out, meta)))
    }

    pub fn head(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<Option<R2ObjectMeta>, String> {
        self.maybe_pre_fault(0, faults, choices)?;
        Ok(self.objects.get(key).map(|bytes| self.meta_for(key, bytes)))
    }

    pub fn get_range(
        &mut self,
        key: &str,
        offset: u64,
        len: u64,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<Option<Vec<u8>>, String> {
        self.maybe_pre_fault(0, faults, choices)?;
        self.stats.gets += 1;
        let Some(bytes) = self.objects.get(key) else {
            return Ok(None);
        };
        let start = (offset as usize).min(bytes.len());
        let end = start.saturating_add(len as usize).min(bytes.len());
        let slice = bytes[start..end].to_vec();
        Ok(Some(self.maybe_corrupt_bytes(slice, faults, choices)))
    }

    pub fn list_prefix(
        &mut self,
        prefix: &str,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<Vec<R2ObjectMeta>, String> {
        self.maybe_pre_fault(0, faults, choices)?;
        self.stats.lists += 1;
        let mut items: Vec<R2ObjectMeta> = self
            .objects
            .iter()
            .filter(|(k, _)| k.starts_with(prefix))
            .map(|(k, v)| self.meta_for(k, v))
            .collect();
        if faults.stale_list_permille > 0 && !items.is_empty() {
            items.retain(|_| !choices.chance(faults.stale_list_permille, 1000));
            if items.len() > 1 && choices.chance(faults.stale_list_permille, 1000) {
                items.reverse();
            }
        }
        Ok(items)
    }

    pub fn size(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<Option<u64>, String> {
        self.maybe_pre_fault(0, faults, choices)?;
        Ok(self.objects.get(key).map(|b| b.len() as u64))
    }

    pub fn delete(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<(), String> {
        self.maybe_pre_fault(0, faults, choices)?;
        self.maybe_abandon(key, || ParkedOp::Delete, 0, faults, choices)?;
        self.stats.deletes += 1;
        self.remove_object(key);
        Ok(())
    }

    pub fn upload_start(
        &mut self,
        key: &str,
        faults: &R2FaultConfig,
        choices: &mut Choices,
    ) -> Result<u64, String> {
        self.maybe_pre_fault(0, faults, choices)?;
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
        self.maybe_pre_fault(0, faults, choices)?;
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
        self.maybe_pre_fault(0, faults, choices)?;
        if let Some(key) = self.uploads.get(&upload_id).map(|u| u.key.clone()) {
            let op = || ParkedOp::Complete { upload_id };
            self.maybe_abandon(&key, op, 0, faults, choices)?;
            let u = self
                .uploads
                .remove(&upload_id)
                .expect("upload checked above");
            self.stats.uploads_completed += 1;
            let len = u.buf.len() as u64;
            let now_ms = self.clock_ms;
            self.record_write(&u.key, u.buf, now_ms);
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
        self.maybe_pre_fault(0, faults, choices)?;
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
            brownout_start_permille: 1000,
            brownout_len_range: (5, 5),
            ..R2FaultConfig::none()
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
            unknown_outcome_permille: 1000,
            ..R2FaultConfig::none()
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
    fn r2_conditional_put_cas_list_and_bitflip_faults() {
        let mut r2 = SimR2::default();
        let none = R2FaultConfig::none();
        let mut choices = Choices::from_seed(17);

        // If-Match on missing object fails with 412.
        assert_eq!(
            r2.put_conditional(
                "db/refs/main.json",
                b"v0".to_vec(),
                &PutPrecondition::IfMatch("etag-1".into()),
                1000,
                &none,
                &mut choices,
            )
            .unwrap(),
            PutCasOutcome::PreconditionFailed { current_etag: None }
        );

        // If-None-Match: * creates the object.
        let meta1 = match r2
            .put_conditional(
                "db/refs/main.json",
                b"v1".to_vec(),
                &PutPrecondition::IfNoneMatchStar,
                1000,
                &none,
                &mut choices,
            )
            .unwrap()
        {
            PutCasOutcome::Committed(m) => m,
            other => panic!("expected Committed, got {other:?}"),
        };
        assert_eq!(meta1.last_modified_ms, 1000);

        // Second If-None-Match: * fails with current ETag.
        assert_eq!(
            r2.put_conditional(
                "db/refs/main.json",
                b"v2".to_vec(),
                &PutPrecondition::IfNoneMatchStar,
                1100,
                &none,
                &mut choices,
            )
            .unwrap(),
            PutCasOutcome::PreconditionFailed {
                current_etag: Some(meta1.etag.clone()),
            }
        );

        // If-Match with matching ETag updates object and advances ETag.
        let meta2 = match r2
            .put_conditional(
                "db/refs/main.json",
                b"v2".to_vec(),
                &PutPrecondition::IfMatch(meta1.etag.clone()),
                1200,
                &none,
                &mut choices,
            )
            .unwrap()
        {
            PutCasOutcome::Committed(m) => m,
            other => panic!("expected Committed, got {other:?}"),
        };
        assert_ne!(meta1.etag, meta2.etag);
        assert_eq!(
            r2.head("db/refs/main.json", &none, &mut choices).unwrap(),
            Some(meta2.clone())
        );

        // Prefix listing and stale list omission fault.
        r2.put_conditional(
            "db/refs/feat.json",
            b"f1".to_vec(),
            &PutPrecondition::Unconditional,
            1300,
            &none,
            &mut choices,
        )
        .unwrap();
        let listed = r2.list_prefix("db/refs/", &none, &mut choices).unwrap();
        assert_eq!(listed.len(), 2);
        let stale_faults = R2FaultConfig {
            stale_list_permille: 1000,
            ..R2FaultConfig::none()
        };
        assert!(r2
            .list_prefix("db/refs/", &stale_faults, &mut choices)
            .unwrap()
            .is_empty());

        // Bit-flip fault flips exactly one bit on read without mutating stored bytes.
        let flip_faults = R2FaultConfig {
            corrupt_bitflip_permille: 1000,
            ..R2FaultConfig::none()
        };
        let (corrupted, read_meta) = r2
            .get_with_meta("db/refs/main.json", &flip_faults, &mut choices)
            .unwrap()
            .unwrap();
        assert_eq!(read_meta, meta2);
        assert_ne!(corrupted, b"v2");
        assert_eq!(
            r2.get("db/refs/main.json", &none, &mut choices).unwrap(),
            Some(b"v2".to_vec())
        );
        assert_eq!(r2.stats.bitflips_injected, 1);
    }

    /// Choices that answer yes to every `chance` below certainty.
    fn yes() -> Choices {
        Choices::replay(vec![999; 16])
    }

    /// Choices that answer no to every `chance` below certainty.
    fn no() -> Choices {
        Choices::replay(Vec::new())
    }

    fn committed(outcome: PutCasOutcome) -> R2ObjectMeta {
        match outcome {
            PutCasOutcome::Committed(m) => m,
            other => panic!("expected Committed, got {other:?}"),
        }
    }

    #[test]
    fn r2_abandoned_put_lands_after_delete() {
        let mut r2 = SimR2::default();
        let faults = R2FaultConfig {
            abandoned_permille: 500,
            ..R2FaultConfig::none()
        };

        let err = r2
            .put("k", b"v1".to_vec(), &faults, &mut yes())
            .unwrap_err();
        assert!(err.contains("timed out"), "{err}");
        assert_eq!(r2.objects.get("k"), None);
        assert_eq!(r2.parked.len(), 1);

        // The client gives up on the put and deletes the key.
        r2.delete("k", &faults, &mut no()).unwrap();
        assert_eq!(r2.parked.len(), 1);

        // The abandoned put lands at the start of the next call.
        assert_eq!(
            r2.get("k", &faults, &mut yes()).unwrap(),
            Some(b"v1".to_vec())
        );
        assert!(r2.parked.is_empty());
        assert_eq!(r2.stats.abandoned_parked, 1);
        assert_eq!(r2.stats.abandoned_landed, 1);
    }

    #[test]
    fn r2_abandoned_delete_and_upload_complete_land_late() {
        let mut r2 = SimR2::default();
        let none = R2FaultConfig::none();
        let faults = R2FaultConfig {
            abandoned_permille: 500,
            ..R2FaultConfig::none()
        };

        r2.put("k", b"v1".to_vec(), &none, &mut no()).unwrap();
        r2.delete("k", &faults, &mut yes()).unwrap_err();
        r2.put("k", b"v2".to_vec(), &faults, &mut no()).unwrap();
        r2.land_parked(0, &faults, &mut yes());
        assert_eq!(r2.objects.get("k"), None);

        let id = r2.upload_start("pack", &none, &mut no()).unwrap();
        r2.upload_write(id, b"PACK", &none, &mut no()).unwrap();
        r2.upload_complete(id, &faults, &mut yes()).unwrap_err();
        assert_eq!(r2.objects.get("pack"), None);
        r2.land_parked(0, &faults, &mut yes());
        assert_eq!(
            r2.objects.get("pack").map(Vec::as_slice),
            Some(b"PACK".as_slice())
        );
    }

    #[test]
    fn r2_abandoned_upload_complete_can_be_retried_and_lands_once() {
        let mut r2 = SimR2::default();
        let none = R2FaultConfig::none();
        let faults = R2FaultConfig {
            abandoned_permille: 500,
            ..R2FaultConfig::none()
        };
        let id = r2.upload_start("pack", &none, &mut no()).unwrap();
        r2.upload_write(id, b"PACK", &none, &mut no()).unwrap();
        r2.upload_complete(id, &faults, &mut yes()).unwrap_err();

        // The upload is still open, so the client can complete it again.
        assert_eq!(r2.upload_complete(id, &faults, &mut no()).unwrap(), 4);
        r2.delete("pack", &none, &mut no()).unwrap();

        // The first request lands after the retry finished the upload.
        r2.land_parked(0, &faults, &mut yes());
        assert_eq!(r2.objects.get("pack"), None);
        assert_eq!(r2.stats.abandoned_landed, 0);
    }

    #[test]
    fn r2_retried_upload_complete_does_not_resurrect_a_deleted_object() {
        let mut r2 = SimR2::default();
        let none = R2FaultConfig::none();
        let faults = R2FaultConfig {
            abandoned_retry_permille: 500,
            ..R2FaultConfig::none()
        };
        let id = r2.upload_start("pack", &none, &mut no()).unwrap();
        r2.upload_write(id, b"PACK", &none, &mut no()).unwrap();
        r2.upload_complete(id, &faults, &mut yes()).unwrap();
        r2.delete("pack", &none, &mut no()).unwrap();
        r2.land_parked(0, &faults, &mut yes());
        assert_eq!(r2.objects.get("pack"), None);
    }

    #[test]
    fn r2_landed_write_is_never_dated_before_the_bucket_clock() {
        let mut r2 = SimR2::default();
        let faults = R2FaultConfig {
            abandoned_permille: 500,
            ..R2FaultConfig::none()
        };
        let cas = |r2: &mut SimR2, now_ms, choices: &mut Choices| {
            r2.put_conditional(
                "k",
                b"v".to_vec(),
                &PutPrecondition::Unconditional,
                now_ms,
                &faults,
                choices,
            )
        };
        cas(&mut r2, 100, &mut yes()).unwrap_err();
        cas(&mut r2, 5000, &mut no()).unwrap();
        // A call that passes no time lands the parked request.
        r2.head("k", &faults, &mut yes()).unwrap();
        assert_eq!(
            r2.head("k", &faults, &mut no())
                .unwrap()
                .unwrap()
                .last_modified_ms,
            5000
        );
    }

    #[test]
    fn r2_parked_delete_of_an_absent_key_is_not_counted_as_landed() {
        let mut r2 = SimR2::default();
        let faults = R2FaultConfig {
            abandoned_permille: 500,
            ..R2FaultConfig::none()
        };
        r2.delete("k", &faults, &mut yes()).unwrap_err();
        r2.land_parked(0, &faults, &mut yes());
        assert_eq!(r2.stats.abandoned_landed, 0);
    }

    #[test]
    fn r2_parked_if_none_match_is_checked_when_it_lands() {
        let mut r2 = SimR2::default();
        let faults = R2FaultConfig {
            abandoned_permille: 500,
            ..R2FaultConfig::none()
        };
        let create = |r2: &mut SimR2, data: &[u8], choices: &mut Choices| {
            r2.put_conditional(
                "lock",
                data.to_vec(),
                &PutPrecondition::IfNoneMatchStar,
                100,
                &faults,
                choices,
            )
        };

        // The key is absent when the first create is sent.
        create(&mut r2, b"a", &mut yes()).unwrap_err();
        let meta = committed(create(&mut r2, b"b", &mut no()).unwrap());

        r2.land_parked(200, &faults, &mut yes());
        assert!(r2.parked.is_empty());
        assert_eq!(
            r2.objects.get("lock").map(Vec::as_slice),
            Some(b"b".as_slice())
        );
        assert_eq!(r2.etags.get("lock"), Some(&meta.etag));
        assert_eq!(r2.stats.abandoned_precondition_failed, 1);
        assert_eq!(r2.stats.abandoned_landed, 0);
    }

    #[test]
    fn r2_parked_if_match_compares_the_etag_at_landing() {
        let mut r2 = SimR2::default();
        let none = R2FaultConfig::none();
        let faults = R2FaultConfig {
            abandoned_permille: 500,
            ..R2FaultConfig::none()
        };
        let put_if_match = |r2: &mut SimR2, data: &[u8], etag: &str, choices: &mut Choices| {
            r2.put_conditional(
                "ref",
                data.to_vec(),
                &PutPrecondition::IfMatch(etag.to_string()),
                100,
                &faults,
                choices,
            )
        };
        let e1 = committed(
            r2.put_conditional(
                "ref",
                b"v1".to_vec(),
                &PutPrecondition::Unconditional,
                0,
                &none,
                &mut no(),
            )
            .unwrap(),
        )
        .etag;

        // The etag matches when the request is sent, but not when it lands.
        put_if_match(&mut r2, b"stale", &e1, &mut yes()).unwrap_err();
        let e2 = committed(put_if_match(&mut r2, b"v2", &e1, &mut no()).unwrap()).etag;
        r2.land_parked(200, &faults, &mut yes());
        assert_eq!(
            r2.objects.get("ref").map(Vec::as_slice),
            Some(b"v2".as_slice())
        );
        assert_eq!(r2.stats.abandoned_precondition_failed, 1);

        // A parked request whose etag still matches at landing commits then.
        put_if_match(&mut r2, b"v3", &e2, &mut yes()).unwrap_err();
        r2.land_parked(300, &faults, &mut yes());
        assert_eq!(
            r2.objects.get("ref").map(Vec::as_slice),
            Some(b"v3".as_slice())
        );
        assert_ne!(r2.etags.get("ref"), Some(&e2));
        assert_eq!(r2.modified_at_ms.get("ref"), Some(&300));
        assert_eq!(r2.stats.abandoned_landed, 1);
    }

    #[test]
    fn r2_abandoned_retry_acks_and_first_attempt_lands_later() {
        let mut r2 = SimR2::default();
        let faults = R2FaultConfig {
            abandoned_retry_permille: 500,
            ..R2FaultConfig::none()
        };

        r2.put("k", b"v1".to_vec(), &faults, &mut yes()).unwrap();
        assert_eq!(
            r2.objects.get("k").map(Vec::as_slice),
            Some(b"v1".as_slice())
        );
        assert_eq!(r2.parked.len(), 1);

        r2.delete("k", &faults, &mut no()).unwrap();
        assert_eq!(r2.objects.get("k"), None);

        r2.land_parked(0, &faults, &mut yes());
        assert_eq!(
            r2.objects.get("k").map(Vec::as_slice),
            Some(b"v1".as_slice())
        );
    }

    #[test]
    fn r2_parked_requests_can_be_dropped() {
        let mut r2 = SimR2::default();
        let faults = R2FaultConfig {
            abandoned_permille: 1000,
            ..R2FaultConfig::none()
        };
        r2.put("k", b"v1".to_vec(), &faults, &mut no()).unwrap_err();
        // No landing, then a drop.
        r2.land_parked(0, &faults, &mut Choices::replay(vec![0, 999]));
        assert!(r2.parked.is_empty());
        assert_eq!(r2.objects.get("k"), None);
        assert_eq!(r2.stats.abandoned_dropped, 1);
    }

    #[test]
    fn r2_abandoned_requests_are_deterministic() {
        let faults = R2FaultConfig {
            abandoned_permille: 200,
            abandoned_retry_permille: 200,
            ..R2FaultConfig::default()
        };
        let run = |seed: u64| {
            let mut r2 = SimR2::default();
            let mut choices = Choices::from_seed(seed);
            for i in 0..300u32 {
                let key = format!("k{}", i % 5);
                let _ = match i % 3 {
                    0 => r2.put(&key, i.to_le_bytes().to_vec(), &faults, &mut choices),
                    1 => r2.delete(&key, &faults, &mut choices),
                    _ => r2
                        .put_conditional(
                            &key,
                            i.to_le_bytes().to_vec(),
                            &PutPrecondition::IfNoneMatchStar,
                            i64::from(i),
                            &faults,
                            &mut choices,
                        )
                        .map(|_| ()),
                };
            }
            (
                r2.objects,
                r2.parked,
                format!("{:?}", r2.stats),
                choices.record().to_vec(),
                (r2.stats.abandoned_parked, r2.stats.abandoned_landed),
            )
        };
        let a = run(5);
        assert_eq!(a, run(5));
        let (parked, landed) = a.4;
        assert!(parked > 0 && landed > 0, "parked={parked} landed={landed}");
    }

    #[test]
    fn r2_parked_requests_settle_when_faults_turn_off() {
        let mut r2 = SimR2::default();
        let faults = R2FaultConfig {
            abandoned_permille: 1000,
            ..R2FaultConfig::none()
        };
        let mut choices = Choices::from_seed(3);
        for i in 0..8u8 {
            r2.put(&format!("k{i}"), vec![i], &faults, &mut no())
                .unwrap_err();
        }
        assert_eq!(r2.parked.len(), 8);

        let none = R2FaultConfig::none();
        r2.list_prefix("k", &none, &mut choices).unwrap();
        assert!(r2.parked.is_empty());
        assert_eq!(r2.stats.abandoned_landed + r2.stats.abandoned_dropped, 8);
        assert_eq!(r2.objects.len() as u64, r2.stats.abandoned_landed);

        // A quiet phase makes no more draws for parked requests.
        let before = choices.len();
        r2.get("k0", &none, &mut choices).unwrap();
        assert_eq!(choices.len(), before);
    }

    #[test]
    fn r2_settle_parked_resolves_everything() {
        let mut r2 = SimR2::default();
        let faults = R2FaultConfig {
            abandoned_permille: 1000,
            ..R2FaultConfig::none()
        };
        r2.put("a", b"1".to_vec(), &faults, &mut no()).unwrap_err();
        r2.put("b", b"2".to_vec(), &faults, &mut no()).unwrap_err();
        r2.settle_parked(0, &mut Choices::replay(vec![1, 0]));
        assert!(r2.parked.is_empty());
        assert_eq!(
            r2.objects.get("a").map(Vec::as_slice),
            Some(b"1".as_slice())
        );
        assert_eq!(r2.objects.get("b"), None);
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
