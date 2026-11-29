//! Deterministic simulated Cloudflare R2 and Durable Object services with
//! fault injection.
//!
//! All state uses `BTreeMap` and derives `Clone` so capturing and forking a
//! full-universe snapshot is deterministic and fast.

use crate::abi::{HostReq, HostResp};
use crate::rng::DetRng;
use git_server::refs::{PushDelta, RepackSwap, RepoState};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Tunable fault-injection probabilities (all expressed as `num / 1000`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FaultConfig {
    /// Probability (per 1000) of injecting an R2 transient `10001` error.
    pub r2_transient_permille: u32,
    /// Probability (per 1000) of injecting an R2 permanent error.
    pub r2_permanent_permille: u32,
    /// Probability (per 1000) of injecting a Durable Object backend error.
    pub do_error_permille: u32,
    /// Probability (per 1000) of killing a Worker mid-operation (crash / OOM).
    pub worker_crash_permille: u32,
    /// Probability (per 1000) of advancing the virtual clock by a large jump
    /// (exercises maintenance lease expiry and deferred pack deletion).
    pub clock_jump_permille: u32,
    /// Probability (per 1000) of starving a Worker's fuel budget to trigger
    /// deterministic CPU-limit termination.
    pub fuel_kill_permille: u32,
    /// Probability (per 1000) that a mutating R2/DO write COMMITS on the
    /// backend but returns a transient network/500 error to the caller
    /// (classic distributed-systems "unknown outcome" fault).
    pub unknown_outcome_permille: u32,
}

impl Default for FaultConfig {
    fn default() -> Self {
        Self {
            r2_transient_permille: 60,
            r2_permanent_permille: 15,
            do_error_permille: 20,
            worker_crash_permille: 25,
            clock_jump_permille: 40,
            fuel_kill_permille: 10,
            unknown_outcome_permille: 25,
        }
    }
}

impl FaultConfig {
    /// Zero faults — useful for sanity checks and baseline determinism tests.
    pub fn none() -> Self {
        Self {
            r2_transient_permille: 0,
            r2_permanent_permille: 0,
            do_error_permille: 0,
            worker_crash_permille: 0,
            clock_jump_permille: 0,
            fuel_kill_permille: 0,
            unknown_outcome_permille: 0,
        }
    }
}

/// Statistics / fault events observed during execution (feeds `sometimes`
/// assertions and diagnostic traces).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ServiceStats {
    pub r2_puts: u64,
    pub r2_gets: u64,
    pub r2_deletes: u64,
    pub r2_uploads_started: u64,
    pub r2_uploads_completed: u64,
    pub r2_uploads_aborted: u64,
    pub r2_transient_injected: u64,
    pub r2_permanent_injected: u64,
    pub do_loads: u64,
    pub do_apply_push: u64,
    pub do_apply_repack: u64,
    pub do_repack_swaps_ok: u64,
    pub do_repack_swaps_raced: u64,
    pub do_leases_acquired: u64,
    pub do_leases_busy: u64,
    pub do_leases_expired_takeover: u64,
    pub do_errors_injected: u64,
}

#[derive(Debug, Clone)]
pub struct PendingUpload {
    pub key: String,
    pub buf: Vec<u8>,
}

/// Deterministic in-memory simulation of Cloudflare R2.
#[derive(Debug, Clone, Default)]
pub struct SimR2 {
    pub objects: BTreeMap<String, Vec<u8>>,
    pub uploads: BTreeMap<u64, PendingUpload>,
    pub next_upload_id: u64,
}

/// One repo's Durable Object state.
#[derive(Debug, Clone, Default)]
pub struct DoRepoEntry {
    pub state: RepoState,
    pub version: u64,
    pub lease_until_ms: i64,
    pub lease_holder: Option<String>,
}

/// Deterministic in-memory simulation of per-repo Cloudflare Durable Objects.
#[derive(Debug, Clone, Default)]
pub struct SimDurableObject {
    pub repos: BTreeMap<String, DoRepoEntry>,
}

/// Combined simulated backend state (R2 + Durable Objects + counters).
#[derive(Debug, Clone, Default)]
pub struct SimBackend {
    pub r2: SimR2,
    pub durable: SimDurableObject,
    pub stats: ServiceStats,
}

impl SimBackend {
    /// Execute a single [`HostReq`] against R2 or the Durable Object,
    /// deterministically injecting configured faults via `rng`.
    pub fn execute(&mut self, req: &HostReq, faults: &FaultConfig, rng: &mut DetRng) -> HostResp {
        match req {
            HostReq::R2Put { .. }
            | HostReq::R2Get { .. }
            | HostReq::R2GetRange { .. }
            | HostReq::R2Size { .. }
            | HostReq::R2Delete { .. }
            | HostReq::R2UploadStart { .. }
            | HostReq::R2UploadWrite { .. }
            | HostReq::R2UploadComplete { .. }
            | HostReq::R2UploadAbort { .. } => self.exec_r2(req, faults, rng),

            HostReq::DoLoad { .. }
            | HostReq::DoApplyPush { .. }
            | HostReq::DoApplyRepack { .. }
            | HostReq::DoRepackLease { .. }
            | HostReq::DoRepackUnlease { .. } => self.exec_do(req, faults, rng),
        }
    }

    fn exec_r2(&mut self, req: &HostReq, faults: &FaultConfig, rng: &mut DetRng) -> HostResp {
        if rng.chance(faults.r2_transient_permille, 1000) {
            self.stats.r2_transient_injected += 1;
            return HostResp::StorageErr(
                "R2 error 10001: We encountered an internal error. Please try again.".into(),
            );
        }
        if rng.chance(faults.r2_permanent_permille, 1000) {
            self.stats.r2_permanent_injected += 1;
            return HostResp::StorageErr("R2 simulated permanent failure".into());
        }

        match req {
            HostReq::R2Put { key, data } => {
                self.stats.r2_puts += 1;
                self.r2.objects.insert(key.clone(), data.clone());
                if rng.chance(faults.unknown_outcome_permille, 1000) {
                    self.stats.r2_transient_injected += 1;
                    return HostResp::StorageErr(
                        "R2 error 10001: response lost after commit (unknown outcome)".into(),
                    );
                }
                HostResp::OkUnit
            }
            HostReq::R2Get { key } => {
                self.stats.r2_gets += 1;
                HostResp::BytesOpt(self.r2.objects.get(key).cloned())
            }
            HostReq::R2GetRange { key, offset, len } => {
                self.stats.r2_gets += 1;
                let out = self.r2.objects.get(key).map(|bytes| {
                    let start = (*offset as usize).min(bytes.len());
                    let end = start.saturating_add(*len as usize).min(bytes.len());
                    bytes[start..end].to_vec()
                });
                HostResp::BytesOpt(out)
            }
            HostReq::R2Size { key } => {
                HostResp::U64Opt(self.r2.objects.get(key).map(|b| b.len() as u64))
            }
            HostReq::R2Delete { key } => {
                self.stats.r2_deletes += 1;
                self.r2.objects.remove(key);
                HostResp::OkUnit
            }
            HostReq::R2UploadStart { key } => {
                self.stats.r2_uploads_started += 1;
                self.r2.next_upload_id += 1;
                let id = self.r2.next_upload_id;
                self.r2.uploads.insert(
                    id,
                    PendingUpload {
                        key: key.clone(),
                        buf: Vec::new(),
                    },
                );
                HostResp::UploadId(id)
            }
            HostReq::R2UploadWrite { upload_id, chunk } => {
                if let Some(u) = self.r2.uploads.get_mut(upload_id) {
                    u.buf.extend_from_slice(chunk);
                    HostResp::OkUnit
                } else {
                    HostResp::StorageErr(format!("unknown upload id {upload_id}"))
                }
            }
            HostReq::R2UploadComplete { upload_id } => {
                if let Some(u) = self.r2.uploads.remove(upload_id) {
                    self.stats.r2_uploads_completed += 1;
                    let len = u.buf.len() as u64;
                    self.r2.objects.insert(u.key, u.buf);
                    HostResp::U64(len)
                } else {
                    HostResp::StorageErr(format!("unknown upload id {upload_id}"))
                }
            }
            HostReq::R2UploadAbort { upload_id } => {
                self.stats.r2_uploads_aborted += 1;
                self.r2.uploads.remove(upload_id);
                HostResp::OkUnit
            }
            _ => unreachable!(),
        }
    }

    fn exec_do(&mut self, req: &HostReq, faults: &FaultConfig, rng: &mut DetRng) -> HostResp {
        if rng.chance(faults.do_error_permille, 1000) {
            self.stats.do_errors_injected += 1;
            return HostResp::StateBackendErr("DO simulated transient failure".into());
        }

        match req {
            HostReq::DoLoad { repo } => {
                self.stats.do_loads += 1;
                let entry = self.durable.repos.get(repo).cloned().unwrap_or_default();
                let json =
                    serde_json::to_string(&(entry.state, entry.version, entry.lease_until_ms))
                        .expect("serialize LoadResult");
                HostResp::Json(json)
            }
            HostReq::DoApplyPush { repo, delta_json } => {
                self.stats.do_apply_push += 1;
                let delta: PushDelta = match serde_json::from_str(delta_json) {
                    Ok(d) => d,
                    Err(e) => return HostResp::StateBackendErr(format!("bad PushDelta: {e}")),
                };
                let entry = self.durable.repos.entry(repo.clone()).or_default();
                let applied = entry.state.merge_push(&delta);
                if applied.applied {
                    entry.version += 1;
                    if rng.chance(faults.unknown_outcome_permille, 1000) {
                        self.stats.do_errors_injected += 1;
                        return HostResp::StateBackendErr(
                            "DO reply lost after apply_push committed".into(),
                        );
                    }
                }
                let json = serde_json::to_string(&applied).expect("serialize PushApplied");
                HostResp::Json(json)
            }
            HostReq::DoApplyRepack { repo, swap_json } => {
                self.stats.do_apply_repack += 1;
                let swap: RepackSwap = match serde_json::from_str(swap_json) {
                    Ok(s) => s,
                    Err(e) => return HostResp::StateBackendErr(format!("bad RepackSwap: {e}")),
                };
                let entry = self.durable.repos.entry(repo.clone()).or_default();
                let ok = entry.state.merge_repack(&swap);
                if ok {
                    entry.version += 1;
                    self.stats.do_repack_swaps_ok += 1;
                    if rng.chance(faults.unknown_outcome_permille, 1000) {
                        self.stats.do_errors_injected += 1;
                        return HostResp::StateBackendErr(
                            "DO reply lost after apply_repack committed".into(),
                        );
                    }
                } else {
                    self.stats.do_repack_swaps_raced += 1;
                }
                HostResp::Bool(ok)
            }
            HostReq::DoRepackLease {
                repo,
                holder,
                now_ms,
                ttl_ms,
            } => {
                let entry = self.durable.repos.entry(repo.clone()).or_default();
                if entry.lease_until_ms > *now_ms {
                    self.stats.do_leases_busy += 1;
                    return HostResp::Bool(false);
                }
                if entry.lease_until_ms > 0 {
                    // A previous lease existed and expired!
                    self.stats.do_leases_expired_takeover += 1;
                }
                entry.lease_until_ms = now_ms.saturating_add(*ttl_ms);
                entry.lease_holder = Some(holder.clone());
                self.stats.do_leases_acquired += 1;
                HostResp::Bool(true)
            }
            HostReq::DoRepackUnlease { repo, holder } => {
                if let Some(entry) = self.durable.repos.get_mut(repo) {
                    if entry.lease_holder.as_deref() == Some(holder.as_str()) {
                        entry.lease_until_ms = 0;
                        entry.lease_holder = None;
                    }
                }
                HostResp::OkUnit
            }
            _ => unreachable!(),
        }
    }
}
