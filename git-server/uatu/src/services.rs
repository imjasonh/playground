//! `git-server` simulated backend composing `uatu-cf`'s reusable
//! Cloudflare R2 and Durable Object fault helpers with `git-server`'s
//! `RepoState` Durable Object logic.

use crate::protocol::{HostReq, HostResp};
use git_server::refs::{PushDelta, RepackSwap, RepoState};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use uatu::choices::Choices;
use uatu_cf::{DoFaultConfig, R2FaultConfig, SimR2};

/// Combined R2 + Durable Object fault configuration for `git-server`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct FaultConfig {
    pub r2: R2FaultConfig,
    pub durable: DoFaultConfig,
}

impl FaultConfig {
    /// Zero backend faults.
    pub fn none() -> Self {
        Self {
            r2: R2FaultConfig::none(),
            durable: DoFaultConfig::none(),
        }
    }
}

/// Durable Object counters specific to `git-server` (R2 counters live in
/// `SimR2::stats`).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct DoStats {
    pub loads: u64,
    pub apply_push: u64,
    pub apply_repack: u64,
    pub repack_swaps_ok: u64,
    pub repack_swaps_raced: u64,
    pub leases_acquired: u64,
    pub leases_busy: u64,
    pub leases_expired_takeover: u64,
    pub errors_injected: u64,
    /// Applied pushes whose objects went in the state document.
    pub inline_pushes: u64,
    /// Applied pushes whose objects went to R2.
    pub r2_pushes: u64,
    /// Pushes refused because their inline objects didn't fit the budget.
    pub inline_refused: u64,
    /// Repack swaps that consumed inline packs.
    pub inline_flushed: u64,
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

/// Combined simulated backend state (reusable `uatu_cf::SimR2` +
/// `git-server` Durable Object state).
#[derive(Debug, Clone, Default)]
pub struct SimBackend {
    pub r2: SimR2,
    pub durable: SimDurableObject,
    pub do_stats: DoStats,
}

impl SimBackend {
    /// Execute a single [`HostReq`] against R2 or the Durable Object,
    /// deterministically injecting configured faults via `choices`.
    pub fn execute(
        &mut self,
        req: &HostReq,
        faults: &FaultConfig,
        choices: &mut Choices,
    ) -> HostResp {
        match req {
            HostReq::R2Put { key, data } => {
                match self.r2.put(key, data.clone(), &faults.r2, choices) {
                    Ok(()) => HostResp::OkUnit,
                    Err(e) => HostResp::StorageErr(e),
                }
            }
            HostReq::R2Get { key } => match self.r2.get(key, &faults.r2, choices) {
                Ok(b) => HostResp::BytesOpt(b),
                Err(e) => HostResp::StorageErr(e),
            },
            HostReq::R2GetRange { key, offset, len } => {
                match self.r2.get_range(key, *offset, *len, &faults.r2, choices) {
                    Ok(b) => HostResp::BytesOpt(b),
                    Err(e) => HostResp::StorageErr(e),
                }
            }
            HostReq::R2Size { key } => match self.r2.size(key, &faults.r2, choices) {
                Ok(n) => HostResp::U64Opt(n),
                Err(e) => HostResp::StorageErr(e),
            },
            HostReq::R2Delete { key } => match self.r2.delete(key, &faults.r2, choices) {
                Ok(()) => HostResp::OkUnit,
                Err(e) => HostResp::StorageErr(e),
            },
            HostReq::R2UploadStart { key } => {
                match self.r2.upload_start(key, &faults.r2, choices) {
                    Ok(id) => HostResp::UploadId(id),
                    Err(e) => HostResp::StorageErr(e),
                }
            }
            HostReq::R2UploadWrite { upload_id, chunk } => {
                match self.r2.upload_write(*upload_id, chunk, &faults.r2, choices) {
                    Ok(()) => HostResp::OkUnit,
                    Err(e) => HostResp::StorageErr(e),
                }
            }
            HostReq::R2UploadComplete { upload_id } => {
                match self.r2.upload_complete(*upload_id, &faults.r2, choices) {
                    Ok(n) => HostResp::U64(n),
                    Err(e) => HostResp::StorageErr(e),
                }
            }
            HostReq::R2UploadAbort { upload_id } => {
                match self.r2.upload_abort(*upload_id, &faults.r2, choices) {
                    Ok(()) => HostResp::OkUnit,
                    Err(e) => HostResp::StorageErr(e),
                }
            }

            HostReq::DoLoad { .. }
            | HostReq::DoApplyPush { .. }
            | HostReq::DoApplyRepack { .. }
            | HostReq::DoRepackLease { .. }
            | HostReq::DoRepackUnlease { .. } => self.exec_do(req, &faults.durable, choices),
        }
    }

    fn exec_do(
        &mut self,
        req: &HostReq,
        faults: &DoFaultConfig,
        choices: &mut Choices,
    ) -> HostResp {
        if let Err(e) = faults.maybe_pre_error(choices) {
            self.do_stats.errors_injected += 1;
            return HostResp::StateBackendErr(e);
        }

        match req {
            HostReq::DoLoad { repo } => {
                self.do_stats.loads += 1;
                let entry = self.durable.repos.get(repo).cloned().unwrap_or_default();
                let json =
                    serde_json::to_string(&(entry.state, entry.version, entry.lease_until_ms))
                        .expect("serialize LoadResult");
                HostResp::Json(json)
            }
            HostReq::DoApplyPush { repo, delta_json } => {
                self.do_stats.apply_push += 1;
                let delta: PushDelta = match serde_json::from_str(delta_json) {
                    Ok(d) => d,
                    Err(e) => return HostResp::StateBackendErr(format!("bad PushDelta: {e}")),
                };
                let entry = self.durable.repos.entry(repo.clone()).or_default();
                let applied = entry.state.merge_push(&delta);
                if applied.inline_refused {
                    self.do_stats.inline_refused += 1;
                }
                if applied.applied {
                    match (&delta.inline, &delta.new_pack) {
                        (Some(_), _) => self.do_stats.inline_pushes += 1,
                        (None, Some(_)) => self.do_stats.r2_pushes += 1,
                        (None, None) => {}
                    }
                    entry.version += 1;
                    if let Err(e) = faults.maybe_unknown_outcome("apply_push", choices) {
                        self.do_stats.errors_injected += 1;
                        return HostResp::StateBackendErr(e);
                    }
                }
                let json = serde_json::to_string(&applied).expect("serialize PushApplied");
                HostResp::Json(json)
            }
            HostReq::DoApplyRepack { repo, swap_json } => {
                self.do_stats.apply_repack += 1;
                let swap: RepackSwap = match serde_json::from_str(swap_json) {
                    Ok(s) => s,
                    Err(e) => return HostResp::StateBackendErr(format!("bad RepackSwap: {e}")),
                };
                let entry = self.durable.repos.entry(repo.clone()).or_default();
                let consumes_inline = swap
                    .remove_packs
                    .iter()
                    .any(|id| entry.state.inline.contains_key(id));
                let ok = entry.state.merge_repack(&swap);
                if ok && consumes_inline {
                    self.do_stats.inline_flushed += 1;
                }
                if ok {
                    entry.version += 1;
                    self.do_stats.repack_swaps_ok += 1;
                    if let Err(e) = faults.maybe_unknown_outcome("apply_repack", choices) {
                        self.do_stats.errors_injected += 1;
                        return HostResp::StateBackendErr(e);
                    }
                } else {
                    self.do_stats.repack_swaps_raced += 1;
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
                    self.do_stats.leases_busy += 1;
                    return HostResp::Bool(false);
                }
                if entry.lease_until_ms > 0 {
                    self.do_stats.leases_expired_takeover += 1;
                }
                entry.lease_until_ms = now_ms.saturating_add(*ttl_ms);
                entry.lease_holder = Some(holder.clone());
                self.do_stats.leases_acquired += 1;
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
