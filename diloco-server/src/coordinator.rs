//! Pure-Rust `RunCoordinator` state machine for live crowdsourced DiLoCo +
//! Tier 2 online `autoresearch` canary experiments.
//!
//! Kept free of `wasm32`-only dependencies so every lease, stale-expiration,
//! 90/10 routing, aggregation trigger, and canary ratchet transition is
//! covered by native `cargo test` unit tests.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::aggregator::{DeltaRef, WsdSchedule, MAX_STALENESS_TAU};
use crate::config::{ModelConfig, RecipeConfig};

/// Stale lease expiration timeout (5 minutes).
pub const LEASE_TIMEOUT_MS: u64 = 5 * 60 * 1000;
/// Timeout after which an in-flight outer aggregation lock expires (2 minutes).
pub const AGGREGATION_LOCK_TIMEOUT_MS: u64 = 2 * 60 * 1000;
/// Outer aggregation target quorum for `main` branch (`K = 16`).
pub const MAIN_AGGREGATION_K: usize = 16;
/// Outer aggregation target quorum for `canary` branch (`K = 4`).
pub const CANARY_AGGREGATION_K: usize = 4;
/// Minimum Decoupled DiLoCo quorum for `main` before the adaptive grace window starts.
pub const MAIN_MIN_QUORUM: usize = 4;
/// Minimum Decoupled DiLoCo quorum for `canary` before the adaptive grace window starts.
pub const CANARY_MIN_QUORUM: usize = 2;
/// Default adaptive grace window (15 seconds) once `min_quorum` is met.
pub const DEFAULT_GRACE_WINDOW_MS: u64 = 15_000;
/// Lower bound for adaptive grace window (5 seconds).
pub const MIN_GRACE_WINDOW_MS: u64 = 5_000;
/// Upper bound for adaptive grace window (45 seconds).
pub const MAX_GRACE_WINDOW_MS: u64 = 45_000;
/// Default canary traffic share (10%).
pub const CANARY_TRAFFIC_PERCENT: u64 = 10;
/// Default statistical noise margin (bpb drop per Mtok) required to promote a canary.
pub const DEFAULT_NOISE_MARGIN_BPB_PER_MTOK: f64 = 0.0005;

fn default_min_quorum() -> usize {
    1
}

fn default_grace_window_ms() -> u64 {
    DEFAULT_GRACE_WINDOW_MS
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BranchTrack {
    Main,
    Canary,
}

impl BranchTrack {
    pub fn as_str(&self) -> &'static str {
        match self {
            BranchTrack::Main => "main",
            BranchTrack::Canary => "canary",
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TrackState {
    pub track: BranchTrack,
    pub step: u32,
    pub recipe: RecipeConfig,
    pub patch_r2_key: Option<String>,
    pub momentum_r2_key: Option<String>,
    pub pending_deltas: Vec<DeltaRef>,
    #[serde(default)]
    pub aggregating_since_ms: Option<u64>,
    #[serde(default = "default_min_quorum")]
    pub min_quorum: usize,
    #[serde(default)]
    pub quorum_reached_at_ms: Option<u64>,
    #[serde(default = "default_grace_window_ms")]
    pub grace_window_ms: u64,
    #[serde(default)]
    pub last_commit_at_ms: Option<u64>,
    pub total_tokens: u64,
    pub latest_val_bpb: f32,
    pub k_quorum: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ActiveLease {
    pub lease_id: String,
    pub worker_id: String,
    pub track: BranchTrack,
    pub base_step: u32,
    pub shard_id: u32,
    pub shard_r2_key: String,
    pub delta_r2_key: String,
    pub issued_at_ms: u64,
    pub expires_at_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeaseRequest {
    pub worker_id: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeaseResponse {
    pub lease_id: String,
    pub track: BranchTrack,
    pub base_step: u32,
    pub shard_id: u32,
    pub base_url: String,
    pub patch_url: Option<String>,
    pub shard_url: String,
    pub val_url: String,
    pub delta_upload_url: String,
    pub recipe: RecipeConfig,
    pub expires_at_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CommitRequest {
    pub lease_id: String,
    pub tokens_processed: u64,
    pub val_bpb_before: f32,
    pub val_bpb_after: f32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AggregateTrigger {
    pub track: BranchTrack,
    pub current_step: u32,
    pub outer_lr: f32,
    pub outer_momentum: f32,
    pub prev_patch_key: Option<String>,
    pub prev_momentum_key: Option<String>,
    pub deltas: Vec<DeltaRef>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ContributorStats {
    pub worker_id: String,
    pub rounds_committed: u64,
    pub tokens_processed: u64,
    pub last_seen_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeaderboardEntry {
    pub rank: usize,
    pub worker_id: String,
    pub rounds_committed: u64,
    pub tokens_processed: u64,
    pub share_pct: f64,
    pub last_seen_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CommitResponse {
    pub accepted: bool,
    pub track: BranchTrack,
    pub pending_count: usize,
    pub min_quorum: usize,
    pub k_quorum: usize,
    pub grace_window_ms: u64,
    pub trigger: Option<AggregateTrigger>,
    pub contributor: Option<LeaderboardEntry>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CanaryExperiment {
    pub experiment_id: String,
    pub mutation_summary: String,
    pub started_at_ms: u64,
    pub main_start_tokens: u64,
    pub main_start_val_bpb: f32,
    pub canary_start_tokens: u64,
    pub canary_start_val_bpb: f32,
    pub recipe: RecipeConfig,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ExperimentOutcome {
    Promoted,
    Reverted,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RecipeCommitLogEntry {
    pub experiment_id: String,
    pub resolved_at_ms: u64,
    pub outcome: ExperimentOutcome,
    pub mutation_summary: String,
    pub main_efficiency: f64,
    pub canary_efficiency: f64,
    pub recipe: RecipeConfig,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TelemetryPoint {
    pub timestamp_ms: u64,
    pub track: BranchTrack,
    pub step: u32,
    pub total_tokens: u64,
    pub val_bpb: f32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MilestoneCheckpoint {
    pub tag: String,
    pub step: u32,
    pub total_tokens: u64,
    pub val_bpb: f32,
    pub patch_r2_key: String,
    pub created_at_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CanaryComparison {
    pub experiment_id: String,
    pub mutation_summary: String,
    pub main_tokens_window: u64,
    pub canary_tokens_window: u64,
    pub main_efficiency: f64,
    pub canary_efficiency: f64,
    pub ready_to_resolve: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum CronAction {
    StartedCanary(CanaryExperiment),
    ResolvedCanary(RecipeCommitLogEntry),
    WaitingForTokens {
        experiment_id: String,
        canary_tokens_window: u64,
        required_tokens: u64,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MetricsSnapshot {
    pub model_version: String,
    pub param_count: usize,
    pub main_step: u32,
    pub main_tokens: u64,
    pub main_val_bpb: f32,
    pub main_patch_r2_key: Option<String>,
    pub main_pending_deltas: usize,
    pub main_min_quorum: usize,
    pub main_k_quorum: usize,
    pub main_grace_window_ms: u64,
    pub main_recipe: RecipeConfig,
    pub active_nodes: usize,
    pub total_contributors: usize,
    pub leaderboard: Vec<LeaderboardEntry>,
    pub me: Option<LeaderboardEntry>,
    pub canary: Option<CanaryComparison>,
    pub telemetry: Vec<TelemetryPoint>,
    pub recipe_log: Vec<RecipeCommitLogEntry>,
    pub milestones: Vec<MilestoneCheckpoint>,
}

/// Serializable state persisted inside `RunCoordinatorDo` Durable Object storage.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoordinatorState {
    pub model_config: ModelConfig,
    pub wsd: WsdSchedule,
    pub main: TrackState,
    pub canary: TrackState,
    pub active_canary: Option<CanaryExperiment>,
    pub leases: BTreeMap<String, ActiveLease>,
    #[serde(default)]
    pub contributors: BTreeMap<String, ContributorStats>,
    pub next_lease_seq: u64,
    pub next_shard_id: u32,
    pub next_experiment_seq: u32,
    pub total_shards: u32,
    pub eval_window_tokens: u64,
    pub noise_margin_bpb_per_mtok: f64,
    pub telemetry: Vec<TelemetryPoint>,
    pub recipe_log: Vec<RecipeCommitLogEntry>,
    pub milestones: Vec<MilestoneCheckpoint>,
}

impl CoordinatorState {
    pub fn new(model_config: ModelConfig) -> Self {
        let is_tiny = model_config.version.starts_with("tiny");
        let baseline = RecipeConfig::default_for_model(&model_config);
        let initial_bpb = (model_config.vocab_size as f32).log2();
        let version = model_config.version.clone();
        Self {
            model_config,
            wsd: WsdSchedule::default(),
            main: TrackState {
                track: BranchTrack::Main,
                step: 0,
                recipe: baseline.clone(),
                patch_r2_key: None,
                momentum_r2_key: None,
                pending_deltas: Vec::new(),
                aggregating_since_ms: None,
                min_quorum: if is_tiny { 2 } else { MAIN_MIN_QUORUM },
                quorum_reached_at_ms: None,
                grace_window_ms: DEFAULT_GRACE_WINDOW_MS,
                last_commit_at_ms: None,
                total_tokens: 0,
                latest_val_bpb: initial_bpb,
                k_quorum: if is_tiny { 4 } else { MAIN_AGGREGATION_K },
            },
            canary: TrackState {
                track: BranchTrack::Canary,
                step: 0,
                recipe: baseline,
                patch_r2_key: None,
                momentum_r2_key: None,
                pending_deltas: Vec::new(),
                aggregating_since_ms: None,
                min_quorum: if is_tiny { 1 } else { CANARY_MIN_QUORUM },
                quorum_reached_at_ms: None,
                grace_window_ms: DEFAULT_GRACE_WINDOW_MS,
                last_commit_at_ms: None,
                total_tokens: 0,
                latest_val_bpb: initial_bpb,
                k_quorum: if is_tiny { 2 } else { CANARY_AGGREGATION_K },
            },
            active_canary: None,
            leases: BTreeMap::new(),
            contributors: BTreeMap::new(),
            next_lease_seq: 1,
            next_shard_id: 0,
            next_experiment_seq: 1,
            total_shards: 5_000,
            eval_window_tokens: if is_tiny { 256_000 } else { 20_000_000 },
            noise_margin_bpb_per_mtok: DEFAULT_NOISE_MARGIN_BPB_PER_MTOK,
            telemetry: vec![TelemetryPoint {
                timestamp_ms: 0,
                track: BranchTrack::Main,
                step: 0,
                total_tokens: 0,
                val_bpb: initial_bpb,
            }],
            recipe_log: Vec::new(),
            milestones: vec![MilestoneCheckpoint {
                tag: format!("{version}.0"),
                step: 0,
                total_tokens: 0,
                val_bpb: initial_bpb,
                patch_r2_key: format!("models/base_{version}.bin"),
                created_at_ms: 0,
            }],
        }
    }

    /// Expire leases past their 5-minute TTL.
    pub fn expire_stale_leases(&mut self, now_ms: u64) -> usize {
        let before = self.leases.len();
        self.leases.retain(|_, lease| lease.expires_at_ms > now_ms);
        before - self.leases.len()
    }

    /// Issue a new work lease, splitting 90% `main` / 10% `canary` while an
    /// online `autoresearch` canary experiment is active.
    pub fn issue_lease(&mut self, now_ms: u64, req: &LeaseRequest) -> LeaseResponse {
        self.expire_stale_leases(now_ms);

        let seq = self.next_lease_seq;
        self.next_lease_seq += 1;

        let track = if self.active_canary.is_some() && (seq % 100) < CANARY_TRAFFIC_PERCENT {
            BranchTrack::Canary
        } else {
            BranchTrack::Main
        };

        let shard_id = self.allocate_shard(track);
        let version = self.model_config.version.clone();
        let shard_r2_key = format!("shards/{version}/fw_{shard_id:05}.bin");
        let lease_id = format!("lease-{seq:08}");
        let delta_r2_key = format!("deltas/{}/{version}/{lease_id}.bin", track.as_str());

        let track_state = self.track_state(track);
        let base_step = track_state.step;
        let patch_url = track_state
            .patch_r2_key
            .as_ref()
            .map(|k| format!("/v1/artifacts/{k}"));
        let recipe = track_state.recipe.clone();
        let expires_at_ms = now_ms + LEASE_TIMEOUT_MS;

        self.leases.insert(
            lease_id.clone(),
            ActiveLease {
                lease_id: lease_id.clone(),
                worker_id: req.worker_id.clone(),
                track,
                base_step,
                shard_id,
                shard_r2_key: shard_r2_key.clone(),
                delta_r2_key,
                issued_at_ms: now_ms,
                expires_at_ms,
            },
        );

        LeaseResponse {
            lease_id: lease_id.clone(),
            track,
            base_step,
            shard_id,
            base_url: format!("/v1/artifacts/models/base_{version}.bin"),
            patch_url,
            shard_url: format!("/v1/artifacts/{shard_r2_key}"),
            val_url: format!("/v1/artifacts/shards/{version}/val.bin"),
            delta_upload_url: format!("/v1/deltas/{lease_id}"),
            recipe,
            expires_at_ms,
        }
    }

    /// Look up an active lease (used by `PUT /v1/deltas/:lease_id` before
    /// streaming the contributor's `int8` payload into R2).
    pub fn get_active_lease(&self, lease_id: &str, now_ms: u64) -> Option<&ActiveLease> {
        self.leases
            .get(lease_id)
            .filter(|lease| lease.expires_at_ms > now_ms)
    }

    /// Commit a contributor's uploaded delta and check whether the track has
    /// reached its quorum `K` (`16` for `main`, `4` for `canary`).
    pub fn commit_delta(
        &mut self,
        now_ms: u64,
        req: &CommitRequest,
    ) -> Result<CommitResponse, String> {
        self.expire_stale_leases(now_ms);
        let lease = self
            .leases
            .remove(&req.lease_id)
            .ok_or_else(|| format!("unknown or expired lease: {}", req.lease_id))?;

        let worker_id = lease.worker_id.clone();
        let track_state = self.track_state_mut(lease.track);
        let tau = track_state.step.saturating_sub(lease.base_step);
        if tau > MAX_STALENESS_TAU {
            let pending_count = track_state.pending_deltas.len();
            let min_quorum = track_state.min_quorum;
            let k_quorum = track_state.k_quorum;
            let grace_window_ms = track_state.grace_window_ms;
            let contributor = self.contributor_entry(&worker_id);
            return Ok(CommitResponse {
                accepted: false,
                track: lease.track,
                pending_count,
                min_quorum,
                k_quorum,
                grace_window_ms,
                trigger: None,
                contributor,
            });
        }

        // Adapt grace window from observed inter-arrival cadence (EMA of 2x inter-arrival).
        if let Some(prev_ms) = track_state.last_commit_at_ms {
            let dt = now_ms.saturating_sub(prev_ms);
            if dt > 0 {
                let target = dt
                    .saturating_mul(2)
                    .clamp(MIN_GRACE_WINDOW_MS, MAX_GRACE_WINDOW_MS);
                track_state.grace_window_ms = ((track_state.grace_window_ms * 3) + target) / 4;
            }
        }
        track_state.last_commit_at_ms = Some(now_ms);

        // Server-enforced per-round token ceiling so clients cannot inflate leaderboard scores.
        let max_round_tokens = (track_state.recipe.inner_steps as u64).max(1) * 512 * 8;
        let credited_tokens = req.tokens_processed.clamp(1, max_round_tokens);

        track_state.total_tokens = track_state.total_tokens.saturating_add(credited_tokens);
        if req.val_bpb_after.is_finite() && req.val_bpb_after > 0.0 {
            // Smooth noisy single-shard reports with an EMA.
            track_state.latest_val_bpb = 0.8 * track_state.latest_val_bpb + 0.2 * req.val_bpb_after;
        }
        track_state.pending_deltas.push(DeltaRef {
            lease_id: lease.lease_id,
            r2_key: lease.delta_r2_key,
            base_step: lease.base_step,
            tokens_processed: credited_tokens,
        });

        let pending_count = track_state.pending_deltas.len();
        let min_quorum = track_state.min_quorum;
        let k_quorum = track_state.k_quorum;
        let grace_window_ms = track_state.grace_window_ms;

        if pending_count >= min_quorum && track_state.quorum_reached_at_ms.is_none() {
            track_state.quorum_reached_at_ms = Some(now_ms);
        }

        let trigger = Self::maybe_trigger_track(track_state, now_ms);

        // Credit the anonymous contributor server-side inside DO state.
        let entry = self
            .contributors
            .entry(worker_id.clone())
            .or_insert_with(|| ContributorStats {
                worker_id: worker_id.clone(),
                rounds_committed: 0,
                tokens_processed: 0,
                last_seen_ms: now_ms,
            });
        entry.rounds_committed = entry.rounds_committed.saturating_add(1);
        entry.tokens_processed = entry.tokens_processed.saturating_add(credited_tokens);
        entry.last_seen_ms = now_ms;

        let contributor = self.contributor_entry(&worker_id);

        Ok(CommitResponse {
            accepted: true,
            track: lease.track,
            pending_count,
            min_quorum,
            k_quorum,
            grace_window_ms,
            trigger,
            contributor,
        })
    }

    /// Check both tracks for elapsed Decoupled DiLoCo adaptive grace windows so
    /// stragglers or low traffic never stall outer progress.
    pub fn check_grace_windows(&mut self, now_ms: u64) -> Vec<AggregateTrigger> {
        let mut triggers = Vec::new();
        if let Some(t) = Self::maybe_trigger_track(&mut self.main, now_ms) {
            triggers.push(t);
        }
        if let Some(t) = Self::maybe_trigger_track(&mut self.canary, now_ms) {
            triggers.push(t);
        }
        triggers
    }

    fn maybe_trigger_track(track_state: &mut TrackState, now_ms: u64) -> Option<AggregateTrigger> {
        let lock_active = track_state
            .aggregating_since_ms
            .is_some_and(|ts| now_ms.saturating_sub(ts) < AGGREGATION_LOCK_TIMEOUT_MS);
        if lock_active {
            return None;
        }
        let pending = track_state.pending_deltas.len();
        let full_quorum = pending >= track_state.k_quorum;
        let grace_elapsed = pending >= track_state.min_quorum
            && track_state
                .quorum_reached_at_ms
                .is_some_and(|t0| now_ms.saturating_sub(t0) >= track_state.grace_window_ms);

        if full_quorum || grace_elapsed {
            track_state.aggregating_since_ms = Some(now_ms);
            Some(AggregateTrigger {
                track: track_state.track,
                current_step: track_state.step,
                outer_lr: track_state.recipe.outer_lr,
                outer_momentum: track_state.recipe.outer_momentum,
                prev_patch_key: track_state.patch_r2_key.clone(),
                prev_momentum_key: track_state.momentum_r2_key.clone(),
                deltas: track_state.pending_deltas.clone(),
            })
        } else {
            None
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompleteAggregationRequest {
    pub track: BranchTrack,
    pub new_step: u32,
    pub patch_r2_key: String,
    pub momentum_r2_key: String,
    #[serde(default)]
    pub consumed_lease_ids: Vec<String>,
    pub eval_val_bpb: Option<f32>,
}

impl CoordinatorState {
    /// Record completion of a chunked outer aggregation step, draining only the
    /// exact `consumed_lease_ids` that were included so concurrently committed
    /// deltas are preserved for the next round.
    pub fn complete_aggregation(&mut self, now_ms: u64, req: CompleteAggregationRequest) {
        let track_state = self.track_state_mut(req.track);
        track_state.step = req.new_step;
        track_state.patch_r2_key = Some(req.patch_r2_key.clone());
        track_state.momentum_r2_key = Some(req.momentum_r2_key);
        track_state.aggregating_since_ms = None;
        if req.consumed_lease_ids.is_empty() {
            track_state.pending_deltas.clear();
        } else {
            track_state
                .pending_deltas
                .retain(|d| !req.consumed_lease_ids.iter().any(|id| id == &d.lease_id));
        }
        track_state.quorum_reached_at_ms =
            if track_state.pending_deltas.len() >= track_state.min_quorum {
                Some(now_ms)
            } else {
                None
            };
        if let Some(bpb) = req.eval_val_bpb {
            if bpb.is_finite() && bpb > 0.0 {
                track_state.latest_val_bpb = bpb;
            }
        }
        let val_bpb = track_state.latest_val_bpb;
        let total_tokens = track_state.total_tokens;
        let track = req.track;
        let new_step = req.new_step;
        let patch_r2_key = req.patch_r2_key;

        self.telemetry.push(TelemetryPoint {
            timestamp_ms: now_ms,
            track,
            step: new_step,
            total_tokens,
            val_bpb,
        });
        if self.telemetry.len() > 200 {
            let drain = self.telemetry.len() - 200;
            self.telemetry.drain(0..drain);
        }

        // Save permanent WSD milestone snapshots on `main` (early checkpoints for
        // tiny demos plus every 50 steps thereafter).
        let is_tiny = self.model_config.version.starts_with("tiny");
        let save_milestone = track == BranchTrack::Main
            && (new_step == 1
                || new_step.is_multiple_of(50)
                || (is_tiny && matches!(new_step, 5 | 15 | 30)));
        if save_milestone {
            let idx = self.milestones.len() + 1;
            self.milestones.push(MilestoneCheckpoint {
                tag: format!("{}.{idx}", self.model_config.version),
                step: new_step,
                total_tokens,
                val_bpb,
                patch_r2_key,
                created_at_ms: now_ms,
            });
        }
    }

    /// Fork `main` weights into `canary` and begin a new online `autoresearch` experiment.
    pub fn start_canary(
        &mut self,
        now_ms: u64,
        mutated_recipe: RecipeConfig,
        mutation_summary: String,
    ) -> Result<CanaryExperiment, String> {
        mutated_recipe.validate()?;
        if self.active_canary.is_some() {
            return Err("a canary experiment is already active".into());
        }
        let exp_num = self.next_experiment_seq;
        self.next_experiment_seq += 1;
        let experiment_id = format!("exp_#{exp_num}");

        self.canary.step = self.main.step;
        self.canary.patch_r2_key = self.main.patch_r2_key.clone();
        self.canary.momentum_r2_key = self.main.momentum_r2_key.clone();
        self.canary.pending_deltas.clear();
        self.canary.latest_val_bpb = self.main.latest_val_bpb;
        self.canary.recipe = mutated_recipe.clone();

        let exp = CanaryExperiment {
            experiment_id,
            mutation_summary,
            started_at_ms: now_ms,
            main_start_tokens: self.main.total_tokens,
            main_start_val_bpb: self.main.latest_val_bpb,
            canary_start_tokens: self.canary.total_tokens,
            canary_start_val_bpb: self.canary.latest_val_bpb,
            recipe: mutated_recipe,
        };
        self.active_canary = Some(exp.clone());
        Ok(exp)
    }

    /// Compare normalized `val_bpb` drop per million tokens between `main` and
    /// `canary`.
    pub fn compare_canary(&self) -> Option<CanaryComparison> {
        let exp = self.active_canary.as_ref()?;
        let main_tokens = self.main.total_tokens.saturating_sub(exp.main_start_tokens);
        let canary_tokens = self
            .canary
            .total_tokens
            .saturating_sub(exp.canary_start_tokens);
        let main_eff = efficiency_bpb_per_mtok(
            exp.main_start_val_bpb,
            self.main.latest_val_bpb,
            main_tokens,
        );
        let canary_eff = efficiency_bpb_per_mtok(
            exp.canary_start_val_bpb,
            self.canary.latest_val_bpb,
            canary_tokens,
        );
        Some(CanaryComparison {
            experiment_id: exp.experiment_id.clone(),
            mutation_summary: exp.mutation_summary.clone(),
            main_tokens_window: main_tokens,
            canary_tokens_window: canary_tokens,
            main_efficiency: main_eff,
            canary_efficiency: canary_eff,
            ready_to_resolve: canary_tokens >= self.eval_window_tokens
                && main_tokens >= self.eval_window_tokens,
        })
    }

    /// Ratchet the active canary experiment: promote to `main` (100% of browsers)
    /// if it beats `main` by more than `noise_margin_bpb_per_mtok`, else revert.
    pub fn resolve_canary(
        &mut self,
        now_ms: u64,
        force: bool,
    ) -> Result<RecipeCommitLogEntry, String> {
        let cmp = self
            .compare_canary()
            .ok_or_else(|| "no active canary experiment".to_string())?;
        if !force && !cmp.ready_to_resolve {
            return Err("canary evaluation window not yet reached".into());
        }
        let exp = self.active_canary.take().unwrap();
        let outcome =
            if cmp.canary_efficiency > cmp.main_efficiency + self.noise_margin_bpb_per_mtok {
                self.main.recipe = exp.recipe.clone();
                ExperimentOutcome::Promoted
            } else {
                ExperimentOutcome::Reverted
            };

        self.canary.pending_deltas.clear();
        let entry = RecipeCommitLogEntry {
            experiment_id: exp.experiment_id,
            resolved_at_ms: now_ms,
            outcome,
            mutation_summary: exp.mutation_summary,
            main_efficiency: cmp.main_efficiency,
            canary_efficiency: cmp.canary_efficiency,
            recipe: exp.recipe,
        };
        self.recipe_log.push(entry.clone());
        Ok(entry)
    }

    /// Periodic Cloudflare Worker Cron Trigger entrypoint for Tier 2 online
    /// `autoresearch`:
    /// - If no canary is active, proposes a deterministic next mutation and forks `main`.
    /// - If a canary is active and has reached its token window, resolves/ratchets it.
    pub fn cron_tick(&mut self, now_ms: u64) -> Result<CronAction, String> {
        self.expire_stale_leases(now_ms);
        if let Some(cmp) = self.compare_canary() {
            if cmp.ready_to_resolve {
                let entry = self.resolve_canary(now_ms, false)?;
                return Ok(CronAction::ResolvedCanary(entry));
            }
            return Ok(CronAction::WaitingForTokens {
                experiment_id: cmp.experiment_id,
                canary_tokens_window: cmp.canary_tokens_window,
                required_tokens: self.eval_window_tokens,
            });
        }

        let (candidate, summary) = self.propose_next_recipe_mutation();
        let exp = self.start_canary(now_ms, candidate, summary)?;
        Ok(CronAction::StartedCanary(exp))
    }

    /// Propose a bounded hyperparameter mutation relative to the current `main`
    /// recipe (cycling across `inner_lr`, `inner_steps`, `outer_lr`,
    /// `outer_momentum`, and `shard_difficulty_mix`).
    pub fn propose_next_recipe_mutation(&self) -> (RecipeConfig, String) {
        let mut r = self.main.recipe.clone();
        let idx = self.next_experiment_seq;
        r.recipe_id = format!("recipe-exp-{idx}");
        let summary = match idx % 6 {
            1 => {
                r.inner_lr = (r.inner_lr * 1.25).clamp(1e-5, 1e-2);
                format!("inner_lr={:.2e} (+25%)", r.inner_lr)
            }
            2 => {
                r.inner_steps = ((r.inner_steps as f32 * 1.5).round() as u32).clamp(16, 256);
                format!("inner_steps={} (+50%)", r.inner_steps)
            }
            3 => {
                r.inner_lr = (r.inner_lr * 0.8).clamp(1e-5, 1e-2);
                format!("inner_lr={:.2e} (-20%)", r.inner_lr)
            }
            4 => {
                r.outer_lr = (r.outer_lr * 1.15).clamp(0.1, 1.5);
                format!("outer_lr={:.2} (+15%)", r.outer_lr)
            }
            5 => {
                r.shard_difficulty_mix = (r.shard_difficulty_mix + 0.15).clamp(0.1, 0.95);
                format!("shard_difficulty_mix={:.2}", r.shard_difficulty_mix)
            }
            _ => {
                r.outer_momentum = (r.outer_momentum + 0.02).clamp(0.5, 0.96);
                format!("outer_momentum={:.2}", r.outer_momentum)
            }
        };
        (r, summary)
    }

    /// Compute sorted anonymous contributor leaderboard with server-verified share %.
    pub fn ranked_leaderboard(&self) -> Vec<LeaderboardEntry> {
        let mut sorted: Vec<&ContributorStats> = self.contributors.values().collect();
        sorted.sort_by(|a, b| {
            b.tokens_processed
                .cmp(&a.tokens_processed)
                .then_with(|| a.worker_id.cmp(&b.worker_id))
        });
        let total_tokens: u64 = sorted.iter().map(|c| c.tokens_processed).sum::<u64>().max(
            self.main
                .total_tokens
                .saturating_add(self.canary.total_tokens),
        );

        sorted
            .into_iter()
            .enumerate()
            .map(|(idx, c)| {
                let share_pct = if total_tokens > 0 {
                    ((c.tokens_processed as f64) / (total_tokens as f64)) * 100.0
                } else {
                    0.0
                };
                LeaderboardEntry {
                    rank: idx + 1,
                    worker_id: c.worker_id.clone(),
                    rounds_committed: c.rounds_committed,
                    tokens_processed: c.tokens_processed,
                    share_pct,
                    last_seen_ms: c.last_seen_ms,
                }
            })
            .collect()
    }

    pub fn contributor_entry(&self, worker_id: &str) -> Option<LeaderboardEntry> {
        self.ranked_leaderboard()
            .into_iter()
            .find(|e| e.worker_id == worker_id)
    }

    pub fn metrics_snapshot(&self, now_ms: u64, viewer_worker_id: Option<&str>) -> MetricsSnapshot {
        let active_nodes = self
            .leases
            .values()
            .filter(|l| l.expires_at_ms > now_ms)
            .count();
        let all_ranked = self.ranked_leaderboard();
        let total_contributors = all_ranked.len();
        let me =
            viewer_worker_id.and_then(|id| all_ranked.iter().find(|e| e.worker_id == id).cloned());
        let leaderboard = all_ranked.into_iter().take(20).collect();

        MetricsSnapshot {
            model_version: self.model_config.version.clone(),
            param_count: self.model_config.param_count(),
            main_step: self.main.step,
            main_tokens: self.main.total_tokens,
            main_val_bpb: self.main.latest_val_bpb,
            main_patch_r2_key: self.main.patch_r2_key.clone(),
            main_pending_deltas: self.main.pending_deltas.len(),
            main_min_quorum: self.main.min_quorum,
            main_k_quorum: self.main.k_quorum,
            main_grace_window_ms: self.main.grace_window_ms,
            main_recipe: self.main.recipe.clone(),
            active_nodes,
            total_contributors,
            leaderboard,
            me,
            canary: self.compare_canary(),
            telemetry: self.telemetry.clone(),
            recipe_log: self.recipe_log.clone(),
            milestones: self.milestones.clone(),
        }
    }

    fn track_state(&self, track: BranchTrack) -> &TrackState {
        match track {
            BranchTrack::Main => &self.main,
            BranchTrack::Canary => &self.canary,
        }
    }

    fn track_state_mut(&mut self, track: BranchTrack) -> &mut TrackState {
        match track {
            BranchTrack::Main => &mut self.main,
            BranchTrack::Canary => &mut self.canary,
        }
    }

    /// Assign disjoint shards between `main` (even shard IDs) and `canary` (odd shard IDs).
    fn allocate_shard(&mut self, track: BranchTrack) -> u32 {
        let base = self.next_shard_id;
        self.next_shard_id = self.next_shard_id.wrapping_add(2) % self.total_shards.max(2);
        match track {
            BranchTrack::Main => base & !1,
            BranchTrack::Canary => (base | 1) % self.total_shards.max(2),
        }
    }
}

/// Normalized bits-per-byte gain per million tokens processed.
pub fn efficiency_bpb_per_mtok(start_bpb: f32, end_bpb: f32, tokens: u64) -> f64 {
    if tokens == 0 {
        return 0.0;
    }
    let delta_bpb = (start_bpb as f64) - (end_bpb as f64);
    let mtok = (tokens as f64) / 1_000_000.0;
    delta_bpb / mtok
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn traffic_splits_90_10_and_assigns_disjoint_shards() {
        let mut state = CoordinatorState::new(ModelConfig::tiny_demo());
        let (recipe, summary) = state.propose_next_recipe_mutation();
        state.start_canary(1_000, recipe, summary).unwrap();

        let mut main_count = 0usize;
        let mut canary_count = 0usize;
        for i in 0..100 {
            let lease = state.issue_lease(
                1_000 + i,
                &LeaseRequest {
                    worker_id: format!("w-{i}"),
                },
            );
            match lease.track {
                BranchTrack::Main => {
                    main_count += 1;
                    assert_eq!(lease.shard_id % 2, 0);
                }
                BranchTrack::Canary => {
                    canary_count += 1;
                    assert_eq!(lease.shard_id % 2, 1);
                }
            }
        }
        assert_eq!(canary_count, 10);
        assert_eq!(main_count, 90);
    }

    #[test]
    fn cron_tick_starts_evaluates_and_promotes_winning_canary() {
        let mut state = CoordinatorState::new(ModelConfig::tiny_demo());
        state.eval_window_tokens = 1_000_000;
        state.main.latest_val_bpb = 2.50;

        // First cron tick forks main -> canary.
        let action1 = state.cron_tick(10_000).unwrap();
        let expected_lr = match action1 {
            CronAction::StartedCanary(exp) => exp.recipe.inner_lr,
            other => panic!("expected StartedCanary, got {other:?}"),
        };

        // Simulate evaluation window where canary achieves higher bpb drop / Mtok.
        state.main.total_tokens += 2_000_000;
        state.main.latest_val_bpb = 2.48; // 0.01 bpb / Mtok
        state.canary.total_tokens += 1_500_000;
        state.canary.latest_val_bpb = 2.44; // 0.04 bpb / Mtok

        let action2 = state.cron_tick(20_000).unwrap();
        match action2 {
            CronAction::ResolvedCanary(entry) => {
                assert_eq!(entry.outcome, ExperimentOutcome::Promoted);
                assert!((state.main.recipe.inner_lr - expected_lr).abs() < 1e-7);
            }
            other => panic!("expected ResolvedCanary, got {other:?}"),
        }
    }

    #[test]
    fn stale_leases_expire_after_timeout() {
        let mut state = CoordinatorState::new(ModelConfig::tiny_demo());
        let lease = state.issue_lease(
            1_000,
            &LeaseRequest {
                worker_id: "tab-1".into(),
            },
        );
        assert!(state
            .get_active_lease(&lease.lease_id, 1_000 + LEASE_TIMEOUT_MS - 1)
            .is_some());
        assert!(state
            .get_active_lease(&lease.lease_id, 1_000 + LEASE_TIMEOUT_MS)
            .is_none());
    }

    #[test]
    fn aggregation_lock_prevents_duplicate_triggers_and_preserves_new_deltas() {
        let mut state = CoordinatorState::new(ModelConfig::tiny_demo());
        assert_eq!(state.main.k_quorum, 4);

        let mut leases = Vec::new();
        for i in 0..5 {
            leases.push(state.issue_lease(
                1_000 + i,
                &LeaseRequest {
                    worker_id: format!("w-{i}"),
                },
            ));
        }

        let mut triggered_ids = Vec::new();
        for (idx, l) in leases.iter().take(4).enumerate() {
            let res = state
                .commit_delta(
                    2_000 + idx as u64,
                    &CommitRequest {
                        lease_id: l.lease_id.clone(),
                        tokens_processed: 1024,
                        val_bpb_before: 2.8,
                        val_bpb_after: 2.7,
                    },
                )
                .unwrap();
            if let Some(trig) = res.trigger {
                triggered_ids = trig.deltas.into_iter().map(|d| d.lease_id).collect();
            }
        }
        assert_eq!(triggered_ids.len(), 4);

        // 5th commit arrives while aggregation is in-flight: must NOT trigger a duplicate.
        let fifth = state
            .commit_delta(
                2_100,
                &CommitRequest {
                    lease_id: leases[4].lease_id.clone(),
                    tokens_processed: 1024,
                    val_bpb_before: 2.8,
                    val_bpb_after: 2.65,
                },
            )
            .unwrap();
        assert!(fifth.trigger.is_none());
        assert_eq!(fifth.pending_count, 5);

        // Completing aggregation drains only the 4 consumed deltas and keeps the 5th.
        state.complete_aggregation(
            2_200,
            CompleteAggregationRequest {
                track: BranchTrack::Main,
                new_step: 1,
                patch_r2_key: "models/main/delta_1.bin".into(),
                momentum_r2_key: "models/main/momentum_1.bin".into(),
                consumed_lease_ids: triggered_ids,
                eval_val_bpb: Some(2.6),
            },
        );
        assert_eq!(state.main.step, 1);
        assert_eq!(state.main.pending_deltas.len(), 1);
        assert_eq!(state.main.pending_deltas[0].lease_id, leases[4].lease_id);
        assert!(state.main.aggregating_since_ms.is_none());
    }

    #[test]
    fn adaptive_grace_window_triggers_aggregation_at_min_quorum() {
        let mut state = CoordinatorState::new(ModelConfig::tiny_demo());
        assert_eq!(state.main.min_quorum, 2);
        assert_eq!(state.main.k_quorum, 4);

        let l1 = state.issue_lease(
            1_000,
            &LeaseRequest {
                worker_id: "fast-gpu".into(),
            },
        );
        let l2 = state.issue_lease(
            1_000,
            &LeaseRequest {
                worker_id: "slow-laptop".into(),
            },
        );

        let c1 = state
            .commit_delta(
                2_000,
                &CommitRequest {
                    lease_id: l1.lease_id,
                    tokens_processed: 4096,
                    val_bpb_before: 2.8,
                    val_bpb_after: 2.72,
                },
            )
            .unwrap();
        assert!(c1.trigger.is_none());

        // 2nd commit reaches min_quorum (2) but not target k_quorum (4): starts grace window.
        let c2 = state
            .commit_delta(
                4_000,
                &CommitRequest {
                    lease_id: l2.lease_id,
                    tokens_processed: 1024,
                    val_bpb_before: 2.8,
                    val_bpb_after: 2.75,
                },
            )
            .unwrap();
        assert!(c2.trigger.is_none());
        assert!(state.main.quorum_reached_at_ms.is_some());

        // Before grace window elapses: no trigger.
        assert!(state.check_grace_windows(4_000 + 1_000).is_empty());

        // Once adaptive grace window elapses: triggers aggregation with the 2 ready deltas.
        let grace = state.main.grace_window_ms;
        let triggers = state.check_grace_windows(4_000 + grace);
        assert_eq!(triggers.len(), 1);
        assert_eq!(triggers[0].deltas.len(), 2);
    }

    #[test]
    fn contributor_leaderboard_tracks_share_and_clamps_spoofed_tokens() {
        let mut state = CoordinatorState::new(ModelConfig::tiny_demo());
        let l1 = state.issue_lease(
            1_000,
            &LeaseRequest {
                worker_id: "node-alpha".into(),
            },
        );
        let l2 = state.issue_lease(
            1_000,
            &LeaseRequest {
                worker_id: "node-beta".into(),
            },
        );

        let c1 = state
            .commit_delta(
                2_000,
                &CommitRequest {
                    lease_id: l1.lease_id,
                    tokens_processed: 10_000,
                    val_bpb_before: 2.8,
                    val_bpb_after: 2.75,
                },
            )
            .unwrap();
        let me1 = c1.contributor.unwrap();
        assert_eq!(me1.rank, 1);
        assert!((me1.share_pct - 100.0).abs() < 1e-5);

        // Attempt to spoof u64::MAX tokens: server clamps to per-round ceiling.
        let c2 = state
            .commit_delta(
                3_000,
                &CommitRequest {
                    lease_id: l2.lease_id,
                    tokens_processed: u64::MAX,
                    val_bpb_before: 2.8,
                    val_bpb_after: 2.74,
                },
            )
            .unwrap();
        let max_round = (state.main.recipe.inner_steps as u64) * 512 * 8;
        let me2 = c2.contributor.unwrap();
        assert_eq!(me2.tokens_processed, max_round);
        assert_eq!(me2.rank, 1);

        let snap = state.metrics_snapshot(4_000, Some("node-alpha"));
        assert_eq!(snap.total_contributors, 2);
        assert_eq!(snap.leaderboard.len(), 2);
        assert_eq!(snap.leaderboard[0].worker_id, "node-beta");
        assert_eq!(snap.leaderboard[1].worker_id, "node-alpha");
        let alpha = snap.me.unwrap();
        assert_eq!(alpha.rank, 2);
        assert_eq!(alpha.tokens_processed, 10_000);
        let expected_pct = (10_000.0 / ((10_000 + max_round) as f64)) * 100.0;
        assert!((alpha.share_pct - expected_pct).abs() < 1e-4);
    }
}
