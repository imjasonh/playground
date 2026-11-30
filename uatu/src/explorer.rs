//! Target-agnostic coverage + assertion-guided multiverse tree explorer.
//!
//! Starts from a root seed, snapshots universe states whenever new Wasm
//! control-flow edges or `sometimes` assertions are reached, and forks child
//! timelines from those snapshots to steer exploration into rare interleavings.
//!
//! Each branch ends with a quiet phase in which the simulator injects no
//! faults, then drains until every `eventually` obligation resolves.
//! Obligations still open when a branch ends count as inconclusive.

use crate::properties::{PropertyLedger, Violation};
use crate::rng::DetRng;
use crate::sim::{ReplayRecipe, SimConfig, Universe, UniverseSnapshot};
use crate::target::Target;
use crate::vm::{DetEngine, COV_MAP_SIZE};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// Configuration for a multiverse exploration campaign.
#[derive(Debug, Clone)]
pub struct ExploreConfig {
    pub root_seed: u64,
    /// Number of timeline branches to explore (including the root timeline).
    pub branches: usize,
    /// Scheduling ticks per branch.
    pub steps_per_branch: u64,
    /// Maximum number of snapshots kept in the corpus.
    pub max_corpus: usize,
    /// Concurrency, faults, and scheduling for every universe.
    pub sim: SimConfig,
    /// Ticks at the end of each branch that run with faults off, before the
    /// drain. 0 skips both phases, which leaves `eventually` properties
    /// inconclusive.
    pub quiet_ticks: u64,
    /// The most ticks a drain may take beyond `steps_per_branch`.
    pub max_drain_ticks: u64,
    /// Stop early as soon as a property violation is found.
    pub stop_on_first_violation: bool,
}

impl Default for ExploreConfig {
    fn default() -> Self {
        Self {
            root_seed: 0x0a11_5c1e_0000_0001,
            branches: 24,
            steps_per_branch: 80,
            max_corpus: 24,
            sim: SimConfig::default(),
            quiet_ticks: 20,
            max_drain_ticks: 5_000,
            stop_on_first_violation: false,
        }
    }
}

/// A reproducible bug / invariant violation discovered by the explorer.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Finding {
    pub violation: Violation,
    pub recipe: ReplayRecipe,
    pub trace_tail: Vec<String>,
}

/// Per-function coverage summary from an exploration run.
#[derive(Debug, Clone)]
pub struct FuncCoverage {
    pub name: String,
    pub sites_hit: u32,
    pub sites_total: u32,
}

/// Summary of a completed multiverse exploration campaign.
#[derive(Debug, Clone)]
pub struct ExploreReport {
    pub branches_run: usize,
    pub total_steps: u64,
    pub snapshots_taken: usize,
    pub unique_edges_hit: usize,
    pub unique_sites_hit: usize,
    pub total_cov_sites: u32,
    pub func_coverage: Vec<FuncCoverage>,
    pub ledger: PropertyLedger,
    /// The first violation of each property, with the recipe that reaches
    /// it. `ledger` counts every violation.
    pub findings: Vec<Finding>,
}

struct CorpusEntry<T: Target> {
    snapshot: UniverseSnapshot<T>,
    novelty: usize,
    forks: usize,
}

#[inline]
fn count_bucket(count: u8) -> u8 {
    match count {
        0 => 0,
        1 => 1 << 0,
        2 => 1 << 1,
        3 => 1 << 2,
        4..=7 => 1 << 3,
        8..=15 => 1 << 4,
        16..=31 => 1 << 5,
        32..=127 => 1 << 6,
        _ => 1 << 7,
    }
}

/// Run a coverage- and assertion-guided multiverse exploration campaign over
/// any Wasm [`Target`].
pub fn explore<T: Target>(
    engine: &DetEngine,
    initial_target: &T,
    cfg: &ExploreConfig,
) -> Result<ExploreReport, String> {
    let mut meta_rng = DetRng::from_seed(cfg.root_seed ^ 0x5eed_cafe_babe_1234);
    let mut global_cov = vec![0u8; COV_MAP_SIZE];
    let mut global_sites = vec![false; engine.num_cov_sites as usize + 1];
    let mut unique_edges_hit: usize = 0;
    let mut unique_sites_hit: usize = 0;
    let mut seen_sometimes: BTreeSet<String> = BTreeSet::new();

    let mut corpus: Vec<CorpusEntry<T>> = Vec::new();
    let mut merged_ledger = PropertyLedger::default();
    let mut findings: Vec<Finding> = Vec::new();
    let mut seen_violations: BTreeSet<String> = BTreeSet::new();

    let mut branches_run = 0usize;
    let mut total_steps = 0u64;
    let mut snapshots_taken = 0usize;

    for branch_idx in 0..cfg.branches.max(1) {
        let mut universe = if branch_idx == 0 || corpus.is_empty() {
            Universe::new(
                engine.clone(),
                initial_target.clone(),
                cfg.root_seed.wrapping_add(branch_idx as u64),
                cfg.sim.clone(),
            )?
        } else {
            let chosen = pick_corpus_index(&corpus, &mut meta_rng);
            corpus[chosen].forks += 1;
            let fork_salt = meta_rng.next_u64();
            Universe::fork_from(engine.clone(), &corpus[chosen].snapshot, fork_salt)?
        };

        branches_run += 1;
        let mut branch_snap_cooldown: u64 = 0;

        let steps = cfg.steps_per_branch;
        let quiet_at = steps.saturating_sub(cfg.quiet_ticks);
        for i in 0.. {
            if cfg.quiet_ticks > 0 {
                if i == quiet_at {
                    universe.begin_quiet();
                }
                if i == steps {
                    universe.begin_drain();
                }
            }
            let drained = i >= steps
                && (cfg.quiet_ticks == 0 || universe.settled() || i - steps >= cfg.max_drain_ticks);
            if drained {
                break;
            }
            let tick = universe.tick()?;
            total_steps += 1;

            for site in tick.sites {
                let idx = site as usize;
                if idx < global_sites.len() && !global_sites[idx] {
                    global_sites[idx] = true;
                    unique_sites_hit += 1;
                }
            }

            let mut new_edges = 0usize;
            for (edge, count) in tick.edges {
                let b = count_bucket(count);
                let prev = global_cov[edge as usize];
                if prev == 0 && b != 0 {
                    unique_edges_hit += 1;
                }
                if (prev & b) == 0 {
                    global_cov[edge as usize] = prev | b;
                    new_edges += 1;
                }
            }

            let mut new_sometimes = 0usize;
            for (name, &hits) in &universe.ledger.sometimes {
                if hits > 0 && seen_sometimes.insert(name.clone()) {
                    new_sometimes += 1;
                }
            }

            let novelty = new_edges + new_sometimes * 16;
            if novelty > 0 && branch_snap_cooldown == 0 && !universe.is_quiet() {
                let snap = universe.snapshot();
                snapshots_taken += 1;
                insert_corpus(&mut corpus, snap, novelty, cfg.max_corpus.max(1));
                branch_snap_cooldown = 4;
            } else {
                branch_snap_cooldown = branch_snap_cooldown.saturating_sub(1);
            }

            if !tick.new_violations.is_empty() {
                for v in tick.new_violations {
                    if seen_violations.insert(v.property.clone()) {
                        let tail_start = universe.trace.len().saturating_sub(30);
                        findings.push(Finding {
                            violation: v,
                            recipe: universe.recipe(),
                            trace_tail: universe.trace[tail_start..].to_vec(),
                        });
                    }
                }
                if cfg.stop_on_first_violation {
                    break;
                }
            }
        }

        merged_ledger.merge_from(&universe.ledger);

        if cfg.stop_on_first_violation && !findings.is_empty() {
            break;
        }
    }

    let func_coverage: Vec<FuncCoverage> = engine
        .cov_funcs
        .iter()
        .map(|f| {
            let start = f.start_site as usize;
            let end = (start + f.num_sites as usize).min(global_sites.len());
            let sites_hit = global_sites[start..end].iter().filter(|&&b| b).count() as u32;
            FuncCoverage {
                name: f.name.clone(),
                sites_hit,
                sites_total: f.num_sites,
            }
        })
        .collect();

    Ok(ExploreReport {
        branches_run,
        total_steps,
        snapshots_taken,
        unique_edges_hit,
        unique_sites_hit,
        total_cov_sites: engine.num_cov_sites,
        func_coverage,
        ledger: merged_ledger,
        findings,
    })
}

fn pick_corpus_index<T: Target>(corpus: &[CorpusEntry<T>], rng: &mut DetRng) -> usize {
    let mut total_weight: usize = 0;
    let mut weights = Vec::with_capacity(corpus.len());
    for e in corpus {
        let w = ((e.novelty + 1) * 16 / (e.forks + 1)).max(1);
        weights.push(w);
        total_weight += w;
    }
    let mut pick = rng.gen_range(total_weight);
    for (i, w) in weights.into_iter().enumerate() {
        if pick < w {
            return i;
        }
        pick -= w;
    }
    0
}

fn insert_corpus<T: Target>(
    corpus: &mut Vec<CorpusEntry<T>>,
    snapshot: UniverseSnapshot<T>,
    novelty: usize,
    max_corpus: usize,
) {
    if corpus.len() < max_corpus {
        corpus.push(CorpusEntry {
            snapshot,
            novelty,
            forks: 0,
        });
        return;
    }
    if let Some((idx, _)) = corpus
        .iter()
        .enumerate()
        .min_by_key(|(_, e)| (e.novelty + 1) * 16 / (e.forks + 1))
    {
        corpus[idx] = CorpusEntry {
            snapshot,
            novelty,
            forks: 0,
        };
    }
}
