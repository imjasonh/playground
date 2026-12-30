//! Dynamic `ChoiceTape` Deterministic Simulation Testing (DST) replay engine.
//!
//! Executes boundary corners first, expands conditional and dependent discrete
//! choice trees dynamically in parallel waves with `rayon`, and enforces a
//! cardinality budget warning when the reachable state space exceeds `--budget`.

use crate::checks::{CheckOutcome, CustomValidator, VerifyReport, verify_build_with_custom};
use fabio_core::{BuildOutput, Printer};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::{HashSet, VecDeque};

/// Coverage mode for a procedural part verification run.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum DstMode {
    Pure,
    Exhaustive,
    Bounded,
}

/// Result for a single explored discrete choice tuple.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DstFailure {
    pub choices: Vec<usize>,
    pub labels: Vec<String>,
    pub report: VerifyReport,
}

/// Summary of an entire DST verification sweep.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DstReport {
    pub mode: DstMode,
    pub passed: bool,
    pub states_verified: usize,
    pub estimated_cardinality: u128,
    pub budget: usize,
    pub warnings: Vec<String>,
    pub suppressions: Vec<String>,
    pub worst_margin: Option<(String, f64, String)>,
    pub first_failure: Option<DstFailure>,
}

struct EvalResult {
    chosen: Vec<usize>,
    domains: Vec<usize>,
    labels: Vec<String>,
    hottest_draw: Option<(String, usize)>,
    report: VerifyReport,
}

fn eval_prefix<F, V>(
    prefix: &[usize],
    builder: &F,
    printer: &Printer,
    extra: Option<&V>,
) -> EvalResult
where
    F: Fn() -> BuildOutput + Sync + Send,
    V: Fn(&BuildOutput, &Printer) -> CheckOutcome + Sync + Send,
{
    let out = BuildOutput::eval(prefix.to_vec(), builder);
    let chosen = out.choices.chosen_indices();
    let domains = out.choices.domain_lengths();
    let labels = out
        .choices
        .records
        .iter()
        .map(|r| format!("{}={}", r.label, r.display_value))
        .collect();
    let hottest_draw = out
        .choices
        .records
        .iter()
        .max_by_key(|r| r.domain_len)
        .map(|r| (r.label.clone(), r.domain_len));
    let report = if let Some(v) = extra {
        let custom: [CustomValidator<'_>; 1] = [v];
        verify_build_with_custom(&out, printer, &custom)
    } else {
        verify_build_with_custom(&out, printer, &[])
    };
    EvalResult {
        chosen,
        domains,
        labels,
        hottest_draw,
        report,
    }
}

struct ExplorerState {
    visited: HashSet<Vec<usize>>,
    queued: HashSet<Vec<usize>>,
    corner_queue: VecDeque<Vec<usize>>,
    interior_queue: VecDeque<Vec<usize>>,
    warnings: Vec<String>,
    suppressions: Vec<String>,
    worst_margin: Option<(String, f64, String)>,
    first_failure: Option<DstFailure>,
    states_verified: usize,
    hottest_draw: Option<(String, usize)>,
    max_branch_card: u128,
}

impl ExplorerState {
    fn new() -> Self {
        Self {
            visited: HashSet::new(),
            queued: HashSet::new(),
            corner_queue: VecDeque::new(),
            interior_queue: VecDeque::new(),
            warnings: Vec::new(),
            suppressions: Vec::new(),
            worst_margin: None,
            first_failure: None,
            states_verified: 0,
            hottest_draw: None,
            max_branch_card: 1,
        }
    }

    fn absorb(&mut self, res: EvalResult, corners_only: bool) {
        if !self.visited.insert(res.chosen.clone()) {
            return;
        }
        self.states_verified += 1;

        let card = res
            .domains
            .iter()
            .fold(1u128, |acc, &d| acc.saturating_mul(d.max(1) as u128));
        if card > self.max_branch_card {
            self.max_branch_card = card;
        }
        if let Some((lbl, dom)) = res.hottest_draw
            && self.hottest_draw.as_ref().is_none_or(|(_, cur)| dom > *cur)
        {
            self.hottest_draw = Some((lbl, dom));
        }

        for w in &res.report.warnings {
            if !self.warnings.contains(w) {
                self.warnings.push(w.clone());
            }
        }
        for s in &res.report.suppressions {
            if !self.suppressions.contains(s) {
                self.suppressions.push(s.clone());
            }
        }
        if let Some(wm) = &res.report.worst_margin
            && self.worst_margin.as_ref().is_none_or(|cur| wm.1 < cur.1)
        {
            self.worst_margin = Some(wm.clone());
        }
        if !res.report.passed && self.first_failure.is_none() {
            self.first_failure = Some(DstFailure {
                choices: res.chosen.clone(),
                labels: res.labels,
                report: res.report,
            });
        }

        // Dynamically enqueue sibling branches along every decision observed on this path.
        // Boundary choices (0 and domain_len - 1) go into `corner_queue` so extreme
        // combinations are always explored first even on conditional choice trees.
        for depth in 0..res.chosen.len() {
            let domain = res.domains[depth];
            if domain <= 1 {
                continue;
            }
            let max_idx = domain - 1;
            let cur_idx = res.chosen[depth];

            for boundary_idx in [0usize, max_idx] {
                if boundary_idx == cur_idx {
                    continue;
                }
                let mut sib = res.chosen[..depth].to_vec();
                sib.push(boundary_idx);
                if self.queued.insert(sib.clone()) {
                    self.corner_queue.push_back(sib);
                }
            }

            if !corners_only && domain > 2 {
                for alt in 1..max_idx {
                    if alt == cur_idx {
                        continue;
                    }
                    let mut sib = res.chosen[..depth].to_vec();
                    sib.push(alt);
                    if self.queued.insert(sib.clone()) {
                        self.interior_queue.push_back(sib);
                    }
                }
            }
        }
    }
}

/// Runs boundary-first parallel dynamic `ChoiceTape` DST verification across
/// discrete `fabio::rand` states, including conditional branches and dependent
/// parameter domains.
pub fn verify_procedural<F>(
    builder: F,
    printer: &Printer,
    budget: usize,
    corners_only: bool,
) -> DstReport
where
    F: Fn() -> BuildOutput + Sync + Send,
{
    let noop: Option<&fn(&BuildOutput, &Printer) -> CheckOutcome> = None;
    verify_procedural_inner(builder, printer, budget, corners_only, noop)
}

/// Runs boundary-first parallel dynamic `ChoiceTape` DST verification with an
/// additional per-state validator (e.g., full Paranoid 3MF export & round-trip
/// audit on every explored branch).
pub fn verify_procedural_with_extra<F, V>(
    builder: F,
    printer: &Printer,
    budget: usize,
    corners_only: bool,
    extra: V,
) -> DstReport
where
    F: Fn() -> BuildOutput + Sync + Send,
    V: Fn(&BuildOutput, &Printer) -> CheckOutcome + Sync + Send,
{
    verify_procedural_inner(builder, printer, budget, corners_only, Some(&extra))
}

fn verify_procedural_inner<F, V>(
    builder: F,
    printer: &Printer,
    budget: usize,
    corners_only: bool,
    extra: Option<&V>,
) -> DstReport
where
    F: Fn() -> BuildOutput + Sync + Send,
    V: Fn(&BuildOutput, &Printer) -> CheckOutcome + Sync + Send,
{
    let budget = budget.max(1);
    let root = eval_prefix(&[], &builder, printer, extra);

    if root.domains.is_empty() {
        return DstReport {
            mode: DstMode::Pure,
            passed: root.report.passed,
            states_verified: 1,
            estimated_cardinality: 1,
            budget,
            warnings: root.report.warnings.clone(),
            suppressions: root.report.suppressions.clone(),
            worst_margin: root.report.worst_margin.clone(),
            first_failure: if root.report.passed {
                None
            } else {
                Some(DstFailure {
                    choices: vec![],
                    labels: vec![],
                    report: root.report,
                })
            },
        };
    }

    let mut ex = ExplorerState::new();
    ex.queued.insert(vec![]);
    ex.absorb(root, corners_only);

    // Parallel wave expansion: drain boundary corners first, then interior states.
    let wave_limit = rayon::current_num_threads().clamp(4, 32);

    while ex.states_verified < budget {
        let remaining = budget - ex.states_verified;
        let take = remaining.min(wave_limit);
        let mut wave: Vec<Vec<usize>> = Vec::with_capacity(take);
        while wave.len() < take {
            if let Some(p) = ex.corner_queue.pop_front() {
                wave.push(p);
            } else if !corners_only && let Some(p) = ex.interior_queue.pop_front() {
                wave.push(p);
            } else {
                break;
            }
        }
        if wave.is_empty() {
            break;
        }

        let batch: Vec<EvalResult> = wave
            .par_iter()
            .map(|prefix| eval_prefix(prefix, &builder, printer, extra))
            .collect();

        for res in batch {
            ex.absorb(res, corners_only);
        }
    }

    let hit_budget =
        !ex.corner_queue.is_empty() || (!corners_only && !ex.interior_queue.is_empty());
    let estimated_cardinality = ex.max_branch_card.max(ex.states_verified as u128);
    let mode = if corners_only || hit_budget {
        if hit_budget && !corners_only {
            let hottest = ex
                .hottest_draw
                .map(|(l, d)| format!("`{l}` (domain={d})"))
                .unwrap_or_default();
            ex.warnings.push(format!(
                "state space exceeds budget {budget} (explored {}, est >= {estimated_cardinality}); highest-cardinality draw is {hottest}.",
                ex.states_verified
            ));
        }
        DstMode::Bounded
    } else {
        DstMode::Exhaustive
    };

    DstReport {
        mode,
        passed: ex.first_failure.is_none(),
        states_verified: ex.states_verified,
        estimated_cardinality,
        budget,
        warnings: ex.warnings,
        suppressions: ex.suppressions,
        worst_margin: ex.worst_margin,
        first_failure: ex.first_failure,
    }
}
