//! Dynamic `ChoiceTape` Deterministic Simulation Testing (DST) replay engine.
//!
//! Executes boundary corners first, expands the discrete choice tree in parallel
//! with `rayon`, and enforces a cardinality budget warning when the reachable
//! state space exceeds `--budget`.

use crate::checks::{VerifyReport, verify_build};
use fabio_core::{BuildOutput, Printer};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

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

/// Runs boundary-first parallel DST verification across discrete `fabio::rand` states.
pub fn verify_procedural<F>(
    builder: F,
    printer: &Printer,
    budget: usize,
    corners_only: bool,
) -> DstReport
where
    F: Fn() -> BuildOutput + Sync + Send,
{
    let probe = BuildOutput::eval(vec![], &builder);
    let domains = probe.choices.domain_lengths();

    if domains.is_empty() {
        let rep = verify_build(&probe, printer);
        return DstReport {
            mode: DstMode::Pure,
            passed: rep.passed,
            states_verified: 1,
            estimated_cardinality: 1,
            budget,
            warnings: rep.warnings.clone(),
            suppressions: rep.suppressions.clone(),
            worst_margin: rep.worst_margin.clone(),
            first_failure: if rep.passed {
                None
            } else {
                Some(DstFailure {
                    choices: vec![],
                    labels: vec![],
                    report: rep,
                })
            },
        };
    }

    let estimated_cardinality = probe.choices.cardinality();
    let mut warnings = Vec::new();
    let mode = if corners_only || estimated_cardinality > budget as u128 {
        if estimated_cardinality > budget as u128 && !corners_only {
            let hottest = probe
                .choices
                .records
                .iter()
                .max_by_key(|r| r.domain_len)
                .map(|r| format!("`{}` (domain={})", r.label, r.domain_len))
                .unwrap_or_default();
            warnings.push(format!(
                "state space cardinality {estimated_cardinality} exceeds budget {budget}; highest-cardinality draw is {hottest}. Checking boundary corners + deterministic sample."
            ));
        }
        DstMode::Bounded
    } else {
        DstMode::Exhaustive
    };

    let tuples = generate_tuples(&domains, budget, mode == DstMode::Bounded, corners_only);

    let results: Vec<(Vec<usize>, Vec<String>, VerifyReport)> = tuples
        .par_iter()
        .map(|choice| {
            let out = BuildOutput::eval(choice.clone(), &builder);
            let labels = out
                .choices
                .records
                .iter()
                .map(|r| format!("{}={}", r.label, r.display_value))
                .collect();
            let rep = verify_build(&out, printer);
            (choice.clone(), labels, rep)
        })
        .collect();

    let mut worst_margin: Option<(String, f64, String)> = None;
    let mut first_failure: Option<DstFailure> = None;
    let mut suppressions = Vec::new();

    for (choice, labels, rep) in results {
        for s in &rep.suppressions {
            if !suppressions.contains(s) {
                suppressions.push(s.clone());
            }
        }
        if let Some(wm) = &rep.worst_margin
            && worst_margin.as_ref().is_none_or(|cur| wm.1 < cur.1)
        {
            worst_margin = Some(wm.clone());
        }
        if !rep.passed && first_failure.is_none() {
            first_failure = Some(DstFailure {
                choices: choice,
                labels,
                report: rep,
            });
        }
    }

    DstReport {
        mode,
        passed: first_failure.is_none(),
        states_verified: tuples.len(),
        estimated_cardinality,
        budget,
        warnings,
        suppressions,
        worst_margin,
        first_failure,
    }
}

/// Generates choice tuples in boundary-first order (all extreme 0 / max-1 corners first).
fn generate_tuples(
    domains: &[usize],
    budget: usize,
    bounded: bool,
    corners_only: bool,
) -> Vec<Vec<usize>> {
    use std::collections::HashSet;

    let mut seen: HashSet<Vec<usize>> = HashSet::new();
    let mut out = Vec::new();
    let n = domains.len();
    let corner_count = 1usize
        .checked_shl(n as u32)
        .unwrap_or(usize::MAX)
        .min(budget);
    for mask in 0..corner_count {
        let tuple: Vec<usize> = domains
            .iter()
            .enumerate()
            .map(|(bit, &len)| {
                if ((mask >> bit) & 1) == 1 {
                    len.saturating_sub(1)
                } else {
                    0
                }
            })
            .collect();
        if seen.insert(tuple.clone()) {
            out.push(tuple);
        }
    }

    if corners_only {
        return out;
    }

    if !bounded {
        let mut cur = vec![0usize; n];
        loop {
            if out.len() >= budget {
                break;
            }
            if seen.insert(cur.clone()) {
                out.push(cur.clone());
            }
            // Increment odometer.
            let mut pos = n;
            while pos > 0 {
                pos -= 1;
                cur[pos] += 1;
                if cur[pos] < domains[pos] {
                    break;
                }
                cur[pos] = 0;
                if pos == 0 {
                    return out;
                }
            }
        }
    } else {
        // Deterministic interior stride sample filling up to budget with a
        // retry cap so sparse/dependent domains can never spin indefinitely.
        let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
        let max_attempts = budget.saturating_mul(16).max(64);
        let mut attempts = 0usize;
        while out.len() < budget && attempts < max_attempts {
            attempts += 1;
            let tuple: Vec<usize> = domains
                .iter()
                .map(|&len| {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    (state as usize) % len.max(1)
                })
                .collect();
            if seen.insert(tuple.clone()) {
                out.push(tuple);
            }
        }
    }
    out
}
