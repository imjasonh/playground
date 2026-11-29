//! Antithesis-style `always` / `sometimes` property assertion ledger.
//!
//! Completely target-agnostic: both the core VM (`no_guest_panic`,
//! `worker_crashed_mid_op`, `worker_out_of_fuel`) and any pluggable
//! [`crate::target::Target`] record assertions here.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// A recorded property failure (an `always` invariant returned `false`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Violation {
    pub property: String,
    pub step: u64,
    pub detail: String,
}

/// Tracks `always` and `sometimes` assertion outcomes across a timeline or
/// merged across an entire multiverse exploration campaign.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct PropertyLedger {
    /// `always` property name -> (passes, failures).
    pub always: BTreeMap<String, (u64, u64)>,
    /// `sometimes` property name -> hit count.
    pub sometimes: BTreeMap<String, u64>,
    /// Detailed violation records (capped to keep snapshots small).
    pub violations: Vec<Violation>,
}

impl PropertyLedger {
    pub fn always(&mut self, name: &str, ok: bool, step: u64, detail: impl FnOnce() -> String) {
        let entry = self.always.entry(name.to_string()).or_insert((0, 0));
        if ok {
            entry.0 += 1;
        } else {
            entry.1 += 1;
            if self.violations.len() < 16 {
                self.violations.push(Violation {
                    property: name.to_string(),
                    step,
                    detail: detail(),
                });
            }
        }
    }

    pub fn sometimes(&mut self, name: &str, cond: bool) {
        let entry = self.sometimes.entry(name.to_string()).or_insert(0);
        if cond {
            *entry += 1;
        }
    }

    pub fn merge_from(&mut self, other: &PropertyLedger) {
        for (k, (p, f)) in &other.always {
            let e = self.always.entry(k.clone()).or_insert((0, 0));
            e.0 += p;
            e.1 += f;
        }
        for (k, c) in &other.sometimes {
            *self.sometimes.entry(k.clone()).or_insert(0) += c;
        }
        for v in &other.violations {
            if self.violations.len() < 32 {
                self.violations.push(v.clone());
            }
        }
    }

    pub fn has_violations(&self) -> bool {
        !self.violations.is_empty()
    }
}
