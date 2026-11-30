//! Property ledger: Antithesis-style `always` and `sometimes` assertions, plus
//! Bombadil-style `eventually` obligations.
//!
//! Completely target-agnostic: both the core simulator (`no_guest_panic`,
//! `worker_crashed_mid_op`, `op_completes`) and any pluggable
//! [`crate::target::Target`] record assertions here.
//!
//! An `eventually` obligation is a promise that some later event discharges
//! it. Faults can delay anything, so obligations only have deadlines once the
//! run enters its quiet phase, when the simulator stops injecting faults. An
//! obligation that is still open `within_ms` after the later of its opening
//! and the start of the quiet phase is a violation. An obligation still open
//! when a run ends without failing is inconclusive, not a pass.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// A recorded property failure.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Violation {
    pub property: String,
    pub step: u64,
    pub detail: String,
}

/// An open `eventually` obligation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Obligation {
    pub opened_step: u64,
    pub opened_ms: i64,
    pub within_ms: i64,
    pub detail: String,
}

/// Outcome counts for one `eventually` property.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EventuallyStats {
    pub opened: u64,
    pub discharged: u64,
    pub failed: u64,
    /// Obligations still open when a timeline ended. Only set on merged
    /// ledgers.
    pub inconclusive: u64,
}

/// The most violations a ledger keeps.
pub const MAX_VIOLATIONS: usize = 16;

/// Tracks assertion outcomes across a timeline or merged across an entire
/// multiverse exploration campaign.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct PropertyLedger {
    /// `always` property name -> (passes, failures).
    pub always: BTreeMap<String, (u64, u64)>,
    /// `sometimes` property name -> hit count.
    pub sometimes: BTreeMap<String, u64>,
    /// `eventually` property name -> outcome counts.
    #[serde(default)]
    pub eventually: BTreeMap<String, EventuallyStats>,
    /// `eventually` property name -> obligation key -> open obligation.
    #[serde(default)]
    pub open: BTreeMap<String, BTreeMap<String, Obligation>>,
    /// Detailed violation records (capped to keep snapshots small).
    pub violations: Vec<Violation>,
    /// Violations recorded since the last [`Self::take_recent_violations`],
    /// including ones past the cap on `violations`.
    #[serde(skip)]
    pub recent_violations: Vec<Violation>,
    /// The simulator's clock, which `eventually` deadlines are measured on.
    #[serde(default)]
    pub now_ms: i64,
    /// When the quiet phase began, if it has.
    #[serde(default)]
    pub quiet_since_ms: Option<i64>,
}

impl PropertyLedger {
    pub fn always(&mut self, name: &str, ok: bool, step: u64, detail: impl FnOnce() -> String) {
        let entry = self.always.entry(name.to_string()).or_insert((0, 0));
        if ok {
            entry.0 += 1;
        } else {
            entry.1 += 1;
            self.push_violation(name, step, detail());
        }
    }

    pub fn sometimes(&mut self, name: &str, cond: bool) {
        let entry = self.sometimes.entry(name.to_string()).or_insert(0);
        if cond {
            *entry += 1;
        }
    }

    /// Opens an obligation that `name` holds for `key` within `within_ms` of
    /// the quiet phase. Does nothing if that obligation is already open.
    pub fn eventually(
        &mut self,
        name: &str,
        key: &str,
        within_ms: i64,
        step: u64,
        detail: impl FnOnce() -> String,
    ) {
        let open = self.open.entry(name.to_string()).or_default();
        if open.contains_key(key) {
            return;
        }
        open.insert(
            key.to_string(),
            Obligation {
                opened_step: step,
                opened_ms: self.now_ms,
                within_ms,
                detail: detail(),
            },
        );
        self.eventually.entry(name.to_string()).or_default().opened += 1;
    }

    /// Discharges the obligation for `name` and `key`. Returns false if none
    /// was open.
    pub fn discharge(&mut self, name: &str, key: &str) -> bool {
        let removed = self
            .open
            .get_mut(name)
            .and_then(|open| open.remove(key))
            .is_some();
        if removed {
            self.eventually
                .entry(name.to_string())
                .or_default()
                .discharged += 1;
        }
        removed
    }

    /// The number of open obligations across all `eventually` properties.
    pub fn open_count(&self) -> usize {
        self.open.values().map(BTreeMap::len).sum()
    }

    /// Reports whether any property other than `name` has an open obligation.
    pub fn has_open_except(&self, name: &str) -> bool {
        self.open
            .iter()
            .any(|(n, open)| n != name && !open.is_empty())
    }

    /// Starts the quiet phase, from which open obligations have deadlines.
    pub fn begin_quiet(&mut self) {
        self.quiet_since_ms.get_or_insert(self.now_ms);
    }

    /// Fails every obligation whose deadline has passed. Does nothing before
    /// the quiet phase.
    pub fn check_deadlines(&mut self, step: u64) {
        let Some(quiet_ms) = self.quiet_since_ms else {
            return;
        };
        let now = self.now_ms;
        let mut failed = Vec::new();
        for (name, open) in &mut self.open {
            open.retain(|key, ob| {
                let start = ob.opened_ms.max(quiet_ms);
                if now - start > ob.within_ms {
                    failed.push((name.clone(), key.clone(), ob.clone()));
                    false
                } else {
                    true
                }
            });
        }
        for (name, key, ob) in failed {
            self.eventually.entry(name.clone()).or_default().failed += 1;
            self.push_violation(
                &name,
                step,
                format!(
                    "{key} still open {}ms into the quiet phase (opened at step {}): {}",
                    now - ob.opened_ms.max(quiet_ms),
                    ob.opened_step,
                    ob.detail
                ),
            );
        }
    }

    fn push_violation(&mut self, name: &str, step: u64, detail: String) {
        let v = Violation {
            property: name.to_string(),
            step,
            detail,
        };
        if self.violations.len() < MAX_VIOLATIONS {
            self.violations.push(v.clone());
        }
        if self.recent_violations.len() < MAX_VIOLATIONS {
            self.recent_violations.push(v);
        }
    }

    /// Returns the violations recorded since the last call, at most
    /// [`MAX_VIOLATIONS`] of them.
    pub fn take_recent_violations(&mut self) -> Vec<Violation> {
        std::mem::take(&mut self.recent_violations)
    }

    /// Adds the outcomes of `other`, a finished timeline, to this campaign
    /// ledger. Obligations still open in `other` count as inconclusive.
    pub fn merge_from(&mut self, other: &PropertyLedger) {
        for (k, (p, f)) in &other.always {
            let e = self.always.entry(k.clone()).or_insert((0, 0));
            e.0 += p;
            e.1 += f;
        }
        for (k, c) in &other.sometimes {
            *self.sometimes.entry(k.clone()).or_insert(0) += c;
        }
        for (k, s) in &other.eventually {
            let e = self.eventually.entry(k.clone()).or_default();
            e.opened += s.opened;
            e.discharged += s.discharged;
            e.failed += s.failed;
            e.inconclusive += s.inconclusive;
        }
        for (k, open) in &other.open {
            self.eventually.entry(k.clone()).or_default().inconclusive += open.len() as u64;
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recent_violations_report_failures_past_the_cap() {
        let mut l = PropertyLedger::default();
        for step in 0..MAX_VIOLATIONS as u64 {
            l.always("full", false, step, String::new);
        }
        l.take_recent_violations();
        l.always("late", false, 99, || "after the cap".into());
        assert_eq!(l.violations.len(), MAX_VIOLATIONS);
        let recent = l.take_recent_violations();
        assert_eq!(recent.len(), 1);
        assert_eq!(recent[0].property, "late");
        assert!(l.take_recent_violations().is_empty());
    }

    #[test]
    fn eventually_has_no_deadline_until_the_quiet_phase() {
        let mut l = PropertyLedger::default();
        l.eventually("done", "a", 100, 1, || "op a".into());
        l.now_ms = 10_000;
        l.check_deadlines(2);
        assert!(!l.has_violations());

        l.begin_quiet();
        l.now_ms = 10_050;
        l.check_deadlines(3);
        assert!(!l.has_violations());

        l.now_ms = 10_101;
        l.check_deadlines(4);
        assert_eq!(l.violations.len(), 1);
        assert_eq!(l.violations[0].property, "done");
        assert_eq!(l.eventually["done"].failed, 1);
        assert_eq!(l.open_count(), 0);
    }

    #[test]
    fn discharge_closes_and_merge_counts_open_as_inconclusive() {
        let mut l = PropertyLedger::default();
        l.eventually("done", "a", 100, 1, String::new);
        l.eventually("done", "a", 100, 1, String::new);
        l.eventually("done", "b", 100, 1, String::new);
        assert!(l.discharge("done", "a"));
        assert!(!l.discharge("done", "a"));

        let mut total = PropertyLedger::default();
        total.merge_from(&l);
        let s = &total.eventually["done"];
        assert_eq!((s.opened, s.discharged, s.inconclusive), (2, 1, 1));
    }
}
