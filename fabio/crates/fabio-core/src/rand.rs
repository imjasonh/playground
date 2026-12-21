//! Quantized discrete randomness and dynamic `ChoiceTape` recording/replay
//! for Deterministic Simulation Testing (DST) of procedural parts.

use crate::printer::Printer;
use crate::units::Length;
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::ops::RangeInclusive;

/// One discrete decision recorded while evaluating a `random_part`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ChoiceRecord {
    pub scope_path: String,
    pub label: String,
    pub domain_len: usize,
    pub chosen_idx: usize,
    pub display_value: String,
}

/// Tape recording or replaying discrete choices for a single model execution.
#[derive(Clone, Debug, Default)]
pub struct ChoiceTape {
    /// Pre-assigned choice indices to replay; decisions beyond this slice pick `0`.
    replay: Vec<usize>,
    /// Decisions actually executed during this run.
    pub records: Vec<ChoiceRecord>,
    /// Active scope stack (`part` / `random_part`).
    scope_stack: Vec<ScopeKind>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ScopeKind {
    Pure(String),
    Random(String),
}

impl ChoiceTape {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_replay(choices: Vec<usize>) -> Self {
        Self {
            replay: choices,
            records: Vec::new(),
            scope_stack: Vec::new(),
        }
    }

    pub fn push_pure(&mut self, name: impl Into<String>) {
        self.scope_stack.push(ScopeKind::Pure(name.into()));
    }

    pub fn push_random(&mut self, name: impl Into<String>) {
        self.scope_stack.push(ScopeKind::Random(name.into()));
    }

    pub fn pop_scope(&mut self) {
        self.scope_stack.pop();
    }

    pub fn in_pure_scope(&self) -> Option<&str> {
        // Any enclosing pure part forbids stochastic choices, even if nested
        // inside an inner `random_part`.
        self.scope_stack.iter().find_map(|s| match s {
            ScopeKind::Pure(name) => Some(name.as_str()),
            ScopeKind::Random(_) => None,
        })
    }

    pub fn current_scope_path(&self) -> String {
        if self.scope_stack.is_empty() {
            return "root".to_string();
        }
        self.scope_stack
            .iter()
            .map(|s| match s {
                ScopeKind::Pure(n) | ScopeKind::Random(n) => n.as_str(),
            })
            .collect::<Vec<_>>()
            .join("/")
    }

    /// Returns the tuple of chosen indices from this run.
    pub fn chosen_indices(&self) -> Vec<usize> {
        self.records.iter().map(|r| r.chosen_idx).collect()
    }

    /// Returns the domain lengths observed during this run.
    pub fn domain_lengths(&self) -> Vec<usize> {
        self.records.iter().map(|r| r.domain_len).collect()
    }

    /// Product of all observed domain lengths (total reachable states along this branch).
    pub fn cardinality(&self) -> u128 {
        self.records.iter().fold(1u128, |acc, r| {
            acc.saturating_mul(r.domain_len.max(1) as u128)
        })
    }

    fn draw_index(
        &mut self,
        label: &str,
        domain_len: usize,
        format_val: impl FnOnce(usize) -> String,
    ) -> usize {
        if let Some(pure_name) = self.in_pure_scope() {
            panic!(
                "fabio::rand decision `{label}` called inside pure part `{pure_name}`; wrap it in `random_part(...)` instead"
            );
        }
        assert!(
            domain_len > 0,
            "fabio::rand decision `{label}` has an empty domain"
        );
        let pos = self.records.len();
        let chosen_idx = self
            .replay
            .get(pos)
            .copied()
            .unwrap_or(0)
            .min(domain_len - 1);
        let display_value = format_val(chosen_idx);
        let scope_path = self.current_scope_path();
        self.records.push(ChoiceRecord {
            scope_path,
            label: label.to_string(),
            domain_len,
            chosen_idx,
            display_value,
        });
        chosen_idx
    }
}

thread_local! {
    static ACTIVE_TAPE: RefCell<ChoiceTape> = RefCell::new(ChoiceTape::new());
}

/// Runs `f` with a fresh `ChoiceTape` seeded with `replay`, returning the output
/// and the recorded tape.
pub fn with_choice_tape<R>(replay: Vec<usize>, f: impl FnOnce() -> R) -> (R, ChoiceTape) {
    struct TapeGuard(Option<ChoiceTape>);
    impl Drop for TapeGuard {
        fn drop(&mut self) {
            if let Some(prev) = self.0.take() {
                ACTIVE_TAPE.with(|t| t.replace(prev));
            }
        }
    }

    let prev = ACTIVE_TAPE.with(|t| t.replace(ChoiceTape::with_replay(replay)));
    let mut guard = TapeGuard(Some(prev));
    let val = f();
    let prev = guard.0.take().unwrap_or_default();
    let tape = ACTIVE_TAPE.with(|t| t.replace(prev));
    (val, tape)
}

pub(crate) fn push_pure_scope(name: &str) {
    ACTIVE_TAPE.with(|t| t.borrow_mut().push_pure(name));
}

pub(crate) fn push_random_scope(name: &str) {
    ACTIVE_TAPE.with(|t| t.borrow_mut().push_random(name));
}

pub(crate) fn pop_scope() {
    ACTIVE_TAPE.with(|t| t.borrow_mut().pop_scope());
}

/// Returns the records captured so far in the active thread-local tape.
pub fn current_records() -> Vec<ChoiceRecord> {
    ACTIVE_TAPE.with(|t| t.borrow().records.clone())
}

/// Draws a discrete integer in `range` (inclusive).
pub fn int(label: &str, range: RangeInclusive<i64>) -> i64 {
    let lo = *range.start();
    let hi = *range.end();
    assert!(
        hi >= lo,
        "fabio::rand::int `{label}` has inverted range {lo}..={hi}"
    );
    let len = (hi - lo + 1) as usize;
    let idx = ACTIVE_TAPE.with(|t| {
        t.borrow_mut()
            .draw_index(label, len, |i| (lo + i as i64).to_string())
    });
    lo + idx as i64
}

/// Draws a discrete fixed-point `Length` in `range` stepping by `step`.
pub fn step(label: &str, range: RangeInclusive<Length>, step: Length) -> Length {
    let lo = range.start().um();
    let hi = range.end().um();
    let s = step.um();
    assert!(
        s > 0,
        "fabio::rand::step `{label}` requires positive step, got {step}"
    );
    assert!(
        hi >= lo,
        "fabio::rand::step `{label}` has inverted range {lo}..={hi}"
    );
    let len = ((hi - lo) / s + 1) as usize;
    let idx = ACTIVE_TAPE.with(|t| {
        t.borrow_mut().draw_index(label, len, |i| {
            format!("{:.2}mm", Length(lo + (i as i64) * s).as_mm_f64())
        })
    });
    Length(lo + (idx as i64) * s)
}

/// Draws a multiple of the active printer's layer height.
pub fn layers(label: &str, range: RangeInclusive<i64>) -> Length {
    let n = int(label, range);
    n * Printer::current().layer_h
}

/// Draws a multiple of the active printer's nozzle diameter.
pub fn walls(label: &str, range: RangeInclusive<i64>) -> Length {
    let n = int(label, range);
    n * Printer::current().nozzle
}

/// Draws one item from a finite slice.
pub fn choose<T: Copy>(label: &str, items: &[T]) -> T {
    assert!(
        !items.is_empty(),
        "fabio::rand::choose `{label}` given empty slice"
    );
    let idx = ACTIVE_TAPE.with(|t| {
        t.borrow_mut()
            .draw_index(label, items.len(), |i| format!("#{i}"))
    });
    items[idx]
}

/// Draws a boolean (`false` = 0, `true` = 1).
pub fn bool(label: &str) -> bool {
    let idx = ACTIVE_TAPE.with(|t| {
        t.borrow_mut().draw_index(label, 2, |i| {
            if i == 0 { "false" } else { "true" }.to_string()
        })
    });
    idx == 1
}
