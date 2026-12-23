//! Shrinking: turns a failing run into a smaller run that fails the same
//! property.
//!
//! A run is a function of its recorded [`crate::choices::Choices`], so the
//! shrinker edits the record and replays it, keeping any edit that still
//! fails the property. Smaller means fewer ticks before the failure, then a
//! shorter record, then a lexicographically smaller one. Every pass shrinks
//! toward zero, the simplest value of each choice, so a shrunk run tends to
//! have fewer faults, fewer operations, and smaller inputs.
//!
//! The passes, repeated until none makes progress or the run budget is spent:
//!
//! 1. Delete the choices of whole ticks, in runs of 8, 4, 2, and 1 ticks.
//! 2. Delete blocks of 8, 4, 2, and 1 choices.
//! 3. Set blocks of 8, 4, 2, and 1 choices to zero.
//! 4. Lower each choice: to zero, then by binary search.
//!
//! Lowering choices can send a guest into a loop: a generator that draws
//! until a value passes a filter draws zeros forever once its choices run
//! out. So each replay after the first runs under [`ReplayLimits`] taken
//! from the failing run: [`LIMIT_FACTOR`] times its draws and fuel, and at
//! least [`MIN_DRAW_LIMIT`] draws and [`MIN_FUEL_LIMIT`] fuel. A replay that
//! reaches a limit doesn't count as failing, and the report counts them.

use crate::choices::trim_zeros;
use crate::properties::Violation;
use crate::sim::{LimitHit, ReplayLimits, ReplayRecipe, Universe};
use crate::target::Target;
use crate::vm::DetEngine;
use serde::{Deserialize, Serialize};

/// How many times the failing run's draws and fuel a replay may use.
pub const LIMIT_FACTOR: u64 = 10;
/// The fewest draws a replay may make.
pub const MIN_DRAW_LIMIT: u64 = 1000;
/// The least fuel a replay may use, about a third of a second.
pub const MIN_FUEL_LIMIT: u64 = 1_000_000_000;

/// The outcome of [`shrink`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ShrinkReport {
    /// A recipe that replays the shrunk run.
    pub recipe: ReplayRecipe,
    /// The violation that the shrunk run ends with.
    pub violation: Violation,
    /// The shrunk run's event trace.
    pub trace: Vec<String>,
    /// Replays run, including the first.
    pub runs: usize,
    pub original_choices: usize,
    pub original_steps: u64,
    /// `uatu.draw` calls in the original run.
    pub original_draws: u64,
    /// `uatu.draw` calls in the shrunk run.
    pub draws: u64,
    /// The limits each replay ran under.
    pub limits: ReplayLimits,
    /// Replays that reached the draw limit.
    pub draw_limit_hits: usize,
    /// Replays that reached the fuel limit.
    pub fuel_limit_hits: usize,
}

impl ShrinkReport {
    /// Lines that explain replays that reached a limit, which usually means
    /// the guest loops on draws.
    pub fn limit_notes(&self) -> Vec<String> {
        let mut notes = Vec::new();
        if self.draw_limit_hits > 0 {
            notes.push(format!(
                "{} replays reached the limit of {} draws and counted as passing; \
                 a generator may be looping on draws, such as one that draws until a \
                 value passes a filter, which draws zeros forever when shrunk",
                self.draw_limit_hits,
                self.limits.draws.unwrap_or(0)
            ));
        }
        if self.fuel_limit_hits > 0 {
            notes.push(format!(
                "{} replays reached the limit of {} fuel and counted as passing; \
                 the program may loop when its draws shrink toward zero",
                self.fuel_limit_hits,
                self.limits.fuel.unwrap_or(0)
            ));
        }
        notes
    }
}

#[derive(Clone)]
struct Candidate {
    choices: Vec<u64>,
    steps: u64,
    draws: u64,
    tick_starts: Vec<usize>,
    violation: Violation,
    trace: Vec<String>,
}

impl Candidate {
    fn smaller_than(&self, other: &Candidate) -> bool {
        (self.steps, self.choices.len(), &self.choices)
            < (other.steps, other.choices.len(), &other.choices)
    }
}

struct Shrinker<'a, T: Target> {
    engine: &'a DetEngine,
    target: &'a T,
    base: ReplayRecipe,
    property: String,
    runs: usize,
    max_runs: usize,
    limits: ReplayLimits,
    draw_limit_hits: usize,
    fuel_limit_hits: usize,
    best: Candidate,
}

/// Shrinks the run that `recipe` replays to a smaller run that still fails
/// `property`, or the first property the run fails when `property` is
/// `None`. Stops after `max_runs` replays.
pub fn shrink<T: Target>(
    engine: &DetEngine,
    target: &T,
    recipe: &ReplayRecipe,
    property: Option<&str>,
    max_runs: usize,
) -> Result<ShrinkReport, String> {
    let first = Universe::replay_until(engine.clone(), target.clone(), recipe, |u| {
        u.ledger
            .violations
            .iter()
            .any(|v| property.is_none_or(|p| v.property == p))
    })?;
    let Some(violation) = first
        .ledger
        .violations
        .iter()
        .find(|v| property.is_none_or(|p| v.property == p))
        .cloned()
    else {
        return Err(match property {
            Some(p) => format!("the recipe does not fail {p}"),
            None => "the recipe does not fail any property".to_string(),
        });
    };
    let mut choices = first.choices.record().to_vec();
    trim_zeros(&mut choices);
    let original_choices = choices.len();
    let original_steps = first.step;
    let limits = ReplayLimits {
        draws: Some(
            first
                .guest_draws
                .saturating_mul(LIMIT_FACTOR)
                .max(MIN_DRAW_LIMIT),
        ),
        fuel: Some(
            first
                .guest_fuel
                .saturating_mul(LIMIT_FACTOR)
                .max(MIN_FUEL_LIMIT),
        ),
    };

    let mut s = Shrinker {
        engine,
        target,
        base: recipe.clone(),
        property: violation.property.clone(),
        runs: 1,
        max_runs,
        limits,
        draw_limit_hits: 0,
        fuel_limit_hits: 0,
        best: Candidate {
            choices,
            steps: first.step,
            draws: first.guest_draws,
            tick_starts: first.tick_starts.clone(),
            violation,
            trace: first.trace.clone(),
        },
    };

    loop {
        let before = (s.best.steps, s.best.choices.clone());
        s.delete_ticks();
        s.delete_blocks();
        s.zero_blocks();
        s.lower_values();
        if s.exhausted() || before == (s.best.steps, s.best.choices.clone()) {
            break;
        }
    }

    Ok(ShrinkReport {
        recipe: s.recipe_for(s.best.choices.clone()),
        violation: s.best.violation,
        trace: s.best.trace,
        runs: s.runs,
        original_choices,
        original_steps,
        original_draws: first.guest_draws,
        draws: s.best.draws,
        limits,
        draw_limit_hits: s.draw_limit_hits,
        fuel_limit_hits: s.fuel_limit_hits,
    })
}

impl<T: Target> Shrinker<'_, T> {
    fn exhausted(&self) -> bool {
        self.runs >= self.max_runs
    }

    fn recipe_for(&self, choices: Vec<u64>) -> ReplayRecipe {
        let steps = self.best.steps;
        ReplayRecipe {
            root_seed: self.base.root_seed,
            branch_path: Vec::new(),
            choices: Some(choices),
            sim: self.base.sim.clone(),
            quiet_from_step: self.base.quiet_from_step.filter(|&s| s < steps),
            drain_from_step: self.base.drain_from_step.filter(|&s| s < steps),
            total_steps: steps,
            argv: self.base.argv.clone(),
            env: self.base.env.clone(),
            test: self.base.test.clone(),
        }
    }

    /// Replays `choices` and keeps the result when it fails the property and
    /// is smaller than the best run so far.
    fn attempt(&mut self, mut choices: Vec<u64>) -> bool {
        trim_zeros(&mut choices);
        if self.exhausted()
            || (choices.len(), &choices) >= (self.best.choices.len(), &self.best.choices)
        {
            return false;
        }
        self.runs += 1;
        let recipe = self.recipe_for(choices);
        let property = self.property.as_str();
        let Ok(u) = Universe::replay_limited(
            self.engine.clone(),
            self.target.clone(),
            &recipe,
            self.limits,
            |u| u.ledger.violations.iter().any(|v| v.property == property),
        ) else {
            return false;
        };
        match u.limit_hit {
            Some(LimitHit::Draws) => {
                self.draw_limit_hits += 1;
                return false;
            }
            Some(LimitHit::Fuel) => {
                self.fuel_limit_hits += 1;
                return false;
            }
            None => {}
        }
        let Some(violation) = u
            .ledger
            .violations
            .iter()
            .find(|v| v.property == property)
            .cloned()
        else {
            return false;
        };
        let mut record = u.choices.record().to_vec();
        trim_zeros(&mut record);
        let candidate = Candidate {
            choices: record,
            steps: u.step,
            draws: u.guest_draws,
            tick_starts: u.tick_starts.clone(),
            violation,
            trace: u.trace.clone(),
        };
        if candidate.smaller_than(&self.best) {
            self.best = candidate;
            true
        } else {
            false
        }
    }

    fn delete_ticks(&mut self) {
        for k in [8, 4, 2, 1] {
            let mut i = self.best.tick_starts.len();
            while i >= k && !self.exhausted() {
                let len = self.best.choices.len();
                let starts = &self.best.tick_starts;
                let lo = starts[i - k].min(len);
                let hi = starts.get(i).copied().unwrap_or(len).min(len);
                if lo < hi {
                    let mut c = self.best.choices.clone();
                    c.drain(lo..hi);
                    if self.attempt(c) {
                        i = i.min(self.best.tick_starts.len());
                        continue;
                    }
                }
                i -= 1;
            }
        }
    }

    fn delete_blocks(&mut self) {
        for k in [8, 4, 2, 1] {
            let mut i = self.best.choices.len().saturating_sub(k);
            while !self.exhausted() && i + k <= self.best.choices.len() {
                let mut c = self.best.choices.clone();
                c.drain(i..i + k);
                if !self.attempt(c) && i == 0 {
                    break;
                }
                i = i
                    .saturating_sub(1)
                    .min(self.best.choices.len().saturating_sub(k));
            }
        }
    }

    fn zero_blocks(&mut self) {
        for k in [8, 4, 2, 1] {
            let mut i = 0;
            while !self.exhausted() && i + k <= self.best.choices.len() {
                if self.best.choices[i..i + k].iter().any(|&v| v != 0) {
                    let mut c = self.best.choices.clone();
                    c[i..i + k].fill(0);
                    self.attempt(c);
                }
                i += 1;
            }
        }
    }

    fn lower_values(&mut self) {
        let mut i = 0;
        while !self.exhausted() && i < self.best.choices.len() {
            let v = self.best.choices[i];
            if v != 0 && !self.attempt_value(i, 0) {
                let (mut lo, mut hi) = (0, v);
                while hi - lo > 1 && !self.exhausted() {
                    let mid = lo + (hi - lo) / 2;
                    if self.attempt_value(i, mid) {
                        hi = mid;
                    } else {
                        lo = mid;
                    }
                }
            }
            i += 1;
        }
    }

    fn attempt_value(&mut self, i: usize, v: u64) -> bool {
        if i >= self.best.choices.len() {
            return false;
        }
        let mut c = self.best.choices.clone();
        c[i] = v;
        self.attempt(c)
    }
}
