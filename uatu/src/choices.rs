//! Recorded choice sequences.
//!
//! Every decision in a run (the scheduler, faults, and the target's workload)
//! draws from one [`Choices`] stream. When recording, the values come from a
//! seeded [`DetRng`]. When replaying, they come from a saved sequence. Either
//! way the stream records the value that each draw used, so a run can be
//! replayed from that record alone, and the shrinker can edit the record and
//! replay it.
//!
//! Zero is always the simplest value: the first option of a pick, the low end
//! of a range, and "no" for [`Choices::chance`]. A replayed sequence that runs
//! out returns zeros, so deleting choices from a record still gives a valid,
//! usually simpler, run.

use crate::rng::DetRng;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
enum Source {
    Random(DetRng),
    Replay { values: Vec<u64>, pos: usize },
}

/// A deterministic stream of choices that records every value it hands out.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Choices {
    source: Source,
    record: Vec<u64>,
}

impl Choices {
    /// Draws random choices from a generator seeded with `seed`.
    pub fn from_seed(seed: u64) -> Self {
        Self {
            source: Source::Random(DetRng::from_seed(seed)),
            record: Vec::new(),
        }
    }

    /// Replays `values` in order. Each draw reduces its value modulo the
    /// draw's bound, and draws past the end return 0.
    pub fn replay(values: Vec<u64>) -> Self {
        Self {
            source: Source::Replay { values, pos: 0 },
            record: Vec::new(),
        }
    }

    /// Reports whether this stream replays a saved sequence.
    pub fn is_replay(&self) -> bool {
        matches!(self.source, Source::Replay { .. })
    }

    /// Moves a random stream onto a new generator derived from `salt`, so a
    /// forked timeline diverges from its parent. A replayed stream ignores
    /// forks: its sequence already holds the choices the fork made.
    pub fn fork(&mut self, salt: u64) {
        if let Source::Random(rng) = &mut self.source {
            *rng = rng.fork(salt);
        }
    }

    /// The values drawn so far, in order.
    pub fn record(&self) -> &[u64] {
        &self.record
    }

    /// The number of values drawn so far.
    pub fn len(&self) -> usize {
        self.record.len()
    }

    /// Reports whether no value has been drawn yet.
    pub fn is_empty(&self) -> bool {
        self.record.is_empty()
    }

    /// Draws a value in `[0, bound)`, or any `u64` when `bound` is 0.
    pub fn draw(&mut self, bound: u64) -> u64 {
        let v = match &mut self.source {
            Source::Random(rng) => {
                if bound == 0 {
                    rng.next_u64()
                } else {
                    // Rejection sampling avoids modulo bias.
                    let zone = u64::MAX - (u64::MAX % bound);
                    loop {
                        let x = rng.next_u64();
                        if x < zone {
                            break x % bound;
                        }
                    }
                }
            }
            Source::Replay { values, pos } => {
                let raw = values.get(*pos).copied().unwrap_or(0);
                *pos += 1;
                if bound == 0 {
                    raw
                } else {
                    raw % bound
                }
            }
        };
        self.record.push(v);
        v
    }

    pub fn next_u64(&mut self) -> u64 {
        self.draw(0)
    }

    pub fn next_u32(&mut self) -> u32 {
        self.draw(1 << 32) as u32
    }

    /// Picks a value in `[0, bound)`.
    ///
    /// # Panics
    ///
    /// Panics when `bound` is 0.
    pub fn gen_range(&mut self, bound: usize) -> usize {
        assert!(bound > 0, "Choices::gen_range bound must be > 0");
        self.draw(bound as u64) as usize
    }

    /// Picks a value in the inclusive range `[lo, hi]`. Returns `lo` without
    /// drawing when the range is empty or has one value.
    pub fn gen_range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        let span = (hi as i128 - lo as i128 + 1) as u128;
        let v = if span > u64::MAX as u128 {
            self.draw(0)
        } else {
            self.draw(span as u64)
        };
        (lo as i128 + v as i128) as i64
    }

    /// Returns true with probability `num / den`. A draw of 0 means false, so
    /// shrinking a choice toward 0 turns faults off. Makes no draw when the
    /// answer is certain.
    pub fn chance(&mut self, num: u32, den: u32) -> bool {
        if num == 0 {
            return false;
        }
        if num >= den {
            return true;
        }
        self.draw(den as u64) >= (den - num) as u64
    }

    /// Fills `out` with one draw per byte.
    pub fn fill_bytes(&mut self, out: &mut [u8]) {
        for b in out {
            *b = self.draw(256) as u8;
        }
    }
}

/// Drops trailing zeros, which a replay produces anyway when its sequence
/// runs out.
pub fn trim_zeros(values: &mut Vec<u64>) {
    while values.last() == Some(&0) {
        values.pop();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn draw_mix(c: &mut Choices) -> Vec<i64> {
        let mut out = Vec::new();
        for i in 0..200u32 {
            out.push(c.gen_range(7 + i as usize) as i64);
            out.push(c.gen_range_i64(-50, 50));
            out.push(c.chance(30 + i % 900, 1000) as i64);
            out.push(c.next_u32() as i64);
        }
        out
    }

    #[test]
    fn replaying_a_record_reproduces_the_run() {
        let mut rec = Choices::from_seed(9);
        let a = draw_mix(&mut rec);
        let mut rep = Choices::replay(rec.record().to_vec());
        let b = draw_mix(&mut rep);
        assert_eq!(a, b);
        assert_eq!(rec.record(), rep.record());
    }

    #[test]
    fn zero_is_the_simplest_choice() {
        let mut c = Choices::replay(Vec::new());
        assert_eq!(c.gen_range(10), 0);
        assert_eq!(c.gen_range_i64(-5, 5), -5);
        assert!(!c.chance(999, 1000));
        assert_eq!(c.next_u64(), 0);
        assert_eq!(c.len(), 4);
    }

    #[test]
    fn certain_chances_draw_nothing() {
        let mut c = Choices::from_seed(1);
        assert!(!c.chance(0, 1000));
        assert!(c.chance(1000, 1000));
        assert!(c.is_empty());
    }

    #[test]
    fn fork_diverges_when_recording_and_is_ignored_when_replaying() {
        let mut a = Choices::from_seed(5);
        let mut b = a.clone();
        b.fork(77);
        assert_ne!(
            (0..8).map(|_| a.next_u64()).collect::<Vec<_>>(),
            (0..8).map(|_| b.next_u64()).collect::<Vec<_>>()
        );

        let mut r = Choices::replay(vec![3, 4]);
        r.fork(77);
        assert!(r.is_replay());
        assert_eq!(r.next_u64(), 3);
    }
}
