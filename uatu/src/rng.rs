//! Deterministic PRNG (`Xoshiro256**` seeded via `SplitMix64`).
//!
//! Pure-Rust, zero external dependencies, `Clone + PartialEq + Eq + Serialize`
//! so every universe snapshot captures the exact PRNG state and can fork
//! deterministically into independent child timelines.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct DetRng {
    s: [u64; 4],
}

impl DetRng {
    /// Seed from a single 64-bit seed using SplitMix64.
    pub fn from_seed(mut seed: u64) -> Self {
        let mut next_sm = || {
            seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        Self {
            s: [next_sm(), next_sm(), next_sm(), next_sm()],
        }
    }

    /// Derive an independent child PRNG for a forked timeline branch.
    pub fn fork(&mut self, branch_salt: u64) -> Self {
        let mixed = self.next_u64() ^ branch_salt.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        Self::from_seed(mixed)
    }

    pub fn next_u64(&mut self) -> u64 {
        let result = (self.s[1].wrapping_mul(5)).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;

        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];

        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);

        result
    }

    pub fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }

    /// Uniform integer in `0..bound` (panics if `bound == 0`).
    pub fn gen_range(&mut self, bound: usize) -> usize {
        assert!(bound > 0, "gen_range bound must be > 0");
        let bound_u64 = bound as u64;
        // Rejection sampling to avoid modulo bias.
        let threshold = bound_u64.wrapping_neg() % bound_u64;
        loop {
            let r = self.next_u64();
            if r >= threshold {
                return (r % bound_u64) as usize;
            }
        }
    }

    /// Uniform integer in `lo..=hi`.
    pub fn gen_range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        assert!(lo <= hi);
        let span = (hi as i128 - lo as i128 + 1) as u64;
        if span == 0 {
            return self.next_u64() as i64;
        }
        let offset = self.gen_range(span as usize) as i64;
        lo.wrapping_add(offset)
    }

    /// Returns `true` with probability `num / den`.
    pub fn chance(&mut self, num: u32, den: u32) -> bool {
        assert!(den > 0);
        if num == 0 {
            return false;
        }
        if num >= den {
            return true;
        }
        self.gen_range(den as usize) < num as usize
    }

    pub fn fill_bytes(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(8) {
            let v = self.next_u64().to_le_bytes();
            chunk.copy_from_slice(&v[..chunk.len()]);
        }
    }
}
