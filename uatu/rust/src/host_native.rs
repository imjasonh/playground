//! Draws from a seeded pseudo-random generator outside uatu.

use std::collections::hash_map::RandomState;
use std::hash::BuildHasher;
use std::sync::Mutex;

static STATE: Mutex<Option<u64>> = Mutex::new(None);

fn seed() -> u64 {
    if let Some(seed) = std::env::var("UATU_SEED").ok().and_then(|s| s.parse().ok()) {
        return seed;
    }
    let seed = RandomState::new().hash_one(std::time::SystemTime::now());
    eprintln!("uatu: UATU_SEED={seed}");
    seed
}

/// Steps splitmix64.
fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

pub fn draw(bound: u64) -> u64 {
    let mut guard = STATE.lock().unwrap_or_else(|e| e.into_inner());
    let state = guard.get_or_insert_with(seed);
    let v = next(state);
    if bound == 0 {
        return v;
    }
    ((u128::from(v) * u128::from(bound)) >> 64) as u64
}

pub fn assert(_kind: u32, _name: &str, _ok: bool, _detail: &str) {}
