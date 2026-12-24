//! Draws values that the [uatu](https://github.com/imjasonh/playground/tree/main/uatu)
//! simulator chooses, and reports properties to it, from Rust tests.
//!
//! Under uatu (`cargo test --target wasm32-wasip1` with `uatu exec` as the
//! target's runner), every draw is a choice that uatu records. uatu runs
//! each test many times with different choices, and when a run fails, it
//! shrinks the choices toward zero and replays the smallest failing run.
//! Draws shrink toward their smallest value: [`range`] toward its low end,
//! [`bool`] and [`chance`] toward `false`, and [`pick`] toward the first
//! item.
//!
//! Don't loop until a draw passes a filter. A shrunk run's draws go to
//! zero, and a replay whose choices have run out draws zero every time, so
//! such a loop may never end. Use [`pick_where`] or a bounded [`find`].
//!
//! Elsewhere, draws come from a pseudo-random generator seeded from the
//! `UATU_SEED` environment variable, or from a random seed that the crate
//! prints, so plain `cargo test` runs each test once with random values.
//!
//! To replay a failure that uatu found without uatu, export the values its
//! draws returned with `UATU_EXPORT` (see uatu's README), then run the test
//! under [`replay`] with them, or set `UATU_CHOICES` to the exported file.
//! In a replay, each draw returns the next value, reduced modulo the draw's
//! bound, and draws past the end return zero, as they do under uatu.

use std::cell::RefCell;
use std::ops::{Bound, RangeBounds};

#[cfg(all(target_arch = "wasm32", target_os = "wasi"))]
#[path = "host_wasi.rs"]
mod host;

#[cfg(not(all(target_arch = "wasm32", target_os = "wasi")))]
#[path = "host_native.rs"]
mod host;

/// Recorded values that draws return in order.
struct Choices {
    values: Vec<u64>,
    next: usize,
}

impl Choices {
    fn new(values: Vec<u64>) -> Self {
        Choices { values, next: 0 }
    }

    fn draw(&mut self, bound: u64) -> u64 {
        let v = self.values.get(self.next).copied().unwrap_or(0);
        self.next += 1;
        if bound == 0 {
            v
        } else {
            v % bound
        }
    }
}

thread_local! {
    static REPLAY: RefCell<Option<Choices>> = const { RefCell::new(None) };
}

fn draw(bound: u64) -> u64 {
    REPLAY
        .with_borrow_mut(|r| r.as_mut().map(|c| c.draw(bound)))
        .unwrap_or_else(|| host::draw(bound))
}

/// Runs `f` with this thread's draws returning `choices` in order, then
/// restores the draws as they were. A draw returns the next value modulo
/// its bound, and zero once `choices` runs out. Draws on other threads
/// aren't replayed; [`spawn_blocking`] runs its closure inline while a
/// replay is active, so its draws are.
///
/// ```
/// let v = uatu_sdk::replay(&[7, 12], || (uatu_sdk::range(0..10), uatu_sdk::u64()));
/// assert_eq!(v, (7, 12));
/// ```
pub fn replay<R>(choices: &[u64], f: impl FnOnce() -> R) -> R {
    struct Restore(Option<Choices>);
    impl Drop for Restore {
        fn drop(&mut self) {
            REPLAY.set(self.0.take());
        }
    }
    let _restore = Restore(REPLAY.replace(Some(Choices::new(choices.to_vec()))));
    f()
}

#[cfg(all(feature = "tokio", not(target_family = "wasm")))]
fn replaying() -> bool {
    REPLAY.with_borrow(Option::is_some)
}

/// Parses a `.choices` file that `UATU_EXPORT` wrote: one number per line.
/// Blank lines and lines that start with `#` are skipped.
///
/// # Panics
///
/// Panics on a line that isn't a number.
pub fn parse_choices(text: &str) -> Vec<u64> {
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| {
            l.parse()
                .unwrap_or_else(|e| panic!("uatu::parse_choices: {l:?}: {e}"))
        })
        .collect()
}

#[cfg(feature = "tokio")]
mod blocking;
#[cfg(feature = "tokio")]
pub use blocking::spawn_blocking;

const KIND_ALWAYS: u32 = 0;
const KIND_SOMETIMES: u32 = 1;

/// An integer type that [`range`] can draw.
pub trait Int: Copy + private::Sealed {
    #[doc(hidden)]
    const MIN: i128;
    #[doc(hidden)]
    const MAX: i128;
    #[doc(hidden)]
    fn to_i128(self) -> i128;
    #[doc(hidden)]
    fn from_i128(v: i128) -> Self;
}

mod private {
    pub trait Sealed {}
}

macro_rules! impl_int {
    ($($t:ty),*) => {$(
        impl private::Sealed for $t {}
        impl Int for $t {
            const MIN: i128 = <$t>::MIN as i128;
            const MAX: i128 = <$t>::MAX as i128;
            fn to_i128(self) -> i128 {
                self as i128
            }
            fn from_i128(v: i128) -> Self {
                v as $t
            }
        }
    )*};
}

impl_int!(i8, i16, i32, i64, isize, u8, u16, u32, u64, usize);

/// Draws any `u64`.
pub fn u64() -> u64 {
    draw(0)
}

/// Draws an integer in `range`, such as `0..n` or `1..=6`.
///
/// # Panics
///
/// Panics if `range` is empty.
pub fn range<T: Int>(range: impl RangeBounds<T>) -> T {
    let lo = match range.start_bound() {
        Bound::Included(&v) => v.to_i128(),
        Bound::Excluded(&v) => v.to_i128() + 1,
        Bound::Unbounded => T::MIN,
    };
    let hi = match range.end_bound() {
        Bound::Included(&v) => v.to_i128(),
        Bound::Excluded(&v) => v.to_i128() - 1,
        Bound::Unbounded => T::MAX,
    };
    assert!(lo <= hi, "uatu::range: empty range {lo}..={hi}");
    // A span of 2^64 wraps to 0, which draws any u64.
    let span = (hi - lo + 1) as u64;
    T::from_i128(lo + i128::from(draw(span)))
}

/// Draws a bool.
pub fn bool() -> bool {
    draw(2) == 1
}

/// Draws `true` with probability `num / den`. Draws nothing when the answer
/// is certain.
///
/// # Panics
///
/// Panics if `den` is 0.
pub fn chance(num: u32, den: u32) -> bool {
    assert!(den > 0, "uatu::chance: den = 0");
    if num == 0 {
        return false;
    }
    if num >= den {
        return true;
    }
    draw(u64::from(den)) >= u64::from(den - num)
}

/// Draws an `f64` in `[0, 1)`.
pub fn f64() -> f64 {
    draw(1 << 53) as f64 / (1u64 << 53) as f64
}

/// Draws one of `items`.
///
/// # Panics
///
/// Panics if `items` is empty.
pub fn pick<T>(items: &[T]) -> &T {
    assert!(!items.is_empty(), "uatu::pick: no items");
    &items[range(0..items.len())]
}

/// Draws one of the items in `items` for which `pred` returns true, with
/// one draw, or returns `None` without drawing when none does. Shrinks
/// toward the first matching item.
///
/// Use it instead of drawing until an item passes a filter. uatu shrinks a
/// run by lowering its draws toward zero, so a loop that retries until a
/// draw passes can draw the same failing value forever while shrinking.
pub fn pick_where<T>(items: &[T], mut pred: impl FnMut(&T) -> bool) -> Option<&T> {
    let matching: Vec<&T> = items.iter().filter(|item| pred(item)).collect();
    if matching.is_empty() {
        return None;
    }
    Some(matching[range(0..matching.len())])
}

/// Calls `draw` up to `tries` times and returns the first value for which
/// `pred` returns true, or `None` when none does.
///
/// Prefer drawing a value that can't fail the filter, or [`pick_where`].
/// When only a filter will do, `find` bounds the retries: while uatu
/// shrinks a run, `draw` may keep returning the same value, and an
/// unbounded loop never ends. Handle `None`, for example by returning
/// early from the test.
pub fn find<T>(
    tries: usize,
    mut draw: impl FnMut() -> T,
    mut pred: impl FnMut(&T) -> bool,
) -> Option<T> {
    (0..tries).map(|_| draw()).find(|v| pred(v))
}

/// Draws `n` bytes, one choice each.
pub fn bytes(n: usize) -> Vec<u8> {
    (0..n).map(|_| draw(256) as u8).collect()
}

/// Reports a property that must hold every time it is checked. When `ok`
/// is false, it reports the failure to uatu and panics with the name and
/// the formatted message, as [`assert!`] does.
///
/// ```
/// let (got, want) = (3, 3);
/// uatu_sdk::always!("sum_matches", got == want, "got {got}, want {want}");
/// ```
#[macro_export]
macro_rules! always {
    ($name:expr, $ok:expr $(,)?) => {
        $crate::__always($name, $ok, ::std::string::String::new)
    };
    ($name:expr, $ok:expr, $($arg:tt)+) => {
        $crate::__always($name, $ok, || ::std::format!($($arg)+))
    };
}

#[doc(hidden)]
#[track_caller]
pub fn __always(name: &str, ok: bool, detail: impl FnOnce() -> String) {
    if ok {
        host::assert(KIND_ALWAYS, name, true, "");
        return;
    }
    let detail = detail();
    host::assert(KIND_ALWAYS, name, false, &detail);
    if detail.is_empty() {
        panic!("{name}");
    }
    panic!("{name}: {detail}");
}

/// Reports a property that must hold at least once across all of a test's
/// runs. uatu fails the test when it never holds; elsewhere, `sometimes`
/// does nothing.
pub fn sometimes(name: &str, ok: bool) {
    host::assert(KIND_SOMETIMES, name, ok, "");
}

#[cfg(test)]
mod tests {
    #[test]
    fn replay_returns_choices_then_zeros() {
        let got = super::replay(&[3, 25, 1], || {
            (
                super::range(0..10),
                super::range(0..10),
                super::bool(),
                super::u64(),
            )
        });
        assert_eq!(got, (3, 5, true, 0));
    }

    #[test]
    fn replay_restores_draws() {
        let inner = super::replay(&[1, 2], || {
            let nested = super::replay(&[9], || super::range(0..10u64));
            (nested, super::range(0..10u64))
        });
        assert_eq!(inner, (9, 1));
        assert!(super::REPLAY.with_borrow(|r| r.is_none()));
    }

    #[test]
    fn parse_choices_skips_comments() {
        let text = "# uatu draws of t\n600\n\n 7 \n";
        assert_eq!(super::parse_choices(text), vec![600, 7]);
    }

    use super::*;

    #[test]
    fn draws_stay_in_range() {
        for _ in 0..1000 {
            let n = range(0..7usize);
            assert!(n < 7, "range(0..7) = {n}");
            let n = range(-3..=3i64);
            assert!((-3..=3).contains(&n), "range(-3..=3) = {n}");
            let n: u8 = range(250..);
            assert!(n >= 250, "range(250..) = {n}");
            let f = f64();
            assert!((0.0..1.0).contains(&f), "f64() = {f}");
            let s = *pick(&["a", "b"]);
            assert!(s == "a" || s == "b", "pick = {s}");
        }
        assert_eq!(bytes(5).len(), 5);
    }

    #[test]
    fn pick_where_draws_only_matching_items() {
        let items = [1, 2, 3, 4, 5, 6];
        for _ in 0..1000 {
            let n = *pick_where(&items, |n| n % 2 == 0).unwrap();
            assert!(n % 2 == 0, "pick_where(even) = {n}");
        }
        assert_eq!(pick_where(&items, |&n| n > 6), None);
        assert_eq!(pick_where(&items, |&n| n == 4), Some(&4));
    }

    #[test]
    fn find_stops_after_its_tries() {
        let mut calls = 0;
        let got = find(
            5,
            || {
                calls += 1;
                0
            },
            |&v| v > 0,
        );
        assert_eq!((got, calls), (None, 5));
        let mut n = 0;
        assert_eq!(
            find(
                10,
                || {
                    n += 1;
                    n
                },
                |&v| v == 3
            ),
            Some(3)
        );
        assert_eq!(find(0, || 1, |_| true), None);
    }

    #[test]
    fn full_width_ranges_draw_any_value() {
        let _: i64 = range(..);
        let _: u64 = range(..);
        let _: u64 = range(0..=u64::MAX);
    }

    #[test]
    fn certain_chances() {
        for _ in 0..100 {
            assert!(!chance(0, 10));
            assert!(chance(10, 10));
            assert!(chance(11, 10));
        }
    }

    #[test]
    fn chance_rate() {
        let n = (0..10000).filter(|_| chance(1, 4)).count();
        assert!(
            (2000..=3000).contains(&n),
            "chance(1, 4) was true {n} times in 10000"
        );
    }

    #[test]
    #[should_panic(expected = "empty range")]
    fn empty_range_panics() {
        let _ = range(3..3);
    }

    #[test]
    #[should_panic(expected = "den = 0")]
    fn zero_den_panics() {
        chance(1, 0);
    }

    #[test]
    #[should_panic(expected = "no items")]
    fn pick_from_nothing_panics() {
        let empty: [u8; 0] = [];
        pick(&empty);
    }

    #[test]
    fn always_passes_when_ok() {
        always!("holds", true, "unused {}", 1);
        always!("holds_bare", true);
        sometimes("anything", false);
    }

    #[test]
    #[should_panic(expected = "breaks: x = 3")]
    fn always_panics_with_the_message() {
        always!("breaks", false, "x = {}", 3);
    }

    #[test]
    #[should_panic(expected = "bare")]
    fn always_panics_without_a_message() {
        always!("bare", false);
    }
}
