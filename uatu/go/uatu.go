// Package uatu lets a Go test draw values that the uatu simulator chooses
// and report properties to it.
//
// Under uatu (GOOS=wasip1 GOARCH=wasm go test -exec 'uatu exec'), every
// draw is a choice that uatu records. uatu runs each test many times with
// different choices, and when a run fails, it shrinks the choices toward
// zero and replays the smallest failing run. Draws shrink toward their
// smallest value: [Intn] toward 0, [IntRange] toward lo, [Bool] and
// [Chance] toward false, and [Pick] toward the first item.
//
// Don't loop until a draw passes a filter. A shrunk run's draws go to zero,
// and a replay whose choices have run out draws zero every time, so such a
// loop may never end. Use [PickWhere] or a bounded [Find].
//
// Without uatu, draws come from a pseudo-random generator seeded from the
// UATU_SEED environment variable, or from a random seed that the package
// logs, so plain go test runs each test once with random values.
package uatu

import (
	"fmt"
	"testing"
)

const (
	kindAlways    = 0
	kindSometimes = 1
)

// Uint64 draws any uint64.
func Uint64() uint64 {
	return draw(0)
}

// Intn draws an int in [0, n). It panics if n <= 0.
func Intn(n int) int {
	if n <= 0 {
		panic(fmt.Sprintf("uatu.Intn: n = %d, want > 0", n))
	}
	return int(draw(uint64(n)))
}

// IntRange draws an int in [lo, hi]. It panics if hi < lo.
func IntRange(lo, hi int) int {
	if hi < lo {
		panic(fmt.Sprintf("uatu.IntRange: hi = %d < lo = %d", hi, lo))
	}
	// When the range covers every uint64, the bound wraps to 0, which
	// draws any uint64.
	return lo + int(draw(uint64(hi)-uint64(lo)+1))
}

// Bool draws a bool.
func Bool() bool {
	return draw(2) == 1
}

// Chance draws true with probability num/den. It draws nothing when the
// answer is certain. Chance panics if den <= 0.
func Chance(num, den int) bool {
	if den <= 0 {
		panic(fmt.Sprintf("uatu: Chance(%d, %d) needs den > 0", num, den))
	}
	if num <= 0 {
		return false
	}
	if num >= den {
		return true
	}
	return draw(uint64(den)) >= uint64(den-num)
}

// Float64 draws a float64 in [0, 1).
func Float64() float64 {
	return float64(draw(1<<53)) / (1 << 53)
}

// Pick draws one of items. It panics if items is empty.
func Pick[T any](items []T) T {
	if len(items) == 0 {
		panic("uatu.Pick: no items")
	}
	return items[Intn(len(items))]
}

// PickWhere draws one of the items for which pred returns true, with one
// draw. It returns false without drawing when none does. It shrinks toward
// the first matching item.
//
// Use it instead of drawing until an item passes a filter. uatu shrinks a
// run by lowering its draws toward zero, so a loop that retries until a
// draw passes can draw the same failing value forever while shrinking.
func PickWhere[T any](items []T, pred func(T) bool) (T, bool) {
	var matching []T
	for _, item := range items {
		if pred(item) {
			matching = append(matching, item)
		}
	}
	if len(matching) == 0 {
		var zero T
		return zero, false
	}
	return matching[Intn(len(matching))], true
}

// Find calls draw up to tries times and returns the first value for which
// pred returns true. It returns false when none does.
//
// Prefer drawing a value that can't fail the filter, or [PickWhere]. When
// only a filter will do, Find bounds the retries: while uatu shrinks a run,
// draw may keep returning the same value, and an unbounded loop never ends.
func Find[T any](tries int, draw func() T, pred func(T) bool) (T, bool) {
	for range tries {
		if v := draw(); pred(v) {
			return v, true
		}
	}
	var zero T
	return zero, false
}

// Bytes draws n bytes, one choice each. It panics if n < 0.
func Bytes(n int) []byte {
	if n < 0 {
		panic(fmt.Sprintf("uatu.Bytes: n = %d, want >= 0", n))
	}
	b := make([]byte, n)
	for i := range b {
		b[i] = byte(draw(256))
	}
	return b
}

// Always reports a property that must hold every time it is checked. When
// ok is false, it reports the failure to uatu and fails t with the
// formatted message.
func Always(t testing.TB, name string, ok bool, format string, args ...any) {
	t.Helper()
	if ok {
		assert(kindAlways, name, true, "")
		return
	}
	msg := fmt.Sprintf(format, args...)
	assert(kindAlways, name, false, msg)
	t.Fatalf("%s: %s", name, msg)
}

// Sometimes reports a property that must hold at least once across all of
// a test's runs. uatu fails the test when it never holds; without uatu,
// Sometimes does nothing.
func Sometimes(name string, ok bool) {
	assert(kindSometimes, name, ok, "")
}
