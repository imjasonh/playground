package uatu

import (
	"testing"
)

func TestDrawsStayInRange(t *testing.T) {
	for range 1000 {
		if n := Intn(7); n < 0 || n >= 7 {
			t.Fatalf("Intn(7) = %d", n)
		}
		if n := IntRange(-3, 3); n < -3 || n > 3 {
			t.Fatalf("IntRange(-3, 3) = %d", n)
		}
		if f := Float64(); f < 0 || f >= 1 {
			t.Fatalf("Float64() = %v", f)
		}
		if s := Pick([]string{"a", "b"}); s != "a" && s != "b" {
			t.Fatalf("Pick = %q", s)
		}
	}
	if got := len(Bytes(5)); got != 5 {
		t.Errorf("len(Bytes(5)) = %d", got)
	}
}

func TestPickWhere(t *testing.T) {
	items := []int{1, 2, 3, 4, 5, 6}
	even := func(n int) bool { return n%2 == 0 }
	for range 1000 {
		if n, ok := PickWhere(items, even); !ok || n%2 != 0 {
			t.Fatalf("PickWhere(even) = %d, %v", n, ok)
		}
	}
	if n, ok := PickWhere(items, func(n int) bool { return n > 6 }); ok {
		t.Errorf("PickWhere(> 6) = %d, true", n)
	}
}

func TestFind(t *testing.T) {
	calls := 0
	zero := func() int { calls++; return 0 }
	if _, ok := Find(5, zero, func(v int) bool { return v > 0 }); ok || calls != 5 {
		t.Errorf("Find over zeros = %v after %d calls, want false after 5", ok, calls)
	}
	n := 0
	count := func() int { n++; return n }
	if v, ok := Find(10, count, func(v int) bool { return v == 3 }); !ok || v != 3 {
		t.Errorf("Find(== 3) = %d, %v", v, ok)
	}
}

func TestIntRangeFullWidth(t *testing.T) {
	// The bound wraps to 0, which must not panic or divide by zero.
	_ = IntRange(-1<<63, 1<<63-1)
}

func TestChanceCertain(t *testing.T) {
	for range 100 {
		if Chance(0, 10) {
			t.Fatal("Chance(0, 10) = true")
		}
		if !Chance(10, 10) {
			t.Fatal("Chance(10, 10) = false")
		}
		if !Chance(11, 10) {
			t.Fatal("Chance(11, 10) = false")
		}
	}
}

func TestChanceRate(t *testing.T) {
	n := 0
	for range 10000 {
		if Chance(1, 4) {
			n++
		}
	}
	if n < 2000 || n > 3000 {
		t.Errorf("Chance(1, 4) was true %d times in 10000", n)
	}
}

func TestPanics(t *testing.T) {
	for name, f := range map[string]func(){
		"Intn(0)":        func() { Intn(0) },
		"IntRange(1, 0)": func() { IntRange(1, 0) },
		"Chance(1, 0)":   func() { Chance(1, 0) },
		"Pick(nil)":      func() { Pick[int](nil) },
		"Bytes(-1)":      func() { Bytes(-1) },
	} {
		t.Run(name, func(t *testing.T) {
			defer func() {
				if recover() == nil {
					t.Errorf("%s did not panic", name)
				}
			}()
			f()
		})
	}
}

type fakeTB struct {
	testing.TB
	failed string
}

func (f *fakeTB) Helper() {}

func (f *fakeTB) Fatalf(format string, args ...any) {
	f.failed = format
}

func TestAlways(t *testing.T) {
	tb := &fakeTB{}
	Always(tb, "holds", true, "unused")
	if tb.failed != "" {
		t.Errorf("Always(true) failed the test")
	}
	Always(tb, "breaks", false, "x = %d", 3)
	if tb.failed == "" {
		t.Errorf("Always(false) did not fail the test")
	}
	Sometimes("anything", false)
}
