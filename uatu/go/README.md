# uatu Go SDK

Package `uatu` lets a Go test draw values that the [uatu](../README.md)
simulator chooses, and report properties to it. Run the tests under uatu
with `go test -exec`, and uatu runs each test many times with different
draws. When a run fails, uatu shrinks the draws toward their smallest
values and prints the output of the smallest failing run.

## Write a test

```go
import uatu "github.com/imjasonh/playground/uatu/go"

func TestStack(t *testing.T) {
	var s Stack
	n := 0
	for uatu.Bool() {
		if uatu.Intn(3) == 0 && n > 0 {
			s.Pop()
			n--
		} else {
			s.Push(uatu.Intn(100))
			n++
		}
		uatu.Always(t, "len_matches", s.Len() == n, "Len() = %d, want %d", s.Len(), n)
	}
	uatu.Sometimes("pushed_three", n >= 3)
}
```

| Function | Draws | Shrinks toward |
|----------|-------|----------------|
| `Intn(n)` | an int in [0, n) | 0 |
| `IntRange(lo, hi)` | an int in [lo, hi] | `lo` |
| `Bool()` | a bool | `false` |
| `Chance(num, den)` | `true` with probability `num`/`den` | `false` |
| `Float64()` | a float64 in [0, 1) | 0 |
| `Pick(items)` | one of `items` | the first item |
| `PickWhere(items, pred)` | one of the `items` that pass `pred` | the first matching item |
| `Find(tries, draw, pred)` | the first of up to `tries` calls of `draw` that passes `pred` | what `draw` shrinks toward |
| `Bytes(n)` | `n` bytes | zero bytes |
| `Uint64()` | any uint64 | 0 |

`Always(t, name, ok, format, args...)` reports a property that must hold
each time the test checks it. When `ok` is false, the run fails, and
`Always` calls `t.Fatalf` with the message.
`Sometimes(name, ok)` reports a property that must hold in at least one
of a test's runs.

Draws shrink best when each one is small and the test decides whether to
continue before each step. A loop that draws `Bool()` before each step
lets the shrinker drop one step by deleting its draws. A count drawn up
front changes every later draw when it shrinks. A narrow range shrinks in
fewer replays than a wide one, so draw a 16-bit seed rather than a 64-bit
one when 16 bits is enough.

Don't loop on draws. A generator that draws until a value passes a
filter works on random draws, but uatu shrinks by lowering draws toward
zero, and a replay that runs out of choices draws zero every time, so the
loop may never end. Draw from the values that pass instead: a range that
can't fail the filter, `PickWhere`, or, when only a filter will do,
`Find`, which gives up after a number of tries. uatu ends a shrink replay
that makes 10 times the failing run's draws, at least 1000, counts it as
passing, and says how many replays did.

## Run the tests

Add the module with a `replace` directive, as
[`liquid/go.mod`](../../liquid/go.mod) does:

```bash
go mod edit -require=github.com/imjasonh/playground/uatu/go@v0.0.0 \
  -replace=github.com/imjasonh/playground/uatu/go=../uatu/go
```

Build uatu, then run the tests under it:

```bash
cargo build --release --manifest-path ../uatu/Cargo.toml
GOOS=wasip1 GOARCH=wasm go test -exec "$PWD/../uatu/target/release/uatu exec" ./...
```

The [uatu README](../README.md#go-tests) lists the environment variables
that set the number of runs, the seed, and the fuel, and the limits on
what a test can do under uatu. The test sees no environment variables
with `os.Getenv` unless `UATU_GUEST_ENV` names them. A failing run prints
a `UATU_REPLAY=...` command that replays it, and a `UATU_EXPORT=...`
command that writes the values its draws returned to a `.choices` file,
one per line.

Plain `go test` runs each test once. The draws come from a pseudo-random
generator seeded from `UATU_SEED`, or from a random seed that the package
logs, and `Sometimes` does nothing. When `UATU_CHOICES` names a
`.choices` file, draws return its values in order instead, across all
tests, so run only the one test with `go test -run '^TestName$'`.

## Test

```bash
cd uatu/go
go test ./...
```
