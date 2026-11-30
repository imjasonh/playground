# liquid uatu harness

This crate tests liquid's particle simulation (`internal/sim`) with
[uatu](../../uatu). The guest is a Go program that `build.rs` compiles with
`GOOS=wasip1 GOARCH=wasm`. uatu adds edge coverage to it and runs it as a
WASI command guest.

Each operation runs the guest once. The harness generates a script and writes
it as JSON to the guest's stdin. The script holds a tank size, a scene, a
particle limit, and up to six brush, step, resize, gravity, and shake actions.
The guest runs the script and writes a JSON report of what it measured after
every step. The harness checks the report:

| Property | Kind | Holds when |
|----------|------|------------|
| `guest_exits_zero` | always | The guest exits 0. A Go panic exits 2, and the detail holds the stack trace |
| `guest_report_parses` | always | The report is valid JSON |
| `values_finite` | always | No position or velocity is NaN or infinite |
| `particles_inside_tank` | always | Every particle is inside the tank after every step |
| `speed_capped` | always | No particle is faster than `Params.MaxSpeed` |
| `pour_respects_max` | always | Pouring stops at `MaxParticles` |
| `only_pour_adds` | always | The count changes only by what the pour tool added |
| `poured`, `hit_speed_cap` | sometimes | Some run pours, and some run reaches the speed cap |

A run must finish in one poll's fuel, so a script runs at most 10 steps in a
tank up to 8 by 5 h.

## Run

You need Go and the Rust toolchain in `rust-toolchain.toml`.

```bash
cd liquid/uatu
cargo test --release
cargo run --release -- explore --seed 1 --branches 40 --steps 200 --shrink
cargo run --release -- replay /tmp/finding.json
```

CI runs `.github/scripts/test-uatu-app.sh liquid` when `liquid/` changes.

## Example findings

To try the harness, swap the height for the width in `collide()` in
`internal/sim/sim.go`:

```go
maxY := w.Width - wallMargin
```

An exploration finds it in the first branch, then shrinks the run from 296
choices over 13 ticks to one run of the guest:

```
--- Finding #1 [particles_inside_tank] at step 1 ---
detail: a particle was 0.08080689349838366 h outside the tank
trace tail:
  [s0001] w0 spawn 3.8x3 double max=1 seed=0: resize 3.1x3; step 4
```

An off-by-one in `Shake` (`for i := 0; i <= len(w.VX); i++`) panics. The
finding holds the Go stack trace:

```
--- Finding #1 [guest_exits_zero] at step 1 ---
detail: exit 2 running 3x3 dam max=1 seed=0: shake (-1,-1) 0; step 4
panic: runtime error: index out of range [21] with length 21

goroutine 1 [running]:
github.com/imjasonh/playground/liquid/internal/sim.(*World).Shake(...)
	github.com/imjasonh/playground/liquid/internal/sim/sim.go:282 +0x24
```
