package sim

import (
	"math"
	"testing"

	uatu "github.com/imjasonh/playground/uatu/go"
)

// maxScriptSteps bounds the steps that TestUatuScript's step operations
// take. The script ends with one to four more, so that its last operation
// moves particles. Each step costs time in proportion to the particle
// count.
const maxScriptSteps = 10

// maxScriptOps bounds the operations in one TestUatuScript script.
const maxScriptOps = 6

// tenths draws a value in [lo, hi] with one decimal place, so logged
// scripts stay short.
func tenths(lo, hi int) float64 {
	return float64(uatu.IntRange(lo*10, hi*10)) / 10
}

// tankSize draws a tank up to 8 by 5 h. A bigger tank holds enough
// particles that a few steps, especially after a resize packs them
// together, take a long time under uatu.
func tankSize() (float64, float64) {
	return tenths(3, 8), tenths(3, 5)
}

// scriptReport is what TestUatuScript measures after every step.
type scriptReport struct {
	initial, maxSeen, steps, poured int
	// outside is the farthest any particle was outside the tank, in h.
	outside float64
	// nonFinite counts particle coordinates that were NaN or infinite.
	nonFinite int
	// maxSpeed is the fastest particle speed, in h/s.
	maxSpeed float64
}

func (r *scriptReport) measure(w *World) {
	r.maxSeen = max(r.maxSeen, w.Len())
	for i := range w.X {
		x, y := w.X[i], w.Y[i]
		finite := true
		for _, v := range []float64{x, y, w.VX[i], w.VY[i]} {
			if math.IsNaN(v) || math.IsInf(v, 0) {
				r.nonFinite++
				finite = false
			}
		}
		if !finite {
			continue
		}
		r.outside = max(r.outside, -x, x-w.Width, -y, y-w.Height)
		r.maxSpeed = max(r.maxSpeed, math.Hypot(w.VX[i], w.VY[i]))
	}
}

// TestUatuScript runs a drawn script of brush strokes, steps, resizes,
// gravity changes, and shakes against a drawn tank, and checks that every
// particle stays finite, inside the tank, and under the speed cap, and
// that only the pour tool adds particles. Under uatu it runs many scripts
// and shrinks the first that fails; under plain go test it runs one.
func TestUatuScript(t *testing.T) {
	width, height := tankSize()
	w := New(width, height, uint64(uatu.Intn(1<<16)))
	w.MaxParticles = 0
	if uatu.Intn(4) != 0 {
		w.MaxParticles = 1 + uatu.Intn(400)
	}
	scene := uatu.Pick(Scenes)
	w.Populate(scene)
	t.Logf("%vx%v tank, scene %v, max %d particles", width, height, scene, w.MaxParticles)
	r := scriptReport{initial: w.Len(), maxSeen: w.Len()}

	step := func(n int) {
		t.Logf("step %d", n)
		for range n {
			before := w.Len()
			w.Step(StepDuration)
			r.steps++
			r.poured += w.Len() - before
			r.measure(w)
		}
	}
	stepsLeft := maxScriptSteps
	// Drawing whether to go on before each operation, rather than a count
	// up front, lets the shrinker drop one operation by deleting its draws.
	for range maxScriptOps {
		if !uatu.Bool() {
			break
		}
		switch op := uatu.Intn(5); {
		case op == 0:
			w.Brush = Brush{
				Tool:   Tool(uatu.Intn(int(ToolPour) + 1)),
				Pos:    Vec{tenths(-2, 10), tenths(-2, 7)},
				Vel:    Vec{tenths(-60, 60), tenths(-60, 60)},
				Radius: tenths(0, 5),
			}
			t.Logf("brush %+v", w.Brush)
		case op == 1 && stepsLeft > 0:
			n := 1 + uatu.Intn(stepsLeft)
			stepsLeft -= n
			step(n)
		case op == 2:
			x, y := tankSize()
			t.Logf("resize %vx%v", x, y)
			w.Resize(x, y)
		case op == 1 || op == 3:
			w.Gravity = Vec{tenths(-1, 1), tenths(-1, 1)}
			t.Logf("gravity %v", w.Gravity)
		default:
			dir, speed := Vec{tenths(-1, 1), tenths(-1, 1)}, tenths(0, 30)
			t.Logf("shake %v at %v", dir, speed)
			w.Shake(dir, speed)
		}
	}
	step(min(max(stepsLeft, 1), 4))

	uatu.Always(t, "values_finite", r.nonFinite == 0, "%d non-finite values", r.nonFinite)
	uatu.Always(t, "particles_inside_tank", r.outside <= 0,
		"a particle was %v h outside the %vx%v tank", r.outside, w.Width, w.Height)
	uatu.Always(t, "speed_capped", r.maxSpeed <= w.Params.MaxSpeed*(1+1e-9),
		"a particle moved at %v h/s; the cap is %v", r.maxSpeed, w.Params.MaxSpeed)
	if w.MaxParticles > 0 {
		limit := max(r.initial, w.MaxParticles)
		uatu.Always(t, "pour_respects_max", r.maxSeen <= limit,
			"%d particles with MaxParticles=%d and %d at the start", r.maxSeen, w.MaxParticles, r.initial)
	}
	uatu.Always(t, "only_pour_adds", w.Len() == r.initial+r.poured,
		"%d particles, %d at the start and %d poured", w.Len(), r.initial, r.poured)
	uatu.Sometimes("poured", r.poured > 0)
	uatu.Sometimes("hit_speed_cap", r.maxSpeed >= w.Params.MaxSpeed)
}
