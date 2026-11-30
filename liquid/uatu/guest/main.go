// Command guest runs a liquid simulation script under uatu.
//
// The harness in ../ builds this program for GOOS=wasip1 and writes a JSON
// [script] to its stdin. The program runs the script against the sim package
// and writes a JSON [report] of what it measured to stdout. The harness, not
// this program, decides whether the measurements break a property, so a
// change to a property needs no new guest. A panic in the sim package exits
// with status 2, which the harness reports as a failure.
package main

import (
	"encoding/json"
	"log/slog"
	"math"
	"os"

	"github.com/imjasonh/playground/liquid/internal/sim"
)

// script is a tank and a list of things to do to it.
type script struct {
	Seed         uint64  `json:"seed"`
	Width        float64 `json:"width"`
	Height       float64 `json:"height"`
	Scene        int     `json:"scene"`
	MaxParticles int     `json:"max_particles"`
	Ops          []op    `json:"ops"`
}

// op is one action. Kind selects which of the other fields it reads.
type op struct {
	// Kind is "brush", "step", "resize", "gravity", or "shake".
	Kind string `json:"kind"`
	// Tool is a sim.Tool, for "brush".
	Tool int `json:"tool,omitempty"`
	// X and Y are the brush position, the new tank size, the gravity
	// direction, or the shake direction.
	X float64 `json:"x,omitempty"`
	Y float64 `json:"y,omitempty"`
	// VX and VY are the brush velocity.
	VX float64 `json:"vx,omitempty"`
	VY float64 `json:"vy,omitempty"`
	// Radius is the brush radius.
	Radius float64 `json:"radius,omitempty"`
	// Steps is how many steps of sim.StepDuration a "step" runs.
	Steps int `json:"steps,omitempty"`
	// Speed is the shake speed.
	Speed float64 `json:"speed,omitempty"`
}

// report is what the program measured after every step.
type report struct {
	Initial   int `json:"initial"`
	Particles int `json:"particles"`
	MaxSeen   int `json:"max_seen"`
	Steps     int `json:"steps"`
	// Outside is the farthest any particle was outside the tank, in h.
	Outside float64 `json:"outside"`
	// NonFinite counts particle coordinates that were NaN or infinite.
	NonFinite int `json:"non_finite"`
	// MaxSpeed is the fastest particle speed, in h/s, and SpeedCap is the
	// sim's Params.MaxSpeed.
	MaxSpeed float64 `json:"max_speed"`
	SpeedCap float64 `json:"speed_cap"`
	// Poured is how many particles the pour tool added.
	Poured int `json:"poured"`
}

func main() {
	var s script
	if err := json.NewDecoder(os.Stdin).Decode(&s); err != nil {
		slog.Error("decode script", "err", err)
		os.Exit(1)
	}
	if err := json.NewEncoder(os.Stdout).Encode(run(s)); err != nil {
		slog.Error("encode report", "err", err)
		os.Exit(1)
	}
}

func run(s script) report {
	w := sim.New(s.Width, s.Height, s.Seed)
	w.MaxParticles = s.MaxParticles
	w.Populate(sim.Scenes[s.Scene%len(sim.Scenes)])
	r := report{Initial: w.Len(), MaxSeen: w.Len(), SpeedCap: w.Params.MaxSpeed}
	for _, o := range s.Ops {
		switch o.Kind {
		case "brush":
			w.Brush = sim.Brush{
				Tool:   sim.Tool(o.Tool),
				Pos:    sim.Vec{X: o.X, Y: o.Y},
				Vel:    sim.Vec{X: o.VX, Y: o.VY},
				Radius: o.Radius,
			}
		case "step":
			for range o.Steps {
				before := w.Len()
				w.Step(sim.StepDuration)
				r.Steps++
				r.Poured += w.Len() - before
				measure(w, &r)
			}
		case "resize":
			w.Resize(o.X, o.Y)
		case "gravity":
			w.Gravity = sim.Vec{X: o.X, Y: o.Y}
		case "shake":
			w.Shake(sim.Vec{X: o.X, Y: o.Y}, o.Speed)
		}
	}
	r.Particles = w.Len()
	return r
}

func measure(w *sim.World, r *report) {
	r.MaxSeen = max(r.MaxSeen, w.Len())
	for i := range w.X {
		x, y := w.X[i], w.Y[i]
		finite := true
		for _, v := range []float64{x, y, w.VX[i], w.VY[i]} {
			if math.IsNaN(v) || math.IsInf(v, 0) {
				r.NonFinite++
				finite = false
			}
		}
		// JSON has no NaN or infinity, so the report leaves these out.
		if !finite {
			continue
		}
		r.Outside = max(r.Outside, -x, x-w.Width, -y, y-w.Height)
		r.MaxSpeed = max(r.MaxSpeed, math.Hypot(w.VX[i], w.VY[i]))
	}
}
