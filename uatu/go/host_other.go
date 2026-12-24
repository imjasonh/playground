//go:build !wasip1

package uatu

import (
	"context"
	"fmt"
	"log/slog"
	"math/rand/v2"
	"os"
	"strconv"
	"strings"
	"sync"

	"github.com/sethvargo/go-envconfig"
)

var (
	rngOnce sync.Once
	rngMu   sync.Mutex
	rng     *rand.Rand
	// choices holds the values from UATU_CHOICES, which draws return in
	// order instead of drawing from rng.
	choices    []uint64
	replaying  bool
	nextChoice int
)

type choicesConfig struct {
	Choices string `env:"UATU_CHOICES"`
}

type seedConfig struct {
	Seed *uint64 `env:"UATU_SEED"`
}

func setup() {
	ctx := context.Background()
	var cc choicesConfig
	if err := envconfig.Process(ctx, &cc); err != nil {
		slog.Warn("uatu: ignoring UATU_CHOICES", "error", err)
	}
	if cc.Choices != "" {
		text, err := os.ReadFile(cc.Choices)
		if err != nil {
			panic(fmt.Sprintf("uatu: UATU_CHOICES: %v", err))
		}
		choices, err = parseChoices(string(text))
		if err != nil {
			panic(fmt.Sprintf("uatu: UATU_CHOICES=%s: %v", cc.Choices, err))
		}
		replaying = true
		slog.Info("uatu: not running under uatu; replaying recorded draws", "UATU_CHOICES", cc.Choices, "draws", len(choices))
		return
	}
	var sc seedConfig
	seed := rand.Uint64()
	if err := envconfig.Process(ctx, &sc); err != nil {
		slog.Warn("uatu: ignoring UATU_SEED", "error", err)
	} else if sc.Seed != nil {
		seed = *sc.Seed
	}
	slog.Info("uatu: not running under uatu; drawing pseudo-random values", "UATU_SEED", seed)
	rng = rand.New(rand.NewPCG(seed, 0))
}

// parseChoices parses a .choices file that uatu's UATU_EXPORT wrote: one
// number per line, skipping blank lines and lines that start with #.
func parseChoices(text string) ([]uint64, error) {
	var vs []uint64
	for _, line := range strings.Split(text, "\n") {
		line = strings.TrimSpace(line)
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		v, err := strconv.ParseUint(line, 10, 64)
		if err != nil {
			return nil, err
		}
		vs = append(vs, v)
	}
	return vs, nil
}

func draw(bound uint64) uint64 {
	rngOnce.Do(setup)
	rngMu.Lock()
	defer rngMu.Unlock()
	if replaying {
		// Like uatu, return zero past the end and reduce modulo the bound.
		var v uint64
		if nextChoice < len(choices) {
			v = choices[nextChoice]
		}
		nextChoice++
		if bound == 0 {
			return v
		}
		return v % bound
	}
	if bound == 0 {
		return rng.Uint64()
	}
	return rng.Uint64N(bound)
}

func assert(uint32, string, bool, string) {}
