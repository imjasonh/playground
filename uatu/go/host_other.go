//go:build !wasip1

package uatu

import (
	"context"
	"log/slog"
	"math/rand/v2"
	"sync"

	"github.com/sethvargo/go-envconfig"
)

var (
	rngOnce sync.Once
	rngMu   sync.Mutex
	rng     *rand.Rand
)

type config struct {
	Seed *uint64 `env:"UATU_SEED"`
}

func newRand() *rand.Rand {
	var cfg config
	seed := rand.Uint64()
	switch err := envconfig.Process(context.Background(), &cfg); {
	case err != nil:
		slog.Warn("uatu: ignoring UATU_SEED", "error", err)
	case cfg.Seed != nil:
		seed = *cfg.Seed
	}
	slog.Info("uatu: not running under uatu; drawing pseudo-random values", "UATU_SEED", seed)
	return rand.New(rand.NewPCG(seed, 0))
}

func draw(bound uint64) uint64 {
	rngOnce.Do(func() { rng = newRand() })
	rngMu.Lock()
	defer rngMu.Unlock()
	if bound == 0 {
		return rng.Uint64()
	}
	return rng.Uint64N(bound)
}

func assert(uint32, string, bool, string) {}
