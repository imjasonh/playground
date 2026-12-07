// Package core implements the core git-k8s controllers (repositories, merge,
// results, check-runs) and the combined mirror/results HTTP handler.
package core

import (
	"cmp"
	"net/http"
	"time"

	gitk8s "github.com/imjasonh/playground/git-k8s"
	"github.com/imjasonh/playground/git-k8s/config"
	"github.com/imjasonh/playground/git-k8s/internal/caller"
	"github.com/imjasonh/playground/git-k8s/internal/git"
	"github.com/imjasonh/playground/git-k8s/internal/mirror"
	"github.com/imjasonh/playground/kube"
)

// Config configures the core git-k8s controllers.
type Config struct {
	Mirror          *mirror.Mirror
	Checks          *caller.Checks
	Ident           *git.Identity
	InstallPolicies func() bool
	ResultsTimeout  time.Duration
	ResultsPoll     time.Duration
	ResultsRefetch  time.Duration
	Now             func() time.Time
}

// Options builds the kube.Controllers for the core git-k8s controllers and returns
// the combined HTTP handler serving /results/ and the git mirror.
func Options(cfg Config) ([]kube.Controller, http.Handler) {
	installPolicies := cfg.InstallPolicies
	if installPolicies == nil {
		installPolicies = func() bool { return false }
	}
	repos := &repositories{
		mirror:          cfg.Mirror,
		now:             cfg.Now,
		installPolicies: installPolicies(),
	}
	merge := &merger{
		mirror: cfg.Mirror,
		identFn: func() git.Identity {
			if cfg.Ident != nil {
				return *cfg.Ident
			}
			return git.Identity{Name: "git-k8s", Email: "git-k8s@users.noreply.github.com"}
		},
	}
	rs := &results{
		timeout: cmp.Or(cfg.ResultsTimeout, 10*time.Second),
		poll:    cmp.Or(cfg.ResultsPoll, 100*time.Millisecond),
		refetch: cmp.Or(cfg.ResultsRefetch, time.Second),
		checks:  cfg.Checks,
	}
	h := serve(cfg.Mirror, rs)
	opts := []kube.Controller{
		kube.Install(func() []byte {
			if !installPolicies() {
				return nil
			}
			repos.installPolicies = true
			return config.Policy
		}),
		kube.For[gitk8s.GitRepository](repos, kube.Named("repositories")),
		kube.For[gitk8s.GitBranch](merge, kube.Named("merge")),
		kube.For[resultsBranch](rs, kube.Named("results")),
		kube.For[branchResults](&checkRuns{}, kube.Named("check-runs")),
		kube.Serve(h),
	}
	return opts, h
}

// serve routes check results to the results endpoint and every other
// request to the mirror, because a program serves one handler. git's smart
// HTTP protocol sends no PUT requests, so the mirror still serves a
// repository in a namespace named results.
func serve(m http.Handler, rs *results) http.Handler {
	mux := http.NewServeMux()
	mux.Handle("PUT /results/", rs.handler())
	mux.Handle("/", m)
	return mux
}
