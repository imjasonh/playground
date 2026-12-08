// Command gh-reconciler runs the stateless GitHub event reconciler and
// ci-substrate CloudEvents wakeup ingress.
//
// It listens on ADDR (default :8080) and serves:
//   - POST /webhooks/github  GitHub pull_request / push / check_run webhooks
//   - POST /events           ci-substrate CloudEvents 1.0 completion wakeups
//   - GET  /healthz          liveness probe
//
// See ci-substrate/docs/reconciler.md for deployment and wiring details.
package main

import (
	"context"
	"errors"
	"log/slog"
	"net/http"
	"os"
	"os/signal"
	"strings"
	"syscall"
	"time"

	"github.com/sethvargo/go-envconfig"

	"github.com/imjasonh/playground/ci-substrate/internal/reconciler"
)

type config struct {
	Addr            string        `env:"ADDR,default=:8080"`
	CASHTTPAddr     string        `env:"CAS_HTTP_ADDR,required"`
	CASToken        string        `env:"CAS_TOKEN,required"`
	Instance        string        `env:"INSTANCE,default=tenant-a"`
	CheckName       string        `env:"CHECK_NAME,default=ci-substrate"`
	Targets         string        `env:"TARGETS,default=//..."`
	Flags           string        `env:"FLAGS"`
	BazelVersion    string        `env:"BAZEL_VERSION"`
	FallbackEnv     string        `env:"FALLBACK_ENV,default=bazel-driver"`
	FallbackCmd     string        `env:"FALLBACK_CMD,default=bazel-driver-run"`
	RequeueInterval time.Duration `env:"REQUEUE_INTERVAL,default=5m"`
	OrphanTimeout   time.Duration `env:"ORPHAN_TIMEOUT,default=10m"`
	Workers         int           `env:"WORKERS,default=4"`
	GitHubAPIBase   string        `env:"GITHUB_API_BASE,default=https://api.github.com"`
	GitHubTokenFile string        `env:"GITHUB_TOKEN_FILE"`
	WebhookSecret   string        `env:"GITHUB_WEBHOOK_SECRET"`
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	defer stop()

	var cfg config
	if err := envconfig.Process(ctx, &cfg); err != nil {
		slog.Error("parsing config", "err", err)
		os.Exit(1)
	}

	casClient := &reconciler.CASClient{
		BaseURL: cfg.CASHTTPAddr,
		Token:   cfg.CASToken,
	}
	ghClient := &reconciler.HTTPGitHubClient{
		BaseURL: cfg.GitHubAPIBase,
		TokenFunc: func(_ context.Context) (string, error) {
			if cfg.GitHubTokenFile == "" {
				return "", nil
			}
			b, err := os.ReadFile(cfg.GitHubTokenFile)
			if err != nil {
				return "", err
			}
			return strings.TrimSpace(string(b)), nil
		},
	}

	rec := reconciler.New(reconciler.Config{
		Instance:        cfg.Instance,
		CheckName:       cfg.CheckName,
		Targets:         splitCSV(cfg.Targets),
		Flags:           splitCSV(cfg.Flags),
		BazelVersion:    cfg.BazelVersion,
		FallbackEnv:     cfg.FallbackEnv,
		FallbackCmd:     cfg.FallbackCmd,
		RequeueInterval: cfg.RequeueInterval,
		OrphanTimeout:   cfg.OrphanTimeout,
		WebhookSecret:   cfg.WebhookSecret,
	}, casClient, ghClient)
	rec.Start(ctx, cfg.Workers)

	srv := &http.Server{
		Addr:              cfg.Addr,
		Handler:           rec.Handler(),
		ReadHeaderTimeout: 10 * time.Second,
	}

	go func() {
		<-ctx.Done()
		shutCtx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
		defer cancel()
		_ = srv.Shutdown(shutCtx)
		rec.Close()
	}()

	slog.Info("gh-reconciler listening", "addr", cfg.Addr, "cas", cfg.CASHTTPAddr, "instance", cfg.Instance)
	if err := srv.ListenAndServe(); err != nil && !errors.Is(err, http.ErrServerClosed) {
		slog.Error("server error", "err", err)
		os.Exit(1)
	}
}

func splitCSV(raw string) []string {
	if strings.TrimSpace(raw) == "" {
		return nil
	}
	var out []string
	for _, s := range strings.Split(raw, ",") {
		if s = strings.TrimSpace(s); s != "" {
			out = append(out, s)
		}
	}
	return out
}
