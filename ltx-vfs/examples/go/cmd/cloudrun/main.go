// Command cloudrun serves the to-do list on Cloud Run, with the database in
// Cloud Storage. It runs ltx-vfs-server as a child process and queries it over
// loopback HTTP. See docs/cloud-run-go.md.
package main

import (
	"context"
	"database/sql"
	"errors"
	"net/http"
	"os"
	"os/signal"
	"syscall"
	"time"

	"github.com/chainguard-dev/clog"
	_ "github.com/chainguard-dev/clog/gcp/init"
	"github.com/imjasonh/playground/ltx-vfs/examples/go/internal/todos"
	"github.com/imjasonh/playground/ltx-vfs/examples/go/ltxsql"
	"github.com/sethvargo/go-envconfig"
)

type config struct {
	Port      string `env:"PORT, default=8080"`
	Bucket    string `env:"LTX_BUCKET, required"`
	DB        string `env:"LTX_DB, default=app"`
	ServerBin string `env:"LTX_SERVER_BIN, default=/usr/local/bin/ltx-vfs-server"`
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM, os.Interrupt)
	defer stop()
	var env config
	if err := envconfig.Process(ctx, &env); err != nil {
		clog.Fatal("config", "err", err)
	}
	if err := run(ctx, env); err != nil {
		clog.Fatal("run", "err", err)
	}
}

func run(ctx context.Context, env config) error {
	srv, err := ltxsql.StartServer(ctx, ltxsql.ServerConfig{
		Binary: env.ServerBin,
		Bucket: env.Bucket,
		DB:     env.DB,
	})
	if err != nil {
		return err
	}
	defer srv.Close()

	db, err := sql.Open("ltx", srv.URL())
	if err != nil {
		return err
	}
	defer db.Close()
	if err := todos.Migrate(ctx, db); err != nil {
		return err
	}

	httpSrv := &http.Server{
		Addr:              ":" + env.Port,
		Handler:           todos.Handler(db),
		ReadHeaderTimeout: 10 * time.Second,
	}
	go func() {
		<-ctx.Done()
		shutdownCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 8*time.Second)
		defer cancel()
		_ = httpSrv.Shutdown(shutdownCtx)
	}()
	clog.InfoContext(ctx, "serving", "port", env.Port)
	if err := httpSrv.ListenAndServe(); !errors.Is(err, http.ErrServerClosed) {
		return err
	}
	return nil
}
