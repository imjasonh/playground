package ltxsql

import (
	"context"
	"errors"
	"fmt"
	"net"
	"net/http"
	"os"
	"os/exec"
	"strconv"
	"syscall"
	"time"
)

// ServerConfig describes the ltx-vfs-server process to run.
type ServerConfig struct {
	// Binary is the path of ltx-vfs-server.
	Binary string
	// Bucket is the object store: gs://bucket/prefix, s3://bucket/prefix, or a
	// directory.
	Bucket string
	// DB is the database's ID in the bucket.
	DB string
	// Tier2Slab is an optional file for the memory-mapped page cache. Leave it
	// empty to keep the cache on the heap.
	Tier2Slab string
	// StartTimeout is how long to wait for the server to answer /healthz. It
	// defaults to 10 seconds.
	StartTimeout time.Duration
}

// Server is a running ltx-vfs-server child process.
type Server struct {
	cmd    *exec.Cmd
	cancel context.CancelFunc
	done   chan struct{}
	url    string
}

// URL returns the server's base URL, which is the data source name for the
// "ltx" driver.
func (s *Server) URL() string { return s.url }

// StartServer runs ltx-vfs-server on a free loopback port and returns when it
// answers /healthz. The server inherits this process's environment, so the
// cloud credentials that the platform provides (the metadata server on Cloud
// Run, the AWS_* variables on Lambda) reach it unchanged. Its logs go to this
// process's standard error.
//
// The server stops when ctx ends or when Close is called.
func StartServer(ctx context.Context, cfg ServerConfig) (*Server, error) {
	port, err := freePort()
	if err != nil {
		return nil, fmt.Errorf("ltxsql: find a free port: %w", err)
	}
	args := []string{
		"--bucket", cfg.Bucket,
		"--db", cfg.DB,
		"--port", strconv.Itoa(port),
	}
	if cfg.Tier2Slab != "" {
		args = append(args, "--tier2-slab", cfg.Tier2Slab)
	}
	runCtx, cancel := context.WithCancel(ctx)
	cmd := exec.CommandContext(runCtx, cfg.Binary, args...)
	cmd.Stdout = os.Stderr
	cmd.Stderr = os.Stderr
	cmd.Cancel = func() error { return cmd.Process.Signal(syscall.SIGTERM) }
	cmd.WaitDelay = 5 * time.Second
	if err := cmd.Start(); err != nil {
		cancel()
		return nil, fmt.Errorf("ltxsql: start %s: %w", cfg.Binary, err)
	}
	s := &Server{
		cmd:    cmd,
		cancel: cancel,
		done:   make(chan struct{}),
		url:    "http://" + net.JoinHostPort("127.0.0.1", strconv.Itoa(port)),
	}
	var waitErr error
	go func() {
		waitErr = cmd.Wait()
		close(s.done)
	}()

	timeout := cfg.StartTimeout
	if timeout == 0 {
		timeout = 10 * time.Second
	}
	if err := s.waitHealthy(ctx, timeout); err != nil {
		s.Close()
		if errors.Is(err, errExited) {
			return nil, fmt.Errorf("ltxsql: ltx-vfs-server exited before it was ready: %w", waitErr)
		}
		return nil, err
	}
	return s, nil
}

var errExited = errors.New("process exited")

func (s *Server) waitHealthy(ctx context.Context, timeout time.Duration) error {
	ctx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	client := &http.Client{Timeout: time.Second}
	for {
		req, err := http.NewRequestWithContext(ctx, http.MethodGet, s.url+"/healthz", nil)
		if err != nil {
			return err
		}
		if res, err := client.Do(req); err == nil {
			res.Body.Close()
			if res.StatusCode == http.StatusOK {
				return nil
			}
		}
		timer := time.NewTimer(20 * time.Millisecond)
		select {
		case <-s.done:
			timer.Stop()
			return errExited
		case <-ctx.Done():
			timer.Stop()
			return fmt.Errorf("ltxsql: ltx-vfs-server not healthy after %s: %w", timeout, ctx.Err())
		case <-timer.C:
		}
	}
}

// Close stops the server with SIGTERM, and kills it if it hasn't exited after
// five seconds.
func (s *Server) Close() error {
	s.cancel()
	<-s.done
	return nil
}

func freePort() (int, error) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		return 0, err
	}
	defer l.Close()
	return l.Addr().(*net.TCPAddr).Port, nil
}
