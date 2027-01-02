package store

import (
	"context"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sync"
	"syscall"
	"time"

	"github.com/benbjohnson/litestream"
	"github.com/superfly/ltx"

	"github.com/imjasonh/playground/cloudrun-sqlite/internal/observe"
)

// monitoredClient wraps a Litestream replica client with open prefetch and
// replica operation timing for /stats. For file:// replicas, it also
// serializes level > 0 writes across local instances with flock because
// upstream file.ReplicaClient writes through a shared filename+".tmp".
type monitoredClient struct {
	litestream.ReplicaClient
	fileLockPath string
	gets         latencies
	lists        latencies
	puts         latencies
}

var _ litestream.L0CreateOnlyReplicaClient = (*monitoredClient)(nil)

func (c *monitoredClient) SetL0CreateOnly(enabled bool) {
	_ = litestream.SetReplicaL0CreateOnly(c.ReplicaClient, enabled)
}

func (c *monitoredClient) L0CreateOnly() bool {
	cc, ok := c.ReplicaClient.(litestream.L0CreateOnlyReplicaClient)
	return ok && cc.L0CreateOnly()
}

func (c *monitoredClient) L0ConflictCount() int64 {
	return litestream.ReplicaL0ConflictCount(c.ReplicaClient)
}

func (c *monitoredClient) WriteLTXFile(ctx context.Context, level int, minTXID, maxTXID ltx.TXID, r io.Reader) (*ltx.FileInfo, error) {
	ctx, end := observe.Span(ctx, "replica.put")
	start := time.Now()
	if c.fileLockPath != "" && level > 0 {
		unlock, err := lockFile(c.fileLockPath)
		if err != nil {
			end(err)
			return nil, err
		}
		defer unlock()
	}
	info, err := c.ReplicaClient.WriteLTXFile(ctx, level, minTXID, maxTXID, r)
	d := time.Since(start)
	c.puts.add(d)
	observe.Measure(ctx, observe.ReplicaOperation, d, "op", "put")
	end(err)
	return info, err
}

func lockFile(path string) (func(), error) {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return nil, fmt.Errorf("create lock dir: %w", err)
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_RDWR, 0o600)
	if err != nil {
		return nil, fmt.Errorf("open write lock: %w", err)
	}
	if err := syscall.Flock(int(f.Fd()), syscall.LOCK_EX); err != nil {
		_ = f.Close()
		return nil, fmt.Errorf("acquire write lock: %w", err)
	}
	return func() {
		_ = syscall.Flock(int(f.Fd()), syscall.LOCK_UN)
		_ = f.Close()
	}, nil
}

func (c *monitoredClient) OpenLTXFile(ctx context.Context, level int, minTXID, maxTXID ltx.TXID, offset, size int64) (io.ReadCloser, error) {
	ctx, end := observe.Span(ctx, "replica.get")
	start := time.Now()
	rc, err := c.ReplicaClient.OpenLTXFile(ctx, level, minTXID, maxTXID, offset, size)
	d := time.Since(start)
	c.gets.add(d)
	observe.Measure(ctx, observe.ReplicaOperation, d, "op", "get")
	end(err)
	return rc, err
}

func (c *monitoredClient) LTXFiles(ctx context.Context, level int, seek ltx.TXID, useMetadata bool) (ltx.FileIterator, error) {
	ctx, end := observe.Span(ctx, "replica.list")
	start := time.Now()
	itr, err := c.ReplicaClient.LTXFiles(ctx, level, seek, useMetadata)
	if err != nil {
		d := time.Since(start)
		c.lists.add(d)
		observe.Measure(ctx, observe.ReplicaOperation, d, "op", "list")
		end(err)
		return nil, err
	}
	return &recordingIter{FileIterator: itr, start: start, done: func(d time.Duration, err error) {
		c.lists.add(d)
		observe.Measure(ctx, observe.ReplicaOperation, d, "op", "list")
		end(err)
	}}, nil
}

// recordingIter times a listing through Close, which is when the pages of
// results have been read.
type recordingIter struct {
	ltx.FileIterator
	start time.Time
	once  sync.Once
	done  func(time.Duration, error)
}

func (r *recordingIter) Close() error {
	err := r.FileIterator.Close()
	r.once.Do(func() {
		spanErr := err
		if spanErr == nil {
			spanErr = r.FileIterator.Err()
		}
		r.done(time.Since(r.start), spanErr)
	})
	return err
}
