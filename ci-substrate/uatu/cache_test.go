package uatu

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"sync"
	"testing"

	repb "github.com/bazelbuild/remote-apis/build/bazel/remote/execution/v2"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"

	"github.com/imjasonh/playground/ci-substrate/internal/blob"
	"github.com/imjasonh/playground/ci-substrate/internal/cache"
	"github.com/imjasonh/playground/ci-substrate/internal/digest"
	uatu "github.com/imjasonh/playground/uatu/go"
)

type simOrigin struct {
	mu              sync.Mutex
	blobs           map[string][]byte
	allow           map[string]map[string]bool // instance -> hash -> allowed
	fetches         int
	poisonNext      bool
	failNext        bool
	sawOriginPoison bool
	sawOriginDenied bool
}

func (o *simOrigin) Fetch(_ context.Context, instanceName string, d *repb.Digest) ([]byte, error) {
	o.mu.Lock()
	defer o.mu.Unlock()
	o.fetches++
	if !o.allow[instanceName][d.GetHash()] {
		o.sawOriginDenied = true
		return nil, status.Errorf(codes.PermissionDenied, "instance %q denied %s", instanceName, d.GetHash())
	}
	if o.failNext {
		o.failNext = false
		return nil, status.Error(codes.Unavailable, "origin transient error")
	}
	b, ok := o.blobs[d.GetHash()]
	if !ok {
		return nil, status.Error(codes.NotFound, "blob not in origin")
	}
	if o.poisonNext {
		o.poisonNext = false
		o.sawOriginPoison = true
		bad := append([]byte(nil), b...)
		if len(bad) > 0 {
			bad[0] ^= 0xff
		} else {
			bad = []byte("x")
		}
		return bad, nil
	}
	return append([]byte(nil), b...), nil
}

// TestUatuCacheAndBlobEviction exercises cache.Cache and blob.Store LRU
// eviction under multi-tenant reads, unauthorized origin denials, origin
// poisoning, local bitrot/poisoning, and size-bounded eviction.
func TestUatuCacheAndBlobEviction(t *testing.T) {
	ctx := t.Context()

	// Create 6 distinct blobs of 64..128 bytes with a tight store limit so LRU
	// eviction triggers regularly.
	const maxBytes = 256
	local := blob.NewMemoryStoreWithLimit(maxBytes)

	origin := &simOrigin{
		blobs: map[string][]byte{},
		allow: map[string]map[string]bool{
			"tenant-a": {},
			"tenant-b": {},
		},
	}

	type item struct {
		d    *repb.Digest
		data []byte
	}
	items := make([]item, 6)
	for i := range items {
		sz := 64 + i*12
		data := bytes.Repeat([]byte{byte('A' + i)}, sz)
		d := digest.FromBytes(data)
		items[i] = item{d: d, data: data}
		origin.blobs[d.GetHash()] = data
		// tenant-a can access all 6 blobs; tenant-b can only access even blobs
		// at origin (though once verified in local disk, content-addressed hits
		// are shared).
		origin.allow["tenant-a"][d.GetHash()] = true
		if i%2 == 0 {
			origin.allow["tenant-b"][d.GetHash()] = true
		}
	}

	c := cache.New(local, origin)

	var (
		sawLocalHit        bool
		sawCrossTenantHit  bool
		sawLocalCorruption bool
		sawEviction        bool
	)

	for step := 0; step < 30 && uatu.Chance(7, 8); step++ {
		idx := uatu.Intn(len(items))
		it := items[idx]
		inst := "tenant-a"
		if uatu.Bool() {
			inst = "tenant-b"
		}

		// Occasionally inject origin poison, origin transient failure, or local
		// bitrot before Get.
		action := uatu.Intn(8)
		corruptedThisStep := false
		switch action {
		case 0:
			origin.mu.Lock()
			origin.poisonNext = true
			origin.mu.Unlock()
		case 1:
			origin.mu.Lock()
			origin.failNext = true
			origin.mu.Unlock()
		case 2:
			if local.Has(it.d) {
				corrupt := append([]byte(nil), it.data...)
				corrupt[0] ^= 0x55
				_ = local.OverwriteRaw(it.d, corrupt)
				corruptedThisStep = true
				sawLocalCorruption = true
			}
		}

		wasLocal := local.Has(it.d)
		got, fromLocal, err := c.Get(ctx, inst, it.d)
		if err == nil {
			// Core safety invariant: Cache.Get NEVER returns unverified/corrupt bytes.
			uatu.Always(t, "returned_bytes_verified", digest.Verify(it.d, got) == nil && bytes.Equal(got, it.data),
				"step %d: Get(%s, %s) returned corrupt bytes", step, inst, it.d.GetHash())
			if fromLocal {
				sawLocalHit = true
				if inst == "tenant-b" && idx%2 == 1 {
					sawCrossTenantHit = true
				}
			}
		} else {
			// If tenant-b requested an odd blob not cached locally, origin must
			// reject with PermissionDenied.
			if inst == "tenant-b" && idx%2 == 1 && !wasLocal {
				uatu.Always(t, "unauthorized_origin_denied", status.Code(err) == codes.PermissionDenied,
					"step %d: expected PermissionDenied, got %v", step, err)
			}
		}

		// Store usage must stay bounded at or below maxBytes and match the exact
		// sum of stored blob sizes.
		usage := local.Usage()
		var exactBytes int64
		for _, cand := range items {
			if local.Has(cand.d) {
				exactBytes += cand.d.GetSizeBytes()
			}
		}
		uatu.Always(t, "blob_store_usage_bounded", usage >= 0 && usage <= maxBytes,
			"step %d: blob store usage=%d outside [0,%d]", step, usage, maxBytes)
		uatu.Always(t, "blob_store_usage_exact", usage == exactBytes,
			"step %d: blob store usage=%d != exact sum %d", step, usage, exactBytes)
		if local.Evictions() > 0 {
			sawEviction = true
		}

		// If local corruption was injected and tenant-a reads it, cache must
		// drop the poisoned local copy and re-fetch clean bytes from origin.
		if corruptedThisStep && inst == "tenant-a" && err == nil {
			uatu.Always(t, "poison_rejected_counted", c.Stats().PoisonRejected > 0,
				"step %d: local corruption was not counted in PoisonRejected", step)
		}
	}

	// Verify PutReader rejects truncated and corrupt streams without modifying
	// store state or Usage().
	usageBefore := local.Usage()
	badPayload := []byte("putreader-test-payload")
	badDigest := digest.FromBytes(badPayload)
	uatu.Always(t, "putreader_rejects_short", local.PutReader(badDigest, bytes.NewReader(badPayload[:5])) != nil,
		"PutReader accepted truncated stream")
	uatu.Always(t, "putreader_rejects_corrupt", local.PutReader(badDigest, bytes.NewReader(bytes.Repeat([]byte("z"), len(badPayload)))) != nil,
		"PutReader accepted corrupt stream")
	uatu.Always(t, "putreader_reject_leaves_usage_unchanged", local.Usage() == usageBefore && !local.Has(badDigest),
		"failed PutReader modified store usage (%d -> %d) or stored blob", usageBefore, local.Usage())

	// Verify concurrent singleflight coalescing for same instance vs separate
	// authorization for different instances on a cold blob.
	coldBytes := []byte("cold-concurrent-blob-payload")
	coldDigest := digest.FromBytes(coldBytes)
	origin.mu.Lock()
	origin.blobs[coldDigest.GetHash()] = coldBytes
	origin.allow["tenant-a"][coldDigest.GetHash()] = true
	origin.allow["tenant-b"][coldDigest.GetHash()] = false
	origin.poisonNext = false
	origin.failNext = false
	origin.mu.Unlock()

	var wg sync.WaitGroup
	errs := make([]error, 3)
	wg.Add(3)
	go func() {
		defer wg.Done()
		_, _, errs[0] = c.Get(ctx, "tenant-b", coldDigest)
	}()
	go func() {
		defer wg.Done()
		b, _, err := c.Get(ctx, "tenant-a", coldDigest)
		if err == nil && !bytes.Equal(b, coldBytes) {
			err = errors.New("mismatch")
		}
		errs[1] = err
	}()
	go func() {
		defer wg.Done()
		b, _, err := c.Get(ctx, "tenant-a", coldDigest)
		if err == nil && !bytes.Equal(b, coldBytes) {
			err = errors.New("mismatch")
		}
		errs[2] = err
	}()
	wg.Wait()
	uatu.Always(t, "concurrent_authorized_succeeds", errs[1] == nil && errs[2] == nil,
		"concurrent tenant-a Gets failed: %v, %v", errs[1], errs[2])
	if errs[0] != nil {
		uatu.Always(t, "concurrent_unauthorized_denied", status.Code(errs[0]) == codes.PermissionDenied,
			"tenant-b Get error = %v, want PermissionDenied", errs[0])
	}

	uatu.Sometimes("cache_local_hit", sawLocalHit)
	uatu.Sometimes("cache_cross_tenant_local_hit", sawCrossTenantHit)
	uatu.Sometimes("cache_local_corruption_recovered", sawLocalCorruption && c.Stats().PoisonRejected > 0)
	uatu.Sometimes("cache_origin_poison_rejected", origin.sawOriginPoison)
	uatu.Sometimes("cache_origin_denied_unauthorized", origin.sawOriginDenied)
	uatu.Sometimes("blob_store_evicted", sawEviction)
	_ = fmt.Sprintf
}
