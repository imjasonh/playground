package uatu

import (
	"context"
	"fmt"
	"log/slog"
	"net/http"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/chainguard-dev/clog"
	"github.com/imjasonh/playground/kube"
	uatu "github.com/imjasonh/playground/uatu/go"
	apierrors "k8s.io/apimachinery/pkg/api/errors"
	"k8s.io/apimachinery/pkg/apis/meta/v1/unstructured"
	"k8s.io/apimachinery/pkg/runtime/schema"
)

// TestUatuPartitionAndSplitBrain runs 3 kube.Manager replicas with Shards=3
// under asymmetric network partitions (blocking all API calls or only Lease
// renewals for a replica until its leases expire and other replicas take over,
// then healing the partition), plus watch lag and Eventf recording.
func TestUatuPartitionAndSplitBrain(t *testing.T) {
	if runtime.GOOS != "wasip1" && testing.Short() {
		t.Skip("partition test exercises 15s lease expiry; run under uatu or without -short")
	}

	srv := newAPIServer()
	state := &ledgerState{
		active:      map[kube.Key]string{},
		maxApplied:  map[string]int{},
		reconcilers: map[string]int{},
	}
	srv.SetOnWrite(func(gvr schema.GroupVersionResource, _ string, oldObj, newObj *unstructured.Unstructured) {
		if gvr != ledgerGVR || oldObj == nil || newObj == nil {
			return
		}
		oldApp, _, _ := unstructured.NestedInt64(oldObj.Object, "status", "applied")
		newApp, _, _ := unstructured.NestedInt64(newObj.Object, "status", "applied")
		if newApp < oldApp {
			state.mu.Lock()
			state.regressed = true
			state.mu.Unlock()
		}
	})

	var (
		partMu      sync.Mutex
		fullPart    = map[string]bool{} // replica -> all requests 503
		leasePart   = map[string]bool{} // replica -> only Lease writes 503
		partCounter int
	)

	srv.SetFault(func(clientID string, r *http.Request) *apierrors.StatusError {
		partMu.Lock()
		full := fullPart[clientID]
		leaseOnly := leasePart[clientID]
		partMu.Unlock()
		if full {
			return apierrors.NewServiceUnavailable("network partition")
		}
		if leaseOnly && strings.Contains(r.URL.Path, "/leases") && r.Method != http.MethodGet {
			return apierrors.NewServiceUnavailable("lease write partitioned")
		}
		return nil
	})

	var (
		hitFullPart  bool
		hitLeasePart bool
		hitHeal      bool
		hitSlowRec   bool
	)

	makeRec := func(id string) kube.Reconciler[Ledger] {
		return reconcilerFunc[Ledger](func(ctx context.Context, l *Ledger) error {
			state.mu.Lock()
			state.reconcilers[id]++
			state.mu.Unlock()

			partMu.Lock()
			isLeasePart := leasePart[id]
			partMu.Unlock()
			if runtime.GOOS == "wasip1" && isLeasePart && l.Status.Applied < l.Spec.Target {
				partMu.Lock()
				hitSlowRec = true
				partMu.Unlock()
				// Simulate a slow external call inside Reconcile while this
				// replica's Lease renewals are partitioned well past leaseDuration.
				time.Sleep(25 * time.Second)
			}

			if l.Status.Applied < l.Spec.Target {
				l.Status.Applied++
				kube.Eventf(ctx, kube.Normal, "Advanced", "applied %d/%d", l.Status.Applied, l.Spec.Target)
				kube.RequeueAfter(ctx, 20*time.Millisecond)
			}
			return nil
		})
	}

	type replica struct {
		cancel context.CancelFunc
		done   chan error
	}
	replicas := map[string]*replica{}
	ids := []string{"r1", "r2", "r3"}

	for _, id := range ids {
		ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
		m := &kube.Manager{
			Name:            "part-uatu",
			Namespace:       "default",
			LeaseNamespace:  "default",
			Shards:          3,
			DisableProtobuf: true,
			Transport:       srv.Transport(id),
		}
		done := make(chan error, 1)
		go func() {
			done <- m.Run(ctx, kube.For[Ledger](makeRec(id), kube.Workers(2), kube.Resync(0)))
		}()
		replicas[id] = &replica{cancel: cancel, done: done}
	}

	defer func() {
		partMu.Lock()
		clear(fullPart)
		clear(leasePart)
		partMu.Unlock()
		for _, id := range ids {
			srv.SetWatchLag(id, false)
		}
		for _, id := range ids {
			replicas[id].cancel()
			if err := <-replicas[id].done; err != nil {
				t.Errorf("replica %s error: %v", id, err)
			}
		}
	}()

	crdGVR := schema.GroupVersionResource{Group: "apiextensions.k8s.io", Version: "v1", Resource: "customresourcedefinitions"}
	ok := waitUntil(t, 20*time.Second, func() bool {
		return srv.GetObject(crdGVR, "", "ledgers.uatu.example.dev") != nil
	})
	uatu.Always(t, "crd_installed", ok, "ledgers CRD was not installed")

	ledgerNames := []string{"p0", "p1", "p2"}
	for _, name := range ledgerNames {
		_, err := srv.SeedCreate(ledgerGVR, &unstructured.Unstructured{Object: map[string]any{
			"apiVersion": "uatu.example.dev/v1",
			"kind":       "Ledger",
			"metadata":   map[string]any{"name": name, "namespace": "default"},
			"spec":       map[string]any{"target": int64(1 + uatu.Intn(3))},
		}}, "ext")
		if err != nil {
			t.Fatalf("seed ledger %s: %v", name, err)
		}
	}

	checkMonotonic := func() {
		for _, name := range ledgerNames {
			o := srv.GetObject(ledgerGVR, "default", name)
			if o == nil {
				continue
			}
			app, _, _ := unstructured.NestedInt64(o.Object, "status", "applied")
			state.mu.Lock()
			if int(app) < state.maxApplied[name] {
				state.regressed = true
			} else {
				state.maxApplied[name] = int(app)
			}
			state.mu.Unlock()
		}
	}

	// Wait for initial convergence so active shard holders are known and caught up.
	waitUntil(t, 20*time.Second, func() bool {
		for _, name := range ledgerNames {
			o := srv.GetObject(ledgerGVR, "default", name)
			if o == nil {
				return false
			}
			target, _, _ := unstructured.NestedInt64(o.Object, "spec", "target")
			app, _, _ := unstructured.NestedInt64(o.Object, "status", "applied")
			if app != target {
				return false
			}
		}
		return true
	})

	maxSteps := 8
	if runtime.GOOS != "wasip1" {
		maxSteps = 2
	}
	for range maxSteps {
		if !uatu.Chance(4, 5) {
			break
		}
		target := uatu.Pick(ids)
		switch uatu.Intn(5) {
		case 0: // Full partition of one replica (keep at least 1 unpartitioned)
			partMu.Lock()
			if len(fullPart) < 2 {
				fullPart[target] = true
				hitFullPart = true
				partCounter++
			}
			partMu.Unlock()
			srv.DropWatches()
		case 1: // Asymmetric partition: block Lease writes for an active reconciling replica and bump targets!
			state.mu.Lock()
			var activeIDs []string
			for _, id := range ids {
				if state.reconcilers[id] > 0 {
					activeIDs = append(activeIDs, id)
				}
			}
			state.mu.Unlock()
			if len(activeIDs) > 0 {
				target = uatu.Pick(activeIDs)
			}
			partMu.Lock()
			leasePart[target] = true
			hitLeasePart = true
			partMu.Unlock()
			for _, name := range ledgerNames {
				if o := srv.GetObject(ledgerGVR, "default", name); o != nil {
					cur, _, _ := unstructured.NestedInt64(o.Object, "spec", "target")
					if cur < 8 {
						_, _ = srv.SeedApply(ledgerGVR, "default", name, "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
							"apiVersion": "uatu.example.dev/v1",
							"kind":       "Ledger",
							"metadata":   map[string]any{"name": name, "namespace": "default"},
							"spec":       map[string]any{"target": cur + 2},
						}})
					}
				}
			}
			time.Sleep(100 * time.Millisecond)
		case 2: // Heal target replica
			partMu.Lock()
			if fullPart[target] || leasePart[target] {
				delete(fullPart, target)
				delete(leasePart, target)
				hitHeal = true
			}
			partMu.Unlock()
			srv.SetWatchLag(target, false)
		case 3: // Bump target on a Ledger + optionally lag a replica's watch
			name := uatu.Pick(ledgerNames)
			if o := srv.GetObject(ledgerGVR, "default", name); o != nil {
				cur, _, _ := unstructured.NestedInt64(o.Object, "spec", "target")
				if cur < 6 {
					_, _ = srv.SeedApply(ledgerGVR, "default", name, "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
						"apiVersion": "uatu.example.dev/v1",
						"kind":       "Ledger",
						"metadata":   map[string]any{"name": name, "namespace": "default"},
						"spec":       map[string]any{"target": cur + 1},
					}})
				}
			}
			if uatu.Bool() {
				srv.SetWatchLag(target, true)
			}
		case 4: // Advance virtual time past leaseDuration (16s) so expired leases are taken over!
			if runtime.GOOS == "wasip1" {
				time.Sleep(16 * time.Second)
			} else {
				time.Sleep(200 * time.Millisecond)
			}
		}
		checkMonotonic()
		time.Sleep(100 * time.Millisecond)
		checkMonotonic()
	}

	// Heal all partitions and watch lags, then verify full convergence.
	partMu.Lock()
	clear(fullPart)
	clear(leasePart)
	partMu.Unlock()
	for _, id := range ids {
		srv.SetWatchLag(id, false)
	}

	converged := waitUntil(t, 45*time.Second, func() bool {
		checkMonotonic()
		for _, name := range ledgerNames {
			o := srv.GetObject(ledgerGVR, "default", name)
			if o == nil {
				return false
			}
			target, _, _ := unstructured.NestedInt64(o.Object, "spec", "target")
			app, _, _ := unstructured.NestedInt64(o.Object, "status", "applied")
			obsGen, _, _ := unstructured.NestedInt64(o.Object, "status", "observedGeneration")
			if app != target || obsGen != o.GetGeneration() || !hasConditionTrue(o, "Synced") {
				return false
			}
		}
		// Verify all 3 shard leases have a live holder.
		leaseGVR := schema.GroupVersionResource{Group: "coordination.k8s.io", Version: "v1", Resource: "leases"}
		for i := range 3 {
			l := srv.GetObject(leaseGVR, "default", fmt.Sprintf("part-uatu-shard-%d", i))
			if l == nil {
				return false
			}
			holder, _, _ := unstructured.NestedString(l.Object, "spec", "holderIdentity")
			if holder == "" {
				return false
			}
		}
		return true
	})

	state.mu.Lock()
	regressed := state.regressed
	state.mu.Unlock()

	uatu.Always(t, "monotonic_status_across_partitions", !regressed,
		"status.applied regressed during/after asymmetric partition")
	uatu.Always(t, "converged_after_partitions", converged,
		"Ledgers or shard leases did not converge after partitions healed")
	uatu.Sometimes("full_partition_injected", hitFullPart)
	uatu.Sometimes("lease_only_partition_injected", hitLeasePart)
	uatu.Sometimes("partition_healed", hitHeal)
	if runtime.GOOS == "wasip1" {
		partMu.Lock()
		slow := hitSlowRec
		partMu.Unlock()
		uatu.Sometimes("slow_reconcile_during_partition", slow)
	}
	_ = partCounter
}

type reconcilerFunc[T any] func(ctx context.Context, obj *T) error

func (f reconcilerFunc[T]) Reconcile(ctx context.Context, obj *T) error { return f(ctx, obj) }
