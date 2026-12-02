package uatu

import (
	"context"
	"fmt"
	"log/slog"
	"net/http"
	"runtime"
	"sync"
	"testing"
	"time"

	"github.com/chainguard-dev/clog"
	"github.com/imjasonh/playground/kube"
	uatu "github.com/imjasonh/playground/uatu/go"
	apierrors "k8s.io/apimachinery/pkg/api/errors"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/apis/meta/v1/unstructured"
	"k8s.io/apimachinery/pkg/runtime/schema"
)

// TestUatuDegradedAPIServer simulates real degraded Kubernetes API server and
// etcd failure modes and verifies that kube ALWAYS recovers and converges once
// the cluster heals (no dropped retries, no permanently wedged informers or
// ownWrites, no poisoned sibling objects):
//   - Ambiguous writes: etcd commits the mutation, client receives 504 Timeout
//   - Read-only etcd (NOSPACE): reads/watches succeed while all writes fail 500
//   - In-band watch ERROR events (410 Expired / 500 InternalError)
//   - Truncated / corrupt JSON watch frames (io.ErrUnexpectedEOF)
//   - Streaming lists cut before k8s.io/initial-events-end (maxListCuts fallback)
//   - High API server latency (etcd fsync stalls)
//   - Undecodable / schema-drifted object in etcd alongside healthy siblings,
//     followed by repairing the corrupt object
func TestUatuDegradedAPIServer(t *testing.T) {
	srv := newAPIServer()

	// Optionally cut the first 8 streaming lists before the initial-events-end
	// bookmark so at least one of the 2 informers reliably hits maxListCuts (3)
	// and falls back to paginated lists.
	cutInitial := uatu.Chance(1, 3)
	if cutInitial {
		srv.SetCutStreamingLists(8)
	}

	rec := &counterReconciler{
		active:     map[kube.Key]int{},
		seenCounts: map[string][]int{},
		server:     srv,
	}

	m := &kube.Manager{
		Name:            "degraded-uatu",
		Namespace:       "default",
		DisableProtobuf: true,
		Transport:       srv.Transport("r1"),
	}
	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	done := make(chan error, 1)
	go func() {
		done <- m.Run(ctx, kube.For[Counter](rec, kube.Workers(2), kube.Resync(0)))
	}()
	defer func() {
		srv.SetFault(nil)
		srv.SetAmbiguousWrite(nil)
		srv.SetLatency(0)
		cancel()
		if err := <-done; err != nil {
			t.Errorf("manager error: %v", err)
		}
	}()

	crdGVR := schema.GroupVersionResource{Group: "apiextensions.k8s.io", Version: "v1", Resource: "customresourcedefinitions"}
	ok := waitUntil(t, 15*time.Second, func() bool {
		return srv.GetObject(crdGVR, "", "counters.uatu.example.dev") != nil
	})
	uatu.Always(t, "crd_installed", ok, "counters CRD was not installed")

	names := []string{"d0", "d1"}
	// Seed d0 so every run has an active object to degrade against.
	_, err := srv.SeedCreate(counterGVR, &unstructured.Unstructured{Object: map[string]any{
		"apiVersion": "uatu.example.dev/v1",
		"kind":       "Counter",
		"metadata":   map[string]any{"name": "d0", "namespace": "default"},
		"spec":       map[string]any{"target": int64(2)},
	}}, "ext")
	if err != nil {
		t.Fatalf("seed d0: %v", err)
	}

	var (
		hitAmbiguous     bool
		hitReadOnlyEtcd  bool
		hitWatchError    bool
		hitCorruptFrame  bool
		hitCorruptObject bool
		hitHighLatency   bool
		corruptActive    bool
	)

	const maxSteps = 12
	for range maxSteps {
		if !uatu.Chance(4, 5) {
			break
		}
		name := uatu.Pick(names)
		switch uatu.Intn(8) {
		case 0: // Mutate a healthy Counter
			target := int64(uatu.Intn(4))
			if srv.GetObject(counterGVR, "default", name) == nil {
				_, _ = srv.SeedCreate(counterGVR, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Counter",
					"metadata":   map[string]any{"name": name, "namespace": "default"},
					"spec":       map[string]any{"target": target},
				}}, "ext")
			} else {
				_, _ = srv.SeedApply(counterGVR, "default", name, "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Counter",
					"metadata":   map[string]any{"name": name, "namespace": "default"},
					"spec":       map[string]any{"target": target},
				}})
			}
		case 1: // Ambiguous write: commit succeeds in etcd, client gets 504 Timeout!
			hitAmbiguous = true
			var once sync.Once
			srv.SetAmbiguousWrite(func(_ string, r *http.Request) *apierrors.StatusError {
				if r.Method == http.MethodPatch || r.Method == http.MethodDelete {
					var se *apierrors.StatusError
					once.Do(func() {
						se = apierrors.NewTimeoutError("etcdserver: request timed out after commit", 0)
					})
					return se
				}
				return nil
			})
		case 2: // Read-only etcd (NOSPACE): reads/watches work, all writes fail 500
			hitReadOnlyEtcd = true
			srv.SetFault(func(_ string, r *http.Request) *apierrors.StatusError {
				if r.Method != http.MethodGet {
					return apierrors.NewInternalError(fmt.Errorf("etcdserver: mvcc: database space exceeded"))
				}
				return nil
			})
			time.Sleep(50 * time.Millisecond)
			srv.SetFault(nil)
		case 3: // In-band watch ERROR event (410 Expired or 500 InternalError)
			hitWatchError = true
			if uatu.Bool() {
				srv.Compact()
				srv.SendWatchError(apierrors.NewResourceExpired("too old resource version"))
			} else {
				srv.SendWatchError(apierrors.NewInternalError(fmt.Errorf("watch cache error")))
			}
		case 4: // Truncated / corrupt JSON frame mid-watch (io.ErrUnexpectedEOF)
			hitCorruptFrame = true
			srv.CorruptWatches()
		case 5: // Inject an undecodable object ("d-bad") alongside healthy d0/d1!
			hitCorruptObject = true
			corruptActive = true
			srv.SeedRaw(counterGVR, &unstructured.Unstructured{Object: map[string]any{
				"metadata": map[string]any{"name": "d-bad", "namespace": "default"},
				"spec":     map[string]any{"target": "not-an-integer"},
			}})
			if uatu.Bool() {
				// Also force a relist while d-bad is in etcd (exercises raw fallback in relist!)
				srv.Compact()
				srv.DropWatches()
			}
		case 6: // High API server latency (etcd fsync stall)
			if runtime.GOOS == "wasip1" {
				hitHighLatency = true
				srv.SetLatency(500 * time.Millisecond)
				time.Sleep(1200 * time.Millisecond)
				srv.SetLatency(0)
			}
		case 7: // Delete a Counter (or repair d-bad)
			if corruptActive && uatu.Bool() {
				corruptActive = false
				srv.SeedRaw(counterGVR, &unstructured.Unstructured{Object: map[string]any{
					"metadata": map[string]any{"name": "d-bad", "namespace": "default"},
					"spec":     map[string]any{"target": int64(1)},
				}})
			} else if srv.GetObject(counterGVR, "default", name) != nil {
				_ = srv.SeedDelete(counterGVR, "default", name, metav1.DeleteOptions{})
				srv.RunGC()
			}
		}
		time.Sleep(10 * time.Millisecond)
	}

	// Clear all degraded-server faults and verify healthy objects converge
	// EVEN WHILE d-bad is still corrupt (one bad object must not poison siblings!).
	srv.SetFault(nil)
	srv.SetAmbiguousWrite(nil)
	srv.SetLatency(0)

	healthyConverged := waitUntil(t, 20*time.Second, func() bool {
		srv.RunGC()
		for _, name := range names {
			c := srv.GetObject(counterGVR, "default", name)
			if c == nil {
				continue
			}
			target, _, _ := unstructured.NestedInt64(c.Object, "spec", "target")
			count, _, _ := unstructured.NestedInt64(c.Object, "status", "count")
			obsGen, _, _ := unstructured.NestedInt64(c.Object, "status", "observedGeneration")
			if count != target || obsGen != c.GetGeneration() || !hasConditionTrue(c, "Synced") {
				return false
			}
			cm := srv.GetObject(cmGVR, "default", name+"-cm")
			if target > 0 {
				if cm == nil {
					return false
				}
				got, _, _ := unstructured.NestedString(cm.Object, "data", "target")
				if got != fmt.Sprintf("%d", target) {
					return false
				}
			} else if cm != nil {
				return false
			}
		}
		return true
	})

	// If d-bad is still corrupt, repair it now and verify it recovers and converges too!
	repairedConverged := true
	if corruptActive {
		srv.SeedRaw(counterGVR, &unstructured.Unstructured{Object: map[string]any{
			"metadata": map[string]any{"name": "d-bad", "namespace": "default"},
			"spec":     map[string]any{"target": int64(1)},
		}})
		repairedConverged = waitUntil(t, 15*time.Second, func() bool {
			c := srv.GetObject(counterGVR, "default", "d-bad")
			if c == nil {
				return false
			}
			count, _, _ := unstructured.NestedInt64(c.Object, "status", "count")
			obsGen, _, _ := unstructured.NestedInt64(c.Object, "status", "observedGeneration")
			return count == 1 && obsGen == c.GetGeneration() && hasConditionTrue(c, "Synced")
		})
	}

	uatu.Always(t, "healthy_converged_despite_degradation", healthyConverged,
		"healthy Counters did not converge after degraded API server faults cleared (or while corrupt sibling existed)")
	uatu.Always(t, "repaired_corrupt_object_converged", repairedConverged,
		"repaired d-bad Counter did not recover and converge after fixing its schema type")
	uatu.Sometimes("cut_streaming_lists_fallback", cutInitial && srv.Stats().Lists > 0)
	uatu.Sometimes("injected_ambiguous_write", hitAmbiguous)
	uatu.Sometimes("injected_readonly_etcd", hitReadOnlyEtcd)
	uatu.Sometimes("injected_inband_watch_error", hitWatchError)
	uatu.Sometimes("injected_corrupt_watch_frame", hitCorruptFrame)
	uatu.Sometimes("injected_corrupt_object", hitCorruptObject)
	if runtime.GOOS == "wasip1" {
		uatu.Sometimes("injected_high_latency", hitHighLatency)
	}
}
