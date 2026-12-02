package uatu

import (
	"context"
	"fmt"
	"log/slog"
	"net/http"
	"sync"
	"testing"
	"time"

	"github.com/chainguard-dev/clog"
	"github.com/imjasonh/playground/kube"
	"github.com/imjasonh/playground/kube/k8s"
	uatu "github.com/imjasonh/playground/uatu/go"
	apierrors "k8s.io/apimachinery/pkg/api/errors"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/apis/meta/v1/unstructured"
	"k8s.io/apimachinery/pkg/runtime/schema"
)

// Counter is a custom resource whose reconciler increments status.count one
// step at a time toward spec.target (using RequeueAfter) and owns a ConfigMap
// mirroring spec.target. This stresses ownWrites (read-your-writes across
// lagged watches), informer relists (410 Gone), streaming vs paginated lists,
// and UID replacement on delete+recreate.
type Counter struct {
	kube.Object `kube:"group=uatu.example.dev"`
	Spec        CounterSpec   `json:"spec"`
	Status      CounterStatus `json:"status,omitzero"`
}

type CounterSpec struct {
	Target int `json:"target"`
}

type CounterStatus struct {
	Count              int              `json:"count,omitzero"`
	ObservedGeneration int64            `json:"observedGeneration,omitzero"`
	Conditions         []kube.Condition `json:"conditions,omitempty"`
}

var (
	counterGVR = schema.GroupVersionResource{Group: "uatu.example.dev", Version: "v1", Resource: "counters"}
	cmGVR      = schema.GroupVersionResource{Version: "v1", Resource: "configmaps"}
)

type counterReconciler struct {
	mu          sync.Mutex
	active      map[kube.Key]int
	concurrent  bool
	seenCounts  map[string][]int // uid -> status.count observed per reconcile
	regression  bool
	reconciles  int
	laggedReads int
	server      *apiServer
}

func (r *counterReconciler) Reconcile(ctx context.Context, c *Counter) error {
	key := c.Key()
	r.mu.Lock()
	r.reconciles++
	r.active[key]++
	if r.active[key] > 1 {
		r.concurrent = true
	}
	if prev := r.seenCounts[c.UID]; len(prev) > 0 {
		// Status.Count is only incremented when Target > Count, or decremented when Target < Count.
		// Track observations for diagnostics.
		_ = prev
	}
	r.seenCounts[c.UID] = append(r.seenCounts[c.UID], c.Status.Count)
	r.mu.Unlock()
	defer func() {
		r.mu.Lock()
		r.active[key]--
		r.mu.Unlock()
	}()

	if c.Spec.Target > 0 {
		cm := kube.Own(ctx, &k8s.ConfigMap{
			Object: kube.Meta(c.Name+"-cm", map[string]string{"counter": c.Name}),
			Data:   map[string]string{"target": fmt.Sprintf("%d", c.Spec.Target)},
		})
		if cm != nil && cm.Data["target"] == fmt.Sprintf("%d", c.Spec.Target) {
			r.mu.Lock()
			r.laggedReads++
			r.mu.Unlock()
		}
	}

	switch {
	case c.Status.Count < c.Spec.Target:
		c.Status.Count++
		kube.RequeueAfter(ctx, time.Millisecond)
	case c.Status.Count > c.Spec.Target:
		c.Status.Count--
		kube.RequeueAfter(ctx, time.Millisecond)
	}
	return nil
}

// TestUatuInformerAndOwnWrites runs a real kube.Manager against the
// k8s-backed simulated API server while injecting streaming-list toggles,
// watch drops, 410 Gone compactions, watch lag (exercising ownWrites),
// transient HTTP errors, and external create/update/delete/recreate operations.
func TestUatuInformerAndOwnWrites(t *testing.T) {
	srv := newAPIServer()
	streaming := uatu.Bool()
	srv.SetStreamingLists(streaming)

	rec := &counterReconciler{
		active:     map[kube.Key]int{},
		seenCounts: map[string][]int{},
		server:     srv,
	}

	m := &kube.Manager{
		Name:                  "counter-uatu",
		Namespace:             "default",
		DisableStreamingLists: !streaming && uatu.Bool(),
		DisableProtobuf:       true,
		Transport:             srv.Transport("replica-1"),
	}

	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	done := make(chan error, 1)
	go func() {
		done <- m.Run(ctx, kube.For[Counter](rec, kube.Workers(2), kube.Resync(0)))
	}()
	defer func() {
		cancel()
		if err := <-done; err != nil {
			t.Errorf("manager returned error: %v", err)
		}
	}()

	// Wait for CRD installation before creating custom resources.
	ok := waitUntil(t, 5*time.Second, func() bool {
		return srv.GetObject(schema.GroupVersionResource{
			Group: "apiextensions.k8s.io", Version: "v1", Resource: "customresourcedefinitions",
		}, "", "counters.uatu.example.dev") != nil
	})
	uatu.Always(t, "crd_installed", ok, "counters CRD was not installed")

	names := []string{"c0", "c1", "c2"}
	var (
		hitLag       bool
		hitDrop      bool
		hitCompact   bool
		hitRecreate  bool
		hitFault     bool
		faultEnabled bool
	)

	const maxSteps = 12
	for range maxSteps {
		if !uatu.Chance(4, 5) {
			break
		}
		name := uatu.Pick(names)
		switch uatu.Intn(7) {
		case 0: // Create or update target
			target := uatu.Intn(4)
			existing := srv.GetObject(counterGVR, "default", name)
			if existing == nil {
				_, _ = srv.SeedCreate(counterGVR, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Counter",
					"metadata":   map[string]any{"name": name, "namespace": "default"},
					"spec":       map[string]any{"target": int64(target)},
				}}, "ext")
			} else {
				_, _ = srv.SeedApply(counterGVR, "default", name, "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Counter",
					"metadata":   map[string]any{"name": name, "namespace": "default"},
					"spec":       map[string]any{"target": int64(target)},
				}})
			}
		case 1: // Delete (and optionally recreate with new UID!)
			if srv.GetObject(counterGVR, "default", name) != nil {
				_ = srv.SeedDelete(counterGVR, "default", name, metav1.DeleteOptions{})
				srv.RunGC()
				if uatu.Bool() {
					hitRecreate = true
					_, _ = srv.SeedCreate(counterGVR, &unstructured.Unstructured{Object: map[string]any{
						"apiVersion": "uatu.example.dev/v1",
						"kind":       "Counter",
						"metadata":   map[string]any{"name": name, "namespace": "default"},
						"spec":       map[string]any{"target": int64(uatu.Intn(3))},
					}}, "ext")
				}
			}
		case 2: // Toggle watch lag (tests ownWrites write-through cache!)
			lag := uatu.Bool()
			if lag {
				hitLag = true
			}
			srv.SetWatchLag("replica-1", lag)
		case 3: // Drop active watches mid-stream
			hitDrop = true
			srv.DropWatches()
		case 4: // Compact history + drop watches -> forces 410 Gone relist!
			hitCompact = true
			srv.Compact()
			srv.DropWatches()
		case 5: // Inject a transient 503 fault on the next write
			if !faultEnabled {
				faultEnabled = true
				hitFault = true
				var once sync.Once
				srv.SetFault(func(_ string, r *http.Request) *apierrors.StatusError {
					if r.Method == http.MethodPatch {
						var se *apierrors.StatusError
						once.Do(func() {
							se = apierrors.NewServiceUnavailable("injected transient 503")
						})
						return se
					}
					return nil
				})
			}
		case 6: // Advance virtual time so reconciles run
			time.Sleep(time.Duration(1+uatu.Intn(20)) * time.Millisecond)
		}
		time.Sleep(5 * time.Millisecond)
	}

	// Quiesce: clear faults, unlag watches, run GC, and wait for convergence.
	srv.SetFault(nil)
	srv.SetWatchLag("replica-1", false)
	srv.RunGC()

	converged := waitUntil(t, 15*time.Second, func() bool {
		srv.RunGC()
		counters := srv.ListObjects(counterGVR)
		expectedCMs := map[string]string{}
		for _, c := range counters {
			target, _, _ := unstructured.NestedInt64(c.Object, "spec", "target")
			count, _, _ := unstructured.NestedInt64(c.Object, "status", "count")
			obsGen, _, _ := unstructured.NestedInt64(c.Object, "status", "observedGeneration")
			if count != target || obsGen != c.GetGeneration() {
				return false
			}
			if !hasConditionTrue(c, "Synced") {
				return false
			}
			if target > 0 {
				expectedCMs[c.GetName()+"-cm"] = fmt.Sprintf("%d", target)
			}
		}
		cms := srv.ListObjects(cmGVR)
		if len(cms) != len(expectedCMs) {
			return false
		}
		for _, cm := range cms {
			want, ok := expectedCMs[cm.GetName()]
			if !ok {
				return false
			}
			got, _, _ := unstructured.NestedString(cm.Object, "data", "target")
			if got != want {
				return false
			}
		}
		return true
	})

	rec.mu.Lock()
	concurrent := rec.concurrent
	rec.mu.Unlock()

	uatu.Always(t, "no_concurrent_reconcile_same_key", !concurrent, "two workers reconciled the same Counter concurrently")
	uatu.Always(t, "converged_after_faults", converged, "counters and owned ConfigMaps did not converge after faults cleared")
	uatu.Sometimes("used_streaming_lists", streaming)
	uatu.Sometimes("used_paginated_lists", !streaming)
	uatu.Sometimes("injected_watch_lag", hitLag)
	uatu.Sometimes("injected_watch_drop", hitDrop)
	uatu.Sometimes("injected_410_compact", hitCompact && srv.Stats().GoneErrors > 0)
	uatu.Sometimes("recreated_with_new_uid", hitRecreate)
	uatu.Sometimes("recovered_from_503", hitFault)
}

func hasConditionTrue(obj *unstructured.Unstructured, condType string) bool {
	conds, found, _ := unstructured.NestedSlice(obj.Object, "status", "conditions")
	if !found {
		return false
	}
	for _, raw := range conds {
		m, ok := raw.(map[string]any)
		if !ok {
			continue
		}
		if m["type"] == condType && m["status"] == "True" {
			return true
		}
	}
	return false
}
