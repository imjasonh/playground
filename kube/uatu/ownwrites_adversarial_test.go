package uatu

import (
	"context"
	"fmt"
	"log/slog"
	"runtime"
	"sync"
	"testing"
	"time"

	"github.com/chainguard-dev/clog"
	"github.com/imjasonh/playground/kube"
	"github.com/imjasonh/playground/kube/k8s"
	uatu "github.com/imjasonh/playground/uatu/go"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/apis/meta/v1/unstructured"
	"k8s.io/apimachinery/pkg/runtime/schema"
)

// TestUatuOwnWritesAdversarial specifically hammers store.go's ownWrites,
// flights, beginList/replace, and WatchSelector interactions:
//   - WatchSelector("env=prod") where external clients flip labels into and
//     out of the selector while watches are lagged
//   - External overwrites immediately after controller writes before watch catches up
//   - Controller deletes owned ConfigMap while external client immediately recreates
//     it with a new UID before watch delivers the DELETED event
//   - Watch lagged past maxOwnWriteAge (61s of virtual time on wasip1)
//   - 410 Gone relists overlapping in-flight writes
func TestUatuOwnWritesAdversarial(t *testing.T) {
	srv := newAPIServer()

	var (
		mu             sync.Mutex
		sawUnmatched   bool
		reconcileCount int
	)

	rec := reconcilerFunc[Counter](func(ctx context.Context, c *Counter) error {
		mu.Lock()
		reconcileCount++
		if c.Labels["env"] != "prod" {
			sawUnmatched = true
		}
		mu.Unlock()

		// Read our own owned ConfigMap via Get (reads through ownWrites!).
		cmName := c.Name + "-own"
		if c.Spec.Target > 0 {
			kube.Own(ctx, &k8s.ConfigMap{
				Object: kube.Meta(cmName, map[string]string{"env": "prod"}),
				Data:   map[string]string{"v": fmt.Sprintf("%d", c.Spec.Target)},
			})
		}
		c.Status.Count = c.Spec.Target
		return nil
	})

	m := &kube.Manager{
		Name:            "ownw-uatu",
		Namespace:       "default",
		DisableProtobuf: true,
		Transport:       srv.Transport("r1"),
	}
	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	done := make(chan error, 1)
	go func() {
		done <- m.Run(ctx, kube.For[Counter](rec, kube.WatchSelector("env=prod"), kube.Workers(2), kube.Resync(0)))
	}()
	defer func() {
		cancel()
		if err := <-done; err != nil {
			t.Errorf("manager error: %v", err)
		}
	}()

	crdGVR := schema.GroupVersionResource{Group: "apiextensions.k8s.io", Version: "v1", Resource: "customresourcedefinitions"}
	ok := waitUntil(t, 5*time.Second, func() bool {
		return srv.GetObject(crdGVR, "", "counters.uatu.example.dev") != nil
	})
	uatu.Always(t, "crd_installed", ok, "counters CRD was not installed")

	names := []string{"ow0", "ow1"}
	// Seed ow0 matching env=prod.
	if _, err := srv.SeedCreate(counterGVR, &unstructured.Unstructured{Object: map[string]any{
		"apiVersion": "uatu.example.dev/v1",
		"kind":       "Counter",
		"metadata":   map[string]any{"name": "ow0", "namespace": "default", "labels": map[string]any{"env": "prod"}},
		"spec":       map[string]any{"target": int64(2)},
	}}, "ext"); err != nil {
		t.Fatalf("seed ow0: %v", err)
	}

	var (
		hitLabelFlip  bool
		hitExpiry     bool
		hitRelistLag  bool
		hitChildSteal bool
	)

	const maxSteps = 12
	for range maxSteps {
		if !uatu.Chance(4, 5) {
			break
		}
		name := uatu.Pick(names)
		switch uatu.Intn(6) {
		case 0: // Flip env label between prod and dev (enters/leaves WatchSelector!)
			env := "prod"
			if uatu.Bool() {
				env = "dev"
			}
			target := uatu.Intn(4)
			hitLabelFlip = true
			if srv.GetObject(counterGVR, "default", name) == nil {
				_, _ = srv.SeedCreate(counterGVR, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Counter",
					"metadata":   map[string]any{"name": name, "namespace": "default", "labels": map[string]any{"env": env}},
					"spec":       map[string]any{"target": int64(target)},
				}}, "ext")
			} else {
				_, _ = srv.SeedApply(counterGVR, "default", name, "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Counter",
					"metadata":   map[string]any{"name": name, "namespace": "default", "labels": map[string]any{"env": env}},
					"spec":       map[string]any{"target": int64(target)},
				}})
			}
		case 1: // Lag watch, mutate target, then compact + drop (forces relist while lagged!)
			hitRelistLag = true
			srv.SetWatchLag("r1", true)
			if srv.GetObject(counterGVR, "default", name) != nil {
				_, _ = srv.SeedApply(counterGVR, "default", name, "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Counter",
					"metadata":   map[string]any{"name": name, "namespace": "default", "labels": map[string]any{"env": "prod"}},
					"spec":       map[string]any{"target": int64(uatu.Intn(4))},
				}})
			}
			srv.Compact()
			srv.DropWatches()
		case 2: // Externally delete owned ConfigMap while watch is lagged
			cmName := name + "-own"
			if srv.GetObject(cmGVR, "default", cmName) != nil {
				hitChildSteal = true
				_ = srv.SeedDelete(cmGVR, "default", cmName, metav1.DeleteOptions{})
			}
		case 3: // Advance virtual time past maxOwnWriteAge (61s) while watch is lagged!
			if runtime.GOOS == "wasip1" {
				hitExpiry = true
				srv.SetWatchLag("r1", true)
				time.Sleep(61 * time.Second)
				srv.SetWatchLag("r1", false)
			}
		case 4: // Unlag watch
			srv.SetWatchLag("r1", false)
		case 5: // Delete Counter
			if srv.GetObject(counterGVR, "default", name) != nil {
				_ = srv.SeedDelete(counterGVR, "default", name, metav1.DeleteOptions{})
				srv.RunGC()
			}
		}
		time.Sleep(5 * time.Millisecond)
	}

	// Quiesce and verify convergence for all env=prod Counters.
	srv.SetWatchLag("r1", false)
	srv.RunGC()

	converged := waitUntil(t, 15*time.Second, func() bool {
		srv.RunGC()
		for _, c := range srv.ListObjects(counterGVR) {
			if c.GetLabels()["env"] != "prod" {
				continue
			}
			target, _, _ := unstructured.NestedInt64(c.Object, "spec", "target")
			count, _, _ := unstructured.NestedInt64(c.Object, "status", "count")
			obsGen, _, _ := unstructured.NestedInt64(c.Object, "status", "observedGeneration")
			if count != target || obsGen != c.GetGeneration() || !hasConditionTrue(c, "Synced") {
				return false
			}
			cm := srv.GetObject(cmGVR, "default", c.GetName()+"-own")
			if target > 0 {
				if cm == nil {
					return false
				}
				v, _, _ := unstructured.NestedString(cm.Object, "data", "v")
				if v != fmt.Sprintf("%d", target) {
					return false
				}
			} else if cm != nil {
				return false
			}
		}
		return true
	})

	mu.Lock()
	unmatched := sawUnmatched
	mu.Unlock()

	if !converged {
		for _, c := range srv.ListObjects(counterGVR) {
			t.Logf("counter %s/%s labels=%v spec=%v status=%v gen=%d", c.GetNamespace(), c.GetName(), c.GetLabels(), c.Object["spec"], c.Object["status"], c.GetGeneration())
		}
		for _, cm := range srv.ListObjects(cmGVR) {
			t.Logf("cm %s/%s labels=%v anns=%v data=%v", cm.GetNamespace(), cm.GetName(), cm.GetLabels(), cm.GetAnnotations(), cm.Object["data"])
		}
	}

	uatu.Always(t, "watch_selector_never_reconciled_unmatched", !unmatched,
		"controller reconciled a Counter that did not match WatchSelector env=prod")
	uatu.Always(t, "ownwrites_adversarial_converged", converged,
		"Counters or owned ConfigMaps did not converge after adversarial ownWrites/WatchSelector sequence")
	uatu.Sometimes("flipped_watch_selector_label", hitLabelFlip)
	uatu.Sometimes("relisted_while_lagged", hitRelistLag)
	uatu.Sometimes("deleted_owned_child_externally", hitChildSteal)
	if runtime.GOOS == "wasip1" {
		uatu.Sometimes("expired_ownwrite_age", hitExpiry)
	}
}
