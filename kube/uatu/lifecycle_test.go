package uatu

import (
	"context"
	"errors"
	"fmt"
	"log/slog"
	"net/http"
	"strings"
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

// Task exercises Permanent errors woken by deps, RetryAfter + LastError,
// kube.Delete with UID precondition, and Eventf coalescing/drain under faults.
type Task struct {
	kube.Object `kube:"group=uatu.example.dev,version=v1"`
	Spec        TaskSpec   `json:"spec"`
	Status      TaskStatus `json:"status,omitzero"`
}

type TaskSpec struct {
	ConfigName   string `json:"configName"`
	DeleteTarget string `json:"deleteTarget,omitempty"`
	FailOnce     bool   `json:"failOnce,omitempty"`
	EmitEvents   int    `json:"emitEvents,omitempty"`
}

type TaskStatus struct {
	ObservedGeneration int64            `json:"observedGeneration,omitzero"`
	ReadyVal           string           `json:"readyVal,omitempty"`
	SawLastError       bool             `json:"sawLastError,omitzero"`
	Conditions         []kube.Condition `json:"conditions,omitempty"`
}

var taskGVR = schema.GroupVersionResource{Group: "uatu.example.dev", Version: "v1", Resource: "tasks"}

type taskReconciler struct {
	mu      sync.Mutex
	failed  map[string]bool
	deleted bool
}

func (r *taskReconciler) Reconcile(ctx context.Context, task *Task) error {
	if kube.LastError(ctx) != nil {
		task.Status.SawLastError = true
	}

	if task.Spec.FailOnce {
		r.mu.Lock()
		already := r.failed[task.Name]
		if !already {
			r.failed[task.Name] = true
		}
		r.mu.Unlock()
		if !already {
			return kube.RetryAfter(errors.New("transient rate limit"), 25*time.Millisecond)
		}
	}

	// Read dependency BEFORE returning Permanent so deps.go tracks it.
	cm := kube.Get[k8s.ConfigMap](ctx, task.Namespace, task.Spec.ConfigName)
	if cm == nil || cm.Data["ready"] != "true" {
		return kube.Permanent(errors.New("waiting for ready configmap"))
	}
	task.Status.ReadyVal = cm.Data["val"]

	// Exercise kube.Delete with UID precondition on an existing ConfigMap.
	if task.Spec.DeleteTarget != "" {
		if victim := kube.Get[k8s.ConfigMap](ctx, task.Namespace, task.Spec.DeleteTarget); victim != nil && victim.Data["keep"] != "yes" {
			kube.Delete(ctx, victim)
			r.mu.Lock()
			r.deleted = true
			r.mu.Unlock()
		}
	}

	// Exercise Eventf series coalescing and eventWriter drain.
	for range task.Spec.EmitEvents {
		kube.Eventf(ctx, kube.Normal, "TaskSynced", "synced val=%s", task.Status.ReadyVal)
	}
	return nil
}

// TestUatuPermanentRetryDeleteAndEvents tests:
//   - Permanent(err) woken up by a dynamic dependency (kube.Get) changing later
//   - RetryAfter + LastError propagation
//   - kube.Delete UID precondition (concurrent recreate with new UID is NOT deleted)
//   - Eventf series creation/patching/drain under transient events.k8s.io 500s
func TestUatuPermanentRetryDeleteAndEvents(t *testing.T) {
	srv := newAPIServer()
	rec := &taskReconciler{failed: map[string]bool{}}

	var (
		faultMu     sync.Mutex
		faultEvents bool
	)
	srv.SetFault(func(_ string, r *http.Request) *apierrors.StatusError {
		faultMu.Lock()
		fe := faultEvents
		faultMu.Unlock()
		if fe && strings.Contains(r.URL.Path, "/events") && r.Method != http.MethodGet {
			return apierrors.NewInternalError(fmt.Errorf("events store temporarily unavailable"))
		}
		return nil
	})

	m := &kube.Manager{
		Name:            "lifecycle-uatu",
		Namespace:       "default",
		DisableProtobuf: true,
		Transport:       srv.Transport("r1"),
	}
	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	done := make(chan error, 1)
	go func() {
		done <- m.Run(ctx, kube.For[Task](rec, kube.Workers(2), kube.Resync(0)))
	}()

	crdGVR := schema.GroupVersionResource{Group: "apiextensions.k8s.io", Version: "v1", Resource: "customresourcedefinitions"}
	ok := waitUntil(t, 15*time.Second, func() bool {
		return srv.GetObject(crdGVR, "", "tasks.uatu.example.dev") != nil
	})
	uatu.Always(t, "crd_installed", ok, "tasks CRD was not installed")

	// Seed a victim ConfigMap to be deleted by Task, and a Task whose dep doesn't exist yet!
	_, err := srv.SeedCreate(cmGVR, &unstructured.Unstructured{Object: map[string]any{
		"apiVersion": "v1",
		"kind":       "ConfigMap",
		"metadata":   map[string]any{"name": "victim-cm", "namespace": "default"},
		"data":       map[string]any{"keep": "no"},
	}}, "ext")
	if err != nil {
		t.Fatalf("seed victim-cm: %v", err)
	}

	_, err = srv.SeedCreate(taskGVR, &unstructured.Unstructured{Object: map[string]any{
		"apiVersion": "uatu.example.dev/v1",
		"kind":       "Task",
		"metadata":   map[string]any{"name": "t0", "namespace": "default"},
		"spec": map[string]any{
			"configName":   "dep-cm",
			"deleteTarget": "victim-cm",
			"failOnce":     true,
			"emitEvents":   int64(3),
		},
	}}, "ext")
	if err != nil {
		t.Fatalf("seed t0: %v", err)
	}

	// Wait until t0 has hit Permanent error (Synced=False) because dep-cm doesn't exist yet.
	hitPermanent := waitUntil(t, 5*time.Second, func() bool {
		t0 := srv.GetObject(taskGVR, "default", "t0")
		if t0 == nil {
			return false
		}
		conds, _, _ := unstructured.NestedSlice(t0.Object, "status", "conditions")
		for _, raw := range conds {
			cm, _ := raw.(map[string]any)
			if cm["type"] == "Synced" && cm["status"] == "False" {
				return true
			}
		}
		return false
	})

	var (
		replacedVictim bool
		faultedEvents  bool
	)

	const maxSteps = 8
	for range maxSteps {
		if !uatu.Chance(4, 5) {
			break
		}
		switch uatu.Intn(5) {
		case 0: // Create or update dep-cm (initially not ready, or ready!)
			ready := "false"
			if uatu.Bool() {
				ready = "true"
			}
			val := fmt.Sprintf("v%d", uatu.Intn(5))
			if srv.GetObject(cmGVR, "default", "dep-cm") == nil {
				_, _ = srv.SeedCreate(cmGVR, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "v1",
					"kind":       "ConfigMap",
					"metadata":   map[string]any{"name": "dep-cm", "namespace": "default"},
					"data":       map[string]any{"ready": ready, "val": val},
				}}, "ext")
			} else {
				_, _ = srv.SeedApply(cmGVR, "default", "dep-cm", "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "v1",
					"kind":       "ConfigMap",
					"metadata":   map[string]any{"name": "dep-cm", "namespace": "default"},
					"data":       map[string]any{"ready": ready, "val": val},
				}})
			}
		case 1: // Toggle transient faults on events.k8s.io/v1 writes
			faultMu.Lock()
			faultEvents = !faultEvents
			if faultEvents {
				faultedEvents = true
			}
			faultMu.Unlock()
		case 2: // Concurrently delete and recreate victim-cm with a NEW UID and keep=yes!
			if !replacedVictim {
				replacedVictim = true
				_ = srv.SeedDelete(cmGVR, "default", "victim-cm", metav1.DeleteOptions{})
				_, _ = srv.SeedCreate(cmGVR, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "v1",
					"kind":       "ConfigMap",
					"metadata":   map[string]any{"name": "victim-cm", "namespace": "default"},
					"data":       map[string]any{"keep": "yes"},
				}}, "ext")
			}
		case 3: // Compact + drop watches to test Permanent dep wake-up across relists
			srv.Compact()
			srv.DropWatches()
		case 4: // Lag ConfigMap watch briefly
			srv.SetWatchLagGVR(cmGVR, true)
			time.Sleep(15 * time.Millisecond)
			srv.SetWatchLagGVR(cmGVR, false)
		}
		time.Sleep(15 * time.Millisecond)
	}

	// Heal event faults and make dep-cm ready with final value "final".
	faultMu.Lock()
	faultEvents = false
	faultMu.Unlock()
	srv.SetWatchLagGVR(cmGVR, false)

	if srv.GetObject(cmGVR, "default", "dep-cm") == nil {
		_, _ = srv.SeedCreate(cmGVR, &unstructured.Unstructured{Object: map[string]any{
			"apiVersion": "v1",
			"kind":       "ConfigMap",
			"metadata":   map[string]any{"name": "dep-cm", "namespace": "default"},
			"data":       map[string]any{"ready": "true", "val": "final"},
		}}, "ext")
	} else {
		_, _ = srv.SeedApply(cmGVR, "default", "dep-cm", "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
			"apiVersion": "v1",
			"kind":       "ConfigMap",
			"metadata":   map[string]any{"name": "dep-cm", "namespace": "default"},
			"data":       map[string]any{"ready": "true", "val": "final"},
		}})
	}

	// Verify Task wakes up from Permanent error and converges to ReadyVal="final",
	// SawLastError=true, and victim-cm is either deleted (if not replaced) or
	// still present with keep="yes" (if replaced with a new UID!).
	var diag string
	converged := waitUntil(t, 15*time.Second, func() bool {
		t0 := srv.GetObject(taskGVR, "default", "t0")
		if t0 == nil {
			diag = "t0 is nil"
			return false
		}
		readyVal, _, _ := unstructured.NestedString(t0.Object, "status", "readyVal")
		sawErr, _, _ := unstructured.NestedBool(t0.Object, "status", "sawLastError")
		if readyVal != "final" || !sawErr || !hasConditionTrue(t0, "Synced") {
			diag = fmt.Sprintf("t0 readyVal=%q sawLastError=%v synced=%v", readyVal, sawErr, hasConditionTrue(t0, "Synced"))
			return false
		}
		victim := srv.GetObject(cmGVR, "default", "victim-cm")
		if replacedVictim {
			if victim == nil {
				diag = "replaced victim-cm with keep=yes was wrongly deleted!"
				return false
			}
		} else if victim != nil {
			diag = "original victim-cm was not deleted"
			return false
		}
		return true
	})

	// Cancel manager and verify clean shutdown (including eventWriter drain).
	cancel()
	shutdownErr := <-done

	rec.mu.Lock()
	didDelete := rec.deleted
	rec.mu.Unlock()

	uatu.Always(t, "permanent_retry_delete_converged", converged,
		"Task did not converge after Permanent error / RetryAfter / Delete: %s", diag)
	uatu.Always(t, "clean_shutdown", shutdownErr == nil, "manager returned error on shutdown: %v", shutdownErr)
	uatu.Sometimes("hit_permanent_error", hitPermanent)
	uatu.Sometimes("deleted_original_victim", didDelete && !replacedVictim && converged)
	uatu.Sometimes("replaced_victim_preserved", replacedVictim && converged)
	uatu.Sometimes("faulted_events_recovered", faultedEvents && converged)
}
