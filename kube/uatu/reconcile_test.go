package uatu

import (
	"context"
	"fmt"
	"log/slog"
	"net/http"
	"slices"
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

// Widget exercises dependency tracking (Get + List with label selector),
// Own + orphan pruning, Apply (with real k8s managedfields field ownership and
// pruning), Finalize (external resource cleanup), and shared status ownership
// with an external manager.
type Widget struct {
	kube.Object `kube:"group=uatu.example.dev"`
	Spec        WidgetSpec   `json:"spec"`
	Status      WidgetStatus `json:"status,omitzero"`
}

type WidgetSpec struct {
	Children  int    `json:"children,omitempty"`
	ApplyNote string `json:"applyNote,omitempty"`
	WatchTag  string `json:"watchTag,omitempty"`
}

type WidgetStatus struct {
	MatchedSources     string           `json:"matchedSources,omitempty"`
	ExternalNote       string           `json:"externalNote,omitempty"`
	ObservedGeneration int64            `json:"observedGeneration,omitzero"`
	Conditions         []kube.Condition `json:"conditions,omitempty"`
}

var widgetGVR = schema.GroupVersionResource{Group: "uatu.example.dev", Version: "v1", Resource: "widgets"}

type widgetReconciler struct {
	mu           sync.Mutex
	active       map[kube.Key]int
	concurrent   bool
	extResources map[string]bool // uid -> external resource exists
	finalized    int
	pruned       int
	applyCleared int
}

func (r *widgetReconciler) Reconcile(ctx context.Context, w *Widget) error {
	key := w.Key()
	r.mu.Lock()
	r.active[key]++
	if r.active[key] > 1 {
		r.concurrent = true
	}
	r.extResources[w.UID] = true
	r.mu.Unlock()
	defer func() {
		r.mu.Lock()
		r.active[key]--
		r.mu.Unlock()
	}()

	// 1. List dependency: watch source ConfigMaps matching tag=<WatchTag>.
	var matched []string
	if w.Spec.WatchTag != "" {
		cms := kube.List[k8s.ConfigMap](ctx, kube.InNamespace(w.Namespace), kube.MatchingLabels(map[string]string{"tag": w.Spec.WatchTag}))
		for _, cm := range cms {
			matched = append(matched, cm.Name+"="+cm.Data["v"])
		}
		slices.Sort(matched)
	}
	w.Status.MatchedSources = strings.Join(matched, ",")

	// Clear ExternalNote so this controller doesn't take ownership of the
	// external manager's status field!
	w.Status.ExternalNote = ""

	// 2. Own 0..Children ConfigMaps (orphan pruning deletes extras).
	for i := range w.Spec.Children {
		kube.Own(ctx, &k8s.ConfigMap{
			Object: kube.Meta(fmt.Sprintf("%s-child-%d", w.Name, i), map[string]string{"owner": w.Name}),
			Data:   map[string]string{"idx": fmt.Sprintf("%d", i)},
		})
	}

	// 3. Apply to shared-target ConfigMap: set or drop our annotation.
	anns := map[string]string{}
	if w.Spec.ApplyNote != "" {
		anns["widget/"+w.Name] = w.Spec.ApplyNote
	} else {
		r.mu.Lock()
		r.applyCleared++
		r.mu.Unlock()
	}
	kube.Apply(ctx, &k8s.ConfigMap{
		Object: kube.Object{
			ObjectMeta: kube.ObjectMeta{
				Namespace:   w.Namespace,
				Name:        "shared-target",
				Annotations: anns,
			},
		},
	})

	return nil
}

func (r *widgetReconciler) Finalize(_ context.Context, w *Widget) error {
	key := w.Key()
	r.mu.Lock()
	r.active[key]++
	if r.active[key] > 1 {
		r.concurrent = true
	}
	delete(r.extResources, w.UID)
	r.finalized++
	r.mu.Unlock()
	defer func() {
		r.mu.Lock()
		r.active[key]--
		r.mu.Unlock()
	}()
	return nil
}

// TestUatuReconcileOwnershipAndFinalizers tests kube's full reconcile loop
// (dependency tracking, Own + orphan pruning, Finalize, Apply field ownership
// & pruning, and shared status ownership) against the real-k8s-backed API
// server with randomized mutations and faults.
func TestUatuReconcileOwnershipAndFinalizers(t *testing.T) {
	srv := newAPIServer()

	// Seed shared-target ConfigMap with an external manager's annotation that
	// kube must never clobber.
	_, err := srv.SeedCreate(cmGVR, &unstructured.Unstructured{Object: map[string]any{
		"apiVersion": "v1",
		"kind":       "ConfigMap",
		"metadata": map[string]any{
			"name":        "shared-target",
			"namespace":   "default",
			"annotations": map[string]any{"ext/keep": "alive"},
		},
		"data": map[string]any{"ext": "preserved"},
	}}, "ext-mgr")
	if err != nil {
		t.Fatalf("seed shared-target: %v", err)
	}

	rec := &widgetReconciler{
		active:       map[kube.Key]int{},
		extResources: map[string]bool{},
	}

	m := &kube.Manager{
		Name:            "widget-uatu",
		Namespace:       "default",
		DisableProtobuf: true,
		Transport:       srv.Transport("replica-1"),
	}

	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	done := make(chan error, 1)
	go func() {
		done <- m.Run(ctx, kube.For[Widget](rec, kube.Workers(2), kube.Resync(0)))
	}()
	defer func() {
		cancel()
		if err := <-done; err != nil {
			t.Errorf("manager returned error: %v", err)
		}
	}()

	ok := waitUntil(t, 5*time.Second, func() bool {
		return srv.GetObject(schema.GroupVersionResource{
			Group: "apiextensions.k8s.io", Version: "v1", Resource: "customresourcedefinitions",
		}, "", "widgets.uatu.example.dev") != nil
	})
	uatu.Always(t, "crd_installed", ok, "widgets CRD was not installed")

	widgetNames := []string{"w0", "w1"}
	srcNames := []string{"src0", "src1"}
	tags := []string{"", "a", "b"}
	notes := []string{"", "n1", "n2"}

	// Seed one initial Widget so multi-step mutations (external status writes,
	// shrinking children, dropping Apply annotations, deletion + Finalize) are
	// exercised regularly even in short runs.
	_, err = srv.SeedCreate(widgetGVR, &unstructured.Unstructured{Object: map[string]any{
		"apiVersion": "uatu.example.dev/v1",
		"kind":       "Widget",
		"metadata":   map[string]any{"name": "w0", "namespace": "default"},
		"spec": map[string]any{
			"children":  int64(1),
			"applyNote": "init",
			"watchTag":  "a",
		},
	}}, "ext")
	if err != nil {
		t.Fatalf("seed initial widget: %v", err)
	}

	// Track expected external status notes written by ext-status manager.
	extNotes := map[string]string{}
	var (
		hitShrinkChildren bool
		hitDeleteWidget   bool
		hitSourceChange   bool
		hitExternalStatus bool
		hitApplyDrop      bool
	)

	const maxSteps = 12
	for range maxSteps {
		if !uatu.Chance(4, 5) {
			break
		}
		switch uatu.Intn(6) {
		case 0: // Create or update a Widget
			name := uatu.Pick(widgetNames)
			children := uatu.Intn(3)
			note := uatu.Pick(notes)
			tag := uatu.Pick(tags)
			existing := srv.GetObject(widgetGVR, "default", name)
			if existing == nil {
				_, _ = srv.SeedCreate(widgetGVR, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Widget",
					"metadata":   map[string]any{"name": name, "namespace": "default"},
					"spec": map[string]any{
						"children":  int64(children),
						"applyNote": note,
						"watchTag":  tag,
					},
				}}, "ext")
				delete(extNotes, name)
			} else if existing.GetDeletionTimestamp() == nil {
				oldChildren, _, _ := unstructured.NestedInt64(existing.Object, "spec", "children")
				if int64(children) < oldChildren {
					hitShrinkChildren = true
				}
				oldNote, _, _ := unstructured.NestedString(existing.Object, "spec", "applyNote")
				if oldNote != "" && note == "" {
					hitApplyDrop = true
				}
				_, _ = srv.SeedApply(widgetGVR, "default", name, "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Widget",
					"metadata":   map[string]any{"name": name, "namespace": "default"},
					"spec": map[string]any{
						"children":  int64(children),
						"applyNote": note,
						"watchTag":  tag,
					},
				}})
			}
		case 1: // Delete a Widget (triggers Finalize + GC of owned ConfigMaps)
			name := uatu.Pick(widgetNames)
			if existing := srv.GetObject(widgetGVR, "default", name); existing != nil && existing.GetDeletionTimestamp() == nil {
				hitDeleteWidget = true
				_ = srv.SeedDelete(widgetGVR, "default", name, metav1.DeleteOptions{})
			}
		case 2: // Mutate a source ConfigMap (label tag and/or data) -> tests deps.go List tracking!
			src := uatu.Pick(srcNames)
			tag := uatu.Pick([]string{"a", "b"})
			val := fmt.Sprintf("v%d", uatu.Intn(3))
			hitSourceChange = true
			if srv.GetObject(cmGVR, "default", src) == nil {
				_, _ = srv.SeedCreate(cmGVR, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "v1",
					"kind":       "ConfigMap",
					"metadata": map[string]any{
						"name":      src,
						"namespace": "default",
						"labels":    map[string]any{"tag": tag},
					},
					"data": map[string]any{"v": val},
				}}, "ext")
			} else {
				_, _ = srv.SeedApply(cmGVR, "default", src, "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "v1",
					"kind":       "ConfigMap",
					"metadata": map[string]any{
						"name":      src,
						"namespace": "default",
						"labels":    map[string]any{"tag": tag},
					},
					"data": map[string]any{"v": val},
				}})
			}
		case 3: // External manager writes status.externalNote on a Widget
			name := uatu.Pick(widgetNames)
			if existing := srv.GetObject(widgetGVR, "default", name); existing != nil && existing.GetDeletionTimestamp() == nil {
				note := fmt.Sprintf("ext-%d", uatu.Intn(3))
				if _, err := srv.SeedApply(widgetGVR, "default", name, "status", "ext-status", true, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Widget",
					"metadata":   map[string]any{"name": name, "namespace": "default"},
					"status":     map[string]any{"externalNote": note},
				}}); err != nil {
					t.Fatalf("SeedApply external status on %s: %v", name, err)
				} else {
					extNotes[name] = note
					hitExternalStatus = true
				}
			}
		case 4: // Drop watches or inject a single transient 429
			if uatu.Bool() {
				srv.DropWatches()
			} else {
				var once sync.Once
				srv.SetFault(func(_ string, r *http.Request) *apierrors.StatusError {
					if r.Method == http.MethodPatch {
						var se *apierrors.StatusError
						once.Do(func() { se = apierrors.NewTooManyRequests("rate limited", 0) })
						return se
					}
					return nil
				})
			}
		case 5: // Run GC and let reconciles progress
			srv.RunGC()
			time.Sleep(time.Duration(5+uatu.Intn(15)) * time.Millisecond)
		}
		time.Sleep(5 * time.Millisecond)
	}

	// Quiesce: clear faults and wait for convergence.
	srv.SetFault(nil)
	converged := waitUntil(t, 15*time.Second, func() bool {
		srv.RunGC()
		widgets := srv.ListObjects(widgetGVR)
		allCMs := srv.ListObjects(cmGVR)

		// Compute ground-truth source ConfigMaps by tag.
		byTag := map[string][]string{}
		for _, cm := range allCMs {
			if strings.HasPrefix(cm.GetName(), "src") {
				if tag := cm.GetLabels()["tag"]; tag != "" {
					v, _, _ := unstructured.NestedString(cm.Object, "data", "v")
					byTag[tag] = append(byTag[tag], cm.GetName()+"="+v)
				}
			}
		}
		for k := range byTag {
			slices.Sort(byTag[k])
		}

		// Verify every Widget converged (and none are stuck deleting).
		expectedOwned := map[string]bool{}
		liveWidgetUIDs := map[string]bool{}
		expectedAnns := map[string]string{}
		for _, w := range widgets {
			if w.GetDeletionTimestamp() != nil {
				return false
			}
			liveWidgetUIDs[string(w.GetUID())] = true
			obsGen, _, _ := unstructured.NestedInt64(w.Object, "status", "observedGeneration")
			if obsGen != w.GetGeneration() || !hasConditionTrue(w, "Synced") {
				return false
			}
			watchTag, _, _ := unstructured.NestedString(w.Object, "spec", "watchTag")
			wantMatched := strings.Join(byTag[watchTag], ",")
			gotMatched, _, _ := unstructured.NestedString(w.Object, "status", "matchedSources")
			if gotMatched != wantMatched {
				return false
			}
			if wantExt, ok := extNotes[w.GetName()]; ok {
				gotExt, _, _ := unstructured.NestedString(w.Object, "status", "externalNote")
				if gotExt != wantExt {
					return false
				}
			}
			children, _, _ := unstructured.NestedInt64(w.Object, "spec", "children")
			for i := range int(children) {
				expectedOwned[fmt.Sprintf("%s-child-%d", w.GetName(), i)] = true
			}
			note, _, _ := unstructured.NestedString(w.Object, "spec", "applyNote")
			if note != "" {
				expectedAnns["widget/"+w.GetName()] = note
			}
		}

		// Verify owned ConfigMaps match exact desired set (no orphans, no missing).
		ownedCount := 0
		for _, cm := range allCMs {
			if strings.Contains(cm.GetName(), "-child-") {
				if !expectedOwned[cm.GetName()] {
					return false
				}
				ownedCount++
			}
		}
		if ownedCount != len(expectedOwned) {
			return false
		}

		// Verify shared-target annotations: ext/keep preserved, active widget
		// notes present, and dropped notes removed by real SMD!
		shared := srv.GetObject(cmGVR, "default", "shared-target")
		if shared == nil {
			return false
		}
		anns := shared.GetAnnotations()
		if anns["ext/keep"] != "alive" {
			return false
		}
		for _, w := range widgets {
			k := "widget/" + w.GetName()
			want, wantPresent := expectedAnns[k]
			got, gotPresent := anns[k]
			if wantPresent != gotPresent || got != want {
				return false
			}
		}

		// Verify no external resources leaked for deleted Widgets.
		rec.mu.Lock()
		defer rec.mu.Unlock()
		for uid := range rec.extResources {
			if !liveWidgetUIDs[uid] {
				return false
			}
		}
		return true
	})

	rec.mu.Lock()
	concurrent := rec.concurrent
	finalized := rec.finalized
	rec.mu.Unlock()

	shared := srv.GetObject(cmGVR, "default", "shared-target")
	extKept := shared != nil && shared.GetAnnotations()["ext/keep"] == "alive"

	uatu.Always(t, "no_concurrent_reconcile", !concurrent, "two workers reconciled/finalized the same Widget concurrently")
	uatu.Always(t, "external_manager_field_preserved", extKept, "kube.Apply clobbered external manager's annotation on shared-target")
	uatu.Always(t, "converged_ownership_and_finalizers", converged, "Widgets, owned ConfigMaps, shared-target annotations, or external resources did not converge")
	uatu.Sometimes("pruned_orphans", hitShrinkChildren)
	uatu.Sometimes("finalized_deleted_widget", hitDeleteWidget && finalized > 0)
	uatu.Sometimes("reconciled_on_list_dep_change", hitSourceChange)
	uatu.Sometimes("preserved_external_status", hitExternalStatus)
	uatu.Sometimes("removed_dropped_apply_field", hitApplyDrop)
}
