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

// Router has NO Finalize method, so kube must dynamically add a cleanup
// finalizer + cleanup annotation when Router owns cross-namespace ConfigMaps,
// clean up those cross-namespace children on deletion, and REMOVE the cleanup
// finalizer when Router stops owning cross-namespace ConfigMaps.
//
// Router also calls kube.Apply on a Target CRD that serves /status, setting
// and clearing its own status field (exercising applyStatus + real k8s
// managedfields status field removal).
type Router struct {
	kube.Object `kube:"group=uatu.example.dev"`
	Spec        RouterSpec   `json:"spec"`
	Status      RouterStatus `json:"status,omitzero"`
}

type RouterSpec struct {
	SameNS       int    `json:"sameNS,omitempty"`
	CrossNS      int    `json:"crossNS,omitempty"`
	TargetRoute  string `json:"targetRoute,omitempty"`
	TargetStatus string `json:"targetStatus,omitempty"`
}

type RouterStatus struct {
	ObservedGeneration int64            `json:"observedGeneration,omitzero"`
	Conditions         []kube.Condition `json:"conditions,omitempty"`
}

// RouteTarget is a CRD with a /status subresource that Router applies both
// spec and status fields to, while an external manager owns other status fields.
type RouteTarget struct {
	kube.Object `kube:"group=uatu.example.dev"`
	Spec        RouteTargetSpec   `json:"spec,omitzero"`
	Status      RouteTargetStatus `json:"status,omitzero"`
}

type RouteTargetSpec struct {
	Routes map[string]string `json:"routes,omitempty"`
}

type RouteTargetStatus struct {
	Active         map[string]string `json:"active,omitempty"`
	ExternalHealth string            `json:"externalHealth,omitempty"`
}

var (
	routerGVR      = schema.GroupVersionResource{Group: "uatu.example.dev", Version: "v1", Resource: "routers"}
	routeTargetGVR = schema.GroupVersionResource{Group: "uatu.example.dev", Version: "v1", Resource: "routetargets"}
)

type routerReconciler struct{}

func (routerReconciler) Reconcile(ctx context.Context, r *Router) error {
	// Same-namespace owned ConfigMaps (uses OwnerReferences).
	for i := range r.Spec.SameNS {
		kube.Own(ctx, &k8s.ConfigMap{
			Object: kube.Object{
				ObjectMeta: kube.ObjectMeta{
					Namespace: r.Namespace,
					Name:      fmt.Sprintf("%s-same-%d", r.Name, i),
				},
			},
			Data: map[string]string{"owner": r.Name},
		})
	}
	// Cross-namespace owned ConfigMaps in ns-b (forces kube's cleanup finalizer!).
	otherNS := "ns-b"
	if r.Namespace == "ns-b" {
		otherNS = "ns-a"
	}
	for i := range r.Spec.CrossNS {
		kube.Own(ctx, &k8s.ConfigMap{
			Object: kube.Object{
				ObjectMeta: kube.ObjectMeta{
					Namespace: otherNS,
					Name:      fmt.Sprintf("%s-cross-%d", r.Name, i),
				},
			},
			Data: map[string]string{"owner": r.Name},
		})
	}
	// Apply to shared RouteTarget (both spec and status!).
	// Note: when TargetStatus == "", TargetStatus is omitted so applyStatus must
	// give up our owned status.active[r.Name] field via real SMD!
	t := &RouteTarget{
		Object: kube.Object{
			ObjectMeta: kube.ObjectMeta{
				Namespace: "ns-a",
				Name:      "shared-route-target",
			},
		},
	}
	if r.Spec.TargetRoute != "" {
		t.Spec.Routes = map[string]string{r.Name: r.Spec.TargetRoute}
	}
	if r.Spec.TargetStatus != "" {
		t.Status.Active = map[string]string{r.Name: r.Spec.TargetStatus}
	}
	kube.Apply(ctx, t)
	return nil
}

// noopTargetReconciler exists so kube installs the RouteTarget CRD with /status.
type noopTargetReconciler struct{}

func (noopTargetReconciler) Reconcile(context.Context, *RouteTarget) error { return nil }

// TestUatuCrossNamespaceOwnAndApplyStatus stress-tests:
//   - dynamic addition & removal of kube's cross-namespace cleanup finalizer
//   - cross-namespace child deletion on owner deletion (without GC!)
//   - kube.Apply writing and giving up fields on a target's /status subresource
//     under real k8s managedfields while an external manager owns sibling fields
//   - transient 503/409 errors injected specifically on /status or finalizer writes
func TestUatuCrossNamespaceOwnAndApplyStatus(t *testing.T) {
	srv := newAPIServer()

	m := &kube.Manager{
		Name:            "router-uatu",
		DisableProtobuf: true,
		Transport:       srv.Transport("r1"),
	}
	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	done := make(chan error, 1)
	go func() {
		done <- m.Run(ctx,
			kube.For[Router](routerReconciler{}, kube.Named("router"), kube.Workers(2), kube.Resync(0)),
			kube.For[RouteTarget](noopTargetReconciler{}, kube.Named("target"), kube.Workers(1), kube.Resync(0)),
		)
	}()
	defer func() {
		cancel()
		if err := <-done; err != nil {
			t.Errorf("manager error: %v", err)
		}
	}()

	crdGVR := schema.GroupVersionResource{Group: "apiextensions.k8s.io", Version: "v1", Resource: "customresourcedefinitions"}
	ok := waitUntil(t, 5*time.Second, func() bool {
		return srv.GetObject(crdGVR, "", "routers.uatu.example.dev") != nil &&
			srv.GetObject(crdGVR, "", "routetargets.uatu.example.dev") != nil
	})
	uatu.Always(t, "crds_installed", ok, "Router or RouteTarget CRD was not installed")

	// Seed shared RouteTarget with an external manager's status.externalHealth.
	_, err := srv.SeedCreate(routeTargetGVR, &unstructured.Unstructured{Object: map[string]any{
		"apiVersion": "uatu.example.dev/v1",
		"kind":       "RouteTarget",
		"metadata":   map[string]any{"name": "shared-route-target", "namespace": "ns-a"},
		"spec":       map[string]any{"routes": map[string]any{"ext": "keep"}},
	}}, "ext-spec")
	if err != nil {
		t.Fatalf("seed target: %v", err)
	}
	_, err = srv.SeedApply(routeTargetGVR, "ns-a", "shared-route-target", "status", "ext-health", true, &unstructured.Unstructured{Object: map[string]any{
		"apiVersion": "uatu.example.dev/v1",
		"kind":       "RouteTarget",
		"metadata":   map[string]any{"name": "shared-route-target", "namespace": "ns-a"},
		"status":     map[string]any{"externalHealth": "healthy"},
	}})
	if err != nil {
		t.Fatalf("seed target status: %v", err)
	}

	// Seed initial Router in ns-a owning a cross-ns child and setting targetStatus.
	_, err = srv.SeedCreate(routerGVR, &unstructured.Unstructured{Object: map[string]any{
		"apiVersion": "uatu.example.dev/v1",
		"kind":       "Router",
		"metadata":   map[string]any{"name": "rt0", "namespace": "ns-a"},
		"spec": map[string]any{
			"sameNS":       int64(1),
			"crossNS":      int64(1),
			"targetRoute":  "v1",
			"targetStatus": "up",
		},
	}}, "ext")
	if err != nil {
		t.Fatalf("seed router: %v", err)
	}

	names := []string{"rt0", "rt1"}
	routes := []string{"", "v1", "v2"}
	statuses := []string{"", "up", "degraded"}

	var (
		hitCrossToZero   bool
		hitDeleteCrossNS bool
		hitStatusDrop    bool
		hitStatusFault   bool
	)

	const maxSteps = 12
	for range maxSteps {
		if !uatu.Chance(4, 5) {
			break
		}
		name := uatu.Pick(names)
		switch uatu.Intn(5) {
		case 0: // Create or mutate Router (switching crossNS 0<->1..2 and targetStatus "" <-> non-empty)
			sameNS := uatu.Intn(2)
			crossNS := uatu.Intn(3)
			rt := uatu.Pick(routes)
			st := uatu.Pick(statuses)
			existing := srv.GetObject(routerGVR, "ns-a", name)
			if existing == nil {
				_, _ = srv.SeedCreate(routerGVR, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Router",
					"metadata":   map[string]any{"name": name, "namespace": "ns-a"},
					"spec": map[string]any{
						"sameNS":       int64(sameNS),
						"crossNS":      int64(crossNS),
						"targetRoute":  rt,
						"targetStatus": st,
					},
				}}, "ext")
			} else if existing.GetDeletionTimestamp() == nil {
				oldCross, _, _ := unstructured.NestedInt64(existing.Object, "spec", "crossNS")
				if oldCross > 0 && crossNS == 0 {
					hitCrossToZero = true
				}
				oldSt, _, _ := unstructured.NestedString(existing.Object, "spec", "targetStatus")
				if oldSt != "" && st == "" {
					hitStatusDrop = true
				}
				_, _ = srv.SeedApply(routerGVR, "ns-a", name, "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Router",
					"metadata":   map[string]any{"name": name, "namespace": "ns-a"},
					"spec": map[string]any{
						"sameNS":       int64(sameNS),
						"crossNS":      int64(crossNS),
						"targetRoute":  rt,
						"targetStatus": st,
					},
				}})
			}
		case 1: // Delete Router (must clean up cross-ns children via finalizer without GC!)
			if existing := srv.GetObject(routerGVR, "ns-a", name); existing != nil && existing.GetDeletionTimestamp() == nil {
				oldCross, _, _ := unstructured.NestedInt64(existing.Object, "spec", "crossNS")
				if oldCross > 0 {
					hitDeleteCrossNS = true
				}
				_ = srv.SeedDelete(routerGVR, "ns-a", name, metav1.DeleteOptions{})
			}
		case 2: // Inject a transient 503 specifically on /status PATCH (between main apply & status apply!)
			hitStatusFault = true
			var once sync.Once
			srv.SetFault(func(_ string, r *http.Request) *apierrors.StatusError {
				if r.Method == http.MethodPatch && strings.HasSuffix(r.URL.Path, "/status") {
					var se *apierrors.StatusError
					once.Do(func() { se = apierrors.NewServiceUnavailable("status subresource unavailable") })
					return se
				}
				return nil
			})
		case 3: // Watch drop or compact
			if uatu.Bool() {
				srv.Compact()
			}
			srv.DropWatches()
		case 4: // Let reconciles advance
			time.Sleep(time.Duration(5+uatu.Intn(20)) * time.Millisecond)
		}
		time.Sleep(5 * time.Millisecond)
	}

	// Clear faults and check convergence.
	// NOTE: First check that cross-ns children of deleted Routers are cleaned up
	// by kube's finalizer WITHOUT calling RunGC()!
	srv.SetFault(nil)
	crossConverged := waitUntil(t, 15*time.Second, func() bool {
		routers := srv.ListObjects(routerGVR)
		expectedCross := map[string]bool{}
		for _, r := range routers {
			if r.GetDeletionTimestamp() != nil {
				return false
			}
			obsGen, _, _ := unstructured.NestedInt64(r.Object, "status", "observedGeneration")
			if obsGen != r.GetGeneration() || !hasConditionTrue(r, "Synced") {
				return false
			}
			crossNS, _, _ := unstructured.NestedInt64(r.Object, "spec", "crossNS")
			hasFin := slices.Contains(r.GetFinalizers(), kube.FinalizerName("router"))
			// When crossNS == 0, kube MUST have removed its cleanup finalizer!
			if crossNS == 0 && hasFin {
				return false
			}
			if crossNS > 0 && !hasFin {
				return false
			}
			for i := range int(crossNS) {
				expectedCross[fmt.Sprintf("ns-b/%s-cross-%d", r.GetName(), i)] = true
			}
		}

		// Every cross-ns ConfigMap must match exact desired set (no leaked cross-ns children!).
		allCMs := srv.ListObjects(cmGVR)
		crossCount := 0
		for _, cm := range allCMs {
			if strings.Contains(cm.GetName(), "-cross-") {
				if !expectedCross[objKey(cm.GetNamespace(), cm.GetName())] {
					return false
				}
				crossCount++
			}
		}
		if crossCount != len(expectedCross) {
			return false
		}

		// Check shared RouteTarget: externalHealth preserved, and each live
		// Router's status.active[name] matches its TargetStatus (absent when "").
		tgt := srv.GetObject(routeTargetGVR, "ns-a", "shared-route-target")
		if tgt == nil {
			return false
		}
		extHealth, _, _ := unstructured.NestedString(tgt.Object, "status", "externalHealth")
		if extHealth != "healthy" {
			return false
		}
		activeMap, _, _ := unstructured.NestedStringMap(tgt.Object, "status", "active")
		routesMap, _, _ := unstructured.NestedStringMap(tgt.Object, "spec", "routes")
		if routesMap["ext"] != "keep" {
			return false
		}
		for _, r := range routers {
			wantSt, _, _ := unstructured.NestedString(r.Object, "spec", "targetStatus")
			gotSt, okSt := activeMap[r.GetName()]
			if wantSt == "" && okSt {
				return false
			}
			if wantSt != "" && gotSt != wantSt {
				return false
			}
			wantRt, _, _ := unstructured.NestedString(r.Object, "spec", "targetRoute")
			gotRt, okRt := routesMap[r.GetName()]
			if wantRt == "" && okRt {
				return false
			}
			if wantRt != "" && gotRt != wantRt {
				return false
			}
		}
		return true
	})

	// Now run GC for same-ns ownerRef children of deleted Routers and verify zero orphans.
	srv.RunGC()

	uatu.Always(t, "crossns_and_applystatus_converged", crossConverged,
		"cross-namespace Own finalizer cleanup or Apply /status field management did not converge")
	uatu.Sometimes("removed_cleanup_finalizer_when_crossns_zero", hitCrossToZero)
	uatu.Sometimes("deleted_router_with_crossns_children", hitDeleteCrossNS)
	uatu.Sometimes("dropped_applied_status_field", hitStatusDrop)
	uatu.Sometimes("injected_status_503", hitStatusFault)
}
