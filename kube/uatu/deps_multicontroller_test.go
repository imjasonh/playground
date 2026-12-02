package uatu

import (
	"context"
	"fmt"
	"log/slog"
	"strconv"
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

// Producer owns a ConfigMap (or prunes it when Value == 0) with label app=<Label>.
type Producer struct {
	kube.Object `kube:"group=uatu.example.dev,version=v1"`
	Spec        ProducerSpec   `json:"spec"`
	Status      ProducerStatus `json:"status,omitzero"`
}

type ProducerSpec struct {
	ConfigName string `json:"configName"`
	Value      int    `json:"value"`
	Label      string `json:"label"`
}

type ProducerStatus struct {
	ObservedGeneration int64            `json:"observedGeneration,omitzero"`
	Conditions         []kube.Condition `json:"conditions,omitempty"`
}

// Consumer reads ConfigMaps via kube.Get (by name) and kube.List (by label
// selector), exercising kube's dynamic dependency tracker (deps.go) across
// controllers sharing the same Manager cache and ownWrites overlay.
type Consumer struct {
	kube.Object `kube:"group=uatu.example.dev,version=v1"`
	Spec        ConsumerSpec   `json:"spec"`
	Status      ConsumerStatus `json:"status,omitzero"`
}

type ConsumerSpec struct {
	WatchName  string `json:"watchName"`
	WatchLabel string `json:"watchLabel"`
}

type ConsumerStatus struct {
	ObservedGeneration int64            `json:"observedGeneration,omitzero"`
	GotValue           int              `json:"gotValue"`
	ListCount          int              `json:"listCount"`
	ListSum            int              `json:"listSum"`
	Conditions         []kube.Condition `json:"conditions,omitempty"`
}

var (
	producerGVR = schema.GroupVersionResource{Group: "uatu.example.dev", Version: "v1", Resource: "producers"}
	consumerGVR = schema.GroupVersionResource{Group: "uatu.example.dev", Version: "v1", Resource: "consumers"}
)

type producerReconciler struct{}

func (r *producerReconciler) Reconcile(ctx context.Context, p *Producer) error {
	if p.Spec.Value > 0 && p.Spec.ConfigName != "" {
		kube.Own(ctx, &k8s.ConfigMap{
			Object: kube.Object{ObjectMeta: kube.ObjectMeta{
				Namespace: p.Namespace,
				Name:      p.Spec.ConfigName,
				Labels:    map[string]string{"app": p.Spec.Label},
			}},
			Data: map[string]string{"val": strconv.Itoa(p.Spec.Value)},
		})
	}
	return nil
}

type consumerReconciler struct{}

func (r *consumerReconciler) Reconcile(ctx context.Context, c *Consumer) error {
	gotVal := -1
	if c.Spec.WatchName != "" {
		if cm := kube.Get[k8s.ConfigMap](ctx, c.Namespace, c.Spec.WatchName); cm != nil {
			if v, err := strconv.Atoi(cm.Data["val"]); err == nil {
				gotVal = v
			}
		}
	}
	listCount, listSum := 0, 0
	if c.Spec.WatchLabel != "" {
		cms := kube.List[k8s.ConfigMap](ctx,
			kube.InNamespace(c.Namespace),
			kube.MatchingLabels(map[string]string{"app": c.Spec.WatchLabel}),
		)
		for _, cm := range cms {
			listCount++
			if v, err := strconv.Atoi(cm.Data["val"]); err == nil {
				listSum += v
			}
		}
	}
	c.Status.GotValue = gotVal
	c.Status.ListCount = listCount
	c.Status.ListSum = listSum
	return nil
}

// TestUatuMultiControllerDepsAndOwnWrites runs two controllers in the same
// Manager sharing a ConfigMap informer cache:
//   - Producer owns/updates/relabels/prunes ConfigMaps (populating ownWrites)
//   - Consumer reads ConfigMaps via kube.Get (including negative deps) and
//     kube.List with MatchingLabels (deps.go)
//
// Under watch stalls, 410 Gone relists, and dynamic spec/label changes, every
// Consumer's status MUST converge to match the exact API server ConfigMap state.
// In particular, if Producer writes or prunes a ConfigMap into the shared
// ownWrites overlay and a 410 Gone relist lands before the watch delivers that
// event, Consumer MUST still be notified via deps.changed and converge.
func TestUatuMultiControllerDepsAndOwnWrites(t *testing.T) {
	srv := newAPIServer()
	m := &kube.Manager{
		Name:            "deps-uatu",
		Namespace:       "default",
		DisableProtobuf: true,
		Transport:       srv.Transport("r1"),
	}
	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	done := make(chan error, 1)
	go func() {
		done <- m.Run(ctx,
			kube.For[Producer](&producerReconciler{}, kube.Workers(2), kube.Resync(0)),
			kube.For[Consumer](&consumerReconciler{}, kube.Workers(2), kube.Resync(0)),
		)
	}()
	defer func() {
		srv.SetWatchLagGVR(cmGVR, false)
		cancel()
		if err := <-done; err != nil {
			t.Errorf("manager error: %v", err)
		}
	}()

	crdGVR := schema.GroupVersionResource{Group: "apiextensions.k8s.io", Version: "v1", Resource: "customresourcedefinitions"}
	ok := waitUntil(t, 15*time.Second, func() bool {
		return srv.GetObject(crdGVR, "", "producers.uatu.example.dev") != nil &&
			srv.GetObject(crdGVR, "", "consumers.uatu.example.dev") != nil
	})
	uatu.Always(t, "crds_installed", ok, "CRDs were not installed")

	// Seed two Producers and two Consumers.
	labels := []string{"red", "blue"}
	cmNames := []string{"cm-0", "cm-1"}
	producers := []string{"p0", "p1"}
	consumers := []string{"c0", "c1"}

	for i, p := range producers {
		_, err := srv.SeedCreate(producerGVR, &unstructured.Unstructured{Object: map[string]any{
			"apiVersion": "uatu.example.dev/v1",
			"kind":       "Producer",
			"metadata":   map[string]any{"name": p, "namespace": "default"},
			"spec": map[string]any{
				"configName": cmNames[i],
				"value":      int64(i + 1),
				"label":      labels[i],
			},
		}}, "ext")
		if err != nil {
			t.Fatalf("seed producer %s: %v", p, err)
		}
	}
	for i, c := range consumers {
		_, err := srv.SeedCreate(consumerGVR, &unstructured.Unstructured{Object: map[string]any{
			"apiVersion": "uatu.example.dev/v1",
			"kind":       "Consumer",
			"metadata":   map[string]any{"name": c, "namespace": "default"},
			"spec": map[string]any{
				"watchName":  cmNames[i],
				"watchLabel": labels[i],
			},
		}}, "ext")
		if err != nil {
			t.Fatalf("seed consumer %s: %v", c, err)
		}
	}

	// Wait for initial sync so both Producer and Consumer have reconciled at least once.
	_ = waitUntil(t, 5*time.Second, func() bool {
		c0 := srv.GetObject(consumerGVR, "default", "c0")
		if c0 == nil {
			return false
		}
		got, _, _ := unstructured.NestedInt64(c0.Object, "status", "gotValue")
		return got == 1
	})

	var (
		hitStallRelist bool
		hitPrune       bool
		hitRelabel     bool
	)

	const maxSteps = 12
	for range maxSteps {
		if !uatu.Chance(4, 5) {
			break
		}
		switch uatu.Intn(6) {
		case 0: // Stall ONLY ConfigMap watches so Producer still reconciles and populates ownWrites!
			srv.SetWatchLagGVR(cmGVR, true)
		case 1: // Mutate a Producer's value (0 = prune, 1..4 = update)
			p := uatu.Pick(producers)
			idx := 0
			if p == "p1" {
				idx = 1
			}
			val := int64(uatu.Intn(5))
			if val == 0 {
				hitPrune = true
			}
			lbl := uatu.Pick(labels)
			if lbl != labels[idx] {
				hitRelabel = true
			}
			_, _ = srv.SeedApply(producerGVR, "default", p, "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
				"apiVersion": "uatu.example.dev/v1",
				"kind":       "Producer",
				"metadata":   map[string]any{"name": p, "namespace": "default"},
				"spec": map[string]any{
					"configName": cmNames[idx],
					"value":      val,
					"label":      lbl,
				},
			}})
		case 2: // Force 410 Gone relist (specifically catches ownWrites vs replace notification bugs!)
			hitStallRelist = true
			srv.Compact()
			srv.DropWatches()
		case 3: // Unstall ConfigMap watches
			srv.SetWatchLagGVR(cmGVR, false)
		case 4: // Mutate a Consumer's watchName / watchLabel (exercises deps.retain)
			c := uatu.Pick(consumers)
			_, _ = srv.SeedApply(consumerGVR, "default", c, "", "ext", true, &unstructured.Unstructured{Object: map[string]any{
				"apiVersion": "uatu.example.dev/v1",
				"kind":       "Consumer",
				"metadata":   map[string]any{"name": c, "namespace": "default"},
				"spec": map[string]any{
					"watchName":  uatu.Pick(cmNames),
					"watchLabel": uatu.Pick(labels),
				},
			}})
		case 5: // External delete of a ConfigMap (Producer must recreate if value > 0)
			cm := uatu.Pick(cmNames)
			if srv.GetObject(cmGVR, "default", cm) != nil {
				_ = srv.SeedDelete(cmGVR, "default", cm, metav1.DeleteOptions{})
			}
		}
		time.Sleep(15 * time.Millisecond)
	}

	srv.SetWatchLagGVR(cmGVR, false)

	// Verify exact convergence of Producers -> ConfigMaps -> Consumers.
	var diag string
	converged := waitUntil(t, 15*time.Second, func() bool {
		srv.RunGC()
		// 1. Every Producer's ConfigMap must match its spec.
		for _, pName := range producers {
			p := srv.GetObject(producerGVR, "default", pName)
			if p == nil {
				continue
			}
			cmName, _, _ := unstructured.NestedString(p.Object, "spec", "configName")
			val, _, _ := unstructured.NestedInt64(p.Object, "spec", "value")
			lbl, _, _ := unstructured.NestedString(p.Object, "spec", "label")
			cm := srv.GetObject(cmGVR, "default", cmName)
			if val > 0 {
				if cm == nil {
					diag = fmt.Sprintf("producer %s wants %s=%d (app=%s) but cm is nil", pName, cmName, val, lbl)
					return false
				}
				gotVal, _, _ := unstructured.NestedString(cm.Object, "data", "val")
				if gotVal != strconv.FormatInt(val, 10) || cm.GetLabels()["app"] != lbl {
					diag = fmt.Sprintf("producer %s wants %s=%d (app=%s) got val=%q app=%q", pName, cmName, val, lbl, gotVal, cm.GetLabels()["app"])
					return false
				}
			} else if cm != nil {
				diag = fmt.Sprintf("producer %s wants %s pruned (val=0) but cm still exists", pName, cmName)
				return false
			}
		}
		// 2. Every Consumer's status must match ground truth from API server ConfigMaps.
		for _, cName := range consumers {
			c := srv.GetObject(consumerGVR, "default", cName)
			if c == nil {
				continue
			}
			watchName, _, _ := unstructured.NestedString(c.Object, "spec", "watchName")
			watchLabel, _, _ := unstructured.NestedString(c.Object, "spec", "watchLabel")
			wantGot := int64(-1)
			if cm := srv.GetObject(cmGVR, "default", watchName); cm != nil {
				if s, _, _ := unstructured.NestedString(cm.Object, "data", "val"); s != "" {
					if v, err := strconv.ParseInt(s, 10, 64); err == nil {
						wantGot = v
					}
				}
			}
			wantCount, wantSum := int64(0), int64(0)
			for _, cmName := range cmNames {
				if cm := srv.GetObject(cmGVR, "default", cmName); cm != nil && cm.GetLabels()["app"] == watchLabel {
					wantCount++
					if s, _, _ := unstructured.NestedString(cm.Object, "data", "val"); s != "" {
						if v, err := strconv.ParseInt(s, 10, 64); err == nil {
							wantSum += v
						}
					}
				}
			}
			gotVal, _, _ := unstructured.NestedInt64(c.Object, "status", "gotValue")
			gotCount, _, _ := unstructured.NestedInt64(c.Object, "status", "listCount")
			gotSum, _, _ := unstructured.NestedInt64(c.Object, "status", "listSum")
			obsGen, _, _ := unstructured.NestedInt64(c.Object, "status", "observedGeneration")
			if obsGen != c.GetGeneration() || gotVal != wantGot || gotCount != wantCount || gotSum != wantSum {
				diag = fmt.Sprintf("consumer %s (watchName=%s watchLabel=%s): got (obsGen=%d/%d gotVal=%d listCount=%d listSum=%d), want (gotVal=%d listCount=%d listSum=%d)",
					cName, watchName, watchLabel, obsGen, c.GetGeneration(), gotVal, gotCount, gotSum, wantGot, wantCount, wantSum)
				return false
			}
		}
		return true
	})

	uatu.Always(t, "multicontroller_deps_converged", converged,
		"multi-controller deps / ownWrites did not converge: %s", diag)
	uatu.Sometimes("hit_stall_and_relist", hitStallRelist)
	uatu.Sometimes("hit_prune", hitPrune)
	uatu.Sometimes("hit_relabel", hitRelabel)
}
