package uatu

import (
	"context"
	"log/slog"
	"runtime"
	"sync"
	"testing"
	"time"

	"github.com/chainguard-dev/clog"
	"github.com/imjasonh/playground/kube"
	uatu "github.com/imjasonh/playground/uatu/go"
	"k8s.io/apimachinery/pkg/apis/meta/v1/unstructured"
	"k8s.io/apimachinery/pkg/runtime/schema"
)

// Ledger is a custom resource whose status.version monotonically tracks
// spec.target. During shard handover between replicas, if an acquiring replica
// has a lagged watch, kube's precondition (metadata.resourceVersion on status
// apply) must prevent it from overwriting a newer status with stale data.
type Ledger struct {
	kube.Object `kube:"group=uatu.example.dev"`
	Spec        LedgerSpec   `json:"spec"`
	Status      LedgerStatus `json:"status,omitzero"`
}

type LedgerSpec struct {
	Target int `json:"target"`
}

type LedgerStatus struct {
	Applied            int              `json:"applied,omitzero"`
	ObservedGeneration int64            `json:"observedGeneration,omitzero"`
	Conditions         []kube.Condition `json:"conditions,omitempty"`
}

var ledgerGVR = schema.GroupVersionResource{Group: "uatu.example.dev", Version: "v1", Resource: "ledgers"}

type ledgerState struct {
	mu          sync.Mutex
	active      map[kube.Key]string // key -> replicaID currently reconciling it
	overlap     bool
	maxApplied  map[string]int // name -> highest status.applied ever written to API server
	regressed   bool
	reconcilers map[string]int // replicaID -> reconcile count
}

type ledgerReconciler struct {
	replicaID string
	state     *ledgerState
	srv       *apiServer
}

func (r *ledgerReconciler) Reconcile(ctx context.Context, l *Ledger) error {
	key := l.Key()
	r.state.mu.Lock()
	if other, busy := r.state.active[key]; busy {
		r.state.overlap = true
		_ = other
	}
	r.state.active[key] = r.replicaID
	r.state.reconcilers[r.replicaID]++
	r.state.mu.Unlock()
	defer func() {
		r.state.mu.Lock()
		delete(r.state.active, key)
		r.state.mu.Unlock()
	}()

	// Monotonically advance Status.Applied toward Spec.Target.
	if l.Status.Applied < l.Spec.Target {
		l.Status.Applied++
		kube.RequeueAfter(ctx, 20*time.Millisecond)
	}
	return nil
}

// TestUatuShardsAndHandover runs multiple kube.Manager replicas with sharding
// against a shared real-k8s-backed API server (real coordination.k8s.io/v1
// Leases with optimistic concurrency and resourceVersion preconditions on SSA
// status writes).
//
// Under uatu (GOOS=wasip1 GOARCH=wasm), virtual time advances instantaneously
// across leaseDuration (15s) and retryPeriod (2s) so full shard handovers and
// crash takeovers run in milliseconds.
func TestUatuShardsAndHandover(t *testing.T) {
	if runtime.GOOS != "wasip1" && testing.Short() {
		t.Skip("sharding test uses 15s leaseDuration; run under uatu or without -short")
	}

	srv := newAPIServer()
	state := &ledgerState{
		active:      map[kube.Key]string{},
		maxApplied:  map[string]int{},
		reconcilers: map[string]int{},
	}

	numShards := 2
	if uatu.Bool() {
		numShards = 1 // LeaderElection mode
	}

	type replica struct {
		id     string
		cancel context.CancelFunc
		done   chan error
		alive  bool
	}
	replicas := map[string]*replica{}

	startReplica := func(id string) {
		ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
		m := &kube.Manager{
			Name:            "ledger-uatu",
			Namespace:       "default",
			LeaseNamespace:  "default",
			LeaderElection:  true,
			Shards:          numShards,
			DisableProtobuf: true,
			Transport:       srv.Transport(id),
		}
		done := make(chan error, 1)
		rec := &ledgerReconciler{replicaID: id, state: state, srv: srv}
		go func() {
			done <- m.Run(ctx, kube.For[Ledger](rec, kube.Workers(2), kube.Resync(0)))
		}()
		replicas[id] = &replica{id: id, cancel: cancel, done: done, alive: true}
	}

	stopReplica := func(id string) {
		rep := replicas[id]
		if rep == nil || !rep.alive {
			return
		}
		rep.alive = false
		rep.cancel()
		if err := <-rep.done; err != nil {
			t.Errorf("replica %s error: %v", id, err)
		}
	}

	defer func() {
		srv.SetFault(nil)
		srv.SetWatchLag("r1", false)
		srv.SetWatchLag("r2", false)
		for id := range replicas {
			stopReplica(id)
		}
	}()

	// Start replica 1 and wait for CRD + initial lease acquisition.
	startReplica("r1")
	ok := waitUntil(t, 20*time.Second, func() bool {
		return srv.GetObject(schema.GroupVersionResource{
			Group: "apiextensions.k8s.io", Version: "v1", Resource: "customresourcedefinitions",
		}, "", "ledgers.uatu.example.dev") != nil
	})
	uatu.Always(t, "crd_installed", ok, "ledgers CRD was not installed")

	// Seed 2 Ledger objects.
	ledgerNames := []string{"l0", "l1"}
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

	// Track monotonic status.applied directly on the API server after each step.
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

	var (
		startedR2 bool
		laggedR2  bool
		stoppedR1 bool
	)

	// Under native go test (real wall clock), limit steps so the test finishes fast.
	maxSteps := 8
	if runtime.GOOS != "wasip1" {
		maxSteps = 2
	}

	for range maxSteps {
		if !uatu.Chance(4, 5) {
			break
		}
		switch uatu.Intn(5) {
		case 0: // Start replica 2 (triggers shard rebalancing or standby)
			if !startedR2 {
				startedR2 = true
				if uatu.Bool() {
					// Lag r2's watch during startup/handover to test stale-cache
					// resourceVersion precondition!
					laggedR2 = true
					srv.SetWatchLag("r2", true)
				}
				startReplica("r2")
			}
		case 1: // Increase target on a Ledger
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
		case 2: // Gracefully stop r1 (if r2 is running) -> triggers handover!
			if startedR2 && !stoppedR1 {
				stoppedR1 = true
				stopReplica("r1")
			}
		case 3: // Unlag r2's watch
			if laggedR2 {
				srv.SetWatchLag("r2", false)
			}
		case 4: // Advance virtual time across a lease retryPeriod
			time.Sleep(2500 * time.Millisecond)
		}
		checkMonotonic()
		time.Sleep(200 * time.Millisecond)
		checkMonotonic()
	}

	// Ensure at least one replica is alive and unlagged, then wait for convergence.
	srv.SetWatchLag("r1", false)
	srv.SetWatchLag("r2", false)
	srv.SetFault(nil)
	if !replicas["r1"].alive && (!startedR2 || !replicas["r2"].alive) {
		startReplica("r1")
	}

	converged := waitUntil(t, 40*time.Second, func() bool {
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
		return true
	})

	state.mu.Lock()
	overlap := state.overlap
	regressed := state.regressed
	bothWorked := state.reconcilers["r1"] > 0 && state.reconcilers["r2"] > 0
	state.mu.Unlock()

	uatu.Always(t, "no_concurrent_reconcile_across_replicas", !overlap, "two replicas reconciled the same Ledger concurrently")
	uatu.Always(t, "monotonic_status_no_regression", !regressed, "status.applied regressed (stale shard holder overwrote newer status)")
	uatu.Always(t, "ledgers_converged", converged, "Ledgers did not converge to target after handover")
	uatu.Sometimes("two_replicas_active", startedR2)
	uatu.Sometimes("handover_completed", bothWorked)
	uatu.Sometimes("lagged_watch_during_handover", laggedR2)
	uatu.Sometimes("stopped_primary_replica", stoppedR1)
}
