package uatu

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"slices"
	"strconv"
	"strings"
	"sync"

	ateapi "go.ate.dev/substrate/api/ateapi/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"

	uatu "github.com/imjasonh/playground/uatu/go"
)

// simWorkerPod models one Kubernetes worker pod in a Substrate WorkerPool.
// Pods start Pending and become active (registered in ateapi by workersync)
// after startupTicks. When Kubernetes terminates a pod, Substrate's
// DeleteWorker workflow drains it and crashes any actor bound to it.
type simWorkerPod struct {
	id           string
	pool         string // "namespace/name"
	capacity     int
	startupTicks int // 0 means Running + registered ACTIVE in ateapi
	bound        map[string]bool
}

func (w *simWorkerPod) active() bool { return w.startupTicks == 0 }
func (w *simWorkerPod) free() int    { return w.capacity - len(w.bound) }

// simActor models an Actor record in Agent Substrate's control plane.
type simActor struct {
	name               string
	uid                string
	atespace           string
	template           string
	sourceTag          string
	state              ateapi.ActorState
	hasEgressPolicy    bool
	hasDurableSnapshot bool
	workerPool         string // "namespace/name" when assigned to a worker
	workerPodID        string
	transitionTicks    int // ticks until async RESUMING/SUSPENDING/REVERTING/DELETING finishes
	revertGen          int // incremented on every successful RevertActor
}

// simFaults controls fault injection in simCluster. All faults are disabled
// during the quiet/drain phase at the end of a run.
type simFaults struct {
	enabled bool

	k8sErrorChance      int // out of 100
	ateErrorChance      int // out of 100
	egressFailChance    int // out of 100
	resumeFailChance    int // out of 100
	actorCrashChance    int // out of 100
	workerPreemptChance int // out of 100
	asyncTransitionMax  int // max ticks for async state transitions
	podStartupMaxTicks  int // max ticks for a new K8s worker pod to become ACTIVE
	listPageSize        int // <=0 disables pagination
	preferBasePlacement bool
}

// simCluster models Kubernetes (WorkerPool /scale subresource + Worker Pods)
// underneath Agent Substrate (ateapi.ControlClient).
type simCluster struct {
	mu sync.Mutex

	atespace        string
	defaultTemplate string
	envTemplate     string
	tags            map[string]bool
	foreignActors   map[string]bool

	// Base worker pool (always-on, not scaled by actorpool).
	basePoolName string
	basePods     []*simWorkerPod

	// Burst worker pool (scaled by actorpool via workerpool.Scaler -> simK8s).
	burstPoolName   string
	burstScalePath  string
	actorsPerWorker int
	burstReplicas   int
	burstPods       []*simWorkerPod

	// K8s projected ServiceAccount bearer token rotation state.
	k8sServerToken string
	k8sClientToken string

	// Substrate actors indexed by actor name.
	actors           map[string]*simActor
	everCreatedNames map[string]bool
	nextUID          int
	nextPodID        int

	faults simFaults

	// Invariant violation flags and reachability counters.
	touchedForeignActor        string
	reusedActorName            string
	scaleDownWhileOccupied     bool
	ranWithoutEgressPolicy     string
	wrongTemplateForTag        string
	workerSlotViolation        string
	burstScaledUp              bool
	burstScaledBackToZero      bool
	hitResourceExhausted       bool
	recoveredFromCrash         bool
	revertedCleanActor         bool
	createdFromTag             bool
	k8sTokenRotatedAndRetried  bool
	egressPolicyRetrySucceeded bool
	listPaginated              bool
}

func newSimCluster(atespace, defaultTmpl, envTmpl, basePool, burstPool string, baseSlots, actorsPerWorker int) *simCluster {
	ns, name, _ := strings.Cut(burstPool, "/")
	c := &simCluster{
		atespace:         atespace,
		defaultTemplate:  defaultTmpl,
		envTemplate:      envTmpl,
		tags:             map[string]bool{"warm-go": true, "warm-rust": true},
		foreignActors:    map[string]bool{"other-service-a": true, "other-service-b": true},
		basePoolName:     basePool,
		burstPoolName:    burstPool,
		burstScalePath:   fmt.Sprintf("/apis/ate.dev/v1/namespaces/%s/workerpools/%s/scale", ns, name),
		actorsPerWorker:  actorsPerWorker,
		k8sServerToken:   "k8s-tok-0",
		k8sClientToken:   "k8s-tok-0",
		actors:           map[string]*simActor{},
		everCreatedNames: map[string]bool{},
	}
	if baseSlots > 0 {
		c.basePods = []*simWorkerPod{{
			id:       "base-0",
			pool:     basePool,
			capacity: baseSlots,
			bound:    map[string]bool{},
		}}
	}
	for foreign := range c.foreignActors {
		c.nextUID++
		c.actors[foreign] = &simActor{
			name:               foreign,
			uid:                fmt.Sprintf("uid-foreign-%d", c.nextUID),
			atespace:           atespace,
			template:           defaultTmpl,
			state:              ateapi.ActorState_ACTOR_STATE_SUSPENDED,
			hasEgressPolicy:    true,
			hasDurableSnapshot: true,
		}
	}
	return c
}

// RoundTrip implements http.RoundTripper to serve the Kubernetes WorkerPool
// /scale subresource directly in-process (no TCP sockets under WASI).
func (c *simCluster) RoundTrip(req *http.Request) (*http.Response, error) {
	c.mu.Lock()
	defer c.mu.Unlock()

	resp := func(code int, body string) *http.Response {
		return &http.Response{
			StatusCode: code,
			Status:     fmt.Sprintf("%d %s", code, http.StatusText(code)),
			Header:     http.Header{"Content-Type": []string{"application/json"}},
			Body:       io.NopCloser(strings.NewReader(body)),
			Request:    req,
		}
	}

	if req.Header.Get("Authorization") != "Bearer "+c.k8sServerToken {
		// Simulate kubelet catching up and rotating the projected token file
		// after the client sees 401.
		c.k8sClientToken = c.k8sServerToken
		c.k8sTokenRotatedAndRetried = true
		return resp(http.StatusUnauthorized, `{"reason":"Unauthorized"}`), nil
	}
	if req.URL.Path != c.burstScalePath {
		return resp(http.StatusNotFound, `{"reason":"NotFound"}`), nil
	}
	if c.faults.enabled && c.faults.k8sErrorChance > 0 && uatu.Intn(100) < c.faults.k8sErrorChance {
		code := http.StatusServiceUnavailable
		if uatu.Bool() {
			code = http.StatusInternalServerError
		}
		return resp(code, `{"reason":"Transient"}`), nil
	}

	switch req.Method {
	case http.MethodGet:
	case http.MethodPatch:
		if ct := req.Header.Get("Content-Type"); ct != "application/merge-patch+json" {
			return resp(http.StatusUnsupportedMediaType, `{"reason":"UnsupportedMediaType"}`), nil
		}
		b, err := io.ReadAll(req.Body)
		if err != nil {
			return resp(http.StatusBadRequest, `{"reason":"BadRequest"}`), nil
		}
		var patch struct {
			Spec struct {
				Replicas int `json:"replicas"`
			} `json:"spec"`
		}
		if err := json.Unmarshal(b, &patch); err != nil {
			return resp(http.StatusBadRequest, `{"reason":"InvalidPatch"}`), nil
		}
		if patch.Spec.Replicas < 0 {
			return resp(http.StatusUnprocessableEntity, `{"reason":"NegativeReplicas"}`), nil
		}
		if patch.Spec.Replicas < c.burstReplicas {
			// Check whether any owned actor is currently assigned to the burst
			// pool — actorpool must never scale down while occupied.
			for _, a := range c.actors {
				if !c.foreignActors[a.name] && a.workerPool == c.burstPoolName {
					c.scaleDownWhileOccupied = true
				}
			}
		}
		prev := c.burstReplicas
		c.burstReplicas = patch.Spec.Replicas
		if c.burstReplicas > 0 {
			c.burstScaledUp = true
		}
		if prev > 0 && c.burstReplicas == 0 {
			c.burstScaledBackToZero = true
		}
	default:
		return resp(http.StatusMethodNotAllowed, `{"reason":"MethodNotAllowed"}`), nil
	}

	var buf bytes.Buffer
	_ = json.NewEncoder(&buf).Encode(map[string]any{
		"kind":   "Scale",
		"spec":   map[string]int{"replicas": c.burstReplicas},
		"status": map[string]any{"replicas": len(c.burstPods)},
	})
	return resp(http.StatusOK, buf.String()), nil
}

// clientToken returns the projected ServiceAccount token currently visible to
// workerpool.Scaler.
func (c *simCluster) clientToken() (string, error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.k8sClientToken, nil
}

// rotateK8sToken rotates the K8s API server's expected token without
// immediately updating the client's projected file, forcing a 401 + retry.
func (c *simCluster) rotateK8sToken(n int) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.k8sServerToken = fmt.Sprintf("k8s-tok-%d", n)
}

// stepK8sAndSubstrate advances the simulated Kubernetes WorkerPool controller
// and Agent Substrate async actor workflows by one tick.
func (c *simCluster) stepK8sAndSubstrate() {
	c.mu.Lock()
	defer c.mu.Unlock()

	// 1. Reconcile burst WorkerPool pods toward burstReplicas.
	for len(c.burstPods) < c.burstReplicas {
		c.nextPodID++
		startup := 0
		if c.faults.enabled && c.faults.podStartupMaxTicks > 0 {
			startup = uatu.Intn(c.faults.podStartupMaxTicks + 1)
		}
		c.burstPods = append(c.burstPods, &simWorkerPod{
			id:           fmt.Sprintf("burst-%d", c.nextPodID),
			pool:         c.burstPoolName,
			capacity:     c.actorsPerWorker,
			startupTicks: startup,
			bound:        map[string]bool{},
		})
	}
	for len(c.burstPods) > c.burstReplicas {
		// Kubernetes picks which worker pod to terminate; Substrate's
		// DeleteWorker crashes any actor bound to it.
		idx := 0
		if len(c.burstPods) > 1 {
			idx = uatu.Intn(len(c.burstPods))
		}
		c.terminatePodLocked(c.burstPods[idx])
		c.burstPods = append(c.burstPods[:idx], c.burstPods[idx+1:]...)
	}

	// Advance Pending worker pods toward Running/ACTIVE.
	for _, p := range c.burstPods {
		if p.startupTicks > 0 {
			p.startupTicks--
		}
	}

	// Optional spontaneous burst worker pod preemption (node disruption).
	if c.faults.enabled && c.faults.workerPreemptChance > 0 && len(c.burstPods) > 0 && uatu.Intn(100) < c.faults.workerPreemptChance {
		idx := uatu.Intn(len(c.burstPods))
		c.terminatePodLocked(c.burstPods[idx])
		c.burstPods = append(c.burstPods[:idx], c.burstPods[idx+1:]...)
	}

	// 2. Advance async Substrate actor transitions in deterministic name order.
	names := make([]string, 0, len(c.actors))
	for name := range c.actors {
		names = append(names, name)
	}
	slices.Sort(names)

	for _, name := range names {
		a := c.actors[name]
		if a == nil || c.foreignActors[name] {
			continue
		}
		if a.transitionTicks > 0 {
			a.transitionTicks--
			if a.transitionTicks > 0 {
				continue
			}
		}
		switch a.state {
		case ateapi.ActorState_ACTOR_STATE_RESUMING:
			if !a.hasEgressPolicy {
				c.ranWithoutEgressPolicy = a.name
			}
			if c.faults.enabled && c.faults.resumeFailChance > 0 && uatu.Intn(100) < c.faults.resumeFailChance {
				// Resume failed mid-restore: release worker, return to SUSPENDED.
				c.releaseWorkerLocked(a)
				a.state = ateapi.ActorState_ACTOR_STATE_SUSPENDED
			} else {
				a.state = ateapi.ActorState_ACTOR_STATE_RUNNING
			}
		case ateapi.ActorState_ACTOR_STATE_SUSPENDING:
			c.releaseWorkerLocked(a)
			a.hasDurableSnapshot = true
			a.state = ateapi.ActorState_ACTOR_STATE_SUSPENDED
		case ateapi.ActorState_ACTOR_STATE_REVERTING:
			c.releaseWorkerLocked(a)
			a.state = ateapi.ActorState_ACTOR_STATE_SUSPENDED
		case ateapi.ActorState_ACTOR_STATE_DELETING:
			c.releaseWorkerLocked(a)
			delete(c.actors, name)
		case ateapi.ActorState_ACTOR_STATE_RUNNING:
			if c.faults.enabled && c.faults.actorCrashChance > 0 && uatu.Intn(100) < c.faults.actorCrashChance {
				c.releaseWorkerLocked(a)
				a.state = ateapi.ActorState_ACTOR_STATE_CRASHED
			}
		}
	}
}

func (c *simCluster) terminatePodLocked(p *simWorkerPod) {
	for actorName := range p.bound {
		if a, ok := c.actors[actorName]; ok {
			a.workerPool = ""
			a.workerPodID = ""
			if a.state == ateapi.ActorState_ACTOR_STATE_RUNNING || a.state == ateapi.ActorState_ACTOR_STATE_RESUMING || a.state == ateapi.ActorState_ACTOR_STATE_SUSPENDING {
				a.state = ateapi.ActorState_ACTOR_STATE_CRASHED
				a.transitionTicks = 0
			}
		}
	}
	clear(p.bound)
}

func (c *simCluster) releaseWorkerLocked(a *simActor) {
	if a.workerPodID == "" {
		return
	}
	for _, p := range c.basePods {
		if p.id == a.workerPodID {
			delete(p.bound, a.name)
		}
	}
	for _, p := range c.burstPods {
		if p.id == a.workerPodID {
			delete(p.bound, a.name)
		}
	}
	a.workerPool = ""
	a.workerPodID = ""
}

func (c *simCluster) pickWorkerLocked() *simWorkerPod {
	var baseAvail, burstAvail []*simWorkerPod
	for _, p := range c.basePods {
		if p.active() && p.free() > 0 {
			baseAvail = append(baseAvail, p)
		}
	}
	for _, p := range c.burstPods {
		if p.active() && p.free() > 0 {
			burstAvail = append(burstAvail, p)
		}
	}
	if c.faults.preferBasePlacement {
		if len(baseAvail) > 0 {
			return baseAvail[0]
		}
		if len(burstAvail) > 0 {
			return burstAvail[uatu.Intn(len(burstAvail))]
		}
		return nil
	}
	all := append(baseAvail, burstAvail...)
	if len(all) == 0 {
		return nil
	}
	return all[uatu.Intn(len(all))]
}

func (c *simCluster) runningActorNames() []string {
	c.mu.Lock()
	defer c.mu.Unlock()
	var out []string
	for name, a := range c.actors {
		if !c.foreignActors[name] && a.state == ateapi.ActorState_ACTOR_STATE_RUNNING {
			out = append(out, name)
		}
	}
	slices.Sort(out)
	return out
}

func (c *simCluster) crashActor(name string) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if a, ok := c.actors[name]; ok && a.state == ateapi.ActorState_ACTOR_STATE_RUNNING {
		c.releaseWorkerLocked(a)
		a.state = ateapi.ActorState_ACTOR_STATE_CRASHED
		a.transitionTicks = 0
	}
}

// checkWorkerSlots verifies bidirectional consistency between worker pod
// bindings and actor records, and that no worker pod exceeds its capacity.
func (c *simCluster) checkWorkerSlots() string {
	c.mu.Lock()
	defer c.mu.Unlock()
	pods := make(map[string]*simWorkerPod, len(c.basePods)+len(c.burstPods))
	for _, p := range append(append([]*simWorkerPod(nil), c.basePods...), c.burstPods...) {
		pods[p.id] = p
		if len(p.bound) > p.capacity {
			return fmt.Sprintf("pod %s bound=%d > capacity=%d", p.id, len(p.bound), p.capacity)
		}
		for actorName := range p.bound {
			a, ok := c.actors[actorName]
			if !ok {
				return fmt.Sprintf("pod %s bound to missing actor %s", p.id, actorName)
			}
			if a.workerPodID != p.id {
				return fmt.Sprintf("pod %s bound to %s whose workerPodID=%q", p.id, actorName, a.workerPodID)
			}
		}
	}
	for name, a := range c.actors {
		switch a.state {
		case ateapi.ActorState_ACTOR_STATE_SUSPENDED, ateapi.ActorState_ACTOR_STATE_CRASHED, ateapi.ActorState_ACTOR_STATE_DELETING:
			if a.workerPodID != "" || a.workerPool != "" {
				return fmt.Sprintf("actor %s in state %v still assigned to %s/%s", name, a.state, a.workerPool, a.workerPodID)
			}
		default:
			if !c.foreignActors[name] && a.workerPodID != "" {
				p, ok := pods[a.workerPodID]
				if !ok || !p.bound[name] {
					return fmt.Sprintf("actor %s points to pod %s without backlink", name, a.workerPodID)
				}
			}
		}
	}
	return ""
}

// --- ateapi.ControlClient implementation ---

type simControlClient struct {
	ateapi.ControlClient
	cluster       *simCluster
	denyAtespaces map[string]bool
	allowNoFaults bool
}

func (s *simControlClient) maybeFault() error {
	if s.allowNoFaults {
		return nil
	}
	f := s.cluster.faults
	if !f.enabled || f.ateErrorChance <= 0 {
		return nil
	}
	if uatu.Intn(100) < f.ateErrorChance {
		if uatu.Bool() {
			return status.Error(codes.Unavailable, "simulated ateapi unavailable")
		}
		return status.Error(codes.Aborted, "simulated actor lease contention")
	}
	return nil
}

func (s *simControlClient) nextTransitionTicks() int {
	if !s.cluster.faults.enabled || s.cluster.faults.asyncTransitionMax <= 0 {
		return 0
	}
	return uatu.Intn(s.cluster.faults.asyncTransitionMax + 1)
}

func (s *simControlClient) GetActorTemplate(_ context.Context, req *ateapi.GetActorTemplateRequest, _ ...grpc.CallOption) (*ateapi.ActorTemplate, error) {
	s.cluster.mu.Lock()
	defer s.cluster.mu.Unlock()
	ref := req.GetActorTemplate()
	if ref.GetAtespace() != s.cluster.atespace {
		return nil, status.Error(codes.NotFound, "atespace not found")
	}
	if ref.GetName() != s.cluster.defaultTemplate && ref.GetName() != s.cluster.envTemplate {
		return nil, status.Errorf(codes.NotFound, "template %q not found", ref.GetName())
	}
	return &ateapi.ActorTemplate{
		Metadata: &ateapi.ResourceMetadata{Atespace: ref.GetAtespace(), Name: ref.GetName()},
	}, nil
}

func (s *simControlClient) ListActors(_ context.Context, req *ateapi.ListActorsRequest, _ ...grpc.CallOption) (*ateapi.ListActorsResponse, error) {
	s.cluster.mu.Lock()
	defer s.cluster.mu.Unlock()
	if s.denyAtespaces[req.GetAtespace()] {
		return nil, status.Error(codes.PermissionDenied, "caller has no viewer role on atespace")
	}
	if err := s.maybeFault(); err != nil {
		return nil, err
	}
	var names []string
	for name, a := range s.cluster.actors {
		if a.atespace == req.GetAtespace() {
			names = append(names, name)
		}
	}
	slices.Sort(names)

	start := 0
	if tok := req.GetOptions().GetPageToken(); tok != "" {
		n, err := strconv.Atoi(tok)
		if err != nil || n < 0 || n > len(names) {
			return nil, status.Error(codes.InvalidArgument, "bad page token")
		}
		start = n
	}
	end := len(names)
	var nextToken string
	if ps := s.cluster.faults.listPageSize; ps > 0 && start+ps < end {
		end = start + ps
		nextToken = strconv.Itoa(end)
		s.cluster.listPaginated = true
	}

	out := make([]*ateapi.Actor, 0, end-start)
	for _, name := range names[start:end] {
		a := s.cluster.actors[name]
		st := &ateapi.ActorStatus{State: a.state}
		if a.workerPool != "" {
			ns, pool, _ := strings.Cut(a.workerPool, "/")
			st.WorkerAssignment = &ateapi.WorkerAssignment{
				WorkerNamespace: ns,
				WorkerPool:      pool,
			}
		}
		out = append(out, &ateapi.Actor{
			Metadata: &ateapi.ResourceMetadata{
				Atespace: a.atespace,
				Name:     a.name,
				Uid:      a.uid,
			},
			Status: st,
		})
	}
	return &ateapi.ListActorsResponse{
		Actors:        out,
		NextPageToken: nextToken,
	}, nil
}

func (s *simControlClient) CreateActor(_ context.Context, req *ateapi.CreateActorRequest, _ ...grpc.CallOption) (*ateapi.Actor, error) {
	s.cluster.mu.Lock()
	defer s.cluster.mu.Unlock()
	if err := s.maybeFault(); err != nil {
		return nil, err
	}
	actor := req.GetActor()
	name := actor.GetMetadata().GetName()
	if s.cluster.foreignActors[name] {
		s.cluster.touchedForeignActor = "create:" + name
	}
	if _, exists := s.cluster.actors[name]; exists {
		return nil, status.Errorf(codes.AlreadyExists, "actor %q exists", name)
	}
	if s.cluster.everCreatedNames[name] {
		s.cluster.reusedActorName = name
	}
	s.cluster.everCreatedNames[name] = true
	tmpl := actor.GetActorTemplate().GetName()
	if tmpl != s.cluster.defaultTemplate && tmpl != s.cluster.envTemplate {
		return nil, status.Errorf(codes.NotFound, "template %q not found", tmpl)
	}
	srcTag := actor.GetSourceTag().GetName()
	if srcTag != "" {
		if !s.cluster.tags[srcTag] {
			return nil, status.Errorf(codes.NotFound, "tag %q not found", srcTag)
		}
		if s.cluster.envTemplate != "" && tmpl != s.cluster.envTemplate {
			s.cluster.wrongTemplateForTag = name
			return nil, status.Error(codes.InvalidArgument, "tag cloning requires volume-free env template")
		}
		s.cluster.createdFromTag = true
	}
	s.cluster.nextUID++
	uid := fmt.Sprintf("uid-%d", s.cluster.nextUID)
	s.cluster.actors[name] = &simActor{
		name:               name,
		uid:                uid,
		atespace:           actor.GetMetadata().GetAtespace(),
		template:           tmpl,
		sourceTag:          srcTag,
		state:              ateapi.ActorState_ACTOR_STATE_SUSPENDED,
		hasDurableSnapshot: srcTag != "",
	}
	return &ateapi.Actor{
		Metadata: &ateapi.ResourceMetadata{Atespace: actor.GetMetadata().GetAtespace(), Name: name, Uid: uid},
		Status:   &ateapi.ActorStatus{State: ateapi.ActorState_ACTOR_STATE_SUSPENDED},
	}, nil
}

func (s *simControlClient) CreateActorEgressPolicy(_ context.Context, req *ateapi.CreateActorEgressPolicyRequest, _ ...grpc.CallOption) (*ateapi.EgressPolicy, error) {
	s.cluster.mu.Lock()
	defer s.cluster.mu.Unlock()
	if !s.allowNoFaults && s.cluster.faults.enabled && s.cluster.faults.egressFailChance > 0 && uatu.Intn(100) < s.cluster.faults.egressFailChance {
		return nil, status.Error(codes.Unavailable, "simulated egress policy write failure")
	}
	name := req.GetActor().GetName()
	if s.cluster.foreignActors[name] {
		s.cluster.touchedForeignActor = "egress:" + name
	}
	a, ok := s.cluster.actors[name]
	if !ok {
		return nil, status.Errorf(codes.NotFound, "actor %q not found", name)
	}
	if a.hasEgressPolicy {
		return nil, status.Errorf(codes.AlreadyExists, "egress policy exists for %q", name)
	}
	a.hasEgressPolicy = true
	return req.GetEgressPolicy(), nil
}

func (s *simControlClient) ResumeActor(_ context.Context, req *ateapi.ResumeActorRequest, _ ...grpc.CallOption) (*ateapi.ResumeActorResponse, error) {
	s.cluster.mu.Lock()
	defer s.cluster.mu.Unlock()
	if err := s.maybeFault(); err != nil {
		return nil, err
	}
	name := req.GetActor().GetName()
	if s.cluster.foreignActors[name] {
		s.cluster.touchedForeignActor = "resume:" + name
	}
	a, ok := s.cluster.actors[name]
	if !ok {
		return nil, status.Errorf(codes.NotFound, "actor %q not found", name)
	}
	if a.state != ateapi.ActorState_ACTOR_STATE_SUSPENDED {
		return nil, status.Errorf(codes.FailedPrecondition, "actor %q is %v, not SUSPENDED", name, a.state)
	}
	if !a.hasEgressPolicy {
		// Real Substrate allows resuming without an egress policy (leaving
		// actor with no egress), which breaks ci-substrate's runner; flag it.
		s.cluster.ranWithoutEgressPolicy = name
	}
	pod := s.cluster.pickWorkerLocked()
	if pod == nil {
		s.cluster.hitResourceExhausted = true
		return nil, status.Error(codes.ResourceExhausted, "no worker with available capacity")
	}
	pod.bound[name] = true
	a.workerPool = pod.pool
	a.workerPodID = pod.id
	ticks := s.nextTransitionTicks()
	if ticks == 0 {
		a.state = ateapi.ActorState_ACTOR_STATE_RUNNING
	} else {
		a.state = ateapi.ActorState_ACTOR_STATE_RESUMING
		a.transitionTicks = ticks
	}
	return &ateapi.ResumeActorResponse{}, nil
}

func (s *simControlClient) SuspendActor(_ context.Context, req *ateapi.SuspendActorRequest, _ ...grpc.CallOption) (*ateapi.SuspendActorResponse, error) {
	s.cluster.mu.Lock()
	defer s.cluster.mu.Unlock()
	if err := s.maybeFault(); err != nil {
		return nil, err
	}
	name := req.GetActor().GetName()
	if s.cluster.foreignActors[name] {
		s.cluster.touchedForeignActor = "suspend:" + name
	}
	a, ok := s.cluster.actors[name]
	if !ok {
		return nil, status.Errorf(codes.NotFound, "actor %q not found", name)
	}
	if a.state != ateapi.ActorState_ACTOR_STATE_RUNNING {
		return nil, status.Errorf(codes.FailedPrecondition, "actor %q is %v, not RUNNING", name, a.state)
	}
	ticks := s.nextTransitionTicks()
	if ticks == 0 {
		s.cluster.releaseWorkerLocked(a)
		a.hasDurableSnapshot = true
		a.state = ateapi.ActorState_ACTOR_STATE_SUSPENDED
	} else {
		a.state = ateapi.ActorState_ACTOR_STATE_SUSPENDING
		a.transitionTicks = ticks
	}
	return &ateapi.SuspendActorResponse{}, nil
}

func (s *simControlClient) RevertActor(_ context.Context, req *ateapi.RevertActorRequest, _ ...grpc.CallOption) (*ateapi.RevertActorResponse, error) {
	s.cluster.mu.Lock()
	defer s.cluster.mu.Unlock()
	if err := s.maybeFault(); err != nil {
		return nil, err
	}
	name := req.GetActor().GetName()
	if s.cluster.foreignActors[name] {
		s.cluster.touchedForeignActor = "revert:" + name
	}
	a, ok := s.cluster.actors[name]
	if !ok {
		return nil, status.Errorf(codes.NotFound, "actor %q not found", name)
	}
	if a.state != ateapi.ActorState_ACTOR_STATE_RUNNING && a.state != ateapi.ActorState_ACTOR_STATE_CRASHED {
		return nil, status.Errorf(codes.FailedPrecondition, "actor %q is %v, not RUNNING/CRASHED", name, a.state)
	}
	if a.state == ateapi.ActorState_ACTOR_STATE_CRASHED {
		s.cluster.recoveredFromCrash = true
	}
	s.cluster.revertedCleanActor = true
	a.revertGen++
	ticks := s.nextTransitionTicks()
	if ticks == 0 {
		s.cluster.releaseWorkerLocked(a)
		a.state = ateapi.ActorState_ACTOR_STATE_SUSPENDED
	} else {
		a.state = ateapi.ActorState_ACTOR_STATE_REVERTING
		a.transitionTicks = ticks
	}
	return &ateapi.RevertActorResponse{}, nil
}

func (s *simControlClient) DeleteActor(_ context.Context, req *ateapi.DeleteActorRequest, _ ...grpc.CallOption) (*ateapi.Actor, error) {
	s.cluster.mu.Lock()
	defer s.cluster.mu.Unlock()
	if err := s.maybeFault(); err != nil {
		return nil, err
	}
	name := req.GetActor().GetName()
	if s.cluster.foreignActors[name] {
		s.cluster.touchedForeignActor = "delete:" + name
	}
	a, ok := s.cluster.actors[name]
	if !ok {
		return nil, status.Errorf(codes.NotFound, "actor %q not found", name)
	}
	if a.state == ateapi.ActorState_ACTOR_STATE_CRASHED {
		s.cluster.recoveredFromCrash = true
	}
	ticks := s.nextTransitionTicks()
	if ticks == 0 {
		s.cluster.releaseWorkerLocked(a)
		delete(s.cluster.actors, name)
	} else {
		s.cluster.releaseWorkerLocked(a)
		a.state = ateapi.ActorState_ACTOR_STATE_DELETING
		a.transitionTicks = ticks
	}
	return &ateapi.Actor{
		Metadata: &ateapi.ResourceMetadata{Atespace: a.atespace, Name: a.name, Uid: a.uid},
	}, nil
}
