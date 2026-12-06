// Command ateapisim runs a standalone, deterministic, fault-injectable
// ateapi.ControlServer (TLS/mTLS gRPC on 10.96.0.2:443), a lightweight
// workerv1.WorkerService queue server (gRPC on 10.96.0.2:8980), and an
// internal admin HTTP server (10.96.0.2:8080) inside uatu's multi-process Wasm
// cluster. Running it in its own Wasm process separates it from k8ssim's
// k8s.io/apiserver (avoiding etcd/ateapi protobuf extension conflicts) and
// enables independent atecontroller <-> ateapi vs. atecontroller <-> k8s
// network partitions.
package main

import (
	"context"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"maps"
	"net"
	"net/http"
	"os"
	"sort"
	"strconv"
	"sync"
	"sync/atomic"

	ateapi "go.ate.dev/substrate/api/ateapi/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"

	workerv1 "github.com/imjasonh/playground/ci-substrate/api/worker/v1"
)

func randIntn(n int) int {
	if n <= 1 {
		return 0
	}
	var b [8]byte
	_, _ = rand.Read(b[:])
	return int(binary.LittleEndian.Uint64(b[:]) % uint64(n))
}

type actorRecord struct {
	proto     *ateapi.Actor
	hasPolicy bool
	worker    string // bound ACTIVE worker name while RUNNING
}

type fakeAteAPI struct {
	ateapi.UnimplementedControlServer
	mu              sync.Mutex
	ver             int64
	workers         map[string]*ateapi.Worker
	actors          map[string]*actorRecord // key: atespace + "/" + name
	baseSlots       int
	actorsPerWorker int
	pageSize        int
	faultPct        atomic.Int32
}

func (f *fakeAteAPI) maybeFault() error {
	pct := int(f.faultPct.Load())
	if pct <= 0 || randIntn(100) >= pct {
		return nil
	}
	if randIntn(2) == 0 {
		return status.Error(codes.Unavailable, "simulated ateapi unavailable")
	}
	return status.Error(codes.Aborted, "simulated ateapi version conflict")
}

func cloneWorker(w *ateapi.Worker) *ateapi.Worker {
	return proto.Clone(w).(*ateapi.Worker)
}

func cloneActor(a *ateapi.Actor) *ateapi.Actor {
	return proto.Clone(a).(*ateapi.Actor)
}

func actorKey(atespace, name string) string {
	return atespace + "/" + name
}

// --- Worker RPCs (used by atecontroller) ---

func (f *fakeAteAPI) ListWorkers(_ context.Context, req *ateapi.ListWorkersRequest) (*ateapi.ListWorkersResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	outln("ATEAPI_RPC method=ListWorkers")
	names := make([]string, 0, len(f.workers))
	for k := range f.workers {
		names = append(names, k)
	}
	sort.Strings(names)

	token := req.GetOptions().GetPageToken()
	start := 0
	if token != "" {
		// Stateless cursor: resume strictly after the last returned worker name.
		start = sort.SearchStrings(names, token)
		if start < len(names) && names[start] == token {
			start++
		}
	}

	limit := len(names) - start
	if reqPS := int(req.GetOptions().GetPageSize()); reqPS > 0 && reqPS < limit {
		limit = reqPS
	}
	if f.pageSize > 0 && f.pageSize < limit {
		limit = f.pageSize
	}

	end := start + limit
	out := make([]*ateapi.Worker, 0, limit)
	for _, k := range names[start:end] {
		out = append(out, cloneWorker(f.workers[k]))
	}
	var nextToken string
	if end < len(names) && len(out) > 0 {
		nextToken = names[end-1]
	}
	return &ateapi.ListWorkersResponse{
		Workers:       out,
		NextPageToken: nextToken,
	}, nil
}

func (f *fakeAteAPI) GetWorker(_ context.Context, req *ateapi.GetWorkerRequest) (*ateapi.Worker, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	name := req.GetWorker().GetName()
	w, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	return cloneWorker(w), nil
}

func (f *fakeAteAPI) CreateWorker(_ context.Context, req *ateapi.CreateWorkerRequest) (*ateapi.Worker, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	w := cloneWorker(req.GetWorker())
	name := w.GetMetadata().GetName()
	if _, exists := f.workers[name]; exists {
		return nil, status.Error(codes.AlreadyExists, "worker already exists")
	}
	f.ver++
	if w.Metadata == nil {
		w.Metadata = &ateapi.ResourceMetadata{Name: name}
	}
	w.Metadata.Version = f.ver
	w.Status = &ateapi.WorkerStatus{State: ateapi.WorkerState_WORKER_STATE_UNAVAILABLE}
	f.workers[name] = w
	outf("ATEAPI_RPC method=CreateWorker name=%s\n", name)
	return cloneWorker(w), nil
}

func (f *fakeAteAPI) UpdateWorker(_ context.Context, req *ateapi.UpdateWorkerRequest) (*ateapi.Worker, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	in := req.GetWorker()
	name := in.GetMetadata().GetName()
	cur, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	if in.GetMetadata().GetVersion() != 0 && in.GetMetadata().GetVersion() != cur.GetMetadata().GetVersion() {
		return nil, status.Error(codes.Aborted, "worker version mismatch")
	}
	// Enforce immutable worker fields just like real ateapi.
	if in.GetWorkerNamespace() != cur.GetWorkerNamespace() ||
		in.GetWorkerPool() != cur.GetWorkerPool() ||
		in.GetWorkerPod() != cur.GetWorkerPod() ||
		in.GetWorkerPodUid() != cur.GetWorkerPodUid() ||
		in.GetNodeName() != cur.GetNodeName() ||
		in.GetWorkerSpiffeId() != cur.GetWorkerSpiffeId() {
		outf("INVARIANT_VIOLATION: UpdateWorker mutated immutable field on %s\n", name)
		return nil, status.Error(codes.InvalidArgument, "immutable worker field modified")
	}
	f.ver++
	cur.Labels = maps.Clone(in.GetLabels())
	cur.Metadata.Version = f.ver
	outf("ATEAPI_RPC method=UpdateWorker name=%s\n", name)
	return cloneWorker(cur), nil
}

func (f *fakeAteAPI) MarkWorkerAvailable(_ context.Context, req *ateapi.MarkWorkerAvailableRequest) (*ateapi.MarkWorkerAvailableResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	name := req.GetWorker().GetName()
	cur, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	// A DRAINING worker cannot transition back to ACTIVE.
	if cur.GetStatus().GetState() == ateapi.WorkerState_WORKER_STATE_DRAINING {
		return nil, status.Error(codes.FailedPrecondition, "cannot mark draining worker available")
	}
	f.ver++
	cur.Metadata.Version = f.ver
	cur.Status = &ateapi.WorkerStatus{State: ateapi.WorkerState_WORKER_STATE_ACTIVE}
	outf("ATEAPI_RPC method=MarkWorkerAvailable name=%s\n", name)
	return &ateapi.MarkWorkerAvailableResponse{Worker: cloneWorker(cur)}, nil
}

func (f *fakeAteAPI) MarkWorkerUnavailable(_ context.Context, req *ateapi.MarkWorkerUnavailableRequest) (*ateapi.MarkWorkerUnavailableResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	name := req.GetWorker().GetName()
	cur, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	if cur.GetStatus().GetState() == ateapi.WorkerState_WORKER_STATE_DRAINING {
		return nil, status.Error(codes.FailedPrecondition, "cannot mark draining worker unavailable")
	}
	f.ver++
	cur.Metadata.Version = f.ver
	cur.Status = &ateapi.WorkerStatus{State: ateapi.WorkerState_WORKER_STATE_UNAVAILABLE}
	outf("ATEAPI_RPC method=MarkWorkerUnavailable name=%s\n", name)
	return &ateapi.MarkWorkerUnavailableResponse{Worker: cloneWorker(cur)}, nil
}

func (f *fakeAteAPI) DrainWorker(_ context.Context, req *ateapi.DrainWorkerRequest) (*ateapi.DrainWorkerResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	name := req.GetWorker().GetName()
	cur, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	f.ver++
	cur.Metadata.Version = f.ver
	cur.Status = &ateapi.WorkerStatus{State: ateapi.WorkerState_WORKER_STATE_DRAINING}
	outf("ATEAPI_RPC method=DrainWorker name=%s\n", name)
	return &ateapi.DrainWorkerResponse{Worker: cloneWorker(cur)}, nil
}

func (f *fakeAteAPI) DeleteWorker(_ context.Context, req *ateapi.DeleteWorkerRequest) (*ateapi.Worker, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	name := req.GetWorker().GetName()
	w, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	delete(f.workers, name)
	// Crash any RUNNING actors that were bound to this worker.
	for _, rec := range f.actors {
		if rec.worker == name && rec.proto.GetStatus().GetState() == ateapi.ActorState_ACTOR_STATE_RUNNING {
			rec.worker = ""
			rec.proto.Status = &ateapi.ActorStatus{State: ateapi.ActorState_ACTOR_STATE_CRASHED}
		}
	}
	outf("ATEAPI_RPC method=DeleteWorker name=%s\n", name)
	return cloneWorker(w), nil
}

// --- Actor RPCs (used by ci-substrate/cmd/pool) ---

func (f *fakeAteAPI) GetActorTemplate(_ context.Context, req *ateapi.GetActorTemplateRequest) (*ateapi.ActorTemplate, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	ref := req.GetActorTemplate()
	return &ateapi.ActorTemplate{
		Metadata: &ateapi.ResourceMetadata{
			Atespace: ref.GetAtespace(),
			Name:     ref.GetName(),
			Version:  1,
		},
	}, nil
}

func (f *fakeAteAPI) ListActors(_ context.Context, req *ateapi.ListActorsRequest) (*ateapi.ListActorsResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	ns := req.GetAtespace()
	keys := make([]string, 0, len(f.actors))
	for k, rec := range f.actors {
		if ns == "" || rec.proto.GetMetadata().GetAtespace() == ns {
			keys = append(keys, k)
		}
	}
	sort.Strings(keys)
	out := make([]*ateapi.Actor, 0, len(keys))
	for _, k := range keys {
		out = append(out, cloneActor(f.actors[k].proto))
	}
	return &ateapi.ListActorsResponse{Actors: out}, nil
}

func (f *fakeAteAPI) CreateActor(_ context.Context, req *ateapi.CreateActorRequest) (*ateapi.Actor, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	a := cloneActor(req.GetActor())
	ns := a.GetMetadata().GetAtespace()
	name := a.GetMetadata().GetName()
	key := actorKey(ns, name)
	if _, exists := f.actors[key]; exists {
		return nil, status.Error(codes.AlreadyExists, "actor already exists")
	}
	f.ver++
	if a.Metadata == nil {
		a.Metadata = &ateapi.ResourceMetadata{Atespace: ns, Name: name}
	}
	a.Metadata.Version = f.ver
	a.Status = &ateapi.ActorStatus{State: ateapi.ActorState_ACTOR_STATE_SUSPENDED}
	f.actors[key] = &actorRecord{proto: a}
	outf("ATEAPI_RPC method=CreateActor atespace=%s name=%s\n", ns, name)
	return cloneActor(a), nil
}

func (f *fakeAteAPI) CreateActorEgressPolicy(_ context.Context, req *ateapi.CreateActorEgressPolicyRequest) (*ateapi.EgressPolicy, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	ref := req.GetActor()
	key := actorKey(ref.GetAtespace(), ref.GetName())
	rec, ok := f.actors[key]
	if !ok {
		return nil, status.Error(codes.NotFound, "actor not found")
	}
	if rec.hasPolicy {
		return nil, status.Error(codes.AlreadyExists, "egress policy already exists")
	}
	rec.hasPolicy = true
	outf("ATEAPI_RPC method=CreateActorEgressPolicy name=%s\n", ref.GetName())
	return proto.Clone(req.GetEgressPolicy()).(*ateapi.EgressPolicy), nil
}

func (f *fakeAteAPI) ResumeActor(_ context.Context, req *ateapi.ResumeActorRequest) (*ateapi.ResumeActorResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	ref := req.GetActor()
	key := actorKey(ref.GetAtespace(), ref.GetName())
	rec, ok := f.actors[key]
	if !ok {
		return nil, status.Error(codes.NotFound, "actor not found")
	}
	if rec.proto.GetStatus().GetState() == ateapi.ActorState_ACTOR_STATE_RUNNING {
		return &ateapi.ResumeActorResponse{Actor: cloneActor(rec.proto)}, nil
	}
	// Check capacity: baseSlots + ACTIVE workers * actorsPerWorker.
	runningOnBase := 0
	runningOnWorker := map[string]int{}
	for _, other := range f.actors {
		if other.proto.GetStatus().GetState() != ateapi.ActorState_ACTOR_STATE_RUNNING {
			continue
		}
		if other.worker == "" {
			runningOnBase++
		} else {
			runningOnWorker[other.worker]++
		}
	}
	assignedWorker := ""
	placed := false
	if runningOnBase < f.baseSlots {
		placed = true
	} else {
		workerNames := make([]string, 0, len(f.workers))
		for wn, w := range f.workers {
			if w.GetStatus().GetState() == ateapi.WorkerState_WORKER_STATE_ACTIVE {
				workerNames = append(workerNames, wn)
			}
		}
		sort.Strings(workerNames)
		for _, wn := range workerNames {
			if runningOnWorker[wn] < f.actorsPerWorker {
				assignedWorker = wn
				placed = true
				break
			}
		}
	}
	if !placed {
		return nil, status.Error(codes.ResourceExhausted, "no ACTIVE worker capacity")
	}
	f.ver++
	rec.worker = assignedWorker
	rec.proto.Metadata.Version = f.ver
	rec.proto.Status = &ateapi.ActorStatus{State: ateapi.ActorState_ACTOR_STATE_RUNNING}
	outf("ATEAPI_RPC method=ResumeActor name=%s worker=%s\n", ref.GetName(), assignedWorker)
	return &ateapi.ResumeActorResponse{Actor: cloneActor(rec.proto)}, nil
}

func (f *fakeAteAPI) SuspendActor(_ context.Context, req *ateapi.SuspendActorRequest) (*ateapi.SuspendActorResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	ref := req.GetActor()
	key := actorKey(ref.GetAtespace(), ref.GetName())
	rec, ok := f.actors[key]
	if !ok {
		return nil, status.Error(codes.NotFound, "actor not found")
	}
	f.ver++
	rec.worker = ""
	rec.proto.Metadata.Version = f.ver
	rec.proto.Status = &ateapi.ActorStatus{State: ateapi.ActorState_ACTOR_STATE_SUSPENDED}
	outf("ATEAPI_RPC method=SuspendActor name=%s\n", ref.GetName())
	return &ateapi.SuspendActorResponse{Actor: cloneActor(rec.proto)}, nil
}

func (f *fakeAteAPI) RevertActor(_ context.Context, req *ateapi.RevertActorRequest) (*ateapi.RevertActorResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	ref := req.GetActor()
	key := actorKey(ref.GetAtespace(), ref.GetName())
	rec, ok := f.actors[key]
	if !ok {
		return nil, status.Error(codes.NotFound, "actor not found")
	}
	f.ver++
	rec.worker = ""
	rec.proto.Metadata.Version = f.ver
	rec.proto.Status = &ateapi.ActorStatus{State: ateapi.ActorState_ACTOR_STATE_SUSPENDED}
	outf("ATEAPI_RPC method=RevertActor name=%s\n", ref.GetName())
	return &ateapi.RevertActorResponse{Actor: cloneActor(rec.proto)}, nil
}

func (f *fakeAteAPI) DeleteActor(_ context.Context, req *ateapi.DeleteActorRequest) (*ateapi.Actor, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	ref := req.GetActor()
	key := actorKey(ref.GetAtespace(), ref.GetName())
	rec, ok := f.actors[key]
	if !ok {
		return nil, status.Error(codes.NotFound, "actor not found")
	}
	delete(f.actors, key)
	outf("ATEAPI_RPC method=DeleteActor name=%s\n", ref.GetName())
	return cloneActor(rec.proto), nil
}

// --- Lightweight workerv1.WorkerService (for cmd/pool cluster tests) ---

type fakeQueueServer struct {
	workerv1.UnimplementedWorkerServiceServer
	mu       sync.Mutex
	queued   int32
	watchers []chan struct{}
}

func (q *fakeQueueServer) setQueued(n int32) {
	q.mu.Lock()
	q.queued = n
	ws := append([]chan struct{}(nil), q.watchers...)
	q.mu.Unlock()
	for _, ch := range ws {
		select {
		case ch <- struct{}{}:
		default:
		}
	}
}

func (q *fakeQueueServer) Status(_ context.Context, _ *workerv1.StatusRequest) (*workerv1.StatusResponse, error) {
	q.mu.Lock()
	n := q.queued
	q.mu.Unlock()
	byPlat := map[string]int32{}
	if n > 0 {
		byPlat[""] = n
	}
	return &workerv1.StatusResponse{
		Queued:           n,
		QueuedByPlatform: byPlat,
	}, nil
}

func (q *fakeQueueServer) WatchStatus(_ *workerv1.StatusRequest, stream workerv1.WorkerService_WatchStatusServer) error {
	ch := make(chan struct{}, 1)
	q.mu.Lock()
	q.watchers = append(q.watchers, ch)
	n := q.queued
	q.mu.Unlock()
	defer func() {
		q.mu.Lock()
		for i, w := range q.watchers {
			if w == ch {
				q.watchers = append(q.watchers[:i], q.watchers[i+1:]...)
				break
			}
		}
		q.mu.Unlock()
	}()
	if err := stream.Send(&workerv1.StatusResponse{Queued: n}); err != nil {
		return err
	}
	for {
		select {
		case <-stream.Context().Done():
			return stream.Context().Err()
		case <-ch:
			q.mu.Lock()
			cur := q.queued
			q.mu.Unlock()
			if err := stream.Send(&workerv1.StatusResponse{Queued: cur}); err != nil {
				return err
			}
		}
	}
}

func (q *fakeQueueServer) ClearDirty(_ context.Context, _ *workerv1.ClearDirtyRequest) (*workerv1.ClearDirtyResponse, error) {
	return &workerv1.ClearDirtyResponse{}, nil
}

// --- Admin HTTP API (used by k8ssim chaos driver & cluster tests) ---

type workerSummary struct {
	Name   string            `json:"name"`
	State  string            `json:"state"`
	Labels map[string]string `json:"labels,omitempty"`
}

type actorSummary struct {
	Name      string `json:"name"`
	Atespace  string `json:"atespace"`
	State     string `json:"state"`
	HasPolicy bool   `json:"has_policy"`
	Worker    string `json:"worker,omitempty"`
}

func serveAdmin(ate *fakeAteAPI, q *fakeQueueServer) {
	mux := http.NewServeMux()
	mux.HandleFunc("/admin/workers", func(w http.ResponseWriter, _ *http.Request) {
		ate.mu.Lock()
		out := make(map[string]workerSummary, len(ate.workers))
		for k, wk := range ate.workers {
			out[k] = workerSummary{
				Name:   k,
				State:  wk.GetStatus().GetState().String(),
				Labels: maps.Clone(wk.GetLabels()),
			}
		}
		ate.mu.Unlock()
		w.Header().Set("Content-Type", "application/json")
		_ = json.NewEncoder(w).Encode(out)
	})
	mux.HandleFunc("/admin/actors", func(w http.ResponseWriter, _ *http.Request) {
		ate.mu.Lock()
		out := make(map[string]actorSummary, len(ate.actors))
		for k, rec := range ate.actors {
			out[k] = actorSummary{
				Name:      rec.proto.GetMetadata().GetName(),
				Atespace:  rec.proto.GetMetadata().GetAtespace(),
				State:     rec.proto.GetStatus().GetState().String(),
				HasPolicy: rec.hasPolicy,
				Worker:    rec.worker,
			}
		}
		ate.mu.Unlock()
		w.Header().Set("Content-Type", "application/json")
		_ = json.NewEncoder(w).Encode(out)
	})
	mux.HandleFunc("/admin/fault", func(w http.ResponseWriter, r *http.Request) {
		pct, err := strconv.Atoi(r.URL.Query().Get("pct"))
		if err != nil {
			http.Error(w, "invalid pct", http.StatusBadRequest)
			return
		}
		ate.faultPct.Store(int32(pct))
		w.WriteHeader(http.StatusOK)
	})
	mux.HandleFunc("/admin/queue", func(w http.ResponseWriter, r *http.Request) {
		n, err := strconv.Atoi(r.URL.Query().Get("queued"))
		if err != nil {
			http.Error(w, "invalid queued", http.StatusBadRequest)
			return
		}
		q.setQueued(int32(n))
		w.WriteHeader(http.StatusOK)
	})
	ln, err := net.Listen("tcp", "10.96.0.2:8080")
	if err != nil {
		panic(err)
	}
	if err := http.Serve(ln, mux); err != nil {
		fmt.Fprintf(os.Stderr, "admin serve: %v\n", err)
	}
}

func envInt(name string, def int) int {
	if v := os.Getenv(name); v != "" {
		if n, err := strconv.Atoi(v); err == nil {
			return n
		}
	}
	return def
}

func main() {
	caPEM, err := os.ReadFile("/certs/ca.crt")
	if err != nil {
		panic(err)
	}
	srvCert, err := tls.LoadX509KeyPair("/certs/server.crt", "/certs/server.key")
	if err != nil {
		panic(err)
	}
	caPool := x509.NewCertPool()
	caPool.AppendCertsFromPEM(caPEM)

	ate := &fakeAteAPI{
		workers:         map[string]*ateapi.Worker{},
		actors:          map[string]*actorRecord{},
		baseSlots:       envInt("ATEAPISIM_BASE_SLOTS", 0),
		actorsPerWorker: envInt("ATEAPISIM_ACTORS_PER_WORKER", 1),
		pageSize:        envInt("ATEAPISIM_PAGE_SIZE", 0),
	}
	ate.faultPct.Store(int32(envInt("ATEAPISIM_FAULT_PCT", 0)))
	if os.Getenv("ATEAPISIM_SEED_GHOST") == "1" {
		ate.workers["ghost-worker-orphan"] = &ateapi.Worker{
			Metadata:        &ateapi.ResourceMetadata{Name: "ghost-worker-orphan", Version: 1},
			WorkerNamespace: "ate-system",
			WorkerPool:      "ci-runner",
			WorkerPod:       "ci-runner-ghost-0",
			WorkerPodUid:    "ghost-worker-orphan",
			NodeName:        "node-1",
			Status:          &ateapi.WorkerStatus{State: ateapi.WorkerState_WORKER_STATE_ACTIVE},
		}
		ate.workers["ghost-worker-orphan-2"] = &ateapi.Worker{
			Metadata:        &ateapi.ResourceMetadata{Name: "ghost-worker-orphan-2", Version: 1},
			WorkerNamespace: "ate-system",
			WorkerPool:      "ci-runner",
			WorkerPod:       "ci-runner-ghost-1",
			WorkerPodUid:    "ghost-worker-orphan-2",
			NodeName:        "node-1",
			Status:          &ateapi.WorkerStatus{State: ateapi.WorkerState_WORKER_STATE_ACTIVE},
		}
	}

	qSrv := &fakeQueueServer{queued: int32(envInt("ATEAPISIM_QUEUED", 0))}

	// 1. Admin HTTP endpoint on 10.96.0.2:8080.
	go serveAdmin(ate, qSrv)

	// 2. Optional workerv1.WorkerService on 10.96.0.2:8980.
	qLn, err := net.Listen("tcp", "10.96.0.2:8980")
	if err != nil {
		panic(err)
	}
	qGRPC := grpc.NewServer()
	workerv1.RegisterWorkerServiceServer(qGRPC, qSrv)
	go func() {
		if err := qGRPC.Serve(qLn); err != nil {
			fmt.Fprintf(os.Stderr, "queue serve: %v\n", err)
		}
	}()

	// 3. TLS/mTLS ateapi.ControlServer on 10.96.0.2:443.
	ateLn, err := net.Listen("tcp", "10.96.0.2:443")
	if err != nil {
		panic(err)
	}
	ateSrv := grpc.NewServer(grpc.Creds(credentials.NewTLS(&tls.Config{
		MinVersion:   tls.VersionTLS12,
		Certificates: []tls.Certificate{srvCert},
		ClientAuth:   tls.VerifyClientCertIfGiven,
		ClientCAs:    caPool,
	})))
	ateapi.RegisterControlServer(ateSrv, ate)
	outln("ATEAPI_READY addr=10.96.0.2:443")
	if err := ateSrv.Serve(ateLn); err != nil {
		fmt.Fprintf(os.Stderr, "ateapi serve: %v\n", err)
	}
}

func outln(a ...any) { fmt.Println(a...) } // pasta:ignore

func outf(format string, a ...any) { fmt.Printf(format, a...) } // pasta:ignore
