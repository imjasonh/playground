package graph

import (
	"context"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"log/slog"
	"maps"
	"net/http"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"time"

	longrunning "cloud.google.com/go/longrunning/autogen/longrunningpb"
	repb "github.com/bazelbuild/remote-apis/build/bazel/remote/execution/v2"
	"github.com/google/uuid"
	"go.opentelemetry.io/otel/attribute"
	"go.opentelemetry.io/otel/metric"
	"go.opentelemetry.io/otel/trace"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/durationpb"

	"github.com/imjasonh/playground/ci-substrate/internal/bes"
	"github.com/imjasonh/playground/ci-substrate/internal/blob"
	"github.com/imjasonh/playground/ci-substrate/internal/digest"
	ciexec "github.com/imjasonh/playground/ci-substrate/internal/exec"
	"github.com/imjasonh/playground/ci-substrate/internal/telemetry"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
)

const (
	maxGraphRequestBytes   = 16 << 20
	maxConcurrentNodes     = 64
	defaultFallbackTimeout = 30 * time.Minute
)

type activeGraph struct {
	rec     *GraphRecord
	cancel  context.CancelFunc
	authTok string

	mu     sync.Mutex
	ops    map[string]string // nodeID (or "fallback") -> operationName
	doneCh chan struct{}
}

// Engine executes submitted GraphSpecs directly inside cas (Option 1 static
// DAGs and Option 2 Bazel-driver fallback actions), persists GraphRecords,
// serves the tenant-authorized /graphs HTTP API, and emits CloudEvents 1.0
// completion webhooks.
type Engine struct {
	root      string
	store     *blob.Store
	scheduler *ciexec.Scheduler
	tenants   *tenant.Registry
	webhook   *bes.WebhookEmitter

	graphsCounter metric.Int64Counter
	nodesCounter  metric.Int64Counter

	mu     sync.Mutex
	closed bool
	active map[string]*activeGraph // keyed by instance + "\x00" + graphID
	mem    map[string][]byte       // non-nil when backed by memory (NewMemory)

	wg sync.WaitGroup
}

// New creates a disk-backed DAG Engine storing GraphRecords under root.
func New(root string, store *blob.Store, scheduler *ciexec.Scheduler, tenants *tenant.Registry, webhook *bes.WebhookEmitter) (*Engine, error) {
	if err := os.MkdirAll(root, 0o755); err != nil {
		return nil, err
	}
	return newEngine(root, nil, store, scheduler, tenants, webhook), nil
}

// NewMemory creates an in-memory DAG Engine for deterministic Wasm/Uatu tests
// without filesystem access.
func NewMemory(store *blob.Store, scheduler *ciexec.Scheduler, tenants *tenant.Registry, webhook *bes.WebhookEmitter) *Engine {
	return newEngine("", map[string][]byte{}, store, scheduler, tenants, webhook)
}

func newEngine(root string, mem map[string][]byte, store *blob.Store, scheduler *ciexec.Scheduler, tenants *tenant.Registry, webhook *bes.WebhookEmitter) *Engine {
	m := telemetry.Meter()
	return &Engine{
		root:      root,
		store:     store,
		scheduler: scheduler,
		tenants:   tenants,
		webhook:   webhook,
		graphsCounter: telemetry.Handle(m.Int64Counter("ci_substrate.graphs",
			metric.WithDescription("Finished DAG and fallback graphs, by mode and status."))),
		nodesCounter: telemetry.Handle(m.Int64Counter("ci_substrate.graph.nodes",
			metric.WithDescription("Executed DAG nodes, by kind and state."))),
		active: map[string]*activeGraph{},
		mem:    mem,
	}
}

// Close stops accepting new graphs, cancels all running graphs, and waits for
// background goroutines to exit or ctx to expire.
func (e *Engine) Close(ctx context.Context) error {
	if e == nil {
		return nil
	}
	e.mu.Lock()
	e.closed = true
	active := make([]*activeGraph, 0, len(e.active))
	for _, ag := range e.active {
		ag.cancel()
		active = append(active, ag)
	}
	e.mu.Unlock()
	for _, ag := range active {
		e.cancelActiveOps(ag)
	}
	done := make(chan struct{})
	go func() {
		e.wg.Wait()
		close(done)
	}()
	select {
	case <-done:
		return nil
	case <-ctx.Done():
		return ctx.Err()
	}
}

func (e *Engine) resolveInstance(ctx context.Context, instance string) (string, error) {
	if instance != "" {
		if err := e.tenants.Authorize(ctx, instance); err != nil {
			return "", err
		}
		return instance, nil
	}
	if err := e.tenants.Authorize(ctx, ""); err == nil {
		return "", nil
	}
	allowed := e.tenants.Instances(ctx)
	if len(allowed) == 0 {
		return "", status.Error(codes.Unauthenticated, "missing or unknown tenant token")
	}
	names := make([]string, 0, len(allowed))
	for name := range allowed {
		names = append(names, name)
	}
	slices.Sort(names)
	return names[0], nil
}

// Submit validates spec, authorizes ctx for spec.Instance, persists an initial
// running GraphRecord, starts asynchronous execution inside cas, and returns
// immediately.
func (e *Engine) Submit(ctx context.Context, spec *GraphSpec) (*GraphRecord, error) {
	if err := validateSpec(spec); err != nil {
		return nil, status.Error(codes.InvalidArgument, err.Error())
	}
	instance, err := e.resolveInstance(ctx, spec.Instance)
	if err != nil {
		return nil, err
	}
	tok := tenant.Token(ctx)

	graphID := spec.GraphID
	if graphID == "" {
		graphID = uuid.NewString()
	}
	key := instance + "\x00" + graphID

	mode := ModeDAG
	var fallbackReason string
	if len(spec.Nodes) == 0 && spec.Fallback != nil {
		mode = ModeFallback
		fallbackReason = spec.Fallback.Reason
	}

	now := time.Now().UTC()
	rec := &GraphRecord{
		GraphID:        graphID,
		Instance:       instance,
		Mode:           mode,
		Status:         StatusRunning,
		FallbackReason: fallbackReason,
		BuildMetadata:  maps.Clone(spec.BuildMetadata),
		StartedAt:      now,
	}
	if mode == ModeDAG {
		rec.Summary.Total = len(spec.Nodes)
		rec.Nodes = make(map[string]*NodeStatus, len(spec.Nodes))
		for i := range spec.Nodes {
			n := &spec.Nodes[i]
			kind := n.Kind
			if kind == "" {
				kind = NodeKindSpawn
			}
			rec.Nodes[n.ID] = &NodeStatus{
				ID:          n.ID,
				Kind:        kind,
				Mnemonic:    n.Mnemonic,
				TargetLabel: n.TargetLabel,
				State:       NodePending,
			}
		}
	} else {
		rec.Summary.Total = 1
	}

	runCtx, runCancel := context.WithCancel(context.Background())
	ag := &activeGraph{
		rec:     rec,
		cancel:  runCancel,
		authTok: tok,
		ops:     map[string]string{},
		doneCh:  make(chan struct{}),
	}

	e.mu.Lock()
	if e.closed {
		e.mu.Unlock()
		runCancel()
		return nil, status.Error(codes.Unavailable, "graph engine is shutting down")
	}
	if _, exists := e.active[key]; exists {
		e.mu.Unlock()
		runCancel()
		return nil, status.Errorf(codes.AlreadyExists, "graph %q is already running", graphID)
	}
	if e.existsPersistedLocked(instance, graphID) {
		e.mu.Unlock()
		runCancel()
		return nil, status.Errorf(codes.AlreadyExists, "graph %q already exists", graphID)
	}
	e.active[key] = ag
	snap := rec.clone()
	e.mu.Unlock()

	specCopy := cloneSpec(spec)
	specCopy.GraphID = graphID
	specCopy.Instance = instance

	e.wg.Add(1)
	go func() {
		defer e.wg.Done()
		defer close(ag.doneCh)
		defer runCancel()
		if mode == ModeFallback {
			e.runFallback(runCtx, ag, specCopy)
		} else {
			e.runDAG(runCtx, ag, specCopy)
		}
	}()

	return snap, nil
}

// Get returns the live or persisted GraphRecord for instance and graphID.
func (e *Engine) Get(ctx context.Context, instance, graphID string) (*GraphRecord, error) {
	if err := validateID(graphID); err != nil {
		return nil, status.Error(codes.InvalidArgument, err.Error())
	}
	if err := e.tenants.Authorize(ctx, instance); err != nil {
		return nil, err
	}
	return e.getAuthorized(instance, graphID)
}

func (e *Engine) getAuthorized(instance, graphID string) (*GraphRecord, error) {
	key := instance + "\x00" + graphID
	e.mu.Lock()
	if ag, ok := e.active[key]; ok {
		snap := ag.rec.clone()
		e.mu.Unlock()
		return snap, nil
	}
	if e.mem != nil {
		b, ok := e.mem[key]
		e.mu.Unlock()
		if !ok {
			return nil, fs.ErrNotExist
		}
		var rec GraphRecord
		if err := json.Unmarshal(b, &rec); err != nil {
			return nil, err
		}
		return &rec, nil
	}
	e.mu.Unlock()

	b, err := os.ReadFile(e.recordPath(instance, graphID))
	if errors.Is(err, fs.ErrNotExist) {
		return nil, fs.ErrNotExist
	}
	if err != nil {
		return nil, err
	}
	var rec GraphRecord
	if err := json.Unmarshal(b, &rec); err != nil {
		return nil, err
	}
	return &rec, nil
}

// Wait blocks until the graph identified by instance and graphID finishes or
// ctx expires, returning the final GraphRecord.
func (e *Engine) Wait(ctx context.Context, instance, graphID string) (*GraphRecord, error) {
	if err := e.tenants.Authorize(ctx, instance); err != nil {
		return nil, err
	}
	key := instance + "\x00" + graphID
	e.mu.Lock()
	ag := e.active[key]
	e.mu.Unlock()
	if ag != nil {
		select {
		case <-ag.doneCh:
		case <-ctx.Done():
			return nil, ctx.Err()
		}
	}
	return e.getAuthorized(instance, graphID)
}

// Cancel aborts a running graph and cancels all of its in-flight RBE
// operations via exec.Scheduler.CancelOperation.
func (e *Engine) Cancel(ctx context.Context, instance, graphID string) (*GraphRecord, error) {
	if err := validateID(graphID); err != nil {
		return nil, status.Error(codes.InvalidArgument, err.Error())
	}
	if err := e.tenants.Authorize(ctx, instance); err != nil {
		return nil, err
	}
	key := instance + "\x00" + graphID
	e.mu.Lock()
	ag, ok := e.active[key]
	if !ok {
		e.mu.Unlock()
		rec, err := e.getAuthorized(instance, graphID)
		if errors.Is(err, fs.ErrNotExist) {
			return nil, status.Error(codes.NotFound, "graph not found")
		}
		return rec, err
	}
	ag.cancel()
	e.mu.Unlock()

	e.cancelActiveOps(ag)
	select {
	case <-ag.doneCh:
	case <-ctx.Done():
		return nil, ctx.Err()
	}
	return e.getAuthorized(instance, graphID)
}

func (e *Engine) cancelActiveOps(ag *activeGraph) {
	ag.mu.Lock()
	opNames := make([]string, 0, len(ag.ops))
	for _, op := range ag.ops {
		if op != "" {
			opNames = append(opNames, op)
		}
	}
	ag.mu.Unlock()
	cancelCtx := incomingAuthCtx(context.Background(), ag.authTok)
	for _, op := range opNames {
		_, _ = e.scheduler.CancelOperation(cancelCtx, &longrunning.CancelOperationRequest{Name: op})
	}
}

func (e *Engine) runFallback(ctx context.Context, ag *activeGraph, spec *GraphSpec) {
	fb := spec.Fallback
	cmd := &repb.Command{
		Arguments: fb.Arguments,
		Platform:  platformProto(fb.Platform),
	}
	envKeys := make([]string, 0, len(fb.Env))
	for k := range fb.Env {
		envKeys = append(envKeys, k)
	}
	slices.Sort(envKeys)
	for _, k := range envKeys {
		cmd.EnvironmentVariables = append(cmd.EnvironmentVariables, &repb.Command_EnvironmentVariable{
			Name:  k,
			Value: fb.Env[k],
		})
	}
	for _, out := range fb.OutputPaths {
		clean, _ := cleanRelPath(out)
		cmd.OutputPaths = append(cmd.OutputPaths, clean)
	}

	cmdDig, err := e.putProto(cmd)
	if err != nil {
		e.failFallback(ag, fmt.Sprintf("storing fallback command: %v", err))
		return
	}
	inputRoot := spec.SourceRootDigest.toProto()
	if inputRoot == nil {
		inputRoot, err = e.putProto(&repb.Directory{})
		if err != nil {
			e.failFallback(ag, fmt.Sprintf("storing empty input root: %v", err))
			return
		}
	}
	timeout := defaultFallbackTimeout
	if fb.TimeoutSeconds > 0 {
		timeout = time.Duration(fb.TimeoutSeconds) * time.Second
	}
	action := &repb.Action{
		CommandDigest:   cmdDig,
		InputRootDigest: inputRoot,
		Timeout:         durationpb.New(timeout),
		DoNotCache:      true,
		Platform:        platformProto(fb.Platform),
	}
	actDig, err := e.putProto(action)
	if err != nil {
		e.failFallback(ag, fmt.Sprintf("storing fallback action: %v", err))
		return
	}

	execResp, _, err := e.executeAction(ctx, ag, "fallback", spec.Instance, actDig, fb.Priority, true)

	if ctx.Err() != nil {
		e.mu.Lock()
		ag.rec.Summary.Cancelled = 1
		e.mu.Unlock()
		e.finalize(ag, StatusCancelled, "graph cancelled")
		return
	}
	if err != nil {
		e.failFallback(ag, fmt.Sprintf("fallback execution error: %v", err))
		return
	}
	if st := status.FromProto(execResp.GetStatus()); st.Code() != codes.OK {
		if st.Code() == codes.Canceled {
			e.mu.Lock()
			ag.rec.Summary.Cancelled = 1
			e.mu.Unlock()
			e.finalize(ag, StatusCancelled, st.Message())
			return
		}
		e.failFallback(ag, fmt.Sprintf("fallback action failed (%s): %s", st.Code(), st.Message()))
		return
	}
	exitCode := execResp.GetResult().GetExitCode()
	e.mu.Lock()
	ag.rec.FallbackExitCode = &exitCode
	e.mu.Unlock()
	if exitCode != 0 {
		e.failFallback(ag, fmt.Sprintf("fallback action exited with code %d", exitCode))
		return
	}
	e.mu.Lock()
	ag.rec.Summary.Succeeded = 1
	e.mu.Unlock()
	e.finalize(ag, StatusSucceeded, "")
}

func (e *Engine) failFallback(ag *activeGraph, errMsg string) {
	e.mu.Lock()
	ag.rec.Summary.Failed = 1
	e.mu.Unlock()
	e.finalize(ag, StatusFailed, errMsg)
}

func (e *Engine) runDAG(ctx context.Context, ag *activeGraph, spec *GraphSpec) {
	var sourceFiles map[string]Artifact
	if spec.SourceRootDigest != nil {
		var err error
		sourceFiles, err = IndexSourceTree(e.store, spec.SourceRootDigest.toProto())
		if err != nil {
			e.mu.Lock()
			for _, ns := range ag.rec.Nodes {
				ns.State = NodeSkipped
			}
			ag.rec.Summary.Skipped = len(ag.rec.Nodes)
			e.mu.Unlock()
			e.finalize(ag, StatusFailed, fmt.Sprintf("indexing source_root_digest: %v", err))
			return
		}
	}

	byID := make(map[string]*NodeSpec, len(spec.Nodes))
	inDeg := make(map[string]int, len(spec.Nodes))
	dependents := make(map[string][]string, len(spec.Nodes))
	for i := range spec.Nodes {
		n := &spec.Nodes[i]
		byID[n.ID] = n
		deps := map[string]bool{}
		for _, d := range n.DependsOn {
			deps[d] = true
		}
		for _, in := range n.Inputs {
			if in.FromNode != "" {
				deps[in.FromNode] = true
			}
		}
		depList := make([]string, 0, len(deps))
		for d := range deps {
			depList = append(depList, d)
		}
		slices.Sort(depList)
		inDeg[n.ID] = len(depList)
		for _, d := range depList {
			dependents[d] = append(dependents[d], n.ID)
		}
	}

	type nodeOutcome struct {
		id      string
		state   NodeState
		cached  bool
		outputs map[string]Artifact
		errMsg  string
	}

	resultsCh := make(chan nodeOutcome, len(spec.Nodes))
	sem := make(chan struct{}, maxConcurrentNodes)

	var (
		outMu       sync.RWMutex
		nodeOutputs = make(map[string]map[string]Artifact, len(spec.Nodes))
	)

	var inFlight int
	var firstErr string
	var failed bool

	launch := func(n *NodeSpec) {
		inFlight++
		now := time.Now().UTC()
		e.mu.Lock()
		ag.rec.Nodes[n.ID].State = NodeRunning
		ag.rec.Nodes[n.ID].StartedAt = &now
		e.mu.Unlock()

		go func() {
			select {
			case sem <- struct{}{}:
				defer func() { <-sem }()
			case <-ctx.Done():
				resultsCh <- nodeOutcome{id: n.ID, state: NodeCancelled, errMsg: "cancelled"}
				return
			}

			kind := n.Kind
			if kind == "" {
				kind = NodeKindSpawn
			}
			switch kind {
			case NodeKindFileWrite:
				cleanOut, err := cleanRelPath(n.OutputPaths[0])
				if err != nil {
					resultsCh <- nodeOutcome{id: n.ID, state: NodeFailed, errMsg: err.Error()}
					return
				}
				b := []byte(n.FileContent)
				dig := digest.FromBytes(b)
				if err := e.store.Put(dig, b); err != nil {
					resultsCh <- nodeOutcome{id: n.ID, state: NodeFailed, errMsg: err.Error()}
					return
				}
				art := Artifact{Digest: dig, Executable: n.Executable}
				resultsCh <- nodeOutcome{
					id:      n.ID,
					state:   NodeSucceeded,
					outputs: map[string]Artifact{cleanOut: art},
				}

			case NodeKindSymlink:
				cleanOut, err := cleanRelPath(n.OutputPaths[0])
				if err != nil {
					resultsCh <- nodeOutcome{id: n.ID, state: NodeFailed, errMsg: err.Error()}
					return
				}
				art := Artifact{SymlinkTarget: n.SymlinkTarget}
				resultsCh <- nodeOutcome{
					id:      n.ID,
					state:   NodeSucceeded,
					outputs: map[string]Artifact{cleanOut: art},
				}

			case NodeKindSpawn:
				outMu.RLock()
				files := make(map[string]Artifact, len(n.Inputs))
				var inputErr error
				for _, in := range n.Inputs {
					cleanDst, err := cleanRelPath(in.Path)
					if err != nil {
						inputErr = err
						break
					}
					switch {
					case in.Digest != nil:
						files[cleanDst] = Artifact{Digest: in.Digest.toProto(), Executable: in.Executable}
					case in.FromSource:
						art, ok := sourceFiles[cleanDst]
						if !ok {
							inputErr = fmt.Errorf("source input %q not found in source_root_digest", cleanDst)
							break
						}
						files[cleanDst] = art
					case in.FromNode != "":
						srcPath := in.OutputPath
						if srcPath == "" {
							srcPath = cleanDst
						} else {
							srcPath, err = cleanRelPath(srcPath)
							if err != nil {
								inputErr = err
								break
							}
						}
						art, ok := nodeOutputs[in.FromNode][srcPath]
						if !ok {
							inputErr = fmt.Errorf("upstream node %q did not produce output %q", in.FromNode, srcPath)
							break
						}
						files[cleanDst] = art
					}
					if inputErr != nil {
						break
					}
				}
				outMu.RUnlock()
				if inputErr != nil {
					resultsCh <- nodeOutcome{id: n.ID, state: NodeFailed, errMsg: inputErr.Error()}
					return
				}

				inputRoot, err := BuildInputRoot(e.store, files)
				if err != nil {
					resultsCh <- nodeOutcome{id: n.ID, state: NodeFailed, errMsg: fmt.Sprintf("building input root: %v", err)}
					return
				}
				cmd := &repb.Command{
					Arguments: n.Arguments,
					Platform:  platformProto(n.Platform),
				}
				envKeys := make([]string, 0, len(n.Env))
				for k := range n.Env {
					envKeys = append(envKeys, k)
				}
				slices.Sort(envKeys)
				for _, k := range envKeys {
					cmd.EnvironmentVariables = append(cmd.EnvironmentVariables, &repb.Command_EnvironmentVariable{
						Name:  k,
						Value: n.Env[k],
					})
				}
				for _, out := range n.OutputPaths {
					clean, _ := cleanRelPath(out)
					cmd.OutputPaths = append(cmd.OutputPaths, clean)
				}
				cmdDig, err := e.putProto(cmd)
				if err != nil {
					resultsCh <- nodeOutcome{id: n.ID, state: NodeFailed, errMsg: err.Error()}
					return
				}
				act := &repb.Action{
					CommandDigest:   cmdDig,
					InputRootDigest: inputRoot,
					DoNotCache:      n.DoNotCache,
					Platform:        platformProto(n.Platform),
				}
				if n.TimeoutSeconds > 0 {
					act.Timeout = durationpb.New(time.Duration(n.TimeoutSeconds) * time.Second)
				}
				actDig, err := e.putProto(act)
				if err != nil {
					resultsCh <- nodeOutcome{id: n.ID, state: NodeFailed, errMsg: err.Error()}
					return
				}

				execResp, opName, err := e.executeAction(ctx, ag, n.ID, spec.Instance, actDig, n.Priority, n.DoNotCache)
				e.mu.Lock()
				if opName != "" {
					ag.rec.Nodes[n.ID].OperationName = opName
				}
				e.mu.Unlock()
				if ctx.Err() != nil {
					resultsCh <- nodeOutcome{id: n.ID, state: NodeCancelled, errMsg: "cancelled"}
					return
				}
				if err != nil {
					resultsCh <- nodeOutcome{id: n.ID, state: NodeFailed, errMsg: err.Error()}
					return
				}
				if st := status.FromProto(execResp.GetStatus()); st.Code() != codes.OK {
					if st.Code() == codes.Canceled {
						resultsCh <- nodeOutcome{id: n.ID, state: NodeCancelled, errMsg: st.Message()}
						return
					}
					resultsCh <- nodeOutcome{id: n.ID, state: NodeFailed, errMsg: fmt.Sprintf("%s: %s", st.Code(), st.Message())}
					return
				}
				ar := execResp.GetResult()
				exitCode := ar.GetExitCode()
				e.mu.Lock()
				ag.rec.Nodes[n.ID].ExitCode = &exitCode
				ag.rec.Nodes[n.ID].StdoutDigest = digestRefFromProto(ar.GetStdoutDigest())
				ag.rec.Nodes[n.ID].StderrDigest = digestRefFromProto(ar.GetStderrDigest())
				e.mu.Unlock()
				if exitCode != 0 {
					resultsCh <- nodeOutcome{id: n.ID, state: NodeFailed, errMsg: fmt.Sprintf("exit code %d", exitCode)}
					return
				}
				outs := map[string]Artifact{}
				for _, f := range ar.GetOutputFiles() {
					if clean, err := cleanRelPath(f.GetPath()); err == nil {
						outs[clean] = Artifact{Digest: f.GetDigest(), Executable: f.GetIsExecutable()}
					}
				}
				for _, d := range ar.GetOutputDirectories() {
					if clean, err := cleanRelPath(d.GetPath()); err == nil {
						outs[clean] = Artifact{DirectoryRoot: d.GetRootDirectoryDigest(), TreeDigest: d.GetTreeDigest()}
					}
				}
				for _, s := range ar.GetOutputFileSymlinks() {
					if clean, err := cleanRelPath(s.GetPath()); err == nil {
						outs[clean] = Artifact{SymlinkTarget: s.GetTarget()}
					}
				}
				resultsCh <- nodeOutcome{
					id:      n.ID,
					state:   NodeSucceeded,
					cached:  execResp.GetCachedResult(),
					outputs: outs,
				}
			}
		}()
	}

	// Launch initial ready nodes (sorted for determinism).
	var initial []string
	for id, deg := range inDeg {
		if deg == 0 {
			initial = append(initial, id)
		}
	}
	slices.Sort(initial)
	for _, id := range initial {
		launch(byID[id])
	}

	for inFlight > 0 {
		res := <-resultsCh
		inFlight--

		now := time.Now().UTC()
		e.mu.Lock()
		ns := ag.rec.Nodes[res.id]
		nodeKind := ns.Kind
		ns.State = res.state
		ns.Cached = res.cached
		ns.Error = res.errMsg
		ns.FinishedAt = &now
		if len(res.outputs) > 0 {
			ns.Outputs = make(map[string]ArtifactStatus, len(res.outputs))
			for p, art := range res.outputs {
				ns.Outputs[p] = art.toStatus()
			}
		}
		e.mu.Unlock()

		e.nodesCounter.Add(context.Background(), 1, metric.WithAttributes(
			telemetry.AttrInstance.String(spec.Instance),
			attribute.String("kind", string(nodeKind)),
			attribute.String("state", string(res.state)),
		))

		if res.state == NodeSucceeded {
			outMu.Lock()
			nodeOutputs[res.id] = res.outputs
			outMu.Unlock()
			if !failed && ctx.Err() == nil {
				for _, depID := range dependents[res.id] {
					inDeg[depID]--
					if inDeg[depID] == 0 {
						launch(byID[depID])
					}
				}
			}
			continue
		}

		// Fail-fast: cancel remaining in-flight nodes when any node fails or is cancelled.
		if !failed && res.state == NodeFailed {
			failed = true
			firstErr = fmt.Sprintf("node %q failed: %s", res.id, res.errMsg)
			ag.cancel()
			e.cancelActiveOps(ag)
		}
	}

	// Mark remaining pending nodes as skipped (on failure) or cancelled (on cancel),
	// and compute final summary counts.
	e.mu.Lock()
	var sum GraphSummary
	sum.Total = len(ag.rec.Nodes)
	for _, ns := range ag.rec.Nodes {
		if ns.State == NodePending {
			if failed {
				ns.State = NodeSkipped
			} else {
				ns.State = NodeCancelled
			}
		}
		switch ns.State {
		case NodeSucceeded:
			sum.Succeeded++
			if ns.Cached {
				sum.Cached++
			}
		case NodeFailed:
			sum.Failed++
		case NodeSkipped:
			sum.Skipped++
		case NodeCancelled:
			sum.Cancelled++
		}
	}
	ag.rec.Summary = sum
	e.mu.Unlock()

	switch {
	case failed:
		e.finalize(ag, StatusFailed, firstErr)
	case ctx.Err() != nil:
		e.finalize(ag, StatusCancelled, "graph cancelled")
	default:
		e.finalize(ag, StatusSucceeded, "")
	}
}

func (e *Engine) finalize(ag *activeGraph, finalStatus Status, errMsg string) {
	now := time.Now().UTC()
	key := ag.rec.Instance + "\x00" + ag.rec.GraphID

	e.mu.Lock()
	ag.rec.Status = finalStatus
	ag.rec.Error = errMsg
	ag.rec.FinishedAt = &now
	snap := ag.rec.clone()
	e.mu.Unlock()

	if err := e.persist(snap); err != nil {
		slog.Error("persisting graph record", "graph", snap.GraphID, "instance", snap.Instance, "err", err)
	}

	e.mu.Lock()
	if e.active[key] == ag {
		delete(e.active, key)
	}
	e.mu.Unlock()

	e.graphsCounter.Add(context.Background(), 1, metric.WithAttributes(
		telemetry.AttrInstance.String(snap.Instance),
		attribute.String("mode", string(snap.Mode)),
		telemetry.AttrOutcome.String(string(snap.Status)),
	))

	sc := telemetry.InvocationSpanContext(snap.GraphID)
	spanCtx := trace.ContextWithSpanContext(context.Background(), sc)
	_, span := telemetry.Tracer().Start(spanCtx, "graph.execution",
		trace.WithTimestamp(snap.StartedAt),
		trace.WithAttributes(
			attribute.String("ci_substrate.graph_id", snap.GraphID),
			telemetry.AttrInstance.String(snap.Instance),
			attribute.String("ci_substrate.graph.mode", string(snap.Mode)),
			attribute.String("ci_substrate.graph.status", string(snap.Status)),
			attribute.Int("ci_substrate.graph.nodes_total", snap.Summary.Total),
			attribute.Int("ci_substrate.graph.nodes_succeeded", snap.Summary.Succeeded),
			attribute.Int("ci_substrate.graph.nodes_cached", snap.Summary.Cached),
			attribute.Int("ci_substrate.graph.nodes_failed", snap.Summary.Failed),
		),
	)
	span.End(trace.WithTimestamp(now))

	slog.InfoContext(spanCtx, "graph finished",
		"graph", snap.GraphID, "instance", snap.Instance, "mode", snap.Mode,
		"status", snap.Status, "total", snap.Summary.Total,
		"succeeded", snap.Summary.Succeeded, "cached", snap.Summary.Cached, "failed", snap.Summary.Failed)

	if e.webhook != nil {
		body, err := json.Marshal(snap)
		if err != nil {
			slog.Error("marshaling graph webhook payload", "graph", snap.GraphID, "err", err)
			return
		}
		var exts map[string]string
		if wk := snap.BuildMetadata["WORKQUEUE_KEY"]; wk != "" {
			exts = map[string]string{"workqueuekey": wk}
		}
		e.webhook.EmitEvent(bes.CloudEvent{
			Type:       EventTypeGraphFinished,
			ID:         snap.Instance + "/" + snap.GraphID,
			Subject:    snap.GraphID,
			Instance:   snap.Instance,
			Outcome:    string(snap.Status),
			Time:       now,
			Extensions: exts,
			Body:       body,
		})
	}
}

func (e *Engine) executeAction(ctx context.Context, ag *activeGraph, nodeKey, instance string, actionDigest *repb.Digest, priority int32, skipCache bool) (*repb.ExecuteResponse, string, error) {
	stream := &inProcExecStream{
		ctx: incomingAuthCtx(ctx, ag.authTok),
		onOp: func(opName string) {
			ag.mu.Lock()
			ag.ops[nodeKey] = opName
			ag.mu.Unlock()
			e.mu.Lock()
			if nodeKey == "fallback" {
				ag.rec.FallbackOperation = opName
			} else if ns, ok := ag.rec.Nodes[nodeKey]; ok {
				ns.OperationName = opName
			}
			e.mu.Unlock()
		},
	}
	err := e.scheduler.Execute(&repb.ExecuteRequest{
		InstanceName:    instance,
		ActionDigest:    actionDigest,
		SkipCacheLookup: skipCache,
		ExecutionPolicy: &repb.ExecutionPolicy{Priority: priority},
	}, stream)
	ag.mu.Lock()
	delete(ag.ops, nodeKey)
	ag.mu.Unlock()
	if ctx.Err() != nil && stream.opName != "" {
		_, _ = e.scheduler.CancelOperation(incomingAuthCtx(context.Background(), ag.authTok), &longrunning.CancelOperationRequest{Name: stream.opName})
	}
	if err != nil {
		return nil, stream.opName, err
	}
	if stream.final == nil {
		return nil, stream.opName, errors.New("execution stream ended without final operation")
	}
	var resp repb.ExecuteResponse
	if err := stream.final.GetResponse().UnmarshalTo(&resp); err != nil {
		return nil, stream.opName, fmt.Errorf("unmarshaling ExecuteResponse: %w", err)
	}
	return &resp, stream.opName, nil
}

type inProcExecStream struct {
	grpc.ServerStream
	ctx    context.Context // pasta:ignore
	onOp   func(string)
	opName string
	final  *longrunning.Operation
}

func (s *inProcExecStream) Context() context.Context { return s.ctx }

func (s *inProcExecStream) Send(op *longrunning.Operation) error {
	if s.opName == "" && op.GetName() != "" {
		s.opName = op.GetName()
		if s.onOp != nil {
			s.onOp(s.opName)
		}
	}
	if op.GetDone() {
		s.final = op
	}
	return nil
}

func incomingAuthCtx(ctx context.Context, tok string) context.Context {
	return metadata.NewIncomingContext(ctx, metadata.Pairs(tenant.MetadataKey, tok))
}

func (e *Engine) putProto(msg proto.Message) (*repb.Digest, error) {
	b, err := proto.Marshal(msg)
	if err != nil {
		return nil, err
	}
	d := digest.FromBytes(b)
	if err := e.store.Put(d, b); err != nil {
		return nil, err
	}
	return d, nil
}

func platformProto(m map[string]string) *repb.Platform {
	if len(m) == 0 {
		return nil
	}
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	p := &repb.Platform{Properties: make([]*repb.Platform_Property, 0, len(keys))}
	for _, k := range keys {
		p.Properties = append(p.Properties, &repb.Platform_Property{Name: k, Value: m[k]})
	}
	return p
}

func cloneSpec(s *GraphSpec) *GraphSpec {
	cp := *s
	cp.BuildMetadata = maps.Clone(s.BuildMetadata)
	if s.SourceRootDigest != nil {
		d := *s.SourceRootDigest
		cp.SourceRootDigest = &d
	}
	if s.Fallback != nil {
		fb := *s.Fallback
		fb.Arguments = slices.Clone(s.Fallback.Arguments)
		fb.Env = maps.Clone(s.Fallback.Env)
		fb.Platform = maps.Clone(s.Fallback.Platform)
		fb.OutputPaths = slices.Clone(s.Fallback.OutputPaths)
		cp.Fallback = &fb
	}
	if len(s.Nodes) > 0 {
		cp.Nodes = make([]NodeSpec, len(s.Nodes))
		for i, n := range s.Nodes {
			ncp := n
			ncp.DependsOn = slices.Clone(n.DependsOn)
			ncp.Arguments = slices.Clone(n.Arguments)
			ncp.Env = maps.Clone(n.Env)
			ncp.Platform = maps.Clone(n.Platform)
			ncp.OutputPaths = slices.Clone(n.OutputPaths)
			if len(n.Inputs) > 0 {
				ncp.Inputs = make([]InputRef, len(n.Inputs))
				for j, in := range n.Inputs {
					icp := in
					if in.Digest != nil {
						d := *in.Digest
						icp.Digest = &d
					}
					ncp.Inputs[j] = icp
				}
			}
			cp.Nodes[i] = ncp
		}
	}
	return &cp
}

func (e *Engine) recordPath(instance, graphID string) string {
	return filepath.Join(e.root, hex.EncodeToString([]byte(instance)), graphID+".json")
}

func (e *Engine) existsPersistedLocked(instance, graphID string) bool {
	if e.mem != nil {
		_, ok := e.mem[instance+"\x00"+graphID]
		return ok
	}
	_, err := os.Stat(e.recordPath(instance, graphID))
	return err == nil
}

func (e *Engine) persist(rec *GraphRecord) error {
	b, err := json.MarshalIndent(rec, "", "  ")
	if err != nil {
		return err
	}
	if e.mem != nil {
		e.mu.Lock()
		e.mem[rec.Instance+"\x00"+rec.GraphID] = b
		e.mu.Unlock()
		return nil
	}
	p := e.recordPath(rec.Instance, rec.GraphID)
	if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
		return err
	}
	tmp, err := os.CreateTemp(filepath.Dir(p), ".tmp-*")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	defer os.Remove(tmpName)
	if _, err := tmp.Write(b); err != nil {
		tmp.Close()
		return err
	}
	if err := tmp.Close(); err != nil {
		return err
	}
	return os.Rename(tmpName, p)
}

func (e *Engine) analysisPath(instance, key string) string {
	return filepath.Join(e.root, "analysis", hex.EncodeToString([]byte(instance)), key+".json")
}

// GetAnalysis fetches a cached aquery compilation result for (instance, key).
func (e *Engine) GetAnalysis(ctx context.Context, instance, key string) (*CachedAnalysis, error) {
	if err := validateID(key); err != nil {
		return nil, status.Error(codes.InvalidArgument, "invalid cache key")
	}
	if err := e.tenants.Authorize(ctx, instance); err != nil {
		return nil, err
	}
	return e.getAnalysisAuthorized(instance, key)
}

func (e *Engine) getAnalysisAuthorized(instance, key string) (*CachedAnalysis, error) {
	memKey := "analysis\x00" + instance + "\x00" + key
	if e.mem != nil {
		e.mu.Lock()
		b, ok := e.mem[memKey]
		e.mu.Unlock()
		if !ok {
			return nil, fs.ErrNotExist
		}
		var ca CachedAnalysis
		if err := json.Unmarshal(b, &ca); err != nil {
			return nil, err
		}
		return &ca, nil
	}
	b, err := os.ReadFile(e.analysisPath(instance, key))
	if errors.Is(err, fs.ErrNotExist) {
		return nil, fs.ErrNotExist
	}
	if err != nil {
		return nil, err
	}
	var ca CachedAnalysis
	if err := json.Unmarshal(b, &ca); err != nil {
		return nil, err
	}
	return &ca, nil
}

// PutAnalysis stores a compiled aquery result under (instance, key). Read-only
// ActionCache tokens are rejected with PermissionDenied so developer
// workstations cannot poison CI analysis caches.
func (e *Engine) PutAnalysis(ctx context.Context, instance, key string, entry *CachedAnalysis) (*CachedAnalysis, error) {
	if err := validateID(key); err != nil {
		return nil, status.Error(codes.InvalidArgument, "invalid cache key")
	}
	if entry == nil {
		return nil, status.Error(codes.InvalidArgument, "analysis entry is required")
	}
	if err := e.tenants.AuthorizeActionCacheWrite(ctx, instance); err != nil {
		return nil, err
	}
	if entry.Supported {
		if err := validateSpec(&GraphSpec{GraphID: "validate", Instance: instance, Nodes: entry.Nodes}); err != nil {
			return nil, status.Errorf(codes.InvalidArgument, "invalid cached DAG: %v", err)
		}
	}
	cp := *entry
	cp.Key = key
	cp.Instance = instance
	if cp.CachedAt.IsZero() {
		cp.CachedAt = time.Now().UTC()
	}
	b, err := json.MarshalIndent(&cp, "", "  ")
	if err != nil {
		return nil, status.Error(codes.Internal, err.Error())
	}
	if e.mem != nil {
		e.mu.Lock()
		e.mem["analysis\x00"+instance+"\x00"+key] = b
		e.mu.Unlock()
		return &cp, nil
	}
	p := e.analysisPath(instance, key)
	if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
		return nil, status.Error(codes.Internal, err.Error())
	}
	tmp, err := os.CreateTemp(filepath.Dir(p), ".tmp-*")
	if err != nil {
		return nil, status.Error(codes.Internal, err.Error())
	}
	tmpName := tmp.Name()
	defer os.Remove(tmpName)
	if _, err := tmp.Write(b); err != nil {
		tmp.Close()
		return nil, status.Error(codes.Internal, err.Error())
	}
	if err := tmp.Close(); err != nil {
		return nil, status.Error(codes.Internal, err.Error())
	}
	if err := os.Rename(tmpName, p); err != nil {
		return nil, status.Error(codes.Internal, err.Error())
	}
	return &cp, nil
}

// Handler returns a tenant-authorized HTTP handler serving:
//   - POST /graphs               submit a GraphSpec (returns 202 Accepted)
//   - GET /graphs/{id}           query live or persisted GraphRecord
//   - DELETE /graphs/{id}        cancel a running graph
//   - GET /graphs/cache/{key}    fetch cached aquery analysis by (source, targets, flags) key
//   - PUT /graphs/cache/{key}    store cached aquery analysis (requires AC write permission)
func (e *Engine) Handler() http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("/graphs", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		tok := r.Header.Get(tenant.MetadataKey)
		ctx := incomingAuthCtx(r.Context(), tok)
		var spec GraphSpec
		dec := json.NewDecoder(io.LimitReader(r.Body, maxGraphRequestBytes))
		if err := dec.Decode(&spec); err != nil {
			http.Error(w, fmt.Sprintf("invalid JSON: %v", err), http.StatusBadRequest)
			return
		}
		rec, err := e.Submit(ctx, &spec)
		if err != nil {
			writeGRPCError(w, err)
			return
		}
		w.Header().Set("Content-Type", "application/json")
		w.WriteHeader(http.StatusAccepted)
		_ = json.NewEncoder(w).Encode(rec)
	})
	mux.HandleFunc("/graphs/cache/", func(w http.ResponseWriter, r *http.Request) {
		cacheKey := strings.TrimPrefix(r.URL.Path, "/graphs/cache/")
		if err := validateID(cacheKey); err != nil {
			http.Error(w, "invalid cache key", http.StatusBadRequest)
			return
		}
		tok := r.Header.Get(tenant.MetadataKey)
		ctx := incomingAuthCtx(r.Context(), tok)

		switch r.Method {
		case http.MethodGet:
			if q := r.URL.Query().Get("instance"); q != "" {
				ca, err := e.GetAnalysis(ctx, q, cacheKey)
				if errors.Is(err, fs.ErrNotExist) {
					http.Error(w, "analysis cache miss", http.StatusNotFound)
					return
				}
				if err != nil {
					writeGRPCError(w, err)
					return
				}
				writeJSON(w, ca)
				return
			}
			allowed := e.tenants.Instances(ctx)
			if len(allowed) == 0 {
				http.Error(w, "unauthorized", http.StatusUnauthorized)
				return
			}
			names := make([]string, 0, len(allowed))
			for name := range allowed {
				names = append(names, name)
			}
			slices.Sort(names)
			for _, inst := range names {
				if ca, err := e.getAnalysisAuthorized(inst, cacheKey); err == nil {
					writeJSON(w, ca)
					return
				}
			}
			http.Error(w, "analysis cache miss", http.StatusNotFound)

		case http.MethodPut:
			var entry CachedAnalysis
			dec := json.NewDecoder(io.LimitReader(r.Body, maxGraphRequestBytes))
			if err := dec.Decode(&entry); err != nil {
				http.Error(w, fmt.Sprintf("invalid JSON: %v", err), http.StatusBadRequest)
				return
			}
			instParam := r.URL.Query().Get("instance")
			if instParam == "" {
				instParam = entry.Instance
			}
			inst, err := e.resolveInstance(ctx, instParam)
			if err != nil {
				writeGRPCError(w, err)
				return
			}
			saved, err := e.PutAnalysis(ctx, inst, cacheKey, &entry)
			if err != nil {
				writeGRPCError(w, err)
				return
			}
			writeJSON(w, saved)

		default:
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		}
	})
	mux.HandleFunc("/graphs/", func(w http.ResponseWriter, r *http.Request) {
		graphID := strings.TrimPrefix(r.URL.Path, "/graphs/")
		if err := validateID(graphID); err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		tok := r.Header.Get(tenant.MetadataKey)
		ctx := incomingAuthCtx(r.Context(), tok)

		switch r.Method {
		case http.MethodGet:
			if q := r.URL.Query().Get("instance"); q != "" {
				rec, err := e.Get(ctx, q, graphID)
				if errors.Is(err, fs.ErrNotExist) {
					http.Error(w, "graph not found", http.StatusNotFound)
					return
				}
				if err != nil {
					writeGRPCError(w, err)
					return
				}
				writeJSON(w, rec)
				return
			}
			allowed := e.tenants.Instances(ctx)
			if len(allowed) == 0 {
				http.Error(w, "unauthorized", http.StatusUnauthorized)
				return
			}
			names := make([]string, 0, len(allowed))
			for name := range allowed {
				names = append(names, name)
			}
			slices.Sort(names)
			for _, inst := range names {
				if rec, err := e.getAuthorized(inst, graphID); err == nil {
					writeJSON(w, rec)
					return
				}
			}
			http.Error(w, "graph not found", http.StatusNotFound)

		case http.MethodDelete:
			if q := r.URL.Query().Get("instance"); q != "" {
				rec, err := e.Cancel(ctx, q, graphID)
				if err != nil {
					writeGRPCError(w, err)
					return
				}
				writeJSON(w, rec)
				return
			}
			allowed := e.tenants.Instances(ctx)
			if len(allowed) == 0 {
				http.Error(w, "unauthorized", http.StatusUnauthorized)
				return
			}
			names := make([]string, 0, len(allowed))
			for name := range allowed {
				names = append(names, name)
			}
			slices.Sort(names)
			for _, inst := range names {
				if _, err := e.getAuthorized(inst, graphID); err == nil {
					rec, err := e.Cancel(ctx, inst, graphID)
					if err != nil {
						writeGRPCError(w, err)
						return
					}
					writeJSON(w, rec)
					return
				}
			}
			http.Error(w, "graph not found", http.StatusNotFound)

		default:
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		}
	})
	return mux
}

func writeGRPCError(w http.ResponseWriter, err error) {
	st, ok := status.FromError(err)
	if !ok {
		http.Error(w, err.Error(), http.StatusInternalServerError)
		return
	}
	switch st.Code() {
	case codes.InvalidArgument:
		http.Error(w, st.Message(), http.StatusBadRequest)
	case codes.Unauthenticated:
		http.Error(w, "unauthorized", http.StatusUnauthorized)
	case codes.PermissionDenied:
		http.Error(w, "forbidden", http.StatusForbidden)
	case codes.NotFound:
		http.Error(w, st.Message(), http.StatusNotFound)
	case codes.AlreadyExists:
		http.Error(w, st.Message(), http.StatusConflict)
	default:
		http.Error(w, st.Message(), http.StatusInternalServerError)
	}
}

func writeJSON(w http.ResponseWriter, v any) {
	w.Header().Set("Content-Type", "application/json")
	if err := json.NewEncoder(w).Encode(v); err != nil {
		slog.Error("encoding graph response", "err", err)
	}
}
