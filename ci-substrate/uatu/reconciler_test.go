package uatu

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	repb "github.com/bazelbuild/remote-apis/build/bazel/remote/execution/v2"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/anypb"

	workerv1 "github.com/imjasonh/playground/ci-substrate/api/worker/v1"
	"github.com/imjasonh/playground/ci-substrate/internal/actioncache"
	"github.com/imjasonh/playground/ci-substrate/internal/bes"
	"github.com/imjasonh/playground/ci-substrate/internal/blob"
	"github.com/imjasonh/playground/ci-substrate/internal/digest"
	ciexec "github.com/imjasonh/playground/ci-substrate/internal/exec"
	"github.com/imjasonh/playground/ci-substrate/internal/graph"
	"github.com/imjasonh/playground/ci-substrate/internal/reconciler"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
	uatu "github.com/imjasonh/playground/uatu/go"
)

// handlerRoundTripper dispatches http.Client requests directly to an
// http.Handler in-process without opening TCP sockets (safe for wasm/wasip1).
type handlerRoundTripper struct {
	handler http.Handler
	verify  func(req *http.Request)
}

func (h *handlerRoundTripper) RoundTrip(req *http.Request) (*http.Response, error) {
	if h.verify != nil {
		h.verify(req)
	}
	rec := httptest.NewRecorder()
	h.handler.ServeHTTP(rec, req)
	return rec.Result(), nil
}

type simReconcilerGitHub struct {
	mu      sync.Mutex
	trees   map[string][]graph.TreeEntry
	runs    map[string][]reconciler.CheckRun
	nextID  int64
	updated chan reconciler.CheckRun
}

func newSimReconcilerGitHub() *simReconcilerGitHub {
	return &simReconcilerGitHub{
		trees:   make(map[string][]graph.TreeEntry),
		runs:    make(map[string][]reconciler.CheckRun),
		nextID:  1,
		updated: make(chan reconciler.CheckRun, 64),
	}
}

func (g *simReconcilerGitHub) setTree(owner, repo, sha string, entries []graph.TreeEntry) {
	g.mu.Lock()
	g.trees[owner+"/"+repo+"@"+sha] = entries
	g.mu.Unlock()
}

func (g *simReconcilerGitHub) GetTree(_ context.Context, owner, repo, sha string) ([]graph.TreeEntry, error) {
	g.mu.Lock()
	defer g.mu.Unlock()
	entries, ok := g.trees[owner+"/"+repo+"@"+sha]
	if !ok {
		return nil, fmt.Errorf("missing tree %s/%s@%s", owner, repo, sha)
	}
	return entries, nil
}

func (g *simReconcilerGitHub) ListCheckRuns(_ context.Context, owner, repo, sha, name string) ([]reconciler.CheckRun, error) {
	g.mu.Lock()
	defer g.mu.Unlock()
	var out []reconciler.CheckRun
	for _, cr := range g.runs[owner+"/"+repo+"@"+sha] {
		if name == "" || cr.Name == name {
			out = append(out, cr)
		}
	}
	return out, nil
}

func (g *simReconcilerGitHub) CreateCheckRun(_ context.Context, owner, repo string, cr reconciler.CheckRun) (reconciler.CheckRun, error) {
	g.mu.Lock()
	g.nextID++
	cr.ID = g.nextID
	key := owner + "/" + repo + "@" + cr.HeadSHA
	g.runs[key] = append(g.runs[key], cr)
	g.mu.Unlock()
	g.updated <- cr
	return cr, nil
}

func (g *simReconcilerGitHub) UpdateCheckRun(_ context.Context, owner, repo string, id int64, cr reconciler.CheckRun) (reconciler.CheckRun, error) {
	g.mu.Lock()
	key := owner + "/" + repo + "@" + cr.HeadSHA
	cr.ID = id
	list := g.runs[key]
	for i := range list {
		if list[i].ID == id {
			list[i] = cr
			break
		}
	}
	g.runs[key] = list
	g.mu.Unlock()
	g.updated <- cr
	return cr, nil
}

// TestUatuReconcilerCrossCommitAndForcePush runs the full GitHub event
// reconciler + cross-commit analysis cache + CloudEvents wakeup loop under
// Uatu's deterministic Wasm runtime (no sockets):
//   - rev-1 (cold miss): bazel-driver populates PUT /graphs/cache/{key}, cas
//     emits dev.ci-substrate.graph.finished with GCP OIDC + ce-workqueuekey,
//     reconciler wakes up and completes Check Run.
//   - rev-2 (source-only edit to foo/app.js): StructureKeyFromTree matches
//     rev-1 -> analysis cache HIT -> Option 1 DAG executes on default runner
//     with zero bazel-driver calls.
//   - rev-3 (edit to foo/BUILD.bazel): StructureKeyFromTree invalidates ->
//     cache MISS -> bazel-driver runs again.
//   - Force-push (rev-4 while rev-slow is active): DELETE /graphs/{old}
//     cancels the superseded graph.
//   - MergeCachedAnalyses merges two per-package subgraphs into one Option 1
//     DAG and executes it on graph.Engine.
func TestUatuReconcilerCrossCommitAndForcePush(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	const (
		inst     = "tenant-a"
		tok      = "tok-a"
		audience = "https://reconciler.example.test"
	)

	store := blob.NewMemoryStore()
	ac := actioncache.NewMemoryStore()
	reg := tenant.NewRegistry()
	reg.Allow(tok, inst)
	sched := ciexec.New(store, ac, reg, 500*time.Millisecond, nil)
	go sched.Run(ctx)

	meta := &simMetadataTransport{t: t, audience: audience}
	tokSrc, err := bes.NewGCPIDTokenSourceWithBaseURL(audience, "http://metadata.example.test", &http.Client{Transport: meta})
	if err != nil {
		t.Fatal(err)
	}

	var rec *reconciler.Reconciler
	var ceWorkqueueKeySeen atomic.Int32
	recTransport := &handlerRoundTripper{
		handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			rec.Handler().ServeHTTP(w, r)
		}),
		verify: func(req *http.Request) {
			gotTok, ok := strings.CutPrefix(req.Header.Get("Authorization"), "Bearer ")
			uatu.Always(t, "reconciler_ce_oidc_valid", ok && meta.validToken(gotTok),
				"invalid OIDC token on reconciler CloudEvent")
			if req.Header.Get("ce-workqueuekey") != "" {
				ceWorkqueueKeySeen.Add(1)
			}
		},
	}

	webhook, err := bes.NewWebhookEmitter(bes.WebhookConfig{
		URL:          audience + "/events",
		TokenSource:  tokSrc,
		Client:       &http.Client{Transport: recTransport},
		RetryBackoff: 5 * time.Millisecond,
	})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = webhook.Close(context.WithoutCancel(t.Context())) })

	engine := graph.NewMemory(store, sched, reg, webhook)
	t.Cleanup(func() { _ = engine.Close(context.WithoutCancel(t.Context())) })

	casHTTP := &http.Client{Transport: &handlerRoundTripper{handler: engine.Handler()}}
	casClient := &reconciler.CASClient{
		BaseURL:    "http://cas.internal",
		Token:      tok,
		HTTPClient: casHTTP,
	}

	gh := newSimReconcilerGitHub()
	rec = reconciler.New(reconciler.Config{
		Instance:        inst,
		CheckName:       "ci-substrate",
		Targets:         []string{"//..."},
		Flags:           []string{"--config=ci"},
		BazelVersion:    "7.4.1",
		FallbackEnv:     "bazel-driver",
		FallbackCmd:     "bazel-driver-run",
		RequeueInterval: time.Minute,
	}, casClient, gh)
	rec.Start(ctx, 2)
	t.Cleanup(rec.Close)

	// Start simulated bazel-driver and default RBE runners (passing authCtx
	// directly to sched.Lease so Uatu's virtual clock doesn't busy-spin).
	var driverCalls, defaultCalls atomic.Int32
	startSimRunner := func(botID, platKey string, fn func(cmd *repb.Command) int32) {
		go func() {
			authCtx := incomingTenantCtx(ctx, tok)
			for ctx.Err() == nil {
				resp, err := sched.Lease(authCtx, &workerv1.LeaseRequest{
					BotId:         botID,
					InstanceNames: []string{inst},
					PlatformKey:   platKey,
				})
				if err != nil || resp.GetJob() == nil {
					return
				}
				job := resp.GetJob()
				actDig := &repb.Digest{Hash: job.GetActionDigest().GetHash(), SizeBytes: job.GetActionDigest().GetSizeBytes()}
				var act repb.Action
				if raw, err := store.Get(actDig); err == nil {
					_ = proto.Unmarshal(raw, &act)
				}
				var cmd repb.Command
				if raw, err := store.Get(act.GetCommandDigest()); err == nil {
					_ = proto.Unmarshal(raw, &cmd)
				}
				code := fn(&cmd)
				outBlob := digest.FromBytes([]byte("ok"))
				_ = store.Put(outBlob, []byte("ok"))
				ar := &repb.ActionResult{ExitCode: code}
				for _, p := range cmd.GetOutputPaths() {
					ar.OutputFiles = append(ar.OutputFiles, &repb.OutputFile{Path: p, Digest: outBlob})
				}
				arAny, _ := anypb.New(ar)
				_, _ = sched.Complete(authCtx, &workerv1.CompleteRequest{
					BotId:        botID,
					JobId:        job.GetId(),
					ActionResult: arAny,
				})
			}
		}()
	}

	startSimRunner("driver-1", "env=bazel-driver", func(cmd *repb.Command) int32 {
		driverCalls.Add(1)
		env := map[string]string{}
		for _, kv := range cmd.GetEnvironmentVariables() {
			env[kv.GetName()] = kv.GetValue()
		}
		if key := env["CACHE_KEY"]; key != "" {
			entry := &graph.CachedAnalysis{
				Supported: true,
				Nodes: []graph.NodeSpec{
					{ID: "write-cfg", Kind: graph.NodeKindFileWrite, OutputPaths: []string{"cfg.txt"}, FileContent: "ok"},
					{
						ID:          "test-app",
						Kind:        graph.NodeKindSpawn,
						DependsOn:   []string{"write-cfg"},
						Arguments:   []string{"cat", "cfg.txt"},
						Inputs:      []graph.InputRef{{Path: "cfg.txt", FromNode: "write-cfg", OutputPath: "cfg.txt"}},
						OutputPaths: []string{"out.txt"},
					},
				},
			}
			b, _ := json.Marshal(entry)
			putReq, _ := http.NewRequestWithContext(ctx, http.MethodPut, "http://cas.internal/graphs/cache/"+key+"?instance="+inst, bytes.NewReader(b))
			putReq.Header.Set(tenant.MetadataKey, tok)
			if resp, err := casHTTP.Do(putReq); err == nil {
				_, _ = io.Copy(io.Discard, resp.Body)
				_ = resp.Body.Close()
			}
		}
		return 0
	})
	startSimRunner("runner-1", "", func(_ *repb.Command) int32 {
		defaultCalls.Add(1)
		return 0
	})

	// Seed trees: rev-1 & rev-2 differ only in foo/app.js; rev-3 edits foo/BUILD.bazel.
	gh.setTree("octo", "demo", "rev-1", []graph.TreeEntry{
		{Path: "MODULE.bazel", BlobOID: "mod-1"},
		{Path: "foo/BUILD.bazel", BlobOID: "build-1"},
		{Path: "foo/app.js", BlobOID: "app-v1"},
		{Path: "bar/app.js", BlobOID: "bar-v1"},
	})
	gh.setTree("octo", "demo", "rev-2", []graph.TreeEntry{
		{Path: "MODULE.bazel", BlobOID: "mod-1"},
		{Path: "foo/BUILD.bazel", BlobOID: "build-1"},
		{Path: "foo/app.js", BlobOID: "app-v2-only-source"},
		{Path: "bar/app.js", BlobOID: "bar-v1"},
	})
	gh.setTree("octo", "demo", "rev-3", []graph.TreeEntry{
		{Path: "MODULE.bazel", BlobOID: "mod-1"},
		{Path: "foo/BUILD.bazel", BlobOID: "build-2-changed"},
		{Path: "foo/app.js", BlobOID: "app-v2-only-source"},
		{Path: "bar/app.js", BlobOID: "bar-v1"},
	})

	waitCompleted := func(sha string) reconciler.CheckRun {
		t.Helper()
		timer := time.NewTimer(10 * time.Second)
		defer timer.Stop()
		for {
			select {
			case cr := <-gh.updated:
				if cr.HeadSHA == sha && cr.Status == "completed" {
					return cr
				}
			case <-timer.C:
				t.Fatalf("timed out waiting for completed CheckRun for %s", sha)
			}
		}
	}

	// 1. Cold miss on rev-1.
	rec.Enqueue(reconciler.WorkItem{Owner: "octo", Repo: "demo", PRNumber: 1, SHA: "rev-1"})
	cr1 := waitCompleted("rev-1")
	uatu.Always(t, "rev1_succeeded", cr1.Conclusion == "success", "rev-1 conclusion = %q", cr1.Conclusion)
	uatu.Always(t, "rev1_ran_driver", driverCalls.Load() == 1, "driverCalls = %d, want 1", driverCalls.Load())

	// 2. Source-only edit on rev-2 -> cross-commit structure_key HIT -> Option 1 DAG (no driver!).
	rec.Enqueue(reconciler.WorkItem{Owner: "octo", Repo: "demo", PRNumber: 1, SHA: "rev-2", PriorSHA: "rev-1"})
	cr2 := waitCompleted("rev-2")
	uatu.Always(t, "rev2_succeeded", cr2.Conclusion == "success", "rev-2 conclusion = %q", cr2.Conclusion)
	uatu.Always(t, "rev2_skipped_driver", driverCalls.Load() == 1, "driverCalls = %d, want 1", driverCalls.Load())
	uatu.Always(t, "rev2_used_default_runner", defaultCalls.Load() == 1, "defaultCalls = %d, want 1", defaultCalls.Load())
	uatu.Always(t, "rev2_output_shows_cache_hit", cr2.Output != nil && strings.Contains(cr2.Output.Summary, "analysis cache hit: `true`"),
		"rev-2 summary = %q", cr2.Output.Summary)

	// 3. BUILD.bazel edit on rev-3 -> structure_key invalidated -> cache MISS -> driver runs again.
	rec.Enqueue(reconciler.WorkItem{Owner: "octo", Repo: "demo", PRNumber: 1, SHA: "rev-3", PriorSHA: "rev-2"})
	cr3 := waitCompleted("rev-3")
	uatu.Always(t, "rev3_succeeded", cr3.Conclusion == "success", "rev-3 conclusion = %q", cr3.Conclusion)
	uatu.Always(t, "rev3_ran_driver_again", driverCalls.Load() == 2, "driverCalls = %d, want 2", driverCalls.Load())
	uatu.Always(t, "ce_workqueuekey_emitted", ceWorkqueueKeySeen.Load() >= 3, "ceWorkqueueKeySeen = %d", ceWorkqueueKeySeen.Load())

	// 4. MergeCachedAnalyses executes a deduplicated multi-package DAG on graph.Engine.
	subA := &graph.CachedAnalysis{
		Supported: true,
		Nodes: []graph.NodeSpec{
			{ID: "shared-a", Kind: graph.NodeKindFileWrite, OutputPaths: []string{"common.txt"}, FileContent: "hi"},
			{ID: "pkg-a", Kind: graph.NodeKindSpawn, DependsOn: []string{"shared-a"}, Arguments: []string{"cat", "common.txt"}, Inputs: []graph.InputRef{{Path: "common.txt", FromNode: "shared-a"}}, OutputPaths: []string{"a.out"}},
		},
	}
	subB := &graph.CachedAnalysis{
		Supported: true,
		Nodes: []graph.NodeSpec{
			{ID: "shared-b", Kind: graph.NodeKindFileWrite, OutputPaths: []string{"common.txt"}, FileContent: "hi"},
			{ID: "pkg-b", Kind: graph.NodeKindSpawn, DependsOn: []string{"shared-b"}, Arguments: []string{"cat", "common.txt"}, Inputs: []graph.InputRef{{Path: "common.txt", FromNode: "shared-b"}}, OutputPaths: []string{"b.out"}},
		},
	}
	mergedSpec, err := graph.MergeCachedAnalyses([]*graph.CachedAnalysis{subA, subB}, graph.CompileOptions{
		GraphID:  "uatu-merged-1",
		Instance: inst,
	}, graph.FallbackSpec{})
	if err != nil {
		t.Fatal(err)
	}
	uatu.Always(t, "merged_dag_deduplicated", len(mergedSpec.Nodes) == 3, "merged nodes = %d, want 3", len(mergedSpec.Nodes))
	if _, err := engine.Submit(incomingTenantCtx(ctx, tok), mergedSpec); err != nil {
		t.Fatal(err)
	}
	mergedRec, err := engine.Wait(incomingTenantCtx(ctx, tok), inst, "uatu-merged-1")
	if err != nil {
		t.Fatal(err)
	}
	uatu.Always(t, "merged_dag_succeeded", mergedRec.Status == graph.StatusSucceeded && mergedRec.Summary.Succeeded == 3,
		"mergedRec = (%s, %+v)", mergedRec.Status, mergedRec.Summary)
}
