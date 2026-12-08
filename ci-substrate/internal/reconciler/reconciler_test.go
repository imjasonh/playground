package reconciler

import (
	"bytes"
	"context"
	"crypto/hmac"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	repb "github.com/bazelbuild/remote-apis/build/bazel/remote/execution/v2"
	"google.golang.org/grpc/metadata"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/anypb"

	workerpb "github.com/imjasonh/playground/ci-substrate/api/worker/v1"
	"github.com/imjasonh/playground/ci-substrate/internal/actioncache"
	"github.com/imjasonh/playground/ci-substrate/internal/bes"
	"github.com/imjasonh/playground/ci-substrate/internal/blob"
	"github.com/imjasonh/playground/ci-substrate/internal/digest"
	ciexec "github.com/imjasonh/playground/ci-substrate/internal/exec"
	"github.com/imjasonh/playground/ci-substrate/internal/graph"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
)

type fakeGitHub struct {
	mu      sync.Mutex
	trees   map[string][]graph.TreeEntry // "owner/repo@sha" -> entries
	runs    map[string][]CheckRun        // "owner/repo@sha" -> check runs
	nextID  int64
	updated chan CheckRun
}

func newFakeGitHub() *fakeGitHub {
	return &fakeGitHub{
		trees:   make(map[string][]graph.TreeEntry),
		runs:    make(map[string][]CheckRun),
		nextID:  100,
		updated: make(chan CheckRun, 32),
	}
}

func (f *fakeGitHub) setTree(owner, repo, sha string, entries []graph.TreeEntry) {
	f.mu.Lock()
	f.trees[fmt.Sprintf("%s/%s@%s", owner, repo, sha)] = entries
	f.mu.Unlock()
}

func (f *fakeGitHub) GetTree(_ context.Context, owner, repo, sha string) ([]graph.TreeEntry, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	entries, ok := f.trees[fmt.Sprintf("%s/%s@%s", owner, repo, sha)]
	if !ok {
		return nil, fmt.Errorf("tree not found for %s/%s@%s", owner, repo, sha)
	}
	return entries, nil
}

func (f *fakeGitHub) ListCheckRuns(_ context.Context, owner, repo, sha, name string) ([]CheckRun, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	var out []CheckRun
	for _, cr := range f.runs[fmt.Sprintf("%s/%s@%s", owner, repo, sha)] {
		if name == "" || cr.Name == name {
			out = append(out, cr)
		}
	}
	return out, nil
}

func (f *fakeGitHub) CreateCheckRun(_ context.Context, owner, repo string, cr CheckRun) (CheckRun, error) {
	f.mu.Lock()
	f.nextID++
	cr.ID = f.nextID
	key := fmt.Sprintf("%s/%s@%s", owner, repo, cr.HeadSHA)
	f.runs[key] = append(f.runs[key], cr)
	f.mu.Unlock()
	f.updated <- cr
	return cr, nil
}

func (f *fakeGitHub) UpdateCheckRun(_ context.Context, owner, repo string, id int64, cr CheckRun) (CheckRun, error) {
	f.mu.Lock()
	key := fmt.Sprintf("%s/%s@%s", owner, repo, cr.HeadSHA)
	list := f.runs[key]
	cr.ID = id
	for i := range list {
		if list[i].ID == id {
			list[i] = cr
			break
		}
	}
	f.runs[key] = list
	f.mu.Unlock()
	f.updated <- cr
	return cr, nil
}

func startFakeRunner(
	ctx context.Context,
	sched *ciexec.Scheduler,
	store *blob.Store,
	tok, inst, botID, platformKey string,
	run func(cmd *repb.Command) int32,
) {
	go func() {
		authCtx := metadata.NewIncomingContext(ctx, metadata.Pairs(tenant.MetadataKey, tok))
		for {
			if ctx.Err() != nil {
				return
			}
			lctx, cancel := context.WithTimeout(authCtx, 200*time.Millisecond)
			resp, err := sched.Lease(lctx, &workerpb.LeaseRequest{
				BotId:         botID,
				InstanceNames: []string{inst},
				PlatformKey:   platformKey,
			})
			cancel()
			if err != nil || resp.GetJob() == nil {
				continue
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
			code := run(&cmd)
			outBlob := digest.FromBytes([]byte("ok"))
			_ = store.Put(outBlob, []byte("ok"))
			res := &repb.ActionResult{ExitCode: code}
			for _, p := range cmd.GetOutputPaths() {
				res.OutputFiles = append(res.OutputFiles, &repb.OutputFile{Path: p, Digest: outBlob})
			}
			arAny, _ := anypb.New(res)
			_, _ = sched.Complete(authCtx, &workerpb.CompleteRequest{
				BotId:        botID,
				JobId:        job.GetId(),
				ActionResult: arAny,
			})
		}
	}()
}

func signGitHub(secret string, body []byte) string {
	mac := hmac.New(sha256.New, []byte(secret))
	_, _ = mac.Write(body)
	return "sha256=" + hex.EncodeToString(mac.Sum(nil))
}

func TestReconcilerCrossCommitCacheAndCloudEventWakeup(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	// Spin up real cas graph.Engine + exec.Scheduler + CloudEvents WebhookEmitter.
	store := blob.NewMemoryStore()
	ac := actioncache.NewMemoryStore()
	reg := tenant.NewRegistry()
	reg.Allow("tok-a", "tenant-a")
	sched := ciexec.New(store, ac, reg, time.Second, nil)
	go sched.Run(ctx)

	// Create reconciler placeholder server first so cas's WebhookEmitter can post to it.
	gh := newFakeGitHub()
	const webhookSecret = "test-gh-secret"

	var rec *Reconciler
	recSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		rec.Handler().ServeHTTP(w, r)
	}))
	defer recSrv.Close()

	webhook, err := bes.NewWebhookEmitter(bes.WebhookConfig{
		URL: recSrv.URL + "/events",
	})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = webhook.Close(context.WithoutCancel(t.Context())) })

	engine := graph.NewMemory(store, sched, reg, webhook)
	t.Cleanup(func() { _ = engine.Close(context.WithoutCancel(t.Context())) })
	casSrv := httptest.NewServer(engine.Handler())
	defer casSrv.Close()

	casClient := &CASClient{BaseURL: casSrv.URL, Token: "tok-a"}
	rec = New(Config{
		Instance:        "tenant-a",
		CheckName:       "ci-substrate",
		Targets:         []string{"//..."},
		Flags:           []string{"--config=ci"},
		BazelVersion:    "7.4.1",
		FallbackEnv:     "bazel-driver",
		FallbackCmd:     "bazel-driver-run",
		RequeueInterval: time.Minute,
		WebhookSecret:   webhookSecret,
	}, casClient, gh)
	rec.Start(ctx, 2)
	defer rec.Close()

	// Fake bazel-driver populates PUT /graphs/cache/{CACHE_KEY} with an Option 1 DAG on cold miss.
	var driverCalls, defaultRunnerCalls atomic.Int32
	startFakeRunner(ctx, sched, store, "tok-a", "tenant-a", "driver-1", "env=bazel-driver", func(cmd *repb.Command) int32 {
		driverCalls.Add(1)
		env := map[string]string{}
		for _, kv := range cmd.GetEnvironmentVariables() {
			env[kv.GetName()] = kv.GetValue()
		}
		if key := env["CACHE_KEY"]; key != "" {
			entry := &graph.CachedAnalysis{
				Supported: true,
				Nodes: []graph.NodeSpec{
					{ID: "write-flag", Kind: graph.NodeKindFileWrite, OutputPaths: []string{"flag.txt"}, FileContent: "ok"},
					{
						ID:          "run-test",
						Kind:        graph.NodeKindSpawn,
						DependsOn:   []string{"write-flag"},
						Arguments:   []string{"cat", "flag.txt"},
						Inputs:      []graph.InputRef{{Path: "flag.txt", FromNode: "write-flag", OutputPath: "flag.txt"}},
						OutputPaths: []string{"test.out"},
					},
				},
			}
			b, _ := json.Marshal(entry)
			putReq, _ := http.NewRequestWithContext(ctx, http.MethodPut, casSrv.URL+"/graphs/cache/"+key+"?instance=tenant-a", bytes.NewReader(b))
			putReq.Header.Set(tenant.MetadataKey, "tok-a")
			if resp, err := http.DefaultClient.Do(putReq); err == nil {
				_ = resp.Body.Close()
			}
		}
		return 0
	})

	// Default RBE runner executes Option 1 DAG spawn nodes on warm cache hits.
	startFakeRunner(ctx, sched, store, "tok-a", "tenant-a", "runner-1", "", func(_ *repb.Command) int32 {
		defaultRunnerCalls.Add(1)
		return 0
	})

	// Seed git trees: rev-1 and rev-2 differ ONLY in foo/app.js content!
	gh.setTree("octo", "demo", "rev-1", []graph.TreeEntry{
		{Path: "MODULE.bazel", BlobOID: "mod-1"},
		{Path: "foo/BUILD.bazel", BlobOID: "build-1"},
		{Path: "foo/app.js", BlobOID: "app-v1"},
		{Path: "bar/app.js", BlobOID: "bar-v1"},
	})
	gh.setTree("octo", "demo", "rev-2", []graph.TreeEntry{
		{Path: "MODULE.bazel", BlobOID: "mod-1"},
		{Path: "foo/BUILD.bazel", BlobOID: "build-1"},
		{Path: "foo/app.js", BlobOID: "app-v2-edited"},
		{Path: "bar/app.js", BlobOID: "bar-v1"},
	})

	postPR := func(sha, before string, sigOverride string) int {
		payload := fmt.Sprintf(`{"action":"synchronize","number":42,"before":%q,"pull_request":{"head":{"sha":%q}},"repository":{"name":"demo","owner":{"login":"octo"}}}`, before, sha)
		req, _ := http.NewRequestWithContext(ctx, http.MethodPost, recSrv.URL+"/webhooks/github", strings.NewReader(payload))
		req.Header.Set("X-GitHub-Event", "pull_request")
		sig := sigOverride
		if sig == "" {
			sig = signGitHub(webhookSecret, []byte(payload))
		}
		req.Header.Set("X-Hub-Signature-256", sig)
		resp, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		_ = resp.Body.Close()
		return resp.StatusCode
	}

	// Bad HMAC signature must be rejected with 401.
	if code := postPR("rev-1", "", "sha256=deadbeef"); code != http.StatusUnauthorized {
		t.Fatalf("bad signature HTTP %d, want 401", code)
	}

	waitCompleted := func(wantSHA string) CheckRun {
		t.Helper()
		timer := time.NewTimer(5 * time.Second)
		defer timer.Stop()
		for {
			select {
			case cr := <-gh.updated:
				if cr.HeadSHA == wantSHA && cr.Status == "completed" {
					return cr
				}
			case <-timer.C:
				t.Fatalf("timed out waiting for completed CheckRun for %s", wantSHA)
			}
		}
	}

	// 1. Cold commit (rev-1): cache miss -> bazel-driver runs & populates cache -> CloudEvent wakes reconciler -> completed/success.
	if code := postPR("rev-1", "", ""); code != http.StatusAccepted {
		t.Fatalf("rev-1 webhook HTTP %d, want 202", code)
	}
	cr1 := waitCompleted("rev-1")
	if cr1.Conclusion != "success" {
		t.Fatalf("rev-1 conclusion = %q, want success (output=%+v)", cr1.Conclusion, cr1.Output)
	}
	d1, ok := parseBuildDetails(cr1.Output)
	if !ok || d1.Mode != graph.ModeFallback || d1.CacheHit {
		t.Fatalf("rev-1 details = %+v (ok=%v), want fallback + cache_hit=false", d1, ok)
	}
	if driverCalls.Load() != 1 {
		t.Fatalf("driverCalls = %d, want 1", driverCalls.Load())
	}

	// 2. Second commit (rev-2) editing ONLY foo/app.js: cross-commit structure_key HIT ->
	//    Option 1 native DAG runs directly on default runner with ZERO bazel-driver calls!
	if code := postPR("rev-2", "rev-1", ""); code != http.StatusAccepted {
		t.Fatalf("rev-2 webhook HTTP %d, want 202", code)
	}
	cr2 := waitCompleted("rev-2")
	if cr2.Conclusion != "success" {
		t.Fatalf("rev-2 conclusion = %q, want success (output=%+v)", cr2.Conclusion, cr2.Output)
	}
	d2, ok := parseBuildDetails(cr2.Output)
	if !ok || d2.Mode != graph.ModeDAG || !d2.CacheHit {
		t.Fatalf("rev-2 details = %+v (ok=%v), want dag + cache_hit=true", d2, ok)
	}
	if d1.StructureKey == "" || d1.StructureKey != d2.StructureKey {
		t.Fatalf("expected identical structure_key across rev-1 and rev-2: %q vs %q", d1.StructureKey, d2.StructureKey)
	}
	if driverCalls.Load() != 1 {
		t.Fatalf("bazel-driver should not run on cross-commit cache hit; driverCalls = %d, want 1", driverCalls.Load())
	}
	if defaultRunnerCalls.Load() != 1 {
		t.Fatalf("defaultRunnerCalls = %d, want 1", defaultRunnerCalls.Load())
	}
}

func TestReconcilerForcePushCancelsSupersededGraph(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	store := blob.NewMemoryStore()
	ac := actioncache.NewMemoryStore()
	reg := tenant.NewRegistry()
	reg.Allow("tok-a", "tenant-a")
	sched := ciexec.New(store, ac, reg, time.Second, nil)
	go sched.Run(ctx)

	engine := graph.NewMemory(store, sched, reg, nil)
	t.Cleanup(func() { _ = engine.Close(context.WithoutCancel(t.Context())) })
	casSrv := httptest.NewServer(engine.Handler())
	defer casSrv.Close()

	gh := newFakeGitHub()
	gh.setTree("octo", "demo", "sha-old", []graph.TreeEntry{{Path: "MODULE.bazel", BlobOID: "m1"}})
	gh.setTree("octo", "demo", "sha-new", []graph.TreeEntry{{Path: "MODULE.bazel", BlobOID: "m2"}})

	casClient := &CASClient{BaseURL: casSrv.URL, Token: "tok-a"}
	rec := New(Config{
		Instance:    "tenant-a",
		CheckName:   "ci-substrate",
		FallbackEnv: "bazel-driver",
	}, casClient, gh)

	// Start sha-old (no runner leased, so graph stays running).
	if _, err := rec.Reconcile(ctx, WorkItem{Owner: "octo", Repo: "demo", PRNumber: 7, SHA: "sha-old"}); err != nil {
		t.Fatal(err)
	}
	runsOld, _ := gh.ListCheckRuns(ctx, "octo", "demo", "sha-old", "ci-substrate")
	if len(runsOld) != 1 {
		t.Fatalf("expected 1 check run for sha-old, got %d", len(runsOld))
	}
	dOld, ok := parseBuildDetails(runsOld[0].Output)
	if !ok || dOld.GraphID == "" {
		t.Fatalf("missing graph_id in sha-old details: %+v", dOld)
	}

	// Force-push sha-new on PR #7 using a FRESH Reconciler (simulating Cloud Run
	// scale-to-zero / restart with empty prActive) -> must still cancel sha-old
	// via PriorSHA Check Run lookup.
	recFresh := New(Config{
		Instance:    "tenant-a",
		CheckName:   "ci-substrate",
		FallbackEnv: "bazel-driver",
	}, casClient, gh)
	if _, err := recFresh.Reconcile(ctx, WorkItem{Owner: "octo", Repo: "demo", PRNumber: 7, SHA: "sha-new", PriorSHA: "sha-old"}); err != nil {
		t.Fatal(err)
	}

	// Verify sha-old's graph transitioned to cancelled on cas.
	deadline := time.Now().Add(3 * time.Second)
	for time.Now().Before(deadline) {
		g, found, err := casClient.GetGraph(ctx, "tenant-a", dOld.GraphID)
		if err == nil && found && g.Status == graph.StatusCancelled {
			break
		}
		time.Sleep(25 * time.Millisecond)
	}
	g, _, _ := casClient.GetGraph(ctx, "tenant-a", dOld.GraphID)
	if g == nil || g.Status != graph.StatusCancelled {
		t.Fatalf("expected superseded graph %s to be cancelled, got %+v", dOld.GraphID, g)
	}

	// Verify BuildDetails with "-->" in FallbackReason round-trips cleanly.
	out := formatCheckOutput("test", BuildDetails{GraphID: "g1", FallbackReason: "a --> b"}, nil)
	parsed, ok := parseBuildDetails(out)
	if !ok || parsed.GraphID != "g1" || parsed.FallbackReason != "a --> b" {
		t.Fatalf("parseBuildDetails round-trip failed: %+v (ok=%v)", parsed, ok)
	}
}
