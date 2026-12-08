package graph

import (
	"bytes"
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
	"time"

	repb "github.com/bazelbuild/remote-apis/build/bazel/remote/execution/v2"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/anypb"

	workerv1 "github.com/imjasonh/playground/ci-substrate/api/worker/v1"
	"github.com/imjasonh/playground/ci-substrate/internal/actioncache"
	"github.com/imjasonh/playground/ci-substrate/internal/bes"
	"github.com/imjasonh/playground/ci-substrate/internal/blob"
	"github.com/imjasonh/playground/ci-substrate/internal/digest"
	ciexec "github.com/imjasonh/playground/ci-substrate/internal/exec"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
)

// startFakeRunner leases actions from sched for (tok, instance, platformKey),
// reads every input file from store, runs handler, stores produced output
// files, and completes the lease.
func startFakeRunner(ctx context.Context, t *testing.T, sched *ciexec.Scheduler, store *blob.Store, tok, instance, botID, platformKey string, handler func(cmd *repb.Command, inputs map[string][]byte) (outputs map[string][]byte, exitCode int32)) {
	t.Helper()
	go func() {
		lctx := incomingAuthCtx(ctx, tok)
		for ctx.Err() == nil {
			reqCtx, cancel := context.WithTimeout(lctx, 50*time.Millisecond)
			resp, err := sched.Lease(reqCtx, &workerv1.LeaseRequest{
				BotId:         botID,
				InstanceNames: []string{instance},
				PlatformKey:   platformKey,
			})
			cancel()
			if err != nil || resp.GetJob() == nil {
				continue
			}
			job := resp.GetJob()
			actDig := &repb.Digest{Hash: job.GetActionDigest().GetHash(), SizeBytes: job.GetActionDigest().GetSizeBytes()}
			actBytes, err := store.Get(actDig)
			if err != nil {
				continue
			}
			var act repb.Action
			_ = proto.Unmarshal(actBytes, &act)
			cmdBytes, err := store.Get(act.GetCommandDigest())
			if err != nil {
				continue
			}
			var cmd repb.Command
			_ = proto.Unmarshal(cmdBytes, &cmd)

			idx, _ := IndexSourceTree(store, act.GetInputRootDigest())
			inputs := make(map[string][]byte, len(idx))
			for p, art := range idx {
				if art.Digest != nil {
					if b, err := store.Get(art.Digest); err == nil {
						inputs[p] = b
					}
				} else if art.SymlinkTarget != "" {
					inputs[p] = []byte("symlink:" + art.SymlinkTarget)
				}
			}

			outs, exitCode := handler(&cmd, inputs)
			ar := &repb.ActionResult{ExitCode: exitCode}
			for p, content := range outs {
				d := digest.FromBytes(content)
				_ = store.Put(d, content)
				ar.OutputFiles = append(ar.OutputFiles, &repb.OutputFile{
					Path:   p,
					Digest: d,
				})
			}
			arAny, _ := anypb.New(ar)
			_, _ = sched.Complete(incomingAuthCtx(ctx, tok), &workerv1.CompleteRequest{
				BotId:        botID,
				JobId:        job.GetId(),
				ActionResult: arAny,
			})
		}
	}()
}

func TestDiamondDAGAndActionCacheAndWebhook(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	type ce struct {
		header http.Header
		body   []byte
	}
	events := make(chan ce, 4)
	whSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		defer r.Body.Close()
		var buf bytes.Buffer
		_, _ = buf.ReadFrom(r.Body)
		events <- ce{header: r.Header.Clone(), body: buf.Bytes()}
		w.WriteHeader(http.StatusAccepted)
	}))
	t.Cleanup(whSrv.Close)

	webhook, err := bes.NewWebhookEmitter(bes.WebhookConfig{
		URL:          whSrv.URL,
		RetryBackoff: time.Millisecond,
	})
	if err != nil {
		t.Fatal(err)
	}

	store := blob.NewMemoryStore()
	ac := actioncache.NewMemoryStore()
	reg := tenant.NewRegistry()
	reg.Allow("tok-a", "tenant-a")
	reg.Allow("tok-b", "tenant-b")

	sched := ciexec.New(store, ac, reg, time.Second, nil)
	go sched.Run(ctx)

	engine, err := New(t.TempDir(), store, sched, reg, webhook)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = engine.Close(context.WithoutCancel(t.Context())) })

	// Start 2 runners so the two parallel branches of the diamond run concurrently.
	runHandler := func(cmd *repb.Command, inputs map[string][]byte) (map[string][]byte, int32) {
		switch cmd.GetArguments()[0] {
		case "upper":
			return map[string][]byte{"out/a.txt": bytes.ToUpper(inputs["src/hello.txt"])}, 0
		case "wrap":
			return map[string][]byte{"out/b.txt": append([]byte("["), append(inputs["gen/cfg.txt"], ']')...)}, 0
		case "merge":
			combined := append(append([]byte{}, inputs["out/a.txt"]...), ':')
			combined = append(combined, inputs["out/b.txt"]...)
			combined = append(combined, ':')
			combined = append(combined, inputs["gen/link"]...)
			return map[string][]byte{"out/final.txt": combined}, 0
		default:
			return nil, 1
		}
	}
	startFakeRunner(ctx, t, sched, store, "tok-a", "tenant-a", "bot-1", "", runHandler)
	startFakeRunner(ctx, t, sched, store, "tok-a", "tenant-a", "bot-2", "", runHandler)

	// Upload source tree containing src/hello.txt = "hello".
	helloBytes := []byte("hello")
	helloDig := digest.FromBytes(helloBytes)
	if err := store.Put(helloDig, helloBytes); err != nil {
		t.Fatal(err)
	}
	srcRoot, err := BuildInputRoot(store, map[string]Artifact{
		"src/hello.txt": {Digest: helloDig},
	})
	if err != nil {
		t.Fatal(err)
	}

	spec := &GraphSpec{
		GraphID:          "diamond-1",
		Instance:         "tenant-a",
		SourceRootDigest: digestRefFromProto(srcRoot),
		BuildMetadata:    map[string]string{"WORKQUEUE_KEY": "https://github.com/org/repo/pull/7"},
		Nodes: []NodeSpec{
			{
				ID:          "write-cfg",
				Kind:        NodeKindFileWrite,
				Mnemonic:    "FileWrite",
				OutputPaths: []string{"gen/cfg.txt"},
				FileContent: "cfg",
			},
			{
				ID:            "make-link",
				Kind:          NodeKindSymlink,
				Mnemonic:      "UnresolvedSymlink",
				OutputPaths:   []string{"gen/link"},
				SymlinkTarget: "target.txt",
			},
			{
				ID:          "branch-a",
				Kind:        NodeKindSpawn,
				Arguments:   []string{"upper"},
				Inputs:      []InputRef{{Path: "src/hello.txt", FromSource: true}},
				OutputPaths: []string{"out/a.txt"},
			},
			{
				ID:          "branch-b",
				Kind:        NodeKindSpawn,
				Arguments:   []string{"wrap"},
				Inputs:      []InputRef{{Path: "gen/cfg.txt", FromNode: "write-cfg"}},
				OutputPaths: []string{"out/b.txt"},
			},
			{
				ID:        "merge",
				Kind:      NodeKindSpawn,
				Arguments: []string{"merge"},
				Inputs: []InputRef{
					{Path: "out/a.txt", FromNode: "branch-a"},
					{Path: "out/b.txt", FromNode: "branch-b"},
					{Path: "gen/link", FromNode: "make-link"},
				},
				OutputPaths: []string{"out/final.txt"},
			},
		},
	}

	// Submit via HTTP POST /graphs.
	h := engine.Handler()
	body, _ := json.Marshal(spec)
	req := httptest.NewRequest(http.MethodPost, "/graphs", bytes.NewReader(body))
	req.Header.Set(tenant.MetadataKey, "tok-a")
	rr := httptest.NewRecorder()
	h.ServeHTTP(rr, req)
	if rr.Code != http.StatusAccepted {
		t.Fatalf("POST /graphs = %d: %s", rr.Code, rr.Body.String())
	}

	rec, err := engine.Wait(incomingAuthCtx(ctx, "tok-a"), "tenant-a", "diamond-1")
	if err != nil {
		t.Fatal(err)
	}
	if rec.Status != StatusSucceeded || rec.Mode != ModeDAG {
		t.Fatalf("graph = (%s, %s, err=%q), want (succeeded, dag)", rec.Status, rec.Mode, rec.Error)
	}
	if rec.Summary.Total != 5 || rec.Summary.Succeeded != 5 || rec.Summary.Failed != 0 {
		t.Fatalf("summary = %+v, want 5/5 succeeded", rec.Summary)
	}
	finalArt := rec.Nodes["merge"].Outputs["out/final.txt"]
	finalBytes, err := store.Get(finalArt.Digest.toProto())
	if err != nil {
		t.Fatal(err)
	}
	if string(finalBytes) != "HELLO:[cfg]:symlink:target.txt" {
		t.Errorf("final output = %q, want %q", string(finalBytes), "HELLO:[cfg]:symlink:target.txt")
	}

	// Cross-tenant GET must return 404.
	reqB := httptest.NewRequest(http.MethodGet, "/graphs/diamond-1", nil)
	reqB.Header.Set(tenant.MetadataKey, "tok-b")
	rrB := httptest.NewRecorder()
	h.ServeHTTP(rrB, reqB)
	if rrB.Code != http.StatusNotFound {
		t.Errorf("cross-tenant GET = %d, want 404", rrB.Code)
	}

	// Second identical graph must hit ActionCache on all 3 spawn nodes!
	spec.GraphID = "diamond-2"
	if _, err := engine.Submit(incomingAuthCtx(ctx, "tok-a"), spec); err != nil {
		t.Fatal(err)
	}
	rec2, err := engine.Wait(incomingAuthCtx(ctx, "tok-a"), "tenant-a", "diamond-2")
	if err != nil {
		t.Fatal(err)
	}
	if rec2.Status != StatusSucceeded || rec2.Summary.Cached != 3 {
		t.Errorf("cached rerun = (status=%s, cached=%d), want (succeeded, 3)", rec2.Status, rec2.Summary.Cached)
	}

	if err := webhook.Close(ctx); err != nil {
		t.Fatal(err)
	}
	if len(events) != 2 {
		t.Fatalf("received %d CloudEvents, want 2", len(events))
	}
	ev := <-events
	if got := ev.header.Get("ce-type"); got != EventTypeGraphFinished {
		t.Errorf("ce-type = %q, want %q", got, EventTypeGraphFinished)
	}
	if got := ev.header.Get("ce-outcome"); got != string(StatusSucceeded) {
		t.Errorf("ce-outcome = %q, want succeeded", got)
	}
	var whRec GraphRecord
	if err := json.Unmarshal(ev.body, &whRec); err != nil {
		t.Fatal(err)
	}
	if whRec.BuildMetadata["WORKQUEUE_KEY"] != "https://github.com/org/repo/pull/7" {
		t.Errorf("webhook BuildMetadata = %v", whRec.BuildMetadata)
	}
}

func TestFailFastAndCancel(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	store := blob.NewMemoryStore()
	ac := actioncache.NewMemoryStore()
	reg := tenant.NewRegistry()
	reg.Allow("tok-a", "tenant-a")

	sched := ciexec.New(store, ac, reg, time.Second, nil)
	go sched.Run(ctx)
	engine := NewMemory(store, sched, reg, nil)
	t.Cleanup(func() { _ = engine.Close(context.WithoutCancel(t.Context())) })

	startFakeRunner(ctx, t, sched, store, "tok-a", "tenant-a", "bot-1", "", func(cmd *repb.Command, _ map[string][]byte) (map[string][]byte, int32) {
		if cmd.GetArguments()[0] == "fail" {
			return nil, 2
		}
		return map[string][]byte{"out.txt": []byte("ok")}, 0
	})

	spec := &GraphSpec{
		GraphID:  "fail-fast",
		Instance: "tenant-a",
		Nodes: []NodeSpec{
			{ID: "a", Kind: NodeKindSpawn, Arguments: []string{"fail"}, OutputPaths: []string{"a.txt"}},
			{ID: "b", Kind: NodeKindSpawn, Arguments: []string{"ok"}, DependsOn: []string{"a"}, OutputPaths: []string{"b.txt"}},
		},
	}
	if _, err := engine.Submit(incomingAuthCtx(ctx, "tok-a"), spec); err != nil {
		t.Fatal(err)
	}
	rec, err := engine.Wait(incomingAuthCtx(ctx, "tok-a"), "tenant-a", "fail-fast")
	if err != nil {
		t.Fatal(err)
	}
	if rec.Status != StatusFailed || rec.Nodes["a"].State != NodeFailed || rec.Nodes["b"].State != NodeSkipped {
		t.Fatalf("fail-fast result = (status=%s, a=%s, b=%s), want (failed, failed, skipped)", rec.Status, rec.Nodes["a"].State, rec.Nodes["b"].State)
	}

	// Cancel a queued graph with no runner on its platform.
	cancelSpec := &GraphSpec{
		GraphID:  "cancel-me",
		Instance: "tenant-a",
		Nodes: []NodeSpec{
			{ID: "stuck", Kind: NodeKindSpawn, Arguments: []string{"sleep"}, Platform: map[string]string{"ci-substrate/env": "none"}, OutputPaths: []string{"x"}},
		},
	}
	if _, err := engine.Submit(incomingAuthCtx(ctx, "tok-a"), cancelSpec); err != nil {
		t.Fatal(err)
	}
	h := engine.Handler()
	req := httptest.NewRequest(http.MethodDelete, "/graphs/cancel-me?instance=tenant-a", nil)
	req.Header.Set(tenant.MetadataKey, "tok-a")
	rr := httptest.NewRecorder()
	h.ServeHTTP(rr, req)
	if rr.Code != http.StatusOK {
		t.Fatalf("DELETE /graphs/cancel-me = %d: %s", rr.Code, rr.Body.String())
	}
	var cancelled GraphRecord
	if err := json.Unmarshal(rr.Body.Bytes(), &cancelled); err != nil {
		t.Fatal(err)
	}
	if cancelled.Status != StatusCancelled {
		t.Errorf("cancelled status = %q, want cancelled", cancelled.Status)
	}
}

func TestValidationRejectsCyclesAndTraversal(t *testing.T) {
	cycle := &GraphSpec{
		Instance: "tenant-a",
		Nodes: []NodeSpec{
			{ID: "a", Arguments: []string{"echo"}, DependsOn: []string{"b"}},
			{ID: "b", Arguments: []string{"echo"}, DependsOn: []string{"a"}},
		},
	}
	if err := validateSpec(cycle); err == nil || !strings.Contains(err.Error(), "cycle") {
		t.Errorf("validateSpec(cycle) = %v, want cycle error", err)
	}

	escape := &GraphSpec{
		Instance: "tenant-a",
		Nodes: []NodeSpec{
			{ID: "a", Arguments: []string{"echo"}, OutputPaths: []string{"../escape.txt"}},
		},
	}
	if err := validateSpec(escape); err == nil {
		t.Error("validateSpec(escape) succeeded, want error")
	}
}

// --- aquery proto encoding helpers for tests ---

func aqString(num protowire.Number, s string) []byte {
	var b []byte
	b = protowire.AppendTag(b, num, protowire.BytesType)
	return protowire.AppendString(b, s)
}

func aqVarint(num protowire.Number, v uint64) []byte {
	var b []byte
	b = protowire.AppendTag(b, num, protowire.VarintType)
	return protowire.AppendVarint(b, v)
}

func aqMsg(num protowire.Number, inner []byte) []byte {
	var b []byte
	b = protowire.AppendTag(b, num, protowire.BytesType)
	return protowire.AppendBytes(b, inner)
}

func aqConcat(parts ...[]byte) []byte {
	var out []byte
	for _, p := range parts {
		out = append(out, p...)
	}
	return out
}

func TestAqueryCompileAndExecuteOption1(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	// Build a realistic ActionGraphContainer:
	//   PathFragments: 1="src", 2="in.txt"(parent=1), 3="gen", 4="tmpl.txt"(parent=3), 5="out.txt"(parent=3)
	//   Artifacts: 1=src/in.txt, 2=gen/tmpl.txt, 3=gen/out.txt
	//   DepSetOfFiles: 10={direct=[1,2]}
	//   Action 0: TemplateExpand -> gen/tmpl.txt (content="hi {WHO}", sub {WHO}->world)
	//   Action 1: Spawn ("combine") inputs=depSet 10 -> gen/out.txt
	container := aqConcat(
		aqMsg(8, aqConcat(aqVarint(1, 1), aqString(2, "src"))),
		aqMsg(8, aqConcat(aqVarint(1, 2), aqString(2, "in.txt"), aqVarint(3, 1))),
		aqMsg(8, aqConcat(aqVarint(1, 3), aqString(2, "gen"))),
		aqMsg(8, aqConcat(aqVarint(1, 4), aqString(2, "tmpl.txt"), aqVarint(3, 3))),
		aqMsg(8, aqConcat(aqVarint(1, 5), aqString(2, "out.txt"), aqVarint(3, 3))),
		aqMsg(1, aqConcat(aqVarint(1, 1), aqVarint(2, 2))),
		aqMsg(1, aqConcat(aqVarint(1, 2), aqVarint(2, 4))),
		aqMsg(1, aqConcat(aqVarint(1, 3), aqVarint(2, 5))),
		aqMsg(3, aqConcat(aqVarint(1, 1), aqString(2, "//pkg:demo"))),
		aqMsg(4, aqConcat(aqVarint(1, 10), aqVarint(3, 1), aqVarint(3, 2))),
		aqMsg(2, aqConcat(
			aqVarint(1, 1),
			aqString(4, "TemplateExpand"),
			aqVarint(9, 2),
			aqString(15, "hi {WHO}"),
			aqMsg(16, aqConcat(aqString(1, "{WHO}"), aqString(2, "world"))),
		)),
		aqMsg(2, aqConcat(
			aqVarint(1, 1),
			aqString(4, "Genrule"),
			aqString(6, "combine"),
			aqVarint(8, 10),
			aqVarint(9, 3),
		)),
	)

	store := blob.NewMemoryStore()
	ac := actioncache.NewMemoryStore()
	reg := tenant.NewRegistry()
	reg.Allow("tok-a", "tenant-a")
	sched := ciexec.New(store, ac, reg, time.Second, nil)
	go sched.Run(ctx)
	engine := NewMemory(store, sched, reg, nil)
	t.Cleanup(func() { _ = engine.Close(context.WithoutCancel(t.Context())) })

	srcBytes := []byte("SRC")
	srcDig := digest.FromBytes(srcBytes)
	_ = store.Put(srcDig, srcBytes)
	srcRoot, err := BuildInputRoot(store, map[string]Artifact{"src/in.txt": {Digest: srcDig}})
	if err != nil {
		t.Fatal(err)
	}

	spec, res, err := CompileAqueryOrFallback(container, CompileOptions{
		GraphID:          "aq-opt1",
		Instance:         "tenant-a",
		SourceRootDigest: digestRefFromProto(srcRoot),
	}, FallbackSpec{
		Arguments: []string{"bazel", "test", "//..."},
		Platform:  map[string]string{"ci-substrate/env": "bazel-driver"},
	})
	if err != nil {
		t.Fatal(err)
	}
	if !res.Supported || spec.Fallback != nil || len(spec.Nodes) != 2 {
		t.Fatalf("expected Option 1 DAG with 2 nodes, got supported=%v reasons=%v nodes=%d", res.Supported, res.FallbackReasons, len(spec.Nodes))
	}

	startFakeRunner(ctx, t, sched, store, "tok-a", "tenant-a", "bot-1", "", func(_ *repb.Command, inputs map[string][]byte) (map[string][]byte, int32) {
		joined := append(append([]byte{}, inputs["src/in.txt"]...), '+')
		joined = append(joined, inputs["gen/tmpl.txt"]...)
		return map[string][]byte{"gen/out.txt": joined}, 0
	})

	if _, err := engine.Submit(incomingAuthCtx(ctx, "tok-a"), spec); err != nil {
		t.Fatal(err)
	}
	rec, err := engine.Wait(incomingAuthCtx(ctx, "tok-a"), "tenant-a", "aq-opt1")
	if err != nil {
		t.Fatal(err)
	}
	if rec.Status != StatusSucceeded || rec.Mode != ModeDAG {
		t.Fatalf("aq-opt1 = (%s, %s, err=%q), want (succeeded, dag)", rec.Status, rec.Mode, rec.Error)
	}
	outBytes, err := store.Get(rec.Nodes["action-1"].Outputs["gen/out.txt"].Digest.toProto())
	if err != nil {
		t.Fatal(err)
	}
	if string(outBytes) != "SRC+hi world" {
		t.Errorf("aq-opt1 output = %q, want %q", string(outBytes), "SRC+hi world")
	}
}

func TestAqueryFallsBackToOption2OnTreeArtifactAndInputDiscovery(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	// Container with a TreeArtifact (is_tree_artifact=true) and discovers_inputs=true.
	container := aqConcat(
		aqMsg(8, aqConcat(aqVarint(1, 1), aqString(2, "out_dir"))),
		aqMsg(1, aqConcat(aqVarint(1, 1), aqVarint(2, 1), aqVarint(3, 1))),
		aqMsg(3, aqConcat(aqVarint(1, 1), aqString(2, "//cc:lib"))),
		aqMsg(2, aqConcat(
			aqVarint(1, 1),
			aqString(4, "CppCompile"),
			aqString(6, "gcc"),
			aqVarint(9, 1),
			aqVarint(10, 1), // discovers_inputs = true
		)),
	)

	spec, res, err := CompileAqueryOrFallback(container, CompileOptions{
		GraphID:  "aq-opt2",
		Instance: "tenant-a",
	}, FallbackSpec{
		Arguments: []string{"bazel", "test", "//cc:lib"},
		Platform:  map[string]string{"ci-substrate/env": "bazel-driver"},
	})
	if err != nil {
		t.Fatal(err)
	}
	if res.Supported || spec.Fallback == nil {
		t.Fatalf("expected Option 2 fallback, got supported=%v fallback=%v", res.Supported, spec.Fallback)
	}
	if !strings.Contains(spec.Fallback.Reason, "tree artifact") || !strings.Contains(spec.Fallback.Reason, "dynamic input discovery") {
		t.Errorf("unexpected fallback reason: %q", spec.Fallback.Reason)
	}

	store := blob.NewMemoryStore()
	ac := actioncache.NewMemoryStore()
	reg := tenant.NewRegistry()
	reg.Allow("tok-a", "tenant-a")
	sched := ciexec.New(store, ac, reg, time.Second, nil)
	go sched.Run(ctx)
	engine := NewMemory(store, sched, reg, nil)
	t.Cleanup(func() { _ = engine.Close(context.WithoutCancel(t.Context())) })

	// Runner dedicated to platform key "env=bazel-driver".
	var ranFallback bool
	startFakeRunner(ctx, t, sched, store, "tok-a", "tenant-a", "driver-bot-1", "env=bazel-driver", func(cmd *repb.Command, _ map[string][]byte) (map[string][]byte, int32) {
		ranFallback = strings.Join(cmd.GetArguments(), " ") == "bazel test //cc:lib"
		return nil, 0
	})

	if _, err := engine.Submit(incomingAuthCtx(ctx, "tok-a"), spec); err != nil {
		t.Fatal(err)
	}
	rec, err := engine.Wait(incomingAuthCtx(ctx, "tok-a"), "tenant-a", "aq-opt2")
	if err != nil {
		t.Fatal(err)
	}
	if rec.Status != StatusSucceeded || rec.Mode != ModeFallback || !ranFallback {
		t.Fatalf("aq-opt2 = (status=%s, mode=%s, ran=%v, err=%q)", rec.Status, rec.Mode, ranFallback, rec.Error)
	}
	if rec.FallbackOperation == "" {
		t.Error("expected FallbackOperation to be recorded")
	}

	// Verify unauthorized submit is rejected cleanly.
	_, unauthErr := engine.Submit(incomingAuthCtx(ctx, "bad-tok"), spec)
	if status.Code(unauthErr) != codes.Unauthenticated {
		t.Errorf("unauthenticated Submit = %v, want Unauthenticated", unauthErr)
	}

	// Resubmitting an already-completed graph_id must fail with AlreadyExists.
	_, dupErr := engine.Submit(incomingAuthCtx(ctx, "tok-a"), spec)
	if status.Code(dupErr) != codes.AlreadyExists {
		t.Errorf("duplicate Submit = %v, want AlreadyExists", dupErr)
	}
}

func TestMerkleCollisionAndLocalTagFallback(t *testing.T) {
	store := blob.NewMemoryStore()
	d := digest.FromBytes([]byte("x"))
	_ = store.Put(d, []byte("x"))
	if _, err := BuildInputRoot(store, map[string]Artifact{
		"a":   {Digest: d},
		"a/b": {Digest: d},
	}); err == nil || !strings.Contains(err.Error(), "collision") {
		t.Errorf("BuildInputRoot(collision) = %v, want collision error", err)
	}

	// Action tagged execution_info "no-remote-exec" must fall back to Option 2.
	container := aqConcat(
		aqMsg(8, aqConcat(aqVarint(1, 1), aqString(2, "out.txt"))),
		aqMsg(1, aqConcat(aqVarint(1, 1), aqVarint(2, 1))),
		aqMsg(3, aqConcat(aqVarint(1, 1), aqString(2, "//pkg:local_only"))),
		aqMsg(2, aqConcat(
			aqVarint(1, 1),
			aqString(4, "Genrule"),
			aqString(6, "sh"),
			aqVarint(9, 1),
			aqMsg(11, aqConcat(aqString(1, "no-remote-exec"), aqString(2, ""))),
		)),
	)
	res, err := CompileAquery(container, CompileOptions{Instance: "tenant-a"})
	if err != nil {
		t.Fatal(err)
	}
	if res.Supported || len(res.FallbackReasons) == 0 || !strings.Contains(res.FallbackReasons[0], "no-remote-exec") {
		t.Errorf("CompileAquery(no-remote-exec) = (supported=%v, reasons=%v), want fallback", res.Supported, res.FallbackReasons)
	}
}

func TestAnalysisCacheKeyAndHTTP(t *testing.T) {
	// Key determinism (order-independent targets & flags) and collision resistance.
	k1, err := AnalysisCacheKey(AnalysisKeyInput{
		SourceKey:    "abc123",
		BazelVersion: "7.4.1",
		Targets:      []string{"//b:all", "//a:all", "//a:all"},
		Flags:        []string{"--config=ci", "--compilation_mode=opt"},
	})
	if err != nil {
		t.Fatal(err)
	}
	k2, err := AnalysisCacheKey(AnalysisKeyInput{
		SourceKey:    "abc123",
		BazelVersion: "7.4.1",
		Targets:      []string{"//a:all", "//b:all"},
		Flags:        []string{"--compilation_mode=opt", "--config=ci"},
	})
	if err != nil {
		t.Fatal(err)
	}
	if k1 != k2 {
		t.Fatalf("expected identical keys for reordered targets/flags: %s != %s", k1, k2)
	}

	// Length-prefixing prevents boundary collisions (["a","bc"] vs ["ab","c"]).
	c1, err := AnalysisCacheKey(AnalysisKeyInput{SourceKey: "s", Targets: []string{"//a", "//bc"}})
	if err != nil {
		t.Fatal(err)
	}
	c2, err := AnalysisCacheKey(AnalysisKeyInput{SourceKey: "s", Targets: []string{"//ab", "//c"}})
	if err != nil {
		t.Fatal(err)
	}
	if c1 == c2 {
		t.Fatalf("unexpected collision between distinct target slices: %s", c1)
	}

	// Missing source_key or targets must fail.
	if _, err := AnalysisCacheKey(AnalysisKeyInput{Targets: []string{"//..."}}); err == nil {
		t.Error("expected error for empty SourceKey")
	}
	if _, err := AnalysisCacheKey(AnalysisKeyInput{SourceKey: "sha"}); err == nil {
		t.Error("expected error for empty Targets")
	}

	// Set up Engine with write token (tok-a), read-only AC token (tok-a-ro), and other tenant (tok-b).
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	store := blob.NewMemoryStore()
	ac := actioncache.NewMemoryStore()
	reg := tenant.NewRegistry()
	reg.Allow("tok-a", "tenant-a")
	reg.AllowReadOnlyAC("tok-a-ro", "tenant-a")
	reg.Allow("tok-b", "tenant-b")

	sched := ciexec.New(store, ac, reg, time.Second, nil)
	go sched.Run(ctx)
	engine := NewMemory(store, sched, reg, nil)
	t.Cleanup(func() { _ = engine.Close(context.WithoutCancel(t.Context())) })

	srv := httptest.NewServer(engine.Handler())
	defer srv.Close()

	// Cold GET -> 404.
	req, _ := http.NewRequestWithContext(ctx, http.MethodGet, srv.URL+"/graphs/cache/"+k1+"?instance=tenant-a", nil)
	req.Header.Set(tenant.MetadataKey, "tok-a")
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	_ = resp.Body.Close()
	if resp.StatusCode != http.StatusNotFound {
		t.Fatalf("cold GET status = %d, want 404", resp.StatusCode)
	}

	// Build a valid Option 1 CachedAnalysis from a compiled aquery result.
	in := AnalysisKeyInput{
		SourceKey:    "abc123",
		BazelVersion: "7.4.1",
		Targets:      []string{"//pkg:app"},
		Flags:        []string{"--config=ci"},
	}
	compileRes := &CompileResult{
		Supported: true,
		Graph: &GraphSpec{
			Nodes: []NodeSpec{
				{ID: "write-msg", Kind: NodeKindFileWrite, OutputPaths: []string{"msg.txt"}, FileContent: "cached-dag-ok"},
				{
					ID:          "run-cat",
					Kind:        NodeKindSpawn,
					DependsOn:   []string{"write-msg"},
					Arguments:   []string{"cat", "msg.txt"},
					Inputs:      []InputRef{{Path: "msg.txt", FromNode: "write-msg", OutputPath: "msg.txt"}},
					OutputPaths: []string{"out.txt"},
				},
			},
		},
	}
	entry := CachedAnalysisFromResult(k1, in, compileRes)
	body, _ := json.Marshal(entry)

	// Read-only AC token cannot PUT -> 403.
	req, _ = http.NewRequestWithContext(ctx, http.MethodPut, srv.URL+"/graphs/cache/"+k1+"?instance=tenant-a", bytes.NewReader(body))
	req.Header.Set(tenant.MetadataKey, "tok-a-ro")
	resp, err = http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	_ = resp.Body.Close()
	if resp.StatusCode != http.StatusForbidden {
		t.Fatalf("read-only AC PUT status = %d, want 403", resp.StatusCode)
	}

	// Invalid cyclic DAG PUT -> 400.
	badEntry := &CachedAnalysis{
		Supported: true,
		Nodes: []NodeSpec{
			{ID: "a", Kind: NodeKindSpawn, Arguments: []string{"true"}, DependsOn: []string{"b"}},
			{ID: "b", Kind: NodeKindSpawn, Arguments: []string{"true"}, DependsOn: []string{"a"}},
		},
	}
	badBody, _ := json.Marshal(badEntry)
	req, _ = http.NewRequestWithContext(ctx, http.MethodPut, srv.URL+"/graphs/cache/"+k1+"?instance=tenant-a", bytes.NewReader(badBody))
	req.Header.Set(tenant.MetadataKey, "tok-a")
	resp, err = http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	_ = resp.Body.Close()
	if resp.StatusCode != http.StatusBadRequest {
		t.Fatalf("cyclic DAG PUT status = %d, want 400", resp.StatusCode)
	}

	// Tenant A write token PUT -> 200.
	req, _ = http.NewRequestWithContext(ctx, http.MethodPut, srv.URL+"/graphs/cache/"+k1+"?instance=tenant-a", bytes.NewReader(body))
	req.Header.Set(tenant.MetadataKey, "tok-a")
	resp, err = http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	_ = resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		t.Fatalf("tenant A PUT status = %d, want 200", resp.StatusCode)
	}

	// Tenant B GET -> 404 (tenant isolation).
	req, _ = http.NewRequestWithContext(ctx, http.MethodGet, srv.URL+"/graphs/cache/"+k1, nil)
	req.Header.Set(tenant.MetadataKey, "tok-b")
	resp, err = http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	_ = resp.Body.Close()
	if resp.StatusCode != http.StatusNotFound {
		t.Fatalf("tenant B GET status = %d, want 404", resp.StatusCode)
	}

	// Read-only AC token GET -> 200 and returns the cached DAG.
	req, _ = http.NewRequestWithContext(ctx, http.MethodGet, srv.URL+"/graphs/cache/"+k1+"?instance=tenant-a", nil)
	req.Header.Set(tenant.MetadataKey, "tok-a-ro")
	resp, err = http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	var got CachedAnalysis
	if err := json.NewDecoder(resp.Body).Decode(&got); err != nil {
		_ = resp.Body.Close()
		t.Fatal(err)
	}
	_ = resp.Body.Close()
	if resp.StatusCode != http.StatusOK || !got.Supported || len(got.Nodes) != 2 {
		t.Fatalf("read-only AC GET = (status=%d, supported=%v, nodes=%d)", resp.StatusCode, got.Supported, len(got.Nodes))
	}

	// Materialize the cached analysis into a GraphSpec and execute it on Engine without re-running aquery.
	startFakeRunner(ctx, t, sched, store, "tok-a", "tenant-a", "bot-cache", "", func(_ *repb.Command, files map[string][]byte) (map[string][]byte, int32) {
		return map[string][]byte{"out.txt": append([]byte("echo:"), files["msg.txt"]...)}, 0
	})
	spec, err := got.ToGraphSpec(CompileOptions{GraphID: "from-cache-1", Instance: "tenant-a"}, FallbackSpec{})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := engine.Submit(incomingAuthCtx(ctx, "tok-a"), spec); err != nil {
		t.Fatal(err)
	}
	rec, err := engine.Wait(incomingAuthCtx(ctx, "tok-a"), "tenant-a", "from-cache-1")
	if err != nil {
		t.Fatal(err)
	}
	if rec.Status != StatusSucceeded || rec.Mode != ModeDAG || rec.Summary.Succeeded != 2 {
		t.Fatalf("from-cache-1 = (status=%s, mode=%s, summary=%+v, err=%q)", rec.Status, rec.Mode, rec.Summary, rec.Error)
	}
}

func TestStructureKeyCrossCommitAndGlob(t *testing.T) {
	baseTree := []TreeEntry{
		{Path: "MODULE.bazel", BlobOID: "mod-1"},
		{Path: "foo/BUILD.bazel", BlobOID: "foo-build-1"},
		{Path: "foo/app.js", BlobOID: "foo-app-v1"},
		{Path: "bar/BUILD.bazel", BlobOID: "bar-build-1"},
		{Path: "bar/app.js", BlobOID: "bar-app-v1"},
	}
	kBase, err := StructureKeyFromTree(baseTree, StructureKeyOptions{})
	if err != nil {
		t.Fatal(err)
	}

	// Editing foo/app.js content must NOT change structure_key (cross-commit cache hit).
	editedSource := []TreeEntry{
		{Path: "bar/app.js", BlobOID: "bar-app-v1"},
		{Path: "bar/BUILD.bazel", BlobOID: "bar-build-1"},
		{Path: "foo/app.js", BlobOID: "foo-app-v2-changed"},
		{Path: "foo/BUILD.bazel", BlobOID: "foo-build-1"},
		{Path: "MODULE.bazel", BlobOID: "mod-1"},
	}
	kEditedSource, err := StructureKeyFromTree(editedSource, StructureKeyOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if kBase != kEditedSource {
		t.Fatalf("source-only edit changed structure key: %s != %s", kBase, kEditedSource)
	}

	// Adding a new file (glob impact) MUST change structure_key.
	addedFile := append(append([]TreeEntry(nil), baseTree...), TreeEntry{Path: "foo/new.js", BlobOID: "new-1"})
	kAdded, err := StructureKeyFromTree(addedFile, StructureKeyOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if kAdded == kBase {
		t.Fatal("adding foo/new.js should invalidate structure_key for glob()")
	}

	// Editing foo/BUILD.bazel MUST change structure_key.
	editedBuild := append([]TreeEntry(nil), baseTree...)
	editedBuild[1].BlobOID = "foo-build-2"
	kBuild, err := StructureKeyFromTree(editedBuild, StructureKeyOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if kBuild == kBase {
		t.Fatal("editing foo/BUILD.bazel should invalidate structure_key")
	}

	// Custom IncludePaths (e.g. from buildfiles(deps(...))) hashes that file's OID.
	kCustom1, err := StructureKeyFromTree(baseTree, StructureKeyOptions{IncludePaths: map[string]bool{"foo/app.js": true}})
	if err != nil {
		t.Fatal(err)
	}
	kCustom2, err := StructureKeyFromTree(editedSource, StructureKeyOptions{IncludePaths: map[string]bool{"foo/app.js": true}})
	if err != nil {
		t.Fatal(err)
	}
	if kCustom1 == kCustom2 {
		t.Fatal("IncludePaths file content change should invalidate structure_key")
	}

	// ParseGitLsTree parses `git ls-tree -r` output and ignores non-blobs.
	lsTree := "100644 blob aaa111\tMODULE.bazel\n040000 tree bbb222\tfoo\n100644 blob ccc333\tfoo/app.js\n"
	parsed, err := ParseGitLsTree([]byte(lsTree))
	if err != nil {
		t.Fatal(err)
	}
	if len(parsed) != 2 || parsed[0].Path != "MODULE.bazel" || parsed[1].BlobOID != "ccc333" {
		t.Fatalf("ParseGitLsTree = %+v, want 2 blobs", parsed)
	}
}

func TestMergeCachedAnalyses(t *testing.T) {
	sharedWrite := NodeSpec{
		ID:          "shared-cfg",
		Kind:        NodeKindFileWrite,
		OutputPaths: []string{"cfg.txt"},
		FileContent: "shared",
	}
	subFoo := &CachedAnalysis{
		Supported: true,
		Nodes: []NodeSpec{
			sharedWrite,
			{
				ID:          "build-foo",
				Kind:        NodeKindSpawn,
				DependsOn:   []string{"shared-cfg"},
				Arguments:   []string{"sh", "-c", "cat cfg.txt > foo.out"},
				Inputs:      []InputRef{{Path: "cfg.txt", FromNode: "shared-cfg", OutputPath: "cfg.txt"}},
				OutputPaths: []string{"foo.out"},
			},
		},
	}
	subBar := &CachedAnalysis{
		Supported: true,
		Nodes: []NodeSpec{
			// Same canonical node under a different local ID — must deduplicate and remap!
			{
				ID:          "cfg-copy",
				Kind:        NodeKindFileWrite,
				OutputPaths: []string{"cfg.txt"},
				FileContent: "shared",
			},
			{
				ID:          "build-bar",
				Kind:        NodeKindSpawn,
				DependsOn:   []string{"cfg-copy"},
				Arguments:   []string{"sh", "-c", "cat cfg.txt > bar.out"},
				Inputs:      []InputRef{{Path: "cfg.txt", FromNode: "cfg-copy", OutputPath: "cfg.txt"}},
				OutputPaths: []string{"bar.out"},
			},
		},
	}

	merged, err := MergeCachedAnalyses([]*CachedAnalysis{subFoo, subBar}, CompileOptions{
		GraphID:  "merged-1",
		Instance: "tenant-a",
	}, FallbackSpec{Arguments: []string{"bazel", "test", "//..."}})
	if err != nil {
		t.Fatal(err)
	}
	if merged.Fallback != nil {
		t.Fatalf("expected Option 1 merged DAG, got fallback: %+v", merged.Fallback)
	}
	if len(merged.Nodes) != 3 {
		t.Fatalf("expected 3 deduplicated nodes, got %d: %+v", len(merged.Nodes), merged.Nodes)
	}
	var barNode *NodeSpec
	for i := range merged.Nodes {
		if merged.Nodes[i].ID == "build-bar" {
			barNode = &merged.Nodes[i]
		}
	}
	if barNode == nil || len(barNode.DependsOn) != 1 || barNode.DependsOn[0] != "shared-cfg" || barNode.Inputs[0].FromNode != "shared-cfg" {
		t.Fatalf("build-bar did not remap to shared-cfg: %+v", barNode)
	}

	// If any subgraph is unsupported, MergeCachedAnalyses falls back to Option 2.
	subUnsupported := &CachedAnalysis{Supported: false, FallbackReasons: []string{"tree artifact"}}
	fbSpec, err := MergeCachedAnalyses([]*CachedAnalysis{subFoo, subUnsupported}, CompileOptions{
		GraphID:  "merged-fb",
		Instance: "tenant-a",
	}, FallbackSpec{Arguments: []string{"bazel", "test", "//..."}})
	if err != nil {
		t.Fatal(err)
	}
	if fbSpec.Fallback == nil || !strings.Contains(fbSpec.Fallback.Reason, "tree artifact") {
		t.Fatalf("expected Option 2 fallback with tree artifact reason, got %+v", fbSpec.Fallback)
	}
}
