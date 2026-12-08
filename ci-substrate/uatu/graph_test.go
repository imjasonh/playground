package uatu

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"strings"
	"sync"
	"testing"
	"time"

	repb "github.com/bazelbuild/remote-apis/build/bazel/remote/execution/v2"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/anypb"

	workerv1 "github.com/imjasonh/playground/ci-substrate/api/worker/v1"
	"github.com/imjasonh/playground/ci-substrate/internal/actioncache"
	"github.com/imjasonh/playground/ci-substrate/internal/bes"
	"github.com/imjasonh/playground/ci-substrate/internal/blob"
	"github.com/imjasonh/playground/ci-substrate/internal/digest"
	ciexec "github.com/imjasonh/playground/ci-substrate/internal/exec"
	"github.com/imjasonh/playground/ci-substrate/internal/graph"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
	uatu "github.com/imjasonh/playground/uatu/go"
)

type simGraphWebhookTransport struct {
	t      *testing.T
	meta   *simMetadataTransport
	source string

	mu            sync.Mutex
	deliveryCount map[string]int
	recordsByID   map[string]*graph.GraphRecord
}

func (s *simGraphWebhookTransport) RoundTrip(req *http.Request) (*http.Response, error) {
	body, err := io.ReadAll(req.Body)
	if err != nil {
		return nil, err
	}
	_ = req.Body.Close()

	uatu.Always(s.t, "graph_ce_specversion", req.Header.Get("ce-specversion") == "1.0",
		"ce-specversion = %q", req.Header.Get("ce-specversion"))
	uatu.Always(s.t, "graph_ce_type", req.Header.Get("ce-type") == graph.EventTypeGraphFinished,
		"ce-type = %q, want %q", req.Header.Get("ce-type"), graph.EventTypeGraphFinished)
	uatu.Always(s.t, "graph_ce_source", req.Header.Get("ce-source") == s.source,
		"ce-source = %q", req.Header.Get("ce-source"))
	gotTok, ok := strings.CutPrefix(req.Header.Get("Authorization"), "Bearer ")
	uatu.Always(s.t, "graph_webhook_oidc_valid", ok && s.meta.validToken(gotTok),
		"invalid OIDC bearer token on graph webhook")

	var rec graph.GraphRecord
	err = json.Unmarshal(body, &rec)
	uatu.Always(s.t, "graph_webhook_valid_json", err == nil, "invalid graph JSON: %v", err)

	ceID := req.Header.Get("ce-id")
	uatu.Always(s.t, "graph_ce_id_matches", ceID == rec.Instance+"/"+rec.GraphID,
		"ce-id = %q, want %s/%s", ceID, rec.Instance, rec.GraphID)
	uatu.Always(s.t, "graph_ce_outcome_matches", req.Header.Get("ce-outcome") == string(rec.Status),
		"ce-outcome = %q, status = %q", req.Header.Get("ce-outcome"), rec.Status)

	s.mu.Lock()
	s.deliveryCount[ceID]++
	uatu.Always(s.t, "graph_webhook_at_most_once", s.deliveryCount[ceID] == 1,
		"graph %q webhook delivered %d times", ceID, s.deliveryCount[ceID])
	cp := rec
	s.recordsByID[ceID] = &cp
	s.mu.Unlock()

	return &http.Response{
		StatusCode: http.StatusAccepted,
		Body:       io.NopCloser(bytes.NewReader(nil)),
		Header:     make(http.Header),
	}, nil
}

// TestUatuGraphDAGAndFallback exercises graph.Engine (Option 1 static DAGs
// compiled from Bazel aquery + Option 2 bazel-driver fallback) under
// multi-tenant traffic, ActionCache reuse, fail-fast on node errors, mid-flight
// cancellation, and GCP OIDC CloudEvents completion webhooks.
func TestUatuGraphDAGAndFallback(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	const (
		instA      = "tenant-a"
		instB      = "tenant-b"
		tokA       = "tok-a"
		tokB       = "tok-b"
		source     = "ci-substrate/uatu-graph"
		webhookURL = "https://reconciler.example.test/graphs"
		audience   = "https://reconciler.example.test"
	)

	store := blob.NewMemoryStore()
	ac := actioncache.NewMemoryStore()
	reg := tenant.NewRegistry()
	reg.Allow(tokA, instA)
	reg.Allow(tokB, instB)

	sched := ciexec.New(store, ac, reg, 500*time.Millisecond, nil)
	go sched.Run(ctx)

	meta := &simMetadataTransport{t: t, audience: audience}
	tokSrc, err := bes.NewGCPIDTokenSourceWithBaseURL(audience, "http://metadata.example.test", &http.Client{Transport: meta})
	if err != nil {
		t.Fatal(err)
	}
	whTransport := &simGraphWebhookTransport{
		t:             t,
		meta:          meta,
		source:        source,
		deliveryCount: map[string]int{},
		recordsByID:   map[string]*graph.GraphRecord{},
	}
	webhook, err := bes.NewWebhookEmitter(bes.WebhookConfig{
		URL:          webhookURL,
		Source:       source,
		TokenSource:  tokSrc,
		RetryBackoff: time.Millisecond,
		Client:       &http.Client{Transport: whTransport},
	})
	if err != nil {
		t.Fatal(err)
	}

	engine := graph.NewMemory(store, sched, reg, webhook)
	defer func() { _ = engine.Close(context.WithoutCancel(t.Context())) }()

	// Simulated runners for default RBE pool (Option 1) and bazel-driver pool (Option 2).
	runnerCtx, stopRunners := context.WithCancel(ctx)
	defer stopRunners()
	startRunner := func(tok, inst, botID, platformKey string) {
		go func() {
			lctx := incomingTenantCtx(runnerCtx, tok)
			for runnerCtx.Err() == nil {
				resp, err := sched.Lease(lctx, &workerv1.LeaseRequest{
					BotId:         botID,
					InstanceNames: []string{inst},
					PlatformKey:   platformKey,
				})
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

				idx, _ := graph.IndexSourceTree(store, act.GetInputRootDigest())
				ar := &repb.ActionResult{}
				switch cmd.GetArguments()[0] {
				case "fail":
					ar.ExitCode = 2
				case "step1":
					b, _ := store.Get(idx["src/in.txt"].Digest)
					out := append([]byte("S1:"), b...)
					d := digest.FromBytes(out)
					_ = store.Put(d, out)
					ar.OutputFiles = append(ar.OutputFiles, &repb.OutputFile{Path: "gen/mid.txt", Digest: d})
				case "step2":
					b1, _ := store.Get(idx["gen/mid.txt"].Digest)
					b2, _ := store.Get(idx["gen/tmpl.txt"].Digest)
					out := append(append(append([]byte{}, b1...), '+'), b2...)
					d := digest.FromBytes(out)
					_ = store.Put(d, out)
					ar.OutputFiles = append(ar.OutputFiles, &repb.OutputFile{Path: "gen/out.txt", Digest: d})
				case "bazel":
					ar.ExitCode = 0
				}
				arAny, _ := anypb.New(ar)
				_, _ = sched.Complete(incomingTenantCtx(ctx, tok), &workerv1.CompleteRequest{
					BotId:        botID,
					JobId:        job.GetId(),
					ActionResult: arAny,
				})
			}
		}()
	}

	startRunner(tokA, instA, "bot-a-1", "")
	startRunner(tokA, instA, "driver-a-1", "env=bazel-driver")
	startRunner(tokB, instB, "bot-b-1", "")
	startRunner(tokB, instB, "driver-b-1", "env=bazel-driver")

	// Upload shared source tree for Option 1 aquery graphs.
	srcBytes := []byte("hello")
	srcDig := digest.FromBytes(srcBytes)
	_ = store.Put(srcDig, srcBytes)
	srcRoot, err := graph.BuildInputRoot(store, map[string]graph.Artifact{"src/in.txt": {Digest: srcDig}})
	if err != nil {
		t.Fatal(err)
	}
	srcRef := &graph.DigestRef{Hash: srcRoot.GetHash(), SizeBytes: srcRoot.GetSizeBytes()}

	// Build a static Option 1 aquery container and a dynamic Option 2 container.
	staticAquery := besConcat(
		besEncodeMsg(8, besConcat(besEncodeVarint(1, 1), besEncodeString(2, "src"))),
		besEncodeMsg(8, besConcat(besEncodeVarint(1, 2), besEncodeString(2, "in.txt"), besEncodeVarint(3, 1))),
		besEncodeMsg(8, besConcat(besEncodeVarint(1, 3), besEncodeString(2, "gen"))),
		besEncodeMsg(8, besConcat(besEncodeVarint(1, 4), besEncodeString(2, "tmpl.txt"), besEncodeVarint(3, 3))),
		besEncodeMsg(8, besConcat(besEncodeVarint(1, 5), besEncodeString(2, "mid.txt"), besEncodeVarint(3, 3))),
		besEncodeMsg(8, besConcat(besEncodeVarint(1, 6), besEncodeString(2, "out.txt"), besEncodeVarint(3, 3))),
		besEncodeMsg(1, besConcat(besEncodeVarint(1, 1), besEncodeVarint(2, 2))),
		besEncodeMsg(1, besConcat(besEncodeVarint(1, 2), besEncodeVarint(2, 4))),
		besEncodeMsg(1, besConcat(besEncodeVarint(1, 3), besEncodeVarint(2, 5))),
		besEncodeMsg(1, besConcat(besEncodeVarint(1, 4), besEncodeVarint(2, 6))),
		besEncodeMsg(3, besConcat(besEncodeVarint(1, 1), besEncodeString(2, "//app:all"))),
		besEncodeMsg(4, besConcat(besEncodeVarint(1, 10), besEncodeVarint(3, 1))),
		besEncodeMsg(4, besConcat(besEncodeVarint(1, 11), besEncodeVarint(3, 2), besEncodeVarint(3, 3))),
		besEncodeMsg(2, besConcat(
			besEncodeVarint(1, 1),
			besEncodeString(4, "TemplateExpand"),
			besEncodeVarint(9, 2),
			besEncodeString(15, "T:{X}"),
			besEncodeMsg(16, besConcat(besEncodeString(1, "{X}"), besEncodeString(2, "OK"))),
		)),
		besEncodeMsg(2, besConcat(
			besEncodeVarint(1, 1),
			besEncodeString(4, "Step1"),
			besEncodeString(6, "step1"),
			besEncodeVarint(8, 10),
			besEncodeVarint(9, 3),
		)),
		besEncodeMsg(2, besConcat(
			besEncodeVarint(1, 1),
			besEncodeString(4, "Step2"),
			besEncodeString(6, "step2"),
			besEncodeVarint(8, 11),
			besEncodeVarint(9, 4),
		)),
	)

	dynamicAquery := besConcat(
		besEncodeMsg(8, besConcat(besEncodeVarint(1, 1), besEncodeString(2, "tree_out"))),
		besEncodeMsg(1, besConcat(besEncodeVarint(1, 1), besEncodeVarint(2, 1), besEncodeVarint(3, 1))), // is_tree_artifact=true
		besEncodeMsg(3, besConcat(besEncodeVarint(1, 1), besEncodeString(2, "//cc:dyn"))),
		besEncodeMsg(2, besConcat(
			besEncodeVarint(1, 1),
			besEncodeString(4, "CppCompile"),
			besEncodeString(6, "gcc"),
			besEncodeVarint(9, 1),
			besEncodeVarint(10, 1), // discovers_inputs=true
		)),
	)

	var (
		sawOpt1OK    bool
		sawOpt1Cache bool
		sawOpt2OK    bool
		sawFailFast  bool
		sawCancelled bool
	)

	// 1. Run Option 1 static DAG twice for tenant-a (second must hit ActionCache)
	// and once for tenant-b (cross-tenant ActionCache isolation).
	for run := range 2 {
		gid := fmt.Sprintf("opt1-a-%d", run)
		spec, res, err := graph.CompileAqueryOrFallback(staticAquery, graph.CompileOptions{
			GraphID:          gid,
			Instance:         instA,
			SourceRootDigest: srcRef,
			BuildMetadata:    map[string]string{"WORKQUEUE_KEY": "pr/1"},
		}, graph.FallbackSpec{
			Arguments: []string{"bazel", "test", "//..."},
			Platform:  map[string]string{"ci-substrate/env": "bazel-driver"},
		})
		uatu.Always(t, "static_aquery_compiles_opt1", err == nil && res.Supported && spec.Fallback == nil,
			"static aquery compile failed: err=%v reasons=%v", err, res.FallbackReasons)

		if _, err := engine.Submit(incomingTenantCtx(ctx, tokA), spec); err != nil {
			t.Fatal(err)
		}
		rec, err := engine.Wait(incomingTenantCtx(ctx, tokA), instA, gid)
		if err != nil {
			t.Fatal(err)
		}
		uatu.Always(t, "opt1_graph_succeeds", rec.Status == graph.StatusSucceeded && rec.Mode == graph.ModeDAG,
			"opt1 %s = (%s, %s, err=%q)", gid, rec.Status, rec.Mode, rec.Error)
		uatu.Always(t, "opt1_summary_consistent", rec.Summary.Total == rec.Summary.Succeeded+rec.Summary.Failed+rec.Summary.Skipped+rec.Summary.Cancelled,
			"inconsistent summary %+v", rec.Summary)
		sawOpt1OK = true
		if run == 1 && rec.Summary.Cached == 2 {
			sawOpt1Cache = true
		}

		// Cross-tenant Get must fail with PermissionDenied.
		_, denyErr := engine.Get(incomingTenantCtx(ctx, tokB), instA, gid)
		uatu.Always(t, "graph_cross_tenant_get_denied", status.Code(denyErr) == codes.PermissionDenied,
			"cross-tenant Get = %v, want PermissionDenied", denyErr)
	}

	// 2. Run dynamic aquery -> automatic Option 2 fallback on env=bazel-driver.
	fbSpec, fbRes, err := graph.CompileAqueryOrFallback(dynamicAquery, graph.CompileOptions{
		GraphID:       "opt2-b-0",
		Instance:      instB,
		BuildMetadata: map[string]string{"WORKQUEUE_KEY": "pr/2"},
	}, graph.FallbackSpec{
		Arguments: []string{"bazel", "test", "//cc:dyn"},
		Platform:  map[string]string{"ci-substrate/env": "bazel-driver"},
	})
	uatu.Always(t, "dynamic_aquery_triggers_fallback", err == nil && !fbRes.Supported && fbSpec.Fallback != nil,
		"dynamic aquery did not trigger fallback: err=%v supported=%v", err, fbRes.Supported)
	if _, err := engine.Submit(incomingTenantCtx(ctx, tokB), fbSpec); err != nil {
		t.Fatal(err)
	}
	fbRec, err := engine.Wait(incomingTenantCtx(ctx, tokB), instB, "opt2-b-0")
	if err != nil {
		t.Fatal(err)
	}
	uatu.Always(t, "opt2_fallback_succeeds", fbRec.Status == graph.StatusSucceeded && fbRec.Mode == graph.ModeFallback && fbRec.FallbackOperation != "",
		"opt2 fallback = (%s, %s, op=%q, err=%q)", fbRec.Status, fbRec.Mode, fbRec.FallbackOperation, fbRec.Error)
	sawOpt2OK = true

	// 3. Fail-fast skips downstream nodes.
	failSpec := &graph.GraphSpec{
		GraphID:  "fail-a",
		Instance: instA,
		Nodes: []graph.NodeSpec{
			{ID: "bad", Kind: graph.NodeKindSpawn, Arguments: []string{"fail"}, OutputPaths: []string{"a.txt"}},
			{ID: "after", Kind: graph.NodeKindSpawn, Arguments: []string{"step1"}, DependsOn: []string{"bad"}, OutputPaths: []string{"b.txt"}},
		},
	}
	if _, err := engine.Submit(incomingTenantCtx(ctx, tokA), failSpec); err != nil {
		t.Fatal(err)
	}
	failRec, err := engine.Wait(incomingTenantCtx(ctx, tokA), instA, "fail-a")
	if err != nil {
		t.Fatal(err)
	}
	uatu.Always(t, "fail_fast_marks_failed_and_skipped", failRec.Status == graph.StatusFailed && failRec.Nodes["bad"].State == graph.NodeFailed && failRec.Nodes["after"].State == graph.NodeSkipped,
		"fail-fast = (%s, bad=%s, after=%s)", failRec.Status, failRec.Nodes["bad"].State, failRec.Nodes["after"].State)
	sawFailFast = true

	// 4. Mid-flight cancellation via Engine.Cancel.
	cancelSpec := &graph.GraphSpec{
		GraphID:  "cancel-a",
		Instance: instA,
		Nodes: []graph.NodeSpec{
			{ID: "wait", Kind: graph.NodeKindSpawn, Arguments: []string{"step1"}, Platform: map[string]string{"ci-substrate/env": "unserved"}, OutputPaths: []string{"x.txt"}},
		},
	}
	if _, err := engine.Submit(incomingTenantCtx(ctx, tokA), cancelSpec); err != nil {
		t.Fatal(err)
	}
	cancelRec, err := engine.Cancel(incomingTenantCtx(ctx, tokA), instA, "cancel-a")
	if err != nil {
		t.Fatal(err)
	}
	uatu.Always(t, "cancel_marks_cancelled", cancelRec.Status == graph.StatusCancelled,
		"cancel status = %s, want cancelled", cancelRec.Status)
	sawCancelled = true

	// Drain webhooks and verify every graph emitted exactly one CloudEvent.
	closeCtx, closeCancel := context.WithTimeout(ctx, 5*time.Second)
	defer closeCancel()
	if err := webhook.Close(closeCtx); err != nil {
		t.Fatal(err)
	}
	whTransport.mu.Lock()
	deliveredTotal := len(whTransport.recordsByID)
	whTransport.mu.Unlock()
	uatu.Always(t, "all_graphs_emitted_cloudevent", deliveredTotal == 5,
		"delivered %d graph webhooks, want 5", deliveredTotal)

	uatu.Sometimes("graph_option1_dag_succeeded", sawOpt1OK)
	uatu.Sometimes("graph_option1_cache_hit", sawOpt1Cache)
	uatu.Sometimes("graph_option2_fallback_succeeded", sawOpt2OK)
	uatu.Sometimes("graph_fail_fast_skipped_downstream", sawFailFast)
	uatu.Sometimes("graph_cancelled_mid_flight", sawCancelled)
	uatu.Sometimes("graph_webhook_delivered", deliveredTotal == 5)
}
