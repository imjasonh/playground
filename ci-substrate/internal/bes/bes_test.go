package bes

import (
	"context"
	"encoding/base64"
	"encoding/json"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"sync/atomic"
	"testing"
	"time"

	buildpb "google.golang.org/genproto/googleapis/devtools/build/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
	"google.golang.org/grpc/test/bufconn"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/types/known/anypb"

	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
)

func encodeString(num protowire.Number, s string) []byte {
	var b []byte
	b = protowire.AppendTag(b, num, protowire.BytesType)
	return protowire.AppendString(b, s)
}

func encodeVarint(num protowire.Number, v uint64) []byte {
	var b []byte
	b = protowire.AppendTag(b, num, protowire.VarintType)
	return protowire.AppendVarint(b, v)
}

func encodeMsg(num protowire.Number, inner []byte) []byte {
	var b []byte
	b = protowire.AppendTag(b, num, protowire.BytesType)
	return protowire.AppendBytes(b, inner)
}

func concat(parts ...[]byte) []byte {
	var out []byte
	for _, p := range parts {
		out = append(out, p...)
	}
	return out
}

func TestBESStreamMetricsProfileCoverageAndIsolation(t *testing.T) {
	reg := tenant.NewRegistry()
	reg.Allow("tok-a", "tenant-a")
	reg.Allow("tok-b", "tenant-b")

	srv, err := New(t.TempDir(), reg, nil)
	if err != nil {
		t.Fatal(err)
	}
	lis := bufconn.Listen(1 << 20)
	gs := grpc.NewServer()
	buildpb.RegisterPublishBuildEventServer(gs, srv)
	go func() { _ = gs.Serve(lis) }()
	t.Cleanup(func() {
		gs.Stop()
		lis.Close()
	})
	conn, err := grpc.NewClient("passthrough:///bufnet",
		grpc.WithContextDialer(func(ctx context.Context, _ string) (net.Conn, error) {
			return lis.DialContext(ctx)
		}),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { conn.Close() })
	client := buildpb.NewPublishBuildEventClient(conn)

	ctxA := tenant.Outgoing(t.Context(), "tok-a")
	ctxB := tenant.Outgoing(t.Context(), "tok-b")
	invID := "inv-12345"
	sid := &buildpb.StreamId{
		BuildId:      "build-1",
		InvocationId: invID,
		Component:    buildpb.StreamId_TOOL,
	}

	// Cross-tenant lifecycle event must be denied.
	if _, err := client.PublishLifecycleEvent(ctxB, &buildpb.PublishLifecycleEventRequest{
		ProjectId: "tenant-a",
		BuildEvent: &buildpb.OrderedBuildEvent{
			StreamId:       sid,
			SequenceNumber: 1,
		},
	}); status.Code(err) != codes.PermissionDenied {
		t.Fatalf("cross-tenant PublishLifecycleEvent = %v, want PermissionDenied", err)
	}

	// BuildStarted
	startedPayload := encodeMsg(5, concat(
		encodeString(1, invID),
		encodeString(3, "8.4.2"),
		encodeString(5, "coverage"),
		encodeString(7, "/workspace"),
	))
	// TestResult with coverage.dat output
	testPayload := concat(
		encodeMsg(1, encodeMsg(8, encodeString(1, "//pkg:foo_test"))),
		encodeMsg(10, concat(
			encodeVarint(5, 1), // PASSED
			encodeMsg(2, concat(
				encodeString(1, "test.log"),
				encodeString(2, "bytestream://cas/tenant-a/blobs/aaa/10"),
			)),
			encodeMsg(2, concat(
				encodeString(1, "coverage.dat"),
				encodeString(2, "bytestream://cas/tenant-a/blobs/bbb/200"),
				encodeString(5, "bbb"),
				encodeVarint(6, 200),
			)),
		)),
	)
	// BuildToolLogs with JSON trace profile
	logsPayload := encodeMsg(23, encodeMsg(1, concat(
		encodeString(1, "command.profile.gz"),
		encodeString(2, "bytestream://cas/tenant-a/blobs/ccc/5000"),
		encodeString(5, "ccc"),
		encodeVarint(6, 5000),
	)))
	// BuildMetrics
	metricsPayload := encodeMsg(24, concat(
		encodeMsg(1, concat(encodeVarint(1, 42), encodeVarint(2, 12), encodeVarint(5, 8))),
		encodeMsg(2, concat(encodeVarint(1, 100<<20), encodeVarint(2, 250<<20))),
		encodeMsg(3, encodeVarint(2, 15)),
		encodeMsg(4, encodeVarint(1, 4)),
		encodeMsg(5, concat(encodeVarint(1, 4500), encodeVarint(2, 12000), encodeVarint(3, 1500), encodeVarint(4, 10000))),
		encodeMsg(6, concat(encodeVarint(11, 1), encodeVarint(12, 1), encodeString(13, "srv-1"))),
		encodeMsg(10, encodeMsg(1, concat(encodeVarint(1, 1024), encodeVarint(2, 2048)))),
	))
	// BuildFinished
	finishedPayload := concat(
		encodeMsg(14, encodeMsg(3, concat(encodeString(1, "SUCCESS"), encodeVarint(2, 0)))),
		encodeVarint(20, 1),
	)

	stream, err := client.PublishBuildToolEventStream(ctxA)
	if err != nil {
		t.Fatal(err)
	}
	payloads := [][]byte{startedPayload, testPayload, logsPayload, metricsPayload, finishedPayload}
	for i, p := range payloads {
		seq := int64(i + 1)
		if err := stream.Send(&buildpb.PublishBuildToolEventStreamRequest{
			ProjectId: "tenant-a",
			OrderedBuildEvent: &buildpb.OrderedBuildEvent{
				StreamId:       sid,
				SequenceNumber: seq,
				Event: &buildpb.BuildEvent{
					Event: &buildpb.BuildEvent_BazelEvent{
						BazelEvent: &anypb.Any{
							TypeUrl: "type.googleapis.com/build_event_stream.BuildEvent",
							Value:   p,
						},
					},
				},
			},
		}); err != nil {
			t.Fatalf("Send seq %d: %v", seq, err)
		}
		ack, err := stream.Recv()
		if err != nil {
			t.Fatalf("Recv ack %d: %v", seq, err)
		}
		if ack.GetSequenceNumber() != seq {
			t.Errorf("ack seq = %d, want %d", ack.GetSequenceNumber(), seq)
		}
	}
	if err := stream.CloseSend(); err != nil {
		t.Fatal(err)
	}
	if _, err := stream.Recv(); err == nil {
		t.Fatal("expected EOF after CloseSend")
	}
	// Bazel sends InvocationAttemptFinished and BuildFinished after the tool
	// event stream closes; verify they do not overwrite the recorded events.
	if _, err := client.PublishLifecycleEvent(ctxA, &buildpb.PublishLifecycleEventRequest{
		ProjectId: "tenant-a",
		BuildEvent: &buildpb.OrderedBuildEvent{
			StreamId:       &buildpb.StreamId{BuildId: "build-1", InvocationId: invID, Component: buildpb.StreamId_CONTROLLER},
			SequenceNumber: 2,
			Event:          &buildpb.BuildEvent{Event: &buildpb.BuildEvent_InvocationAttemptFinished_{InvocationAttemptFinished: &buildpb.BuildEvent_InvocationAttemptFinished{}}},
		},
	}); err != nil {
		t.Fatalf("PublishLifecycleEvent(InvocationAttemptFinished): %v", err)
	}
	if _, err := client.PublishLifecycleEvent(ctxA, &buildpb.PublishLifecycleEventRequest{
		ProjectId: "tenant-a",
		BuildEvent: &buildpb.OrderedBuildEvent{
			StreamId:       &buildpb.StreamId{BuildId: "build-1", Component: buildpb.StreamId_CONTROLLER},
			SequenceNumber: 2,
			Event:          &buildpb.BuildEvent{Event: &buildpb.BuildEvent_BuildFinished_{BuildFinished: &buildpb.BuildEvent_BuildFinished{}}},
		},
	}); err != nil {
		t.Fatalf("PublishLifecycleEvent(BuildFinished): %v", err)
	}

	// Verify persisted record via HTTP handler with tenant isolation.
	h := srv.Handler()
	reqB := httptest.NewRequest(http.MethodGet, "/invocations/"+invID, nil)
	reqB.Header.Set(tenant.MetadataKey, "tok-b")
	rrB := httptest.NewRecorder()
	h.ServeHTTP(rrB, reqB)
	if rrB.Code != http.StatusNotFound {
		t.Errorf("tenant B GET status = %d, want 404", rrB.Code)
	}

	reqA := httptest.NewRequest(http.MethodGet, "/invocations/"+invID, nil)
	reqA.Header.Set(tenant.MetadataKey, "tok-a")
	rrA := httptest.NewRecorder()
	h.ServeHTTP(rrA, reqA)
	if rrA.Code != http.StatusOK {
		t.Fatalf("tenant A GET status = %d, body = %s", rrA.Code, rrA.Body.String())
	}
	var got InvocationRecord
	if err := json.Unmarshal(rrA.Body.Bytes(), &got); err != nil {
		t.Fatal(err)
	}
	if got.Command != "coverage" || got.BuildToolVersion != "8.4.2" {
		t.Errorf("command/version = (%q, %q), want (coverage, 8.4.2)", got.Command, got.BuildToolVersion)
	}
	if got.Success == nil || !*got.Success || got.ExitCode == nil || *got.ExitCode != 0 {
		t.Errorf("finished state = (success=%v, exit=%v), want (true, 0)", got.Success, got.ExitCode)
	}
	if got.Metrics == nil || got.Metrics.ActionsExecuted != 12 || got.Metrics.WallTimeMs != 12000 || got.Metrics.PeakPostGCHeapSize != 250<<20 {
		t.Errorf("unexpected build_metrics: %+v", got.Metrics)
	}
	if len(got.Profiles) != 1 || got.Profiles[0].Name != "command.profile.gz" {
		t.Errorf("profiles = %+v, want command.profile.gz", got.Profiles)
	}
	if len(got.CoverageFiles) != 1 || got.CoverageFiles[0].Name != "coverage.dat" {
		t.Errorf("coverage_files = %+v, want coverage.dat", got.CoverageFiles)
	}
	if len(got.Tests) != 1 || got.Tests[0].Label != "//pkg:foo_test" || got.Tests[0].Status != "PASSED" {
		t.Errorf("tests = %+v, want PASSED //pkg:foo_test", got.Tests)
	}
}

func TestDecodeMalformedBuildFinished(t *testing.T) {
	// Field 3 (ExitCode) containing a truncated string (field 1, declared len 50,
	// only 2 bytes present) and a truncated varint (field 2, continuation bit set).
	// Previously caused an infinite loop in decodeBuildFinished.
	badExit := encodeString(1, "ab")
	badExit[1] = 50 // corrupt declared length
	ev := encodeMsg(14, encodeMsg(3, badExit))
	parsed := decodeBazelEvent(ev)
	if parsed.finished == nil || !parsed.finished.HasExitCode {
		t.Errorf("expected finished event with HasExitCode, got %+v", parsed.finished)
	}

	// Truncated varint inside ExitCode.code (field 2).
	var badVarint []byte
	badVarint = protowire.AppendTag(badVarint, 2, protowire.VarintType)
	badVarint = append(badVarint, 0x80)
	_ = decodeBazelEvent(encodeMsg(14, encodeMsg(3, badVarint)))

	// Malformed BuildMetadata map entry (truncated string length).
	badMeta := encodeString(1, "ab")
	badMeta[1] = 50
	_ = decodeBazelEvent(encodeMsg(26, encodeMsg(1, badMeta)))
}

func makeTestJWT(exp time.Time, sub string) string {
	hdr := base64.RawURLEncoding.EncodeToString([]byte(`{"alg":"RS256","typ":"JWT"}`))
	payloadBytes, _ := json.Marshal(map[string]any{"sub": sub, "exp": exp.Unix()})
	payload := base64.RawURLEncoding.EncodeToString(payloadBytes)
	return hdr + "." + payload + ".sig"
}

func TestBESWebhookCloudEventAndBuildMetadata(t *testing.T) {
	type received struct {
		header http.Header
		body   []byte
	}
	events := make(chan received, 4)
	whSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		defer r.Body.Close()
		var body []byte
		buf := make([]byte, 4096)
		for {
			n, err := r.Body.Read(buf)
			if n > 0 {
				body = append(body, buf[:n]...)
			}
			if err != nil {
				break
			}
		}
		events <- received{header: r.Header.Clone(), body: body}
		w.WriteHeader(http.StatusAccepted)
	}))
	t.Cleanup(whSrv.Close)

	wantTok := makeTestJWT(time.Now().Add(time.Hour), "cas@project.iam.gserviceaccount.com")
	var metaCalls atomic.Int32
	metaSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		metaCalls.Add(1)
		if r.Header.Get("Metadata-Flavor") != "Google" {
			w.WriteHeader(http.StatusForbidden)
			return
		}
		if r.URL.Query().Get("audience") != whSrv.URL {
			w.WriteHeader(http.StatusBadRequest)
			return
		}
		_, _ = w.Write([]byte(wantTok))
	}))
	t.Cleanup(metaSrv.Close)

	tokSrc, err := NewGCPIDTokenSourceWithBaseURL(whSrv.URL, metaSrv.URL, metaSrv.Client())
	if err != nil {
		t.Fatal(err)
	}

	emitter, err := NewWebhookEmitter(WebhookConfig{
		URL:          whSrv.URL,
		Source:       "ci-substrate/test-cas",
		TokenSource:  tokSrc,
		RetryBackoff: 5 * time.Millisecond,
	})
	if err != nil {
		t.Fatal(err)
	}

	reg := tenant.NewRegistry()
	reg.Allow("tok-a", "tenant-a")
	srv, err := New(t.TempDir(), reg, nil)
	if err != nil {
		t.Fatal(err)
	}
	srv.SetWebhook(emitter)

	lis := bufconn.Listen(1 << 20)
	gs := grpc.NewServer()
	buildpb.RegisterPublishBuildEventServer(gs, srv)
	go func() { _ = gs.Serve(lis) }()
	t.Cleanup(func() {
		gs.Stop()
		lis.Close()
	})
	conn, err := grpc.NewClient("passthrough:///bufnet",
		grpc.WithContextDialer(func(ctx context.Context, _ string) (net.Conn, error) {
			return lis.DialContext(ctx)
		}),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { conn.Close() })
	client := buildpb.NewPublishBuildEventClient(conn)

	ctxA := tenant.Outgoing(t.Context(), "tok-a")
	invID := "inv-webhook-1"
	sid := &buildpb.StreamId{BuildId: "build-wh", InvocationId: invID, Component: buildpb.StreamId_TOOL}

	startedPayload := encodeMsg(5, concat(
		encodeString(1, invID),
		encodeString(3, "8.4.2"),
		encodeString(5, "test"),
	))
	metadataPayload := encodeMsg(26, concat(
		encodeMsg(1, concat(encodeString(1, "WORKQUEUE_KEY"), encodeString(2, "https://github.com/org/repo/pull/42"))),
		encodeMsg(1, concat(encodeString(1, "GITHUB_SHA"), encodeString(2, "deadbeef"))),
	))
	finishedPayload := concat(
		encodeMsg(14, encodeMsg(3, concat(encodeString(1, "TESTS_FAILED"), encodeVarint(2, 3)))),
		encodeVarint(20, 1),
	)

	stream, err := client.PublishBuildToolEventStream(ctxA)
	if err != nil {
		t.Fatal(err)
	}
	for i, p := range [][]byte{startedPayload, metadataPayload, finishedPayload} {
		if err := stream.Send(&buildpb.PublishBuildToolEventStreamRequest{
			ProjectId: "tenant-a",
			OrderedBuildEvent: &buildpb.OrderedBuildEvent{
				StreamId:       sid,
				SequenceNumber: int64(i + 1),
				Event: &buildpb.BuildEvent{
					Event: &buildpb.BuildEvent_BazelEvent{
						BazelEvent: &anypb.Any{
							TypeUrl: "type.googleapis.com/build_event_stream.BuildEvent",
							Value:   p,
						},
					},
				},
			},
		}); err != nil {
			t.Fatal(err)
		}
		if _, err := stream.Recv(); err != nil {
			t.Fatal(err)
		}
	}
	if err := stream.CloseSend(); err != nil {
		t.Fatal(err)
	}
	_, _ = stream.Recv()

	// Trailing lifecycle event must not trigger a duplicate webhook.
	if _, err := client.PublishLifecycleEvent(ctxA, &buildpb.PublishLifecycleEventRequest{
		ProjectId: "tenant-a",
		BuildEvent: &buildpb.OrderedBuildEvent{
			StreamId:       &buildpb.StreamId{BuildId: "build-wh", InvocationId: invID, Component: buildpb.StreamId_CONTROLLER},
			SequenceNumber: 2,
			Event:          &buildpb.BuildEvent{Event: &buildpb.BuildEvent_InvocationAttemptFinished_{InvocationAttemptFinished: &buildpb.BuildEvent_InvocationAttemptFinished{}}},
		},
	}); err != nil {
		t.Fatal(err)
	}

	if err := emitter.Close(t.Context()); err != nil {
		t.Fatalf("emitter.Close: %v", err)
	}

	if len(events) != 1 {
		t.Fatalf("received %d webhook events, want 1", len(events))
	}
	if metaCalls.Load() != 1 {
		t.Errorf("metadata server calls = %d, want 1", metaCalls.Load())
	}
	ev := <-events
	if got := ev.header.Get("Content-Type"); got != "application/json" {
		t.Errorf("Content-Type = %q, want application/json", got)
	}
	if got := ev.header.Get("ce-specversion"); got != "1.0" {
		t.Errorf("ce-specversion = %q, want 1.0", got)
	}
	if got := ev.header.Get("ce-type"); got != EventTypeInvocationFinished {
		t.Errorf("ce-type = %q, want %q", got, EventTypeInvocationFinished)
	}
	if got := ev.header.Get("ce-source"); got != "ci-substrate/test-cas" {
		t.Errorf("ce-source = %q, want ci-substrate/test-cas", got)
	}
	if got := ev.header.Get("ce-id"); got != "tenant-a/"+invID {
		t.Errorf("ce-id = %q, want %q", got, "tenant-a/"+invID)
	}
	if got := ev.header.Get("ce-subject"); got != invID {
		t.Errorf("ce-subject = %q, want %q", got, invID)
	}
	if got := ev.header.Get("ce-instance"); got != "tenant-a" {
		t.Errorf("ce-instance = %q, want tenant-a", got)
	}
	if got := ev.header.Get("ce-outcome"); got != "failed" {
		t.Errorf("ce-outcome = %q, want failed", got)
	}
	if got := ev.header.Get("ce-time"); got == "" {
		t.Error("ce-time is empty")
	}
	if got := ev.header.Get("Authorization"); got != "Bearer "+wantTok {
		t.Errorf("Authorization = %q, want Bearer %q", got, wantTok)
	}

	var rec InvocationRecord
	if err := json.Unmarshal(ev.body, &rec); err != nil {
		t.Fatal(err)
	}
	if rec.InvocationID != invID || rec.Instance != "tenant-a" {
		t.Errorf("rec identity = (%q, %q), want (%q, tenant-a)", rec.InvocationID, rec.Instance, invID)
	}
	if rec.Success == nil || *rec.Success || rec.ExitCode == nil || *rec.ExitCode != 3 {
		t.Errorf("rec exit = (success=%v, code=%v), want (false, 3)", rec.Success, rec.ExitCode)
	}
	if rec.BuildMetadata["WORKQUEUE_KEY"] != "https://github.com/org/repo/pull/42" || rec.BuildMetadata["GITHUB_SHA"] != "deadbeef" {
		t.Errorf("rec.BuildMetadata = %v, want WORKQUEUE_KEY and GITHUB_SHA", rec.BuildMetadata)
	}
}

func TestWebhookRetryAndNoRetryOnClientError(t *testing.T) {
	var attempts atomic.Int32
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
		if attempts.Add(1) < 3 {
			w.WriteHeader(http.StatusServiceUnavailable)
			return
		}
		w.WriteHeader(http.StatusOK)
	}))
	t.Cleanup(srv.Close)

	emitter, err := NewWebhookEmitter(WebhookConfig{
		URL:          srv.URL,
		MaxAttempts:  3,
		RetryBackoff: time.Millisecond,
	})
	if err != nil {
		t.Fatal(err)
	}
	ok := true
	emitter.Emit(&InvocationRecord{InvocationID: "inv-retry", Instance: "tenant-a", Success: &ok})
	if err := emitter.Close(t.Context()); err != nil {
		t.Fatal(err)
	}
	if got := attempts.Load(); got != 3 {
		t.Errorf("attempts on 503->503->200 = %d, want 3", got)
	}

	// Non-429 4xx should not be retried.
	var badAttempts atomic.Int32
	badSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
		badAttempts.Add(1)
		w.WriteHeader(http.StatusBadRequest)
	}))
	t.Cleanup(badSrv.Close)

	emitter2, err := NewWebhookEmitter(WebhookConfig{
		URL:          badSrv.URL,
		MaxAttempts:  3,
		RetryBackoff: time.Millisecond,
	})
	if err != nil {
		t.Fatal(err)
	}
	emitter2.Emit(&InvocationRecord{InvocationID: "inv-400", Instance: "tenant-a", Success: &ok})
	if err := emitter2.Close(t.Context()); err != nil {
		t.Fatal(err)
	}
	if got := badAttempts.Load(); got != 1 {
		t.Errorf("attempts on 400 = %d, want 1", got)
	}
}

func TestWebhook401RefreshesFileToken(t *testing.T) {
	tokFile := filepath.Join(t.TempDir(), "token")
	tok1 := makeTestJWT(time.Now().Add(time.Hour), "sa-1")
	tok2 := makeTestJWT(time.Now().Add(time.Hour), "sa-2")
	if err := os.WriteFile(tokFile, []byte(tok1+"\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	var calls atomic.Int32
	whSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if calls.Add(1) == 1 {
			if r.Header.Get("Authorization") != "Bearer "+tok1 {
				t.Errorf("attempt 1 Authorization = %q, want tok1", r.Header.Get("Authorization"))
			}
			// Simulate kubelet rotating the projected token file before retry.
			_ = os.WriteFile(tokFile, []byte(tok2+"\n"), 0o600)
			w.WriteHeader(http.StatusUnauthorized)
			return
		}
		if r.Header.Get("Authorization") != "Bearer "+tok2 {
			t.Errorf("attempt 2 Authorization = %q, want tok2", r.Header.Get("Authorization"))
			w.WriteHeader(http.StatusUnauthorized)
			return
		}
		w.WriteHeader(http.StatusOK)
	}))
	t.Cleanup(whSrv.Close)

	src, err := NewFileTokenSource(tokFile)
	if err != nil {
		t.Fatal(err)
	}
	emitter, err := NewWebhookEmitter(WebhookConfig{
		URL:          whSrv.URL,
		TokenSource:  src,
		MaxAttempts:  3,
		RetryBackoff: time.Millisecond,
	})
	if err != nil {
		t.Fatal(err)
	}
	ok := true
	emitter.Emit(&InvocationRecord{InvocationID: "inv-401", Instance: "tenant-a", Success: &ok})
	if err := emitter.Close(t.Context()); err != nil {
		t.Fatal(err)
	}
	if got := calls.Load(); got != 2 {
		t.Errorf("webhook calls = %d, want 2 (initial 401 + refreshed retry)", got)
	}
}

func TestWebhookConfigValidationAndAudience(t *testing.T) {
	for _, bad := range []string{"", "not-a-url", "ftp://example.com/hook", "https://"} {
		if _, err := NewWebhookEmitter(WebhookConfig{URL: bad}); err == nil {
			t.Errorf("NewWebhookEmitter(%q) succeeded, want error", bad)
		}
		if _, err := DefaultWebhookAudience(bad); err == nil {
			t.Errorf("DefaultWebhookAudience(%q) succeeded, want error", bad)
		}
	}
	aud, err := DefaultWebhookAudience("https://reconciler-xyz.a.run.app/bes/events?x=1")
	if err != nil || aud != "https://reconciler-xyz.a.run.app" {
		t.Errorf("DefaultWebhookAudience = (%q, %v), want (https://reconciler-xyz.a.run.app, nil)", aud, err)
	}
	if _, err := NewGCPIDTokenSource("", nil); err == nil {
		t.Error("NewGCPIDTokenSource empty audience succeeded, want error")
	}
	if _, err := NewFileTokenSource(""); err == nil {
		t.Error("NewFileTokenSource empty path succeeded, want error")
	}
}
