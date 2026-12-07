package uatu

import (
	"bytes"
	"context"
	"encoding/base64"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"testing"
	"time"

	buildpb "google.golang.org/genproto/googleapis/devtools/build/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/types/known/anypb"

	"github.com/imjasonh/playground/ci-substrate/internal/bes"
	"github.com/imjasonh/playground/ci-substrate/internal/invocation"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
	uatu "github.com/imjasonh/playground/uatu/go"
)

type inProcBESStream struct {
	grpc.ServerStream
	ctx  context.Context // pasta:ignore
	reqs []*buildpb.PublishBuildToolEventStreamRequest
	idx  int
	acks []*buildpb.PublishBuildToolEventStreamResponse
}

func (s *inProcBESStream) Context() context.Context { return s.ctx }

func (s *inProcBESStream) Recv() (*buildpb.PublishBuildToolEventStreamRequest, error) {
	if s.idx >= len(s.reqs) {
		return nil, io.EOF
	}
	req := s.reqs[s.idx]
	s.idx++
	return req, nil
}

func (s *inProcBESStream) Send(resp *buildpb.PublishBuildToolEventStreamResponse) error {
	s.acks = append(s.acks, resp)
	return nil
}

func besEncodeString(num protowire.Number, s string) []byte {
	var b []byte
	b = protowire.AppendTag(b, num, protowire.BytesType)
	return protowire.AppendString(b, s)
}

func besEncodeVarint(num protowire.Number, v uint64) []byte {
	var b []byte
	b = protowire.AppendTag(b, num, protowire.VarintType)
	return protowire.AppendVarint(b, v)
}

func besEncodeMsg(num protowire.Number, inner []byte) []byte {
	var b []byte
	b = protowire.AppendTag(b, num, protowire.BytesType)
	return protowire.AppendBytes(b, inner)
}

func besConcat(parts ...[]byte) []byte {
	var out []byte
	for _, p := range parts {
		out = append(out, p...)
	}
	return out
}

func besEventReq(instance, buildID, invID string, seq int64, payload []byte) *buildpb.PublishBuildToolEventStreamRequest {
	return &buildpb.PublishBuildToolEventStreamRequest{
		ProjectId: instance,
		OrderedBuildEvent: &buildpb.OrderedBuildEvent{
			StreamId: &buildpb.StreamId{
				BuildId:      buildID,
				InvocationId: invID,
				Component:    buildpb.StreamId_TOOL,
			},
			SequenceNumber: seq,
			Event: &buildpb.BuildEvent{
				Event: &buildpb.BuildEvent_BazelEvent{
					BazelEvent: &anypb.Any{
						TypeUrl: "type.googleapis.com/build_event_stream.BuildEvent",
						Value:   payload,
					},
				},
			},
		},
	}
}

func makeSimJWT(exp time.Time, gen int) string {
	hdr := base64.RawURLEncoding.EncodeToString([]byte(`{"alg":"RS256","typ":"JWT"}`))
	payloadBytes, _ := json.Marshal(map[string]any{"sub": fmt.Sprintf("cas-gen-%d", gen), "exp": exp.Unix()})
	payload := base64.RawURLEncoding.EncodeToString(payloadBytes)
	return hdr + "." + payload + ".sig"
}

type simMetadataTransport struct {
	t        *testing.T
	audience string

	mu            sync.Mutex
	gen           int
	currentTok    string
	failFirstCall bool
	calls         int
	sawMeta503    bool
}

func (m *simMetadataTransport) RoundTrip(req *http.Request) (*http.Response, error) {
	uatu.Always(m.t, "metadata_flavor_google", req.Header.Get("Metadata-Flavor") == "Google",
		"Metadata-Flavor = %q, want Google", req.Header.Get("Metadata-Flavor"))
	uatu.Always(m.t, "metadata_audience_matches", req.URL.Query().Get("audience") == m.audience,
		"metadata audience = %q, want %q", req.URL.Query().Get("audience"), m.audience)

	m.mu.Lock()
	defer m.mu.Unlock()
	m.calls++
	if m.failFirstCall && m.calls == 1 {
		m.sawMeta503 = true
		return &http.Response{
			StatusCode: http.StatusServiceUnavailable,
			Body:       io.NopCloser(strings.NewReader("metadata temporarily unavailable")),
			Header:     make(http.Header),
		}, nil
	}
	m.gen++
	m.currentTok = makeSimJWT(time.Now().Add(time.Hour), m.gen)
	return &http.Response{
		StatusCode: http.StatusOK,
		Body:       io.NopCloser(strings.NewReader(m.currentTok)),
		Header:     make(http.Header),
	}, nil
}

func (m *simMetadataTransport) validToken(tok string) bool {
	m.mu.Lock()
	defer m.mu.Unlock()
	return tok != "" && tok == m.currentTok
}

type webhookFaultMode int

const (
	faultNone webhookFaultMode = iota
	faultTransient503
	faultTransient429
	faultTransportErr
	faultTimeout
	faultStale401
	faultPermanent400
)

type simWebhookTransport struct {
	t      *testing.T
	meta   *simMetadataTransport
	source string

	mu            sync.Mutex
	faultByID     map[string]webhookFaultMode
	attemptsByID  map[string]int
	deliveredByID map[string]*bes.InvocationRecord
	deliveryCount map[string]int
	firstTokByID  map[string]string
	pauseCh       chan struct{} // when non-nil, RoundTrip waits on it or ctx.Done

	sawRetryRecovered bool
	saw400NoRetry     bool
	saw401Refreshed   bool
	sawTimeoutRetry   bool
	saw429Retry       bool
	sawTransportRetry bool
}

func (s *simWebhookTransport) RoundTrip(req *http.Request) (*http.Response, error) {
	body, err := io.ReadAll(req.Body)
	if err != nil {
		return nil, err
	}
	_ = req.Body.Close()

	// Check CloudEvents 1.0 and OIDC bearer invariants on every attempt.
	uatu.Always(s.t, "webhook_method_post", req.Method == http.MethodPost,
		"webhook method = %q, want POST", req.Method)
	uatu.Always(s.t, "webhook_content_type_json", req.Header.Get("Content-Type") == "application/json",
		"Content-Type = %q", req.Header.Get("Content-Type"))
	uatu.Always(s.t, "webhook_ce_specversion", req.Header.Get("ce-specversion") == "1.0",
		"ce-specversion = %q", req.Header.Get("ce-specversion"))
	uatu.Always(s.t, "webhook_ce_type", req.Header.Get("ce-type") == bes.EventTypeInvocationFinished,
		"ce-type = %q", req.Header.Get("ce-type"))
	uatu.Always(s.t, "webhook_ce_source", req.Header.Get("ce-source") == s.source,
		"ce-source = %q, want %q", req.Header.Get("ce-source"), s.source)
	gotTok, hasBearer := strings.CutPrefix(req.Header.Get("Authorization"), "Bearer ")
	uatu.Always(s.t, "webhook_oidc_bearer_valid", hasBearer && s.meta.validToken(gotTok),
		"Authorization header missing or invalid OIDC token")

	var rec bes.InvocationRecord
	err = json.Unmarshal(body, &rec)
	uatu.Always(s.t, "webhook_payload_valid_json", err == nil, "invalid JSON payload: %v", err)

	ceID := req.Header.Get("ce-id")
	wantID := rec.Instance + "/" + rec.InvocationID
	uatu.Always(s.t, "webhook_ce_id_matches_body", ceID == wantID,
		"ce-id = %q, want %q", ceID, wantID)
	uatu.Always(s.t, "webhook_ce_instance_matches_body", req.Header.Get("ce-instance") == rec.Instance,
		"ce-instance = %q, body.instance = %q", req.Header.Get("ce-instance"), rec.Instance)
	uatu.Always(s.t, "webhook_ce_subject_matches_body", req.Header.Get("ce-subject") == rec.InvocationID,
		"ce-subject = %q, body.invocation_id = %q", req.Header.Get("ce-subject"), rec.InvocationID)
	uatu.Always(s.t, "webhook_ce_time_nonempty", req.Header.Get("ce-time") != "", "ce-time empty")

	wantOutcome := "unknown"
	if rec.Success != nil {
		if *rec.Success {
			wantOutcome = "ok"
		} else {
			wantOutcome = "failed"
		}
	}
	uatu.Always(s.t, "webhook_ce_outcome_matches_body", req.Header.Get("ce-outcome") == wantOutcome,
		"ce-outcome = %q, want %q", req.Header.Get("ce-outcome"), wantOutcome)

	s.mu.Lock()
	pause := s.pauseCh
	s.mu.Unlock()
	if pause != nil {
		select {
		case <-pause:
		case <-req.Context().Done():
			return nil, req.Context().Err()
		}
	}

	s.mu.Lock()
	defer s.mu.Unlock()
	s.attemptsByID[ceID]++
	attempt := s.attemptsByID[ceID]
	mode := s.faultByID[ceID]

	switch mode {
	case faultPermanent400:
		uatu.Always(s.t, "webhook_400_never_retried", attempt == 1,
			"ce-id %q retried after HTTP 400 (attempt %d)", ceID, attempt)
		s.saw400NoRetry = true
		return &http.Response{
			StatusCode: http.StatusBadRequest,
			Body:       io.NopCloser(bytes.NewReader(nil)),
			Header:     make(http.Header),
		}, nil
	case faultStale401:
		if attempt == 1 {
			s.firstTokByID[ceID] = gotTok
			return &http.Response{
				StatusCode: http.StatusUnauthorized,
				Body:       io.NopCloser(bytes.NewReader(nil)),
				Header:     make(http.Header),
			}, nil
		}
		uatu.Always(s.t, "webhook_401_refreshed_token", gotTok != s.firstTokByID[ceID],
			"ce-id %q retried after 401 without refreshing OIDC token", ceID)
		s.saw401Refreshed = true
	case faultTransient503:
		if attempt == 1 {
			return &http.Response{
				StatusCode: http.StatusServiceUnavailable,
				Body:       io.NopCloser(bytes.NewReader(nil)),
				Header:     make(http.Header),
			}, nil
		}
		s.sawRetryRecovered = true
	case faultTransient429:
		if attempt == 1 {
			s.saw429Retry = true
			return &http.Response{
				StatusCode: http.StatusTooManyRequests,
				Body:       io.NopCloser(bytes.NewReader(nil)),
				Header:     make(http.Header),
			}, nil
		}
		s.sawRetryRecovered = true
	case faultTransportErr:
		if attempt == 1 {
			s.sawTransportRetry = true
			return nil, errors.New("simulated connection reset")
		}
		s.sawRetryRecovered = true
	case faultTimeout:
		if attempt == 1 {
			s.sawTimeoutRetry = true
			s.mu.Unlock()
			<-req.Context().Done()
			s.mu.Lock()
			return nil, req.Context().Err()
		}
		s.sawRetryRecovered = true
	}

	s.deliveryCount[ceID]++
	uatu.Always(s.t, "webhook_at_most_once_per_invocation", s.deliveryCount[ceID] == 1,
		"ce-id %q delivered %d times", ceID, s.deliveryCount[ceID])
	cp := rec
	s.deliveredByID[ceID] = &cp
	return &http.Response{
		StatusCode: http.StatusAccepted,
		Body:       io.NopCloser(bytes.NewReader(nil)),
		Header:     make(http.Header),
	}, nil
}

// TestUatuBESWebhookAndLifecycle exercises bes.Server and bes.WebhookEmitter
// with GCP OIDC ID token auth under multi-tenant colliding invocation IDs, BEP
// BuildMetadata persistence, trailing lifecycle deduplication, metadata-server
// and webhook transient/permanent faults, 401 forced token refresh, queue
// saturation backpressure, and concurrent Close shutdown drain.
func TestUatuBESWebhookAndLifecycle(t *testing.T) {
	const (
		instA      = "tenant-a"
		instB      = "tenant-b"
		tokA       = "tok-a"
		tokB       = "tok-b"
		source     = "ci-substrate/uatu-cas"
		webhookURL = "https://reconciler.example.test/bes"
		audience   = "https://reconciler.example.test"
	)

	reg := tenant.NewRegistry()
	reg.Allow(tokA, instA)
	reg.Allow(tokB, instB)

	invTracker := invocation.New(time.Minute)
	srv := bes.NewMemory(reg, invTracker)

	meta := &simMetadataTransport{
		t:             t,
		audience:      audience,
		failFirstCall: true,
	}
	tokSrc, err := bes.NewGCPIDTokenSourceWithBaseURL(audience, "http://metadata.example.test", &http.Client{Transport: meta})
	if err != nil {
		t.Fatal(err)
	}

	transport := &simWebhookTransport{
		t:             t,
		meta:          meta,
		source:        source,
		faultByID:     map[string]webhookFaultMode{},
		attemptsByID:  map[string]int{},
		deliveredByID: map[string]*bes.InvocationRecord{},
		deliveryCount: map[string]int{},
		firstTokByID:  map[string]string{},
	}

	emitter, err := bes.NewWebhookEmitter(bes.WebhookConfig{
		URL:          webhookURL,
		Source:       source,
		TokenSource:  tokSrc,
		Timeout:      25 * time.Millisecond,
		MaxAttempts:  3,
		RetryBackoff: 2 * time.Millisecond,
		QueueSize:    32,
		Client:       &http.Client{Transport: transport},
	})
	if err != nil {
		t.Fatal(err)
	}
	srv.SetWebhook(emitter)

	runInvocation := func(tok, inst, invID, wkKey string, exitCode uint64) error {
		started := besEncodeMsg(5, besConcat(
			besEncodeString(1, invID),
			besEncodeString(3, "8.4.2"),
			besEncodeString(5, "test"),
		))
		metaEv := besEncodeMsg(26, besConcat(
			besEncodeMsg(1, besConcat(besEncodeString(1, "WORKQUEUE_KEY"), besEncodeString(2, wkKey))),
			besEncodeMsg(1, besConcat(besEncodeString(1, "TENANT"), besEncodeString(2, inst))),
		))
		finished := besConcat(
			besEncodeMsg(14, besEncodeMsg(3, besConcat(besEncodeString(1, "DONE"), besEncodeVarint(2, exitCode)))),
			besEncodeVarint(20, 1),
		)
		st := &inProcBESStream{
			ctx: incomingTenantCtx(t.Context(), tok),
			reqs: []*buildpb.PublishBuildToolEventStreamRequest{
				besEventReq(inst, "b-"+invID, invID, 1, started),
				besEventReq(inst, "b-"+invID, invID, 2, metaEv),
				besEventReq(inst, "b-"+invID, invID, 3, finished),
			},
		}
		return srv.PublishBuildToolEventStream(st)
	}

	// 1. Multi-tenant colliding invocation IDs + fault injection + trailing lifecycle dedupe.
	faultModes := []webhookFaultMode{
		faultNone,
		faultTransient503,
		faultTransient429,
		faultTransportErr,
		faultTimeout,
		faultStale401,
		faultPermanent400,
	}
	const batchCount = 14
	var sawCrossTenantDenied bool
	var sawLifecycleDeduped bool
	for i := range batchCount {
		invID := fmt.Sprintf("shared-inv-%d", i)
		modeA := faultModes[i%len(faultModes)]
		modeB := faultModes[uatu.Intn(len(faultModes))]

		transport.mu.Lock()
		transport.faultByID[instA+"/"+invID] = modeA
		transport.faultByID[instB+"/"+invID] = modeB
		transport.mu.Unlock()

		keyA := fmt.Sprintf("https://github.com/org/a/pull/%d", i+1)
		keyB := fmt.Sprintf("https://github.com/org/b/pull/%d", i+1)

		var wg sync.WaitGroup
		wg.Add(2)
		var errA, errB error
		go func() {
			defer wg.Done()
			errA = runInvocation(tokA, instA, invID, keyA, 0)
		}()
		go func() {
			defer wg.Done()
			errB = runInvocation(tokB, instB, invID, keyB, 3)
		}()
		wg.Wait()
		uatu.Always(t, "bes_stream_succeeds", errA == nil && errB == nil,
			"stream errors: A=%v B=%v", errA, errB)

		// Cross-tenant lifecycle event must be denied.
		_, denyErr := srv.PublishLifecycleEvent(incomingTenantCtx(t.Context(), tokB), &buildpb.PublishLifecycleEventRequest{
			ProjectId: instA,
			BuildEvent: &buildpb.OrderedBuildEvent{
				StreamId:       &buildpb.StreamId{BuildId: "b-" + invID, InvocationId: invID, Component: buildpb.StreamId_CONTROLLER},
				SequenceNumber: 2,
				Event:          &buildpb.BuildEvent{Event: &buildpb.BuildEvent_InvocationAttemptFinished_{InvocationAttemptFinished: &buildpb.BuildEvent_InvocationAttemptFinished{}}},
			},
		})
		if status.Code(denyErr) == codes.PermissionDenied {
			sawCrossTenantDenied = true
		}
		uatu.Always(t, "cross_tenant_lifecycle_denied", status.Code(denyErr) == codes.PermissionDenied,
			"cross-tenant PublishLifecycleEvent = %v, want PermissionDenied", denyErr)

		// Trailing lifecycle events must not emit duplicate webhooks or overwrite metadata.
		_, lcErr := srv.PublishLifecycleEvent(incomingTenantCtx(t.Context(), tokA), &buildpb.PublishLifecycleEventRequest{
			ProjectId: instA,
			BuildEvent: &buildpb.OrderedBuildEvent{
				StreamId:       &buildpb.StreamId{BuildId: "b-" + invID, InvocationId: invID, Component: buildpb.StreamId_CONTROLLER},
				SequenceNumber: 2,
				Event:          &buildpb.BuildEvent{Event: &buildpb.BuildEvent_InvocationAttemptFinished_{InvocationAttemptFinished: &buildpb.BuildEvent_InvocationAttemptFinished{}}},
			},
		})
		uatu.Always(t, "trailing_lifecycle_succeeds", lcErr == nil, "trailing lifecycle err: %v", lcErr)
		sawLifecycleDeduped = true

		// Verify HTTP GET returns tenant-isolated record with intact BuildMetadata.
		h := srv.Handler()
		for _, tc := range []struct {
			tok, inst, wantKey string
			wantSuccess        bool
		}{
			{tokA, instA, keyA, true},
			{tokB, instB, keyB, false},
		} {
			req := httptest.NewRequest(http.MethodGet, "/invocations/"+invID, nil)
			req.Header.Set(tenant.MetadataKey, tc.tok)
			rr := httptest.NewRecorder()
			h.ServeHTTP(rr, req)
			uatu.Always(t, "http_get_returns_200", rr.Code == http.StatusOK,
				"GET %s (%s) status = %d", invID, tc.inst, rr.Code)
			var got bes.InvocationRecord
			if err := json.Unmarshal(rr.Body.Bytes(), &got); err != nil {
				t.Fatalf("unmarshal GET response: %v", err)
			}
			uatu.Always(t, "http_get_tenant_isolated", got.Instance == tc.inst && got.BuildMetadata["WORKQUEUE_KEY"] == tc.wantKey && got.BuildMetadata["TENANT"] == tc.inst,
				"GET %s got instance=%q meta=%v, want instance=%q key=%q", invID, got.Instance, got.BuildMetadata, tc.inst, tc.wantKey)
			uatu.Always(t, "http_get_success_intact", got.Success != nil && *got.Success == tc.wantSuccess,
				"GET %s success=%v, want %v", invID, got.Success, tc.wantSuccess)
		}
	}

	// Wait for initial batch to drain before testing queue saturation.
	deadline := time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		transport.mu.Lock()
		done := true
		for i := range batchCount {
			idA := fmt.Sprintf("%s/shared-inv-%d", instA, i)
			if transport.attemptsByID[idA] == 0 {
				done = false
				break
			}
		}
		transport.mu.Unlock()
		if done {
			break
		}
		time.Sleep(5 * time.Millisecond)
	}

	// 2. Queue saturation / backpressure: pause webhook delivery, burst > QueueSize
	// invocations, and verify BES streams never block.
	pause := make(chan struct{})
	transport.mu.Lock()
	transport.pauseCh = pause
	transport.mu.Unlock()

	const burstCount = 40
	for i := range burstCount {
		invID := fmt.Sprintf("burst-inv-%d", i)
		err := runInvocation(tokA, instA, invID, "burst", 0)
		uatu.Always(t, "bes_never_blocks_on_stalled_webhook", err == nil,
			"burst invocation %s failed: %v", invID, err)
	}

	// Release the stalled webhook and concurrently emit + Close to verify safe shutdown.
	close(pause)
	transport.mu.Lock()
	transport.pauseCh = nil
	transport.mu.Unlock()

	var closeWG sync.WaitGroup
	closeWG.Add(2)
	go func() {
		defer closeWG.Done()
		_ = runInvocation(tokA, instA, "shutdown-race-inv", "shutdown", 0)
	}()
	go func() {
		defer closeWG.Done()
		time.Sleep(time.Millisecond)
		closeCtx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
		defer cancel()
		err := emitter.Close(closeCtx)
		uatu.Always(t, "webhook_close_drains_cleanly", err == nil, "emitter.Close: %v", err)
	}()
	closeWG.Wait()

	// Emit after Close must be a safe no-op (never panic).
	ok := true
	emitter.Emit(&bes.InvocationRecord{InvocationID: "after-close", Instance: instA, Success: &ok})

	// Verify delivered payloads match tenant metadata and OIDC tokens were cached.
	meta.mu.Lock()
	metaCalls := meta.calls
	sawMeta503 := meta.sawMeta503
	meta.mu.Unlock()
	uatu.Always(t, "oidc_token_cached_across_requests", metaCalls < batchCount+burstCount,
		"metadata server called %d times for %d+ events (token not cached)", metaCalls, batchCount+burstCount)

	transport.mu.Lock()
	sawDrop := 0
	for i := range burstCount {
		if transport.deliveryCount[fmt.Sprintf("%s/burst-inv-%d", instA, i)] == 0 {
			sawDrop++
		}
	}
	for i := range batchCount {
		idA := fmt.Sprintf("%s/shared-inv-%d", instA, i)
		modeA := faultModes[i%len(faultModes)]
		if modeA == faultPermanent400 {
			uatu.Always(t, "permanent_400_not_delivered", transport.deliveryCount[idA] == 0,
				"%s unexpectedly marked delivered after 400", idA)
		} else {
			rec := transport.deliveredByID[idA]
			uatu.Always(t, "transient_faults_eventually_delivered", rec != nil,
				"%s (mode %d) was not delivered", idA, modeA)
			if rec != nil {
				wantKey := fmt.Sprintf("https://github.com/org/a/pull/%d", i+1)
				uatu.Always(t, "delivered_metadata_matches_tenant", rec.BuildMetadata["WORKQUEUE_KEY"] == wantKey && rec.BuildMetadata["TENANT"] == instA,
					"%s metadata = %v, want key=%q", idA, rec.BuildMetadata, wantKey)
			}
		}
	}
	sawRetry := transport.sawRetryRecovered
	saw400 := transport.saw400NoRetry
	saw401 := transport.saw401Refreshed
	sawTimeout := transport.sawTimeoutRetry
	saw429 := transport.saw429Retry
	sawTransport := transport.sawTransportRetry
	transport.mu.Unlock()

	uatu.Sometimes("bes_webhook_retry_recovered", sawRetry)
	uatu.Sometimes("bes_webhook_400_no_retry", saw400)
	uatu.Sometimes("bes_webhook_401_token_refreshed", saw401)
	uatu.Sometimes("bes_webhook_metadata_503_recovered", sawMeta503)
	uatu.Sometimes("bes_webhook_timeout_retried", sawTimeout)
	uatu.Sometimes("bes_webhook_429_retried", saw429)
	uatu.Sometimes("bes_webhook_transport_err_retried", sawTransport)
	uatu.Sometimes("bes_webhook_queue_dropped_under_backpressure", sawDrop > 0)
	uatu.Sometimes("bes_cross_tenant_lifecycle_denied", sawCrossTenantDenied)
	uatu.Sometimes("bes_trailing_lifecycle_deduped", sawLifecycleDeduped)
}
