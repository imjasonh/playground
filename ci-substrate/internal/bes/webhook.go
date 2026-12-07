package bes

import (
	"bytes"
	"context"
	"crypto/hmac"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"log/slog"
	"net/http"
	"net/url"
	"strings"
	"sync"
	"time"

	"go.opentelemetry.io/otel"
	"go.opentelemetry.io/otel/attribute"
	"go.opentelemetry.io/otel/codes"
	"go.opentelemetry.io/otel/metric"
	"go.opentelemetry.io/otel/propagation"
	"go.opentelemetry.io/otel/trace"

	"github.com/imjasonh/playground/ci-substrate/internal/telemetry"
)

const (
	// EventTypeInvocationFinished is the CloudEvents 1.0 type emitted when a
	// BES invocation is finalized.
	EventTypeInvocationFinished = "dev.ci-substrate.bes.invocation.finished"

	// SignatureHeader carries the HMAC-SHA256 signature of the HTTP request
	// body as "sha256=<hex>" when WebhookConfig.Secret is configured.
	SignatureHeader = "X-CI-Substrate-Signature-256"

	// DefaultWebhookSource is the default CloudEvents ce-source attribute.
	DefaultWebhookSource = "ci-substrate/cas"

	// DefaultWebhookTimeout is the per-attempt HTTP timeout for webhook delivery.
	DefaultWebhookTimeout = 10 * time.Second

	defaultWebhookQueueSize    = 256
	defaultWebhookMaxAttempts  = 3
	defaultWebhookRetryBackoff = 500 * time.Millisecond
)

// WebhookConfig configures CloudEvents 1.0 HTTP webhook emission for finalized
// BES invocations.
type WebhookConfig struct {
	// URL is the HTTP(S) endpoint that receives CloudEvents in binary content mode.
	URL string
	// Source is the CloudEvents ce-source attribute. Defaults to DefaultWebhookSource.
	Source string
	// Secret, when non-empty, signs each payload with HMAC-SHA256 in SignatureHeader.
	Secret string
	// BearerToken, when non-empty, sets Authorization: Bearer <token>.
	BearerToken string
	// Timeout bounds each delivery attempt. Defaults to DefaultWebhookTimeout.
	Timeout time.Duration
	// MaxAttempts bounds delivery attempts per event. Defaults to 3.
	MaxAttempts int
	// RetryBackoff is the initial delay before retrying a transient failure;
	// subsequent retries double it. Defaults to 500ms.
	RetryBackoff time.Duration
	// QueueSize bounds the asynchronous delivery queue. Defaults to 256.
	QueueSize int
	// Client optionally overrides the HTTP client used for delivery.
	Client *http.Client
}

// WebhookEmitter delivers finalized BES InvocationRecords asynchronously as
// CloudEvents 1.0 HTTP binary-mode webhooks.
type WebhookEmitter struct {
	cfg     WebhookConfig
	client  *http.Client
	counter metric.Int64Counter

	mu     sync.RWMutex
	closed bool
	ch     chan *InvocationRecord
	done   chan struct{}
}

// NewWebhookEmitter validates cfg and starts the background delivery worker.
func NewWebhookEmitter(cfg WebhookConfig) (*WebhookEmitter, error) {
	u, err := url.Parse(strings.TrimSpace(cfg.URL))
	if err != nil {
		return nil, fmt.Errorf("invalid webhook URL: %w", err)
	}
	if (u.Scheme != "http" && u.Scheme != "https") || u.Host == "" {
		return nil, fmt.Errorf("webhook URL must be http(s) with a host: %q", cfg.URL)
	}
	cfg.URL = u.String()
	if cfg.Source == "" {
		cfg.Source = DefaultWebhookSource
	}
	if cfg.Timeout <= 0 {
		cfg.Timeout = DefaultWebhookTimeout
	}
	if cfg.MaxAttempts <= 0 {
		cfg.MaxAttempts = defaultWebhookMaxAttempts
	}
	if cfg.RetryBackoff <= 0 {
		cfg.RetryBackoff = defaultWebhookRetryBackoff
	}
	if cfg.QueueSize <= 0 {
		cfg.QueueSize = defaultWebhookQueueSize
	}
	client := cfg.Client
	if client == nil {
		client = &http.Client{Timeout: cfg.Timeout}
	}

	w := &WebhookEmitter{
		cfg:    cfg,
		client: client,
		counter: telemetry.Handle(telemetry.Meter().Int64Counter("bazel.bep.webhooks",
			metric.WithDescription("BES completion CloudEvents emitted, by outcome."))),
		ch:   make(chan *InvocationRecord, cfg.QueueSize),
		done: make(chan struct{}),
	}
	go w.run()
	return w, nil
}

// Emit enqueues rec for asynchronous delivery. It never blocks the caller; if
// the queue is full or the emitter is closed, the event is dropped and logged.
func (w *WebhookEmitter) Emit(rec *InvocationRecord) {
	if w == nil || rec == nil {
		return
	}
	snap := rec.clone()
	w.mu.RLock()
	defer w.mu.RUnlock()
	if w.closed {
		return
	}
	select {
	case w.ch <- snap:
	default:
		slog.Warn("BES webhook queue full; dropping completion event",
			"invocation", snap.InvocationID, "instance", snap.Instance)
		w.counter.Add(context.Background(), 1, metric.WithAttributes(
			telemetry.AttrInstance.String(snap.Instance),
			telemetry.AttrOutcome.String("dropped"),
		))
	}
}

// Close stops accepting new events and waits for queued events to finish
// delivering or ctx to expire.
func (w *WebhookEmitter) Close(ctx context.Context) error {
	if w == nil {
		return nil
	}
	w.mu.Lock()
	if !w.closed {
		w.closed = true
		close(w.ch)
	}
	w.mu.Unlock()
	select {
	case <-w.done:
		return nil
	case <-ctx.Done():
		return ctx.Err()
	}
}

func (w *WebhookEmitter) run() {
	defer close(w.done)
	for rec := range w.ch {
		w.deliver(rec)
	}
}

func (w *WebhookEmitter) deliver(rec *InvocationRecord) {
	body, err := json.Marshal(rec)
	if err != nil {
		slog.Error("marshaling BES webhook payload", "invocation", rec.InvocationID, "instance", rec.Instance, "err", err)
		w.recordOutcome(rec.Instance, "failed")
		return
	}

	outcome := invocationOutcome(rec)
	eventTime := time.Now().UTC()
	if rec.FinishedAt != nil {
		eventTime = rec.FinishedAt.UTC()
	}

	sc := telemetry.InvocationSpanContext(rec.InvocationID)
	spanCtx, span := telemetry.Tracer().Start(
		trace.ContextWithSpanContext(context.Background(), sc),
		"bes.webhook",
		trace.WithSpanKind(trace.SpanKindClient),
		trace.WithAttributes(
			attribute.String("bazel.invocation_id", rec.InvocationID),
			telemetry.AttrInstance.String(rec.Instance),
			attribute.String("cloudevents.event_type", EventTypeInvocationFinished),
			attribute.String("bazel.bep.outcome", outcome),
		),
	)
	defer span.End()

	backoff := w.cfg.RetryBackoff
	var lastErr error
	for attempt := 1; attempt <= w.cfg.MaxAttempts; attempt++ {
		if attempt > 1 {
			time.Sleep(backoff)
			backoff *= 2
		}
		statusCode, retryable, err := w.sendOnce(spanCtx, rec, outcome, eventTime, body)
		if err == nil {
			span.SetAttributes(attribute.Int("http.response.status_code", statusCode))
			w.recordOutcome(rec.Instance, "ok")
			slog.InfoContext(spanCtx, "BES webhook delivered",
				"invocation", rec.InvocationID, "instance", rec.Instance,
				"outcome", outcome, "status", statusCode, "attempt", attempt)
			return
		}
		lastErr = err
		if !retryable {
			break
		}
	}

	span.RecordError(lastErr)
	span.SetStatus(codes.Error, lastErr.Error())
	w.recordOutcome(rec.Instance, "failed")
	slog.ErrorContext(spanCtx, "BES webhook delivery failed",
		"invocation", rec.InvocationID, "instance", rec.Instance, "err", lastErr)
}

func (w *WebhookEmitter) sendOnce(ctx context.Context, rec *InvocationRecord, outcome string, eventTime time.Time, body []byte) (statusCode int, retryable bool, err error) {
	reqCtx, cancel := context.WithTimeout(ctx, w.cfg.Timeout)
	defer cancel()

	req, err := http.NewRequestWithContext(reqCtx, http.MethodPost, w.cfg.URL, bytes.NewReader(body))
	if err != nil {
		return 0, false, err
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set("ce-specversion", "1.0")
	req.Header.Set("ce-type", EventTypeInvocationFinished)
	req.Header.Set("ce-source", w.cfg.Source)
	req.Header.Set("ce-id", rec.Instance+"/"+rec.InvocationID)
	req.Header.Set("ce-subject", rec.InvocationID)
	req.Header.Set("ce-time", eventTime.Format(time.RFC3339Nano))
	req.Header.Set("ce-instance", rec.Instance)
	req.Header.Set("ce-outcome", outcome)
	otel.GetTextMapPropagator().Inject(ctx, propagation.HeaderCarrier(req.Header))

	if w.cfg.Secret != "" {
		req.Header.Set(SignatureHeader, SignPayload(w.cfg.Secret, body))
	}
	if w.cfg.BearerToken != "" {
		req.Header.Set("Authorization", "Bearer "+w.cfg.BearerToken)
	}

	resp, err := w.client.Do(req)
	if err != nil {
		return 0, true, err
	}
	defer func() {
		_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 4096))
		_ = resp.Body.Close()
	}()

	if resp.StatusCode >= 200 && resp.StatusCode < 300 {
		return resp.StatusCode, false, nil
	}
	retry := resp.StatusCode == http.StatusTooManyRequests || resp.StatusCode >= 500
	return resp.StatusCode, retry, fmt.Errorf("webhook returned HTTP %d", resp.StatusCode)
}

func (w *WebhookEmitter) recordOutcome(instance, outcome string) {
	w.counter.Add(context.Background(), 1, metric.WithAttributes(
		telemetry.AttrInstance.String(instance),
		telemetry.AttrOutcome.String(outcome),
	))
}

// SignPayload returns the SignatureHeader value ("sha256=<hex>") for body
// computed with HMAC-SHA256 using secret.
func SignPayload(secret string, body []byte) string {
	mac := hmac.New(sha256.New, []byte(secret))
	_, _ = mac.Write(body)
	return "sha256=" + hex.EncodeToString(mac.Sum(nil))
}

// VerifySignature reports whether sigHeader matches the HMAC-SHA256 signature
// of body under secret.
func VerifySignature(secret string, body []byte, sigHeader string) bool {
	if secret == "" {
		return false
	}
	gotHex, ok := strings.CutPrefix(sigHeader, "sha256=")
	if !ok {
		return false
	}
	got, err := hex.DecodeString(gotHex)
	if err != nil {
		return false
	}
	mac := hmac.New(sha256.New, []byte(secret))
	_, _ = mac.Write(body)
	return hmac.Equal(got, mac.Sum(nil))
}
