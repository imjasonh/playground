package bes

import (
	"bytes"
	"context"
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

	// DefaultWebhookSource is the default CloudEvents ce-source attribute.
	DefaultWebhookSource = "ci-substrate/cas"

	// DefaultWebhookTimeout is the per-attempt HTTP timeout for webhook delivery.
	DefaultWebhookTimeout = 10 * time.Second

	defaultWebhookQueueSize    = 256
	defaultWebhookMaxAttempts  = 3
	defaultWebhookRetryBackoff = 500 * time.Millisecond
)

// CloudEvent describes one CloudEvents 1.0 HTTP binary-mode event to deliver
// asynchronously through WebhookEmitter.
type CloudEvent struct {
	Type       string
	ID         string
	Subject    string
	Instance   string
	Outcome    string
	Time       time.Time
	Extensions map[string]string
	Body       []byte
}

// WebhookConfig configures CloudEvents 1.0 HTTP webhook emission for finalized
// BES invocations and DAG executions.
type WebhookConfig struct {
	// URL is the HTTP(S) endpoint that receives CloudEvents in binary content mode.
	URL string
	// Source is the CloudEvents ce-source attribute. Defaults to DefaultWebhookSource.
	Source string
	// TokenSource, when non-nil, supplies short-lived OIDC/bearer tokens sent
	// in Authorization: Bearer <token> (e.g. GCPIDTokenSource or FileTokenSource).
	TokenSource TokenSource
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

// WebhookEmitter delivers finalized BES InvocationRecords and DAG completion
// records asynchronously as CloudEvents 1.0 HTTP binary-mode webhooks.
type WebhookEmitter struct {
	cfg     WebhookConfig
	client  *http.Client
	counter metric.Int64Counter

	mu     sync.RWMutex
	closed bool
	ch     chan CloudEvent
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
			metric.WithDescription("BES and graph completion CloudEvents emitted, by outcome."))),
		ch:   make(chan CloudEvent, cfg.QueueSize),
		done: make(chan struct{}),
	}
	go w.run()
	return w, nil
}

// Emit enqueues a finalized BES InvocationRecord for asynchronous delivery.
func (w *WebhookEmitter) Emit(rec *InvocationRecord) {
	if w == nil || rec == nil {
		return
	}
	snap := rec.clone()
	body, err := json.Marshal(snap)
	if err != nil {
		slog.Error("marshaling BES webhook payload", "invocation", snap.InvocationID, "instance", snap.Instance, "err", err)
		w.recordOutcome(snap.Instance, "failed")
		return
	}
	eventTime := time.Now().UTC()
	if snap.FinishedAt != nil {
		eventTime = snap.FinishedAt.UTC()
	}
	var exts map[string]string
	if wk := snap.BuildMetadata["WORKQUEUE_KEY"]; wk != "" {
		exts = map[string]string{"workqueuekey": wk}
	}
	w.EmitEvent(CloudEvent{
		Type:       EventTypeInvocationFinished,
		ID:         snap.Instance + "/" + snap.InvocationID,
		Subject:    snap.InvocationID,
		Instance:   snap.Instance,
		Outcome:    invocationOutcome(snap),
		Time:       eventTime,
		Extensions: exts,
		Body:       body,
	})
}

// EmitEvent enqueues ev for asynchronous CloudEvents 1.0 delivery. It never
// blocks the caller; if the queue is full or the emitter is closed, the event
// is dropped and logged.
func (w *WebhookEmitter) EmitEvent(ev CloudEvent) {
	if w == nil {
		return
	}
	if ev.Time.IsZero() {
		ev.Time = time.Now().UTC()
	}
	w.mu.RLock()
	defer w.mu.RUnlock()
	if w.closed {
		return
	}
	select {
	case w.ch <- ev:
	default:
		slog.Warn("BES webhook queue full; dropping completion event",
			"type", ev.Type, "subject", ev.Subject, "instance", ev.Instance)
		w.counter.Add(context.Background(), 1, metric.WithAttributes(
			telemetry.AttrInstance.String(ev.Instance),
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
	for ev := range w.ch {
		w.deliver(ev)
	}
}

func (w *WebhookEmitter) deliver(ev CloudEvent) {
	sc := telemetry.InvocationSpanContext(ev.Subject)
	spanCtx, span := telemetry.Tracer().Start(
		trace.ContextWithSpanContext(context.Background(), sc),
		"bes.webhook",
		trace.WithSpanKind(trace.SpanKindClient),
		trace.WithAttributes(
			attribute.String("bazel.invocation_id", ev.Subject),
			telemetry.AttrInstance.String(ev.Instance),
			attribute.String("cloudevents.event_type", ev.Type),
			attribute.String("bazel.bep.outcome", ev.Outcome),
		),
	)
	defer span.End()

	backoff := w.cfg.RetryBackoff
	var (
		lastErr      error
		forceRefresh bool
		refreshed    bool
	)
	for attempt := 1; attempt <= w.cfg.MaxAttempts; attempt++ {
		if attempt > 1 {
			time.Sleep(backoff)
			backoff *= 2
		}
		statusCode, retryable, err := w.sendOnce(spanCtx, ev, forceRefresh)
		forceRefresh = false
		if err == nil {
			span.SetAttributes(attribute.Int("http.response.status_code", statusCode))
			w.recordOutcome(ev.Instance, "ok")
			slog.InfoContext(spanCtx, "BES webhook delivered",
				"type", ev.Type, "subject", ev.Subject, "instance", ev.Instance,
				"outcome", ev.Outcome, "status", statusCode, "attempt", attempt)
			return
		}
		lastErr = err
		if statusCode == http.StatusUnauthorized && w.cfg.TokenSource != nil && !refreshed {
			forceRefresh = true
			refreshed = true
			continue
		}
		if !retryable {
			break
		}
	}

	span.RecordError(lastErr)
	span.SetStatus(codes.Error, lastErr.Error())
	w.recordOutcome(ev.Instance, "failed")
	slog.ErrorContext(spanCtx, "BES webhook delivery failed",
		"type", ev.Type, "subject", ev.Subject, "instance", ev.Instance, "err", lastErr)
}

func (w *WebhookEmitter) sendOnce(ctx context.Context, ev CloudEvent, forceRefresh bool) (statusCode int, retryable bool, err error) {
	reqCtx, cancel := context.WithTimeout(ctx, w.cfg.Timeout)
	defer cancel()

	var bearer string
	if w.cfg.TokenSource != nil {
		bearer, err = w.cfg.TokenSource.Token(reqCtx, forceRefresh)
		if err != nil {
			return 0, true, fmt.Errorf("obtaining webhook auth token: %w", err)
		}
	}

	req, err := http.NewRequestWithContext(reqCtx, http.MethodPost, w.cfg.URL, bytes.NewReader(ev.Body))
	if err != nil {
		return 0, false, err
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set("ce-specversion", "1.0")
	req.Header.Set("ce-type", ev.Type)
	req.Header.Set("ce-source", w.cfg.Source)
	req.Header.Set("ce-id", ev.ID)
	req.Header.Set("ce-subject", ev.Subject)
	req.Header.Set("ce-time", ev.Time.UTC().Format(time.RFC3339Nano))
	req.Header.Set("ce-instance", ev.Instance)
	req.Header.Set("ce-outcome", ev.Outcome)
	for k, v := range ev.Extensions {
		k = strings.ToLower(strings.TrimSpace(k))
		if v == "" || !isValidCEExtensionName(k) {
			continue
		}
		if req.Header.Get("ce-"+k) == "" {
			req.Header.Set("ce-"+k, v)
		}
	}
	otel.GetTextMapPropagator().Inject(ctx, propagation.HeaderCarrier(req.Header))

	if bearer != "" {
		req.Header.Set("Authorization", "Bearer "+bearer)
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

func isValidCEExtensionName(name string) bool {
	if name == "" || len(name) > 20 {
		return false
	}
	for i := range len(name) {
		c := name[i]
		if !((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) {
			return false
		}
	}
	return true
}
