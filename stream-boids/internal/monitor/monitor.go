// Package monitor writes a streaming heartbeat gauge to Cloud Monitoring.
//
// Cloud Monitoring is reached over REST with a token from the GCE metadata
// server, so the program needs no client library and no key file.
package monitor

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"strings"
	"sync"
	"time"
)

// MetricType is the custom gauge written to Cloud Monitoring: 1 while the
// stream is actively encoding and live, 0 otherwise.
const MetricType = "custom.googleapis.com/stream_boids/streaming"

// Reporter writes heartbeat points to Cloud Monitoring.
type Reporter struct {
	// API is the Cloud Monitoring endpoint. Empty means
	// https://monitoring.googleapis.com.
	API string
	// Metadata is the metadata server. Empty means
	// http://metadata.google.internal.
	Metadata string
	// Client sends requests. Nil means a client with a 10-second timeout.
	Client *http.Client
	// Now returns the current time. Nil means time.Now.
	Now func() time.Time

	mu      sync.Mutex
	token   string
	expires time.Time
	project string
}

// Report writes one point (1 if streaming, 0 otherwise) to Cloud Monitoring.
func (r *Reporter) Report(ctx context.Context, streaming bool) error {
	project, err := r.projectID(ctx)
	if err != nil {
		return err
	}
	tok, err := r.accessToken(ctx)
	if err != nil {
		return err
	}
	val := "0"
	if streaming {
		val = "1"
	}
	now := time.Now
	if r.Now != nil {
		now = r.Now
	}
	payload := map[string]any{
		"timeSeries": []map[string]any{
			{
				"metric": map[string]any{
					"type": MetricType,
				},
				"resource": map[string]any{
					"type": "global",
					"labels": map[string]string{
						"project_id": project,
					},
				},
				"metricKind": "GAUGE",
				"valueType":  "INT64",
				"points": []map[string]any{
					{
						"interval": map[string]string{
							"endTime": now().UTC().Format(time.RFC3339Nano),
						},
						"value": map[string]string{
							"int64Value": val,
						},
					},
				},
			},
		},
	}
	body, err := json.Marshal(payload)
	if err != nil {
		return err
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, r.api()+"/v3/projects/"+project+"/timeSeries", bytes.NewReader(body))
	if err != nil {
		return err
	}
	req.Header.Set("Authorization", "Bearer "+tok)
	req.Header.Set("Content-Type", "application/json")
	resp, err := r.client().Do(req)
	if err != nil {
		return fmt.Errorf("writing %s: %w", MetricType, err)
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		if resp.StatusCode == http.StatusUnauthorized {
			r.mu.Lock()
			r.token = ""
			r.mu.Unlock()
		}
		return fmt.Errorf("writing %s: %s", MetricType, httpError(resp))
	}
	return nil
}

func (r *Reporter) client() *http.Client {
	if r.Client != nil {
		return r.Client
	}
	return &http.Client{Timeout: 10 * time.Second}
}

func (r *Reporter) api() string {
	if r.API != "" {
		return strings.TrimSuffix(r.API, "/")
	}
	return "https://monitoring.googleapis.com"
}

func (r *Reporter) metadata() string {
	if r.Metadata != "" {
		return strings.TrimSuffix(r.Metadata, "/")
	}
	return "http://metadata.google.internal"
}

func (r *Reporter) projectID(ctx context.Context) (string, error) {
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.project != "" {
		return r.project, nil
	}
	b, err := r.get(ctx, "/computeMetadata/v1/project/project-id")
	if err != nil {
		return "", fmt.Errorf("reading project ID: %w", err)
	}
	r.project = strings.TrimSpace(string(b))
	if r.project == "" {
		return "", errors.New("reading project ID: empty response")
	}
	return r.project, nil
}

func (r *Reporter) accessToken(ctx context.Context) (string, error) {
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.token != "" && time.Until(r.expires) > time.Minute {
		return r.token, nil
	}
	b, err := r.get(ctx, "/computeMetadata/v1/instance/service-accounts/default/token")
	if err != nil {
		return "", fmt.Errorf("getting access token: %w", err)
	}
	var tok struct {
		AccessToken string `json:"access_token"`
		ExpiresIn   int    `json:"expires_in"`
	}
	if err := json.Unmarshal(b, &tok); err != nil || tok.AccessToken == "" {
		return "", errors.New("getting access token: malformed response")
	}
	r.token = tok.AccessToken
	r.expires = time.Now().Add(time.Duration(tok.ExpiresIn) * time.Second)
	return r.token, nil
}

func (r *Reporter) get(ctx context.Context, path string) ([]byte, error) {
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, r.metadata()+path, nil)
	if err != nil {
		return nil, err
	}
	req.Header.Set("Metadata-Flavor", "Google")
	resp, err := r.client().Do(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return nil, errors.New(httpError(resp))
	}
	return io.ReadAll(io.LimitReader(resp.Body, 64<<10))
}

func httpError(resp *http.Response) string {
	b, _ := io.ReadAll(io.LimitReader(resp.Body, 512))
	msg := strings.Join(strings.Fields(string(b)), " ")
	if msg == "" {
		return resp.Status
	}
	return resp.Status + ": " + msg
}
