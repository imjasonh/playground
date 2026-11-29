package monitor

import (
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"sync/atomic"
	"testing"
	"time"
)

func TestReport(t *testing.T) {
	var tokenCalls atomic.Int32
	meta := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Header.Get("Metadata-Flavor") != "Google" {
			http.Error(w, "missing header", http.StatusForbidden)
			return
		}
		switch r.URL.Path {
		case "/computeMetadata/v1/project/project-id":
			_, _ = w.Write([]byte("test-proj"))
		case "/computeMetadata/v1/instance/service-accounts/default/token":
			tokenCalls.Add(1)
			_, _ = w.Write([]byte(`{"access_token":"tok123","expires_in":3600}`))
		default:
			http.NotFound(w, r)
		}
	}))
	defer meta.Close()

	var gotValues []string
	api := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			t.Errorf("method = %s, want POST", r.Method)
		}
		if r.URL.Path != "/v3/projects/test-proj/timeSeries" {
			t.Errorf("path = %s, want /v3/projects/test-proj/timeSeries", r.URL.Path)
		}
		if r.Header.Get("Authorization") != "Bearer tok123" {
			t.Errorf("auth = %q, want Bearer tok123", r.Header.Get("Authorization"))
		}
		var body struct {
			TimeSeries []struct {
				Metric struct {
					Type string `json:"type"`
				} `json:"metric"`
				Points []struct {
					Value struct {
						Int64Value string `json:"int64Value"`
					} `json:"value"`
				} `json:"points"`
			} `json:"timeSeries"`
		}
		if err := json.NewDecoder(r.Body).Decode(&body); err != nil {
			t.Fatalf("decode: %v", err)
		}
		if len(body.TimeSeries) != 1 || body.TimeSeries[0].Metric.Type != MetricType {
			t.Fatalf("unexpected timeSeries: %+v", body.TimeSeries)
		}
		gotValues = append(gotValues, body.TimeSeries[0].Points[0].Value.Int64Value)
		w.WriteHeader(http.StatusOK)
	}))
	defer api.Close()

	fixed := time.Date(2026, 11, 28, 12, 0, 0, 0, time.UTC)
	rep := &Reporter{
		API:      api.URL,
		Metadata: meta.URL,
		Client:   api.Client(),
		Now:      func() time.Time { return fixed },
	}
	if err := rep.Report(context.Background(), true); err != nil {
		t.Fatalf("Report(true): %v", err)
	}
	if err := rep.Report(context.Background(), false); err != nil {
		t.Fatalf("Report(false): %v", err)
	}
	if len(gotValues) != 2 || gotValues[0] != "1" || gotValues[1] != "0" {
		t.Fatalf("got values %v, want [1 0]", gotValues)
	}
	if got := tokenCalls.Load(); got != 1 {
		t.Fatalf("token calls = %d, want 1 (cached)", got)
	}
}
