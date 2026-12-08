package reconciler

import (
	"crypto/hmac"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"io"
	"log/slog"
	"net/http"
	"strings"

	"github.com/imjasonh/playground/ci-substrate/internal/bes"
	"github.com/imjasonh/playground/ci-substrate/internal/graph"
)

const maxWebhookBodyBytes = 4 << 20

// Handler returns an HTTP handler exposing:
//   - POST /webhooks/github  GitHub pull_request, push, and check_run webhook ingress
//   - POST /events           ci-substrate CloudEvents 1.0 wakeup ingress
//   - GET  /healthz          liveness probe
func (r *Reconciler) Handler() http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("/healthz", func(w http.ResponseWriter, _ *http.Request) {
		w.WriteHeader(http.StatusOK)
		_, _ = w.Write([]byte("ok\n"))
	})
	mux.HandleFunc("/webhooks/github", r.handleGitHubWebhook)
	mux.HandleFunc("/events", r.handleCloudEvent)
	return mux
}

func (r *Reconciler) handleGitHubWebhook(w http.ResponseWriter, req *http.Request) {
	if req.Method != http.MethodPost {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	body, err := io.ReadAll(io.LimitReader(req.Body, maxWebhookBodyBytes))
	if err != nil {
		http.Error(w, "reading body failed", http.StatusBadRequest)
		return
	}
	if r.cfg.WebhookSecret != "" {
		if !verifyGitHubSignature(r.cfg.WebhookSecret, req.Header.Get("X-Hub-Signature-256"), body) {
			http.Error(w, "invalid signature", http.StatusUnauthorized)
			return
		}
	}

	event := req.Header.Get("X-GitHub-Event")
	switch event {
	case "pull_request":
		var payload struct {
			Action      string `json:"action"`
			Number      int    `json:"number"`
			Before      string `json:"before"`
			PullRequest struct {
				Head struct {
					SHA string `json:"sha"`
				} `json:"head"`
			} `json:"pull_request"`
			Repository struct {
				Name  string `json:"name"`
				Owner struct {
					Login string `json:"login"`
				} `json:"owner"`
			} `json:"repository"`
		}
		if err := json.Unmarshal(body, &payload); err != nil {
			http.Error(w, "invalid JSON", http.StatusBadRequest)
			return
		}
		switch payload.Action {
		case "opened", "synchronize", "reopened":
			r.Enqueue(WorkItem{
				Owner:    payload.Repository.Owner.Login,
				Repo:     payload.Repository.Name,
				SHA:      payload.PullRequest.Head.SHA,
				PRNumber: payload.Number,
				PriorSHA: payload.Before,
			})
		}
		w.WriteHeader(http.StatusAccepted)

	case "push":
		var payload struct {
			After      string `json:"after"`
			Deleted    bool   `json:"deleted"`
			Repository struct {
				Name  string `json:"name"`
				Owner struct {
					Login string `json:"login"`
					Name  string `json:"name"`
				} `json:"owner"`
			} `json:"repository"`
		}
		if err := json.Unmarshal(body, &payload); err != nil {
			http.Error(w, "invalid JSON", http.StatusBadRequest)
			return
		}
		if !payload.Deleted && payload.After != "" && strings.Trim(payload.After, "0") != "" {
			owner := payload.Repository.Owner.Login
			if owner == "" {
				owner = payload.Repository.Owner.Name
			}
			r.Enqueue(WorkItem{
				Owner: owner,
				Repo:  payload.Repository.Name,
				SHA:   payload.After,
			})
		}
		w.WriteHeader(http.StatusAccepted)

	case "check_run":
		var payload struct {
			Action   string `json:"action"`
			CheckRun struct {
				Name         string `json:"name"`
				HeadSHA      string `json:"head_sha"`
				PullRequests []struct {
					Number int `json:"number"`
				} `json:"pull_requests"`
			} `json:"check_run"`
			Repository struct {
				Name  string `json:"name"`
				Owner struct {
					Login string `json:"login"`
				} `json:"owner"`
			} `json:"repository"`
		}
		if err := json.Unmarshal(body, &payload); err != nil {
			http.Error(w, "invalid JSON", http.StatusBadRequest)
			return
		}
		if payload.Action == "rerequested" && (payload.CheckRun.Name == "" || payload.CheckRun.Name == r.cfg.CheckName) {
			var prNum int
			if len(payload.CheckRun.PullRequests) > 0 {
				prNum = payload.CheckRun.PullRequests[0].Number
			}
			r.Enqueue(WorkItem{
				Owner:       payload.Repository.Owner.Login,
				Repo:        payload.Repository.Name,
				SHA:         payload.CheckRun.HeadSHA,
				PRNumber:    prNum,
				Rerequested: true,
			})
		}
		w.WriteHeader(http.StatusAccepted)

	default:
		w.WriteHeader(http.StatusOK)
	}
}

func (r *Reconciler) handleCloudEvent(w http.ResponseWriter, req *http.Request) {
	if req.Method != http.MethodPost {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	ceType := req.Header.Get("ce-type")
	if ceType != graph.EventTypeGraphFinished && ceType != bes.EventTypeInvocationFinished {
		w.WriteHeader(http.StatusOK)
		return
	}
	wk := strings.TrimSpace(req.Header.Get("ce-workqueuekey"))
	if wk == "" {
		body, err := io.ReadAll(io.LimitReader(req.Body, maxWebhookBodyBytes))
		if err != nil {
			http.Error(w, "reading body failed", http.StatusBadRequest)
			return
		}
		var envelope struct {
			BuildMetadata map[string]string `json:"build_metadata"`
		}
		if err := json.Unmarshal(body, &envelope); err != nil {
			http.Error(w, "invalid JSON", http.StatusBadRequest)
			return
		}
		wk = strings.TrimSpace(envelope.BuildMetadata["WORKQUEUE_KEY"])
	}
	if wk == "" {
		w.WriteHeader(http.StatusOK)
		return
	}
	item, err := ParseWorkKey(wk)
	if err != nil {
		slog.Warn("ignoring CloudEvent with invalid WORKQUEUE_KEY", "type", ceType, "key", wk, "err", err)
		w.WriteHeader(http.StatusOK)
		return
	}
	slog.Info("enqueuing workqueue key from CloudEvent", "type", ceType, "key", wk, "traceparent", req.Header.Get("traceparent"))
	r.Enqueue(item)
	w.WriteHeader(http.StatusAccepted)
}

func verifyGitHubSignature(secret, header string, body []byte) bool {
	sigHex, ok := strings.CutPrefix(header, "sha256=")
	if !ok {
		return false
	}
	sig, err := hex.DecodeString(sigHex)
	if err != nil {
		return false
	}
	mac := hmac.New(sha256.New, []byte(secret))
	_, _ = mac.Write(body)
	return hmac.Equal(sig, mac.Sum(nil))
}
