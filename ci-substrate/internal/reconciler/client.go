// Package reconciler implements a stateless GitHub event reconciler that
// connects GitHub pull_request / push / check_run webhooks and ci-substrate
// CloudEvents (dev.ci-substrate.graph.finished and
// dev.ci-substrate.bes.invocation.finished) to cas's /graphs and
// /graphs/cache/{key} HTTP APIs.
package reconciler

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"strings"
	"time"

	"github.com/imjasonh/playground/ci-substrate/internal/bes"
	"github.com/imjasonh/playground/ci-substrate/internal/graph"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
)

// CASClient is an HTTP client for cas's /graphs, /graphs/cache, and
// /invocations endpoints.
type CASClient struct {
	BaseURL    string
	Token      string
	HTTPClient *http.Client
}

func (c *CASClient) client() *http.Client {
	if c.HTTPClient != nil {
		return c.HTTPClient
	}
	return &http.Client{Timeout: 30 * time.Second}
}

func (c *CASClient) base() string {
	return strings.TrimRight(c.BaseURL, "/")
}

// GetAnalysis looks up a cached aquery analysis by key. Returns (nil, false, nil)
// on cache miss (HTTP 404).
func (c *CASClient) GetAnalysis(ctx context.Context, instance, key string) (*graph.CachedAnalysis, bool, error) {
	u := fmt.Sprintf("%s/graphs/cache/%s?instance=%s", c.base(), url.PathEscape(key), url.QueryEscape(instance))
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, u, nil)
	if err != nil {
		return nil, false, err
	}
	req.Header.Set(tenant.MetadataKey, c.Token)
	resp, err := c.client().Do(req)
	if err != nil {
		return nil, false, err
	}
	defer resp.Body.Close()
	if resp.StatusCode == http.StatusNotFound {
		return nil, false, nil
	}
	body, err := io.ReadAll(io.LimitReader(resp.Body, 16<<20))
	if err != nil {
		return nil, false, err
	}
	if resp.StatusCode != http.StatusOK {
		return nil, false, fmt.Errorf("GET %s: HTTP %d: %s", u, resp.StatusCode, strings.TrimSpace(string(body)))
	}
	var ca graph.CachedAnalysis
	if err := json.Unmarshal(body, &ca); err != nil {
		return nil, false, err
	}
	return &ca, true, nil
}

// SubmitGraph submits a GraphSpec to POST /graphs and returns the initial
// GraphRecord.
func (c *CASClient) SubmitGraph(ctx context.Context, spec *graph.GraphSpec) (*graph.GraphRecord, error) {
	b, err := json.Marshal(spec)
	if err != nil {
		return nil, err
	}
	u := c.base() + "/graphs"
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, u, bytes.NewReader(b))
	if err != nil {
		return nil, err
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set(tenant.MetadataKey, c.Token)
	resp, err := c.client().Do(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(io.LimitReader(resp.Body, 4<<20))
	if err != nil {
		return nil, err
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return nil, fmt.Errorf("POST %s: HTTP %d: %s", u, resp.StatusCode, strings.TrimSpace(string(body)))
	}
	var rec graph.GraphRecord
	if err := json.Unmarshal(body, &rec); err != nil {
		return nil, err
	}
	return &rec, nil
}

// GetGraph fetches live or persisted status for a graph. Returns (nil, false, nil)
// on HTTP 404.
func (c *CASClient) GetGraph(ctx context.Context, instance, graphID string) (*graph.GraphRecord, bool, error) {
	u := fmt.Sprintf("%s/graphs/%s?instance=%s", c.base(), url.PathEscape(graphID), url.QueryEscape(instance))
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, u, nil)
	if err != nil {
		return nil, false, err
	}
	req.Header.Set(tenant.MetadataKey, c.Token)
	resp, err := c.client().Do(req)
	if err != nil {
		return nil, false, err
	}
	defer resp.Body.Close()
	if resp.StatusCode == http.StatusNotFound {
		return nil, false, nil
	}
	body, err := io.ReadAll(io.LimitReader(resp.Body, 4<<20))
	if err != nil {
		return nil, false, err
	}
	if resp.StatusCode != http.StatusOK {
		return nil, false, fmt.Errorf("GET %s: HTTP %d: %s", u, resp.StatusCode, strings.TrimSpace(string(body)))
	}
	var rec graph.GraphRecord
	if err := json.Unmarshal(body, &rec); err != nil {
		return nil, false, err
	}
	return &rec, true, nil
}

// CancelGraph cancels an active graph via DELETE /graphs/{id}.
func (c *CASClient) CancelGraph(ctx context.Context, instance, graphID string) (*graph.GraphRecord, error) {
	u := fmt.Sprintf("%s/graphs/%s?instance=%s", c.base(), url.PathEscape(graphID), url.QueryEscape(instance))
	req, err := http.NewRequestWithContext(ctx, http.MethodDelete, u, nil)
	if err != nil {
		return nil, err
	}
	req.Header.Set(tenant.MetadataKey, c.Token)
	resp, err := c.client().Do(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(io.LimitReader(resp.Body, 4<<20))
	if err != nil {
		return nil, err
	}
	if resp.StatusCode == http.StatusNotFound {
		return nil, nil
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return nil, fmt.Errorf("DELETE %s: HTTP %d: %s", u, resp.StatusCode, strings.TrimSpace(string(body)))
	}
	var rec graph.GraphRecord
	if err := json.Unmarshal(body, &rec); err != nil {
		return nil, err
	}
	return &rec, nil
}

// GetInvocation fetches a persisted BES InvocationRecord. Returns (nil, false, nil)
// on HTTP 404.
func (c *CASClient) GetInvocation(ctx context.Context, instance, invID string) (*bes.InvocationRecord, bool, error) {
	u := fmt.Sprintf("%s/invocations/%s?instance=%s", c.base(), url.PathEscape(invID), url.QueryEscape(instance))
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, u, nil)
	if err != nil {
		return nil, false, err
	}
	req.Header.Set(tenant.MetadataKey, c.Token)
	resp, err := c.client().Do(req)
	if err != nil {
		return nil, false, err
	}
	defer resp.Body.Close()
	if resp.StatusCode == http.StatusNotFound {
		return nil, false, nil
	}
	body, err := io.ReadAll(io.LimitReader(resp.Body, 4<<20))
	if err != nil {
		return nil, false, err
	}
	if resp.StatusCode != http.StatusOK {
		return nil, false, fmt.Errorf("GET %s: HTTP %d: %s", u, resp.StatusCode, strings.TrimSpace(string(body)))
	}
	var rec bes.InvocationRecord
	if err := json.Unmarshal(body, &rec); err != nil {
		return nil, false, err
	}
	return &rec, true, nil
}

// CheckRun represents a GitHub Check Run.
type CheckRun struct {
	ID         int64           `json:"id,omitempty"`
	Name       string          `json:"name"`
	HeadSHA    string          `json:"head_sha"`
	Status     string          `json:"status"`               // queued, in_progress, completed
	Conclusion string          `json:"conclusion,omitempty"` // success, failure, cancelled, etc.
	Output     *CheckRunOutput `json:"output,omitempty"`
}

// CheckRunOutput holds the Markdown summary and structured details embedded in
// a GitHub Check Run.
type CheckRunOutput struct {
	Title   string `json:"title,omitempty"`
	Summary string `json:"summary,omitempty"`
	Text    string `json:"text,omitempty"`
}

// GitHubClient is the minimal GitHub API surface used by Reconciler.
type GitHubClient interface {
	GetTree(ctx context.Context, owner, repo, sha string) ([]graph.TreeEntry, error)
	ListCheckRuns(ctx context.Context, owner, repo, sha, name string) ([]CheckRun, error)
	CreateCheckRun(ctx context.Context, owner, repo string, cr CheckRun) (CheckRun, error)
	UpdateCheckRun(ctx context.Context, owner, repo string, id int64, cr CheckRun) (CheckRun, error)
}

// HTTPGitHubClient talks to the GitHub REST API (or GitHub Enterprise Server)
// using a Bearer token supplied by TokenFunc.
type HTTPGitHubClient struct {
	BaseURL    string // defaults to https://api.github.com
	TokenFunc  func(ctx context.Context) (string, error)
	HTTPClient *http.Client
}

func (g *HTTPGitHubClient) base() string {
	if g.BaseURL != "" {
		return strings.TrimRight(g.BaseURL, "/")
	}
	return "https://api.github.com"
}

func (g *HTTPGitHubClient) client() *http.Client {
	if g.HTTPClient != nil {
		return g.HTTPClient
	}
	return &http.Client{Timeout: 20 * time.Second}
}

func (g *HTTPGitHubClient) do(ctx context.Context, method, path string, body any, out any) error {
	var r io.Reader
	if body != nil {
		b, err := json.Marshal(body)
		if err != nil {
			return err
		}
		r = bytes.NewReader(b)
	}
	u := g.base() + path
	req, err := http.NewRequestWithContext(ctx, method, u, r)
	if err != nil {
		return err
	}
	req.Header.Set("Accept", "application/vnd.github+json")
	req.Header.Set("X-GitHub-Api-Version", "2022-11-28")
	if body != nil {
		req.Header.Set("Content-Type", "application/json")
	}
	if g.TokenFunc != nil {
		tok, err := g.TokenFunc(ctx)
		if err != nil {
			return fmt.Errorf("fetching GitHub token: %w", err)
		}
		if tok != "" {
			req.Header.Set("Authorization", "Bearer "+tok)
		}
	}
	resp, err := g.client().Do(req)
	if err != nil {
		return err
	}
	defer resp.Body.Close()
	respBody, err := io.ReadAll(io.LimitReader(resp.Body, 16<<20))
	if err != nil {
		return err
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return fmt.Errorf("%s %s: HTTP %d: %s", method, u, resp.StatusCode, strings.TrimSpace(string(respBody)))
	}
	if out != nil && len(respBody) > 0 {
		if err := json.Unmarshal(respBody, out); err != nil {
			return err
		}
	}
	return nil
}

// GetTree fetches the recursive git tree for sha via the GitHub Git Trees API.
func (g *HTTPGitHubClient) GetTree(ctx context.Context, owner, repo, sha string) ([]graph.TreeEntry, error) {
	var resp struct {
		Tree []struct {
			Path string `json:"path"`
			Type string `json:"type"`
			SHA  string `json:"sha"`
		} `json:"tree"`
	}
	p := fmt.Sprintf("/repos/%s/%s/git/trees/%s?recursive=1",
		url.PathEscape(owner), url.PathEscape(repo), url.PathEscape(sha))
	if err := g.do(ctx, http.MethodGet, p, nil, &resp); err != nil {
		return nil, err
	}
	entries := make([]graph.TreeEntry, 0, len(resp.Tree))
	for _, t := range resp.Tree {
		if t.Type != "blob" {
			continue
		}
		entries = append(entries, graph.TreeEntry{Path: t.Path, BlobOID: t.SHA})
	}
	return entries, nil
}

// ListCheckRuns lists check runs matching name on sha.
func (g *HTTPGitHubClient) ListCheckRuns(ctx context.Context, owner, repo, sha, name string) ([]CheckRun, error) {
	var resp struct {
		CheckRuns []CheckRun `json:"check_runs"`
	}
	p := fmt.Sprintf("/repos/%s/%s/commits/%s/check-runs?check_name=%s",
		url.PathEscape(owner), url.PathEscape(repo), url.PathEscape(sha), url.QueryEscape(name))
	if err := g.do(ctx, http.MethodGet, p, nil, &resp); err != nil {
		return nil, err
	}
	return resp.CheckRuns, nil
}

// CreateCheckRun creates a new Check Run on GitHub.
func (g *HTTPGitHubClient) CreateCheckRun(ctx context.Context, owner, repo string, cr CheckRun) (CheckRun, error) {
	var out CheckRun
	p := fmt.Sprintf("/repos/%s/%s/check-runs", url.PathEscape(owner), url.PathEscape(repo))
	if err := g.do(ctx, http.MethodPost, p, cr, &out); err != nil {
		return CheckRun{}, err
	}
	return out, nil
}

// UpdateCheckRun updates an existing Check Run on GitHub.
func (g *HTTPGitHubClient) UpdateCheckRun(ctx context.Context, owner, repo string, id int64, cr CheckRun) (CheckRun, error) {
	var out CheckRun
	p := fmt.Sprintf("/repos/%s/%s/check-runs/%d", url.PathEscape(owner), url.PathEscape(repo), id)
	if err := g.do(ctx, http.MethodPatch, p, cr, &out); err != nil {
		return CheckRun{}, err
	}
	return out, nil
}
