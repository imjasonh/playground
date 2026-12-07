package bes

import (
	"context"
	"encoding/base64"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"os"
	"strings"
	"sync"
	"time"
)

const (
	defaultGCPMetadataBaseURL = "http://metadata.google.internal"
	tokenRefreshSkew          = time.Minute
	defaultFileTokenTTL       = 30 * time.Second
	defaultGCPTokenTTL        = 5 * time.Minute
	maxTokenResponseBytes     = 16 << 10
)

// TokenSource supplies short-lived bearer tokens (such as GCP Workload
// Identity OIDC ID tokens or kubelet-rotated projected ServiceAccount JWTs)
// for authenticating outgoing BES webhooks.
type TokenSource interface {
	// Token returns a bearer token. When forceRefresh is true (for example
	// after an HTTP 401), implementations bypass any cached token.
	Token(ctx context.Context, forceRefresh bool) (string, error)
}

// GCPIDTokenSource fetches and caches short-lived Google-signed OIDC ID tokens
// from the GCE/GKE metadata server for a target audience (for example a Cloud
// Run service origin).
type GCPIDTokenSource struct {
	audience string
	baseURL  string
	client   *http.Client
	now      func() time.Time

	mu      sync.Mutex
	token   string
	expires time.Time
}

// NewGCPIDTokenSource returns a TokenSource that fetches OIDC ID tokens for
// audience from the GCP metadata server. If client is nil, a default client
// with a 5-second timeout is used.
func NewGCPIDTokenSource(audience string, client *http.Client) (*GCPIDTokenSource, error) {
	return NewGCPIDTokenSourceWithBaseURL(audience, defaultGCPMetadataBaseURL, client)
}

// NewGCPIDTokenSourceWithBaseURL is like NewGCPIDTokenSource but overrides the
// metadata server base URL (for testing and simulation).
func NewGCPIDTokenSourceWithBaseURL(audience, baseURL string, client *http.Client) (*GCPIDTokenSource, error) {
	audience = strings.TrimSpace(audience)
	if audience == "" {
		return nil, errors.New("GCP OIDC audience is required")
	}
	baseURL = strings.TrimRight(strings.TrimSpace(baseURL), "/")
	if baseURL == "" {
		baseURL = defaultGCPMetadataBaseURL
	}
	if client == nil {
		client = &http.Client{Timeout: 5 * time.Second}
	}
	return &GCPIDTokenSource{
		audience: audience,
		baseURL:  baseURL,
		client:   client,
		now:      time.Now,
	}, nil
}

// Token returns a cached GCP OIDC ID token or fetches a fresh one from the
// metadata server when expired or forceRefresh is true.
func (g *GCPIDTokenSource) Token(ctx context.Context, forceRefresh bool) (string, error) {
	now := g.now()
	g.mu.Lock()
	if !forceRefresh && g.token != "" && now.Add(tokenRefreshSkew).Before(g.expires) {
		tok := g.token
		g.mu.Unlock()
		return tok, nil
	}
	g.mu.Unlock()

	endpoint := g.baseURL + "/computeMetadata/v1/instance/service-accounts/default/identity?format=full&audience=" + url.QueryEscape(g.audience)
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, endpoint, nil)
	if err != nil {
		return "", fmt.Errorf("building metadata token request: %w", err)
	}
	req.Header.Set("Metadata-Flavor", "Google")

	resp, err := g.client.Do(req)
	if err != nil {
		return "", fmt.Errorf("fetching GCP OIDC ID token: %w", err)
	}
	defer resp.Body.Close()

	body, err := io.ReadAll(io.LimitReader(resp.Body, maxTokenResponseBytes))
	if err != nil {
		return "", fmt.Errorf("reading GCP OIDC ID token response: %w", err)
	}
	if resp.StatusCode != http.StatusOK {
		return "", fmt.Errorf("metadata server returned HTTP %d: %s", resp.StatusCode, strings.TrimSpace(string(body)))
	}
	tok := strings.TrimSpace(string(body))
	if tok == "" {
		return "", errors.New("metadata server returned empty OIDC ID token")
	}

	exp := jwtExpiry(tok)
	if exp.IsZero() {
		exp = g.now().Add(defaultGCPTokenTTL)
	}
	g.mu.Lock()
	g.token = tok
	g.expires = exp
	g.mu.Unlock()
	return tok, nil
}

// FileTokenSource reads a rotating bearer token from a file on disk, such as a
// Kubernetes projected ServiceAccount OIDC token.
type FileTokenSource struct {
	path string
	now  func() time.Time

	mu      sync.Mutex
	token   string
	expires time.Time
}

// NewFileTokenSource returns a TokenSource backed by path.
func NewFileTokenSource(path string) (*FileTokenSource, error) {
	path = strings.TrimSpace(path)
	if path == "" {
		return nil, errors.New("token file path is required")
	}
	return &FileTokenSource{
		path: path,
		now:  time.Now,
	}, nil
}

// Token returns the cached token from disk, re-reading when expired or when
// forceRefresh is true.
func (f *FileTokenSource) Token(_ context.Context, forceRefresh bool) (string, error) {
	now := f.now()
	f.mu.Lock()
	if !forceRefresh && f.token != "" && now.Add(tokenRefreshSkew).Before(f.expires) {
		tok := f.token
		f.mu.Unlock()
		return tok, nil
	}
	f.mu.Unlock()

	b, err := os.ReadFile(f.path)
	if err != nil {
		return "", fmt.Errorf("reading webhook token file %q: %w", f.path, err)
	}
	tok := strings.TrimSpace(string(b))
	if tok == "" {
		return "", fmt.Errorf("webhook token file %q is empty", f.path)
	}

	exp := jwtExpiry(tok)
	if exp.IsZero() {
		exp = f.now().Add(defaultFileTokenTTL + tokenRefreshSkew)
	}
	f.mu.Lock()
	f.token = tok
	f.expires = exp
	f.mu.Unlock()
	return tok, nil
}

// DefaultWebhookAudience derives the default OIDC audience ("scheme://host")
// from a webhook URL, matching Cloud Run's IAM ID token audience.
func DefaultWebhookAudience(rawURL string) (string, error) {
	u, err := url.Parse(strings.TrimSpace(rawURL))
	if err != nil {
		return "", fmt.Errorf("invalid webhook URL: %w", err)
	}
	if (u.Scheme != "http" && u.Scheme != "https") || u.Host == "" {
		return "", fmt.Errorf("webhook URL must be http(s) with a host: %q", rawURL)
	}
	return u.Scheme + "://" + u.Host, nil
}

// jwtExpiry extracts the standard "exp" numeric date claim from an unverified
// JWT payload for local cache-TTL sizing. Returns the zero time if tok is not
// a JWT or has no exp claim.
func jwtExpiry(tok string) time.Time {
	parts := strings.Split(tok, ".")
	if len(parts) != 3 {
		return time.Time{}
	}
	payload, err := base64.RawURLEncoding.DecodeString(parts[1])
	if err != nil {
		return time.Time{}
	}
	var claims struct {
		Exp int64 `json:"exp"`
	}
	if err := json.Unmarshal(payload, &claims); err != nil || claims.Exp <= 0 {
		return time.Time{}
	}
	return time.Unix(claims.Exp, 0).UTC()
}
