//go:build !wasip1

package uatu

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	gitk8s "github.com/imjasonh/playground/git-k8s"
	uatuk8s "github.com/imjasonh/playground/uatu-k8s"
	admissionregistrationv1 "k8s.io/api/admissionregistration/v1"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	k8sruntime "k8s.io/apimachinery/pkg/runtime"
	"k8s.io/apimachinery/pkg/runtime/schema"
)

type roundTripFunc func(*http.Request) (*http.Response, error)

func (f roundTripFunc) RoundTrip(r *http.Request) (*http.Response, error) { return f(r) }

type pipeResponseWriter struct {
	done        <-chan struct{}
	header      http.Header
	pw          *io.PipeWriter
	wroteHeader chan struct{}
	headerOnce  sync.Once
	statusCode  int
}

func (w *pipeResponseWriter) Header() http.Header { return w.header }

func (w *pipeResponseWriter) finishHeader() {
	w.headerOnce.Do(func() { close(w.wroteHeader) })
}

func (w *pipeResponseWriter) WriteHeader(code int) {
	w.headerOnce.Do(func() {
		w.statusCode = code
		close(w.wroteHeader)
	})
}

func (w *pipeResponseWriter) Write(p []byte) (int, error) {
	w.finishHeader()
	return w.pw.Write(p)
}

func (w *pipeResponseWriter) Flush() { w.finishHeader() }

func (w *pipeResponseWriter) Hijack() (net.Conn, *bufio.ReadWriter, error) {
	return nil, nil, http.ErrNotSupported
}

func (w *pipeResponseWriter) CloseNotify() <-chan bool {
	ch := make(chan bool, 1)
	go func() {
		<-w.done
		ch <- true
	}()
	return ch
}

type cancelBody struct {
	io.ReadCloser
	cancel context.CancelFunc
}

func (c *cancelBody) Close() error {
	c.cancel()
	return c.ReadCloser.Close()
}

type bufResponseWriter struct {
	header     http.Header
	buf        bytes.Buffer
	statusCode int
}

func (w *bufResponseWriter) Header() http.Header         { return w.header }
func (w *bufResponseWriter) WriteHeader(code int)        { w.statusCode = code }
func (w *bufResponseWriter) Write(p []byte) (int, error) { return w.buf.Write(p) }

// k8sCluster wraps a real k8s.io/apiserver (uatu-k8s) with git-k8s CRDs,
// TokenReview authentication for check service accounts, and write hooks.
type k8sCluster struct {
	hub     *uatuk8s.StorageHub
	handler http.Handler

	mu      sync.Mutex
	onWrite func(method, path string, statusCode int, reqBody, respBody []byte)
}

func newK8sCluster(t *testing.T) *k8sCluster {
	t.Helper()
	hub := uatuk8s.NewStorageHub()
	h, _, err := uatuk8s.NewAPIServer(hub,
		uatuk8s.WithExtraGroup(crdAPIGroup()),
		uatuk8s.WithExtraGroup(admissionregistrationAPIGroup()),
		uatuk8s.WithExtraGroup(gitK8sAPIGroup()),
	)
	if err != nil {
		t.Fatalf("uatuk8s.NewAPIServer: %v", err)
	}
	tokens := map[string]string{
		"tok-base":   "system:serviceaccount:default:check-base",
		"tok-lint":   "system:serviceaccount:default:check-lint",
		"tok-pusher": "system:serviceaccount:default:pusher",
	}
	c := &k8sCluster{
		hub:     hub,
		handler: withTokenReviews(withEstablishedCRDs(h), tokens),
	}

	ctx := t.Context()
	for _, ns := range []string{"default", "git-k8s"} {
		if code, body, err := c.doJSON(ctx, http.MethodPost, "/api/v1/namespaces", "application/json", map[string]any{
			"apiVersion": "v1",
			"kind":       "Namespace",
			"metadata":   map[string]any{"name": ns},
		}); err != nil || (code != http.StatusCreated && code != http.StatusConflict) {
			t.Fatalf("seed namespace %s: code=%d err=%v body=%s", ns, code, err, body)
		}
	}
	// Seed git-k8s/git-k8s-checks ConfigMap mapping service accounts to check names.
	if code, body, err := c.doJSON(ctx, http.MethodPost, "/api/v1/namespaces/git-k8s/configmaps", "application/json", map[string]any{
		"apiVersion": "v1",
		"kind":       "ConfigMap",
		"metadata":   map[string]any{"name": "git-k8s-checks", "namespace": "git-k8s"},
		"data": map[string]string{
			"default.check-base": "base",
			"default.check-lint": "lint",
		},
	}); err != nil || code >= 300 {
		t.Fatalf("seed git-k8s-checks ConfigMap: code=%d err=%v body=%s", code, err, body)
	}
	return c
}

func withEstablishedCRDs(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Method == http.MethodGet &&
			strings.HasPrefix(r.URL.Path, "/apis/apiextensions.k8s.io/v1/customresourcedefinitions/") &&
			r.URL.Query().Get("watch") == "" {
			rec := &bufResponseWriter{header: make(http.Header), statusCode: http.StatusOK}
			next.ServeHTTP(rec, r)
			body := rec.buf.Bytes()
			if rec.statusCode == http.StatusOK {
				var obj map[string]any
				if err := json.Unmarshal(body, &obj); err == nil {
					obj["status"] = map[string]any{
						"conditions": []map[string]any{
							{"type": "Established", "status": "True", "reason": "InitialNamesAccepted"},
						},
					}
					if b, err := json.Marshal(obj); err == nil {
						body = b
					}
				}
			}
			for k, vs := range rec.header {
				if strings.EqualFold(k, "Content-Length") {
					continue
				}
				w.Header()[k] = vs
			}
			w.WriteHeader(rec.statusCode)
			_, _ = w.Write(body)
			return
		}
		next.ServeHTTP(w, r)
	})
}

func withTokenReviews(next http.Handler, tokens map[string]string) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Method == http.MethodPost && r.URL.Path == "/apis/authentication.k8s.io/v1/tokenreviews" {
			var req struct {
				Spec struct {
					Token     string   `json:"token"`
					Audiences []string `json:"audiences"`
				} `json:"spec"`
			}
			if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
				http.Error(w, err.Error(), http.StatusBadRequest)
				return
			}
			resp := map[string]any{
				"apiVersion": "authentication.k8s.io/v1",
				"kind":       "TokenReview",
				"spec":       req.Spec,
			}
			if user, ok := tokens[req.Spec.Token]; ok {
				resp["status"] = map[string]any{
					"authenticated": true,
					"audiences":     req.Spec.Audiences,
					"user": map[string]any{
						"username": user,
					},
				}
			} else {
				resp["status"] = map[string]any{
					"authenticated": false,
					"error":         "invalid token",
				}
			}
			w.Header().Set("Content-Type", "application/json")
			w.WriteHeader(http.StatusCreated)
			_ = json.NewEncoder(w).Encode(resp)
			return
		}
		next.ServeHTTP(w, r)
	})
}

func (c *k8sCluster) Transport() http.RoundTripper {
	return roundTripFunc(func(req *http.Request) (*http.Response, error) {
		c.mu.Lock()
		onWrite := c.onWrite
		c.mu.Unlock()

		var reqBody []byte
		if req.Body != nil && onWrite != nil && req.Method != http.MethodGet && req.Method != http.MethodHead {
			reqBody, _ = io.ReadAll(req.Body)
			_ = req.Body.Close()
			req.Body = io.NopCloser(bytes.NewReader(reqBody))
		}

		resp, err := c.roundTrip(req)
		if err != nil {
			return nil, err
		}
		if onWrite != nil && req.Method != http.MethodGet && req.Method != http.MethodHead {
			respBody, _ := io.ReadAll(resp.Body)
			_ = resp.Body.Close()
			onWrite(req.Method, req.URL.Path, resp.StatusCode, reqBody, respBody)
			resp.Body = io.NopCloser(bytes.NewReader(respBody))
		}
		return resp, nil
	})
}

func (c *k8sCluster) roundTrip(req *http.Request) (*http.Response, error) {
	childCtx, cancel := context.WithCancel(req.Context())
	r := req.Clone(childCtx)
	if r.Body == nil {
		r.Body = http.NoBody
	}
	r.RequestURI = r.URL.RequestURI()
	r.Proto = "HTTP/1.1"
	r.ProtoMajor = 1
	r.ProtoMinor = 1
	if r.Host == "" {
		r.Host = r.URL.Host
	}

	pr, pw := io.Pipe()
	rw := &pipeResponseWriter{
		done:        childCtx.Done(),
		header:      make(http.Header),
		pw:          pw,
		wroteHeader: make(chan struct{}),
		statusCode:  http.StatusOK,
	}

	go func() {
		defer func() {
			rw.finishHeader()
			_ = pw.Close()
		}()
		c.handler.ServeHTTP(rw, r)
	}()

	select {
	case <-rw.wroteHeader:
		return &http.Response{
			StatusCode: rw.statusCode,
			Status:     fmt.Sprintf("%d %s", rw.statusCode, http.StatusText(rw.statusCode)),
			Header:     rw.header.Clone(),
			Body:       &cancelBody{ReadCloser: pr, cancel: cancel},
			Request:    req,
			Proto:      "HTTP/1.1",
			ProtoMajor: 1,
			ProtoMinor: 1,
		}, nil
	case <-req.Context().Done():
		cancel()
		_ = pr.Close()
		return nil, req.Context().Err()
	}
}

func (c *k8sCluster) doJSON(ctx context.Context, method, urlPath, contentType string, body any) (int, []byte, error) {
	var r io.Reader
	if body != nil {
		b, err := json.Marshal(body)
		if err != nil {
			return 0, nil, err
		}
		r = bytes.NewReader(b)
	}
	req, err := http.NewRequestWithContext(ctx, method, "http://10.96.0.1"+urlPath, r)
	if err != nil {
		return 0, nil, err
	}
	if contentType != "" {
		req.Header.Set("Content-Type", contentType)
	}
	req.Header.Set("Accept", "application/json")
	resp, err := c.roundTrip(req)
	if err != nil {
		return 0, nil, err
	}
	defer resp.Body.Close()
	out, err := io.ReadAll(resp.Body)
	return resp.StatusCode, out, err
}

func (c *k8sCluster) getJSON(ctx context.Context, urlPath string, dst any) (int, error) {
	code, body, err := c.doJSON(ctx, http.MethodGet, urlPath, "", nil)
	if err != nil {
		return code, err
	}
	if code == http.StatusOK && dst != nil {
		if err := json.Unmarshal(body, dst); err != nil {
			return code, fmt.Errorf("unmarshal %s: %w (body=%s)", urlPath, err, body)
		}
	}
	return code, nil
}

func waitUntil(t *testing.T, timeout time.Duration, pred func() bool) bool {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for {
		if pred() {
			return true
		}
		if time.Now().After(deadline) {
			return false
		}
		time.Sleep(15 * time.Millisecond)
	}
}

// --- runtime.Object types for uatuk8s ---

type k8sCRD struct {
	metav1.TypeMeta   `json:",inline"`
	metav1.ObjectMeta `json:"metadata,omitempty"`
	Spec              json.RawMessage `json:"spec,omitempty"`
	Status            json.RawMessage `json:"status,omitempty"`
}

func (o *k8sCRD) DeepCopyObject() k8sruntime.Object {
	if o == nil {
		return nil
	}
	out := *o
	o.ObjectMeta.DeepCopyInto(&out.ObjectMeta)
	out.Spec = slices.Clone(o.Spec)
	out.Status = slices.Clone(o.Status)
	return &out
}

type k8sCRDList struct {
	metav1.TypeMeta `json:",inline"`
	metav1.ListMeta `json:"metadata,omitempty"`
	Items           []k8sCRD `json:"items"`
}

func (o *k8sCRDList) DeepCopyObject() k8sruntime.Object {
	if o == nil {
		return nil
	}
	out := *o
	o.ListMeta.DeepCopyInto(&out.ListMeta)
	if o.Items != nil {
		out.Items = make([]k8sCRD, len(o.Items))
		for i := range o.Items {
			out.Items[i] = *o.Items[i].DeepCopyObject().(*k8sCRD)
		}
	}
	return &out
}

func crdAPIGroup() uatuk8s.APIGroup {
	gv := schema.GroupVersion{Group: "apiextensions.k8s.io", Version: "v1"}
	return uatuk8s.APIGroup{
		GroupVersion: gv,
		AddToScheme: func(s *k8sruntime.Scheme) error {
			s.AddKnownTypeWithName(gv.WithKind("CustomResourceDefinition"), &k8sCRD{})
			s.AddKnownTypeWithName(gv.WithKind("CustomResourceDefinitionList"), &k8sCRDList{})
			metav1.AddToGroupVersion(s, gv)
			return nil
		},
		Resources: []uatuk8s.ResourceDef{
			{
				Plural:     "customresourcedefinitions",
				Singular:   "customresourcedefinition",
				Namespaced: false,
				HasStatus:  true,
				NewObj:     func() k8sruntime.Object { return &k8sCRD{} },
				NewList:    func() k8sruntime.Object { return &k8sCRDList{} },
			},
		},
	}
}

type k8sGitRepository struct {
	metav1.TypeMeta   `json:",inline"`
	metav1.ObjectMeta `json:"metadata,omitempty"`
	Spec              map[string]any `json:"spec,omitempty"`
	Status            map[string]any `json:"status,omitempty"`
}

func (o *k8sGitRepository) DeepCopyObject() k8sruntime.Object {
	if o == nil {
		return nil
	}
	raw, _ := json.Marshal(o)
	var out k8sGitRepository
	_ = json.Unmarshal(raw, &out)
	return &out
}

type k8sGitRepositoryList struct {
	metav1.TypeMeta `json:",inline"`
	metav1.ListMeta `json:"metadata,omitempty"`
	Items           []k8sGitRepository `json:"items"`
}

func (o *k8sGitRepositoryList) DeepCopyObject() k8sruntime.Object {
	if o == nil {
		return nil
	}
	out := *o
	o.ListMeta.DeepCopyInto(&out.ListMeta)
	if o.Items != nil {
		out.Items = make([]k8sGitRepository, len(o.Items))
		for i := range o.Items {
			out.Items[i] = *o.Items[i].DeepCopyObject().(*k8sGitRepository)
		}
	}
	return &out
}

type k8sGitBranch struct {
	metav1.TypeMeta   `json:",inline"`
	metav1.ObjectMeta `json:"metadata,omitempty"`
	Spec              map[string]any `json:"spec,omitempty"`
	Status            map[string]any `json:"status,omitempty"`
}

func (o *k8sGitBranch) DeepCopyObject() k8sruntime.Object {
	if o == nil {
		return nil
	}
	raw, _ := json.Marshal(o)
	var out k8sGitBranch
	_ = json.Unmarshal(raw, &out)
	return &out
}

type k8sGitBranchList struct {
	metav1.TypeMeta `json:",inline"`
	metav1.ListMeta `json:"metadata,omitempty"`
	Items           []k8sGitBranch `json:"items"`
}

func (o *k8sGitBranchList) DeepCopyObject() k8sruntime.Object {
	if o == nil {
		return nil
	}
	out := *o
	o.ListMeta.DeepCopyInto(&out.ListMeta)
	if o.Items != nil {
		out.Items = make([]k8sGitBranch, len(o.Items))
		for i := range o.Items {
			out.Items[i] = *o.Items[i].DeepCopyObject().(*k8sGitBranch)
		}
	}
	return &out
}

func gitK8sAPIGroup() uatuk8s.APIGroup {
	gv := schema.GroupVersion{Group: gitk8s.Group, Version: "v1alpha1"}
	return uatuk8s.APIGroup{
		GroupVersion: gv,
		AddToScheme: func(s *k8sruntime.Scheme) error {
			s.AddKnownTypeWithName(gv.WithKind("GitRepository"), &k8sGitRepository{})
			s.AddKnownTypeWithName(gv.WithKind("GitRepositoryList"), &k8sGitRepositoryList{})
			s.AddKnownTypeWithName(gv.WithKind("GitBranch"), &k8sGitBranch{})
			s.AddKnownTypeWithName(gv.WithKind("GitBranchList"), &k8sGitBranchList{})
			metav1.AddToGroupVersion(s, gv)
			return nil
		},
		Resources: []uatuk8s.ResourceDef{
			{
				Plural:     "gitrepositories",
				Singular:   "gitrepository",
				Namespaced: true,
				HasStatus:  true,
				NewObj:     func() k8sruntime.Object { return &k8sGitRepository{} },
				NewList:    func() k8sruntime.Object { return &k8sGitRepositoryList{} },
			},
			{
				Plural:     "gitbranches",
				Singular:   "gitbranch",
				Namespaced: true,
				HasStatus:  true,
				NewObj:     func() k8sruntime.Object { return &k8sGitBranch{} },
				NewList:    func() k8sruntime.Object { return &k8sGitBranchList{} },
			},
		},
	}
}

func admissionregistrationAPIGroup() uatuk8s.APIGroup {
	return uatuk8s.APIGroup{
		GroupVersion: admissionregistrationv1.SchemeGroupVersion,
		AddToScheme:  admissionregistrationv1.AddToScheme,
		Resources: []uatuk8s.ResourceDef{
			{
				Plural:     "validatingadmissionpolicies",
				Singular:   "validatingadmissionpolicy",
				Namespaced: false,
				HasStatus:  true,
				NewObj:     func() k8sruntime.Object { return &admissionregistrationv1.ValidatingAdmissionPolicy{} },
				NewList:    func() k8sruntime.Object { return &admissionregistrationv1.ValidatingAdmissionPolicyList{} },
			},
			{
				Plural:     "validatingadmissionpolicybindings",
				Singular:   "validatingadmissionpolicybinding",
				Namespaced: false,
				HasStatus:  false,
				NewObj:     func() k8sruntime.Object { return &admissionregistrationv1.ValidatingAdmissionPolicyBinding{} },
				NewList:    func() k8sruntime.Object { return &admissionregistrationv1.ValidatingAdmissionPolicyBindingList{} },
			},
		},
	}
}
