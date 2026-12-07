//go:build !wasip1

package uatu

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"log/slog"
	"net"
	"net/http"
	"runtime"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/chainguard-dev/clog"
	"github.com/imjasonh/playground/kube"
	"github.com/imjasonh/playground/kube/k8s"
	uatuk8s "github.com/imjasonh/playground/uatu-k8s"
	uatu "github.com/imjasonh/playground/uatu/go"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	k8sruntime "k8s.io/apimachinery/pkg/runtime"
	"k8s.io/apimachinery/pkg/runtime/schema"
)

// --- In-process http.RoundTripper over uatuk8s.NewAPIServer (no sockets) ---

type roundTripFunc func(*http.Request) (*http.Response, error)

func (f roundTripFunc) RoundTrip(r *http.Request) (*http.Response, error) { return f(r) }

type pipeResponseWriter struct {
	ctx         context.Context
	header      http.Header
	pw          *io.PipeWriter
	wroteHeader chan struct{}
	headerOnce  sync.Once
	statusCode  int
}

func (w *pipeResponseWriter) Header() http.Header { return w.header }

func (w *pipeResponseWriter) finishHeader() {
	w.headerOnce.Do(func() {
		close(w.wroteHeader)
	})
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

func (w *pipeResponseWriter) Flush() {
	w.finishHeader()
}

func (w *pipeResponseWriter) Hijack() (net.Conn, *bufio.ReadWriter, error) {
	return nil, nil, http.ErrNotSupported
}

func (w *pipeResponseWriter) CloseNotify() <-chan bool {
	ch := make(chan bool, 1)
	go func() {
		<-w.ctx.Done()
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

type uatuK8sCluster struct {
	hub     *uatuk8s.StorageHub
	handler http.Handler

	mu          sync.Mutex
	partitioned map[string]bool
	onWrite     func(method, path string, statusCode int, reqBody, respBody []byte)
}

func newUatuK8sCluster(t *testing.T, extra ...uatuk8s.APIGroup) *uatuK8sCluster {
	t.Helper()
	hub := uatuk8s.NewStorageHub()
	opts := []uatuk8s.Option{
		uatuk8s.WithExtraGroup(crdAPIGroup()),
	}
	for _, g := range extra {
		opts = append(opts, uatuk8s.WithExtraGroup(g))
	}
	h, _, err := uatuk8s.NewAPIServer(hub, opts...)
	if err != nil {
		t.Fatalf("uatuk8s.NewAPIServer: %v", err)
	}
	c := &uatuK8sCluster{
		hub:         hub,
		handler:     withEstablishedCRDs(h),
		partitioned: map[string]bool{},
	}
	// Seed default namespace.
	if code, body, err := c.doJSON(t.Context(), http.MethodPost, "/api/v1/namespaces", "application/json", map[string]any{
		"apiVersion": "v1",
		"kind":       "Namespace",
		"metadata":   map[string]any{"name": "default"},
	}); err != nil || (code != http.StatusCreated && code != http.StatusConflict) {
		t.Fatalf("seed default namespace: code=%d err=%v body=%s", code, err, body)
	}
	return c
}

// withEstablishedCRDs wraps uatuk8s's handler so CustomResourceDefinitions
// created/patched via apiextensions.k8s.io/v1 immediately report
// Established=True on GET, allowing kube.Manager's real CRD installer to run.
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

type bufResponseWriter struct {
	header     http.Header
	buf        bytes.Buffer
	statusCode int
}

func (w *bufResponseWriter) Header() http.Header         { return w.header }
func (w *bufResponseWriter) WriteHeader(code int)        { w.statusCode = code }
func (w *bufResponseWriter) Write(p []byte) (int, error) { return w.buf.Write(p) }

func (c *uatuK8sCluster) SetPartitioned(replica string, partitioned bool) {
	c.mu.Lock()
	c.partitioned[replica] = partitioned
	c.mu.Unlock()
}

func (c *uatuK8sCluster) Transport(replica string) http.RoundTripper {
	return roundTripFunc(func(req *http.Request) (*http.Response, error) {
		c.mu.Lock()
		part := c.partitioned[replica]
		onWrite := c.onWrite
		c.mu.Unlock()
		if part {
			return nil, fmt.Errorf("replica %s partitioned from apiserver", replica)
		}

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

func (c *uatuK8sCluster) roundTrip(req *http.Request) (*http.Response, error) {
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
		ctx:         childCtx,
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

func (c *uatuK8sCluster) doJSON(ctx context.Context, method, urlPath, contentType string, body any) (int, []byte, error) {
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

func (c *uatuK8sCluster) getJSON(ctx context.Context, urlPath string, dst any) (int, error) {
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

// --- runtime.Object definitions for uatuk8s.WithExtraGroup ---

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

type k8sWidget struct {
	metav1.TypeMeta   `json:",inline"`
	metav1.ObjectMeta `json:"metadata,omitempty"`
	Spec              map[string]any `json:"spec,omitempty"`
	Status            map[string]any `json:"status,omitempty"`
}

func (o *k8sWidget) DeepCopyObject() k8sruntime.Object {
	if o == nil {
		return nil
	}
	raw, _ := json.Marshal(o)
	var out k8sWidget
	_ = json.Unmarshal(raw, &out)
	return &out
}

type k8sWidgetList struct {
	metav1.TypeMeta `json:",inline"`
	metav1.ListMeta `json:"metadata,omitempty"`
	Items           []k8sWidget `json:"items"`
}

func (o *k8sWidgetList) DeepCopyObject() k8sruntime.Object {
	if o == nil {
		return nil
	}
	out := *o
	o.ListMeta.DeepCopyInto(&out.ListMeta)
	if o.Items != nil {
		out.Items = make([]k8sWidget, len(o.Items))
		for i := range o.Items {
			out.Items[i] = *o.Items[i].DeepCopyObject().(*k8sWidget)
		}
	}
	return &out
}

type k8sLedger struct {
	metav1.TypeMeta   `json:",inline"`
	metav1.ObjectMeta `json:"metadata,omitempty"`
	Spec              map[string]any `json:"spec,omitempty"`
	Status            map[string]any `json:"status,omitempty"`
}

func (o *k8sLedger) DeepCopyObject() k8sruntime.Object {
	if o == nil {
		return nil
	}
	raw, _ := json.Marshal(o)
	var out k8sLedger
	_ = json.Unmarshal(raw, &out)
	return &out
}

type k8sLedgerList struct {
	metav1.TypeMeta `json:",inline"`
	metav1.ListMeta `json:"metadata,omitempty"`
	Items           []k8sLedger `json:"items"`
}

func (o *k8sLedgerList) DeepCopyObject() k8sruntime.Object {
	if o == nil {
		return nil
	}
	out := *o
	o.ListMeta.DeepCopyInto(&out.ListMeta)
	if o.Items != nil {
		out.Items = make([]k8sLedger, len(o.Items))
		for i := range o.Items {
			out.Items[i] = *o.Items[i].DeepCopyObject().(*k8sLedger)
		}
	}
	return &out
}

func uatuExampleAPIGroup() uatuk8s.APIGroup {
	gv := schema.GroupVersion{Group: "uatu.example.dev", Version: "v1"}
	return uatuk8s.APIGroup{
		GroupVersion: gv,
		AddToScheme: func(s *k8sruntime.Scheme) error {
			s.AddKnownTypeWithName(gv.WithKind("Widget"), &k8sWidget{})
			s.AddKnownTypeWithName(gv.WithKind("WidgetList"), &k8sWidgetList{})
			s.AddKnownTypeWithName(gv.WithKind("Ledger"), &k8sLedger{})
			s.AddKnownTypeWithName(gv.WithKind("LedgerList"), &k8sLedgerList{})
			metav1.AddToGroupVersion(s, gv)
			return nil
		},
		Resources: []uatuk8s.ResourceDef{
			{
				Plural:     "widgets",
				Singular:   "widget",
				Namespaced: true,
				HasStatus:  true,
				NewObj:     func() k8sruntime.Object { return &k8sWidget{} },
				NewList:    func() k8sruntime.Object { return &k8sWidgetList{} },
			},
			{
				Plural:     "ledgers",
				Singular:   "ledger",
				Namespaced: true,
				HasStatus:  true,
				NewObj:     func() k8sruntime.Object { return &k8sLedger{} },
				NewList:    func() k8sruntime.Object { return &k8sLedgerList{} },
			},
		},
	}
}

// TestUatuK8sReconcileSSAAndWatchList exercises kube's full reconcile loop
// (CRD install, WatchList, protobuf/JSON negotiation, Get/List deps, Own +
// orphan pruning, Apply field ownership/pruning, Finalize, shared /status
// ownership, and Eventf) against real k8s.io/apiserver (uatu-k8s) under
// storage faults, watch drops, and 410 Gone compaction.
func TestUatuK8sReconcileSSAAndWatchList(t *testing.T) {
	cluster := newUatuK8sCluster(t, uatuExampleAPIGroup())
	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	defer cancel()

	// Seed shared-target ConfigMap owned by ext-mgr.
	if code, body, err := cluster.doJSON(ctx, http.MethodPatch,
		"/api/v1/namespaces/default/configmaps/shared-target?fieldManager=ext-mgr&force=true",
		"application/apply-patch+yaml",
		map[string]any{
			"apiVersion": "v1",
			"kind":       "ConfigMap",
			"metadata": map[string]any{
				"name":        "shared-target",
				"namespace":   "default",
				"annotations": map[string]any{"ext/keep": "alive"},
			},
			"data": map[string]any{"ext": "preserved"},
		},
	); err != nil || code >= 300 {
		t.Fatalf("seed shared-target: code=%d err=%v body=%s", code, err, body)
	}

	rec := &widgetReconciler{
		active:       map[kube.Key]int{},
		extResources: map[string]bool{},
	}

	m := &kube.Manager{
		Name:            "widget-uatuk8s",
		Namespace:       "default",
		DisableProtobuf: uatu.Bool(), // test BOTH default protobuf negotiation and JSON!
		Transport:       cluster.Transport("replica-1"),
	}

	done := make(chan error, 1)
	go func() {
		done <- m.Run(ctx, kube.For[Widget](rec, kube.Workers(2), kube.Resync(0)))
	}()
	defer func() {
		cancel()
		if err := <-done; err != nil {
			t.Errorf("manager returned error: %v", err)
		}
	}()

	// Wait for kube's real CRD installation to complete.
	ok := waitUntil(t, 10*time.Second, func() bool {
		code, _ := cluster.getJSON(ctx, "/apis/apiextensions.k8s.io/v1/customresourcedefinitions/widgets.uatu.example.dev", nil)
		return code == http.StatusOK
	})
	uatu.Always(t, "uatuk8s_crd_installed", ok, "widgets CRD was not installed against uatu-k8s")

	widgetNames := []string{"w0", "w1"}
	srcNames := []string{"src0", "src1"}
	tags := []string{"", "a", "b"}
	notes := []string{"", "n1", "n2"}
	extNotes := map[string]string{}

	// Seed initial widget.
	if code, body, err := cluster.doJSON(ctx, http.MethodPost, "/apis/uatu.example.dev/v1/namespaces/default/widgets", "application/json", map[string]any{
		"apiVersion": "uatu.example.dev/v1",
		"kind":       "Widget",
		"metadata":   map[string]any{"name": "w0", "namespace": "default"},
		"spec": map[string]any{
			"children":  1,
			"applyNote": "init",
			"watchTag":  "a",
		},
	}); err != nil || code >= 300 {
		t.Fatalf("seed widget w0: code=%d err=%v body=%s", code, err, body)
	}

	const steps = 40
	for step := range steps {
		switch uatu.Intn(8) {
		case 0, 1:
			// Create or update a Widget via SSA (ext-spec manager).
			name := widgetNames[uatu.Intn(len(widgetNames))]
			children := uatu.Intn(3)
			note := notes[uatu.Intn(len(notes))]
			tag := tags[uatu.Intn(len(tags))]
			_, _, _ = cluster.doJSON(ctx, http.MethodPatch,
				"/apis/uatu.example.dev/v1/namespaces/default/widgets/"+name+"?fieldManager=ext-spec&force=true",
				"application/apply-patch+yaml",
				map[string]any{
					"apiVersion": "uatu.example.dev/v1",
					"kind":       "Widget",
					"metadata":   map[string]any{"name": name, "namespace": "default"},
					"spec": map[string]any{
						"children":  children,
						"applyNote": note,
						"watchTag":  tag,
					},
				},
			)
		case 2:
			// Delete a Widget (triggers Finalize + real DeletionTimestamp).
			name := widgetNames[uatu.Intn(len(widgetNames))]
			code, _, _ := cluster.doJSON(ctx, http.MethodDelete, "/apis/uatu.example.dev/v1/namespaces/default/widgets/"+name, "", nil)
			if code == http.StatusOK || code == http.StatusAccepted {
				delete(extNotes, name)
			}
		case 3:
			// Create/update/delete source ConfigMap.
			name := srcNames[uatu.Intn(len(srcNames))]
			if uatu.Intn(3) == 0 {
				_, _, _ = cluster.doJSON(ctx, http.MethodDelete, "/api/v1/namespaces/default/configmaps/"+name, "", nil)
			} else {
				tag := tags[1+uatu.Intn(len(tags)-1)]
				val := fmt.Sprintf("v%d", step)
				_, _, _ = cluster.doJSON(ctx, http.MethodPatch,
					"/api/v1/namespaces/default/configmaps/"+name+"?fieldManager=ext-src&force=true",
					"application/apply-patch+yaml",
					map[string]any{
						"apiVersion": "v1",
						"kind":       "ConfigMap",
						"metadata": map[string]any{
							"name":      name,
							"namespace": "default",
							"labels":    map[string]any{"tag": tag},
						},
						"data": map[string]any{"v": val},
					},
				)
			}
		case 4:
			// External status manager writes status.externalNote via real SSA.
			name := widgetNames[uatu.Intn(len(widgetNames))]
			note := fmt.Sprintf("ext-%d", step)
			var w k8sWidget
			if code, err := cluster.getJSON(ctx, "/apis/uatu.example.dev/v1/namespaces/default/widgets/"+name, &w); err == nil && code == http.StatusOK && w.DeletionTimestamp == nil {
				pcode, _, _ := cluster.doJSON(ctx, http.MethodPatch,
					"/apis/uatu.example.dev/v1/namespaces/default/widgets/"+name+"/status?fieldManager=ext-status&force=true",
					"application/apply-patch+yaml",
					map[string]any{
						"apiVersion": "uatu.example.dev/v1",
						"kind":       "Widget",
						"metadata":   map[string]any{"name": name, "namespace": "default"},
						"status":     map[string]any{"externalNote": note},
					},
				)
				if pcode == http.StatusOK {
					extNotes[name] = note
				}
			}
		case 5:
			// Inject storage faults via uatu-k8s StorageHub.
			pcts := []int32{0, 10, 25}
			cluster.hub.SetFaultPct(pcts[uatu.Intn(len(pcts))])
		case 6:
			// Drop a random watch stream.
			cluster.hub.DropRandomWatch()
		case 7:
			// Compact storage (forces 410 Gone relist on active watches).
			cluster.hub.CompactAll()
		}
		time.Sleep(15 * time.Millisecond)
	}

	// Clear faults and wait for full convergence.
	cluster.hub.SetFaultPct(0)

	var lastDiag string
	converged := waitUntil(t, 15*time.Second, func() bool {
		var wList struct {
			Items []Widget `json:"items"`
		}
		if code, err := cluster.getJSON(ctx, "/apis/uatu.example.dev/v1/namespaces/default/widgets", &wList); err != nil || code != http.StatusOK {
			lastDiag = fmt.Sprintf("list widgets: code=%d err=%v", code, err)
			return false
		}
		var cmList struct {
			Items []k8s.ConfigMap `json:"items"`
		}
		if code, err := cluster.getJSON(ctx, "/api/v1/namespaces/default/configmaps", &cmList); err != nil || code != http.StatusOK {
			lastDiag = fmt.Sprintf("list configmaps: code=%d err=%v", code, err)
			return false
		}
		cmByName := map[string]k8s.ConfigMap{}
		for _, cm := range cmList.Items {
			cmByName[cm.Name] = cm
		}

		// Check shared-target ConfigMap still preserves ext-mgr's annotation & data.
		shared, ok := cmByName["shared-target"]
		if !ok {
			lastDiag = "shared-target ConfigMap missing"
			return false
		}
		if shared.Annotations["ext/keep"] != "alive" || shared.Data["ext"] != "preserved" {
			lastDiag = fmt.Sprintf("shared-target clobbered external fields: anns=%v data=%v", shared.Annotations, shared.Data)
			return false
		}

		liveUIDs := map[string]bool{}
		for _, w := range wList.Items {
			if w.DeletionTimestamp != nil {
				lastDiag = fmt.Sprintf("widget %s still terminating (finalizers=%v)", w.Name, w.Finalizers)
				return false
			}
			liveUIDs[string(w.UID)] = true
			if w.Status.ObservedGeneration != w.Generation {
				lastDiag = fmt.Sprintf("widget %s observedGen=%d != gen=%d", w.Name, w.Status.ObservedGeneration, w.Generation)
				return false
			}
			synced := kube.FindCondition(w.Status.Conditions, "Synced")
			if synced == nil || synced.Status != kube.True {
				lastDiag = fmt.Sprintf("widget %s Synced=%v", w.Name, synced)
				return false
			}
			// Check MatchedSources.
			var wantSrc []string
			if w.Spec.WatchTag != "" {
				for _, cm := range cmList.Items {
					if cm.Labels["tag"] == w.Spec.WatchTag {
						wantSrc = append(wantSrc, cm.Name+"="+cm.Data["v"])
					}
				}
				slices.Sort(wantSrc)
			}
			if got := w.Status.MatchedSources; got != strings.Join(wantSrc, ",") {
				lastDiag = fmt.Sprintf("widget %s matchedSources=%q want %q", w.Name, got, strings.Join(wantSrc, ","))
				return false
			}
			// Check externalNote was not clobbered by widget controller's SSA status write.
			if wantExt, ok := extNotes[w.Name]; ok && w.Status.ExternalNote != wantExt {
				lastDiag = fmt.Sprintf("widget %s externalNote=%q want %q (clobbered by controller?)", w.Name, w.Status.ExternalNote, wantExt)
				return false
			}
			// Check owned children of this live owner UID (exact set, no orphans).
			// Note: uatu-k8s has no kube-controller-manager GC, so children of
			// previously deleted Widget UIDs are not garbage-collected.
			var owned []string
			for _, cm := range cmList.Items {
				if cm.Labels["owner"] == w.Name && cm.Labels[kube.OwnerUIDLabel] == w.UID {
					owned = append(owned, cm.Name)
				}
			}
			var wantOwned []string
			for i := range w.Spec.Children {
				wantOwned = append(wantOwned, fmt.Sprintf("%s-child-%d", w.Name, i))
			}
			slices.Sort(owned)
			slices.Sort(wantOwned)
			if !slices.Equal(owned, wantOwned) {
				lastDiag = fmt.Sprintf("widget %s owned=%v want %v", w.Name, owned, wantOwned)
				return false
			}
			// Check Apply annotation on shared-target.
			gotAnn := shared.Annotations["widget/"+w.Name]
			if gotAnn != w.Spec.ApplyNote {
				lastDiag = fmt.Sprintf("shared-target widget/%s=%q want %q", w.Name, gotAnn, w.Spec.ApplyNote)
				return false
			}
		}

		// Every finalized/deleted widget must have cleaned up its external resource.
		rec.mu.Lock()
		for uid := range rec.extResources {
			if !liveUIDs[uid] {
				rec.mu.Unlock()
				lastDiag = fmt.Sprintf("external resource %s leaked after widget deletion", uid)
				return false
			}
		}
		rec.mu.Unlock()
		return true
	})

	uatu.Always(t, "uatuk8s_converged", converged, "failed to converge against uatu-k8s: %s", lastDiag)
	rec.mu.Lock()
	concurrent := rec.concurrent
	rec.mu.Unlock()
	uatu.Always(t, "uatuk8s_no_concurrent_reconcile", !concurrent, "concurrent reconcile detected for same key")
}

// TestUatuK8sShardsAndLeaseHandover runs two kube.Manager replicas with
// Shards=2 against real coordination.k8s.io/v1 Leases on uatu-k8s under
// storage faults, watch drops, compaction, and replica partition.
func TestUatuK8sShardsAndLeaseHandover(t *testing.T) {
	if runtime.GOOS != "wasip1" && testing.Short() {
		t.Skip("sharding test uses 15s leaseDuration; run under uatu or without -short")
	}

	cluster := newUatuK8sCluster(t, uatuExampleAPIGroup())
	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	defer cancel()

	// Track monotonic status.applied on every /status PATCH synchronously!
	var mu sync.Mutex
	maxApplied := map[string]int{}
	regressed := false
	regressMsg := ""
	cluster.onWrite = func(method, p string, statusCode int, _, respBody []byte) {
		if method != http.MethodPatch || statusCode != http.StatusOK || !strings.HasSuffix(p, "/status") || !strings.Contains(p, "/ledgers/") {
			return
		}
		var l Ledger
		if err := json.Unmarshal(respBody, &l); err != nil {
			return
		}
		mu.Lock()
		defer mu.Unlock()
		if prev := maxApplied[l.Name]; l.Status.Applied < prev {
			regressed = true
			regressMsg = fmt.Sprintf("ledger %s status.applied regressed %d -> %d", l.Name, prev, l.Status.Applied)
		} else {
			maxApplied[l.Name] = l.Status.Applied
		}
	}

	state := &ledgerState{
		active:      map[kube.Key]string{},
		maxApplied:  map[string]int{},
		reconcilers: map[string]int{},
	}

	startReplica := func(id string) (context.CancelFunc, <-chan error) {
		rctx, rcancel := context.WithCancel(ctx)
		m := &kube.Manager{
			Name:           "ledger-uatuk8s",
			Namespace:      "default",
			Shards:         2,
			LeaseNamespace: "default",
			Transport:      cluster.Transport(id),
		}
		done := make(chan error, 1)
		go func() {
			done <- m.Run(rctx, kube.For[Ledger](&ledgerReconciler{replicaID: id, state: state}, kube.Workers(2), kube.Resync(0)))
		}()
		return rcancel, done
	}

	cancel1, done1 := startReplica("r1")
	cancel2, done2 := startReplica("r2")
	defer func() {
		cancel1()
		cancel2()
		<-done1
		<-done2
	}()

	// Wait for CRD install.
	ok := waitUntil(t, 10*time.Second, func() bool {
		code, _ := cluster.getJSON(ctx, "/apis/apiextensions.k8s.io/v1/customresourcedefinitions/ledgers.uatu.example.dev", nil)
		return code == http.StatusOK
	})
	uatu.Always(t, "uatuk8s_ledger_crd_installed", ok, "ledgers CRD was not installed")

	names := []string{"l0", "l1", "l2", "l3"}
	targets := map[string]int{}
	for _, name := range names {
		targets[name] = 2 + uatu.Intn(3)
		_, _, _ = cluster.doJSON(ctx, http.MethodPost, "/apis/uatu.example.dev/v1/namespaces/default/ledgers", "application/json", map[string]any{
			"apiVersion": "uatu.example.dev/v1",
			"kind":       "Ledger",
			"metadata":   map[string]any{"name": name, "namespace": "default"},
			"spec":       map[string]any{"target": targets[name]},
		})
	}

	// Inject faults + partition r1 briefly to force shard handover.
	cluster.hub.SetFaultPct(15)
	time.Sleep(100 * time.Millisecond)
	cluster.hub.DropRandomWatch()
	cluster.SetPartitioned("r1", true)
	time.Sleep(200 * time.Millisecond)
	cluster.hub.CompactAll()
	cluster.SetPartitioned("r1", false)
	cluster.hub.SetFaultPct(0)

	// Bump targets after handover.
	for _, name := range names {
		targets[name] += 2
		_, _, _ = cluster.doJSON(ctx, http.MethodPatch,
			"/apis/uatu.example.dev/v1/namespaces/default/ledgers/"+name+"?fieldManager=ext&force=true",
			"application/apply-patch+yaml",
			map[string]any{
				"apiVersion": "uatu.example.dev/v1",
				"kind":       "Ledger",
				"metadata":   map[string]any{"name": name, "namespace": "default"},
				"spec":       map[string]any{"target": targets[name]},
			},
		)
	}

	var diag string
	converged := waitUntil(t, 25*time.Second, func() bool {
		var list struct {
			Items []Ledger `json:"items"`
		}
		if code, err := cluster.getJSON(ctx, "/apis/uatu.example.dev/v1/namespaces/default/ledgers", &list); err != nil || code != http.StatusOK {
			diag = fmt.Sprintf("list ledgers: code=%d err=%v", code, err)
			return false
		}
		if len(list.Items) != len(names) {
			diag = fmt.Sprintf("got %d ledgers want %d", len(list.Items), len(names))
			return false
		}
		for _, l := range list.Items {
			if l.Status.Applied != targets[l.Name] {
				diag = fmt.Sprintf("ledger %s applied=%d want %d", l.Name, l.Status.Applied, targets[l.Name])
				return false
			}
		}
		return true
	})

	uatu.Always(t, "uatuk8s_shards_converged", converged, "shards failed to converge: %s", diag)
	mu.Lock()
	reg, rmsg := regressed, regressMsg
	mu.Unlock()
	uatu.Always(t, "uatuk8s_shards_monotonic", !reg, "status regression detected: %s", rmsg)
}

// partialCM is a metadata-only view of ConfigMap (triggers PartialObjectMetadata
// Accept headers and protobuf/JSON content negotiation against real k8s.io/apiserver).
type partialCM struct {
	kube.Object `kube:"apiVersion=v1,kind=ConfigMap,plural=configmaps,scope=Namespaced"`
}

type builtinReconciler struct {
	mu      sync.Mutex
	applied int
}

func (r *builtinReconciler) Reconcile(ctx context.Context, cm *k8s.ConfigMap) error {
	// 1. Metadata-only list (PartialObjectMetadata).
	metas := kube.List[partialCM](ctx, kube.InNamespace(cm.Namespace))
	_ = metas

	// 2. Apply a built-in apps/v1 Deployment WITH /status subresource!
	replicas := int32(1)
	ready := int32(0)
	if cm.Data["ready"] == "true" {
		ready = 1
	}
	dep := &k8s.Deployment{
		Object: kube.Object{
			ObjectMeta: kube.ObjectMeta{
				Namespace: cm.Namespace,
				Name:      "dep-" + cm.Name,
				Labels:    map[string]string{"app": cm.Name},
			},
		},
		Spec: k8s.DeploymentSpec{
			Replicas: &replicas,
			Selector: &k8s.LabelSelector{MatchLabels: map[string]string{"app": cm.Name}},
			Template: k8s.PodTemplateSpec{
				Metadata: k8s.TemplateMeta{Labels: map[string]string{"app": cm.Name}},
				Spec:     k8s.PodSpec{Containers: []k8s.Container{{Name: "c", Image: "busybox"}}},
			},
		},
		Status: k8s.DeploymentStatus{
			ReadyReplicas: ready,
		},
	}
	kube.Apply(ctx, dep)

	// 3. Emit an event to real events.k8s.io/v1.
	kube.Eventf(ctx, kube.Normal, "SyncedDeployment", "synced dep-%s ready=%d", cm.Name, ready)

	// 4. Delete scratch ConfigMap with UID precondition when requested.
	if cm.Data["deleteScratch"] == "true" {
		if scratch := kube.Get[k8s.ConfigMap](ctx, cm.Namespace, "scratch-"+cm.Name); scratch != nil {
			kube.Delete(ctx, scratch)
		}
	}

	r.mu.Lock()
	r.applied++
	r.mu.Unlock()
	return nil
}

// TestUatuK8sBuiltinsPartialMetaAndApplyStatus exercises built-in Kubernetes
// resources (v1 ConfigMap with WatchSelector, PartialObjectMetadata, apps/v1
// Deployment with kube.Apply status subresource, kube.Delete UID
// preconditions, and events.k8s.io/v1 Eventf) against real k8s.io/apiserver
// (uatu-k8s) with both protobuf and JSON negotiation under storage faults,
// watch drops, and 410 Gone compaction.
func TestUatuK8sBuiltinsPartialMetaAndApplyStatus(t *testing.T) {
	cluster := newUatuK8sCluster(t)
	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	defer cancel()

	names := []string{"b0", "b1"}
	for _, name := range names {
		if code, body, err := cluster.doJSON(ctx, http.MethodPost, "/apis/apps/v1/namespaces/default/deployments", "application/json", map[string]any{
			"apiVersion": "apps/v1",
			"kind":       "Deployment",
			"metadata":   map[string]any{"name": "dep-" + name, "namespace": "default"},
			"spec": map[string]any{
				"replicas": 1,
				"selector": map[string]any{"matchLabels": map[string]any{"app": name}},
				"template": map[string]any{
					"metadata": map[string]any{"labels": map[string]any{"app": name}},
					"spec":     map[string]any{"containers": []map[string]any{{"name": "c", "image": "busybox"}}},
				},
			},
		}); err != nil || code >= 300 {
			t.Fatalf("seed dep-%s: code=%d err=%v body=%s", name, code, err, body)
		}
	}

	rec := &builtinReconciler{}
	m := &kube.Manager{
		Name:            "builtins-uatuk8s",
		Namespace:       "default",
		DisableProtobuf: uatu.Bool(),
		Transport:       cluster.Transport("r1"),
	}

	done := make(chan error, 1)
	go func() {
		done <- m.Run(ctx, kube.For[k8s.ConfigMap](rec,
			kube.Named("cm-builtins"),
			kube.WatchSelector("managed=yes"),
			kube.Workers(2),
			kube.Resync(0),
		))
	}()
	defer func() {
		cancel()
		if err := <-done; err != nil {
			t.Errorf("manager returned error: %v", err)
		}
	}()

	wantReady := map[string]int32{}
	for range 24 {
		switch uatu.Intn(7) {
		case 0, 1:
			name := names[uatu.Intn(len(names))]
			ready := uatu.Bool()
			readyStr := "false"
			wantReady[name] = 0
			if ready {
				readyStr = "true"
				wantReady[name] = 1
			}
			delScratch := "false"
			if uatu.Bool() {
				delScratch = "true"
			}
			_, _, _ = cluster.doJSON(ctx, http.MethodPatch,
				"/api/v1/namespaces/default/configmaps/"+name+"?fieldManager=ext&force=true",
				"application/apply-patch+yaml",
				map[string]any{
					"apiVersion": "v1",
					"kind":       "ConfigMap",
					"metadata": map[string]any{
						"name":      name,
						"namespace": "default",
						"labels":    map[string]any{"managed": "yes"},
					},
					"data": map[string]any{"ready": readyStr, "deleteScratch": delScratch},
				},
			)
		case 2:
			// Create a scratch ConfigMap for kube.Delete to remove.
			name := names[uatu.Intn(len(names))]
			_, _, _ = cluster.doJSON(ctx, http.MethodPost, "/api/v1/namespaces/default/configmaps", "application/json", map[string]any{
				"apiVersion": "v1",
				"kind":       "ConfigMap",
				"metadata":   map[string]any{"name": "scratch-" + name, "namespace": "default"},
			})
		case 3:
			// Flip a ConfigMap out of WatchSelector and back.
			name := names[uatu.Intn(len(names))]
			val := "yes"
			if uatu.Bool() {
				val = "no"
			}
			_, _, _ = cluster.doJSON(ctx, http.MethodPatch,
				"/api/v1/namespaces/default/configmaps/"+name+"?fieldManager=ext-lbl&force=true",
				"application/apply-patch+yaml",
				map[string]any{
					"apiVersion": "v1",
					"kind":       "ConfigMap",
					"metadata": map[string]any{
						"name":      name,
						"namespace": "default",
						"labels":    map[string]any{"managed": val},
					},
				},
			)
		case 4:
			cluster.hub.SetFaultPct(int32([]int{0, 15, 25}[uatu.Intn(3)]))
		case 5:
			cluster.hub.DropRandomWatch()
		case 6:
			cluster.hub.CompactAll()
		}
		time.Sleep(15 * time.Millisecond)
	}

	// Ensure both ConfigMaps are back in WatchSelector and faults are cleared.
	cluster.hub.SetFaultPct(0)
	for _, name := range names {
		readyStr := "false"
		if wantReady[name] == 1 {
			readyStr = "true"
		}
		_, _, _ = cluster.doJSON(ctx, http.MethodPatch,
			"/api/v1/namespaces/default/configmaps/"+name+"?fieldManager=ext&force=true",
			"application/apply-patch+yaml",
			map[string]any{
				"apiVersion": "v1",
				"kind":       "ConfigMap",
				"metadata": map[string]any{
					"name":      name,
					"namespace": "default",
					"labels":    map[string]any{"managed": "yes"},
				},
				"data": map[string]any{"ready": readyStr, "deleteScratch": "true"},
			},
		)
	}

	var diag string
	converged := waitUntil(t, 12*time.Second, func() bool {
		for _, name := range names {
			var dep k8s.Deployment
			code, err := cluster.getJSON(ctx, "/apis/apps/v1/namespaces/default/deployments/dep-"+name, &dep)
			if err != nil || code != http.StatusOK {
				diag = fmt.Sprintf("dep-%s: code=%d err=%v", name, code, err)
				return false
			}
			if dep.Status.ReadyReplicas != wantReady[name] {
				diag = fmt.Sprintf("dep-%s readyReplicas=%d want %d", name, dep.Status.ReadyReplicas, wantReady[name])
				return false
			}
			// Scratch ConfigMap must be deleted.
			if sc, _ := cluster.getJSON(ctx, "/api/v1/namespaces/default/configmaps/scratch-"+name, nil); sc != http.StatusNotFound {
				diag = fmt.Sprintf("scratch-%s still exists (code=%d)", name, sc)
				return false
			}
		}
		return true
	})
	uatu.Always(t, "uatuk8s_builtins_converged", converged, "builtins test failed to converge: %s", diag)
}
