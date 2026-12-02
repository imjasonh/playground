package uatu

import (
	"bytes"
	"context"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	jsonpatch "github.com/evanphx/json-patch/v5"
	apierrors "k8s.io/apimachinery/pkg/api/errors"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/apis/meta/v1/unstructured"
	"k8s.io/apimachinery/pkg/fields"
	"k8s.io/apimachinery/pkg/labels"
	"k8s.io/apimachinery/pkg/runtime"
	"k8s.io/apimachinery/pkg/runtime/schema"
	"k8s.io/apimachinery/pkg/types"
	"k8s.io/apimachinery/pkg/util/managedfields"
	"k8s.io/kube-openapi/pkg/validation/spec"
	"sigs.k8s.io/structured-merge-diff/v6/fieldpath"
)

// apiServer is an in-process Kubernetes API server backed by real Kubernetes
// apimachinery packages (managedfields / structured-merge-diff for Server-Side
// Apply, labels, fields, api/errors, unstructured, and evanphx/json-patch).
//
// It implements http.RoundTripper directly (no TCP sockets) so it runs
// identically under GOOS=wasip1 GOARCH=wasm (uatu) and native go test -race.
type apiServer struct {
	mu sync.Mutex

	// resources maps GVR -> resource metadata (discovery + subresources).
	resources map[schema.GroupVersionResource]resourceDef
	// objects maps GVR -> key ("ns/name" or "name") -> stored object.
	objects map[schema.GroupVersionResource]map[string]*unstructured.Unstructured
	// fieldManagers caches real k8s managedfields.FieldManager per GVR+subresource.
	fieldManagers map[fmKey]*managedfields.FieldManager
	// typeConverters caches real k8s managedfields.TypeConverter per GVR.
	typeConverters map[schema.GroupVersionResource]managedfields.TypeConverter

	rv        int64
	compactRV int64
	nextUID   int64
	history   []historyEvent
	watchers  map[*watchStream]struct{}

	// Fault injection and observation controls.
	streamingLists   bool
	cutStreamingList int // if > 0, cut the next N streaming lists before initial-events-end bookmark
	ambiguousWrite   func(clientID string, r *http.Request) *apierrors.StatusError
	latency          time.Duration
	lagClients       map[string]bool
	lagGVRs          map[schema.GroupVersionResource]bool
	faultFn          func(clientID string, r *http.Request) *apierrors.StatusError
	onWrite          func(gvr schema.GroupVersionResource, subresource string, oldObj, newObj *unstructured.Unstructured)
	stats            apiStats
}

type apiStats struct {
	Requests       int
	Watches        int
	StreamingLists int
	Lists          int
	Writes         int
	GoneErrors     int
	Conflicts      int
}

type resourceDef struct {
	gvr        schema.GroupVersionResource
	kind       string
	singular   string
	namespaced bool
	hasStatus  bool
}

type fmKey struct {
	gvr         schema.GroupVersionResource
	subresource string
}

type historyEvent struct {
	rv        int64
	gvr       schema.GroupVersionResource
	key       string
	eventType string // ADDED, MODIFIED, DELETED
	oldObj    *unstructured.Unstructured
	newObj    *unstructured.Unstructured
}

func newAPIServer() *apiServer {
	s := &apiServer{
		resources:      map[schema.GroupVersionResource]resourceDef{},
		objects:        map[schema.GroupVersionResource]map[string]*unstructured.Unstructured{},
		fieldManagers:  map[fmKey]*managedfields.FieldManager{},
		typeConverters: map[schema.GroupVersionResource]managedfields.TypeConverter{},
		watchers:       map[*watchStream]struct{}{},
		streamingLists: true,
		lagClients:     map[string]bool{},
		lagGVRs:        map[schema.GroupVersionResource]bool{},
	}
	// Register built-in resources that kube controllers and tests use.
	builtins := []resourceDef{
		{gvr: schema.GroupVersionResource{Version: "v1", Resource: "configmaps"}, kind: "ConfigMap", singular: "configmap", namespaced: true, hasStatus: false},
		{gvr: schema.GroupVersionResource{Version: "v1", Resource: "secrets"}, kind: "Secret", singular: "secret", namespaced: true, hasStatus: false},
		{gvr: schema.GroupVersionResource{Version: "v1", Resource: "namespaces"}, kind: "Namespace", singular: "namespace", namespaced: false, hasStatus: true},
		{gvr: schema.GroupVersionResource{Version: "v1", Resource: "pods"}, kind: "Pod", singular: "pod", namespaced: true, hasStatus: true},
		{gvr: schema.GroupVersionResource{Version: "v1", Resource: "services"}, kind: "Service", singular: "service", namespaced: true, hasStatus: true},
		{gvr: schema.GroupVersionResource{Group: "apps", Version: "v1", Resource: "deployments"}, kind: "Deployment", singular: "deployment", namespaced: true, hasStatus: true},
		{gvr: schema.GroupVersionResource{Group: "coordination.k8s.io", Version: "v1", Resource: "leases"}, kind: "Lease", singular: "lease", namespaced: true, hasStatus: false},
		{gvr: schema.GroupVersionResource{Group: "events.k8s.io", Version: "v1", Resource: "events"}, kind: "Event", singular: "event", namespaced: true, hasStatus: false},
		{gvr: schema.GroupVersionResource{Group: "apiextensions.k8s.io", Version: "v1", Resource: "customresourcedefinitions"}, kind: "CustomResourceDefinition", singular: "customresourcedefinition", namespaced: false, hasStatus: true},
		{gvr: schema.GroupVersionResource{Group: "admissionregistration.k8s.io", Version: "v1", Resource: "validatingwebhookconfigurations"}, kind: "ValidatingWebhookConfiguration", singular: "validatingwebhookconfiguration", namespaced: false, hasStatus: false},
		{gvr: schema.GroupVersionResource{Group: "admissionregistration.k8s.io", Version: "v1", Resource: "mutatingwebhookconfigurations"}, kind: "MutatingWebhookConfiguration", singular: "mutatingwebhookconfiguration", namespaced: false, hasStatus: false},
	}
	for _, d := range builtins {
		s.resources[d.gvr] = d
		s.objects[d.gvr] = map[string]*unstructured.Unstructured{}
	}
	return s
}

// Transport returns an http.RoundTripper bound to clientID so watch lag and
// per-client faults can target individual replicas.
func (s *apiServer) Transport(clientID string) http.RoundTripper {
	return &clientTransport{s: s, clientID: clientID}
}

type clientTransport struct {
	s        *apiServer
	clientID string
}

func (t *clientTransport) RoundTrip(req *http.Request) (*http.Response, error) {
	return t.s.roundTrip(t.clientID, req)
}

// --- Fault injection & inspection methods ---

func (s *apiServer) SetStreamingLists(enabled bool) {
	s.mu.Lock()
	s.streamingLists = enabled
	s.mu.Unlock()
}

func (s *apiServer) SetFault(fn func(clientID string, r *http.Request) *apierrors.StatusError) {
	s.mu.Lock()
	s.faultFn = fn
	s.mu.Unlock()
}

func (s *apiServer) SetOnWrite(fn func(gvr schema.GroupVersionResource, subresource string, oldObj, newObj *unstructured.Unstructured)) {
	s.mu.Lock()
	s.onWrite = fn
	s.mu.Unlock()
}

func (s *apiServer) SetWatchLag(clientID string, lag bool) {
	s.mu.Lock()
	if lag {
		s.lagClients[clientID] = true
	} else {
		delete(s.lagClients, clientID)
	}
	var flush []*watchStream
	for w := range s.watchers {
		if w.clientID == clientID {
			flush = append(flush, w)
		}
	}
	s.mu.Unlock()
	if !lag {
		for _, w := range flush {
			w.setLag(false)
		}
	} else {
		for _, w := range flush {
			w.setLag(true)
		}
	}
}

// SetWatchLagGVR pauses or resumes watch delivery for a single GVR across all
// clients, simulating per-resource watch cache lag in kube-apiserver.
func (s *apiServer) SetWatchLagGVR(gvr schema.GroupVersionResource, lag bool) {
	s.mu.Lock()
	if lag {
		s.lagGVRs[gvr] = true
	} else {
		delete(s.lagGVRs, gvr)
	}
	var affected []*watchStream
	for w := range s.watchers {
		if w.gvr == gvr {
			affected = append(affected, w)
		}
	}
	s.mu.Unlock()
	for _, w := range affected {
		w.setLag(lag || s.isClientLagged(w.clientID))
	}
}

func (s *apiServer) isClientLagged(clientID string) bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.lagClients[clientID]
}

// Compact advances the compaction watermark past the current resourceVersion,
// causing older watch resumes and list continue tokens to receive 410 Expired.
func (s *apiServer) Compact() {
	s.mu.Lock()
	s.rv++
	s.compactRV = s.rv
	// Keep only history at or after compactRV.
	idx := len(s.history)
	for i, ev := range s.history {
		if ev.rv > s.compactRV {
			idx = i
			break
		}
	}
	s.history = s.history[idx:]
	s.mu.Unlock()
}

// DropWatches closes all active watch streams (simulating server/proxy cuts).
func (s *apiServer) DropWatches() {
	s.mu.Lock()
	ws := make([]*watchStream, 0, len(s.watchers))
	for w := range s.watchers {
		ws = append(ws, w)
	}
	s.mu.Unlock()
	for _, w := range ws {
		w.close()
	}
}

// SetAmbiguousWrite installs a hook that, when it returns a non-nil StatusError
// for a write request, commits the write to storage and emits watch events as
// normal, then returns that error to the caller (simulating a 504/reset after
// etcd commit).
func (s *apiServer) SetAmbiguousWrite(fn func(clientID string, r *http.Request) *apierrors.StatusError) {
	s.mu.Lock()
	s.ambiguousWrite = fn
	s.mu.Unlock()
}

// SetLatency injects artificial latency on non-watch requests (respecting
// request context cancellation, so client/sharder timeouts fire realistically).
func (s *apiServer) SetLatency(d time.Duration) {
	s.mu.Lock()
	s.latency = d
	s.mu.Unlock()
}

// SetCutStreamingLists causes the next n streaming lists (sendInitialEvents)
// to close mid-stream before sending the k8s.io/initial-events-end bookmark.
func (s *apiServer) SetCutStreamingLists(n int) {
	s.mu.Lock()
	s.cutStreamingList = n
	s.mu.Unlock()
}

// SendWatchError sends an in-band Kubernetes ERROR watch event on all active
// watch streams and closes them (e.g., 410 Expired or 500 InternalError).
func (s *apiServer) SendWatchError(se *apierrors.StatusError) {
	st := se.ErrStatus
	st.TypeMeta = metav1.TypeMeta{APIVersion: "v1", Kind: "Status"}
	frame := encodeRawWatchEvent("ERROR", st)
	s.mu.Lock()
	ws := make([]*watchStream, 0, len(s.watchers))
	for w := range s.watchers {
		ws = append(ws, w)
	}
	s.mu.Unlock()
	for _, w := range ws {
		w.enqueueAndClose(frame)
	}
}

// CorruptWatches injects a truncated JSON frame into all active watch streams
// and closes them, simulating a proxy reset mid-event (io.ErrUnexpectedEOF).
func (s *apiServer) CorruptWatches() {
	truncated := []byte(`{"type":"MODIFIED","object":{"metadata":{"name":"trunc`)
	s.mu.Lock()
	ws := make([]*watchStream, 0, len(s.watchers))
	for w := range s.watchers {
		ws = append(ws, w)
	}
	s.mu.Unlock()
	for _, w := range ws {
		w.enqueueAndClose(truncated)
	}
}

// Stats returns a snapshot of API server counters.
func (s *apiServer) Stats() apiStats {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.stats
}

// GetObject returns a deep copy of the stored object, or nil if absent.
func (s *apiServer) GetObject(gvr schema.GroupVersionResource, ns, name string) *unstructured.Unstructured {
	s.mu.Lock()
	defer s.mu.Unlock()
	o := s.objects[gvr][objKey(ns, name)]
	if o == nil {
		return nil
	}
	return o.DeepCopy()
}

// ListObjects returns deep copies of all stored objects of gvr.
func (s *apiServer) ListObjects(gvr schema.GroupVersionResource) []*unstructured.Unstructured {
	s.mu.Lock()
	defer s.mu.Unlock()
	m := s.objects[gvr]
	out := make([]*unstructured.Unstructured, 0, len(m))
	for _, o := range m {
		out = append(out, o.DeepCopy())
	}
	slices.SortFunc(out, func(a, b *unstructured.Unstructured) int {
		return strings.Compare(objKey(a.GetNamespace(), a.GetName()), objKey(b.GetNamespace(), b.GetName()))
	})
	return out
}

// SeedCreate creates an object directly (as an external client) with full
// server semantics (UID, RV, generation, managedFields, watch event).
func (s *apiServer) SeedCreate(gvr schema.GroupVersionResource, obj *unstructured.Unstructured, manager string) (*unstructured.Unstructured, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.createLocked(gvr, obj.GetNamespace(), obj, manager)
}

// SeedApply applies an object (or status subresource) as an external fieldManager.
func (s *apiServer) SeedApply(gvr schema.GroupVersionResource, ns, name, subresource, manager string, force bool, patch *unstructured.Unstructured) (*unstructured.Unstructured, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.applyLocked(gvr, ns, name, subresource, manager, force, patch)
}

// SeedDelete deletes an object directly (as an external client), respecting finalizers.
func (s *apiServer) SeedDelete(gvr schema.GroupVersionResource, ns, name string, opts metav1.DeleteOptions) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	_, err := s.deleteLocked(gvr, ns, name, opts)
	return err
}

// SeedRaw stores an object directly into etcd-like storage bypassing SMD schema
// validation (simulating an undecodable / schema-drifted object in etcd) and
// emits the corresponding ADDED/MODIFIED watch event.
func (s *apiServer) SeedRaw(gvr schema.GroupVersionResource, obj *unstructured.Unstructured) {
	s.mu.Lock()
	defer s.mu.Unlock()
	def := s.resources[gvr]
	c := obj.DeepCopy()
	c.SetAPIVersion(gvr.GroupVersion().String())
	c.SetKind(def.kind)
	key := objKey(c.GetNamespace(), c.GetName())
	live := s.objects[gvr][key]
	if live == nil {
		c.SetUID(s.newUIDLocked())
		c.SetGeneration(1)
		c.SetResourceVersion(s.nextRVLocked())
		s.objects[gvr][key] = c.DeepCopy()
		s.emitLocked(gvr, key, "ADDED", nil, c)
		return
	}
	c.SetUID(live.GetUID())
	c.SetGeneration(live.GetGeneration() + 1)
	c.SetResourceVersion(s.nextRVLocked())
	s.objects[gvr][key] = c.DeepCopy()
	s.emitLocked(gvr, key, "MODIFIED", live, c)
}

// RunGC simulates kube-controller-manager's garbage collector: any object with
// at least one ownerReference where NONE of its owners still exist (matching
// UID) is deleted (respecting finalizers).
func (s *apiServer) RunGC() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	liveUIDs := map[types.UID]struct{}{}
	for _, byKey := range s.objects {
		for _, o := range byKey {
			if uid := o.GetUID(); uid != "" {
				liveUIDs[uid] = struct{}{}
			}
		}
	}
	type target struct {
		gvr      schema.GroupVersionResource
		ns, name string
	}
	var toDelete []target
	for gvr, byKey := range s.objects {
		for _, o := range byKey {
			refs := o.GetOwnerReferences()
			if len(refs) == 0 || o.GetDeletionTimestamp() != nil {
				continue
			}
			alive := false
			for _, ref := range refs {
				if _, ok := liveUIDs[ref.UID]; ok {
					alive = true
					break
				}
			}
			if !alive {
				toDelete = append(toDelete, target{gvr: gvr, ns: o.GetNamespace(), name: o.GetName()})
			}
		}
	}
	deleted := 0
	for _, t := range toDelete {
		if _, err := s.deleteLocked(t.gvr, t.ns, t.name, metav1.DeleteOptions{}); err == nil {
			deleted++
		}
	}
	return deleted
}

// --- HTTP RoundTripper dispatch ---

func (s *apiServer) roundTrip(clientID string, req *http.Request) (*http.Response, error) {
	if err := req.Context().Err(); err != nil {
		return nil, err
	}

	s.mu.Lock()
	s.stats.Requests++
	faultFn := s.faultFn
	ambigFn := s.ambiguousWrite
	lat := s.latency
	s.mu.Unlock()

	if lat > 0 && req.URL.Query().Get("watch") != "1" && req.URL.Query().Get("watch") != "true" {
		t := time.NewTimer(lat)
		select {
		case <-t.C:
		case <-req.Context().Done():
			t.Stop()
			return nil, req.Context().Err()
		}
	}

	if faultFn != nil {
		if se := faultFn(clientID, req); se != nil {
			return statusResponse(req, se), nil
		}
	}

	path := req.URL.Path
	// Discovery endpoints: /api/v1 or /apis/<group>/<version>
	if req.Method == http.MethodGet {
		if gv, ok := parseDiscoveryPath(path); ok {
			return s.handleDiscovery(req, gv), nil
		}
	}

	gvr, ns, name, sub, ok := parseResourcePath(path)
	if !ok {
		return statusResponse(req, apierrors.NewNotFound(schema.GroupResource{Resource: path}, "")), nil
	}

	q := req.URL.Query()
	if req.Method == http.MethodGet && (q.Get("watch") == "1" || q.Get("watch") == "true") {
		return s.handleWatch(clientID, req, gvr, ns, q), nil
	}

	var body []byte
	if req.Body != nil {
		var err error
		body, err = io.ReadAll(req.Body)
		req.Body.Close()
		if err != nil {
			return nil, err
		}
	}

	s.mu.Lock()
	defer s.mu.Unlock()

	if _, exists := s.resources[gvr]; !exists {
		return statusResponse(req, apierrors.NewNotFound(gvr.GroupResource(), name)), nil
	}
	if sub != "" && sub != "status" {
		return statusResponse(req, apierrors.NewNotFound(gvr.GroupResource(), name+"/"+sub)), nil
	}
	if sub == "status" && !s.resources[gvr].hasStatus {
		return statusResponse(req, apierrors.NewNotFound(gvr.GroupResource(), name+"/status")), nil
	}

	var resp *http.Response
	isWrite := false
	switch req.Method {
	case http.MethodGet:
		if name == "" {
			return s.handleListLocked(req, gvr, ns, q), nil
		}
		return s.handleGetLocked(req, gvr, ns, name), nil
	case http.MethodPost:
		isWrite = true
		s.stats.Writes++
		var obj unstructured.Unstructured
		if err := obj.UnmarshalJSON(body); err != nil {
			return statusResponse(req, apierrors.NewBadRequest(err.Error())), nil
		}
		created, err := s.createLocked(gvr, ns, &obj, req.URL.Query().Get("fieldManager"))
		if err != nil {
			return s.errResponseLocked(req, err), nil
		}
		resp = jsonResponse(req, http.StatusCreated, created.Object)
	case http.MethodPut:
		isWrite = true
		s.stats.Writes++
		var obj unstructured.Unstructured
		if err := obj.UnmarshalJSON(body); err != nil {
			return statusResponse(req, apierrors.NewBadRequest(err.Error())), nil
		}
		updated, err := s.updateLocked(gvr, ns, name, sub, &obj, req.URL.Query().Get("fieldManager"))
		if err != nil {
			return s.errResponseLocked(req, err), nil
		}
		resp = jsonResponse(req, http.StatusOK, updated.Object)
	case http.MethodPatch:
		isWrite = true
		s.stats.Writes++
		ct := strings.Split(req.Header.Get("Content-Type"), ";")[0]
		updated, err := s.patchLocked(gvr, ns, name, sub, ct, q, body)
		if err != nil {
			return s.errResponseLocked(req, err), nil
		}
		resp = jsonResponse(req, http.StatusOK, updated.Object)
	case http.MethodDelete:
		isWrite = true
		s.stats.Writes++
		var opts metav1.DeleteOptions
		if len(body) > 0 {
			_ = json.Unmarshal(body, &opts)
		}
		respObj, err := s.deleteLocked(gvr, ns, name, opts)
		if err != nil {
			return s.errResponseLocked(req, err), nil
		}
		resp = jsonResponse(req, http.StatusOK, respObj)
	default:
		return statusResponse(req, apierrors.NewMethodNotSupported(gvr.GroupResource(), req.Method)), nil
	}
	if isWrite && ambigFn != nil {
		if se := ambigFn(clientID, req); se != nil {
			// Write ALREADY committed above; return error to caller!
			return statusResponse(req, se), nil
		}
	}
	return resp, nil
}

func (s *apiServer) errResponseLocked(req *http.Request, err error) *http.Response {
	if se, ok := err.(*apierrors.StatusError); ok {
		if se.ErrStatus.Code == http.StatusConflict {
			s.stats.Conflicts++
		}
		if se.ErrStatus.Code == http.StatusGone {
			s.stats.GoneErrors++
		}
		return statusResponse(req, se)
	}
	return statusResponse(req, apierrors.NewInternalError(err))
}

func (s *apiServer) handleDiscovery(req *http.Request, gv schema.GroupVersion) *http.Response {
	s.mu.Lock()
	defer s.mu.Unlock()
	var list []metav1.APIResource
	for _, d := range s.resources {
		if d.gvr.Group != gv.Group || d.gvr.Version != gv.Version {
			continue
		}
		list = append(list, metav1.APIResource{
			Name:         d.gvr.Resource,
			SingularName: d.singular,
			Namespaced:   d.namespaced,
			Kind:         d.kind,
			Verbs:        metav1.Verbs{"get", "list", "watch", "create", "update", "patch", "delete"},
		})
		if d.hasStatus {
			list = append(list, metav1.APIResource{
				Name:       d.gvr.Resource + "/status",
				Namespaced: d.namespaced,
				Kind:       d.kind,
				Verbs:      metav1.Verbs{"get", "update", "patch"},
			})
		}
	}
	if len(list) == 0 {
		return statusResponse(req, apierrors.NewNotFound(schema.GroupResource{Group: gv.Group, Resource: gv.Version}, ""))
	}
	slices.SortFunc(list, func(a, b metav1.APIResource) int {
		return strings.Compare(a.Name, b.Name)
	})
	return jsonResponse(req, http.StatusOK, metav1.APIResourceList{
		TypeMeta:     metav1.TypeMeta{APIVersion: "v1", Kind: "APIResourceList"},
		GroupVersion: gv.String(),
		APIResources: list,
	})
}

func (s *apiServer) handleGetLocked(req *http.Request, gvr schema.GroupVersionResource, ns, name string) *http.Response {
	o := s.objects[gvr][objKey(ns, name)]
	if o == nil {
		return statusResponse(req, apierrors.NewNotFound(gvr.GroupResource(), name))
	}
	if wantsPartialMeta(req.Header.Get("Accept")) {
		return jsonResponse(req, http.StatusOK, toPartialMeta(o))
	}
	return jsonResponse(req, http.StatusOK, o.Object)
}

func (s *apiServer) handleListLocked(req *http.Request, gvr schema.GroupVersionResource, ns string, q url.Values) *http.Response {
	s.stats.Lists++
	sel, err := parseLabelSelector(q.Get("labelSelector"))
	if err != nil {
		return statusResponse(req, apierrors.NewBadRequest(err.Error()))
	}
	fsel, err := parseFieldSelector(q.Get("fieldSelector"))
	if err != nil {
		return statusResponse(req, apierrors.NewBadRequest(err.Error()))
	}

	offset := 0
	listRV := s.rv
	if cont := q.Get("continue"); cont != "" {
		snapRV, off, err := decodeContinue(cont)
		if err != nil {
			return statusResponse(req, apierrors.NewBadRequest("invalid continue token"))
		}
		if snapRV < s.compactRV {
			s.stats.GoneErrors++
			return statusResponse(req, apierrors.NewResourceExpired("continue token expired"))
		}
		listRV = snapRV
		offset = off
	}

	var matched []*unstructured.Unstructured
	for _, o := range s.objects[gvr] {
		if matchesSelectors(o, ns, sel, fsel) {
			matched = append(matched, o.DeepCopy())
		}
	}
	slices.SortFunc(matched, func(a, b *unstructured.Unstructured) int {
		return strings.Compare(objKey(a.GetNamespace(), a.GetName()), objKey(b.GetNamespace(), b.GetName()))
	})

	if offset > len(matched) {
		offset = len(matched)
	}
	matched = matched[offset:]

	nextCont := ""
	if limStr := q.Get("limit"); limStr != "" {
		if lim, err := strconv.Atoi(limStr); err == nil && lim > 0 && len(matched) > lim {
			matched = matched[:lim]
			nextCont = encodeContinue(listRV, offset+lim)
		}
	}

	partial := wantsPartialMeta(req.Header.Get("Accept"))
	items := make([]any, len(matched))
	for i, o := range matched {
		if partial {
			items[i] = toPartialMeta(o)
		} else {
			items[i] = o.Object
		}
	}

	kind := s.resources[gvr].kind + "List"
	apiVersion := gvr.GroupVersion().String()
	if partial {
		apiVersion = "meta.k8s.io/v1"
		kind = "PartialObjectMetadataList"
	}
	return jsonResponse(req, http.StatusOK, map[string]any{
		"apiVersion": apiVersion,
		"kind":       kind,
		"metadata": map[string]any{
			"resourceVersion": strconv.FormatInt(listRV, 10),
			"continue":        nextCont,
		},
		"items": items,
	})
}

// --- Mutations (create, update, patch/SSA, delete) ---

func (s *apiServer) nextRVLocked() string {
	s.rv++
	return strconv.FormatInt(s.rv, 10)
}

func (s *apiServer) newUIDLocked() types.UID {
	s.nextUID++
	return types.UID(fmt.Sprintf("uid-%06d", s.nextUID))
}

func (s *apiServer) createLocked(gvr schema.GroupVersionResource, ns string, obj *unstructured.Unstructured, manager string) (*unstructured.Unstructured, error) {
	def, ok := s.resources[gvr]
	if !ok {
		return nil, apierrors.NewNotFound(gvr.GroupResource(), obj.GetName())
	}
	c := obj.DeepCopy()
	if def.namespaced && c.GetNamespace() == "" {
		c.SetNamespace(ns)
	}
	if !def.namespaced {
		c.SetNamespace("")
	}
	name := c.GetName()
	if name == "" {
		return nil, apierrors.NewBadRequest("metadata.name is required")
	}
	key := objKey(c.GetNamespace(), name)
	if _, exists := s.objects[gvr][key]; exists {
		return nil, apierrors.NewAlreadyExists(gvr.GroupResource(), name)
	}
	c.SetAPIVersion(gvr.GroupVersion().String())
	c.SetKind(def.kind)
	c.SetUID(s.newUIDLocked())
	c.SetGeneration(1)
	if def.hasStatus && gvr.Resource != "customresourcedefinitions" {
		delete(c.Object, "status")
	}
	if manager == "" {
		manager = "client"
	}
	if fm, err := s.fieldManagerLocked(gvr, ""); err == nil {
		empty := &unstructured.Unstructured{Object: map[string]any{
			"apiVersion": gvr.GroupVersion().String(),
			"kind":       def.kind,
		}}
		if updated, err := fm.Update(empty, c, manager); err == nil {
			if u, ok := updated.(*unstructured.Unstructured); ok {
				c = u
			}
		}
	}
	if gvr.Resource == "customresourcedefinitions" {
		s.registerCRDLocked(c)
	}
	c.SetResourceVersion(s.nextRVLocked())
	s.objects[gvr][key] = c.DeepCopy()
	s.emitLocked(gvr, key, "ADDED", nil, c)
	return c.DeepCopy(), nil
}

func (s *apiServer) updateLocked(gvr schema.GroupVersionResource, ns, name, sub string, obj *unstructured.Unstructured, manager string) (*unstructured.Unstructured, error) {
	def := s.resources[gvr]
	if !def.namespaced {
		ns = ""
	}
	key := objKey(ns, name)
	live := s.objects[gvr][key]
	if live == nil {
		return nil, apierrors.NewNotFound(gvr.GroupResource(), name)
	}
	c := obj.DeepCopy()
	c.SetAPIVersion(gvr.GroupVersion().String())
	c.SetKind(def.kind)
	c.SetNamespace(ns)
	c.SetName(name)

	// Optimistic concurrency check on resourceVersion.
	if rv := c.GetResourceVersion(); rv != "" && rv != live.GetResourceVersion() {
		return nil, apierrors.NewConflict(gvr.GroupResource(), name, fmt.Errorf("resourceVersion mismatch: got %s, want %s", rv, live.GetResourceVersion()))
	}
	if uid := c.GetUID(); uid != "" && uid != live.GetUID() {
		return nil, apierrors.NewConflict(gvr.GroupResource(), name, fmt.Errorf("uid mismatch: got %s, want %s", uid, live.GetUID()))
	}
	c.SetUID(live.GetUID())
	c.SetDeletionTimestamp(live.GetDeletionTimestamp())

	if sub == "status" {
		merged := live.DeepCopy()
		if st, ok := c.Object["status"]; ok {
			merged.Object["status"] = st
		} else {
			delete(merged.Object, "status")
		}
		c = merged
	} else {
		if def.hasStatus {
			if st, ok := live.Object["status"]; ok {
				c.Object["status"] = runtime.DeepCopyJSONValue(st)
			} else {
				delete(c.Object, "status")
			}
		}
		if specChanged(live, c) {
			c.SetGeneration(live.GetGeneration() + 1)
		} else {
			c.SetGeneration(live.GetGeneration())
		}
	}

	if manager == "" {
		manager = "client"
	}
	if fm, err := s.fieldManagerLocked(gvr, sub); err == nil {
		if updated, err := fm.Update(live.DeepCopy(), c, manager); err == nil {
			if u, ok := updated.(*unstructured.Unstructured); ok {
				c = u
			}
		}
	}
	if gvr.Resource == "customresourcedefinitions" && sub == "" {
		s.registerCRDLocked(c)
	}
	return s.commitMutationLocked(gvr, key, live, c), nil
}

func (s *apiServer) patchLocked(gvr schema.GroupVersionResource, ns, name, sub, contentType string, q url.Values, body []byte) (*unstructured.Unstructured, error) {
	switch contentType {
	case "application/apply-patch+yaml":
		var patch unstructured.Unstructured
		if err := patch.UnmarshalJSON(body); err != nil {
			return nil, apierrors.NewBadRequest(err.Error())
		}
		fm := q.Get("fieldManager")
		if fm == "" {
			return nil, apierrors.NewBadRequest("fieldManager is required for server-side apply")
		}
		force := q.Get("force") == "true"
		return s.applyLocked(gvr, ns, name, sub, fm, force, &patch)

	case "application/json-patch+json":
		return s.jsonPatchLocked(gvr, ns, name, sub, body, false)

	case "application/merge-patch+json":
		return s.jsonPatchLocked(gvr, ns, name, sub, body, true)

	default:
		return nil, apierrors.NewBadRequest(fmt.Sprintf("unsupported patch Content-Type %q", contentType))
	}
}

func (s *apiServer) applyLocked(gvr schema.GroupVersionResource, ns, name, sub, manager string, force bool, patch *unstructured.Unstructured) (*unstructured.Unstructured, error) {
	def := s.resources[gvr]
	if !def.namespaced {
		ns = ""
	}
	key := objKey(ns, name)
	live := s.objects[gvr][key]

	if live == nil && sub != "" {
		return nil, apierrors.NewNotFound(gvr.GroupResource(), name)
	}

	// Precondition checks on resourceVersion and UID (real k8s SSA checks these!).
	if live != nil {
		if rv := patch.GetResourceVersion(); rv != "" && rv != live.GetResourceVersion() {
			return nil, apierrors.NewConflict(gvr.GroupResource(), name, fmt.Errorf("resourceVersion mismatch: got %s, want %s", rv, live.GetResourceVersion()))
		}
		if uid := patch.GetUID(); uid != "" && uid != live.GetUID() {
			return nil, apierrors.NewConflict(gvr.GroupResource(), name, fmt.Errorf("uid mismatch: got %s, want %s", uid, live.GetUID()))
		}
	} else {
		if uid := patch.GetUID(); uid != "" {
			return nil, apierrors.NewConflict(gvr.GroupResource(), name, fmt.Errorf("object does not exist but uid %s was specified", uid))
		}
		if rv := patch.GetResourceVersion(); rv != "" {
			return nil, apierrors.NewConflict(gvr.GroupResource(), name, fmt.Errorf("object does not exist but resourceVersion %s was specified", rv))
		}
	}

	created := live == nil
	var liveForFM *unstructured.Unstructured
	if created {
		liveForFM = &unstructured.Unstructured{Object: map[string]any{
			"apiVersion": gvr.GroupVersion().String(),
			"kind":       def.kind,
			"metadata": map[string]any{
				"name": name,
			},
		}}
		if ns != "" {
			liveForFM.SetNamespace(ns)
		}
	} else {
		liveForFM = live.DeepCopy()
	}

	patchObj := patch.DeepCopy()
	patchObj.SetAPIVersion(gvr.GroupVersion().String())
	patchObj.SetKind(def.kind)
	patchObj.SetName(name)
	if ns != "" {
		patchObj.SetNamespace(ns)
	}
	// Strip server-managed metadata from the patch before handing to SMD,
	// matching real kube-apiserver's apply handler.
	if metaMap, ok := patchObj.Object["metadata"].(map[string]any); ok {
		delete(metaMap, "uid")
		delete(metaMap, "resourceVersion")
		delete(metaMap, "generation")
		delete(metaMap, "managedFields")
	}

	fm, err := s.fieldManagerLocked(gvr, sub)
	if err != nil {
		return nil, apierrors.NewInternalError(err)
	}
	mergedObj, err := fm.Apply(liveForFM, patchObj, manager, force)
	if err != nil {
		return nil, err
	}
	merged := mergedObj.(*unstructured.Unstructured)

	if sub == "status" {
		// Status subresource apply only changes status + managedFields.
		out := live.DeepCopy()
		if st, ok := merged.Object["status"]; ok {
			out.Object["status"] = st
		} else {
			delete(out.Object, "status")
		}
		out.SetManagedFields(merged.GetManagedFields())
		merged = out
	} else {
		if created {
			merged.SetUID(s.newUIDLocked())
			merged.SetGeneration(1)
			if def.hasStatus && gvr.Resource != "customresourcedefinitions" {
				delete(merged.Object, "status")
			}
		} else {
			merged.SetUID(live.GetUID())
			merged.SetDeletionTimestamp(live.GetDeletionTimestamp())
			if def.hasStatus {
				if st, ok := live.Object["status"]; ok {
					merged.Object["status"] = runtime.DeepCopyJSONValue(st)
				} else {
					delete(merged.Object, "status")
				}
			}
			if specChanged(live, merged) {
				merged.SetGeneration(live.GetGeneration() + 1)
			} else {
				merged.SetGeneration(live.GetGeneration())
			}
		}
	}

	if gvr.Resource == "customresourcedefinitions" && sub == "" {
		s.registerCRDLocked(merged)
	}

	if created {
		merged.SetResourceVersion(s.nextRVLocked())
		s.objects[gvr][key] = merged.DeepCopy()
		s.emitLocked(gvr, key, "ADDED", nil, merged)
		return merged.DeepCopy(), nil
	}
	return s.commitMutationLocked(gvr, key, live, merged), nil
}

func (s *apiServer) jsonPatchLocked(gvr schema.GroupVersionResource, ns, name, sub string, body []byte, mergePatch bool) (*unstructured.Unstructured, error) {
	def := s.resources[gvr]
	if !def.namespaced {
		ns = ""
	}
	key := objKey(ns, name)
	live := s.objects[gvr][key]
	if live == nil {
		return nil, apierrors.NewNotFound(gvr.GroupResource(), name)
	}
	if mergePatch {
		var raw map[string]any
		if err := json.Unmarshal(body, &raw); err == nil {
			if metaMap, ok := raw["metadata"].(map[string]any); ok {
				if rv, ok := metaMap["resourceVersion"].(string); ok && rv != "" && rv != live.GetResourceVersion() {
					return nil, apierrors.NewConflict(gvr.GroupResource(), name, fmt.Errorf("resourceVersion mismatch: got %s, want %s", rv, live.GetResourceVersion()))
				}
				if uid, ok := metaMap["uid"].(string); ok && uid != "" && types.UID(uid) != live.GetUID() {
					return nil, apierrors.NewConflict(gvr.GroupResource(), name, fmt.Errorf("uid mismatch: got %s, want %s", uid, live.GetUID()))
				}
			}
		}
	}
	liveJSON, err := json.Marshal(live.Object)
	if err != nil {
		return nil, apierrors.NewInternalError(err)
	}
	var patchedJSON []byte
	if mergePatch {
		patchedJSON, err = jsonpatch.MergePatch(liveJSON, body)
	} else {
		var p jsonpatch.Patch
		p, err = jsonpatch.DecodePatch(body)
		if err == nil {
			patchedJSON, err = p.Apply(liveJSON)
		}
	}
	if err != nil {
		return nil, apierrors.NewBadRequest(err.Error())
	}
	var out unstructured.Unstructured
	if err := out.UnmarshalJSON(patchedJSON); err != nil {
		return nil, apierrors.NewInternalError(err)
	}
	if rv := out.GetResourceVersion(); rv != "" && rv != live.GetResourceVersion() {
		return nil, apierrors.NewConflict(gvr.GroupResource(), name, fmt.Errorf("resourceVersion mismatch: got %s, want %s", rv, live.GetResourceVersion()))
	}
	out.SetAPIVersion(gvr.GroupVersion().String())
	out.SetKind(def.kind)
	out.SetNamespace(ns)
	out.SetName(name)
	out.SetUID(live.GetUID())
	out.SetDeletionTimestamp(live.GetDeletionTimestamp())
	if sub == "status" {
		merged := live.DeepCopy()
		if st, ok := out.Object["status"]; ok {
			merged.Object["status"] = st
		} else {
			delete(merged.Object, "status")
		}
		out = *merged
	} else {
		if specChanged(live, &out) {
			out.SetGeneration(live.GetGeneration() + 1)
		} else {
			out.SetGeneration(live.GetGeneration())
		}
	}
	return s.commitMutationLocked(gvr, key, live, &out), nil
}

// commitMutationLocked finalizes an update/patch: if the object has a
// deletionTimestamp and no finalizers remain, it is deleted immediately (just
// like real kube-apiserver). Otherwise it bumps RV (if anything changed) and
// emits MODIFIED.
func (s *apiServer) commitMutationLocked(gvr schema.GroupVersionResource, key string, live, next *unstructured.Unstructured) *unstructured.Unstructured {
	if next.GetDeletionTimestamp() != nil && len(next.GetFinalizers()) == 0 {
		next.SetResourceVersion(s.nextRVLocked())
		delete(s.objects[gvr], key)
		s.emitLocked(gvr, key, "DELETED", live, next)
		return next.DeepCopy()
	}
	if semanticallyEqual(live, next) {
		next.SetResourceVersion(live.GetResourceVersion())
		return next.DeepCopy()
	}
	if s.onWrite != nil {
		s.onWrite(gvr, "", live.DeepCopy(), next.DeepCopy())
	}
	next.SetResourceVersion(s.nextRVLocked())
	s.objects[gvr][key] = next.DeepCopy()
	s.emitLocked(gvr, key, "MODIFIED", live, next)
	return next.DeepCopy()
}

func (s *apiServer) deleteLocked(gvr schema.GroupVersionResource, ns, name string, opts metav1.DeleteOptions) (any, error) {
	def := s.resources[gvr]
	if !def.namespaced {
		ns = ""
	}
	key := objKey(ns, name)
	live := s.objects[gvr][key]
	if live == nil {
		return nil, apierrors.NewNotFound(gvr.GroupResource(), name)
	}
	if opts.Preconditions != nil && opts.Preconditions.UID != nil && *opts.Preconditions.UID != "" {
		if *opts.Preconditions.UID != live.GetUID() {
			return nil, apierrors.NewConflict(gvr.GroupResource(), name, fmt.Errorf("uid precondition failed: got %s, want %s", *opts.Preconditions.UID, live.GetUID()))
		}
	}
	if len(live.GetFinalizers()) > 0 {
		if live.GetDeletionTimestamp() == nil {
			next := live.DeepCopy()
			now := metav1.NewTime(time.Now().UTC())
			next.SetDeletionTimestamp(&now)
			next.SetResourceVersion(s.nextRVLocked())
			s.objects[gvr][key] = next.DeepCopy()
			s.emitLocked(gvr, key, "MODIFIED", live, next)
			return next.Object, nil
		}
		return live.DeepCopy().Object, nil
	}
	deleted := live.DeepCopy()
	deleted.SetResourceVersion(s.nextRVLocked())
	delete(s.objects[gvr], key)
	s.emitLocked(gvr, key, "DELETED", live, deleted)
	return deleted.Object, nil
}

// --- CRD registration & real managedfields.FieldManager construction ---

func (s *apiServer) registerCRDLocked(crd *unstructured.Unstructured) {
	group, _, _ := unstructured.NestedString(crd.Object, "spec", "group")
	scope, _, _ := unstructured.NestedString(crd.Object, "spec", "scope")
	plural, _, _ := unstructured.NestedString(crd.Object, "spec", "names", "plural")
	singular, _, _ := unstructured.NestedString(crd.Object, "spec", "names", "singular")
	kind, _, _ := unstructured.NestedString(crd.Object, "spec", "names", "kind")
	versions, _, _ := unstructured.NestedSlice(crd.Object, "spec", "versions")

	var storedVersions []any
	for _, rawV := range versions {
		vm, ok := rawV.(map[string]any)
		if !ok {
			continue
		}
		vName, _ := vm["name"].(string)
		served, _ := vm["served"].(bool)
		storage, _ := vm["storage"].(bool)
		if storage {
			storedVersions = append(storedVersions, vName)
		}
		if !served || vName == "" || group == "" || plural == "" {
			continue
		}
		_, hasStatus, _ := unstructured.NestedMap(vm, "subresources", "status")
		gvr := schema.GroupVersionResource{Group: group, Version: vName, Resource: plural}
		s.resources[gvr] = resourceDef{
			gvr:        gvr,
			kind:       kind,
			singular:   singular,
			namespaced: scope != "Cluster",
			hasStatus:  hasStatus,
		}
		if s.objects[gvr] == nil {
			s.objects[gvr] = map[string]*unstructured.Unstructured{}
		}
		// Build a real SMD TypeConverter from the CRD's openAPIV3Schema!
		if rawSchema, ok, _ := unstructured.NestedMap(vm, "schema", "openAPIV3Schema"); ok {
			if tc, err := buildCRDTypeConverter(gvr.GroupVersion().WithKind(kind), rawSchema); err == nil {
				s.typeConverters[gvr] = tc
				delete(s.fieldManagers, fmKey{gvr: gvr, subresource: ""})
				delete(s.fieldManagers, fmKey{gvr: gvr, subresource: "status"})
			}
		}
	}

	// Mark CRD Established=True so kube's waitCRD succeeds immediately.
	_ = unstructured.SetNestedField(crd.Object, map[string]any{
		"storedVersions": storedVersions,
		"conditions": []any{
			map[string]any{"type": "NamesAccepted", "status": "True", "reason": "NoConflicts"},
			map[string]any{"type": "Established", "status": "True", "reason": "InitialNamesAccepted"},
		},
	}, "status")
}

func (s *apiServer) fieldManagerLocked(gvr schema.GroupVersionResource, subresource string) (*managedfields.FieldManager, error) {
	k := fmKey{gvr: gvr, subresource: subresource}
	if fm, ok := s.fieldManagers[k]; ok {
		return fm, nil
	}
	def := s.resources[gvr]
	gvk := gvr.GroupVersion().WithKind(def.kind)
	tc := s.typeConverters[gvr]
	if tc == nil {
		tc = buildBuiltinTypeConverter(gvk)
		s.typeConverters[gvr] = tc
	}
	var resetFields map[fieldpath.APIVersion]fieldpath.Filter
	if def.hasStatus {
		apiv := fieldpath.APIVersion(gvk.GroupVersion().String())
		if subresource == "" {
			resetFields = map[fieldpath.APIVersion]fieldpath.Filter{
				apiv: fieldpath.NewExcludeSetFilter(fieldpath.NewSet(fieldpath.MakePathOrDie("status"))),
			}
		} else if subresource == "status" {
			resetFields = map[fieldpath.APIVersion]fieldpath.Filter{
				apiv: fieldpath.NewIncludeMatcherFilter(fieldpath.MakePrefixMatcherOrDie("status")),
			}
		}
	}
	fm, err := managedfields.NewDefaultCRDFieldManager(
		tc,
		noopConvertor{},
		noopDefaulter{},
		unstructuredCreater{},
		gvk,
		gvk.GroupVersion(),
		subresource,
		resetFields,
	)
	if err != nil {
		return nil, err
	}
	s.fieldManagers[k] = fm
	return fm, nil
}

// buildCRDTypeConverter converts a CRD's OpenAPI v3 schema into a real
// managedfields.TypeConverter using k8s.io/kube-openapi/pkg/schemaconv.
func buildCRDTypeConverter(gvk schema.GroupVersionKind, rawSchema map[string]any) (managedfields.TypeConverter, error) {
	b, err := json.Marshal(rawSchema)
	if err != nil {
		return nil, err
	}
	var s spec.Schema
	if err := json.Unmarshal(b, &s); err != nil {
		return nil, err
	}
	if s.Properties == nil {
		s.Properties = map[string]spec.Schema{}
	}
	s.Properties["apiVersion"] = *spec.StringProperty()
	s.Properties["kind"] = *spec.StringProperty()
	s.Properties["metadata"] = objectMetaSchema()
	if s.Extensions == nil {
		s.Extensions = spec.Extensions{}
	}
	s.Extensions["x-kubernetes-group-version-kind"] = []any{
		map[string]any{
			"group":   gvk.Group,
			"version": gvk.Version,
			"kind":    gvk.Kind,
		},
	}
	modelName := gvk.Group + "." + gvk.Version + "." + gvk.Kind
	return managedfields.NewTypeConverter(map[string]*spec.Schema{modelName: &s}, true)
}

func buildBuiltinTypeConverter(gvk schema.GroupVersionKind) managedfields.TypeConverter {
	s := spec.Schema{
		SchemaProps: spec.SchemaProps{
			Type: []string{"object"},
			Properties: map[string]spec.Schema{
				"apiVersion": *spec.StringProperty(),
				"kind":       *spec.StringProperty(),
				"metadata":   objectMetaSchema(),
			},
		},
		VendorExtensible: spec.VendorExtensible{
			Extensions: spec.Extensions{
				"x-kubernetes-preserve-unknown-fields": true,
				"x-kubernetes-group-version-kind": []any{
					map[string]any{
						"group":   gvk.Group,
						"version": gvk.Version,
						"kind":    gvk.Kind,
					},
				},
			},
		},
	}
	modelName := gvk.Group + "." + gvk.Version + "." + gvk.Kind
	tc, err := managedfields.NewTypeConverter(map[string]*spec.Schema{modelName: &s}, true)
	if err != nil {
		return managedfields.NewDeducedTypeConverter()
	}
	return tc
}

// objectMetaSchema returns an OpenAPI schema for ObjectMeta with real k8s
// merge directives (ownerReferences keyed by uid, finalizers as a set, labels
// and annotations as granular maps).
func objectMetaSchema() spec.Schema {
	strMap := spec.Schema{
		SchemaProps: spec.SchemaProps{
			Type: []string{"object"},
			AdditionalProperties: &spec.SchemaOrBool{
				Allows: true,
				Schema: spec.StringProperty(),
			},
		},
	}
	ownerRefItem := spec.Schema{
		SchemaProps: spec.SchemaProps{
			Type: []string{"object"},
			Properties: map[string]spec.Schema{
				"apiVersion":         *spec.StringProperty(),
				"kind":               *spec.StringProperty(),
				"name":               *spec.StringProperty(),
				"uid":                *spec.StringProperty(),
				"controller":         *spec.BoolProperty(),
				"blockOwnerDeletion": *spec.BoolProperty(),
			},
		},
	}
	ownerRefs := spec.Schema{
		SchemaProps: spec.SchemaProps{
			Type:  []string{"array"},
			Items: &spec.SchemaOrArray{Schema: &ownerRefItem},
		},
		VendorExtensible: spec.VendorExtensible{
			Extensions: spec.Extensions{
				"x-kubernetes-list-type":     "map",
				"x-kubernetes-list-map-keys": []any{"uid"},
			},
		},
	}
	finalizers := spec.Schema{
		SchemaProps: spec.SchemaProps{
			Type:  []string{"array"},
			Items: &spec.SchemaOrArray{Schema: spec.StringProperty()},
		},
		VendorExtensible: spec.VendorExtensible{
			Extensions: spec.Extensions{
				"x-kubernetes-list-type": "set",
			},
		},
	}
	return spec.Schema{
		SchemaProps: spec.SchemaProps{
			Type: []string{"object"},
			Properties: map[string]spec.Schema{
				"name":              *spec.StringProperty(),
				"namespace":         *spec.StringProperty(),
				"uid":               *spec.StringProperty(),
				"resourceVersion":   *spec.StringProperty(),
				"generation":        *spec.Int64Property(),
				"deletionTimestamp": *spec.StringProperty(),
				"labels":            strMap,
				"annotations":       strMap,
				"ownerReferences":   ownerRefs,
				"finalizers":        finalizers,
			},
		},
		VendorExtensible: spec.VendorExtensible{
			Extensions: spec.Extensions{
				"x-kubernetes-preserve-unknown-fields": true,
			},
		},
	}
}

type noopConvertor struct{}

func (noopConvertor) Convert(in, out, _ any) error { return nil }
func (noopConvertor) ConvertToVersion(in runtime.Object, _ runtime.GroupVersioner) (runtime.Object, error) {
	return in, nil
}
func (noopConvertor) ConvertFieldLabel(_ schema.GroupVersionKind, label, value string) (string, string, error) {
	return label, value, nil
}

type noopDefaulter struct{}

func (noopDefaulter) Default(runtime.Object) {}

type unstructuredCreater struct{}

func (unstructuredCreater) New(gvk schema.GroupVersionKind) (runtime.Object, error) {
	u := &unstructured.Unstructured{Object: map[string]any{}}
	u.SetGroupVersionKind(gvk)
	return u, nil
}

// --- Watch streams & streaming lists ---

type watchStream struct {
	s           *apiServer
	clientID    string
	gvr         schema.GroupVersionResource
	ns          string
	sel         labels.Selector
	fsel        fields.Selector
	partialMeta bool
	pw          *io.PipeWriter

	mu              sync.Mutex
	lag             bool
	queue           [][]byte
	held            [][]byte
	closeAfterQueue bool
	closed          bool
	notify          chan struct{}
	closeCh         chan struct{}
}

func (w *watchStream) enqueue(frame []byte) {
	w.mu.Lock()
	if w.closed {
		w.mu.Unlock()
		return
	}
	if w.lag {
		w.held = append(w.held, frame)
	} else {
		w.queue = append(w.queue, frame)
	}
	w.mu.Unlock()
	select {
	case w.notify <- struct{}{}:
	default:
	}
}

func (w *watchStream) enqueueAndClose(frame []byte) {
	w.mu.Lock()
	if w.closed {
		w.mu.Unlock()
		return
	}
	w.queue = append(w.queue, frame)
	w.closeAfterQueue = true
	w.mu.Unlock()
	select {
	case w.notify <- struct{}{}:
	default:
	}
}

func (w *watchStream) setLag(lag bool) {
	w.mu.Lock()
	w.lag = lag
	if !lag && len(w.held) > 0 {
		w.queue = append(w.queue, w.held...)
		w.held = nil
	}
	w.mu.Unlock()
	if !lag {
		select {
		case w.notify <- struct{}{}:
		default:
		}
	}
}

func (w *watchStream) close() {
	w.mu.Lock()
	if !w.closed {
		w.closed = true
		close(w.closeCh)
	}
	w.mu.Unlock()
	_ = w.pw.Close()
}

func (w *watchStream) pump(ctx context.Context) {
	stopCancel := context.AfterFunc(ctx, w.close)
	defer func() {
		stopCancel()
		w.s.mu.Lock()
		delete(w.s.watchers, w)
		w.s.mu.Unlock()
		w.close()
	}()
	for {
		w.mu.Lock()
		if w.closed {
			w.mu.Unlock()
			return
		}
		var batch [][]byte
		if len(w.queue) > 0 {
			batch = w.queue
			w.queue = nil
		}
		doneAfter := w.closeAfterQueue
		w.mu.Unlock()

		for _, frame := range batch {
			if _, err := w.pw.Write(frame); err != nil {
				return
			}
		}
		if doneAfter {
			return
		}

		select {
		case <-ctx.Done():
			return
		case <-w.closeCh:
			return
		case <-w.notify:
		}
	}
}

func (s *apiServer) handleWatch(clientID string, req *http.Request, gvr schema.GroupVersionResource, ns string, q url.Values) *http.Response {
	sel, err := parseLabelSelector(q.Get("labelSelector"))
	if err != nil {
		return statusResponse(req, apierrors.NewBadRequest(err.Error()))
	}
	fsel, err := parseFieldSelector(q.Get("fieldSelector"))
	if err != nil {
		return statusResponse(req, apierrors.NewBadRequest(err.Error()))
	}

	s.mu.Lock()
	defer s.mu.Unlock()

	if _, exists := s.resources[gvr]; !exists {
		return statusResponse(req, apierrors.NewNotFound(gvr.GroupResource(), ""))
	}

	sendInitial := q.Get("sendInitialEvents") == "true"
	if sendInitial && !s.streamingLists {
		return statusResponse(req, apierrors.NewBadRequest("sendInitialEvents is forbidden on watch unless the WatchList feature gate is enabled"))
	}

	s.stats.Watches++
	if sendInitial {
		s.stats.StreamingLists++
	}

	var startRV int64
	if !sendInitial {
		if rvStr := q.Get("resourceVersion"); rvStr != "" {
			parsed, err := strconv.ParseInt(rvStr, 10, 64)
			if err != nil {
				return statusResponse(req, apierrors.NewBadRequest("invalid resourceVersion"))
			}
			if parsed < s.compactRV {
				s.stats.GoneErrors++
				return statusResponse(req, apierrors.NewResourceExpired("too old resource version"))
			}
			startRV = parsed
		} else {
			startRV = s.rv
		}
	}

	pr, pw := io.Pipe()
	ws := &watchStream{
		s:           s,
		clientID:    clientID,
		gvr:         gvr,
		ns:          ns,
		sel:         sel,
		fsel:        fsel,
		partialMeta: wantsPartialMeta(req.Header.Get("Accept")),
		pw:          pw,
		lag:         s.lagClients[clientID] || s.lagGVRs[gvr],
		notify:      make(chan struct{}, 1),
		closeCh:     make(chan struct{}),
	}

	if sendInitial {
		// Snapshot current matching objects at s.rv, followed by initial-events-end bookmark.
		snapRV := s.rv
		var objs []*unstructured.Unstructured
		for _, o := range s.objects[gvr] {
			if matchesSelectors(o, ns, sel, fsel) {
				objs = append(objs, o.DeepCopy())
			}
		}
		slices.SortFunc(objs, func(a, b *unstructured.Unstructured) int {
			return strings.Compare(objKey(a.GetNamespace(), a.GetName()), objKey(b.GetNamespace(), b.GetName()))
		})
		for _, o := range objs {
			ws.queue = append(ws.queue, encodeWatchEvent("ADDED", o, ws.partialMeta))
		}
		if s.cutStreamingList > 0 {
			// Cut the streaming list BEFORE the initial-events-end bookmark!
			s.cutStreamingList--
			ws.closeAfterQueue = true
		} else {
			bm := map[string]any{
				"apiVersion": gvr.GroupVersion().String(),
				"kind":       s.resources[gvr].kind,
				"metadata": map[string]any{
					"resourceVersion": strconv.FormatInt(snapRV, 10),
					"annotations":     map[string]string{"k8s.io/initial-events-end": "true"},
				},
			}
			ws.queue = append(ws.queue, encodeRawWatchEvent("BOOKMARK", bm))
		}
	} else {
		// Replay history strictly after startRV.
		for _, ev := range s.history {
			if ev.rv <= startRV || ev.gvr != gvr {
				continue
			}
			if frame := ws.formatEvent(ev); frame != nil {
				ws.queue = append(ws.queue, frame)
			}
		}
	}

	s.watchers[ws] = struct{}{}
	go ws.pump(req.Context())

	return &http.Response{
		StatusCode: http.StatusOK,
		Status:     "200 OK",
		Proto:      "HTTP/1.1",
		ProtoMajor: 1,
		ProtoMinor: 1,
		Header:     http.Header{"Content-Type": {"application/json"}},
		Body:       pr,
		Request:    req,
	}
}

func (s *apiServer) emitLocked(gvr schema.GroupVersionResource, key, eventType string, oldObj, newObj *unstructured.Unstructured) {
	ev := historyEvent{
		rv:        s.rv,
		gvr:       gvr,
		key:       key,
		eventType: eventType,
		oldObj:    oldObj.DeepCopy(),
		newObj:    newObj.DeepCopy(),
	}
	s.history = append(s.history, ev)
	for ws := range s.watchers {
		if ws.gvr != gvr {
			continue
		}
		if frame := ws.formatEvent(ev); frame != nil {
			ws.enqueue(frame)
		}
	}
}

func (w *watchStream) formatEvent(ev historyEvent) []byte {
	oldMatch := ev.oldObj != nil && matchesSelectors(ev.oldObj, w.ns, w.sel, w.fsel)
	newMatch := ev.newObj != nil && matchesSelectors(ev.newObj, w.ns, w.sel, w.fsel)
	switch ev.eventType {
	case "ADDED":
		if newMatch {
			return encodeWatchEvent("ADDED", ev.newObj, w.partialMeta)
		}
	case "MODIFIED":
		switch {
		case oldMatch && newMatch:
			return encodeWatchEvent("MODIFIED", ev.newObj, w.partialMeta)
		case !oldMatch && newMatch:
			return encodeWatchEvent("ADDED", ev.newObj, w.partialMeta)
		case oldMatch && !newMatch:
			// Object stopped matching selector -> K8s watch emits DELETED!
			return encodeWatchEvent("DELETED", ev.newObj, w.partialMeta)
		}
	case "DELETED":
		if oldMatch {
			return encodeWatchEvent("DELETED", ev.newObj, w.partialMeta)
		}
	}
	return nil
}

// --- Helpers ---

func objKey(ns, name string) string {
	if ns == "" {
		return name
	}
	return ns + "/" + name
}

func parseDiscoveryPath(path string) (schema.GroupVersion, bool) {
	if path == "/api/v1" {
		return schema.GroupVersion{Version: "v1"}, true
	}
	if rest, ok := strings.CutPrefix(path, "/apis/"); ok {
		parts := strings.Split(strings.Trim(rest, "/"), "/")
		if len(parts) == 2 {
			return schema.GroupVersion{Group: parts[0], Version: parts[1]}, true
		}
	}
	return schema.GroupVersion{}, false
}

func parseResourcePath(path string) (gvr schema.GroupVersionResource, ns, name, sub string, ok bool) {
	var parts []string
	if rest, cut := strings.CutPrefix(path, "/api/"); cut {
		segs := strings.Split(strings.Trim(rest, "/"), "/")
		if len(segs) < 2 {
			return gvr, "", "", "", false
		}
		gvr.Version = segs[0]
		parts = segs[1:]
	} else if rest, cut := strings.CutPrefix(path, "/apis/"); cut {
		segs := strings.Split(strings.Trim(rest, "/"), "/")
		if len(segs) < 3 {
			return gvr, "", "", "", false
		}
		gvr.Group = segs[0]
		gvr.Version = segs[1]
		parts = segs[2:]
	} else {
		return gvr, "", "", "", false
	}
	if len(parts) >= 3 && parts[0] == "namespaces" {
		ns = parts[1]
		parts = parts[2:]
	}
	if len(parts) == 0 || len(parts) > 3 {
		return gvr, "", "", "", false
	}
	gvr.Resource = parts[0]
	if len(parts) >= 2 {
		name = parts[1]
	}
	if len(parts) == 3 {
		sub = parts[2]
	}
	return gvr, ns, name, sub, true
}

func parseLabelSelector(raw string) (labels.Selector, error) {
	if raw == "" {
		return labels.Everything(), nil
	}
	return labels.Parse(raw)
}

func parseFieldSelector(raw string) (fields.Selector, error) {
	if raw == "" {
		return fields.Everything(), nil
	}
	return fields.ParseSelector(raw)
}

func matchesSelectors(o *unstructured.Unstructured, ns string, sel labels.Selector, fsel fields.Selector) bool {
	if ns != "" && o.GetNamespace() != ns {
		return false
	}
	if !sel.Matches(labels.Set(o.GetLabels())) {
		return false
	}
	if !fsel.Empty() {
		fs := fields.Set{
			"metadata.name":      o.GetName(),
			"metadata.namespace": o.GetNamespace(),
		}
		if !fsel.Matches(fs) {
			return false
		}
	}
	return true
}

func wantsPartialMeta(accept string) bool {
	return strings.Contains(accept, "as=PartialObjectMetadata")
}

func toPartialMeta(o *unstructured.Unstructured) map[string]any {
	meta := map[string]any{}
	if m, ok := o.Object["metadata"].(map[string]any); ok {
		meta = runtime.DeepCopyJSON(m)
	}
	return map[string]any{
		"apiVersion": "meta.k8s.io/v1",
		"kind":       "PartialObjectMetadata",
		"metadata":   meta,
	}
}

func encodeWatchEvent(typ string, obj *unstructured.Unstructured, partial bool) []byte {
	var body any = obj.Object
	if partial {
		body = toPartialMeta(obj)
	}
	return encodeRawWatchEvent(typ, body)
}

func encodeRawWatchEvent(typ string, body any) []byte {
	b, _ := json.Marshal(map[string]any{"type": typ, "object": body})
	return append(b, '\n')
}

func encodeContinue(rv int64, offset int) string {
	raw := fmt.Sprintf("%d:%d", rv, offset)
	return base64.RawURLEncoding.EncodeToString([]byte(raw))
}

func decodeContinue(tok string) (int64, int, error) {
	b, err := base64.RawURLEncoding.DecodeString(tok)
	if err != nil {
		return 0, 0, err
	}
	parts := strings.Split(string(b), ":")
	if len(parts) != 2 {
		return 0, 0, fmt.Errorf("bad token")
	}
	rv, err := strconv.ParseInt(parts[0], 10, 64)
	if err != nil {
		return 0, 0, err
	}
	off, err := strconv.Atoi(parts[1])
	if err != nil {
		return 0, 0, err
	}
	return rv, off, nil
}

func specChanged(a, b *unstructured.Unstructured) bool {
	return !jsonEqual(stripMetaAndStatus(a.Object), stripMetaAndStatus(b.Object))
}

func semanticallyEqual(a, b *unstructured.Unstructured) bool {
	ca := a.DeepCopy()
	cb := b.DeepCopy()
	ca.SetResourceVersion("")
	cb.SetResourceVersion("")
	ca.SetManagedFields(nil)
	cb.SetManagedFields(nil)
	return jsonEqual(ca.Object, cb.Object)
}

func stripMetaAndStatus(m map[string]any) map[string]any {
	out := make(map[string]any, len(m))
	for k, v := range m {
		if k == "metadata" || k == "status" {
			continue
		}
		out[k] = v
	}
	return out
}

func jsonEqual(a, b any) bool {
	ba, err1 := json.Marshal(a)
	bb, err2 := json.Marshal(b)
	return err1 == nil && err2 == nil && bytes.Equal(ba, bb)
}

func jsonResponse(req *http.Request, code int, v any) *http.Response {
	b, _ := json.Marshal(v)
	return &http.Response{
		StatusCode: code,
		Status:     fmt.Sprintf("%d %s", code, http.StatusText(code)),
		Proto:      "HTTP/1.1",
		ProtoMajor: 1,
		ProtoMinor: 1,
		Header:     http.Header{"Content-Type": {"application/json"}},
		Body:       io.NopCloser(bytes.NewReader(b)),
		Request:    req,
	}
}

func statusResponse(req *http.Request, se *apierrors.StatusError) *http.Response {
	st := se.ErrStatus
	st.TypeMeta = metav1.TypeMeta{APIVersion: "v1", Kind: "Status"}
	code := int(st.Code)
	if code == 0 {
		code = http.StatusInternalServerError
	}
	return jsonResponse(req, code, st)
}
