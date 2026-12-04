// Command k8ssim runs a simulated Kubernetes API server (HTTPS on 10.96.0.1:443)
// and a stateful ateapi Control gRPC server (mTLS on 10.96.0.2:443) inside
// uatu's deterministic multi-process Wasm cluster so unmodified
// go.ate.dev/substrate/cmd/atecontroller can be fuzzed and verified against
// real Kubernetes and ateapi invariants.
package main

import (
	"bytes"
	"context"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"io"
	"maps"
	"net"
	"net/http"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	ateapi "go.ate.dev/substrate/api/ateapi/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"
	"sigs.k8s.io/yaml"
)

// randIntn draws a deterministic integer in [0, n) from crypto/rand (which
// calls WASI random_get seeded by uatu::Cluster).
func randIntn(n int) int {
	if n <= 1 {
		return 0
	}
	var b [8]byte
	_, _ = rand.Read(b[:])
	return int(binary.LittleEndian.Uint64(b[:]) % uint64(n))
}

type watchEvent struct {
	Type   string         `json:"type"`
	Object map[string]any `json:"object"`
}

type k8sStore struct {
	mu          sync.Mutex
	rv          int64
	podSeq      int64
	ipSeq       int64
	watchSeq    int64
	objects     map[string]map[string]map[string]any // gvr -> "ns/name" -> obj
	watchers    map[string]map[chan watchEvent]struct{}
	watchCancel map[int64]context.CancelFunc
	faultPct    atomic.Int32 // 0..100 probability of transient 500/409/watch-drop
	verbose     bool
}

func newK8sStore(verbose bool) *k8sStore {
	s := &k8sStore{
		rv:          1,
		objects:     map[string]map[string]map[string]any{},
		watchers:    map[string]map[chan watchEvent]struct{}{},
		watchCancel: map[int64]context.CancelFunc{},
		verbose:     verbose,
	}
	// Pre-seed Namespace, cluster-scoped SandboxConfig (class default for gvisor),
	// and WorkerPool referencing it.
	s.putLocked("v1/namespaces", "/ate-system", map[string]any{
		"apiVersion": "v1",
		"kind":       "Namespace",
		"metadata":   map[string]any{"name": "ate-system", "uid": "ns-ate-system"},
	})
	s.putLocked("ate.dev/v1/sandboxconfigs", "/default", map[string]any{
		"apiVersion": "ate.dev/v1",
		"kind":       "SandboxConfig",
		"metadata": map[string]any{
			"name":              "default",
			"uid":               "sc-default",
			"creationTimestamp": "2027-01-01T00:00:00Z",
			"annotations": map[string]any{
				"ate.dev/sandbox-config-class-default": "true",
			},
		},
		"spec": map[string]any{
			"sandboxClass": "gvisor",
		},
	})
	s.putLocked("ate.dev/v1/workerpools", "ate-system/ci-runner", map[string]any{
		"apiVersion": "ate.dev/v1",
		"kind":       "WorkerPool",
		"metadata": map[string]any{
			"name":       "ci-runner",
			"namespace":  "ate-system",
			"uid":        "wp-ci-runner",
			"generation": int64(1),
			"labels":     map[string]any{"env": "sim"},
		},
		"spec": map[string]any{
			"replicas": int64(2),
			"sandboxClasses": []any{
				map[string]any{
					"name":      "gvisor",
					"configRef": map[string]any{"name": "default"},
				},
			},
		},
	})
	return s
}

func (s *k8sStore) nextRVLocked() string {
	s.rv++
	return strconv.FormatInt(s.rv, 10)
}

func cloneMap(m map[string]any) map[string]any {
	b, _ := json.Marshal(m)
	var out map[string]any
	_ = json.Unmarshal(b, &out)
	return out
}

func hasFinalizers(obj map[string]any) bool {
	md, _ := obj["metadata"].(map[string]any)
	if md == nil {
		return false
	}
	fins, _ := md["finalizers"].([]any)
	return len(fins) > 0
}

func isDeleting(obj map[string]any) bool {
	md, _ := obj["metadata"].(map[string]any)
	if md == nil {
		return false
	}
	ts, _ := md["deletionTimestamp"].(string)
	return ts != ""
}

func (s *k8sStore) broadcastLocked(gvr string, ev watchEvent) {
	for ch := range s.watchers[gvr] {
		select {
		case ch <- ev:
		default:
		}
	}
}

func (s *k8sStore) putLocked(gvr, key string, obj map[string]any) map[string]any {
	if s.objects[gvr] == nil {
		s.objects[gvr] = map[string]map[string]any{}
	}
	cp := cloneMap(obj)
	md, _ := cp["metadata"].(map[string]any)
	if md == nil {
		md = map[string]any{}
		cp["metadata"] = md
	}

	// K8s finalizer completion: if deletionTimestamp is set and all finalizers
	// are now gone, remove the object and emit DELETED.
	if isDeleting(cp) && !hasFinalizers(cp) {
		rv := s.nextRVLocked()
		md["resourceVersion"] = rv
		delete(s.objects[gvr], key)
		s.broadcastLocked(gvr, watchEvent{Type: "DELETED", Object: cloneMap(cp)})
		return cloneMap(cp)
	}

	if existing, existed := s.objects[gvr][key]; existed {
		emd, _ := existing["metadata"].(map[string]any)
		if (md["uid"] == nil || md["uid"] == "") && emd != nil && emd["uid"] != nil {
			md["uid"] = emd["uid"]
		}
		if emd != nil && emd["resourceVersion"] != nil {
			md["resourceVersion"] = emd["resourceVersion"]
		}
		bOld, _ := json.Marshal(existing)
		bNew, _ := json.Marshal(cp)
		if bytes.Equal(bOld, bNew) {
			return cloneMap(existing)
		}
	}

	rv := s.nextRVLocked()
	md["resourceVersion"] = rv
	if md["uid"] == nil || md["uid"] == "" {
		md["uid"] = "uid-" + rv
	}

	_, existed := s.objects[gvr][key]
	s.objects[gvr][key] = cp
	evType := "ADDED"
	if existed {
		evType = "MODIFIED"
	}
	s.broadcastLocked(gvr, watchEvent{Type: evType, Object: cloneMap(cp)})

	// Simulate K8s garbage collector: if an object is created with a controller
	// ownerReference whose owner UID no longer exists (e.g. an in-flight SSA
	// arriving just after the parent WorkerPool was deleted), GC immediately
	// reaps it.
	if s.hasMissingControllerOwnerLocked(cp) {
		s.deleteLocked(gvr, key)
		return cloneMap(cp)
	}

	// Simulate K8s Deployment controller: reconcile ReplicaSet & Pods to match
	// Deployment spec.replicas.
	if gvr == "apps/v1/deployments" {
		s.reconcileDeploymentPodsLocked(key, cp)
	}
	return cloneMap(cp)
}

func (s *k8sStore) hasMissingControllerOwnerLocked(obj map[string]any) bool {
	md, _ := obj["metadata"].(map[string]any)
	if md == nil {
		return false
	}
	refs, _ := md["ownerReferences"].([]any)
	for _, raw := range refs {
		ref, _ := raw.(map[string]any)
		isCtrl, _ := ref["controller"].(bool)
		ownerUID, _ := ref["uid"].(string)
		if !isCtrl || ownerUID == "" {
			continue
		}
		if !s.uidExistsLocked(ownerUID) {
			return true
		}
	}
	return false
}

func (s *k8sStore) uidExistsLocked(uid string) bool {
	for _, m := range s.objects {
		for _, obj := range m {
			md, _ := obj["metadata"].(map[string]any)
			if md != nil && md["uid"] == uid {
				return true
			}
		}
	}
	return false
}

func (s *k8sStore) deleteLocked(gvr, key string) (map[string]any, bool) {
	obj, exists := s.objects[gvr][key]
	if !exists {
		return nil, false
	}
	// Honor K8s finalizers: set deletionTimestamp and emit MODIFIED instead of
	// deleting immediately.
	if hasFinalizers(obj) {
		if !isDeleting(obj) {
			cp := cloneMap(obj)
			md, _ := cp["metadata"].(map[string]any)
			md["deletionTimestamp"] = time.Now().UTC().Format(time.RFC3339)
			return s.putLocked(gvr, key, cp), true
		}
		return cloneMap(obj), true
	}
	delete(s.objects[gvr], key)
	s.broadcastLocked(gvr, watchEvent{Type: "DELETED", Object: cloneMap(obj)})

	// Simulate K8s garbage collector cascading deletes for WorkerPool -> Deployment -> RS -> Pods.
	md, _ := obj["metadata"].(map[string]any)
	uid, _ := md["uid"].(string)
	if uid != "" {
		s.cascadeDeleteOwnedLocked(uid)
	}
	return cloneMap(obj), true
}

func (s *k8sStore) cascadeDeleteOwnedLocked(ownerUID string) {
	for gvr, m := range s.objects {
		var owned []string
		for k, obj := range m {
			md, _ := obj["metadata"].(map[string]any)
			refs, _ := md["ownerReferences"].([]any)
			for _, raw := range refs {
				ref, _ := raw.(map[string]any)
				if ref["uid"] == ownerUID {
					owned = append(owned, k)
					break
				}
			}
		}
		sort.Strings(owned)
		for _, k := range owned {
			s.deleteLocked(gvr, k)
		}
	}
}

func (s *k8sStore) reconcileDeploymentPodsLocked(depKey string, dep map[string]any) {
	md, _ := dep["metadata"].(map[string]any)
	ns, _ := md["namespace"].(string)
	depName, _ := md["name"].(string)
	depUID, _ := md["uid"].(string)
	spec, _ := dep["spec"].(map[string]any)
	if spec == nil {
		return
	}
	replicas := int64(1)
	if r, ok := spec["replicas"].(float64); ok {
		replicas = int64(r)
	}
	tmpl, _ := spec["template"].(map[string]any)
	tmplMD, _ := tmpl["metadata"].(map[string]any)
	tmplSpec, _ := tmpl["spec"].(map[string]any)
	labels := map[string]any{}
	if l, ok := tmplMD["labels"].(map[string]any); ok {
		for k, v := range l {
			labels[k] = v
		}
	}
	saName, _ := tmplSpec["serviceAccountName"].(string)
	if saName == "" {
		saName = "ateworker"
	}

	// Ensure a backing ReplicaSet exists owned by the Deployment.
	rsName := depName + "-rs"
	rsKey := ns + "/" + rsName
	rsObj, ok := s.objects["apps/v1/replicasets"][rsKey]
	if !ok {
		rsObj = s.putLocked("apps/v1/replicasets", rsKey, map[string]any{
			"apiVersion": "apps/v1",
			"kind":       "ReplicaSet",
			"metadata": map[string]any{
				"name":      rsName,
				"namespace": ns,
				"labels":    cloneMap(labels),
				"ownerReferences": []any{
					map[string]any{
						"apiVersion": "apps/v1",
						"kind":       "Deployment",
						"name":       depName,
						"uid":        depUID,
						"controller": true,
					},
				},
			},
			"spec": map[string]any{"replicas": replicas},
		})
	}
	rsMD, _ := rsObj["metadata"].(map[string]any)
	rsUID, _ := rsMD["uid"].(string)

	// Count live non-terminating non-terminal pods owned by this RS.
	var liveKeys []string
	for k, pod := range s.objects["v1/pods"] {
		if isDeleting(pod) {
			continue
		}
		st, _ := pod["status"].(map[string]any)
		phase, _ := st["phase"].(string)
		if phase == "Failed" || phase == "Succeeded" {
			continue
		}
		pmd, _ := pod["metadata"].(map[string]any)
		refs, _ := pmd["ownerReferences"].([]any)
		for _, raw := range refs {
			ref, _ := raw.(map[string]any)
			if ref["uid"] == rsUID {
				liveKeys = append(liveKeys, k)
				break
			}
		}
	}
	sort.Strings(liveKeys)

	// Scale up.
	for int64(len(liveKeys)) < replicas {
		s.podSeq++
		s.ipSeq++
		podName := fmt.Sprintf("%s-pod-%d", depName, s.podSeq)
		podIP := fmt.Sprintf("10.244.0.%d", s.ipSeq)
		podKey := ns + "/" + podName
		s.putLocked("v1/pods", podKey, makeWorkerPod(ns, podName, fmt.Sprintf("pod-uid-%d", s.podSeq), rsName, rsUID, saName, podIP, labels, true))
		liveKeys = append(liveKeys, podKey)
	}
	// Scale down.
	for int64(len(liveKeys)) > replicas {
		victim := liveKeys[len(liveKeys)-1]
		liveKeys = liveKeys[:len(liveKeys)-1]
		s.deleteLocked("v1/pods", victim)
	}
}

func makeWorkerPod(ns, name, uid, rsName, rsUID, saName, podIP string, labels map[string]any, ready bool) map[string]any {
	readyStr := "True"
	if !ready {
		readyStr = "False"
	}
	return map[string]any{
		"apiVersion": "v1",
		"kind":       "Pod",
		"metadata": map[string]any{
			"name":      name,
			"namespace": ns,
			"uid":       uid,
			"labels":    cloneMap(labels),
			"ownerReferences": []any{
				map[string]any{
					"apiVersion": "apps/v1",
					"kind":       "ReplicaSet",
					"name":       rsName,
					"uid":        rsUID,
					"controller": true,
				},
			},
		},
		"spec": map[string]any{
			"nodeName":           "node-1",
			"serviceAccountName": saName,
		},
		"status": map[string]any{
			"phase":  "Running",
			"podIP":  podIP,
			"podIPs": []any{map[string]any{"ip": podIP}},
			"conditions": []any{
				map[string]any{"type": "Ready", "status": readyStr},
			},
		},
	}
}

func (s *k8sStore) dropRandomWatch() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.watchCancel) == 0 {
		return
	}
	ids := make([]int64, 0, len(s.watchCancel))
	for id := range s.watchCancel {
		ids = append(ids, id)
	}
	sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
	s.watchCancel[ids[randIntn(len(ids))]]()
}

func deepMerge(dst, src map[string]any) map[string]any {
	if dst == nil {
		dst = map[string]any{}
	}
	for k, v := range src {
		if v == nil {
			delete(dst, k)
			continue
		}
		if vm, ok := v.(map[string]any); ok {
			if dm, ok := dst[k].(map[string]any); ok {
				dst[k] = deepMerge(dm, vm)
				continue
			}
		}
		dst[k] = v
	}
	return dst
}

func (s *k8sStore) maybeInjectWriteFault(w http.ResponseWriter, method string) bool {
	pct := int(s.faultPct.Load())
	if pct <= 0 || randIntn(100) >= pct {
		return false
	}
	if method == http.MethodPatch || method == http.MethodPut {
		if randIntn(2) == 0 {
			w.WriteHeader(http.StatusConflict)
			writeJSON(w, statusError(http.StatusConflict, "Conflict", "simulated optimistic lock conflict"))
			return true
		}
	}
	w.WriteHeader(http.StatusInternalServerError)
	writeJSON(w, statusError(http.StatusInternalServerError, "InternalError", "simulated transient apiserver error"))
	return true
}

func (s *k8sStore) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	p := strings.TrimSuffix(r.URL.Path, "/")
	if p == "" {
		p = "/"
	}
	if s.verbose {
		outf("K8S_REQ %s %s?%s accept=%s\n", r.Method, p, r.URL.RawQuery, r.Header.Get("Accept"))
	}
	w.Header().Set("Content-Type", "application/json")

	// Discovery endpoints.
	switch p {
	case "/api":
		writeJSON(w, map[string]any{"kind": "APIVersions", "versions": []string{"v1"}})
		return
	case "/api/v1":
		writeJSON(w, apiResourceList("v1", []apiRes{
			{"pods", "Pod", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
			{"pods/status", "Pod", true, []string{"get", "update", "patch"}},
			{"secrets", "Secret", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
			{"configmaps", "ConfigMap", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
			{"services", "Service", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
			{"serviceaccounts", "ServiceAccount", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
			{"events", "Event", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
			{"namespaces", "Namespace", false, []string{"get", "list", "watch"}},
		}))
		return
	case "/apis":
		writeJSON(w, map[string]any{
			"kind":       "APIGroupList",
			"apiVersion": "v1",
			"groups": []map[string]any{
				apiGroup("apps", "v1"),
				apiGroup("networking.k8s.io", "v1"),
				apiGroup("ate.dev", "v1"),
				apiGroup("events.k8s.io", "v1"),
				apiGroup("discovery.k8s.io", "v1"),
				apiGroup("coordination.k8s.io", "v1"),
				apiGroup("certificates.k8s.io", "v1"),
			},
		})
		return
	case "/apis/certificates.k8s.io/v1":
		writeJSON(w, apiResourceList("certificates.k8s.io/v1", []apiRes{
			{"clustertrustbundles", "ClusterTrustBundle", false, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
		}))
		return
	case "/apis/apps/v1":
		writeJSON(w, apiResourceList("apps/v1", []apiRes{
			{"deployments", "Deployment", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
			{"deployments/status", "Deployment", true, []string{"get", "update", "patch"}},
			{"deployments/scale", "Scale", true, []string{"get", "update", "patch"}},
			{"replicasets", "ReplicaSet", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
			{"statefulsets", "StatefulSet", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
			{"statefulsets/status", "StatefulSet", true, []string{"get", "update", "patch"}},
			{"daemonsets", "DaemonSet", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
		}))
		return
	case "/apis/networking.k8s.io/v1":
		writeJSON(w, apiResourceList("networking.k8s.io/v1", []apiRes{
			{"networkpolicies", "NetworkPolicy", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
		}))
		return
	case "/apis/ate.dev/v1":
		writeJSON(w, apiResourceList("ate.dev/v1", []apiRes{
			{"workerpools", "WorkerPool", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
			{"workerpools/status", "WorkerPool", true, []string{"get", "update", "patch"}},
			{"workerpools/scale", "Scale", true, []string{"get", "update", "patch"}},
			{"sandboxconfigs", "SandboxConfig", false, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
			{"sandboxconfigs/status", "SandboxConfig", false, []string{"get", "update", "patch"}},
			{"csidriverconfigs", "CSIDriverConfig", false, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
		}))
		return
	case "/apis/events.k8s.io/v1":
		writeJSON(w, apiResourceList("events.k8s.io/v1", []apiRes{
			{"events", "Event", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
		}))
		return
	case "/apis/discovery.k8s.io/v1":
		writeJSON(w, apiResourceList("discovery.k8s.io/v1", []apiRes{
			{"endpointslices", "EndpointSlice", true, []string{"get", "list", "watch"}},
		}))
		return
	case "/apis/coordination.k8s.io/v1":
		writeJSON(w, apiResourceList("coordination.k8s.io/v1", []apiRes{
			{"leases", "Lease", true, []string{"get", "list", "watch", "create", "update", "patch", "delete"}},
		}))
		return
	case "/version":
		writeJSON(w, map[string]any{"major": "1", "minor": "32", "gitVersion": "v1.32.0"})
		return
	}

	gv, ns, res, name, sub, ok := parseK8sPath(p)
	if !ok {
		http.NotFound(w, r)
		return
	}
	gvr := gv + "/" + res

	if r.Method == http.MethodGet && r.URL.Query().Get("watch") == "true" {
		s.handleWatch(w, r, gv, res, gvr, ns)
		return
	}

	switch r.Method {
	case http.MethodGet:
		s.mu.Lock()
		defer s.mu.Unlock()
		if name == "" {
			items := make([]map[string]any, 0)
			for k, obj := range s.objects[gvr] {
				if ns != "" && !strings.HasPrefix(k, ns+"/") {
					continue
				}
				items = append(items, cloneMap(obj))
			}
			writeJSON(w, map[string]any{
				"apiVersion": gv,
				"kind":       listKind(res),
				"metadata":   map[string]any{"resourceVersion": strconv.FormatInt(s.rv, 10)},
				"items":      items,
			})
			return
		}
		key := ns + "/" + name
		obj, exists := s.objects[gvr][key]
		if !exists {
			w.WriteHeader(http.StatusNotFound)
			writeJSON(w, statusError(http.StatusNotFound, "NotFound", res+" "+name+" not found"))
			return
		}
		writeJSON(w, cloneMap(obj))
		return

	case http.MethodPost:
		if s.maybeInjectWriteFault(w, r.Method) {
			return
		}
		body, _ := io.ReadAll(r.Body)
		var obj map[string]any
		if err := unmarshalBody(body, &obj); err != nil {
			w.WriteHeader(http.StatusBadRequest)
			writeJSON(w, statusError(http.StatusBadRequest, "BadRequest", err.Error()))
			return
		}
		md, _ := obj["metadata"].(map[string]any)
		if md == nil {
			md = map[string]any{}
			obj["metadata"] = md
		}
		objName, _ := md["name"].(string)
		if objName == "" {
			if gen, _ := md["generateName"].(string); gen != "" {
				objName = gen + strconv.FormatInt(s.rv+1, 10)
				md["name"] = objName
			}
		}
		if ns != "" {
			md["namespace"] = ns
		}
		key := ns + "/" + objName
		s.mu.Lock()
		saved := s.putLocked(gvr, key, obj)
		s.mu.Unlock()
		outf("K8S_WRITE method=POST gvr=%s key=%s\n", gvr, key)
		w.WriteHeader(http.StatusCreated)
		writeJSON(w, saved)
		return

	case http.MethodPut, http.MethodPatch:
		if s.maybeInjectWriteFault(w, r.Method) {
			return
		}
		body, _ := io.ReadAll(r.Body)
		var patch map[string]any
		if err := unmarshalBody(body, &patch); err != nil {
			w.WriteHeader(http.StatusBadRequest)
			writeJSON(w, statusError(http.StatusBadRequest, "BadRequest", err.Error()))
			return
		}
		key := ns + "/" + name
		isSSA := r.Header.Get("Content-Type") == "application/apply-patch+yaml"
		s.mu.Lock()
		existing := s.objects[gvr][key]
		if existing == nil && (r.Method == http.MethodPut || !isSSA || sub != "") {
			s.mu.Unlock()
			w.WriteHeader(http.StatusNotFound)
			writeJSON(w, statusError(http.StatusNotFound, "NotFound", res+" "+name+" not found"))
			return
		}
		// Optimistic concurrency check for non-SSA writes specifying resourceVersion.
		if !isSSA && existing != nil {
			if pmd, _ := patch["metadata"].(map[string]any); pmd != nil {
				if reqRV, _ := pmd["resourceVersion"].(string); reqRV != "" {
					emd, _ := existing["metadata"].(map[string]any)
					curRV, _ := emd["resourceVersion"].(string)
					if curRV != "" && reqRV != curRV {
						s.mu.Unlock()
						w.WriteHeader(http.StatusConflict)
						writeJSON(w, statusError(http.StatusConflict, "Conflict", "resourceVersion mismatch"))
						return
					}
				}
			}
		}
		var merged map[string]any
		if sub == "status" {
			merged = cloneMap(existing)
			if st, ok := patch["status"]; ok {
				merged["status"] = st
			}
		} else if r.Method == http.MethodPatch {
			if existing != nil {
				merged = deepMerge(cloneMap(existing), patch)
			} else {
				merged = cloneMap(patch)
			}
		} else {
			merged = cloneMap(patch)
		}
		md, _ := merged["metadata"].(map[string]any)
		if md == nil {
			md = map[string]any{}
			merged["metadata"] = md
		}
		md["name"] = name
		if ns != "" {
			md["namespace"] = ns
		}
		if merged["apiVersion"] == nil {
			merged["apiVersion"] = gv
		}
		if merged["kind"] == nil {
			merged["kind"] = singularKind(res)
		}
		saved := s.putLocked(gvr, key, merged)
		s.mu.Unlock()
		outf("K8S_WRITE method=%s gvr=%s key=%s sub=%s\n", r.Method, gvr, key, sub)
		writeJSON(w, saved)
		return

	case http.MethodDelete:
		if s.maybeInjectWriteFault(w, r.Method) {
			return
		}
		body, _ := io.ReadAll(r.Body)
		var delOpts struct {
			Preconditions *struct {
				UID string `json:"uid"`
			} `json:"preconditions"`
		}
		if len(body) > 0 {
			_ = json.Unmarshal(body, &delOpts)
		}
		key := ns + "/" + name
		s.mu.Lock()
		obj, exists := s.objects[gvr][key]
		if !exists {
			s.mu.Unlock()
			w.WriteHeader(http.StatusNotFound)
			writeJSON(w, statusError(http.StatusNotFound, "NotFound", key))
			return
		}
		if delOpts.Preconditions != nil && delOpts.Preconditions.UID != "" {
			md, _ := obj["metadata"].(map[string]any)
			if curUID, _ := md["uid"].(string); curUID != delOpts.Preconditions.UID {
				s.mu.Unlock()
				w.WriteHeader(http.StatusConflict)
				writeJSON(w, statusError(http.StatusConflict, "Conflict", "UID precondition failed"))
				return
			}
		}
		deleted, _ := s.deleteLocked(gvr, key)
		s.mu.Unlock()
		outf("K8S_WRITE method=DELETE gvr=%s key=%s\n", gvr, key)
		writeJSON(w, deleted)
		return
	}
	w.WriteHeader(http.StatusMethodNotAllowed)
}

func (s *k8sStore) handleWatch(w http.ResponseWriter, r *http.Request, gv, res, gvr, ns string) {
	watchCtx, cancel := context.WithCancel(r.Context())
	defer cancel()

	ch := make(chan watchEvent, 64)
	s.mu.Lock()
	if s.watchers[gvr] == nil {
		s.watchers[gvr] = map[chan watchEvent]struct{}{}
	}
	s.watchers[gvr][ch] = struct{}{}
	s.watchSeq++
	watchID := s.watchSeq
	s.watchCancel[watchID] = cancel
	sendInit := r.URL.Query().Get("sendInitialEvents") == "true"
	var initial []map[string]any
	rv := strconv.FormatInt(s.rv, 10)
	if sendInit {
		for k, obj := range s.objects[gvr] {
			if ns != "" && !strings.HasPrefix(k, ns+"/") {
				continue
			}
			initial = append(initial, cloneMap(obj))
		}
	}
	s.mu.Unlock()

	defer func() {
		s.mu.Lock()
		delete(s.watchers[gvr], ch)
		delete(s.watchCancel, watchID)
		s.mu.Unlock()
	}()

	flusher, _ := w.(http.Flusher)
	enc := json.NewEncoder(w)
	for _, obj := range initial {
		_ = enc.Encode(watchEvent{Type: "ADDED", Object: obj})
		if flusher != nil {
			flusher.Flush()
		}
	}
	if sendInit {
		_ = enc.Encode(watchEvent{
			Type: "BOOKMARK",
			Object: map[string]any{
				"apiVersion": gv,
				"kind":       singularKind(res),
				"metadata": map[string]any{
					"resourceVersion": rv,
					"annotations":     map[string]any{"k8s.io/initial-events-end": "true"},
				},
			},
		})
		if flusher != nil {
			flusher.Flush()
		}
	}

	for {
		select {
		case <-watchCtx.Done():
			return
		case ev := <-ch:
			if ns != "" {
				md, _ := ev.Object["metadata"].(map[string]any)
				if objNS, _ := md["namespace"].(string); objNS != ns {
					continue
				}
			}
			if err := enc.Encode(ev); err != nil {
				return
			}
			if flusher != nil {
				flusher.Flush()
			}
		}
	}
}

func unmarshalBody(b []byte, out *map[string]any) error {
	if err := json.Unmarshal(b, out); err == nil {
		return nil
	}
	j, err := yaml.YAMLToJSON(b)
	if err != nil {
		return err
	}
	return json.Unmarshal(j, out)
}

func parseK8sPath(p string) (gv, ns, res, name, sub string, ok bool) {
	var segs []string
	if strings.HasPrefix(p, "/api/v1/") {
		gv = "v1"
		segs = strings.Split(strings.TrimPrefix(p, "/api/v1/"), "/")
	} else if strings.HasPrefix(p, "/apis/") {
		rest := strings.Split(strings.TrimPrefix(p, "/apis/"), "/")
		if len(rest) < 3 {
			return "", "", "", "", "", false
		}
		gv = rest[0] + "/" + rest[1]
		segs = rest[2:]
	} else {
		return "", "", "", "", "", false
	}
	if len(segs) >= 2 && segs[0] == "namespaces" {
		ns = segs[1]
		segs = segs[2:]
	}
	if len(segs) == 0 {
		return "", "", "", "", "", false
	}
	res = segs[0]
	if len(segs) >= 2 {
		name = segs[1]
	}
	if len(segs) >= 3 {
		sub = segs[2]
	}
	return gv, ns, res, name, sub, true
}

type apiRes struct {
	name       string
	kind       string
	namespaced bool
	verbs      []string
}

func apiGroup(name, version string) map[string]any {
	gv := name + "/" + version
	return map[string]any{
		"name":             name,
		"versions":         []map[string]any{{"groupVersion": gv, "version": version}},
		"preferredVersion": map[string]any{"groupVersion": gv, "version": version},
	}
}

func apiResourceList(gv string, list []apiRes) map[string]any {
	out := make([]map[string]any, 0, len(list))
	for _, r := range list {
		out = append(out, map[string]any{
			"name":       r.name,
			"kind":       r.kind,
			"namespaced": r.namespaced,
			"verbs":      r.verbs,
		})
	}
	return map[string]any{
		"kind":         "APIResourceList",
		"apiVersion":   "v1",
		"groupVersion": gv,
		"resources":    out,
	}
}

func singularKind(res string) string {
	switch res {
	case "deployments":
		return "Deployment"
	case "statefulsets":
		return "StatefulSet"
	case "daemonsets":
		return "DaemonSet"
	case "replicasets":
		return "ReplicaSet"
	case "pods":
		return "Pod"
	case "secrets":
		return "Secret"
	case "configmaps":
		return "ConfigMap"
	case "services":
		return "Service"
	case "serviceaccounts":
		return "ServiceAccount"
	case "namespaces":
		return "Namespace"
	case "networkpolicies":
		return "NetworkPolicy"
	case "clustertrustbundles":
		return "ClusterTrustBundle"
	case "leases":
		return "Lease"
	case "endpointslices":
		return "EndpointSlice"
	case "workerpools":
		return "WorkerPool"
	case "sandboxconfigs":
		return "SandboxConfig"
	case "csidriverconfigs":
		return "CSIDriverConfig"
	case "events":
		return "Event"
	default:
		return res
	}
}

func listKind(res string) string {
	return singularKind(res) + "List"
}

func statusError(code int, reason, msg string) map[string]any {
	return map[string]any{
		"kind":       "Status",
		"apiVersion": "v1",
		"status":     "Failure",
		"reason":     reason,
		"message":    msg,
		"code":       code,
	}
}

func writeJSON(w http.ResponseWriter, v any) {
	_ = json.NewEncoder(w).Encode(v)
}

// --- Stateful ateapi.ControlServer ---

type fakeAteAPI struct {
	ateapi.UnimplementedControlServer
	mu       sync.Mutex
	ver      int64
	workers  map[string]*ateapi.Worker
	faultPct atomic.Int32
}

func (f *fakeAteAPI) maybeFault() error {
	pct := int(f.faultPct.Load())
	if pct <= 0 || randIntn(100) >= pct {
		return nil
	}
	if randIntn(2) == 0 {
		return status.Error(codes.Unavailable, "simulated ateapi unavailable")
	}
	return status.Error(codes.Aborted, "simulated ateapi version conflict")
}

func (f *fakeAteAPI) cloneWorker(w *ateapi.Worker) *ateapi.Worker {
	return proto.Clone(w).(*ateapi.Worker)
}

func (f *fakeAteAPI) ListWorkers(_ context.Context, _ *ateapi.ListWorkersRequest) (*ateapi.ListWorkersResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	outln("ATEAPI_RPC method=ListWorkers")
	var out []*ateapi.Worker
	for _, w := range f.workers {
		out = append(out, f.cloneWorker(w))
	}
	return &ateapi.ListWorkersResponse{Workers: out}, nil
}

func (f *fakeAteAPI) GetWorker(_ context.Context, req *ateapi.GetWorkerRequest) (*ateapi.Worker, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	name := req.GetWorker().GetName()
	w, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	return f.cloneWorker(w), nil
}

func (f *fakeAteAPI) CreateWorker(_ context.Context, req *ateapi.CreateWorkerRequest) (*ateapi.Worker, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	w := f.cloneWorker(req.GetWorker())
	name := w.GetMetadata().GetName()
	if _, exists := f.workers[name]; exists {
		return nil, status.Error(codes.AlreadyExists, "worker already exists")
	}
	f.ver++
	if w.Metadata == nil {
		w.Metadata = &ateapi.ResourceMetadata{Name: name}
	}
	w.Metadata.Version = f.ver
	w.Status = &ateapi.WorkerStatus{State: ateapi.WorkerState_WORKER_STATE_UNAVAILABLE}
	f.workers[name] = w
	outf("ATEAPI_RPC method=CreateWorker name=%s\n", name)
	return f.cloneWorker(w), nil
}

func (f *fakeAteAPI) UpdateWorker(_ context.Context, req *ateapi.UpdateWorkerRequest) (*ateapi.Worker, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	in := req.GetWorker()
	name := in.GetMetadata().GetName()
	cur, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	if in.GetMetadata().GetVersion() != 0 && in.GetMetadata().GetVersion() != cur.GetMetadata().GetVersion() {
		return nil, status.Error(codes.Aborted, "worker version mismatch")
	}
	f.ver++
	cur.Labels = maps.Clone(in.GetLabels())
	cur.Metadata.Version = f.ver
	outf("ATEAPI_RPC method=UpdateWorker name=%s\n", name)
	return f.cloneWorker(cur), nil
}

func (f *fakeAteAPI) MarkWorkerAvailable(_ context.Context, req *ateapi.MarkWorkerAvailableRequest) (*ateapi.MarkWorkerAvailableResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	name := req.GetWorker().GetName()
	cur, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	f.ver++
	cur.Metadata.Version = f.ver
	cur.Status = &ateapi.WorkerStatus{State: ateapi.WorkerState_WORKER_STATE_ACTIVE}
	outf("ATEAPI_RPC method=MarkWorkerAvailable name=%s\n", name)
	return &ateapi.MarkWorkerAvailableResponse{Worker: f.cloneWorker(cur)}, nil
}

func (f *fakeAteAPI) MarkWorkerUnavailable(_ context.Context, req *ateapi.MarkWorkerUnavailableRequest) (*ateapi.MarkWorkerUnavailableResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	name := req.GetWorker().GetName()
	cur, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	f.ver++
	cur.Metadata.Version = f.ver
	cur.Status = &ateapi.WorkerStatus{State: ateapi.WorkerState_WORKER_STATE_UNAVAILABLE}
	outf("ATEAPI_RPC method=MarkWorkerUnavailable name=%s\n", name)
	return &ateapi.MarkWorkerUnavailableResponse{Worker: f.cloneWorker(cur)}, nil
}

func (f *fakeAteAPI) DrainWorker(_ context.Context, req *ateapi.DrainWorkerRequest) (*ateapi.DrainWorkerResponse, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	name := req.GetWorker().GetName()
	cur, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	f.ver++
	cur.Metadata.Version = f.ver
	cur.Status = &ateapi.WorkerStatus{State: ateapi.WorkerState_WORKER_STATE_DRAINING}
	outf("ATEAPI_RPC method=DrainWorker name=%s\n", name)
	return &ateapi.DrainWorkerResponse{Worker: f.cloneWorker(cur)}, nil
}

func (f *fakeAteAPI) DeleteWorker(_ context.Context, req *ateapi.DeleteWorkerRequest) (*ateapi.Worker, error) {
	if err := f.maybeFault(); err != nil {
		return nil, err
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	name := req.GetWorker().GetName()
	w, ok := f.workers[name]
	if !ok {
		return nil, status.Error(codes.NotFound, "worker not found")
	}
	delete(f.workers, name)
	outf("ATEAPI_RPC method=DeleteWorker name=%s\n", name)
	return f.cloneWorker(w), nil
}

// --- Deterministic chaos + invariant verification scenario ---

func waitUntil(timeout time.Duration, cond func() bool) bool {
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		if cond() {
			return true
		}
		time.Sleep(10 * time.Millisecond)
	}
	return cond()
}

func (s *k8sStore) checkLiveInvariants(ate *fakeAteAPI, expectedReplicas int64, expectedLabelVal string) string {
	s.mu.Lock()
	defer s.mu.Unlock()
	ate.mu.Lock()
	defer ate.mu.Unlock()

	// 1. Deployment exists with expected replicas, ServiceAccount & NetworkPolicy exist.
	dep, ok := s.objects["apps/v1/deployments"]["ate-system/ci-runner"]
	if !ok {
		return "missing Deployment ate-system/ci-runner"
	}
	spec, _ := dep["spec"].(map[string]any)
	gotRep, _ := spec["replicas"].(float64)
	if int64(gotRep) != expectedReplicas {
		return fmt.Sprintf("Deployment replicas=%d want=%d", int64(gotRep), expectedReplicas)
	}
	if _, ok := s.objects["v1/serviceaccounts"]["ate-system/ateworker"]; !ok {
		return "missing ServiceAccount ate-system/ateworker"
	}
	if len(s.objects["networking.k8s.io/v1/networkpolicies"]) == 0 {
		return "missing NetworkPolicy for WorkerPool"
	}

	// 2. SandboxConfig protection: default must still exist with deletionTimestamp & protection finalizer.
	sc, ok := s.objects["ate.dev/v1/sandboxconfigs"]["/default"]
	if !ok {
		return "SandboxConfig/default was deleted while still in use by WorkerPool/ci-runner"
	}
	if !hasFinalizers(sc) {
		return "SandboxConfig/default lost its protection finalizer while still in use"
	}

	// 3. Exact Pod <-> Worker bijection, state accuracy, label propagation, and terminal pod cleanup.
	expectedWorkers := map[string]ateapi.WorkerState{}
	for k, pod := range s.objects["v1/pods"] {
		st, _ := pod["status"].(map[string]any)
		phase, _ := st["phase"].(string)
		if phase == "Failed" || phase == "Succeeded" {
			return fmt.Sprintf("terminal pod %s (phase=%s) was not deleted by workersync", k, phase)
		}
		md, _ := pod["metadata"].(map[string]any)
		uid, _ := md["uid"].(string)
		wantState := ateapi.WorkerState_WORKER_STATE_UNAVAILABLE
		if isDeleting(pod) {
			wantState = ateapi.WorkerState_WORKER_STATE_DRAINING
		} else {
			conds, _ := st["conditions"].([]any)
			for _, raw := range conds {
				c, _ := raw.(map[string]any)
				if c["type"] == "Ready" && c["status"] == "True" {
					wantState = ateapi.WorkerState_WORKER_STATE_ACTIVE
				}
			}
		}
		expectedWorkers[uid] = wantState
	}

	if len(ate.workers) != len(expectedWorkers) {
		return fmt.Sprintf("worker count mismatch: ateapi=%d pods=%d", len(ate.workers), len(expectedWorkers))
	}
	for uid, wantState := range expectedWorkers {
		w, exists := ate.workers[uid]
		if !exists {
			return fmt.Sprintf("missing worker in ateapi for pod uid=%s", uid)
		}
		if w.GetStatus().GetState() != wantState {
			return fmt.Sprintf("worker %s state=%v want=%v", uid, w.GetStatus().GetState(), wantState)
		}
		if expectedLabelVal != "" && w.GetLabels()["chaos-gen"] != expectedLabelVal {
			return fmt.Sprintf("worker %s label chaos-gen=%q want=%q", uid, w.GetLabels()["chaos-gen"], expectedLabelVal)
		}
	}
	return ""
}

func runChaosScenario(store *k8sStore, ate *fakeAteAPI, faultPct int32) {
	// Phase 1: Wait for initial convergence (Deployment + 2 ACTIVE workers + SandboxConfig finalizer).
	ok := waitUntil(10*time.Second, func() bool {
		store.mu.Lock()
		defer store.mu.Unlock()
		ate.mu.Lock()
		defer ate.mu.Unlock()
		if len(ate.workers) != 2 {
			return false
		}
		for _, w := range ate.workers {
			if w.GetStatus().GetState() != ateapi.WorkerState_WORKER_STATE_ACTIVE {
				return false
			}
		}
		sc := store.objects["ate.dev/v1/sandboxconfigs"]["/default"]
		return sc != nil && hasFinalizers(sc)
	})
	if !ok {
		outln("INVARIANT_VIOLATION: timed out waiting for Phase 1 initial convergence")
		return
	}
	outln("CHAOS_PHASE1_CONVERGED")

	// Phase 2: Enable fault injection and drive random K8s + pod + SandboxConfig chaos.
	store.faultPct.Store(faultPct)
	ate.faultPct.Store(faultPct)

	// 2a. Attempt to delete SandboxConfig/default while WorkerPool uses it.
	store.mu.Lock()
	store.deleteLocked("ate.dev/v1/sandboxconfigs", "/default")
	store.mu.Unlock()

	// 2b. Scale WorkerPool to a random target in [1..3] and mutate its labels.
	targetReplicas := int64(1 + randIntn(3))
	store.mu.Lock()
	if wp, exists := store.objects["ate.dev/v1/workerpools"]["ate-system/ci-runner"]; exists {
		cp := cloneMap(wp)
		spec, _ := cp["spec"].(map[string]any)
		spec["replicas"] = targetReplicas
		md, _ := cp["metadata"].(map[string]any)
		labels, _ := md["labels"].(map[string]any)
		if labels == nil {
			labels = map[string]any{}
			md["labels"] = labels
		}
		labels["chaos-gen"] = "v2"
		if gen, ok := md["generation"].(float64); ok {
			md["generation"] = int64(gen) + 1
		}
		store.putLocked("ate.dev/v1/workerpools", "ate-system/ci-runner", cp)
	}
	store.mu.Unlock()

	time.Sleep(50 * time.Millisecond)
	store.dropRandomWatch()

	// 2c. Pick a live pod and perform a coalesced same-name replacement (new UID!).
	store.mu.Lock()
	var podKeys []string
	for k := range store.objects["v1/pods"] {
		podKeys = append(podKeys, k)
	}
	sort.Strings(podKeys)
	if len(podKeys) > 0 {
		victimKey := podKeys[randIntn(len(podKeys))]
		oldPod := store.objects["v1/pods"][victimKey]
		omd, _ := oldPod["metadata"].(map[string]any)
		ospec, _ := oldPod["spec"].(map[string]any)
		olabels, _ := omd["labels"].(map[string]any)
		refs, _ := omd["ownerReferences"].([]any)
		var rsName, rsUID string
		if len(refs) > 0 {
			r0, _ := refs[0].(map[string]any)
			rsName, _ = r0["name"].(string)
			rsUID, _ = r0["uid"].(string)
		}
		store.podSeq++
		store.ipSeq++
		newPod := makeWorkerPod(
			omd["namespace"].(string),
			omd["name"].(string),
			fmt.Sprintf("pod-uid-replaced-%d", store.podSeq),
			rsName, rsUID,
			ospec["serviceAccountName"].(string),
			fmt.Sprintf("10.244.0.%d", store.ipSeq),
			olabels,
			true,
		)
		store.putLocked("v1/pods", victimKey, newPod)
	}
	store.mu.Unlock()

	time.Sleep(50 * time.Millisecond)

	// 2d. Inject a terminal (Failed) worker pod — workersync must delete it and deregister its worker.
	store.mu.Lock()
	store.podSeq++
	store.ipSeq++
	failedPod := makeWorkerPod(
		"ate-system",
		fmt.Sprintf("ci-runner-failed-%d", store.podSeq),
		fmt.Sprintf("pod-uid-failed-%d", store.podSeq),
		"ci-runner-rs", "rs-orphan",
		"ateworker",
		fmt.Sprintf("10.244.0.%d", store.ipSeq),
		map[string]any{"ate.dev/worker-pool": "ci-runner"},
		false,
	)
	failedPod["status"].(map[string]any)["phase"] = "Failed"
	store.putLocked("v1/pods", "ate-system/"+failedPod["metadata"].(map[string]any)["name"].(string), failedPod)
	store.mu.Unlock()

	time.Sleep(50 * time.Millisecond)

	// 2e. Flip a live pod Ready=False -> wait -> Ready=True.
	store.mu.Lock()
	podKeys = podKeys[:0]
	for k, p := range store.objects["v1/pods"] {
		st, _ := p["status"].(map[string]any)
		if st["phase"] == "Running" {
			podKeys = append(podKeys, k)
		}
	}
	sort.Strings(podKeys)
	var toggledKey string
	if len(podKeys) > 0 {
		toggledKey = podKeys[randIntn(len(podKeys))]
		cp := cloneMap(store.objects["v1/pods"][toggledKey])
		cp["status"].(map[string]any)["conditions"] = []any{
			map[string]any{"type": "Ready", "status": "False"},
		}
		store.putLocked("v1/pods", toggledKey, cp)
	}
	store.mu.Unlock()

	time.Sleep(40 * time.Millisecond)
	store.dropRandomWatch()

	store.mu.Lock()
	if toggledKey != "" {
		if cur, ok := store.objects["v1/pods"][toggledKey]; ok {
			cp := cloneMap(cur)
			cp["status"].(map[string]any)["conditions"] = []any{
				map[string]any{"type": "Ready", "status": "True"},
			}
			store.putLocked("v1/pods", toggledKey, cp)
		}
	}
	store.mu.Unlock()

	outln("CHAOS_PHASE2_DONE")

	// Phase 3: Heal faults and wait for full convergence of all live invariants.
	store.faultPct.Store(0)
	ate.faultPct.Store(0)

	var lastViolation string
	converged := waitUntil(20*time.Second, func() bool {
		lastViolation = store.checkLiveInvariants(ate, targetReplicas, "v2")
		return lastViolation == ""
	})
	if !converged {
		outf("INVARIANT_VIOLATION: Phase 3 live convergence failed: %s\n", lastViolation)
		return
	}
	outf("CHAOS_PHASE3_INVARIANTS_OK replicas=%d\n", targetReplicas)

	// Phase 4: Delete WorkerPool/ci-runner -> cascading delete of Deployment & Pods ->
	// verify zero leaked workers in ateapi AND SandboxConfig/default finalizer released & deleted.
	store.mu.Lock()
	store.deleteLocked("ate.dev/v1/workerpools", "ate-system/ci-runner")
	store.mu.Unlock()

	cleaned := waitUntil(20*time.Second, func() bool {
		store.mu.Lock()
		defer store.mu.Unlock()
		ate.mu.Lock()
		defer ate.mu.Unlock()
		if len(ate.workers) != 0 {
			return false
		}
		if _, scExists := store.objects["ate.dev/v1/sandboxconfigs"]["/default"]; scExists {
			return false
		}
		return true
	})
	if !cleaned {
		store.mu.Lock()
		_, scExists := store.objects["ate.dev/v1/sandboxconfigs"]["/default"]
		podCount := len(store.objects["v1/pods"])
		store.mu.Unlock()
		ate.mu.Lock()
		workerCount := len(ate.workers)
		ate.mu.Unlock()
		outf("INVARIANT_VIOLATION: Phase 4 cleanup failed: workers=%d pods=%d sandboxConfigStillExists=%v\n", workerCount, podCount, scExists)
		return
	}
	outln("SCENARIO_PASS")
}

func main() {
	caPEM, err := os.ReadFile("/certs/ca.crt")
	if err != nil {
		panic(err)
	}
	srvCert, err := tls.LoadX509KeyPair("/certs/server.crt", "/certs/server.key")
	if err != nil {
		panic(err)
	}
	caPool := x509.NewCertPool()
	caPool.AppendCertsFromPEM(caPEM)

	scenario := os.Getenv("K8SSIM_SCENARIO")
	verbose := scenario != "chaos"
	faultPct := int32(0)
	if v := os.Getenv("K8SSIM_FAULT_PCT"); v != "" {
		if n, err := strconv.Atoi(v); err == nil {
			faultPct = int32(n)
		}
	}

	// 1. Start simulated K8s API server on 10.96.0.1:443.
	store := newK8sStore(verbose)
	k8sLn, err := net.Listen("tcp", "10.96.0.1:443")
	if err != nil {
		panic(err)
	}
	k8sTLS := tls.NewListener(k8sLn, &tls.Config{
		MinVersion:   tls.VersionTLS12,
		Certificates: []tls.Certificate{srvCert},
	})
	go func() {
		outln("K8SSIM_READY addr=10.96.0.1:443")
		if err := http.Serve(k8sTLS, store); err != nil {
			fmt.Fprintf(os.Stderr, "k8s serve: %v\n", err)
		}
	}()

	// 2. Start stateful fake ateapi gRPC server on 10.96.0.2:443.
	ateLn, err := net.Listen("tcp", "10.96.0.2:443")
	if err != nil {
		panic(err)
	}
	ateSrv := grpc.NewServer(grpc.Creds(credentials.NewTLS(&tls.Config{
		MinVersion:   tls.VersionTLS12,
		Certificates: []tls.Certificate{srvCert},
		ClientAuth:   tls.RequireAndVerifyClientCert,
		ClientCAs:    caPool,
	})))
	ate := &fakeAteAPI{workers: map[string]*ateapi.Worker{}}
	ateapi.RegisterControlServer(ateSrv, ate)
	go func() {
		outln("ATEAPI_READY addr=10.96.0.2:443")
		if err := ateSrv.Serve(ateLn); err != nil {
			fmt.Fprintf(os.Stderr, "ateapi serve: %v\n", err)
		}
	}()

	if scenario == "chaos" {
		go runChaosScenario(store, ate, faultPct)
	}

	select {}
}

// outln and outf write the simulator's protocol lines (ATEAPI_RPC, CHAOS_*,
// INVARIANT_VIOLATION, ...) to stdout, which the uatu harness scans.
func outln(a ...any) { fmt.Println(a...) } // pasta:ignore

func outf(format string, a ...any) { fmt.Printf(format, a...) } // pasta:ignore
