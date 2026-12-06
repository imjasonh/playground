// Command k8ssim runs a real k8s.io/apiserver GenericAPIServer backed by a
// deterministic, fault-injectable in-memory storage.Interface (HTTPS on
// 10.96.0.1:443) inside uatu's deterministic multi-process Wasm cluster.
// The ateapi Control gRPC server runs in a separate Wasm process (ateapisim)
// so that k8ssim has no etcd/ateapi protobuf conflict and the cluster can
// inject independent atecontroller <-> k8s vs. atecontroller <-> ateapi
// network partitions.
package main

import (
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/json"
	"encoding/pem"
	"fmt"
	"maps"
	"math/big"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync/atomic"
	"time"

	atev1 "go.ate.dev/substrate/api/infra/k8s/ate/v1"
	ateversioned "go.ate.dev/substrate/pkg/client/clientset/versioned"
	appsv1 "k8s.io/api/apps/v1"
	corev1 "k8s.io/api/core/v1"
	apierrors "k8s.io/apimachinery/pkg/api/errors"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/types"
	"k8s.io/client-go/kubernetes"
	"k8s.io/client-go/rest"
	"k8s.io/utils/ptr"
)

// inProcessRoundTripper invokes the real GenericAPIServer http.Handler directly
// in-memory so the simulator's own K8s controller (Deployment/GC) and chaos
// driver bypass VirtualNet partitions.
type inProcessRoundTripper struct {
	handler http.Handler
}

func (rt inProcessRoundTripper) RoundTrip(req *http.Request) (*http.Response, error) {
	rec := httptest.NewRecorder()
	rt.handler.ServeHTTP(rec, req)
	return rec.Result(), nil
}

// --- Admin HTTP client for the standalone ateapisim process ---

type workerSummary struct {
	Name   string            `json:"name"`
	State  string            `json:"state"`
	Labels map[string]string `json:"labels,omitempty"`
}

type ateAdminClient struct {
	baseURL string
	http    *http.Client
}

func newAteAdminClient(baseURL string) *ateAdminClient {
	return &ateAdminClient{
		baseURL: baseURL,
		http:    &http.Client{Timeout: 5 * time.Second},
	}
}

func (c *ateAdminClient) listWorkers(ctx context.Context) (map[string]workerSummary, error) {
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, c.baseURL+"/admin/workers", nil)
	if err != nil {
		return nil, err
	}
	resp, err := c.http.Do(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return nil, fmt.Errorf("admin/workers status %d", resp.StatusCode)
	}
	var out map[string]workerSummary
	if err := json.NewDecoder(resp.Body).Decode(&out); err != nil {
		return nil, err
	}
	return out, nil
}

type actorSummary struct {
	Name      string `json:"name"`
	Atespace  string `json:"atespace"`
	State     string `json:"state"`
	HasPolicy bool   `json:"has_policy"`
	Worker    string `json:"worker,omitempty"`
}

func (c *ateAdminClient) listActors(ctx context.Context) (map[string]actorSummary, error) {
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, c.baseURL+"/admin/actors", nil)
	if err != nil {
		return nil, err
	}
	resp, err := c.http.Do(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return nil, fmt.Errorf("admin/actors status %d", resp.StatusCode)
	}
	var out map[string]actorSummary
	if err := json.NewDecoder(resp.Body).Decode(&out); err != nil {
		return nil, err
	}
	return out, nil
}

func (c *ateAdminClient) setFaultPct(ctx context.Context, pct int32) {
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, fmt.Sprintf("%s/admin/fault?pct=%d", c.baseURL, pct), nil)
	if err != nil {
		return
	}
	resp, err := c.http.Do(req)
	if err == nil {
		resp.Body.Close()
	}
}

func (c *ateAdminClient) setQueued(ctx context.Context, queued int) error {
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, fmt.Sprintf("%s/admin/queue?queued=%d", c.baseURL, queued), nil)
	if err != nil {
		return err
	}
	resp, err := c.http.Do(req)
	if err != nil {
		return err
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return fmt.Errorf("admin/queue status %d", resp.StatusCode)
	}
	return nil
}

// --- Simulated kube-controller-manager (Deployment/RS/Pod + GC) ---

type kubeControllerSim struct {
	k8s    kubernetes.Interface
	ateK8s ateversioned.Interface
	podSeq atomic.Int64
	ipSeq  atomic.Int64
}

func (c *kubeControllerSim) makePod(ns, name, rsName string, rsUID types.UID, saName string, labels map[string]string, ready bool) *corev1.Pod {
	ip := fmt.Sprintf("10.244.0.%d", c.ipSeq.Add(1))
	condStatus := corev1.ConditionTrue
	if !ready {
		condStatus = corev1.ConditionFalse
	}
	return &corev1.Pod{
		ObjectMeta: metav1.ObjectMeta{
			Name:      name,
			Namespace: ns,
			Labels:    maps.Clone(labels),
			OwnerReferences: []metav1.OwnerReference{
				{
					APIVersion: "apps/v1",
					Kind:       "ReplicaSet",
					Name:       rsName,
					UID:        rsUID,
					Controller: ptr.To(true),
				},
			},
		},
		Spec: corev1.PodSpec{
			NodeName:           "node-1",
			ServiceAccountName: saName,
		},
		Status: corev1.PodStatus{
			Phase:  corev1.PodRunning,
			PodIP:  ip,
			PodIPs: []corev1.PodIP{{IP: ip}},
			Conditions: []corev1.PodCondition{
				{Type: corev1.PodReady, Status: condStatus},
			},
		},
	}
}

func (c *kubeControllerSim) runLoop(ctx context.Context) {
	for {
		select {
		case <-ctx.Done():
			return
		default:
			c.reconcileOnce(ctx)
			time.Sleep(15 * time.Millisecond)
		}
	}
}

func (c *kubeControllerSim) reconcileOnce(ctx context.Context) {
	nsList, err := c.k8s.CoreV1().Namespaces().List(ctx, metav1.ListOptions{})
	if err != nil {
		return
	}
	for _, nsObj := range nsList.Items {
		c.reconcileNamespace(ctx, nsObj.Name)
	}
}

func (c *kubeControllerSim) reconcileNamespace(ctx context.Context, ns string) {
	// 1. Collect live WorkerPool UIDs for GC.
	wpList, err := c.ateK8s.AteV1().WorkerPools(ns).List(ctx, metav1.ListOptions{})
	if err != nil {
		return
	}
	liveWPs := map[types.UID]bool{}
	for _, wp := range wpList.Items {
		liveWPs[wp.UID] = true
	}

	// 2. GC Deployments whose controller WorkerPool is gone; reconcile live Deployments -> RS -> Pods.
	depList, err := c.k8s.AppsV1().Deployments(ns).List(ctx, metav1.ListOptions{})
	if err != nil {
		return
	}
	liveDeps := map[types.UID]bool{}
	for _, dep := range depList.Items {
		if ref := metav1.GetControllerOf(&dep); ref != nil && ref.Kind == "WorkerPool" && !liveWPs[ref.UID] {
			_ = c.k8s.AppsV1().Deployments(ns).Delete(ctx, dep.Name, metav1.DeleteOptions{})
			continue
		}
		liveDeps[dep.UID] = true
		c.reconcileDeployment(ctx, &dep)
	}

	// 3. GC NetworkPolicies whose controller WorkerPool is gone.
	if npList, err := c.k8s.NetworkingV1().NetworkPolicies(ns).List(ctx, metav1.ListOptions{}); err == nil {
		for _, np := range npList.Items {
			if ref := metav1.GetControllerOf(&np); ref != nil && ref.Kind == "WorkerPool" && !liveWPs[ref.UID] {
				_ = c.k8s.NetworkingV1().NetworkPolicies(ns).Delete(ctx, np.Name, metav1.DeleteOptions{})
			}
		}
	}

	// 4. GC ReplicaSets whose controller Deployment is gone.
	rsList, err := c.k8s.AppsV1().ReplicaSets(ns).List(ctx, metav1.ListOptions{})
	if err != nil {
		return
	}
	liveRSs := map[types.UID]bool{}
	for _, rs := range rsList.Items {
		if ref := metav1.GetControllerOf(&rs); ref != nil && ref.Kind == "Deployment" && !liveDeps[ref.UID] {
			_ = c.k8s.AppsV1().ReplicaSets(ns).Delete(ctx, rs.Name, metav1.DeleteOptions{})
			continue
		}
		liveRSs[rs.UID] = true
	}

	// 5. GC Pods whose controller ReplicaSet is gone (except synthetic failed pods with rs-orphan).
	if podList, err := c.k8s.CoreV1().Pods(ns).List(ctx, metav1.ListOptions{}); err == nil {
		for _, pod := range podList.Items {
			ref := metav1.GetControllerOf(&pod)
			if ref != nil && ref.Kind == "ReplicaSet" && ref.UID != "rs-orphan" && !liveRSs[ref.UID] {
				_ = c.k8s.CoreV1().Pods(ns).Delete(ctx, pod.Name, metav1.DeleteOptions{})
			}
		}
	}
}

func (c *kubeControllerSim) reconcileDeployment(ctx context.Context, dep *appsv1.Deployment) {
	ns := dep.Namespace
	replicas := int32(1)
	if dep.Spec.Replicas != nil {
		replicas = *dep.Spec.Replicas
	}
	rsName := dep.Name + "-rs"
	rs, err := c.k8s.AppsV1().ReplicaSets(ns).Get(ctx, rsName, metav1.GetOptions{})
	if apierrors.IsNotFound(err) {
		rs, err = c.k8s.AppsV1().ReplicaSets(ns).Create(ctx, &appsv1.ReplicaSet{
			ObjectMeta: metav1.ObjectMeta{
				Name:      rsName,
				Namespace: ns,
				Labels:    maps.Clone(dep.Spec.Template.Labels),
				OwnerReferences: []metav1.OwnerReference{
					{
						APIVersion: "apps/v1",
						Kind:       "Deployment",
						Name:       dep.Name,
						UID:        dep.UID,
						Controller: ptr.To(true),
					},
				},
			},
			Spec: appsv1.ReplicaSetSpec{Replicas: ptr.To(replicas)},
		}, metav1.CreateOptions{})
	}
	if err != nil || rs == nil {
		return
	}

	podList, err := c.k8s.CoreV1().Pods(ns).List(ctx, metav1.ListOptions{})
	if err != nil {
		return
	}
	var livePods []corev1.Pod
	for _, p := range podList.Items {
		if p.DeletionTimestamp != nil || p.Status.Phase == corev1.PodFailed || p.Status.Phase == corev1.PodSucceeded {
			continue
		}
		if ref := metav1.GetControllerOf(&p); ref != nil && ref.UID == rs.UID {
			livePods = append(livePods, p)
		}
	}
	sort.Slice(livePods, func(i, j int) bool { return livePods[i].Name < livePods[j].Name })

	saName := dep.Spec.Template.Spec.ServiceAccountName
	if saName == "" {
		saName = "ateworker"
	}
	for int32(len(livePods)) < replicas {
		podName := fmt.Sprintf("%s-pod-%d", dep.Name, c.podSeq.Add(1))
		p := c.makePod(ns, podName, rs.Name, rs.UID, saName, dep.Spec.Template.Labels, true)
		created, err := c.k8s.CoreV1().Pods(ns).Create(ctx, p, metav1.CreateOptions{})
		if err != nil {
			return
		}
		livePods = append(livePods, *created)
	}
	for int32(len(livePods)) > replicas {
		victim := livePods[len(livePods)-1]
		livePods = livePods[:len(livePods)-1]
		_ = c.k8s.CoreV1().Pods(ns).Delete(ctx, victim.Name, metav1.DeleteOptions{})
	}
}

// --- Seed & Chaos + Invariant Scenario ---

func seedInitialObjects(ctx context.Context, k8s kubernetes.Interface, ateK8s ateversioned.Interface) error {
	if _, err := k8s.CoreV1().Namespaces().Create(ctx, &corev1.Namespace{
		ObjectMeta: metav1.ObjectMeta{Name: "ate-system"},
	}, metav1.CreateOptions{}); err != nil {
		return fmt.Errorf("seed namespace: %w", err)
	}
	if _, err := ateK8s.AteV1().SandboxConfigs().Create(ctx, &atev1.SandboxConfig{
		ObjectMeta: metav1.ObjectMeta{
			Name: "default",
			Annotations: map[string]string{
				atev1.SandboxConfigClassDefaultAnnotation: "true",
			},
		},
		Spec: atev1.SandboxConfigSpec{
			SandboxClass: atev1.SandboxClassGvisor,
		},
	}, metav1.CreateOptions{}); err != nil {
		return fmt.Errorf("seed sandboxconfig default: %w", err)
	}
	if _, err := ateK8s.AteV1().SandboxConfigs().Create(ctx, &atev1.SandboxConfig{
		ObjectMeta: metav1.ObjectMeta{
			Name: "alt",
		},
		Spec: atev1.SandboxConfigSpec{
			SandboxClass: atev1.SandboxClassGvisor,
		},
	}, metav1.CreateOptions{}); err != nil {
		return fmt.Errorf("seed sandboxconfig alt: %w", err)
	}
	if _, err := ateK8s.AteV1().WorkerPools("ate-system").Create(ctx, &atev1.WorkerPool{
		ObjectMeta: metav1.ObjectMeta{
			Name:      "ci-runner",
			Namespace: "ate-system",
			Labels:    map[string]string{"env": "sim"},
		},
		Spec: atev1.WorkerPoolSpec{
			Replicas: 2,
			SandboxClasses: []atev1.WorkerPoolSandboxClass{
				{
					Name:      atev1.SandboxClassGvisor,
					ConfigRef: &atev1.SandboxConfigReference{Name: "default"},
				},
			},
		},
	}, metav1.CreateOptions{}); err != nil {
		return fmt.Errorf("seed workerpool ci-runner: %w", err)
	}
	if _, err := ateK8s.AteV1().WorkerPools("ate-system").Create(ctx, &atev1.WorkerPool{
		ObjectMeta: metav1.ObjectMeta{
			Name:      "ci-runner-b",
			Namespace: "ate-system",
			Labels:    map[string]string{"env": "sim-b"},
		},
		Spec: atev1.WorkerPoolSpec{
			Replicas: 1,
			SandboxClasses: []atev1.WorkerPoolSandboxClass{
				{
					Name:      atev1.SandboxClassGvisor,
					ConfigRef: &atev1.SandboxConfigReference{Name: "default"},
				},
			},
		},
	}, metav1.CreateOptions{}); err != nil {
		return fmt.Errorf("seed workerpool ci-runner-b: %w", err)
	}
	return nil
}

func waitUntil(timeout time.Duration, cond func() bool) bool {
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		if cond() {
			return true
		}
		time.Sleep(15 * time.Millisecond)
	}
	return cond()
}

const (
	mitmCAPoolSecretName = "egress-mitm-ca-pool"
	mitmTrustBundleName  = "egress-mitm.ate.dev:mitm:primary-bundle"
)

type mitmCAPoolWire struct {
	CAs              []mitmCAWire
	ActiveForSigning string
}

type mitmCAWire struct {
	ID                 string
	SigningKeyPKCS8    []byte
	RootCertificateDER []byte
}

func makeMITMCAPoolWire(id string, serial int64) ([]byte, string, error) {
	key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		return nil, "", err
	}
	keyDER, err := x509.MarshalPKCS8PrivateKey(key)
	if err != nil {
		return nil, "", err
	}
	tmpl := &x509.Certificate{
		SerialNumber:          big.NewInt(serial),
		Subject:               pkix.Name{CommonName: "sim-mitm-" + id},
		NotBefore:             time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC),
		NotAfter:              time.Date(2036, 1, 1, 0, 0, 0, 0, time.UTC),
		KeyUsage:              x509.KeyUsageCertSign | x509.KeyUsageCRLSign,
		BasicConstraintsValid: true,
		IsCA:                  true,
	}
	certDER, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &key.PublicKey, key)
	if err != nil {
		return nil, "", err
	}
	certPEM := string(pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: certDER}))
	wire, err := json.Marshal(mitmCAPoolWire{
		CAs: []mitmCAWire{{
			ID:                 id,
			SigningKeyPKCS8:    keyDER,
			RootCertificateDER: certDER,
		}},
		ActiveForSigning: id,
	})
	if err != nil {
		return nil, "", err
	}
	return wire, certPEM, nil
}

func checkLiveInvariants(ctx context.Context, k8s kubernetes.Interface, ateK8s ateversioned.Interface, ate *ateAdminClient, expectedReplicas int32, expectedLabelVal string, expectedMITMPEM string) string {
	dep, err := k8s.AppsV1().Deployments("ate-system").Get(ctx, "ci-runner", metav1.GetOptions{})
	if err != nil {
		return fmt.Sprintf("missing Deployment ate-system/ci-runner: %v", err)
	}
	if dep.Spec.Replicas == nil || *dep.Spec.Replicas != expectedReplicas {
		got := int32(-1)
		if dep.Spec.Replicas != nil {
			got = *dep.Spec.Replicas
		}
		return fmt.Sprintf("Deployment replicas=%d want=%d (gen=%d)", got, expectedReplicas, dep.Generation)
	}
	if _, err := k8s.AppsV1().Deployments("ate-system").Get(ctx, "ci-runner-b", metav1.GetOptions{}); !apierrors.IsNotFound(err) {
		return fmt.Sprintf("deleted WorkerPool ci-runner-b still has Deployment (err=%v)", err)
	}
	if _, err := k8s.CoreV1().ServiceAccounts("ate-system").Get(ctx, "ateworker", metav1.GetOptions{}); err != nil {
		return fmt.Sprintf("missing ServiceAccount ate-system/ateworker: %v", err)
	}
	nps, err := k8s.NetworkingV1().NetworkPolicies("ate-system").List(ctx, metav1.ListOptions{})
	if err != nil || len(nps.Items) == 0 {
		return "missing NetworkPolicy for WorkerPool"
	}

	if expectedMITMPEM != "" {
		ctb, err := k8s.CertificatesV1().ClusterTrustBundles().Get(ctx, mitmTrustBundleName, metav1.GetOptions{})
		if err != nil {
			return fmt.Sprintf("missing ClusterTrustBundle %s: %v", mitmTrustBundleName, err)
		}
		if strings.TrimSpace(ctb.Spec.TrustBundle) != strings.TrimSpace(expectedMITMPEM) {
			return "ClusterTrustBundle PEM does not match rotated egress-mitm-ca-pool Secret"
		}
	}

	sc, err := ateK8s.AteV1().SandboxConfigs().Get(ctx, "default", metav1.GetOptions{})
	if err != nil {
		return "SandboxConfig/default was deleted while still in use by WorkerPool/ci-runner"
	}
	if len(sc.Finalizers) == 0 {
		return "SandboxConfig/default lost its protection finalizer while still in use"
	}
	if sc.DeletionTimestamp == nil {
		return "SandboxConfig/default missing expected DeletionTimestamp"
	}

	// Verify second namespace (tenant-workers/tenant-pool) converged as well.
	tDep, err := k8s.AppsV1().Deployments("tenant-workers").Get(ctx, "tenant-pool", metav1.GetOptions{})
	if err != nil {
		return fmt.Sprintf("missing Deployment tenant-workers/tenant-pool: %v", err)
	}
	if tDep.Spec.Replicas == nil || *tDep.Spec.Replicas != 1 {
		return "Deployment tenant-workers/tenant-pool replicas != 1"
	}
	if _, err := k8s.CoreV1().ServiceAccounts("tenant-workers").Get(ctx, "ateworker", metav1.GetOptions{}); err != nil {
		return fmt.Sprintf("missing ServiceAccount tenant-workers/ateworker: %v", err)
	}
	if tNPs, err := k8s.NetworkingV1().NetworkPolicies("tenant-workers").List(ctx, metav1.ListOptions{}); err != nil || len(tNPs.Items) == 0 {
		return "missing NetworkPolicy in tenant-workers"
	}

	pods, err := k8s.CoreV1().Pods("").List(ctx, metav1.ListOptions{})
	if err != nil {
		return fmt.Sprintf("list pods: %v", err)
	}
	expectedWorkers := map[string]string{}
	podNamespace := map[string]string{}
	for _, pod := range pods.Items {
		if pod.Status.Phase == corev1.PodFailed || pod.Status.Phase == corev1.PodSucceeded {
			return fmt.Sprintf("terminal pod %s (phase=%s) was not deleted by workersync", pod.Name, pod.Status.Phase)
		}
		if pod.Labels["ate.dev/worker-pool"] == "ci-runner-b" {
			return fmt.Sprintf("orphaned pod %s from deleted pool ci-runner-b still exists", pod.Name)
		}
		wantState := "WORKER_STATE_UNAVAILABLE"
		if pod.DeletionTimestamp != nil {
			wantState = "WORKER_STATE_DRAINING"
		} else {
			for _, cond := range pod.Status.Conditions {
				if cond.Type == corev1.PodReady && cond.Status == corev1.ConditionTrue {
					wantState = "WORKER_STATE_ACTIVE"
				}
			}
		}
		expectedWorkers[string(pod.UID)] = wantState
		podNamespace[string(pod.UID)] = pod.Namespace
	}

	workers, err := ate.listWorkers(ctx)
	if err != nil {
		return fmt.Sprintf("list ateapi workers: %v", err)
	}
	for _, ghostName := range []string{"ghost-worker-orphan", "ghost-worker-orphan-2"} {
		if _, ghostExists := workers[ghostName]; ghostExists {
			return fmt.Sprintf("startup %s was never deregistered by workersync", ghostName)
		}
	}
	if len(workers) != len(expectedWorkers) {
		return fmt.Sprintf("worker count mismatch: ateapi=%d pods=%d", len(workers), len(expectedWorkers))
	}
	for uid, wantState := range expectedWorkers {
		w, exists := workers[uid]
		if !exists {
			return fmt.Sprintf("missing worker in ateapi for pod uid=%s", uid)
		}
		if w.State != wantState {
			return fmt.Sprintf("worker %s state=%v want=%v", uid, w.State, wantState)
		}
		if expectedLabelVal != "" && podNamespace[uid] == "ate-system" && w.Labels["chaos-gen"] != expectedLabelVal {
			return fmt.Sprintf("worker %s label chaos-gen=%q want=%q", uid, w.Labels["chaos-gen"], expectedLabelVal)
		}
	}
	return ""
}

func runChaosScenario(ctx context.Context, hub *memStorageHub, k8s kubernetes.Interface, ateK8s ateversioned.Interface, kc *kubeControllerSim, ate *ateAdminClient, faultPct int32) {
	// Seed egress-mitm-ca-pool Secret v1 to exercise EgressMITMTrustReconciler.
	mitmV1Wire, mitmV1PEM, err := makeMITMCAPoolWire("ca-v1", 101)
	if err != nil {
		outf("INVARIANT_VIOLATION: makeMITMCAPoolWire v1: %v\n", err)
		return
	}
	if _, err := k8s.CoreV1().Secrets("ate-system").Create(ctx, &corev1.Secret{
		ObjectMeta: metav1.ObjectMeta{Name: mitmCAPoolSecretName, Namespace: "ate-system"},
		Data:       map[string][]byte{"pool": mitmV1Wire},
	}, metav1.CreateOptions{}); err != nil {
		outf("INVARIANT_VIOLATION: create mitm secret v1: %v\n", err)
		return
	}

	// Phase 1: Initial convergence (3 ACTIVE workers across ci-runner + ci-runner-b,
	// both pre-seeded ghost orphans cleaned up across paginated ListWorkers,
	// SandboxConfig/default protected by finalizer, ClusterTrustBundle synced).
	ok := waitUntil(20*time.Second, func() bool {
		workers, err := ate.listWorkers(ctx)
		if err != nil {
			return false
		}
		_, ghost1 := workers["ghost-worker-orphan"]
		_, ghost2 := workers["ghost-worker-orphan-2"]
		if ghost1 || ghost2 || len(workers) != 3 {
			return false
		}
		for _, w := range workers {
			if w.State != "WORKER_STATE_ACTIVE" {
				return false
			}
		}
		sc, err := ateK8s.AteV1().SandboxConfigs().Get(ctx, "default", metav1.GetOptions{})
		if err != nil || len(sc.Finalizers) == 0 {
			return false
		}
		ctb, err := k8s.CertificatesV1().ClusterTrustBundles().Get(ctx, mitmTrustBundleName, metav1.GetOptions{})
		return err == nil && strings.TrimSpace(ctb.Spec.TrustBundle) == strings.TrimSpace(mitmV1PEM)
	})
	if !ok {
		outln("INVARIANT_VIOLATION: timed out waiting for Phase 1 initial convergence")
		return
	}
	outln("CHAOS_PHASE1_CONVERGED")

	// Continuous mid-flight safety invariant monitor during Phase 2 chaos:
	// SandboxConfig/default is referenced by WorkerPool/ci-runner throughout Phase 2,
	// so it must NEVER be deleted or lose its protection finalizer even transiently.
	safetyCtx, stopSafety := context.WithCancel(ctx)
	var safetyViolation atomic.Pointer[string]
	go func() {
		for {
			select {
			case <-safetyCtx.Done():
				return
			default:
				sc, err := ateK8s.AteV1().SandboxConfigs().Get(safetyCtx, "default", metav1.GetOptions{})
				if apierrors.IsNotFound(err) {
					msg := "SandboxConfig/default was deleted mid-chaos while still referenced by WorkerPool/ci-runner"
					safetyViolation.CompareAndSwap(nil, &msg)
					return
				}
				if err == nil && len(sc.Finalizers) == 0 {
					msg := "SandboxConfig/default lost its protection finalizer mid-chaos while still referenced"
					safetyViolation.CompareAndSwap(nil, &msg)
					return
				}
				time.Sleep(25 * time.Millisecond)
			}
		}
	}()

	// Phase 2: Enable storage & ateapi fault injection and drive random chaos.
	hub.faultPct.Store(faultPct)
	ate.setFaultPct(ctx, faultPct)

	// 2a. Attempt to delete SandboxConfig/default while BOTH WorkerPools use it,
	// then delete ci-runner-b (leaving ci-runner as sole remaining user).
	for i := 0; i < 5; i++ {
		if err := ateK8s.AteV1().SandboxConfigs().Delete(ctx, "default", metav1.DeleteOptions{}); err == nil {
			break
		}
	}
	for i := 0; i < 5; i++ {
		if err := ateK8s.AteV1().WorkerPools("ate-system").Delete(ctx, "ci-runner-b", metav1.DeleteOptions{}); err == nil {
			break
		}
	}

	// 2b. Scale ci-runner to a random target in [1..3] and mutate its labels.
	targetReplicas := int32(1 + randIntn(3))
	// Retry generously: injected faults would otherwise (rarely) leave the
	// spec unchanged and make the Phase 3 check measure the harness, not atecontroller.
	for i := 0; i < 50; i++ {
		wp, err := ateK8s.AteV1().WorkerPools("ate-system").Get(ctx, "ci-runner", metav1.GetOptions{})
		if err != nil {
			continue
		}
		wp.Spec.Replicas = targetReplicas
		if wp.Labels == nil {
			wp.Labels = map[string]string{}
		}
		wp.Labels["chaos-gen"] = "v2"
		if _, err := ateK8s.AteV1().WorkerPools("ate-system").Update(ctx, wp, metav1.UpdateOptions{}); err == nil {
			break
		}
	}

	time.Sleep(40 * time.Millisecond)
	if randIntn(2) == 0 {
		hub.CompactAll() // Force 410 Gone + full reflector relist.
	} else {
		hub.DropRandomWatch()
	}

	// 2c. Pick a live ci-runner pod and test DeletionTimestamp -> DRAINING via a hold finalizer,
	// then release the finalizer so deletion completes.
	if podList, err := k8s.CoreV1().Pods("ate-system").List(ctx, metav1.ListOptions{}); err == nil {
		var ciPods []corev1.Pod
		for _, p := range podList.Items {
			if p.Labels["ate.dev/worker-pool"] == "ci-runner" && p.DeletionTimestamp == nil {
				ciPods = append(ciPods, p)
			}
		}
		sort.Slice(ciPods, func(i, j int) bool { return ciPods[i].Name < ciPods[j].Name })
		if len(ciPods) > 0 {
			victim := ciPods[randIntn(len(ciPods))]
			victim.Finalizers = append(victim.Finalizers, "sim.uatu/drain-hold")
			if upd, err := k8s.CoreV1().Pods("ate-system").Update(ctx, &victim, metav1.UpdateOptions{}); err == nil {
				_ = k8s.CoreV1().Pods("ate-system").Delete(ctx, upd.Name, metav1.DeleteOptions{})
				time.Sleep(60 * time.Millisecond)
				// Release the hold finalizer so deletion finishes (retry under faults).
				for i := 0; i < 8; i++ {
					cur, err := k8s.CoreV1().Pods("ate-system").Get(ctx, upd.Name, metav1.GetOptions{})
					if apierrors.IsNotFound(err) {
						break
					}
					if err != nil {
						continue
					}
					cur.Finalizers = nil
					if _, err := k8s.CoreV1().Pods("ate-system").Update(ctx, cur, metav1.UpdateOptions{}); err == nil {
						break
					}
				}
			}
		}
	}

	// 2d. Pick a live ci-runner pod and replace it with the same name and a new UID.
	if podList, err := k8s.CoreV1().Pods("ate-system").List(ctx, metav1.ListOptions{}); err == nil {
		var ciPods []corev1.Pod
		for _, p := range podList.Items {
			if p.Labels["ate.dev/worker-pool"] == "ci-runner" && p.DeletionTimestamp == nil {
				ciPods = append(ciPods, p)
			}
		}
		sort.Slice(ciPods, func(i, j int) bool { return ciPods[i].Name < ciPods[j].Name })
		if len(ciPods) > 0 {
			victim := ciPods[randIntn(len(ciPods))]
			if err := k8s.CoreV1().Pods("ate-system").Delete(ctx, victim.Name, metav1.DeleteOptions{}); err == nil {
				ref := metav1.GetControllerOf(&victim)
				var rsName string
				var rsUID types.UID
				if ref != nil {
					rsName = ref.Name
					rsUID = ref.UID
				}
				repl := kc.makePod(victim.Namespace, victim.Name, rsName, rsUID, victim.Spec.ServiceAccountName, victim.Labels, true)
				_, _ = k8s.CoreV1().Pods("ate-system").Create(ctx, repl, metav1.CreateOptions{})
			}
		}
	}

	time.Sleep(40 * time.Millisecond)

	// 2e. Inject a terminal (Failed) worker pod.
	failedPod := kc.makePod("ate-system", fmt.Sprintf("ci-runner-failed-%d", kc.podSeq.Add(1)), "ci-runner-rs", "rs-orphan", "ateworker", map[string]string{"ate.dev/worker-pool": "ci-runner"}, false)
	failedPod.Status.Phase = corev1.PodFailed
	for i := 0; i < 5; i++ {
		if _, err := k8s.CoreV1().Pods("ate-system").Create(ctx, failedPod, metav1.CreateOptions{}); err == nil {
			break
		}
	}

	time.Sleep(40 * time.Millisecond)

	// 2f. Flip a live pod Ready=False -> compact/drop watch -> Ready=True.
	var toggledName string
	if podList, err := k8s.CoreV1().Pods("ate-system").List(ctx, metav1.ListOptions{}); err == nil {
		var running []corev1.Pod
		for _, p := range podList.Items {
			if p.Status.Phase == corev1.PodRunning && p.DeletionTimestamp == nil {
				running = append(running, p)
			}
		}
		sort.Slice(running, func(i, j int) bool { return running[i].Name < running[j].Name })
		if len(running) > 0 {
			p := running[randIntn(len(running))]
			toggledName = p.Name
			p.Status.Conditions = []corev1.PodCondition{{Type: corev1.PodReady, Status: corev1.ConditionFalse}}
			_, _ = k8s.CoreV1().Pods("ate-system").UpdateStatus(ctx, &p, metav1.UpdateOptions{})
		}
	}

	time.Sleep(40 * time.Millisecond)
	hub.DropRandomWatch()

	if toggledName != "" {
		if p, err := k8s.CoreV1().Pods("ate-system").Get(ctx, toggledName, metav1.GetOptions{}); err == nil {
			p.Status.Conditions = []corev1.PodCondition{{Type: corev1.PodReady, Status: corev1.ConditionTrue}}
			_, _ = k8s.CoreV1().Pods("ate-system").UpdateStatus(ctx, p, metav1.UpdateOptions{})
		}
	}

	// 2g. External tampering on controller-owned resources: delete ServiceAccount/ateworker,
	// delete NetworkPolicies, delete ClusterTrustBundle, rotate egress-mitm-ca-pool Secret,
	// and mutate or delete Deployment/ci-runner.
	_ = k8s.CoreV1().ServiceAccounts("ate-system").Delete(ctx, "ateworker", metav1.DeleteOptions{})
	if nps, err := k8s.NetworkingV1().NetworkPolicies("ate-system").List(ctx, metav1.ListOptions{}); err == nil {
		for _, np := range nps.Items {
			_ = k8s.NetworkingV1().NetworkPolicies("ate-system").Delete(ctx, np.Name, metav1.DeleteOptions{})
		}
	}
	_ = k8s.CertificatesV1().ClusterTrustBundles().Delete(ctx, mitmTrustBundleName, metav1.DeleteOptions{})
	mitmV2Wire, mitmV2PEM, err := makeMITMCAPoolWire("ca-v2", 102)
	if err != nil {
		stopSafety()
		outf("INVARIANT_VIOLATION: makeMITMCAPoolWire v2: %v\n", err)
		return
	}
	for i := 0; i < 10; i++ {
		if sec, err := k8s.CoreV1().Secrets("ate-system").Get(ctx, mitmCAPoolSecretName, metav1.GetOptions{}); err == nil {
			sec.Data = map[string][]byte{"pool": mitmV2Wire}
			if _, err := k8s.CoreV1().Secrets("ate-system").Update(ctx, sec, metav1.UpdateOptions{}); err == nil {
				break
			}
		}
	}
	if randIntn(2) == 0 {
		_ = k8s.AppsV1().Deployments("ate-system").Delete(ctx, "ci-runner", metav1.DeleteOptions{})
	} else if dep, err := k8s.AppsV1().Deployments("ate-system").Get(ctx, "ci-runner", metav1.GetOptions{}); err == nil {
		dep.Spec.Replicas = ptr.To(int32(99))
		_, _ = k8s.AppsV1().Deployments("ate-system").Update(ctx, dep, metav1.UpdateOptions{})
	}

	// 2h. Create a second namespace with its own WorkerPool referencing SandboxConfig/alt.
	for i := 0; i < 10; i++ {
		if _, err := k8s.CoreV1().Namespaces().Create(ctx, &corev1.Namespace{
			ObjectMeta: metav1.ObjectMeta{Name: "tenant-workers"},
		}, metav1.CreateOptions{}); err == nil || apierrors.IsAlreadyExists(err) {
			break
		}
	}
	for i := 0; i < 10; i++ {
		if _, err := ateK8s.AteV1().WorkerPools("tenant-workers").Create(ctx, &atev1.WorkerPool{
			ObjectMeta: metav1.ObjectMeta{
				Name:      "tenant-pool",
				Namespace: "tenant-workers",
				Labels:    map[string]string{"tenant": "b"},
			},
			Spec: atev1.WorkerPoolSpec{
				Replicas: 1,
				SandboxClasses: []atev1.WorkerPoolSandboxClass{
					{
						Name:      atev1.SandboxClassGvisor,
						ConfigRef: &atev1.SandboxConfigReference{Name: "alt"},
					},
				},
			},
		}, metav1.CreateOptions{}); err == nil || apierrors.IsAlreadyExists(err) {
			break
		}
	}

	outln("CHAOS_PHASE2_DONE")

	// Phase 3: Heal faults and wait for full convergence of all live invariants.
	hub.faultPct.Store(0)
	ate.setFaultPct(ctx, 0)

	// Ensure rotated MITM Secret and tenant-workers/tenant-pool exist even if retries hit faults.
	if sec, err := k8s.CoreV1().Secrets("ate-system").Get(ctx, mitmCAPoolSecretName, metav1.GetOptions{}); err == nil {
		sec.Data = map[string][]byte{"pool": mitmV2Wire}
		_, _ = k8s.CoreV1().Secrets("ate-system").Update(ctx, sec, metav1.UpdateOptions{})
	}
	_, _ = k8s.CoreV1().Namespaces().Create(ctx, &corev1.Namespace{
		ObjectMeta: metav1.ObjectMeta{Name: "tenant-workers"},
	}, metav1.CreateOptions{})
	_, _ = ateK8s.AteV1().WorkerPools("tenant-workers").Create(ctx, &atev1.WorkerPool{
		ObjectMeta: metav1.ObjectMeta{
			Name:      "tenant-pool",
			Namespace: "tenant-workers",
			Labels:    map[string]string{"tenant": "b"},
		},
		Spec: atev1.WorkerPoolSpec{
			Replicas: 1,
			SandboxClasses: []atev1.WorkerPoolSandboxClass{
				{
					Name:      atev1.SandboxClassGvisor,
					ConfigRef: &atev1.SandboxConfigReference{Name: "alt"},
				},
			},
		},
	}, metav1.CreateOptions{})

	// Ensure any drain-hold finalizer left over by injected faults is cleared so
	// Phase 3 checks steady-state convergence.
	if podList, err := k8s.CoreV1().Pods("ate-system").List(ctx, metav1.ListOptions{}); err == nil {
		for _, p := range podList.Items {
			if len(p.Finalizers) > 0 {
				cp := p.DeepCopy()
				cp.Finalizers = nil
				_, _ = k8s.CoreV1().Pods("ate-system").Update(ctx, cp, metav1.UpdateOptions{})
			}
		}
	}
	// Ensure ci-runner-b deletion succeeded even if all 5 retries hit faults.
	_ = ateK8s.AteV1().WorkerPools("ate-system").Delete(ctx, "ci-runner-b", metav1.DeleteOptions{})
	_ = ateK8s.AteV1().SandboxConfigs().Delete(ctx, "default", metav1.DeleteOptions{})

	var lastViolation string
	converged := waitUntil(25*time.Second, func() bool {
		lastViolation = checkLiveInvariants(ctx, k8s, ateK8s, ate, targetReplicas, "v2", mitmV2PEM)
		return lastViolation == ""
	})
	stopSafety()
	if v := safetyViolation.Load(); v != nil {
		outf("INVARIANT_VIOLATION: continuous safety check failed: %s\n", *v)
		return
	}
	if !converged {
		outf("INVARIANT_VIOLATION: Phase 3 live convergence failed: %s\n", lastViolation)
		return
	}
	outf("CHAOS_PHASE3_INVARIANTS_OK replicas=%d\n", targetReplicas)

	// Delete tenant-workers/tenant-pool before Phase 4 so ci-runner is the sole user of default.
	_ = ateK8s.AteV1().WorkerPools("tenant-workers").Delete(ctx, "tenant-pool", metav1.DeleteOptions{})

	// Phase 4: On 50% of seeds, hot-swap ci-runner from SandboxConfig/default -> SandboxConfig/alt
	// and verify SandboxConfig/default is released while SandboxConfig/alt gains the protection finalizer!
	swapConfig := randIntn(2) == 0
	if swapConfig {
		for i := 0; i < 5; i++ {
			wp, err := ateK8s.AteV1().WorkerPools("ate-system").Get(ctx, "ci-runner", metav1.GetOptions{})
			if err != nil {
				continue
			}
			wp.Spec.SandboxClasses = []atev1.WorkerPoolSandboxClass{
				{
					Name:      atev1.SandboxClassGvisor,
					ConfigRef: &atev1.SandboxConfigReference{Name: "alt"},
				},
			}
			if _, err := ateK8s.AteV1().WorkerPools("ate-system").Update(ctx, wp, metav1.UpdateOptions{}); err == nil {
				break
			}
		}
		swapped := waitUntil(20*time.Second, func() bool {
			_, errDef := ateK8s.AteV1().SandboxConfigs().Get(ctx, "default", metav1.GetOptions{})
			altSC, errAlt := ateK8s.AteV1().SandboxConfigs().Get(ctx, "alt", metav1.GetOptions{})
			return apierrors.IsNotFound(errDef) && errAlt == nil && len(altSC.Finalizers) > 0
		})
		if !swapped {
			_, errDef := ateK8s.AteV1().SandboxConfigs().Get(ctx, "default", metav1.GetOptions{})
			altSC, errAlt := ateK8s.AteV1().SandboxConfigs().Get(ctx, "alt", metav1.GetOptions{})
			altFins := 0
			if altSC != nil {
				altFins = len(altSC.Finalizers)
			}
			outf("INVARIANT_VIOLATION: Phase 4 SandboxConfig swap failed: errDef=%v errAlt=%v altFins=%d\n", errDef, errAlt, altFins)
			return
		}
		// Now mark alt for deletion too before deleting ci-runner.
		_ = ateK8s.AteV1().SandboxConfigs().Delete(ctx, "alt", metav1.DeleteOptions{})
	}

	// Phase 5: Delete WorkerPool/ci-runner and egress-mitm-ca-pool Secret ->
	// verify zero leaked workers, all deleting SandboxConfigs released, and
	// ClusterTrustBundle deleted.
	_ = ateK8s.AteV1().WorkerPools("ate-system").Delete(ctx, "ci-runner", metav1.DeleteOptions{})
	_ = k8s.CoreV1().Secrets("ate-system").Delete(ctx, mitmCAPoolSecretName, metav1.DeleteOptions{})

	cleaned := waitUntil(25*time.Second, func() bool {
		workers, err := ate.listWorkers(ctx)
		if err != nil || len(workers) != 0 {
			return false
		}
		if _, err := ateK8s.AteV1().SandboxConfigs().Get(ctx, "default", metav1.GetOptions{}); !apierrors.IsNotFound(err) {
			return false
		}
		if swapConfig {
			if _, err := ateK8s.AteV1().SandboxConfigs().Get(ctx, "alt", metav1.GetOptions{}); !apierrors.IsNotFound(err) {
				return false
			}
		}
		if _, err := k8s.CertificatesV1().ClusterTrustBundles().Get(ctx, mitmTrustBundleName, metav1.GetOptions{}); !apierrors.IsNotFound(err) {
			return false
		}
		return true
	})
	if !cleaned {
		nWorkers := -1
		if workers, err := ate.listWorkers(ctx); err == nil {
			nWorkers = len(workers)
		}
		_, scDefErr := ateK8s.AteV1().SandboxConfigs().Get(ctx, "default", metav1.GetOptions{})
		_, scAltErr := ateK8s.AteV1().SandboxConfigs().Get(ctx, "alt", metav1.GetOptions{})
		pods, _ := k8s.CoreV1().Pods("").List(ctx, metav1.ListOptions{})
		podCount := 0
		if pods != nil {
			podCount = len(pods.Items)
		}
		outf("INVARIANT_VIOLATION: Phase 5 cleanup failed: workers=%d pods=%d scDefErr=%v scAltErr=%v swap=%v\n", nWorkers, podCount, scDefErr, scAltErr, swapConfig)
		return
	}
	outln("SCENARIO_PASS")
}

// runPoolScenario drives an end-to-end scale-up and scale-down cycle across
// four real Wasm processes: k8ssim + ateapisim + unmodified atecontroller +
// unmodified ci-substrate/cmd/pool.
func runPoolScenario(ctx context.Context, ateK8s ateversioned.Interface, ate *ateAdminClient) {
	// 1. Scale WorkerPool/ci-runner down to 0 and delete ci-runner-b so cmd/pool
	// starts from 0 burst workers.
	_ = ateK8s.AteV1().WorkerPools("ate-system").Delete(ctx, "ci-runner-b", metav1.DeleteOptions{})
	if wp, err := ateK8s.AteV1().WorkerPools("ate-system").Get(ctx, "ci-runner", metav1.GetOptions{}); err == nil {
		wp.Spec.Replicas = 0
		_, _ = ateK8s.AteV1().WorkerPools("ate-system").Update(ctx, wp, metav1.UpdateOptions{})
	}

	// Wait for warm suspended actor to be created with egress policy before queueing burst work.
	warmOK := waitUntil(20*time.Second, func() bool {
		actors, err := ate.listActors(ctx)
		if err != nil || len(actors) < 1 {
			return false
		}
		for _, a := range actors {
			if a.HasPolicy {
				return true
			}
		}
		return false
	})
	if !warmOK {
		outln("INVARIANT_VIOLATION: pool did not create initial warm actor")
		return
	}
	outln("POOL_WARM_READY")

	// 2. Enqueue 3 jobs -> cmd/pool must scale WorkerPool/ci-runner up (>= 2 burst workers
	// with BASE_SLOTS=1, ACTORS_PER_WORKER=1), atecontroller registers ACTIVE workers,
	// and cmd/pool resumes 3 RUNNING actors with egress policies.
	if err := ate.setQueued(ctx, 3); err != nil {
		outf("INVARIANT_VIOLATION: setQueued(3): %v\n", err)
		return
	}
	scaleUpOK := waitUntil(25*time.Second, func() bool {
		wp, err := ateK8s.AteV1().WorkerPools("ate-system").Get(ctx, "ci-runner", metav1.GetOptions{})
		if err != nil || wp.Spec.Replicas < 2 {
			return false
		}
		workers, err := ate.listWorkers(ctx)
		if err != nil || len(workers) < 2 {
			return false
		}
		activeWorkers := 0
		for _, w := range workers {
			if w.State == "WORKER_STATE_ACTIVE" {
				activeWorkers++
			}
		}
		if activeWorkers < 2 {
			return false
		}
		actors, err := ate.listActors(ctx)
		if err != nil {
			return false
		}
		runningWithPolicy := 0
		for _, a := range actors {
			if a.State == "ACTOR_STATE_RUNNING" && a.HasPolicy {
				runningWithPolicy++
			}
		}
		return runningWithPolicy >= 3
	})
	if !scaleUpOK {
		wp, _ := ateK8s.AteV1().WorkerPools("ate-system").Get(ctx, "ci-runner", metav1.GetOptions{})
		workers, _ := ate.listWorkers(ctx)
		actors, _ := ate.listActors(ctx)
		reps := int32(-1)
		if wp != nil {
			reps = wp.Spec.Replicas
		}
		outf("INVARIANT_VIOLATION: pool scale-up failed: wpReplicas=%d workers=%d actors=%d\n", reps, len(workers), len(actors))
		return
	}
	outln("POOL_SCALED_UP")

	// 3. Drain queue to 0 -> cmd/pool suspends idle actors and scales WorkerPool/ci-runner
	// back to 0 -> atecontroller deregisters all burst workers.
	if err := ate.setQueued(ctx, 0); err != nil {
		outf("INVARIANT_VIOLATION: setQueued(0): %v\n", err)
		return
	}
	scaleDownOK := waitUntil(30*time.Second, func() bool {
		wp, err := ateK8s.AteV1().WorkerPools("ate-system").Get(ctx, "ci-runner", metav1.GetOptions{})
		if err != nil || wp.Spec.Replicas != 0 {
			return false
		}
		workers, err := ate.listWorkers(ctx)
		if err != nil || len(workers) != 0 {
			return false
		}
		actors, err := ate.listActors(ctx)
		if err != nil || len(actors) != 1 {
			return false
		}
		for _, a := range actors {
			if a.State != "ACTOR_STATE_SUSPENDED" || !a.HasPolicy {
				return false
			}
		}
		return true
	})
	if !scaleDownOK {
		wp, _ := ateK8s.AteV1().WorkerPools("ate-system").Get(ctx, "ci-runner", metav1.GetOptions{})
		workers, _ := ate.listWorkers(ctx)
		actors, _ := ate.listActors(ctx)
		reps := int32(-1)
		if wp != nil {
			reps = wp.Spec.Replicas
		}
		outf("INVARIANT_VIOLATION: pool scale-down failed: wpReplicas=%d workers=%d actors=%+v\n", reps, len(workers), actors)
		return
	}
	outln("POOL_SCENARIO_PASS")
}

func main() {
	ctx := context.Background()
	srvCert, err := tls.LoadX509KeyPair("/certs/server.crt", "/certs/server.key")
	if err != nil {
		panic(err)
	}

	scenario := os.Getenv("K8SSIM_SCENARIO")
	faultPct := int32(0)
	if v := os.Getenv("K8SSIM_FAULT_PCT"); v != "" {
		if n, err := strconv.Atoi(v); err == nil {
			faultPct = int32(n)
		}
	}

	// 1. Build real k8s.io/apiserver GenericAPIServer over memStorageHub.
	hub := newMemStorageHub()
	apiHandler, _, err := buildRealK8sAPIServer(hub)
	if err != nil {
		panic(err)
	}

	// Build in-process client-go clients against the real GenericAPIServer.
	inProcCfg := &rest.Config{
		Host:      "https://10.96.0.1:443",
		Transport: inProcessRoundTripper{handler: apiHandler},
	}
	k8sClient, err := kubernetes.NewForConfig(inProcCfg)
	if err != nil {
		panic(err)
	}
	ateK8sClient, err := ateversioned.NewForConfig(inProcCfg)
	if err != nil {
		panic(err)
	}
	if err := seedInitialObjects(ctx, k8sClient, ateK8sClient); err != nil {
		panic(err)
	}

	// Wrap apiHandler to log external writes for test observability.
	loggedHandler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		apiHandler.ServeHTTP(w, r)
		if r.Method == http.MethodPost || r.Method == http.MethodPut || r.Method == http.MethodPatch || r.Method == http.MethodDelete {
			outf("K8S_WRITE method=%s path=%s\n", r.Method, r.URL.Path)
		}
	})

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
		if err := http.Serve(k8sTLS, loggedHandler); err != nil {
			fmt.Fprintf(os.Stderr, "k8s serve: %v\n", err)
		}
	}()

	// 2. Start simulated kube-controller-manager (Deployment/RS/Pod + GC).
	kc := &kubeControllerSim{k8s: k8sClient, ateK8s: ateK8sClient}
	go kc.runLoop(ctx)

	// 3. Start requested scenario against the standalone ateapisim process.
	ateAdmin := newAteAdminClient("http://10.96.0.2:8080")
	switch scenario {
	case "chaos":
		go runChaosScenario(ctx, hub, k8sClient, ateK8sClient, kc, ateAdmin, faultPct)
	case "pool":
		go runPoolScenario(ctx, ateK8sClient, ateAdmin)
	}

	select {}
}

// outln and outf write the simulator's protocol lines (CHAOS_*, POOL_*,
// INVARIANT_VIOLATION, ...) to stdout, which the uatu harness scans.
func outln(a ...any) { fmt.Println(a...) } // pasta:ignore

func outf(format string, a ...any) { fmt.Printf(format, a...) } // pasta:ignore
