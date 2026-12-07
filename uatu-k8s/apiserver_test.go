package uatuk8s

import (
	"context"
	"net/http/httptest"
	"testing"
	"time"

	appsv1 "k8s.io/api/apps/v1"
	corev1 "k8s.io/api/core/v1"
	apierrors "k8s.io/apimachinery/pkg/api/errors"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/types"
	"k8s.io/apimachinery/pkg/watch"
	"k8s.io/client-go/kubernetes"
	restclient "k8s.io/client-go/rest"
)

func TestAPIServerSSAAndWatchList(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	hub := NewStorageHub()
	handler, _, err := NewAPIServer(hub)
	if err != nil {
		t.Fatalf("NewAPIServer: %v", err)
	}
	srv := httptest.NewServer(handler)
	defer srv.Close()

	cfg := &restclient.Config{Host: srv.URL}
	k8s, err := kubernetes.NewForConfig(cfg)
	if err != nil {
		t.Fatalf("kubernetes.NewForConfig: %v", err)
	}

	// 1. Create Namespace.
	if _, err := k8s.CoreV1().Namespaces().Create(ctx, &corev1.Namespace{
		ObjectMeta: metav1.ObjectMeta{Name: "test-ns"},
	}, metav1.CreateOptions{}); err != nil {
		t.Fatalf("create namespace: %v", err)
	}

	// 2. Server-Side Apply (create + idempotent re-apply).
	ssaBody := []byte(`{"apiVersion":"v1","kind":"ServiceAccount","metadata":{"name":"worker","namespace":"test-ns"}}`)
	sa, err := k8s.CoreV1().ServiceAccounts("test-ns").Patch(ctx, "worker", types.ApplyPatchType, ssaBody, metav1.PatchOptions{
		FieldManager: "test-controller",
	})
	if err != nil {
		t.Fatalf("SSA create ServiceAccount: %v", err)
	}
	if sa.Name != "worker" {
		t.Fatalf("SSA returned name=%q, want worker", sa.Name)
	}
	sa2, err := k8s.CoreV1().ServiceAccounts("test-ns").Patch(ctx, "worker", types.ApplyPatchType, ssaBody, metav1.PatchOptions{
		FieldManager: "test-controller",
	})
	if err != nil {
		t.Fatalf("SSA re-apply ServiceAccount: %v", err)
	}
	if sa2.UID != sa.UID {
		t.Fatalf("SSA re-apply changed UID: %s -> %s", sa.UID, sa2.UID)
	}

	// 3. Finalizer lifecycle on a ConfigMap.
	cm, err := k8s.CoreV1().ConfigMaps("test-ns").Create(ctx, &corev1.ConfigMap{
		ObjectMeta: metav1.ObjectMeta{
			Name:       "protected",
			Finalizers: []string{"example.com/protection"},
		},
		Data: map[string]string{"k": "v"},
	}, metav1.CreateOptions{})
	if err != nil {
		t.Fatalf("create ConfigMap: %v", err)
	}
	if err := k8s.CoreV1().ConfigMaps("test-ns").Delete(ctx, cm.Name, metav1.DeleteOptions{}); err != nil {
		t.Fatalf("delete ConfigMap with finalizer: %v", err)
	}
	cm2, err := k8s.CoreV1().ConfigMaps("test-ns").Get(ctx, cm.Name, metav1.GetOptions{})
	if err != nil {
		t.Fatalf("Get ConfigMap after finalizer delete: %v", err)
	}
	if cm2.DeletionTimestamp == nil {
		t.Fatalf("expected DeletionTimestamp to be set on ConfigMap with finalizer")
	}
	cm2.Finalizers = nil
	if _, err := k8s.CoreV1().ConfigMaps("test-ns").Update(ctx, cm2, metav1.UpdateOptions{}); err != nil {
		t.Fatalf("clear finalizer: %v", err)
	}
	if _, err := k8s.CoreV1().ConfigMaps("test-ns").Get(ctx, cm.Name, metav1.GetOptions{}); !apierrors.IsNotFound(err) {
		t.Fatalf("expected NotFound after clearing finalizer, got %v", err)
	}

	// 4. WatchList (SendInitialEvents=true + initial-events-end bookmark).
	sendInit := true
	w, err := k8s.CoreV1().ServiceAccounts("test-ns").Watch(ctx, metav1.ListOptions{
		ResourceVersionMatch: metav1.ResourceVersionMatchNotOlderThan,
		SendInitialEvents:    &sendInit,
		AllowWatchBookmarks:  true,
	})
	if err != nil {
		t.Fatalf("WatchList ServiceAccounts: %v", err)
	}
	defer w.Stop()

	sawSA := false
	sawBookmark := false
	for !sawBookmark {
		select {
		case ev, ok := <-w.ResultChan():
			if !ok {
				t.Fatalf("watch closed before bookmark")
			}
			switch ev.Type {
			case watch.Added:
				if saObj, ok := ev.Object.(*corev1.ServiceAccount); ok && saObj.Name == "worker" {
					sawSA = true
				}
			case watch.Bookmark:
				sawBookmark = true
			}
		case <-ctx.Done():
			t.Fatalf("timed out waiting for WatchList bookmark")
		}
	}
	if !sawSA {
		t.Fatalf("WatchList did not emit initial ServiceAccount")
	}

	// 5. Status subresource update + storage compaction (410 Gone).
	replicas := int32(2)
	dep, err := k8s.AppsV1().Deployments("test-ns").Create(ctx, &appsv1.Deployment{
		ObjectMeta: metav1.ObjectMeta{Name: "web"},
		Spec: appsv1.DeploymentSpec{
			Replicas: &replicas,
			Selector: &metav1.LabelSelector{MatchLabels: map[string]string{"app": "web"}},
			Template: corev1.PodTemplateSpec{
				ObjectMeta: metav1.ObjectMeta{Labels: map[string]string{"app": "web"}},
				Spec:       corev1.PodSpec{Containers: []corev1.Container{{Name: "c", Image: "busybox"}}},
			},
		},
	}, metav1.CreateOptions{})
	if err != nil {
		t.Fatalf("create Deployment: %v", err)
	}
	staleRV := dep.ResourceVersion

	dep.Status.ReadyReplicas = 2
	depUpd, err := k8s.AppsV1().Deployments("test-ns").UpdateStatus(ctx, dep, metav1.UpdateOptions{})
	if err != nil {
		t.Fatalf("UpdateStatus Deployment: %v", err)
	}
	if depUpd.Status.ReadyReplicas != 2 {
		t.Fatalf("ReadyReplicas=%d want 2", depUpd.Status.ReadyReplicas)
	}

	hub.CompactAll()
	wStale, err := k8s.AppsV1().Deployments("test-ns").Watch(ctx, metav1.ListOptions{
		ResourceVersion: staleRV,
	})
	if err == nil {
		defer wStale.Stop()
		select {
		case ev := <-wStale.ResultChan():
			if ev.Type != watch.Error {
				t.Fatalf("expected watch.Error (410 Gone) after CompactAll, got %v", ev.Type)
			}
		case <-ctx.Done():
			t.Fatalf("timed out waiting for 410 Gone watch error")
		}
	} else if !apierrors.IsResourceExpired(err) {
		t.Fatalf("expected 410 Gone after CompactAll, got %v", err)
	}

	// 6. Fault injection (100% fault rate returns InternalError on writes).
	hub.SetFaultPct(100)
	if _, err := k8s.CoreV1().ConfigMaps("test-ns").Create(ctx, &corev1.ConfigMap{
		ObjectMeta: metav1.ObjectMeta{Name: "fault-test"},
	}, metav1.CreateOptions{}); err == nil {
		t.Fatalf("expected error with 100%% fault rate")
	}
	hub.SetFaultPct(0)
	if _, err := k8s.CoreV1().ConfigMaps("test-ns").Create(ctx, &corev1.ConfigMap{
		ObjectMeta: metav1.ObjectMeta{Name: "fault-test"},
	}, metav1.CreateOptions{}); err != nil {
		t.Fatalf("expected Create to succeed after clearing fault rate: %v", err)
	}
}

func TestStatusSSAPruningAndRVPrecondition(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	hub := NewStorageHub()
	handler, _, err := NewAPIServer(hub)
	if err != nil {
		t.Fatalf("NewAPIServer: %v", err)
	}
	srv := httptest.NewServer(handler)
	defer srv.Close()

	k8s, err := kubernetes.NewForConfig(&restclient.Config{Host: srv.URL})
	if err != nil {
		t.Fatalf("kubernetes.NewForConfig: %v", err)
	}

	if _, err := k8s.CoreV1().Namespaces().Create(ctx, &corev1.Namespace{
		ObjectMeta: metav1.ObjectMeta{Name: "status-ns"},
	}, metav1.CreateOptions{}); err != nil {
		t.Fatalf("Create Namespace: %v", err)
	}

	dep, err := k8s.AppsV1().Deployments("status-ns").Create(ctx, &appsv1.Deployment{
		ObjectMeta: metav1.ObjectMeta{Name: "web"},
	}, metav1.CreateOptions{})
	if err != nil {
		t.Fatalf("Create Deployment: %v", err)
	}

	// 1. Server-Side Apply on /status sets readyReplicas=3 and availableReplicas=3.
	force := true
	ssa1 := []byte(`{"apiVersion":"apps/v1","kind":"Deployment","metadata":{"name":"web","namespace":"status-ns"},"status":{"readyReplicas":3,"availableReplicas":3}}`)
	dep, err = k8s.AppsV1().Deployments("status-ns").Patch(ctx, "web", types.ApplyPatchType, ssa1, metav1.PatchOptions{
		FieldManager: "status-ctrl",
		Force:        &force,
	}, "status")
	if err != nil {
		t.Fatalf("SSA /status 1: %v", err)
	}
	if dep.Status.ReadyReplicas != 3 || dep.Status.AvailableReplicas != 3 {
		t.Fatalf("after SSA 1: ready=%d available=%d, want 3, 3", dep.Status.ReadyReplicas, dep.Status.AvailableReplicas)
	}
	staleRV := dep.ResourceVersion

	// 2. Second SSA on /status from the same fieldManager omits availableReplicas:
	//    managedFields must be preserved so availableReplicas is pruned back to 0.
	ssa2 := []byte(`{"apiVersion":"apps/v1","kind":"Deployment","metadata":{"name":"web","namespace":"status-ns"},"status":{"readyReplicas":2}}`)
	dep, err = k8s.AppsV1().Deployments("status-ns").Patch(ctx, "web", types.ApplyPatchType, ssa2, metav1.PatchOptions{
		FieldManager: "status-ctrl",
		Force:        &force,
	}, "status")
	if err != nil {
		t.Fatalf("SSA /status 2: %v", err)
	}
	if dep.Status.ReadyReplicas != 2 || dep.Status.AvailableReplicas != 0 {
		t.Fatalf("after SSA 2: ready=%d available=%d, want 2, 0 (managedFields pruning broken)", dep.Status.ReadyReplicas, dep.Status.AvailableReplicas)
	}

	// 3. UpdateStatus with a stale ResourceVersion must return 409 Conflict.
	stale := dep.DeepCopy()
	stale.ResourceVersion = staleRV
	stale.Status.ReadyReplicas = 99
	if _, err := k8s.AppsV1().Deployments("status-ns").UpdateStatus(ctx, stale, metav1.UpdateOptions{}); !apierrors.IsConflict(err) {
		t.Fatalf("UpdateStatus with stale RV=%s: got err=%v, want 409 Conflict", staleRV, err)
	}
}
