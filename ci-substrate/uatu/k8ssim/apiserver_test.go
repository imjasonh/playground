package main

import (
	"bytes"
	"io"
	"net/http"
	"net/http/httptest"
	"testing"

	ateversioned "go.ate.dev/substrate/pkg/client/clientset/versioned"
	corev1 "k8s.io/api/core/v1"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/types"
	"k8s.io/client-go/kubernetes"
	"k8s.io/client-go/rest"
	"k8s.io/utils/ptr"
)

func TestRealAPIServerSmoke(t *testing.T) {
	ctx := t.Context()
	hub := newMemStorageHub()
	h, _, err := buildRealK8sAPIServer(hub)
	if err != nil {
		t.Fatalf("buildRealK8sAPIServer: %v", err)
	}
	srv := httptest.NewServer(h)
	defer srv.Close()
	cfg := &rest.Config{
		Host: srv.URL,
	}
	k8s, err := kubernetes.NewForConfig(cfg)
	if err != nil {
		t.Fatal(err)
	}
	ateK8s, err := ateversioned.NewForConfig(cfg)
	if err != nil {
		t.Fatal(err)
	}
	if err := seedInitialObjects(ctx, k8s, ateK8s); err != nil {
		t.Fatalf("seed: %v", err)
	}

	// 1. Discovery.
	groups, err := k8s.Discovery().ServerGroups()
	if err != nil {
		t.Fatalf("ServerGroups: %v", err)
	}
	if len(groups.Groups) < 5 {
		t.Fatalf("expected >= 5 API groups, got %d", len(groups.Groups))
	}

	// 2. Server-Side Apply (PATCH application/apply-patch+yaml).
	ssaBody := []byte(`{"apiVersion":"v1","kind":"ServiceAccount","metadata":{"name":"ateworker","namespace":"ate-system"}}`)
	sa, err := k8s.CoreV1().ServiceAccounts("ate-system").Patch(ctx, "ateworker", types.ApplyPatchType, ssaBody, metav1.PatchOptions{
		FieldManager: "workerpool-controller",
		Force:        ptr.To(true),
	})
	if err != nil {
		t.Fatalf("SSA ServiceAccount: %v", err)
	}
	if sa.Name != "ateworker" {
		t.Fatalf("got SA %q", sa.Name)
	}
	sa2, err := k8s.CoreV1().ServiceAccounts("ate-system").Patch(ctx, "ateworker", types.ApplyPatchType, ssaBody, metav1.PatchOptions{
		FieldManager: "workerpool-controller",
		Force:        ptr.To(true),
	})
	if err != nil {
		t.Fatalf("second SSA ServiceAccount: %v", err)
	}
	if sa2.ResourceVersion != sa.ResourceVersion || sa2.Generation != sa.Generation {
		t.Fatalf("no-op SSA changed RV/Gen: got %s/%d want %s/%d", sa2.ResourceVersion, sa2.Generation, sa.ResourceVersion, sa.Generation)
	}

	// 3. Finalizer deletion semantics on SandboxConfig.
	sc, err := ateK8s.AteV1().SandboxConfigs().Get(ctx, "default", metav1.GetOptions{})
	if err != nil {
		t.Fatal(err)
	}
	sc.Finalizers = []string{"ate.dev/workerpool-protection"}
	if _, err := ateK8s.AteV1().SandboxConfigs().Update(ctx, sc, metav1.UpdateOptions{}); err != nil {
		t.Fatalf("add finalizer: %v", err)
	}
	if err := ateK8s.AteV1().SandboxConfigs().Delete(ctx, "default", metav1.DeleteOptions{}); err != nil {
		t.Fatalf("delete with finalizer: %v", err)
	}
	sc2, err := ateK8s.AteV1().SandboxConfigs().Get(ctx, "default", metav1.GetOptions{})
	if err != nil {
		t.Fatalf("expected SandboxConfig to remain Terminating: %v", err)
	}
	if sc2.DeletionTimestamp == nil {
		t.Fatalf("expected DeletionTimestamp to be set")
	}

	// 4. WatchList with SendInitialEvents=true receives ADDED + BOOKMARK.
	w, err := k8s.CoreV1().ServiceAccounts("ate-system").Watch(ctx, metav1.ListOptions{
		SendInitialEvents:    ptr.To(true),
		AllowWatchBookmarks:  true,
		ResourceVersionMatch: metav1.ResourceVersionMatchNotOlderThan,
	})
	if err != nil {
		t.Fatalf("Watch: %v", err)
	}
	defer w.Stop()
	gotSA := false
	gotBookmark := false
	for !gotBookmark {
		ev, ok := <-w.ResultChan()
		if !ok {
			t.Fatal("watch closed before bookmark")
		}
		if saObj, ok := ev.Object.(*corev1.ServiceAccount); ok && saObj.Name == "ateworker" {
			gotSA = true
		}
		if ev.Type == "BOOKMARK" {
			gotBookmark = true
		}
	}
	if !gotSA {
		t.Fatal("did not receive initial ServiceAccount ADDED event")
	}

	// 5. WorkerPool/scale subresource GET + merge-patch PATCH (used by ci-substrate/cmd/pool).
	scaleURL := srv.URL + "/apis/ate.dev/v1/namespaces/ate-system/workerpools/ci-runner/scale"
	get0Resp, err := srv.Client().Get(scaleURL)
	if err != nil {
		t.Fatalf("initial GET workerpools/scale: %v", err)
	}
	get0Body, _ := io.ReadAll(get0Resp.Body)
	get0Resp.Body.Close()
	if get0Resp.StatusCode != http.StatusOK {
		t.Fatalf("initial GET workerpools/scale status=%d body=%s", get0Resp.StatusCode, string(get0Body))
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodPatch, scaleURL, bytes.NewReader([]byte(`{"spec":{"replicas":4}}`)))
	if err != nil {
		t.Fatal(err)
	}
	req.Header.Set("Content-Type", "application/merge-patch+json")
	resp, err := srv.Client().Do(req)
	if err != nil {
		t.Fatalf("PATCH workerpools/scale: %v", err)
	}
	body, _ := io.ReadAll(resp.Body)
	resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		t.Fatalf("PATCH workerpools/scale status=%d want=200: %s", resp.StatusCode, string(body))
	}
	getResp, err := srv.Client().Get(scaleURL)
	if err != nil {
		t.Fatalf("GET workerpools/scale: %v", err)
	}
	getBody, _ := io.ReadAll(getResp.Body)
	getResp.Body.Close()
	if getResp.StatusCode != http.StatusOK || !bytes.Contains(getBody, []byte(`"replicas":4`)) {
		t.Fatalf("GET workerpools/scale status=%d body=%s", getResp.StatusCode, string(getBody))
	}
	wp, err := ateK8s.AteV1().WorkerPools("ate-system").Get(ctx, "ci-runner", metav1.GetOptions{})
	if err != nil {
		t.Fatalf("Get WorkerPool after scale: %v", err)
	}
	if wp.Spec.Replicas != 4 {
		t.Fatalf("WorkerPool replicas=%d want=4", wp.Spec.Replicas)
	}
}
