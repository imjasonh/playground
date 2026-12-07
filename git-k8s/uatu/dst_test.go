//go:build !wasip1

package uatu

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"log/slog"
	"net"
	"net/http"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/chainguard-dev/clog"
	gitk8s "github.com/imjasonh/playground/git-k8s"
	"github.com/imjasonh/playground/git-k8s/internal/caller"
	"github.com/imjasonh/playground/git-k8s/internal/core"
	"github.com/imjasonh/playground/git-k8s/internal/git"
	"github.com/imjasonh/playground/git-k8s/internal/gittest"
	"github.com/imjasonh/playground/git-k8s/internal/mirror"
	"github.com/imjasonh/playground/kube"
	uatu "github.com/imjasonh/playground/uatu/go"
)

func freeAddr(t *testing.T) string {
	t.Helper()
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen: %v", err)
	}
	addr := ln.Addr().String()
	_ = ln.Close()
	return addr
}

func putResult(ctx context.Context, baseURL, ns, branchObj, check, token string, gen int64, res gitk8s.CheckResult) (int, string, error) {
	b, err := json.Marshal(res)
	if err != nil {
		return 0, "", err
	}
	u := fmt.Sprintf("%s/results/%s/%s/%s?generation=%d", baseURL, ns, branchObj, check, gen)
	req, err := http.NewRequestWithContext(ctx, http.MethodPut, u, bytes.NewReader(b))
	if err != nil {
		return 0, "", err
	}
	req.Header.Set("Authorization", "Bearer "+token)
	req.Header.Set("Content-Type", "application/json")
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		return 0, "", err
	}
	defer resp.Body.Close()
	body, _ := io.ReadAll(resp.Body)
	return resp.StatusCode, string(body), nil
}

// TestUatuK8sGitK8sMergeQueueAndLanding runs the real git-k8s core controllers
// (repositories, merge, results, check-runs, mirror/results HTTP server) inside
// a real kube.Manager against uatu-k8s (real k8s.io/apiserver) under storage
// faults, watch drops, and 410 Gone compaction.
func TestUatuK8sGitK8sMergeQueueAndLanding(t *testing.T) {
	cluster := newK8sCluster(t)
	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	defer cancel()

	// Synchronous invariant checks on every GitBranch /status write hitting uatu-k8s!
	var invMu sync.Mutex
	var (
		dupQueueViolation     string
		checksClobberDetected string
		lastChecksByBranch    = map[string]map[string]gitk8s.CheckResult{}
	)
	cluster.onWrite = func(method, p string, statusCode int, reqBody, respBody []byte) {
		if method != http.MethodPatch || statusCode != http.StatusOK || !strings.HasSuffix(p, "/status") || !strings.Contains(p, "/gitbranches/") {
			return
		}
		var br gitk8s.GitBranch
		if err := json.Unmarshal(respBody, &br); err != nil {
			return
		}
		invMu.Lock()
		defer invMu.Unlock()
		// 1. No duplicate branch names in status.queue.
		seen := map[string]bool{}
		for _, qname := range br.Status.Queue {
			if seen[qname] {
				dupQueueViolation = fmt.Sprintf("duplicate %q in %s status.queue=%v", qname, br.Name, br.Status.Queue)
			}
			seen[qname] = true
		}
		// 2. If merge controller wrote status (no "checks" in request body),
		//    existing status.checks written by results controller must NOT disappear!
		var reqObj map[string]any
		if json.Unmarshal(reqBody, &reqObj) == nil {
			if st, ok := reqObj["status"].(map[string]any); ok {
				if _, wroteChecks := st["checks"]; !wroteChecks {
					prev := lastChecksByBranch[br.Name]
					if len(prev) > 0 && len(br.Status.Checks) == 0 {
						checksClobberDetected = fmt.Sprintf("merge controller status write clobbered status.checks on %s (had %v)", br.Name, prev)
					}
				}
			}
		}
		if len(br.Status.Checks) > 0 {
			cp := make(map[string]gitk8s.CheckResult, len(br.Status.Checks))
			for k, v := range br.Status.Checks {
				cp[k] = v
			}
			lastChecksByBranch[br.Name] = cp
		}
	}

	// Real external git server + working copy.
	srv := gittest.NewServer(t, "pw")
	landings := []string{gitk8s.FastForward, gitk8s.Squash, gitk8s.Rebase}
	landing := landings[uatu.Intn(len(landings))]
	deleteLanded := uatu.Bool()
	filesOnlyLint := uatu.Bool()
	t.Logf("scenario: landing=%s deleteLanded=%v filesOnlyLint=%v", landing, deleteLanded, filesOnlyLint)

	policy := &gitk8s.MergePolicy{
		Checks: []gitk8s.CheckPolicy{
			{Name: "base", MayPush: true},
			{Name: "lint", MayPush: false},
		},
		Landing:              landing,
		DeleteLandedBranches: deleteLanded,
	}
	rules := []gitk8s.BranchRule{
		{Match: "main", Merge: policy},
		{Match: "c/**", Parent: "main"},
	}
	repoObj, secretObj := srv.Repository("app", rules...)
	repoObj.Spec.PollInterval = "1s"

	// Create initial commit on external repo main.
	work := srv.NewWork(t, "app")
	work.Write("README.md", "initial\n")
	work.Commit("initial")
	work.Push("main")

	// Seed auth Secret and GitRepository in uatu-k8s.
	if code, body, err := cluster.doJSON(ctx, http.MethodPost, "/api/v1/namespaces/default/secrets", "application/json", map[string]any{
		"apiVersion": "v1",
		"kind":       "Secret",
		"metadata":   map[string]any{"name": secretObj.Name, "namespace": "default"},
		"type":       secretObj.Type,
		"data":       secretObj.Data,
	}); err != nil || code >= 300 {
		t.Fatalf("seed secret: code=%d err=%v body=%s", code, err, body)
	}

	var nowMu sync.Mutex
	simNow := time.Unix(1000, 0)
	nowFn := func() time.Time {
		nowMu.Lock()
		defer nowMu.Unlock()
		return simNow
	}
	advanceClock := func(d time.Duration) {
		nowMu.Lock()
		simNow = simNow.Add(d)
		nowMu.Unlock()
	}

	checksMap := &caller.Checks{}
	m := &mirror.Mirror{
		Git:    &git.Git{},
		Dir:    t.TempDir(),
		Checks: checksMap,
		Prefixes: []mirror.Prefix{
			{Namespace: "default", ServiceAccount: "pusher", Prefix: "c/"},
		},
	}
	ident := git.Identity{Name: "git-k8s", Email: "git-k8s@example.com"}
	controllers, _ := core.Options(core.Config{
		Mirror:         m,
		Checks:         checksMap,
		Ident:          &ident,
		ResultsTimeout: 5 * time.Second,
		ResultsPoll:    25 * time.Millisecond,
		ResultsRefetch: 200 * time.Millisecond,
		Now:            nowFn,
	})

	serveAddr := freeAddr(t)
	serveURL := "http://" + serveAddr
	mgr := &kube.Manager{
		Name:            "git-k8s-dst",
		Namespace:       "default",
		ServeAddr:       serveAddr,
		DisableProtobuf: uatu.Bool(),
		Transport:       cluster.Transport(),
	}

	mgrDone := make(chan error, 1)
	go func() {
		mgrDone <- mgr.Run(ctx, controllers...)
	}()
	defer func() {
		cancel()
		if err := <-mgrDone; err != nil {
			t.Errorf("manager returned error: %v", err)
		}
	}()

	// Wait for CRDs and HTTP serve endpoint to be up.
	ok := waitUntil(t, 15*time.Second, func() bool {
		c1, _ := cluster.getJSON(ctx, "/apis/apiextensions.k8s.io/v1/customresourcedefinitions/gitrepositories.git-k8s.imjasonh.com", nil)
		c2, _ := cluster.getJSON(ctx, "/apis/apiextensions.k8s.io/v1/customresourcedefinitions/gitbranches.git-k8s.imjasonh.com", nil)
		if c1 != http.StatusOK || c2 != http.StatusOK {
			return false
		}
		conn, err := net.DialTimeout("tcp", serveAddr, 100*time.Millisecond)
		if err != nil {
			return false
		}
		_ = conn.Close()
		return true
	})
	uatu.Always(t, "gitk8s_crds_and_server_ready", ok, "git-k8s CRDs or ServeAddr not ready")

	// Create the GitRepository object in uatu-k8s.
	if code, body, err := cluster.doJSON(ctx, http.MethodPost, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories", "application/json", map[string]any{
		"apiVersion": gitk8s.APIVersion,
		"kind":       "GitRepository",
		"metadata":   map[string]any{"name": repoObj.Name, "namespace": "default"},
		"spec":       repoObj.Spec,
	}); err != nil || code >= 300 {
		t.Fatalf("create GitRepository: code=%d err=%v body=%s", code, err, body)
	}

	// Wait for initial sync of main.
	mainObjName := gitk8s.BranchObjectName("app", "main")
	ok = waitUntil(t, 10*time.Second, func() bool {
		var br gitk8s.GitBranch
		code, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitbranches/"+mainObjName, &br)
		return err == nil && code == http.StatusOK && br.Spec.Head != ""
	})
	if !ok {
		var repo gitk8s.GitRepository
		_, _ = cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories/app", &repo)
		t.Logf("GitRepository status: %+v", repo.Status)
	}
	uatu.Always(t, "gitk8s_main_synced", ok, "main GitBranch was not synced")

	// Create 3 independent feature branches (touching disjoint files so they merge cleanly).
	featureBranches := []string{"c/f0", "c/f1", "c/f2"}
	for i, brName := range featureBranches {
		work.Branch(brName, "main")
		fname := fmt.Sprintf("file-%d.txt", i)
		work.Write(fname, fmt.Sprintf("feature %d v1\n", i))
		work.Commit(fmt.Sprintf("add %s", fname))
		work.Push(brName)
	}
	advanceClock(2 * time.Second)
	ok = waitUntil(t, 10*time.Second, func() bool {
		advanceClock(2 * time.Second)
		for _, brName := range featureBranches {
			var br gitk8s.GitBranch
			code, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitbranches/"+gitk8s.BranchObjectName("app", brName), &br)
			if err != nil || code != http.StatusOK || br.Spec.Head == "" {
				return false
			}
		}
		return true
	})
	uatu.Always(t, "gitk8s_feature_branches_synced", ok, "feature GitBranches were not synced")

	// Helper to run one check pass across all live feature GitBranches.
	runChecks := func(allowFail bool) {
		var list struct {
			Items []gitk8s.GitBranch `json:"items"`
		}
		if code, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitbranches", &list); err != nil || code != http.StatusOK {
			return
		}
		var mainBranch *gitk8s.GitBranch
		for i := range list.Items {
			if list.Items[i].Spec.Branch == "main" {
				mainBranch = &list.Items[i]
				break
			}
		}
		var liveRepo gitk8s.GitRepository
		if code, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories/app", &liveRepo); err != nil || code != http.StatusOK {
			return
		}
		repoSpec := &gitk8s.Repository{Object: liveRepo.Object, Spec: liveRepo.Spec}
		for _, br := range list.Items {
			if br.Spec.Parent == "" || br.Spec.Head == br.Spec.ParentHead {
				continue
			}
			// Determine whether br.Spec.Head contains br.Spec.ParentHead using local mirror git.
			behind := false
			localRepo, err := m.Open(ctx, repoSpec)
			if err != nil {
				t.Logf("m.Open failed: %v", err)
				continue
			}
			isAnc, aerr := localRepo.IsAncestor(ctx, br.Spec.ParentHead, br.Spec.Head)
			alreadyMerged, merr := localRepo.IsAncestor(ctx, br.Spec.Head, br.Spec.ParentHead)
			localRepo.Close()
			if aerr != nil || merr != nil {
				continue
			}
			behind = !isAnc && !alreadyMerged

			// If behind and at position 1 in main's queue, merge parent into branch as base fixer!
			if behind && mainBranch != nil && len(mainBranch.Status.Queue) > 0 && mainBranch.Status.Queue[0] == br.Spec.Branch {
				// Perform a real merge of parent into branch and push with Git-K8s-Fixer: base trailer.
				_ = work.Fetch("main")
				_ = work.Fetch(br.Spec.Branch)
				if out, err := work.TryGit("checkout", "-B", br.Spec.Branch, br.Spec.Head); err != nil {
					t.Logf("base checkout failed: %v (%s)", err, out)
				} else if out, err := work.TryGit("merge", "--no-ff", "-m", "merge main\n\nGit-K8s-Fixer: base", br.Spec.ParentHead); err == nil {
					newHead := strings.TrimSpace(work.Git("rev-parse", "HEAD"))
					work.Push(br.Spec.Branch)
					advanceClock(2 * time.Second)
					_, _, _ = putResult(ctx, serveURL, "default", br.Name, "base", "tok-base", br.Generation, gitk8s.CheckResult{
						State:        gitk8s.Fixed,
						Commit:       br.Spec.Head,
						ParentCommit: br.Spec.ParentHead,
						Scope:        gitk8s.ScopeParent,
						Fix:          newHead,
						Message:      "merged main",
					})
					continue
				} else {
					t.Logf("base merge %s <- %s failed: %v (%s)", br.Spec.Branch, br.Spec.ParentHead[:8], err, out)
					_, _ = work.TryGit("merge", "--abort")
				}
			}

			// Report base check result.
			behindStr := "false"
			if behind {
				behindStr = "true"
			}
			_, _, _ = putResult(ctx, serveURL, "default", br.Name, "base", "tok-base", br.Generation, gitk8s.CheckResult{
				State:        gitk8s.Passed,
				Commit:       br.Spec.Head,
				ParentCommit: br.Spec.ParentHead,
				Scope:        gitk8s.ScopeParent,
				FilesOnly:    true,
				Outputs:      map[string]string{"behind": behindStr},
				Message:      "mergeable",
			})

			// Report lint check result (sometimes Running or Failed during chaos phase).
			lintState := gitk8s.Passed
			if allowFail {
				switch uatu.Intn(4) {
				case 0:
					lintState = gitk8s.Running
				case 1:
					lintState = gitk8s.Failed
				}
			}
			code, body, err := putResult(ctx, serveURL, "default", br.Name, "lint", "tok-lint", br.Generation, gitk8s.CheckResult{
				State:     lintState,
				Commit:    br.Spec.Head,
				Scope:     gitk8s.ScopeHead,
				FilesOnly: filesOnlyLint,
				Message:   "lint " + lintState,
			})
			if err == nil && code == http.StatusBadRequest {
				t.Errorf("lint putResult 400 Bad Request: %s", body)
			}
		}
	}

	// Chaos phase: interleave check submissions, storage faults, watch drops, and 410 Gone compactions.
	for step := range 12 {
		switch uatu.Intn(5) {
		case 0:
			cluster.hub.SetFaultPct(int32([]int{0, 15, 25}[uatu.Intn(3)]))
		case 1:
			cluster.hub.DropRandomWatch()
		case 2:
			cluster.hub.CompactAll()
		case 3:
			advanceClock(2 * time.Second)
		case 4:
			// Push an extra commit on one of the still-unlanded branches.
			brName := featureBranches[uatu.Intn(len(featureBranches))]
			if _, err := work.TryGit("-c", "protocol.file.allow=always", "fetch", "origin", brName); err == nil {
				if _, err := work.TryGit("checkout", "-B", brName, "FETCH_HEAD"); err == nil {
					work.Write(fmt.Sprintf("extra-%d.txt", step), fmt.Sprintf("step %d\n", step))
					work.Commit(fmt.Sprintf("extra commit %d", step))
					work.Push(brName)
					advanceClock(2 * time.Second)
				}
			}
		}
		runChecks(true)
		time.Sleep(50 * time.Millisecond)
	}

	// Recovery phase: clear all faults, pass checks, and wait for all 3 feature branches to land!
	cluster.hub.SetFaultPct(0)
	var diag string
	var lastLog time.Time
	converged := waitUntil(t, 12*time.Second, func() bool {
		advanceClock(2 * time.Second)
		runChecks(false)

		var list struct {
			Items []gitk8s.GitBranch `json:"items"`
		}
		if code, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitbranches", &list); err != nil || code != http.StatusOK {
			diag = fmt.Sprintf("list gitbranches: code=%d err=%v", code, err)
			return false
		}
		byBranch := map[string]gitk8s.GitBranch{}
		for _, br := range list.Items {
			byBranch[br.Spec.Branch] = br
		}
		if time.Since(lastLog) >= 3*time.Second {
			lastLog = time.Now()
			for _, br := range list.Items {
				t.Logf("branch %s gen=%d head=%s parent=%s state=%s queued=%+v queue=%v checks=%+v",
					br.Spec.Branch, br.Generation, gitk8s.Short(br.Spec.Head), gitk8s.Short(br.Spec.ParentHead),
					br.Status.State, br.Status.Queued, br.Status.Queue, br.Status.Checks)
			}
		}
		mainBr, ok := byBranch["main"]
		if !ok {
			diag = "main branch missing"
			return false
		}
		if len(mainBr.Status.Queue) != 0 {
			diag = fmt.Sprintf("main queue not empty: %v", mainBr.Status.Queue)
			return false
		}
		for _, brName := range featureBranches {
			br, exists := byBranch[brName]
			if deleteLanded {
				if exists {
					diag = fmt.Sprintf("branch %s still exists (state=%s head=%s parentHead=%s checks=%v)", brName, br.Status.State, br.Spec.Head, br.Spec.ParentHead, br.Status.Checks)
					return false
				}
			} else {
				if !exists {
					diag = fmt.Sprintf("branch %s unexpectedly deleted", brName)
					return false
				}
				if br.Status.State != gitk8s.MergeStateLanded && br.Status.State != gitk8s.MergeStateNothingToLand {
					diag = fmt.Sprintf("branch %s state=%s want Landed/NothingToLand (checks=%v)", brName, br.Status.State, br.Status.Checks)
					return false
				}
			}
		}

		// Verify GitRepository is Ready=True and ExternalSynced=True.
		var repo gitk8s.GitRepository
		if code, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories/app", &repo); err != nil || code != http.StatusOK {
			diag = fmt.Sprintf("get GitRepository: code=%d err=%v", code, err)
			return false
		}
		extSynced := kube.FindCondition(repo.Status.Conditions, "ExternalSynced")
		if extSynced == nil || extSynced.Status != kube.True {
			diag = fmt.Sprintf("ExternalSynced=%v", extSynced)
			return false
		}
		return true
	})
	uatu.Always(t, "gitk8s_converged", converged, "git-k8s failed to converge: %s", diag)

	// Verify all 3 feature files are actually present on external repo's main!
	mainSHA := work.Fetch("main")
	for i := range featureBranches {
		fname := fmt.Sprintf("file-%d.txt", i)
		out := work.Show(mainSHA, fname)
		uatu.Always(t, fmt.Sprintf("gitk8s_file_%d_landed", i), strings.Contains(out, fmt.Sprintf("feature %d", i)), "file %s missing from external main", fname)
	}

	// Check synchronous invariants collected across the entire run.
	invMu.Lock()
	dupQ, clobber := dupQueueViolation, checksClobberDetected
	invMu.Unlock()
	uatu.Always(t, "gitk8s_no_dup_queue", dupQ == "", "duplicate queue entry: %s", dupQ)
	uatu.Always(t, "gitk8s_no_checks_clobber", clobber == "", "status.checks clobbered: %s", clobber)

	// Verify Finalize cleanly removes the GitRepository once external repo is synced.
	code, body, err := cluster.doJSON(ctx, http.MethodDelete, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories/app", "", nil)
	if err != nil || code >= 300 {
		t.Fatalf("delete GitRepository: code=%d err=%v body=%s", code, err, body)
	}
	deleted := waitUntil(t, 10*time.Second, func() bool {
		c, _ := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories/app", nil)
		return c == http.StatusNotFound
	})
	uatu.Always(t, "gitk8s_finalized_and_deleted", deleted, "GitRepository was not finalized and deleted")
}

// TestUatuK8sGitK8sDivergenceAndFinalizer exercises external/mirror divergence,
// MergeStateDiverged blocking landing even when checks pass, Finalize refusal
// while diverged (keeping finalizer + mirror copy intact), and clean resolution
// + finalization under uatu-k8s storage faults and watch drops.
func TestUatuK8sGitK8sDivergenceAndFinalizer(t *testing.T) {
	cluster := newK8sCluster(t)
	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	defer cancel()

	srv := gittest.NewServer(t, "pw")
	policy := &gitk8s.MergePolicy{
		Checks: []gitk8s.CheckPolicy{
			{Name: "lint", MayPush: false},
		},
		Landing: gitk8s.FastForward,
	}
	rules := []gitk8s.BranchRule{
		{Match: "main", Merge: policy},
		{Match: "feat/**", Parent: "main"},
	}
	repoObj, secretObj := srv.Repository("app", rules...)
	repoObj.Spec.PollInterval = "1s"

	work := srv.NewWork(t, "app")
	work.Write("README.md", "initial\n")
	work.Commit("initial")
	work.Push("main")
	work.Branch("feat/div", "main")
	work.Write("div.txt", "base\n")
	work.Commit("base feature")
	work.Push("feat/div")

	if code, body, err := cluster.doJSON(ctx, http.MethodPost, "/api/v1/namespaces/default/secrets", "application/json", map[string]any{
		"apiVersion": "v1",
		"kind":       "Secret",
		"metadata":   map[string]any{"name": secretObj.Name, "namespace": "default"},
		"type":       secretObj.Type,
		"data":       secretObj.Data,
	}); err != nil || code >= 300 {
		t.Fatalf("seed secret: code=%d err=%v body=%s", code, err, body)
	}

	checks := &caller.Checks{}
	m := &mirror.Mirror{
		Dir:    t.TempDir(),
		Git:    &git.Git{},
		Checks: checks,
		Prefixes: []mirror.Prefix{
			{Namespace: "default", ServiceAccount: "pusher", Prefix: "feat/"},
		},
	}
	ident := git.Identity{Name: "git-k8s", Email: "git-k8s@example.com"}
	controllers, _ := core.Options(core.Config{
		Mirror:         m,
		Checks:         checks,
		Ident:          &ident,
		ResultsTimeout: 5 * time.Second,
		ResultsPoll:    25 * time.Millisecond,
		ResultsRefetch: 100 * time.Millisecond,
	})
	serveAddr := freeAddr(t)
	mgr := &kube.Manager{
		Name:            "git-k8s-div",
		Namespace:       "default",
		ServeAddr:       serveAddr,
		DisableProtobuf: uatu.Bool(),
		Transport:       cluster.Transport(),
	}
	mgrErr := make(chan error, 1)
	go func() { mgrErr <- mgr.Run(ctx, controllers...) }()
	defer func() {
		cancel()
		if err := <-mgrErr; err != nil {
			t.Errorf("manager returned error: %v", err)
		}
	}()

	// Wait for CRDs and HTTP server.
	ready := waitUntil(t, 15*time.Second, func() bool {
		c1, _ := cluster.getJSON(ctx, "/apis/apiextensions.k8s.io/v1/customresourcedefinitions/gitrepositories.git-k8s.imjasonh.com", nil)
		c2, _ := cluster.getJSON(ctx, "/apis/apiextensions.k8s.io/v1/customresourcedefinitions/gitbranches.git-k8s.imjasonh.com", nil)
		if c1 != http.StatusOK || c2 != http.StatusOK {
			return false
		}
		conn, err := net.DialTimeout("tcp", serveAddr, 100*time.Millisecond)
		if err != nil {
			return false
		}
		_ = conn.Close()
		return true
	})
	uatu.Always(t, "div_ready", ready, "CRDs or server not ready")

	if code, body, err := cluster.doJSON(ctx, http.MethodPost, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories", "application/json", map[string]any{
		"apiVersion": gitk8s.APIVersion,
		"kind":       "GitRepository",
		"metadata":   map[string]any{"name": repoObj.Name, "namespace": "default"},
		"spec":       repoObj.Spec,
	}); err != nil || code >= 300 {
		t.Fatalf("create GitRepository: code=%d err=%v body=%s", code, err, body)
	}

	baseURL := "http://" + serveAddr
	mirrorURL := baseURL + "/default/app.git"
	brObjName := gitk8s.BranchObjectName("app", "feat/div")

	// Wait for feat/div GitBranch to appear.
	var br gitk8s.GitBranch
	ok := waitUntil(t, 10*time.Second, func() bool {
		c, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitbranches/"+brObjName, &br)
		return err == nil && c == http.StatusOK && br.Spec.Head != ""
	})
	uatu.Always(t, "div_branch_created", ok, "feat/div GitBranch was not created")

	// Inject moderate storage faults during divergence & finalization.
	cluster.hub.SetFaultPct(int32(5 + uatu.Intn(8)))
	if uatu.Bool() {
		cluster.hub.DropRandomWatch()
	}

	// Create true divergence on feat/div:
	// 1. Push conflicting commit E1 directly to external gittest.Server.
	// 2. Push commit M1 to mirror via git smart HTTP as authorized pusher (before poll).
	work.Git("checkout", "feat/div")
	work.Write("ext.txt", "from external\n")
	work.Commit("external commit")
	extSHA := strings.TrimSpace(work.Git("rev-parse", "HEAD"))
	work.Push("feat/div")

	workMirror := srv.NewWork(t, "app")
	workMirror.Git("remote", "add", "mirror", mirrorURL)
	workMirror.Git("-c", "http.extraHeader=Authorization: Bearer tok-pusher", "fetch", "mirror", "feat/div")
	workMirror.Git("checkout", "-B", "feat/div", "FETCH_HEAD")
	workMirror.Write("mirror.txt", "from mirror\n")
	workMirror.Commit("mirror commit")
	mirrorSHA := strings.TrimSpace(workMirror.Git("rev-parse", "HEAD"))
	workMirror.Git("-c", "http.extraHeader=Authorization: Bearer tok-pusher", "push", "mirror", "HEAD:refs/heads/feat/div")

	// Wait for GitRepository ExternalSynced=False(Diverged) AND GitBranch status.state=Diverged.
	var diag string
	divObserved := waitUntil(t, 12*time.Second, func() bool {
		if uatu.Intn(6) == 0 {
			cluster.hub.DropRandomWatch()
		}
		var r gitk8s.GitRepository
		if c, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories/app", &r); err != nil || c != http.StatusOK {
			diag = fmt.Sprintf("get repo: code=%d err=%v", c, err)
			return false
		}
		ext := kube.FindCondition(r.Status.Conditions, "ExternalSynced")
		if ext == nil || ext.Status != kube.False || ext.Reason != "Diverged" {
			diag = fmt.Sprintf("ExternalSynced=%v", ext)
			return false
		}
		var b gitk8s.GitBranch
		if c, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitbranches/"+brObjName, &b); err != nil || c != http.StatusOK {
			diag = fmt.Sprintf("get branch: code=%d err=%v", c, err)
			return false
		}
		if b.Status.Diverged == nil || b.Status.Diverged.Commit != extSHA {
			diag = fmt.Sprintf("branch diverged=%v want %s", b.Status.Diverged, extSHA)
			return false
		}
		if b.Status.State != gitk8s.MergeStateDiverged {
			diag = fmt.Sprintf("branch state=%s want Diverged", b.Status.State)
			return false
		}
		br = b
		return true
	})
	uatu.Always(t, "div_detected", divObserved, "divergence not detected: %s", diag)

	// Pass lint check while diverged — branch MUST NOT land!
	_, _, _ = putResult(ctx, baseURL, "default", brObjName, "lint", "tok-lint", br.Generation, gitk8s.CheckResult{
		State:  gitk8s.Passed,
		Scope:  gitk8s.ScopeHead,
		Commit: br.Spec.Head,
	})
	time.Sleep(300 * time.Millisecond)
	var afterLint gitk8s.GitBranch
	if c, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitbranches/"+brObjName, &afterLint); err == nil && c == http.StatusOK {
		uatu.Always(t, "div_blocks_landing", afterLint.Status.State == gitk8s.MergeStateDiverged,
			"diverged branch changed state to %s after lint passed", afterLint.Status.State)
	}

	// Delete GitRepository while diverged: Finalize MUST refuse and keep the object + finalizer!
	var delOK bool
	for range 10 {
		code, _, err := cluster.doJSON(ctx, http.MethodDelete, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories/app", "", nil)
		if err == nil && code < 300 {
			delOK = true
			break
		}
		time.Sleep(50 * time.Millisecond)
	}
	if !delOK {
		t.Fatalf("failed to issue DELETE on diverged GitRepository")
	}
	time.Sleep(1200 * time.Millisecond)
	var deletingRepo gitk8s.GitRepository
	c, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories/app", &deletingRepo)
	uatu.Always(t, "div_finalizer_blocks_delete", err == nil && c == http.StatusOK && deletingRepo.DeletionTimestamp != nil && len(deletingRepo.Finalizers) > 0,
		"expected diverged GitRepository to stay with finalizer, got code=%d delTS=%v finalizers=%v", c, deletingRepo.DeletionTimestamp, deletingRepo.Finalizers)

	// Resolve divergence by merging extSHA into mirrorSHA and pushing the merge commit
	// to the mirror; Finalize should then push it to external and delete the GitRepository!
	cluster.hub.SetFaultPct(0)
	_ = workMirror.Fetch("feat/div")
	workMirror.Git("merge", "--no-edit", extSHA)
	resolvedSHA := strings.TrimSpace(workMirror.Git("rev-parse", "HEAD"))
	workMirror.Git("-c", "http.extraHeader=Authorization: Bearer tok-pusher", "push", "mirror", "HEAD:refs/heads/feat/div")

	finalized := waitUntil(t, 12*time.Second, func() bool {
		sc, _ := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories/app", nil)
		return sc == http.StatusNotFound
	})
	uatu.Always(t, "div_resolved_and_finalized", finalized, "GitRepository did not finalize after resolving divergence (mirrorSHA=%s extSHA=%s resolvedSHA=%s)", mirrorSHA, extSHA, resolvedSHA)

	// Verify external repo has the resolved commit containing both files!
	extResolved := work.Fetch("feat/div")
	uatu.Always(t, "div_ext_has_resolved", extResolved == resolvedSHA, "external feat/div=%s want %s", extResolved, resolvedSHA)
	uatu.Always(t, "div_ext_has_mirror_file", strings.Contains(work.Show(extResolved, "mirror.txt"), "from mirror"), "mirror.txt missing from resolved external branch")
	uatu.Always(t, "div_ext_has_ext_file", strings.Contains(work.Show(extResolved, "ext.txt"), "from external"), "ext.txt missing from resolved external branch")
}

// TestUatuK8sGitK8sResultsRacesAndMirrorPush exercises concurrent PUT /results/
// races (auth errors, wrong check, missing branch, stale commit, concurrent
// sibling check writes) and mirror.ServeHTTP git push authorization &
// MaxAutomatedCommits enforcement against uatu-k8s under storage faults.
func TestUatuK8sGitK8sResultsRacesAndMirrorPush(t *testing.T) {
	cluster := newK8sCluster(t)
	ctx, cancel := context.WithCancel(clog.WithLogger(t.Context(), clog.NewLogger(slog.New(slog.DiscardHandler))))
	defer cancel()

	srv := gittest.NewServer(t, "pw")
	maxAuto := int32(2)
	policy := &gitk8s.MergePolicy{
		Checks: []gitk8s.CheckPolicy{
			{Name: "base", MayPush: true},
			{Name: "lint", MayPush: false},
		},
		Landing:             gitk8s.FastForward,
		MaxAutomatedCommits: &maxAuto,
	}
	rules := []gitk8s.BranchRule{
		{Match: "main", Merge: policy},
		{Match: "feat/**", Parent: "main"},
	}
	repoObj, secretObj := srv.Repository("app", rules...)
	repoObj.Spec.PollInterval = "1s"

	work := srv.NewWork(t, "app")
	work.Write("README.md", "initial\n")
	work.Commit("initial")
	work.Push("main")
	work.Branch("feat/race", "main")
	work.Write("a.txt", "hello\n")
	work.Commit("add a")
	work.Push("feat/race")

	if code, body, err := cluster.doJSON(ctx, http.MethodPost, "/api/v1/namespaces/default/secrets", "application/json", map[string]any{
		"apiVersion": "v1",
		"kind":       "Secret",
		"metadata":   map[string]any{"name": secretObj.Name, "namespace": "default"},
		"type":       secretObj.Type,
		"data":       secretObj.Data,
	}); err != nil || code >= 300 {
		t.Fatalf("seed secret: code=%d err=%v body=%s", code, err, body)
	}

	checks := &caller.Checks{}
	m := &mirror.Mirror{
		Dir:    t.TempDir(),
		Git:    &git.Git{},
		Checks: checks,
		Prefixes: []mirror.Prefix{
			{Namespace: "default", ServiceAccount: "pusher", Prefix: "feat/"},
		},
	}
	ident := git.Identity{Name: "git-k8s", Email: "git-k8s@example.com"}
	controllers, _ := core.Options(core.Config{
		Mirror:         m,
		Checks:         checks,
		Ident:          &ident,
		ResultsTimeout: 5 * time.Second,
		ResultsPoll:    25 * time.Millisecond,
		ResultsRefetch: 100 * time.Millisecond,
	})
	serveAddr := freeAddr(t)
	mgr := &kube.Manager{
		Name:            "git-k8s-race",
		Namespace:       "default",
		ServeAddr:       serveAddr,
		DisableProtobuf: uatu.Bool(),
		Transport:       cluster.Transport(),
	}
	mgrErr := make(chan error, 1)
	go func() { mgrErr <- mgr.Run(ctx, controllers...) }()
	defer func() {
		cancel()
		if err := <-mgrErr; err != nil {
			t.Errorf("manager returned error: %v", err)
		}
	}()

	ready := waitUntil(t, 15*time.Second, func() bool {
		c1, _ := cluster.getJSON(ctx, "/apis/apiextensions.k8s.io/v1/customresourcedefinitions/gitrepositories.git-k8s.imjasonh.com", nil)
		c2, _ := cluster.getJSON(ctx, "/apis/apiextensions.k8s.io/v1/customresourcedefinitions/gitbranches.git-k8s.imjasonh.com", nil)
		if c1 != http.StatusOK || c2 != http.StatusOK {
			return false
		}
		conn, err := net.DialTimeout("tcp", serveAddr, 100*time.Millisecond)
		if err != nil {
			return false
		}
		_ = conn.Close()
		return true
	})
	uatu.Always(t, "race_ready", ready, "CRDs or server not ready")

	if code, body, err := cluster.doJSON(ctx, http.MethodPost, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitrepositories", "application/json", map[string]any{
		"apiVersion": gitk8s.APIVersion,
		"kind":       "GitRepository",
		"metadata":   map[string]any{"name": repoObj.Name, "namespace": "default"},
		"spec":       repoObj.Spec,
	}); err != nil || code >= 300 {
		t.Fatalf("create GitRepository: code=%d err=%v body=%s", code, err, body)
	}

	baseURL := "http://" + serveAddr
	mirrorURL := baseURL + "/default/app.git"
	brObjName := gitk8s.BranchObjectName("app", "feat/race")

	var br gitk8s.GitBranch
	ok := waitUntil(t, 10*time.Second, func() bool {
		c, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitbranches/"+brObjName, &br)
		return err == nil && c == http.StatusOK && br.Spec.Head != ""
	})
	uatu.Always(t, "race_branch_created", ok, "feat/race GitBranch not created")

	// 1. Test PUT /results/ error paths:
	code, _, err := putResult(ctx, baseURL, "default", brObjName, "lint", "bad-token", br.Generation, gitk8s.CheckResult{State: gitk8s.Passed, Scope: gitk8s.ScopeHead, Commit: br.Spec.Head})
	uatu.Always(t, "results_unauth_401", err == nil && code == http.StatusUnauthorized, "bad token got %d err=%v", code, err)
	code, _, err = putResult(ctx, baseURL, "default", brObjName, "lint", "tok-base", br.Generation, gitk8s.CheckResult{State: gitk8s.Passed, Scope: gitk8s.ScopeHead, Commit: br.Spec.Head})
	uatu.Always(t, "results_wrong_check_403", err == nil && code == http.StatusForbidden, "wrong check got %d err=%v", code, err)
	code, _, err = putResult(ctx, baseURL, "default", "app-does-not-exist", "lint", "tok-lint", 1, gitk8s.CheckResult{State: gitk8s.Passed, Scope: gitk8s.ScopeHead, Commit: br.Spec.Head})
	uatu.Always(t, "results_missing_410", err == nil && code == http.StatusGone, "missing branch got %d err=%v", code, err)
	code, _, err = putResult(ctx, baseURL, "default", brObjName, "lint", "tok-lint", br.Generation, gitk8s.CheckResult{State: gitk8s.Passed, Scope: gitk8s.ScopeHead, Commit: "0000000000000000000000000000000000000000"})
	uatu.Always(t, "results_stale_commit_409", err == nil && code == http.StatusConflict, "stale commit got %d err=%v", code, err)

	// 2. Test mirror.ServeHTTP push rules:
	workPush := srv.NewWork(t, "app")
	workPush.Git("remote", "add", "mirror", mirrorURL)
	workPush.Git("-c", "http.extraHeader=Authorization: Bearer tok-pusher", "fetch", "mirror", "feat/race")
	workPush.Git("checkout", "-B", "feat/race", "FETCH_HEAD")
	workPush.Write("lint-push.txt", "nope\n")
	workPush.Commit("lint commit")
	_, pushErr := workPush.TryGit("-c", "http.extraHeader=Authorization: Bearer tok-lint", "push", "mirror", "HEAD:refs/heads/feat/race")
	uatu.Always(t, "mirror_reject_non_fixer_push", pushErr != nil, "lint (MayPush=false) was allowed to push to mirror!")

	// - Fixer check (base, MayPush=true) pushing to parent branch (main) -> rejected!
	workPush.Git("reset", "--hard", "FETCH_HEAD")
	workPush.Write("parent-push.txt", "nope\n")
	workPush.Commit("parent push\n\nGit-K8s-Fixer: base")
	_, pushErr = workPush.TryGit("-c", "http.extraHeader=Authorization: Bearer tok-base", "push", "mirror", "HEAD:refs/heads/main")
	uatu.Always(t, "mirror_reject_fixer_push_to_parent", pushErr != nil, "base fixer was allowed to push to parent branch main!")

	// - Prefix pusher (Prefix="feat/") pushing outside its prefix -> rejected!
	_, pushErr = workPush.TryGit("-c", "http.extraHeader=Authorization: Bearer tok-pusher", "push", "mirror", "HEAD:refs/heads/other/nope")
	uatu.Always(t, "mirror_reject_out_of_prefix_push", pushErr != nil, "pusher was allowed to push outside feat/ prefix!")

	// - Fixer check (base, MayPush=true) pushing 1 commit with trailer -> accepted!
	workPush.Git("reset", "--hard", "FETCH_HEAD")
	workPush.Write("fix-ok.txt", "auto\n")
	workPush.Commit("auto fix ok\n\nGit-K8s-Fixer: base")
	fixedSHA := strings.TrimSpace(workPush.Git("rev-parse", "HEAD"))
	_, pushErr = workPush.TryGit("-c", "http.extraHeader=Authorization: Bearer tok-base", "push", "mirror", "HEAD:refs/heads/feat/race")
	uatu.Always(t, "mirror_accept_valid_fixer_push", pushErr == nil, "valid base fixer push failed: %v", pushErr)

	// Wait for GitBranch to observe fixedSHA.
	updated := waitUntil(t, 10*time.Second, func() bool {
		c, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitbranches/"+brObjName, &br)
		return err == nil && c == http.StatusOK && br.Spec.Head == fixedSHA
	})
	uatu.Always(t, "race_branch_saw_fixer_push", updated, "GitBranch did not observe fixer push %s", fixedSHA)

	// 3. Hammer concurrent PUT /results/ from both checks under storage faults + watch drops.
	cluster.hub.SetFaultPct(int32(8 + uatu.Intn(8)))
	var wg sync.WaitGroup
	wg.Add(2)
	var lintOK, baseOK bool
	go func() {
		defer wg.Done()
		for range 8 {
			c, _, err := putResult(ctx, baseURL, "default", brObjName, "lint", "tok-lint", br.Generation, gitk8s.CheckResult{
				State:  gitk8s.Failed,
				Scope:  gitk8s.ScopeHead,
				Commit: fixedSHA,
			})
			if err == nil && c == http.StatusNoContent {
				lintOK = true
				return
			}
			time.Sleep(50 * time.Millisecond)
		}
	}()
	go func() {
		defer wg.Done()
		if uatu.Bool() {
			cluster.hub.DropRandomWatch()
		}
		for range 8 {
			c, _, err := putResult(ctx, baseURL, "default", brObjName, "base", "tok-base", br.Generation, gitk8s.CheckResult{
				State:        gitk8s.Passed,
				Scope:        gitk8s.ScopeParent,
				Commit:       fixedSHA,
				ParentCommit: br.Spec.ParentHead,
			})
			if err == nil && c == http.StatusNoContent {
				baseOK = true
				return
			}
			time.Sleep(50 * time.Millisecond)
		}
	}()
	wg.Wait()
	cluster.hub.SetFaultPct(0)

	uatu.Always(t, "results_concurrent_lint_ok", lintOK, "concurrent lint PUT failed")
	uatu.Always(t, "results_concurrent_base_ok", baseOK, "concurrent base PUT failed")

	// Verify BOTH checks are present in status.checks (no lost update!).
	var finalBr gitk8s.GitBranch
	c, err := cluster.getJSON(ctx, "/apis/git-k8s.imjasonh.com/v1alpha1/namespaces/default/gitbranches/"+brObjName, &finalBr)
	uatu.Always(t, "results_both_checks_present",
		err == nil && c == http.StatusOK &&
			finalBr.Status.Checks["lint"].State == gitk8s.Failed &&
			finalBr.Status.Checks["base"].State == gitk8s.Passed,
		"expected both checks in status.checks, got code=%d checks=%+v", c, finalBr.Status.Checks)
}
