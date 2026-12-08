package reconciler

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"log/slog"
	"maps"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/imjasonh/playground/ci-substrate/internal/graph"
)

const (
	detailsMarkerStart = "<!-- ci-substrate-details:"
	detailsMarkerEnd   = "-->"
)

// BuildDetails is persisted inside the GitHub Check Run output text so the
// reconciler remains stateless across Cloud Run / pod restarts.
type BuildDetails struct {
	GraphID        string             `json:"graph_id"`
	Instance       string             `json:"instance"`
	Mode           graph.Mode         `json:"mode,omitempty"`
	CacheKey       string             `json:"cache_key,omitempty"`
	StructureKey   string             `json:"structure_key,omitempty"`
	CacheHit       bool               `json:"cache_hit,omitempty"`
	StartedAt      time.Time          `json:"started_at"`
	Summary        graph.GraphSummary `json:"summary,omitempty"`
	FallbackReason string             `json:"fallback_reason,omitempty"`
}

// WorkItem identifies one GitHub commit to reconcile.
type WorkItem struct {
	Owner        string
	Repo         string
	SHA          string
	PRNumber     int
	PriorSHA     string // optional superseded SHA on force-push
	Rerequested  bool
	SourceRoot   *graph.DigestRef // optional pre-uploaded CAS source root
	Targets      []string         // overrides Config.Targets if non-empty
	Flags        []string         // overrides Config.Flags if non-empty
	BazelVersion string           // overrides Config.BazelVersion if non-empty
}

// Key returns the canonical deduplication key embedded as WORKQUEUE_KEY in
// GraphSpec.BuildMetadata.
func (w WorkItem) Key() string {
	if w.PRNumber > 0 {
		return fmt.Sprintf("%s/%s#%d@%s", w.Owner, w.Repo, w.PRNumber, w.SHA)
	}
	return fmt.Sprintf("%s/%s@%s", w.Owner, w.Repo, w.SHA)
}

// ParseWorkKey parses a WORKQUEUE_KEY produced by WorkItem.Key().
func ParseWorkKey(key string) (WorkItem, error) {
	repoPart, sha, ok := strings.Cut(strings.TrimSpace(key), "@")
	if !ok || sha == "" {
		return WorkItem{}, fmt.Errorf("invalid workqueue key %q: missing @sha", key)
	}
	var pr int
	if before, prStr, hasPR := strings.Cut(repoPart, "#"); hasPR {
		repoPart = before
		if _, err := fmt.Sscanf(prStr, "%d", &pr); err != nil {
			return WorkItem{}, fmt.Errorf("invalid PR number in workqueue key %q", key)
		}
	}
	owner, repo, ok := strings.Cut(repoPart, "/")
	if !ok || owner == "" || repo == "" {
		return WorkItem{}, fmt.Errorf("invalid owner/repo in workqueue key %q", key)
	}
	return WorkItem{Owner: owner, Repo: repo, SHA: sha, PRNumber: pr}, nil
}

// Config configures a Reconciler instance.
type Config struct {
	Instance        string
	CheckName       string
	Targets         []string
	Flags           []string
	BazelVersion    string
	FallbackEnv     string // defaults to "bazel-driver"
	FallbackCmd     string // defaults to driver command running aquery + rbe-graph
	RequeueInterval time.Duration
	OrphanTimeout   time.Duration
	WebhookSecret   string // optional GitHub X-Hub-Signature-256 HMAC secret
}

// Reconciler drives GitHub Check Runs from GitHub webhooks and ci-substrate
// CloudEvents, using cas's cross-commit analysis cache and DAG engine.
type Reconciler struct {
	cfg Config
	cas *CASClient
	gh  GitHubClient

	mu       sync.Mutex
	prActive map[string]activePRRun // "owner/repo#pr" -> latest submitted graph
	active   map[string]bool        // keys currently inside Reconcile
	dirty    map[string]WorkItem    // keys re-enqueued while active
	queue    chan WorkItem
	queued   map[string]struct{}
	timers   map[string]*time.Timer
	stopCh   chan struct{}
	wg       sync.WaitGroup
}

type activePRRun struct {
	sha     string
	graphID string
}

// New constructs a Reconciler with sane defaults.
func New(cfg Config, cas *CASClient, gh GitHubClient) *Reconciler {
	if cfg.CheckName == "" {
		cfg.CheckName = "ci-substrate"
	}
	if len(cfg.Targets) == 0 {
		cfg.Targets = []string{"//..."}
	}
	if cfg.FallbackEnv == "" {
		cfg.FallbackEnv = "bazel-driver"
	}
	if cfg.FallbackCmd == "" {
		cfg.FallbackCmd = "bazel-driver-run"
	}
	if cfg.RequeueInterval <= 0 {
		cfg.RequeueInterval = 5 * time.Minute
	}
	if cfg.OrphanTimeout <= 0 {
		cfg.OrphanTimeout = 10 * time.Minute
	}
	return &Reconciler{
		cfg:      cfg,
		cas:      cas,
		gh:       gh,
		prActive: make(map[string]activePRRun),
		active:   make(map[string]bool),
		dirty:    make(map[string]WorkItem),
		queue:    make(chan WorkItem, 256),
		queued:   make(map[string]struct{}),
		timers:   make(map[string]*time.Timer),
		stopCh:   make(chan struct{}),
	}
}

// Start launches workers that drain the workqueue until ctx is cancelled or
// Close is called.
func (r *Reconciler) Start(ctx context.Context, workers int) {
	if workers <= 0 {
		workers = 4
	}
	for range workers {
		r.wg.Add(1)
		go func() {
			defer r.wg.Done()
			for {
				select {
				case <-ctx.Done():
					return
				case <-r.stopCh:
					return
				case item := <-r.queue:
					key := item.Key()
					r.mu.Lock()
					delete(r.queued, key)
					if r.active[key] {
						r.dirty[key] = item
						r.mu.Unlock()
						continue
					}
					r.active[key] = true
					r.mu.Unlock()

					requeueAfter, err := r.Reconcile(ctx, item)
					if err != nil {
						slog.Error("reconcile failed", "key", key, "err", err)
					}

					r.mu.Lock()
					delete(r.active, key)
					dirtyItem, wasDirty := r.dirty[key]
					delete(r.dirty, key)
					r.mu.Unlock()

					if wasDirty {
						r.Enqueue(dirtyItem)
					} else if requeueAfter > 0 {
						r.scheduleRequeue(item, requeueAfter)
					}
				}
			}
		}()
	}
}

// Close stops all background timers and waits for workers to finish.
func (r *Reconciler) Close() {
	r.mu.Lock()
	for k, t := range r.timers {
		t.Stop()
		delete(r.timers, k)
	}
	select {
	case <-r.stopCh:
	default:
		close(r.stopCh)
	}
	r.mu.Unlock()
	r.wg.Wait()
}

// Enqueue adds item to the deduplicating workqueue.
func (r *Reconciler) Enqueue(item WorkItem) {
	key := item.Key()
	r.mu.Lock()
	if t, ok := r.timers[key]; ok {
		t.Stop()
		delete(r.timers, key)
	}
	if _, dup := r.queued[key]; dup {
		r.mu.Unlock()
		return
	}
	r.queued[key] = struct{}{}
	r.mu.Unlock()

	select {
	case r.queue <- item:
	default:
		r.mu.Lock()
		delete(r.queued, key)
		r.mu.Unlock()
		slog.Warn("reconciler workqueue full; dropping item", "key", key)
	}
}

func (r *Reconciler) scheduleRequeue(item WorkItem, d time.Duration) {
	key := item.Key()
	r.mu.Lock()
	defer r.mu.Unlock()
	select {
	case <-r.stopCh:
		return
	default:
	}
	if old, ok := r.timers[key]; ok {
		old.Stop()
	}
	r.timers[key] = time.AfterFunc(d, func() {
		r.Enqueue(item)
	})
}

// Reconcile executes one reconciliation pass for item. It returns a positive
// duration when the item is still in progress and should be re-checked later
// as a safety net against dropped CloudEvents.
func (r *Reconciler) Reconcile(ctx context.Context, item WorkItem) (time.Duration, error) {
	if item.Owner == "" || item.Repo == "" || item.SHA == "" {
		return 0, errors.New("owner, repo, and sha are required")
	}
	runs, err := r.gh.ListCheckRuns(ctx, item.Owner, item.Repo, item.SHA, r.cfg.CheckName)
	if err != nil {
		return r.cfg.RequeueInterval, fmt.Errorf("listing check runs: %w", err)
	}

	var latest *CheckRun
	for i := range runs {
		if latest == nil || runs[i].ID > latest.ID {
			latest = &runs[i]
		}
	}

	// Already completed and not rerequested -> done.
	if latest != nil && latest.Status == "completed" && !item.Rerequested {
		return 0, nil
	}

	// In progress -> check graph status on cas and finalize if terminal.
	if latest != nil && latest.Status == "in_progress" {
		details, ok := parseBuildDetails(latest.Output)
		if ok && details.GraphID != "" {
			return r.reconcileInProgress(ctx, item, *latest, details)
		}
	}

	// Not started (or rerequested) -> cancel superseded PR run if any, check
	// cross-commit analysis cache, submit to cas, and record in_progress Check Run.
	return r.startBuild(ctx, item)
}

func (r *Reconciler) startBuild(ctx context.Context, item WorkItem) (time.Duration, error) {
	// Best-effort cancel of superseded build on the same PR (in-memory first,
	// falling back to Check Runs on item.PriorSHA so cancellation works even
	// across stateless Cloud Run restarts / scale-to-zero).
	var cancelGraphID, cancelInst string
	if item.PRNumber > 0 {
		prKey := fmt.Sprintf("%s/%s#%d", item.Owner, item.Repo, item.PRNumber)
		r.mu.Lock()
		prev, hasPrev := r.prActive[prKey]
		r.mu.Unlock()
		if hasPrev && prev.sha != item.SHA && prev.graphID != "" {
			cancelGraphID = prev.graphID
			cancelInst = r.cfg.Instance
		}
	}
	if cancelGraphID == "" && item.PriorSHA != "" && item.PriorSHA != item.SHA {
		if priorRuns, err := r.gh.ListCheckRuns(ctx, item.Owner, item.Repo, item.PriorSHA, r.cfg.CheckName); err == nil {
			for _, pr := range priorRuns {
				if pr.Status == "in_progress" {
					if d, ok := parseBuildDetails(pr.Output); ok && d.GraphID != "" {
						cancelGraphID = d.GraphID
						cancelInst = d.Instance
						if cancelInst == "" {
							cancelInst = r.cfg.Instance
						}
						break
					}
				}
			}
		}
	}
	if cancelGraphID != "" {
		if _, err := r.cas.CancelGraph(ctx, cancelInst, cancelGraphID); err != nil {
			slog.Warn("cancelling superseded PR graph failed", "repo", item.Owner+"/"+item.Repo, "old_graph", cancelGraphID, "err", err)
		} else {
			slog.Info("cancelled superseded PR graph", "repo", item.Owner+"/"+item.Repo, "old_graph", cancelGraphID)
		}
	}

	targets := item.Targets
	if len(targets) == 0 {
		targets = r.cfg.Targets
	}
	flags := item.Flags
	if len(flags) == 0 {
		flags = r.cfg.Flags
	}
	bazelVer := item.BazelVersion
	if bazelVer == "" {
		bazelVer = r.cfg.BazelVersion
	}

	// Compute cross-commit build-definition structure_key from GitHub Git Trees API.
	srcKey := item.SHA
	var structureKey string
	if entries, err := r.gh.GetTree(ctx, item.Owner, item.Repo, item.SHA); err != nil {
		slog.Warn("fetching git tree failed; falling back to commit SHA for cache key", "repo", item.Owner+"/"+item.Repo, "sha", item.SHA, "err", err)
	} else if sk, err := graph.StructureKeyFromTree(entries, graph.StructureKeyOptions{}); err == nil {
		structureKey = sk
		srcKey = sk
	}

	cacheKey, err := graph.AnalysisCacheKey(graph.AnalysisKeyInput{
		SourceKey:    srcKey,
		BazelVersion: bazelVer,
		Targets:      targets,
		Flags:        flags,
	})
	if err != nil {
		return 0, fmt.Errorf("computing analysis cache key: %w", err)
	}

	workKey := item.Key()
	meta := map[string]string{
		"WORKQUEUE_KEY": workKey,
		"GITHUB_REPO":   item.Owner + "/" + item.Repo,
		"GITHUB_SHA":    item.SHA,
		"CACHE_KEY":     cacheKey,
	}
	if structureKey != "" {
		meta["STRUCTURE_KEY"] = structureKey
	}

	fb := graph.FallbackSpec{
		Arguments: []string{"bash", "-c", r.cfg.FallbackCmd},
		Env: map[string]string{
			"GITHUB_REPO":   item.Owner + "/" + item.Repo,
			"GITHUB_SHA":    item.SHA,
			"INSTANCE":      r.cfg.Instance,
			"WORKQUEUE_KEY": workKey,
			"CACHE_KEY":     cacheKey,
			"STRUCTURE_KEY": structureKey,
			"TARGETS":       strings.Join(targets, ","),
			"FLAGS":         strings.Join(flags, ","),
		},
		Platform: map[string]string{"ci-substrate/env": r.cfg.FallbackEnv},
	}

	var (
		spec     *graph.GraphSpec
		cacheHit bool
	)
	if cached, hit, err := r.cas.GetAnalysis(ctx, r.cfg.Instance, cacheKey); err != nil {
		slog.Warn("analysis cache lookup failed; submitting fallback", "key", cacheKey, "err", err)
	} else if hit {
		cacheHit = true
		spec, err = cached.ToGraphSpec(graph.CompileOptions{
			Instance:         r.cfg.Instance,
			SourceRootDigest: item.SourceRoot,
			BuildMetadata:    maps.Clone(meta),
		}, fb)
		if err != nil {
			slog.Warn("materializing cached analysis failed; submitting fallback", "key", cacheKey, "err", err)
			cacheHit = false
			spec = nil
		}
	}

	if spec == nil {
		fbCopy := fb
		fbCopy.Reason = "analysis cache miss"
		spec = &graph.GraphSpec{
			Instance:         r.cfg.Instance,
			SourceRootDigest: item.SourceRoot,
			BuildMetadata:    meta,
			Fallback:         &fbCopy,
		}
	}

	rec, err := r.cas.SubmitGraph(ctx, spec)
	if err != nil {
		return r.cfg.RequeueInterval, fmt.Errorf("submitting graph: %w", err)
	}

	if item.PRNumber > 0 {
		prKey := fmt.Sprintf("%s/%s#%d", item.Owner, item.Repo, item.PRNumber)
		r.mu.Lock()
		r.prActive[prKey] = activePRRun{sha: item.SHA, graphID: rec.GraphID}
		r.mu.Unlock()
	}

	details := BuildDetails{
		GraphID:        rec.GraphID,
		Instance:       rec.Instance,
		Mode:           rec.Mode,
		CacheKey:       cacheKey,
		StructureKey:   structureKey,
		CacheHit:       cacheHit,
		StartedAt:      rec.StartedAt,
		FallbackReason: rec.FallbackReason,
	}
	if _, err := r.gh.CreateCheckRun(ctx, item.Owner, item.Repo, CheckRun{
		Name:    r.cfg.CheckName,
		HeadSHA: item.SHA,
		Status:  "in_progress",
		Output:  formatCheckOutput("Build running", details, rec),
	}); err != nil {
		return r.cfg.RequeueInterval, fmt.Errorf("creating check run: %w", err)
	}

	return r.cfg.RequeueInterval, nil
}

func (r *Reconciler) reconcileInProgress(ctx context.Context, item WorkItem, cr CheckRun, details BuildDetails) (time.Duration, error) {
	inst := details.Instance
	if inst == "" {
		inst = r.cfg.Instance
	}
	rec, found, err := r.cas.GetGraph(ctx, inst, details.GraphID)
	if err != nil {
		return r.cfg.RequeueInterval, fmt.Errorf("fetching graph %s: %w", details.GraphID, err)
	}
	if !found {
		if !details.StartedAt.IsZero() && time.Since(details.StartedAt) > r.cfg.OrphanTimeout {
			_, err := r.gh.UpdateCheckRun(ctx, item.Owner, item.Repo, cr.ID, CheckRun{
				Name:       r.cfg.CheckName,
				HeadSHA:    item.SHA,
				Status:     "completed",
				Conclusion: "failure",
				Output:     formatCheckOutput("Build lost (graph not found on cas)", details, nil),
			})
			return 0, err
		}
		return r.cfg.RequeueInterval, nil
	}

	if rec.Status == graph.StatusRunning {
		return r.cfg.RequeueInterval, nil
	}

	details.Mode = rec.Mode
	details.Summary = rec.Summary
	details.FallbackReason = rec.FallbackReason

	conclusion := "failure"
	title := "Build failed"
	switch rec.Status {
	case graph.StatusSucceeded:
		conclusion = "success"
		title = "Build succeeded"
	case graph.StatusCancelled:
		conclusion = "cancelled"
		title = "Build cancelled"
	}

	if _, err := r.gh.UpdateCheckRun(ctx, item.Owner, item.Repo, cr.ID, CheckRun{
		Name:       r.cfg.CheckName,
		HeadSHA:    item.SHA,
		Status:     "completed",
		Conclusion: conclusion,
		Output:     formatCheckOutput(title, details, rec),
	}); err != nil {
		return r.cfg.RequeueInterval, fmt.Errorf("updating check run %d: %w", cr.ID, err)
	}
	if item.PRNumber > 0 {
		prKey := fmt.Sprintf("%s/%s#%d", item.Owner, item.Repo, item.PRNumber)
		r.mu.Lock()
		if cur, ok := r.prActive[prKey]; ok && cur.graphID == details.GraphID {
			delete(r.prActive, prKey)
		}
		r.mu.Unlock()
	}
	return 0, nil
}

func formatCheckOutput(title string, details BuildDetails, rec *graph.GraphRecord) *CheckRunOutput {
	var sb strings.Builder
	fmt.Fprintf(&sb, "- **Graph ID:** `%s`\n", details.GraphID)
	fmt.Fprintf(&sb, "- **Mode:** `%s` (analysis cache hit: `%t`)\n", details.Mode, details.CacheHit)
	if details.StructureKey != "" {
		fmt.Fprintf(&sb, "- **Structure key:** `%s`\n", details.StructureKey[:min(16, len(details.StructureKey))])
	}
	if rec != nil {
		fmt.Fprintf(&sb, "- **Nodes:** total=%d succeeded=%d cached=%d failed=%d skipped=%d\n",
			rec.Summary.Total, rec.Summary.Succeeded, rec.Summary.Cached, rec.Summary.Failed, rec.Summary.Skipped)
		if rec.FallbackReason != "" {
			fmt.Fprintf(&sb, "- **Fallback reason:** %s\n", rec.FallbackReason)
		}
		if rec.Error != "" {
			fmt.Fprintf(&sb, "- **Error:** `%s`\n", rec.Error)
		}
		var failedIDs []string
		for id, ns := range rec.Nodes {
			if ns.State == graph.NodeFailed {
				failedIDs = append(failedIDs, id)
			}
		}
		slices.Sort(failedIDs)
		for _, id := range failedIDs {
			ns := rec.Nodes[id]
			fmt.Fprintf(&sb, "  - Failed node `%s`: %s\n", id, ns.Error)
		}
	}

	b, _ := json.Marshal(details)
	safeJSON := strings.ReplaceAll(string(b), "-->", `--\u003e`)
	text := fmt.Sprintf("%s%s%s", detailsMarkerStart, safeJSON, detailsMarkerEnd)
	return &CheckRunOutput{
		Title:   title,
		Summary: sb.String(),
		Text:    text,
	}
}

func parseBuildDetails(out *CheckRunOutput) (BuildDetails, bool) {
	if out == nil || out.Text == "" {
		return BuildDetails{}, false
	}
	_, rest, ok := strings.Cut(out.Text, detailsMarkerStart)
	if !ok {
		return BuildDetails{}, false
	}
	raw, _, ok := strings.Cut(rest, detailsMarkerEnd)
	if !ok {
		return BuildDetails{}, false
	}
	var d BuildDetails
	if err := json.Unmarshal([]byte(raw), &d); err != nil {
		return BuildDetails{}, false
	}
	return d, true
}
