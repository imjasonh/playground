// Command rbe-graph compiles a Bazel `aquery --output=proto` action graph (or
// loads a GraphSpec JSON file) and submits it to cas's /graphs HTTP API. When
// the aquery dump contains dynamic Bazel features such as TreeArtifacts or
// input discovery, rbe-graph automatically falls back to submitting an Option 2
// warm bazel-driver RBE action (ci-substrate/env=bazel-driver).
//
// When -use-cache is enabled with -git-hash, -git-dir (for cross-commit
// structure_key), or -source-hash and -targets, rbe-graph checks cas's
// analysis cache (GET /graphs/cache/{key}) first so warm builds skip Bazel
// analysis completely, and populates the cache on miss.
// See ci-substrate/docs/analysis-cache.md for details.
package main

import (
	"bytes"
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"log/slog"
	"net/http"
	"os"
	"strings"
	"time"

	"github.com/imjasonh/playground/ci-substrate/internal/graph"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
)

func main() {
	httpAddr := flag.String("http-addr", "http://127.0.0.1:18981", "cas HTTP API base URL")
	instance := flag.String("instance", "tenant-a", "REAPI instance name")
	token := flag.String("token", "tok-a", "tenant token")
	graphFile := flag.String("graph", "", "path to a GraphSpec JSON file")
	aqueryFile := flag.String("aquery", "", "path to a Bazel `aquery --output=proto` file")
	sourceHash := flag.String("source-hash", "", "optional source_root_digest SHA-256 hash")
	sourceSize := flag.Int64("source-size", 0, "optional source_root_digest byte size")
	gitHash := flag.String("git-hash", "", "git commit/tree hash for analysis cache key (defaults to -git-dir structure key or -source-hash)")
	gitDir := flag.String("git-dir", "", "optional git repository directory to compute a cross-commit build-definition structure_key")
	gitRev := flag.String("git-rev", "HEAD", "git revision to inspect when -git-dir is set")
	bazelVersion := flag.String("bazel-version", "", "Bazel version included in analysis cache key")
	targetsFlag := flag.String("targets", "", "comma-separated Bazel target patterns for analysis cache key")
	flagsFlag := flag.String("flags", "", "comma-separated Bazel build flags for analysis cache key")
	useCache := flag.Bool("use-cache", false, "look up / populate cas's /graphs/cache/{key} analysis cache")
	fallbackEnv := flag.String("fallback-env", "bazel-driver", "Substrate env tag for Option 2 fallback")
	fallbackCmd := flag.String("fallback-cmd", "bazel test //...", "bash command for Option 2 fallback")
	metadataFlag := flag.String("metadata", "", "comma-separated build metadata key=value pairs")
	wait := flag.Bool("wait", false, "poll GET /graphs/{id} until completion")
	pollInterval := flag.Duration("poll-interval", time.Second, "poll interval when -wait is set")
	flag.Parse()

	if *graphFile != "" && *aqueryFile != "" {
		slog.Error("specify at most one of -graph or -aquery")
		os.Exit(2)
	}
	if *graphFile == "" && *aqueryFile == "" && !*useCache {
		slog.Error("specify -graph, -aquery, or -use-cache")
		os.Exit(2)
	}

	ctx := context.Background()
	meta := parseKV(*metadataFlag)
	var srcRoot *graph.DigestRef
	if *sourceHash != "" {
		srcRoot = &graph.DigestRef{Hash: *sourceHash, SizeBytes: *sourceSize}
	}
	fb := graph.FallbackSpec{
		Arguments: []string{"bash", "-c", *fallbackCmd},
	}
	if *fallbackEnv != "" {
		fb.Platform = map[string]string{"ci-substrate/env": *fallbackEnv}
	}
	compileOpts := graph.CompileOptions{
		Instance:         *instance,
		SourceRootDigest: srcRoot,
		BuildMetadata:    meta,
	}

	var spec *graph.GraphSpec
	if *graphFile != "" {
		b, err := os.ReadFile(*graphFile)
		if err != nil {
			slog.Error("reading graph file", "err", err)
			os.Exit(1)
		}
		var s graph.GraphSpec
		if err := json.Unmarshal(b, &s); err != nil {
			slog.Error("parsing graph JSON", "err", err)
			os.Exit(1)
		}
		if s.Instance == "" {
			s.Instance = *instance
		}
		spec = &s
	} else {
		var (
			cacheKey string
			keyInput graph.AnalysisKeyInput
		)
		if *useCache {
			srcKey := *gitHash
			if srcKey == "" && *gitDir != "" {
				var err error
				srcKey, err = graph.StructureKeyFromGitDir(ctx, *gitDir, *gitRev, graph.StructureKeyOptions{})
				if err != nil {
					slog.Error("computing cross-commit structure key", "git_dir", *gitDir, "rev", *gitRev, "err", err)
					os.Exit(1)
				}
				slog.Info("computed cross-commit structure key", "structure_key", srcKey)
			}
			if srcKey == "" {
				srcKey = *sourceHash
			}
			keyInput = graph.AnalysisKeyInput{
				SourceKey:    srcKey,
				BazelVersion: *bazelVersion,
				Targets:      splitCSV(*targetsFlag),
				Flags:        splitCSV(*flagsFlag),
			}
			var err error
			cacheKey, err = graph.AnalysisCacheKey(keyInput)
			if err != nil {
				slog.Error("computing analysis cache key", "err", err)
				os.Exit(2)
			}
			if cached, hit, err := getAnalysisCache(ctx, *httpAddr, *token, *instance, cacheKey); err != nil {
				slog.Warn("analysis cache lookup failed; continuing without cache", "key", cacheKey, "err", err)
			} else if hit {
				slog.Info("analysis cache hit; skipping bazel aquery", "key", cacheKey, "supported", cached.Supported)
				spec, err = cached.ToGraphSpec(compileOpts, fb)
				if err != nil {
					slog.Error("materializing cached analysis", "err", err)
					os.Exit(1)
				}
			}
		}

		if spec == nil {
			if *aqueryFile == "" {
				slog.Error("analysis cache miss and no -aquery file provided", "key", cacheKey)
				os.Exit(1)
			}
			b, err := os.ReadFile(*aqueryFile)
			if err != nil {
				slog.Error("reading aquery file", "err", err)
				os.Exit(1)
			}
			var res *graph.CompileResult
			spec, res, err = graph.CompileAqueryOrFallback(b, compileOpts, fb)
			if err != nil {
				slog.Error("compiling aquery", "err", err)
				os.Exit(1)
			}
			if res.Supported {
				slog.Info("compiled aquery to native DAG (Option 1)", "nodes", len(spec.Nodes))
			} else {
				slog.Warn("falling back to bazel-driver (Option 2)", "reasons", res.FallbackReasons)
			}
			if *useCache && cacheKey != "" {
				entry := graph.CachedAnalysisFromResult(cacheKey, keyInput, res)
				if err := putAnalysisCache(ctx, *httpAddr, *token, *instance, cacheKey, entry); err != nil {
					slog.Warn("storing analysis cache entry failed", "key", cacheKey, "err", err)
				} else {
					slog.Info("populated analysis cache", "key", cacheKey)
				}
			}
		}
	}

	rec, err := submit(ctx, *httpAddr, *token, spec)
	if err != nil {
		slog.Error("submitting graph", "err", err)
		os.Exit(1)
	}
	slog.Info("graph submitted", "graph_id", rec.GraphID, "mode", rec.Mode, "status", rec.Status)

	if *wait {
		rec, err = pollUntilDone(ctx, *httpAddr, *token, rec.Instance, rec.GraphID, *pollInterval)
		if err != nil {
			slog.Error("waiting for graph", "err", err)
			os.Exit(1)
		}
		enc := json.NewEncoder(os.Stdout)
		enc.SetIndent("", "  ")
		_ = enc.Encode(rec)
		if rec.Status != graph.StatusSucceeded {
			os.Exit(1)
		}
		return
	}
	enc := json.NewEncoder(os.Stdout)
	enc.SetIndent("", "  ")
	_ = enc.Encode(rec)
}

func splitCSV(raw string) []string {
	if strings.TrimSpace(raw) == "" {
		return nil
	}
	var out []string
	for _, s := range strings.Split(raw, ",") {
		if s = strings.TrimSpace(s); s != "" {
			out = append(out, s)
		}
	}
	return out
}

func parseKV(raw string) map[string]string {
	if strings.TrimSpace(raw) == "" {
		return nil
	}
	out := map[string]string{}
	for _, entry := range strings.Split(raw, ",") {
		k, v, ok := strings.Cut(strings.TrimSpace(entry), "=")
		if ok && k != "" {
			out[k] = v
		}
	}
	return out
}

func getAnalysisCache(ctx context.Context, baseURL, token, instance, key string) (*graph.CachedAnalysis, bool, error) {
	url := fmt.Sprintf("%s/graphs/cache/%s?instance=%s", strings.TrimRight(baseURL, "/"), key, instance)
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, url, nil)
	if err != nil {
		return nil, false, err
	}
	req.Header.Set(tenant.MetadataKey, token)
	client := &http.Client{Timeout: 15 * time.Second}
	resp, err := client.Do(req)
	if err != nil {
		return nil, false, err
	}
	defer resp.Body.Close()
	if resp.StatusCode == http.StatusNotFound {
		return nil, false, nil
	}
	b, err := io.ReadAll(io.LimitReader(resp.Body, 16<<20))
	if err != nil {
		return nil, false, err
	}
	if resp.StatusCode != http.StatusOK {
		return nil, false, fmt.Errorf("GET %s: HTTP %d: %s", url, resp.StatusCode, strings.TrimSpace(string(b)))
	}
	var ca graph.CachedAnalysis
	if err := json.Unmarshal(b, &ca); err != nil {
		return nil, false, err
	}
	return &ca, true, nil
}

func putAnalysisCache(ctx context.Context, baseURL, token, instance, key string, entry *graph.CachedAnalysis) error {
	body, err := json.Marshal(entry)
	if err != nil {
		return err
	}
	url := fmt.Sprintf("%s/graphs/cache/%s?instance=%s", strings.TrimRight(baseURL, "/"), key, instance)
	req, err := http.NewRequestWithContext(ctx, http.MethodPut, url, bytes.NewReader(body))
	if err != nil {
		return err
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set(tenant.MetadataKey, token)
	client := &http.Client{Timeout: 30 * time.Second}
	resp, err := client.Do(req)
	if err != nil {
		return err
	}
	defer resp.Body.Close()
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		b, _ := io.ReadAll(io.LimitReader(resp.Body, 4096))
		return fmt.Errorf("PUT %s: HTTP %d: %s", url, resp.StatusCode, strings.TrimSpace(string(b)))
	}
	return nil
}

func submit(ctx context.Context, baseURL, token string, spec *graph.GraphSpec) (*graph.GraphRecord, error) {
	body, err := json.Marshal(spec)
	if err != nil {
		return nil, err
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, strings.TrimRight(baseURL, "/")+"/graphs", bytes.NewReader(body))
	if err != nil {
		return nil, err
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set(tenant.MetadataKey, token)

	client := &http.Client{Timeout: 30 * time.Second}
	resp, err := client.Do(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	respBody, err := io.ReadAll(io.LimitReader(resp.Body, 4<<20))
	if err != nil {
		return nil, err
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return nil, fmt.Errorf("HTTP %d: %s", resp.StatusCode, strings.TrimSpace(string(respBody)))
	}
	var rec graph.GraphRecord
	if err := json.Unmarshal(respBody, &rec); err != nil {
		return nil, err
	}
	return &rec, nil
}

func pollUntilDone(ctx context.Context, baseURL, token, instance, graphID string, interval time.Duration) (*graph.GraphRecord, error) {
	client := &http.Client{Timeout: 15 * time.Second}
	url := fmt.Sprintf("%s/graphs/%s?instance=%s", strings.TrimRight(baseURL, "/"), graphID, instance)
	tick := time.NewTicker(interval)
	defer tick.Stop()
	for {
		req, err := http.NewRequestWithContext(ctx, http.MethodGet, url, nil)
		if err != nil {
			return nil, err
		}
		req.Header.Set(tenant.MetadataKey, token)
		resp, err := client.Do(req)
		if err != nil {
			return nil, err
		}
		b, err := io.ReadAll(io.LimitReader(resp.Body, 4<<20))
		_ = resp.Body.Close()
		if err != nil {
			return nil, err
		}
		if resp.StatusCode != http.StatusOK {
			return nil, fmt.Errorf("GET %s: HTTP %d: %s", url, resp.StatusCode, strings.TrimSpace(string(b)))
		}
		var rec graph.GraphRecord
		if err := json.Unmarshal(b, &rec); err != nil {
			return nil, err
		}
		if rec.Status != graph.StatusRunning {
			return &rec, nil
		}
		select {
		case <-ctx.Done():
			return nil, ctx.Err()
		case <-tick.C:
		}
	}
}
