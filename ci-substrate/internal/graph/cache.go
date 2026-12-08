package graph

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"maps"
	"slices"
	"strings"
	"time"
)

// AnalysisKeyInput identifies the inputs to a Bazel aquery analysis pass so
// the compiled Option 1 DAG (or Option 2 fallback decision) can be cached
// across builds with the same source tree and build flags.
//
// See ci-substrate/ANALYSIS_CACHE.md for the cross-commit caching plan
// (replacing raw git commit SHAs in SourceKey with a build-definition +
// path-manifest structure_key, warm bazel-driver Skyframe pools, and
// per-package subgraph caching).
type AnalysisKeyInput struct {
	// SourceKey is the git commit/tree hash, source_root_digest hash, or a
	// cross-commit build-definition structure_key (see ANALYSIS_CACHE.md).
	SourceKey    string   `json:"source_key"`
	BazelVersion string   `json:"bazel_version,omitempty"`
	Targets      []string `json:"targets"`
	Flags        []string `json:"flags,omitempty"`
}

// AnalysisCacheKey returns the canonical SHA-256 hex cache key for in.
// Targets and flags are sorted and length-prefixed so distinct inputs never
// collide.
func AnalysisCacheKey(in AnalysisKeyInput) (string, error) {
	src := strings.TrimSpace(in.SourceKey)
	if src == "" {
		return "", errors.New("source_key (git hash or source_root_digest) is required")
	}
	var targets []string
	for _, t := range in.Targets {
		if t = strings.TrimSpace(t); t != "" {
			targets = append(targets, t)
		}
	}
	if len(targets) == 0 {
		return "", errors.New("at least one target is required for analysis cache key")
	}
	slices.Sort(targets)
	targets = slices.Compact(targets)

	flags := make([]string, 0, len(in.Flags))
	for _, f := range in.Flags {
		if f = strings.TrimSpace(f); f != "" {
			flags = append(flags, f)
		}
	}
	slices.Sort(flags)

	h := sha256.New()
	writeField := func(s string) {
		var lenBuf [8]byte
		binary.BigEndian.PutUint64(lenBuf[:], uint64(len(s)))
		_, _ = h.Write(lenBuf[:])
		_, _ = h.Write([]byte(s))
	}
	writeSlice := func(xs []string) {
		var lenBuf [8]byte
		binary.BigEndian.PutUint64(lenBuf[:], uint64(len(xs)))
		_, _ = h.Write(lenBuf[:])
		for _, x := range xs {
			writeField(x)
		}
	}

	writeField("ci-substrate/analysis-cache/v1")
	writeField(src)
	writeField(strings.TrimSpace(in.BazelVersion))
	writeSlice(targets)
	writeSlice(flags)
	return hex.EncodeToString(h.Sum(nil)), nil
}

// CachedAnalysis is a persisted compilation result of a Bazel aquery pass,
// stored under GET/PUT /graphs/cache/{key} per tenant instance.
type CachedAnalysis struct {
	Key             string     `json:"key,omitempty"`
	Instance        string     `json:"instance,omitempty"`
	SourceKey       string     `json:"source_key,omitempty"`
	BazelVersion    string     `json:"bazel_version,omitempty"`
	Targets         []string   `json:"targets,omitempty"`
	Flags           []string   `json:"flags,omitempty"`
	Supported       bool       `json:"supported"`
	Nodes           []NodeSpec `json:"nodes,omitempty"`
	FallbackReasons []string   `json:"fallback_reasons,omitempty"`
	CachedAt        time.Time  `json:"cached_at,omitempty"`
}

// CachedAnalysisFromResult constructs a CachedAnalysis from a CompileResult
// and its AnalysisKeyInput.
func CachedAnalysisFromResult(key string, in AnalysisKeyInput, res *CompileResult) *CachedAnalysis {
	ca := &CachedAnalysis{
		Key:          key,
		SourceKey:    in.SourceKey,
		BazelVersion: in.BazelVersion,
		Targets:      slices.Clone(in.Targets),
		Flags:        slices.Clone(in.Flags),
		Supported:    res.Supported,
		CachedAt:     time.Now().UTC(),
	}
	if res.Supported && res.Graph != nil {
		ca.Nodes = cloneSpec(res.Graph).Nodes
	} else {
		ca.FallbackReasons = slices.Clone(res.FallbackReasons)
	}
	return ca
}

// ToGraphSpec turns a CachedAnalysis hit directly into an executable GraphSpec
// (Option 1 static DAG or Option 2 fallback) without re-running bazel aquery.
func (c *CachedAnalysis) ToGraphSpec(opts CompileOptions, fallback FallbackSpec) (*GraphSpec, error) {
	if c == nil {
		return nil, errors.New("cached analysis is nil")
	}
	if c.Supported {
		spec := &GraphSpec{
			GraphID:          opts.GraphID,
			Instance:         opts.Instance,
			SourceRootDigest: opts.SourceRootDigest,
			BuildMetadata:    maps.Clone(opts.BuildMetadata),
			Nodes:            cloneSpec(&GraphSpec{Nodes: c.Nodes}).Nodes,
		}
		if err := validateSpec(spec); err != nil {
			return nil, err
		}
		return spec, nil
	}
	fb := fallback
	fb.Reason = strings.Join(c.FallbackReasons, "; ")
	spec := &GraphSpec{
		GraphID:          opts.GraphID,
		Instance:         opts.Instance,
		SourceRootDigest: opts.SourceRootDigest,
		BuildMetadata:    maps.Clone(opts.BuildMetadata),
		Fallback:         &fb,
	}
	if err := validateSpec(spec); err != nil {
		return nil, err
	}
	return spec, nil
}
