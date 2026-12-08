// Package graph executes build DAGs directly inside ci-substrate's cas
// control plane (Option 1: short-lived Bazel aquery -> in-cluster DAG
// execution with zero Bazel client running during execution) and supports
// automatic fallback (Option 2: fire-and-forget warm bazel-driver RBE action)
// when an action graph relies on dynamic Bazel features such as TreeArtifacts
// or discovered inputs.
package graph

import (
	"errors"
	"fmt"
	"maps"
	"path"
	"slices"
	"strings"
	"time"

	repb "github.com/bazelbuild/remote-apis/build/bazel/remote/execution/v2"

	"github.com/imjasonh/playground/ci-substrate/internal/digest"
)

// EventTypeGraphFinished is the CloudEvents 1.0 type emitted when a DAG or
// fallback build completes.
const EventTypeGraphFinished = "dev.ci-substrate.graph.finished"

// Mode records whether a GraphRecord ran as a native in-cluster DAG (Option 1)
// or via the Bazel driver fallback action (Option 2).
type Mode string

const (
	ModeDAG      Mode = "dag"
	ModeFallback Mode = "fallback"
)

// Status is the lifecycle state of a GraphRecord.
type Status string

const (
	StatusRunning   Status = "running"
	StatusSucceeded Status = "succeeded"
	StatusFailed    Status = "failed"
	StatusCancelled Status = "cancelled"
)

// NodeKind selects how a DAG node executes.
type NodeKind string

const (
	// NodeKindSpawn executes an RBE Action via exec.Scheduler.
	NodeKindSpawn NodeKind = "spawn"
	// NodeKindFileWrite materializes literal file bytes directly into CAS.
	NodeKindFileWrite NodeKind = "file_write"
	// NodeKindSymlink materializes a symlink entry directly into downstream Merkle trees.
	NodeKindSymlink NodeKind = "symlink"
)

// NodeState is the lifecycle state of one node in a GraphRecord.
type NodeState string

const (
	NodePending   NodeState = "pending"
	NodeRunning   NodeState = "running"
	NodeSucceeded NodeState = "succeeded"
	NodeFailed    NodeState = "failed"
	NodeSkipped   NodeState = "skipped"
	NodeCancelled NodeState = "cancelled"
)

// DigestRef is the JSON representation of an REAPI Digest.
type DigestRef struct {
	Hash      string `json:"hash"`
	SizeBytes int64  `json:"size_bytes"`
}

func (d *DigestRef) toProto() *repb.Digest {
	if d == nil {
		return nil
	}
	return &repb.Digest{Hash: d.Hash, SizeBytes: d.SizeBytes}
}

func digestRefFromProto(d *repb.Digest) *DigestRef {
	if d == nil {
		return nil
	}
	return &DigestRef{Hash: d.GetHash(), SizeBytes: d.GetSizeBytes()}
}

// InputRef binds one file or directory into a spawn node's input Merkle tree.
type InputRef struct {
	// Path is the relative destination path inside the action's exec root.
	Path string `json:"path"`
	// FromSource resolves Path from GraphSpec.SourceRootDigest.
	FromSource bool `json:"from_source,omitempty"`
	// FromNode splices an output produced by another DAG node.
	FromNode string `json:"from_node,omitempty"`
	// OutputPath names which output of FromNode to splice (defaults to Path).
	OutputPath string `json:"output_path,omitempty"`
	// Digest binds an explicit CAS blob directly at Path.
	Digest *DigestRef `json:"digest,omitempty"`
	// Executable marks an explicit Digest input as executable.
	Executable bool `json:"executable,omitempty"`
}

// NodeSpec defines one vertex in a GraphSpec.
type NodeSpec struct {
	ID          string   `json:"id"`
	Kind        NodeKind `json:"kind,omitempty"` // defaults to NodeKindSpawn
	Mnemonic    string   `json:"mnemonic,omitempty"`
	TargetLabel string   `json:"target_label,omitempty"`
	DependsOn   []string `json:"depends_on,omitempty"`

	// Spawn fields (Kind == NodeKindSpawn):
	Arguments      []string          `json:"arguments,omitempty"`
	Env            map[string]string `json:"env,omitempty"`
	Platform       map[string]string `json:"platform,omitempty"`
	Inputs         []InputRef        `json:"inputs,omitempty"`
	OutputPaths    []string          `json:"output_paths,omitempty"`
	DoNotCache     bool              `json:"do_not_cache,omitempty"`
	TimeoutSeconds int64             `json:"timeout_seconds,omitempty"`
	Priority       int32             `json:"priority,omitempty"`

	// FileWrite fields (Kind == NodeKindFileWrite):
	FileContent string `json:"file_content,omitempty"`
	Executable  bool   `json:"executable,omitempty"`

	// Symlink fields (Kind == NodeKindSymlink):
	SymlinkTarget string `json:"symlink_target,omitempty"`
}

// FallbackSpec defines an Option 2 fire-and-forget Bazel driver RBE action
// executed on a dedicated platform pool (e.g. ci-substrate/env=bazel-driver)
// when a Bazel build cannot be compiled into a static DAG.
type FallbackSpec struct {
	Reason         string            `json:"reason,omitempty"`
	Arguments      []string          `json:"arguments"`
	Env            map[string]string `json:"env,omitempty"`
	Platform       map[string]string `json:"platform,omitempty"`
	OutputPaths    []string          `json:"output_paths,omitempty"`
	TimeoutSeconds int64             `json:"timeout_seconds,omitempty"`
	Priority       int32             `json:"priority,omitempty"`
}

// GraphSpec is the submission payload for POST /graphs or Engine.Submit.
type GraphSpec struct {
	GraphID          string            `json:"graph_id,omitempty"`
	Instance         string            `json:"instance"`
	SourceRootDigest *DigestRef        `json:"source_root_digest,omitempty"`
	BuildMetadata    map[string]string `json:"build_metadata,omitempty"`
	Nodes            []NodeSpec        `json:"nodes,omitempty"`
	Fallback         *FallbackSpec     `json:"fallback,omitempty"`
}

// ArtifactStatus records one materialized output produced by a node.
type ArtifactStatus struct {
	Digest        *DigestRef `json:"digest,omitempty"`
	DirectoryRoot *DigestRef `json:"directory_root,omitempty"`
	TreeDigest    *DigestRef `json:"tree_digest,omitempty"`
	SymlinkTarget string     `json:"symlink_target,omitempty"`
	Executable    bool       `json:"executable,omitempty"`
}

// NodeStatus is the observed state of one node in a GraphRecord.
type NodeStatus struct {
	ID            string                    `json:"id"`
	Kind          NodeKind                  `json:"kind"`
	Mnemonic      string                    `json:"mnemonic,omitempty"`
	TargetLabel   string                    `json:"target_label,omitempty"`
	State         NodeState                 `json:"state"`
	Cached        bool                      `json:"cached,omitempty"`
	ExitCode      *int32                    `json:"exit_code,omitempty"`
	OperationName string                    `json:"operation_name,omitempty"`
	StdoutDigest  *DigestRef                `json:"stdout_digest,omitempty"`
	StderrDigest  *DigestRef                `json:"stderr_digest,omitempty"`
	Outputs       map[string]ArtifactStatus `json:"outputs,omitempty"`
	Error         string                    `json:"error,omitempty"`
	StartedAt     *time.Time                `json:"started_at,omitempty"`
	FinishedAt    *time.Time                `json:"finished_at,omitempty"`
}

// GraphSummary aggregates node states for quick inspection in Check Runs and
// completion CloudEvents.
type GraphSummary struct {
	Total     int `json:"total"`
	Succeeded int `json:"succeeded"`
	Cached    int `json:"cached"`
	Failed    int `json:"failed"`
	Skipped   int `json:"skipped"`
	Cancelled int `json:"cancelled"`
}

// GraphRecord is the persisted summary of a DAG or fallback execution.
type GraphRecord struct {
	GraphID           string                 `json:"graph_id"`
	Instance          string                 `json:"instance"`
	Mode              Mode                   `json:"mode"`
	Status            Status                 `json:"status"`
	FallbackReason    string                 `json:"fallback_reason,omitempty"`
	FallbackOperation string                 `json:"fallback_operation,omitempty"`
	FallbackExitCode  *int32                 `json:"fallback_exit_code,omitempty"`
	BuildMetadata     map[string]string      `json:"build_metadata,omitempty"`
	StartedAt         time.Time              `json:"started_at"`
	FinishedAt        *time.Time             `json:"finished_at,omitempty"`
	Error             string                 `json:"error,omitempty"`
	Summary           GraphSummary           `json:"summary"`
	Nodes             map[string]*NodeStatus `json:"nodes,omitempty"`
}

func (r *GraphRecord) clone() *GraphRecord {
	cp := *r
	cp.BuildMetadata = maps.Clone(r.BuildMetadata)
	if r.FinishedAt != nil {
		t := *r.FinishedAt
		cp.FinishedAt = &t
	}
	if r.FallbackExitCode != nil {
		c := *r.FallbackExitCode
		cp.FallbackExitCode = &c
	}
	if r.Nodes != nil {
		cp.Nodes = make(map[string]*NodeStatus, len(r.Nodes))
		for k, v := range r.Nodes {
			ncp := *v
			if v.ExitCode != nil {
				c := *v.ExitCode
				ncp.ExitCode = &c
			}
			if v.StartedAt != nil {
				t := *v.StartedAt
				ncp.StartedAt = &t
			}
			if v.FinishedAt != nil {
				t := *v.FinishedAt
				ncp.FinishedAt = &t
			}
			ncp.Outputs = maps.Clone(v.Outputs)
			cp.Nodes[k] = &ncp
		}
	}
	return &cp
}

func validateID(id string) error {
	if id == "" || len(id) > 128 {
		return errors.New("invalid graph id")
	}
	for _, c := range id {
		isAlphaNum := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
		if !isAlphaNum && c != '-' && c != '_' && c != '.' {
			return errors.New("invalid graph id")
		}
	}
	if id == "." || id == ".." || strings.Contains(id, "..") {
		return errors.New("invalid graph id")
	}
	return nil
}

func cleanRelPath(p string) (string, error) {
	if p == "" {
		return "", errors.New("empty path")
	}
	if strings.HasPrefix(p, "/") {
		return "", fmt.Errorf("absolute path %q not allowed", p)
	}
	c := path.Clean(p)
	if c == "." || c == ".." || strings.HasPrefix(c, "../") {
		return "", fmt.Errorf("path %q escapes exec root", p)
	}
	return c, nil
}

// validateSpec validates a GraphSpec (either Option 1 DAG or Option 2 fallback)
// and checks for missing dependencies, path traversal, and cycles.
func validateSpec(spec *GraphSpec) error {
	if spec == nil {
		return errors.New("graph spec is required")
	}
	if spec.GraphID != "" {
		if err := validateID(spec.GraphID); err != nil {
			return err
		}
	}
	if spec.SourceRootDigest != nil {
		if err := digest.Validate(spec.SourceRootDigest.toProto()); err != nil {
			return fmt.Errorf("source_root_digest: %w", err)
		}
	}
	if len(spec.Nodes) == 0 {
		if spec.Fallback == nil {
			return errors.New("graph must contain at least one node or a fallback spec")
		}
		if len(spec.Fallback.Arguments) == 0 {
			return errors.New("fallback.arguments is required")
		}
		for _, out := range spec.Fallback.OutputPaths {
			if _, err := cleanRelPath(out); err != nil {
				return fmt.Errorf("fallback output_paths: %w", err)
			}
		}
		return nil
	}

	byID := make(map[string]*NodeSpec, len(spec.Nodes))
	for i := range spec.Nodes {
		n := &spec.Nodes[i]
		if n.ID == "" {
			return fmt.Errorf("node[%d]: id is required", i)
		}
		if _, dup := byID[n.ID]; dup {
			return fmt.Errorf("duplicate node id %q", n.ID)
		}
		byID[n.ID] = n

		kind := n.Kind
		if kind == "" {
			kind = NodeKindSpawn
		}
		switch kind {
		case NodeKindSpawn:
			if len(n.Arguments) == 0 {
				return fmt.Errorf("node %q: spawn requires arguments", n.ID)
			}
		case NodeKindFileWrite:
			if len(n.OutputPaths) != 1 {
				return fmt.Errorf("node %q: file_write requires exactly one output_path", n.ID)
			}
		case NodeKindSymlink:
			if len(n.OutputPaths) != 1 || n.SymlinkTarget == "" {
				return fmt.Errorf("node %q: symlink requires one output_path and symlink_target", n.ID)
			}
		default:
			return fmt.Errorf("node %q: unknown kind %q", n.ID, kind)
		}

		for _, out := range n.OutputPaths {
			if _, err := cleanRelPath(out); err != nil {
				return fmt.Errorf("node %q output %q: %w", n.ID, out, err)
			}
		}
		for _, in := range n.Inputs {
			if _, err := cleanRelPath(in.Path); err != nil {
				return fmt.Errorf("node %q input %q: %w", n.ID, in.Path, err)
			}
			sources := 0
			if in.FromSource {
				sources++
			}
			if in.FromNode != "" {
				sources++
			}
			if in.Digest != nil {
				sources++
				if err := digest.Validate(in.Digest.toProto()); err != nil {
					return fmt.Errorf("node %q input %q digest: %w", n.ID, in.Path, err)
				}
			}
			if sources != 1 {
				return fmt.Errorf("node %q input %q must set exactly one of from_source, from_node, or digest", n.ID, in.Path)
			}
			if in.FromSource && spec.SourceRootDigest == nil {
				return fmt.Errorf("node %q input %q uses from_source without source_root_digest", n.ID, in.Path)
			}
		}
	}

	// Verify dependency references and check for cycles using Kahn's algorithm.
	inDeg := make(map[string]int, len(spec.Nodes))
	dependents := make(map[string][]string, len(spec.Nodes))
	for i := range spec.Nodes {
		n := &spec.Nodes[i]
		deps := make(map[string]bool)
		for _, dep := range n.DependsOn {
			if _, ok := byID[dep]; !ok {
				return fmt.Errorf("node %q depends on unknown node %q", n.ID, dep)
			}
			deps[dep] = true
		}
		for _, in := range n.Inputs {
			if in.FromNode == "" {
				continue
			}
			if _, ok := byID[in.FromNode]; !ok {
				return fmt.Errorf("node %q input %q references unknown node %q", n.ID, in.Path, in.FromNode)
			}
			deps[in.FromNode] = true
		}
		depList := make([]string, 0, len(deps))
		for d := range deps {
			depList = append(depList, d)
		}
		slices.Sort(depList)
		inDeg[n.ID] = len(depList)
		for _, d := range depList {
			dependents[d] = append(dependents[d], n.ID)
		}
	}

	var queue []string
	for id, deg := range inDeg {
		if deg == 0 {
			queue = append(queue, id)
		}
	}
	visited := 0
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		visited++
		for _, next := range dependents[cur] {
			inDeg[next]--
			if inDeg[next] == 0 {
				queue = append(queue, next)
			}
		}
	}
	if visited != len(spec.Nodes) {
		return errors.New("graph contains a dependency cycle")
	}
	return nil
}
