package graph

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"os/exec"
	"path"
	"slices"
	"strings"
)

// TreeEntry describes one file blob in a git tree (e.g. from `git ls-tree -r`
// or the GitHub Git Trees API).
type TreeEntry struct {
	Path    string `json:"path"`
	BlobOID string `json:"blob_oid"`
}

// StructureKeyOptions customizes which files' contents are included in a
// cross-commit build-definition structure key.
type StructureKeyOptions struct {
	// IncludePaths adds specific repo-relative file paths whose blob OIDs must
	// be hashed into the structure key (for example, files discovered via
	// `bazel query 'buildfiles(deps(...))'` or custom files read by repo rules).
	IncludePaths map[string]bool
}

// IsBuildDefinitionFile reports whether a repo-relative path can affect Bazel's
// loading or analysis phase (BUILD files, Starlark .bzl files, MODULE/WORKSPACE
// config, .bazelrc/.bazelversion, and common dependency manifests read by
// module extensions).
func IsBuildDefinitionFile(p string) bool {
	p = strings.TrimPrefix(path.Clean(p), "./")
	if p == "" || p == "." {
		return false
	}
	base := path.Base(p)
	switch base {
	case "BUILD", "BUILD.bazel",
		"MODULE.bazel", "MODULE.bazel.lock",
		"WORKSPACE", "WORKSPACE.bazel", "WORKSPACE.bzlmod",
		".bazelrc", ".bazelversion", ".bazelignore",
		"go.mod", "go.sum",
		"Cargo.toml", "Cargo.lock",
		"package.json", "pnpm-lock.yaml", "yarn.lock", "package-lock.json",
		"pyproject.toml", "poetry.lock", "uv.lock":
		return true
	}
	if strings.HasSuffix(base, ".bzl") {
		return true
	}
	if strings.HasPrefix(base, "requirements") && strings.HasSuffix(base, ".txt") {
		return true
	}
	return false
}

// StructureKeyFromTree computes a cross-commit SHA-256 key over a git tree's
// build structure:
//  1. Content hashes (BlobOID) of all build-definition and manifest files (plus
//     any paths listed in opts.IncludePaths).
//  2. The sorted list of all file paths in the tree (paths only, no blob OIDs),
//     which captures file additions, deletions, and renames that can affect
//     Bazel glob() expressions while ignoring edits to existing source files.
//
// Passing this key as AnalysisKeyInput.SourceKey allows pure source-file edits
// to hit GET /graphs/cache/{key} across commits without re-running bazel aquery.
func StructureKeyFromTree(entries []TreeEntry, opts StructureKeyOptions) (string, error) {
	if len(entries) == 0 {
		return "", errors.New("tree has no entries")
	}

	type defEntry struct {
		path string
		oid  string
	}
	defs := make([]defEntry, 0)
	allPaths := make([]string, 0, len(entries))
	seen := make(map[string]struct{}, len(entries))

	for _, e := range entries {
		p := strings.TrimPrefix(path.Clean(strings.TrimSpace(e.Path)), "./")
		if p == "" || p == "." {
			continue
		}
		if _, dup := seen[p]; dup {
			continue
		}
		seen[p] = struct{}{}
		allPaths = append(allPaths, p)
		if IsBuildDefinitionFile(p) || opts.IncludePaths[p] {
			if strings.TrimSpace(e.BlobOID) == "" {
				return "", fmt.Errorf("missing blob_oid for build-definition file %q", p)
			}
			defs = append(defs, defEntry{path: p, oid: strings.TrimSpace(e.BlobOID)})
		}
	}
	if len(allPaths) == 0 {
		return "", errors.New("tree has no valid file paths")
	}

	slices.Sort(allPaths)
	slices.SortFunc(defs, func(a, b defEntry) int {
		return strings.Compare(a.path, b.path)
	})

	h := sha256.New()
	writeField := func(s string) {
		var lenBuf [8]byte
		binary.BigEndian.PutUint64(lenBuf[:], uint64(len(s)))
		_, _ = h.Write(lenBuf[:])
		_, _ = h.Write([]byte(s))
	}
	writeUint64 := func(n uint64) {
		var lenBuf [8]byte
		binary.BigEndian.PutUint64(lenBuf[:], n)
		_, _ = h.Write(lenBuf[:])
	}

	writeField("ci-substrate/structure-key/v1")
	writeUint64(uint64(len(defs)))
	for _, d := range defs {
		writeField(d.path)
		writeField(d.oid)
	}
	writeUint64(uint64(len(allPaths)))
	for _, p := range allPaths {
		writeField(p)
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

// ParseGitLsTree parses the output of `git ls-tree -r <rev>` into TreeEntries,
// keeping only blob objects.
func ParseGitLsTree(raw []byte) ([]TreeEntry, error) {
	var out []TreeEntry
	for _, line := range bytes.Split(raw, []byte("\n")) {
		line = bytes.TrimRight(line, "\r")
		if len(line) == 0 {
			continue
		}
		meta, filePath, ok := bytes.Cut(line, []byte("\t"))
		if !ok {
			return nil, fmt.Errorf("malformed git ls-tree line: %q", string(line))
		}
		fields := strings.Fields(string(meta))
		if len(fields) < 3 {
			return nil, fmt.Errorf("malformed git ls-tree metadata: %q", string(meta))
		}
		if fields[1] != "blob" {
			continue
		}
		out = append(out, TreeEntry{
			Path:    string(filePath),
			BlobOID: fields[2],
		})
	}
	return out, nil
}

// StructureKeyFromGitDir runs `git -C <repoDir> ls-tree -r <rev>` and returns
// its cross-commit StructureKeyFromTree hash.
func StructureKeyFromGitDir(ctx context.Context, repoDir, rev string, opts StructureKeyOptions) (string, error) {
	if strings.TrimSpace(rev) == "" {
		rev = "HEAD"
	}
	cmd := exec.CommandContext(ctx, "git", "-C", repoDir, "ls-tree", "-r", rev)
	out, err := cmd.Output()
	if err != nil {
		return "", fmt.Errorf("git ls-tree -r %s in %s: %w", rev, repoDir, err)
	}
	entries, err := ParseGitLsTree(out)
	if err != nil {
		return "", err
	}
	return StructureKeyFromTree(entries, opts)
}

// MergeCachedAnalyses combines multiple per-package/target CachedAnalysis
// subgraphs into one executable GraphSpec. If any subgraph requires Option 2
// fallback, the merged result falls back with all combined reasons. Otherwise,
// shared nodes (identical kind + outputs + command/content) are deduplicated
// and downstream DependsOn / InputRef.FromNode edges are remapped cleanly.
func MergeCachedAnalyses(analyses []*CachedAnalysis, opts CompileOptions, fallback FallbackSpec) (*GraphSpec, error) {
	if len(analyses) == 0 {
		return nil, errors.New("at least one cached analysis is required")
	}
	var fallbackReasons []string
	for _, a := range analyses {
		if a == nil {
			return nil, errors.New("cached analysis entry is nil")
		}
		if !a.Supported {
			if len(a.FallbackReasons) > 0 {
				fallbackReasons = append(fallbackReasons, a.FallbackReasons...)
			} else {
				fallbackReasons = append(fallbackReasons, "cached subgraph requires fallback")
			}
		}
	}
	if len(fallbackReasons) > 0 {
		slices.Sort(fallbackReasons)
		fallbackReasons = slices.Compact(fallbackReasons)
		fb := fallback
		fb.Reason = strings.Join(fallbackReasons, "; ")
		spec := &GraphSpec{
			GraphID:          opts.GraphID,
			Instance:         opts.Instance,
			SourceRootDigest: opts.SourceRootDigest,
			BuildMetadata:    opts.BuildMetadata,
			Fallback:         &fb,
		}
		if err := validateSpec(spec); err != nil {
			return nil, err
		}
		return spec, nil
	}

	// Deduplicate nodes across subgraphs by a canonical signature of their
	// outputs + kind + arguments/env/platform/inputs/content so shared
	// toolchains/libraries execute once in the merged DAG.
	sigToCanonicalID := make(map[string]string)
	usedIDs := make(map[string]bool)
	mergedSet := make(map[string]bool)
	var merged []NodeSpec

	for subIdx, a := range analyses {
		idMap := make(map[string]string, len(a.Nodes))
		cloned := cloneSpec(&GraphSpec{Nodes: a.Nodes}).Nodes

		// First pass: assign canonical IDs.
		for i := range cloned {
			n := &cloned[i]
			sig := nodeMergeSignature(n)
			if existingID, ok := sigToCanonicalID[sig]; ok {
				idMap[n.ID] = existingID
				continue
			}
			newID := n.ID
			if usedIDs[newID] {
				newID = fmt.Sprintf("s%d-%s", subIdx, n.ID)
			}
			usedIDs[newID] = true
			sigToCanonicalID[sig] = newID
			idMap[n.ID] = newID
		}

		// Second pass: emit non-duplicate nodes with remapped dependencies.
		for i := range cloned {
			n := cloned[i]
			canonID := idMap[n.ID]
			if mergedSet[canonID] {
				continue
			}
			mergedSet[canonID] = true
			n.ID = canonID
			if len(n.DependsOn) > 0 {
				deps := make([]string, 0, len(n.DependsOn))
				for _, dep := range n.DependsOn {
					if mapped, ok := idMap[dep]; ok {
						deps = append(deps, mapped)
					} else {
						deps = append(deps, dep)
					}
				}
				slices.Sort(deps)
				n.DependsOn = slices.Compact(deps)
			}
			for j := range n.Inputs {
				if n.Inputs[j].FromNode != "" {
					if mapped, ok := idMap[n.Inputs[j].FromNode]; ok {
						n.Inputs[j].FromNode = mapped
					}
				}
			}
			merged = append(merged, n)
		}
	}

	spec := &GraphSpec{
		GraphID:          opts.GraphID,
		Instance:         opts.Instance,
		SourceRootDigest: opts.SourceRootDigest,
		BuildMetadata:    opts.BuildMetadata,
		Nodes:            merged,
	}
	if err := validateSpec(spec); err != nil {
		return nil, err
	}
	return spec, nil
}

func nodeMergeSignature(n *NodeSpec) string {
	h := sha256.New()
	write := func(s string) {
		var b [8]byte
		binary.BigEndian.PutUint64(b[:], uint64(len(s)))
		_, _ = h.Write(b[:])
		_, _ = h.Write([]byte(s))
	}
	writeMap := func(m map[string]string) {
		keys := make([]string, 0, len(m))
		for k := range m {
			keys = append(keys, k)
		}
		slices.Sort(keys)
		for _, k := range keys {
			write(k)
			write(m[k])
		}
	}
	kind := n.Kind
	if kind == "" {
		kind = NodeKindSpawn
	}
	write(string(kind))
	outs := slices.Clone(n.OutputPaths)
	slices.Sort(outs)
	for _, o := range outs {
		write(o)
	}
	write("--args--")
	for _, a := range n.Arguments {
		write(a)
	}
	write("--env--")
	writeMap(n.Env)
	write("--platform--")
	writeMap(n.Platform)
	write("--inputs--")
	ins := slices.Clone(n.Inputs)
	slices.SortFunc(ins, func(a, b InputRef) int {
		return strings.Compare(a.Path, b.Path)
	})
	for _, in := range ins {
		write(in.Path)
		if in.FromSource {
			write("src")
		}
		if in.OutputPath != "" {
			write(in.OutputPath)
		}
		if in.Digest != nil {
			write(in.Digest.Hash)
		}
	}
	write("--content--")
	write(n.FileContent)
	write(n.SymlinkTarget)
	return hex.EncodeToString(h.Sum(nil))
}
