package graph

import (
	"fmt"
	"path"
	"slices"
	"strings"

	repb "github.com/bazelbuild/remote-apis/build/bazel/remote/execution/v2"
	"google.golang.org/protobuf/proto"

	"github.com/imjasonh/playground/ci-substrate/internal/blob"
	"github.com/imjasonh/playground/ci-substrate/internal/digest"
)

const maxIndexedDirectories = 100_000

// Artifact represents one file, symlink, or directory tree stored in CAS that
// can be spliced into a downstream action's input root.
type Artifact struct {
	Digest        *repb.Digest
	DirectoryRoot *repb.Digest
	TreeDigest    *repb.Digest
	SymlinkTarget string
	Executable    bool
}

func (a Artifact) toStatus() ArtifactStatus {
	return ArtifactStatus{
		Digest:        digestRefFromProto(a.Digest),
		DirectoryRoot: digestRefFromProto(a.DirectoryRoot),
		TreeDigest:    digestRefFromProto(a.TreeDigest),
		SymlinkTarget: a.SymlinkTarget,
		Executable:    a.Executable,
	}
}

// IndexSourceTree walks a CAS Directory tree rooted at root and returns a map
// from relative exec-root path to Artifact.
func IndexSourceTree(store *blob.Store, root *repb.Digest) (map[string]Artifact, error) {
	out := map[string]Artifact{}
	if root == nil || digest.Verify(root, nil) == nil {
		return out, nil
	}
	visited := 0
	var walk func(prefix string, d *repb.Digest, stack map[string]bool) error
	walk = func(prefix string, d *repb.Digest, stack map[string]bool) error {
		key := digest.Key(d)
		if stack[key] {
			return fmt.Errorf("cycle in source tree at %q (%s)", prefix, key)
		}
		visited++
		if visited > maxIndexedDirectories {
			return fmt.Errorf("source tree exceeds %d directories", maxIndexedDirectories)
		}
		b, err := store.Get(d)
		if err != nil {
			return fmt.Errorf("reading directory %s: %w", key, err)
		}
		if err := digest.Verify(d, b); err != nil {
			return fmt.Errorf("verifying directory %s: %w", key, err)
		}
		var dir repb.Directory
		if err := proto.Unmarshal(b, &dir); err != nil {
			return fmt.Errorf("unmarshaling directory %s: %w", key, err)
		}
		stack[key] = true
		defer delete(stack, key)

		for _, f := range dir.GetFiles() {
			p, err := joinSegment(prefix, f.GetName())
			if err != nil {
				return err
			}
			out[p] = Artifact{
				Digest:     f.GetDigest(),
				Executable: f.GetIsExecutable(),
			}
		}
		for _, s := range dir.GetSymlinks() {
			p, err := joinSegment(prefix, s.GetName())
			if err != nil {
				return err
			}
			out[p] = Artifact{SymlinkTarget: s.GetTarget()}
		}
		for _, sub := range dir.GetDirectories() {
			p, err := joinSegment(prefix, sub.GetName())
			if err != nil {
				return err
			}
			if err := walk(p, sub.GetDigest(), stack); err != nil {
				return err
			}
		}
		return nil
	}
	if err := walk("", root, map[string]bool{}); err != nil {
		return nil, err
	}
	return out, nil
}

func joinSegment(prefix, name string) (string, error) {
	if name == "" || name == "." || name == ".." || strings.Contains(name, "/") {
		return "", fmt.Errorf("invalid directory entry name %q", name)
	}
	if prefix == "" {
		return name, nil
	}
	return path.Join(prefix, name), nil
}

type dirBuilder struct {
	files    map[string]Artifact
	symlinks map[string]string
	subdirs  map[string]*dirBuilder
	// prebuilt mounts an existing CAS Directory digest directly at this path.
	prebuilt *repb.Digest
}

func newDirBuilder() *dirBuilder {
	return &dirBuilder{
		files:    map[string]Artifact{},
		symlinks: map[string]string{},
		subdirs:  map[string]*dirBuilder{},
	}
}

// BuildInputRoot constructs canonical REAPI Directory protos for files, stores
// them in store, and returns the root Directory digest.
func BuildInputRoot(store *blob.Store, files map[string]Artifact) (*repb.Digest, error) {
	root := newDirBuilder()
	for rawPath, art := range files {
		clean, err := cleanRelPath(rawPath)
		if err != nil {
			return nil, err
		}
		parts := strings.Split(clean, "/")
		cur := root
		for _, seg := range parts[:len(parts)-1] {
			if cur.prebuilt != nil {
				return nil, fmt.Errorf("cannot nest path %q inside prebuilt directory", clean)
			}
			next, ok := cur.subdirs[seg]
			if !ok {
				next = newDirBuilder()
				cur.subdirs[seg] = next
			}
			cur = next
		}
		leaf := parts[len(parts)-1]
		switch {
		case art.DirectoryRoot != nil:
			if existing, ok := cur.subdirs[leaf]; ok && existing.prebuilt == nil && (len(existing.files) > 0 || len(existing.symlinks) > 0 || len(existing.subdirs) > 0) {
				return nil, fmt.Errorf("directory %q conflicts with nested inputs", clean)
			}
			cur.subdirs[leaf] = &dirBuilder{prebuilt: art.DirectoryRoot}
		case art.SymlinkTarget != "":
			cur.symlinks[leaf] = art.SymlinkTarget
		default:
			if art.Digest == nil {
				return nil, fmt.Errorf("input %q has no digest or symlink target", clean)
			}
			cur.files[leaf] = art
		}
	}
	return root.flush(store)
}

func (d *dirBuilder) flush(store *blob.Store) (*repb.Digest, error) {
	if d.prebuilt != nil {
		return d.prebuilt, nil
	}
	dir := &repb.Directory{}

	fileNames := make([]string, 0, len(d.files))
	for name := range d.files {
		if _, isDir := d.subdirs[name]; isDir {
			return nil, fmt.Errorf("path collision: %q is both a file and a directory", name)
		}
		if _, isSym := d.symlinks[name]; isSym {
			return nil, fmt.Errorf("path collision: %q is both a file and a symlink", name)
		}
		fileNames = append(fileNames, name)
	}
	slices.Sort(fileNames)
	for _, name := range fileNames {
		art := d.files[name]
		dir.Files = append(dir.Files, &repb.FileNode{
			Name:         name,
			Digest:       art.Digest,
			IsExecutable: art.Executable,
		})
	}

	subNames := make([]string, 0, len(d.subdirs))
	for name := range d.subdirs {
		if _, isSym := d.symlinks[name]; isSym {
			return nil, fmt.Errorf("path collision: %q is both a directory and a symlink", name)
		}
		subNames = append(subNames, name)
	}
	slices.Sort(subNames)
	for _, name := range subNames {
		subDigest, err := d.subdirs[name].flush(store)
		if err != nil {
			return nil, err
		}
		dir.Directories = append(dir.Directories, &repb.DirectoryNode{
			Name:   name,
			Digest: subDigest,
		})
	}

	symNames := make([]string, 0, len(d.symlinks))
	for name := range d.symlinks {
		symNames = append(symNames, name)
	}
	slices.Sort(symNames)
	for _, name := range symNames {
		dir.Symlinks = append(dir.Symlinks, &repb.SymlinkNode{
			Name:   name,
			Target: d.symlinks[name],
		})
	}

	b, err := proto.Marshal(dir)
	if err != nil {
		return nil, err
	}
	dig := digest.FromBytes(b)
	if err := store.Put(dig, b); err != nil {
		return nil, err
	}
	return dig, nil
}
