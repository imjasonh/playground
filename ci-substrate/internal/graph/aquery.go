package graph

import (
	"errors"
	"fmt"
	"maps"
	"slices"
	"strings"

	"google.golang.org/protobuf/encoding/protowire"
)

// CompileOptions configures how an aquery proto is compiled into a GraphSpec.
type CompileOptions struct {
	GraphID          string
	Instance         string
	SourceRootDigest *DigestRef
	BuildMetadata    map[string]string
	DefaultPlatform  map[string]string
}

// CompileResult is the output of CompileAquery.
type CompileResult struct {
	// Graph is populated when Supported is true.
	Graph *GraphSpec
	// Supported reports whether the entire action graph can execute natively
	// as a static Option 1 DAG in ci-substrate without a running Bazel client.
	Supported bool
	// FallbackReasons lists every dynamic or unsupported Bazel feature found
	// in the aquery dump when Supported is false.
	FallbackReasons []string
}

// CompileAquery decodes a Bazel `aquery --output=proto` ActionGraphContainer
// and compiles it into a static Option 1 GraphSpec when every action is
// supported. When dynamic Bazel features (such as TreeArtifacts, input
// discovery, or SymlinkTree/Middleman actions) are present, Supported is false
// and FallbackReasons explains why Option 2 fallback should be used.
func CompileAquery(protoBytes []byte, opts CompileOptions) (*CompileResult, error) {
	c, err := decodeActionGraphContainer(protoBytes)
	if err != nil {
		return nil, err
	}
	if len(c.actions) == 0 {
		return nil, errors.New("aquery container has no actions")
	}

	paths := map[uint32]string{}
	fragByID := make(map[uint32]aqPathFragment, len(c.pathFragments))
	for _, pf := range c.pathFragments {
		fragByID[pf.id] = pf
	}
	var resolvePath func(id uint32, depth int) (string, error)
	resolvePath = func(id uint32, depth int) (string, error) {
		if id == 0 {
			return "", nil
		}
		if p, ok := paths[id]; ok {
			return p, nil
		}
		if depth > 256 {
			return "", fmt.Errorf("path fragment cycle at id %d", id)
		}
		pf, ok := fragByID[id]
		if !ok {
			return "", fmt.Errorf("unknown path fragment id %d", id)
		}
		if pf.parentID == 0 {
			paths[id] = pf.label
			return pf.label, nil
		}
		parent, err := resolvePath(pf.parentID, depth+1)
		if err != nil {
			return "", err
		}
		full := pf.label
		if parent != "" {
			full = parent + "/" + pf.label
		}
		paths[id] = full
		return full, nil
	}

	artByID := make(map[uint32]aqArtifact, len(c.artifacts))
	artPath := make(map[uint32]string, len(c.artifacts))
	var reasons []string
	addReason := func(msg string) {
		if len(reasons) < 16 {
			reasons = append(reasons, msg)
		}
	}

	for _, a := range c.artifacts {
		artByID[a.id] = a
		p, err := resolvePath(a.pathFragmentID, 0)
		if err != nil {
			return nil, fmt.Errorf("artifact %d: %w", a.id, err)
		}
		artPath[a.id] = p
		if a.isTreeArtifact {
			addReason(fmt.Sprintf("tree artifact %q requires dynamic expansion", p))
		}
	}

	targetByID := make(map[uint32]string, len(c.targets))
	for _, t := range c.targets {
		targetByID[t.id] = t.label
	}

	depSetByID := make(map[uint32]aqDepSet, len(c.depSets))
	for _, ds := range c.depSets {
		depSetByID[ds.id] = ds
	}
	expandedDepSets := map[uint32][]uint32{}
	var expandDepSet func(id uint32, stack map[uint32]bool) ([]uint32, error)
	expandDepSet = func(id uint32, stack map[uint32]bool) ([]uint32, error) {
		if cached, ok := expandedDepSets[id]; ok {
			return cached, nil
		}
		if stack[id] {
			return nil, fmt.Errorf("dep_set_of_files cycle at id %d", id)
		}
		ds, ok := depSetByID[id]
		if !ok {
			return nil, fmt.Errorf("unknown dep_set_of_files id %d", id)
		}
		stack[id] = true
		defer delete(stack, id)
		seen := map[uint32]bool{}
		var out []uint32
		for _, childID := range ds.transitiveIDs {
			childArts, err := expandDepSet(childID, stack)
			if err != nil {
				return nil, err
			}
			for _, aid := range childArts {
				if !seen[aid] {
					seen[aid] = true
					out = append(out, aid)
				}
			}
		}
		for _, aid := range ds.directIDs {
			if !seen[aid] {
				seen[aid] = true
				out = append(out, aid)
			}
		}
		expandedDepSets[id] = out
		return out, nil
	}

	// First pass: map output artifact IDs and exec paths to their producing node ID.
	nodeIDForAction := make([]string, len(c.actions))
	producerByArtID := make(map[uint32]string, len(c.artifacts))
	producerByPath := make(map[string]string, len(c.artifacts))
	for i, act := range c.actions {
		nid := fmt.Sprintf("action-%d", i)
		nodeIDForAction[i] = nid
		for _, oid := range act.outputIDs {
			producerByArtID[oid] = nid
			if p := artPath[oid]; p != "" {
				producerByPath[p] = nid
			}
		}
	}

	var nodes []NodeSpec
	paramNodeByPath := map[string]string{}

	for i, act := range c.actions {
		nid := nodeIDForAction[i]
		label := targetByID[act.targetID]
		if act.discoversInputs {
			addReason(fmt.Sprintf("action %s (%s) uses dynamic input discovery", act.mnemonic, label))
			continue
		}

		var outPaths []string
		for _, oid := range act.outputIDs {
			p, ok := artPath[oid]
			if !ok || p == "" {
				return nil, fmt.Errorf("action %d references unknown output artifact %d", i, oid)
			}
			outPaths = append(outPaths, p)
		}
		if len(outPaths) == 0 {
			addReason(fmt.Sprintf("action %s (%s) declares no outputs", act.mnemonic, label))
			continue
		}

		// Handle Bazel internal actions that can be materialized in-process in CAS.
		switch {
		case act.mnemonic == "FileWrite":
			if !act.hasFileContents {
				addReason(fmt.Sprintf("FileWrite action (%s) missing file_contents (pass --include_file_write_contents)", label))
				continue
			}
			if len(outPaths) != 1 {
				addReason(fmt.Sprintf("FileWrite action (%s) has %d outputs, want 1", label, len(outPaths)))
				continue
			}
			nodes = append(nodes, NodeSpec{
				ID:          nid,
				Kind:        NodeKindFileWrite,
				Mnemonic:    act.mnemonic,
				TargetLabel: label,
				OutputPaths: outPaths,
				FileContent: act.fileContents,
				Executable:  act.isExecutable,
			})
			continue

		case act.mnemonic == "TemplateExpand":
			if !act.hasTemplateContent {
				addReason(fmt.Sprintf("TemplateExpand action (%s) missing template_content", label))
				continue
			}
			if len(outPaths) != 1 {
				addReason(fmt.Sprintf("TemplateExpand action (%s) has %d outputs, want 1", label, len(outPaths)))
				continue
			}
			content := act.templateContent
			for _, sub := range act.substitutions {
				content = strings.ReplaceAll(content, sub.key, sub.value)
			}
			nodes = append(nodes, NodeSpec{
				ID:          nid,
				Kind:        NodeKindFileWrite,
				Mnemonic:    act.mnemonic,
				TargetLabel: label,
				OutputPaths: outPaths,
				FileContent: content,
				Executable:  act.isExecutable,
			})
			continue

		case act.unresolvedSymlinkTarget != "":
			if len(outPaths) != 1 {
				addReason(fmt.Sprintf("UnresolvedSymlink action (%s) has %d outputs, want 1", label, len(outPaths)))
				continue
			}
			nodes = append(nodes, NodeSpec{
				ID:            nid,
				Kind:          NodeKindSymlink,
				Mnemonic:      act.mnemonic,
				TargetLabel:   label,
				OutputPaths:   outPaths,
				SymlinkTarget: act.unresolvedSymlinkTarget,
			})
			continue

		case len(act.arguments) == 0:
			addReason(fmt.Sprintf("internal Bazel action %q (%s) has no spawn arguments", act.mnemonic, label))
			continue
		}

		// Synthesize FileWrite nodes for any inline ParamFiles attached to this spawn.
		depSet := map[string]bool{}
		var inputs []InputRef
		seenInputPath := map[string]bool{}
		for pIdx, pf := range act.paramFiles {
			if pf.execPath == "" {
				continue
			}
			if existingProducer, ok := producerByPath[pf.execPath]; ok {
				depSet[existingProducer] = true
				inputs = append(inputs, InputRef{
					Path:       pf.execPath,
					FromNode:   existingProducer,
					OutputPath: pf.execPath,
				})
				seenInputPath[pf.execPath] = true
				continue
			}
			pnid, ok := paramNodeByPath[pf.execPath]
			if !ok {
				pnid = fmt.Sprintf("param-%d-%d", i, pIdx)
				paramNodeByPath[pf.execPath] = pnid
				nodes = append(nodes, NodeSpec{
					ID:          pnid,
					Kind:        NodeKindFileWrite,
					Mnemonic:    "ParamsFile",
					TargetLabel: label,
					OutputPaths: []string{pf.execPath},
					FileContent: strings.Join(pf.arguments, "\n") + "\n",
				})
			}
			depSet[pnid] = true
			inputs = append(inputs, InputRef{
				Path:       pf.execPath,
				FromNode:   pnid,
				OutputPath: pf.execPath,
			})
			seenInputPath[pf.execPath] = true
		}

		// Expand input_dep_set_ids into FromNode / FromSource InputRefs.
		for _, dsID := range act.inputDepSetIDs {
			artIDs, err := expandDepSet(dsID, map[uint32]bool{})
			if err != nil {
				return nil, fmt.Errorf("action %d: %w", i, err)
			}
			for _, aid := range artIDs {
				p, ok := artPath[aid]
				if !ok || p == "" {
					return nil, fmt.Errorf("action %d references unknown input artifact %d", i, aid)
				}
				if seenInputPath[p] {
					continue
				}
				seenInputPath[p] = true
				if prod, ok := producerByArtID[aid]; ok {
					depSet[prod] = true
					inputs = append(inputs, InputRef{
						Path:       p,
						FromNode:   prod,
						OutputPath: p,
					})
				} else {
					inputs = append(inputs, InputRef{
						Path:       p,
						FromSource: true,
					})
				}
			}
		}

		deps := make([]string, 0, len(depSet))
		for d := range depSet {
			deps = append(deps, d)
		}
		slices.Sort(deps)

		env := map[string]string{}
		for _, kv := range act.env {
			env[kv.key] = kv.value
		}
		plat := maps.Clone(opts.DefaultPlatform)
		if plat == nil {
			plat = map[string]string{}
		}
		var doNotCache bool
		var localOnly bool
		for _, kv := range act.executionInfo {
			switch kv.key {
			case "no-cache", "no-remote-cache":
				doNotCache = true
			case "local", "no-remote", "no-remote-exec":
				localOnly = true
				addReason(fmt.Sprintf("action %s (%s) has execution_info %q", act.mnemonic, label, kv.key))
			}
			if strings.HasPrefix(kv.key, "ci-substrate/") {
				plat[kv.key] = kv.value
			}
		}
		if localOnly {
			continue
		}
		if len(plat) == 0 {
			plat = nil
		}
		if len(env) == 0 {
			env = nil
		}

		nodes = append(nodes, NodeSpec{
			ID:          nid,
			Kind:        NodeKindSpawn,
			Mnemonic:    act.mnemonic,
			TargetLabel: label,
			DependsOn:   deps,
			Arguments:   act.arguments,
			Env:         env,
			Platform:    plat,
			Inputs:      inputs,
			OutputPaths: outPaths,
			DoNotCache:  doNotCache,
		})
	}

	if len(reasons) > 0 {
		return &CompileResult{
			Supported:       false,
			FallbackReasons: reasons,
		}, nil
	}

	spec := &GraphSpec{
		GraphID:          opts.GraphID,
		Instance:         opts.Instance,
		SourceRootDigest: opts.SourceRootDigest,
		BuildMetadata:    maps.Clone(opts.BuildMetadata),
		Nodes:            nodes,
	}
	if err := validateSpec(spec); err != nil {
		return &CompileResult{
			Supported:       false,
			FallbackReasons: []string{err.Error()},
		}, nil
	}
	return &CompileResult{
		Graph:     spec,
		Supported: true,
	}, nil
}

// CompileAqueryOrFallback compiles protoBytes into an Option 1 static DAG when
// supported, or returns an Option 2 FallbackSpec GraphSpec populated with the
// fallback reason when dynamic Bazel features are detected.
func CompileAqueryOrFallback(protoBytes []byte, opts CompileOptions, fallback FallbackSpec) (*GraphSpec, *CompileResult, error) {
	res, err := CompileAquery(protoBytes, opts)
	if err != nil {
		return nil, nil, err
	}
	if res.Supported {
		return res.Graph, res, nil
	}
	fb := fallback
	fb.Reason = strings.Join(res.FallbackReasons, "; ")
	spec := &GraphSpec{
		GraphID:          opts.GraphID,
		Instance:         opts.Instance,
		SourceRootDigest: opts.SourceRootDigest,
		BuildMetadata:    maps.Clone(opts.BuildMetadata),
		Fallback:         &fb,
	}
	if err := validateSpec(spec); err != nil {
		return nil, res, err
	}
	return spec, res, nil
}

// --- Pure-Go wire decoder for Bazel analysis_v2.ActionGraphContainer ---

type aqContainer struct {
	artifacts     []aqArtifact
	actions       []aqAction
	targets       []aqTarget
	depSets       []aqDepSet
	pathFragments []aqPathFragment
}

type aqArtifact struct {
	id             uint32
	pathFragmentID uint32
	isTreeArtifact bool
}

type aqKV struct {
	key, value string
}

type aqParamFile struct {
	execPath  string
	arguments []string
}

type aqAction struct {
	targetID                uint32
	mnemonic                string
	arguments               []string
	env                     []aqKV
	inputDepSetIDs          []uint32
	outputIDs               []uint32
	discoversInputs         bool
	executionInfo           []aqKV
	paramFiles              []aqParamFile
	templateContent         string
	hasTemplateContent      bool
	substitutions           []aqKV
	fileContents            string
	hasFileContents         bool
	unresolvedSymlinkTarget string
	isExecutable            bool
}

type aqTarget struct {
	id    uint32
	label string
}

type aqDepSet struct {
	id            uint32
	transitiveIDs []uint32
	directIDs     []uint32
}

type aqPathFragment struct {
	id       uint32
	label    string
	parentID uint32
}

func decodeActionGraphContainer(b []byte) (*aqContainer, error) {
	c := &aqContainer{}
	for len(b) > 0 {
		num, typ, n := protowire.ConsumeTag(b)
		if n < 0 {
			return nil, fmt.Errorf("malformed ActionGraphContainer tag: %v", protowire.ParseError(n))
		}
		b = b[n:]
		if typ != protowire.BytesType {
			m := protowire.ConsumeFieldValue(num, typ, b)
			if m < 0 {
				return nil, fmt.Errorf("malformed ActionGraphContainer field %d: %v", num, protowire.ParseError(m))
			}
			b = b[m:]
			continue
		}
		v, m := protowire.ConsumeBytes(b)
		if m < 0 {
			return nil, fmt.Errorf("malformed ActionGraphContainer bytes field %d: %v", num, protowire.ParseError(m))
		}
		b = b[m:]
		var err error
		switch num {
		case 1:
			var a aqArtifact
			if a, err = decodeAQArtifact(v); err != nil {
				return nil, err
			}
			c.artifacts = append(c.artifacts, a)
		case 2:
			var act aqAction
			if act, err = decodeAQAction(v); err != nil {
				return nil, err
			}
			c.actions = append(c.actions, act)
		case 3:
			var t aqTarget
			if t, err = decodeAQTarget(v); err != nil {
				return nil, err
			}
			c.targets = append(c.targets, t)
		case 4:
			var ds aqDepSet
			if ds, err = decodeAQDepSet(v); err != nil {
				return nil, err
			}
			c.depSets = append(c.depSets, ds)
		case 8:
			var pf aqPathFragment
			if pf, err = decodeAQPathFragment(v); err != nil {
				return nil, err
			}
			c.pathFragments = append(c.pathFragments, pf)
		}
	}
	return c, nil
}

func decodeAQArtifact(b []byte) (aqArtifact, error) {
	var a aqArtifact
	for len(b) > 0 {
		num, typ, n := protowire.ConsumeTag(b)
		if n < 0 {
			return a, protowire.ParseError(n)
		}
		b = b[n:]
		if typ == protowire.VarintType {
			v, m := protowire.ConsumeVarint(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			switch num {
			case 1:
				a.id = uint32(v)
			case 2:
				a.pathFragmentID = uint32(v)
			case 3:
				a.isTreeArtifact = v != 0
			}
			b = b[m:]
			continue
		}
		m := protowire.ConsumeFieldValue(num, typ, b)
		if m < 0 {
			return a, protowire.ParseError(m)
		}
		b = b[m:]
	}
	return a, nil
}

func decodeAQAction(b []byte) (aqAction, error) {
	var a aqAction
	for len(b) > 0 {
		num, typ, n := protowire.ConsumeTag(b)
		if n < 0 {
			return a, protowire.ParseError(n)
		}
		b = b[n:]
		switch {
		case num == 1 && typ == protowire.VarintType:
			v, m := protowire.ConsumeVarint(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			a.targetID = uint32(v)
			b = b[m:]
		case num == 4 && typ == protowire.BytesType:
			s, m := protowire.ConsumeString(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			a.mnemonic = s
			b = b[m:]
		case num == 6 && typ == protowire.BytesType:
			s, m := protowire.ConsumeString(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			a.arguments = append(a.arguments, s)
			b = b[m:]
		case num == 7 && typ == protowire.BytesType:
			v, m := protowire.ConsumeBytes(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			kv, err := decodeAQKV(v)
			if err != nil {
				return a, err
			}
			a.env = append(a.env, kv)
			b = b[m:]
		case num == 8 && (typ == protowire.VarintType || typ == protowire.BytesType):
			ids, m, err := consumeUint32List(typ, b)
			if err != nil {
				return a, err
			}
			a.inputDepSetIDs = append(a.inputDepSetIDs, ids...)
			b = b[m:]
		case num == 9 && (typ == protowire.VarintType || typ == protowire.BytesType):
			ids, m, err := consumeUint32List(typ, b)
			if err != nil {
				return a, err
			}
			a.outputIDs = append(a.outputIDs, ids...)
			b = b[m:]
		case num == 10 && typ == protowire.VarintType:
			v, m := protowire.ConsumeVarint(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			a.discoversInputs = v != 0
			b = b[m:]
		case num == 11 && typ == protowire.BytesType:
			v, m := protowire.ConsumeBytes(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			kv, err := decodeAQKV(v)
			if err != nil {
				return a, err
			}
			a.executionInfo = append(a.executionInfo, kv)
			b = b[m:]
		case num == 12 && typ == protowire.BytesType:
			v, m := protowire.ConsumeBytes(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			pf, err := decodeAQParamFile(v)
			if err != nil {
				return a, err
			}
			a.paramFiles = append(a.paramFiles, pf)
			b = b[m:]
		case num == 15 && typ == protowire.BytesType:
			s, m := protowire.ConsumeString(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			a.templateContent = s
			a.hasTemplateContent = true
			b = b[m:]
		case num == 16 && typ == protowire.BytesType:
			v, m := protowire.ConsumeBytes(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			kv, err := decodeAQKV(v)
			if err != nil {
				return a, err
			}
			a.substitutions = append(a.substitutions, kv)
			b = b[m:]
		case num == 17 && typ == protowire.BytesType:
			s, m := protowire.ConsumeString(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			a.fileContents = s
			a.hasFileContents = true
			b = b[m:]
		case num == 18 && typ == protowire.BytesType:
			s, m := protowire.ConsumeString(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			a.unresolvedSymlinkTarget = s
			b = b[m:]
		case num == 19 && typ == protowire.VarintType:
			v, m := protowire.ConsumeVarint(b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			a.isExecutable = v != 0
			b = b[m:]
		default:
			m := protowire.ConsumeFieldValue(num, typ, b)
			if m < 0 {
				return a, protowire.ParseError(m)
			}
			b = b[m:]
		}
	}
	return a, nil
}

func decodeAQKV(b []byte) (aqKV, error) {
	var kv aqKV
	for len(b) > 0 {
		num, typ, n := protowire.ConsumeTag(b)
		if n < 0 {
			return kv, protowire.ParseError(n)
		}
		b = b[n:]
		if typ == protowire.BytesType {
			s, m := protowire.ConsumeString(b)
			if m < 0 {
				return kv, protowire.ParseError(m)
			}
			switch num {
			case 1:
				kv.key = s
			case 2:
				kv.value = s
			}
			b = b[m:]
			continue
		}
		m := protowire.ConsumeFieldValue(num, typ, b)
		if m < 0 {
			return kv, protowire.ParseError(m)
		}
		b = b[m:]
	}
	return kv, nil
}

func decodeAQParamFile(b []byte) (aqParamFile, error) {
	var pf aqParamFile
	for len(b) > 0 {
		num, typ, n := protowire.ConsumeTag(b)
		if n < 0 {
			return pf, protowire.ParseError(n)
		}
		b = b[n:]
		if typ == protowire.BytesType {
			s, m := protowire.ConsumeString(b)
			if m < 0 {
				return pf, protowire.ParseError(m)
			}
			switch num {
			case 1:
				pf.execPath = s
			case 2:
				pf.arguments = append(pf.arguments, s)
			}
			b = b[m:]
			continue
		}
		m := protowire.ConsumeFieldValue(num, typ, b)
		if m < 0 {
			return pf, protowire.ParseError(m)
		}
		b = b[m:]
	}
	return pf, nil
}

func decodeAQTarget(b []byte) (aqTarget, error) {
	var t aqTarget
	for len(b) > 0 {
		num, typ, n := protowire.ConsumeTag(b)
		if n < 0 {
			return t, protowire.ParseError(n)
		}
		b = b[n:]
		switch {
		case num == 1 && typ == protowire.VarintType:
			v, m := protowire.ConsumeVarint(b)
			if m < 0 {
				return t, protowire.ParseError(m)
			}
			t.id = uint32(v)
			b = b[m:]
		case num == 2 && typ == protowire.BytesType:
			s, m := protowire.ConsumeString(b)
			if m < 0 {
				return t, protowire.ParseError(m)
			}
			t.label = s
			b = b[m:]
		default:
			m := protowire.ConsumeFieldValue(num, typ, b)
			if m < 0 {
				return t, protowire.ParseError(m)
			}
			b = b[m:]
		}
	}
	return t, nil
}

func decodeAQDepSet(b []byte) (aqDepSet, error) {
	var ds aqDepSet
	for len(b) > 0 {
		num, typ, n := protowire.ConsumeTag(b)
		if n < 0 {
			return ds, protowire.ParseError(n)
		}
		b = b[n:]
		switch {
		case num == 1 && typ == protowire.VarintType:
			v, m := protowire.ConsumeVarint(b)
			if m < 0 {
				return ds, protowire.ParseError(m)
			}
			ds.id = uint32(v)
			b = b[m:]
		case num == 2 && (typ == protowire.VarintType || typ == protowire.BytesType):
			ids, m, err := consumeUint32List(typ, b)
			if err != nil {
				return ds, err
			}
			ds.transitiveIDs = append(ds.transitiveIDs, ids...)
			b = b[m:]
		case num == 3 && (typ == protowire.VarintType || typ == protowire.BytesType):
			ids, m, err := consumeUint32List(typ, b)
			if err != nil {
				return ds, err
			}
			ds.directIDs = append(ds.directIDs, ids...)
			b = b[m:]
		default:
			m := protowire.ConsumeFieldValue(num, typ, b)
			if m < 0 {
				return ds, protowire.ParseError(m)
			}
			b = b[m:]
		}
	}
	return ds, nil
}

func decodeAQPathFragment(b []byte) (aqPathFragment, error) {
	var pf aqPathFragment
	for len(b) > 0 {
		num, typ, n := protowire.ConsumeTag(b)
		if n < 0 {
			return pf, protowire.ParseError(n)
		}
		b = b[n:]
		switch {
		case num == 1 && typ == protowire.VarintType:
			v, m := protowire.ConsumeVarint(b)
			if m < 0 {
				return pf, protowire.ParseError(m)
			}
			pf.id = uint32(v)
			b = b[m:]
		case num == 2 && typ == protowire.BytesType:
			s, m := protowire.ConsumeString(b)
			if m < 0 {
				return pf, protowire.ParseError(m)
			}
			pf.label = s
			b = b[m:]
		case num == 3 && typ == protowire.VarintType:
			v, m := protowire.ConsumeVarint(b)
			if m < 0 {
				return pf, protowire.ParseError(m)
			}
			pf.parentID = uint32(v)
			b = b[m:]
		default:
			m := protowire.ConsumeFieldValue(num, typ, b)
			if m < 0 {
				return pf, protowire.ParseError(m)
			}
			b = b[m:]
		}
	}
	return pf, nil
}

func consumeUint32List(typ protowire.Type, b []byte) ([]uint32, int, error) {
	if typ == protowire.VarintType {
		v, m := protowire.ConsumeVarint(b)
		if m < 0 {
			return nil, 0, protowire.ParseError(m)
		}
		return []uint32{uint32(v)}, m, nil
	}
	packed, m := protowire.ConsumeBytes(b)
	if m < 0 {
		return nil, 0, protowire.ParseError(m)
	}
	var out []uint32
	for len(packed) > 0 {
		v, k := protowire.ConsumeVarint(packed)
		if k < 0 {
			return nil, 0, protowire.ParseError(k)
		}
		out = append(out, uint32(v))
		packed = packed[k:]
	}
	return out, m, nil
}
