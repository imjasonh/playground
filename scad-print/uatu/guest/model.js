// A second implementation of how scad-print resolves files, for the checks
// to compare with. It shares no code with public/lib/scad.js, and it works
// from the references that the generator wrote, not from parsed source.

// Rewrites the path as text until nothing changes, where normalizePath keeps
// a stack of segments.
export function modelNormalize(path) {
  let s = `/${path.replaceAll('\\', '/')}/`;
  for (let before = ''; before !== s;) {
    before = s;
    s = s.replace(/\/(?:\.?\/)+/g, '/')
      .replace(/^((?:\/(?!\.\.\/)[^/]+)*)\/(?!\.\.\/)[^/]+\/\.\.\//, '$1/');
  }
  return s === '/' || s.startsWith('/../') ? null : s.slice(1, -1);
}

// The app trims the name, though OpenSCAD takes it as written.
function modelResolve(files, from, written) {
  const ref = written.trim();
  const nextToFile = modelNormalize(`${from}/../${ref}`);
  const fromRoot = modelNormalize(ref);
  return [nextToFile, fromRoot].filter((p) => p !== null && files.has(p));
}

// `files` maps each path to the references its source makes. Returns a map
// from each path to the set of files it names directly: for each reference,
// the first `most` files that it may mean.
export function modelGraph(files, most) {
  const graph = new Map();
  for (const [path, refs] of files) {
    const deps = refs.flatMap((ref) => modelResolve(files, path, ref).slice(0, most));
    graph.set(path, new Set(deps));
  }
  return graph;
}

export function modelClosure(graph, path, seen = new Set()) {
  if (!seen.has(path)) {
    seen.add(path);
    for (const dep of graph.get(path)) {
      modelClosure(graph, dep, seen);
    }
  }
  return seen;
}

export function modelTargets(graph, within = () => true) {
  const paths = [...graph.keys()].filter(within).sort();
  const roots = paths.filter((path) => (
    ![...graph].some(([other, deps]) => other !== path && deps.has(path))
  ));
  return roots.length > 0 ? roots : paths;
}

// Finds references with one expression that consumes a string, a comment, a
// reference, or a single character at a time.
export function modelReferences(src) {
  const token = /"(?:\\[^]|[^"\\])*"?|\/\/[^\n]*|\/\*[^]*?(?:\*\/|$)|(?<!\w)(include|use)\s*<([^<>\n]+)>|[^]/g;
  return [...src.matchAll(token)]
    .filter((m) => m[1] !== undefined)
    .map((m) => ({ kind: m[1], ref: m[2].trim() }));
}

export function modelIsScad(path) {
  return /\.scad$/i.test(path) && !/(?:^|\/)(?:\.|__MACOSX(?:\/|$))/.test(path);
}

// encodeURIComponent throws on a lone surrogate.
function isWellFormed(text) {
  try {
    encodeURIComponent(text);
    return true;
  } catch {
    return false;
  }
}

// Whether `files` is a project that validateProject accepts.
export function modelIsProject(files) {
  const entries = Object.entries(files);
  return entries.length > 0 && entries.every(([path, src]) => (
    modelIsScad(modelNormalize(path) ?? '') && typeof src === 'string' && isWellFormed(src)
  ));
}

// The cost in a Slant 3D order, or null if it isn't usable.
export function modelCost(raw) {
  const text = typeof raw === 'number' ? String(raw) : raw;
  return typeof text === 'string' && /^\d+(?:\.\d+)?$/.test(text) ? parseFloat(text) : null;
}
