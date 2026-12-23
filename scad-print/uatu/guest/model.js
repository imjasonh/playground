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
  return [nextToFile, fromRoot].find((p) => p !== null && files.has(p)) ?? null;
}

// `files` maps each path to the references its source makes. Returns a map
// from each path to the set of files it names directly.
export function modelGraph(files) {
  const graph = new Map();
  for (const [path, refs] of files) {
    const deps = refs.map((ref) => modelResolve(files, path, ref));
    graph.set(path, new Set(deps.filter((dep) => dep !== null)));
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

export function modelTargets(graph) {
  const paths = [...graph.keys()].sort();
  const roots = paths.filter((path) => (
    !paths.some((other) => other !== path && graph.get(other).has(path))
  ));
  return roots.length > 0 ? roots : paths;
}
