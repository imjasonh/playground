// OpenSCAD project helpers shared by the Worker and the browser UI.
//
// A project is a map of POSIX-style relative paths to .scad source text.
// Files refer to each other with `include <...>` and `use <...>`; OpenSCAD
// resolves those relative to the including file first, then along
// OPENSCADPATH, which the renderer points at the project root.

export const MAX_FILES = 500;
export const MAX_FILE_BYTES = 1 << 20;
// All of a project's files together, however they arrived.
export const MAX_PROJECT_BYTES = 16 << 20;

const textEncoder = new TextEncoder();

export function isScadPath(path) {
  return /\.scad$/i.test(path) && !isIgnoredPath(path);
}

// macOS zip metadata and dotfiles are never part of a project.
export function isIgnoredPath(path) {
  return path.split('/').some((part) => part.startsWith('.') || part === '__MACOSX');
}

export function normalizePath(path) {
  const out = [];
  for (const part of path.replace(/\\/g, '/').split('/')) {
    if (part === '' || part === '.') {
      continue;
    }
    if (part === '..') {
      if (out.length === 0) {
        return null;
      }
      out.pop();
      continue;
    }
    out.push(part);
  }
  return out.length ? out.join('/') : null;
}

export function dirname(path) {
  const i = path.lastIndexOf('/');
  return i < 0 ? '' : path.slice(0, i);
}

export function basename(path) {
  return path.slice(path.lastIndexOf('/') + 1);
}

// Drop // and /* */ comments without touching string literals, so a
// commented-out include doesn't count as a dependency.
export function stripComments(src) {
  let out = '';
  let i = 0;
  while (i < src.length) {
    const c = src[i];
    const next = src[i + 1];
    if (c === '"') {
      let j = i + 1;
      while (j < src.length && src[j] !== '"') {
        j += src[j] === '\\' ? 2 : 1;
      }
      out += src.slice(i, j + 1);
      i = j + 1;
    } else if (c === '/' && next === '/') {
      while (i < src.length && src[i] !== '\n') {
        i++;
      }
    } else if (c === '/' && next === '*') {
      const end = src.indexOf('*/', i + 2);
      i = end < 0 ? src.length : end + 2;
      out += ' ';
    } else {
      out += c;
      i++;
    }
  }
  return out;
}

// One pass over the source: the <...> after include or use is read before
// comments, so `use <lib//x.scad>` keeps its path, and a failed match
// costs nothing more than the characters it looked at.
export function findReferences(src) {
  const refs = [];
  const directive = /(include|use)\s*<([^<>\n]+)>/y;
  let i = 0;
  while (i < src.length) {
    const c = src[i];
    const next = src[i + 1];
    if (c === '"') {
      i++;
      while (i < src.length && src[i] !== '"') {
        i += src[i] === '\\' ? 2 : 1;
      }
      i++;
    } else if (c === '/' && next === '/') {
      const end = src.indexOf('\n', i);
      i = end < 0 ? src.length : end;
    } else if (c === '/' && next === '*') {
      const end = src.indexOf('*/', i + 2);
      i = end < 0 ? src.length : end + 2;
    } else if ((c === 'i' || c === 'u') && !/\w/.test(src[i - 1] ?? '')) {
      directive.lastIndex = i;
      const m = directive.exec(src);
      if (m) {
        refs.push({ kind: m[1], ref: m[2].trim() });
        i = directive.lastIndex;
      } else {
        i++;
      }
    } else {
      i++;
    }
  }
  return refs;
}

// The candidate project paths an include/use in `fromPath` may name, in
// OpenSCAD's lookup order: next to the including file, then the root.
export function candidatePaths(fromPath, ref) {
  const out = [];
  for (const p of [normalizePath(`${dirname(fromPath)}/${ref}`), normalizePath(ref)]) {
    if (p && !out.includes(p)) {
      out.push(p);
    }
  }
  return out;
}

export function resolveReference(files, fromPath, ref) {
  return candidatePaths(fromPath, ref).find((p) => Object.hasOwn(files, p)) ?? null;
}

// Every project file `main` may reach through include/use, main first and
// the rest sorted. It keeps every candidate that exists, not just the first:
// OpenSCAD skips a file that is already open, so parts/config.scad's
// `include <config.scad>` reads the root config.scad.
export function dependencyClosure(files, main) {
  const seen = new Set([main]);
  const queue = [main];
  while (queue.length) {
    const path = queue.shift();
    for (const { ref } of findReferences(files[path])) {
      for (const dep of candidatePaths(path, ref)) {
        if (Object.hasOwn(files, dep) && !seen.has(dep)) {
          seen.add(dep);
          queue.push(dep);
        }
      }
    }
  }
  const rest = [...seen].filter((p) => p !== main).sort();
  return [main, ...rest];
}

// Files worth rendering on their own: those no other project file includes
// or uses. When every file is referenced (a cycle), fall back to all of them.
export function pickTargets(files, within = null) {
  const paths = Object.keys(files).filter((p) => within === null || within(p)).sort();
  const referenced = new Set();
  for (const [path, src] of Object.entries(files)) {
    for (const { ref } of findReferences(src)) {
      const dep = resolveReference(files, path, ref);
      if (dep && dep !== path) {
        referenced.add(dep);
      }
    }
  }
  const targets = paths.filter((p) => !referenced.has(p));
  return targets.length ? targets : paths;
}

export async function sha256Hex(data) {
  const bytes = typeof data === 'string' ? textEncoder.encode(data) : data;
  const hash = new Uint8Array(await crypto.subtle.digest('SHA-256', bytes));
  return Array.from(hash, (b) => b.toString(16).padStart(2, '0')).join('');
}

// The cache key for rendering `main`. A file that names no other file hashes
// to the sha256 of its own text, so `sha256sum model.scad` predicts the key.
// Any other file hashes a manifest of its path and every file it reaches:
// what an include or use finds, even a missing one or the file itself,
// depends on where the file is.
export async function projectDigest(files, main) {
  if (findReferences(files[main]).length === 0) {
    return sha256Hex(files[main]);
  }
  const closure = dependencyClosure(files, main);
  const lines = ['scad-print-bundle/1', `main ${main}`];
  for (const path of closure) {
    lines.push(`${await sha256Hex(files[path])} ${path}`);
  }
  return sha256Hex(lines.join('\n'));
}

export function subsetFor(files, main) {
  const out = {};
  for (const path of dependencyClosure(files, main)) {
    out[path] = files[path];
  }
  return out;
}

export function validateProject(files) {
  const entries = Object.entries(files ?? {});
  if (entries.length === 0) {
    throw new Error('no .scad files');
  }
  if (entries.length > MAX_FILES) {
    throw new Error(`too many files (${entries.length} > ${MAX_FILES})`);
  }
  const clean = {};
  let total = 0;
  for (const [rawPath, src] of entries) {
    const path = normalizePath(rawPath);
    if (!path || !isScadPath(path)) {
      throw new Error(`not a .scad path: ${rawPath}`);
    }
    if (typeof src !== 'string') {
      throw new Error(`${path}: contents must be text`);
    }
    // A lone surrogate would be written and hashed as U+FFFD, so two
    // different sources would share a cache key.
    if (/\p{Surrogate}/u.test(src.replace(/[\uD800-\uDBFF][\uDC00-\uDFFF]/g, ''))) {
      throw new Error(`${path}: not valid Unicode text`);
    }
    const size = textEncoder.encode(src).length;
    if (size > MAX_FILE_BYTES) {
      throw new Error(`${path}: larger than ${MAX_FILE_BYTES} bytes`);
    }
    total += size;
    if (total > MAX_PROJECT_BYTES) {
      throw new Error(`the project's files add up to more than ${MAX_PROJECT_BYTES} bytes`);
    }
    clean[path] = src;
  }
  return clean;
}
