// Fetch the .scad files under a path in a GitHub repository, plus any file
// elsewhere in the repository that they include or use.
//
// It costs one GitHub API call (the recursive tree); file contents come from
// raw.githubusercontent.com, which isn't rate limited the same way and
// allows CORS, so the browser can call this directly.

import { MAX_FILES, MAX_FILE_BYTES, MAX_PROJECT_BYTES, candidatePaths, findReferences, isScadPath, normalizePath, pickTargets } from './scad.js';

// decodeURIComponent throws on a stray "%", such as in a typed path.
function decodeSegment(segment) {
  try {
    return decodeURIComponent(segment);
  } catch {
    return segment;
  }
}

// Accepts "owner/repo", "github.com/owner/repo", and GitHub URLs, including
// .../tree/<ref>/<path> and .../blob/<ref>/<path> (a single-segment ref).
// A URL from the address bar is percent-encoded. Text typed as owner/repo
// is taken as written.
export function parseGitHubInput(input) {
  const trimmed = input.trim().replace(/^https?:\/\//, '');
  const fromUrl = /^(www\.)?github\.com\//.test(trimmed);
  const s = trimmed.replace(/^(www\.)?github\.com\//, '').replace(/\.git$/, '');
  const parts = s.split('/').filter(Boolean);
  if (parts.length < 2 || !/^[\w.-]+$/.test(parts[0]) || !/^[\w.-]+$/.test(parts[1])) {
    throw new Error('expected owner/repo or a github.com URL');
  }
  const out = { owner: parts[0], repo: parts[1], ref: '', path: '' };
  if ((parts[2] === 'tree' || parts[2] === 'blob') && parts[3]) {
    const rest = fromUrl ? parts.slice(3).map(decodeSegment) : parts.slice(3);
    out.ref = rest[0];
    out.path = rest.slice(1).join('/');
  }
  return out;
}

function encodePath(path) {
  return path.split('/').map(encodeURIComponent).join('/');
}

async function mapLimit(items, limit, fn) {
  const out = new Array(items.length);
  let next = 0;
  async function worker() {
    while (next < items.length) {
      const i = next++;
      out[i] = await fn(items[i]);
    }
  }
  await Promise.all(Array.from({ length: Math.min(limit, items.length) }, worker));
  return out;
}

// "." and ".." would move the request to another GitHub URL, with the token.
function checkName(kind, value, pattern) {
  if (!pattern.test(value) || value.split('/').some((part) => part === '.' || part === '..' || part === '')) {
    throw new Error(`not a GitHub ${kind}: ${value}`);
  }
}

export async function fetchGitHubProject({ owner, repo, ref = '', path = '', token = '', fetchFn = fetch }) {
  const treeRef = ref || 'HEAD';
  checkName('owner', owner, /^[\w.-]+$/);
  checkName('repository', repo, /^[\w.-]+$/);
  checkName('ref', treeRef, /^[^\s~^:?*[\\]+$/);
  const scope = normalizePath(path) ?? '';
  const inScope = (p) => scope === '' || p === scope || p.startsWith(`${scope}/`);

  const headers = { accept: 'application/vnd.github+json' };
  // GitHub rejects API requests without a User-Agent, which Workers don't
  // send by default. Browsers send their own, and setting one there would
  // force a CORS preflight.
  if (typeof document === 'undefined') {
    headers['user-agent'] = 'scad-print';
  }
  if (token) {
    headers.authorization = `Bearer ${token}`;
  }
  const treeURL = `https://api.github.com/repos/${owner}/${repo}/git/trees/${encodeURIComponent(treeRef)}?recursive=1`;
  const treeResp = await fetchFn(treeURL, { headers });
  if (!treeResp.ok) {
    const detail = treeResp.status === 403 || treeResp.status === 429 ? ' (GitHub API rate limit?)' : '';
    throw new Error(`GitHub ${owner}/${repo}@${treeRef}: HTTP ${treeResp.status}${detail}`);
  }
  const tree = await treeResp.json();
  const blobs = new Map();
  for (const entry of tree.tree ?? []) {
    if (entry.type === 'blob' && isScadPath(entry.path)) {
      blobs.set(entry.path, entry.size ?? 0);
    }
  }

  const files = {};
  let bytes = 0;
  let pending = [...blobs.keys()].filter(inScope);
  if (pending.length === 0) {
    throw new Error(`no .scad files under "${scope || '/'}" in ${owner}/${repo}@${treeRef}`);
  }
  while (pending.length) {
    if (Object.keys(files).length + pending.length > MAX_FILES) {
      throw new Error(`more than ${MAX_FILES} .scad files; narrow the path`);
    }
    for (const p of pending) {
      if (blobs.get(p) > MAX_FILE_BYTES) {
        throw new Error(`${p}: larger than ${MAX_FILE_BYTES} bytes`);
      }
      bytes += blobs.get(p) ?? 0;
    }
    if (bytes > MAX_PROJECT_BYTES) {
      throw new Error(`the project's files add up to more than ${MAX_PROJECT_BYTES} bytes; narrow the path`);
    }
    const texts = await mapLimit(pending, 8, async (p) => {
      const resp = await fetchFn(`https://raw.githubusercontent.com/${owner}/${repo}/${encodePath(treeRef)}/${encodePath(p)}`);
      if (!resp.ok) {
        throw new Error(`GitHub couldn't serve a file from ${owner}/${repo}: HTTP ${resp.status}`);
      }
      return resp.text();
    });
    pending.forEach((p, i) => {
      files[p] = texts[i];
    });
    const wanted = new Set();
    for (const p of pending) {
      for (const { ref: r } of findReferences(files[p])) {
        for (const dep of candidatePaths(p, r)) {
          if (blobs.has(dep) && !Object.hasOwn(files, dep)) {
            wanted.add(dep);
          }
        }
      }
    }
    pending = [...wanted];
  }

  return {
    files,
    targets: pickTargets(files, inScope),
    source: `github.com/${owner}/${repo}${ref ? `@${ref}` : ''}${scope ? `/${scope}` : ''}`,
    truncated: Boolean(tree.truncated),
  };
}
