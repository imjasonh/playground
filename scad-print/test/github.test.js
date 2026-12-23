import assert from 'node:assert/strict';
import { test } from 'node:test';

import { fetchGitHubProject, parseGitHubInput } from '../public/lib/github.js';

test('parseGitHubInput accepts owner/repo and GitHub URLs', () => {
  assert.deepEqual(parseGitHubInput('imjasonh/playground'), { owner: 'imjasonh', repo: 'playground', ref: '', path: '' });
  assert.deepEqual(parseGitHubInput('https://github.com/imjasonh/playground.git'), { owner: 'imjasonh', repo: 'playground', ref: '', path: '' });
  assert.deepEqual(parseGitHubInput('github.com/imjasonh/playground/tree/main/life-scad'), { owner: 'imjasonh', repo: 'playground', ref: 'main', path: 'life-scad' });
  assert.deepEqual(parseGitHubInput('https://github.com/o/r/blob/dev/a/b.scad'), { owner: 'o', repo: 'r', ref: 'dev', path: 'a/b.scad' });
  assert.throws(() => parseGitHubInput('nope'), /owner\/repo/);
});

test('parseGitHubInput decodes a URL path but keeps typed text as written', () => {
  assert.deepEqual(parseGitHubInput('https://github.com/o/r/tree/main/my%20dir/b%23.scad'), { owner: 'o', repo: 'r', ref: 'main', path: 'my dir/b#.scad' });
  assert.deepEqual(parseGitHubInput('o/r/tree/main/50%'), { owner: 'o', repo: 'r', ref: 'main', path: '50%' });
  assert.deepEqual(parseGitHubInput('https://github.com/o/r/tree/main/50%'), { owner: 'o', repo: 'r', ref: 'main', path: '50%' });
});

function fakeGitHub(repoFiles, { truncated = false } = {}) {
  const calls = [];
  const fetchFn = async (url) => {
    calls.push(url);
    const u = new URL(url);
    if (u.hostname === 'api.github.com') {
      const tree = Object.entries(repoFiles).map(([path, text]) => ({ path, type: 'blob', size: text.length }));
      tree.push({ path: 'models', type: 'tree' });
      return Response.json({ tree, truncated });
    }
    const path = decodeURIComponent(u.pathname.split('/').slice(4).join('/'));
    return path in repoFiles ? new Response(repoFiles[path]) : new Response('nope', { status: 404 });
  };
  return { fetchFn, calls };
}

test('fetchGitHubProject fetches the path and the files it reaches elsewhere', async () => {
  const { fetchFn, calls } = fakeGitHub({
    'models/a.scad': 'use <../lib/l.scad>\nl();',
    'models/b.scad': 'include <lib/l.scad>\nl();',
    'lib/l.scad': 'include <u.scad>\nmodule l(){}',
    'lib/u.scad': 'module u(){}',
    'other/c.scad': 'cube(1);',
    'README.md': '# hi',
  });
  const project = await fetchGitHubProject({ owner: 'o', repo: 'r', ref: 'main', path: 'models', fetchFn });
  assert.deepEqual(Object.keys(project.files).sort(), ['lib/l.scad', 'lib/u.scad', 'models/a.scad', 'models/b.scad']);
  assert.deepEqual(project.targets, ['models/a.scad', 'models/b.scad']);
  assert.equal(project.source, 'github.com/o/r@main/models');
  assert.match(calls[0], /git\/trees\/main\?recursive=1$/);
  assert.ok(calls.every((c) => !c.includes('other/c.scad') && !c.includes('README')));
});

test('fetchGitHubProject defaults to HEAD and reports missing files', async () => {
  const { fetchFn, calls } = fakeGitHub({ 'x.scad': 'cube(1);' });
  const project = await fetchGitHubProject({ owner: 'o', repo: 'r', fetchFn });
  assert.deepEqual(project.targets, ['x.scad']);
  assert.match(calls[0], /git\/trees\/HEAD/);
  assert.match(calls[1], /raw\.githubusercontent\.com\/o\/r\/HEAD\/x\.scad$/);
  await assert.rejects(fetchGitHubProject({ owner: 'o', repo: 'r', path: 'none', fetchFn }), /no .scad files under "none"/);
});

test('fetchGitHubProject explains rate limiting', async () => {
  const fetchFn = async () => new Response('limited', { status: 403 });
  await assert.rejects(fetchGitHubProject({ owner: 'o', repo: 'r', fetchFn }), /rate limit/);
});

test('fetchGitHubProject refuses names that would change the GitHub URL', async () => {
  const fetchFn = () => assert.fail('no request should be made');
  for (const [owner, repo, ref] of [['..', 'x', ''], ['o', '..', ''], ['o', 'r', '..'], ['o', 'r', 'a/../b'], ['o', 'r', 'a//b'], ['o/x', 'r', '']]) {
    await assert.rejects(fetchGitHubProject({ owner, repo, ref, fetchFn }), /not a GitHub/, `${owner} ${repo} ${ref}`);
  }
});
