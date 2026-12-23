import assert from 'node:assert/strict';
import { test } from 'node:test';

import { projectFromUploads } from '../public/lib/project.js';
import { readZip } from '../public/lib/zip.js';
import { makeZip } from './helpers.js';

test('readZip reads stored and deflated entries', async () => {
  const zip = makeZip([
    { path: 'a.scad', text: 'cube(1);', store: true },
    { path: 'dir/b.scad', text: 'sphere(2);'.repeat(50) },
    { path: 'dir/', text: '', store: true },
  ]);
  const entries = await readZip(zip);
  assert.deepEqual(entries.map((e) => [e.path, new TextDecoder().decode(e.data)]), [
    ['a.scad', 'cube(1);'],
    ['dir/b.scad', 'sphere(2);'.repeat(50)],
  ]);
});

test('readZip filters entries and rejects non-zips', async () => {
  const zip = makeZip([{ path: 'a.scad', text: 'x' }, { path: 'README.md', text: '# hi' }]);
  const entries = await readZip(zip, (p) => p.endsWith('.scad'));
  assert.deepEqual(entries.map((e) => e.path), ['a.scad']);
  await assert.rejects(readZip(new TextEncoder().encode('not a zip')), /not a zip/);
});

test('projectFromUploads keeps .scad files from zips and loose uploads, skipping the rest', async () => {
  const zip = makeZip([
    { path: 'proj/lib.scad', text: 'module m(){}' },
    { path: 'proj/main.scad', text: 'use <lib.scad>\nm();' },
    { path: 'proj/README.md', text: '# readme' },
    { path: '__MACOSX/proj/._main.scad', text: 'junk' },
  ]);
  const project = await projectFromUploads([
    new File([zip], 'proj.zip'),
    new File(['cube(3);'], 'loose.scad'),
    new File(['notes'], 'notes.txt'),
  ]);
  assert.deepEqual(Object.keys(project.files).sort(), ['loose.scad', 'proj/lib.scad', 'proj/main.scad']);
  assert.deepEqual(project.targets, ['loose.scad', 'proj/main.scad']);
  assert.deepEqual(project.skipped, ['proj/README.md', 'notes.txt']);
});
