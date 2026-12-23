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

// Rewrites the declared uncompressed size of every entry.
function understate(zip, size) {
  const out = Buffer.from(zip);
  for (let i = 0; i + 4 <= out.length; i++) {
    const sig = out.readUInt32LE(i);
    if (sig === 0x04034b50) {
      out.writeUInt32LE(size, i + 22);
    } else if (sig === 0x02014b50) {
      out.writeUInt32LE(size, i + 24);
    }
  }
  return out;
}

test('readZip stops inflating an entry that is bigger than it says', async () => {
  const bomb = understate(makeZip([{ path: 'a.scad', text: 'x'.repeat(8 << 20) }]), 10);
  assert.ok(bomb.length < 20000);
  await assert.rejects(readZip(bomb), /larger than it says/);
});

test('readZip caps the number of entries, their total size, and shared data', async () => {
  const many = makeZip(Array.from({ length: 6 }, (_, i) => ({ path: `${i}.scad`, text: 'cube(1);' })));
  await assert.rejects(readZip(many, () => true, { maxEntries: 5 }), /more than 5 files/);
  await assert.rejects(readZip(many, () => true, { maxTotalBytes: 40 }), /add up to more than 40/);

  // Two central directory entries pointing at the same data.
  const zip = Buffer.from(makeZip([{ path: 'a.scad', text: 'cube(1);' }, { path: 'b.scad', text: 'cube(1);' }]));
  const second = zip.lastIndexOf(Buffer.from([0x50, 0x4b, 0x01, 0x02]));
  zip.writeUInt32LE(0, second + 42);
  await assert.rejects(readZip(zip), /shares its data/);
});

test('projectFromUploads keeps zip entries named with ./', async () => {
  const zip = makeZip([{ path: './main.scad', text: 'cube(1);' }]);
  const project = await projectFromUploads([new File([zip], 'p.zip')]);
  assert.deepEqual(project.files, { 'main.scad': 'cube(1);' });
});
