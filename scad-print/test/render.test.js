// Renders with the real OpenSCAD build that `npm run build` vendors.
import assert from 'node:assert/strict';
import { readFile, readdir } from 'node:fs/promises';
import { test } from 'node:test';

import { missingParts, renderScad } from '../src/render.js';
import { subsetFor } from '../public/lib/scad.js';
import factory from '../vendor/openscad/openscad.js';

const vendor = new URL('../vendor/openscad/', import.meta.url);
const wasmModule = new WebAssembly.Module(await readFile(new URL('openscad.wasm', vendor)));
const fonts = {};
for (const name of await readdir(new URL('fonts/', vendor))) {
  fonts[name] = await readFile(new URL(`fonts/${name}`, vendor));
}
const render = (files, main, opts = {}) => renderScad({ files, main, factory, wasmModule, fonts, ...opts });

function triangles(stl) {
  return new DataView(stl.buffer, stl.byteOffset).getUint32(80, true);
}

test('renders a cube to a binary STL', async () => {
  const result = await render({ 'cube.scad': 'cube(10);' }, 'cube.scad');
  assert.equal(result.status, 'ok');
  assert.equal(triangles(result.stl), 12);
  assert.equal(result.stl.length, 84 + 12 * 50);
});

test('resolves relative and root-relative includes', async () => {
  const files = {
    'lib/shapes.scad': 'module peg(){ cylinder(h=5, r=2, $fn=24); }',
    'parts/a.scad': 'use <../lib/shapes.scad>\npeg();',
    'parts/b.scad': 'include <lib/shapes.scad>\npeg();',
  };
  for (const main of ['parts/a.scad', 'parts/b.scad']) {
    const result = await render(files, main);
    assert.equal(result.status, 'ok', `${main}: ${result.log}`);
  }
});

test('renders text with the built-in fonts', async () => {
  const result = await render({ 't.scad': 'linear_extrude(1) text("Hi");' }, 't.scad');
  assert.equal(result.status, 'ok', result.log);
  assert.ok(triangles(result.stl) > 20);

  const noFonts = await render({ 't.scad': 'linear_extrude(1) text("Hi");' }, 't.scad', { fonts: {} });
  assert.equal(noFonts.status, 'empty');
  assert.match(noFonts.log, /Can't get font/);
});

test('reports a library of modules as empty', async () => {
  const result = await render({ 'lib.scad': 'module m(){ cube(1); }' }, 'lib.scad');
  assert.equal(result.status, 'empty');
  assert.equal(result.stl, undefined);
});

test('reports syntax errors with the OpenSCAD log', async () => {
  const result = await render({ 'bad.scad': 'cube(;' }, 'bad.scad');
  assert.equal(result.status, 'error');
  assert.match(result.log, /Parser error/);
});

test('a failed assert is an error even though OpenSCAD wrote geometry', async () => {
  const result = await render({ 'a.scad': 'cube(10); assert(false);' }, 'a.scad');
  assert.equal(result.status, 'error');
  assert.match(result.log, /Assertion 'false' failed/);
});

test('missingParts finds what a model silently left out', async () => {
  const result = await render({ 'a.scad': 'use <BOSL2/std.scad>\ninclude <nope.scad>\ncube(10); fancy(); import("part.stl");' }, 'a.scad');
  assert.equal(result.status, 'ok');
  const missing = missingParts(result.log);
  assert.equal(missing.length, 4, missing.join('\n'));
  assert.deepEqual(missingParts((await render({ 'a.scad': 'cube(1);' }, 'a.scad')).log), []);
});

test('the log keeps its last lines when a model echoes a lot', async () => {
  const result = await render({ 'a.scad': 'for (i = [0:20000]) echo(i, "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"); cube(1);' }, 'a.scad');
  assert.equal(result.status, 'ok');
  assert.ok(result.log.length <= 64 * 1024 + 2, String(result.log.length));
  assert.match(result.log, /^…\n/);
  assert.match(result.log, /20000/);
});

test('a WebAssembly start-up failure is an error, not a hang', async () => {
  const instantiate = WebAssembly.instantiate;
  WebAssembly.instantiate = () => Promise.reject(new RangeError('out of memory'));
  try {
    await assert.rejects(render({ 'a.scad': 'cube(1);' }, 'a.scad'), /out of memory/);
  } finally {
    WebAssembly.instantiate = instantiate;
  }
});

test('an include of a file by its own name falls through to the root copy', async () => {
  const files = {
    'config.scad': 'size = 7;',
    'parts/config.scad': 'include <config.scad>\ncube(size);',
  };
  const result = await render(subsetFor(files, 'parts/config.scad'), 'parts/config.scad');
  assert.equal(result.status, 'ok', result.log);
  const view = new DataView(result.stl.buffer, result.stl.byteOffset);
  let top = -Infinity;
  for (let t = 0; t < triangles(result.stl); t++) {
    for (let v = 0; v < 3; v++) {
      top = Math.max(top, view.getFloat32(84 + t * 50 + 12 + v * 12 + 8, true));
    }
  }
  assert.equal(top, 7);
});
