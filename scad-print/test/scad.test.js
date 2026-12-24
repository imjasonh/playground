import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { test } from 'node:test';

import {
  dependencyClosure,
  findReferences,
  isScadPath,
  normalizePath,
  pickTargets,
  projectDigest,
  stripComments,
  subsetFor,
  validateProject,
} from '../public/lib/scad.js';

const sha256 = (s) => createHash('sha256').update(s).digest('hex');

test('normalizePath cleans separators and refuses to escape the root', () => {
  assert.equal(normalizePath('a/./b//c.scad'), 'a/b/c.scad');
  assert.equal(normalizePath('a\\b.scad'), 'a/b.scad');
  assert.equal(normalizePath('a/../b.scad'), 'b.scad');
  assert.equal(normalizePath('../b.scad'), null);
  assert.equal(normalizePath(''), null);
});

test('isScadPath skips dotfiles and macOS zip metadata', () => {
  assert.ok(isScadPath('parts/box.scad'));
  assert.ok(isScadPath('BOX.SCAD'));
  assert.ok(!isScadPath('README.md'));
  assert.ok(!isScadPath('__MACOSX/parts/._box.scad'));
  assert.ok(!isScadPath('.hidden/box.scad'));
});

test('stripComments keeps strings and drops comments', () => {
  assert.equal(stripComments('a // b\nc'), 'a \nc');
  assert.equal(stripComments('a /* use <x.scad> */ b'), 'a   b');
  assert.equal(stripComments('echo("// not a comment");'), 'echo("// not a comment");');
  assert.equal(stripComments('echo("a \\" // b");'), 'echo("a \\" // b");');
});

test('findReferences finds include and use, ignoring comments', () => {
  const refs = findReferences('include <a.scad>\nuse<lib/b.scad>\n// use <c.scad>\n/* include <d.scad> */');
  assert.deepEqual(refs, [
    { kind: 'include', ref: 'a.scad' },
    { kind: 'use', ref: 'lib/b.scad' },
  ]);
});

const project = {
  'parts/box.scad': 'use <../lib/shapes.scad>\nbox();',
  'parts/plate.scad': 'include <lib/shapes.scad>\nplate();',
  'lib/shapes.scad': 'include <util.scad>\nmodule box(){} module plate(){}',
  'lib/util.scad': 'module util(){}',
  'standalone.scad': 'cube(1);',
};

test('dependencyClosure follows relative and root-relative includes', () => {
  assert.deepEqual(dependencyClosure(project, 'parts/box.scad'), ['parts/box.scad', 'lib/shapes.scad', 'lib/util.scad']);
  assert.deepEqual(dependencyClosure(project, 'parts/plate.scad'), ['parts/plate.scad', 'lib/shapes.scad', 'lib/util.scad']);
  assert.deepEqual(dependencyClosure(project, 'standalone.scad'), ['standalone.scad']);
});

test('dependencyClosure survives include cycles', () => {
  const files = { 'a.scad': 'include <b.scad>', 'b.scad': 'include <a.scad>' };
  assert.deepEqual(dependencyClosure(files, 'a.scad'), ['a.scad', 'b.scad']);
});

test('pickTargets leaves out libraries that other files use', () => {
  assert.deepEqual(pickTargets(project), ['parts/box.scad', 'parts/plate.scad', 'standalone.scad']);
  assert.deepEqual(pickTargets(project, (p) => p.startsWith('parts/')), ['parts/box.scad', 'parts/plate.scad']);
  const cycle = { 'a.scad': 'include <b.scad>', 'b.scad': 'include <a.scad>' };
  assert.deepEqual(pickTargets(cycle), ['a.scad', 'b.scad']);
});

test('projectDigest of a file with no dependencies is the sha256 of its text', async () => {
  assert.equal(await projectDigest(project, 'standalone.scad'), sha256('cube(1);'));
});

test('projectDigest of a file with dependencies covers every file it reaches', async () => {
  const before = await projectDigest(project, 'parts/box.scad');
  assert.notEqual(before, sha256(project['parts/box.scad']));
  assert.equal(before, await projectDigest(subsetFor(project, 'parts/box.scad'), 'parts/box.scad'));
  const changed = { ...project, 'lib/util.scad': 'module util(){ }' };
  assert.notEqual(await projectDigest(changed, 'parts/box.scad'), before);
  const unrelated = { ...project, 'standalone.scad': 'cube(2);' };
  assert.equal(await projectDigest(unrelated, 'parts/box.scad'), before);
});

test('validateProject rejects bad input', () => {
  assert.throws(() => validateProject({}), /no .scad files/);
  assert.throws(() => validateProject({ 'a.txt': 'x' }), /not a .scad path/);
  assert.throws(() => validateProject({ '../a.scad': 'x' }), /not a .scad path/);
  assert.throws(() => validateProject({ 'a.scad': 1 }), /must be text/);
  assert.throws(() => validateProject({ 'a.scad': 'x'.repeat((1 << 20) + 1) }), /larger than/);
  assert.deepEqual(validateProject({ './a//b.scad': 'x' }), { 'a/b.scad': 'x' });
});

test('projectDigest depends on the path of a file that names any file', async () => {
  // OpenSCAD lets a file include itself once, so this renders differently
  // as foo.scad than as model.scad.
  const src = 'difference(){ cube(5); translate([2,2,2]){ include <foo.scad>\n} }';
  assert.notEqual(await projectDigest({ 'foo.scad': src }, 'foo.scad'), await projectDigest({ 'model.scad': src }, 'model.scad'));
  const missing = 'include <gone.scad>\ncube(1);';
  assert.notEqual(await projectDigest({ 'a.scad': missing }, 'a.scad'), await projectDigest({ 'b/a.scad': missing }, 'b/a.scad'));
  assert.notEqual(await projectDigest({ 'a.scad': missing }, 'a.scad'), sha256(missing));
});

test('validateProject refuses text with lone surrogates, which would hash like U+FFFD', () => {
  assert.throws(() => validateProject({ 'a.scad': 'cube(ord("\ud800"));' }), /not valid Unicode/);
  assert.throws(() => validateProject({ 'a.scad': 'x\udc00' }), /not valid Unicode/);
  assert.deepEqual(validateProject({ 'a.scad': 'text("😀 é");' }), { 'a.scad': 'text("😀 é");' });
});

test('findReferences reads include paths before comments, in linear time', () => {
  assert.deepEqual(findReferences('use <lib//s.scad>\ninclude<a.scad> reuse <r.scad>'), [
    { kind: 'use', ref: 'lib//s.scad' },
    { kind: 'include', ref: 'a.scad' },
  ]);
  const started = Date.now();
  findReferences('use<'.repeat(1 << 18));
  assert.ok(Date.now() - started < 1000);
});

test('dependencyClosure keeps a root file that a same-named include falls through to', () => {
  const files = { 'config.scad': 'size = 7;', 'parts/config.scad': 'include <config.scad>\ncube(size);' };
  assert.deepEqual(dependencyClosure(files, 'parts/config.scad'), ['parts/config.scad', 'config.scad']);
});
