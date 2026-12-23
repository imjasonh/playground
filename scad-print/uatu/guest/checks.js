// The properties of scad-print's pure JavaScript that uatu checks. Each
// scenario builds an input from the entropy, calls the app, and reports
// named checks. The app's modules are imported, never copied.

import { parseGitHubInput } from '../../public/lib/github.js';
import {
  dependencyClosure,
  findReferences,
  isScadPath,
  normalizePath,
  pickTargets,
  projectDigest,
  resolveReference,
  stripComments,
  subsetFor,
  validateProject,
} from '../../public/lib/scad.js';
import { readZip } from '../../public/lib/zip.js';
import { summarizeOrder } from '../../src/slant.js';
import { Entropy } from './entropy.js';
import {
  modelClosure,
  modelGraph,
  modelNormalize,
  modelTargets,
} from './model.js';
import { Report } from './report.js';
import { sha256 } from './sha256.js';
import { storedZip } from './zip_writer.js';

const encoder = new TextEncoder();
const decoder = new TextDecoder();

const hex = (bytes) => (
  Array.from(bytes, (b) => b.toString(16).padStart(2, '0')).join('')
);
const sha256Text = (text) => hex(sha256(encoder.encode(text)));

// A rejection meant for the caller. A TypeError or ReferenceError is a bug
// in the code that threw it, even though both are Errors.
const isRejection = (err) => (
  err instanceof Error
  && !(err instanceof TypeError)
  && !(err instanceof ReferenceError)
);

const describe = (err) => `${err?.name}: ${err?.message ?? err}`;

const SEGMENTS = [
  'a', 'b', 'lib', 'a.scad', '..', '.', '', 'B.SCAD', '...', '..a', 'a..',
  ' ', '.git', '__MACOSX', 'é', '%2e%2e', 'constructor', '__proto__',
];

function rawPath(ent) {
  const segments = ent.list(1, 7, () => ent.pick(SEGMENTS));
  return segments.reduce((path, s) => (
    `${path}${ent.chance(1, 4) ? '\\' : '/'}${s}`
  ));
}

const isClean = (path) => (
  !path.includes('\\')
  && path.split('/').every((s) => s !== '' && s !== '.' && s !== '..')
);

function checkPaths(ent, report) {
  const path = rawPath(ent);
  const got = normalizePath(path);
  report.equal('normalizePath matches the model', got, modelNormalize(path), path);
  report.saw('path escapes the root', got === null && path.includes('..'));
  report.saw('path uses backslashes', got !== null && path.includes('\\'));
  if (got === null) {
    return;
  }
  report.check('normalizePath leaves no dot or empty segments', isClean(got), { path, got });
  report.equal('normalizePath is idempotent', normalizePath(got), got, path);
}

const PATHS = [
  'a.scad', 'b.scad', 'lib/a.scad', 'lib/b.scad', 'lib/deep/c.scad',
  'x/y/d.scad', 'LIB/E.SCAD', 'my parts/f.scad',
];

// Source that makes no references, though some of it looks like it does.
const INERT = [
  'cube(1);',
  '// include <a.scad>',
  '/* use <b.scad>\n include <lib/a.scad> */',
  'echo("// not a comment");',
  'echo("/*");',
  'echo("\\"/*");',
  'x = 4 / 2;',
  'reuse <a.scad>',
  'include a.scad',
  '//* use <a.scad>',
  '/**/',
  '/*/ use <a.scad> /*/',
];

// A way to write a reference from `from` to `to`.
function refTo(ent, from, to) {
  const up = '../'.repeat(from.split('/').length - 1);
  const forms = [
    to, `${up}${to}`, `./${to}`, `/${to}`, `none/../${to}`,
    `${up}${to}`.replaceAll('/', '\\'), ` ${to} `, `../${up}${to}`,
  ];
  return ent.pick(forms);
}

function statement(ent, ref) {
  return ent.pick([
    `include <${ref}>`, `use <${ref}>`, `use<${ref}>`, `include\n\t<${ref}>`,
    `/**/use <${ref}>// x`, `echo("/*");include <${ref}>`,
    `include <${ref}> /* use <b.scad>`,
  ]);
}

// A project and, for the model, the references that each file makes.
function project(ent) {
  const paths = [...new Set(ent.list(1, 4, () => ent.pick(PATHS)))];
  const files = {};
  const refs = new Map();
  for (const path of paths) {
    const made = [];
    const lines = ent.list(0, 2, () => {
      if (ent.chance(1, 3)) {
        return ent.pick(INERT);
      }
      const to = ent.chance(1, 8) ? 'missing.scad' : ent.pick(paths);
      const ref = refTo(ent, path, to);
      made.push(ref);
      const line = statement(ent, ref);
      // Close a comment that the statement left open.
      return /\/\* use <b\.scad>$/.test(line) ? `${line} */` : line;
    });
    files[path] = lines.join('\n');
    refs.set(path, made);
  }
  return { files, refs, paths };
}

// Checks that need no model, so they hold for any source text.
async function checkDigest(ent, report, files, main) {
  const closure = dependencyClosure(files, main);
  const digest = await projectDigest(files, main);
  const subset = subsetFor(files, main);
  const input = { files, main };

  report.check('dependencyClosure starts with main', closure[0] === main, input);
  report.check('dependencyClosure lists existing files once',
    new Set(closure).size === closure.length
    && closure.every((p) => Object.hasOwn(files, p)), { ...input, closure });
  const reached = closure.flatMap((p) => (
    findReferences(files[p]).map(({ ref }) => resolveReference(files, p, ref))
  ));
  report.check('dependencyClosure is closed under references',
    reached.every((p) => p === null || closure.includes(p)), { ...input, closure });

  report.equal('subsetFor holds exactly the closure', Object.keys(subset), closure, input);
  report.equal('projectDigest is deterministic', await projectDigest(files, main), digest, input);
  report.equal('projectDigest of subsetFor is the same', await projectDigest(subset, main), digest, input);
  if (closure.length === 1) {
    report.equal('a lone file is keyed by its own sha256', digest, sha256Text(files[main]), input);
  }
  report.saw('digest of a lone file', closure.length === 1);
  report.saw('digest of a manifest', closure.length > 1);

  const edited = ent.pick(Object.keys(files));
  const after = await projectDigest({ ...files, [edited]: `;${files[edited]}` }, main);
  if (closure.includes(edited)) {
    report.check('projectDigest changes with a file in the closure', after !== digest, { ...input, edited });
  } else {
    report.equal('projectDigest ignores files outside the closure', after, digest, { ...input, edited });
    report.saw('edit outside the closure');
  }
}

async function checkProject(ent, report) {
  const { files, refs, paths } = project(ent);
  const graph = modelGraph(refs);
  const main = ent.pick(paths);
  const expected = modelClosure(graph, main);
  const closure = dependencyClosure(files, main);
  report.equal('dependencyClosure matches the model', closure,
    [main, ...[...expected].filter((p) => p !== main).sort()], { files, main });
  const targets = pickTargets(files);
  report.equal('pickTargets matches the model', targets, modelTargets(graph), files);
  report.check('pickTargets is never empty', targets.length > 0, files);

  report.saw('self-include', paths.some((p) => graph.get(p).has(p)));
  report.saw('include cycle', paths.some((p) => (
    [...graph.get(p)].some((dep) => dep !== p && modelClosure(graph, dep).has(p))
  )));
  report.saw('unresolved reference', paths.some((p) => refs.get(p).length > 0 && graph.get(p).size === 0));
  report.saw('every file is referenced', targets.length > 1 && targets.length === paths.length && graph.get(targets[0]).size > 0);
  report.saw('library left out of the targets', targets.length < paths.length);
  await checkDigest(ent, report, files, main);
}

const TOKENS = [
  ' ', '\n', 'include', 'use', '<', '>', 'a.scad', 'lib/b.scad', '"', '\\',
  '/', '*', '//', '/*', '*/', '../', 'include <a.scad>', 'use <lib/b.scad>',
  '\t', ';', 'é', '\u{1f600}', '$', '_', '\r\n', 'include <b.scad>',
];

const soup = (ent) => ent.list(0, 12, () => ent.pick(TOKENS)).join('');

async function checkSoup(ent, report) {
  const files = {};
  for (const path of ['a.scad', 'lib/b.scad', 'b.scad'].slice(0, 1 + ent.int(3))) {
    files[path] = soup(ent);
  }
  const src = files['a.scad'];
  const stripped = stripComments(src);
  report.equal('stripComments is idempotent', stripComments(stripped), stripped, src);
  const refs = findReferences(src);
  report.check('findReferences returns trimmed one-line names', refs.every(({ kind, ref }) => (
    (kind === 'include' || kind === 'use') && ref === ref.trim() && !/[>\n]/.test(ref)
  )), { src, refs });
  report.saw('comment in arbitrary source', stripped !== src);
  report.saw('reference in arbitrary source', refs.length > 0);
  report.check('pickTargets is never empty', pickTargets(files).length > 0, files);
  await checkDigest(ent, report, files, 'a.scad');
}

// File names that OpenSCAD's lexer takes verbatim between < and >, next to
// text in which nothing is a reference.
const REF_PARTS = ['a.scad', 'lib', '/', '..', '//', '/*', '"', ' ', '*/', "'", 'é', '\\'];

function checkReferences(ent, report) {
  const ref = `${ent.list(1, 5, () => ent.pick(REF_PARTS)).join('')}.scad`.trim();
  const src = statement(ent, ref).replace(/ \/\* use <b\.scad>$/, '');
  const got = findReferences(src).map((r) => r.ref);
  const property = /\/[/*]/.test(ref)
    ? 'findReferences takes comment markers in a file name as text'
    : 'findReferences finds a reference with any name';
  report.equal(property, got, [ref], src);

  const text = ent.pick(['a', 'use <a.scad>', 'include <a.scad>', '\\"', '\\\\', '//', '/*']);
  const string = `echo("${text}${ent.pick(['', ' ', '\\"', '>'])}");`;
  report.equal('findReferences ignores string literals', findReferences(string), [], string);
}

function checkValidate(ent, report) {
  const raw = {};
  for (let n = ent.int(5); n > 0; n--) {
    const name = ent.chance(1, 3) ? rawPath(ent) : ent.pick(PATHS);
    const dots = ent.pick(['', './', 'q/../', '/', '.\\']);
    raw[`${dots}${name}`] = ent.chance(1, 12) ? ent.pick([null, 1, {}]) : `cube(${n});`;
  }
  let clean;
  try {
    clean = validateProject(raw);
  } catch (err) {
    report.check('validateProject rejects with a plain Error', isRejection(err), () => ({ raw, err: describe(err) }));
    report.saw('project rejected');
    return;
  }
  const paths = Object.keys(clean);
  report.check('validateProject returns clean .scad paths', paths.every((p) => isClean(p) && isScadPath(p)), { raw, paths });
  report.equal('validateProject keeps every path', [...paths].sort(),
    [...new Set(Object.keys(raw).map(modelNormalize))].sort(), raw);
  report.equal('validateProject is idempotent', validateProject(clean), clean, raw);
  report.saw('project accepted');
  report.saw('two names for one path', paths.length < Object.keys(raw).length);
}

const shown = (entries) => entries.map(({ path, data }) => ({ path, data: hex(data) }));

function makeEntries(ent) {
  const extra = () => (ent.chance(1, 3) ? ent.bytes(ent.int(9)) : undefined);
  return ent.list(0, 4, (i) => ({
    path: `${i}${ent.pick(['.scad', '/é.scad', '.txt', '/', ' b.scad'])}`,
    data: ent.bytes(ent.int(24)),
    localExtra: extra(),
    centralExtra: extra(),
    comment: extra(),
  }));
}

const makeParts = (ent) => ({
  prefix: new Uint8Array(ent.chance(1, 4) ? ent.int(64) : 0),
  comment: encoder.encode(ent.pick(['', 'a comment', 'x'.repeat(40)])),
});

async function checkZipRoundTrip(ent, report) {
  const entries = makeEntries(ent);
  const zip = storedZip(entries, makeParts(ent));
  const want = ent.chance(1, 2) ? isScadPath : undefined;
  const got = await readZip(zip.buffer, want);
  const expected = entries.filter(({ path }) => !path.endsWith('/') && (!want || want(path)));
  report.equal('readZip round-trips stored entries', shown(got), shown(expected), () => hex(zip));
  report.saw('zip read back', got.length > 0);
}

// Bytes that are nearly a zip, or arbitrary bytes that may end like one.
function hostileZip(ent) {
  if (ent.chance(1, 4)) {
    const end = ent.chance(3, 4) ? [0x50, 0x4b, 5, 6, ...ent.bytes(18)] : [];
    return Uint8Array.from([...ent.bytes(ent.int(96)), ...end]);
  }
  const zip = storedZip(makeEntries(ent), makeParts(ent));
  for (let n = 1 + ent.int(4); n > 0; n--) {
    // Counting from the end favors the central directory.
    const at = zip.length - 1 - ent.int(zip.length);
    zip[at] = ent.chance(1, 2) ? ent.pick([0, 1, 8, 0x7f, 0xff]) : ent.byte();
  }
  return ent.chance(1, 4) ? zip.slice(ent.int(zip.length)) : zip;
}

async function checkHostileZip(ent, report) {
  const zip = hostileZip(ent);
  const maxEntryBytes = 16;
  let entries;
  try {
    entries = await readZip(zip.buffer, undefined, { maxEntryBytes });
  } catch (err) {
    report.check('readZip rejects a bad zip with an Error', isRejection(err), () => ({ zip: hex(zip), err: describe(err) }));
    report.saw('zip rejected');
    return;
  }
  report.check('readZip returns paths and bounded bytes', entries.every(({ path, data }) => (
    typeof path === 'string' && data instanceof Uint8Array && data.length <= maxEntryBytes
  )), () => ({ zip: hex(zip), entries: shown(entries) }));
  report.saw('damaged zip still read');
}

function checkGitHub(ent, report) {
  const owner = ent.pick(['o', 'imjasonh', 'a-b', 'A1']);
  const repo = ent.pick(['r', 'play.ground', 'r_2', '.github', 'tree', 'blob']);
  const ref = ent.chance(1, 2) ? ent.pick(['main', 'v1.0', 'tree', '0a1b2c']) : '';
  const segments = ent.list(0, 3, () => ent.pick(['a', 'lib', 'b.scad', 'tree', 'my parts', 'é', '50%', 'c#d']));
  const path = ref ? segments.join('/') : '';
  const host = ent.pick([
    '', 'https://github.com/', 'github.com/', 'http://github.com/', ' https://www.github.com/',
  ]);
  // A browser's address bar gives an encoded path. A person types it raw.
  const written = host ? path.split('/').map(encodeURIComponent).join('/') : path;
  const tail = ref ? `/${ent.pick(['tree', 'blob'])}/${ref}${path ? `/${written}` : ''}` : ent.pick(['', '/', '.git']);
  const input = `${host}${owner}/${repo}${tail}${ent.pick(['', ' ', '\n'])}`;
  let got;
  try {
    got = parseGitHubInput(input);
  } catch (err) {
    got = describe(err);
  }
  const property = written === path
    ? 'parseGitHubInput reads GitHub URLs'
    : 'parseGitHubInput decodes a percent-encoded path';
  report.equal(property, got, { owner, repo, ref, path }, input);
  report.saw('GitHub URL with a path', path !== '');
}

const URL_PARTS = [
  'o', 'r', '/', '//', '..', '.', 'github.com/', 'https://', 'www.', '.git',
  'tree', 'blob', 'main', '?', '#', '%2e%2e', '@', ':', ' ', '\\', 'é', '\n',
];

function checkHostileGitHub(ent, report) {
  const input = ent.list(0, 12, () => ent.pick(URL_PARTS)).join('');
  let got;
  try {
    got = parseGitHubInput(input);
  } catch (err) {
    report.check('parseGitHubInput rejects with a plain Error', isRejection(err), () => ({ input, err: describe(err) }));
    report.saw('GitHub input rejected');
    return;
  }
  // The owner and repo go into api.github.com URLs unescaped.
  const api = `/repos/${got.owner}/${got.repo}/git/trees/`;
  report.check('parseGitHubInput stays under /repos in API URLs',
    [got.owner, got.repo].every((s) => s !== '.' && s !== '..' && !/[/\\?#%]/.test(s)), { input, got, api });
  report.saw('GitHub input accepted');
}

function checkOrder(ent, report) {
  const cents = () => ent.int(65536) * (1 + ent.int(100));
  const [printing, delivery] = [cents(), cents()];
  const asSent = (n) => (ent.chance(1, 3) ? (n / 100).toFixed(2) : n / 100);
  const order = {
    publicId: 'SLANT_1',
    printingCost: asSent(printing),
    deliveryCost: asSent(delivery),
  };
  const got = summarizeOrder(order);
  report.equal('summarizeOrder totals to the cent', got.total, (printing + delivery) / 100, order);
  report.equal('summarizeOrder keeps both costs', [got.printingCost, got.deliveryCost], [printing / 100, delivery / 100], order);
  const missing = ent.pick([undefined, null, {}, { printingCost: null }]);
  report.equal('summarizeOrder of an order without costs is 0', summarizeOrder(missing).total, 0, missing);
}

// main.rs names these in the same order.
const SCENARIOS = [
  checkPaths,
  checkProject,
  checkSoup,
  checkReferences,
  checkValidate,
  checkZipRoundTrip,
  checkHostileZip,
  checkGitHub,
  checkHostileGitHub,
  checkOrder,
];

// The first byte picks the scenario, and the rest is its entropy.
export async function runChecks(stdin) {
  const report = new Report();
  const ent = new Entropy(stdin);
  const scenario = ent.pick(SCENARIOS);
  try {
    await scenario(ent, report);
  } catch (err) {
    report.check('the app throws only where it may', false, `${scenario.name}: ${describe(err)}\n${err?.stack}`);
  }
  return report;
}
