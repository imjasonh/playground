// The properties of scad-print that uatu checks. orders.js holds those of the
// order flow, and the rest are of the app's pure JavaScript. Each
// scenario builds an input from the entropy, calls the app, and reports
// named checks. The app's modules are imported, never copied.

import { fetchGitHubProject, parseGitHubInput } from '../../public/lib/github.js';
import { projectFromUploads } from '../../public/lib/project.js';
import {
  candidatePaths,
  dependencyClosure,
  findReferences,
  isScadPath,
  normalizePath,
  pickTargets,
  projectDigest,
  subsetFor,
  validateProject,
} from '../../public/lib/scad.js';
import { readZip } from '../../public/lib/zip.js';
import { SlantError, summarizeOrder } from '../../src/slant.js';
import { Entropy } from './entropy.js';
import {
  modelClosure,
  modelCost,
  modelGraph,
  modelIsProject,
  modelIsScad,
  modelNormalize,
  modelReferences,
  modelTargets,
} from './model.js';
import { checkLostOrder, checkOrderFlow, checkOrderScripts, checkQuoteFlow } from './orders.js';
import { Report } from './report.js';
import { storedZip } from './zip_writer.js';

const encoder = new TextEncoder();
const decoder = new TextDecoder();

const hex = (bytes) => (
  Array.from(bytes, (b) => b.toString(16).padStart(2, '0')).join('')
);
const sha256Text = async (text) => (
  hex(new Uint8Array(await crypto.subtle.digest('SHA-256', encoder.encode(text))))
);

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
    `${up}${to}`.replaceAll('/', '\\'), ` ${to} `, `../${up}${to}`, to.split('/').pop(),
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
    findReferences(files[p]).flatMap(({ ref }) => candidatePaths(p, ref))
  ));
  report.check('dependencyClosure is closed under references',
    reached.every((p) => !Object.hasOwn(files, p) || closure.includes(p)), { ...input, closure });

  report.equal('subsetFor holds exactly the closure', Object.keys(subset), closure, input);
  report.equal('projectDigest of subsetFor is the same', await projectDigest(subset, main), digest, input);
  const ownDigest = await sha256Text(files[main]);
  if (findReferences(files[main]).length === 0) {
    report.equal('a file without references is keyed by its own sha256', digest, ownDigest, input);
    report.saw('digest of a file without references');
  } else {
    // What the references find depends on where the file is, so its text
    // alone can't be the key.
    report.check('a file with references is not keyed by its own sha256', digest !== ownDigest, input);
    report.saw('digest of a file whose references find nothing else', closure.length === 1);
    report.saw('digest of a file and its dependencies', closure.length > 1);
  }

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
  // A render reads the first file that a reference may mean, unless that
  // file is already open. The closure has to hold all of them.
  const graph = modelGraph(refs, 1);
  const wide = modelGraph(refs, 2);
  const main = ent.pick(paths);
  const expected = modelClosure(wide, main);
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
  report.saw('reference that may mean two files', paths.some((p) => wide.get(p).size > graph.get(p).size));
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
  const refs = findReferences(src);
  report.equal('findReferences matches the model', refs, modelReferences(src), src);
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
  report.equal('findReferences finds a reference with any name', got, [ref], src);
  report.saw('comment marker in a file name', /\/[/*]/.test(ref));

  const text = ent.pick(['a', 'use <a.scad>', 'include <a.scad>', '\\"', '\\\\', '//', '/*']);
  const string = `echo("${text}${ent.pick(['', ' ', '\\"', '>'])}");`;
  report.equal('findReferences ignores string literals', findReferences(string), [], string);
}

// The last two are halves of a surrogate pair, which are text only together.
const TEXTS = ['cube(1);', 'cube(2);', '', 'é', '// é', '\u{1f600}', 'x', '\ufffd', '\ud83d', '\ude00'];

function checkValidate(ent, report) {
  const raw = {};
  for (let n = ent.int(5); n > 0; n--) {
    const name = ent.chance(1, 3) ? rawPath(ent) : ent.pick(PATHS);
    const dots = ent.pick(['', './', 'q/../', '/', '.\\']);
    raw[`${dots}${name}`] = ent.chance(1, 12)
      ? ent.pick([null, 1, {}])
      : ent.pick(TEXTS) + (ent.chance(1, 3) ? ent.pick(TEXTS) : '');
  }
  const valid = modelIsProject(raw);
  let clean;
  try {
    clean = validateProject(raw);
  } catch (err) {
    report.check('validateProject rejects with a plain Error', isRejection(err), () => ({ raw, err: describe(err) }));
    report.check('validateProject accepts exactly the valid projects', !valid, () => ({ raw, err: describe(err) }));
    report.saw('project rejected');
    return;
  }
  report.check('validateProject accepts exactly the valid projects', valid, raw);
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
  const limits = { maxEntryBytes: 16, maxEntries: 3, maxTotalBytes: 32 };
  let entries;
  try {
    entries = await readZip(zip.buffer, undefined, limits);
  } catch (err) {
    report.check('readZip rejects a bad zip with an Error', isRejection(err), () => ({ zip: hex(zip), err: describe(err) }));
    report.saw('zip rejected');
    return;
  }
  const total = entries.reduce((sum, { data }) => sum + data.length, 0);
  report.check('readZip returns paths and bounded bytes', entries.every(({ path, data }) => (
    typeof path === 'string' && data instanceof Uint8Array && data.length <= limits.maxEntryBytes
  )) && entries.length <= limits.maxEntries && total <= limits.maxTotalBytes,
  () => ({ zip: hex(zip), entries: shown(entries) }));
  report.saw('damaged zip still read');
}

async function checkZipLimits(ent, report) {
  const entries = ent.list(0, 5, (i) => ({
    path: `${i}${ent.pick(['.scad', '.txt', '/'])}`,
    data: ent.bytes(ent.int(7)),
  }));
  const shareData = ent.chance(1, 3);
  const limits = { maxEntryBytes: 4 + ent.int(6), maxEntries: 1 + ent.int(5), maxTotalBytes: 4 + ent.int(24) };
  const zip = storedZip(entries, { shareData });
  const wanted = entries.filter(({ path }) => isScadPath(path));
  const total = wanted.reduce((sum, { data }) => sum + data.length, 0);
  const fits = wanted.every(({ data }) => data.length <= limits.maxEntryBytes)
    && wanted.length <= limits.maxEntries && total <= limits.maxTotalBytes;
  const shared = shareData && wanted.length > 1;
  const input = () => ({ zip: hex(zip), limits });
  try {
    const got = await readZip(zip.buffer, isScadPath, limits);
    report.check('readZip refuses a zip over its limits', fits, input);
    report.check('readZip refuses entries that share data', !shared, input);
    report.equal('readZip returns every wanted entry', got.length, wanted.length, input);
  } catch (err) {
    report.check('readZip rejects a bad zip with an Error', isRejection(err), () => ({ zip: hex(zip), err: describe(err) }));
    report.check('readZip accepts a zip within its limits', !fits || shared, input);
    report.saw('zip over its limits', !fits);
    report.saw('zip entries that share data', fits && shared);
  }
}

async function checkUploads(ent, report) {
  const entries = ent.list(1, 4, () => ({
    path: `${ent.pick(['', './', 'q/../', '../', '__MACOSX/', '.git/'])}${ent.pick([...PATHS, 'README.md', 'dir/'])}`,
    data: encoder.encode(`cube(${ent.int(4)});`),
  }));
  const zip = storedZip(entries);
  const expected = {};
  for (const { path, data } of entries) {
    const clean = modelNormalize(path);
    if (!path.endsWith('/') && clean !== null && modelIsScad(clean)) {
      expected[clean] = decoder.decode(data);
    }
  }
  let got;
  try {
    got = (await projectFromUploads([{ name: 'a.zip', arrayBuffer: async () => zip.buffer }])).files;
  } catch (err) {
    got = isRejection(err) ? {} : describe(err);
  }
  report.equal('projectFromUploads keeps every .scad file in a zip', got, expected, entries.map(({ path }) => path));
  report.saw('zip entry with a path to clean', Object.keys(expected).some((p) => !entries.some(({ path }) => path === p)));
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
  report.equal('parseGitHubInput reads GitHub URLs', got, { owner, repo, ref, path }, input);
  report.saw('GitHub URL with a path', path !== '');
}

// What fetchGitHubProject asks for, from a repository that holds `files`.
function fakeGitHub(files) {
  const urls = [];
  const fetchFn = async (url) => {
    urls.push(url);
    if (url.startsWith('https://api.github.com/')) {
      const tree = Object.entries(files).map(([path, src]) => ({ type: 'blob', path, size: src.length }));
      return { ok: true, status: 200, json: async () => ({ tree }) };
    }
    const path = decodeURIComponent(url.split('/').slice(6).join('/'));
    return { ok: Object.hasOwn(files, path), status: 200, text: async () => files[path] };
  };
  return { urls, fetchFn };
}

async function checkFetchGitHub(ent, report) {
  const { files, refs, paths } = project(ent);
  const path = ent.pick(['', 'lib', 'a.scad', './lib/', 'lib/deep', 'none', 'li']);
  const scope = modelNormalize(path);
  const inScope = (p) => scope === null || `${p}/`.startsWith(`${scope}/`);
  const wide = modelGraph(refs, 2);
  const reached = new Set();
  paths.filter(inScope).forEach((p) => modelClosure(wide, p, reached));

  const { fetchFn } = fakeGitHub(files);
  const input = { files, path };
  let got;
  try {
    got = await fetchGitHubProject({ owner: 'o', repo: 'r', path, fetchFn });
  } catch (err) {
    report.check('fetchGitHubProject finds the files under a path', isRejection(err) && reached.size === 0, () => ({ ...input, err: describe(err) }));
    report.saw('GitHub path without .scad files');
    return;
  }
  report.equal('fetchGitHubProject fetches the path and all it may reach', Object.keys(got.files).sort(), [...reached].sort(), input);
  const fetched = new Map([...modelGraph(refs, 1)].filter(([p]) => reached.has(p)));
  report.equal('fetchGitHubProject targets match the model', got.targets, modelTargets(fetched, inScope), input);
  report.saw('GitHub file outside the path', !paths.filter((p) => reached.has(p)).every(inScope));
}

const URL_PARTS = [
  'o', 'r', '/', '//', '..', '.', 'github.com/', 'https://', 'www.', '.git',
  'tree', 'blob', 'main', '?', '#', '%2e%2e', '@', ':', ' ', '\\', 'é', '\n',
];

const URL_NAMES = ['o', 'r.x', '..', '.', '...', '.git', '%2e%2e', 'o?', 'a#b', ' ', '-'];

// Whether a URL, after the parser that fetch uses removes dot segments,
// still names `owner`/`repo`.
function staysInside(url, owner, repo) {
  const [, api, rest] = /^https:\/\/(api\.github\.com\/repos|raw\.githubusercontent\.com)\/(.*)$/.exec(url) ?? [];
  const path = api?.startsWith('api') ? rest.replace(/\?recursive=1$/, '') : rest;
  return path?.startsWith(`${owner}/${repo}/`)
    && !/[?#\\\s]/.test(path)
    && path.split('/').every((s) => s !== '' && !/^(?:\.|%2e){1,2}$/i.test(s));
}

async function checkHostileGitHub(ent, report) {
  const name = () => ent.pick(URL_NAMES);
  const input = ent.chance(1, 2)
    ? `${name()}/${name()}/tree/${name()}/${name()}`
    : ent.list(0, 12, () => ent.pick(URL_PARTS)).join('');
  let got;
  try {
    got = parseGitHubInput(input);
  } catch (err) {
    report.check('parseGitHubInput rejects with a plain Error', isRejection(err), () => ({ input, err: describe(err) }));
    report.saw('GitHub input rejected');
    return;
  }
  report.saw('GitHub input accepted');

  const { urls, fetchFn } = fakeGitHub({ 'a.scad': '', 'o/#?.scad': '' });
  try {
    await fetchGitHubProject({ ...got, fetchFn });
  } catch (err) {
    report.check('fetchGitHubProject rejects with a plain Error', isRejection(err), () => ({ input, err: describe(err) }));
    report.saw('GitHub name refused', urls.length === 0);
  }
  report.check('fetchGitHubProject requests only URLs in the repository',
    urls.every((url) => staysInside(url, got.owner, got.repo)), { input, got, urls });
}

const BAD_COSTS = [
  undefined, null, '', ' ', '$9.00', '1,000', -1, '-0.01', NaN, Infinity, 'Infinity', true, [5], {},
];

function checkOrder(ent, report) {
  const cost = () => {
    if (ent.chance(1, 8)) {
      return ent.pick(BAD_COSTS);
    }
    const cents = ent.int(65536) * (1 + ent.int(100));
    return ent.chance(1, 3) ? (cents / 100).toFixed(2) : cents / 100;
  };
  const order = { publicId: 'SLANT_1', printingCost: cost(), deliveryCost: cost() };
  const [printing, delivery] = [modelCost(order.printingCost), modelCost(order.deliveryCost)];
  const usable = printing !== null && printing > 0 && delivery !== null;
  let got;
  try {
    got = summarizeOrder(order);
  } catch (err) {
    report.check('summarizeOrder refuses only unusable costs, with a SlantError',
      !usable && err instanceof SlantError, () => ({ order, err: describe(err) }));
    report.saw('order without a usable cost');
    return;
  }
  report.check('summarizeOrder never prices an unusable cost', usable, order);
  report.equal('summarizeOrder keeps both costs', [got.printingCost, got.deliveryCost], [printing, delivery], order);
  report.equal('summarizeOrder totals to the cent', got.total,
    (Math.round(printing * 100) + Math.round(delivery * 100)) / 100, order);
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
  checkZipLimits,
  checkUploads,
  checkFetchGitHub,
  checkOrderScripts,
  checkQuoteFlow,
  checkLostOrder,
  // The one with the most to explore.
  ...Array(3).fill(checkOrderFlow),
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
