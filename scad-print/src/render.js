// Render one OpenSCAD project file to a binary STL with the OpenSCAD
// WebAssembly build.
//
// Workers can't compile WebAssembly from bytes at runtime, so the caller
// passes a precompiled WebAssembly.Module and the Emscripten factory. Each
// render gets a fresh instance: OpenSCAD's main() exits, and a fresh
// in-memory filesystem keeps renders independent.

import { dependencyClosure, dirname } from '../public/lib/scad.js';

const ROOT = '/project';
const OUT = '/out.stl';
const FONTS = '/fonts';
// Long echo() loops would otherwise keep every line in memory.
const MAX_LOG_CHARS = 64 * 1024;
const FONTS_CONF = `<?xml version="1.0"?>
<!DOCTYPE fontconfig SYSTEM "fonts.dtd">
<fontconfig><dir>${FONTS}</dir><cachedir>/tmp/fontconfig</cachedir></fontconfig>
`;

function mkdirs(FS, dir) {
  let cur = '';
  for (const part of dir.split('/').filter(Boolean)) {
    cur += `/${part}`;
    try {
      FS.mkdir(cur);
    } catch {
      // Already exists.
    }
  }
}

// OpenSCAD still writes geometry after a failed assert() or an error in a
// used file, so those are errors even though it exits 0.
const ERROR_RE = /^ERROR:/m;
// Parts of the model that are silently missing.
const MISSING_RE = /^WARNING: (Can't open |Can't find include file|Ignoring unknown )/;

// The last `max` characters of what's logged, in lines.
function lineLog(max = MAX_LOG_CHARS) {
  const lines = [];
  let chars = 0;
  let dropped = false;
  return {
    push(line) {
      lines.push(line);
      chars += line.length + 1;
      while (chars > max && lines.length > 1) {
        chars -= lines.shift().length + 1;
        dropped = true;
      }
    },
    text: () => (dropped ? '…\n' : '') + lines.join('\n'),
  };
}

// Lines of an OpenSCAD log that say part of the model is missing.
export function missingParts(log) {
  return log.split('\n').filter((line) => MISSING_RE.test(line));
}

// Returns { status: 'ok' | 'empty' | 'error', stl?: Uint8Array, log, ms }.
// 'empty' means the file parsed but made no top-level geometry, which is
// what a library of modules looks like. `fonts` maps file names to TTF bytes
// for text(); the build has no fonts compiled in.
export async function renderScad({ files, main, factory, wasmModule, fonts = {} }) {
  const started = Date.now();
  const log = lineLog();
  let failStartup;
  const startupFailed = new Promise((resolve, reject) => {
    failStartup = reject;
  });
  const instance = await Promise.race([startupFailed, factory({
    noInitialRun: true,
    print: (line) => log.push(line),
    printErr: (line) => log.push(line),
    // OpenSCAD reads its environment and sets up fonts during startup,
    // before callMain.
    preRun: [(module) => {
      module.ENV.OPENSCADPATH = ROOT;
      module.ENV.FONTCONFIG_FILE = `${FONTS}/fonts.conf`;
      module.ENV.OPENSCAD_FONT_PATH = FONTS;
      mkdirs(module.FS, FONTS);
      module.FS.writeFile(`${FONTS}/fonts.conf`, FONTS_CONF);
      for (const [name, bytes] of Object.entries(fonts)) {
        module.FS.writeFile(`${FONTS}/${name}`, new Uint8Array(bytes));
      }
    }],
    instantiateWasm(imports, done) {
      WebAssembly.instantiate(wasmModule, imports).then((inst) => done(inst, wasmModule), failStartup);
      return {};
    },
  })]);
  const { FS } = instance;
  mkdirs(FS, ROOT);
  for (const path of dependencyClosure(files, main)) {
    mkdirs(FS, `${ROOT}/${dirname(path)}`);
    FS.writeFile(`${ROOT}/${path}`, files[path]);
  }

  let code;
  try {
    code = instance.callMain([`${ROOT}/${main}`, '-o', OUT, '--backend=manifold', '--export-format=binstl']);
  } catch (err) {
    code = typeof err?.status === 'number' ? err.status : 1;
    if (typeof err?.status !== 'number') {
      log.push(`renderer crashed: ${err?.message ?? err}`);
    }
  }

  let stl = null;
  try {
    stl = FS.readFile(OUT);
  } catch {
    // No output file.
  }
  const text = log.text();
  const ms = Date.now() - started;
  if (code === 0 && stl && stl.length > 84 && !ERROR_RE.test(text)) {
    return { status: 'ok', stl, log: text, ms };
  }
  if (/top level object is empty/i.test(text)) {
    return { status: 'empty', log: text, ms };
  }
  return { status: 'error', log: text, ms };
}
