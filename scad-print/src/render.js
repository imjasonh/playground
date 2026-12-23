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

// Returns { status: 'ok' | 'empty' | 'error', stl?: Uint8Array, log, ms }.
// 'empty' means the file parsed but made no top-level geometry, which is
// what a library of modules looks like. `fonts` maps file names to TTF bytes
// for text(); the build has no fonts compiled in.
export async function renderScad({ files, main, factory, wasmModule, fonts = {} }) {
  const started = Date.now();
  const log = [];
  const instance = await factory({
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
      WebAssembly.instantiate(wasmModule, imports).then((inst) => done(inst, wasmModule));
      return {};
    },
  });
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
  const text = log.join('\n');
  const ms = Date.now() - started;
  if (code === 0 && stl && stl.length > 84) {
    return { status: 'ok', stl, log: text, ms };
  }
  if (/top level object is empty/i.test(text)) {
    return { status: 'empty', log: text, ms };
  }
  return { status: 'error', log: text, ms };
}
