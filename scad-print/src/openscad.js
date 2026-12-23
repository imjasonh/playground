// The vendored OpenSCAD build (scripts/fetch-openscad.sh). Wrangler bundles
// the .wasm import as a precompiled WebAssembly.Module and the fonts as
// ArrayBuffers (the Data rule in wrangler.toml).

import bold from '../vendor/openscad/fonts/LiberationSans-Bold.ttf';
import boldItalic from '../vendor/openscad/fonts/LiberationSans-BoldItalic.ttf';
import italic from '../vendor/openscad/fonts/LiberationSans-Italic.ttf';
import regular from '../vendor/openscad/fonts/LiberationSans-Regular.ttf';
import factory from '../vendor/openscad/openscad.js';
import wasmModule from '../vendor/openscad/openscad.wasm';

export const OPENSCAD_VERSION = '2026.07.26';

export const fonts = {
  'LiberationSans-Regular.ttf': regular,
  'LiberationSans-Bold.ttf': bold,
  'LiberationSans-Italic.ttf': italic,
  'LiberationSans-BoldItalic.ttf': boldItalic,
};

export { factory, wasmModule };
