# `fabio-web`

Browser-based interactive playground for [`fabio`](../fabio/):

- **Rust / `fabio` code editor**: live syntax highlighting, line-number gutter, red/amber squiggly error & warning underlines, LSP-style hover docs, and autocomplete (`Ctrl+Space` or typing `.` / `rand::`).
- **Immediate `three.js` 3D preview & validation**: vendored offline `three.js` + `OrbitControls`, build-bed millimeter grid, 25° dihedral crease edges (matching `fabio-render`), live signed-margin FDM check panel, and STL export.
- **Random-part exploration**:
  - Flip through individual deterministic seeds (`Prev` / `Next` / `Random Seed` / direct seed input) with live decoded choice tuples.
  - Generate `N` variants at once (`N = 4 | 6 | 9 | 12`) either as a **side-by-side 3D grid** (one shared camera so dragging/zooming rotates all `N` models in parallel) or as a **2D contact sheet PNG** stamped with seed numbers, choice summaries, and pass/fail badges (one-click PNG download).

## Development

```bash
npm test
npm start
```

## WebAssembly Kernel (`fabio-wasm`)

`vendor/fabio_wasm.wasm` is compiled straight from `../fabio/crates/fabio-wasm` (`fabio-core` + `manifold-rust` v3.5.4) with plain C-ABI exports over linear memory (no `wasm-bindgen-cli` required). All 9 procedural models evaluate exact watertight CSG meshes and FDM checks in-browser with zero external CDN dependencies.

Rebuild after editing `fabio-core` or `fabio-wasm`:

```bash
./build-wasm.sh
```
