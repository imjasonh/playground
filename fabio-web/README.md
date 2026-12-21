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

## Note on WASM compilation

The editor currently runs a zero-dependency client-side `fabio` DSL analyzer & deterministic seeded geometry evaluator (no external CDN required, works offline on GitHub Pages) while keeping the exact Rust syntax, check semantics, and parameter ranges of all 9 examples in `../fabio/crates/fabio/examples/`. Wiring `fabio-core` compiled to `wasm32-unknown-unknown` via `wasm-bindgen` is a planned follow-up once the `wasm32` toolchain target is added to `fabio`.
