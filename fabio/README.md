# `fabio`

Pure-Rust 3D modeling, constraint solving, provenance-linked FDM verification,
deterministic simulation testing (DST), diagnostic CPU rendering, and strict
Core 3MF export toolchain designed for AI coding agents.

See [`docs/tour.md`](docs/tour.md) for the end-to-end tour, code snippets, and visual example gallery, and [`docs/AGENT_GUIDE.md`](docs/AGENT_GUIDE.md) for the agent reference.

## Workspace layout

| Crate | Purpose |
| --- | --- |
| `crates/fabio-core` | Fixed-point units, arena-backed `Copy` handles, `Shape`, `Assembly`/`Plate`, provenance, `manifold-rust`, `fabio::rand`, reusable mechanisms & vase mode |
| `crates/fabio-solve` | `kasuari` 3D linear layout solver (with minimal conflict core) + `sketch-solver` 2D sketch solver |
| `crates/fabio-verify` | Tier-1 FDM + kinematic `swept_clearance` + Spiral Vase Mode checks (`parry3d-f64` + `manifold-rust`), parallel `ChoiceTape` DST engine, native breakaway supports, `inspect` |
| `crates/fabio-import` | Pure-Rust asset ingestion: SVG paths, TrueType fonts (`text_solid`/`text_void`), grayscale PNG heightmaps, binary STL / OBJ / 3MF |
| `crates/fabio-polyhedra` | Platonic & Archimedean polyhedra with face-down alignment, hollowing, and topological face adjacency |
| `crates/fabio-physics` | Voronoi fracture + `rapier3d-f64` rigid-body blast & gravity settle for physically ruined printable geometry |
| `crates/fabio-render` | Pure-Rust CPU z-buffer rasterizer, dihedral creases, hatched cutaways, fault coloring, 4-view sheet PNG |
| `crates/fabio-export` | Strict Core 3MF v1.4.0 exporter (`lib3mf-core`) with locked composite multi-body grouping, spiral-vase metadata, & optional `prusa-slicer` check |
| `crates/fabio` | Thin model-facing facade (`use fabio::prelude::*;`) and 23 runnable examples |
| `crates/fabio-cli` | `fab` binary (`init`, `check`, `verify`, `inspect`, `render`, `export`, `mcp`) |
| `crates/fabio-wasm` | WebAssembly bindings for browser-side evaluation |

## Quick start

```bash
cargo test --locked
cargo run --bin fab -- check bracket
cargo run --bin fab -- verify vented_panel
cargo run --bin fab -- render bracket --sheet --out bracket.png
cargo run --bin fab -- export enclosure --out enclosure.3mf --paranoid
```
