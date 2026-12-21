# `fabio`

Pure-Rust 3D modeling, constraint solving, provenance-linked FDM verification,
deterministic simulation testing (DST), diagnostic CPU rendering, and strict
Core 3MF export toolchain designed for AI coding agents.

See [`docs/AGENT_GUIDE.md`](docs/AGENT_GUIDE.md) for the agent reference.

## Workspace layout

| Crate | Purpose |
| --- | --- |
| `crates/fabio-core` | Fixed-point units, arena-backed `Copy` handles, `Shape`, `Assembly`/`Plate`, provenance, `manifold-rust`, `fabio::rand` |
| `crates/fabio-solve` | `kasuari` 3D linear layout solver (with minimal conflict core) + `sketch-solver` 2D sketch solver |
| `crates/fabio-verify` | All 8 Tier-1 FDM checks (`parry3d-f64` + `manifold-rust`), parallel `ChoiceTape` DST engine, `inspect` |
| `crates/fabio-render` | Pure-Rust CPU z-buffer rasterizer, dihedral creases, hatched cutaways, fault coloring, 4-view sheet PNG |
| `crates/fabio-export` | Strict Core 3MF v1.4.0 exporter (`lib3mf-core`) with locked composite multi-body grouping & optional slicer check |
| `crates/fabio` | Thin model-facing facade (`use fabio::prelude::*;`) |
| `crates/fabio-cli` | `fab` binary (`init`, `check`, `verify`, `inspect`, `render`, `export`, `mcp`) |

## Quick start

```bash
cargo test --locked
cargo run --bin fab -- check bracket
cargo run --bin fab -- verify vented_panel
cargo run --bin fab -- render bracket --sheet --out bracket.png
cargo run --bin fab -- export enclosure --out enclosure.3mf --paranoid
```
