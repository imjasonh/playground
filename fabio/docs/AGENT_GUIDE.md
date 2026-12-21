# `fabio` — Agent Guide

Concise reference for authoring, verifying, inspecting, rendering, and exporting
3D models with `fabio`.

## Canonical Imports

```rust
use fabio::prelude::*;
use fabio::rand; // only inside random_part(...)
```

## Core Units & Roles

- **Fixed-point units**: `Length` (micrometers: `12.mm()`, `0.4.mm()`, `8 * p.nozzle`), `Angle` (`45.deg()`), `Area` (`120.mm2()`), `Volume`.
- **Roles** (all implement `Copy` and `trait Shape`):
  - `Solid`: printed material (`cuboid`, `cube`, `cylinder`, `sphere`, `extrude`, `revolve`).
  - `Void`: negative cutout (`cuboid_void`, `hole`, `cell.slot_through(solid)`). Subtracting a `Void` with zero overlap emits an `UnusedCutout` warning.
  - `KeepOut`: protected clearance envelope omitted from 3MF export and automatically checked for disjointness in `Assembly` space.
- **Dual coordinate spaces**:
  - `Assembly`: in-use mating coordinates (runs `keepout_disjoint` and `min_clearance`).
  - `Plate`: build-bed coordinates (`OnBed`, `Placement::FlipZ`, `Placement::RightOf { gap }`). Printability checks and 3MF export run here.

## Tier-1 FDM Checks

Attach checks with `check!(body, [...])`:

- `single_shell()` — exactly 1 connected mesh shell
- `no_floating_shells()` — every shell contacts the build plate at `layer_h * 0.5`
- `no_hanging_islands()` — bottom-up Z-slice sweep catches mid-air keystones
- `max_overhang(45.deg())` — flags downward triangles steeper than limit
- `min_bed_contact(120.mm2())` — bed adhesion area at `z = 0.05 mm`
- `min_clearance(other, 0.4.mm())` — `parry3d-f64` BVH distance + intersection check
- `keepout_disjoint()` — zero overlap between solids and `KeepOut` volumes
- `min_wall_thickness(2 * p.nozzle)` — inward BVH raycasts + 2D slice erosion

Escape hatch (always surfaced transparently in `fab verify`):

```rust
allow_check("max_overhang", "1-layer sacrificial bridge", || { /* ... */ });
```

## Constraint Solvers

- **`LayoutSolver` (`kasuari`)**: 3D axis-aligned linear box constraints with `#[track_caller]` attribution and greedy deletion minimal unsatisfiable core extraction on conflict.
- **`Sketch2d` (`sketch-solver`)**: 2D nonlinear geometric sketch solver (`fix`, `horizontal`, `vertical`, `length`, `distance`, `parallel`, `perpendicular`) lowering closed loops to Manifold `CrossSection`.

## Procedural DST (`fabio::rand`)

- Wrap stochastic choices in `random_part("name", || { ... })`.
- Calling `rand::*` inside pure `part("name", args, || { ... })` panics immediately with a clear diagnostic.
- Available discrete draws: `rand::int`, `rand::step`, `rand::layers`, `rand::walls`, `rand::choose`, `rand::bool`.

## CLI Workflow

```bash
fab check bracket --json
fab verify vented_panel --budget 2000 --json
fab inspect bracket --z-slice 2.0 --json
fab render bracket --sheet --out bracket.png
fab export enclosure --out enclosure.3mf --paranoid
fab mcp --workspace .
```

Exit codes: `0` pass, `1` solver/geometric/invariant failure, `2` compile error, `3` internal/IO error.
