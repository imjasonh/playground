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
  - `Solid`: printed material (`cuboid`, `chamfered_cuboid`, `cube`, `cylinder`, `cylinder_segments`, `cylinder_tapered`, `sphere`, `extrude`, `extrude_options`, `revolve`, `Solid::union_all`, `Solid::subtract_all`, `Solid::mirror`, `Solid::hull`).
  - 2D `CrossSection` helpers: `rect_section`, `rounded_rect_section`, `stadium_section`, `regular_polygon_section`, `pointed_arch_section`, `circle_section`, `polygon_section`, `translate_section`, `rotate_section`, `section_union`, `section_difference`, `section_with_holes`, `sdf_rounded_rect`, `square_grid_points`, `hex_grid_points`.
  - `Void`: negative cutout (`cuboid_void`, `hole`, `hole_segments`, `extrude_void`, `cell.slot_through(solid)`). Subtracting a `Void` with zero overlap emits an `UnusedCutout` warning.
  - `KeepOut`: protected clearance envelope omitted from 3MF export and automatically checked for disjointness in `Assembly` space.
- **Dual coordinate spaces**:
  - `Assembly`: in-use mating coordinates (runs `keepout_disjoint`, `min_clearance`, and `within_footprint`).
  - `Plate`: build-bed coordinates (`OnBed`, `Placement::FlipZ`, `Placement::RightOf { gap }`, `RigidTransform::from_parts`). Printability checks (`fits_bed`, `expected_shells`, `min_plate_clearance`) and 3MF/STL export run here.

## Tier-1 FDM Checks

Attach checks with `check!(body, [...])`:

- `watertight()` — strict 2-manifold half-edge pairing and manifold kernel status check
- `single_shell()` / `expected_shells(n)` — verifies exact connected shell count (1 for monoliths, `n` for flat-pack multi-part plates)
- `no_floating_shells()` — every shell contacts the build plate and sits flush at `z0 = 0 ± 0.05 mm`
- `no_sealed_voids(0.5.mm3())` — detects trapped negative-volume internal air pockets
- `no_hanging_tips()` — O(V+F) stalactite detector catching downward vertices starting in mid-air
- `no_hanging_islands()` — layer-by-layer Z-slice sweep catching empty layers and unsupported islands outside 45° step-out reach
- `max_overhang(45.deg())` — flags downward triangles steeper than limit (exempting supported bridges & arched slots within `p.max_bridge`)
- `min_bed_contact(120.mm2())` — bed adhesion area at `z = 0.05 mm`
- `min_clearance(other, 0.4.mm())` — `parry3d-f64` BVH distance + intersection check
- `min_plate_clearance(3.mm())` — verifies separation between flat-packed parts on the build plate
- `keepout_disjoint()` — zero overlap between solids and `KeepOut` volumes
- `min_wall_thickness(2 * p.nozzle)` — opposing-normal inward BVH raycasts + multi-height 2D slice erosion
- `within_footprint(poly_mm, 12.7.mm())` — verifies every XY vertex stays inside a convex 2D footprint polygon with required edge margin
- `fits_bed()` — verifies the plate fits inside `Printer::current().bed_size` (also enforced automatically)

Escape hatch (always surfaced transparently in `fab verify`):

```rust
allow_check("max_overhang", "1-layer sacrificial bridge", || { /* ... */ });
```

## Constraint Solvers

- **`LayoutSolver` (`kasuari`)**: 3D axis-aligned linear box constraints (`fix_min`, `fix_max`, `require_min_extent`, `require_max_extent`, `require_min_gap`, `require_inside`, `require_centered_on`) with `#[track_caller]` attribution, dual-probe unconstrained axis warnings, and greedy deletion minimal unsatisfiable core extraction on conflict.
- **`Sketch2d` (`sketch-solver`)**: 2D nonlinear geometric sketch solver (`fix`, `coincident`, `horizontal`, `vertical`, `length`, `distance`, `parallel`, `perpendicular`, `tangent`, `equal`, `radius`, `angle`) lowering closed CCW-normalized loops to Manifold `CrossSection`.

## Procedural DST (`fabio::rand`)

- Wrap stochastic choices in `random_part("name", || { ... })`.
- Calling `rand::*` inside pure `part("name", args, || { ... })` panics immediately with a clear diagnostic.
- Available discrete draws: `rand::int`, `rand::step`, `rand::layers`, `rand::walls`, `rand::choose`, `rand::bool`.
- Dynamic prefix-tree `ChoiceTape` exploration exhaustively verifies conditional branches and dependent ranges in parallel across CPU cores.

## CLI Workflow

Every command accepts either a built-in demo (`bracket`, `enclosure`, `hinge`, `vented_panel`) OR a path to any `.rs` file defining `pub fn build() -> BuildOutput`:

```bash
fab init my-part --template enclosure
fab check my-part/src/main.rs --json
fab verify vented_panel --budget 2000 --json
fab inspect hinge --distance hinge_leaf_a,hinge_leaf_b --z-slice 2.0 --json
fab render bracket --sheet --out bracket.png
fab render vented_panel --seed-grid 9 --out grid.png
fab export enclosure --out enclosure.3mf --paranoid
fab export enclosure --out enclosure.stl
fab mcp --workspace .
```

Exit codes: `0` pass, `1` solver/geometric/invariant failure, `2` compile error, `3` internal/IO error.
