# Warhammer 40,000 (11th Edition) Procedural Gothic Terrain

Procedural, support-free FDM (≤45° overhangs), watertight Gothic terrain generators matching the 5 Warhammer 40,000 11th Edition Event Companion footprint archetypes (plus printable dovetail footprint templates).

## Files

- **`terrain_generator.scad` (v6 MakerWorld Edition)** — Single self-contained OpenSCAD file ready for OpenSCAD Customizer and MakerWorld's Parametric Model Maker. Covers all 5 footprint archetypes (`large_L_ruin`, `angled_center_ruin`, `medium_corner_ruin`, `long_wall_strip`, `short_light_barricade`), the `light_corner_wall` that shares each large area and wedge with its dense ruin, and split/unsplit `footprint_template`, with:
  - Variable-width Structural Bay Graph (`32–46 mm` bays) with per-bay architectural roles (open Gothic tracery windows, half-barricaded portals with X-braced steel blast plates & tumbled blocks, Sector Mechanicus conduit bays with twin collared pipes/louvres/valve manifold, Fortress Casemates, and open Shrine Cross windows)
  - Open ground-floor & upper-floor Gothic windows by default (`SOLID_GROUND_WINDOWS = false`; toggle `true` for tournament Solid LoS blocking)
  - Pier-mounted riveted steel access ladder (`ADD_ACCESS_LADDER`), tiered Gothic corbels, and multi-layer fractured upper deck with exposed structural steel girder stubs (≤220×220 mm `flat_pack`)
  - Physically correlated rubble spills + fallen octagonal column drums, plus OpenSCAD-native ashlar stone block relief & multi-faceted shell craters
  - Pieces sized like the Battlefields: Armageddon ruins that the Event Companion layouts place on each terrain area. In `assembled` layout, each piece stands at least `FOOTPRINT_EDGE_CLEARANCE` (0.5") inside its area, so models can still step onto the area around it. The `angled_center_ruin` sits in the tall end of the official 8" × 11.5" wedge polygon.
  - A light corner wall (`light_corner_wall`) for each large area and wedge, like the low light L that the Event Companion layouts place beside each dense ruin. It stays under 2" tall. `LIGHT_WALL_AREA` picks the area: `large_rect` gives a 3" × 1.5–2" L in the corner opposite the dense ruin, and `angled_poly` gives a 1.5" × 1.5" L in the wedge's narrow end.
- **`generate_terrain.py`** — Experimental Python (`manifold3d` + `numpy` + `trimesh`) prototype that adds post-boolean triangle refinement and organic per-vertex ferrocrete stone displacement/edge-chipping.
- **`generate_board.py`** — Renders every piece one board needs, with a `manifest.json` that lists each STL, its seed, and how many copies to print.
- **`validate_stl.py`** — Automated STL mesh validator that checks 2-manifold watertightness, exact connected-component count (catching both floating islands and sealed internal cavities), `Z = 0` bed seating, ≤220×220 mm flat-pack envelope, and >48° FDM overhang area across all 6 archetypes.
- **`check_fit.py`** — Checks that each two-story ruin's printed deck fits its walls with no sanding: no overlap, at least 0.15 mm clearance, resting on the ledger, held down by its tabs, a drop-in and slide-in path that keeps the clearance at every step, and enough ledger contact on each wing for a glue joint. `--animate DIR` renders the assembly to a video.
- **`sweep.py`** — Renders many random pieces of every type at random ruin severities and seeds, runs the validator's checks, a slicer-style layer check, and the deck fit check on each, and writes a `results.json`. `--rerun` repeats only the failures of an earlier run.

## Usage

### OpenSCAD / MakerWorld
Upload `terrain_generator.scad` directly to MakerWorld's Parametric Model Maker (or open in OpenSCAD), pick `PIECE_TYPE`, `SEED`, `RUIN_SEVERITY`, `SOLID_GROUND_WINDOWS`, and `PRINT_LAYOUT`, and export STL.

```bash
openscad -o large_L_42.stl \
  -D 'PIECE_TYPE="large_L_ruin"' \
  -D 'PRINT_LAYOUT="flat_pack"' \
  -D 'SEED=42' \
  -D 'INCLUDE_FOOTPRINT_PREVIEW=false' \
  terrain_generator.scad
```

### A whole board

One board has 4 large areas, 2 wedges, 4 medium areas, 2 long strips, and 4 short strips: 22 terrain pieces (6 of them light corner walls) and 16 footprint templates.

```bash
# Every piece uses seed 42; each distinct piece renders once, and the manifest gives copies to print
python3 generate_board.py --out board --seed 42

# Each copy gets its own seed derived from 42, so no two ruins match
python3 generate_board.py --out board --seed 42 --vary-seeds --validate

# See the plan without rendering
python3 generate_board.py --vary-seeds --dry-run
```

`--validate` checks each flat-pack STL the same way `validate_stl.py` does, and checks that each part fits a 220 mm bed. With `--vary-seeds`, a copy that fails to render or validate is retried with another derived seed (`--retries`, default 2). Other options: `--severity`, `--layout assembled`, `--templates frame|solid|none`, `--no-split-templates`, `--jobs`, and `-D VAR=VALUE` for any other OpenSCAD parameter.

### Automated Zero-Floating-Island Validation
```bash
# Validate a single STL (expected-parts=2 for flat_pack ruins with slide-in deck, 1 otherwise)
python3 validate_stl.py --expected-parts 2 large_L_42.stl

# Repair an OpenSCAD 2021 export first, then validate it
python3 validate_stl.py --repair --expected-parts 2 large_L_42.stl

# Export & validate all 6 OpenSCAD archetypes across 4 seeds (28 STLs, both light wall sizes)
python3 validate_stl.py --suite

# Sweep RUIN_SEVERITY 0.0, 0.5, and 1.0 (18 STLs)
python3 validate_stl.py --severity-suite

# Check each assembled piece stays 0.5" inside its official terrain area, and that
# pieces sharing an area stay apart (56 cases, 72 checks)
python3 validate_stl.py --footprint-suite
```

OpenSCAD 2021's CGAL backend can leave a few non-manifold edges in a ruin: a
triangle listed twice with opposite winding (a zero-volume fin), or two solids that
touch along an edge. Its ASCII STL also keeps only six significant digits, which can
snap nearby edges together. `--repair`, `generate_board.py`, `sweep.py`, and the
suites rewrite each STL as binary STL with the fins removed and each contact split,
moving the copies 0.01 mm apart; the shape doesn't otherwise change. A part that
only hung on by such an edge then counts as a separate part, so the validator still
fails it. OpenSCAD's Manifold backend (in development snapshots from 2024) is built to
write manifold meshes, but these scripts haven't been run against it.

### Deck fit

The two-story ruins print their upper deck as a separate part. It drops in, slides
into the corner, and its tabs lock under the pocket roofs in the walls. `check_fit.py`
renders the walls and the deck in place (`DECK_POSE="installed"`) and tests the fit
with `manifold3d`:

```bash
# Both two-story ruins, seeds 42 7 1585 3079, severities 0, 0.5, and 1 (24 cases)
python3 check_fit.py

python3 check_fit.py --piece angled_center_ruin --seeds 42 --severities 1.0

# Also render the assembly to /tmp/asm/<piece>_s42_v50.mp4
python3 check_fit.py --piece large_L_ruin --seeds 42 --severities 0.5 --animate /tmp/asm
```

The check fails a deck that loses 0.15 mm of clearance anywhere on the drop and slide,
or that bears on the ledger over less than 300 mm² on either wing. The deck has 0.35 mm of vertical play
between the ledger and the pocket roofs, and slides at the middle of it.

### Python Prototype (with Mesh-Level Organic Weathering)
```bash
pip install manifold3d numpy trimesh
python3 generate_terrain.py --piece large_L_ruin --seed 42 --layout flat_pack -o large_L_42.stl
# Add --solid-ground to seal ground-floor windows for competitive LoS blocking
```
