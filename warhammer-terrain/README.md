# Warhammer 40,000 (11th Edition) Procedural Gothic Terrain

Procedural, support-free FDM (≤45° overhangs), watertight Gothic terrain generators matching the 5 Warhammer 40,000 11th Edition Event Companion footprint archetypes (plus printable dovetail footprint templates).

## Files

- **`terrain_generator.scad` (v6 MakerWorld Edition)** — Single self-contained OpenSCAD file ready for OpenSCAD Customizer and MakerWorld's Parametric Model Maker. Covers all 5 footprint archetypes (`large_L_ruin`, `angled_center_ruin`, `medium_corner_ruin`, `long_wall_strip`, `short_light_barricade`) and split/unsplit `footprint_template`, with:
  - Variable-width Structural Bay Graph (`32–46 mm` bays) with per-bay architectural roles (open Gothic tracery windows, half-barricaded portals with X-braced steel blast plates & tumbled blocks, Sector Mechanicus conduit bays with twin collared pipes/louvres/valve manifold, Fortress Casemates, and open Shrine Cross windows)
  - Open ground-floor & upper-floor Gothic windows by default (`SOLID_GROUND_WINDOWS = false`; toggle `true` for tournament Solid LoS blocking)
  - Pier-mounted riveted steel access ladder (`ADD_ACCESS_LADDER`), tiered Gothic corbels, and multi-layer fractured upper deck with exposed structural steel girder stubs (≤220×220 mm `flat_pack`)
  - Physically correlated rubble spills + fallen octagonal column drums, plus OpenSCAD-native ashlar stone block relief & multi-faceted shell craters
  - Pieces sized like the Battlefields: Armageddon ruins that the Event Companion layouts place on each terrain area. In `assembled` layout, each piece stands at least `FOOTPRINT_EDGE_CLEARANCE` (0.5") inside its area, so models can still step onto the area around it. The `angled_center_ruin` sits in the tall end of the official 8" × 11.5" wedge polygon.
- **`generate_terrain.py`** — Experimental Python (`manifold3d` + `numpy` + `trimesh`) prototype that adds post-boolean triangle refinement and organic per-vertex ferrocrete stone displacement/edge-chipping.
- **`validate_stl.py`** — Automated STL mesh validator that checks 2-manifold watertightness, exact connected-component count (catching both floating islands and sealed internal cavities), `Z = 0` bed seating, ≤220×220 mm flat-pack envelope, and >48° FDM overhang area across all 5 archetypes.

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

### Automated Zero-Floating-Island Validation
```bash
# Validate a single STL (expected-parts=2 for flat_pack ruins with slide-in deck, 1 otherwise)
python3 validate_stl.py --expected-parts 2 large_L_42.stl

# Export & validate all 5 OpenSCAD archetypes across 4 seeds (20 STLs)
python3 validate_stl.py --suite

# Sweep RUIN_SEVERITY 0.0, 0.5, and 1.0 (15 STLs)
python3 validate_stl.py --severity-suite

# Check each assembled piece stays 0.5" inside its official terrain area (40 renders)
python3 validate_stl.py --footprint-suite
```

### Python Prototype (with Mesh-Level Organic Weathering)
```bash
pip install manifold3d numpy trimesh
python3 generate_terrain.py --piece large_L_ruin --seed 42 --layout flat_pack -o large_L_42.stl
# Add --solid-ground to seal ground-floor windows for competitive LoS blocking
```
