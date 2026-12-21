# Warhammer 40,000 (11th Edition) Procedural Gothic Terrain

Procedural, support-free FDM (≤45° overhangs), watertight Gothic terrain generators matching the 5 Warhammer 40,000 11th Edition Event Companion footprint archetypes (plus printable dovetail footprint templates).

## Files

- **`terrain_generator.scad`** — Self-contained OpenSCAD generator compatible with OpenSCAD Customizer and MakerWorld's Parametric Model Maker. Covers all 5 footprint archetypes (`large_L_ruin`, `angled_center_ruin`, `medium_corner_ruin`, `long_wall_strip`, `short_light_barricade`) and split/unsplit `footprint_template`, with 4 architectural orders, 6 macro silhouette profiles, and 220×220 mm flat-pack deck nesting.
- **`generate_terrain.py`** — Experimental v6 Python prototype (`manifold3d` + `numpy` + `trimesh`) exploring a variable-width Structural Bay Graph (Vaulted Cathedral, Half-Barricaded Breach, Sector Mechanicus Conduit, Fortress Casemate, Shrine Reliquary, Collapsed Crater), open ground-floor Gothic tracery windows (optional `--solid-ground`), pier-mounted access ladders, multi-layer fractured decks with exposed girders, correlated rubble spills, and mesh-level organic stone weathering.

## Usage

### OpenSCAD / MakerWorld
Open `terrain_generator.scad` in OpenSCAD (or upload to MakerWorld's Parametric Model Maker), pick `PIECE_TYPE`, `SEED`, `RUIN_SEVERITY`, and `PRINT_LAYOUT`, and export STL.

```bash
openscad -o large_L_42.stl \
  -D 'PIECE_TYPE="large_L_ruin"' \
  -D 'PRINT_LAYOUT="flat_pack"' \
  -D 'SEED=42' \
  -D 'INCLUDE_FOOTPRINT_PREVIEW=false' \
  terrain_generator.scad
```

### Python v6 Prototype
```bash
pip install manifold3d numpy trimesh
python3 generate_terrain.py --piece large_L_ruin --seed 42 --layout flat_pack -o large_L_42.stl
# Add --solid-ground to seal ground-floor windows for competitive LoS blocking
```
