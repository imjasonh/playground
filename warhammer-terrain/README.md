# Warhammer 40,000 (11th Edition) Multi-Faction BOSL2 Terrain Generator

Procedural, support-free FDM (≤45° overhangs), watertight Warhammer 40,000 11th Edition terrain generators supporting all 5 Event Companion footprint archetypes, 7 faction base styles, 4 stackable overlays, and wobble-free unglued slide-in decks.

## Architecture (v7 — BOSL2 + Manifold Backend)

```text
warhammer-terrain/
├── scad/
│   ├── terrain_main.scad       # Customizer entry point & CLI parameters
│   ├── core_11e.scad           # Footprints, 3-stage RUIN_SEVERITY, flat-pack nesting, wobble-free deck joint
│   ├── overlays.scad           # Stackable Tyranid, Jungle, Chaos, and Ork overlays
│   └── styles/
│       ├── gothic.scad         # BOSL2 "bricks" masonry, chamfered buttresses, open tracery & anchored crosses
│       ├── tau.scad            # Chamfered armor panels, louvers, teardrop/pill ports, hex_grid decks
│       ├── admech.scad         # Bulkhead ribs, flanged twin pipes, octagonal bays, diamond-plate decks
│       ├── necron.scad         # Stepped blackstone monoliths, tapered pylons, Gauss circuit channels
│       ├── ork.scad            # Bolted scrap plates, wave_ribs cladding, sawtooth "dag" trim
│       ├── chaos.scad          # Rough stonework, barbed chevron arches, 8-pointed stars, blunted spikes
│       └── aeldari.scad        # Bezier ogee arches, curved wraithbone fins, spirit-stone sockets
├── terrain_generator.scad      # Auto-generated single-file MakerWorld bundle (via bundle_makerworld.py)
├── bundle_makerworld.py        # Flattens scad/ into single-file terrain_generator.scad (preserves BOSL2 includes)
├── validate_stl.py             # Automated watertight, connected-component, overhang & bed-fit validator
├── render_audit.sh             # Rebuilds MakerWorld bundle and runs full v7 + RUIN_SEVERITY audits
└── generate_terrain.py         # Earlier Python (manifold3d) prototype
```

## Key Features

- **5 official 11th Ed archetypes + dovetail templates:** `large_L_ruin`, `angled_center_ruin`, `medium_corner_ruin`, `long_wall_strip`, `short_light_barricade`, and `footprint_template` (with `MIRROR_PIECE` and `SPLIT_TEMPLATE`).
- **7 mix-and-match `BASE_STYLE` presets:** `gothic`, `tau`, `admech`, `necron`, `ork`, `chaos`, `aeldari`.
- **4 stackable overlays (`0.0`–`1.0` sliders):**
  - `TYRANID_INFESTATION` — localized BOSL2 `metaballs()` creep mounds, ribbed chitin chimneys, and `path_sweep()` tendrils
  - `JUNGLE_OVERGROWTH` — gnarled bezier roots, ≥45° climbing vines, and rough moss cushions
  - `CHAOS_CORRUPTION` — shell craters, 8-pointed star medallions, and blunted roofline spikes (≥2.4 mm tips, breach-clamped)
  - `ORK_LOOTING` — crooked bolted scrap plates, `wave_ribs` lean-tos, and sawtooth "dag" trim
- **Wobble-free unglued upper deck:** Continuous 45° interior ledger + 16 mm corbel brackets + tapered horizontal guide ridges + a 45° anti-lift wall wedge rail (0.25 mm vertical play) so unglued decks sit dead-flat for transport.
- **3-stage `RUIN_SEVERITY` (`0.0` → `1.0`):** `0.0` = mostly intact full-height architecture, `0.5` = battle-damaged ruin, `1.0` = shattered skeletal shell (while keeping deck retention and ≤46 mm breach zones intact).
- **`DETAIL_MODE = "draft" | "final"`:** Toggle off BOSL2 wall heightfield textures for fast interactive previews (`< 3 s`), or enable full relief for STL export.
- **Standardized kitbash plaque sockets (`ADD_PLAQUE_SOCKETS`):** Recessed 12×12 mm octagonal mounting frames on exterior spandrels for glued plastic bits or STL emblems.

## Requirements

- **OpenSCAD 2026+ with Manifold backend** (`--backend=Manifold`) — required for fast `textured_tile()` and `metaballs()` evaluation.
- **[BOSL2](https://github.com/BelfrySCAD/BOSL2/)** (tested against commit `e3d3317`) installed in OpenSCAD's `libraries/BOSL2/` directory.

## Usage

### Modular Entry Point (`scad/terrain_main.scad`)
```bash
openscad --backend=Manifold -o jungle_tau.stl \
  -D 'PIECE_TYPE="large_L_ruin"' \
  -D 'BASE_STYLE="tau"' \
  -D 'JUNGLE_OVERGROWTH=0.8' \
  -D 'DETAIL_MODE="final"' \
  -D 'PRINT_LAYOUT="flat_pack"' \
  -D 'INCLUDE_FOOTPRINT_PREVIEW=false' \
  scad/terrain_main.scad
```

### Single-File MakerWorld Bundle
After editing files under `scad/`, regenerate the single-file bundle:
```bash
python3 bundle_makerworld.py
```

### Automated Validation & Audits
```bash
# Run full rebuild + 16-model multi-faction/overlay audit + 15-model RUIN_SEVERITY sweep
./render_audit.sh

# Or run individual checks:
python3 validate_stl.py --v7-audit
python3 validate_stl.py --severity-suite
python3 validate_stl.py --expected-parts 2 my_model.stl
```
