# Kindle Library Cover

Parametric OpenSCAD model of a **library-bound hardcover** e-reader case that
prints **flat in 3 support-free pieces** on a **Bambu Lab A1 mini**
(180 × 180 × 180 mm) and assembles with two lengths of standard **1.75 mm
filament** as hinge pins inside the French grooves.

Inspired by [NEDCC library binding guidelines](https://www.nedcc.org/free-resources/preservation-leaflets/7.-conservation-procedures/7.1-guidelines-for-library-binding),
the model bakes the buckram texture, French-groove hinges, raised spine hubs,
and parametric debossed typography directly into the geometry.

## Why 3 flat pieces + 1.75 mm filament pins?

- **Zero Z-wobble, zero supports, zero brim needed**: every piece is ≤ 12 mm
  tall and rests dead-flat on `Z = 0`, fitting on **2 Bambu A1 mini plates**:
  - **Plate 1**: Front Cover + Spine (`~169 × 179.2 × 8.5 mm`)
  - **Plate 2**: Back Cover + Integrated Cradle (`~140 × 179.2 × 11.9 mm`)
- **Impossible-to-fuse hinges**: horizontal 45° teardrop bores print
  support-free and accept standard 1.75 mm filament pins for smooth 180°+
  rotation.
- **Crisp XY buckram & typography**: the front cover prints outer-face-up for
  full XY nozzle resolution on the woven buckram relief and debossed lettering.
- **Easy two-tone binding & fast iteration**: print the spine in a contrasting
  color with zero AMS purge waste, or tweak cradle fit without reprinting the
  front cover and spine.

## Device presets

| `device_preset` | Model | Dimensions (W × H × T) | Power button |
|---|---|---|---|
| `paperwhite_13` *(default)* | Kindle Paperwhite 13th Gen / Colorsoft (2026) | 126.8 × 174.7 × 6.8 mm | Upper-right edge |
| `paperwhite_12` | Kindle Paperwhite 12th Gen / Colorsoft (2024) | 127.6 × 176.7 × 7.8 mm | Bottom edge |
| `paperwhite_11` | Kindle Paperwhite 11th Gen (2021) | 124.6 × 174.2 × 8.1 mm | Bottom edge |
| `kindle_2026` | Kindle Basic 13th Gen 6″ (2026) | 108.0 × 152.8 × 6.85 mm | Upper-right edge |
| `kindle_2024` | Kindle Basic 11th Gen 6″ (2022/2024) | 108.6 × 157.8 × 8.0 mm | Bottom edge |
| `kobo_clara` | Kobo Clara BW / Colour (2024) | 112.0 × 160.0 × 9.2 mm | Back (no rim cutout) |
| `custom` | Any e-reader via `custom_w`, `custom_h`, `custom_t`, `custom_corner_r`, `custom_pwr_pos` | User-defined | Configurable |

## Pre-generated STLs (Kindle Paperwhite 13th Gen / 2026)

Ready to drop straight into Bambu Studio for the A1 mini:

1. **Plate 1** (can be placed side-by-side on one 180 × 180 mm plate):
   - [`stl/paperwhite_13_front_cover.stl`](stl/paperwhite_13_front_cover.stl)
   - [`stl/paperwhite_13_spine.stl`](stl/paperwhite_13_spine.stl)
2. **Plate 2**:
   - [`stl/paperwhite_13_back_cover_cradle.stl`](stl/paperwhite_13_back_cover_cradle.stl)

## Usage

Requires [OpenSCAD](https://openscad.org/) (2021.01+ with `Liberation Sans`
installed, or override `font_name`).

```bash
# Export all 3 binary STLs quickly (works fast even on OpenSCAD 2021.01 CGAL)
python3 export_stl.py --preset paperwhite_13

# Direct OpenSCAD export with custom front/spine text (recommended with OpenSCAD 2024+ --backend=manifold)
openscad --backend=manifold -o my_front.stl \
  -D 'part="front"' \
  -D 'device_preset="paperwhite_13"' \
  -D 'cover_title="FIELD NOTES"' \
  -D 'cover_subtitle="VOL. I"' \
  library_cover.scad
```

Setting `cover_title = ""` and `cover_subtitle = ""` automatically hides the
smooth title plaque so the woven buckram covers the entire front panel.

## Printing & assembly (Bambu A1 mini)

- **Orientation**: import all 3 STLs as-is (`Z = 0` flat on the bed).
- **Supports**: **Off** (all overhangs and teardrop hinge bores are ≤ 45°).
- **Brim**: **Off** (low-profile flat plates adhere cleanly on Textured PEI).
- **Material & layer height**: Matte PLA or PETG, 0.4 mm nozzle, **0.16 mm**
  layer height, 3 walls, 15% gyroid infill.
- **Assembly (~2 minutes)**:
  1. Align the front cover knuckles with the right side of the spine and push a
     ~185 mm length of straight **1.75 mm filament** all the way through the
     teardrop bores.
  2. Repeat for the back cover + cradle on the left side of the spine.
  3. Trim the filament ends flush and lightly mushroom each end with a warm
     soldering iron (or a tiny dab of CA glue) so the pins stay captive.
  4. Slide the Kindle's left edge into the spine-side C-channel first, then
     press the right edge past the two compliant fore-edge snap clips.
  5. *(Optional)* Test polarity against the Kindle's sleep sensor, then
     press-fit or glue a 6 × 1.5 mm neodymium magnet into the circular pocket
     on the inside of the front cover.

## Declared clearances & tuning (`profile_measured = false`)

The default clearances in `library_cover.scad` are **declared defaults** for a
0.4 mm nozzle (not yet measured on your specific printer/filament):

| Parameter | Default | Controls |
|---|---|---|
| `clearance_close` | `0.25 mm` | Per-side clearance inside the e-reader cradle |
| `clearance_slide` | `0.30 mm` | Radial clearance around the 1.75 mm filament hinge pins (`bore_d = 2.35 mm`) |
| `hinge_clear_axial` | `0.40 mm` | Axial gap between alternating hinge knuckles |
| `clearance_press` | `0.20 mm` | Diametral clearance on the 6 mm magnet pocket |
| `xy_expansion` | `0.00 mm` | Global per-side horizontal expansion compensation |

If the first test print feels slightly tight on the filament pins or cradle,
bump `xy_expansion=0.05` (or adjust `clearance_slide` / `clearance_close` via
`-D`) and set `profile_measured = true` once dialed in.

## Tests

```bash
python3 kindle-cover/library_cover_test.py -v
```
