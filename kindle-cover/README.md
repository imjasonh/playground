# Kindle Library Cover

Parametric OpenSCAD model of a **library-bound hardcover** e-reader case that
prints **upright as a single print-in-place piece** on a **Bambu Lab A1 mini**
(180 × 180 × 180 mm) with no supports and no assembly hardware.

Inspired by [NEDCC library binding guidelines](https://www.nedcc.org/free-resources/preservation-leaflets/7.-conservation-procedures/7.1-guidelines-for-library-binding),
the model bakes the buckram texture, French-groove hinges, raised spine hubs,
and debossed typography directly into the geometry rather than relying on slicer
fuzzy-skin tricks.

## Features

- **Single-piece print-in-place**: two vertical cylindrical French-groove hinges
  (printed in XY for smooth rotation) connect the front cover, rounded spine,
  and back cover.
- **Bambu A1 mini fit (≤ 180 × 180 × 180 mm)**: stands upright in a 60° V-open
  footprint (~155 × 135 mm) for rock-solid bed-slinger stability, with
  `constrain_build_z = true` auto-clamping top/bottom board squares so total Z
  stays ≤ 179.2 mm.
- **100% support-free**: horizontal weft ribs, raised spine hubs, top cradle
  corner stops, and fore-edge snap-clip cutouts all use 45° self-supporting
  ramps.
- **Baked-in library binding details**:
  - Procedural woven buckram relief framed by a blind-stamped border
  - Rounded spine with four raised false hubs, debossed spine title, and
    recessed call-number label patch
  - Debossed front-cover title plaque
  - Recessed inner endpaper frame and optional 6 × 1.5 mm auto-wake magnet
    pocket
- **Integrated compliant cradle**: spine-side C-channel + two flexible
  fore-edge snap-clip fingers + model-aware USB-C and power-button cutouts.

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

## Usage

Requires [OpenSCAD](https://openscad.org/) (2021.01+ with `Liberation Sans`
installed, or override `font_name`).

```bash
# Fast binary STL export (works quickly even on OpenSCAD 2021.01 CGAL)
python3 export_stl.py --preset paperwhite_13 -o stl/kindle_paperwhite_13th_gen_library_cover.stl

# Direct OpenSCAD export (recommended with OpenSCAD 2024+ --backend=manifold)
openscad --backend=manifold -o kindle_paperwhite_13th_gen_library_cover.stl \
  -D 'pose="print"' \
  -D 'device_preset="paperwhite_13"' \
  library_cover.scad

# Export for Kindle Basic 2026 with custom spine/cover text
openscad -o kindle_basic_2026.stl \
  -D 'device_preset="kindle_2026"' \
  -D 'spine_title="COLLECTED WORKS"' \
  -D 'cover_title="FIELD NOTES"' \
  -D 'call_number_1="PS35"' \
  -D 'call_number_2=".A12"' \
  library_cover.scad

# Custom e-reader dimensions on a larger 256 mm printer (full 3.5 mm vertical squares)
openscad -o custom_reader.stl \
  -D 'device_preset="custom"' \
  -D 'custom_w=130.0' -D 'custom_h=178.0' -D 'custom_t=7.5' \
  -D 'constrain_build_z=false' \
  library_cover.scad
```

For fast interactive preview in the OpenSCAD Customizer (`Window > Customizer`),
set `enable_weave = false` while adjusting dimensions and text, then re-enable
`enable_weave = true` before exporting the STL.

## Pre-generated STL

A ready-to-slice STL for the **Kindle Paperwhite 13th Gen (2026)** is checked
in at [`stl/kindle_paperwhite_13th_gen_library_cover.stl`](stl/kindle_paperwhite_13th_gen_library_cover.stl).

## Printing tips (Bambu A1 mini)

- **Orientation**: import as-is (`Z = 0` is the bottom edge of the book,
  standing upright in a 60° V-open pose).
- **Supports**: **Off** (all overhangs are ≤ 45°).
- **Brim**: **Outer brim 5–8 mm** recommended for tall upright stability on a
  bed-slinger.
- **Material & layer height**: Matte PLA or PETG, 0.4 mm nozzle, **0.16 mm**
  layer height, 3 walls, 15% gyroid infill.
- **After printing**: gently flex both French-groove hinges along their length
  to break the vertical hinge clearances free. Slide the Kindle's left edge into
  the spine-side C-channel first, then press the right edge past the two
  compliant fore-edge snap clips.
- **Optional auto-wake magnet**: test polarity against the Kindle's sleep sensor
  first, then press-fit or glue a 6 × 1.5 mm neodymium magnet into the circular
  pocket on the inside of the front cover.

## Declared clearances & tuning (`profile_measured = false`)

The default clearances in `library_cover.scad` are **declared defaults** for a
0.4 mm nozzle (not yet measured on your specific printer/filament):

| Parameter | Default | Controls |
|---|---|---|
| `clearance_close` | `0.25 mm` | Per-side clearance inside the e-reader cradle |
| `clearance_slide` | `0.30 mm` | Radial clearance inside the vertical print-in-place hinge barrels |
| `hinge_clear_z` | `0.35 mm` | Vertical air gap between alternating hinge knuckles |
| `clearance_press` | `0.20 mm` | Diametral clearance on the 6 mm magnet pocket |
| `xy_expansion` | `0.00 mm` | Global per-side horizontal expansion compensation |

If the first test print feels slightly tight on the hinges or cradle, bump
`xy_expansion=0.05` (or adjust `clearance_slide` / `clearance_close` directly
via `-D`) and set `profile_measured = true` once dialed in.

## Tests

```bash
python3 kindle-cover/library_cover_test.py
```
