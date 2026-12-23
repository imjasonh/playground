# UV-DTF Gang Sheet (22 × 12 in)

`taipei_uvdtf_22x12in_300dpi.png` is a single-page print file ready to upload to a UV-DTF gang sheet service.

![Gang sheet preview with cut guides](taipei_uvdtf_22x12in_300dpi_preview.png)

The preview above is drawn on white with gray cut guides. The print file itself has no background and no guides.

## File specs

| | |
|---|---|
| Canvas | 22 × 12 in, 6600 × 3600 px, 300 DPI, RGBA PNG (sRGB) |
| Background | Fully transparent. Pure white tile interiors are transparent too, so the white blank shows through instead of a white ink box. |
| Tile art | 0.75 × 0.75 in (19.05 mm) square, 225 px, nearest-neighbor from the native 36 × 36 px art with no anti-aliasing and no semi-transparent pixels |
| Grid | 22 × 12 cells on a 1.0 in pitch, so there is a 0.25 in (6.35 mm) gap between tiles for cutting |
| Orientation | Right-reading (not mirrored) |
| Thinnest stroke | 1 source pixel = 6–7 device px = 0.51–0.59 mm, which meets the 0.5 mm minimum for UV-DTF |

## Contents (264 tiles)

| Role | Count |
|---|---:|
| 152-tile NMJL set (rows 1–7) | 152 |
| 160-tile retail extras: 2 Jokers + 6 Blanks | 8 |
| Spares: one of each play face in order, repeated until the sheet is full | 104 |

`taipei_uvdtf_22x12in_300dpi_layout.csv` lists the tile in every row and column.

## Ordering notes

- **Color mode**: the PNG is RGB. Ninja Transfers takes RGB directly. DTF Print House asks for CMYK, so let them convert it or ask them to. The Windows VGA palette uses pure `#00FF00`, `#00FFFF` and `#FF00FF`, which are outside CMYK gamut and will print slightly duller. Check the Green Dragon, Joker and Winter tiles on the proof.
- **Cut guides**: none are printed. Cut midway between tiles; each tile has 0.125 in of clearance on every side.
- **Other sheet sizes**: regenerate with `python3 make_gang_sheet.py --width-in 22 --height-in 24` (requires Pillow). The 160 set tiles always come first and spares fill whatever is left.
