#!/usr/bin/env python3
"""Build a single-page transparent UV-DTF gang sheet from the native 36x36 tiles.

Pure white (#FFFFFF) becomes fully transparent so white tile blanks show
through instead of printing a white ink box. Scaling is nearest-neighbor, so
every output pixel is either fully opaque palette color or fully transparent.

Usage: python3 make_gang_sheet.py [--width-in 22] [--height-in 12]
"""

import argparse
import csv
import json
from pathlib import Path

from PIL import Image, ImageDraw

HERE = Path(__file__).resolve().parent
TILES = HERE.parent
DPI = 300
# 0.75 in = 19.05 mm square art, on a 1.0 in grid (0.25 in cutting gap).
ART_PX = 225
PITCH_PX = 300
SRC_PX = 36
WHITE = (255, 255, 255)
MIN_LINE_MM = 0.5


def load_face(stem):
    src = Image.open(TILES / "1x" / f"{stem}.png").convert("RGB")
    assert src.size == (SRC_PX, SRC_PX), (stem, src.size)
    rgba = Image.new("RGBA", src.size, (0, 0, 0, 0))
    for y in range(SRC_PX):
        for x in range(SRC_PX):
            c = src.getpixel((x, y))
            if c != WHITE:
                rgba.putpixel((x, y), c + (255,))
    return rgba.resize((ART_PX, ART_PX), Image.NEAREST)


def build_layout(capacity):
    manifest = json.loads((TILES / "manifest.json").read_text())
    faces = [t for t in manifest["tiles"] if t["id"] != "back"]
    play = [t for t in faces if t["count"] > 0]

    layout = []
    for t in play:
        layout += [(t["id"], "nmjl_152")] * t["count"]
    # 160-tile retail extras.
    layout += [("joker", "retail_160")] * 2
    layout += [("blank", "retail_160")] * 6
    if len(layout) > capacity:
        raise SystemExit(f"sheet holds {capacity} tiles, need {len(layout)}")

    spare_cycle = [t["id"] for t in play]
    i = 0
    while len(layout) < capacity:
        layout.append((spare_cycle[i % len(spare_cycle)], "spare"))
        i += 1
    return layout


def min_opaque_run(sheet):
    """Shortest horizontal or vertical run of opaque pixels, in device pixels."""
    alpha = sheet.getchannel("A")
    w, h = alpha.size
    px = alpha.load()
    best = None
    for horizontal in (True, False):
        outer, inner = (h, w) if horizontal else (w, h)
        for o in range(outer):
            run = 0
            for i in range(inner + 1):
                on = i < inner and (px[i, o] if horizontal else px[o, i]) > 0
                if on:
                    run += 1
                elif run:
                    best = run if best is None else min(best, run)
                    run = 0
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--width-in", type=int, default=22)
    ap.add_argument("--height-in", type=int, default=12)
    args = ap.parse_args()

    cols, rows = args.width_in, args.height_in
    width, height = cols * PITCH_PX, rows * PITCH_PX
    margin = (PITCH_PX - ART_PX) // 2
    layout = build_layout(cols * rows)

    cache = {}
    sheet = Image.new("RGBA", (width, height), (0, 0, 0, 0))
    preview = Image.new("RGB", (width, height), WHITE)
    guides = ImageDraw.Draw(preview)
    rows_csv = []
    for n, (stem, role) in enumerate(layout):
        r, c = divmod(n, cols)
        x, y = c * PITCH_PX + margin, r * PITCH_PX + margin
        face = cache.setdefault(stem, load_face(stem))
        sheet.paste(face, (x, y))
        preview.paste(face, (x, y), face)
        guides.rectangle((x, y, x + ART_PX - 1, y + ART_PX - 1), outline=(200, 200, 200))
        rows_csv.append({"row": r + 1, "col": c + 1, "tile": stem, "role": role})

    # Transparent pixels carry no color, which some RIPs otherwise print faintly.
    clear = Image.new("RGBA", sheet.size, (0, 0, 0, 0))
    sheet = Image.composite(sheet, clear, sheet.getchannel("A"))
    hist = sheet.getchannel("A").histogram()
    assert not any(hist[1:255]), "semi-transparent pixels in sheet"

    run = min_opaque_run(sheet)
    run_mm = run / DPI * 25.4
    assert run_mm >= MIN_LINE_MM, f"thinnest stroke {run_mm:.3f} mm < {MIN_LINE_MM} mm"

    name = f"taipei_uvdtf_{cols}x{rows}in_300dpi"
    sheet.save(HERE / f"{name}.png", dpi=(DPI, DPI), optimize=True)
    preview.resize((width // 6, height // 6), Image.LANCZOS).quantize(64).save(
        HERE / f"{name}_preview.png", optimize=True
    )
    with open(HERE / f"{name}_layout.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["row", "col", "tile", "role"])
        w.writeheader()
        w.writerows(rows_csv)

    counts = {}
    for _, role in layout:
        counts[role] = counts.get(role, 0) + 1
    print(f"{name}.png: {width}x{height}px @ {DPI} DPI, {len(layout)} tiles {counts}")
    print(f"thinnest stroke: {run}px = {run_mm:.3f} mm")


if __name__ == "__main__":
    main()
