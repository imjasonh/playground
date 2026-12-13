#!/usr/bin/env python3
"""Export compact binary STLs for the 3 flat-printed parts of library_cover.scad.

Generates:
  - <preset>_front_cover.stl        (Plate 1: flat, outer buckram & debossed title UP)
  - <preset>_spine.stl              (Plate 1: flat, outer curved spine & hubs UP)
  - <preset>_back_cover_cradle.stl  (Plate 2: flat, integrated snap-in cradle UP)

On OpenSCAD 2021.01 (CGAL-only), unioning the high-detail buckram polyhedra on the
front cover in CGAL Nef takes >10 minutes. This script exports the base geometry via
OpenSCAD with strict --hardwarnings validation and appends the exact matching
watertight plain-weave buckram polyhedra into a compact binary STL.
"""

from __future__ import annotations

import argparse
import math
import pathlib
import struct
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
SCAD_PATH = HERE / "library_cover.scad"

# Mirror of preset_spec() in library_cover.scad: (w, h, t)
PRESETS: dict[str, tuple[float, float, float]] = {
    "paperwhite_13": (126.8, 174.7, 6.8),
    "paperwhite_12": (127.6, 176.7, 7.8),
    "paperwhite_11": (124.6, 174.2, 8.1),
    "kindle_2026": (108.0, 152.8, 6.85),
    "kindle_2024": (108.6, 157.8, 8.0),
    "kobo_clara": (112.0, 160.0, 9.2),
}


def read_stl_triangles(path: pathlib.Path) -> list[tuple[tuple[float, float, float], ...]]:
    data = path.read_bytes()
    if len(data) >= 84:
        count = struct.unpack_from("<I", data, 80)[0]
        if 84 + count * 50 == len(data):
            tris = []
            off = 84
            for _ in range(count):
                v = struct.unpack_from("<9f", data, off + 12)
                tris.append(((v[0], v[1], v[2]), (v[3], v[4], v[5]), (v[6], v[7], v[8])))
                off += 50
            return tris

    tris = []
    verts: list[tuple[float, float, float]] = []
    for line in data.decode("utf-8", errors="replace").splitlines():
        s = line.strip()
        if s.startswith("vertex "):
            _, x, y, z = s.split()
            verts.append((float(x), float(y), float(z)))
            if len(verts) == 3:
                tris.append((verts[0], verts[1], verts[2]))
                verts = []
    return tris


def tri_normal(
    v0: tuple[float, float, float],
    v1: tuple[float, float, float],
    v2: tuple[float, float, float],
) -> tuple[float, float, float]:
    ux, uy, uz = v1[0] - v0[0], v1[1] - v0[1], v1[2] - v0[2]
    vx, vy, vz = v2[0] - v0[0], v2[1] - v0[1], v2[2] - v0[2]
    nx = uy * vz - uz * vy
    ny = uz * vx - ux * vz
    nz = ux * vy - uy * vx
    mag = math.sqrt(nx * nx + ny * ny + nz * nz)
    if mag < 1e-12:
        return (0.0, 0.0, 0.0)
    return (nx / mag, ny / mag, nz / mag)


def buckram_panel_flat_triangles(
    w_x: float,
    h_y: float,
    pitch: float,
    depth: float,
    cx: float,
    cy: float,
    z_top_base: float,
) -> list[tuple[tuple[float, float, float], ...]]:
    """Generate outward-facing CCW triangles matching buckram_relief_flat() in library_cover.scad."""
    step = pitch / 2.0
    nx = max(4, int(math.floor(w_x / step)))
    ny = max(4, int(math.floor(h_y / step)))
    dx = w_x / nx
    dy = h_y / ny
    z_back = -0.15

    def top_z(ix: int, iy: int) -> float:
        if ix == 0 or ix == nx or iy == 0 or iy == ny:
            return 0.02
        if ix % 2 == 0 and iy % 2 == 0:
            return depth
        if ix % 2 == 1 and iy % 2 == 1:
            return depth * 0.88
        return 0.04

    top_pts = [
        (cx - w_x / 2.0 + ix * dx, cy - h_y / 2.0 + iy * dy, z_top_base + top_z(ix, iy))
        for iy in range(ny + 1)
        for ix in range(nx + 1)
    ]

    perim_top = (
        [ix for ix in range(nx)]
        + [iy * (nx + 1) + nx for iy in range(ny)]
        + [ny * (nx + 1) + ix for ix in range(nx, 0, -1)]
        + [iy * (nx + 1) for iy in range(ny, 0, -1)]
    )
    n_top = len(top_pts)
    n_perim = len(perim_top)
    bot_perim_pts = [(top_pts[idx][0], top_pts[idx][1], z_top_base + z_back) for idx in perim_top]
    pts = top_pts + bot_perim_pts + [(cx, cy, z_top_base + z_back)]
    bot_center = n_top + n_perim

    # STL uses right-handed CCW outward normals
    tris: list[tuple[tuple[float, float, float], ...]] = []

    for iy in range(ny):
        for ix in range(nx):
            v00 = iy * (nx + 1) + ix
            v10 = v00 + 1
            v01 = (iy + 1) * (nx + 1) + ix
            v11 = v01 + 1
            tris.append((pts[v00], pts[v10], pts[v11]))
            tris.append((pts[v00], pts[v11], pts[v01]))

    for k in range(n_perim):
        kn = (k + 1) % n_perim
        t0, t1 = perim_top[k], perim_top[kn]
        b0, b1 = n_top + k, n_top + kn
        tris.append((pts[b0], pts[t1], pts[t0]))
        tris.append((pts[b0], pts[b1], pts[t1]))
        tris.append((pts[bot_center], pts[b1], pts[b0]))

    return tris


def generate_front_weave_triangles(
    preset: str,
    weave_pitch: float = 2.0,
    weave_depth: float = 0.30,
    constrain_build_y: bool = True,
    max_build_y: float = 180.0,
    has_title: bool = True,
) -> list[tuple[tuple[float, float, float], ...]]:
    dev_w, dev_h, _dev_t = PRESETS[preset]
    fit_clear = 0.25
    cradle_wall = 2.4
    board_t = 3.2
    board_overhang_h = 4.0
    board_overhang_v_target = 3.5
    min_ledge_v = 1.6
    barrel_r = 2.65
    groove_gap = 0.60
    border_margin = 5.5

    cav_w = dev_w + 2 * fit_clear
    cav_h = dev_h + 2 * fit_clear
    raw_h = cav_h + 2 * (min_ledge_v + board_overhang_v_target)
    board_h = min(raw_h, max_build_y - 1.6) if constrain_build_y else raw_h

    cradle_w = cav_w + 2 * cradle_wall
    board_w = cradle_w + board_overhang_h + 2.0

    # Matches translate([-(board_w - barrel_r) / 2, -board_h / 2, 0]) in part == "front"
    tx = -(board_w - barrel_r) / 2.0
    ty = -board_h / 2.0

    x_start = barrel_r + groove_gap
    panel_w = board_w - x_start
    panel_cx = x_start + panel_w / 2.0
    fw = panel_w - 2 * border_margin
    fh = board_h - 2 * border_margin

    if not has_title:
        return buckram_panel_flat_triangles(fw, fh, weave_pitch, weave_depth, tx + panel_cx, ty + board_h / 2.0, board_t)

    tris: list[tuple[tuple[float, float, float], ...]] = []
    cart_w = min(panel_w * 0.68, 82.0) + 1.6
    cart_h = 26.0 + 1.6
    y_frame_lo = border_margin
    y_frame_hi = board_h - border_margin
    y_cart_lo = board_h * 0.72 - cart_h / 2.0
    y_cart_hi = board_h * 0.72 + cart_h / 2.0
    side_w = (fw - cart_w) / 2.0

    h_bot = y_cart_lo - y_frame_lo
    if h_bot > weave_pitch:
        tris.extend(
            buckram_panel_flat_triangles(fw, h_bot, weave_pitch, weave_depth, tx + panel_cx, ty + y_frame_lo + h_bot / 2.0, board_t)
        )
    h_top = y_frame_hi - y_cart_hi
    if h_top > weave_pitch:
        tris.extend(
            buckram_panel_flat_triangles(fw, h_top, weave_pitch, weave_depth, tx + panel_cx, ty + y_cart_hi + h_top / 2.0, board_t)
        )
    if side_w > weave_pitch:
        for sx in (-1.0, 1.0):
            tris.extend(
                buckram_panel_flat_triangles(
                    side_w, cart_h, weave_pitch, weave_depth,
                    tx + panel_cx + sx * (cart_w / 2.0 + side_w / 2.0), ty + board_h * 0.72, board_t,
                )
            )
    return tris


def write_binary_stl(
    path: pathlib.Path,
    tris: list[tuple[tuple[float, float, float], ...]],
    header_text: str,
) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    header = header_text.encode("ascii", errors="ignore")[:80].ljust(80, b"\0")
    with path.open("wb") as f:
        f.write(header)
        f.write(struct.pack("<I", len(tris)))
        for v0, v1, v2 in tris:
            n = tri_normal(v0, v1, v2)
            f.write(
                struct.pack(
                    "<12fH",
                    n[0], n[1], n[2],
                    v0[0], v0[1], v0[2],
                    v1[0], v1[1], v1[2],
                    v2[0], v2[1], v2[2],
                    0,
                )
            )


def export_part(preset: str, part_name: str, out_path: pathlib.Path) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        raw_path = pathlib.Path(tmp) / f"{part_name}.stl"
        subprocess.run(
            [
                "openscad",
                "--check-parameters=true",
                "--check-parameter-ranges=true",
                "--hardwarnings",
                "-o", str(raw_path),
                "-D", f'part="{part_name}"',
                "-D", 'mesh_mode="base"',
                "-D", f'device_preset="{preset}"',
                str(SCAD_PATH),
            ],
            check=True,
        )
        tris = read_stl_triangles(raw_path)

    if part_name == "front":
        tris.extend(generate_front_weave_triangles(preset))

    write_binary_stl(out_path, tris, f"Kindle Library Cover ({preset} - {part_name})")
    xs = [v[0] for t in tris for v in t]
    ys = [v[1] for t in tris for v in t]
    zs = [v[2] for t in tris for v in t]
    print(
        f"Wrote {out_path} ({out_path.stat().st_size / 1e6:.2f} MB, {len(tris)} triangles) "
        f"bbox={max(xs)-min(xs):.2f} x {max(ys)-min(ys):.2f} x {max(zs)-min(zs):.2f} mm (Z_min={min(zs):.2f})"
    )


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--preset", default="paperwhite_13", choices=sorted(PRESETS))
    ap.add_argument("--out-dir", type=pathlib.Path, default=HERE / "stl")
    args = ap.parse_args()

    export_part(args.preset, "front", args.out_dir / f"{args.preset}_front_cover.stl")
    export_part(args.preset, "back", args.out_dir / f"{args.preset}_back_cover_cradle.stl")
    export_part(args.preset, "spine", args.out_dir / f"{args.preset}_spine.stl")


if __name__ == "__main__":
    main()
