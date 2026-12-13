#!/usr/bin/env python3
"""Export a compact binary STL from library_cover.scad (fast even on OpenSCAD 2021.01).

OpenSCAD 2024+ with --backend=manifold can export library_cover.scad in one pass.
On older CGAL-only OpenSCAD (e.g. 2021.01 on Ubuntu 24.04), unioning the high-detail
woven buckram polyhedra in CGAL Nef takes >10 minutes. This helper exports the base
geometry (spine, hinges, boards, debossed text, cradle) via OpenSCAD and appends the
exact matching watertight buckram relief polyhedra into a single compact binary STL.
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


def transform_pt(
    pt: tuple[float, float, float],
    tx: float,
    ty: float,
    tz: float,
    rot_z_deg: float,
    post_tx: float,
    post_ty: float,
    post_tz: float,
) -> tuple[float, float, float]:
    x, y, z = pt[0] + tx, pt[1] + ty, pt[2] + tz
    rad = math.radians(rot_z_deg)
    c, s = math.cos(rad), math.sin(rad)
    rx = c * x - s * y
    ry = s * x + c * y
    return (rx + post_tx, ry + post_ty, z + post_tz)


def buckram_panel_triangles(
    w_y: float,
    h_z: float,
    pitch: float,
    depth: float,
    flip_180: bool,
    local_tx: float,
    local_ty: float,
    local_tz: float,
    board_rot_z: float,
    board_tx: float,
    board_ty: float,
) -> list[tuple[tuple[float, float, float], ...]]:
    """Generate outward-facing CCW triangles matching buckram_relief_vertical() in library_cover.scad."""
    step = pitch / 2.0
    ny = max(4, int(math.floor(w_y / step)))
    nz = max(4, int(math.floor(h_z / step)))
    dy = w_y / ny
    dz = h_z / nz
    x_back = -0.15

    def front_x(iy: int, iz: int) -> float:
        if iy == 0 or iy == ny or iz == 0 or iz == nz:
            return 0.02
        if iy % 2 == 0 and iz % 2 == 0:
            return depth
        if iy % 2 == 1 and iz % 2 == 1:
            return depth * 0.88
        return 0.04

    raw_front = [
        (front_x(iy, iz), -w_y / 2.0 + iy * dy, -h_z / 2.0 + iz * dz)
        for iz in range(nz + 1)
        for iy in range(ny + 1)
    ]

    perim_front = (
        [iy for iy in range(ny)]
        + [iz * (ny + 1) + ny for iz in range(nz)]
        + [nz * (ny + 1) + iy for iy in range(ny, 0, -1)]
        + [iz * (ny + 1) for iz in range(nz, 0, -1)]
    )
    n_front = len(raw_front)
    n_perim = len(perim_front)
    raw_back_perim = [(x_back, raw_front[idx][1], raw_front[idx][2]) for idx in perim_front]
    raw_pts = raw_front + raw_back_perim + [(x_back, 0.0, 0.0)]
    back_center = n_front + n_perim

    # Transform all points into world coordinates (optional 180-deg Z flip for back board)
    pts: list[tuple[float, float, float]] = []
    for px, py, pz in raw_pts:
        if flip_180:
            px, py = -px, -py
        pts.append(
            transform_pt(
                (px, py, pz),
                local_tx,
                local_ty,
                local_tz,
                board_rot_z,
                board_tx,
                board_ty,
                0.0,
            )
        )

    # STL uses right-handed CCW outward normals (reverse of OpenSCAD's CW polyhedron winding)
    tris: list[tuple[tuple[float, float, float], ...]] = []

    for iz in range(nz):
        for iy in range(ny):
            v00 = iz * (ny + 1) + iy
            v10 = v00 + 1
            v01 = (iz + 1) * (ny + 1) + iy
            v11 = v01 + 1
            tris.append((pts[v00], pts[v11], pts[v01]))
            tris.append((pts[v00], pts[v10], pts[v11]))

    for k in range(n_perim):
        kn = (k + 1) % n_perim
        f0, f1 = perim_front[k], perim_front[kn]
        b0, b1 = n_front + k, n_front + kn
        tris.append((pts[b0], pts[f1], pts[f0]))
        tris.append((pts[b0], pts[b1], pts[f1]))
        tris.append((pts[back_center], pts[b1], pts[b0]))

    return tris


def generate_weave_triangles(
    preset: str,
    print_open_angle: float = 60.0,
    weave_pitch: float = 2.0,
    weave_depth: float = 0.30,
    constrain_build_z: bool = True,
    max_build_z: float = 180.0,
) -> list[tuple[tuple[float, float, float], ...]]:
    dev_w, dev_h, dev_t = PRESETS[preset]
    fit_clear = 0.25
    cradle_wall = 2.0
    board_t = 3.2
    board_overhang_h = 4.0
    board_overhang_v_target = 3.5
    min_ledge_v = 1.8
    barrel_r = 3.05
    groove_gap = 0.55
    border_margin = 5.5

    cav_w = dev_w + 2 * fit_clear
    cav_h = dev_h + 2 * fit_clear
    cav_t = dev_t + 2 * fit_clear
    raw_h = cav_h + 2 * (min_ledge_v + board_overhang_v_target)
    board_h = min(raw_h, max_build_z - 0.8) if constrain_build_z else raw_h

    cradle_w = cav_w + 2 * cradle_wall
    cradle_t = cav_t + 1.4
    inner_book_t = cradle_t + 1.6
    hinge_x = inner_book_t / 2.0 + board_t / 2.0
    board_w = cradle_w + board_overhang_h + 2.0

    half_angle = print_open_angle / 2.0
    center_y = -(board_w * math.cos(math.radians(half_angle))) / 2.0

    y_start = barrel_r + groove_gap
    panel_w = board_w - y_start
    panel_cy = y_start + panel_w / 2.0
    fw = panel_w - 2 * border_margin
    fh = board_h - 2 * border_margin

    tris: list[tuple[tuple[float, float, float], ...]] = []

    # Front cover (+hinge_x, rot -half_angle): 4 panels framing title cartouche
    cart_w = min(panel_w * 0.68, 82.0) + 1.6
    cart_h = 26.0 + 1.6
    z_frame_lo = border_margin
    z_frame_hi = board_h - border_margin
    z_cart_lo = board_h * 0.72 - cart_h / 2.0
    z_cart_hi = board_h * 0.72 + cart_h / 2.0
    side_w = (fw - cart_w) / 2.0

    h_bot = z_cart_lo - z_frame_lo
    if h_bot > weave_pitch:
        tris.extend(
            buckram_panel_triangles(
                fw, h_bot, weave_pitch, weave_depth, False,
                board_t / 2.0, panel_cy, z_frame_lo + h_bot / 2.0,
                -half_angle, +hinge_x, center_y,
            )
        )
    h_top = z_frame_hi - z_cart_hi
    if h_top > weave_pitch:
        tris.extend(
            buckram_panel_triangles(
                fw, h_top, weave_pitch, weave_depth, False,
                board_t / 2.0, panel_cy, z_cart_hi + h_top / 2.0,
                -half_angle, +hinge_x, center_y,
            )
        )
    if side_w > weave_pitch:
        for sy in (-1.0, 1.0):
            tris.extend(
                buckram_panel_triangles(
                    side_w, cart_h, weave_pitch, weave_depth, False,
                    board_t / 2.0, panel_cy + sy * (cart_w / 2.0 + side_w / 2.0), board_h * 0.72,
                    -half_angle, +hinge_x, center_y,
                )
            )

    # Back cover (-hinge_x, rot +half_angle): full outer buckram panel
    tris.extend(
        buckram_panel_triangles(
            fw, fh, weave_pitch, weave_depth, True,
            -board_t / 2.0, panel_cy, board_h / 2.0,
            +half_angle, -hinge_x, center_y,
        )
    )
    return tris


def write_binary_stl(
    path: pathlib.Path,
    tris: list[tuple[tuple[float, float, float], ...]],
    header_text: str = "Kindle Library Cover (OpenSCAD)",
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


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--preset", default="paperwhite_13", choices=sorted(PRESETS))
    ap.add_argument("-o", "--output", type=pathlib.Path, required=True)
    ap.add_argument("--base-stl", type=pathlib.Path, help="Reuse pre-exported base STL")
    args = ap.parse_args()

    if args.base_stl is not None:
        base_tris = read_stl_triangles(args.base_stl)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            base_path = pathlib.Path(tmp) / "base.stl"
            subprocess.run(
                [
                    "openscad",
                    "-o", str(base_path),
                    "-D", 'pose="print"',
                    "-D", 'part="base"',
                    "-D", f'device_preset="{args.preset}"',
                    str(SCAD_PATH),
                ],
                check=True,
            )
            base_tris = read_stl_triangles(base_path)

    weave_tris = generate_weave_triangles(args.preset)
    all_tris = base_tris + weave_tris
    write_binary_stl(args.output, all_tris, f"Kindle Library Cover ({args.preset})")

    xs = [v[0] for t in all_tris for v in t]
    ys = [v[1] for t in all_tris for v in t]
    zs = [v[2] for t in all_tris for v in t]
    print(
        f"Wrote {args.output} ({args.output.stat().st_size / 1e6:.2f} MB, {len(all_tris)} triangles)\n"
        f"Bounding box: X={max(xs)-min(xs):.2f} mm, Y={max(ys)-min(ys):.2f} mm, Z={max(zs)-min(zs):.2f} mm (Z_min={min(zs):.2f})"
    )


if __name__ == "__main__":
    main()
