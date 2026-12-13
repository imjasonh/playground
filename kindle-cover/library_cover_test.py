#!/usr/bin/env python3
"""Geometry, Bambu A1 mini build-volume, and strict OpenSCAD tests for kindle-cover."""

from __future__ import annotations

import pathlib
import re
import shutil
import struct
import subprocess
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
SCAD_PATH = HERE / "library_cover.scad"
STL_DIR = HERE / "stl"
EXPECTED_STLS = (
    "paperwhite_13_front_cover.stl",
    "paperwhite_13_back_cover_cradle.stl",
    "paperwhite_13_spine.stl",
)

A1_MINI_MAX_MM = 180.0

# Mirror of preset_spec() in library_cover.scad:
# (width, height, thickness, corner_r, pwr_pos)
PRESETS = {
    "paperwhite_13": (126.8, 174.7, 6.8, 8.5, "side_right"),
    "paperwhite_12": (127.6, 176.7, 7.8, 9.0, "bottom"),
    "paperwhite_11": (124.6, 174.2, 8.1, 9.0, "bottom"),
    "kindle_2026": (108.0, 152.8, 6.85, 8.0, "side_right"),
    "kindle_2024": (108.6, 157.8, 8.0, 8.5, "bottom"),
    "kobo_clara": (112.0, 160.0, 9.2, 9.0, "none"),
}


def compute_flat_plate_envelopes(
    dev_w: float,
    dev_h: float,
    dev_t: float,
    constrain_build_y: bool = True,
) -> tuple[tuple[float, float, float], tuple[float, float, float]]:
    """Return ((plate1_x, plate1_y, plate1_z), (plate2_x, plate2_y, plate2_z))."""
    fit_clear = 0.25
    cradle_wall = 2.0
    board_t = 3.2
    board_overhang_h = 4.0
    board_overhang_v_target = 3.5
    min_ledge_v = 1.8
    barrel_r = 2.45
    groove_gap = 0.55
    spine_wall = 3.0
    spine_crown = 2.4

    cav_w = dev_w + 2 * fit_clear
    cav_h = dev_h + 2 * fit_clear
    cav_t = dev_t + 2 * fit_clear
    raw_h = cav_h + 2 * (min_ledge_v + board_overhang_v_target)
    board_h = min(raw_h, A1_MINI_MAX_MM - 0.8) if constrain_build_y else raw_h

    cradle_w = cav_w + 2 * cradle_wall
    cradle_t = cav_t + 1.4
    inner_book_t = cradle_t + 1.6
    spine_outer_w = inner_book_t + 2 * board_t
    board_w = cradle_w + board_overhang_h + 2.0

    front_x = board_w + barrel_r
    spine_x = spine_outer_w + 2 * barrel_r
    plate1_x = front_x + spine_x + 8.0
    plate1_z = barrel_r + groove_gap + spine_wall + spine_crown + 0.85
    plate2_z = board_t + cradle_t
    return ((plate1_x, board_h, plate1_z), (front_x, board_h, plate2_z))


def stl_bounding_box(path: pathlib.Path) -> tuple[tuple[float, float, float], tuple[float, float, float], int]:
    """Read binary or ASCII STL and return (min_xyz, max_xyz, triangle_count)."""
    data = path.read_bytes()
    if len(data) >= 84:
        tri_count = struct.unpack_from("<I", data, 80)[0]
        if 84 + tri_count * 50 == len(data):
            xs, ys, zs = [], [], []
            offset = 84
            for _ in range(tri_count):
                verts = struct.unpack_from("<9f", data, offset + 12)
                xs.extend((verts[0], verts[3], verts[6]))
                ys.extend((verts[1], verts[4], verts[7]))
                zs.extend((verts[2], verts[5], verts[8]))
                offset += 50
            return (min(xs), min(ys), min(zs)), (max(xs), max(ys), max(zs)), tri_count

    xs, ys, zs = [], [], []
    tri_count = 0
    for line in data.decode("utf-8", errors="replace").splitlines():
        s = line.strip()
        if s.startswith("vertex "):
            parts = s.split()
            xs.append(float(parts[1]))
            ys.append(float(parts[2]))
            zs.append(float(parts[3]))
        elif s.startswith("facet normal"):
            tri_count += 1
    return (min(xs), min(ys), min(zs)), (max(xs), max(ys), max(zs)), tri_count


class LibraryCoverTests(unittest.TestCase):
    def test_scad_defines_all_presets(self) -> None:
        src = SCAD_PATH.read_text(encoding="utf-8")
        for preset in PRESETS:
            self.assertIn(f'"{preset}"', src, f"Missing preset {preset} in library_cover.scad")
        self.assertIn('"custom"', src)

    def test_all_presets_fit_bambu_a1_mini_flat_plates(self) -> None:
        for name, (w, h, t, _r, _pwr) in PRESETS.items():
            plate1, plate2 = compute_flat_plate_envelopes(w, h, t)
            for label, dims in (("plate1", plate1), ("plate2", plate2)):
                for axis, val in zip(("X", "Y", "Z"), dims):
                    self.assertLessEqual(
                        val,
                        A1_MINI_MAX_MM,
                        f"{name} {label} {axis}={val:.1f} mm exceeds A1 mini 180 mm",
                    )

    def test_paperwhite_13_uses_side_right_power_button(self) -> None:
        src = SCAD_PATH.read_text(encoding="utf-8")
        m = re.search(r'name\s*==\s*"paperwhite_13"\s*\?\s*\[([^\]]+)\]', src)
        self.assertIsNotNone(m)
        self.assertIn('"side_right"', m.group(1))

    def test_generated_stls_fit_bambu_a1_mini_and_rest_on_z0(self) -> None:
        for filename in EXPECTED_STLS:
            path = STL_DIR / filename
            if not path.exists():
                self.skipTest(f"Pre-generated STL {filename} not present")
            mins, maxs, tris = stl_bounding_box(path)
            size = tuple(maxs[i] - mins[i] for i in range(3))
            self.assertGreater(tris, 500, f"{filename} has unexpectedly few triangles")
            self.assertAlmostEqual(mins[2], 0.0, places=2, msg=f"{filename} must rest flat on Z = 0")
            self.assertLessEqual(size[2], 15.0, f"{filename} should print flat (Z <= 15 mm), got {size[2]:.2f}")
            for axis, dim in zip(("X", "Y", "Z"), size):
                self.assertLessEqual(
                    dim,
                    A1_MINI_MAX_MM,
                    f"{filename} {axis}={dim:.2f} mm exceeds Bambu A1 mini 180 mm limit",
                )

    @unittest.skipUnless(shutil.which("openscad") is not None, "openscad not installed")
    def test_openscad_strict_validation_all_presets(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            echo_out = pathlib.Path(tmp) / "check.echo"
            for preset in (*PRESETS.keys(), "custom"):
                res = subprocess.run(
                    [
                        "openscad",
                        "--check-parameters=true",
                        "--check-parameter-ranges=true",
                        "--hardwarnings",
                        "-o", str(echo_out),
                        "-D", 'part="plate_1"',
                        "-D", 'mesh_mode="base"',
                        "-D", f'device_preset="{preset}"',
                        str(SCAD_PATH),
                    ],
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(
                    res.returncode,
                    0,
                    f"Strict OpenSCAD validation failed for preset={preset}:\n{res.stderr}",
                )
                self.assertNotIn("WARNING:", res.stderr, f"Warnings for preset={preset}:\n{res.stderr}")


if __name__ == "__main__":
    unittest.main()
