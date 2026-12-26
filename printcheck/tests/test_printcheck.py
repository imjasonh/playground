"""Tests for printcheck, on small meshes built to show each fault."""

import json
import os
import tempfile
import unittest

import numpy as np
import trimesh

from printcheck import (Draw, check_mesh, check_stl, footprint_clearance, layer_issues,
                        plan_outline, repair_stl, run_sweep)
from printcheck.footprint import piece_gap
from printcheck.mesh import connected_components_uf


def box(x0, y0, z0, x1, y1, z1) -> trimesh.Trimesh:
    b = trimesh.creation.box(extents=[x1 - x0, y1 - y0, z1 - z0])
    b.apply_translation([(x0 + x1) / 2, (y0 + y1) / 2, (z0 + z1) / 2])
    return b


def raw(vertices, faces) -> trimesh.Trimesh:
    """A mesh that keeps duplicate and degenerate faces, as OpenSCAD writes them."""
    return trimesh.Trimesh(np.asarray(vertices, float), np.asarray(faces), process=False)


def write(mesh: trimesh.Trimesh, directory: str, name: str = "m.stl") -> str:
    path = os.path.join(directory, name)
    mesh.export(path, file_type="stl")
    return path


class RepairTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def load(self, path) -> trimesh.Trimesh:
        return trimesh.load(path, force="mesh")

    def test_triangle_fin_is_dropped(self):
        b = box(0, 0, 0, 10, 10, 10)
        fin = [[20, 0, 0], [30, 0, 0], [20, 0, 10]]
        m = raw(np.vstack([b.vertices, fin]), np.vstack([b.faces, [[8, 9, 10], [8, 10, 9]]]))
        path = write(m, self.tmp.name)
        self.assertEqual(len(self.load(path).faces), 14)
        repair_stl(path)
        self.assertEqual(len(self.load(path).faces), 12)

    def test_quad_fin_split_on_different_diagonals_is_dropped(self):
        b = box(0, 0, 0, 10, 10, 10)
        q = [[20, 0, 0], [30, 0, 0], [30, 0, 10], [20, 0, 10]]
        # One side splits the quad on 8-10, the other on 9-11, so no two triangles match.
        m = raw(np.vstack([b.vertices, q]),
                np.vstack([b.faces, [[8, 9, 10], [8, 10, 11], [9, 8, 11], [9, 11, 10]]]))
        path = write(m, self.tmp.name)
        self.assertEqual(len(self.load(path).faces), 16)
        repair_stl(path)
        self.assertEqual(len(self.load(path).faces), 12)

    def test_edge_contact_is_split_into_two_manifold_solids(self):
        a, b = box(0, 0, 0, 10, 10, 10), box(10, 10, 0, 20, 20, 10)
        path = write(trimesh.util.concatenate([a, b]), self.tmp.name)
        self.assertFalse(self.load(path).is_watertight)
        self.assertEqual(repair_stl(path), 1)
        t = self.load(path)
        self.assertTrue(t.is_watertight)
        self.assertAlmostEqual(t.volume, 2000, delta=5)
        self.assertEqual(len(connected_components_uf(t)), 2)

    def test_clean_mesh_is_untouched(self):
        path = write(box(0, 0, 0, 10, 10, 10), self.tmp.name)
        self.assertEqual(repair_stl(path), 0)
        self.assertAlmostEqual(self.load(path).volume, 1000, places=3)


class CheckTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def test_box_on_the_plate_passes(self):
        path = write(box(0, 0, 0, 10, 10, 10), self.tmp.name)
        self.assertEqual(check_stl(path), [])

    def test_floating_part_and_wrong_part_count_are_reported(self):
        m = trimesh.util.concatenate([box(0, 0, 0, 10, 10, 10), box(30, 0, 5, 40, 10, 6)])
        path = write(m, self.tmp.name)
        issues = check_mesh(path)["issues"]
        self.assertIn("1_floating_islands", issues)
        self.assertIn("parts=2_expected=1", issues)

    def test_floating_part_is_an_unsupported_island_when_sliced(self):
        m = trimesh.util.concatenate([box(0, 0, 0, 10, 10, 10), box(30, 0, 5, 40, 10, 6)])
        path = write(m, self.tmp.name)
        self.assertTrue(any(i.startswith("unsupported_island_z5.") for i in layer_issues(path)))

    def test_bed_size_and_plate_seating(self):
        path = write(box(0, 0, 2, 300, 10, 10), self.tmp.name)
        issues = check_mesh(path)["issues"]
        self.assertTrue(any(i.startswith("exceeds_bed_") for i in issues))
        self.assertTrue(any(i.startswith("z0=") for i in issues))

    def test_supported_overhang_passes_the_slice(self):
        m = trimesh.util.concatenate([box(0, 0, 0, 10, 10, 5), box(0, 0, 5, 14, 10, 10)])
        path = write(m.process(), self.tmp.name)
        self.assertEqual(layer_issues(path), [])


class FootprintTest(unittest.TestCase):
    AREA = [[0, 0], [100, 0], [100, 60], [0, 60]]

    def test_clearance_is_the_distance_to_the_nearest_edge(self):
        self.assertAlmostEqual(footprint_clearance(box(12.7, 20, 0, 50, 30, 5), self.AREA), 12.7)

    def test_outside_is_negative(self):
        self.assertLess(footprint_clearance(box(-3, 20, 0, 50, 30, 5), self.AREA), 0)

    def test_gap_between_outlines(self):
        a = plan_outline([box(0, 0, 0, 10, 10, 5)])
        b = plan_outline([box(16, 0, 0, 30, 10, 5)])
        self.assertAlmostEqual(piece_gap(a, b), 6.0, places=2)

    def test_outline_survives_sliver_triangles(self):
        sliver = raw([[0, 0, 0], [10, 0, 0], [5, 0.0001, 0]], [[0, 1, 2]])
        self.assertGreater(plan_outline([box(0, 0, 0, 10, 10, 5), sliver]).area, 99)


def check_even(draw: Draw, out_dir: str) -> list[str]:
    return ["too_severe"] if draw.sev == 1.0 else []


def check_crash(draw: Draw, out_dir: str) -> list[str]:
    raise RuntimeError("boom")


class SweepTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def results(self):
        with open(os.path.join(self.tmp.name, "results.json")) as f:
            return json.load(f)

    def test_failures_set_the_exit_code_and_rerun_repeats_only_them(self):
        checks = {"ok": check_even, "crashy": check_crash}
        code = run_sweep(checks, count=3, out_dir=self.tmp.name, jobs=2)
        self.assertEqual(code, 1)
        rs = self.results()
        self.assertEqual(len(rs), 6)
        self.assertTrue(all(r["issues"] == ["error:boom"] for r in rs if r["case"] == "crashy"))
        self.assertEqual([r["idx"] for r in rs if r["case"] == "ok" and r["issues"]], [1])

        first = os.path.join(self.tmp.name, "first.json")
        os.replace(os.path.join(self.tmp.name, "results.json"), first)
        run_sweep(checks, count=3, out_dir=self.tmp.name, jobs=2, rerun=first)
        self.assertEqual(len(self.results()), 4)

    def test_only_limits_cases_and_draws_match_a_full_run(self):
        run_sweep({"a": check_even, "b": check_even}, count=4, out_dir=self.tmp.name, jobs=2)
        full = {(r["case"], r["idx"]): r["seed"] for r in self.results()}
        run_sweep({"a": check_even, "b": check_even}, count=4, out_dir=self.tmp.name, jobs=2, only=["b"])
        only_b = {(r["case"], r["idx"]): r["seed"] for r in self.results()}
        self.assertEqual(only_b, {k: v for k, v in full.items() if k[0] == "b"})


if __name__ == "__main__":
    unittest.main()
