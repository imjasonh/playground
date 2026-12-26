"""Printability checks and repairs for STL meshes. See README.md."""

from printcheck.check import check_stl
from printcheck.footprint import footprint_clearance, piece_gap, plan_outline
from printcheck.mesh import check_mesh
from printcheck.repair import repair_stl
from printcheck.slicing import layer_issues
from printcheck.sweep import Draw, run_sweep

__all__ = [
    "Draw", "check_mesh", "check_stl", "footprint_clearance", "layer_issues",
    "piece_gap", "plan_outline", "repair_stl", "run_sweep",
]
