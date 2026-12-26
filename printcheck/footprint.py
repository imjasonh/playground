"""Checks that a mesh stays inside a footprint, and measures its outline."""

import numpy as np
import shapely
import trimesh
from shapely.geometry import Polygon


def footprint_clearance(tm: trimesh.Trimesh, polygon) -> float:
    """Smallest distance from any vertex to the edge of a convex footprint; negative means outside."""
    xy = np.asarray(tm.vertices, dtype=np.float64)[:, :2]
    poly = np.asarray(polygon, dtype=np.float64)
    worst = np.inf
    for a, b in zip(poly, np.roll(poly, -1, axis=0)):
        edge = b - a
        inward = np.array([-edge[1], edge[0]]) / np.linalg.norm(edge)
        worst = min(worst, float(((xy - a) @ inward).min()))
    return worst


def plan_outline(meshes):
    """Top-down outline of one or more meshes as a shapely geometry."""
    tris = [Polygon(t) for tm in meshes for t in np.asarray(tm.vertices)[np.asarray(tm.faces)][:, :, :2]]
    # Snapping to a grid keeps GEOS from failing on near-degenerate slivers.
    return shapely.union_all([t for t in tris if t.area > 1e-6], grid_size=1e-3)



def piece_gap(a, b) -> float:
    """Smallest distance between two plan outlines from `plan_outline`."""
    return float(a.distance(b))
