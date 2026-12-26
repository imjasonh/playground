"""Slices a mesh the way a slicer does and finds layers that can't print."""

import manifold3d as mf
import numpy as np
import trimesh

LAYER_H = 0.2
# Islands smaller than this (mm^2) with nothing under them are below what a 0.4 mm nozzle prints.
MIN_ISLAND = 0.01
# A layer may step out this far past the one below it: a 45 degree overhang at 0.2 mm
# layers, which the edge of a 0.4 mm extrusion spans without support.
MAX_STEP = 0.25


def layer_issues(path: str, layer_h: float = LAYER_H, max_step: float = MAX_STEP) -> list[str]:
    """Reports empty layers and islands with nothing within `max_step` below them.

    The codes are `empty_layer_zZ` and `unsupported_island_zZ_at(X,Y)_Amm2`. An island is a
    connected region of one layer. It is unsupported when the previous layer, grown by
    `max_step`, doesn't cover it, which is what slicers report as a floating region.
    """
    tm = trimesh.load(path, force="mesh")
    m = mf.Manifold(mf.Mesh(vert_properties=np.asarray(tm.vertices, dtype=np.float32),
                            tri_verts=np.asarray(tm.faces, dtype=np.uint32)))
    top = float(tm.bounds[1][2])
    issues = []
    reach = None
    z = layer_h / 2
    while z < top - layer_h / 2:
        cs = m.slice(z)
        if cs.area() < 1e-3:
            issues.append(f"empty_layer_z{z:.1f}")
        elif reach is not None:
            for isl in cs.decompose():
                if isl.area() > MIN_ISLAND and (isl ^ reach).area() < 1e-4:
                    b = isl.bounds()
                    issues.append(f"unsupported_island_z{z:.1f}_at({b[0]:.0f},{b[1]:.0f})_{isl.area():.2f}mm2")
        reach = cs.offset(max_step, mf.JoinType.Round)
        z += layer_h
    return issues
