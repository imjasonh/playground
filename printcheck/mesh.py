"""Checks a mesh for the faults that stop it from printing on an FDM printer."""

import numpy as np
import trimesh

from printcheck.repair import weld_short_edges

# A sealed void under this volume (mm^3) is a hairline crack that a slicer drops: 0.1 to 0.5 mm
# wide and a few mm tall. A bigger one prints as a hollow with a bridged ceiling.
VOID_MAX_MM3 = 0.5


def connected_components_uf(tm: trimesh.Trimesh):
    """Zero-dependency union-find connected component decomposition of mesh faces."""
    n = len(tm.vertices)
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    for a, b, c in tm.faces:
        union(int(a), int(b))
        union(int(b), int(c))

    groups = {}
    for fi, (a, b, c) in enumerate(tm.faces):
        r = find(int(a))
        groups.setdefault(r, []).append(fi)

    comps = []
    for fis in groups.values():
        vs = tm.vertices[np.unique(tm.faces[fis])]
        bmin, bmax = vs.min(axis=0), vs.max(axis=0)
        t = tm.triangles[fis]
        volume = float(np.einsum("ij,ij->i", t[:, 0], np.cross(t[:, 1], t[:, 2])).sum() / 6.0)
        comps.append({
            "tris": len(fis),
            "volume": volume,
            "bmin": bmin,
            "bmax": bmax,
            "size": bmax - bmin,
        })
    comps.sort(key=lambda c: -c["tris"])
    return comps


def count_hanging_tips(tm: trimesh.Trimesh, z_thresh: float = 1.5, eps: float = 0.05) -> int:
    """
    Detect true hanging stalactite vertices: vertices above z_thresh that are strictly lower
    in Z than EVERY adjacent vertex in the mesh (impossible to FDM-print without supports!).
    """
    verts = np.asarray(tm.vertices, dtype=np.float64)
    faces = np.asarray(tm.faces, dtype=np.int64)
    z = verts[:, 2]
    min_nbr_z = np.full(len(verts), np.inf, dtype=np.float64)
    for u, v in ((0, 1), (1, 2), (2, 0)):
        np.minimum.at(min_nbr_z, faces[:, u], z[faces[:, v]])
        np.minimum.at(min_nbr_z, faces[:, v], z[faces[:, u]])
    hanging = (z > z_thresh) & ((z + eps) < min_nbr_z)
    return int(hanging.sum())



def check_mesh(path: str, expected_parts: int = 1, max_bed: float = 220.0, max_oh_pct: float = 2.5) -> dict:
    """Checks one STL and returns `issues`, a list of codes, with the measurements behind them.

    Issue codes: `not_watertight`, `N_floating_islands`, `N_sealed_voids_up_to_Xmm3`,
    `parts=N_expected=M`, `z0=Z`, `exceeds_bed_XxY`, and `overhang=P%`. The list is empty
    when the mesh passes.
    """
    tm = weld_short_edges(trimesh.load(path, force="mesh"))
    v = np.asarray(tm.vertices, dtype=np.float64)
    f = np.asarray(tm.faces, dtype=np.int64)
    v0, v1, v2 = v[f[:, 0]], v[f[:, 1]], v[f[:, 2]]
    fn = np.cross(v1 - v0, v2 - v0)
    areas = 0.5 * np.linalg.norm(fn, axis=1)
    nz = fn[:, 2] / np.maximum(2.0 * areas, 1e-12)
    zmin_tri = np.minimum(np.minimum(v0[:, 2], v1[:, 2]), v2[:, 2])
    oh_pct = 100.0 * float(areas[(zmin_tri > 0.35) & (nz < -0.743)].sum()) / max(1e-6, float(areas.sum()))

    all_comps = connected_components_uf(tm)
    voids = [c for c in all_comps if c["volume"] < 0]
    comps = [c for c in all_comps if c["volume"] >= 0]
    big_voids = [c for c in voids if -c["volume"] > VOID_MAX_MM3]
    floating = [c for c in comps if c["bmin"][2] > 0.05]
    hanging_tips = count_hanging_tips(tm)
    dx, dy, dz = tm.bounds[1] - tm.bounds[0]
    z0 = float(tm.bounds[0][2])

    issues = []
    if not tm.is_watertight:
        issues.append("not_watertight")
    if len(floating) > 0:
        issues.append(f"{len(floating)}_floating_islands")
    if big_voids:
        worst = max(-c["volume"] for c in big_voids)
        issues.append(f"{len(big_voids)}_sealed_voids_up_to_{worst:.1f}mm3")
    if len(comps) != expected_parts:
        issues.append(f"parts={len(comps)}_expected={expected_parts}")
    if not (-0.02 <= z0 <= 0.02):
        issues.append(f"z0={z0:.2f}")
    if max_bed > 0 and (dx > max_bed or dy > max_bed):
        issues.append(f"exceeds_bed_{dx:.1f}x{dy:.1f}")
    if oh_pct > max_oh_pct:
        issues.append(f"overhang={oh_pct:.2f}%")

    return {
        "ok": len(issues) == 0,
        "issues": issues,
        "watertight": bool(tm.is_watertight),
        "parts": len(comps),
        "floating": floating,
        "voids": len(voids),
        "big_voids": big_voids,
        "hanging_tips": hanging_tips,
        "dx": float(dx), "dy": float(dy), "dz": float(dz),
        "z0": z0,
        "oh_pct": oh_pct,
        "tris": len(f),
    }

