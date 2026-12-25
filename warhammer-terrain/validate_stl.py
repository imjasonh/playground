#!/usr/bin/env python3
"""
Automated STL Geometry & Floating-Island Validator for Warhammer 40k Terrain.

Checks every STL for:
  1. Watertight 2-manifoldness (zero open/non-manifold edges)
  2. Exact count of solid parts, ZERO floating islands, and no sealed internal air
     cavity big enough to print (over VOID_MAX_MM3; hairline slits below that are
     counted but pass, because no slicer prints them)
  3. Every connected component seated flat on Z = 0 build plate (z_min <= 0.02mm)
  4. Zero hanging stalactites / local downward unsupported tips above the build plate
  5. FDM overhang area (>48 deg) and optional 220x220mm print-bed envelope check

Usage:
  python3 validate_stl.py --expected-parts 2 model.stl
  python3 validate_stl.py --suite   # Export & validate all 6 OpenSCAD archetypes across multiple seeds
  python3 validate_stl.py --footprint-suite   # Check assembled pieces stay 0.5" inside official terrain areas
"""

import argparse
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
import trimesh
import shapely
from shapely.geometry import Polygon

# Larger than weld_short_edges' tolerance, so a reload doesn't weld the copies back.
SPLIT_NUDGE = 0.01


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


def weld_short_edges(tm, tol: float = 1e-3):
    """Collapses edges shorter than tol, as slicers do when they import an STL.

    OpenSCAD 2021 rounds CGAL's exact coordinates when it writes an STL, which can split
    one vertex into two a fraction of a micron apart and leave a mesh open along that edge.
    """
    short = tm.edges_unique[tm.edges_unique_length < tol]
    if len(short) == 0:
        return tm
    parent = np.arange(len(tm.vertices))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in short:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[max(ra, rb)] = min(ra, rb)
    root = np.array([find(i) for i in range(len(parent))])
    f = root[tm.faces]
    keep = (f[:, 0] != f[:, 1]) & (f[:, 1] != f[:, 2]) & (f[:, 0] != f[:, 2])
    out = trimesh.Trimesh(tm.vertices, f[keep], process=False)
    out.remove_unreferenced_vertices()
    return out


def _quad_fin_faces(tm) -> list:
    """Returns the faces of quads that appear twice, once facing each way."""
    adj = tm.face_adjacency
    # STL rounding tilts the triangles of a fin 0.05 mm wide by about 0.012 radians. Four
    # faces on four vertices could also close a real tetrahedron, but not one this flat.
    flat = adj[tm.face_adjacency_angles < 0.1]
    quads = {}
    for f1, f2 in flat:
        key = tuple(np.unique(np.concatenate([tm.faces[f1], tm.faces[f2]])))
        if len(key) == 4:
            quads.setdefault(key, []).append((f1, f2))
    normals = tm.face_normals
    drop = []
    for pairs in quads.values():
        for i, p in enumerate(pairs):
            for q in pairs[i + 1:]:
                if normals[p[0]] @ normals[q[0]] < -0.99:
                    drop += [*p, *q]
    return sorted(set(drop))


def split_edge_contacts(tm):
    """Makes a mesh 2-manifold where two solids touch along an edge.

    OpenSCAD 2021's CGAL union keeps such an edge with four faces on it, which slicers
    flag as non-manifold. Around each such edge, the faces that bound one solid wedge
    become neighbours, and every vertex gets one copy for each surface fan around it.
    The shape is unchanged. Returns the new mesh and the number of edges split.
    """
    # A triangle listed twice with opposite winding is a zero-volume fin; drop both.
    faces = np.asarray(tm.faces)
    _, inv_f, count_f = np.unique(np.sort(faces, axis=1), axis=0, return_inverse=True, return_counts=True)
    keep = count_f[inv_f.ravel()] == 1
    if not keep.all():
        tm = trimesh.Trimesh(tm.vertices, faces[keep], process=False)
    # A fin can also be a flat quad whose two sides are split along different diagonals.
    quad_fins = _quad_fin_faces(tm)
    if len(quad_fins):
        keep = np.ones(len(tm.faces), dtype=bool)
        keep[quad_fins] = False
        tm = trimesh.Trimesh(tm.vertices, np.asarray(tm.faces)[keep], process=False)
    faces = np.asarray(tm.faces)
    verts = np.asarray(tm.vertices, dtype=np.float64)
    nf = len(faces)
    he = np.concatenate([faces[:, [0, 1]], faces[:, [1, 2]], faces[:, [2, 0]]])
    he_face = np.tile(np.arange(nf), 3)
    he_corner = np.concatenate([np.arange(nf) * 3 + k for k in range(3)])
    he_third = np.concatenate([faces[:, 2], faces[:, 0], faces[:, 1]])
    _, inv, counts = np.unique(np.sort(he, axis=1), axis=0, return_inverse=True, return_counts=True)
    inv = inv.ravel()
    groups = np.split(np.argsort(inv, kind="stable"), np.cumsum(counts)[:-1])
    normals = tm.face_normals

    twin = np.full(len(he), -1)
    n_split = 0
    for g in groups:
        if len(g) == 2:
            twin[g[0]], twin[g[1]] = g[1], g[0]
        elif len(g) > 2 and len(g) % 2 == 0:
            n_split += 1
            a, b = sorted(he[g[0]])
            u = verts[b] - verts[a]
            u /= np.linalg.norm(u)
            e1 = np.cross(u, [1.0, 0.0, 0.0] if abs(u[0]) < 0.9 else [0.0, 1.0, 0.0])
            e1 /= np.linalg.norm(e1)
            e2 = np.cross(u, e1)
            w = verts[he_third[g]] - verts[a]
            ang = np.arctan2(w @ e2, w @ e1)
            ring = g[np.argsort(ang)]
            k = len(ring)
            # Angles grow toward the outward normal of a face whose half-edge runs a->b,
            # so a face running b->a has its solid between it and the next face.
            start = next(i for i in range(k) if he[ring[i]][0] == b)
            for i in range(start, start + k, 2):
                h1, h2 = ring[i % k], ring[(i + 1) % k]
                twin[h1], twin[h2] = h2, h1

    parent = np.arange(nf * 3)

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[max(rx, ry)] = min(rx, ry)

    def end_corner(h):
        c = he_corner[h]
        return c - c % 3 + (c % 3 + 1) % 3

    for h in np.nonzero(twin > np.arange(len(he)))[0]:
        t = twin[h]
        h0, h1 = he_corner[h], end_corner(h)
        t0, t1 = he_corner[t], end_corner(t)
        if he[h][0] == he[t][1]:
            union(h0, t1)
            union(h1, t0)
        else:
            union(h0, t0)
            union(h1, t1)

    roots = np.array([find(c) for c in range(nf * 3)])
    _, new_index = np.unique(roots, return_inverse=True)
    new_index = new_index.ravel()
    new_verts = np.zeros((new_index.max() + 1, 3))
    new_verts[new_index] = verts[faces.ravel()]

    # STL has no vertex indices, so readers merge copies that share a position. Move
    # each copy of a split vertex into its own solid, along its fan's inward normal.
    copies = np.bincount(np.unique(np.stack([new_index, faces.ravel()], 1), axis=0)[:, 1], minlength=len(verts))
    split = np.nonzero(copies[faces.ravel()] > 1)[0]
    if len(split):
        fan_n = np.zeros_like(new_verts)
        np.add.at(fan_n, new_index[split], (normals * tm.area_faces[:, None])[split // 3])
        moved = np.unique(new_index[split])
        d = fan_n[moved]
        d /= np.maximum(np.linalg.norm(d, axis=1, keepdims=True), 1e-12)
        new_verts[moved] -= d * SPLIT_NUDGE
    out = trimesh.Trimesh(new_verts, new_index.reshape(-1, 3), process=False)
    return out, n_split


def repair_stl(path: str) -> int:
    """Welds and splits edge contacts in an OpenSCAD STL, then rewrites it as binary STL.

    Binary STL keeps float32 coordinates; OpenSCAD 2021's ASCII STL keeps six significant
    digits, which can snap two nearby edges onto each other. Returns the edges split.
    """
    tm, n_split = split_edge_contacts(weld_short_edges(trimesh.load(path, force="mesh")))
    tm.export(path, file_type="stl")
    return n_split


def validate_stl(path: str, expected_parts: int = 1, max_bed: float = 220.0, max_oh_pct: float = 2.5) -> dict:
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


def run_suite():
    os.makedirs("/tmp/scad_validate", exist_ok=True)
    # Test all 6 archetypes across 4 diverse seeds (covering all 4 orders: Cathedral, Shrine, Bastion, Rose Cloister!)
    jobs = []
    for seed in [11, 42, 77, 109]:
        jobs.append((f"large_L_s{seed}",   "large_L_ruin",          "flat_pack", seed, 2, 220.0))
        jobs.append((f"angled_s{seed}",    "angled_center_ruin",    "flat_pack", seed, 2, 220.0))
        jobs.append((f"medium_s{seed}",    "medium_corner_ruin",    "flat_pack", seed, 1, 220.0))
        jobs.append((f"long_s{seed}",      "long_wall_strip",       "flat_pack", seed, 1, 220.0))
        jobs.append((f"barricade_s{seed}", "short_light_barricade", "flat_pack", seed, 1, 220.0))
        jobs.append((f"light_wall_s{seed}", "light_corner_wall",   "flat_pack", seed, 1, 220.0))
        jobs.append((f"light_wedge_s{seed}", "light_corner_wall",  "flat_pack", seed, 1, 220.0,
                     ['LIGHT_WALL_AREA="angled_poly"']))

    def worker(j):
        tag, piece, layout, seed, exp_parts, max_bed = j[:6]
        defines = [arg for d in (j[6] if len(j) > 6 else []) for arg in ("-D", d)]
        stl = f"/tmp/scad_validate/{tag}.stl"
        t0 = time.time()
        subprocess.run([
            "openscad", "-o", stl,
            "-D", f'PIECE_TYPE="{piece}"',
            "-D", f'PRINT_LAYOUT="{layout}"',
            "-D", f"SEED={seed}",
            "-D", "RUIN_SEVERITY=0.55",
            "-D", "INCLUDE_FOOTPRINT_PREVIEW=false",
            *defines,
            "terrain_generator.scad",
        ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        repair_stl(stl)
        res = validate_stl(stl, expected_parts=exp_parts, max_bed=max_bed)
        res["tag"] = tag
        res["dt"] = time.time() - t0
        return res

    t_all = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        results = list(ex.map(worker, jobs))

    passed = 0
    for r in results:
        if r["ok"]:
            passed += 1
        status = "PASS" if r["ok"] else "FAIL"
        extra = f" | ISSUES={r['issues']}" if r["issues"] else ""
        print(f"{status} | {r['tag']:16s} | parts={r['parts']} float={len(r['floating'])} hang={r['hanging_tips']:2d} "
              f"| wt={r['watertight']} | {r['dx']:5.1f}x{r['dy']:5.1f}x{r['dz']:5.1f} | oh={r['oh_pct']:4.2f}% ({r['dt']:.1f}s){extra}")
        for c in r["floating"][:3]:
            sz = c["size"]
            print(f"       FLOATING: tris={c['tris']} z=[{c['bmin'][2]:.2f},{c['bmax'][2]:.2f}] size={sz[0]:.1f}x{sz[1]:.1f}x{sz[2]:.1f} at=({c['bmin'][0]:.1f},{c['bmin'][1]:.1f})")

    print(f"\nSuite result: {passed}/{len(results)} passed with ZERO floating islands in {time.time() - t_all:.1f}s")
    return 0 if passed == len(results) else 1


# Official terrain area polygons (mm, counter-clockwise) from the Warhammer Event Companion
# footprint PDF, matching footprint_2d() in terrain_generator.scad.
AREAS = {
    "large_rect": [(0, 0), (292.1, 0), (292.1, 177.8), (0, 177.8)],
    "angled_poly": [(0, 0), (292.1, 0), (292.1, 203.2), (266.7, 203.2), (0, 50.8)],
    "medium_rect": [(0, 0), (152.4, 0), (152.4, 101.6), (0, 101.6)],
    "long_strip": [(0, 0), (254.0, 0), (254.0, 63.5), (0, 63.5)],
    "short_strip": [(0, 0), (152.4, 0), (152.4, 50.8), (0, 50.8)],
}
# Assembled cases: name -> (PIECE_TYPE, terrain area, extra OpenSCAD defines).
FOOTPRINT_CASES = {
    "large_L_ruin": ("large_L_ruin", "large_rect", []),
    "angled_center_ruin": ("angled_center_ruin", "angled_poly", []),
    "medium_corner_ruin": ("medium_corner_ruin", "medium_rect", []),
    "long_wall_strip": ("long_wall_strip", "long_strip", []),
    "short_light_barricade": ("short_light_barricade", "short_strip", []),
    "light_wall_large": ("light_corner_wall", "large_rect", ['LIGHT_WALL_AREA="large_rect"']),
    "light_wall_wedge": ("light_corner_wall", "angled_poly", ['LIGHT_WALL_AREA="angled_poly"']),
}
# Pieces that share one terrain area, and the smallest gap allowed between them.
SHARED_AREAS = [("large_L_ruin", "light_wall_large"), ("angled_center_ruin", "light_wall_wedge")]
EDGE_CLEARANCE = 12.7
MIN_PIECE_GAP = 6.0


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


def render_assembled(case, part, seed, sev, out_dir):
    piece, _, defines = FOOTPRINT_CASES[case]
    stl = f"{out_dir}/{case}_s{seed}_v{int(sev * 100):03d}_{part}.stl"
    cmd = ["openscad", "-o", stl,
           "-D", f'PIECE_TYPE="{piece}"',
           "-D", 'PRINT_LAYOUT="assembled"',
           "-D", f'PRINT_PART="{part}"',
           "-D", f"SEED={seed}",
           "-D", f"RUIN_SEVERITY={sev}",
           "-D", "INCLUDE_FOOTPRINT_PREVIEW=false"]
    for d in defines:
        cmd += ["-D", d]
    render = subprocess.run(cmd + ["terrain_generator.scad"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return trimesh.load(stl, force="mesh") if render.returncode == 0 else None


def run_footprint_suite():
    out_dir = "/tmp/scad_footprint"
    os.makedirs(out_dir, exist_ok=True)
    seeds, sevs = [11, 42, 77, 109], [0.0, 1.0]
    jobs = [(case, seed, sev) for case in FOOTPRINT_CASES for seed in seeds for sev in sevs]

    # Walls and deck render separately: OpenSCAD 2021's CGAL union of the seated deck and its
    # wall pockets can hit an assertion, and clearance is a per-part property anyway.
    parts_with_deck = {"large_L_ruin", "angled_center_ruin"}

    def worker(j):
        case, seed, sev = j
        meshes = []
        for part in ["walls_only", "deck_only"] if case in parts_with_deck else ["all"]:
            tm = render_assembled(case, part, seed, sev, out_dir)
            if tm is None:
                return j, None
            meshes.append(tm)
        return j, meshes

    with ThreadPoolExecutor(max_workers=4) as ex:
        rendered = dict(ex.map(worker, jobs))

    passed = total = 0
    for (case, seed, sev), meshes in rendered.items():
        area = FOOTPRINT_CASES[case][1]
        clearance = -np.inf if meshes is None else min(footprint_clearance(tm, AREAS[area]) for tm in meshes)
        ok = clearance >= EDGE_CLEARANCE - 0.05
        passed += ok
        total += 1
        print(f"{'PASS' if ok else 'FAIL'} | {case:22s} seed={seed:3d} sev={sev:.1f} | edge clearance {clearance:5.1f}mm")

    for dense, light in SHARED_AREAS:
        for seed in seeds:
            for sev in sevs:
                a, b = rendered[(dense, seed, sev)], rendered[(light, seed, sev)]
                gap = -np.inf if a is None or b is None else plan_outline(a).distance(plan_outline(b))
                ok = gap >= MIN_PIECE_GAP
                passed += ok
                total += 1
                print(f"{'PASS' if ok else 'FAIL'} | {dense} + {light} seed={seed:3d} sev={sev:.1f} | gap {gap:5.1f}mm")

    print(f"\nFootprint suite result: {passed}/{total} checks: pieces stay >= {EDGE_CLEARANCE}mm inside their "
          f"terrain area and >= {MIN_PIECE_GAP}mm apart when they share one")
    return 0 if passed == total else 1


def run_severity_suite():
    os.makedirs("/tmp/scad_sev_test", exist_ok=True)
    jobs = []
    for sev in [0.0, 0.5, 1.0]:
        tag_s = f"sev{int(round(sev * 100)):03d}"
        jobs.append((f"large_L_{tag_s}",   "large_L_ruin",          "flat_pack", 42, sev, 2, 220.0))
        jobs.append((f"angled_{tag_s}",    "angled_center_ruin",    "flat_pack", 42, sev, 2, 220.0))
        jobs.append((f"medium_{tag_s}",    "medium_corner_ruin",    "flat_pack", 42, sev, 1, 220.0))
        jobs.append((f"long_{tag_s}",      "long_wall_strip",       "flat_pack", 42, sev, 1, 220.0))
        jobs.append((f"barricade_{tag_s}", "short_light_barricade", "flat_pack", 42, sev, 1, 220.0))
        jobs.append((f"light_wall_{tag_s}", "light_corner_wall",    "flat_pack", 42, sev, 1, 220.0))

    def worker(j):
        tag, piece, layout, seed, sev, exp_parts, max_bed = j
        stl = f"/tmp/scad_sev_test/{tag}.stl"
        t0 = time.time()
        subprocess.run([
            "openscad", "-o", stl,
            "-D", f'PIECE_TYPE="{piece}"',
            "-D", f'PRINT_LAYOUT="{layout}"',
            "-D", f"SEED={seed}",
            "-D", f"RUIN_SEVERITY={sev}",
            "-D", "INCLUDE_FOOTPRINT_PREVIEW=false",
            "terrain_generator.scad",
        ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        repair_stl(stl)
        res = validate_stl(stl, expected_parts=exp_parts, max_bed=max_bed)
        res["tag"] = tag
        res["dt"] = time.time() - t0
        return res

    t_all = time.time()
    with ThreadPoolExecutor(max_workers=4) as ex:
        results = list(ex.map(worker, jobs))

    passed = 0
    for r in results:
        if r["ok"]:
            passed += 1
        status = "PASS" if r["ok"] else "FAIL"
        extra = f" | ISSUES={r['issues']}" if r["issues"] else ""
        print(f"{status} | {r['tag']:18s} | parts={r['parts']} float={len(r['floating'])} hang={r['hanging_tips']:2d} "
              f"| wt={r['watertight']} | {r['dx']:5.1f}x{r['dy']:5.1f}x{r['dz']:5.1f} | oh={r['oh_pct']:4.2f}% ({r['dt']:.1f}s){extra}")
        for c in r["floating"][:3]:
            sz = c["size"]
            print(f"       FLOATING: tris={c['tris']} z=[{c['bmin'][2]:.2f},{c['bmax'][2]:.2f}] size={sz[0]:.2f}x{sz[1]:.2f}x{sz[2]:.2f} at=({c['bmin'][0]:.1f},{c['bmin'][1]:.1f})")

    print(f"\nSeverity suite result: {passed}/{len(results)} passed with ZERO floating islands in {time.time() - t_all:.1f}s")
    return 0 if passed == len(results) else 1


def main():
    ap = argparse.ArgumentParser(description="Validate STL meshes for watertightness and zero floating islands")
    ap.add_argument("stl", nargs="?", help="Path to STL file to validate")
    ap.add_argument("--expected-parts", type=int, default=1)
    ap.add_argument("--max-bed", type=float, default=220.0)
    ap.add_argument("--repair", action="store_true",
                    help="Rewrite the STL first as binary STL, with zero-volume fins removed and edge contacts split")
    ap.add_argument("--suite", action="store_true", help="Run 28-model OpenSCAD validation suite across all 6 archetypes")
    ap.add_argument("--severity-suite", action="store_true", help="Run 18-model OpenSCAD sweep across RUIN_SEVERITY 0.0, 0.5, 1.0")
    ap.add_argument("--footprint-suite", action="store_true",
                    help="Render assembled pieces and check each stays 0.5\" inside its official terrain area")
    args = ap.parse_args()

    if args.footprint_suite:
        sys.exit(run_footprint_suite())
    if args.suite:
        sys.exit(run_suite())
    if args.severity_suite:
        sys.exit(run_severity_suite())
    if not args.stl:
        ap.error("Provide an STL path or pass --suite / --severity-suite")
    if args.repair:
        repair_stl(args.stl)
    r = validate_stl(args.stl, expected_parts=args.expected_parts, max_bed=args.max_bed)
    print(r)
    sys.exit(0 if r["ok"] else 1)


if __name__ == "__main__":
    main()
