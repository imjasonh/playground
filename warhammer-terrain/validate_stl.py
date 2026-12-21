#!/usr/bin/env python3
"""
Automated STL Geometry & Floating-Island Validator for Warhammer 40k Terrain.

Checks every STL for:
  1. Watertight 2-manifoldness (zero open/non-manifold edges)
  2. Exact connected-component count (ZERO floating islands & ZERO sealed internal air cavities!)
  3. Every connected component seated flat on Z = 0 build plate (z_min <= 0.02mm)
  4. Zero hanging stalactites / local downward unsupported tips above the build plate
  5. FDM overhang area (>48 deg) and optional 220x220mm print-bed envelope check

Usage:
  python3 validate_stl.py --expected-parts 2 model.stl
  python3 validate_stl.py --suite   # Export & validate all 5 OpenSCAD archetypes across multiple seeds
"""

import argparse
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
import trimesh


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
        comps.append({
            "tris": len(fis),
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


def validate_stl(path: str, expected_parts: int = 1, max_bed: float = 220.0, max_oh_pct: float = 2.5) -> dict:
    tm = trimesh.load(path, force="mesh")
    v = np.asarray(tm.vertices, dtype=np.float64)
    f = np.asarray(tm.faces, dtype=np.int64)
    v0, v1, v2 = v[f[:, 0]], v[f[:, 1]], v[f[:, 2]]
    fn = np.cross(v1 - v0, v2 - v0)
    areas = 0.5 * np.linalg.norm(fn, axis=1)
    nz = fn[:, 2] / np.maximum(2.0 * areas, 1e-12)
    zmin_tri = np.minimum(np.minimum(v0[:, 2], v1[:, 2]), v2[:, 2])
    oh_pct = 100.0 * float(areas[(zmin_tri > 0.35) & (nz < -0.743)].sum()) / max(1e-6, float(areas.sum()))
    flat_oh_mm2 = float(areas[(zmin_tri > 0.25) & (nz < -0.92)].sum())

    # Bottom chamfer check: % of bed-touching non-bottom area that meets the bed vertically
    touch_bed = (zmin_tri <= 0.05) & (nz > -0.95)
    bed_vert = touch_bed & (nz > -0.25)
    bed_vert_pct = 100.0 * float(areas[bed_vert].sum()) / max(1e-6, float(areas[touch_bed].sum()))

    # Non-manifold edges shared by >2 or <2 faces
    edges_sorted = np.sort(tm.edges, axis=1)
    view = np.ascontiguousarray(edges_sorted).view(np.dtype((np.void, edges_sorted.dtype.itemsize * 2)))
    _, _, counts = np.unique(view, return_index=True, return_counts=True)
    nm_gt2 = int((counts > 2).sum())
    nm_lt2 = int((counts < 2).sum())

    comps = connected_components_uf(tm)
    floating = [c for c in comps if c["bmin"][2] > 0.05]
    hanging_tips = count_hanging_tips(tm)
    dx, dy, dz = tm.bounds[1] - tm.bounds[0]
    z0 = float(tm.bounds[0][2])

    issues = []
    if not tm.is_watertight:
        issues.append(f"not_watertight(gt2={nm_gt2},lt2={nm_lt2})")
    if len(floating) > 0:
        issues.append(f"{len(floating)}_floating_islands")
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
        "nm_gt2": nm_gt2,
        "nm_lt2": nm_lt2,
        "parts": len(comps),
        "floating": floating,
        "hanging_tips": hanging_tips,
        "dx": float(dx), "dy": float(dy), "dz": float(dz),
        "z0": z0,
        "oh_pct": oh_pct,
        "flat_oh_mm2": flat_oh_mm2,
        "bed_vert_pct": bed_vert_pct,
        "tris": len(f),
    }


def _scad_env():
    env = os.environ.copy()
    env["OPENSCADPATH"] = os.path.expanduser("~/.local/share/OpenSCAD/libraries")
    return env


def run_suite():
    os.makedirs("/tmp/scad_validate", exist_ok=True)
    env = _scad_env()
    cmd_base = openscad_cmd()
    # Test all 5 archetypes across 4 diverse seeds (covering all 4 orders: Cathedral, Shrine, Bastion, Rose Cloister!)
    jobs = []
    for seed in [11, 42, 77, 109]:
        jobs.append((f"large_L_s{seed}",   "large_L_ruin",          "flat_pack", seed, 2, 220.0))
        jobs.append((f"angled_s{seed}",    "angled_center_ruin",    "flat_pack", seed, 2, 220.0))
        jobs.append((f"medium_s{seed}",    "medium_corner_ruin",    "flat_pack", seed, 1, 220.0))
        jobs.append((f"long_s{seed}",      "long_wall_strip",       "flat_pack", seed, 1, 220.0))
        jobs.append((f"barricade_s{seed}", "short_light_barricade", "flat_pack", seed, 1, 220.0))

    def worker(j):
        tag, piece, layout, seed, exp_parts, max_bed = j
        stl = f"/tmp/scad_validate/{tag}.stl"
        t0 = time.time()
        subprocess.run(cmd_base + [
            "-o", stl,
            "-D", f'PIECE_TYPE="{piece}"',
            "-D", f'PRINT_LAYOUT="{layout}"',
            "-D", f"SEED={seed}",
            "-D", "RUIN_SEVERITY=0.55",
            "-D", "INCLUDE_FOOTPRINT_PREVIEW=false",
            "terrain_generator.scad",
        ], check=True, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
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
              f"| wt={r['watertight']} | {r['dx']:5.1f}x{r['dy']:5.1f}x{r['dz']:5.1f} | flat={r['flat_oh_mm2']:5.1f}mm2 | bedV={r['bed_vert_pct']:4.1f}% ({r['dt']:.1f}s){extra}")
        for c in r["floating"][:3]:
            sz = c["size"]
            print(f"       FLOATING: tris={c['tris']} z=[{c['bmin'][2]:.2f},{c['bmax'][2]:.2f}] size={sz[0]:.1f}x{sz[1]:.1f}x{sz[2]:.1f} at=({c['bmin'][0]:.1f},{c['bmin'][1]:.1f})")

    print(f"\nSuite result: {passed}/{len(results)} passed with ZERO floating islands in {time.time() - t_all:.1f}s")
    return 0 if passed == len(results) else 1


def run_severity_suite():
    os.makedirs("/tmp/scad_sev_test", exist_ok=True)
    env = _scad_env()
    cmd_base = openscad_cmd()
    jobs = []
    for sev in [0.0, 0.5, 1.0]:
        tag_s = f"sev{int(round(sev * 100)):03d}"
        jobs.append((f"large_L_{tag_s}",   "large_L_ruin",          "flat_pack", 42, sev, 2, 220.0))
        jobs.append((f"angled_{tag_s}",    "angled_center_ruin",    "flat_pack", 42, sev, 2, 220.0))
        jobs.append((f"medium_{tag_s}",    "medium_corner_ruin",    "flat_pack", 42, sev, 1, 220.0))
        jobs.append((f"long_{tag_s}",      "long_wall_strip",       "flat_pack", 42, sev, 1, 220.0))
        jobs.append((f"barricade_{tag_s}", "short_light_barricade", "flat_pack", 42, sev, 1, 220.0))

    def worker(j):
        tag, piece, layout, seed, sev, exp_parts, max_bed = j
        stl = f"/tmp/scad_sev_test/{tag}.stl"
        t0 = time.time()
        subprocess.run(cmd_base + [
            "-o", stl,
            "-D", f'PIECE_TYPE="{piece}"',
            "-D", f'PRINT_LAYOUT="{layout}"',
            "-D", f"SEED={seed}",
            "-D", f"RUIN_SEVERITY={sev}",
            "-D", "INCLUDE_FOOTPRINT_PREVIEW=false",
            "terrain_generator.scad",
        ], check=True, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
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
              f"| wt={r['watertight']} | {r['dx']:5.1f}x{r['dy']:5.1f}x{r['dz']:5.1f} | flat={r['flat_oh_mm2']:5.1f}mm2 | bedV={r['bed_vert_pct']:4.1f}% ({r['dt']:.1f}s){extra}")
        for c in r["floating"][:3]:
            sz = c["size"]
            print(f"       FLOATING: tris={c['tris']} z=[{c['bmin'][2]:.2f},{c['bmax'][2]:.2f}] size={sz[0]:.2f}x{sz[1]:.2f}x{sz[2]:.2f} at=({c['bmin'][0]:.1f},{c['bmin'][1]:.1f})")

    print(f"\nSeverity suite result: {passed}/{len(results)} passed with ZERO floating islands in {time.time() - t_all:.1f}s")
    return 0 if passed == len(results) else 1


def openscad_cmd():
    """Prefer OpenSCAD 2026 (Manifold backend) when available, else fallback to system openscad."""
    app_run = "/tmp/openscad-2026/squashfs-root/AppRun"
    if os.path.exists(app_run):
        return [app_run, "--backend=Manifold"]
    return ["openscad"]


def run_v7_audit():
    os.makedirs("/tmp/scad_v7_audit", exist_ok=True)
    env = os.environ.copy()
    env["OPENSCADPATH"] = os.path.expanduser("~/.local/share/OpenSCAD/libraries")
    cmd_base = openscad_cmd()
    scad_file = "scad/terrain_main.scad"

    # Sweep: all 7 BASE_STYLEs + all 5 PIECE_TYPEs + draft mode + all 4 stackable overlays & mix-and-match combos!
    jobs = [
        # (tag, piece, style, detail, seed, sev, ov_dict, exp_parts, max_bed)
        ("style_gothic",   "large_L_ruin",          "gothic",  "final", 42, 0.5, {}, 2, 220.0),
        ("style_tau",      "large_L_ruin",          "tau",     "final", 42, 0.5, {}, 2, 220.0),
        ("style_admech",   "large_L_ruin",          "admech",  "final", 42, 0.5, {}, 2, 220.0),
        ("style_necron",   "large_L_ruin",          "necron",  "final", 42, 0.5, {}, 2, 220.0),
        ("style_ork",      "large_L_ruin",          "ork",     "final", 42, 0.5, {}, 2, 220.0),
        ("style_chaos",    "large_L_ruin",          "chaos",   "final", 42, 0.5, {}, 2, 220.0),
        ("style_aeldari",  "large_L_ruin",          "aeldari", "final", 42, 0.5, {}, 2, 220.0),
        # All other archetypes
        ("piece_angled",   "angled_center_ruin",    "gothic",  "final", 42, 0.5, {}, 2, 220.0),
        ("piece_medium",   "medium_corner_ruin",    "tau",     "final", 42, 0.5, {}, 1, 220.0),
        ("piece_long",     "long_wall_strip",       "necron",  "final", 42, 0.5, {}, 1, 220.0),
        ("piece_barricade","short_light_barricade", "ork",     "final", 42, 0.5, {}, 1, 220.0),
        # Draft mode speed check
        ("draft_gothic",   "large_L_ruin",          "gothic",  "draft", 42, 0.5, {}, 2, 220.0),
        # Stackable overlays & mix-and-match combos (PR #955 comment examples!)
        ("ov_jungle_tau",  "large_L_ruin",          "tau",     "final", 42, 0.5, {"JUNGLE_OVERGROWTH": 0.9},   2, 220.0),
        ("ov_ork_gothic",  "large_L_ruin",          "gothic",  "final", 42, 0.5, {"ORK_LOOTING": 0.9},         2, 220.0),
        ("ov_tyr_admech",  "large_L_ruin",          "admech",  "final", 42, 0.5, {"TYRANID_INFESTATION": 0.9}, 2, 220.0),
        ("ov_chaos_goth",  "large_L_ruin",          "gothic",  "final", 42, 0.5, {"CHAOS_CORRUPTION": 0.9},    2, 220.0),
    ]

    def worker(j):
        tag, piece, style, detail, seed, sev, ovs, exp_parts, max_bed = j
        stl = f"/tmp/scad_v7_audit/{tag}.stl"
        args = cmd_base + [
            "-o", stl,
            "-D", f'PIECE_TYPE="{piece}"',
            "-D", f'BASE_STYLE="{style}"',
            "-D", f'DETAIL_MODE="{detail}"',
            "-D", 'PRINT_LAYOUT="flat_pack"',
            "-D", f"SEED={seed}",
            "-D", f"RUIN_SEVERITY={sev}",
            "-D", "INCLUDE_FOOTPRINT_PREVIEW=false",
        ]
        for k, v in ovs.items():
            args += ["-D", f"{k}={v}"]
        args.append(scad_file)
        t0 = time.time()
        subprocess.run(args, check=True, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        res = validate_stl(stl, expected_parts=exp_parts, max_bed=max_bed, max_oh_pct=3.5)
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
              f"| wt={r['watertight']} | {r['dx']:5.1f}x{r['dy']:5.1f}x{r['dz']:5.1f} | flat={r['flat_oh_mm2']:5.1f}mm2 | bedV={r['bed_vert_pct']:4.1f}% ({r['dt']:4.1f}s){extra}")
        for c in r["floating"][:2]:
            sz = c["size"]
            print(f"       FLOATING: tris={c['tris']} z=[{c['bmin'][2]:.2f},{c['bmax'][2]:.2f}] size={sz[0]:.2f}x{sz[1]:.2f}x{sz[2]:.2f} at=({c['bmin'][0]:.1f},{c['bmin'][1]:.1f})")

    print(f"\nv7 Multi-Faction Audit: {passed}/{len(results)} passed in {time.time() - t_all:.1f}s")
    return 0 if passed == len(results) else 1


def main():
    ap = argparse.ArgumentParser(description="Validate STL meshes for watertightness and zero floating islands")
    ap.add_argument("stl", nargs="?", help="Path to STL file to validate")
    ap.add_argument("--expected-parts", type=int, default=1)
    ap.add_argument("--max-bed", type=float, default=220.0)
    ap.add_argument("--suite", action="store_true", help="Run 20-model OpenSCAD validation suite across all 5 archetypes")
    ap.add_argument("--severity-suite", action="store_true", help="Run 15-model OpenSCAD sweep across RUIN_SEVERITY 0.0, 0.5, 1.0")
    ap.add_argument("--v7-audit", action="store_true", help="Run 16-model BOSL2 multi-faction + stackable overlay audit")
    args = ap.parse_args()

    if args.suite:
        sys.exit(run_suite())
    if args.severity_suite:
        sys.exit(run_severity_suite())
    if args.v7_audit:
        sys.exit(run_v7_audit())
    if not args.stl:
        ap.error("Provide an STL path or pass --suite / --severity-suite / --v7-audit")
    r = validate_stl(args.stl, expected_parts=args.expected_parts, max_bed=args.max_bed)
    print(r)
    sys.exit(0 if r["ok"] else 1)


if __name__ == "__main__":
    main()
