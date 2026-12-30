#!/usr/bin/env python3
"""Renders random seeds of every piece type at random ruin severities and validates each.

For each piece type, this draws --count seeds and severities (the first two of
each type are severity 0 and 1, the rest uniform in between) and checks:

  1. the flat_pack STL with validate_stl.py: watertight, the expected number of
     parts, no floating parts, seated on Z = 0, fits the bed, small overhang area;
  2. the flat_pack STL as a slicer sees it, in 0.2 mm layers: no empty layer below
     the top, and no island that has nothing under it in the layer below (what
     slicers report as a floating region that needs support);
  3. the assembled piece stays 0.5" inside its terrain area, and a dense ruin and
     the light wall that share an area stay apart (paired by draw index);
  4. for two-story ruins, the deck fits its walls (check_fit.py).

Failing STLs are kept in --out for inspection.

Usage:
  python3 sweep.py                        # 100 of each piece type
  python3 sweep.py --count 10 --piece angled_center_ruin
  python3 sweep.py --rerun /tmp/terrain_sweep/results.json --out /tmp/rerun
"""

import argparse
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

import manifold3d as mf
import numpy as np
import trimesh
from shapely import wkb

import check_fit
import validate_stl as vs

HERE = os.path.dirname(os.path.abspath(__file__))
SCAD = os.path.join(HERE, "terrain_generator.scad")
LAYER_H = 0.2
TWO_STORY = {"large_L_ruin", "angled_center_ruin"}
# Islands smaller than this (mm^2) with nothing under them are below what a 0.4 mm nozzle prints.
MIN_ISLAND = 0.01
# A layer may step out this far past the one below it: a 45 degree overhang at 0.2 mm
# layers, which the edge of a 0.4 mm extrusion spans without support.
MAX_STEP = 0.25


def render(case, layout, part, seed, sev, out):
    piece, _, defines = vs.FOOTPRINT_CASES[case]
    cmd = ["openscad", "-q", "-o", out,
           "-D", f'PIECE_TYPE="{piece}"', "-D", f'PRINT_LAYOUT="{layout}"',
           "-D", f'PRINT_PART="{part}"', "-D", f"SEED={seed}",
           "-D", f"RUIN_SEVERITY={sev}", "-D", "INCLUDE_FOOTPRINT_PREVIEW=false"]
    for d in defines:
        cmd += ["-D", d]
    res = subprocess.run(cmd + [SCAD], capture_output=True, text=True)
    if res.returncode != 0 or not os.path.exists(out):
        raise RuntimeError(f"openscad {layout}/{part} failed: {res.stderr.strip()[-300:]}")
    vs.repair_stl(out)


def layer_issues(path):
    """Slices like a slicer and reports empty layers and islands with nothing within MAX_STEP below them."""
    tm = trimesh.load(path, force="mesh")
    m = mf.Manifold(mf.Mesh(vert_properties=np.asarray(tm.vertices, dtype=np.float32),
                            tri_verts=np.asarray(tm.faces, dtype=np.uint32)))
    top = float(tm.bounds[1][2])
    issues = []
    reach = None
    z = LAYER_H / 2
    while z < top - LAYER_H / 2:
        cs = m.slice(z)
        if cs.area() < 1e-3:
            issues.append(f"empty_layer_z{z:.1f}")
        elif reach is not None:
            for isl in cs.decompose():
                if isl.area() > MIN_ISLAND and (isl ^ reach).area() < 1e-4:
                    b = isl.bounds()
                    issues.append(f"unsupported_island_z{z:.1f}_at({b[0]:.0f},{b[1]:.0f})_{isl.area():.2f}mm2")
        reach = cs.offset(MAX_STEP, mf.JoinType.Round)
        z += LAYER_H
    return issues


def run_case(case, idx, seed, sev, out_dir):
    tag = f"{case}_i{idx:03d}_s{seed}_v{int(round(sev * 100)):03d}"
    issues = []
    outline = None
    with tempfile.TemporaryDirectory() as work:
        flat = os.path.join(work, tag + ".stl")
        try:
            render(case, "flat_pack", "all", seed, sev, flat)
            piece = vs.FOOTPRINT_CASES[case][0]
            r = vs.validate_stl(flat, expected_parts=2 if piece in TWO_STORY else 1)
            issues += r["issues"]
            issues += layer_issues(flat)

            meshes = []
            for part in ["walls_only", "deck_only"] if piece in TWO_STORY else ["all"]:
                p = os.path.join(work, f"{tag}_{part}_asm.stl")
                render(case, "assembled", part, seed, sev, p)
                meshes.append(trimesh.load(p, force="mesh"))
            area = vs.AREAS[vs.FOOTPRINT_CASES[case][1]]
            clearance = min(vs.footprint_clearance(tm, area) for tm in meshes)
            if clearance < vs.EDGE_CLEARANCE - 0.05:
                issues.append(f"edge_clearance_{clearance:.1f}mm")
            outline = wkb.dumps(vs.plan_outline(meshes))

            if piece in TWO_STORY:
                fit = check_fit.check(piece, seed, sev, [], 0.15, work)
                issues += [f"fit:{i}" for i in fit["issues"]]
        except Exception as e:  # noqa: BLE001
            issues.append(f"error:{e}")
        if issues and os.path.exists(flat):
            os.makedirs(out_dir, exist_ok=True)
            shutil.copy(flat, os.path.join(out_dir, tag + ".stl"))
    return {"case": case, "idx": idx, "seed": seed, "sev": sev, "tag": tag,
            "issues": issues, "outline": outline}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--count", type=int, default=100, help="pieces of each type")
    ap.add_argument("--piece", choices=sorted(vs.FOOTPRINT_CASES), action="append")
    ap.add_argument("--rng-seed", type=int, default=1, help="seed for drawing piece seeds and severities")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--out", default="/tmp/terrain_sweep", help="directory for failing STLs and results.json")
    ap.add_argument("--rerun", metavar="RESULTS_JSON", help="check only the cases that failed in an earlier results.json")
    args = ap.parse_args()

    os.makedirs(args.out, exist_ok=True)
    rng = random.Random(args.rng_seed)
    cases = args.piece or list(vs.FOOTPRINT_CASES)
    jobs = []
    # Draw for every piece type, so a --piece run checks the same seeds as a full one.
    for case in vs.FOOTPRINT_CASES:
        for i in range(args.count):
            sev = [0.0, 1.0][i] if i < 2 else round(rng.uniform(0, 1), 2)
            if case in cases:
                jobs.append((case, i, rng.randint(1, 9999), sev))
            else:
                rng.randint(1, 9999)
    if args.rerun:
        with open(args.rerun) as f:
            failed = {(r["case"], r["idx"]) for r in json.load(f) if r["issues"]}
        jobs = [j for j in jobs if (j[0], j[1]) in failed]

    t0 = time.time()
    results = []
    with ProcessPoolExecutor(args.jobs) as ex:
        futs = [ex.submit(run_case, *j, args.out) for j in jobs]
        for n, f in enumerate(as_completed(futs), 1):
            r = f.result()
            results.append(r)
            if r["issues"]:
                print(f"FAIL {r['tag']}: {' '.join(r['issues'][:6])}", flush=True)
            if n % 50 == 0:
                print(f"... {n}/{len(jobs)} in {time.time() - t0:.0f}s", flush=True)

    by = {(r["case"], r["idx"]): r for r in results}
    for dense, light in vs.SHARED_AREAS:
        for i in range(args.count):
            a, b = by.get((dense, i)), by.get((light, i))
            if not a or not b or not a["outline"] or not b["outline"]:
                continue
            gap = wkb.loads(a["outline"]).distance(wkb.loads(b["outline"]))
            if gap < vs.MIN_PIECE_GAP:
                a["issues"].append(f"gap_to_{light}_s{b['seed']}_{gap:.1f}mm")
                print(f"FAIL {a['tag']} + {b['tag']}: gap {gap:.1f}mm", flush=True)

    print()
    for case in cases:
        rs = [r for r in results if r["case"] == case]
        bad = [r for r in rs if r["issues"]]
        print(f"{case:24s} {len(rs) - len(bad):3d}/{len(rs)} valid")
    with open(os.path.join(args.out, "results.json"), "w") as f:
        json.dump([{k: v for k, v in r.items() if k != "outline"} for r in results], f, indent=1)
    failed = sum(bool(r["issues"]) for r in results)
    print(f"\n{len(results) - failed}/{len(results)} valid in {time.time() - t0:.0f}s; details in {args.out}/results.json")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
