#!/usr/bin/env python3
"""
Render every piece one 11th Edition board needs, plus its footprint templates.

One board holds 4 large areas, 2 wedges, 4 medium areas, 2 long strips, and 4 short
strips. Each large area and wedge also gets a light corner wall beside its dense ruin.

By default every piece uses the same seed, so each distinct piece is rendered once and
the manifest gives how many copies to print. With --vary-seeds, each copy gets its own
seed derived from --seed, so no two ruins on the board look alike.

Usage:
  python3 generate_board.py --out board --seed 42
  python3 generate_board.py --out board --seed 42 --vary-seeds --validate
  python3 generate_board.py --dry-run --vary-seeds
"""

import argparse
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import trimesh

from validate_stl import connected_components_uf, repair_stl, validate_stl

HERE = os.path.dirname(os.path.abspath(__file__))
SCAD = os.path.join(HERE, "terrain_generator.scad")
BED = 220.0

# (name, PIECE_TYPE, terrain area, copies per board, extra defines, parts in flat_pack)
PIECES = [
    ("large_L_ruin", "large_L_ruin", "large_rect", 4, [], 2),
    ("angled_center_ruin", "angled_center_ruin", "angled_poly", 2, [], 2),
    ("medium_corner_ruin", "medium_corner_ruin", "medium_rect", 4, [], 1),
    ("long_wall_strip", "long_wall_strip", "long_strip", 2, [], 1),
    ("short_light_barricade", "short_light_barricade", "short_strip", 4, [], 1),
    ("light_wall_large", "light_corner_wall", "large_rect", 4, ['LIGHT_WALL_AREA="large_rect"'], 1),
    ("light_wall_wedge", "light_corner_wall", "angled_poly", 2, ['LIGHT_WALL_AREA="angled_poly"'], 1),
]

# (terrain area, copies per board). Areas longer than the bed are split with dovetails.
TEMPLATES = [
    ("large_rect", 4),
    ("angled_poly", 2),
    ("medium_rect", 4),
    ("long_strip", 2),
    ("short_strip", 4),
]
SPLIT_AREAS = {"large_rect", "angled_poly", "long_strip"}


def derived_seed(base, index):
    """Deterministic, well-spread seed in 1..9999 for the index-th copy on the board."""
    return 1 + (base * 7919 + index * 104729) % 9999


def plan_jobs(args):
    jobs = []
    index = 0
    for name, piece, area, count, defines, parts in PIECES:
        if args.vary_seeds:
            for copy in range(count):
                index += 1
                jobs.append({
                    "name": name, "piece": piece, "area": area, "count": 1,
                    "seeds": [derived_seed(args.seed, index + k * 1000) for k in range(args.retries + 1)],
                    "defines": defines, "parts": parts, "file": f"{name}_{copy + 1}",
                })
        else:
            jobs.append({
                "name": name, "piece": piece, "area": area, "count": count,
                "seeds": [args.seed], "defines": defines, "parts": parts, "file": name,
            })

    if args.templates != "none":
        for area, count in TEMPLATES:
            split = area in SPLIT_AREAS and not args.no_split_templates
            jobs.append({
                "name": f"template_{area}", "piece": "footprint_template", "area": area, "count": count,
                "seeds": [None], "parts": 2 if split else 1, "file": f"template_{area}",
                "defines": [f'FOOTPRINT_SHAPE="{area}"', f'TEMPLATE_STYLE="{args.templates}"',
                            f"SPLIT_TEMPLATE={'true' if split else 'false'}"],
            })
    return jobs


def check(stl, job, layout):
    """Print-readiness issues for one STL; each part must fit the bed on its own."""
    if layout != "flat_pack":
        return []
    res = validate_stl(stl, expected_parts=job["parts"], max_bed=0)
    issues = list(res["issues"])
    tm = trimesh.load(stl, force="mesh")
    for comp in connected_components_uf(tm):
        dx, dy = comp["size"][:2]
        if dx > BED or dy > BED:
            issues.append(f"part_exceeds_bed_{dx:.1f}x{dy:.1f}")
    return issues


def render(job, args):
    for seed in job["seeds"]:
        suffix = "" if seed is None else f"_s{seed}"
        stl = os.path.join(args.out, f"{job['file']}{suffix}.stl")
        cmd = [args.openscad, "-o", stl,
               "-D", f'PIECE_TYPE="{job["piece"]}"',
               "-D", f'PRINT_LAYOUT="{args.layout}"',
               "-D", f"RUIN_SEVERITY={args.severity}",
               "-D", "INCLUDE_FOOTPRINT_PREVIEW=false"]
        if seed is not None:
            cmd += ["-D", f"SEED={seed}"]
        for d in job["defines"] + args.define:
            cmd += ["-D", d]
        t0 = time.time()
        proc = subprocess.run(cmd + [SCAD], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        issues = [] if proc.returncode == 0 else ["openscad_failed"]
        if not issues:
            repair_stl(stl)
        if not issues and args.validate:
            issues = check(stl, job, args.layout)
        result = {**job, "seed": seed, "file": os.path.basename(stl), "issues": issues,
                  "seconds": round(time.time() - t0, 1)}
        if not issues:
            return result
        if os.path.exists(stl):
            os.remove(stl)
        if proc.returncode != 0:
            result["stderr"] = proc.stderr.strip().splitlines()[-3:]
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", default="board", help="output directory (default: board)")
    ap.add_argument("--seed", type=int, default=42, help="board seed, 1..9999 (default: 42)")
    ap.add_argument("--vary-seeds", action="store_true",
                    help="give every copy its own seed derived from --seed instead of sharing one")
    ap.add_argument("--retries", type=int, default=2,
                    help="with --vary-seeds, other derived seeds to try when a copy fails (default: 2)")
    ap.add_argument("--severity", type=float, default=0.5, help="RUIN_SEVERITY, 0.0..1.0 (default: 0.5)")
    ap.add_argument("--layout", choices=["flat_pack", "assembled"], default="flat_pack")
    ap.add_argument("--templates", choices=["frame", "solid", "none"], default="frame",
                    help="footprint template style, or none to skip them (default: frame)")
    ap.add_argument("--no-split-templates", action="store_true",
                    help="print large, wedge, and long templates in one piece (needs a bed over 220 mm)")
    ap.add_argument("--define", "-D", action="append", default=[], metavar="VAR=VALUE",
                    help="extra OpenSCAD define for every piece, for example -D SOLID_GROUND_WINDOWS=true")
    ap.add_argument("--jobs", "-j", type=int, default=os.cpu_count() or 4, help="parallel OpenSCAD renders")
    ap.add_argument("--validate", action="store_true",
                    help="check each flat_pack STL is watertight, one piece per part, seated, and fits the bed")
    ap.add_argument("--openscad", default="openscad", help="OpenSCAD binary")
    ap.add_argument("--dry-run", action="store_true", help="print the plan without rendering")
    args = ap.parse_args()

    if not 1 <= args.seed <= 9999:
        ap.error("--seed must be in 1..9999")
    if not args.vary_seeds:
        args.retries = 0

    jobs = plan_jobs(args)
    if args.dry_run:
        for j in jobs:
            seed = "-" if j["seeds"][0] is None else j["seeds"][0]
            print(f"{j['count']} x {j['name']:22s} seed={seed}")
        print(f"\n{len(jobs)} renders, {sum(j['count'] for j in jobs)} printed pieces")
        return 0

    os.makedirs(args.out, exist_ok=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        results = list(ex.map(lambda j: render(j, args), jobs))

    failed = [r for r in results if r["issues"]]
    for r in results:
        status = "FAIL" if r["issues"] else "ok  "
        seed = "-" if r["seed"] is None else r["seed"]
        note = f" {r['issues']}" if r["issues"] else ""
        print(f"{status} {r['count']} x {r['file']:36s} seed={seed} ({r['seconds']}s){note}")
        for line in r.get("stderr", []):
            print(f"       {line}")

    manifest = {
        "seed": args.seed,
        "vary_seeds": args.vary_seeds,
        "severity": args.severity,
        "layout": args.layout,
        "templates": args.templates,
        "defines": args.define,
        "pieces": [{k: r[k] for k in ("file", "name", "piece", "area", "seed", "count")}
                   for r in results if not r["issues"]],
        "failed": [{k: r[k] for k in ("name", "seeds", "issues")} for r in failed],
    }
    with open(os.path.join(args.out, "manifest.json"), "w") as f:
        json.dump(manifest, f, indent=2)

    printed = sum(r["count"] for r in results if not r["issues"])
    print(f"\n{len(results) - len(failed)}/{len(results)} STLs, {printed} printed pieces in "
          f"{time.time() - t0:.0f}s -> {os.path.join(args.out, 'manifest.json')}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
