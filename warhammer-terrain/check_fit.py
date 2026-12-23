#!/usr/bin/env python3
"""Checks that a flat_pack slide-in deck fits its printed walls.

For each two-story piece, this renders the walls and the deck with their print
tolerances, places the deck where it sits in the walls (DECK_POSE="installed"),
and checks with mesh booleans that:

  1. the installed deck overlaps no wall geometry,
  2. it keeps at least --min-gap of clearance to the walls while it rests on the
     ledger,
  3. it rests on the ledger (lowering it collides),
  4. its tabs stop it from lifting straight out (raising it collides), and
  5. it can be assembled without force: lowered straight down at a point on the
     corner bisector, then slid along the bisector into the pockets, with no
     collision anywhere on that path.

Usage:
  python3 check_fit.py                      # both pieces, a few seeds and severities
  python3 check_fit.py --piece angled_center_ruin --seeds 42 7 --severities 0.5
"""

import argparse
import math
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

import manifold3d as mf
import numpy as np
import trimesh

HERE = os.path.dirname(os.path.abspath(__file__))
SCAD = os.path.join(HERE, "terrain_generator.scad")

# Direction the deck slides out of its corner, away from both walls.
RETREAT_DEG = {"large_L_ruin": 45.0, "angled_center_ruin": 60.0}

# Overlap below this volume (mm^3) is boolean noise on touching faces.
NOISE_VOL = 0.05


def render(piece, seed, severity, part, out, defines):
    cmd = [
        "openscad", "-q", "-o", out,
        "-D", f'PIECE_TYPE="{piece}"', "-D", f"SEED={seed}",
        "-D", f"RUIN_SEVERITY={severity}", "-D", 'PRINT_LAYOUT="flat_pack"',
        "-D", f'PRINT_PART="{part}"', "-D", 'DECK_POSE="installed"',
        "-D", "INCLUDE_FOOTPRINT_PREVIEW=false",
    ]
    for d in defines:
        cmd += ["-D", d]
    cmd.append(SCAD)
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0 or not os.path.exists(out):
        raise RuntimeError(f"openscad failed for {part}: {res.stderr[-400:]}")


def load(path):
    tm = trimesh.load(path, force="mesh")
    mesh = mf.Mesh(
        vert_properties=np.asarray(tm.vertices, dtype=np.float32),
        tri_verts=np.asarray(tm.faces, dtype=np.uint32),
    )
    m = mf.Manifold(mesh)
    if m.status() != mf.Error.NoError:
        raise RuntimeError(f"{path}: not a manifold mesh ({m.status()})")
    return m


def overlap(walls, deck, dx=0.0, dy=0.0, dz=0.0):
    return (walls ^ deck.translate((dx, dy, dz))).volume()


def check(piece, seed, severity, defines, min_gap, work):
    tag = f"{piece}_s{seed}_v{int(round(severity * 100))}"
    wp = os.path.join(work, tag + "_walls.stl")
    dp = os.path.join(work, tag + "_deck.stl")
    render(piece, seed, severity, "walls_only", wp, defines)
    render(piece, seed, severity, "deck_only", dp, defines)
    walls, deck = load(wp), load(dp)

    issues = []
    installed = overlap(walls, deck)
    if installed > NOISE_VOL:
        issues.append(f"overlaps_walls_{installed:.2f}mm3")

    # The deck has 0.35 mm of vertical play between the ledger and the pocket roofs, so
    # float it midway to measure the sideways clearance rather than contact with either.
    gap = walls.min_gap(deck.translate((0, 0, 0.175)), 2.0) if installed <= NOISE_VOL else 0.0
    if gap < min_gap:
        issues.append(f"clearance_{gap:.2f}mm")

    if overlap(walls, deck, dz=-0.3) <= NOISE_VOL:
        issues.append("not_resting_on_ledger")
    if overlap(walls, deck, dz=1.0) <= NOISE_VOL:
        issues.append("lifts_out_freely")

    a = math.radians(RETREAT_DEG[piece])
    ux, uy = math.cos(a), math.sin(a)
    top = walls.bounding_box()[5] + 1.0
    z0 = deck.bounding_box()[2]
    slide_z = 0.1
    entry = None
    s = 0.0
    while s <= 12.0:
        if overlap(walls, deck, s * ux, s * uy, slide_z) > NOISE_VOL:
            issues.append(f"slide_blocked_at_{s:.2f}mm")
            break
        lift_ok = True
        z = slide_z
        while z0 + z < top:
            z += 0.5
            if overlap(walls, deck, s * ux, s * uy, z) > NOISE_VOL:
                lift_ok = False
                break
        if lift_ok:
            entry = s
            break
        s += 0.25
    if entry is None and not any(i.startswith("slide_blocked") for i in issues):
        issues.append("no_clear_drop_in_point")

    return {
        "tag": tag,
        "ok": not issues,
        "issues": issues,
        "clearance": round(gap, 3),
        "slide_in": entry,
        "deck_parts": len(deck.decompose()),
        "wall_parts": len(walls.decompose()),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--piece", choices=sorted(RETREAT_DEG), action="append")
    ap.add_argument("--seeds", type=int, nargs="+", default=[42, 7, 1585, 3079])
    ap.add_argument("--severities", type=float, nargs="+", default=[0.0, 0.5, 1.0])
    ap.add_argument("--min-gap", type=float, default=0.15,
                    help="smallest clearance (mm) between the resting deck and the walls")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("-D", dest="defines", action="append", default=[],
                    help="extra OpenSCAD define, VAR=VALUE")
    args = ap.parse_args()

    pieces = args.piece or sorted(RETREAT_DEG)
    jobs = [(p, s, v) for p in pieces for s in args.seeds for v in args.severities]
    with tempfile.TemporaryDirectory() as work, ThreadPoolExecutor(args.jobs) as ex:
        futs = [ex.submit(check, p, s, v, args.defines, args.min_gap, work) for p, s, v in jobs]
        failed = 0
        for f in futs:
            try:
                r = f.result()
            except Exception as e:  # noqa: BLE001
                failed += 1
                print(f"ERROR {e}")
                continue
            failed += not r["ok"]
            status = "ok  " if r["ok"] else "FAIL"
            print(f"{status} {r['tag']:<34} gap={r['clearance']:.2f} slide_in={r['slide_in']} "
                  f"parts={r['wall_parts']}+{r['deck_parts']} {' '.join(r['issues'])}")
    print(f"{len(jobs) - failed}/{len(jobs)} fit")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
