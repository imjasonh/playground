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
  5. it can be assembled by hand: lowered straight down at a point on the corner
     bisector, then slid along the bisector into the pockets, keeping --min-gap
     of clearance to the walls at every step of that path, and
  6. it can be glued: the deck bears on the ledger over at least GLUE_MIN_AREA
     on each wing, so a bead of glue on the ledger holds each wing down.

--animate DIR also renders the assembly to DIR/<piece>_s<seed>_v<sev>.mp4, with
the clearance of each frame in the caption.

Usage:
  python3 check_fit.py                      # both pieces, a few seeds and severities
  python3 check_fit.py --piece angled_center_ruin --seeds 42 7 --severities 0.5
  python3 check_fit.py --piece large_L_ruin --seeds 42 --severities 0.5 --animate /tmp/asm
"""

import argparse
import math
import os
import subprocess
import shutil
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

import manifold3d as mf
import numpy as np
import trimesh
from PIL import Image, ImageDraw

HERE = os.path.dirname(os.path.abspath(__file__))
SCAD = os.path.join(HERE, "terrain_generator.scad")

# Direction the deck slides out of its corner, away from both walls.
RETREAT_DEG = {"large_L_ruin": 45.0, "angled_center_ruin": 60.0}

# Overlap below this volume (mm^3) is boolean noise on touching faces.
NOISE_VOL = 0.05

# The deck can rise FIT_TOL between the ledger and the pocket roofs. While it slides in
# it is held midway, so the clearance measured is to the sides, not the ledger it rides on.
FIT_TOL = 0.35
MID_PLAY = FIT_TOL / 2

# Path steps (mm). Each is under twice the smallest allowed gap's worth of motion at
# the walls' steepest faces, so a collision can't hide between two samples.
SLIDE_STEP = 0.25
DROP_STEP = 0.5
MAX_RETREAT = 16.0

# Smallest ledger contact (mm^2) on each wing for a glue joint that holds the wing down.
GLUE_MIN_AREA = 300.0

# gap() searches this far (mm); the animation caption shows larger gaps as this.
GAP_SEARCH = 3.0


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


def gap(walls, deck, x, y, z):
    return walls.min_gap(deck.translate((x, y, z)), GAP_SEARCH)


def assembly_path(walls, deck, piece, min_gap):
    """Finds the nearest drop-in point on the bisector with min_gap clearance all the way.

    Returns the poses (x, y, z, clearance, phase) from above the walls down to the drop-in
    point and in to the installed pose, that point's distance from the corner, and the
    smallest clearance on the path with where it occurs.
    """
    a = math.radians(RETREAT_DEG[piece])
    ux, uy = math.cos(a), math.sin(a)
    rise = walls.bounding_box()[5] - deck.bounding_box()[2] + 2.0

    slide = []
    s = 0.0
    while s <= MAX_RETREAT:
        slide.append((s * ux, s * uy, MID_PLAY, gap(walls, deck, s * ux, s * uy, MID_PLAY), "slide"))
        if slide[-1][3] < min_gap:
            break
        drop = []
        z = rise
        while z > MID_PLAY:
            drop.append((s * ux, s * uy, z, gap(walls, deck, s * ux, s * uy, z), "lower"))
            if drop[-1][3] < min_gap:
                break
            z -= DROP_STEP
        if drop[-1][3] >= min_gap:
            settle = [(0.0, 0.0, MID_PLAY - f * MID_PLAY, None, "settle") for f in (0.5, 1.0)]
            path = drop + slide[::-1] + settle
            worst = min((p[3], f"{p[4]}_{math.hypot(p[0], p[1]):.2f}mm_z{p[2]:.2f}")
                        for p in path if p[3] is not None)
            return path, s, worst
        s += SLIDE_STEP
    worst = min((p[3], f"slide_{math.hypot(p[0], p[1]):.2f}mm") for p in slide)
    return slide[::-1], None, worst


def glue_areas(walls, deck, piece, dz=0.1):
    """Area (mm^2) where the resting deck bears on the walls, on each side of the bisector.

    The ledger runs round the corner as one patch, so it is split by the vertical plane
    through the bisector at the corner, the contact point furthest back along it.
    """
    contact = walls ^ deck.translate((0, 0, -dz))
    if contact.is_empty():
        return {"wing_a": 0.0, "wing_b": 0.0}
    a = math.radians(RETREAT_DEG[piece])
    u = np.array([math.cos(a), math.sin(a)])
    verts = np.asarray(contact.to_mesh().vert_properties)[:, :2]
    corner = verts[np.argmin(verts @ u)]
    normal = (-u[1], u[0], 0.0)
    side_a, side_b = contact.split_by_plane(normal, float(np.dot(normal[:2], corner)))
    return {"wing_a": side_b.volume() / dz, "wing_b": side_a.volume() / dz}


def section_lines(mesh, x, shift=(0.0, 0.0)):
    """Outline segments of mesh cut by the plane at x, as ((y, z), (y, z)) pairs moved by shift."""
    segs = trimesh.intersections.mesh_plane(mesh, (1.0, 0.0, 0.0), (x, 0.0, 0.0))
    return [((a[1] + shift[0], a[2] + shift[1]), (b[1] + shift[0], b[2] + shift[1])) for a, b in segs]


def animate(result, out_dir, min_gap, fps=24):
    """Renders the assembly path with OpenSCAD and writes <tag>.mp4 to out_dir."""
    path = result["path"]
    frames = []
    for i, p in enumerate(path):
        frames.append(p)
        if i + 1 < len(path):
            nxt = path[i + 1]
            steps = max(1, int(round(max(abs(nxt[2] - p[2]) / 1.5, math.hypot(nxt[0] - p[0], nxt[1] - p[1]) / 0.25))))
            for k in range(1, steps):
                f = k / steps
                frames.append(tuple(p[j] + (nxt[j] - p[j]) * f for j in range(3)) + (None, nxt[4]))
    frames += [path[-1]] * fps
    work = tempfile.mkdtemp(prefix="asm_")
    walls, deck = load_cached(result["walls_stl"]), load_cached(result["deck_stl"])
    a = math.radians(RETREAT_DEG[result["piece"]])
    ux, uy = math.cos(a), math.sin(a)
    wb = walls.bounding_box()
    cx, cy, cz = (wb[0] + wb[3]) / 2, (wb[1] + wb[4]) / 2, (wb[2] + wb[5]) / 2
    # Walls pulled toward the deck overlap it only where its tabs sit in their pockets.
    # The close-up slices through a tab in the wall along x, across that wall.
    tabs = [t.bounding_box() for t in (walls.translate((ux * 3, uy * 3, 0)) ^ deck).decompose()]
    tb = max((t for t in tabs if t[3] - t[0] > t[4] - t[1]), key=lambda t: t[3] - t[0])
    tx, ty, tz = (tb[0] + tb[3]) / 2, (tb[1] + tb[4]) / 2, (tb[2] + tb[5]) / 2
    wall_mesh = trimesh.load(result["walls_stl"])
    deck_mesh = trimesh.load(result["deck_stl"])
    wall_lines = section_lines(wall_mesh, tx)
    scale = 10.0

    def section_image(x, y, z):
        """Draws the y-z section at x = tx: wall outline in tan, deck outline in blue."""
        img = Image.new("RGB", (720, 600), "white")
        d = ImageDraw.Draw(img)

        def px(pt):
            return (360 + (pt[0] - ty) * scale, 300 - (pt[1] - tz) * scale)

        for lines, color in ((wall_lines, (150, 130, 100)),
                             (section_lines(deck_mesh, tx - x, (y, z)), (50, 100, 210))):
            for a_, b_ in lines:
                d.line([px(a_), px(b_)], fill=color, width=2)
        return img

    overview = f"--camera={cx + ux * 330},{cy + uy * 330},{cz + 260},{cx},{cy},{cz}"

    def frame(i):
        x, y, z, g, phase = frames[i]
        scad = os.path.join(work, f"f{i:04d}.scad")
        png = os.path.join(work, f"f{i:04d}.png")
        with open(scad, "w") as f:
            f.write(f'color([0.72, 0.68, 0.6]) import("{result["walls_stl"]}");\n'
                    f'color([0.35, 0.55, 0.85]) translate([{x}, {y}, {z}]) import("{result["deck_stl"]}");\n')
        subprocess.run(["openscad", "-q", "--preview", "--imgsize=720,600", overview,
                        "--projection=p", "--colorscheme=Tomorrow", "-o", png, scad],
                       capture_output=True, check=True)
        imgs = [Image.open(png).convert("RGB"), section_image(x, y, z)]
        canvas = Image.new("RGB", (1440, 660), "white")
        canvas.paste(imgs[0], (0, 60))
        canvas.paste(imgs[1], (720, 60))
        if g is None:
            g = gap(walls, deck, x, y, max(z, MID_PLAY))
        d = ImageDraw.Draw(canvas)
        color = (0, 120, 0) if g >= min_gap or phase == "settle" else (200, 0, 0)
        d.text((16, 12), f"{result['tag']}   {phase}: {math.hypot(x, y):5.2f} mm from installed, "
                         f"{z:6.2f} mm up", fill=(0, 0, 0))
        d.text((16, 34), "resting on ledger" if phase == "settle" else
               (f"clearance to walls {g:.2f} mm" if g < GAP_SEARCH else
                f"clearance to walls over {GAP_SEARCH:.0f} mm") + f" (need {min_gap} mm)", fill=color)
        d.text((736, 34), "section through a tab and its pocket (walls tan, deck blue)", fill=(0, 0, 0))
        canvas.save(os.path.join(work, f"c{i:04d}.png"))

    with ThreadPoolExecutor(os.cpu_count() or 4) as ex:
        list(ex.map(frame, range(len(frames))))
    os.makedirs(out_dir, exist_ok=True)
    out = os.path.join(out_dir, result["tag"] + ".mp4")
    subprocess.run(["ffmpeg", "-y", "-loglevel", "error", "-framerate", str(fps), "-i",
                    os.path.join(work, "c%04d.png"), "-pix_fmt", "yuv420p", "-vf",
                    "pad=ceil(iw/2)*2:ceil(ih/2)*2", out], check=True)
    shutil.rmtree(work)
    return out


_CACHE = {}


def load_cached(path):
    if path not in _CACHE:
        _CACHE[path] = load(path)
    return _CACHE[path]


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

    path, entry, worst = assembly_path(walls, deck, piece, min_gap)
    if entry is None:
        issues.append(f"no_drop_in_point_within_{MAX_RETREAT:.0f}mm_clear_by_{min_gap}mm")
    elif worst[0] < min_gap:
        issues.append(f"path_clearance_{worst[0]:.2f}mm_at_{worst[1]}")

    glue = glue_areas(walls, deck, piece)
    for wing, area in glue.items():
        if area < GLUE_MIN_AREA:
            issues.append(f"glue_area_{wing}_{area:.0f}mm2")

    return {
        "tag": tag,
        "piece": piece,
        "ok": not issues,
        "issues": issues,
        "clearance": round(gap, 3),
        "slide_in": entry,
        "path_clearance": round(worst[0], 3),
        "glue_mm2": {k: round(v) for k, v in glue.items()},
        "path": path,
        "walls_stl": wp,
        "deck_stl": dp,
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
    ap.add_argument("--animate", metavar="DIR", help="also render each assembly to DIR/<tag>.mp4")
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
            print(f"{status} {r['tag']:<34} gap={r['clearance']:.2f} drop_in_at={r['slide_in']} "
                  f"path_gap={r['path_clearance']:.2f} glue={r['glue_mm2']} "
                  f"parts={r['wall_parts']}+{r['deck_parts']} {' '.join(r['issues'])}", flush=True)
            if args.animate:
                print(f"     animation: {animate(r, args.animate, args.min_gap)}", flush=True)
    print(f"{len(jobs) - failed}/{len(jobs)} fit")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
