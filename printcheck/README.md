# printcheck

printcheck repairs and checks STL files for FDM printing. It grew out of the terrain generator in `warhammer-terrain/`, whose OpenSCAD 2021.01 output needed repair before slicers accepted it. It has no knowledge of any one model.

## Install and run

```bash
pip install -r printcheck/requirements.txt
python3 -m printcheck --expected-parts 2 model.stl
```

Run the command from the repository root. It rewrites each file repaired, then prints `ok` or `FAIL` with the issue codes. Pass `--no-repair` to check a file as it is, `--max-bed 0` to skip the bed-size check, and `--expected-parts N` when a file holds several solids.

## What it does

| Module | Function | Purpose |
| --- | --- | --- |
| `repair` | `repair_stl(path)` | Merges near-duplicate vertices, drops zero-volume fins, separates solids that touch along an edge, and writes binary STL. |
| `mesh` | `check_mesh(path)` | Checks watertightness, solid count, floating parts, sealed voids, plate seating, bed size, and overhang area. |
| `slicing` | `layer_issues(path)` | Slices at 0.2 mm and reports empty layers and islands with nothing under them. |
| `footprint` | `footprint_clearance`, `plan_outline`, `piece_gap` | Measures the distance to a convex footprint edge, builds a top-down outline, and measures the gap between two outlines. |
| `check` | `check_stl(path)` | Repairs, then runs `check_mesh` and `layer_issues`. |
| `sweep` | `run_sweep(checks, count)` | Runs many random draws of each case in processes, prints failures, and can rerun only the failures. |

Issue codes are stable strings such as `not_watertight`, `unsupported_island_z46.9_at(12,40)_0.31mm2`, and `edge_clearance_12.6mm`. The last comes from a project check, not from printcheck.

## Sweep a generator

```python
import sys
from printcheck import Draw, check_stl, run_sweep

def check_wall(draw: Draw, out_dir: str) -> list[str]:
    render_my_model(draw.seed, draw.sev, "/tmp/wall.stl")
    return check_stl("/tmp/wall.stl")

if __name__ == "__main__":
    sys.exit(run_sweep({"wall": check_wall}, count=100))
```

Define check functions at module level so that the worker processes can import them. `run_sweep` writes `results.json` to its output directory. To check only the draws that failed, pass that file as `rerun`.

## Failures and fixes

[`.cursor/skills/3d-print-validation/references/catalog.md`](../.cursor/skills/3d-print-validation/references/catalog.md) lists every failure class this code has met, with its cause and fix. The [3d-print-validation skill](../.cursor/skills/3d-print-validation/SKILL.md) says how to add an entry.

## Test

```bash
python3 -m unittest discover -s printcheck/tests -t .
```

The tests build small meshes that show each fault. CI doesn't discover this directory, so run the tests when you change it.
