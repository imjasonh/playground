---
name: 3d-print-validation
description: >-
  Validate and repair generated 3D-printable meshes (OpenSCAD or other CSG STL
  output) for FDM printing, and record each new class of failure. Use when you
  generate STL files, see not_watertight, non-manifold, floating island, or
  unsupported overhang findings, run a printability sweep, or change a model so
  that it prints.
---

# 3D print validation

`printcheck/` in this repo repairs and checks STL files. This skill says how to use it and holds the catalog of failures it has met. Read [references/catalog.md](references/catalog.md) before you debug a mesh, because most failures have a catalog entry.

## Check one file

```bash
python3 -m printcheck --expected-parts 2 model.stl
```

The command rewrites the file repaired, then prints each issue code. Pass `--no-repair` to see the file as it came out of the generator. In Python:

```python
from printcheck import check_stl
issues = check_stl("model.stl", expected_parts=2)
```

An empty list means the mesh is watertight, has the expected solids, sits on the plate, fits the bed, and slices with no floating layer.

## Sweep a generator

One render tells you little about a generator with random seeds. Sweep it:

1. Write one function for each case. It renders one `Draw`, calls `check_stl` and any project checks such as `footprint_clearance`, and returns the issue codes.
2. Call `run_sweep({"case": fn}, count=100)`. The first two draws of each case are severity 0 and 1, and the rest are uniform.
3. Fix the causes of each failure class, not each failure. Look the code up in the catalog first.
4. Rerun only the failures with `rerun="/path/results.json"`, then run the full sweep once. Stop and restart a long run if you change code it imports.

## Add to the catalog

When a sweep finds a failure with no entry:

1. Reproduce it on one seed and keep the STL outside the repository.
2. Write the entry in `references/catalog.md`, with the next id in its series.
3. If a pass can detect or repair it, add that to `printcheck/`, write a test that fails without it, and mark the entry **Encoded** with the test name. To check the test, disable the new code and confirm the test fails.
4. If it is a design rule, write it as a rule in the next section.

## Design rules from failures

- Before you pick a tolerance, measure the noise on a failing case (T2).
- To clear a feature, move the whole cut. Don't cut around the feature's outline, because that creates overhangs (D1, D2).
- Keep any two faces from landing on the same plane, including the sides of adjacent features (D3).
- Budget the reach of random features using their rotated extent, and clamp the position (D4).
- Make solids that touch along only an edge overlap, or leave a gap. Repair splits them, but a slicer can still print a weak joint there (M3).
