# Error catalog

Each entry has an id, what you see, why it happens, how to detect it, and how to fix it. The **Status** line says where the fix lives:

- **Encoded** means a `printcheck` function detects or repairs it, and a test covers it.
- **Lesson** means a design rule. No pass can apply it, so the skill states it.

Add an entry when a sweep finds a new class of failure. Give it the next id in its series, and link the test when you encode it. Found in: warhammer-terrain (pull request [#955](https://github.com/imjasonh/playground/pull/955)).

## Mesh errors (M)

These come from OpenSCAD 2021.01's CGAL backend. Slicers and trimesh report the mesh as not watertight, and the model itself is fine.

### M1. Zero-volume fin from duplicate triangles

- **Symptom:** `not_watertight` on a mesh that looks correct.
- **Cause:** CGAL leaves a sheet with no thickness. Each triangle appears twice, once with each winding.
- **Detect and fix:** `repair_stl` drops any triangle that appears twice with opposite winding.
- **Status:** Encoded. `RepairTest.test_triangle_fin_is_dropped`.

### M2. Zero-volume fin split on different diagonals

- **Symptom:** `not_watertight` remains after M1's repair.
- **Cause:** The same sheet, but each side splits its quad along a different diagonal, so no two triangles match. STL rounding also tilts the triangles of a fin 0.05 mm wide by about 0.012 radians, so they aren't exactly coplanar.
- **Detect and fix:** `repair_stl` finds pairs of coplanar triangles (within 0.1 radians) that cover the same four vertices, and drops every quad that appears again facing the other way.
- **Status:** Encoded. `RepairTest.test_quad_fin_split_on_different_diagonals_is_dropped`.

### M3. Edge shared by four faces

- **Symptom:** `not_watertight`, or a slicer warning about a non-manifold edge.
- **Cause:** Two solids touch along only an edge, for example two pillars that meet at a corner.
- **Detect and fix:** `repair_stl` pairs the faces around the edge by winding, then gives each solid its own copy of the vertices, 0.01 mm apart. The nudge has to be real, because STL has no vertex indices and readers merge vertices at the same position.
- **Status:** Encoded. `RepairTest.test_edge_contact_is_split_into_two_manifold_solids`.

### M4. Vertices split by a fraction of a micron

- **Symptom:** A hairline gap along an edge.
- **Cause:** Export rounding turns one vertex into two.
- **Detect and fix:** `weld_short_edges` merges edges shorter than 0.001 mm before any other repair. Slicers do the same on import.
- **Status:** Encoded, in `repair_stl`.

### M5. ASCII STL rounding

- **Symptom:** Nearby edges snap onto each other.
- **Cause:** OpenSCAD 2021's ASCII STL keeps six significant digits.
- **Detect and fix:** `repair_stl` writes binary STL, which keeps float32 coordinates.
- **Status:** Encoded, in `repair_stl`.

## Design errors (D)

### D1. Floating island under a cut feature

- **Symptom:** `unsupported_island_z46.9_at(x,y)_Amm2`. A slicer reports a floating region.
- **Cause:** A cut left part of a face with nothing under it. Here, the tips of window slits rose above the gable opening drawn for them, so the window cut behind the hood left a thin skin in the air.
- **Detect:** `layer_issues` slices at 0.2 mm and flags an island when the previous layer, grown by 0.25 mm, doesn't reach it.
- **Fix:** Move the whole cut so it clears the feature with margin. Here, the gable rose 2.6 mm, which clears every slit tip by 0.55 mm.
- **Status:** Detection encoded (`CheckTest.test_floating_part_is_an_unsupported_island_when_sliced`). The fix is a lesson.

### D2. Notching around a feature creates new overhangs

- **Symptom:** After a fix, new `unsupported_island` findings appear where the cut changed.
- **Cause:** The first attempt unioned the slit shapes into the gable opening. That made downward-pointing V-notches with 37 degree overhangs, past what a layer can bridge.
- **Fix:** Don't follow a feature's outline with the cut. Move the cut clear of the feature, as in D1.
- **Status:** Lesson.

### D3. Coincident faces between features

- **Symptom:** Course grooves pinch open, or thin slivers appear where two features meet.
- **Cause:** At a width of `w + 4.4`, a hood's sides landed exactly on a spire's sides. Faces that coincide make CGAL resolve the overlap arbitrarily.
- **Fix:** Change a width so that no two faces land on the same plane. Here, `w + 5.0`.
- **Status:** Lesson. The slicer sweep can catch the symptom but not the cause.

### D4. Random features that pass their reach budget

- **Symptom:** `edge_clearance_12.6mm` when the rule is 12.7 mm.
- **Cause:** A scattered boulder was a block up to 7.6 by 5.4 mm, rotated up to 37.5 degrees. Its corner reached 10 mm out, past the 9 mm that the layout budgeted.
- **Detect:** `footprint_clearance` measures the distance from every vertex to the footprint edge.
- **Fix:** Clamp each feature's position with its rotated extent, not its center.
- **Status:** Detection encoded (`FootprintTest`). The clamp is a lesson.

## Tooling errors (T)

### T1. GEOS topology error on sliver triangles

- **Symptom:** `error:TopologyException: Ring edge missing at ...` while merging triangles into a plan outline.
- **Cause:** Near-degenerate triangles break the union.
- **Fix:** `plan_outline` calls `shapely.union_all` with `grid_size=1e-3`. `shapely.ops.unary_union` doesn't take that argument.
- **Status:** Encoded. `FootprintTest.test_outline_survives_sliver_triangles`.

### T2. A tolerance tighter than the noise it must absorb

- **Symptom:** A repair finds nothing on a mesh that has the fault.
- **Cause:** The quad-fin check first used 1e-6 radians. The rounding noise was 1e-3 to 1e-2.
- **Fix:** Print the measured value on one failing case before you pick a tolerance, then add the margin.
- **Status:** Lesson.

### T3. A long sweep runs stale code

- **Symptom:** A fixed failure still shows up in a run that started before the fix.
- **Cause:** The sweep imports the repair and check code when it starts.
- **Fix:** Stop and restart a long run after you change code it imports. Rerun only the failed draws with `rerun` to confirm a fix cheaply, then run the full sweep once.
- **Status:** Lesson.

## Checks in `check_mesh`

These run on every mesh, and each reports a code when it fails.

| Code | Check |
| --- | --- |
| `not_watertight` | Every edge has two faces. |
| `N_floating_islands` | No solid sits above the build plate. |
| `N_sealed_voids_up_to_Xmm3` | No sealed cavity over 0.5 mm³. A smaller one is a hairline crack that slicers drop. |
| `parts=N_expected=M` | The mesh holds the expected number of separate solids. |
| `z0=Z` | The lowest point is within 0.02 mm of the plate. |
| `exceeds_bed_XxY` | X and Y fit the bed. |
| `overhang=P%` | Faces steeper than 48 degrees, above 0.35 mm, are under 2.5% of the area. |
