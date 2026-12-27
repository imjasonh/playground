# Parametric CAD Stress-Test Roadmap & Stdlib Findings

Porting real-world open-source parametric CAD projects is the fastest way to uncover missing stdlib primitives and edge cases in Fabio's geometry, verification, and 3MF export pipeline.

## Completed Stress Tests & Stdlib Additions

| Reference Project | Ported Example / Test | Missing Stdlib Discovered & Added |
|---|---|---|
| [dpellegr/PolyGear](https://github.com/dpellegr/PolyGear) & [chrisspen/gears](https://github.com/chrisspen/gears) | `mechanisms_stress_tests` (`planetary_gearbox`) | `fabio_core::mechanisms::{GearSpec, involute_gear_section, spur_gear, herringbone_gear, herringbone_ring_gear, planetary_gearset}` with exact planetary meshing law enforcement & backlash |
| [BOSL2 `hinges.scad`](https://github.com/BelfrySCAD/BOSL2/wiki/hinges.scad) & [tanius/openscad-models](https://github.com/tanius/openscad-models) | `mechanisms_stress_tests` (`hinge_and_screw_jar`) | `fabio_core::mechanisms::{PipHingeSpec, pip_knuckle_hinge, ThreadSpec, external_thread, internal_thread_void}` (support-free 45° captive-cone hinge & 45°-flank trapezoidal helical threads) |
| [mrWheel/YAPP_Box](https://github.com/mrWheel/YAPP_Box) | `mechanisms_stress_tests` (`yapp_esp32_enclosure`) | `fabio_core::mechanisms::{SnapFitSpec, snap_fit_hook}` (tapered cantilever snap-fit clips) + dual-space `Assembly` keepouts / `Plate` reinforcement modifiers |

## Remaining Projects Noted to Port Later

1. **Ergonomic Split Concave Keyboard — [abstracthat/dactyl-manuform](https://github.com/abstracthat/dactyl-manuform) / [FSund/dactyl-manuform-keyboard](https://github.com/FSund/dactyl-manuform-keyboard)**
   - **What it will stress-test:** Compound-angle 3D switch-socket arrays on a spherical keywell + angled thumb cluster, organic hull-webbing skirt walls dropping cleanly to `Z = 0`, and native FDM supports under concave shells.
   - **Expected stdlib additions:** `loft_sections(&[OrientedSection])` / 3D frame-to-frame skinning helper and `project_down_to_bed(solid)` skirt extrusion helper.

2. **Parametric Mechanical Keycaps — [rsheldiii/Keyv2](https://github.com/rsheldiii/Keyv2)**
   - **What it will stress-test:** Sculpted spherical/cylindrical concave dish tops, precision thin-wall MX cross-stems (`min_wall_thickness` on 1.0–1.2 mm walls), and batch plate layout for a full 60% keyset.
   - **Expected stdlib additions:** Conformal text/SVG embossing onto sloped/curved top faces (`project_on_surface`), plus a standard `mx_stem_socket()` DfAM primitive.

3. **Parametric Mini-ITX PC Case — [eclecticc/ParametricCase](https://github.com/eclecticc/ParametricCase)**
   - **What it will stress-test:** Large-scale `LayoutSolver` + `KeepOut` envelopes (SFX PSU, CPU cooler, GPU, motherboard standoffs, PCIe bracket alignment), bed-size splitting (`fits_bed`), and multi-plate joinery.
   - **Expected stdlib additions:** `split_for_bed(solid, printer, dovetail_spec)` auto-splitting with dovetail/alignment-pin joinery and multi-plate export.
