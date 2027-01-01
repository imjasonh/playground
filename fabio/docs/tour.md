# Fabio — End-to-End Tour & Example Gallery

**Fabio** is a Rust eDSL for **verifiable, print-ready 3D CAD**: you author parametric and procedural geometry in Rust with fixed-point physical units, attach declarative FDM and kinematic invariants (`check!`), verify entire parameter spaces via **Deterministic Simulation Testing (DST)**, and export **Paranoid-validated 3MF** files verified directly against `prusa-slicer`.

## Architecture at a Glance (10 Workspace Crates)

```mermaid
flowchart LR
    Core["fabio-core\nUnits, CSG, DFAM,\nMechanisms, Vase"] --> Verify["fabio-verify\nFDM + Kinematic Checks,\nDST, Native Supports"]
    Import["fabio-import\nSVG, TTF, PNG Heightmap,\nSTL / OBJ / 3MF"] --> Core
    Poly["fabio-polyhedra\nPlatonic & Archimedean\nFace-Down & Hollow"] --> Core
    Phys["fabio-physics\nVoronoi Fracture +\nRapier3D Blast & Settle"] --> Core
    Solve["fabio-solve\n2D Sketch & Layout Solver"] --> Core
    Verify --> Export["fabio-export\nParanoid 3MF, STL,\nPrusaSlicer Check"]
    Verify --> Render["fabio-render\nCPU Orthographic / Iso /\nCutaway PNG Renderer"]
    Core --> Facade["fabio (facade)\n+ fabio-cli"]
```

---

## Part 1: Code Snippets (Beginner → Advanced)

### 1. Your First Printable Part
Fixed-point units (`mm()`, `rad()`, `deg()`), clean CSG, declarative FDM verification, and Paranoid 3MF export:

```rust
use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;

let printer = fdm::default_04mm();
let out = BuildOutput::eval(vec![], || {
    let base = cuboid(40.mm(), 30.mm(), 8.mm())
        .align(Align::Bottom, Bed::z0())
        .named("bracket_base");
    let bolt_hole = hole(2.2.mm().rad(), 12.mm())
        .translate(0.mm(), 0.mm(), 4.mm())
        .named("m4_bore");
    let part = base.subtract(bolt_hole).named("mounting_plate");

    check!(part, [watertight(), single_shell(), no_floating_shells(), fits_bed()]);
    BuildOutput::from_plate(Plate::new().place(part, OnBed))
});

assert!(verify_build(&out, &printer).passed);
export_3mf(&out.plate, "target/mounting_plate.3mf", ValidationLevel::Paranoid).unwrap();
```

### 2. Printer-Aware Clearances & Exact Units
No floating-point drift (`0.4.mm() + 0.4.mm() == 0.8.mm()` exactly in micrometers) and wall/clearance helpers derived from the active printer profile:

```rust
let p = fdm::default_04mm();
let wall = 4.perimeters().to_length(&p);         // 1.60 mm (exact 4 × 0.4 mm nozzle)
let floor = 4.layers().to_length(&p);            // 0.80 mm (exact 4 × 0.2 mm layer)
let bore = 10.mm().dia() + Fit::Slip.diametral_clearance(&p);  // 10.50 mm
let shaft = 5.mm().rad() - Fit::Snug.radial_clearance(&p);     // 4.85 mm
let imperial = 0.125.inches();                   // 3.175 mm
```

### 3. Procedural Design + Exhaustive DST
Write one parametric builder with `fabio::rand`, and let `verify_procedural` exhaustively verify every combination of sizes and features — failing fast with the exact choice tuple and source span if any variant breaks an invariant:

```rust
use fabio::rand;

let dst = verify_procedural(
    || random_part("cable_clip", || {
        let slots = rand::int("slots", 1..=3) as usize;
        let cable_dia = rand::choose("cable_mm", &[4.0, 6.0, 8.0]);
        // ... build geometry ...
        check!(clip, [watertight(), single_shell(), min_wall_thickness(1.2.mm()), fits_bed()]);
        BuildOutput::from_plate(Plate::new().place(clip, OnBed))
    }),
    &fdm::default_04mm(),
    500,
    false,
);
assert!(dst.passed); // Verifies all 3 × 3 = 9 variants automatically!
```

### 4. Print-in-Place Mechanisms + Fast BVH Motion Checks
Build reusable FDM mechanisms (`FilamentPinHingeSpec`, `PipBearingSpec`, `DovetailSlideSpec`, `BayonetLockSpec`, `RatchetSpec`) and verify their full range of motion in milliseconds via `parry3d` BVH sweeps (`swept_revolute_clearance` / `swept_prismatic_clearance`):

```rust
let slide = dovetail_slide(&DovetailSlideSpec::standard());
let asm = Assembly::new()
    .add_solid(slide.rail, RigidTransform::IDENTITY)
    .add_solid(slide.carriage, RigidTransform::IDENTITY);

check!(slide.rail, [
    watertight(),
    no_floating_shells(),
    min_clearance(slide.carriage, 0.25.mm()), // won't fuse on the bed
    swept_prismatic_clearance(
        slide.carriage, [0.0, 1.0, 0.0], 0.0, slide.stroke.as_mm_f64(), 16, 0.25.mm()
    ), // slides smoothly along the entire stroke
]);
```

### 5. Spiral Vase Mode (`vase_mode_compatible`)
Generate single-perimeter continuous spiral vessels and verify every horizontal slice has exactly 1 closed loop, no flat ledges, and safe overhang step-over:

```rust
let vase = fluted_vase(&FlutedVaseSpec {
    height: 110.mm(),
    base_radius: 30.mm().rad(),
    flutes: 14,
    flute_depth: 2.5.mm(),
    twist: 45.deg(),
    ..FlutedVaseSpec::default()
});
check!(vase, [watertight(), single_shell(), vase_mode_compatible(VaseModeConfig::default())]);
```

### 6. Asset Ingestion (SVG, Custom TTF Fonts, PNG Heightmaps, STL/3MF)
Import vector artwork, TrueType text, grayscale relief heightmaps, or existing STLs directly into parametric CSG:

```rust
let font = Font::system_default()?;
let title = text_void(&font, "EX LIBRIS", 0.8.mm(), &TextOptions { size: 7.4.mm(), ..Default::default() })?;
let emblem = import_svg_str(EMBLEM_SVG, &SvgOptions::fit_width(22.mm()))?.extrude(1.8.mm());
let relief = import_heightmap_png_bytes(&png_bytes, &HeightmapOptions::default())?;
let remixed = import_stl_file("part.stl", &MeshImportOptions::default())?.solid.union(flange);
```

### 7. Rigid-Body Physics Destruction (`fabio-physics`)
Take an intact parametric structure, Voronoi-fracture it around a blast epicenter, simulate rigid-body rubble collapse in `rapier3d-f64`, protect functional zones (`protected_boxes` / `keepout_boxes`), and merge the settled rubble into a single watertight printable solid:

```rust
let ruined = blast_and_settle(&intact_ruin, &BlastConfig {
    epicenter_mm: [136.0, 8.0, 108.0],
    vaporize_radius_mm: 24.0,
    fracture_radius_mm: 72.0,
    protected_boxes: vec![deck_ledger_box],
    keepout_boxes: vec![flatpack_deck_zone],
    ..BlastConfig::default()
});
```

### 8. Pause-and-Insert Embedded Hardware (Magnets, NFC Tags & Hex Nuts)
Declare captive hardware pockets with [`EmbeddedInsert`](../crates/fabio-core/src/inserts.rs) (`disc_magnet`, `nfc_tag`, `hex_nut`, `ballast`). Fabio snaps pause heights to printer layers, carves drop-in cavities with anti-jump crush ribs, verifies floor/roof/bridge/drop-in clearance, magnetic axial flux $B(z)$, and NFC RF metal-detuning separation, whitelists registered pockets in `no_sealed_voids`, and emits coalesced `M601` pauses in `Metadata/custom_gcode_per_print_z.xml`:

```rust
let mag = EmbeddedInsert::disc_magnet(
    "front_autowake_magnet", 6.0.mm().dia(), 1.5.mm(), [52.0, 0.0], 0.48.mm(), Polarity::NorthUp,
)
.with_reach(InsertReachFace::Bottom, 0.64.mm())
.with_min_flux(50.0, 1.8.mm());

let nfc = EmbeddedInsert::nfc_tag(
    "front_nfc_tag", 25.0.mm().dia(), 0.30.mm(), [0.0, 0.0], 1.92.mm(),
); // Same Z = 2.40 mm pause layer on 0.16 mm layers -> coalesced into 1 M601 pause!

let body = cover.subtract(mag.cavity_void(&printer)).subtract(nfc.cavity_void(&printer));
check!(body, [watertight(), no_sealed_voids(0.5.mm3()), embedded_inserts_valid()]);
let plate = Plate::new().place(body, OnBed).with_inserts([mag, nfc]);
```

### 9. Multi-Color Filaments (AMS/MMU, `M600` Swaps & Per-Filament STLs)
Assign [`Filament`](../crates/fabio-core/src/filament.rs) spools per volume (with `flush_inlay` for non-overlapping surface inlays) or schedule single-extruder `M600` swaps via `ColorChange::at_z`. `fabio-verify` checks slot consistency, non-interpenetration, and `>= 2`-layer thickness (preventing color bleed-through); `fabio-export` writes slicer-native `extruder` / `filament_colour` / `M600` metadata (automatically eliding no-op color changes if all colors are equal) plus aligned per-filament `.stl` bundles via `export_stl_by_filament`; and `fabio-render` shades previews in true filament colors:

```rust
let green = Filament::from_hex(1, "Forest Green", "#2E5A44");
let gold  = Filament::from_hex(2, "Metallic Gold", "#D4AF37");

let (carved_base, gold_inlay) = flush_inlay(base, emblem);
check!(carved_base, [watertight(), no_floating_shells(), multicolor_valid()]);

let plate = Plate::new()
    .place_with_filament(carved_base, Placement::Exact(RigidTransform::IDENTITY), green)
    .place_with_filament(gold_inlay, Placement::Exact(RigidTransform::IDENTITY), gold);

export_3mf(&plate, "target/coaster.3mf", ValidationLevel::Paranoid)?;
export_stl_by_filament(&plate, "target/stls", "coaster")?; // 1 aligned .stl per slot
```

---

## Part 2: Visual Gallery of All 24 Examples

### A. Everyday Functional Prints & Desk Organizers
Examples: [`gridfinity_bin.rs`](../crates/fabio/examples/gridfinity_bin.rs), [`phone_stand.rs`](../crates/fabio/examples/phone_stand.rs), [`cable_clip.rs`](../crates/fabio/examples/cable_clip.rs), [`dfam_wall_bracket.rs`](../crates/fabio/examples/dfam_wall_bracket.rs), [`herb_planter.rs`](../crates/fabio/examples/herb_planter.rs), [`pen_cup.rs`](../crates/fabio/examples/pen_cup.rs), [`sd_card_holder.rs`](../crates/fabio/examples/sd_card_holder.rs), [`drawer_handle.rs`](../crates/fabio/examples/drawer_handle.rs), [`headphone_hook.rs`](../crates/fabio/examples/headphone_hook.rs), [`wall_hook.rs`](../crates/fabio/examples/wall_hook.rs).

| Gridfinity 2×1 Divided Bin | DFAM Auto-Oriented Wall Bracket | Parametric Phone Stand |
| --- | --- | --- |
| ![Gridfinity Bin](examples/gridfinity_bin_2_2x1_divided.png) | ![DFAM Wall Bracket](examples/dfam_wall_bracket_plate_autoorient.png) | ![Phone Stand](examples/phone_stand_2_standard.png) |

| Dual Cable Clip | Hexagonal Herb Planter | Fluted Pen Cup | SD / microSD Holder |
| --- | --- | --- | --- |
| ![Cable Clip](examples/cable_clip_2_dual.png) | ![Herb Planter](examples/herb_planter_1_hex_small.png) | ![Pen Cup](examples/pen_cup_2_fluted_divided.png) | ![SD Card Holder](examples/sd_card_holder_2_mixed.png) |

---

### B. Parametric Device Cases (`kindle_case` & `iphone_case`)
- [`kindle_case.rs`](../crates/fabio/examples/kindle_case.rs): 6 e-reader presets, woven buckram heightmap relief, debossed TTF typography, 1.75 mm captive filament-pin hinges (`FilamentPinHingeSpec`), **sealed pause-and-insert `6 × 1.5 mm` N52 auto-wake magnet + `25 × 0.30 mm` NTAG215 NFC tag** coalescing onto a single `Z = 2.40 mm` pause on Plate 1 (plus paired catch magnet on Plate 2), 2-plate Bambu Lab A1 mini layout, **full 0°–360° collision-free fold-back** (`25/25` angles clear, `24/24` DST pass).
- [`iphone_case.rs`](../crates/fabio/examples/iphone_case.rs): 4 iPhone models × square/hex cross-stitch backplates × solid MagSafe ring (`32/32` DST pass).

![Kindle Case 0°–360° 3D Hinge Sweep](examples/kindle_hinge_animation.gif)

| Closed Book (Paperwhite 13) | 360° One-Handed Fold-Back | Sealed NFC Tag + Magnet X-Ray | Pause-Layer Cutaway (`Z = 2.38 mm`) |
| --- | --- | --- | --- |
| ![Kindle Closed](examples/kindle_case_assembled_closed.png) | ![Kindle 360](examples/kindle_case_assembled_360.png) | ![Kindle Embedded Inserts](examples/kindle_case_embedded_inserts.png) | ![Kindle Pause Layer](examples/kindle_case_pause_layer.png) |

| Plate 1 (Front + 360° Spine) | iPhone 16 Pro Max (Hex + MagSafe) |
| --- | --- |
| ![Kindle Plate 1](examples/kindle_case_plate1_front_and_spine.png) | ![iPhone Case](examples/iphone_case_3_16promax_hex_magsafe.png) |

---

### C. Print-in-Place & Moving Mechanisms
Backed by **261 exhaustive DST size-sweep variants** in [`kinematics_tests.rs`](../crates/fabio/tests/kinematics_tests.rs), [`pip_mechanisms_gallery.rs`](../crates/fabio/examples/pip_mechanisms_gallery.rs) (now featuring a **3-color AMS print-in-place roller bearing**), and [`mechanisms_stress_tests.rs`](../crates/fabio/examples/mechanisms_stress_tests.rs):

| 1. PIP Double-V Roller Bearing | 2. PIP 45° Dovetail Slide | 3. Quarter-Turn Bayonet Lock | 4. PIP Ratchet & Flexure Pawls |
| --- | --- | --- | --- |
| ![Roller Bearing Animation](examples/pip_1_roller_bearing_anim.gif) | ![Dovetail Slide Animation](examples/pip_2_dovetail_slide_anim.gif) | ![Bayonet Lock Animation](examples/pip_3_bayonet_lock_anim.gif) | ![Ratchet Animation](examples/pip_4_ratchet_anim.gif) |

| Planetary Gearbox | PIP Cone Hinge + Screw Jar | Snap-Fit ESP32 Enclosure |
| --- | --- | --- |
| ![Planetary Gearbox](examples/stress_planetary_gearbox.png) | ![Hinge and Screw Jar](examples/stress_hinge_and_screw_jar.png) | ![ESP32 Enclosure](examples/stress_yapp_esp32_enclosure.png) |

---

### D. Spiral Vase Mode (`vase_mode_showcase`)
[`vase_mode_showcase.rs`](../crates/fabio/examples/vase_mode_showcase.rs) — continuous single-wall spiral vessels with `vase_mode_compatible` slice verification and 3MF spiral-vase metadata:

| Twisted Fluted Vase | Morphing Square-to-Circle Vessel | Ribbed Vase-Mode Organizer Bin |
| --- | --- | --- |
| ![Fluted Vase](examples/vase_fluted_vase.png) | ![Morphing Vessel](examples/vase_morphing_vessel.png) | ![Ribbed Organizer Bin](examples/vase_ribbed_organizer_bin.png) |

---

### E. Asset Ingestion, Polyhedra, Native Supports & Game of Life
[`asset_ingestion.rs`](../crates/fabio/examples/asset_ingestion.rs), [`polyhedra_gallery.rs`](../crates/fabio/examples/polyhedra_gallery.rs), [`globetrotter.rs`](../crates/fabio/examples/globetrotter.rs), [`native_supports.rs`](../crates/fabio/examples/native_supports.rs), [`life_sculpture.rs`](../crates/fabio/examples/life_sculpture.rs).

| SVG + TTF Fonts Badge | PNG Heightmap Relief | STL / 3MF Remix | Polyhedra Gallery |
| --- | --- | --- | --- |
| ![SVG Font Badge](examples/asset_ingestion_badge.png) | ![Heightmap Relief](examples/asset_ingestion_heightmap.png) | ![STL Remix](examples/asset_ingestion_stl_remix.png) | ![Polyhedra Gallery](examples/polyhedra_gallery.png) |

| Globetrotter Snub Dodecahedron | Native Breakaway Supports | Game of Life Sculpture (R-Pentomino) |
| --- | --- | --- |
| ![Globetrotter](examples/globetrotter_hero_planet_iso.png) | ![Native Supports](examples/native_supports_styles.png) | ![Life Sculpture](examples/life_sculpture_2_r_pentomino_iso.png) |

---

### F. Warhammer 40k 11th Edition Terrain — Procedural & Physics-Blasted Ruins
[`warhammer_terrain.rs`](../crates/fabio/examples/warhammer_terrain.rs) & [`physics_ruined_terrain.rs`](../crates/fabio/examples/physics_ruined_terrain.rs) — all 5 official 11th Edition archetypes, starting from intact randomized Gothic Cathedral/Bastion geometry, blasted with Voronoi fracture + `rapier3d-f64` gravity settle while preserving exact footprint bounds and the `Z = 82 mm` Plunging Fire second-floor deck:

| 1. Large L Cathedral | 2. Angled Bastion | 3. Medium Corner | 4. Long Nave Strip | 5. Short Barricade |
| --- | --- | --- | --- | --- |
| ![Large L](examples/warhammer_physics_1_large_L_cathedral.png) | ![Angled Bastion](examples/warhammer_physics_2_angled_bastion.png) | ![Medium Corner](examples/warhammer_physics_3_medium_corner.png) | ![Long Nave](examples/warhammer_physics_4_long_nave_strip.png) | ![Short Barricade](examples/warhammer_physics_5_short_barricade.png) |

---

### G. Multi-Color Filaments (AMS Flush Inlays, 3-Color Bearing & `M600` Layer Swaps)
[`pip_mechanisms_gallery.rs`](../crates/fabio/examples/pip_mechanisms_gallery.rs) & [`multicolor_badge.rs`](../crates/fabio/examples/multicolor_badge.rs) — true-color `fabio-render` previews, multi-extruder 3MF export, aligned per-filament STL bundles (`export_stl_by_filament`), and single-extruder `M600` layer swaps:

| 3-Color PIP Roller Bearing (AMS / 3 STLs) | 3-Color AMS Flush Inlay Coaster | Single-Extruder `M600` Nameplate |
| --- | --- | --- |
| ![3-Color Roller Bearing](examples/pip_1_roller_bearing.png) | ![AMS Flush Inlay Coaster](examples/multicolor_ams_coaster.png) | ![M600 Layered Nameplate](examples/multicolor_m600_nameplate.png) |

---

## Try Any Example Locally

```bash
cd fabio
cargo test --release --locked --workspace                  # Full unit + kinematic + embedded insert + multi-color + DST suite
cargo run --release --locked -p fabio --example kindle_case
cargo run --release --locked -p fabio --example pip_mechanisms_gallery
cargo run --release --locked -p fabio --example multicolor_badge
cargo run --release --locked -p fabio --example vase_mode_showcase
cargo run --release --locked -p fabio --example asset_ingestion
cargo run --release --locked -p fabio --example warhammer_terrain -- --physics-only
```
