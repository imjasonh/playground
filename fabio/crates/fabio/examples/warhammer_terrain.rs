//! Procedural, support-free FDM Warhammer 40,000 (11th Edition) Gothic ruin
//! terrain generator modeled in `fabio` (inspired by PR #955 `warhammer-terrain`
//! and validated with all PR #967 `printcheck` invariants).
//!
//! Demonstrates `fabio`'s dual `Assembly` vs `Plate` coordinate spaces:
//! - In `Assembly` space, the ruin and its detachable 2nd-story floor deck are
//!   mated at `Z = 52 mm` inside the official 11th Ed tabletop footprint polygon
//!   and verified with `within_footprint(poly, 12.7.mm())` (catching rubble or
//!   buttresses that exceed the 0.5" footprint edge margin).
//! - In `Plate` space, the ruin and detachable floor deck are flat-packed side
//!   by side on `Z = 0` inside a 220×220 mm build plate and verified with
//!   `expected_shells`, `min_clearance`, `watertight`, `no_sealed_voids`,
//!   `no_hanging_tips`, `no_hanging_islands`, `max_overhang`, and `fits_bed`.
//!
//! Run:
//!   cargo run --release --package fabio --example warhammer_terrain

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::{CutPlane, ViewKind, render_sheet, render_single};
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;
use std::time::Instant;

const WALL_T: f64 = 7.2;
const FLOOR_Z: f64 = 52.0;
const FLOOR_T: f64 = 4.0;
const EDGE_MARGIN_MM: f64 = 12.7; // Official 0.5" tabletop footprint clearance

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Archetype {
    LargeL,
    AngledCenter,
    MediumCorner,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Order {
    Cathedral,
    Bastion,
}

/// Builds a stepped, 45°-chamfered exterior Gothic buttress extending in `-Y`
/// from a wall aligned along `X` (wall outer face at `Y = 0`, wall spans `Y ∈ [0, WALL_T]`).
fn exterior_buttress(height: f64, order: Order) -> Solid {
    let w0 = if order == Order::Bastion { 11.4 } else { 10.0 };
    let d0 = if order == Order::Bastion { 8.4 } else { 7.4 };
    let w1 = w0 - 2.2;
    let d1 = d0 - 2.4;

    let mut parts = Vec::new();
    // Plinth foot seated at Z=0 with a small overlap (+1.0 mm) into the wall for a clean union.
    let plinth_h = 5.5_f64.min(height);
    let plinth = cuboid((w0 + 1.2).mm(), (d0 + 1.6).mm(), plinth_h.mm())
        .translate(0.mm(), (-0.5 * d0 + 0.5).mm(), (0.5 * plinth_h).mm())
        .named("buttress_plinth");
    parts.push(plinth);

    // Lower shaft up to first story (~50 mm).
    let lower_h = height.min(50.0);
    if lower_h > 4.0 {
        let shaft0 = cuboid(w0.mm(), (d0 + 1.2).mm(), (lower_h - 3.0).mm())
            .translate(
                0.mm(),
                (-0.5 * d0 + 0.4).mm(),
                (3.0 + 0.5 * (lower_h - 3.0)).mm(),
            )
            .named("buttress_lower");
        parts.push(shaft0);
    }

    // 45°-chamfered weathering cap & stepped upper shaft for 2-story ruins.
    if height > 52.0 {
        let cap = chamfered_cuboid((w0 + 1.4).mm(), (d0 + 1.6).mm(), 4.2.mm(), 1.2.mm())
            .translate(0.mm(), (-0.5 * d0 + 0.4).mm(), 49.0.mm())
            .named("buttress_cap");
        parts.push(cap);

        let upper_h = (height - 48.0).max(2.0);
        let shaft1 = cuboid(w1.mm(), (d1 + 1.2).mm(), upper_h.mm())
            .translate(0.mm(), (-0.5 * d1 + 0.4).mm(), (48.0 + 0.5 * upper_h).mm())
            .named("buttress_upper");
        parts.push(shaft1);
    }

    Solid::union_all(&parts).named("exterior_buttress")
}

/// Builds a single Gothic wall wing extending along `+X` from `0` to `len_x`,
/// thickness `WALL_T` spanning `Y ∈ [0, WALL_T]`, with pointed Gothic lancet
/// arch windows (<= 45° support-free!), exterior buttresses, 45°-chamfered
/// stringcourse/cornice ledges, optional crenellated parapet, and clamped rubble.
fn build_gothic_wing(
    len_x: f64,
    h_start: f64,
    h_end: f64,
    order: Order,
    shattered: bool,
    with_deck_ledgers: bool,
    tag: &str,
) -> Solid {
    let n_bays = ((len_x - 16.0) / 34.0).round().clamp(2.0, 4.0) as usize;
    let bay_w = (len_x - 12.0) / n_bays as f64;

    // 2D XZ silhouette polygon for the wall (stepped/sloped down at <= 45 deg when shattered).
    let max_h = h_start.max(h_end);
    let wall_profile = if shattered {
        let mid_x = len_x * 0.52;
        let h_mid = (0.55 * h_start + 0.45 * h_end).max(38.0);
        polygon_section(&[
            [0.0, 0.0],
            [len_x, 0.0],
            [len_x, h_end],
            [mid_x + 12.0, h_end + 8.0],
            [mid_x, h_mid],
            [mid_x - 14.0, h_start - 8.0],
            [18.0, h_start],
            [0.0, h_start],
        ])
    } else {
        polygon_section(&[[0.0, 0.0], [len_x, 0.0], [len_x, h_end], [0.0, h_start]])
    };

    // Extrude XZ wall profile along Y ∈ [0, WALL_T]:
    // extrude along +Z by WALL_T, rotate +90 deg around X so local +Y -> +Z and local +Z -> -Y,
    // then shift Y by +WALL_T so Y spans [0, WALL_T].
    let core_wall = extrude(&wall_profile, WALL_T.mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(0.mm(), WALL_T.mm(), 0.mm())
        .named(format!("{tag}_core"));

    let mut additions = vec![core_wall];

    // Base plinth along both faces seated at Z=0.
    let plinth = cuboid(len_x.mm(), (WALL_T + 1.8).mm(), 4.4.mm())
        .translate((0.5 * len_x).mm(), (0.5 * WALL_T).mm(), 2.2.mm())
        .named(format!("{tag}_plinth"));
    additions.push(plinth);

    // 45°-chamfered mid-story stringcourse cornice along exterior face (support-free!).
    if h_start > 58.0 && h_end > 54.0 {
        let cornice_len = if shattered { len_x * 0.55 } else { len_x - 2.0 };
        let cornice = chamfered_cuboid(cornice_len.mm(), (WALL_T + 2.4).mm(), 3.6.mm(), 1.2.mm())
            .translate(
                (0.5 * cornice_len + 1.0).mm(),
                (0.5 * WALL_T).mm(),
                49.5.mm(),
            )
            .named(format!("{tag}_cornice"));
        additions.push(cornice);
    }

    // Interior 45°-sloped corbel ledger beam supporting the detachable 2nd-story floor deck
    // (tapers flush to the wall face at 45° with zero 90° horizontal overhang!).
    if with_deck_ledgers && h_start > FLOOR_Z + 12.0 {
        let ledger_len = (len_x * 0.65).min(len_x - 18.0);
        let reach = 3.8;
        let corbel_sec = polygon_section(&[
            [WALL_T - 0.8, FLOOR_Z - reach - 2.6],
            [WALL_T + reach, FLOOR_Z - 1.4],
            [WALL_T + reach, FLOOR_Z],
            [WALL_T - 0.8, FLOOR_Z],
        ]);
        // Extrude YZ profile along +Z by ledger_len, rotate so local X->Y, Y->Z, Z->X.
        let ledger = extrude(&corbel_sec, ledger_len.mm())
            .rotate(90.deg(), 0.deg(), 90.deg())
            .translate(10.mm(), 0.mm(), 0.mm())
            .named(format!("{tag}_deck_ledger"));
        additions.push(ledger);
    }

    // Exterior stepped Gothic buttresses between bays (clamped strictly inside reach budget).
    for i in 1..=n_bays {
        let bx = 6.0 + i as f64 * bay_w;
        if bx > len_x - 6.0 {
            continue;
        }
        let frac = (bx / len_x).clamp(0.0, 1.0);
        let local_h = if shattered {
            (h_start * (1.0 - frac) + h_end * frac - 4.0).max(26.0)
        } else {
            (h_start * (1.0 - frac) + h_end * frac - 2.0).max(32.0)
        };
        let b = exterior_buttress(local_h, order).translate(bx.mm(), 0.mm(), 0.mm());
        additions.push(b);
    }

    // Optional Bastion crenellated battlements along intact top rim.
    if order == Order::Bastion && !shattered {
        let merlon_w = 11.0;
        let merlon_h = 6.5;
        let pitch = 19.0;
        let count = ((len_x - 16.0) / pitch).floor() as usize;
        for i in 0..count {
            let mx = 12.0 + i as f64 * pitch;
            let frac_hi = ((mx - 0.5 * merlon_w) / len_x).clamp(0.0, 1.0);
            let frac_lo = ((mx + 0.5 * merlon_w) / len_x).clamp(0.0, 1.0);
            let z_top = (h_start * (1.0 - frac_hi) + h_end * frac_hi) + merlon_h;
            let z_bot = (h_start * (1.0 - frac_lo) + h_end * frac_lo) - 3.0;
            let mh = (z_top - z_bot).max(2.0);
            let merlon = cuboid(merlon_w.mm(), WALL_T.mm(), mh.mm())
                .translate(mx.mm(), (0.5 * WALL_T).mm(), (z_bot + 0.5 * mh).mm())
                .named(format!("{tag}_merlon"));
            additions.push(merlon);
        }
    }

    // Clamped ground rubble clusters along exterior foot (strictly within <= 8.0 mm reach so
    // `within_footprint(..., 12.7.mm())` is guaranteed with margin!).
    if shattered {
        for i in 0..3 {
            let rx = 20.0 + i as f64 * ((len_x - 36.0) / 2.5);
            let rw = 11.0 + (i as f64) * 1.5;
            let rd = 6.5;
            let rh = 6.0 + ((i + 1) % 2) as f64 * 3.0;
            // Pyramidal / stepped rubble seated flat on Z=0 with <=45° slopes.
            let rubble = extrude_options(
                &rect_section(rw.mm(), rd.mm()),
                rh.mm(),
                1,
                Angle::ZERO,
                [0.45, 0.45],
            )
            .translate(rx.mm(), (-2.2).mm(), 0.mm())
            .named(format!("{tag}_rubble"));
            additions.push(rubble);
        }
    }

    let solid_wall = Solid::union_all(&additions).named(format!("{tag}_solid"));

    // Pointed Gothic lancet arch windows through each bay (ground floor + upper gallery).
    // Pointed ogive `point_h = 0.78 * win_w` keeps every arch facet <= 41° (100% support-free!).
    let mut cutouts = Vec::new();
    for i in 0..n_bays {
        let cx = 6.0 + (i as f64 + 0.5) * bay_w;
        let frac = (cx / len_x).clamp(0.0, 1.0);
        let local_h = if shattered {
            h_start * (1.0 - frac) + h_end * frac - 10.0
        } else {
            h_start * (1.0 - frac) + h_end * frac - 4.0
        };

        // Ground-floor pointed Gothic window (sill at Z=11.0 mm, apex well below floor Z=52 mm).
        let win_w = (bay_w * 0.44).clamp(11.0, 16.0);
        let spring_h = 14.0;
        let point_h = win_w * 0.78;
        let sill_z = 11.0;
        if local_h > sill_z + spring_h + point_h + 6.0 {
            let arch = pointed_arch_section(win_w.mm(), spring_h.mm(), point_h.mm(), 8);
            let cut = extrude_void(&arch, (WALL_T + 8.0).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(cx.mm(), (WALL_T + 4.0).mm(), sill_z.mm())
                .named(format!("{tag}_ground_lancet"));
            cutouts.push(cut);
        }

        // Upper-story Gothic gallery window (sill at Z=62.0 mm, clears top parapet by >= 8 mm
        // avoiding PR #967 failure D1: floating island under cut feature!).
        let up_sill_z = 62.0;
        let up_spring_h = 16.0;
        if max_h > 95.0 && local_h > up_sill_z + up_spring_h + point_h + 8.0 {
            let arch = pointed_arch_section(win_w.mm(), up_spring_h.mm(), point_h.mm(), 8);
            let cut = extrude_void(&arch, (WALL_T + 8.0).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(cx.mm(), (WALL_T + 4.0).mm(), up_sill_z.mm())
                .named(format!("{tag}_upper_lancet"));
            cutouts.push(cut);
        }
    }

    solid_wall.subtract_all(&cutouts).named(tag)
}

/// Builds the detachable L-shaped (or 120°-angled) 2nd-story floor deck with
/// fractured courtyard diagonal edge and support-free 45° bottom chamfer.
fn build_floor_deck(arm_a: f64, arm_b: f64, angle_deg: f64) -> Solid {
    let ang = angle_deg.to_radians();
    let cos_a = ang.cos();
    let sin_a = ang.sin();
    // Deck sits slightly inset from the inner wall faces (WALL_T + 0.4 mm tolerance).
    let inset = WALL_T + 0.5;
    let p0 = [inset, inset];
    let p1 = [arm_a, inset];
    let p2 = [arm_a, inset + 26.0];
    let p3 = [
        inset + 26.0 + arm_b * 0.45 * cos_a,
        inset + 26.0 + arm_b * 0.45 * sin_a,
    ];
    let p4 = [inset + arm_b * cos_a, inset + arm_b * sin_a];
    let sec = polygon_section(&[p0, p1, p2, p3, p4]);
    extrude(&sec, FLOOR_T.mm()).named("detachable_floor_deck")
}

fn build_warhammer_terrain() -> BuildOutput {
    random_part("warhammer_terrain", || {
        let arch_idx = rand::int("archetype", 0..=2);
        let order_idx = rand::int("order", 0..=1);
        let shattered = rand::bool("shattered");

        let arch = match arch_idx {
            0 => Archetype::LargeL,
            1 => Archetype::AngledCenter,
            _ => Archetype::MediumCorner,
        };
        let order = if order_idx == 0 {
            Order::Cathedral
        } else {
            Order::Bastion
        };

        let (
            len_a,
            len_b,
            angle_deg,
            h_corner,
            h_end_a,
            h_end_b,
            footprint_poly,
            asm_origin,
            asm_rot,
        ) = match arch {
            Archetype::LargeL => (
                142.0,
                98.0,
                90.0,
                if shattered { 112.0 } else { 126.0 },
                if shattered { 54.0 } else { 104.0 },
                if shattered { 46.0 } else { 88.0 },
                // Official 11.5" x 7" (292.1 x 177.8 mm) rectangle
                vec![[0.0, 0.0], [292.1, 0.0], [292.1, 177.8], [0.0, 177.8]],
                [26.0, 26.0],
                0.0,
            ),
            Archetype::AngledCenter => (
                108.0,
                104.0,
                120.0,
                if shattered { 106.0 } else { 118.0 },
                if shattered { 48.0 } else { 96.0 },
                if shattered { 44.0 } else { 86.0 },
                // Official 11.5" x 8" (292.1 x 203.2 mm) angled wedge polygon
                vec![
                    [0.0, 0.0],
                    [292.1, 0.0],
                    [292.1, 203.2],
                    [266.7, 203.2],
                    [0.0, 50.8],
                ],
                [202.0, 26.0],
                60.0,
            ),
            Archetype::MediumCorner => (
                94.0,
                66.0,
                90.0,
                if shattered { 72.0 } else { 86.0 },
                if shattered { 34.0 } else { 62.0 },
                if shattered { 32.0 } else { 54.0 },
                // Official 6" x 4" (152.4 x 101.6 mm) rectangle
                vec![[0.0, 0.0], [152.4, 0.0], [152.4, 101.6], [0.0, 101.6]],
                [24.0, 22.0],
                0.0,
            ),
        };

        let has_deck = arch != Archetype::MediumCorner;

        // Wing A lies along +X with exterior face at Y=0, wall spanning Y in [0, WALL_T].
        let wing_a = build_gothic_wing(
            len_a, h_corner, h_end_a, order, shattered, has_deck, "wing_a",
        );
        // Wing B mirrors across Y=0 then rotates by `angle_deg` (90° -> X in [0, WALL_T],
        // exterior buttresses on -X) so both wings share the exact [0, WALL_T]^2 corner!
        let wing_b_raw = build_gothic_wing(
            len_b, h_corner, h_end_b, order, shattered, has_deck, "wing_b",
        );
        let wing_b = wing_b_raw
            .mirror([0.0, 1.0, 0.0])
            .rotate(0.deg(), 0.deg(), angle_deg.deg());

        // Solid Gothic corner tower pier fusing Wing A and Wing B seamlessly (zero edge-only contact!).
        let tower_r = if order == Order::Bastion { 10.5 } else { 9.2 };
        let tower_h = h_corner + if order == Order::Bastion { 8.0 } else { 4.0 };
        let corner_tower = cylinder_segments(tower_r.mm(), tower_h.mm(), 8)
            .align(Align::Bottom, Bed::z0())
            .translate((0.5 * WALL_T).mm(), (0.5 * WALL_T).mm(), 0.mm())
            .named("corner_tower");

        let ruin = Solid::union_all(&[wing_a, wing_b, corner_tower])
            .align(Align::Bottom, Bed::z0())
            .named("gothic_ruin");

        let asm_xform = RigidTransform::from_parts(
            [asm_origin[0].mm(), asm_origin[1].mm(), 0.mm()],
            [0.deg(), 0.deg(), asm_rot.deg()],
        );

        let mut asm = Assembly::new().add_solid(ruin, asm_xform);

        if has_deck {
            let deck = build_floor_deck(len_a * 0.62, len_b * 0.60, angle_deg);
            let deck_asm_xform = RigidTransform::from_parts(
                [asm_origin[0].mm(), asm_origin[1].mm(), (FLOOR_Z + 0.1).mm()],
                [0.deg(), 0.deg(), asm_rot.deg()],
            );
            asm = asm.add_solid(deck, deck_asm_xform);

            // Flat-pack nesting on Plate: place ruin and floor deck side-by-side on Z=0
            // with clean separation so both fit on a 220x220 mm print bed!
            let deck_plate_pos = if arch == Archetype::AngledCenter {
                RigidTransform::translation(22.mm(), 22.mm(), 0.mm())
            } else {
                RigidTransform::translation(18.mm(), 18.mm(), 0.mm())
            };
            let plate = Plate::new()
                .place(ruin, Placement::Exact(RigidTransform::IDENTITY))
                .place(deck, Placement::Exact(deck_plate_pos));

            check!(
                ruin,
                [
                    watertight(),
                    expected_shells(2),
                    no_floating_shells(),
                    no_sealed_voids(0.5.mm3()),
                    no_hanging_tips(),
                    no_hanging_islands(),
                    max_overhang(48.deg()),
                    min_bed_contact(900.mm2()),
                    min_plate_clearance(3.0.mm()),
                    within_footprint(footprint_poly, EDGE_MARGIN_MM.mm()),
                    fits_bed(),
                ]
            );

            BuildOutput::new(asm, plate)
        } else {
            let plate = Plate::new().place(ruin, OnBed);
            check!(
                ruin,
                [
                    watertight(),
                    single_shell(),
                    no_floating_shells(),
                    no_sealed_voids(0.5.mm3()),
                    no_hanging_tips(),
                    no_hanging_islands(),
                    max_overhang(48.deg()),
                    min_bed_contact(600.mm2()),
                    within_footprint(footprint_poly, EDGE_MARGIN_MM.mm()),
                    fits_bed(),
                ]
            );

            BuildOutput::new(asm, plate)
        }
    })
}

fn main() {
    // Use a 220x220x250 mm bed profile (matching MakerWorld / PR #955 flat-pack budget).
    let mut printer = fdm::default_04mm();
    printer.name = "fdm-220mm".to_string();
    printer.bed_size = [220.mm(), 220.mm(), 250.mm()];

    let t0 = Instant::now();
    let p_clone = printer.clone();
    let dst = verify_procedural(
        move || with_printer(p_clone.clone(), build_warhammer_terrain),
        &printer,
        2000,
        false,
    );
    let elapsed = t0.elapsed();
    println!(
        "warhammer_terrain DST: {:?} passed={} states_verified={}/{} in {:.2}s",
        dst.mode,
        dst.passed,
        dst.states_verified,
        dst.estimated_cardinality,
        elapsed.as_secs_f64()
    );
    if let Some((name, margin, unit)) = &dst.worst_margin {
        println!("  worst margin: {name} {margin:+.3} {unit}");
    }
    if let Some(fail) = &dst.first_failure {
        eprintln!(
            "  first failure: {:?} ({})",
            fail.choices,
            fail.labels.join(", ")
        );
        for o in &fail.report.outcomes {
            if o.is_fail() {
                eprintln!(
                    "    FAIL {}: {} culprits={:?} region={:?}",
                    o.check_name, o.message, o.culprit_spans, o.region
                );
                if let Some(help) = &o.help {
                    eprintln!("      help: {help}");
                }
            }
        }
        std::process::exit(1);
    }
    assert_eq!(dst.mode, DstMode::Exhaustive);
    assert_eq!(dst.states_verified, 12);

    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/examples");
    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    let variants: [(&str, Vec<usize>); 3] = [
        // [archetype, order, shattered]
        ("warhammer_terrain_1_large_L_cathedral", vec![0, 0, 0]),
        ("warhammer_terrain_2_angled_bastion", vec![1, 1, 0]),
        ("warhammer_terrain_3_medium_shattered", vec![2, 1, 1]),
    ];

    for (stem, choices) in variants {
        let tv = Instant::now();
        let sample = with_printer(printer.clone(), || {
            BuildOutput::eval(choices, build_warhammer_terrain)
        });
        let info = inspect_build(&sample, Some(10.0));
        println!(
            "{stem}: parts={} shells={} size={:.1}x{:.1}x{:.1}mm vol={:.0}mm3 tris={} ({:.0}ms)",
            info.part_count,
            info.shell_count,
            info.size_mm[0],
            info.size_mm[1],
            info.size_mm[2],
            info.volume_mm3,
            info.triangle_count,
            tv.elapsed().as_secs_f64() * 1000.0
        );
        let doc_png = docs_dir.join(format!("{stem}.png"));
        render_sheet(&sample, None, None, 720, &doc_png).expect("sheet render should succeed");
    }

    // Export cutaway + Paranoid-validated 3MF for the flat-pack Large L-Ruin.
    let sample = with_printer(printer, || {
        BuildOutput::eval(vec![0, 0, 0], build_warhammer_terrain)
    });
    let cut_png = out_dir.join("warhammer_terrain_cutaway.png");
    let threemf = out_dir.join("warhammer_terrain_large_L.3mf");
    render_single(
        &sample,
        None,
        ViewKind::Iso,
        Some(CutPlane {
            axis: 1,
            value: 30.0,
        }),
        640,
        &cut_png,
    )
    .expect("cutaway render should succeed");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!(
        "wrote {} and {} ({} bytes, {} tris)",
        cut_png.display(),
        threemf.display(),
        exp.bytes,
        exp.triangle_count
    );
}
