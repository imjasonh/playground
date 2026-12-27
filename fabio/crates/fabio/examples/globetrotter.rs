//! Globetrotter — Migration of `imjasonh/globetrotter` (`board.scad` + `README.md`) to Fabio.
//!
//! Powered by `fabio::polyhedra` (`PolyhedronKind::SnubDodecahedron`):
//! - Intact hollow Snub Dodecahedron planet sitting flat on its bottom pentagon (prints as-is
//!   with minimal supports, matching the original `board.scad`).
//! - Topological bottom-face exclusion: excludes the bottom pentagon + its 15 vertex-adjacent
//!   triangles → 76 playable magnet faces (11 HQ pentagons + 65 triangles).

use fabio::export::{ValidationLevel, export_3mf};
use fabio::polyhedra::{FaceDown, Polyhedron, PolyhedronKind, polyhedron};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::{ViewKind, render_assembly_single, render_single};
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Instant;

#[derive(Clone, Debug)]
struct GlobetrotterConfig {
    side: Length,
    inner_ratio: f64,
    slop: RadialClearance,
    magnet_dia: Diameter,
    magnet_depth: Length,
    bearing_dia: Diameter,
    engrave_hq_rings: bool,
}

impl Default for GlobetrotterConfig {
    fn default() -> Self {
        Self {
            side: 1.inches(),
            inner_ratio: 15.0 / 16.0,
            slop: 0.15.mm().radial(),
            magnet_dia: 0.125.inches().dia(),
            magnet_depth: 0.0625.inches(),
            bearing_dia: 1.inches().dia(),
            engrave_hq_rings: true,
        }
    }
}

fn build_globetrotter_planet(cfg: &GlobetrotterConfig, poly: &Polyhedron) -> Solid {
    let bottom_idx = poly.bottom_face_index();
    let excluded: BTreeSet<usize> = std::iter::once(bottom_idx)
        .chain(poly.vertex_adjacent_faces(bottom_idx))
        .collect();
    assert_eq!(poly.faces.len() - excluded.len(), 76);

    let shell = poly.hollow(cfg.inner_ratio);
    let mut cutouts = Vec::new();

    let mag_dia = cfg.magnet_dia + cfg.slop.to_diametral();
    let mag_depth = cfg.magnet_depth + cfg.slop.length();
    let mag_h = mag_depth + 1.2.mm();
    let base_mag = hole_segments(mag_dia, mag_h, 24);

    let hq_outer_r = cfg.side * 0.52;
    let hq_inner_r = hq_outer_r - 0.75.mm();
    let hq_ring_sec = section_difference(
        &regular_polygon_section(5, hq_outer_r, 0.deg()),
        &[regular_polygon_section(5, hq_inner_r, 0.deg())],
    );
    let hq_groove_d = 0.55.mm();
    let base_hq_ring =
        extrude_void(&hq_ring_sec, hq_groove_d + 1.0.mm()).translate(0.mm(), 0.mm(), -hq_groove_d);

    for (fidx, face) in poly.faces.iter().enumerate() {
        if excluded.contains(&fidx) {
            continue;
        }
        let [rx, ry, rz] = poly.euler_deg_for_face(fidx);
        let shift = 0.5 * mag_h.as_mm_f64() - mag_depth.as_mm_f64();
        let px = face.centroid[0] + face.normal[0] * shift;
        let py = face.centroid[1] + face.normal[1] * shift;
        let pz = face.centroid[2] + face.normal[2] * shift;
        cutouts.push(
            base_mag
                .rotate(rx.deg(), ry.deg(), rz.deg())
                .translate(px.mm(), py.mm(), pz.mm())
                .named("magnet_pocket"),
        );

        if cfg.engrave_hq_rings && face.verts.len() == 5 {
            cutouts.push(
                base_hq_ring
                    .rotate(rx.deg(), ry.deg(), rz.deg())
                    .translate(
                        face.centroid[0].mm(),
                        face.centroid[1].mm(),
                        face.centroid[2].mm(),
                    )
                    .named("hq_pentagon_ring"),
            );
        }
    }

    let bottom = &poly.faces[bottom_idx];
    let bearing_cut = hole_segments(
        cfg.bearing_dia + cfg.slop.to_diametral(),
        cfg.side * 0.9,
        48,
    )
    .translate(
        bottom.centroid[0].mm(),
        bottom.centroid[1].mm(),
        bottom.centroid[2].mm(),
    )
    .named("bearing_socket");
    cutouts.push(bearing_cut);

    shell.subtract_all(&cutouts).named("globetrotter_planet")
}

fn build_spinning_stand(cfg: &GlobetrotterConfig) -> Solid {
    let base_r = (cfg.bearing_dia.as_mm_f64() * 1.45).max(32.0);
    let base = elephants_foot_extrude(
        &regular_polygon_section(8, base_r.mm(), 22.5.deg()),
        6.0.mm(),
        0.4.mm(),
    )
    .named("stand_base");
    let riser = cylinder_tapered(
        (base_r * 0.65).mm().rad(),
        (cfg.bearing_dia.as_mm_f64() * 0.45).mm().rad(),
        16.mm(),
        24,
    )
    .translate(0.mm(), 0.mm(), 13.5.mm())
    .named("stand_riser");
    let hub_dia = cfg.bearing_dia - (cfg.slop.length() + 0.2.mm()).radial().to_diametral();
    let hub = cylinder_segments(hub_dia, 10.mm(), 36)
        .translate(0.mm(), 0.mm(), 26.0.mm())
        .named("stand_bearing_hub");
    Solid::union_all(&[base, riser, hub])
        .align(Align::Bottom, Bed::z0())
        .named("globetrotter_stand")
}

fn magnetic_piece_base(radius: Radius, height: Length, cfg: &GlobetrotterConfig) -> Solid {
    let base = elephants_foot_extrude(&circle_section(radius, 24), height, 0.25.mm());
    let mag_dia = cfg.magnet_dia + cfg.slop.to_diametral();
    let mag_depth = cfg.magnet_depth + cfg.slop.length();
    let pocket = hole_segments(mag_dia, mag_depth + 0.4.mm(), 24).translate(
        0.mm(),
        0.mm(),
        mag_depth * 0.5 - 0.2.mm(),
    );
    base.subtract(pocket)
}

fn build_game_pieces(cfg: &GlobetrotterConfig) -> Vec<Solid> {
    let rover = {
        let base = magnetic_piece_base(6.5.mm().rad(), 3.0.mm(), cfg);
        let hull = cuboid(7.0.mm(), 10.0.mm(), 4.2.mm()).translate(0.mm(), 0.mm(), 4.8.mm());
        let dome = cylinder_tapered(2.8.mm().rad(), 1.2.mm().rad(), 3.6.mm(), 16).translate(
            0.mm(),
            (-1.0).mm(),
            8.4.mm(),
        );
        let dish = cylinder_tapered(1.0.mm().rad(), 2.2.mm().rad(), 2.2.mm(), 12).translate(
            0.mm(),
            2.4.mm(),
            7.8.mm(),
        );
        Solid::union_all(&[base, hull, dome, dish]).named("piece_rover")
    };
    let factory = {
        let base = magnetic_piece_base(8.5.mm().rad(), 3.2.mm(), cfg);
        let hall = cuboid(11.0.mm(), 9.0.mm(), 7.0.mm()).translate(0.mm(), 0.mm(), 6.4.mm());
        let stack1 = cylinder_segments(1.5.mm().rad(), 9.0.mm(), 16).translate(
            (-3.2).mm(),
            (-2.2).mm(),
            13.5.mm(),
        );
        let stack2 = cylinder_segments(1.5.mm().rad(), 7.0.mm(), 16).translate(
            3.2.mm(),
            (-2.2).mm(),
            12.5.mm(),
        );
        Solid::union_all(&[base, hall, stack1, stack2]).named("piece_factory")
    };
    let spaceport =
        {
            let base = magnetic_piece_base(8.5.mm().rad(), 3.2.mm(), cfg);
            let pad = extrude(&regular_polygon_section(8, 7.2.mm(), 22.5.deg()), 3.0.mm())
                .translate(0.mm(), 0.mm(), 3.0.mm());
            let rocket = cylinder_tapered(3.2.mm().rad(), 0.7.mm().rad(), 14.0.mm(), 16).translate(
                0.mm(),
                0.mm(),
                12.5.mm(),
            );
            Solid::union_all(&[base, pad, rocket]).named("piece_spaceport")
        };
    let cannon = {
        let base = magnetic_piece_base(8.5.mm().rad(), 3.2.mm(), cfg);
        let turret = cylinder_tapered(6.8.mm().rad(), 4.6.mm().rad(), 6.5.mm(), 8).translate(
            0.mm(),
            0.mm(),
            6.2.mm(),
        );
        let barrel = cylinder_tapered(2.8.mm().rad(), 1.9.mm().rad(), 12.0.mm(), 16).translate(
            0.mm(),
            0.mm(),
            15.0.mm(),
        );
        Solid::union_all(&[base, turret, barrel]).named("piece_drill_cannon")
    };
    let treasury = {
        let base = magnetic_piece_base(8.5.mm().rad(), 3.2.mm(), cfg);
        let tier1 = cuboid(11.5.mm(), 11.5.mm(), 4.5.mm()).translate(0.mm(), 0.mm(), 5.2.mm());
        let tier2 = cuboid(8.2.mm(), 8.2.mm(), 4.2.mm()).translate(0.mm(), 0.mm(), 9.3.mm());
        let crown = cylinder_tapered(4.2.mm().rad(), 1.2.mm().rad(), 3.6.mm(), 4)
            .rotate(0.deg(), 0.deg(), 45.deg())
            .translate(0.mm(), 0.mm(), 13.0.mm());
        Solid::union_all(&[base, tier1, tier2, crown]).named("piece_treasury")
    };
    let fortification = {
        let base = magnetic_piece_base(6.5.mm().rad(), 2.8.mm(), cfg);
        let bunker = cylinder_tapered(6.2.mm().rad(), 4.4.mm().rad(), 5.2.mm(), 6).translate(
            0.mm(),
            0.mm(),
            5.2.mm(),
        );
        Solid::union_all(&[base, bunker]).named("piece_fortification")
    };

    vec![rover, factory, spaceport, cannon, treasury, fortification]
}

fn build_globetrotter_dst() -> BuildOutput {
    random_part("globetrotter_dst", || {
        let side = [20.mm(), 1.inches()][rand::int("side", 0..=1) as usize];
        let engrave_hq = rand::bool("engrave_hq_rings");
        let cfg = GlobetrotterConfig {
            side,
            engrave_hq_rings: engrave_hq,
            ..GlobetrotterConfig::default()
        };
        let poly = polyhedron(
            PolyhedronKind::SnubDodecahedron,
            cfg.side.edge_length(),
            FaceDown::Sides(5),
        );
        let planet = build_globetrotter_planet(&cfg, &poly);
        let stand = build_spinning_stand(&cfg);
        let plate = Plate::new()
            .place(planet, OnBed)
            .place(stand, Placement::RightOf { gap: 8.mm() });
        check!(
            planet,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                tip_stability(2.mm())
            ]
        );
        check!(
            stand,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                tip_stability(2.mm())
            ]
        );
        BuildOutput::new(
            Assembly::new().add_solid(planet, RigidTransform::IDENTITY),
            plate,
        )
    })
}

fn main() {
    let printer = fdm::default_04mm();

    let t0 = Instant::now();
    let p_clone = printer.clone();
    let dst = verify_procedural(
        move || with_printer(p_clone.clone(), build_globetrotter_dst),
        &printer,
        64,
        false,
    );
    println!(
        "globetrotter DST: {:?} passed={} states_verified={}/{} in {:.2}s",
        dst.mode,
        dst.passed,
        dst.states_verified,
        dst.estimated_cardinality,
        t0.elapsed().as_secs_f64()
    );
    assert!(dst.passed, "DST failed: {:?}", dst.first_failure);
    assert_eq!(dst.mode, DstMode::Exhaustive);
    assert_eq!(dst.states_verified, 4);

    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/examples");

    let cfg = GlobetrotterConfig::default();
    let tv = Instant::now();
    let full = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let poly = polyhedron(
                PolyhedronKind::SnubDodecahedron,
                cfg.side.edge_length(),
                FaceDown::Sides(5),
            );
            let planet = build_globetrotter_planet(&cfg, &poly);
            let stand = build_spinning_stand(&cfg);
            let pieces = build_game_pieces(&cfg);

            let asm = Assembly::new().add_solid(planet, RigidTransform::IDENTITY);
            let mut plate = Plate::new()
                .place(planet, OnBed)
                .place(stand, Placement::RightOf { gap: 10.mm() });
            for (idx, piece) in pieces.into_iter().enumerate() {
                let px = -55.0 + (idx as f64) * 24.0;
                plate = plate.place(
                    piece,
                    Placement::Exact(RigidTransform::translation(px.mm(), 80.mm(), 0.mm())),
                );
            }
            BuildOutput::new(asm, plate)
        })
    });
    let info = inspect_build(&full, Some(10.0));
    println!(
        "globetrotter full kit: parts={} plate={:.1}x{:.1}x{:.1}mm vol={:.0}mm3 tris={} ({:.0}ms)",
        info.part_count,
        info.size_mm[0],
        info.size_mm[1],
        info.size_mm[2],
        info.volume_mm3,
        info.triangle_count,
        tv.elapsed().as_secs_f64() * 1000.0
    );

    render_assembly_single(
        &full,
        ViewKind::Iso,
        None,
        960,
        docs_dir.join("globetrotter_hero_planet_iso.png"),
    )
    .expect("planet top iso should succeed");

    let mut bottom_asm = full.assembly.clone();
    for inst in &mut bottom_asm.solids {
        inst.manifold = std::sync::Arc::new(inst.manifold.rotate(180.0, 0.0, 0.0));
    }
    let bottom_out = BuildOutput::new(bottom_asm, full.plate.clone());
    render_assembly_single(
        &bottom_out,
        ViewKind::Iso,
        None,
        960,
        docs_dir.join("globetrotter_hero_planet_bottom.png"),
    )
    .expect("planet bottom iso should succeed");

    render_single(
        &full,
        None,
        ViewKind::Iso,
        None,
        1200,
        docs_dir.join("globetrotter_plate_kit.png"),
    )
    .expect("plate kit render should succeed");

    std::fs::create_dir_all(&out_dir).expect("create target/examples");
    let tmf = out_dir.join("globetrotter_kit.3mf");
    let exp = export_3mf(&full.plate, &tmf, ValidationLevel::Paranoid)
        .expect("Paranoid 3MF export should succeed");
    println!(
        "wrote {} ({} bytes, {} objects, {} tris)",
        tmf.display(),
        exp.bytes,
        exp.object_count,
        exp.triangle_count
    );
}
