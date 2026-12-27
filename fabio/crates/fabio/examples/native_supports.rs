//! Native Supports Showcase — demonstrates Fabio's parametric, physics-informed
//! minimal FDM support engine (`fabio::supports`) on:
//! 1. Intact Globetrotter Snub Dodecahedron planet (PLA vs UltraMinimal vs PETG presets)
//! 2. Top-heavy Cantilever + Hanging Island comparing `OrganicTree`, `BridgeScaffold`,
//!    and `MinimalPillars` side-by-side
//! 3. Self-supporting Bridge Arch (< `printer.max_bridge`) confirming 0 unnecessary supports

use fabio::polyhedra::{FaceDown, PolyhedronKind, polyhedron};
use fabio::prelude::*;
use fabio::render::{ViewKind, render_single};
use std::path::PathBuf;

fn main() {
    let printer = fdm::default_04mm();
    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");

    let globe_out = BuildOutput::eval(vec![], || {
        let poly = polyhedron(
            PolyhedronKind::SnubDodecahedron,
            1.inches().edge_length(),
            FaceDown::Sides(5),
        );
        let planet = poly
            .hollow(15.0 / 16.0)
            .align(Align::Bottom, Bed::z0())
            .named("globetrotter_intact");

        let pla = generate_supports(planet, &printer, &SupportConfig::pla_04mm());
        let ultra = generate_supports(planet, &printer, &SupportConfig::ultra_minimal());
        let petg = generate_supports(planet, &printer, &SupportConfig::petg_04mm());

        println!(
            "Globetrotter intact planet supports:\n  PLA 0.4mm:     pts={} (islands={}, overhangs={}, physics={}) trunks={} vol={:.0}mm³ ({:.1}% of part) max_ang={:.1}°\n  Ultra-Minimal: pts={} trunks={} vol={:.0}mm³ ({:.1}% of part)\n  PETG 0.4mm:    pts={} trunks={} vol={:.0}mm³ ({:.1}% of part)",
            pla.stats.touchpoint_count,
            pla.stats.island_count,
            pla.stats.overhang_count,
            pla.stats.stability_count,
            pla.stats.trunk_count,
            pla.stats.support_volume_mm3,
            pla.stats.support_to_part_ratio * 100.0,
            pla.stats.max_branch_angle_deg,
            ultra.stats.touchpoint_count,
            ultra.stats.trunk_count,
            ultra.stats.support_volume_mm3,
            ultra.stats.support_to_part_ratio * 100.0,
            petg.stats.touchpoint_count,
            petg.stats.trunk_count,
            petg.stats.support_volume_mm3,
            petg.stats.support_to_part_ratio * 100.0,
        );

        let mut plate = Plate::new().place(planet, Placement::Exact(RigidTransform::IDENTITY));
        if let Some(sup) = pla.supports {
            plate = plate.place(sup, Placement::Exact(RigidTransform::IDENTITY));
        }
        BuildOutput::from_plate(plate)
    });
    render_single(
        &globe_out,
        None,
        ViewKind::Iso,
        None,
        1024,
        docs_dir.join("native_supports_globetrotter.png"),
    )
    .expect("globetrotter supports render should succeed");

    let styles_out = BuildOutput::eval(vec![], || {
        let foot = cuboid(12.mm(), 14.mm(), 28.mm()).align(Align::Bottom, Bed::z0());
        let arm = cuboid(46.mm(), 16.mm(), 5.mm())
            .align(Align::Bottom, 28.mm())
            .translate(16.mm(), 0.mm(), 0.mm());
        let drop_tip = cylinder_tapered(1.2.mm().rad(), 5.mm().rad(), 8.mm(), 16)
            .align(Align::Bottom, 20.mm())
            .translate(32.mm(), 0.mm(), 0.mm());
        let part = Solid::union_all(&[foot, arm, drop_tip]).named("cantilever_stress_part");

        let configs = [
            ("OrganicTree", SupportConfig::pla_04mm(), -65.0),
            (
                "BridgeScaffold",
                SupportConfig {
                    style: SupportStyle::BridgeScaffold,
                    ..SupportConfig::pla_04mm()
                },
                0.0,
            ),
            (
                "MinimalPillars",
                SupportConfig {
                    style: SupportStyle::MinimalPillars,
                    ..SupportConfig::pla_04mm()
                },
                65.0,
            ),
        ];

        let mut plate = Plate::new();
        for (label, cfg, x_off) in configs {
            let res = generate_supports(part, &printer, &cfg);
            println!(
                "  {label:<15} pts={} trunks={} vol={:.0}mm³ ({:.1}%)",
                res.stats.touchpoint_count,
                res.stats.trunk_count,
                res.stats.support_volume_mm3,
                res.stats.support_to_part_ratio * 100.0,
            );
            let xf = RigidTransform::translation(x_off.mm(), 0.mm(), 0.mm());
            plate = plate.place(part, Placement::Exact(xf));
            if let Some(sup) = res.supports {
                plate = plate.place(sup, Placement::Exact(xf));
            }
        }

        let left_pier = cuboid(8.mm(), 14.mm(), 18.mm())
            .align(Align::Bottom, Bed::z0())
            .translate((-9).mm(), 0.mm(), 0.mm());
        let right_pier = cuboid(8.mm(), 14.mm(), 18.mm())
            .align(Align::Bottom, Bed::z0())
            .translate(9.mm(), 0.mm(), 0.mm());
        let span = cuboid(26.mm(), 14.mm(), 4.mm()).align(Align::Bottom, 18.mm());
        let bridge_arch = Solid::union_all(&[left_pier, right_pier, span]);
        let bridge_res = generate_supports(bridge_arch, &printer, &SupportConfig::pla_04mm());
        assert_eq!(bridge_res.stats.touchpoint_count, 0);

        BuildOutput::from_plate(plate)
    });

    render_single(
        &styles_out,
        None,
        ViewKind::Iso,
        None,
        1200,
        docs_dir.join("native_supports_styles.png"),
    )
    .expect("support styles render should succeed");
}
