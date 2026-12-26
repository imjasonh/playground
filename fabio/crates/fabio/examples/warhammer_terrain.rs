//! High-detail procedural, support-free FDM Warhammer 40,000 (11th Edition)
//! Gothic ruin terrain generator modeled in `fabio` — closing the aesthetic
//! gap with PR #955 (`warhammer-terrain/terrain_generator.scad`) while running
//! natively on `manifold-rust` with all PR #967 (`printcheck`) invariants
//! enforced inline during exhaustive DST.
//!
//! Architectural features:
//! - Ashlar stone wall core with 45°-beveled horizontal masonry course V-grooves
//!   and staggered running-bond vertical mortar joints
//! - Ornate Gothic window tracery: twin pointed lancets + central mullion +
//!   38.6° upward chevron transom + 4-pointed rose/oculus with diagonal X-spokes
//!   (Cathedral), triple-lancet firing slits & X-braced sanctum blast door (Bastion)
//! - Projecting 39°-chamfered window sills + pointed Gothic gable hood moldings
//!   with diamond apex bosses
//! - Multi-tier chamfered exterior buttresses with flared plinths, oculus plaques,
//!   45° weathering caps, and pointed Gothic pinnacle finials
//! - Profiled stringcourse cornices with corbeled dentils / diamond frieze bosses
//!   and flanged Mechanicus conduit pipes
//! - Hero corner towers: spired octagonal Gothic belfry pinnacle (Cathedral) and
//!   machicolated chamfered fortress watchtower (Bastion)
//! - Jagged spalled masonry broken rooflines + clamped multi-boulder rubble piles
//! - Fractured 2nd-story flat-pack floor deck with 25.4 mm flagstone V-grooves,
//!   diamond paver inlays, stepped courtyard curb, and protruding steel I-beam stubs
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

const WALL_T: f64 = 7.4;
const FLOOR_Z: f64 = 52.0;
const FLOOR_T: f64 = 4.0;
const COURSE_H: f64 = 9.5;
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

/// Deterministic pseudo-random hash in `[0, 1)` for subtle masonry/rubble variation.
fn hash01(k: f64, seed: u32) -> f64 {
    let x = ((k * 127.1 + seed as f64 * 311.7).sin() * 43_758.545_3).fract();
    if x < 0.0 { x + 1.0 } else { x }
}

/// 5-sided chamfered Gothic buttress cross-section extending in `-Y` from `Y = +1.0`
/// (buried cleanly into wall) to `Y = -d`.
fn chamfered_pier_sec(w: f64, d: f64, ch: f64) -> CrossSection {
    let hw = 0.5 * w;
    let c = ch.min(hw - 0.5).min(d - 0.5).max(0.2);
    polygon_section(&[
        [-hw, 1.0],
        [hw, 1.0],
        [hw, -(d - c)],
        [hw - c, -d],
        [-(hw - c), -d],
        [-hw, -(d - c)],
    ])
}

/// Extrudes a thin slice of a 2D section at `z` for smooth `Solid::hull` transitions.
fn slice_solid(sec: &CrossSection, z: f64, h: f64) -> Solid {
    extrude(sec, h.max(0.05).mm()).translate(0.mm(), 0.mm(), z.mm())
}

/// Builds a multi-tier chamfered exterior Gothic buttress with flared plinth,
/// diamond oculus plaque boss, 45° drip weathering cap, stepped upper shaft,
/// and pointed Gothic pinnacle finial cap.
fn exterior_buttress(height: f64, order: Order, intact_top: bool) -> Solid {
    let w0 = if order == Order::Bastion { 11.4 } else { 10.2 };
    let d0 = if order == Order::Bastion { 8.4 } else { 7.6 };
    let ch0 = if order == Order::Bastion { 2.4 } else { 2.0 };
    let w1 = w0 - 2.2;
    let d1 = d0 - 2.3;
    let ch1 = 1.6;

    let mut parts = Vec::new();

    // Flared chamfered ground plinth seated flat on Z=0 with 45° sloped shoulder.
    let s_base = chamfered_pier_sec(w0 + 1.4, d0 + 1.0, ch0 + 0.3);
    let s_shaft0 = chamfered_pier_sec(w0, d0, ch0);
    let plinth_h = 4.2_f64.min(height);
    parts.push(extrude(&s_base, plinth_h.mm()).named("buttress_plinth"));
    if height > 6.5 {
        let shoulder = Solid::hull(&[
            slice_solid(&s_base, 3.8, 0.4),
            slice_solid(&s_shaft0, 6.2, 0.4),
        ]);
        parts.push(shoulder);
    }

    // Lower shaft up to mid-story belt (~47 mm).
    let lower_top = height.min(48.5);
    if lower_top > 4.0 {
        let shaft0 = extrude(&s_shaft0, (lower_top - 3.6).mm())
            .translate(0.mm(), 0.mm(), 3.6.mm())
            .named("buttress_lower");
        parts.push(shaft0);
    }

    // Gothic diamond oculus relief plaque on lower shaft face (strictly <= 41°!).
    if height > 45.0 {
        let plaque = diamond_section((w0 * 0.48).mm(), 7.6.mm());
        let boss = extrude(&plaque, 2.2.mm())
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(0.mm(), (-d0 + 0.8).mm(), 37.5.mm())
            .named("buttress_oculus");
        parts.push(boss);
    }

    // Mid-story flared 45°-beveled weathering cap band + narrower upper shaft.
    if height > 52.0 {
        let s_cap = chamfered_pier_sec(w0 + 1.6, d0 + 1.1, ch0 + 0.3);
        let s_shaft1 = chamfered_pier_sec(w1, d1, ch1);
        let cap_band = Solid::hull(&[
            slice_solid(&s_shaft0, 44.8, 0.4),
            slice_solid(&s_cap, 47.0, 2.2),
            slice_solid(&s_shaft1, 52.4, 0.4),
        ])
        .named("buttress_cap");
        parts.push(cap_band);

        let upper_top = if intact_top && height > 66.0 {
            height - 9.0
        } else {
            height
        };
        if upper_top > 52.0 {
            let shaft1 = extrude(&s_shaft1, (upper_top - 51.6).mm())
                .translate(0.mm(), 0.mm(), 51.6.mm())
                .named("buttress_upper");
            parts.push(shaft1);
        }

        // Pointed 45° Gothic buttress pinnacle cap crowning intact buttresses.
        if intact_top && height > 66.0 {
            let s_crown = chamfered_pier_sec(w1 + 1.4, d1 + 1.0, ch1 + 0.2);
            let s_tip = chamfered_pier_sec(2.0, 2.2, 0.4);
            let pinnacle = Solid::hull(&[
                slice_solid(&s_shaft1, upper_top - 2.0, 0.4),
                slice_solid(&s_crown, upper_top, 1.8),
                slice_solid(&s_tip, height + 3.0, 0.4),
            ])
            .named("buttress_pinnacle");
            parts.push(pinnacle);
        }
    }

    Solid::union_all(&parts).named("exterior_buttress")
}

/// Builds a 2D Gothic window tracery cutout (in local XY where X is centered width,
/// Y >= 0 is height above window sill).
///
/// - `Order::Cathedral`: Twin pointed lancet sub-arches + central stone mullion +
///   38.6° upward Gothic chevron transom + 4-pointed rose/oculus window with
///   45° diagonal X-spokes in the upper tympanum.
/// - `Order::Bastion`: Triple pointed Gothic lancet firing slits with twin stone
///   mullions + 38.6° chevron transom brace.
fn gothic_tracery_2d(
    w: f64,
    h_spring: f64,
    h_point: f64,
    order: Order,
    compact: bool,
) -> CrossSection {
    let total_h = h_spring + h_point;

    // 38.6°-slope upward-pointing Gothic chevron transom brace (100% support-free!).
    let make_chevron = |span_w: f64, z_mid: f64, bar_h: f64| -> CrossSection {
        let hw = span_w * 0.56;
        let rise = hw * 1.22; // atan(1/1.22) = 39.3 deg from vertical
        polygon_section(&[
            [-hw, z_mid - rise],
            [0.0, z_mid],
            [hw, z_mid - rise],
            [hw, z_mid - rise + bar_h],
            [0.0, z_mid + bar_h],
            [-hw, z_mid - rise + bar_h],
        ])
    };

    if compact {
        let mull = 2.6;
        let sw = ((w - mull) * 0.5).max(3.6);
        let sh_pt = (sw * 1.25).min(h_point * 0.9);
        let left = translate_section(
            &pointed_arch_section(sw.mm(), h_spring.mm(), sh_pt.mm(), 6),
            (-0.5 * (sw + mull)).mm(),
            0.mm(),
        );
        let right = translate_section(
            &pointed_arch_section(sw.mm(), h_spring.mm(), sh_pt.mm(), 6),
            (0.5 * (sw + mull)).mm(),
            0.mm(),
        );
        return section_union(&[left, right]);
    }

    if order == Order::Bastion {
        // Triple pointed Gothic lancet firing slits with twin mullions + chevron transom.
        let mull = 2.5;
        let sw = ((w - 2.0 * mull) / 3.0).max(3.2);
        let sh_pt = sw * 1.32;
        let side_spring = (total_h - sh_pt - 3.6).max(6.0);
        let mid_spring = (total_h - sh_pt).max(8.0);
        let dx = sw + mull;
        let l = translate_section(
            &pointed_arch_section(sw.mm(), side_spring.mm(), sh_pt.mm(), 6),
            (-dx).mm(),
            0.mm(),
        );
        let m = pointed_arch_section(sw.mm(), mid_spring.mm(), sh_pt.mm(), 6);
        let r = translate_section(
            &pointed_arch_section(sw.mm(), side_spring.mm(), sh_pt.mm(), 6),
            dx.mm(),
            0.mm(),
        );
        let slits = section_union(&[l, m, r]);
        if side_spring >= 10.0 {
            let brace = make_chevron(w, side_spring * 0.62 + 3.0, 2.8);
            return section_difference(&slits, &[brace]);
        }
        return slits;
    }

    // Order::Cathedral — Twin pointed lancet sub-arches + chevron transom + rose oculus!
    let mull = 3.0;
    let sw = ((w - mull) * 0.5).max(4.4);
    let sh_pt = sw * 1.26;
    let sub_top = (total_h - (h_point * 0.66).max(11.5)).max(sh_pt + 4.5);
    let sub_spring = (sub_top - sh_pt).max(4.5);

    let left = translate_section(
        &pointed_arch_section(sw.mm(), sub_spring.mm(), sh_pt.mm(), 6),
        (-0.5 * (sw + mull)).mm(),
        0.mm(),
    );
    let right = translate_section(
        &pointed_arch_section(sw.mm(), sub_spring.mm(), sh_pt.mm(), 6),
        (0.5 * (sw + mull)).mm(),
        0.mm(),
    );
    let mut lancets = section_union(&[left, right]);
    if sub_spring >= 8.5 {
        let brace = make_chevron(w, sub_spring * 0.66 + 2.4, 2.8);
        lancets = section_difference(&lancets, &[brace]);
    }

    // Upper tympanum: Gothic diamond oculus with 45° diagonal X-spokes (zero hanging cusps!).
    let oc_bot = sub_spring + sh_pt + 2.0;
    let oc_top = total_h - 1.4;
    let oc_h = oc_top - oc_bot;
    if oc_h >= 6.5 {
        let oc_w = (w * 0.56).min(oc_h * 0.88);
        let oc_cy = oc_bot + 0.5 * oc_h;
        let rose = if oc_h >= 10.0 {
            let oculus = diamond_section(oc_w.mm(), oc_h.mm());
            let spoke_a = rotate_section(&rect_section((oc_w * 1.4).mm(), 1.8.mm()), 45.deg());
            let spoke_b = rotate_section(&rect_section((oc_w * 1.4).mm(), 1.8.mm()), (-45).deg());
            translate_section(
                &section_difference(&oculus, &[spoke_a, spoke_b]),
                0.mm(),
                oc_cy.mm(),
            )
        } else {
            translate_section(&diamond_section(oc_w.mm(), oc_h.mm()), 0.mm(), oc_cy.mm())
        };
        return section_union(&[lancets, rose]);
    }
    lancets
}

/// Armored X-braced Imperial Sanctum Blast Door 2D cutout (100% support-free 45° X-braces).
fn gothic_blast_door_2d(w: f64, h_spring: f64, h_point: f64) -> CrossSection {
    let arch = pointed_arch_section((w * 0.94).mm(), (h_spring + 2.0).mm(), h_point.mm(), 8);
    let center_bar = translate_section(
        &rect_section(3.2.mm(), (h_spring + h_point + 4.0).mm()),
        0.mm(),
        (0.5 * (h_spring + h_point + 4.0)).mm(),
    );
    let cy = h_spring * 0.62;
    let brace_a = translate_section(
        &rotate_section(&rect_section((w * 1.9).mm(), 2.8.mm()), 45.deg()),
        0.mm(),
        cy.mm(),
    );
    let brace_b = translate_section(
        &rotate_section(&rect_section((w * 1.9).mm(), 2.8.mm()), (-45).deg()),
        0.mm(),
        cy.mm(),
    );
    let medallion = translate_section(&diamond_section(6.0.mm(), 7.2.mm()), 0.mm(), cy.mm());
    section_difference(&arch, &[center_bar, brace_a, brace_b, medallion])
}

/// Projecting 39°-chamfered window sill + pointed Gothic gable hood molding with
/// diamond apex boss on the exterior face (`Y = 0`), extending cleanly into `-Y`.
fn gothic_bay_trim(
    cx: f64,
    w: f64,
    h_spring: f64,
    h_point: f64,
    sill_z: f64,
    order: Order,
    local_h: f64,
) -> Option<Solid> {
    let apex_z = sill_z + h_spring + h_point + 5.8;
    if local_h < apex_z + 5.0 {
        return None;
    }

    let mut parts = Vec::new();

    // 1. Wide 36°-sloped self-supporting stone window sill (supports hood frame from below!).
    let sill_w = w + 8.0;
    let depth = 2.1;
    let drop = 3.0; // atan(2.1 / 3.0) = 35.0 deg <= 45 deg
    let sill_yz = polygon_section(&[
        [-depth, 0.0],
        [0.8, -drop],
        [1.2, -drop],
        [1.2, 1.8],
        [-depth + 0.25, 1.8],
        [-depth, 1.4],
    ]);
    let sill = extrude(&sill_yz, sill_w.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate((cx - 0.5 * sill_w).mm(), 0.mm(), (sill_z - 1.4).mm())
        .named("gothic_sill");
    parts.push(sill);

    // 2. Projecting Gothic gable / pointed-arch hood molding around the window opening.
    let hood_out = 1.75;
    let hood_2d = if order == Order::Bastion {
        let bw = w + 5.4;
        let tot_h = h_spring + h_point + 3.2;
        let outer = polygon_section(&[
            [-0.5 * bw, 0.0],
            [0.5 * bw, 0.0],
            [0.5 * bw, tot_h - bw * 0.36],
            [0.0, tot_h + 3.2],
            [-0.5 * bw, tot_h - bw * 0.36],
        ]);
        let iw = w + 1.4;
        let inner = polygon_section(&[
            [-0.5 * iw, -1.0],
            [0.5 * iw, -1.0],
            [0.5 * iw, tot_h - iw * 0.36 - 1.0],
            [0.0, tot_h + 0.4],
            [-0.5 * iw, tot_h - iw * 0.36 - 1.0],
        ]);
        section_difference(&outer, &[inner])
    } else {
        let gw = w + 7.2;
        let g_base = h_spring + h_point * 0.30;
        let g_apex = h_spring + h_point + 6.4;
        let gable = polygon_section(&[
            [-0.5 * gw, 0.0],
            [0.5 * gw, 0.0],
            [0.5 * gw, g_base],
            [0.0, g_apex],
            [-0.5 * gw, g_base],
        ]);
        let outer = if local_h >= sill_z + g_apex + 6.0 {
            let finial = translate_section(
                &diamond_section(4.0.mm(), 6.2.mm()),
                0.mm(),
                (g_apex - 1.2).mm(),
            );
            section_union(&[gable, finial])
        } else {
            gable
        };
        // Cut the arch opening AFTER adding the finial so no lower point dangles into the hole.
        let inner = translate_section(
            &pointed_arch_section(
                (w + 2.8).mm(),
                (h_spring + 1.2).mm(),
                (h_point + 1.6).mm(),
                8,
            ),
            0.mm(),
            (-1.0).mm(),
        );
        section_difference(&outer, &[inner])
    };

    let hood = extrude(&hood_2d, (hood_out + 1.0).mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(cx.mm(), 1.0.mm(), (sill_z - 0.6).mm())
        .named("gothic_hood");
    parts.push(hood);

    Some(Solid::union_all(&parts).named("gothic_bay_trim"))
}

/// Profiled Gothic mid-story stringcourse cornice (<= 39.5° underside bevel!) with
/// corbeled Bastion dentil blocks OR Cathedral diamond frieze bosses.
fn gothic_cornice(len_x: f64, order: Order, x_start: f64) -> Solid {
    let y_out = if order == Order::Bastion { 2.4 } else { 2.0 };
    let dz_top = (y_out - 0.6) * 1.24; // <= 38.9 deg underside bevel
    let prof_yz = polygon_section(&[
        [0.6, -2.0],
        [WALL_T - 0.6, -2.0],
        [WALL_T + 1.1, 0.0],
        [WALL_T + 1.1, 1.4],
        [WALL_T + 0.5, 2.2],
        [WALL_T + 0.5, 4.0],
        [WALL_T + 1.2, 5.2],
        [WALL_T, 6.2 + dz_top],
        [-1.2, 6.2 + dz_top],
        [-y_out, 5.0 + dz_top],
        [-y_out, 3.6 + dz_top],
        [-0.6, 3.6],
        [-0.6, 2.0],
        [-1.3, 1.2],
        [-1.3, 0.0],
    ]);
    let band = extrude(&prof_yz, len_x.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate(x_start.mm(), 0.mm(), 47.2.mm())
        .named("cornice_band");

    let mut parts = vec![band];
    if order == Order::Bastion {
        // Row of 45°-corbeled Gothic dentil blocks along the cornice soffit.
        let dentil_yz = polygon_section(&[
            [0.2, 0.0],
            [-y_out + 0.1, 0.0],
            [-y_out + 0.1, -1.4],
            [0.2, -(y_out * 1.28 + 1.6)],
        ]);
        let mut dx = x_start + 7.0;
        while dx < x_start + len_x - 7.0 {
            let dentil = extrude(&dentil_yz, 4.6.mm())
                .rotate(90.deg(), 0.deg(), 90.deg())
                .translate((dx - 2.3).mm(), 0.mm(), (47.2 + 4.4 + dz_top).mm());
            parts.push(dentil);
            dx += 11.5;
        }
    } else {
        // Cathedral diamond frieze bosses embedded back into the cornice core (zero hanging tips!).
        let boss_2d = diamond_section(4.0.mm(), 5.0.mm());
        let mut dx = x_start + 7.0;
        while dx < x_start + len_x - 7.0 {
            let boss = extrude(&boss_2d, 2.8.mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(dx.mm(), 0.5.mm(), 51.0.mm());
            parts.push(boss);
            dx += 10.0;
        }
    }
    Solid::union_all(&parts).named("gothic_cornice")
}

/// Vertical flanged Sector Mechanicus industrial conduit pipe mounted flush against a wall face.
/// Uses a flat-backed D-profile so neither the shaft nor its flared collars can trap a
/// micro-sliver inside the wall's 0.55 mm horizontal ashlar V-grooves.
fn conduit_pipe(height: f64) -> Solid {
    let d_profile = |r: f64, back_y: f64| -> CrossSection {
        let mut pts = Vec::with_capacity(11);
        for i in 0..=8 {
            let theta = std::f64::consts::PI * (1.0 + i as f64 / 8.0);
            pts.push([r * theta.cos(), r * theta.sin()]);
        }
        pts.push([r, back_y]);
        pts.push([-r, back_y]);
        polygon_section(&pts)
    };
    let r = 1.9;
    let s_shaft = d_profile(r, 2.2);
    let s_collar = d_profile(r + 0.9, 2.2);
    let shaft = extrude(&s_shaft, height.mm()).named("conduit_shaft");
    let mut parts = vec![shaft];
    let mut z = 14.0;
    while z < height - 6.0 {
        let collar = Solid::hull(&[
            slice_solid(&s_shaft, z - 1.5, 0.4),
            slice_solid(&s_collar, z, 1.6),
            slice_solid(&s_shaft, z + 2.2, 0.4),
        ]);
        parts.push(collar);
        z += 24.0;
    }
    Solid::union_all(&parts).named("conduit_pipe")
}

/// Builds an ashlar masonry wall slab spanning `X ∈ [0, len_x]`, `Y ∈ [0, WALL_T]`,
/// `Z ∈ [0, max_h]` with 45°-beveled horizontal stone course V-grooves on BOTH faces,
/// then clips it cleanly with the XZ ruin silhouette mask!
fn build_ashlar_wall_core(
    len_x: f64,
    max_h: f64,
    silhouette_xz: &CrossSection,
    tag: &str,
) -> Solid {
    // Build YZ polygon with 45°-beveled horizontal course V-grooves every COURSE_H mm.
    let groove_d = 0.55;
    let groove_half_h = 0.62; // atan(0.55 / 0.62) = 41.6 deg <= 45 deg
    let n_courses = (max_h / COURSE_H).ceil() as usize;

    let mut yz_pts = Vec::with_capacity(n_courses * 6 + 4);
    yz_pts.push([0.0, 0.0]);
    yz_pts.push([WALL_T, 0.0]);

    // Right (interior) face Y = WALL_T going up.
    for i in 1..n_courses {
        let zc = i as f64 * COURSE_H;
        if zc + groove_half_h >= max_h - 1.0 {
            break;
        }
        yz_pts.push([WALL_T, zc - groove_half_h]);
        yz_pts.push([WALL_T - groove_d, zc]);
        yz_pts.push([WALL_T, zc + groove_half_h]);
    }
    yz_pts.push([WALL_T, max_h + 1.0]);
    yz_pts.push([0.0, max_h + 1.0]);

    // Left (exterior) face Y = 0 going down.
    for i in (1..n_courses).rev() {
        let zc = i as f64 * COURSE_H;
        if zc + groove_half_h >= max_h - 1.0 {
            continue;
        }
        yz_pts.push([0.0, zc + groove_half_h]);
        yz_pts.push([groove_d, zc]);
        yz_pts.push([0.0, zc - groove_half_h]);
    }

    let yz_sec = polygon_section(&yz_pts);
    let ashlar_slab = extrude(&yz_sec, len_x.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .named(format!("{tag}_ashlar_slab"));

    // Intersect with XZ silhouette mask extruded deeply across Y.
    let mask = extrude(silhouette_xz, (WALL_T + 6.0).mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(0.mm(), (WALL_T + 3.0).mm(), 0.mm());

    ashlar_slab.intersect(mask).named(format!("{tag}_core"))
}

/// Evaluates the roofline height along `X` for either intact or jagged spalled walls.
fn roofline_height_at(x: f64, len_x: f64, h_start: f64, h_end: f64, shattered: bool) -> f64 {
    let t = (x / len_x).clamp(0.0, 1.0);
    if !shattered {
        return h_start * (1.0 - t) + h_end * t;
    }
    // Stepped battle-damaged descent following masonry course heights.
    let base = h_start * (1.0 - t).powf(1.25) + h_end * (1.0 - (1.0 - t).powf(1.25));
    let course = (base / COURSE_H).floor() * COURSE_H;
    course.max(h_end).min(h_start)
}

/// Builds the XZ silhouette polygon for a wall wing (pitched intact gable or
/// irregular stepped-masonry spalled broken roofline when shattered).
fn build_wall_silhouette(
    len_x: f64,
    h_start: f64,
    h_end: f64,
    order: Order,
    shattered: bool,
    seed: u32,
) -> CrossSection {
    if !shattered {
        if order == Order::Cathedral && len_x > 110.0 {
            // Subtle stepped Cathedral basilica roofline with elevated mid-gable peak.
            let peak_x = len_x * 0.36;
            let h_peak = h_start + 6.0;
            return polygon_section(&[
                [0.0, 0.0],
                [len_x, 0.0],
                [len_x, h_end],
                [peak_x, h_peak],
                [14.0, h_start],
                [0.0, h_start],
            ]);
        }
        return polygon_section(&[[0.0, 0.0], [len_x, 0.0], [len_x, h_end], [0.0, h_start]]);
    }

    // Authentic jagged brick-stepped spalled ruin roofline (every diagonal slope <= 42°!).
    let steps = 12usize;
    let dx = len_x / steps as f64;
    let mut pts = Vec::with_capacity(steps + 4);
    pts.push([0.0, 0.0]);
    pts.push([len_x, 0.0]);
    pts.push([len_x, h_end]);

    let mut prev_h = h_end;
    for i in (1..steps).rev() {
        let x = i as f64 * dx;
        let base = roofline_height_at(x, len_x, h_start, h_end, true);
        let jitter = (hash01(i as f64 * 5.3, seed) - 0.35) * COURSE_H * 0.9;
        // Clamp step rise to <= 0.85 * dx so broken stone edges stay <= 40° support-free!
        let target = (base + jitter).clamp(h_end, h_start);
        let h = target.clamp(prev_h - 0.85 * dx, prev_h + 0.85 * dx);
        pts.push([x, h]);
        prev_h = h;
    }
    pts.push([0.0, h_start]);
    polygon_section(&pts)
}

struct WingSpec<'a> {
    len_x: f64,
    h_start: f64,
    h_end: f64,
    order: Order,
    shattered: bool,
    with_deck_ledgers: bool,
    with_conduit: bool,
    seed: u32,
    tag: &'a str,
}

/// Builds one full high-detail Gothic ruin wall wing along `+X` (`Y ∈ [0, WALL_T]`).
fn build_gothic_wing(cfg: &WingSpec<'_>) -> Solid {
    let n_bays = ((cfg.len_x - 16.0) / 34.0).round().clamp(2.0, 4.0) as usize;
    let bay_w = (cfg.len_x - 12.0) / n_bays as f64;
    let max_h = cfg.h_start.max(cfg.h_end) + 8.0;

    let silhouette = build_wall_silhouette(
        cfg.len_x,
        cfg.h_start,
        cfg.h_end,
        cfg.order,
        cfg.shattered,
        cfg.seed,
    );
    let mut core_wall = build_ashlar_wall_core(cfg.len_x, max_h, &silhouette, cfg.tag);

    // Collect exterior pier/pipe X centers so vertical mortar joints never graze a
    // buttress or conduit edge (which could otherwise leave a tiny sealed sliver).
    let mut blocked_x = Vec::new();
    for i in 1..=n_bays {
        let bx = 6.0 + i as f64 * bay_w;
        if bx <= cfg.len_x - 6.0 {
            blocked_x.push(bx);
        }
    }
    let conduit_x = if cfg.with_conduit && n_bays >= 2 {
        let px = 6.0 + bay_w + 6.2;
        blocked_x.push(px);
        Some(px)
    } else {
        None
    };

    // Carve staggered running-bond vertical mortar joints directly on the bare ashlar
    // core BEFORE unioning buttresses, hoods, and cornices so exterior trim fills over
    // any covered joint instead of entombing sealed internal air pockets!
    // Each joint spans exact course height from horizontal V-groove apex to apex with
    // depth 0.48 mm (< 0.55 mm horizontal groove depth) so the 41.6° horizontal groove
    // caps every vertical joint cleanly with zero flat 90° ceilings!
    let joint_v = polygon_section(&[[-0.42, -0.3], [0.42, -0.3], [0.0, 0.48]]);
    let n_courses = ((cfg.h_start.max(cfg.h_end)) / COURSE_H).floor() as usize;
    let mut joint_cuts = Vec::new();
    for c in 1..n_courses {
        let z0 = c as f64 * COURSE_H;
        let z_len = COURSE_H;
        let stagger = if c % 2 == 0 { 0.0 } else { 7.0 };
        let mut jx = 12.0 + stagger;
        while jx < cfg.len_x - 10.0 {
            let near_trim = blocked_x.iter().any(|&bx| (jx - bx).abs() < 4.5);
            let lh = roofline_height_at(jx, cfg.len_x, cfg.h_start, cfg.h_end, cfg.shattered);
            if !near_trim && z0 + z_len + 2.5 < lh {
                let joint = extrude_void(&joint_v, z_len.mm())
                    .translate(jx.mm(), 0.mm(), z0.mm())
                    .named("ashlar_vertical_joint");
                joint_cuts.push(joint);
            }
            jx += 14.0;
        }
    }
    if !joint_cuts.is_empty() {
        core_wall = core_wall.subtract_all(&joint_cuts);
    }

    let mut additions = vec![core_wall];

    // Stepped 45°-chamfered stone base plinth seated flat on Z=0 along both faces.
    let plinth_yz = polygon_section(&[
        [-1.3, 0.0],
        [WALL_T + 1.3, 0.0],
        [WALL_T + 1.3, 3.2],
        [WALL_T, 4.6],
        [0.0, 4.6],
        [-1.3, 3.2],
    ]);
    let plinth = extrude(&plinth_yz, cfg.len_x.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .named(format!("{}_plinth", cfg.tag));
    additions.push(plinth);

    // Profiled Gothic stringcourse cornice + dentils/diamonds along mid-story belt.
    // Clamp length strictly to where the spalled/intact wall clears Z >= 60 mm so
    // the cornice never overhangs a shattered dip in the roofline.
    if cfg.h_start > 60.0 {
        let mut cornice_len = 0.0;
        let step = 2.0;
        let mut sx = 1.0;
        while sx < cfg.len_x - 2.0 {
            let lh = roofline_height_at(sx, cfg.len_x, cfg.h_start, cfg.h_end, cfg.shattered);
            if lh < 60.0 {
                break;
            }
            cornice_len = sx - 1.0;
            sx += step;
        }
        if cornice_len >= 18.0 {
            additions.push(gothic_cornice(cornice_len, cfg.order, 1.0));
        }
    }

    // Interior 45°-sloped corbel ledger beam supporting the detachable 2nd-story floor deck.
    if cfg.with_deck_ledgers && cfg.h_start > FLOOR_Z + 12.0 {
        let ledger_len = (cfg.len_x * 0.65).min(cfg.len_x - 18.0);
        let reach = 3.8;
        let corbel_sec = polygon_section(&[
            [WALL_T - 0.8, FLOOR_Z - reach - 2.6],
            [WALL_T + reach, FLOOR_Z - 1.4],
            [WALL_T + reach, FLOOR_Z],
            [WALL_T - 0.8, FLOOR_Z],
        ]);
        let ledger = extrude(&corbel_sec, ledger_len.mm())
            .rotate(90.deg(), 0.deg(), 90.deg())
            .translate(10.mm(), 0.mm(), 0.mm())
            .named(format!("{}_deck_ledger", cfg.tag));
        additions.push(ledger);
    }

    // Exterior multi-tier Gothic buttresses between bays.
    for i in 1..=n_bays {
        let bx = 6.0 + i as f64 * bay_w;
        if bx > cfg.len_x - 6.0 {
            continue;
        }
        let local_h =
            roofline_height_at(bx, cfg.len_x, cfg.h_start, cfg.h_end, cfg.shattered) - 2.0;
        let b = exterior_buttress(local_h.max(26.0), cfg.order, !cfg.shattered).translate(
            bx.mm(),
            0.mm(),
            0.mm(),
        );
        additions.push(b);
    }

    // Optional flanged Mechanicus conduit pipe mounted neatly beside bay 1 pier.
    if let Some(px) = conduit_x {
        let ph = (roofline_height_at(px, cfg.len_x, cfg.h_start, cfg.h_end, cfg.shattered) - 10.0)
            .min(82.0);
        if ph > 36.0 {
            let pipe = conduit_pipe(ph).translate(px.mm(), (-0.8).mm(), 0.mm());
            additions.push(pipe);
        }
    }

    // Crenellated fortress battlements with chamfered capstones on intact Bastion walls.
    if cfg.order == Order::Bastion && !cfg.shattered {
        let merlon_w = 10.8;
        let merlon_t = WALL_T - 1.2; // inset cleanly inside ashlar V-grooves
        let merlon_h = 6.8;
        let pitch = 18.5;
        let count = ((cfg.len_x - 16.0) / pitch).floor() as usize;
        for i in 0..count {
            let mx = 12.0 + i as f64 * pitch;
            let z_top = roofline_height_at(
                mx - 0.5 * merlon_w,
                cfg.len_x,
                cfg.h_start,
                cfg.h_end,
                false,
            ) + merlon_h;
            let z_bot = roofline_height_at(
                mx + 0.5 * merlon_w,
                cfg.len_x,
                cfg.h_start,
                cfg.h_end,
                false,
            ) - 3.0;
            let mh = (z_top - z_bot).max(2.0);
            let merlon = cuboid(merlon_w.mm(), merlon_t.mm(), mh.mm())
                .translate(mx.mm(), (0.5 * WALL_T).mm(), (z_bot + 0.5 * mh).mm())
                .named(format!("{}_merlon", cfg.tag));
            let cap = chamfered_cuboid(
                (merlon_w + 1.2).mm(),
                (merlon_t + 1.2).mm(),
                2.2.mm(),
                0.7.mm(),
            )
            .translate(mx.mm(), (0.5 * WALL_T).mm(), (z_top + 0.9).mm())
            .named(format!("{}_merlon_cap", cfg.tag));
            additions.push(merlon);
            additions.push(cap);
        }
    }

    // Multi-boulder angled rubble clusters along exterior foot (clamped strictly inside <= 7.8 mm
    // exterior reach using rotated extent so `within_footprint(..., 12.7.mm())` always passes!).
    if cfg.shattered {
        for cluster in 0..3 {
            let cx = 22.0 + cluster as f64 * ((cfg.len_x - 40.0) / 2.2);
            for b in 0..4 {
                let s = cfg.seed + cluster as u32 * 19 + b as u32 * 7;
                let bx = cx + (hash01(1.3, s) - 0.5) * 14.0;
                let bw = 4.6 + hash01(2.7, s) * 4.4;
                let bd = 3.8 + hash01(4.1, s) * 3.0;
                let bh = 3.6 + hash01(6.3, s) * 5.8;
                let yaw = (hash01(8.9, s) - 0.5) * 50.0;
                let rot_rad = yaw.to_radians();
                let reach_y = 0.5 * (bw * rot_rad.sin().abs() + bd * rot_rad.cos().abs());
                // Clamp center so rotated boulder never pokes beyond Y = -7.6 mm!
                let by = -(1.4 + hash01(11.1, s) * (6.0 - reach_y).max(0.5));
                let boulder = extrude_options(
                    &rect_section(bw.mm(), bd.mm()),
                    bh.mm(),
                    1,
                    Angle::ZERO,
                    [0.52, 0.52],
                )
                .rotate(0.deg(), 0.deg(), yaw.deg())
                .translate(bx.mm(), by.mm(), 0.mm())
                .named(format!("{}_rubble", cfg.tag));
                additions.push(boulder);
            }
        }
    }

    // Ornate Gothic window tracery cutouts + projecting sills & gable hood moldings.
    let mut cutouts = Vec::new();
    for i in 0..n_bays {
        let cx = 6.0 + (i as f64 + 0.5) * bay_w;
        let h_left = roofline_height_at(
            cx - bay_w * 0.36,
            cfg.len_x,
            cfg.h_start,
            cfg.h_end,
            cfg.shattered,
        );
        let h_right = roofline_height_at(
            cx + bay_w * 0.36,
            cfg.len_x,
            cfg.h_start,
            cfg.h_end,
            cfg.shattered,
        );
        let local_h = h_left.min(h_right);
        let win_w = (bay_w * 0.54).clamp(13.5, 19.0);
        let compact = win_w < 15.0;

        // Ground-floor bay: Sanctum Blast Door on Bastion bay 0, ornate tracery on all others!
        let g_spring = 15.0;
        let g_point = win_w * 0.72;
        let g_sill = 10.5;
        if local_h > g_sill + g_spring + g_point + 7.5 {
            if cfg.order == Order::Bastion && i == 0 && !cfg.shattered {
                let door = gothic_blast_door_2d(win_w, g_spring + 3.0, g_point);
                let cut = extrude_void(&door, (WALL_T + 8.0).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(cx.mm(), (WALL_T + 4.0).mm(), 4.2.mm())
                    .named(format!("{}_blast_door", cfg.tag));
                cutouts.push(cut);
            } else {
                let tracery = gothic_tracery_2d(win_w, g_spring, g_point, cfg.order, compact);
                let cut = extrude_void(&tracery, (WALL_T + 8.0).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(cx.mm(), (WALL_T + 4.0).mm(), g_sill.mm())
                    .named(format!("{}_ground_tracery", cfg.tag));
                cutouts.push(cut);

                if let Some(trim) =
                    gothic_bay_trim(cx, win_w, g_spring, g_point, g_sill, cfg.order, local_h)
                {
                    additions.push(trim);
                }
            }
        }

        // Upper-story Gothic gallery tracery window + molded sill & gable hood.
        let u_sill = 62.0;
        let u_spring = 16.5;
        if max_h > 100.0 && local_h > u_sill + u_spring + g_point + 9.0 {
            let tracery = gothic_tracery_2d(win_w, u_spring, g_point, cfg.order, compact);
            let cut = extrude_void(&tracery, (WALL_T + 8.0).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(cx.mm(), (WALL_T + 4.0).mm(), u_sill.mm())
                .named(format!("{}_upper_tracery", cfg.tag));
            cutouts.push(cut);

            if let Some(trim) =
                gothic_bay_trim(cx, win_w, u_spring, g_point, u_sill, cfg.order, local_h)
            {
                additions.push(trim);
            }
        }
    }

    let solid_wall = Solid::union_all(&additions).named(format!("{}_solid", cfg.tag));
    solid_wall.subtract_all(&cutouts).named(cfg.tag)
}

/// Builds the architectural corner tower:
/// - `Order::Cathedral`: Multi-tiered octagonal Gothic belfry turret with flared plinth,
///   mid-story molded collar, and soaring 45° pointed octagonal Gothic spire pinnacle!
/// - `Order::Bastion`: Heavy chamfered square fortress watchtower with flared plinth,
///   mid-story machicolation belt, and crenellated crown parapet!
fn build_corner_tower(h: f64, order: Order, shattered: bool) -> Solid {
    let cx = 0.5 * WALL_T;
    let cy = 0.5 * WALL_T;
    let mut parts = Vec::new();

    if order == Order::Cathedral {
        let r0 = 8.4;
        let r_plinth = 9.8;
        let r1 = 6.8;
        let mid_z = (h * 0.48).min(50.0);

        // Flared octagonal plinth seated flat on Z=0.
        parts.push(cylinder_segments(r_plinth.mm(), 4.2.mm(), 8).align(Align::Bottom, Bed::z0()));
        parts.push(Solid::hull(&[
            cylinder_segments(r_plinth.mm(), 0.4.mm(), 8).translate(0.mm(), 0.mm(), 4.0.mm()),
            cylinder_segments(r0.mm(), 0.4.mm(), 8).translate(0.mm(), 0.mm(), 6.2.mm()),
        ]));

        // Lower octagonal shaft.
        parts.push(
            cylinder_segments(r0.mm(), (mid_z - 3.5).mm(), 8)
                .align(Align::Bottom, 3.5.mm())
                .named("belfry_lower"),
        );

        // Flared mid-story Gothic belfry collar molding.
        parts.push(Solid::hull(&[
            cylinder_segments(r0.mm(), 0.4.mm(), 8).translate(0.mm(), 0.mm(), (mid_z - 2.6).mm()),
            cylinder_segments((r0 + 1.2).mm(), 2.2.mm(), 8).translate(0.mm(), 0.mm(), mid_z.mm()),
            cylinder_segments(r1.mm(), 0.4.mm(), 8).translate(0.mm(), 0.mm(), (mid_z + 4.4).mm()),
        ]));

        let shaft_top = if !shattered && h > 90.0 { h - 6.0 } else { h };
        if shaft_top > mid_z + 4.0 {
            parts.push(
                cylinder_segments(r1.mm(), (shaft_top - (mid_z + 3.8)).mm(), 8)
                    .align(Align::Bottom, (mid_z + 3.8).mm())
                    .named("belfry_upper"),
            );
        }

        // Soaring 45° pointed octagonal Gothic belfry spire pinnacle crowning intact ruins!
        if !shattered && h > 90.0 {
            let spire = Solid::hull(&[
                cylinder_segments(r1.mm(), 0.4.mm(), 8).translate(
                    0.mm(),
                    0.mm(),
                    (shaft_top - 2.0).mm(),
                ),
                cylinder_segments((r1 + 1.1).mm(), 2.0.mm(), 8).translate(
                    0.mm(),
                    0.mm(),
                    shaft_top.mm(),
                ),
                cylinder_segments(1.3.mm(), 0.4.mm(), 8).translate(0.mm(), 0.mm(), (h + 12.0).mm()),
            ])
            .named("belfry_spire");
            parts.push(spire);
        }
    } else {
        // Chamfered Square Fortress Watchtower (Bastion).
        let oct_sq = |side: f64, ch: f64| -> CrossSection {
            let hs = 0.5 * side;
            let c = ch.min(hs - 0.5);
            polygon_section(&[
                [-hs + c, -hs],
                [hs - c, -hs],
                [hs, -hs + c],
                [hs, hs - c],
                [hs - c, hs],
                [-hs + c, hs],
                [-hs, hs - c],
                [-hs, -hs + c],
            ])
        };
        let s_plinth = oct_sq(18.6, 3.2);
        let s_lower = oct_sq(16.4, 2.8);
        let s_belt = oct_sq(18.2, 3.0);
        let s_upper = oct_sq(14.8, 2.4);
        let mid_z = (h * 0.48).min(50.0);

        parts.push(extrude(&s_plinth, 4.2.mm()));
        parts.push(Solid::hull(&[
            slice_solid(&s_plinth, 3.8, 0.4),
            slice_solid(&s_lower, 6.2, 0.4),
        ]));
        parts.push(
            extrude(&s_lower, (mid_z - 3.6).mm())
                .translate(0.mm(), 0.mm(), 3.6.mm())
                .named("watchtower_lower"),
        );
        parts.push(Solid::hull(&[
            slice_solid(&s_lower, mid_z - 2.8, 0.4),
            slice_solid(&s_belt, mid_z - 0.4, 2.4),
            slice_solid(&s_upper, mid_z + 4.4, 0.4),
        ]));
        let top_h = h + if shattered { 2.0 } else { 6.0 };
        parts.push(
            extrude(&s_upper, (top_h - (mid_z + 3.8)).mm())
                .translate(0.mm(), 0.mm(), (mid_z + 3.8).mm())
                .named("watchtower_upper"),
        );
        if !shattered {
            // Flared 45° watchtower machicolation crown + 4 corner merlons.
            let s_crown = oct_sq(16.8, 2.8);
            parts.push(Solid::hull(&[
                slice_solid(&s_upper, top_h - 3.0, 0.4),
                slice_solid(&s_crown, top_h - 0.8, 2.2),
            ]));
            for sx in [-3.8, 3.8] {
                for sy in [-3.8, 3.8] {
                    parts.push(cuboid(4.2.mm(), 4.2.mm(), 5.2.mm()).translate(
                        sx.mm(),
                        sy.mm(),
                        (top_h + 3.2).mm(),
                    ));
                }
            }
        }
    }

    Solid::union_all(&parts)
        .translate(cx.mm(), cy.mm(), 0.mm())
        .named("corner_tower")
}

/// Builds a detailed fractured 2nd-story floor deck with:
/// - Jagged multi-segment broken courtyard edge
/// - Engraved 25.4 mm (1") flagstone tile V-grooves + diagonal diamond paver inlays
/// - Stepped courtyard stone curb along exposed edge
/// - Protruding exposed steel I-beam girder stubs seated flat on `Z = 0`
fn build_detailed_floor_deck(arm_a: f64, arm_b: f64, angle_deg: f64, shattered: bool) -> Solid {
    let ang = angle_deg.to_radians();
    let cos_a = ang.cos();
    let sin_a = ang.sin();
    let inset = WALL_T + 0.6;

    // Jagged fractured courtyard slab polygon.
    let p0 = [inset, inset];
    let p1 = [arm_a, inset];
    let p2 = [arm_a, inset + 22.0];
    let p3 = [arm_a - 14.0, inset + 29.0];
    let p4 = [
        inset + 34.0 + arm_b * 0.30 * cos_a,
        inset + 34.0 + arm_b * 0.30 * sin_a,
    ];
    let p5 = [
        inset + 22.0 + arm_b * 0.56 * cos_a,
        inset + 22.0 + arm_b * 0.56 * sin_a,
    ];
    let p6 = [inset + arm_b * cos_a, inset + arm_b * sin_a];
    let slab_sec = polygon_section(&[p0, p1, p2, p3, p4, p5, p6]);
    let slab = extrude(&slab_sec, FLOOR_T.mm()).named("deck_slab");

    // Engraved 25.4 mm (1") flagstone paver V-grooves + diagonal diamond inlays on top surface.
    let mut groove_cuts = Vec::new();
    let groove_prof_x =
        polygon_section(&[[-0.45, 0.4], [0.45, 0.4], [0.22, -0.52], [-0.22, -0.52]]);
    let mut gx = -40.0;
    while gx <= arm_a + 10.0 {
        let g = extrude_void(&groove_prof_x, 150.mm())
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(gx.mm(), 130.mm(), FLOOR_T.mm());
        groove_cuts.push(g);
        gx += 25.4;
    }
    let groove_prof_y =
        polygon_section(&[[-0.45, 0.4], [0.45, 0.4], [0.22, -0.48], [-0.22, -0.48]]);
    let mut gy = 0.0;
    while gy <= arm_b + 20.0 {
        let g = extrude_void(&groove_prof_y, 180.mm())
            .rotate(90.deg(), 0.deg(), 90.deg())
            .translate((-50.0).mm(), gy.mm(), FLOOR_T.mm());
        groove_cuts.push(g);
        gy += 25.4;
    }
    // Diamond paver accents inside select flagstones.
    for ix in 0..3 {
        for iy in 0..3 {
            let tx = inset + 12.7 + ix as f64 * 25.4;
            let ty = inset + 12.7 + iy as f64 * 25.4;
            let outer_d = diamond_section(14.0.mm(), 14.0.mm());
            let inner_d = diamond_section(12.2.mm(), 12.2.mm());
            let ring =
                translate_section(&section_difference(&outer_d, &[inner_d]), tx.mm(), ty.mm());
            groove_cuts.push(extrude_void(&ring, 0.6.mm()).translate(
                0.mm(),
                0.mm(),
                (FLOOR_T - 0.34).mm(),
            ));
        }
    }

    let engraved_slab = slab.subtract_all(&groove_cuts);

    let mut deck_parts = vec![engraved_slab];

    // Stepped stone courtyard curb along exposed outer edge (clipped cleanly clear of walls!).
    let curb_ring = section_difference(
        &section_offset(&slab_sec, (-0.3).mm()),
        &[section_offset(&slab_sec, (-3.1).mm())],
    );
    let wall_a_keep = translate_section(
        &rect_section(220.mm(), (inset + 14.0).mm()),
        60.mm(),
        (0.5 * (inset + 14.0) - 4.0).mm(),
    );
    let wall_b_keep = rotate_section(
        &translate_section(
            &rect_section(220.mm(), (inset + 14.0).mm()),
            60.mm(),
            (0.5 * (inset + 14.0) - 4.0).mm(),
        ),
        (angle_deg - 90.0).deg(),
    );
    let curb_sec = section_difference(&curb_ring, &[wall_a_keep, wall_b_keep]);
    if !curb_sec.is_empty() {
        let curb_h = if shattered { 2.0 } else { 2.8 };
        deck_parts.push(
            extrude(&curb_sec, (curb_h + 0.8).mm())
                .translate(0.mm(), 0.mm(), (FLOOR_T - 0.8).mm())
                .named("deck_curb"),
        );
    }

    // Protruding exposed steel I-beam girder stubs sticking out from fractured edge
    // (lying flat on Z=0 during flat-pack print -> 100% support-free!).
    let girder_yz = polygon_section(&[
        [-1.5, 0.0],
        [1.5, 0.0],
        [1.5, 0.8],
        [0.55, 0.8],
        [0.55, 2.3],
        [1.5, 3.2],
        [1.5, FLOOR_T - 0.2],
        [-1.5, FLOOR_T - 0.2],
        [-1.5, 3.2],
        [-0.55, 2.3],
        [-0.55, 0.8],
        [-1.5, 0.8],
    ]);
    let stub_positions = [
        (0.5 * (p2[0] + p3[0]), 0.5 * (p2[1] + p3[1]), 45.0),
        (0.5 * (p3[0] + p4[0]), 0.5 * (p3[1] + p4[1]), 55.0),
        (0.5 * (p4[0] + p5[0]), 0.5 * (p4[1] + p5[1]), 35.0),
    ];
    for (sx, sy, rot) in stub_positions {
        let stub = extrude(&girder_yz, 10.5.mm())
            .rotate(90.deg(), 0.deg(), 90.deg())
            .translate((-5.5).mm(), 0.mm(), 0.mm())
            .rotate(0.deg(), 0.deg(), rot.deg())
            .translate(sx.mm(), sy.mm(), 0.mm())
            .named("exposed_girder_stub");
        deck_parts.push(stub);
    }

    Solid::union_all(&deck_parts).named("detachable_floor_deck")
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
                if shattered { 48.0 } else { 104.0 },
                if shattered { 42.0 } else { 88.0 },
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
                if shattered { 46.0 } else { 96.0 },
                if shattered { 42.0 } else { 86.0 },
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
                62.0,
                90.0,
                if shattered { 74.0 } else { 88.0 },
                if shattered { 34.0 } else { 64.0 },
                if shattered { 32.0 } else { 56.0 },
                // Official 6" x 4" (152.4 x 101.6 mm) rectangle
                vec![[0.0, 0.0], [152.4, 0.0], [152.4, 101.6], [0.0, 101.6]],
                [25.0, 24.5],
                0.0,
            ),
        };

        let has_deck = arch != Archetype::MediumCorner;

        // Wing A lies along +X with exterior face at Y=0, wall spanning Y in [0, WALL_T].
        let wing_a = build_gothic_wing(&WingSpec {
            len_x: len_a,
            h_start: h_corner,
            h_end: h_end_a,
            order,
            shattered,
            with_deck_ledgers: has_deck,
            with_conduit: order == Order::Bastion || !shattered,
            seed: 42 + arch_idx as u32 * 13,
            tag: "wing_a",
        });

        // Wing B mirrors across Y=0 then rotates by `angle_deg` so both wings share
        // the exact [0, WALL_T]^2 corner with exterior buttresses facing outward!
        let wing_b = build_gothic_wing(&WingSpec {
            len_x: len_b,
            h_start: h_corner,
            h_end: h_end_b,
            order,
            shattered,
            with_deck_ledgers: has_deck,
            with_conduit: false,
            seed: 137 + arch_idx as u32 * 17,
            tag: "wing_b",
        })
        .mirror([0.0, 1.0, 0.0])
        .rotate(0.deg(), 0.deg(), angle_deg.deg());

        let corner_tower = build_corner_tower(h_corner, order, shattered);

        let ruin = Solid::union_all(&[wing_a, wing_b, corner_tower])
            .align(Align::Bottom, Bed::z0())
            .named("gothic_ruin");

        let asm_xform = RigidTransform::from_parts(
            [asm_origin[0].mm(), asm_origin[1].mm(), 0.mm()],
            [0.deg(), 0.deg(), asm_rot.deg()],
        );

        let mut asm = Assembly::new().add_solid(ruin, asm_xform);

        if has_deck {
            let deck = build_detailed_floor_deck(len_a * 0.60, len_b * 0.58, angle_deg, shattered);
            let deck_asm_xform = RigidTransform::from_parts(
                [asm_origin[0].mm(), asm_origin[1].mm(), (FLOOR_Z + 0.1).mm()],
                [0.deg(), 0.deg(), asm_rot.deg()],
            );
            asm = asm.add_solid(deck, deck_asm_xform);

            // Flat-pack nesting on Plate: ruin + fractured deck side-by-side on Z=0
            // inside a 220x220 mm bed with >= 3.0 mm clearance!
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
    if !dst.passed {
        for a in 0..3 {
            for o in 0..2 {
                for s in 0..2 {
                    let sample = with_printer(printer.clone(), || {
                        BuildOutput::eval(vec![a, o, s], build_warhammer_terrain)
                    });
                    let rep = verify_build(&sample, &printer);
                    if !rep.passed {
                        eprintln!("  STATE [{a}, {o}, {s}] FAILED:");
                        for out in &rep.outcomes {
                            if out.is_fail() {
                                eprintln!(
                                    "    FAIL {}: {} culprits={:?} region={:?}",
                                    out.check_name, out.message, out.culprit_spans, out.region
                                );
                            }
                        }
                    }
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
        // High-resolution 1024x1024 4-view sheet so Gothic tracery, ashlar courses,
        // and deck flagstone grooves render crisply!
        render_sheet(&sample, None, None, 1024, &doc_png).expect("sheet render should succeed");
    }

    // Also render dedicated 960x960 hero isometric close-ups of both the Cathedral L-Ruin
    // and the Angled Bastion, plus export a Paranoid-validated 3MF!
    let bastion = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![1, 1, 0], build_warhammer_terrain)
    });
    let hero_bastion_png = docs_dir.join("warhammer_terrain_hero_bastion_iso.png");
    render_single(&bastion, None, ViewKind::Iso, None, 960, &hero_bastion_png)
        .expect("hero bastion iso render should succeed");

    let sample = with_printer(printer, || {
        BuildOutput::eval(vec![0, 0, 0], build_warhammer_terrain)
    });
    let hero_png = docs_dir.join("warhammer_terrain_hero_cathedral_iso.png");
    let cut_png = out_dir.join("warhammer_terrain_cutaway.png");
    let threemf = out_dir.join("warhammer_terrain_large_L.3mf");
    render_single(&sample, None, ViewKind::Iso, None, 960, &hero_png)
        .expect("hero iso render should succeed");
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
        "wrote {}, {}, and {} ({} bytes, {} tris)",
        hero_png.display(),
        cut_png.display(),
        threemf.display(),
        exp.bytes,
        exp.triangle_count
    );
}
