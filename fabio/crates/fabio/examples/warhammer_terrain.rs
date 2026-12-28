//! Warhammer 40,000 (11th Edition) Procedural Gothic Ruin Terrain in `fabio`.
//!
//! Full 11th Edition Event Companion rules compliance + high-detail Gothic architecture:
//! - **All 5 official 11th Edition footprint archetypes:**
//!   1. `LargeL` (`11.5" × 7"` / `292.1 × 177.8 mm`) — two-story L-ruin + slide-in locking upper deck
//!   2. `AngledCenter` (`11.5" × 8"` / `292.1 × 203.2 mm` wedge) — 120° two-story ruin + locking deck
//!   3. `MediumCorner` (`6" × 4"` / `152.4 × 101.6 mm`) — medium single-piece corner ruin
//!   4. `LongWallStrip` (`10" × 2.5"` / `254.0 × 63.5 mm`) — linear Gothic nave / twin-tower gatehouse
//!   5. `ShortLightBarricade` (`6" × 2"` / `152.4 × 50.8 mm`) — low Light terrain (`<= 46 mm < 2"`)
//! - **11th Edition Core Rules dimensions:**
//!   - `FLOOR_Z = 82.0 mm` (`> 76.2 mm` / `3"`) triggers **Plunging Fire** (`+1 BS`) and clears tall ground models.
//!   - `DECK_DEPTH = 65.0 mm` comfortably supports 32/40/50 mm miniature bases on the upper level.
//!   - `BREACH_MAX_H = 44.0 mm` (`< 50.8 mm` / `2"`) vehicle-crossable breaches & Light barricade.
//!   - `EDGE_MARGIN_MM = 12.7 mm` (`0.5"`) clearance inside every official Event Companion footprint.
//!   - `solid_ground` toggle for 11th Edition `Solid` LoS (`<= 3"` ground openings) via deep recessed
//!     blind Gothic tracery vs. open Gothic lancet windows.
//! - **Ornate Gothic Architecture (100% support-free `<= 45°` FDM):**
//!   - `6.5 mm` ashlar horizontal V-grooves on both faces + running-bond vertical mortar joints +
//!     proud weathered stone block relief on solid spandrel bands.
//!   - Full-scale 28mm Gothic window tracery (twin/triple pointed lancets, 38.6° chevron transoms,
//!     X-spoked diamond oculi), sloped sills + pointed gable hood moldings, armored X-braced blast doors.
//!   - Multi-tier 5-sided chamfered exterior buttresses with finials, profiled stringcourse cornices,
//!     flat-backed D-profile flanged Mechanicus conduit pipes, spired octagonal belfry & machicolated
//!     watchtower corners.
//!   - Interior Gothic pilaster ribs, tiered 39.5° corbel brackets, continuous 39.5° deck ledger,
//!     slide-in locking pockets & anti-tip deck tabs (`0.35 mm` tolerance), and pier-mounted riveted
//!     steel access ladder with 40° trapezoidal rungs.
//!   - Fractured 2nd-story flat-pack deck with jagged courtyard edge, 25.4 mm flagstone V-grooves +
//!     diamond paver inlays, 3.2 mm stepped curb, and protruding steel I-beam girder stubs.
//!   - Correlated multi-boulder angled rubble clusters + fallen octagonal column drums.
//!
//! Run with:
//! `cargo run --release --locked --package fabio --example warhammer_terrain`

use fabio::export::{ValidationLevel, export_3mf, run_slicer_check, validate_3mf_archive};
use fabio::physics::{BlastConfig, blast_and_settle};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::{
    CutPlane, ViewKind, render_assembly_sheet, render_assembly_single, render_sheet, render_single,
};
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;
use std::time::Instant;

// ---------------------------------------------------------------------------
// 11th Edition Warhammer 40,000 Rules Constants (mm)
// ---------------------------------------------------------------------------

const WALL_T: f64 = 7.2; // Structural masonry wall thickness
const FLOOR_Z: f64 = 82.0; // > 76.2 mm (3") triggers 11th Ed Plunging Fire & clears tall minis
const FLOOR_T: f64 = 4.6; // Slide-in upper deck thickness
const DECK_DEPTH: f64 = 65.0; // Unobstructed upper deck depth (fits 32/40/50 mm bases)
const CURB_H: f64 = 3.2; // Low exposed-edge curb (clears overhanging cloaks/weapons)
const BREACH_MAX_H: f64 = 44.0; // Strictly < 50.8 mm (2") so Vehicles/Monsters cross freely
const EDGE_MARGIN_MM: f64 = 12.7; // 0.5" minimum clearance inside official 11th Ed footprints
const COURSE_H: f64 = 6.5; // Primary ashlar stone course height
const LEDGE_W: f64 = 10.0; // Continuous 39.5° interior deck ledger reach
const TAB_W: f64 = 14.0; // Anti-tip deck locking tab width
const TAB_DEPTH: f64 = 3.0; // Locking tab embed depth into wall pocket
const FIT_TOL: f64 = 0.35; // Print-in-place / slide-in deck clearance tolerance

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Archetype {
    LargeL,
    AngledCenter,
    MediumCorner,
    LongWallStrip,
    ShortLightBarricade,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Order {
    Cathedral,
    Bastion,
}

/// Deterministic `[0, 1)` hash for organic rubble, spalled rooflines, and stone relief.
fn hash01(x: f64, seed: u32) -> f64 {
    let k = (x * 137.0).round() as i64 + (seed as i64) * 7919;
    let mut h = (k as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^= h >> 30;
    h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h ^= h >> 27;
    h = h.wrapping_mul(0x94D0_49BB_1331_11EB);
    h ^= h >> 31;
    ((h >> 11) as f64) / ((1u64 << 53) as f64)
}

/// Thin horizontal slice solid for `Solid::hull` lofting (45° drip caps, spires, corbels).
fn slice_solid(sec: &CrossSection, z: f64, dz: f64) -> Solid {
    extrude(sec, dz.mm()).translate(0.mm(), 0.mm(), z.mm())
}

// ---------------------------------------------------------------------------
// 1. Exterior Multi-Tier Chamfered Gothic Buttress
// ---------------------------------------------------------------------------

fn buttress_section_2d(w: f64, d: f64, ch: f64) -> CrossSection {
    let hw = 0.5 * w;
    let c = ch.min(hw * 0.65).min(d * 0.65);
    polygon_section(&[
        [-hw, 1.6],
        [hw, 1.6],
        [hw, -(d - c)],
        [hw - c, -d],
        [-(hw - c), -d],
        [-hw, -(d - c)],
    ])
}

/// Multi-tier 5-sided chamfered Gothic buttress pier with flared ground plinth,
/// diamond oculus plaque, 45° drip weathering cap, stepped upper shaft, and pointed spire finial.
fn exterior_buttress(height: f64, order: Order, with_finial: bool) -> Solid {
    let (w, d) = match order {
        Order::Cathedral => (9.8, 7.2),
        Order::Bastion => (11.2, 8.2),
    };
    let mid_z = (height * 0.54).clamp(28.0, FLOOR_Z - 6.0);
    let s_plinth = buttress_section_2d(w + 2.2, d + 1.8, 2.2);
    let s_lower = buttress_section_2d(w, d, 1.8);
    let s_upper = buttress_section_2d(w * 0.78, d * 0.72, 1.4);

    let mut parts = Vec::new();

    // Flared base plinth + 45° water-table slope into lower shaft.
    parts.push(extrude(&s_plinth, 4.4.mm()).named("buttress_plinth"));
    parts.push(
        Solid::hull(&[
            slice_solid(&s_plinth, 4.0, 0.4),
            slice_solid(&s_lower, 6.6, 0.4),
        ])
        .named("buttress_plinth_bevel"),
    );

    // Lower pier shaft.
    let lower_h = (mid_z - 4.0).max(4.0);
    parts.push(
        extrude(&s_lower, lower_h.mm())
            .translate(0.mm(), 0.mm(), 4.0.mm())
            .named("buttress_lower"),
    );

    // 45° sloped drip weathering cap into stepped upper pier shaft.
    parts.push(
        Solid::hull(&[
            slice_solid(&s_lower, mid_z - 0.4, 0.4),
            slice_solid(&s_upper, mid_z + 3.2, 0.4),
        ])
        .named("buttress_drip_cap"),
    );

    if height > mid_z + 6.0 {
        let upper_h = height - (mid_z + 2.6);
        parts.push(
            extrude(&s_upper, upper_h.mm())
                .translate(0.mm(), 0.mm(), (mid_z + 2.6).mm())
                .named("buttress_upper"),
        );
        if with_finial {
            let s_tip = buttress_section_2d(1.4, 1.4, 0.35);
            let spire_h = match order {
                Order::Cathedral => 12.0,
                Order::Bastion => 7.5,
            };
            parts.push(
                Solid::hull(&[
                    slice_solid(&s_upper, height - 0.4, 0.4),
                    slice_solid(&s_tip, height + spire_h, 0.4),
                ])
                .named("buttress_finial"),
            );
        } else {
            // Jagged snapped-off stone fracture stump (asymmetric <= 40 deg sheared top).
            let s_snapped = translate_section(
                &buttress_section_2d(w * 0.42, d * 0.42, 0.7),
                (w * 0.14).mm(),
                0.mm(),
            );
            parts.push(
                Solid::hull(&[
                    slice_solid(&s_upper, height - 0.4, 0.4),
                    slice_solid(&s_snapped, height + 3.8, 0.4),
                ])
                .named("buttress_snapped_top"),
            );
        }
    }

    let raw = Solid::union_all(&parts);
    // Carve deep recessed pointed-arch Gothic lancet niches into the front face of both
    // the lower and upper buttress shafts (1.5 mm deep, steep >= 1.25*w lancet -> <= 44°)!
    let mut niches = Vec::new();
    if mid_z > 30.0 {
        let nw = (w * 0.40).clamp(3.6, 4.6);
        let n_pt = nw * 1.28;
        let n_sp = (mid_z - 16.0 - n_pt).clamp(12.0, 34.0);
        let niche = pointed_arch_section(nw.mm(), n_sp.mm(), n_pt.mm(), 6);
        niches.push(
            extrude_void(&niche, 3.0.mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(0.mm(), (-d + 1.5).mm(), 9.0.mm())
                .named("buttress_lower_niche"),
        );
    }
    if height > mid_z + 24.0 {
        let uw = w * 0.78;
        let ud = d * 0.72;
        let nw = (uw * 0.42).clamp(3.0, 3.8);
        let n_pt = nw * 1.28;
        let n_sp = (height - (mid_z + 10.0) - n_pt - 5.0).clamp(6.0, 22.0);
        let niche = pointed_arch_section(nw.mm(), n_sp.mm(), n_pt.mm(), 6);
        niches.push(
            extrude_void(&niche, 3.0.mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(0.mm(), (-ud + 1.4).mm(), (mid_z + 6.5).mm())
                .named("buttress_upper_niche"),
        );
    }
    if niches.is_empty() {
        raw.named("exterior_buttress")
    } else {
        raw.subtract_all(&niches).named("exterior_buttress")
    }
}

/// Low stubby buttress pier for `ShortLightBarricade` (`<= 44 mm` strictly under 2").
fn low_barricade_pier(height: f64, order: Order) -> Solid {
    let (w, d) = match order {
        Order::Cathedral => (8.8, 6.2),
        Order::Bastion => (10.2, 7.0),
    };
    let s_plinth = buttress_section_2d(w + 1.8, d + 1.4, 1.8);
    let s_body = buttress_section_2d(w, d, 1.5);
    let s_cap = buttress_section_2d(w * 0.65, d * 0.65, 1.0);
    let cap_h = 3.6;
    let body_h = (height - cap_h).max(12.0);
    Solid::union_all(&[
        extrude(&s_plinth, 3.8.mm()),
        Solid::hull(&[
            slice_solid(&s_plinth, 3.4, 0.4),
            slice_solid(&s_body, 5.6, 0.4),
        ]),
        extrude(&s_body, (body_h - 3.4).mm()).translate(0.mm(), 0.mm(), 3.4.mm()),
        Solid::hull(&[
            slice_solid(&s_body, body_h - 0.4, 0.4),
            slice_solid(&s_cap, body_h + cap_h, 0.4),
        ]),
    ])
    .named("barricade_pier")
}

// ---------------------------------------------------------------------------
// 2. Full-Scale 28mm Gothic Window Tracery, Blast Doors & Gable Hoods
// ---------------------------------------------------------------------------

/// Support-free 40.3° upward chevron transom bar (`atan(1 / 1.18) = 40.3° <= 45°`).
fn make_chevron_2d(w: f64, z_base: f64, thick: f64) -> CrossSection {
    let hw = 0.5 * w + 2.0;
    let rise = hw * 1.18;
    polygon_section(&[
        [-hw, z_base],
        [0.0, z_base + rise],
        [hw, z_base],
        [hw, z_base + thick],
        [0.0, z_base + rise + thick],
        [-hw, z_base + thick],
    ])
}

/// High-detail Gothic window tracery 2D cutout (`100%` support-free `<= 45°`):
/// - Cathedral: twin pointed lancets + mullion + 38.6° chevron transom + X-spoked diamond oculus.
/// - Bastion: triple pointed lancet slits + chevron transom + diamond oculus.
fn gothic_tracery_2d(
    w: f64,
    h_spring: f64,
    h_point: f64,
    order: Order,
    compact: bool,
) -> CrossSection {
    let total_h = h_spring + h_point;
    let n_lancets = match (order, compact) {
        (Order::Bastion, false) => 3usize,
        _ => 2usize,
    };
    let mullion = if n_lancets == 3 { 1.8 } else { 2.2 };
    let lw = (w - (n_lancets as f64 - 1.0) * mullion) / n_lancets as f64;
    // True steep Gothic lancet proportion (h_point >= 1.22 * lw -> apex overhang <= 44.3 deg!).
    let sh_pt = (lw * 1.22).max(6.8);
    let sub_spring = (h_spring * 0.78).max(10.0);

    let mut lancet_parts = Vec::with_capacity(n_lancets);
    for i in 0..n_lancets {
        let cx = -0.5 * w + 0.5 * lw + i as f64 * (lw + mullion);
        let arch = pointed_arch_section(lw.mm(), sub_spring.mm(), sh_pt.mm(), 8);
        lancet_parts.push(translate_section(&arch, cx.mm(), 0.mm()));
    }
    let mut lancets = section_union(&lancet_parts);

    // 38.6° upward chevron transom bracing across the lancet mullions.
    if sub_spring >= 13.0 {
        let brace = make_chevron_2d(w, sub_spring * 0.58 + 2.0, 2.8);
        lancets = section_difference(&lancets, &[brace]);
    }

    // Upper tympanum: Gothic diamond oculus with 45° X-spokes (zero hanging cusps!).
    let oc_bot = sub_spring + sh_pt + 2.2;
    let oc_top = total_h - 1.4;
    let oc_h = oc_top - oc_bot;
    if oc_h >= 7.0 {
        let oc_w = (w * 0.58).min(oc_h * 0.88);
        let oc_cy = oc_bot + 0.5 * oc_h;
        let rose = if oc_h >= 10.5 {
            let oculus = diamond_section(oc_w.mm(), oc_h.mm());
            let sa = rotate_section(&rect_section((oc_w * 1.4).mm(), 1.8.mm()), 45.deg());
            let sb = rotate_section(&rect_section((oc_w * 1.4).mm(), 1.8.mm()), (-45).deg());
            translate_section(&section_difference(&oculus, &[sa, sb]), 0.mm(), oc_cy.mm())
        } else {
            translate_section(&diamond_section(oc_w.mm(), oc_h.mm()), 0.mm(), oc_cy.mm())
        };
        return section_union(&[lancets, rose]);
    }
    lancets
}

/// Armored X-braced Imperial Sanctum Blast Door 2D cutout (`100%` support-free 45° X-braces).
fn gothic_blast_door_2d(w: f64, h_spring: f64, h_point: f64) -> CrossSection {
    let arch = pointed_arch_section((w * 0.94).mm(), h_spring.mm(), h_point.mm(), 8);
    let center_bar = translate_section(
        &rect_section(3.2.mm(), (h_spring + h_point + 4.0).mm()),
        0.mm(),
        (0.5 * (h_spring + h_point + 4.0)).mm(),
    );
    let cy = h_spring * 0.56;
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
    let medallion = translate_section(&diamond_section(6.2.mm(), 7.4.mm()), 0.mm(), cy.mm());
    section_difference(&arch, &[center_bar, brace_a, brace_b, medallion])
}

/// Half-barricaded blown-out Gothic breach fill: welded X-braced steel blast plate across
/// the lower doorway topped with tumbled, tilted ferrocrete rubble blocks (100% support-free!).
fn barricaded_breach_fill(cx: f64, w: f64, h_spring: f64, h_point: f64, seed: u32) -> Solid {
    let plate_h = 15.0;
    let plate_t = WALL_T - 1.6;
    let mut parts = Vec::new();

    // 1. Welded steel blast plate across the lower half of the blown-out Gothic portal.
    parts.push(
        cuboid((w + 1.2).mm(), plate_t.mm(), plate_h.mm()).translate(
            0.mm(),
            (0.5 * WALL_T).mm(),
            (4.4 + 0.5 * plate_h).mm(),
        ),
    );
    // Steep 48° diagonal steel X-bracing straps (overhang = 42° <= 45°!) on exterior face.
    for ang in [48.0_f64, -48.0] {
        parts.push(
            cuboid((w * 0.85).mm(), 1.4.mm(), 2.2.mm())
                .rotate(0.deg(), ang.deg(), 0.deg())
                .translate(0.mm(), 1.2.mm(), (4.4 + 0.5 * plate_h).mm()),
        );
    }
    // 2. Tumbled, crooked ferrocrete barricade blocks seated strictly inside plate_t!
    // Row 0 overlaps continuously across the blast plate; row 1 sits cleanly atop row 0.
    for row in 0..2 {
        let rz = 4.4 + plate_h - 1.4 + row as f64 * 3.6;
        let n_blk = 3 - row;
        for j in 0..n_blk {
            let s = seed + row as u32 * 19 + j as u32 * 7;
            let pitch = if row == 0 { 4.6 } else { 4.2 };
            let bx = (j as f64 - 0.5 * (n_blk as f64 - 1.0)) * pitch + (hash01(1.3, s) - 0.5) * 0.5;
            let bw = if row == 0 { 5.8 } else { 4.4 } + hash01(2.7, s) * 0.8;
            let bd = if row == 0 { 3.6 } else { 2.6 };
            let bh = 4.6 + hash01(5.3, s) * 1.0;
            let yaw = (hash01(7.1, s) - 0.5) * 8.0;
            parts.push(
                extrude_options(
                    &rect_section(bw.mm(), bd.mm()),
                    bh.mm(),
                    1,
                    Angle::ZERO,
                    [0.72, 0.72],
                )
                .rotate(0.deg(), 0.deg(), yaw.deg())
                .translate(bx.mm(), (0.5 * WALL_T).mm(), rz.mm()),
            );
        }
    }

    // Clip cleanly inside the Gothic doorway arch opening!
    let arch = pointed_arch_section((w + 1.0).mm(), (h_spring + 4.0).mm(), h_point.mm(), 8);
    let mask = extrude(&arch, (WALL_T + 2.0).mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(0.mm(), (WALL_T + 1.0).mm(), 4.4.mm());

    Solid::union_all(&parts)
        .intersect(mask)
        .translate(cx.mm(), 0.mm(), 0.mm())
        .named("barricaded_breach_fill")
}

/// Projecting 36°-sloped stone window sill + pointed Gothic gable hood molding with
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
    let apex_z = sill_z + h_spring + h_point + 6.4;
    if local_h < apex_z + 5.5 {
        return None;
    }

    let mut parts = Vec::new();

    // 1. Wide 36°-sloped self-supporting stone window sill (skip on ground-floor doorways!).
    if sill_z >= 6.0 {
        let sill_w = w + 8.4;
        let depth = 2.2;
        let drop = 3.1; // atan(2.2 / 3.1) = 35.4 deg <= 45 deg
        let sill_yz = polygon_section(&[
            [-depth, 0.0],
            [0.9, -drop],
            [1.4, -drop],
            [1.4, 1.9],
            [-depth + 0.25, 1.9],
            [-depth, 1.4],
        ]);
        let sill = extrude(&sill_yz, sill_w.mm())
            .rotate(90.deg(), 0.deg(), 90.deg())
            .translate((cx - 0.5 * sill_w).mm(), 0.mm(), (sill_z - 1.4).mm())
            .named("gothic_sill");
        parts.push(sill);
    }

    // 2. Projecting pointed Gothic gable / casemate hood molding around the window opening.
    let hood_out = 1.8;
    let hood_2d = if order == Order::Bastion {
        let bw = w + 5.8;
        let tot_h = h_spring + h_point + 3.4;
        let outer = polygon_section(&[
            [-0.5 * bw, 0.0],
            [0.5 * bw, 0.0],
            [0.5 * bw, tot_h - bw * 0.44],
            [0.0, tot_h + 4.4],
            [-0.5 * bw, tot_h - bw * 0.44],
        ]);
        let iw = w + 1.4;
        let inner = polygon_section(&[
            [-0.5 * iw, -1.0],
            [0.5 * iw, -1.0],
            [0.5 * iw, tot_h - iw * 0.44 - 1.0],
            [0.0, tot_h + 1.4],
            [-0.5 * iw, tot_h - iw * 0.44 - 1.0],
        ]);
        section_difference(&outer, &[inner])
    } else {
        let gw = w + 7.4;
        let g_base = h_spring + h_point * 0.30;
        let g_apex = h_spring + h_point + 6.6;
        let gable = polygon_section(&[
            [-0.5 * gw, 0.0],
            [0.5 * gw, 0.0],
            [0.5 * gw, g_base],
            [0.0, g_apex],
            [-0.5 * gw, g_base],
        ]);
        let iw = w + 1.4;
        let inner = polygon_section(&[
            [-0.5 * iw, -1.0],
            [0.5 * iw, -1.0],
            [0.5 * iw, g_base - 1.2],
            [0.0, h_spring + h_point + 2.4],
            [-0.5 * iw, g_base - 1.2],
        ]);
        section_difference(&gable, &[inner])
    };
    let hood = extrude(&hood_2d, (hood_out + 1.4).mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(cx.mm(), 1.4.mm(), sill_z.mm())
        .named("gothic_hood");
    parts.push(hood);

    // 3. Projecting diamond finial boss at the gable apex (Cathedral).
    if order == Order::Cathedral {
        let boss_2d = diamond_section(3.4.mm(), 5.6.mm());
        let boss = extrude(&boss_2d, (hood_out + 1.9).mm())
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(cx.mm(), 1.4.mm(), (sill_z + h_spring + h_point + 5.8).mm())
            .named("gothic_gable_boss");
        parts.push(boss);
    }

    Some(Solid::union_all(&parts).named("gothic_bay_trim"))
}

// ---------------------------------------------------------------------------
// 3. Cornice, Conduit Pipe, Interior Corbels, Pilasters & Access Ladder
// ---------------------------------------------------------------------------

/// Profiled Gothic stringcourse cornice right below `FLOOR_Z` (`Z = 71..78.4 mm`)
/// with corbeled dentil blocks (Bastion) or diamond frieze bosses (Cathedral).
fn gothic_cornice(len_x: f64, order: Order, x_start: f64) -> Solid {
    let z0 = FLOOR_Z - 12.2; // 69.8 mm
    let band_yz = polygon_section(&[
        [1.2, z0],
        [-2.7, z0 + 4.8], // atan(3.9 / 4.8) = 39.1 deg <= 45 deg
        [-2.7, z0 + 7.6],
        [-1.5, z0 + 8.8],
        [1.2, z0 + 8.8],
    ]);
    let main_band = extrude(&band_yz, len_x.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate(x_start.mm(), 0.mm(), 0.mm())
        .named("cornice_band");

    let mut parts = vec![main_band];
    if order == Order::Bastion {
        let dentil_yz = polygon_section(&[
            [1.2, z0 - 2.0],
            [-2.2, z0 + 2.2], // atan(3.4 / 4.2) = 39.0 deg <= 45 deg
            [-2.2, z0 + 4.8],
            [1.2, z0 + 4.8],
        ]);
        let mut dx = x_start + 5.0;
        while dx < x_start + len_x - 6.0 {
            let d = extrude(&dentil_yz, 3.0.mm())
                .rotate(90.deg(), 0.deg(), 90.deg())
                .translate(dx.mm(), 0.mm(), 0.mm());
            parts.push(d);
            dx += 7.5;
        }
    } else {
        let boss_2d = diamond_section(3.6.mm(), 4.6.mm());
        let mut dx = x_start + 7.0;
        while dx < x_start + len_x - 7.0 {
            let boss = extrude(&boss_2d, 3.6.mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(dx.mm(), 1.2.mm(), (z0 + 4.8).mm());
            parts.push(boss);
            dx += 10.5;
        }
    }
    Solid::union_all(&parts).named("gothic_cornice")
}

/// Vertical flanged Sector Mechanicus industrial conduit pipe mounted flush on a wall face.
/// Uses a flat-backed D-profile so neither shaft nor collars trap ashlar groove slivers.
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

/// Continuous 39.5° stepped interior Gothic deck ledger supporting the slide-in upper deck.
fn gothic_ledger_beam(len_x: f64, x_start: f64) -> Solid {
    let z_top = FLOOR_Z - FLOOR_T; // 77.4 mm
    let d = LEDGE_W;
    let sec = polygon_section(&[
        [WALL_T - 1.2, z_top],
        [WALL_T + d, z_top],
        [WALL_T + d, z_top - 2.0],
        [WALL_T + d - 2.4, z_top - 5.0],
        [WALL_T + d - 2.4, z_top - 6.6],
        [WALL_T - 1.2, z_top - (6.6 + (d - 2.4) * 1.22)],
    ]);
    extrude(&sec, len_x.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate(x_start.mm(), 0.mm(), 0.mm())
        .named("gothic_ledger_beam")
}

/// Tiered 39.5° Gothic stone corbel bracket mounted under the interior deck ledger at each pier.
fn gothic_corbel_bracket(cx: f64) -> Solid {
    let z_top = FLOOR_Z - FLOOR_T; // 77.4 mm
    let wide = polygon_section(&[
        [WALL_T - 1.2, z_top],
        [WALL_T + 15.5, z_top],
        [WALL_T + 15.5, z_top - 2.6],
        [WALL_T + 11.2, z_top - 8.0],
        [WALL_T + 11.2, z_top - 10.6],
        [WALL_T + 6.6, z_top - 16.4],
        [WALL_T + 6.6, z_top - 19.0],
        [WALL_T - 1.2, z_top - 27.6],
    ]);
    let rib = polygon_section(&[
        [WALL_T - 1.2, z_top],
        [WALL_T + 17.0, z_top],
        [WALL_T + 17.0, z_top - 3.4],
        [WALL_T + 12.6, z_top - 9.0],
        [WALL_T + 12.6, z_top - 12.0],
        [WALL_T + 7.8, z_top - 18.0],
        [WALL_T + 7.8, z_top - 21.4],
        [WALL_T - 1.2, z_top - 31.4],
    ]);
    let p1 = extrude(&wide, 10.6.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate((cx - 5.3).mm(), 0.mm(), 0.mm());
    let p2 = extrude(&rib, 4.6.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate((cx - 2.3).mm(), 0.mm(), 0.mm());
    Solid::union_all(&[p1, p2]).named("gothic_corbel_bracket")
}

/// Interior Gothic pilaster rib along the courtyard wall face (`Y = WALL_T`),
/// rising cleanly from `Z = 0` up to the ledger and resuming above the locking pockets.
fn interior_pilaster_rib(cx: f64, lower_h: f64, upper_top: f64, has_deck: bool) -> Solid {
    let sec = polygon_section(&[
        [-3.4, WALL_T - 1.2],
        [3.4, WALL_T - 1.2],
        [3.4, WALL_T + 1.8],
        [2.2, WALL_T + 3.0],
        [-2.2, WALL_T + 3.0],
        [-3.4, WALL_T + 1.8],
    ]);
    let mut parts = vec![extrude(&sec, lower_h.mm()).translate(cx.mm(), 0.mm(), 0.mm())];
    if has_deck && upper_top > FLOOR_Z + 12.0 {
        let base_s = polygon_section(&[
            [-3.4, WALL_T - 1.2],
            [3.4, WALL_T - 1.2],
            [3.4, WALL_T - 0.5],
            [-3.4, WALL_T - 0.5],
        ]);
        let z_start = FLOOR_Z + 3.6;
        let z_full = FLOOR_Z + 7.8; // dy=3.5, dz=4.2 -> atan(3.5/4.2) = 39.8 deg <= 45 deg
        parts.push(
            Solid::hull(&[
                slice_solid(&base_s, z_start, 0.4),
                slice_solid(&sec, z_full, 0.4),
            ])
            .translate(cx.mm(), 0.mm(), 0.mm()),
        );
        parts.push(extrude(&sec, (upper_top - z_full).mm()).translate(
            cx.mm(),
            0.mm(),
            z_full.mm(),
        ));
    }
    Solid::union_all(&parts).named("interior_pilaster")
}

/// Pier-mounted riveted Imperial steel access ladder on the interior wall face (`Y = WALL_T`),
/// grounded to `Z = 0` with support-free 40° trapezoidal rungs climbing up to the upper deck!
fn interior_access_ladder(cx: f64, top_z: f64) -> Solid {
    let rail_h = (top_z - 5.0).max(20.0);
    let mut parts = Vec::new();
    for rx in [-5.2, 5.2] {
        parts.push(cuboid(2.2.mm(), 4.6.mm(), rail_h.mm()).translate(
            (cx + rx).mm(),
            (WALL_T + 1.1).mm(),
            (0.5 * rail_h).mm(),
        ));
    }
    // 40° trapezoidal rungs (`atan(3.0 / 3.6) = 39.8° <= 45°`) spanning between the rails.
    let rung_yz = polygon_section(&[
        [WALL_T - 0.6, -3.6],
        [WALL_T + 2.8, 0.0],
        [WALL_T + 2.8, 1.5],
        [WALL_T - 0.6, 1.5],
    ]);
    let mut rz = 10.0;
    while rz < rail_h - 6.0 {
        let rung = extrude(&rung_yz, 10.4.mm())
            .rotate(90.deg(), 0.deg(), 90.deg())
            .translate((cx - 5.2).mm(), 0.mm(), rz.mm());
        parts.push(rung);
        rz += 11.0;
    }
    Solid::union_all(&parts).named("interior_access_ladder")
}

/// Wall-embedded slide-in locking pocket at `Z = FLOOR_Z - FLOOR_T .. FLOOR_Z` with a
/// 40° self-supporting roof bevel so the upper deck's anti-tip tabs lock cleanly without sanding.
fn deck_lock_pocket_void(tx: f64) -> Void {
    let pw = TAB_W + 4.0 + 2.0 * FIT_TOL;
    let d = TAB_DEPTH + FIT_TOL;
    let z0 = FLOOR_Z - FLOOR_T; // flush with gothic_ledger_beam top!
    let z1 = FLOOR_Z + 0.25;
    let pocket_yz = polygon_section(&[
        [WALL_T + 1.2, z0],
        [WALL_T - d, z0],
        [WALL_T - d, z1],
        [WALL_T + 1.2, z1 + (d + 1.2) * 1.15], // 41° self-supporting roof bevel
    ]);
    extrude_void(&pocket_yz, pw.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate((tx - 0.5 * pw).mm(), 0.mm(), 0.mm())
        .named("deck_lock_pocket")
}

// ---------------------------------------------------------------------------
// 4. Ashlar Wall Core, Spalled Battle-Damaged Roofline & Stone Relief
// ---------------------------------------------------------------------------

/// Builds an ashlar masonry wall slab spanning `X ∈ [0, len_x]`, `Y ∈ [0, WALL_T]`,
/// `Z ∈ [0, max_h]` with 41° horizontal course V-grooves on BOTH faces, intersected
/// with the dramatic spalled ruin silhouette mask.
fn build_ashlar_wall_core(
    len_x: f64,
    max_h: f64,
    silhouette_xz: &CrossSection,
    tag: &str,
) -> Solid {
    let groove_d = 0.48;
    let groove_half_h = 0.56; // atan(0.48 / 0.56) = 40.6 deg <= 45 deg
    let n_courses = (max_h / COURSE_H).ceil() as usize;

    let mut yz_pts = Vec::with_capacity(n_courses * 6 + 4);
    yz_pts.push([0.0, 0.0]);
    yz_pts.push([WALL_T, 0.0]);

    for i in 2..n_courses {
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

    for i in (2..n_courses).rev() {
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

    let mask = extrude(silhouette_xz, (WALL_T + 6.0).mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(0.mm(), (WALL_T + 3.0).mm(), 0.mm());

    ashlar_slab.intersect(mask).named(format!("{tag}_core"))
}

#[derive(Clone, Copy, Debug)]
enum RoofProfile {
    /// Tall two-story fortified corner descending across intact upper bays to a `< 2"` breach!
    WingWithBreach {
        h_corner: f64,
        prot_x: f64,
        prot_h: f64,
        breach_x: f64,
        h_end: f64,
    },
    /// Secondary wing maintaining full two-story deck protection all the way to `h_end`.
    WingProtected { h_corner: f64, h_end: f64 },
    /// Steep pitched Cathedral Nave Gable peaking in the center and descending to `< 2"` ends.
    CathedralNaveGable { h_peak: f64, h_end: f64 },
    /// Twin-Tower Blown-Out Gatehouse flanking a central `< 2"` vehicle-crossable breach!
    TwinTowerGatehouse { h_tower: f64, h_breach: f64 },
}

fn eval_roof_base(x: f64, len_x: f64, profile: RoofProfile) -> f64 {
    let t = (x / len_x).clamp(0.0, 1.0);
    match profile {
        RoofProfile::WingWithBreach {
            h_corner,
            prot_x,
            prot_h,
            breach_x,
            h_end,
        } => {
            if x <= prot_x {
                let u = (x / prot_x.max(1.0)).clamp(0.0, 1.0);
                // Hold high across upper gallery bays before stepping down toward the breach.
                h_corner * (1.0 - 0.18 * u) + (prot_h - h_corner * 0.82) * (u * u)
            } else if x <= breach_x {
                // Sharp stepped artillery collapse down from upper deck to <2" breach!
                let u = ((x - prot_x) / (breach_x - prot_x).max(1.0)).clamp(0.0, 1.0);
                prot_h * (1.0 - u) + h_end * u
            } else if x >= len_x - 11.0 {
                // Lone jagged broken end pier standing past the <2" vehicle breach!
                (h_end + 14.0).min(46.0)
            } else {
                // Wide vehicle-crossable <2" blown-out artillery breach (`~22 mm`)!
                h_end
            }
        }
        RoofProfile::WingProtected { h_corner, h_end } => {
            let u = t.powf(1.15);
            h_corner * (1.0 - u) + h_end * u
        }
        RoofProfile::CathedralNaveGable { h_peak, h_end } => {
            let d = (t - 0.5).abs() * 2.0; // 0 at center, 1 at ends
            if d < 0.55 {
                let u = d / 0.55;
                h_peak - (h_peak - 96.0) * u * u
            } else {
                let u = (d - 0.55) / 0.45;
                96.0 * (1.0 - u) + h_end * u
            }
        }
        RoofProfile::TwinTowerGatehouse { h_tower, h_breach } => {
            let d = (t - 0.5).abs() * 2.0; // 0 at center breach, 1 at outer towers
            if d < 0.24 {
                h_breach
            } else if d < 0.56 {
                let u = (d - 0.24) / 0.32;
                h_breach * (1.0 - u) + h_tower * u
            } else {
                let u = (d - 0.56) / 0.44;
                h_tower - 12.0 * u
            }
        }
    }
}

/// Evaluates the spalled stepped grimdark roofline height array along `X` with:
/// - Authentic stair-stepped half-course (`3.25 mm`) broken ashlar masonry fractures
/// - Dramatically varied surviving buttress pier heights (tall ruined spires beside
///   sheared mid-height piers — zero mechanical crenellation uniformity!)
/// - Deep blasted U-shaped artillery craters collapsing masonry bays between piers
/// - Sheer vertical drops into `< 2"` (`22–28 mm`) vehicle-crossable outer breaches
///   (vertical drops on the top roofline have `0°` overhang!)
/// - Guaranteed deck-locking-pocket enclosure (`>= FLOOR_Z + 8.5 mm` over `deck_len`)
fn build_spalled_roof_heights(
    len_x: f64,
    profile: RoofProfile,
    buttress_xs: &[f64],
    deck_len: f64,
    ruin_severity: f64,
    seed: u32,
) -> (usize, Vec<f64>) {
    let steps = ((len_x / 5.5).round() as usize).clamp(16, 36);
    let dx = len_x / steps as f64;
    let step_q = COURSE_H * 0.5; // Half-course (3.25 mm) authentic masonry fracture steps
    let sev = ruin_severity.clamp(0.0, 1.0);

    // Precompute a distinct asymmetric survival multiplier per buttress pier so adjacent
    // piers vary dramatically in height (e.g. one tall broken spire, next pier sheared low).
    let pier_boosts: Vec<f64> = buttress_xs
        .iter()
        .enumerate()
        .map(|(idx, &bx)| {
            let r = hash01(bx * 0.37 + idx as f64 * 13.1, seed + 173);
            if idx % 3 == 1 && r > 0.35 {
                // Tall jagged surviving pier fang!
                14.0 + 18.0 * r * (0.5 + 0.5 * sev)
            } else if r < 0.38 {
                // Sheared-off stub pier!
                -(6.0 + 14.0 * sev)
            } else {
                4.0 + 10.0 * r
            }
        })
        .collect();

    let mut hs = Vec::with_capacity(steps + 1);
    for i in 0..=steps {
        let x = i as f64 * dx;
        let base = eval_roof_base(x, len_x, profile);
        let mut nearest_idx = 0usize;
        let mut d_pier = 999.0_f64;
        for (idx, &bx) in buttress_xs.iter().enumerate() {
            let d = (x - bx).abs();
            if d < d_pier {
                d_pier = d;
                nearest_idx = idx;
            }
        }

        // Reinforced stone piers survive at wildly varied broken heights; masonry bays
        // between piers collapse deeply under artillery bombardment!
        let fang_boost = if i == 0 || i == steps || sev <= 0.05 || buttress_xs.is_empty() {
            0.0
        } else if d_pier < 6.8 {
            (1.0 - d_pier / 6.8) * pier_boosts[nearest_idx]
        } else if d_pier > 8.2 {
            -(14.0 + 18.0 * sev)
        } else {
            0.0
        };

        let coarse = if i == 0 || i == steps || sev <= 0.05 {
            0.0
        } else {
            (hash01((i / 2) as f64 * 3.7 + 1.3, seed) - 0.5) * (22.0 * sev)
        };
        let fine = if i == 0 || i == steps || sev <= 0.05 {
            0.0
        } else {
            (hash01(i as f64 * 5.9 + 2.7, seed + 31) - 0.5) * (11.0 * sev)
        };

        let raw = base + fang_boost + coarse + fine;
        let q = (raw / step_q).round() * step_q;
        let min_h = if deck_len > 0.0 && x <= deck_len + 2.0 {
            FLOOR_Z + 8.5
        } else {
            16.25
        };
        hs.push(q.max(min_h));
    }

    // Gentle neighbor clamp ONLY for extreme single-sample spikes (`> 26 mm` in `5.5 mm`)
    // so broken ashlar masonry preserves crisp dramatic stair-stepped cliff drops without
    // collapsing into a smooth diagonal ramp!
    let max_cliff = 26.0;
    for i in 1..=steps {
        hs[i] = hs[i].clamp(hs[i - 1] - max_cliff, hs[i - 1] + max_cliff);
    }
    for i in (0..steps).rev() {
        hs[i] = hs[i].clamp(hs[i + 1] - max_cliff, hs[i + 1] + max_cliff);
    }
    (steps, hs)
}

fn sample_roof_h(x: f64, len_x: f64, steps: usize, hs: &[f64]) -> f64 {
    let f = (x / len_x).clamp(0.0, 1.0) * steps as f64;
    let i0 = (f.floor() as usize).min(steps);
    let i1 = (i0 + 1).min(steps);
    let frac = f - i0 as f64;
    hs[i0] * (1.0 - frac) + hs[i1] * frac
}

fn roof_silhouette_section(len_x: f64, steps: usize, hs: &[f64]) -> CrossSection {
    let dx = len_x / steps as f64;
    let mut pts = Vec::with_capacity(steps + 4);
    pts.push([0.0, 0.0]);
    pts.push([len_x, 0.0]);
    for i in (0..=steps).rev() {
        pts.push([i as f64 * dx, hs[i]]);
    }
    polygon_section(&pts)
}

// ---------------------------------------------------------------------------
// 5. Full Gothic Ruin Wall Wing Builder
// ---------------------------------------------------------------------------

struct WingSpec<'a> {
    len_x: f64,
    profile: RoofProfile,
    order: Order,
    ruin_severity: f64,
    solid_ground: bool,
    has_deck: bool,
    deck_len: f64,
    tab_xs: &'a [f64],
    with_conduit: bool,
    with_ladder: bool,
    with_end_buttresses: bool,
    seed: u32,
    tag: &'a str,
}

fn build_gothic_wing(cfg: &WingSpec<'_>) -> Solid {
    let n_bays = ((cfg.len_x - 16.0) / 36.0).round().clamp(2.0, 5.0) as usize;
    let bay_w = (cfg.len_x - 12.0) / n_bays as f64;
    let sev = cfg.ruin_severity.clamp(0.0, 1.0);

    // Compute exterior buttress & conduit X coordinates BEFORE roofline & mortar joints
    // so skeletal pier fangs align with buttresses and mortar joints never graze pier edges.
    let mut buttress_xs = Vec::new();
    let i_start = if cfg.with_end_buttresses { 0 } else { 1 };
    for i in i_start..=n_bays {
        let bx = 6.0 + i as f64 * bay_w;
        if bx >= 5.0 && bx <= cfg.len_x - 5.0 {
            buttress_xs.push(bx);
        }
    }
    let conduit_x = if cfg.with_conduit && n_bays >= 2 {
        let px = 6.0 + bay_w + 6.4;
        Some(px)
    } else {
        None
    };

    let (steps, hs) = build_spalled_roof_heights(
        cfg.len_x,
        cfg.profile,
        &buttress_xs,
        if cfg.has_deck { cfg.deck_len } else { 0.0 },
        sev,
        cfg.seed,
    );
    let max_h = hs.iter().copied().fold(0.0_f64, f64::max) + 8.0;
    let silhouette = roof_silhouette_section(cfg.len_x, steps, &hs);
    let mut core_wall = build_ashlar_wall_core(cfg.len_x, max_h, &silhouette, cfg.tag);

    // Carve staggered running-bond vertical mortar joints on the bare ashlar core BEFORE
    // unioning exterior trim; depth 0.42 mm (< 0.48 mm horizontal groove) spanning exact
    // course height so every vertical joint caps cleanly into the 40.6° horizontal groove!
    let joint_v = polygon_section(&[[-0.38, -0.3], [0.38, -0.3], [0.0, 0.42]]);
    let n_courses = (max_h / COURSE_H).floor() as usize;
    let mut joint_cuts = Vec::new();
    for c in 2..n_courses {
        let z0 = c as f64 * COURSE_H;
        let stagger = if c % 2 == 0 { 0.0 } else { 7.5 };
        let mut jx = 12.0 + stagger;
        while jx < cfg.len_x - 10.0 {
            let near_pier = buttress_xs.iter().any(|&bx| (jx - bx).abs() < 6.0)
                || conduit_x.is_some_and(|px| (jx - px).abs() < 4.5);
            let lh = sample_roof_h(jx, cfg.len_x, steps, &hs);
            if !near_pier && z0 + COURSE_H + 3.0 < lh {
                joint_cuts.push(
                    extrude_void(&joint_v, COURSE_H.mm())
                        .translate(jx.mm(), 0.mm(), z0.mm())
                        .named("ashlar_vertical_joint"),
                );
            }
            jx += 15.0;
        }
    }
    if !joint_cuts.is_empty() {
        core_wall = core_wall.subtract_all(&joint_cuts);
    }

    let mut additions = vec![core_wall];

    // Stepped 45°-chamfered stone base plinth seated flat on Z=0 along both faces.
    let plinth_yz = polygon_section(&[
        [-1.4, 0.0],
        [WALL_T + 1.4, 0.0],
        [WALL_T + 1.4, 3.2],
        [WALL_T, 4.6],
        [0.0, 4.6],
        [-1.4, 3.2],
    ]);
    additions.push(
        extrude(&plinth_yz, cfg.len_x.mm())
            .rotate(90.deg(), 0.deg(), 90.deg())
            .named(format!("{}_plinth", cfg.tag)),
    );

    // Proud weathered ashlar stone block relief (`<= 40°` underside chamfers) on solid
    // spandrel bands (between ground window tops Z=64..70 and upper frieze Z>=130).
    let relief_block_w = 15.0;
    for row in 0..n_courses {
        let z0 = row as f64 * COURSE_H + 0.7;
        let zh = COURSE_H - 1.4;
        let in_spandrel = (z0 >= 62.5 && z0 + zh <= 70.4) || z0 >= FLOOR_Z + 52.0;
        if !in_spandrel {
            continue;
        }
        let x_off = if row % 2 == 0 { 8.0 } else { 15.5 };
        let mut bx = x_off;
        while bx < cfg.len_x - 16.0 {
            let r = hash01(bx * 0.73 + row as f64 * 11.3, cfg.seed);
            if r > 0.62 {
                let bw = 7.5 + hash01(bx * 1.3 + row as f64, cfg.seed + 5) * 5.0;
                let near_pier = buttress_xs
                    .iter()
                    .any(|&px| (bx + 0.5 * bw - px).abs() < 9.5);
                let lh = sample_roof_h(bx, cfg.len_x, steps, &hs).min(sample_roof_h(
                    bx + bw,
                    cfg.len_x,
                    steps,
                    &hs,
                ));
                if !near_pier && z0 + zh < lh - 5.5 {
                    let depth = 0.55 + (r - 0.62) * 0.8;
                    let bevel = depth * 1.25; // atan(depth / bevel) = 38.7 deg <= 45 deg
                    let prof = polygon_section(&[
                        [1.0, -bevel],
                        [-depth, 0.0],
                        [-depth, zh - depth],
                        [1.0, zh],
                    ]);
                    additions.push(
                        extrude(&prof, bw.mm())
                            .rotate(90.deg(), 0.deg(), 90.deg())
                            .translate(bx.mm(), 0.mm(), z0.mm())
                            .named("ashlar_stone_relief"),
                    );
                }
            }
            bx += relief_block_w;
        }
    }

    // Profiled Gothic stringcourse cornice at Z = 71..78.6 mm, strictly spanning contiguous
    // wall runs where the spalled roofline clears Z >= 84 mm!
    let mut seg_start: Option<f64> = None;
    let mut sx = 2.0;
    while sx <= cfg.len_x - 2.0 {
        let lh = sample_roof_h(sx, cfg.len_x, steps, &hs);
        if lh >= FLOOR_Z + 2.0 {
            if seg_start.is_none() {
                seg_start = Some(sx);
            }
        } else if let Some(st) = seg_start.take() {
            let seg_len = sx - st - 2.0;
            if seg_len >= 18.0 {
                additions.push(gothic_cornice(seg_len, cfg.order, st));
            }
        }
        sx += 2.0;
    }
    if let Some(st) = seg_start {
        let seg_len = (cfg.len_x - 2.0) - st;
        if seg_len >= 18.0 {
            additions.push(gothic_cornice(seg_len, cfg.order, st));
        }
    }

    // Interior 39.5° continuous Gothic deck ledger + tiered corbel brackets + pilaster ribs.
    if cfg.has_deck && cfg.deck_len > 24.0 {
        let ledger_len = (cfg.deck_len - 10.0).min(cfg.len_x - 16.0);
        additions.push(gothic_ledger_beam(ledger_len, 10.0));
    }

    // Exterior multi-tier Gothic buttresses + matching interior pilaster ribs & corbels!
    // Exterior multi-tier Gothic buttresses + matching interior pilaster ribs & corbels!
    // At battle-damaged ruin severities (sev >= 0.35), piers are sheared off into jagged
    // broken masonry stumps rather than pristine pointed spires!
    for &bx in &buttress_xs {
        let local_h = (sample_roof_h(bx, cfg.len_x, steps, &hs) - 2.5).max(22.0);
        let with_finial = sev < 0.35 && local_h > 130.0;
        additions.push(
            exterior_buttress(local_h, cfg.order, with_finial).translate(bx.mm(), 0.mm(), 0.mm()),
        );
        if cfg.has_deck && bx >= 16.0 && bx <= cfg.deck_len - 4.0 && local_h > FLOOR_Z + 2.0 {
            additions.push(gothic_corbel_bracket(bx));
            additions.push(interior_pilaster_rib(
                bx,
                FLOOR_Z - FLOOR_T - 2.0,
                local_h - 3.0,
                true,
            ));
        } else if local_h > 36.0 && bx >= 14.0 && bx <= cfg.len_x - 14.0 {
            additions.push(interior_pilaster_rib(bx, local_h - 6.0, 0.0, false));
        }
    }

    // Pier-mounted riveted Imperial steel access ladder on the interior wall face!
    if cfg.with_ladder && cfg.has_deck && n_bays >= 2 {
        let lx = 6.0 + bay_w;
        if lx <= cfg.deck_len - 10.0 {
            additions.push(interior_access_ladder(lx, FLOOR_Z - FLOOR_T));
        }
    }

    // Optional flanged Mechanicus conduit pipe mounted neatly beside bay 1 pier.
    if let Some(px) = conduit_x {
        let ph = (sample_roof_h(px, cfg.len_x, steps, &hs) - 10.0).min(118.0);
        if ph > 42.0 {
            additions.push(conduit_pipe(ph).translate(px.mm(), (-0.8).mm(), 0.mm()));
        }
    }

    // Physically CORRELATED heavy talus rubble aprons + multi-boulder masonry heaps +
    // fallen octagonal column drums beneath collapsed bays (on exterior + interior foot!).
    for i in 0..n_bays {
        let cx = 6.0 + (i as f64 + 0.5) * bay_w;
        let lh = sample_roof_h(cx, cfg.len_x, steps, &hs);
        let collapse_frac = ((148.0 - lh) / 108.0).clamp(0.15, 1.0);
        let intensity = ((0.22 + 0.78 * collapse_frac) * sev.max(0.35) * 1.15).clamp(0.20, 1.0);

        let mw = (bay_w * 0.84).min(12.0 + 18.0 * intensity);
        let md = (3.8 + 3.4 * intensity).min(7.2); // Strictly <= 7.2 mm outward reach!
        let mh = (4.2 + 6.4 * intensity).min(10.6);

        let talus_base = polygon_section(&[
            [-0.5 * mw, 1.0],
            [0.5 * mw, 1.0],
            [0.44 * mw, -md],
            [-0.44 * mw, -md],
        ]);
        let talus_crest = polygon_section(&[
            [-0.32 * mw, 1.0],
            [0.32 * mw, 1.0],
            [0.24 * mw, -1.6],
            [-0.24 * mw, -1.6],
        ]);
        let talus = Solid::hull(&[
            slice_solid(&talus_base, 0.0, 0.5),
            slice_solid(&talus_crest, mh * 0.72, 0.5),
        ])
        .translate(cx.mm(), 0.mm(), 0.mm())
        .named(format!("{}_talus", cfg.tag));
        additions.push(talus);

        let n_boulders = if sev > 0.70 { 6 } else { 5 };
        for b in 0..n_boulders {
            let s = cfg.seed + i as u32 * 29 + b as u32 * 7;
            let bx = cx + (hash01(1.3, s) - 0.5) * mw * 0.72;
            if bx < 9.0 || bx > cfg.len_x - 8.0 {
                continue;
            }
            let bw = 4.2 + hash01(2.7, s) * 4.2;
            let bd = 3.2 + hash01(4.1, s) * 2.6;
            let bh = (3.4 + hash01(6.3, s) * (mh * 0.85)).min(10.8);
            let yaw = (hash01(8.9, s) - 0.5) * 60.0;
            let rot_rad = yaw.to_radians();
            let reach_y = 0.5 * (bw * rot_rad.sin().abs() + bd * rot_rad.cos().abs());
            let max_out = (md - reach_y + 0.2).min(7.2 - reach_y).max(0.4);
            let by = -(0.6 + hash01(11.1, s) * max_out);
            let boulder = extrude_options(
                &rect_section(bw.mm(), bd.mm()),
                bh.mm(),
                1,
                Angle::ZERO,
                [0.54, 0.54],
            )
            .rotate(0.deg(), 0.deg(), yaw.deg())
            .translate(bx.mm(), by.mm(), 0.mm())
            .named(format!("{}_rubble", cfg.tag));
            additions.push(boulder);
        }

        if lh < 118.0 && cx > 18.0 && cx < cfg.len_x - 18.0 {
            let drum = extrude_options(
                &regular_polygon_section(8, 3.6.mm(), 22.5.deg()),
                6.8.mm(),
                1,
                Angle::ZERO,
                [0.86, 0.86],
            )
            .translate((cx + 4.2).mm(), (-2.2).mm(), 0.mm())
            .named(format!("{}_fallen_drum", cfg.tag));
            additions.push(drum);
        }

        if lh < 92.0
            && (!cfg.has_deck || cx > cfg.deck_len - 4.0)
            && cx > 20.0
            && cx < cfg.len_x - 14.0
        {
            let in_talus_b = polygon_section(&[
                [-8.0, WALL_T - 1.0],
                [8.0, WALL_T - 1.0],
                [6.5, WALL_T + 5.4],
                [-6.5, WALL_T + 5.4],
            ]);
            let in_talus_t = polygon_section(&[
                [-5.0, WALL_T - 1.0],
                [5.0, WALL_T - 1.0],
                [3.5, WALL_T + 1.4],
                [-3.5, WALL_T + 1.4],
            ]);
            additions.push(
                Solid::hull(&[
                    slice_solid(&in_talus_b, 0.0, 0.5),
                    slice_solid(&in_talus_t, 6.2, 0.5),
                ])
                .translate(cx.mm(), 0.mm(), 0.mm())
                .named(format!("{}_interior_rubble", cfg.tag)),
            );
        }
    }

    // Gothic window bays (ground story + intact/blown-open upper story) + battle scars + lock pockets!
    let mut cutouts = Vec::new();
    let mut post_cut_fills = Vec::new();
    for i in 0..n_bays {
        let cx = 6.0 + (i as f64 + 0.5) * bay_w;
        let h_left = sample_roof_h(cx - bay_w * 0.36, cfg.len_x, steps, &hs);
        let h_mid = sample_roof_h(cx, cfg.len_x, steps, &hs);
        let h_right = sample_roof_h(cx + bay_w * 0.36, cfg.len_x, steps, &hs);
        let local_h = h_left.min(h_mid).min(h_right);
        let win_w = (bay_w * 0.58).clamp(15.5, 22.5);
        let compact = win_w < 16.5;

        // Ground-floor bay: mix of grand Gothic tracery windows, Sanctum Blast Door (Bastion bay 0),
        // half-barricaded blown-out breach portal (bay 1), and wide blown-out <2" outer breaches!
        let g_sill = 12.0;
        let g_spring = 26.0;
        let g_point = (win_w * 0.78).clamp(12.0, 17.0);
        if local_h > g_sill + g_spring + g_point + 8.5 {
            if cfg.order == Order::Bastion && i == 0 && sev < 0.70 && !cfg.solid_ground {
                let door = gothic_blast_door_2d(win_w, g_spring + 4.0, g_point);
                cutouts.push(
                    extrude_void(&door, (WALL_T + 8.0).mm())
                        .rotate(90.deg(), 0.deg(), 0.deg())
                        .translate(cx.mm(), (WALL_T + 4.0).mm(), 4.6.mm())
                        .named(format!("{}_blast_door", cfg.tag)),
                );
            } else if i == 1 && n_bays >= 3 && !cfg.solid_ground {
                let portal =
                    pointed_arch_section(win_w.mm(), (g_spring + 4.0).mm(), g_point.mm(), 8);
                cutouts.push(
                    extrude_void(&portal, (WALL_T + 8.0).mm())
                        .rotate(90.deg(), 0.deg(), 0.deg())
                        .translate(cx.mm(), (WALL_T + 4.0).mm(), 4.4.mm())
                        .named(format!("{}_breach_portal", cfg.tag)),
                );
                post_cut_fills.push(barricaded_breach_fill(
                    cx,
                    win_w,
                    g_spring,
                    g_point,
                    cfg.seed + i as u32 * 37,
                ));
                if let Some(trim) =
                    gothic_bay_trim(cx, win_w, g_spring + 4.0, g_point, 4.6, cfg.order, local_h)
                {
                    additions.push(trim);
                }
            } else {
                let tracery = gothic_tracery_2d(win_w, g_spring, g_point, cfg.order, compact);
                if cfg.solid_ground {
                    cutouts.push(
                        extrude_void(&tracery, 6.0.mm())
                            .rotate(90.deg(), 0.deg(), 0.deg())
                            .translate(cx.mm(), 3.0.mm(), g_sill.mm())
                            .named(format!("{}_solid_ground_tracery", cfg.tag)),
                    );
                } else {
                    cutouts.push(
                        extrude_void(&tracery, (WALL_T + 8.0).mm())
                            .rotate(90.deg(), 0.deg(), 0.deg())
                            .translate(cx.mm(), (WALL_T + 4.0).mm(), g_sill.mm())
                            .named(format!("{}_ground_tracery", cfg.tag)),
                    );
                }
                if let Some(trim) =
                    gothic_bay_trim(cx, win_w, g_spring, g_point, g_sill, cfg.order, local_h)
                {
                    additions.push(trim);
                }
            }
        } else if !cfg.solid_ground && local_h > 14.0 {
            // Wide blown-out ground artillery breach right down to the foundation plinth (Z=6 mm)!
            let open_w = (win_w * 0.80).clamp(11.0, 17.5);
            let breach_cut =
                translate_section(&rect_section(open_w.mm(), 200.mm()), 0.mm(), 100.mm());
            cutouts.push(
                extrude_void(&breach_cut, (WALL_T + 8.0).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(cx.mm(), (WALL_T + 4.0).mm(), 6.0.mm())
                    .named(format!("{}_ground_sky_breach", cfg.tag)),
            );
            continue;
        }

        // Upper-story gallery bay (Z = FLOOR_Z + 10 = 92 mm):
        // - Intact pointed Gothic tracery when the upper wall survives above Z=135 mm
        // - Wide BLOWN-OPEN upper breach with a SHORT jagged broken stone mullion stump
        //   (6.5..15 mm tall, sheared pointed tip — zero mechanical comb bars!) when ruined!
        let u_sill = FLOOR_Z + 10.0;
        let u_spring = 20.0;
        let u_point = (win_w * 0.74).clamp(11.0, 15.0);
        if local_h > u_sill + u_spring + u_point + 8.5 {
            let tracery = gothic_tracery_2d(win_w, u_spring, u_point, cfg.order, compact);
            cutouts.push(
                extrude_void(&tracery, (WALL_T + 8.0).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(cx.mm(), (WALL_T + 4.0).mm(), u_sill.mm())
                    .named(format!("{}_upper_tracery", cfg.tag)),
            );
            if let Some(trim) =
                gothic_bay_trim(cx, win_w, u_spring, u_point, u_sill, cfg.order, local_h)
            {
                additions.push(trim);
            }
        } else if local_h > u_sill + 10.0 {
            let full_open = translate_section(&rect_section(win_w.mm(), 100.mm()), 0.mm(), 50.mm());
            let stump_h = if local_h > u_sill + 15.0 && hash01(cx * 2.3, cfg.seed + 211) > 0.25 {
                6.5 + hash01(cx * 1.7, cfg.seed + 223) * 8.5
            } else {
                0.0
            };
            let cut_2d = if stump_h > 4.5 {
                let stump = polygon_section(&[
                    [-1.6, -0.5],
                    [1.6, -0.5],
                    [1.6, stump_h - 1.8],
                    [0.2, stump_h],
                    [-1.6, stump_h - 3.0],
                ]);
                section_difference(&full_open, &[stump])
            } else {
                full_open
            };
            cutouts.push(
                extrude_void(&cut_2d, (WALL_T + 8.0).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(cx.mm(), (WALL_T + 4.0).mm(), u_sill.mm())
                    .named(format!("{}_upper_sky_breach", cfg.tag)),
            );
            let sill_w = win_w + 6.0;
            let sill_h_min = sample_roof_h(cx - 0.5 * sill_w, cfg.len_x, steps, &hs)
                .min(sample_roof_h(cx + 0.5 * sill_w, cfg.len_x, steps, &hs));
            if sill_h_min >= u_sill + 2.0 {
                let sill_yz = polygon_section(&[
                    [-2.0, 0.0],
                    [0.9, -2.9],
                    [1.4, -2.9],
                    [1.4, 1.8],
                    [-1.75, 1.8],
                    [-2.0, 1.4],
                ]);
                additions.push(
                    extrude(&sill_yz, sill_w.mm())
                        .rotate(90.deg(), 0.deg(), 90.deg())
                        .translate((cx - 0.5 * sill_w).mm(), 0.mm(), (u_sill - 1.4).mm())
                        .named("gothic_broken_sill"),
                );
            }
        }
    }

    // Pointed Gothic-diamond shell-impact battle craters (`<= 35°` top edges, zero overhangs!)
    // chewed into solid exterior ashlar masonry spandrels & piers (clear of window mullions!).
    let n_scars = ((cfg.len_x / 20.0) * (0.8 + 0.8 * sev)).round() as usize;
    for s_idx in 0..n_scars {
        let sx = 16.0 + hash01(s_idx as f64 * 4.7, cfg.seed + 91) * (cfg.len_x - 32.0).max(4.0);
        let h_loc = sample_roof_h(sx, cfg.len_x, steps, &hs);
        let sz = 16.0 + hash01(s_idx as f64 * 8.3, cfg.seed + 103) * (h_loc - 28.0).max(8.0);
        let sr = (2.2 + hash01(s_idx as f64 * 6.1, cfg.seed + 117) * 2.2) * (0.75 + 0.35 * sev);
        let in_cornice = sz > 62.0 && sz < 88.0;
        let near_pier = buttress_xs.iter().any(|&bx| (sx - bx).abs() < 10.5);
        // Stay clear of thin window mullions by placing scars in solid spandrels or upper masonry.
        let in_win_band = (sz > 10.0 && sz < 62.0) || (sz > FLOOR_Z + 8.0 && sz < FLOOR_Z + 46.0);
        let in_bay_center = (0..n_bays).any(|bi| {
            let bcx = 6.0 + (bi as f64 + 0.5) * bay_w;
            (sx - bcx).abs() < bay_w * 0.30
        });
        if !in_cornice
            && !near_pier
            && !(in_win_band && in_bay_center)
            && sz + sr * 1.45 < h_loc - 6.0
        {
            let crater = diamond_section((sr * 1.35).mm(), (sr * 1.92).mm());
            cutouts.push(
                extrude_void(&crater, 3.0.mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(sx.mm(), 1.3.mm(), sz.mm())
                    .named("battle_scar_ext"),
            );
        }
    }

    // Wall-embedded slide-in deck locking pockets for two-story ruins!
    if cfg.has_deck {
        for &tx in cfg.tab_xs {
            if tx + 10.0 < cfg.len_x && sample_roof_h(tx, cfg.len_x, steps, &hs) >= FLOOR_Z + 6.0 {
                cutouts.push(deck_lock_pocket_void(tx));
            }
        }
    }

    let solid = Solid::union_all(&additions).named(format!("{}_solid", cfg.tag));
    let cut_solid = if cutouts.is_empty() {
        solid
    } else {
        solid.subtract_all(&cutouts).named(cfg.tag)
    };
    if post_cut_fills.is_empty() {
        cut_solid
    } else {
        let mut all = vec![cut_solid];
        all.extend(post_cut_fills);
        Solid::union_all(&all).named(cfg.tag)
    }
}

// ---------------------------------------------------------------------------
// 6. Low Light Terrain Barricade (`6" × 2"`, strictly `<= 44 mm < 2"`)
// ---------------------------------------------------------------------------

fn build_short_light_barricade(len_x: f64, order: Order, shattered: bool, seed: u32) -> Solid {
    let h_peak = if shattered { 38.0 } else { 44.0 }; // Strictly < 50.8 mm (2")!
    let steps = 12usize;
    let dx = len_x / steps as f64;
    let max_step = dx * 0.80;
    let mut hs = Vec::with_capacity(steps + 1);
    for i in 0..=steps {
        let t = i as f64 / steps as f64;
        let arch = 1.0 - (2.0 * t - 1.0).powi(2) * 0.42;
        let j = (hash01(i as f64 * 6.1, seed) - 0.5) * 6.0;
        let h = (h_peak * arch + j).clamp(18.0, BREACH_MAX_H);
        hs.push(h);
    }
    for i in 1..=steps {
        hs[i] = hs[i].clamp(hs[i - 1] - max_step, hs[i - 1] + max_step);
    }
    for i in (0..steps).rev() {
        hs[i] = hs[i].clamp(hs[i + 1] - max_step, hs[i + 1] + max_step);
    }

    let silhouette = roof_silhouette_section(len_x, steps, &hs);
    let core = build_ashlar_wall_core(len_x, BREACH_MAX_H + 4.0, &silhouette, "barricade");

    let plinth_yz = polygon_section(&[
        [-1.4, 0.0],
        [WALL_T + 1.4, 0.0],
        [WALL_T + 1.4, 3.0],
        [WALL_T, 4.4],
        [0.0, 4.4],
        [-1.4, 3.0],
    ]);
    let mut adds = vec![
        core,
        extrude(&plinth_yz, len_x.mm())
            .rotate(90.deg(), 0.deg(), 90.deg())
            .named("barricade_plinth"),
    ];

    // 3 stubby Gothic piers along the barricade (all <= BREACH_MAX_H!).
    let n_bays = 3usize;
    let bay_w = (len_x - 12.0) / n_bays as f64;
    for i in 0..=n_bays {
        let bx = 6.0 + i as f64 * bay_w;
        let lh = sample_roof_h(bx, len_x, steps, &hs).min(BREACH_MAX_H);
        adds.push(low_barricade_pier(lh, order).translate(bx.mm(), 0.mm(), 0.mm()));
    }

    // Small rubble boulders along foot (clamped <= 6.8 mm exterior reach).
    for i in 0..4 {
        let s = seed + i as u32 * 13;
        let bx = 18.0 + i as f64 * ((len_x - 36.0) / 3.0);
        let bw = 5.4 + hash01(2.1, s) * 3.0;
        let bd = 4.0 + hash01(3.7, s) * 2.0;
        let bh = 4.2 + hash01(5.1, s) * 4.4;
        adds.push(
            extrude_options(
                &rect_section(bw.mm(), bd.mm()),
                bh.mm(),
                1,
                Angle::ZERO,
                [0.52, 0.52],
            )
            .translate(bx.mm(), (-2.6).mm(), 0.mm()),
        );
    }

    // Low pointed Gothic embrasure slits through intact center bays.
    let mut cuts = Vec::new();
    for i in 0..n_bays {
        let cx = 6.0 + (i as f64 + 0.5) * bay_w;
        let lh = sample_roof_h(cx, len_x, steps, &hs);
        if lh > 34.0 {
            let slit = pointed_arch_section(9.6.mm(), 9.0.mm(), 7.6.mm(), 6);
            cuts.push(
                extrude_void(&slit, (WALL_T + 8.0).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(cx.mm(), (WALL_T + 4.0).mm(), 10.0.mm())
                    .named("barricade_embrasure"),
            );
        }
    }

    let solid = Solid::union_all(&adds);
    if cuts.is_empty() {
        solid
    } else {
        solid.subtract_all(&cuts)
    }
    .align(Align::Bottom, Bed::z0())
    .named("short_light_barricade")
}

// ---------------------------------------------------------------------------
// 7. Hero Corner Towers (Spired Belfry & Machicolated Fortress Watchtower)
// ---------------------------------------------------------------------------

fn build_corner_tower(h: f64, order: Order, shattered: bool) -> Solid {
    let cx = 0.5 * WALL_T;
    let cy = 0.5 * WALL_T;
    let mut parts = Vec::new();
    let mid_z = (FLOOR_Z - 6.0).min(h * 0.54);

    if order == Order::Cathedral {
        let s_plinth = regular_polygon_section(8, 10.8.mm(), 22.5.deg());
        let s_lower = regular_polygon_section(8, 9.4.mm(), 22.5.deg());
        let s_belt = regular_polygon_section(8, 10.4.mm(), 22.5.deg());
        let s_upper = regular_polygon_section(8, 8.4.mm(), 22.5.deg());

        parts.push(extrude(&s_plinth, 4.4.mm()));
        parts.push(Solid::hull(&[
            slice_solid(&s_plinth, 4.0, 0.4),
            slice_solid(&s_lower, 6.4, 0.4),
        ]));
        parts.push(
            extrude(&s_lower, (mid_z - 3.6).mm())
                .translate(0.mm(), 0.mm(), 3.6.mm())
                .named("belfry_lower"),
        );
        parts.push(Solid::hull(&[
            slice_solid(&s_lower, mid_z - 2.8, 0.4),
            slice_solid(&s_belt, mid_z - 0.4, 2.6),
            slice_solid(&s_upper, mid_z + 4.6, 0.4),
        ]));
        parts.push(
            extrude(&s_upper, (h - (mid_z + 4.0)).mm())
                .translate(0.mm(), 0.mm(), (mid_z + 4.0).mm())
                .named("belfry_upper"),
        );

        if !shattered {
            let s_crown = regular_polygon_section(8, 9.4.mm(), 22.5.deg());
            let s_tip = regular_polygon_section(8, 1.2.mm(), 22.5.deg());
            parts.push(Solid::hull(&[
                slice_solid(&s_upper, h - 2.2, 0.4),
                slice_solid(&s_crown, h, 2.2),
            ]));
            parts.push(
                Solid::hull(&[
                    slice_solid(&s_crown, h + 1.8, 0.4),
                    slice_solid(&s_tip, h + 13.5, 0.4),
                ])
                .named("belfry_spire"),
            );
        }
    } else {
        let oct_sq = |s: f64, c: f64| -> CrossSection {
            let hs = 0.5 * s;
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
        let s_plinth = oct_sq(18.8, 3.2);
        let s_lower = oct_sq(16.6, 2.8);
        let s_belt = oct_sq(18.4, 3.0);
        let s_upper = oct_sq(15.0, 2.4);

        parts.push(extrude(&s_plinth, 4.4.mm()));
        parts.push(Solid::hull(&[
            slice_solid(&s_plinth, 4.0, 0.4),
            slice_solid(&s_lower, 6.4, 0.4),
        ]));
        parts.push(
            extrude(&s_lower, (mid_z - 3.6).mm())
                .translate(0.mm(), 0.mm(), 3.6.mm())
                .named("watchtower_lower"),
        );
        parts.push(Solid::hull(&[
            slice_solid(&s_lower, mid_z - 2.8, 0.4),
            slice_solid(&s_belt, mid_z - 0.4, 2.6),
            slice_solid(&s_upper, mid_z + 4.6, 0.4),
        ]));
        let top_h = h + if shattered { 2.0 } else { 6.0 };
        parts.push(
            extrude(&s_upper, (top_h - (mid_z + 4.0)).mm())
                .translate(0.mm(), 0.mm(), (mid_z + 4.0).mm())
                .named("watchtower_upper"),
        );
        if !shattered {
            let s_crown = oct_sq(17.0, 2.8);
            parts.push(Solid::hull(&[
                slice_solid(&s_upper, top_h - 3.0, 0.4),
                slice_solid(&s_crown, top_h - 0.8, 2.2),
            ]));
            for sx in [-3.9, 3.9] {
                for sy in [-3.9, 3.9] {
                    parts.push(cuboid(4.2.mm(), 4.2.mm(), 5.4.mm()).translate(
                        sx.mm(),
                        sy.mm(),
                        (top_h + 3.3).mm(),
                    ));
                }
            }
        }
    }

    Solid::union_all(&parts)
        .translate(cx.mm(), cy.mm(), 0.mm())
        .named("corner_tower")
}

// ---------------------------------------------------------------------------
// 8. Detailed Fractured 2nd-Story Slide-In Locking Deck (`DEPTH = 65 mm`)
// ---------------------------------------------------------------------------

fn build_detailed_floor_deck(
    deck_a: f64,
    deck_b: f64,
    angle_deg: f64,
    tabs_a: &[f64],
    tabs_b: &[f64],
) -> Solid {
    let ang = angle_deg.to_radians();
    let cos_a = ang.cos();
    let sin_a = ang.sin();
    let inner = WALL_T + FIT_TOL;
    let d_outer = WALL_T + DECK_DEPTH; // 72.2 mm -> 65 mm unobstructed depth!

    // Jagged fractured courtyard slab polygon covering full DECK_DEPTH (65 mm) for 32–50 mm bases.
    let p0 = [inner, inner];
    let p1 = [deck_a, inner];
    let p2 = [deck_a, inner + 32.0];
    let p3 = [deck_a - 14.0, (d_outer * 0.78).min(inner + 52.0)];
    let p4 = [
        inner + 42.0 + deck_b * 0.28 * cos_a,
        inner + 42.0 + deck_b * 0.28 * sin_a,
    ];
    let p5 = [
        inner + 26.0 + deck_b * 0.58 * cos_a,
        inner + 26.0 + deck_b * 0.58 * sin_a,
    ];
    let p6 = [inner + deck_b * cos_a, inner + deck_b * sin_a];
    let slab_sec = polygon_section(&[p0, p1, p2, p3, p4, p5, p6]);
    let slab = extrude(&slab_sec, FLOOR_T.mm()).named("deck_slab");

    // Engraved organic staggered 25.4 mm (1") stone flagstone V-grooves (no mechanical box grid!).
    let mut groove_cuts = Vec::new();
    let groove_prof_x =
        polygon_section(&[[-0.42, 0.4], [0.42, 0.4], [0.20, -0.52], [-0.20, -0.52]]);
    let mut gy = 16.0;
    let mut row_i = 0usize;
    while gy <= deck_b + 30.0 {
        groove_cuts.push(
            extrude_void(&groove_prof_x, 240.mm())
                .rotate(90.deg(), 0.deg(), 90.deg())
                .translate((-60).mm(), gy.mm(), FLOOR_T.mm())
                .named("deck_flagstone_groove"),
        );
        // Staggered running-bond cross-joints per stone row!
        let x_off = if row_i.is_multiple_of(2) { 0.0 } else { 12.7 };
        let mut gx = -28.0 + x_off;
        while gx <= deck_a + 8.0 {
            groove_cuts.push(
                extrude_void(&groove_prof_x, 25.4.mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(gx.mm(), (gy + 25.4).mm(), FLOOR_T.mm())
                    .named("deck_flagstone_joint"),
            );
            gx += 25.4;
        }
        gy += 25.4;
        row_i += 1;
    }

    let paved_slab = slab.subtract_all(&groove_cuts).named("deck_paved");

    // Low 3.2 mm weathered courtyard curb along broken inner edges (skip one blasted gap!).
    let mut adds = vec![paved_slab];
    let exposed_edges = [(p2, p3), (p4, p5), (p5, p6)];
    for (a, b) in exposed_edges {
        let dx = b[0] - a[0];
        let dy = b[1] - a[1];
        let len = dx.hypot(dy);
        if len < 8.0 {
            continue;
        }
        let ux = dx / len;
        let uy = dy / len;
        let nx = uy;
        let ny = -ux;
        let w = 3.2;
        let curb_sec = polygon_section(&[
            [a[0], a[1]],
            [b[0], b[1]],
            [b[0] + nx * w, b[1] + ny * w],
            [a[0] + nx * w, a[1] + ny * w],
        ]);
        adds.push(
            extrude(&curb_sec, CURB_H.mm())
                .translate(0.mm(), 0.mm(), (FLOOR_T - 0.3).mm())
                .named("deck_curb"),
        );
    }

    // Protruding snapped steel I-beam girder stubs seated flat on Z=0 along the broken edge.
    for (a, b) in [(p3, p4), (p4, p5)] {
        let mx = 0.5 * (a[0] + b[0]);
        let my = 0.5 * (a[1] + b[1]);
        let dx = b[0] - a[0];
        let dy = b[1] - a[1];
        let yaw = dy.atan2(dx).to_degrees() + 90.0;
        let stub = Solid::union_all(&[
            cuboid(12.0.mm(), 1.4.mm(), FLOOR_T.mm()).translate(
                2.0.mm(),
                0.mm(),
                (0.5 * FLOOR_T).mm(),
            ),
            cuboid(12.0.mm(), 3.2.mm(), 1.2.mm()).translate(2.0.mm(), 0.mm(), 0.6.mm()),
            cuboid(12.0.mm(), 3.2.mm(), 1.2.mm()).translate(2.0.mm(), 0.mm(), (FLOOR_T - 0.6).mm()),
        ])
        .rotate(0.deg(), 0.deg(), yaw.deg())
        .translate(mx.mm(), my.mm(), 0.mm())
        .named("deck_girder_stub");
        adds.push(stub);
    }

    // Anti-tip slide-in locking tabs along both wall edges (mate into wall pockets!).
    for &tx in tabs_a {
        adds.push(
            cuboid(TAB_W.mm(), (TAB_DEPTH + 2.8).mm(), FLOOR_T.mm())
                .translate(
                    tx.mm(),
                    (inner - 0.5 * (TAB_DEPTH - 2.8)).mm(),
                    (0.5 * FLOOR_T).mm(),
                )
                .named("deck_lock_tab_a"),
        );
    }
    for &tx in tabs_b {
        adds.push(
            cuboid(TAB_W.mm(), (TAB_DEPTH + 2.8).mm(), FLOOR_T.mm())
                .translate(
                    tx.mm(),
                    (inner - 0.5 * (TAB_DEPTH - 2.8)).mm(),
                    (0.5 * FLOOR_T).mm(),
                )
                .mirror([0.0, 1.0, 0.0])
                .rotate(0.deg(), 0.deg(), angle_deg.deg())
                .named("deck_lock_tab_b"),
        );
    }

    Solid::union_all(&adds)
        .align(Align::Bottom, Bed::z0())
        .named("floor_deck")
}

// ---------------------------------------------------------------------------
// 9. Procedural Multi-Archetype 11th Edition Model Entrypoint
// ---------------------------------------------------------------------------

fn build_warhammer_terrain() -> BuildOutput {
    random_part("warhammer_terrain_11e", || {
        let arch_idx = rand::int("archetype", 0..=4);
        let order_idx = rand::int("order", 0..=1);
        // Default ruin_severity = 0.50 (battle-damaged ruin, matching OpenSCAD RUIN_SEVERITY=0.5);
        // choice 1 = 0.90 (heavily devastated barely-standing skeletal shell).
        let sev_idx = rand::int("ruin_severity", 0..=1);
        let ruin_severity = if sev_idx == 0 { 0.50 } else { 0.90 };
        let devastated = ruin_severity >= 0.75;

        let arch = match arch_idx {
            0 => Archetype::LargeL,
            1 => Archetype::AngledCenter,
            2 => Archetype::MediumCorner,
            3 => Archetype::LongWallStrip,
            _ => Archetype::ShortLightBarricade,
        };
        let order = if order_idx == 0 {
            Order::Cathedral
        } else {
            Order::Bastion
        };
        let solid_ground = if arch == Archetype::ShortLightBarricade {
            false
        } else {
            rand::bool("solid_ground")
        };

        if arch == Archetype::ShortLightBarricade {
            let footprint_poly = vec![[0.0, 0.0], [152.4, 0.0], [152.4, 50.8], [0.0, 50.8]];
            let barricade = build_short_light_barricade(114.0, order, devastated, 701);
            let asm_xform = RigidTransform::translation(19.0.mm(), 22.0.mm(), 0.mm());
            let asm = Assembly::new().add_solid(barricade, asm_xform);
            let plate = Plate::new().place(barricade, OnBed);
            check!(
                barricade,
                [
                    watertight(),
                    single_shell(),
                    no_floating_shells(),
                    no_sealed_voids(0.5.mm3()),
                    no_hanging_tips(),
                    no_hanging_islands(),
                    max_overhang(48.deg()),
                    min_bed_contact(500.mm2()),
                    within_footprint(footprint_poly, EDGE_MARGIN_MM.mm()),
                    fits_bed(),
                ]
            );
            return BuildOutput::new(asm, plate);
        }

        if arch == Archetype::LongWallStrip {
            let len_x = 198.0;
            let profile = if order == Order::Cathedral {
                RoofProfile::CathedralNaveGable {
                    h_peak: if devastated { 122.0 } else { 146.0 },
                    h_end: 26.0,
                }
            } else {
                RoofProfile::TwinTowerGatehouse {
                    h_tower: if devastated { 112.0 } else { 134.0 },
                    h_breach: 28.0,
                }
            };
            let wall = build_gothic_wing(&WingSpec {
                len_x,
                profile,
                order,
                ruin_severity,
                solid_ground,
                has_deck: false,
                deck_len: 0.0,
                tab_xs: &[],
                with_conduit: true,
                with_ladder: false,
                with_end_buttresses: true,
                seed: 451,
                tag: "linear_arcade",
            })
            .align(Align::Bottom, Bed::z0())
            .named("long_wall_strip");

            let footprint_poly = vec![[0.0, 0.0], [254.0, 0.0], [254.0, 63.5], [0.0, 63.5]];
            let asm = Assembly::new().add_solid(
                wall,
                RigidTransform::translation(28.0.mm(), 28.0.mm(), 0.mm()),
            );
            let plate = Plate::new().place(wall, OnBed);
            check!(
                wall,
                [
                    watertight(),
                    single_shell(),
                    no_floating_shells(),
                    no_sealed_voids(0.5.mm3()),
                    no_hanging_tips(),
                    no_hanging_islands(),
                    max_overhang(48.deg()),
                    min_bed_contact(900.mm2()),
                    within_footprint(footprint_poly, EDGE_MARGIN_MM.mm()),
                    fits_bed(),
                ]
            );
            return BuildOutput::new(asm, plate);
        }

        // L-shaped and 120°-angled corner ruins (LargeL, AngledCenter, MediumCorner).
        let (
            len_a,
            len_b,
            angle_deg,
            h_corner,
            prof_a,
            prof_b,
            deck_dims,
            footprint_poly,
            asm_origin,
            asm_rot,
        ) = match arch {
            Archetype::LargeL => {
                // Default sev=0.5 matches OpenSCAD RUIN_SEVERITY=0.5: tall shattered corner
                // + blown-open upper bays + dramatic <2" outer Wing A artillery breach!
                let hc = if devastated { 118.0 } else { 146.0 };
                (
                    154.0,
                    110.0,
                    90.0,
                    hc,
                    RoofProfile::WingWithBreach {
                        h_corner: hc,
                        prot_x: 98.0,
                        prot_h: if devastated {
                            FLOOR_Z + 12.0
                        } else {
                            FLOOR_Z + 28.0
                        },
                        breach_x: 120.0,
                        h_end: 24.0, // Dramatic < 2" blown-out outer wing breach!
                    },
                    RoofProfile::WingProtected {
                        h_corner: hc,
                        h_end: if devastated {
                            FLOOR_Z + 12.0
                        } else {
                            FLOOR_Z + 22.0
                        },
                    },
                    Some((102.0, 84.0, &[26.0, 72.0][..], &[26.0, 58.0][..])),
                    vec![[0.0, 0.0], [292.1, 0.0], [292.1, 177.8], [0.0, 177.8]],
                    [26.0, 26.0],
                    0.0,
                )
            }
            Archetype::AngledCenter => {
                let hc = if devastated { 116.0 } else { 146.0 };
                (
                    114.0,
                    122.0,
                    120.0,
                    hc,
                    RoofProfile::WingProtected {
                        h_corner: hc,
                        h_end: if devastated {
                            FLOOR_Z + 12.0
                        } else {
                            FLOOR_Z + 18.0
                        },
                    },
                    RoofProfile::WingWithBreach {
                        h_corner: hc,
                        prot_x: 80.0,
                        prot_h: if devastated {
                            FLOOR_Z + 12.0
                        } else {
                            FLOOR_Z + 20.0
                        },
                        breach_x: 96.0,
                        h_end: 24.0, // Dramatic < 2" blown-out outer wing breach!
                    },
                    Some((84.0, 76.0, &[24.0, 58.0][..], &[24.0, 52.0][..])),
                    vec![
                        [0.0, 0.0],
                        [292.1, 0.0],
                        [292.1, 203.2],
                        [266.7, 203.2],
                        [0.0, 50.8],
                    ],
                    [204.0, 26.0],
                    60.0,
                )
            }
            _ => {
                let hc = if devastated { 94.0 } else { 120.0 };
                (
                    96.0,
                    54.0,
                    90.0,
                    hc,
                    RoofProfile::WingWithBreach {
                        h_corner: hc,
                        prot_x: 54.0,
                        prot_h: if devastated { 52.0 } else { 72.0 },
                        breach_x: 72.0,
                        h_end: 24.0,
                    },
                    RoofProfile::WingProtected {
                        h_corner: hc,
                        h_end: if devastated { 48.0 } else { 70.0 },
                    },
                    None,
                    vec![[0.0, 0.0], [152.4, 0.0], [152.4, 101.6], [0.0, 101.6]],
                    [26.0, 25.0],
                    0.0,
                )
            }
        };

        let (has_deck, deck_a, deck_b, tabs_a, tabs_b) = match deck_dims {
            Some((da, db, ta, tb)) => (true, da, db, ta, tb),
            None => (false, 0.0, 0.0, &[][..], &[][..]),
        };

        let wing_a = build_gothic_wing(&WingSpec {
            len_x: len_a,
            profile: prof_a,
            order,
            ruin_severity,
            solid_ground,
            has_deck,
            deck_len: deck_a,
            tab_xs: tabs_a,
            with_conduit: order == Order::Bastion || !devastated,
            with_ladder: has_deck,
            with_end_buttresses: false,
            seed: 42 + arch_idx as u32 * 13,
            tag: "wing_a",
        });

        let wing_b = build_gothic_wing(&WingSpec {
            len_x: len_b,
            profile: prof_b,
            order,
            ruin_severity,
            solid_ground,
            has_deck,
            deck_len: deck_b,
            tab_xs: tabs_b,
            with_conduit: false,
            with_ladder: false,
            with_end_buttresses: false,
            seed: 137 + arch_idx as u32 * 17,
            tag: "wing_b",
        })
        .mirror([0.0, 1.0, 0.0])
        .rotate(0.deg(), 0.deg(), angle_deg.deg());

        // At ruin_severity >= 0.5, corner tower is battle-damaged/sheared (not a pristine cone).
        let corner_tower = build_corner_tower(h_corner, order, ruin_severity >= 0.45);

        let ruin = Solid::union_all(&[wing_a, wing_b, corner_tower])
            .align(Align::Bottom, Bed::z0())
            .named("gothic_ruin");

        let asm_xform = RigidTransform::from_parts(
            [asm_origin[0].mm(), asm_origin[1].mm(), 0.mm()],
            [0.deg(), 0.deg(), asm_rot.deg()],
        );
        let mut asm = Assembly::new().add_solid(ruin, asm_xform);

        if has_deck {
            let deck = build_detailed_floor_deck(deck_a, deck_b, angle_deg, tabs_a, tabs_b);
            let deck_asm_xform = RigidTransform::from_parts(
                [
                    asm_origin[0].mm(),
                    asm_origin[1].mm(),
                    (FLOOR_Z - FLOOR_T).mm(),
                ],
                [0.deg(), 0.deg(), asm_rot.deg()],
            );
            asm = asm.add_solid(deck, deck_asm_xform);

            let deck_plate_pos = if arch == Archetype::AngledCenter {
                RigidTransform::translation(32.mm(), 32.mm(), 0.mm())
            } else {
                RigidTransform::translation(28.mm(), 28.mm(), 0.mm())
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

/// Offsets a CCW convex 2D polygon inward by `margin` mm (half-plane intersection of
/// adjacent inset edges) and transforms it into ruin-local coordinates via inverse `asm_xform`.
fn local_safe_footprint(
    world_poly: &[[f64; 2]],
    margin: f64,
    asm_origin: [f64; 2],
    asm_rot_deg: f64,
) -> Vec<[f64; 2]> {
    let n = world_poly.len();
    let mut lines: Vec<([f64; 2], f64)> = Vec::with_capacity(n);
    for i in 0..n {
        let a = world_poly[i];
        let b = world_poly[(i + 1) % n];
        let dx = b[0] - a[0];
        let dy = b[1] - a[1];
        let len = (dx * dx + dy * dy).sqrt().max(1e-9);
        // Inward unit normal for CCW polygon is (-dy/len, dx/len)
        let nx = -dy / len;
        let ny = dx / len;
        let d = nx * a[0] + ny * a[1] + margin;
        lines.push(([nx, ny], d));
    }
    let mut inset = Vec::with_capacity(n);
    for i in 0..n {
        let (n1, d1) = lines[(i + n - 1) % n];
        let (n2, d2) = lines[i];
        let det = n1[0] * n2[1] - n1[1] * n2[0];
        if det.abs() > 1e-9 {
            let wx = (d1 * n2[1] - n1[1] * d2) / det;
            let wy = (n1[0] * d2 - d1 * n2[0]) / det;
            // Inverse transform into ruin-local frame
            let rx = wx - asm_origin[0];
            let ry = wy - asm_origin[1];
            let c = (-asm_rot_deg).to_radians().cos();
            let s = (-asm_rot_deg).to_radians().sin();
            inset.push([rx * c - ry * s, rx * s + ry * c]);
        }
    }
    inset
}

/// Builds any of the **5 official 11th Edition Warhammer 40,000 terrain archetypes**
/// with all randomized Gothic stylistic components (`Order::Cathedral`/`Bastion`,
/// `solid_ground` blind tracery vs open lancets, conduits, blast doors, access ladders,
/// buttresses, watchtowers, detailed Plunging Fire decks) — starting from an **intact**
/// structure and ruining it via deterministic `fabio::physics::blast_and_settle`!
fn build_warhammer_terrain_physics() -> BuildOutput {
    random_part("warhammer_terrain_11e_physics", || {
        let arch_idx = rand::int("archetype", 0..=4);
        let order_idx = rand::int("order", 0..=1);
        let solid_ground = rand::bool("solid_ground");
        let blast_seed_idx = rand::int("blast_seed", 0..=1);

        let arch = match arch_idx {
            0 => Archetype::LargeL,
            1 => Archetype::AngledCenter,
            2 => Archetype::MediumCorner,
            3 => Archetype::LongWallStrip,
            _ => Archetype::ShortLightBarricade,
        };
        let order = if order_idx == 0 {
            Order::Cathedral
        } else {
            Order::Bastion
        };
        let seed_base =
            40_100 + (arch_idx as u64) * 100 + (order_idx as u64) * 20 + (blast_seed_idx as u64);

        if arch == Archetype::ShortLightBarricade {
            let footprint_poly = vec![[0.0, 0.0], [152.4, 0.0], [152.4, 50.8], [0.0, 50.8]];
            let asm_origin = [19.0, 22.0];
            let intact = build_short_light_barricade(114.0, order, false, 701);
            let safe_fp =
                local_safe_footprint(&footprint_poly, EDGE_MARGIN_MM + 2.5, asm_origin, 0.0);
            let res = blast_and_settle(
                intact,
                &BlastConfig {
                    epicenter: [62.0, 4.0, 38.0],
                    vaporize_radius_mm: 13.0,
                    fracture_radius_mm: 36.0,
                    anchor_z_mm: 10.0,
                    cell_count: 34,
                    course_bias_z: 1.5,
                    blast_speed_mms: 340.0,
                    upward_lift: 0.16,
                    sim_seconds: 2.5,
                    min_shard_volume_mm3: 25.0,
                    embed_mm: 0.45,
                    footprint_polygon_mm: Some(safe_fp),
                    support_scree_mounds: true,
                    seed: seed_base,
                    ..BlastConfig::default()
                },
            );
            let barricade = res.ruined_solid.named("physics_short_barricade");
            let asm_xform =
                RigidTransform::translation(asm_origin[0].mm(), asm_origin[1].mm(), 0.mm());
            let asm = Assembly::new().add_solid(barricade, asm_xform);
            let plate = Plate::new()
                .place(barricade, Placement::Exact(RigidTransform::IDENTITY))
                .with_cooling(CoolingProfile::pla());
            check!(
                barricade,
                [
                    watertight(),
                    no_floating_shells(),
                    within_footprint(footprint_poly, EDGE_MARGIN_MM.mm()),
                    fits_bed(),
                ]
            );
            return BuildOutput::new(asm, plate);
        }

        if arch == Archetype::LongWallStrip {
            let len_x = 198.0;
            let footprint_poly = vec![[0.0, 0.0], [254.0, 0.0], [254.0, 63.5], [0.0, 63.5]];
            let asm_origin = [28.0, 28.0];
            // Start with an intact full-height Gothic nave / twin-tower gatehouse!
            let profile = if order == Order::Cathedral {
                RoofProfile::CathedralNaveGable {
                    h_peak: 146.0,
                    h_end: 96.0,
                }
            } else {
                RoofProfile::TwinTowerGatehouse {
                    h_tower: 134.0,
                    h_breach: 92.0,
                }
            };
            let intact = build_gothic_wing(&WingSpec {
                len_x,
                profile,
                order,
                ruin_severity: 0.0,
                solid_ground,
                has_deck: false,
                deck_len: 0.0,
                tab_xs: &[],
                with_conduit: true,
                with_ladder: false,
                with_end_buttresses: true,
                seed: 451,
                tag: "linear_arcade",
            })
            .align(Align::Bottom, Bed::z0());

            let safe_fp =
                local_safe_footprint(&footprint_poly, EDGE_MARGIN_MM + 2.5, asm_origin, 0.0);
            // Artillery shell impacts the right-center nave, blowing a jagged breach + settled rubble!
            let res = blast_and_settle(
                intact,
                &BlastConfig {
                    epicenter: [118.0, 6.0, 74.0],
                    vaporize_radius_mm: 22.0,
                    fracture_radius_mm: 64.0,
                    anchor_z_mm: 16.0,
                    cell_count: 50,
                    course_bias_z: 1.65,
                    blast_speed_mms: 400.0,
                    upward_lift: 0.18,
                    sim_seconds: 2.5,
                    min_shard_volume_mm3: 35.0,
                    embed_mm: 0.45,
                    footprint_polygon_mm: Some(safe_fp),
                    support_scree_mounds: true,
                    seed: seed_base,
                    ..BlastConfig::default()
                },
            );
            let wall = res.ruined_solid.named("physics_long_wall_strip");
            let asm = Assembly::new().add_solid(
                wall,
                RigidTransform::translation(asm_origin[0].mm(), asm_origin[1].mm(), 0.mm()),
            );
            let plate = Plate::new()
                .place(wall, Placement::Exact(RigidTransform::IDENTITY))
                .with_cooling(CoolingProfile::pla());
            check!(
                wall,
                [
                    watertight(),
                    no_floating_shells(),
                    within_footprint(footprint_poly, EDGE_MARGIN_MM.mm()),
                    fits_bed(),
                ]
            );
            return BuildOutput::new(asm, plate);
        }

        // L-shaped and 120°-angled corner ruins (LargeL, AngledCenter, MediumCorner).
        let (
            len_a,
            len_b,
            angle_deg,
            h_corner,
            deck_dims,
            footprint_poly,
            asm_origin,
            asm_rot,
            blasts,
            keepout_boxes,
        ) = match arch {
            Archetype::LargeL => {
                let fp = vec![[0.0, 0.0], [292.1, 0.0], [292.1, 177.8], [0.0, 177.8]];
                let orig = [26.0, 26.0];
                let safe_fp = local_safe_footprint(&fp, EDGE_MARGIN_MM + 3.0, orig, 0.0);
                // Protect the entire Z=82mm Plunging Fire deck ledger + locking pockets + ladder mount!
                let protected = vec![
                    (
                        [-14.0, -14.0, 0.0],
                        [108.0, WALL_T + LEDGE_W + 6.0, FLOOR_Z + 10.0],
                    ),
                    (
                        [-14.0, -14.0, 0.0],
                        [WALL_T + LEDGE_W + 6.0, 90.0, FLOOR_Z + 10.0],
                    ),
                ];
                let ko = vec![([22.0, 22.0, 0.0], [136.0, 118.0, 30.0])];
                (
                    154.0,
                    110.0,
                    90.0,
                    146.0,
                    Some((102.0, 84.0, &[26.0, 72.0][..], &[26.0, 58.0][..])),
                    fp,
                    orig,
                    0.0,
                    vec![BlastConfig {
                        epicenter: [136.0, 8.0, 108.0],
                        vaporize_radius_mm: 24.0,
                        fracture_radius_mm: 72.0,
                        anchor_z_mm: 16.0,
                        cell_count: 50,
                        course_bias_z: 1.65,
                        blast_speed_mms: 440.0,
                        upward_lift: 0.20,
                        sim_seconds: 2.5,
                        min_shard_volume_mm3: 35.0,
                        embed_mm: 0.45,
                        footprint_polygon_mm: Some(safe_fp),
                        protected_boxes: protected,
                        keepout_boxes: ko.clone(),
                        support_scree_mounds: true,
                        seed: seed_base,
                        ..BlastConfig::default()
                    }],
                    ko,
                )
            }
            Archetype::AngledCenter => {
                let fp = vec![
                    [0.0, 0.0],
                    [292.1, 0.0],
                    [292.1, 203.2],
                    [266.7, 203.2],
                    [0.0, 50.8],
                ];
                let orig = [204.0, 26.0];
                let rot = 60.0;
                let safe_fp = local_safe_footprint(&fp, EDGE_MARGIN_MM + 3.0, orig, rot);
                // Protect both 120°-angled deck ledgers (wing A along +X, wing B along 120°)!
                let protected = vec![
                    (
                        [-16.0, -14.0, 0.0],
                        [92.0, WALL_T + LEDGE_W + 6.0, FLOOR_Z + 10.0],
                    ),
                    ([-60.0, -14.0, 0.0], [20.0, 86.0, FLOOR_Z + 10.0]),
                ];
                let ko = vec![([-40.0, 24.0, 0.0], [125.0, 118.0, 30.0])];
                (
                    114.0,
                    122.0,
                    120.0,
                    146.0,
                    Some((84.0, 76.0, &[24.0, 58.0][..], &[24.0, 52.0][..])),
                    fp,
                    orig,
                    rot,
                    vec![BlastConfig {
                        epicenter: [-54.0, 92.0, 92.0],
                        vaporize_radius_mm: 20.0,
                        fracture_radius_mm: 64.0,
                        anchor_z_mm: 16.0,
                        cell_count: 48,
                        course_bias_z: 1.65,
                        blast_speed_mms: 420.0,
                        upward_lift: 0.20,
                        sim_seconds: 2.5,
                        min_shard_volume_mm3: 35.0,
                        embed_mm: 0.45,
                        footprint_polygon_mm: Some(safe_fp),
                        protected_boxes: protected,
                        keepout_boxes: ko.clone(),
                        support_scree_mounds: true,
                        seed: seed_base,
                        ..BlastConfig::default()
                    }],
                    ko,
                )
            }
            _ => {
                // MediumCorner (6" × 4" / 152.4 × 101.6 mm)
                let fp = vec![[0.0, 0.0], [152.4, 0.0], [152.4, 101.6], [0.0, 101.6]];
                let orig = [26.0, 25.0];
                let safe_fp = local_safe_footprint(&fp, EDGE_MARGIN_MM + 3.0, orig, 0.0);
                (
                    96.0,
                    54.0,
                    90.0,
                    120.0,
                    None,
                    fp,
                    orig,
                    0.0,
                    vec![BlastConfig {
                        epicenter: [76.0, 8.0, 74.0],
                        vaporize_radius_mm: 18.0,
                        fracture_radius_mm: 56.0,
                        anchor_z_mm: 14.0,
                        cell_count: 46,
                        course_bias_z: 1.65,
                        blast_speed_mms: 410.0,
                        upward_lift: 0.20,
                        sim_seconds: 2.5,
                        min_shard_volume_mm3: 30.0,
                        embed_mm: 0.45,
                        footprint_polygon_mm: Some(safe_fp),
                        support_scree_mounds: true,
                        seed: seed_base,
                        ..BlastConfig::default()
                    }],
                    Vec::new(),
                )
            }
        };
        let _ = keepout_boxes;

        let (has_deck, deck_a, deck_b, tabs_a, tabs_b) = match deck_dims {
            Some((da, db, ta, tb)) => (true, da, db, ta, tb),
            None => (false, 0.0, 0.0, &[][..], &[][..]),
        };

        // Start from INTACT full-height Gothic wings with all randomized stylistic features!
        let wing_a = build_gothic_wing(&WingSpec {
            len_x: len_a,
            profile: RoofProfile::WingProtected {
                h_corner,
                h_end: h_corner - 6.0,
            },
            order,
            ruin_severity: 0.0,
            solid_ground,
            has_deck,
            deck_len: deck_a,
            tab_xs: tabs_a,
            with_conduit: true,
            with_ladder: has_deck,
            with_end_buttresses: false,
            seed: 42 + arch_idx as u32 * 13,
            tag: "wing_a",
        });

        let wing_b = build_gothic_wing(&WingSpec {
            len_x: len_b,
            profile: RoofProfile::WingProtected {
                h_corner,
                h_end: h_corner - 6.0,
            },
            order,
            ruin_severity: 0.0,
            solid_ground,
            has_deck,
            deck_len: deck_b,
            tab_xs: tabs_b,
            with_conduit: false,
            with_ladder: false,
            with_end_buttresses: false,
            seed: 137 + arch_idx as u32 * 17,
            tag: "wing_b",
        })
        .mirror([0.0, 1.0, 0.0])
        .rotate(0.deg(), 0.deg(), angle_deg.deg());

        let corner_tower = build_corner_tower(h_corner, order, false);
        let mut ruin =
            Solid::union_all(&[wing_a, wing_b, corner_tower]).align(Align::Bottom, Bed::z0());

        for cfg in &blasts {
            ruin = blast_and_settle(ruin, cfg).ruined_solid;
        }
        let ruin = ruin.named("gothic_physics_ruin");

        let asm_xform = RigidTransform::from_parts(
            [asm_origin[0].mm(), asm_origin[1].mm(), 0.mm()],
            [0.deg(), 0.deg(), asm_rot.deg()],
        );
        let mut asm = Assembly::new().add_solid(ruin, asm_xform);

        if has_deck {
            let deck = build_detailed_floor_deck(deck_a, deck_b, angle_deg, tabs_a, tabs_b);
            let deck_asm_xform = RigidTransform::from_parts(
                [
                    asm_origin[0].mm(),
                    asm_origin[1].mm(),
                    (FLOOR_Z - FLOOR_T).mm(),
                ],
                [0.deg(), 0.deg(), asm_rot.deg()],
            );
            asm = asm.add_solid(deck, deck_asm_xform);

            let deck_plate_pos = if arch == Archetype::AngledCenter {
                RigidTransform::translation(32.mm(), 32.mm(), 0.mm())
            } else {
                RigidTransform::translation(28.mm(), 28.mm(), 0.mm())
            };
            let plate = Plate::new()
                .place(ruin, Placement::Exact(RigidTransform::IDENTITY))
                .place(deck, Placement::Exact(deck_plate_pos))
                .with_cooling(CoolingProfile::pla());

            check!(
                ruin,
                [
                    watertight(),
                    no_floating_shells(),
                    min_plate_clearance(3.0.mm()),
                    within_footprint(footprint_poly, EDGE_MARGIN_MM.mm()),
                    fits_bed(),
                ]
            );
            BuildOutput::new(asm, plate)
        } else {
            let plate = Plate::new()
                .place(ruin, Placement::Exact(RigidTransform::IDENTITY))
                .with_cooling(CoolingProfile::pla());
            check!(
                ruin,
                [
                    watertight(),
                    no_floating_shells(),
                    within_footprint(footprint_poly, EDGE_MARGIN_MM.mm()),
                    fits_bed(),
                ]
            );
            BuildOutput::new(asm, plate)
        }
    })
}

fn run_physics_archetype_showcase(
    printer: &Printer,
    out_dir: &std::path::Path,
    docs_dir: &std::path::Path,
) {
    // All 5 official 11th Edition archetypes with randomized stylistic orders & solid_ground!
    // Choice tape: [archetype (0..=4), order (0=Cathedral, 1=Bastion), solid_ground (0=open, 1=solid), blast_seed]
    let variants: [(&str, Vec<usize>, bool); 5] = [
        (
            "warhammer_physics_1_large_L_cathedral",
            vec![0, 0, 0, 0],
            true,
        ),
        (
            "warhammer_physics_2_angled_bastion",
            vec![1, 1, 1, 0],
            false,
        ),
        ("warhammer_physics_3_medium_corner", vec![2, 1, 0, 1], true),
        (
            "warhammer_physics_4_long_nave_strip",
            vec![3, 0, 1, 0],
            false,
        ),
        (
            "warhammer_physics_5_short_barricade",
            vec![4, 1, 0, 0],
            false,
        ),
    ];

    let rotate_z90 = |out: &BuildOutput| -> BuildOutput {
        let mut asm = out.assembly.clone();
        for inst in &mut asm.solids {
            inst.manifold = std::sync::Arc::new(inst.manifold.rotate(0.0, 0.0, 90.0));
        }
        BuildOutput::new(asm, out.plate.clone())
    };

    for (stem, choices, rot_ext) in variants {
        let tv = Instant::now();
        let sample = with_printer(printer.clone(), || {
            BuildOutput::eval(choices, build_warhammer_terrain_physics)
        });
        let rep = verify_build(&sample, printer);
        assert!(
            rep.passed,
            "{stem} failed verify_build:\n{}",
            rep.format_human(&sample.provenance)
        );
        let info = inspect_build(&sample, None);
        if stem.contains("short_barricade") {
            assert!(
                info.size_mm[2] <= 50.8,
                "{stem} height {:.1} mm exceeds 11th Ed 2\" (50.8 mm) Light terrain cap",
                info.size_mm[2]
            );
        }

        let threemf = out_dir.join(format!("{stem}.3mf"));
        export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
            .unwrap_or_else(|e| panic!("{stem} 3MF export failed: {e}"));
        let audit = validate_3mf_archive(&threemf)
            .unwrap_or_else(|e| panic!("{stem} 3MF audit failed: {e}"));
        let slicer_tag = match run_slicer_check(&threemf, None) {
            Some(sc) => {
                assert!(
                    sc.ok,
                    "{stem} failed {}:\n{}\n{}",
                    sc.slicer, sc.stdout_tail, sc.stderr_tail
                );
                format!("{}:OK", sc.slicer)
            }
            None => "slicer:SKIPPED".to_string(),
        };

        let view_out = if rot_ext {
            rotate_z90(&sample)
        } else {
            sample.clone()
        };
        render_assembly_single(
            &view_out,
            ViewKind::Iso,
            None,
            1024,
            docs_dir.join(format!("{stem}.png")),
        )
        .expect("physics hero iso render");
        render_assembly_sheet(
            &sample,
            None,
            1024,
            docs_dir.join(format!("{stem}_sheet.png")),
        )
        .expect("physics 4-view sheet render");

        println!(
            "[PHYSICS-40K OK] {stem:<38} {:.2}s | plate={:.1}x{:.1}x{:.1}mm | tris={:<6} | {slicer_tag}",
            tv.elapsed().as_secs_f64(),
            info.size_mm[0],
            info.size_mm[1],
            info.size_mm[2],
            audit.total_triangles
        );
    }
}

fn main() {
    let mut printer = fdm::default_04mm();
    printer.name = "fdm-220mm".to_string();
    printer.bed_size = [220.mm(), 220.mm(), 250.mm()];

    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/examples");
    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    std::fs::create_dir_all(&out_dir).expect("create target/examples");
    std::fs::create_dir_all(&docs_dir).expect("create docs/examples");

    if std::env::args().any(|a| a == "--physics-only") {
        run_physics_archetype_showcase(&printer, &out_dir, &docs_dir);
        return;
    }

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
        "warhammer_terrain 11e DST: {:?} passed={} states_verified={}/{} in {:.2}s",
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
        if let Some(fail) = &dst.first_failure {
            eprintln!("FIRST FAILURE choices={:?}:", fail.choices);
            for out in &fail.report.outcomes {
                if out.is_fail() {
                    eprintln!(
                        "  FAIL {}: {} culprits={:?} region={:?}",
                        out.check_name, out.message, out.culprit_spans, out.region
                    );
                }
            }
        }
        std::process::exit(1);
    }
    assert_eq!(dst.mode, DstMode::Exhaustive);
    assert_eq!(dst.states_verified, 36);

    for order in 0..2 {
        for sev in 0..2 {
            let bar = with_printer(printer.clone(), || {
                BuildOutput::eval(vec![4, order, sev], build_warhammer_terrain)
            });
            let info = inspect_build(&bar, None);
            assert!(
                info.size_mm[2] <= 50.8,
                "ShortLightBarricade height {:.1} mm exceeds 11th Ed 2\" (50.8 mm) Light terrain limit!",
                info.size_mm[2]
            );
        }
    }

    // Default ruin_severity = 0.50 (choice 0) + devastated 0.90 (choice 1) across all 5 archetypes!
    let variants: [(&str, Vec<usize>); 5] = [
        // [archetype, order, ruin_severity(0=0.50, 1=0.90), (solid_ground)]
        ("warhammer_terrain_1_large_L_cathedral", vec![0, 0, 0, 0]),
        ("warhammer_terrain_2_angled_bastion", vec![1, 1, 0, 0]),
        ("warhammer_terrain_3_medium_shattered", vec![2, 1, 1, 0]),
        ("warhammer_terrain_4_long_nave_strip", vec![3, 0, 0, 0]),
        ("warhammer_terrain_5_short_barricade", vec![4, 1, 0]),
    ];

    for (stem, choices) in variants {
        let tv = Instant::now();
        let sample = with_printer(printer.clone(), || {
            BuildOutput::eval(choices, build_warhammer_terrain)
        });
        let info = inspect_build(&sample, Some(10.0));
        println!(
            "{stem}: parts={} shells={} plate={:.1}x{:.1}x{:.1}mm vol={:.0}mm3 tris={} ({:.0}ms)",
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
        render_assembly_sheet(&sample, None, 1024, &doc_png)
            .expect("assembled sheet render should succeed");
    }

    let rotate_z90 = |out: &BuildOutput| -> BuildOutput {
        let mut asm = out.assembly.clone();
        for inst in &mut asm.solids {
            inst.manifold = std::sync::Arc::new(inst.manifold.rotate(0.0, 0.0, 90.0));
        }
        BuildOutput::new(asm, out.plate.clone())
    };

    let cathedral = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![0, 0, 0, 0], build_warhammer_terrain)
    });
    let cathedral_ext_view = rotate_z90(&cathedral);
    let hero_cat_ext = docs_dir.join("warhammer_terrain_hero_cathedral_iso.png");
    let hero_cat_int = docs_dir.join("warhammer_terrain_hero_cathedral_interior.png");
    render_assembly_single(&cathedral_ext_view, ViewKind::Iso, None, 960, &hero_cat_ext)
        .expect("cathedral exterior iso should succeed");
    render_assembly_single(&cathedral, ViewKind::IsoBack, None, 960, &hero_cat_int)
        .expect("cathedral interior iso should succeed");

    let cathedral_dev = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![0, 0, 1, 0], build_warhammer_terrain)
    });
    let cathedral_dev_ext_view = rotate_z90(&cathedral_dev);
    let hero_cat_dev = docs_dir.join("warhammer_terrain_hero_cathedral_devastated.png");
    render_assembly_single(
        &cathedral_dev_ext_view,
        ViewKind::Iso,
        None,
        960,
        &hero_cat_dev,
    )
    .expect("cathedral devastated iso should succeed");

    let bastion = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![1, 1, 0, 0], build_warhammer_terrain)
    });
    let hero_bas_ext = docs_dir.join("warhammer_terrain_hero_bastion_iso.png");
    render_assembly_single(&bastion, ViewKind::Iso, None, 960, &hero_bas_ext)
        .expect("bastion exterior iso should succeed");

    let plate_png = out_dir.join("warhammer_terrain_flat_pack_plate.png");
    let cut_png = out_dir.join("warhammer_terrain_cutaway.png");
    let threemf = out_dir.join("warhammer_terrain_large_L.3mf");
    render_sheet(&cathedral, None, None, 768, &plate_png).expect("flat-pack render should succeed");
    render_single(
        &cathedral,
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
    let exp = export_3mf(&cathedral.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!(
        "wrote assembled heroes + {} ({} bytes, {} tris)",
        threemf.display(),
        exp.bytes,
        exp.triangle_count
    );

    // Also run the 5-archetype physics-blasted 11th Edition showcase!
    run_physics_archetype_showcase(&printer, &out_dir, &docs_dir);
}
