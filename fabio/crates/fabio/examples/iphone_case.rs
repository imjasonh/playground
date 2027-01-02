//! Parametric iPhone cross-stitch case across 4 iPhone models
//! (13 mini, 15, 16 Pro, 16 Pro Max), 2 backplate stitch lattices (Square Aida
//! & Hexagonal honeycomb), 2 stitch pitches, and optional MagSafe ring pocket.
//!
//! Features:
//! - 45° self-supporting inward screen-retaining bezel lip (`0.80 mm` overhang)
//!   verified via `retains_keepout("phone_body_keepout", 0.45.mm())`
//! - `0.70 mm` recessed inner cross-stitch thread pocket so embroidery floss backs
//!   and knots sit flush without pushing the phone out
//! - Per-model button & port coordinates (`PhoneSpec`) with 45° outer finger-access
//!   chamfers and a beveled capacitive Camera Control swipe funnel on 16 Pro / Pro Max
//! - Companion press-fit raised camera-lens protection bezel ring on the same build
//!   plate (contrasting `Filament` accent) shielding protruding camera lenses
//! - Recessed `0.60 mm` inner MagSafe steel/magnet ring pocket (1.0 mm membrane)
//! - `0.80 mm` 45° bottom comfort chamfer, `0.40 mm` top rim bevel, 20-segment corners,
//!   and `ModifierSettings::solid_reinforcement()` on fragile port/button pillars
//! - Exhaustive DST verification across all 32 variants, Paranoid 3MF export,
//!   live `prusa-slicer` check, and true-color 4-view + cutaway PNG renders.
//!
//! Run:
//!   cargo run --release --package fabio --example iphone_case

use fabio::export::{ValidationLevel, export_3mf, run_slicer_check, validate_3mf_archive};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::{CutPlane, ViewKind, render_sheet, render_single};
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;
use std::time::Instant;

#[derive(Clone, Copy, Debug)]
struct PhoneSpec {
    name: &'static str,
    width: f64,
    height: f64,
    depth: f64,
    corner_r: f64,
    cam_w: f64,
    cam_h: f64,
    cam_r: f64,
    cam_inset: f64,
    /// Camera lens protrusion past the back glass (used to size the raised camera bezel ring).
    cam_protrusion: f64,
    /// Per-model button & port geometry (distances from top/bottom edges in mm).
    action_from_top: f64,
    action_len: f64,
    vol_up_from_top: f64,
    vol_down_from_top: f64,
    power_from_top: f64,
    power_len: f64,
    cam_ctrl_from_bottom: Option<f64>,
    port_w: f64,
    port_h: f64,
    speaker_offset_x: f64,
}

const IPHONE_MODELS: [PhoneSpec; 4] = [
    PhoneSpec {
        name: "iPhone 13 mini",
        width: 64.2,
        height: 131.5,
        depth: 7.65,
        corner_r: 10.5,
        cam_w: 28.5,
        cam_h: 29.5,
        cam_r: 6.5,
        cam_inset: 4.5,
        cam_protrusion: 3.5,
        action_from_top: 26.5,
        action_len: 6.4, // physical mute switch
        vol_up_from_top: 38.5,
        vol_down_from_top: 50.5,
        power_from_top: 44.0,
        power_len: 11.4,
        cam_ctrl_from_bottom: None,
        port_w: 11.2, // Lightning connector
        port_h: 5.6,
        speaker_offset_x: 16.0,
    },
    PhoneSpec {
        name: "iPhone 15",
        width: 71.6,
        height: 147.6,
        depth: 7.80,
        corner_r: 11.5,
        cam_w: 31.0,
        cam_h: 32.0,
        cam_r: 7.5,
        cam_inset: 4.8,
        cam_protrusion: 3.6,
        action_from_top: 30.0,
        action_len: 7.0,
        vol_up_from_top: 44.0,
        vol_down_from_top: 57.5,
        power_from_top: 49.0,
        power_len: 11.6,
        cam_ctrl_from_bottom: None,
        port_w: 11.8, // USB-C (stays <= 12 mm max_bridge, chamfered outer funnel to 13.6 mm)
        port_h: 6.4,
        speaker_offset_x: 19.5,
    },
    PhoneSpec {
        name: "iPhone 16 Pro",
        width: 71.5,
        height: 149.6,
        depth: 8.25,
        corner_r: 12.0,
        cam_w: 36.5,
        cam_h: 38.0,
        cam_r: 8.5,
        cam_inset: 5.0,
        cam_protrusion: 4.1,
        action_from_top: 31.0,
        action_len: 7.2,
        vol_up_from_top: 45.0,
        vol_down_from_top: 58.5,
        power_from_top: 50.0,
        power_len: 11.6,
        cam_ctrl_from_bottom: Some(42.0),
        port_w: 11.8,
        port_h: 6.4,
        speaker_offset_x: 19.5,
    },
    PhoneSpec {
        name: "iPhone 16 Pro Max",
        width: 77.6,
        height: 163.0,
        depth: 8.25,
        corner_r: 12.5,
        cam_w: 36.5,
        cam_h: 38.0,
        cam_r: 8.5,
        cam_inset: 5.2,
        cam_protrusion: 4.1,
        action_from_top: 33.5,
        action_len: 7.2,
        vol_up_from_top: 48.0,
        vol_down_from_top: 62.0,
        power_from_top: 55.0,
        power_len: 11.6,
        cam_ctrl_from_bottom: Some(46.5),
        port_w: 11.8,
        port_h: 6.4,
        speaker_offset_x: 21.5,
    },
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StitchPattern {
    Square,
    Hex,
}

const CLEARANCE_MM: f64 = 0.25;
const WALL_MM: f64 = 1.8;
const BACK_T_MM: f64 = 1.6;
/// Recessed inner clearance pocket below the phone back glass for embroidery floss tails/knots.
const THREAD_RECESS_MM: f64 = 0.70;
/// 45° self-supporting inward bezel lip overhanging above the phone's front screen perimeter.
const RETAIN_LIP_MM: f64 = 0.80;
const LIP_STRAIGHT_MM: f64 = 0.60;
const OUTER_BOT_CHAMFER_MM: f64 = 0.80;
const OUTER_TOP_CHAMFER_MM: f64 = 0.40;
const CORNER_SEGS: i32 = 20;
const CAM_SEGS: i32 = 12;

/// Builds a horizontal pill/stadium cutout penetrating a left/right (`±X`) side wall,
/// plus a 45° outer finger-access chamfer funnel (`outer_sign` = `-1.0` for left wall, `+1.0` for right).
fn side_wall_slot(
    wall_outer_x: f64,
    outer_sign: f64,
    y_pos: f64,
    z_pos: f64,
    len_y: f64,
    height_z: f64,
    chamfer: f64,
) -> Void {
    let depth_x = WALL_MM + 3.0;
    let wall_mid_x = wall_outer_x - outer_sign * 0.5 * WALL_MM;
    let core_sec = stadium_section(len_y.mm(), height_z.mm(), 8);
    let core = extrude(&core_sec, depth_x.mm())
        .translate(0.mm(), 0.mm(), (-0.5 * depth_x).mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate(wall_mid_x.mm(), y_pos.mm(), z_pos.mm());

    if chamfer <= 0.05 {
        return core.as_void();
    }
    // 45° outer finger-access funnel widening from inner slot to +2*chamfer at outer wall face.
    let thin = 0.04;
    let inner_s = extrude(&core_sec, thin.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate(
            (wall_outer_x - outer_sign * chamfer).mm(),
            y_pos.mm(),
            z_pos.mm(),
        );
    let outer_sec = stadium_section(
        (len_y + 2.0 * chamfer).mm(),
        (height_z + 2.0 * chamfer).mm(),
        8,
    );
    let outer_s = extrude(&outer_sec, thin.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate(
            (wall_outer_x + outer_sign * 0.4).mm(),
            y_pos.mm(),
            z_pos.mm(),
        );
    let funnel = Solid::hull(&[inner_s, outer_s]);
    core.union(funnel).as_void()
}

/// Builds a horizontal pill/stadium cutout penetrating the bottom (`-Y`) wall
/// with a 45° outer cable-plug chamfer funnel.
fn bottom_wall_slot(
    x_pos: f64,
    wall_outer_y: f64,
    z_pos: f64,
    width_x: f64,
    height_z: f64,
    chamfer: f64,
) -> Void {
    let depth_y = WALL_MM + 3.0;
    let wall_mid_y = wall_outer_y + 0.5 * WALL_MM;
    let core_sec = stadium_section(width_x.mm(), height_z.mm(), 8);
    let core = extrude(&core_sec, depth_y.mm())
        .translate(0.mm(), 0.mm(), (-0.5 * depth_y).mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(x_pos.mm(), wall_mid_y.mm(), z_pos.mm());

    if chamfer <= 0.05 {
        return core.as_void();
    }
    let thin = 0.04;
    let inner_s = extrude(&core_sec, thin.mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(x_pos.mm(), (wall_outer_y + chamfer).mm(), z_pos.mm());
    let outer_sec = stadium_section(
        (width_x + 2.0 * chamfer).mm(),
        (height_z + 2.0 * chamfer).mm(),
        8,
    );
    let outer_s = extrude(&outer_sec, thin.mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(x_pos.mm(), (wall_outer_y - 0.4).mm(), z_pos.mm());
    let funnel = Solid::hull(&[inner_s, outer_s]);
    core.union(funnel).as_void()
}

struct StitchLayout {
    spec: PhoneSpec,
    pattern: StitchPattern,
    pitch: f64,
    magsafe_ring: bool,
    inner_w: f64,
    inner_h: f64,
    inner_r: f64,
    cam_cx: f64,
    cam_cy: f64,
    cam_cut_w: f64,
    cam_cut_h: f64,
    cam_cut_r: f64,
}

fn magsafe_center_y(spec: PhoneSpec) -> f64 {
    if spec.height < 140.0 { -4.0 } else { 0.0 }
}

fn generate_stitch_holes(cfg: &StitchLayout) -> Vec<CrossSection> {
    // Keep uniform printable webs >= 1.2 mm (>= 3x 0.4 mm nozzle) between adjacent stitch holes.
    let web = if cfg.pitch >= 3.8 { 1.3 } else { 1.2 };
    let (base_hole, bound_r) = match cfg.pattern {
        StitchPattern::Square => {
            let side = (cfg.pitch - web).max(1.2);
            (
                rect_section(side.mm(), side.mm()),
                side * std::f64::consts::FRAC_1_SQRT_2,
            )
        }
        StitchPattern::Hex => {
            // Pointy-top hexagon (30 deg rotation) aligns flat edges perpendicular
            // to the 60-degree hex lattice neighbors for uniform `web` wall thickness.
            let flat_to_flat = (cfg.pitch - web).max(1.2);
            let circum_r = flat_to_flat / 3.0_f64.sqrt();
            (
                regular_polygon_section(6, circum_r.mm(), 30.deg()),
                circum_r,
            )
        }
    };

    let raw_pts = match cfg.pattern {
        StitchPattern::Square => {
            square_grid_points(cfg.inner_w.mm(), cfg.inner_h.mm(), cfg.pitch.mm())
        }
        StitchPattern::Hex => hex_grid_points(cfg.inner_w.mm(), cfg.inner_h.mm(), cfg.pitch.mm()),
    };

    // Keep stitch holes inside the recessed thread pocket (2.6 mm inside inner perimeter rail)
    // and outside the camera reinforcement collar.
    let edge_margin = bound_r + 2.8;
    let cam_margin = bound_r + 2.6;
    let mag_inner = 21.8 - bound_r - 1.2;
    let mag_outer = 28.6 + bound_r + 1.2;
    let mag_cy = magsafe_center_y(cfg.spec);

    let mut holes = Vec::with_capacity(raw_pts.len());
    for [x, y] in raw_pts {
        if sdf_rounded_rect(x, y, 0.0, 0.0, cfg.inner_w, cfg.inner_h, cfg.inner_r) > -edge_margin {
            continue;
        }
        if sdf_rounded_rect(
            x,
            y,
            cfg.cam_cx,
            cfg.cam_cy,
            cfg.cam_cut_w,
            cfg.cam_cut_h,
            cfg.cam_cut_r,
        ) < cam_margin
        {
            continue;
        }
        if cfg.magsafe_ring {
            let r = x.hypot(y - mag_cy);
            if r > mag_inner && r < mag_outer {
                continue;
            }
        }
        holes.push(translate_section(&base_hole, x.mm(), y.mm()));
    }
    holes
}

/// Builds the outer case shell with a 0.80 mm 45° bottom comfort chamfer and 0.40 mm 45° top rim bevel.
fn build_chamfered_outer_shell(outer_w: f64, outer_h: f64, outer_r: f64, total_h: f64) -> Solid {
    let thin = 0.04;
    let full = rounded_rect_section(outer_w.mm(), outer_h.mm(), outer_r.mm(), CORNER_SEGS);
    let bot = rounded_rect_section(
        (outer_w - 2.0 * OUTER_BOT_CHAMFER_MM).mm(),
        (outer_h - 2.0 * OUTER_BOT_CHAMFER_MM).mm(),
        (outer_r - OUTER_BOT_CHAMFER_MM).max(1.0).mm(),
        CORNER_SEGS,
    );
    let top = rounded_rect_section(
        (outer_w - 2.0 * OUTER_TOP_CHAMFER_MM).mm(),
        (outer_h - 2.0 * OUTER_TOP_CHAMFER_MM).mm(),
        (outer_r - OUTER_TOP_CHAMFER_MM).max(1.0).mm(),
        CORNER_SEGS,
    );

    let bot_chamfer = Solid::hull(&[
        extrude(&bot, thin.mm()),
        extrude(&full, thin.mm()).translate(0.mm(), 0.mm(), OUTER_BOT_CHAMFER_MM.mm()),
    ]);
    let mid_h = total_h - OUTER_BOT_CHAMFER_MM - OUTER_TOP_CHAMFER_MM;
    let mid =
        extrude(&full, (mid_h + thin).mm()).translate(0.mm(), 0.mm(), OUTER_BOT_CHAMFER_MM.mm());
    let top_chamfer = Solid::hull(&[
        extrude(&full, thin.mm()).translate(0.mm(), 0.mm(), (total_h - OUTER_TOP_CHAMFER_MM).mm()),
        extrude(&top, thin.mm()).translate(0.mm(), 0.mm(), (total_h - thin).mm()),
    ]);
    Solid::union_all(&[bot_chamfer, mid, top_chamfer])
}

/// Companion press-fit raised camera-lens protection bezel ring printed flat on `Z = 0`
/// next to the case (in a contrasting accent filament). Seats into the camera cutout from
/// the back and projects `>= 0.6 mm` past the phone's protruding camera lenses.
fn build_camera_bezel_ring(
    spec: PhoneSpec,
    cam_cut_w: f64,
    cam_cut_h: f64,
    cam_cut_r: f64,
) -> Solid {
    let bezel_wall = 1.8;
    let flange_w = 1.6;
    let clearance = 0.15;
    // Inner optical opening clears the camera island with 0.4 mm radial clearance.
    let open_w = spec.cam_w + 0.8;
    let open_h = spec.cam_h + 0.8;
    let open_r = spec.cam_r + 0.4;

    // Outer sleeve fits snugly inside cam_cut_w/h (cam_cut = spec.cam + 4.4 mm).
    let sleeve_w = cam_cut_w - 2.0 * clearance;
    let sleeve_h = cam_cut_h - 2.0 * clearance;
    let sleeve_r = (cam_cut_r - clearance).max(1.0);

    // Protruding back flange overlaps the backplate rim by flange_w and rises high enough
    // to shield spec.cam_protrusion + 0.6 mm above the back glass.
    let guard_h = (spec.cam_protrusion - BACK_T_MM + 0.7).max(2.0);
    let flange_outer_w = cam_cut_w + 2.0 * flange_w;
    let flange_outer_h = cam_cut_h + 2.0 * flange_w;
    let flange_outer_r = cam_cut_r + flange_w;
    let thin = 0.04;
    let ch = 0.6;

    // Guard ring with 45° outer comfort bevel at Z = 0 (printed face-down for crisp top face).
    let guard_bot = rounded_rect_section(
        (flange_outer_w - 2.0 * ch).mm(),
        (flange_outer_h - 2.0 * ch).mm(),
        (flange_outer_r - ch).max(1.0).mm(),
        CAM_SEGS,
    );
    let guard_full = rounded_rect_section(
        flange_outer_w.mm(),
        flange_outer_h.mm(),
        flange_outer_r.mm(),
        CAM_SEGS,
    );
    let guard_solid = Solid::union_all(&[
        Solid::hull(&[
            extrude(&guard_bot, thin.mm()),
            extrude(&guard_full, thin.mm()).translate(0.mm(), 0.mm(), ch.mm()),
        ]),
        extrude(&guard_full, (guard_h - ch).mm()).translate(0.mm(), 0.mm(), ch.mm()),
    ]);

    // Press-fit locating collar that slides into the case's camera cutout (thickness = BACK_T_MM - 0.2).
    let collar_h = (BACK_T_MM - 0.2).max(1.0);
    let collar_sec = rounded_rect_section(
        sleeve_w.max(open_w + 2.0 * bezel_wall).mm(),
        sleeve_h.max(open_h + 2.0 * bezel_wall).mm(),
        sleeve_r.mm(),
        CAM_SEGS,
    );
    let collar =
        extrude(&collar_sec, (collar_h + 0.2).mm()).translate(0.mm(), 0.mm(), (guard_h - 0.2).mm());

    let open_sec = rounded_rect_section(open_w.mm(), open_h.mm(), open_r.mm(), CAM_SEGS);
    let bore = extrude_void(&open_sec, (guard_h + collar_h + 2.0).mm()).translate(
        0.mm(),
        0.mm(),
        (-1.0).mm(),
    );

    guard_solid
        .union(collar)
        .subtract(bore)
        .named("camera_bezel_ring")
}

fn build_iphone_case() -> BuildOutput {
    random_part("iphone_case", || {
        let p = Printer::current();

        let model_idx = rand::int("model", 0..=3) as usize;
        let pattern_idx = rand::int("pattern", 0..=1);
        let pitch_mm = rand::choose("stitch_pitch", &[3.2, 4.0]);
        let magsafe_ring = rand::bool("magsafe_ring");

        let spec = IPHONE_MODELS[model_idx];
        let pattern = if pattern_idx == 0 {
            StitchPattern::Square
        } else {
            StitchPattern::Hex
        };

        let inner_w = spec.width + 2.0 * CLEARANCE_MM;
        let inner_h = spec.height + 2.0 * CLEARANCE_MM;
        let inner_r = spec.corner_r + CLEARANCE_MM;

        let outer_w = inner_w + 2.0 * WALL_MM;
        let outer_h = inner_h + 2.0 * WALL_MM;
        let outer_r = inner_r + WALL_MM;

        let phone_z0 = BACK_T_MM + THREAD_RECESS_MM;
        let z_lip_start = phone_z0 + spec.depth + 0.15;
        let total_h = z_lip_start + RETAIN_LIP_MM + LIP_STRAIGHT_MM;

        // Camera island cutout sits at top-right (+X, +Y) when viewing into the
        // screen cavity (top-left when viewing the back face). Sized to accept the
        // press-fit raised camera bezel ring (1.8 mm collar wall + 0.4 mm lens clearance).
        let cam_cut_w = spec.cam_w + 4.4;
        let cam_cut_h = spec.cam_h + 4.4;
        let cam_cut_r = spec.cam_r + 2.2;
        let cam_cx = 0.5 * spec.width - spec.cam_inset - 0.5 * spec.cam_w;
        let cam_cy = 0.5 * spec.height - spec.cam_inset - 0.5 * spec.cam_h;

        let outer_shell = build_chamfered_outer_shell(outer_w, outer_h, outer_r, total_h);

        // 1. Inner cavity void:
        //    - Recessed cross-stitch thread pocket (2.4 mm inset from inner perimeter) at Z = BACK_T_MM..phone_z0
        //    - Full phone body cavity at Z = phone_z0..z_lip_start
        //    - 45° inward screen-retaining bezel lip tapering by RETAIN_LIP_MM = 0.80 mm
        //    - Top screen opening through Z = total_h + 1.0
        let rail_w = 2.4;
        let thread_pocket_sec = rounded_rect_section(
            (inner_w - 2.0 * rail_w).mm(),
            (inner_h - 2.0 * rail_w).mm(),
            (inner_r - rail_w).max(2.0).mm(),
            CORNER_SEGS,
        );
        let thread_pocket = extrude(&thread_pocket_sec, (THREAD_RECESS_MM + 0.4).mm()).translate(
            0.mm(),
            0.mm(),
            BACK_T_MM.mm(),
        );

        let inner_sec = rounded_rect_section(inner_w.mm(), inner_h.mm(), inner_r.mm(), CORNER_SEGS);
        let lip_sec = rounded_rect_section(
            (inner_w - 2.0 * RETAIN_LIP_MM).mm(),
            (inner_h - 2.0 * RETAIN_LIP_MM).mm(),
            (inner_r - RETAIN_LIP_MM).max(2.0).mm(),
            CORNER_SEGS,
        );
        let thin = 0.04;
        let phone_cav = extrude(&inner_sec, (z_lip_start - phone_z0 + thin).mm()).translate(
            0.mm(),
            0.mm(),
            phone_z0.mm(),
        );
        let lip_taper = Solid::hull(&[
            extrude(&inner_sec, thin.mm()).translate(0.mm(), 0.mm(), z_lip_start.mm()),
            extrude(&lip_sec, thin.mm()).translate(
                0.mm(),
                0.mm(),
                (z_lip_start + RETAIN_LIP_MM).mm(),
            ),
        ]);
        let screen_opening = extrude(&lip_sec, (LIP_STRAIGHT_MM + 1.5).mm()).translate(
            0.mm(),
            0.mm(),
            (z_lip_start + RETAIN_LIP_MM).mm(),
        );
        let inner_cavity =
            Solid::union_all(&[thread_pocket, phone_cav, lip_taper, screen_opening]).as_void();

        // 2. Perforated cross-stitch holes + camera cutout through the backplate (single 2D boolean).
        let cam_sec = translate_section(
            &rounded_rect_section(cam_cut_w.mm(), cam_cut_h.mm(), cam_cut_r.mm(), CAM_SEGS),
            cam_cx.mm(),
            cam_cy.mm(),
        );
        let mut back_holes = generate_stitch_holes(&StitchLayout {
            spec,
            pattern,
            pitch: pitch_mm,
            magsafe_ring,
            inner_w,
            inner_h,
            inner_r,
            cam_cx,
            cam_cy,
            cam_cut_w,
            cam_cut_h,
            cam_cut_r,
        });
        back_holes.push(cam_sec);
        let back_holes_union = section_union(&back_holes);
        let back_perforations = extrude_void(&back_holes_union, (phone_z0 + 1.2).mm()).translate(
            0.mm(),
            0.mm(),
            (-0.6).mm(),
        );

        let mut cutouts: Vec<Void> = vec![inner_cavity, back_perforations];

        // 3. Optional 0.60 mm recessed inner MagSafe steel/magnet ring pocket (leaves 1.0 mm
        //    membrane behind an adhesive MagSafe ring for strong magnetic attachment).
        if magsafe_ring {
            let mag_cy = magsafe_center_y(spec);
            let mag_ring_sec = section_difference(
                &circle_section(27.6.mm().rad(), 48),
                &[circle_section(22.8.mm().rad(), 48)],
            );
            cutouts.push(
                extrude_void(&mag_ring_sec, 0.80.mm())
                    .translate(0.mm(), mag_cy.mm(), (BACK_T_MM - 0.60).mm())
                    .named("magsafe_inner_pocket"),
            );
        }

        // 4. Per-model side button & bottom port cutouts with 45° outer finger/plug chamfers.
        let wall_z = phone_z0 + 0.5 * spec.depth;
        let left_outer_x = -0.5 * outer_w;
        let right_outer_x = 0.5 * outer_w;
        let bot_outer_y = -0.5 * outer_h;
        let top_y = 0.5 * spec.height;
        let bot_y = -0.5 * spec.height;

        cutouts.push(
            bottom_wall_slot(0.0, bot_outer_y, wall_z, spec.port_w, spec.port_h, 0.9)
                .named("charging_port"),
        );
        cutouts.push(
            bottom_wall_slot(-spec.speaker_offset_x, bot_outer_y, wall_z, 7.2, 2.8, 0.5)
                .named("speaker_left"),
        );
        cutouts.push(
            bottom_wall_slot(spec.speaker_offset_x, bot_outer_y, wall_z, 7.2, 2.8, 0.5)
                .named("speaker_right"),
        );
        cutouts.push(
            side_wall_slot(
                left_outer_x,
                -1.0,
                top_y - spec.action_from_top,
                wall_z,
                spec.action_len,
                3.8,
                0.65,
            )
            .named("action_slot"),
        );
        cutouts.push(
            side_wall_slot(
                left_outer_x,
                -1.0,
                top_y - spec.vol_up_from_top,
                wall_z,
                10.4,
                3.8,
                0.65,
            )
            .named("vol_up_slot"),
        );
        cutouts.push(
            side_wall_slot(
                left_outer_x,
                -1.0,
                top_y - spec.vol_down_from_top,
                wall_z,
                10.4,
                3.8,
                0.65,
            )
            .named("vol_down_slot"),
        );
        cutouts.push(
            side_wall_slot(
                right_outer_x,
                1.0,
                top_y - spec.power_from_top,
                wall_z,
                spec.power_len,
                3.8,
                0.65,
            )
            .named("power_slot"),
        );

        if let Some(cc_from_bot) = spec.cam_ctrl_from_bottom {
            // 11.6 mm inner bridge (< 12 mm max_bridge) with wide 1.2 mm 45° outer swipe scoop
            // (14.0 mm × 6.6 mm outer opening) for capacitive zoom sliding.
            cutouts.push(
                side_wall_slot(
                    right_outer_x,
                    1.0,
                    bot_y + cc_from_bot,
                    wall_z,
                    11.6,
                    4.2,
                    1.2,
                )
                .named("camera_control_slot"),
            );
        }

        let case_body = outer_shell
            .subtract_all(&cutouts)
            .named(format!("iphone_case_{}", spec.name.replace(' ', "_")));

        // Companion press-fit raised camera bezel ring placed cleanly beside the case.
        let bezel_offset_x = 0.5 * outer_w + 0.5 * (cam_cut_w + 3.2) + 6.0;
        let cam_bezel = build_camera_bezel_ring(spec, cam_cut_w, cam_cut_h, cam_cut_r).translate(
            bezel_offset_x.mm(),
            0.mm(),
            0.mm(),
        );

        // Assembly KeepOuts: phone body seated on the perimeter rail (above the 0.70 mm stitch
        // thread pocket) + camera island optical cone.
        let phone_sec = rounded_rect_section(
            (spec.width - 0.1).mm(),
            (spec.height - 0.1).mm(),
            (spec.corner_r - 0.05).mm(),
            12,
        );
        let phone_ko = extrude(&phone_sec, spec.depth.mm())
            .translate(0.mm(), 0.mm(), (phone_z0 + 0.02).mm())
            .as_keepout()
            .named("phone_body_keepout");

        let cam_ko_sec = translate_section(
            &rounded_rect_section(
                (spec.cam_w - 0.4).mm(),
                (spec.cam_h - 0.4).mm(),
                (spec.cam_r - 0.2).mm(),
                8,
            ),
            cam_cx.mm(),
            cam_cy.mm(),
        );
        let cam_ko = extrude(&cam_ko_sec, (phone_z0 + 2.0).mm())
            .translate(0.mm(), 0.mm(), (-1.0).mm())
            .as_keepout()
            .named("camera_island_keepout");

        let asm = Assembly::new()
            .add_solid(case_body, RigidTransform::IDENTITY)
            .add_keepout(phone_ko, RigidTransform::IDENTITY)
            .add_keepout(cam_ko, RigidTransform::IDENTITY);

        check!(
            case_body,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                no_sealed_voids(0.5.mm3()),
                no_hanging_tips(),
                no_hanging_islands(),
                max_overhang(45.deg()),
                keepout_disjoint(),
                retains_keepout("phone_body_keepout", 0.45.mm()),
                min_bed_contact(1400.mm2()),
                min_wall_thickness(2 * p.nozzle),
                fits_bed(),
            ]
        );
        check!(
            cam_bezel,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                max_overhang(45.deg()),
                min_plate_clearance(4.0.mm()),
                fits_bed(),
                multicolor_valid(),
            ]
        );

        // Reinforce the fragile bottom USB-C port bridge and left-side button pillar zone.
        let port_mod = cuboid(24.mm(), (WALL_MM + 2.0).mm(), total_h.mm())
            .translate(
                0.mm(),
                (bot_outer_y + 0.5 * WALL_MM).mm(),
                (0.5 * total_h).mm(),
            )
            .named("port_bridge_reinforcement");
        let button_pillar_mod = cuboid((WALL_MM + 2.0).mm(), 48.mm(), total_h.mm())
            .translate(
                (left_outer_x + 0.5 * WALL_MM).mm(),
                (top_y - 45.0).mm(),
                (0.5 * total_h).mm(),
            )
            .named("button_pillar_reinforcement");

        let body_fil = Filament::from_hex(1, "Forest Green TPU", "#2E5A44").with_material("TPU");
        let bezel_fil =
            Filament::from_hex(2, "Metallic Gold PETG", "#D4AF37").with_material("PETG");

        let plate = Plate::new()
            .place_with_filament(
                case_body,
                Placement::Exact(RigidTransform::IDENTITY),
                body_fil,
            )
            .add_modifier_for_last(port_mod, ModifierSettings::solid_reinforcement())
            .add_modifier_for_last(button_pillar_mod, ModifierSettings::solid_reinforcement())
            .place_with_filament(
                cam_bezel,
                Placement::Exact(RigidTransform::IDENTITY),
                bezel_fil,
            );

        BuildOutput::new(asm, plate)
    })
}

fn main() {
    let printer = fdm::default_04mm();
    let t0 = Instant::now();
    let dst = verify_procedural(build_iphone_case, &printer, 2000, false);
    let elapsed = t0.elapsed();
    println!(
        "iphone_case DST: {:?} passed={} states_verified={}/{} in {:.2}s",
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
    assert_eq!(dst.states_verified, 32);

    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/examples");
    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    let variants: [(&str, Vec<usize>); 3] = [
        // [model, pattern, pitch_idx, magsafe]
        ("iphone_case_1_13mini_square", vec![0, 0, 0, 0]),
        ("iphone_case_2_15_hex", vec![1, 1, 0, 0]),
        ("iphone_case_3_16promax_hex_magsafe", vec![3, 1, 1, 1]),
    ];

    for (stem, choices) in variants {
        let tv = Instant::now();
        let sample = with_printer(printer.clone(), || {
            BuildOutput::eval(choices, build_iphone_case)
        });
        let info = inspect_build(&sample, Some(1.0));
        println!(
            "{stem}: size={:.1}x{:.1}x{:.1}mm vol={:.1}mm3 shells={} tris={} ({:.0}ms)",
            info.size_mm[0],
            info.size_mm[1],
            info.size_mm[2],
            info.volume_mm3,
            info.shell_count,
            info.triangle_count,
            tv.elapsed().as_secs_f64() * 1000.0
        );
        let doc_png = docs_dir.join(format!("{stem}.png"));
        with_printer(printer.clone(), || {
            render_sheet(&sample, None, None, 720, &doc_png).expect("sheet render should succeed");
        });
    }

    // Export cutaway + Paranoid-validated multi-color 3MF + live prusa-slicer check for 16 Pro Max.
    let sample = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![3, 1, 1, 1], build_iphone_case)
    });
    let cut_png = out_dir.join("iphone_case_cutaway.png");
    let threemf = out_dir.join("iphone_case_16promax_hex.3mf");
    with_printer(printer.clone(), || {
        render_single(
            &sample,
            None,
            ViewKind::Iso,
            Some(CutPlane {
                axis: 1,
                value: 0.0,
            }),
            640,
            &cut_png,
        )
        .expect("cutaway render should succeed");
    });
    let exp = with_printer(printer.clone(), || {
        export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
            .expect("3MF export should pass Paranoid validation")
    });
    let audit = validate_3mf_archive(&threemf).expect("3MF archive audit should pass");
    let slicer = run_slicer_check(&threemf, None);
    let slicer_label = match &slicer {
        Some(sc) if sc.ok => "prusa-slicer:OK",
        Some(sc) => {
            eprintln!("prusa-slicer failed: {:?}", sc.warnings);
            std::process::exit(1);
        }
        None => "prusa-slicer:not-installed",
    };
    println!(
        "wrote {} and {} ({} bytes, {} tris, slots={:?}, modifiers={}, {slicer_label})",
        cut_png.display(),
        threemf.display(),
        exp.bytes,
        exp.triangle_count,
        audit.extruder_slots,
        audit.modifier_parts,
    );
}
