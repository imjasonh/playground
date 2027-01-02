//! Parametric Library-Bound E-Reader Cover — Fabio port of `kindle-cover` (PR #927).
//!
//! 3-piece flat-printed hardcover Kindle / Kobo case joined by two standard
//! **1.75 mm filament** hinge pins inside the French grooves. Designed to print
//! **100% support-free on a Bambu Lab A1 mini (180 × 180 × 180 mm)** in two
//! low-profile plates (max Z ≤ 16 mm):
//!
//! - **Plate 1**: Front Cover (woven buckram relief, blind-stamped border,
//!   debossed parametric typography, optional 6 × 1.5 mm auto-wake magnet pocket)
//!   and Rounded Spine (4 raised 45°-chamfered hubs, call-number patch, debossed
//!   spine title, exact 45° self-supporting underside bevels).
//! - **Plate 2**: Back Cover + Integrated Compliant Snap-In Cradle (45° bezel
//!   lips, 2.4 mm outer base gussets, flexure relief slots, model-aware USB-C
//!   and power-button cutouts).
//!
//! Exercises:
//! - Multi-plate Bambu A1 mini layout (`Plate` + `min_plate_clearance`)
//! - 6 parametric e-reader presets (`Paperwhite 13/12/11`, `Kindle 2026/2024`, `Kobo Clara`)
//! - Watertight plain-weave buckram relief via `import_heightmap_grid`
//! - Debossed TrueType cover & spine typography via `text_void`
//! - Self-supporting horizontal 45° teardrop hinge bores (`teardrop_section`)
//!   with 0.55 mm 45° self-centering lead-in chamfers
//! - Zero-interference assembled book verification (`min_clearance`) in both
//!   closed (0°) and open (150°) poses + `KeepOut` e-reader fit check
//! - Exhaustive DST verification (`verify_procedural`) across all 6 presets,
//!   Paranoid 3MF export, `prusa-slicer` slicing check, and 4-view + hero PNG renders.
//!
//! Run:
//!   cargo run --release --package fabio --example kindle_case

use fabio::export::{ValidationLevel, export_3mf, run_slicer_check, validate_3mf_archive};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::{
    CutPlane, ViewKind, render_assembly_sheet, render_assembly_single, render_inserts_view,
    render_single,
};
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::f64::consts::PI;
use std::path::PathBuf;
use std::time::Instant;

// ---------------------------------------------------------------------------
// Printer Profile: Bambu Lab A1 mini (180 × 180 × 180 mm, 0.4 mm nozzle)
// ---------------------------------------------------------------------------

fn bambu_a1_mini() -> Printer {
    Printer {
        name: "bambu-a1-mini-0.4mm".to_string(),
        nozzle: 0.4.mm(),
        layer_h: 0.16.mm(),
        max_overhang: 45.deg(),
        min_wall: 1.2.mm(),
        max_bridge: 12.mm(),
        bed_size: [180.mm(), 180.mm(), 180.mm()],
        default_clearance: 0.25.mm(),
    }
}

// ---------------------------------------------------------------------------
// Device Presets
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PowerPos {
    SideRight,
    Bottom,
    None,
}

#[derive(Clone, Copy, Debug)]
struct DeviceSpec {
    label: &'static str,
    width: f64,
    height: f64,
    thickness: f64,
    corner_r: f64,
    pwr_pos: PowerPos,
    pwr_offset: f64,
    usb_offset: f64,
    /// Distance of the device's Hall-effect auto-wake sensor inward from its fore-edge (right).
    hall_sensor_from_fore: f64,
    /// Distance of the device's Hall-effect auto-wake sensor upward from its bottom edge.
    hall_sensor_from_bottom: f64,
}

const DEVICE_PRESETS: [DeviceSpec; 6] = [
    DeviceSpec {
        label: "Kindle Paperwhite 13th Gen / Colorsoft (2026)",
        width: 126.8,
        height: 174.7,
        thickness: 6.8,
        corner_r: 8.5,
        pwr_pos: PowerPos::SideRight,
        pwr_offset: 34.0,
        usb_offset: 0.0,
        hall_sensor_from_fore: 10.5,
        hall_sensor_from_bottom: 62.0,
    },
    DeviceSpec {
        label: "Kindle Paperwhite 12th Gen / Colorsoft (2024)",
        width: 127.6,
        height: 176.7,
        thickness: 7.8,
        corner_r: 9.0,
        pwr_pos: PowerPos::Bottom,
        pwr_offset: 22.0,
        usb_offset: 0.0,
        hall_sensor_from_fore: 10.5,
        hall_sensor_from_bottom: 63.0,
    },
    DeviceSpec {
        label: "Kindle Paperwhite 11th Gen (2021)",
        width: 124.6,
        height: 174.2,
        thickness: 8.1,
        corner_r: 9.0,
        pwr_pos: PowerPos::Bottom,
        pwr_offset: 22.0,
        usb_offset: 0.0,
        hall_sensor_from_fore: 10.0,
        hall_sensor_from_bottom: 61.5,
    },
    DeviceSpec {
        label: "Kindle Basic 13th Gen 6-inch (2026)",
        width: 108.0,
        height: 152.8,
        thickness: 6.85,
        corner_r: 8.0,
        pwr_pos: PowerPos::SideRight,
        pwr_offset: 30.0,
        usb_offset: 0.0,
        hall_sensor_from_fore: 9.5,
        hall_sensor_from_bottom: 54.0,
    },
    DeviceSpec {
        label: "Kindle Basic 11th Gen 6-inch (2022/2024)",
        width: 108.6,
        height: 157.8,
        thickness: 8.0,
        corner_r: 8.5,
        pwr_pos: PowerPos::Bottom,
        pwr_offset: 20.0,
        usb_offset: 0.0,
        hall_sensor_from_fore: 9.5,
        hall_sensor_from_bottom: 56.0,
    },
    DeviceSpec {
        label: "Kobo Clara BW / Colour (2024)",
        width: 112.0,
        height: 160.0,
        thickness: 9.2,
        corner_r: 9.0,
        pwr_pos: PowerPos::None,
        pwr_offset: 0.0,
        usb_offset: 0.0,
        hall_sensor_from_fore: 11.0,
        hall_sensor_from_bottom: 58.0,
    },
];

// ---------------------------------------------------------------------------
// Configuration & Derived Tolerance Chain
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct KindleCaseConfig {
    spec: DeviceSpec,
    constrain_build_y: bool,
    enable_weave: bool,
    enable_magnet_pocket: bool,
    cover_title: String,
    cover_subtitle: String,
    spine_title: String,
    call_number_1: String,
    call_number_2: String,
    weave_pitch: f64,
    weave_depth: f64,
    deboss_depth: f64,
    hinge_segments: usize,
}

impl KindleCaseConfig {
    fn for_spec(spec: DeviceSpec) -> Self {
        Self {
            spec,
            constrain_build_y: true,
            enable_weave: true,
            enable_magnet_pocket: true,
            cover_title: "EX LIBRIS".to_string(),
            cover_subtitle: "LIBRARY EDITION".to_string(),
            spine_title: "EX LIBRIS".to_string(),
            call_number_1: "QA76".to_string(),
            call_number_2: ".K56".to_string(),
            // 2.4 mm pitch & exact 2-layer (0.32 mm at 0.16 mm layers) relief for crisp FDM weave
            // with ~35% fewer triangles than 2.0 mm pitch.
            weave_pitch: 2.4,
            weave_depth: 0.32,
            deboss_depth: 0.55,
            hinge_segments: 11,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct KindleCaseDims {
    dev: DeviceSpec,
    // Declared clearances (0.4 mm nozzle defaults)
    fit_clear: f64,
    pin_r: f64,
    barrel_r: f64,
    groove_gap: f64,
    hinge_clear_axial: f64,
    // Library binding proportions
    board_t: f64,
    board_w: f64,
    board_h: f64,
    border_margin: f64,
    spine_crown: f64,
    spine_wall: f64,
    hinge_segments: usize,
    // Cradle dimensions
    ledge_v: f64,
    cradle_wall: f64,
    cradle_w: f64,
    lip_wall: f64,
    bezel_lip: f64,
    cradle_t: f64,
    // Spine geometry
    hinge_x_front: f64,
    hinge_x_back: f64,
    spine_outer_w: f64,
    spine_foot_l: f64,
    spine_foot_r: f64,
    spine_z_edge: f64,
    spine_z_outer: f64,
    // Flat-plate footprints
    plate_front_x: f64,
    plate_spine_x: f64,
    plate_1_total_x: f64,
}

impl KindleCaseDims {
    fn compute(cfg: &KindleCaseConfig, printer: &Printer) -> Self {
        let dev = cfg.spec;
        let bed = printer.bed_size_mm();
        let min_wall = printer.min_wall.as_mm_f64().max(1.2);
        let xy_expansion = 0.0;

        let filament_d = 1.75;
        let clearance_close = 0.25;
        let clearance_slide = 0.32;
        let hinge_clear_axial = 0.45;

        let fit_clear = clearance_close + xy_expansion;
        let pin_r = filament_d / 2.0;
        let bore_r = pin_r + clearance_slide + xy_expansion; // ~1.195 mm
        // Size barrel_r from the 45-deg teardrop apex (bore_r * sqrt(2) = 1.69 mm) so the
        // thinnest crown wall stays >= min_wall (1.26 mm >= 3 perimeters on 0.4 mm nozzle).
        let teardrop_apex = bore_r * 2.0_f64.sqrt();
        let barrel_r = (teardrop_apex + min_wall + 0.06).max(2.95);
        let groove_gap = 0.60;

        let board_t = 3.2;
        let board_overhang_v_target = 3.5;
        let border_margin = 5.5;
        let spine_crown = 2.0;
        let spine_wall = 2.6;

        let cav_w = dev.width + 2.0 * fit_clear;
        let cav_h = dev.height + 2.0 * fit_clear;
        let cav_t = dev.thickness + 2.0 * fit_clear;

        // Keep >= 1.0 mm margin from each bed Y edge (178.0 mm on 180 mm A1 mini bed)
        // when possible, while never clamping below cav_h + 2*min_ledge (e.g. Paperwhite 12
        // at 176.7 mm needs 179.6 mm <= 180.0 mm so top/bottom ledges stay >= min_wall).
        let min_ledge = 1.2;
        let min_ledge_v = 1.6;
        let max_board_h = bed[1] - 2.0;
        let raw_board_h = cav_h + 2.0 * (min_ledge_v + board_overhang_v_target);
        let board_h = if cfg.constrain_build_y {
            raw_board_h.min(max_board_h).max(cav_h + 2.0 * min_ledge)
        } else {
            raw_board_h
        };

        let ledge_v = ((board_h - cav_h) / 2.0).max(min_ledge);
        let cradle_wall = 2.4;
        let cradle_w = cav_w + 2.0 * cradle_wall;
        let lip_wall = 1.4;
        let bezel_lip = 1.3;
        // Start the 45-deg bezel lip chamfer above cav_t so the e-reader clears with 0 mm³ intrusion
        let cradle_t = cav_t + bezel_lip + lip_wall;

        // Spine hinge offset aligns both outer faces symmetrically when closed
        // while keeping every part flat on Z = 0 during printing.
        let inner_book_t = cradle_t + 1.8;
        let hinge_x_front = inner_book_t / 2.0 + barrel_r;
        let hinge_x_back = -(inner_book_t / 2.0 + (board_t - barrel_r));
        // True 5.2 mm hardcover fore-edge overhang past the cradle outer wall (c_x1):
        // keeps the 2.4 mm snap-clip gusset flush inside the board AND houses the 4 × 1.5 mm
        // fore-edge magnetic closure boss with >= 1.25 mm outer wall even after the 0.8 mm chamfer.
        let c_x0 = barrel_r + groove_gap + 2.0;
        let c_x1 = c_x0 + cradle_w;
        let board_w = c_x1 + 5.2;

        // 360-deg fold-back spine corridor:
        // Keeping the spine body strictly inside [spine_foot_l, spine_foot_r] guarantees that
        // BOTH covers swing freely all the way from 0° (closed) through 180° (flat open) to
        // 360° (folded flat back-to-back for one-handed reading) with zero spine collision,
        // while printing 100% flat on Z = 0 with a low-profile chamfered gutter foot!
        let spine_foot_l = hinge_x_back + barrel_r + groove_gap;
        let spine_foot_r = hinge_x_front - barrel_r - groove_gap;
        let spine_outer_w = spine_foot_r - spine_foot_l;
        let spine_z_edge = 2.0 * barrel_r;
        let spine_z_outer = spine_z_edge + spine_wall + spine_crown;

        let plate_front_x = board_w + barrel_r;
        let plate_spine_x = (hinge_x_front + barrel_r) - (hinge_x_back - barrel_r);
        let plate_1_total_x = plate_front_x + plate_spine_x + 4.0;

        assert!(board_t >= min_wall);
        assert!(cradle_wall >= min_wall);
        assert!(barrel_r - teardrop_apex >= min_wall);
        assert!(spine_foot_r - spine_foot_l >= 5.0);
        assert!(cfg.hinge_segments >= 3 && cfg.hinge_segments % 2 == 1);

        Self {
            dev,
            fit_clear,
            pin_r,
            barrel_r,
            groove_gap,
            hinge_clear_axial,
            board_t,
            board_w,
            board_h,
            border_margin,
            spine_crown,
            spine_wall,
            hinge_segments: cfg.hinge_segments,
            ledge_v,
            cradle_wall,
            cradle_w,
            lip_wall,
            bezel_lip,
            cradle_t,
            hinge_x_front,
            hinge_x_back,
            spine_outer_w,
            spine_foot_l,
            spine_foot_r,
            spine_z_edge,
            spine_z_outer,
            plate_front_x,
            plate_spine_x,
            plate_1_total_x,
        }
    }

    fn cradle_x0(&self) -> f64 {
        self.barrel_r + self.groove_gap + 2.0
    }

    fn cradle_x1(&self) -> f64 {
        self.cradle_x0() + self.cradle_w
    }

    /// Per-device Hall-effect auto-wake magnet center in local flat-cover coordinates.
    fn hall_magnet_xy(&self) -> [f64; 2] {
        let dev_fore_x = self.cradle_x0() + self.cradle_wall + self.fit_clear + self.dev.width;
        let x = (dev_fore_x - self.dev.hall_sensor_from_fore).min(self.board_w - 10.0);
        let y = (self.ledge_v + self.fit_clear + self.dev.hall_sensor_from_bottom)
            .clamp(18.0, self.board_h - 18.0);
        [x, y]
    }

    /// Fore-edge closure latch magnet center in local flat-cover coordinates (inside the
    /// solid lower-mid clip segment `[0.22*H, 0.42*H]` and inside the 5.2 mm fore-edge overhang).
    fn closure_magnet_xy(&self) -> [f64; 2] {
        [self.cradle_x1() + 1.0, self.board_h * 0.32]
    }
}

/// Sealed 6 × 1.5 mm N52 auto-wake magnet inside the front cover positioned over the
/// device-specific Hall-effect sensor: 3-layer (`0.48 mm`) inner skin on 0.16 mm A1 mini
/// layers, pause at `Z = 2.40 mm` (layer 15), bridged seamlessly under 5 layers (`0.80 mm`)
/// of buckram cover.
fn front_magnet_insert(d: &KindleCaseDims, offset_xy: [f64; 2]) -> EmbeddedInsert {
    let [mx, my] = d.hall_magnet_xy();
    EmbeddedInsert::disc_magnet(
        "front_autowake_magnet",
        6.0.mm().dia(),
        1.5.mm(),
        [mx + offset_xy[0], my + offset_xy[1]],
        0.48.mm(),
        Polarity::NorthUp,
    )
    .with_reach(InsertReachFace::Bottom, 0.64.mm())
    .with_min_flux(50.0, 1.8.mm())
}

/// Sealed 4 × 1.5 mm N52 fore-edge closure magnet inside the front cover, sharing the
/// exact same `Z = 2.40 mm` pause layer as the auto-wake magnet and NFC tag (zero extra
/// pauses on Plate 1). Mates with [`fore_closure_magnet_insert`] at ~2.9 mm face gap when
/// closed at 0°.
fn front_closure_magnet_insert(d: &KindleCaseDims, offset_xy: [f64; 2]) -> EmbeddedInsert {
    let [cx, cy] = d.closure_magnet_xy();
    EmbeddedInsert::disc_magnet(
        "front_closure_magnet",
        4.0.mm().dia(),
        1.5.mm(),
        [cx + offset_xy[0], cy + offset_xy[1]],
        0.48.mm(),
        Polarity::NorthUp,
    )
    .with_reach(InsertReachFace::Bottom, 0.64.mm())
    .with_min_flux(35.0, 1.5.mm())
}

/// Paired 6 × 1.5 mm N52 catch magnet sealed inside the back cover:
/// uses `Polarity::NorthUp` (putting **South** on the `Z = 0` outer face) so that when
/// folded 360° back-to-back, the back cover's South outer face **attracts** the front
/// cover's North outer face (`Polarity::NorthUp` on `+Z`).
fn back_magnet_insert(d: &KindleCaseDims, offset_xy: [f64; 2]) -> EmbeddedInsert {
    let [mx, my] = d.hall_magnet_xy();
    EmbeddedInsert::disc_magnet(
        "back_catch_magnet",
        6.0.mm().dia(),
        1.5.mm(),
        [mx + offset_xy[0], my + offset_xy[1]],
        0.48.mm(),
        Polarity::NorthUp,
    )
    .with_reach(InsertReachFace::Bottom, 0.64.mm())
    .with_min_flux(50.0, 1.2.mm())
}

/// Sealed 4 × 1.5 mm N52 fore-edge closure magnet embedded near the top of the fore-edge
/// cradle boss (`Polarity::NorthUp` putting **North** toward `+Z`, attracting
/// `front_closure_magnet`'s **South** inner face at 0° closed pose across a ~2.9 mm gap).
fn fore_closure_magnet_insert(
    d: &KindleCaseDims,
    printer: &Printer,
    offset_xy: [f64; 2],
) -> EmbeddedInsert {
    let [cx, cy] = d.closure_magnet_xy();
    let lh = printer.layer_h.as_mm_f64().max(0.05);
    let top_z = d.board_t + d.cradle_t;
    // Leave 4 layers (~0.64 mm) solid roof above pause_z (1.5 mm magnet + 2 layers z_clearance).
    let target_floor = top_z - 0.64 - 1.5 - 2.0 * lh;
    let snapped_floor = (target_floor / lh).floor() * lh;
    EmbeddedInsert::disc_magnet(
        "fore_closure_magnet",
        4.0.mm().dia(),
        1.5.mm(),
        [cx + offset_xy[0], cy + offset_xy[1]],
        snapped_floor.mm(),
        Polarity::NorthUp,
    )
    .with_reach(InsertReachFace::Top, 0.96.mm())
    .with_min_flux(30.0, 1.5.mm())
}

/// Sealed 25 × 0.30 mm NTAG215 NFC inlay centered beneath the front cover's outer buckram
/// skin (below the title cartouche): `floor_z = 1.92 mm` (12 layers) snaps to the exact same
/// `Z = 2.40 mm` (layer 15) pause as the auto-wake magnet, leaving a seamless `0.80 mm` outer
/// skin for instant smartphone tap reads while keeping >29 mm RF clearance from the magnet.
fn front_nfc_tag_insert(d: &KindleCaseDims, offset_xy: [f64; 2]) -> EmbeddedInsert {
    let x_start = d.barrel_r + d.groove_gap;
    let panel_cx = x_start + (d.board_w - x_start) / 2.0;
    EmbeddedInsert::nfc_tag(
        "front_nfc_tag",
        25.0.mm().dia(),
        0.30.mm(),
        [panel_cx + offset_xy[0], d.board_h * 0.42 + offset_xy[1]],
        1.92.mm(),
    )
    .with_reach(InsertReachFace::Top, 1.20.mm())
}

fn load_font() -> Font {
    Font::from_file("/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf")
        .or_else(|_| Font::from_file("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"))
        .or_else(|_| Font::system_default())
        .expect("system TrueType font required for debossed book typography")
}

// ---------------------------------------------------------------------------
// Shared Profile & Geometry Helpers
// ---------------------------------------------------------------------------

/// Board slab in X ∈ [0, w_x], Y ∈ [0, h_y], Z ∈ [0, t_z] with 1.2 mm fore-edge corner chamfers
/// and optional 0.8 mm 45° outer comfort bevels along the fore-edge, top, and bottom edges.
fn flat_board_slab(w_x: f64, h_y: f64, t_z: f64, chamfer_top: bool, chamfer_bottom: bool) -> Solid {
    let make_sec = |inset: f64| {
        let r = (1.2 - 0.3 * inset).max(0.5);
        polygon_section(&[
            [0.0, inset],
            [w_x - inset - r, inset],
            [w_x - inset, inset + r],
            [w_x - inset, h_y - inset - r],
            [w_x - inset - r, h_y - inset],
            [0.0, h_y - inset],
        ])
    };
    let ch = 0.80_f64.min(t_z * 0.35);
    let full = make_sec(0.0);
    let bevel = make_sec(ch);
    let thin = 0.04;

    if !chamfer_top && !chamfer_bottom {
        return extrude(&full, t_z.mm());
    }
    let mut parts = Vec::new();
    let z_lo = if chamfer_bottom {
        let s0 = extrude(&bevel, thin.mm());
        let s1 = extrude(&full, thin.mm()).translate(0.mm(), 0.mm(), ch.mm());
        parts.push(Solid::hull(&[s0, s1]));
        ch
    } else {
        0.0
    };
    let z_hi = if chamfer_top {
        let s0 = extrude(&full, thin.mm()).translate(0.mm(), 0.mm(), (t_z - ch).mm());
        let s1 = extrude(&bevel, thin.mm()).translate(0.mm(), 0.mm(), (t_z - thin).mm());
        parts.push(Solid::hull(&[s0, s1]));
        t_z - ch
    } else {
        t_z
    };
    if z_hi > z_lo + 0.02 {
        parts.push(extrude(&full, (z_hi - z_lo + 0.04).mm()).translate(
            0.mm(),
            0.mm(),
            (z_lo - 0.02).mm(),
        ));
    }
    Solid::union_all(&parts)
}

/// Extrudes an XZ profile (supplied as `[x, z]` in mm) along `+Y` from `y = y0` to `y = y1`.
fn extrude_xz_along_y(sec: &CrossSection, y0: f64, y1: f64) -> Solid {
    let len_y = y1 - y0;
    extrude(sec, len_y.mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(0.mm(), y1.mm(), 0.mm())
}

fn hinge_spec(d: &KindleCaseDims) -> FilamentPinHingeSpec {
    FilamentPinHingeSpec {
        axial_clearance: d.hinge_clear_axial.mm(),
        ..FilamentPinHingeSpec::standard_175(d.board_h.mm(), d.hinge_segments)
    }
}

/// Alternating horizontal teardrop hinge knuckles along `Y ∈ [0, board_h]` with flat web attachment.
fn flat_knuckles(
    d: &KindleCaseDims,
    is_even: bool,
    web_dir: f64,
    web_len: f64,
    web_z0: f64,
    web_h: f64,
) -> Solid {
    let spec = hinge_spec(d);
    if is_even {
        spec.even_knuckles(web_dir, web_len.mm(), web_z0.mm(), web_h.mm())
    } else {
        spec.odd_knuckles(web_dir, web_len.mm(), web_z0.mm(), web_h.mm())
    }
}

/// Odd spine hinge knuckles (`1, 3, 5, 7, 9`) with 360°-clear horizontal inner web connecting
/// straight into the spine core `[spine_foot_l, spine_foot_r]` flat on `Z = 0`.
fn flat_spine_knuckles(d: &KindleCaseDims, sx: f64) -> Solid {
    let web_len = d.barrel_r + d.groove_gap + 1.2;
    let web_h = 2.0 * d.barrel_r;
    hinge_spec(d).odd_knuckles(-sx, web_len.mm(), 0.mm(), web_h.mm())
}

/// Watertight plain-weave buckram relief patch built with `import_heightmap_grid`.
/// Centered in XY; bottom at `Z = -0.20 mm` (for clean union into `Z = board_t`),
/// relief peaks at `Z = +depth`.
fn buckram_relief_flat(w_x: f64, h_y: f64, pitch: f64, depth: f64) -> Solid {
    let step = (pitch / 2.0).max(0.5);
    let nx = ((w_x / step).floor() as usize).max(4) + 1;
    // import_heightmap_grid derives height_mm = width_mm * (ny - 1) / (nx - 1)
    let ny = (((h_y / w_x) * (nx - 1) as f64).round() as usize).max(4) + 1;
    let mut grid = vec![0.0f64; nx * ny];
    for iy in 0..ny {
        for ix in 0..nx {
            let val = if ix == 0 || ix == nx - 1 || iy == 0 || iy == ny - 1 {
                0.02
            } else if ix % 2 == 0 && iy % 2 == 0 {
                1.0
            } else if ix % 2 == 1 && iy % 2 == 1 {
                0.88
            } else {
                0.10
            };
            grid[iy * nx + ix] = val;
        }
    }
    let base_mm = 0.22;
    let imported = import_heightmap_grid(
        nx,
        ny,
        &grid,
        &HeightmapOptions {
            width: w_x.mm(),
            base_thickness: base_mm.mm(),
            relief_height: depth.mm(),
            center_xy: true,
            ..HeightmapOptions::default()
        },
    )
    .expect("buckram heightmap grid");
    imported.solid.translate(0.mm(), 0.mm(), (-base_mm).mm())
}

// ---------------------------------------------------------------------------
// 1. Front Cover (Flat Print: inner face on Z = 0, outer buckram & title UP)
// ---------------------------------------------------------------------------

fn build_front_cover_flat(d: &KindleCaseDims, cfg: &KindleCaseConfig, font: &Font) -> Solid {
    let x_start = d.barrel_r + d.groove_gap;
    let panel_w = d.board_w - x_start;
    let panel_cx = x_start + panel_w / 2.0;
    let has_title = !cfg.cover_title.is_empty() || !cfg.cover_subtitle.is_empty();

    let knuckles = flat_knuckles(d, true, 1.0, x_start + 1.2, 0.0, d.board_t);
    let slab = flat_board_slab(panel_w, d.board_h, d.board_t, true, false).translate(
        x_start.mm(),
        0.mm(),
        0.mm(),
    );

    let mut cuts: Vec<Void> = Vec::new();

    // 1. Blind-stamped recessed border frame on outer face (Z = board_t)
    let frame_w = panel_w - 2.0 * d.border_margin;
    let frame_h = d.board_h - 2.0 * d.border_margin;
    let border_sec = section_difference(
        &rect_section((frame_w + 2.2).mm(), (frame_h + 2.2).mm()),
        &[rect_section((frame_w + 0.2).mm(), (frame_h + 0.2).mm())],
    );
    cuts.push(extrude_void(&border_sec, 0.55.mm()).translate(
        panel_cx.mm(),
        (d.board_h / 2.0).mm(),
        (d.board_t - 0.35).mm(),
    ));

    // 2. Smooth title cartouche & debossed parametric cover typography
    if has_title {
        let cart_w = (panel_w * 0.68).min(82.0);
        let cart_h = 26.0;
        let cart_y = d.board_h * 0.72;
        let cart_z_surf = d.board_t - 0.15;

        cuts.push(
            extrude_void(&rect_section(cart_w.mm(), cart_h.mm()), 0.6.mm()).translate(
                panel_cx.mm(),
                cart_y.mm(),
                cart_z_surf.mm(),
            ),
        );

        if !cfg.cover_title.is_empty() {
            let title_void = text_void(
                font,
                &cfg.cover_title,
                (cfg.deboss_depth + 0.6).mm(),
                &TextOptions {
                    size: 7.4.mm(),
                    h_align: TextAlign::Center,
                    v_align: TextVAlign::Middle,
                    ..TextOptions::default()
                },
            )
            .expect("cover title text")
            .translate(
                panel_cx.mm(),
                (cart_y + 4.2).mm(),
                (cart_z_surf - cfg.deboss_depth).mm(),
            );
            cuts.push(title_void);
        }
        if !cfg.cover_subtitle.is_empty() {
            let sub_void = text_void(
                font,
                &cfg.cover_subtitle,
                (cfg.deboss_depth + 0.6).mm(),
                &TextOptions {
                    size: 4.1.mm(),
                    h_align: TextAlign::Center,
                    v_align: TextVAlign::Middle,
                    ..TextOptions::default()
                },
            )
            .expect("cover subtitle text")
            .translate(
                panel_cx.mm(),
                (cart_y - 5.2).mm(),
                (cart_z_surf - cfg.deboss_depth).mm(),
            );
            cuts.push(sub_void);
        }
    }

    // 3. Subtle inner endpaper border groove on Z = 0
    let inner_groove_sec = section_difference(
        &rect_section((panel_w - 10.0).mm(), (d.board_h - 10.0).mm()),
        &[rect_section((panel_w - 11.6).mm(), (d.board_h - 11.6).mm())],
    );
    cuts.push(extrude_void(&inner_groove_sec, 0.50.mm()).translate(
        panel_cx.mm(),
        (d.board_h / 2.0).mm(),
        (-0.05).mm(),
    ));

    // 4. Optional sealed pause-and-insert auto-wake magnet, fore-edge closure magnet, and NFC inlay
    if cfg.enable_magnet_pocket {
        let printer = Printer::current();
        cuts.push(front_magnet_insert(d, [0.0, 0.0]).cavity_void(&printer));
        cuts.push(front_closure_magnet_insert(d, [0.0, 0.0]).cavity_void(&printer));
        cuts.push(front_nfc_tag_insert(d, [0.0, 0.0]).cavity_void(&printer));
    }

    let mut parts = vec![knuckles, slab.subtract_all(&cuts)];

    // 5. Woven buckram relief on TOP face (+Z = board_t), framed around title plaque
    if cfg.enable_weave {
        let fw = frame_w - 0.6;
        let fh = frame_h - 0.6;
        if !has_title {
            parts.push(
                buckram_relief_flat(fw, fh, cfg.weave_pitch, cfg.weave_depth).translate(
                    panel_cx.mm(),
                    (d.board_h / 2.0).mm(),
                    d.board_t.mm(),
                ),
            );
        } else {
            let cart_w = (panel_w * 0.68).min(82.0) + 1.8;
            let cart_h = 26.0 + 1.8;
            let y_frame_lo = d.border_margin + 0.3;
            let y_frame_hi = d.board_h - d.border_margin - 0.3;
            let y_cart_lo = d.board_h * 0.72 - cart_h / 2.0;
            let y_cart_hi = d.board_h * 0.72 + cart_h / 2.0;
            let side_w = (fw - cart_w) / 2.0;

            let h_bot = y_cart_lo - y_frame_lo;
            if h_bot > cfg.weave_pitch * 2.0 {
                parts.push(
                    buckram_relief_flat(fw, h_bot, cfg.weave_pitch, cfg.weave_depth).translate(
                        panel_cx.mm(),
                        (y_frame_lo + h_bot / 2.0).mm(),
                        d.board_t.mm(),
                    ),
                );
            }
            let h_top = y_frame_hi - y_cart_hi;
            if h_top > cfg.weave_pitch * 2.0 {
                parts.push(
                    buckram_relief_flat(fw, h_top, cfg.weave_pitch, cfg.weave_depth).translate(
                        panel_cx.mm(),
                        (y_cart_hi + h_top / 2.0).mm(),
                        d.board_t.mm(),
                    ),
                );
            }
            if side_w > cfg.weave_pitch * 2.0 {
                for sx in [-1.0, 1.0] {
                    parts.push(
                        buckram_relief_flat(side_w, cart_h, cfg.weave_pitch, cfg.weave_depth)
                            .translate(
                                (panel_cx + sx * (cart_w / 2.0 + side_w / 2.0)).mm(),
                                (d.board_h * 0.72).mm(),
                                d.board_t.mm(),
                            ),
                    );
                }
            }
        }
    }

    Solid::union_all(&parts).named("front_cover")
}

// ---------------------------------------------------------------------------
// 2. Back Cover + Integrated Compliant Cradle (Flat Print: cradle UP)
// ---------------------------------------------------------------------------

fn c_channel_wall_y(
    wall_t: f64,
    lip_w: f64,
    lip_h: f64,
    h_z: f64,
    len_y: f64,
    lip_dir: f64,
    outer_gusset: f64,
) -> Solid {
    let chamf_z = (h_z - lip_h - lip_w).max(0.5);
    let g = outer_gusset.min(h_z * 0.45);
    let pts = if lip_dir > 0.0 {
        vec![
            [-g, 0.0],
            [wall_t, 0.0],
            [wall_t, chamf_z],
            [wall_t + lip_w, h_z - lip_h],
            [wall_t + lip_w, h_z],
            [0.0, h_z],
            [0.0, g],
        ]
    } else {
        vec![
            [g, 0.0],
            [0.0, g],
            [0.0, h_z],
            [-(wall_t + lip_w), h_z],
            [-(wall_t + lip_w), h_z - lip_h],
            [-wall_t, chamf_z],
            [-wall_t, 0.0],
        ]
    };
    extrude_xz_along_y(&polygon_section(&pts), 0.0, len_y)
}

/// Top corner retaining wall extruded along `+X` from `x0` to `x1` with a 45° self-supporting
/// bezel retaining lip overhanging `-Y` above the e-reader cavity.
fn top_retaining_lip_x(wall_y: f64, lip_y: f64, lip_h: f64, h_z: f64, x0: f64, x1: f64) -> Solid {
    let chamf_z = (h_z - lip_h - lip_y).max(0.5);
    // YZ profile (extruded along +X via rotate([0, 90, 0]) or simpler: polygon in XY extruded along Z?
    // Even cleaner: build in XZ, extrude along +Y by (x1 - x0), then rotate Z by -90°!)
    let pts = vec![
        [0.0, 0.0],
        [wall_y, 0.0],
        [wall_y, chamf_z],
        [wall_y + lip_y, h_z - lip_h],
        [wall_y + lip_y, h_z],
        [0.0, h_z],
    ];
    // Extrude along +Y by (x1 - x0), then rotate -90° around Z so local +X -> -Y and local +Y -> +X.
    extrude_xz_along_y(&polygon_section(&pts), 0.0, x1 - x0)
        .rotate(0.deg(), 0.deg(), (-90).deg())
        .translate(x0.mm(), 0.mm(), 0.mm())
}

fn build_flat_cradle(d: &KindleCaseDims, enable_magnet_pocket: bool) -> Solid {
    let c_x0 = d.cradle_x0(); // Spine-side outer wall X
    let c_x1 = d.cradle_x1(); // Fore-edge outer wall X
    let c_xmid = (c_x0 + c_x1) / 2.0;
    let gusset = 2.4;
    let usb_cutout_w = 16.0;
    let pwr_cutout_w = 18.0;

    let overlap = 0.2;
    let h_z = d.cradle_t + overlap;

    // A. Bottom ledge wall
    let bot_ledge = cuboid(d.cradle_w.mm(), d.ledge_v.mm(), h_z.mm()).translate(
        (c_x0 + 0.5 * d.cradle_w).mm(),
        (0.5 * d.ledge_v).mm(),
        (0.5 * h_z - overlap).mm(),
    );

    // B. Top corner retaining stops (18 mm wide at spine & fore corners) with 45° bezel lips
    // so the e-reader cannot slide out upward while clearing the KeepOut cavity with 0 mm³ intrusion.
    let top_stop_l =
        top_retaining_lip_x(d.ledge_v, d.bezel_lip, d.lip_wall, h_z, c_x0, c_x0 + 18.0).translate(
            0.mm(),
            d.board_h.mm(),
            (-overlap).mm(),
        );
    let top_stop_r =
        top_retaining_lip_x(d.ledge_v, d.bezel_lip, d.lip_wall, h_z, c_x1 - 18.0, c_x1).translate(
            0.mm(),
            d.board_h.mm(),
            (-overlap).mm(),
        );

    // C. Spine-side rigid C-channel wall with 45-deg bezel lip + 1.6 mm outer base gusset
    let spine_wall = c_channel_wall_y(
        d.cradle_wall,
        d.bezel_lip,
        d.lip_wall,
        h_z,
        d.board_h,
        1.0,
        1.6,
    )
    .translate(c_x0.mm(), 0.mm(), (-overlap).mm());

    // D. Fore-edge compliant snap-clip wall with 45-deg bezel lip + 2.4 mm outer base gusset
    let fore_wall = c_channel_wall_y(
        d.cradle_wall,
        d.bezel_lip,
        d.lip_wall,
        h_z,
        d.board_h,
        -1.0,
        gusset,
    )
    .translate(c_x1.mm(), 0.mm(), (-overlap).mm());

    let mut cradle_parts = vec![bot_ledge, top_stop_l, top_stop_r, spine_wall, fore_wall];

    // E. Integrated fore-edge magnetic closure boss (flush inside the 4.6 mm fore-edge overhang,
    // centered in the solid lower-mid clip segment [0.22*H, 0.42*H]) housing a sealed 4 × 1.5 mm
    // N52 magnet ~2.9 mm from the paired front-cover closure magnet when closed at 0°.
    if enable_magnet_pocket {
        let [_cx, cy] = d.closure_magnet_xy();
        let boss_x0 = c_x1 - d.cradle_wall;
        let boss_x1 = c_x1 + 4.4;
        let boss_w = boss_x1 - boss_x0; // 6.8 mm (>= 1.25 mm walls around 4.3 mm cavity)
        let boss_len_y = 10.4;
        let boss = cuboid(boss_w.mm(), boss_len_y.mm(), h_z.mm()).translate(
            (0.5 * (boss_x0 + boss_x1)).mm(),
            cy.mm(),
            (0.5 * h_z - overlap).mm(),
        );
        cradle_parts.push(boss);
    }

    let raw_cradle = Solid::union_all(&cradle_parts);

    let mut cuts: Vec<Void> = Vec::new();

    // 1. Bottom USB-C port cutout
    cuts.push(
        cuboid_void(
            usb_cutout_w.mm(),
            (d.ledge_v + 2.4).mm(),
            (d.cradle_t + 2.4).mm(),
        )
        .translate(
            (c_xmid + d.dev.usb_offset).mm(),
            (d.ledge_v / 2.0).mm(),
            (d.cradle_t / 2.0).mm(),
        ),
    );

    // 2. Model-aware power button cutout
    match d.dev.pwr_pos {
        PowerPos::SideRight => {
            let pwr_y = d.board_h - d.ledge_v - d.dev.pwr_offset;
            cuts.push(
                cuboid_void(
                    (d.cradle_wall + d.bezel_lip * 2.0 + gusset + 2.4).mm(),
                    pwr_cutout_w.mm(),
                    (d.cradle_t + 2.4).mm(),
                )
                .translate(
                    (c_x1 - d.cradle_wall / 2.0 + gusset / 2.0).mm(),
                    pwr_y.mm(),
                    (d.cradle_t / 2.0).mm(),
                ),
            );
        }
        PowerPos::Bottom => {
            cuts.push(
                cuboid_void(
                    pwr_cutout_w.mm(),
                    (d.ledge_v + 2.4).mm(),
                    (d.cradle_t + 2.4).mm(),
                )
                .translate(
                    (c_xmid + d.dev.pwr_offset).mm(),
                    (d.ledge_v / 2.0).mm(),
                    (d.cradle_t / 2.0).mm(),
                ),
            );
        }
        PowerPos::None => {}
    }

    // 3. Compliant flexure relief slots along fore-edge wall + softened 45° clip-end bevels
    let relief_ranges = [
        (d.ledge_v + 10.0, d.board_h * 0.22),
        (d.board_h * 0.42, d.board_h * 0.54),
        (d.board_h * 0.78, d.board_h - d.ledge_v - 10.0),
    ];
    for (y_lo, y_hi) in relief_ranges {
        if y_hi > y_lo + 4.0 {
            let cut_w = d.cradle_wall + d.bezel_lip + gusset + 1.8;
            let cut_x0 = c_x1 - d.cradle_wall - d.bezel_lip - 0.6;
            let cut_h = d.cradle_t + 2.2;
            cuts.push(
                cuboid_void(cut_w.mm(), (y_hi - y_lo).mm(), cut_h.mm()).translate(
                    (cut_x0 + 0.5 * cut_w).mm(),
                    (0.5 * (y_lo + y_hi)).mm(),
                    (0.5 * cut_h - 0.5).mm(),
                ),
            );
            // Soften the top corners of the adjacent snap-clip ends with 1.0 mm 45° chamfers.
            for &y_edge in &[y_lo, y_hi] {
                cuts.push(
                    cuboid_void(cut_w.mm(), 1.6.mm(), 1.6.mm())
                        .rotate(45.deg(), 0.deg(), 0.deg())
                        .translate((cut_x0 + 0.5 * cut_w).mm(), y_edge.mm(), d.cradle_t.mm()),
                );
            }
        }
    }

    raw_cradle.subtract_all(&cuts)
}

fn build_back_cover_flat(d: &KindleCaseDims, enable_magnet_pocket: bool, font: &Font) -> Solid {
    let x_start = d.barrel_r + d.groove_gap;
    let panel_w = d.board_w - x_start;
    let panel_cx = x_start + panel_w / 2.0;

    let knuckles = flat_knuckles(d, true, 1.0, x_start + 1.2, 0.0, d.board_t);
    let slab = flat_board_slab(panel_w, d.board_h, d.board_t, false, true).translate(
        x_start.mm(),
        0.mm(),
        0.mm(),
    );
    let cradle =
        build_flat_cradle(d, enable_magnet_pocket).translate(0.mm(), 0.mm(), d.board_t.mm());

    let mut cuts: Vec<Void> = Vec::new();

    // Subtle blind-stamped outer border groove on Z = 0
    let frame_w = panel_w - 2.0 * d.border_margin;
    let frame_h = d.board_h - 2.0 * d.border_margin;
    let border_sec = section_difference(
        &rect_section((frame_w + 2.2).mm(), (frame_h + 2.2).mm()),
        &[rect_section((frame_w + 0.2).mm(), (frame_h + 0.2).mm())],
    );
    cuts.push(extrude_void(&border_sec, 0.45.mm()).translate(
        panel_cx.mm(),
        (d.board_h / 2.0).mm(),
        (-0.05).mm(),
    ));

    // Minimalist flush colophon emblem debossed 0.32 mm (2 layers) into the outer back cover
    // on Z = 0 (mirrored around Y so it reads right-side-up when viewing the back exterior).
    let colophon = text_void(
        font,
        "EX LIBRIS",
        0.42.mm(),
        &TextOptions {
            size: 4.2.mm(),
            h_align: TextAlign::Center,
            v_align: TextVAlign::Middle,
            ..TextOptions::default()
        },
    )
    .expect("back colophon text")
    .rotate(0.deg(), 180.deg(), 0.deg())
    .translate(panel_cx.mm(), (d.board_h * 0.20).mm(), 0.32.mm());
    cuts.push(colophon);

    // Paired sealed 6 × 1.5 mm N52 catch-magnet (360° fold-back attraction) AND 4 × 1.5 mm
    // fore-edge closure magnet (0° closed snap).
    if enable_magnet_pocket {
        let printer = Printer::current();
        cuts.push(back_magnet_insert(d, [0.0, 0.0]).cavity_void(&printer));
        cuts.push(fore_closure_magnet_insert(d, &printer, [0.0, 0.0]).cavity_void(&printer));
    }

    Solid::union_all(&[
        knuckles,
        Solid::union_all(&[slab, cradle]).subtract_all(&cuts),
    ])
    .named("back_cover_cradle")
}

// ---------------------------------------------------------------------------
// 3. Rounded Spine (Flat Print: 360° Fold-Back Corridor, Chamfered Gutter Foot)
// ---------------------------------------------------------------------------

/// Spine arc profile with a subtle flattened central crest plateau (`sin(t*PI)` capped at 0.92)
/// so debossed spine typography prints with uniform depth and crisp letterforms.
fn spine_crest_profile(t: f64) -> f64 {
    ((t * PI).sin().min(0.92)) / 0.92
}

fn build_spine_body(d: &KindleCaseDims) -> Solid {
    let x_l = d.spine_foot_l;
    let x_r = d.spine_foot_r;
    let w = x_r - x_l;
    let ch = 0.6; // 45-deg gutter chamfer along Z = 0 for smooth hand feel when open 180°

    let mut pts = Vec::with_capacity(32);
    // Outer curved arc (+Z) with flattened typography crest from x_l to x_r
    for i in 0..=24 {
        let t = i as f64 / 24.0;
        let x = x_l + w * t;
        let z = d.spine_z_edge + d.spine_wall + d.spine_crown * spine_crest_profile(t);
        pts.push([x, z]);
    }
    // Straight vertical sides down to chamfered flat bed foot on Z = 0
    pts.push([x_r, ch]);
    pts.push([x_r - ch, 0.0]);
    pts.push([x_l + ch, 0.0]);
    pts.push([x_l, ch]);
    pts.reverse();

    extrude_xz_along_y(&polygon_section(&pts), 0.0, d.board_h)
}

fn spine_arc_strip_section(d: &KindleCaseDims, margin: f64, proj: f64) -> CrossSection {
    let x_l = d.spine_foot_l + margin;
    let x_r = d.spine_foot_r - margin;
    let w = (x_r - x_l).max(1.0);
    let mut pts = Vec::with_capacity(42);
    for i in 0..=20 {
        let t = i as f64 / 20.0;
        let x = x_l + w * t;
        let z = d.spine_z_edge + d.spine_wall + (d.spine_crown + proj) * spine_crest_profile(t);
        pts.push([x, z]);
    }
    for i in (0..=20).rev() {
        let t = i as f64 / 20.0;
        let x = x_l + w * t;
        let z = d.spine_z_edge + (d.spine_wall - 0.6) + d.spine_crown * spine_crest_profile(t);
        pts.push([x, z]);
    }
    pts.reverse();
    polygon_section(&pts)
}

fn build_spine_hub(d: &KindleCaseDims, y_center: f64) -> Solid {
    let hub_w = 2.6;
    let hub_proj = 0.85;
    let thin = 0.08;

    let s_lo = spine_arc_strip_section(d, 0.4, 0.05);
    let s_hi = spine_arc_strip_section(d, 0.4, hub_proj);

    let slice_a = extrude_xz_along_y(&s_lo, y_center - hub_w / 2.0, y_center - hub_w / 2.0 + thin);
    let slice_mid = extrude_xz_along_y(
        &s_hi,
        y_center - hub_w / 2.0 + hub_proj,
        y_center + hub_w / 2.0 - hub_proj,
    );
    let slice_b = extrude_xz_along_y(&s_lo, y_center + hub_w / 2.0 - thin, y_center + hub_w / 2.0);
    Solid::hull(&[slice_a, slice_mid, slice_b])
}

fn build_spine_flat(d: &KindleCaseDims, cfg: &KindleCaseConfig, font: &Font) -> Solid {
    let spine_cx = 0.5 * (d.spine_foot_l + d.spine_foot_r);
    let mut body_parts = vec![build_spine_body(d)];
    for y_ratio in [0.22, 0.42, 0.62, 0.82] {
        body_parts.push(build_spine_hub(d, d.board_h * y_ratio));
    }
    let raw_body = Solid::union_all(&body_parts);

    let mut cuts: Vec<Void> = Vec::new();

    // Smooth recessed call-number label patch near bottom of spine
    let patch_y = d.board_h * 0.115;
    let patch_h = 20.0;
    let patch_w = (d.spine_outer_w - 1.6).clamp(4.0, 12.0);
    let patch_z_surf = d.spine_z_outer - 0.50;
    cuts.push(cuboid_void(patch_w.mm(), patch_h.mm(), 3.0.mm()).translate(
        spine_cx.mm(),
        patch_y.mm(),
        (patch_z_surf + 1.5).mm(),
    ));

    // Debossed spine title
    if !cfg.spine_title.is_empty() {
        let title_size = (d.spine_outer_w * 0.45).clamp(2.8, 4.4);
        let title_void = text_void(
            font,
            &cfg.spine_title,
            (cfg.deboss_depth + 2.5).mm(),
            &TextOptions {
                size: title_size.mm(),
                h_align: TextAlign::Center,
                v_align: TextVAlign::Middle,
                ..TextOptions::default()
            },
        )
        .expect("spine title text")
        .rotate(0.deg(), 0.deg(), (-90).deg())
        .translate(
            spine_cx.mm(),
            (d.board_h * 0.52).mm(),
            (d.spine_z_outer - cfg.deboss_depth - 0.30).mm(),
        );
        cuts.push(title_void);
    }

    // Debossed 2-line call number inside lower patch
    let call_size = (d.spine_outer_w * 0.26).clamp(2.0, 3.0);
    if !cfg.call_number_1.is_empty() {
        let c1 = text_void(
            font,
            &cfg.call_number_1,
            (cfg.deboss_depth + 2.0).mm(),
            &TextOptions {
                size: call_size.mm(),
                h_align: TextAlign::Center,
                v_align: TextVAlign::Middle,
                ..TextOptions::default()
            },
        )
        .expect("call number 1")
        .translate(
            spine_cx.mm(),
            (patch_y + 2.6).mm(),
            (patch_z_surf - cfg.deboss_depth).mm(),
        );
        cuts.push(c1);
    }
    if !cfg.call_number_2.is_empty() {
        let c2 = text_void(
            font,
            &cfg.call_number_2,
            (cfg.deboss_depth + 2.0).mm(),
            &TextOptions {
                size: call_size.mm(),
                h_align: TextAlign::Center,
                v_align: TextVAlign::Middle,
                ..TextOptions::default()
            },
        )
        .expect("call number 2")
        .translate(
            spine_cx.mm(),
            (patch_y - 2.6).mm(),
            (patch_z_surf - cfg.deboss_depth).mm(),
        );
        cuts.push(c2);
    }

    let carved_body = raw_body.subtract_all(&cuts);

    // Left (-X, back cover) & Right (+X, front cover) odd spine knuckles
    let back_knuckles = flat_spine_knuckles(d, -1.0).translate(d.hinge_x_back.mm(), 0.mm(), 0.mm());
    let front_knuckles =
        flat_spine_knuckles(d, 1.0).translate(d.hinge_x_front.mm(), 0.mm(), 0.mm());

    Solid::union_all(&[carved_body, back_knuckles, front_knuckles]).named("spine")
}

// ---------------------------------------------------------------------------
// Reference E-Reader Body (used as KeepOut in Plate 2 & visual preview in poses)
// ---------------------------------------------------------------------------

fn build_reference_kindle_flat(d: &KindleCaseDims) -> Solid {
    let c_x0 = d.barrel_r + d.groove_gap + 2.0;
    let x_dev = c_x0 + d.cradle_wall + d.fit_clear;
    let y_dev = d.ledge_v + d.fit_clear;
    let z_dev = d.fit_clear;

    let r = d
        .dev
        .corner_r
        .min(d.dev.width.min(d.dev.height) / 2.0 - 0.1);
    let sec = rounded_rect_section(d.dev.width.mm(), d.dev.height.mm(), r.mm(), 10);
    extrude(&sec, d.dev.thickness.mm())
        .translate(
            (x_dev + d.dev.width / 2.0).mm(),
            (y_dev + d.dev.height / 2.0).mm(),
            z_dev.mm(),
        )
        .named("reference_kindle")
}

// ---------------------------------------------------------------------------
// Plates & Assembled Poses
// ---------------------------------------------------------------------------

/// Bambu A1 mini Plate 1: Front Cover + Rounded Spine flat on Z = 0.
fn build_plate_1(cfg: &KindleCaseConfig, printer: &Printer, font: &Font) -> BuildOutput {
    with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let d = KindleCaseDims::compute(cfg, printer);
            let x_off_front = -(d.plate_1_total_x / 2.0) + d.barrel_r;
            let x_off_spine = (d.plate_1_total_x / 2.0)
                - d.plate_spine_x / 2.0
                - 0.5 * (d.hinge_x_back + d.hinge_x_front);

            let front = build_front_cover_flat(&d, cfg, font)
                .translate(x_off_front.mm(), (-d.board_h / 2.0).mm(), 0.mm())
                .align(Align::Bottom, Bed::z0())
                .named("front_cover");
            let spine = build_spine_flat(&d, cfg, font)
                .translate(x_off_spine.mm(), (-d.board_h / 2.0).mm(), 0.mm())
                .align(Align::Bottom, Bed::z0())
                .named("spine");

            check!(
                front,
                [
                    watertight(),
                    expected_shells(2),
                    no_floating_shells(),
                    no_hanging_islands(),
                    no_sealed_voids(0.5.mm3()),
                    embedded_inserts_valid(),
                    fits_bed(),
                ]
            );
            check!(
                spine,
                [
                    watertight(),
                    no_floating_shells(),
                    no_hanging_islands(),
                    fits_bed(),
                    min_plate_clearance(2.0.mm()),
                ]
            );

            let front_knuckle_mod = cuboid(
                (2.0 * d.barrel_r + d.groove_gap + 1.5).mm(),
                d.board_h.mm(),
                (2.0 * d.barrel_r + 0.4).mm(),
            )
            .translate(
                (x_off_front + 0.5 * (d.groove_gap + 1.5)).mm(),
                0.mm(),
                (d.barrel_r + 0.2).mm(),
            )
            .named("front_hinge_reinforcement");

            let spine_knuckle_mod = cuboid(
                (d.plate_spine_x + 0.4).mm(),
                d.board_h.mm(),
                (2.0 * d.barrel_r + 0.4).mm(),
            )
            .translate(
                (x_off_spine + 0.5 * (d.hinge_x_back + d.hinge_x_front)).mm(),
                0.mm(),
                (d.barrel_r + 0.2).mm(),
            )
            .named("spine_hinge_reinforcement");

            let mut plate = Plate::new()
                .place(front, Placement::Exact(RigidTransform::IDENTITY))
                .add_modifier_for_last(front_knuckle_mod, ModifierSettings::solid_reinforcement())
                .place(spine, Placement::Exact(RigidTransform::IDENTITY))
                .add_modifier_for_last(spine_knuckle_mod, ModifierSettings::solid_reinforcement());
            if cfg.enable_magnet_pocket {
                let off = [x_off_front, -d.board_h / 2.0];
                plate = plate
                    .with_insert(front_magnet_insert(&d, off))
                    .with_insert(front_closure_magnet_insert(&d, off))
                    .with_insert(front_nfc_tag_insert(&d, off));
            }
            BuildOutput::from_plate(plate)
        })
    })
}

/// Bambu A1 mini Plate 2: Back Cover + Integrated Cradle flat on Z = 0, with
/// the seated e-reader verified via `KeepOut` (`keepout_disjoint`).
fn build_plate_2(cfg: &KindleCaseConfig, printer: &Printer, font: &Font) -> BuildOutput {
    with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let d = KindleCaseDims::compute(cfg, printer);
            let x_shift = -(d.board_w - d.barrel_r) / 2.0;
            let y_shift = -d.board_h / 2.0;

            let back = build_back_cover_flat(&d, cfg.enable_magnet_pocket, font)
                .translate(x_shift.mm(), y_shift.mm(), 0.mm())
                .align(Align::Bottom, Bed::z0())
                .named("back_cover_cradle");

            let kindle_ko = build_reference_kindle_flat(&d)
                .translate(x_shift.mm(), y_shift.mm(), d.board_t.mm())
                .as_keepout()
                .named("kindle_body_keepout");

            let asm = Assembly::new()
                .add_solid(back, RigidTransform::IDENTITY)
                .add_keepout(kindle_ko, RigidTransform::IDENTITY);

            check!(
                back,
                [
                    watertight(),
                    single_shell(),
                    no_floating_shells(),
                    no_hanging_islands(),
                    no_sealed_voids(0.5.mm3()),
                    embedded_inserts_valid(),
                    fits_bed(),
                    keepout_disjoint(),
                    retains_keepout("kindle_body_keepout", 0.6.mm()),
                ]
            );

            // Solid 100% infill + 5-perimeter reinforcement zones on the hinge knuckles
            // and fore-edge compliant snap-clip roots for long-term fatigue resistance.
            let back_knuckle_mod = cuboid(
                (2.0 * d.barrel_r + d.groove_gap + 1.5).mm(),
                d.board_h.mm(),
                (2.0 * d.barrel_r + 0.4).mm(),
            )
            .translate(
                (x_shift + 0.5 * (d.groove_gap + 1.5)).mm(),
                0.mm(),
                (d.barrel_r + 0.2).mm(),
            )
            .named("back_hinge_reinforcement");

            let clip_root_mod = cuboid(
                (d.cradle_wall + 5.0).mm(),
                d.board_h.mm(),
                (d.cradle_t + 1.0).mm(),
            )
            .translate(
                (x_shift + d.cradle_x1() + 0.5).mm(),
                0.mm(),
                (d.board_t + 0.5 * d.cradle_t).mm(),
            )
            .named("fore_clip_root_reinforcement");

            let mut plate = Plate::new()
                .place(back, Placement::Exact(RigidTransform::IDENTITY))
                .add_modifier_for_last(back_knuckle_mod, ModifierSettings::solid_reinforcement())
                .add_modifier_for_last(clip_root_mod, ModifierSettings::solid_reinforcement());
            if cfg.enable_magnet_pocket {
                let off = [x_shift, y_shift];
                plate = plate
                    .with_insert(back_magnet_insert(&d, off))
                    .with_insert(fore_closure_magnet_insert(&d, printer, off));
            }
            BuildOutput::new(asm, plate)
        })
    })
}

/// Assembled standing book at `open_angle_deg` (0° = closed, 150° = reading pose),
/// with both 1.75 mm filament hinge pins and seated reference Kindle.
/// Verifies strict non-interference (`min_clearance`) between all 3 printed parts!
fn build_assembled_book(
    cfg: &KindleCaseConfig,
    printer: &Printer,
    font: &Font,
    open_angle_deg: f64,
    include_preview_hardware: bool,
) -> BuildOutput {
    with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let d = KindleCaseDims::compute(cfg, printer);
            let half_a = open_angle_deg / 2.0;

            let yaw = if open_angle_deg > 0.0 { 180.0 } else { 0.0 };

            // Stand the flat parts upright (matching library_cover.scad assembled_book):
            // spine: rotate([90, 0, 0]) translate([0, 0, -barrel_r]) spine_flat()
            let spine = build_spine_flat(&d, cfg, font)
                .translate(0.mm(), 0.mm(), (-d.barrel_r).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .rotate(0.deg(), 0.deg(), yaw.deg())
                .named("assembled_spine");

            // front cover: translate([hinge_x_front, 0, 0]) rotate([0, 0, -half_a])
            //              rotate([90, 0, 90]) translate([0, 0, -barrel_r]) front_cover_flat()
            let front = build_front_cover_flat(&d, cfg, font)
                .translate(0.mm(), 0.mm(), (-d.barrel_r).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .rotate(0.deg(), 0.deg(), 90.deg())
                .rotate(0.deg(), 0.deg(), (-half_a).deg())
                .translate(d.hinge_x_front.mm(), 0.mm(), 0.mm())
                .rotate(0.deg(), 0.deg(), yaw.deg())
                .named("assembled_front_cover");

            // back cover: translate([hinge_x_back, 0, 0]) rotate([0, 0, +half_a])
            //             rotate([90, 0, 90]) translate([0, 0, -barrel_r]) back_cover_flat()
            let back = build_back_cover_flat(&d, cfg.enable_magnet_pocket, font)
                .translate(0.mm(), 0.mm(), (-d.barrel_r).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .rotate(0.deg(), 0.deg(), 90.deg())
                .rotate(0.deg(), 0.deg(), half_a.deg())
                .translate(d.hinge_x_back.mm(), 0.mm(), 0.mm())
                .rotate(0.deg(), 0.deg(), yaw.deg())
                .named("assembled_back_cover");

            // Zero-interference check across all 3 printed components in assembled pose!
            check!(
                spine,
                [
                    watertight(),
                    min_clearance(front, 0.25.mm()),
                    min_clearance(back, 0.25.mm()),
                ]
            );
            check!(front, [watertight(), min_clearance(back, 0.25.mm())]);
            check!(back, [watertight()]);

            // At the 0° closed reference pose, also run declarative 0°→360° BVH swept-clearance
            // checks across both hinge pins simultaneously (25 poses in milliseconds)!
            if open_angle_deg.abs() < 1e-6 {
                let front_motion = JointMotion::Revolute {
                    origin_mm: [d.hinge_x_front, 0.0, 0.0],
                    axis: [0.0, 0.0, 1.0],
                    start_deg: 0.0,
                    end_deg: -180.0,
                };
                let back_motion = JointMotion::Revolute {
                    origin_mm: [d.hinge_x_back, 0.0, 0.0],
                    axis: [0.0, 0.0, 1.0],
                    start_deg: 0.0,
                    end_deg: 180.0,
                };
                check!(
                    spine,
                    [
                        swept_clearance(front, None, Some(front_motion), 24, 0.25.mm()),
                        swept_clearance(back, None, Some(back_motion), 24, 0.25.mm()),
                    ]
                );
                check!(
                    front,
                    [swept_clearance(
                        back,
                        Some(front_motion),
                        Some(back_motion),
                        24,
                        0.25.mm(),
                    )]
                );
            }

            let mut asm = Assembly::new()
                .add_solid(spine, RigidTransform::IDENTITY)
                .add_solid(front, RigidTransform::IDENTITY)
                .add_solid(back, RigidTransform::IDENTITY);

            if include_preview_hardware {
                // Two 1.75 mm filament hinge pins
                for (idx, hx) in [d.hinge_x_back, d.hinge_x_front].into_iter().enumerate() {
                    let pin = cylinder_segments(d.pin_r.mm().rad(), (d.board_h + 2.0).mm(), 20)
                        .translate(hx.mm(), 0.mm(), (d.board_h / 2.0).mm())
                        .rotate(0.deg(), 0.deg(), yaw.deg())
                        .named(if idx == 0 {
                            "filament_pin_back"
                        } else {
                            "filament_pin_front"
                        });
                    asm = asm.add_solid(pin, RigidTransform::IDENTITY);
                }

                // Reference e-reader seated in the back-cover cradle
                let kindle = build_reference_kindle_flat(&d)
                    .translate(0.mm(), 0.mm(), (d.board_t - d.barrel_r).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .rotate(0.deg(), 0.deg(), 90.deg())
                    .rotate(0.deg(), 0.deg(), half_a.deg())
                    .translate(d.hinge_x_back.mm(), 0.mm(), 0.mm())
                    .rotate(0.deg(), 0.deg(), yaw.deg())
                    .as_keepout()
                    .named("reference_kindle");
                asm = asm.add_keepout(kindle, RigidTransform::IDENTITY);
            }

            BuildOutput::new(asm, Plate::new())
        })
    })
}

// ---------------------------------------------------------------------------
// Procedural DST Variant Generator (all 6 presets × options)
// ---------------------------------------------------------------------------

fn build_procedural_kindle_plates(printer: &Printer, font: &Font) -> BuildOutput {
    random_part("kindle_case", || {
        let preset_idx = rand::int("preset", 0..=5) as usize;
        let magnet_pocket = rand::bool("magnet_pocket");
        let has_title = rand::bool("has_title");

        let spec = DEVICE_PRESETS[preset_idx];
        let mut cfg = KindleCaseConfig::for_spec(spec);
        // Disable fine buckram weave during exhaustive 24-variant DST sweep for speed;
        // full buckram relief is verified separately on the hero Paperwhite 13th Gen plates.
        cfg.enable_weave = false;
        cfg.enable_magnet_pocket = magnet_pocket;
        if !has_title {
            cfg.cover_title.clear();
            cfg.cover_subtitle.clear();
        }

        let d = KindleCaseDims::compute(&cfg, printer);
        let x_off_front = -(d.plate_1_total_x / 2.0) + d.barrel_r;
        let x_off_spine = (d.plate_1_total_x / 2.0)
            - d.plate_spine_x / 2.0
            - 0.5 * (d.hinge_x_back + d.hinge_x_front);

        let front = build_front_cover_flat(&d, &cfg, font)
            .translate(x_off_front.mm(), (-d.board_h / 2.0).mm(), 0.mm())
            .align(Align::Bottom, Bed::z0())
            .named("front_cover");
        let spine = build_spine_flat(&d, &cfg, font)
            .translate(x_off_spine.mm(), (-d.board_h / 2.0).mm(), 0.mm())
            .align(Align::Bottom, Bed::z0())
            .named("spine");

        // Also validate the back cover + cradle keepout in the same DST pass!
        let x_shift = -(d.board_w - d.barrel_r) / 2.0;
        let y_shift = -d.board_h / 2.0;
        let back = build_back_cover_flat(&d, cfg.enable_magnet_pocket, font)
            .translate(x_shift.mm(), y_shift.mm(), 0.mm())
            .align(Align::Bottom, Bed::z0())
            .named("back_cover_cradle");
        let kindle_ko = build_reference_kindle_flat(&d)
            .translate(x_shift.mm(), y_shift.mm(), d.board_t.mm())
            .as_keepout()
            .named("kindle_body_keepout");

        let asm = Assembly::new()
            .add_solid(back, RigidTransform::IDENTITY)
            .add_keepout(kindle_ko, RigidTransform::IDENTITY);

        check!(
            front,
            [
                watertight(),
                expected_shells(2),
                no_floating_shells(),
                no_hanging_islands(),
                fits_bed(),
            ]
        );
        check!(
            spine,
            [
                watertight(),
                no_floating_shells(),
                no_hanging_islands(),
                fits_bed(),
                min_plate_clearance(2.0.mm()),
            ]
        );
        check!(
            back,
            [
                watertight(),
                no_floating_shells(),
                no_hanging_islands(),
                fits_bed(),
                keepout_disjoint(),
            ]
        );

        let plate = Plate::new()
            .place(front, Placement::Exact(RigidTransform::IDENTITY))
            .place(spine, Placement::Exact(RigidTransform::IDENTITY));
        BuildOutput::new(asm, plate)
    })
}

fn run_hinge_sweep(printer: &Printer, font: &Font) {
    let mut cfg = KindleCaseConfig::for_spec(DEVICE_PRESETS[0]);
    cfg.enable_weave = false; // fast & crisp for kinematic sweep + close-up frames

    let frames_dir =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/kindle_case/hinge_frames");
    std::fs::create_dir_all(&frames_dir).expect("create hinge_frames dir");

    println!("\n=== Hinge Kinematic Clearance Sweep (0° → 360°, step 15°) ===");
    println!(
        "{:>6} | {:>14} | {:>14} | {:>14} | Status",
        "Angle", "Spine↔Front", "Spine↔Back", "Front↔Back"
    );
    println!("{}", "-".repeat(68));

    let angles: Vec<i32> = (0..=360).step_by(15).collect();
    for &deg in &angles {
        let asm = build_assembled_book(&cfg, printer, font, deg as f64, true);
        let rep = verify_build(&asm, printer);

        // Extract exact clearance (margin + 0.25 mm threshold) for each pair
        let mut s_f = f64::NAN;
        let mut s_b = f64::NAN;
        let mut f_b = f64::NAN;
        for o in &rep.outcomes {
            if o.check_name == "min_clearance" {
                let dist = o.margin + 0.25;
                if o.message.contains("assembled_spine")
                    && o.message.contains("assembled_front_cover")
                {
                    s_f = dist;
                } else if o.message.contains("assembled_spine")
                    && o.message.contains("assembled_back_cover")
                {
                    s_b = dist;
                } else if o.message.contains("assembled_front_cover")
                    && o.message.contains("assembled_back_cover")
                {
                    f_b = dist;
                }
            }
        }
        let status = if rep.passed { "CLEAR" } else { "COLLIDE" };
        println!(
            "{:>5}° | {:>11.3} mm | {:>11.3} mm | {:>11.3} mm | {}",
            deg, s_f, s_b, f_b, status
        );

        // Render full-book Iso view (consistent camera orientation, no 180° flip)
        let view_asm = build_assembled_book_yaw(&cfg, printer, font, deg as f64, true, 180.0);
        render_assembly_single(
            &view_asm,
            ViewKind::Iso,
            None,
            720,
            frames_dir.join(format!("book_{deg:03}.png")),
        )
        .expect("render book frame");

        // Render zoomed-in close-up of the dual-pin hinge mechanism (clipped to 42 mm tall × ±32 mm XY)
        let closeup_asm = build_hinge_closeup(&cfg, printer, font, deg as f64);
        render_assembly_single(
            &closeup_asm,
            ViewKind::Top,
            None,
            640,
            frames_dir.join(format!("closeup_top_{deg:03}.png")),
        )
        .expect("render closeup top frame");
        render_assembly_single(
            &closeup_asm,
            ViewKind::Iso,
            None,
            640,
            frames_dir.join(format!("closeup_iso_{deg:03}.png")),
        )
        .expect("render closeup iso frame");
    }
    println!("\nFrames written to {}", frames_dir.display());
}

/// Zoomed-in 38 mm vertical slice of the dual-pin hinge (knuckles 4–6 + spine + 26 mm of each cover)
/// so `ViewKind::Top` and `ViewKind::Iso` fill the frame with the hinge mechanism!
fn build_hinge_closeup(
    cfg: &KindleCaseConfig,
    printer: &Printer,
    font: &Font,
    open_angle_deg: f64,
) -> BuildOutput {
    with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let d = KindleCaseDims::compute(cfg, printer);
            let half_a = open_angle_deg / 2.0;

            // Clip box centered at Z = board_h/2 (spanning 38 mm = ~2.3 knuckles),
            // XY ±32 mm around the spine so the camera zooms tightly onto the hinge.
            let clip_h = 38.0;
            let clip_z0 = d.board_h * 0.5 - clip_h * 0.5;
            let clip_box = cuboid(72.0.mm(), 72.0.mm(), clip_h.mm()).translate(
                0.mm(),
                8.mm(),
                (clip_z0 + clip_h * 0.5).mm(),
            );

            let spine = build_spine_flat(&d, cfg, font)
                .translate(0.mm(), 0.mm(), (-d.barrel_r).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .intersect(clip_box)
                .named("hinge_spine");

            let front = build_front_cover_flat(&d, cfg, font)
                .translate(0.mm(), 0.mm(), (-d.barrel_r).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .rotate(0.deg(), 0.deg(), 90.deg())
                .rotate(0.deg(), 0.deg(), (-half_a).deg())
                .translate(d.hinge_x_front.mm(), 0.mm(), 0.mm())
                .intersect(clip_box)
                .named("hinge_front");

            let back = build_back_cover_flat(&d, cfg.enable_magnet_pocket, font)
                .translate(0.mm(), 0.mm(), (-d.barrel_r).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .rotate(0.deg(), 0.deg(), 90.deg())
                .rotate(0.deg(), 0.deg(), half_a.deg())
                .translate(d.hinge_x_back.mm(), 0.mm(), 0.mm())
                .intersect(clip_box)
                .named("hinge_back");

            let mut asm = Assembly::new()
                .add_solid(spine, RigidTransform::IDENTITY)
                .add_solid(front, RigidTransform::IDENTITY)
                .add_solid(back, RigidTransform::IDENTITY);

            for (idx, hx) in [d.hinge_x_back, d.hinge_x_front].into_iter().enumerate() {
                let pin = cylinder_segments(d.pin_r.mm().rad(), (clip_h + 6.0).mm(), 20)
                    .translate(hx.mm(), 0.mm(), (clip_z0 + clip_h * 0.5).mm())
                    .named(if idx == 0 {
                        "filament_pin_back"
                    } else {
                        "filament_pin_front"
                    });
                asm = asm.add_solid(pin, RigidTransform::IDENTITY);
            }

            BuildOutput::new(asm, Plate::new())
        })
    })
}

fn build_assembled_book_yaw(
    cfg: &KindleCaseConfig,
    printer: &Printer,
    font: &Font,
    open_angle_deg: f64,
    include_preview_hardware: bool,
    yaw: f64,
) -> BuildOutput {
    with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let d = KindleCaseDims::compute(cfg, printer);
            let half_a = open_angle_deg / 2.0;

            let spine = build_spine_flat(&d, cfg, font)
                .translate(0.mm(), 0.mm(), (-d.barrel_r).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .rotate(0.deg(), 0.deg(), yaw.deg())
                .named("assembled_spine");

            let front = build_front_cover_flat(&d, cfg, font)
                .translate(0.mm(), 0.mm(), (-d.barrel_r).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .rotate(0.deg(), 0.deg(), 90.deg())
                .rotate(0.deg(), 0.deg(), (-half_a).deg())
                .translate(d.hinge_x_front.mm(), 0.mm(), 0.mm())
                .rotate(0.deg(), 0.deg(), yaw.deg())
                .named("assembled_front_cover");

            let back = build_back_cover_flat(&d, cfg.enable_magnet_pocket, font)
                .translate(0.mm(), 0.mm(), (-d.barrel_r).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .rotate(0.deg(), 0.deg(), 90.deg())
                .rotate(0.deg(), 0.deg(), half_a.deg())
                .translate(d.hinge_x_back.mm(), 0.mm(), 0.mm())
                .rotate(0.deg(), 0.deg(), yaw.deg())
                .named("assembled_back_cover");

            let mut asm = Assembly::new()
                .add_solid(spine, RigidTransform::IDENTITY)
                .add_solid(front, RigidTransform::IDENTITY)
                .add_solid(back, RigidTransform::IDENTITY);

            if include_preview_hardware {
                for (idx, hx) in [d.hinge_x_back, d.hinge_x_front].into_iter().enumerate() {
                    let pin = cylinder_segments(d.pin_r.mm().rad(), (d.board_h + 2.0).mm(), 20)
                        .translate(hx.mm(), 0.mm(), (d.board_h / 2.0).mm())
                        .rotate(0.deg(), 0.deg(), yaw.deg())
                        .named(if idx == 0 {
                            "filament_pin_back"
                        } else {
                            "filament_pin_front"
                        });
                    asm = asm.add_solid(pin, RigidTransform::IDENTITY);
                }

                let kindle = build_reference_kindle_flat(&d)
                    .translate(0.mm(), 0.mm(), (d.board_t - d.barrel_r).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .rotate(0.deg(), 0.deg(), 90.deg())
                    .rotate(0.deg(), 0.deg(), half_a.deg())
                    .translate(d.hinge_x_back.mm(), 0.mm(), 0.mm())
                    .rotate(0.deg(), 0.deg(), yaw.deg())
                    .as_keepout()
                    .named("reference_kindle");
                asm = asm.add_keepout(kindle, RigidTransform::IDENTITY);
            }

            BuildOutput::new(asm, Plate::new())
        })
    })
}

fn main() {
    let t0 = Instant::now();
    let printer = bambu_a1_mini();
    let font = load_font();

    if std::env::args().any(|a| a == "--hinge-sweep") {
        run_hinge_sweep(&printer, &font);
        return;
    }

    println!(
        "=== Kindle Library-Bound Case (Bambu A1 mini {}×{}×{} mm) ===",
        printer.bed_size_mm()[0],
        printer.bed_size_mm()[1],
        printer.bed_size_mm()[2],
    );

    // 1. Exhaustive DST across all 6 device presets × magnet_pocket × has_title (24 variants)
    let dst_t0 = Instant::now();
    let dst = verify_procedural(
        || build_procedural_kindle_plates(&printer, &font),
        &printer,
        2000,
        false,
    );
    println!(
        "DST {:?}: passed={} states_verified={}/{} in {:.2}s (all 6 presets × magnet × title)",
        dst.mode,
        dst.passed,
        dst.states_verified,
        dst.estimated_cardinality,
        dst_t0.elapsed().as_secs_f64()
    );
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
            }
        }
    }
    assert!(dst.passed, "DST failed");
    assert_eq!(dst.mode, DstMode::Exhaustive);
    assert_eq!(dst.states_verified, 24);

    // 2. Hero model: Kindle Paperwhite 13th Gen / Colorsoft (2026) with full buckram weave
    let hero_cfg = KindleCaseConfig::for_spec(DEVICE_PRESETS[0]);
    let dims = KindleCaseDims::compute(&hero_cfg, &printer);
    println!(
        "\nHero preset: {} ({:.1}×{:.1}×{:.1} mm)",
        hero_cfg.spec.label, dims.dev.width, dims.dev.height, dims.dev.thickness
    );
    println!(
        "  Plate 1 (Front + Spine): {:.1} × {:.1} × {:.2} mm (bed {:.0}×{:.0})",
        dims.plate_1_total_x,
        dims.board_h,
        dims.spine_z_outer,
        printer.bed_size_mm()[0],
        printer.bed_size_mm()[1],
    );
    println!(
        "  Plate 2 (Back + Cradle): {:.1} × {:.1} × {:.2} mm",
        dims.plate_front_x,
        dims.board_h,
        dims.board_t + dims.cradle_t,
    );

    let plate1 = build_plate_1(&hero_cfg, &printer, &font);
    let p1_rep = verify_build(&plate1, &printer);
    let p1_ins = inspect_build(&plate1, None);
    println!(
        "  Plate 1 verify: {} | tris={} | bbox={:.1}×{:.1}×{:.2} mm",
        if p1_rep.passed { "PASS" } else { "FAIL" },
        p1_ins.triangle_count,
        p1_ins.size_mm[0],
        p1_ins.size_mm[1],
        p1_ins.size_mm[2],
    );
    assert!(p1_rep.passed, "Plate 1 failed: {:?}", p1_rep.outcomes);

    let plate2 = build_plate_2(&hero_cfg, &printer, &font);
    let p2_rep = verify_build(&plate2, &printer);
    let p2_ins = inspect_build(&plate2, None);
    println!(
        "  Plate 2 verify: {} | tris={} | bbox={:.1}×{:.1}×{:.2} mm",
        if p2_rep.passed { "PASS" } else { "FAIL" },
        p2_ins.triangle_count,
        p2_ins.size_mm[0],
        p2_ins.size_mm[1],
        p2_ins.size_mm[2],
    );
    assert!(p2_rep.passed, "Plate 2 failed: {:?}", p2_rep.outcomes);

    // 3. Assembled closed (0°) & open (150°) zero-interference checks
    let closed_asm = build_assembled_book(&hero_cfg, &printer, &font, 0.0, true);
    let closed_rep = verify_build(&closed_asm, &printer);
    println!(
        "  Assembled Closed (0°) clearance check: {}",
        if closed_rep.passed { "PASS" } else { "FAIL" }
    );
    assert!(
        closed_rep.passed,
        "Assembled closed failed: {:?}",
        closed_rep.outcomes
    );

    let open_asm = build_assembled_book(&hero_cfg, &printer, &font, 150.0, true);
    let open_rep = verify_build(&open_asm, &printer);
    println!(
        "  Assembled Open (150°) clearance check: {}",
        if open_rep.passed { "PASS" } else { "FAIL" }
    );
    assert!(
        open_rep.passed,
        "Assembled open failed: {:?}",
        open_rep.outcomes
    );

    let fold360_asm = build_assembled_book(&hero_cfg, &printer, &font, 360.0, true);
    let fold360_rep = verify_build(&fold360_asm, &printer);
    println!(
        "  Assembled Fold-Back (360°) clearance check: {}",
        if fold360_rep.passed { "PASS" } else { "FAIL" }
    );
    assert!(
        fold360_rep.passed,
        "Assembled 360° fold-back failed: {:?}",
        fold360_rep.outcomes
    );

    // 4. Export Paranoid-validated 3MFs + PrusaSlicer check for both plates
    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/kindle_case");
    std::fs::create_dir_all(&out_dir).expect("create target/kindle_case");
    for (tag, build) in [
        ("paperwhite_13_plate1_front_spine", &plate1),
        ("paperwhite_13_plate2_back_cradle", &plate2),
    ] {
        let tmf = out_dir.join(format!("{tag}.3mf"));
        with_printer(printer.clone(), || {
            export_3mf(&build.plate, &tmf, ValidationLevel::Paranoid).expect("export Paranoid 3MF")
        });
        let audit =
            validate_3mf_archive(&tmf).unwrap_or_else(|e| panic!("{tag} 3MF audit failed: {e}"));
        assert!(
            !audit.pause_layers_mm.is_empty(),
            "{tag} should emit pause layer in Metadata/custom_gcode_per_print_z.xml"
        );
        let slicer_status = match run_slicer_check(&tmf, None) {
            Some(sc) => {
                assert!(
                    sc.ok,
                    "{tag} failed {}:\n{}\n{}",
                    sc.slicer, sc.stdout_tail, sc.stderr_tail
                );
                format!("{}:OK", sc.slicer)
            }
            None => "slicer:SKIPPED".to_string(),
        };
        println!(
            "  Exported {} ({}, pauses={:?} mm)",
            tmf.display(),
            slicer_status,
            audit.pause_layers_mm
        );
    }

    // 5. Render PNG showcase gallery
    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    std::fs::create_dir_all(&docs_dir).expect("create docs/examples");

    render_single(
        &plate1,
        None,
        ViewKind::Iso,
        None,
        1200,
        docs_dir.join("kindle_case_plate1_front_and_spine.png"),
    )
    .expect("render plate1");

    render_single(
        &plate2,
        None,
        ViewKind::Iso,
        None,
        1200,
        docs_dir.join("kindle_case_plate2_back_cradle.png"),
    )
    .expect("render plate2");

    render_assembly_single(
        &closed_asm,
        ViewKind::Iso,
        None,
        1200,
        docs_dir.join("kindle_case_assembled_closed.png"),
    )
    .expect("render assembled closed");

    render_assembly_single(
        &open_asm,
        ViewKind::Iso,
        None,
        1200,
        docs_dir.join("kindle_case_assembled_open.png"),
    )
    .expect("render assembled open");

    render_assembly_single(
        &fold360_asm,
        ViewKind::Iso,
        None,
        1200,
        docs_dir.join("kindle_case_assembled_360.png"),
    )
    .expect("render assembled 360 fold-back");

    render_assembly_sheet(
        &closed_asm,
        None,
        960,
        docs_dir.join("kindle_case_sheet.png"),
    )
    .expect("render assembled 4-view sheet");

    // Highlighted embedded-hardware visualizations (25 mm NTAG215 NFC tag + 6 mm auto-wake magnet)
    render_inserts_view(
        &plate1,
        &printer,
        ViewKind::Top,
        None,
        1200,
        docs_dir.join("kindle_case_embedded_inserts.png"),
    )
    .expect("render embedded inserts top X-ray");

    render_inserts_view(
        &plate1,
        &printer,
        ViewKind::Iso,
        Some(CutPlane {
            axis: 2,
            value: 2.38,
        }),
        1200,
        docs_dir.join("kindle_case_pause_layer.png"),
    )
    .expect("render pause-layer cutaway");

    println!(
        "\nDone in {:.2}s — renders saved to {}",
        t0.elapsed().as_secs_f64(),
        docs_dir.display()
    );
}
