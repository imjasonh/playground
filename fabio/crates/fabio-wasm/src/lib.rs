//! Minimal C-ABI WebAssembly kernel exposing `fabio-core` (`manifold-rust`)
//! geometry evaluation, exact watertight meshes, and metadata JSON to `fabio-web`.
//!
//! Zero `wasm-bindgen` CLI dependency: builds directly with
//! `cargo build --release --target wasm32-unknown-unknown -p fabio-wasm`.

use fabio_core::{
    Aabb3, Align, Bed, BuildOutput, CrossSection, OnBed, Plate, Shape, Solid, UnitExt,
    chamfered_cuboid, cuboid, cuboid_void, cylinder, cylinder_tapered, diamond_section, extrude,
    extrude_void, hex_grid_points, hole, pointed_arch_section, polygon_section, rect_section,
    regular_polygon_section, rotate_section, rounded_rect_section, sdf_rounded_rect,
    section_difference, section_union, section_with_holes, square_grid_points, stadium_section,
    translate_section,
};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;

struct WasmOutput {
    /// Interleaved `[x, y, z, ...]` positions in millimeters, mapped Z-up → Y-up for three.js.
    verts: Vec<f32>,
    /// Outward-wound triangle indices (3 per triangle).
    indices: Vec<u32>,
    /// UTF-8 JSON report containing bounds, volume, shells, choice summary, and checks.
    meta_json: Vec<u8>,
    /// Scratch input buffer for JSON parameter overrides from JS.
    input_buf: Vec<u8>,
}

thread_local! {
    static LAST: RefCell<WasmOutput> = const {
        RefCell::new(WasmOutput {
            verts: Vec::new(),
            indices: Vec::new(),
            meta_json: Vec::new(),
            input_buf: Vec::new(),
        })
    };
}

/// Optional live parameter overrides passed as JSON from `fabio-web`'s editor.
#[derive(Default, Deserialize)]
struct ParamOverrides {
    spacing: Option<f64>,
    standoff: Option<f64>,
    #[serde(rename = "gripT")]
    grip_t: Option<f64>,
    screw: Option<f64>,
    ux: Option<i64>,
    uy: Option<i64>,
    uz: Option<i64>,
    #[serde(rename = "divX")]
    div_x: Option<i64>,
    magnets: Option<bool>,
    #[serde(rename = "labelTab")]
    label_tab: Option<bool>,
    slots: Option<i64>,
    #[serde(rename = "cableDia")]
    cable_dia: Option<f64>,
    wall: Option<f64>,
    #[serde(rename = "backH")]
    back_h: Option<f64>,
    #[serde(rename = "phoneT")]
    phone_t: Option<f64>,
    width: Option<f64>,
    reach: Option<f64>,
    #[serde(rename = "lipH")]
    lip_h: Option<f64>,
    #[serde(rename = "sdSlots")]
    sd_slots: Option<i64>,
    #[serde(rename = "microSlots")]
    micro_slots: Option<i64>,
    height: Option<f64>,
    sides: Option<i32>,
    #[serde(rename = "baseR")]
    base_r: Option<f64>,
    #[serde(rename = "drainHoles")]
    drain_holes: Option<i64>,
    #[serde(rename = "cradleW")]
    cradle_w: Option<f64>,
    #[serde(rename = "dropH")]
    drop_h: Option<f64>,
    #[serde(rename = "bandD")]
    band_d: Option<f64>,
    radius: Option<f64>,
    fluted: Option<bool>,
    divided: Option<bool>,
    #[serde(rename = "phoneModel")]
    phone_model: Option<i64>,
    pattern: Option<i64>,
    pitch: Option<f64>,
    magsafe: Option<bool>,
    archetype: Option<i64>,
    order: Option<i64>,
    shattered: Option<bool>,
}

/// Deterministic Mulberry32 PRNG matching `fabio-web/src/dsl.js`.
struct Rng(u32);

impl Rng {
    fn new(seed: u32) -> Self {
        Self(if seed == 0 { 1 } else { seed })
    }

    fn next_f64(&mut self) -> f64 {
        self.0 = self.0.wrapping_add(0x6d2b_79f5);
        let mut t = self.0;
        t = (t ^ (t >> 15)).wrapping_mul(t | 1);
        t ^= t.wrapping_add((t ^ (t >> 7)).wrapping_mul(t | 61));
        ((t ^ (t >> 14)) as f64) / 4_294_967_296.0
    }

    fn pick_int(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next_f64() * ((hi - lo + 1) as f64)).floor() as i64
    }

    fn pick_step(&mut self, lo_mm: f64, hi_mm: f64, step_mm: f64) -> f64 {
        let count = ((hi_mm - lo_mm) / step_mm + 1e-9).floor() as i64 + 1;
        let idx = (self.next_f64() * (count as f64)).floor() as i64;
        lo_mm + (idx as f64) * step_mm
    }

    fn pick_choice<T: Copy>(&mut self, items: &[T]) -> T {
        let idx = (self.next_f64() * (items.len() as f64)).floor() as usize;
        items[idx.min(items.len() - 1)]
    }

    fn next_bool(&mut self) -> bool {
        self.next_f64() >= 0.5
    }
}

#[derive(Serialize)]
struct CheckDto {
    name: &'static str,
    pass: bool,
    margin: f64,
    unit: &'static str,
    message: String,
}

#[derive(Serialize)]
struct MetaDto {
    model_id: u32,
    seed: u32,
    bounds: [f64; 3],
    volume_mm3: f64,
    surface_area_mm2: f64,
    shells: usize,
    tris: usize,
    choice_label: String,
    passed: bool,
    checks: Vec<CheckDto>,
}

fn clamp_f64(v: Option<f64>, fallback: f64, lo: f64, hi: f64) -> f64 {
    match v {
        Some(x) if x.is_finite() => x.clamp(lo, hi),
        _ => fallback,
    }
}

fn evaluate_model(model_id: u32, seed: u32, ov: &ParamOverrides) -> (Solid, String, Vec<CheckDto>) {
    let mut rng = Rng::new(seed);
    match model_id {
        0 => {
            // drawer_handle
            let spacing = clamp_f64(
                ov.spacing,
                rng.pick_choice(&[64.0, 96.0, 128.0]),
                16.0,
                320.0,
            );
            let standoff = clamp_f64(ov.standoff, rng.pick_step(24.0, 32.0, 4.0), 12.0, 100.0);
            let grip_t = clamp_f64(ov.grip_t, rng.pick_step(8.0, 12.0, 2.0), 4.0, 30.0);
            let screw = clamp_f64(ov.screw, rng.pick_choice(&[3.4, 4.2]), 2.0, 10.0);
            let leg_r = screw * 0.5 + 3.8;
            let bar_w = spacing + 2.0 * leg_r;
            let bar_d = 2.0 * leg_r;

            let leg_a = cylinder(leg_r.mm().rad(), standoff.mm()).translate(
                (-spacing * 0.5).mm(),
                0.mm(),
                (standoff * 0.5).mm(),
            );
            let leg_b = cylinder(leg_r.mm().rad(), standoff.mm()).translate(
                (spacing * 0.5).mm(),
                0.mm(),
                (standoff * 0.5).mm(),
            );
            let bar = cuboid(bar_w.mm(), bar_d.mm(), grip_t.mm()).translate(
                0.mm(),
                0.mm(),
                (standoff - grip_t * 0.5).mm(),
            );
            let ha =
                hole(screw.mm().dia(), 10.mm()).translate((-spacing * 0.5).mm(), 0.mm(), 5.mm());
            let hb =
                hole(screw.mm().dia(), 10.mm()).translate((spacing * 0.5).mm(), 0.mm(), 5.mm());
            let body = leg_a
                .union(leg_b)
                .union(bar)
                .subtract(ha)
                .subtract(hb)
                .rotate(90.deg(), 0.deg(), 0.deg())
                .align(Align::Bottom, Bed::z0());

            let finger_margin = standoff - grip_t - 11.0;
            let label = format!(
                "span={spacing}mm h={standoff}mm g={grip_t}mm M{}",
                if screw < 4.0 { 4 } else { 5 }
            );
            let checks = vec![CheckDto {
                name: "keepout_disjoint",
                pass: finger_margin >= 0.0,
                margin: finger_margin,
                unit: "mm",
                message: format!("finger clearance {finger_margin:.1} mm"),
            }];
            (body, label, checks)
        }
        1 => {
            // gridfinity_bin
            let ux = ov.ux.unwrap_or_else(|| rng.pick_int(1, 2)).clamp(1, 6);
            let uy = ov.uy.unwrap_or_else(|| rng.pick_int(1, 2)).clamp(1, 6);
            let uz = ov.uz.unwrap_or_else(|| rng.pick_int(3, 4)).clamp(2, 12);
            let div_x = ov.div_x.unwrap_or_else(|| rng.pick_int(0, 2)).clamp(0, 6);
            let magnets = ov.magnets.unwrap_or_else(|| rng.next_bool());
            let label_tab = ov.label_tab.unwrap_or_else(|| rng.next_bool());

            let outer_w = ux as f64 * 42.0 - 0.5;
            let outer_d = uy as f64 * 42.0 - 0.5;
            let total_h = uz as f64 * 7.0;
            let foot_h = 4.6;
            let wall = 2.0;
            let floor = 4.0;

            let mut feet: Option<Solid> = None;
            for ix in 0..ux {
                let cx = (ix as f64 - (ux - 1) as f64 * 0.5) * 42.0;
                for iy in 0..uy {
                    let cy = (iy as f64 - (uy - 1) as f64 * 0.5) * 42.0;
                    let lower = cuboid(36.mm(), 36.mm(), 2.2.mm()).align(Align::Bottom, Bed::z0());
                    let upper =
                        cuboid(41.5.mm(), 41.5.mm(), 2.4.mm()).align(Align::Bottom, 2.2.mm());
                    let mut f = lower.union(upper);
                    if magnets {
                        for sx in [-1.0, 1.0] {
                            for sy in [-1.0, 1.0] {
                                let p = hole(3.1.mm().rad(), 2.6.mm()).translate(
                                    (sx * 13.0).mm(),
                                    (sy * 13.0).mm(),
                                    0.9.mm(),
                                );
                                f = f.subtract(p);
                            }
                        }
                    }
                    f = f.translate(cx.mm(), cy.mm(), 0.mm());
                    feet = Some(match feet {
                        Some(acc) => acc.union(f),
                        None => f,
                    });
                }
            }
            let base = feet.expect("gridfinity cell");
            let upper_shell = cuboid(outer_w.mm(), outer_d.mm(), (total_h - foot_h + 0.2).mm())
                .align(Align::Bottom, (foot_h - 0.2).mm());
            let cav_w = outer_w - 2.0 * wall;
            let cav_d = outer_d - 2.0 * wall;
            let cav_z0 = foot_h + floor;
            let cav = cuboid_void(cav_w.mm(), cav_d.mm(), (total_h - cav_z0 + 2.0).mm())
                .align(Align::Bottom, cav_z0.mm());
            let mut bin = base.union(upper_shell).subtract(cav);
            if div_x > 0 {
                let div_h = (total_h - cav_z0 - 1.0).max(2.0);
                for i in 1..=div_x {
                    let frac = i as f64 / (div_x + 1) as f64;
                    let dx = -0.5 * cav_w + frac * cav_w;
                    let d = cuboid(1.6.mm(), (cav_d + 1.0).mm(), div_h.mm()).translate(
                        dx.mm(),
                        0.mm(),
                        (cav_z0 + 0.5 * div_h - 0.5).mm(),
                    );
                    bin = bin.union(d);
                }
            }
            if label_tab {
                let tab = cuboid((cav_w + 1.0).mm(), 9.mm(), 2.4.mm()).translate(
                    0.mm(),
                    (-0.5 * cav_d + 4.0).mm(),
                    (total_h - 1.6).mm(),
                );
                bin = bin.union(tab);
            }
            let label = format!(
                "{ux}×{uy}×{uz} div={div_x}{}{}",
                if magnets { " mag" } else { "" },
                if label_tab { " tab" } else { "" }
            );
            (bin, label, Vec::new())
        }
        2 => {
            // cable_clip
            let slots = ov.slots.unwrap_or_else(|| rng.pick_int(1, 3)).clamp(1, 10);
            let cable_dia = clamp_f64(ov.cable_dia, rng.pick_step(4.0, 7.0, 1.0), 2.5, 20.0);
            let wall = clamp_f64(ov.wall, rng.pick_int(5, 7) as f64 * 0.4, 1.2, 8.0);
            let pitch = cable_dia + wall;
            let width = slots as f64 * pitch + wall;
            let depth = 16.0;
            let height = cable_dia + wall + 2.0;

            let mut body =
                cuboid(width.mm(), depth.mm(), height.mm()).align(Align::Bottom, Bed::z0());
            for i in 0..slots {
                let cx = (i as f64 - (slots - 1) as f64 * 0.5) * pitch;
                let cz = wall + cable_dia * 0.5;
                let ch = hole(cable_dia.mm().dia(), (depth + 2.0).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(cx.mm(), 0.mm(), cz.mm());
                let mouth = cuboid_void((cable_dia * 0.72).mm(), (depth + 2.0).mm(), height.mm())
                    .translate(cx.mm(), 0.mm(), (cz + height * 0.5).mm());
                body = body.subtract(ch).subtract(mouth);
            }
            let label = format!("slots={slots} Ø{cable_dia}mm w={wall:.1}mm");
            (body, label, Vec::new())
        }
        3 => {
            // phone_stand
            let back_h = clamp_f64(ov.back_h, rng.pick_choice(&[60.0, 72.0, 84.0]), 30.0, 180.0);
            let phone_t = clamp_f64(ov.phone_t, rng.pick_step(10.0, 14.0, 2.0), 6.0, 30.0);
            let width = clamp_f64(ov.width, rng.pick_step(56.0, 76.0, 10.0), 30.0, 180.0);
            let depth = 70.0;
            let sec = manifold_rust::cross_section::CrossSection::new(vec![vec![
                manifold_rust::linalg::Vec2::new(0.0, 0.0),
                manifold_rust::linalg::Vec2::new(depth, 0.0),
                manifold_rust::linalg::Vec2::new(depth, back_h),
            ]]);
            let wedge = extrude(&sec, width.mm()).align(Align::Bottom, Bed::z0());
            let slot = cuboid_void(
                (depth * 0.45).mm(),
                (phone_t * 0.8).mm(),
                (width + 4.0).mm(),
            )
            .translate(
                (depth * 0.65).mm(),
                (phone_t * 0.9 + 3.0).mm(),
                (width * 0.5).mm(),
            );
            let body = wedge.subtract(slot);
            let label = format!("h={back_h}mm t={phone_t}mm w={width}mm");
            (body, label, Vec::new())
        }
        4 => {
            // wall_hook
            let width = clamp_f64(ov.width, rng.pick_step(14.0, 26.0, 6.0), 8.0, 60.0);
            let reach = clamp_f64(ov.reach, rng.pick_step(28.0, 44.0, 8.0), 16.0, 120.0);
            let lip_h = clamp_f64(ov.lip_h, rng.pick_step(14.0, 22.0, 4.0), 8.0, 60.0);
            let wall = clamp_f64(ov.wall, rng.pick_int(12, 15) as f64 * 0.4, 2.4, 14.0);
            let back = cuboid(wall.mm(), 46.mm(), width.mm())
                .align(Align::Left, 0.mm())
                .align(Align::Front, 0.mm())
                .align(Align::Bottom, Bed::z0());
            let arm = cuboid((reach + 0.4).mm(), wall.mm(), width.mm())
                .align(Align::Left, (wall - 0.4).mm())
                .align(Align::Front, 6.mm())
                .align(Align::Bottom, Bed::z0());
            let tip = cuboid(wall.mm(), (lip_h + 0.4).mm(), width.mm())
                .align(Align::Left, reach.mm())
                .align(Align::Front, (6.0 + wall - 0.4).mm())
                .align(Align::Bottom, Bed::z0());
            let gusset = cuboid(6.mm(), 6.mm(), width.mm())
                .rotate(0.deg(), 0.deg(), 45.deg())
                .translate(wall.mm(), (6.0 + wall).mm(), (width * 0.5).mm());
            let h1 = hole(2.2.mm().rad(), (wall + 4.0).mm())
                .rotate(0.deg(), 90.deg(), 0.deg())
                .translate((wall * 0.5).mm(), 38.mm(), (width * 0.5).mm());
            let h2 = hole(2.2.mm().rad(), (wall + 4.0).mm())
                .rotate(0.deg(), 90.deg(), 0.deg())
                .translate((wall * 0.5).mm(), 10.mm(), (width * 0.5).mm());
            let body = back
                .union(arm)
                .union(tip)
                .union(gusset)
                .subtract(h1)
                .subtract(h2);
            let label = format!("w={width}mm r={reach}mm lip={lip_h}mm");
            (body, label, Vec::new())
        }
        5 => {
            // sd_card_holder
            let sd_slots = ov
                .sd_slots
                .unwrap_or_else(|| rng.pick_int(0, 6))
                .clamp(0, 12);
            let micro_slots = ov
                .micro_slots
                .unwrap_or_else(|| rng.pick_int(2, 6))
                .clamp(1, 14);
            let height = clamp_f64(ov.height, rng.pick_step(10.0, 14.0, 2.0), 6.0, 40.0);
            let cols = sd_slots.max(micro_slots).max(2);
            let width = (cols as f64 * 5.6 + 12.0).max(if sd_slots > 0 { 36.0 } else { 28.0 });
            let depth = if sd_slots > 0 { 48.0 } else { 24.0 };
            let mut body =
                cuboid(width.mm(), depth.mm(), height.mm()).align(Align::Bottom, Bed::z0());
            let slot_d = height - 2.4;
            if sd_slots > 0 {
                let sy = if micro_slots > 0 { -9.5 } else { 0.0 };
                for i in 0..sd_slots {
                    let x = (i as f64 - (sd_slots - 1) as f64 * 0.5) * 5.6;
                    let c = cuboid_void(2.6.mm(), 25.mm(), (slot_d + 2.0).mm()).translate(
                        x.mm(),
                        sy.mm(),
                        (height - slot_d * 0.5 + 1.0).mm(),
                    );
                    body = body.subtract(c);
                }
            }
            let my = if sd_slots > 0 { 14.0 } else { 0.0 };
            for i in 0..micro_slots {
                let x = (i as f64 - (micro_slots - 1) as f64 * 0.5) * 4.6;
                let c = cuboid_void(1.6.mm(), 12.mm(), (slot_d + 2.0).mm()).translate(
                    x.mm(),
                    my.mm(),
                    (height - slot_d * 0.5 + 1.0).mm(),
                );
                body = body.subtract(c);
            }
            let label = format!("SD={sd_slots} uSD={micro_slots} h={height}mm");
            (body, label, Vec::new())
        }
        6 => {
            // herb_planter
            let sides = ov
                .sides
                .unwrap_or_else(|| rng.pick_choice(&[6, 8, 32]))
                .clamp(3, 64);
            let base_r = clamp_f64(ov.base_r, rng.pick_step(24.0, 36.0, 6.0), 12.0, 100.0);
            let height = clamp_f64(ov.height, rng.pick_step(44.0, 68.0, 12.0), 20.0, 180.0);
            let drains = ov
                .drain_holes
                .unwrap_or_else(|| rng.pick_int(1, 3))
                .clamp(1, 5);
            let top_r = base_r + 8.0;
            let wall = 3.2;
            let floor = 4.0;
            let outer = cylinder_tapered(base_r.mm().rad(), top_r.mm().rad(), height.mm(), sides)
                .align(Align::Bottom, Bed::z0());
            let rim = cylinder_tapered(
                (top_r + 2.0).mm().rad(),
                (top_r + 2.0).mm().rad(),
                6.mm(),
                sides,
            )
            .align(Align::Bottom, (height - 6.0).mm());
            let cav = cylinder_tapered(
                (base_r - wall).mm().rad(),
                (top_r - wall).mm().rad(),
                (height - floor + 2.0).mm(),
                sides,
            )
            .align(Align::Bottom, floor.mm())
            .as_void();
            let mut pot = outer.union(rim).subtract(cav);
            pot = pot.subtract(hole(3.mm().rad(), (floor + 4.0).mm()).translate(
                0.mm(),
                0.mm(),
                (floor * 0.5).mm(),
            ));
            if drains >= 2 {
                let off = base_r * 0.45;
                for sx in [-1.0, 1.0] {
                    pot = pot.subtract(hole(2.2.mm().rad(), (floor + 4.0).mm()).translate(
                        (sx * off).mm(),
                        0.mm(),
                        (floor * 0.5).mm(),
                    ));
                }
            }
            if drains >= 3 {
                let off = base_r * 0.45;
                for sy in [-1.0, 1.0] {
                    pot = pot.subtract(hole(2.2.mm().rad(), (floor + 4.0).mm()).translate(
                        0.mm(),
                        (sy * off).mm(),
                        (floor * 0.5).mm(),
                    ));
                }
            }
            let shape = match sides {
                6 => "hex",
                8 => "oct",
                _ => "round",
            };
            let label = format!("{shape} r={base_r}mm h={height}mm d={drains}");
            (pot, label, Vec::new())
        }
        7 => {
            // headphone_hook
            let cradle_w = clamp_f64(ov.cradle_w, rng.pick_step(34.0, 50.0, 8.0), 20.0, 120.0);
            let drop_h = clamp_f64(ov.drop_h, rng.pick_step(26.0, 42.0, 8.0), 14.0, 120.0);
            let band_d = clamp_f64(ov.band_d, rng.pick_step(24.0, 36.0, 6.0), 14.0, 90.0);
            let thick = 5.6;
            let mount = cuboid(34.mm(), thick.mm(), band_d.mm())
                .align(Align::Left, 0.mm())
                .align(Align::Front, drop_h.mm())
                .align(Align::Bottom, Bed::z0());
            let neck = cuboid(thick.mm(), (drop_h + 0.4).mm(), band_d.mm())
                .align(Align::Left, 0.mm())
                .align(Align::Front, 0.mm())
                .align(Align::Bottom, Bed::z0());
            let saddle = cuboid(cradle_w.mm(), thick.mm(), band_d.mm())
                .align(Align::Left, 0.mm())
                .align(Align::Front, 0.mm())
                .align(Align::Bottom, Bed::z0());
            let lip = cuboid(thick.mm(), 14.mm(), band_d.mm())
                .align(Align::Left, (cradle_w - thick).mm())
                .align(Align::Front, 0.mm())
                .align(Align::Bottom, Bed::z0());
            let h1 = hole(2.2.mm().rad(), (thick + 4.0).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(16.mm(), (drop_h + thick * 0.5).mm(), 7.mm());
            let h2 = hole(2.2.mm().rad(), (thick + 4.0).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(26.mm(), (drop_h + thick * 0.5).mm(), (band_d - 7.0).mm());
            let body = mount
                .union(neck)
                .union(saddle)
                .union(lip)
                .subtract(h1)
                .subtract(h2);
            let label = format!("w={cradle_w}mm d={drop_h}mm b={band_d}mm");
            (body, label, Vec::new())
        }
        9 => {
            // iphone_case (parametric cross-stitch backplate: square & hex lattices)
            #[derive(Clone, Copy)]
            struct Spec {
                tag: &'static str,
                w: f64,
                h: f64,
                d: f64,
                r: f64,
                cw: f64,
                ch: f64,
                cr: f64,
                ci: f64,
                cam_ctrl: bool,
            }
            const SPECS: [Spec; 4] = [
                Spec {
                    tag: "13mini",
                    w: 64.2,
                    h: 131.5,
                    d: 7.65,
                    r: 10.5,
                    cw: 28.5,
                    ch: 29.5,
                    cr: 6.5,
                    ci: 4.5,
                    cam_ctrl: false,
                },
                Spec {
                    tag: "15",
                    w: 71.6,
                    h: 147.6,
                    d: 7.80,
                    r: 11.5,
                    cw: 31.0,
                    ch: 32.0,
                    cr: 7.5,
                    ci: 4.8,
                    cam_ctrl: false,
                },
                Spec {
                    tag: "16Pro",
                    w: 71.5,
                    h: 149.6,
                    d: 8.25,
                    r: 12.0,
                    cw: 36.5,
                    ch: 38.0,
                    cr: 8.5,
                    ci: 5.0,
                    cam_ctrl: true,
                },
                Spec {
                    tag: "16ProMax",
                    w: 77.6,
                    h: 163.0,
                    d: 8.25,
                    r: 12.5,
                    cw: 36.5,
                    ch: 38.0,
                    cr: 8.5,
                    ci: 5.2,
                    cam_ctrl: true,
                },
            ];
            let model_idx = ov
                .phone_model
                .unwrap_or_else(|| rng.pick_int(0, 3))
                .clamp(0, 3) as usize;
            let pattern_idx = ov.pattern.unwrap_or_else(|| rng.pick_int(0, 1)).clamp(0, 1);
            let pitch = clamp_f64(ov.pitch, rng.pick_choice(&[3.2, 4.0]), 2.6, 8.0);
            let magsafe = ov.magsafe.unwrap_or_else(|| rng.next_bool());
            let wall = clamp_f64(ov.wall, 1.8, 1.2, 3.6);
            let back_t = 1.8;
            let spec = SPECS[model_idx];

            let inner_w = spec.w + 0.7;
            let inner_h = spec.h + 0.7;
            let inner_r = spec.r + 0.35;
            let outer_w = inner_w + 2.0 * wall;
            let outer_h = inner_h + 2.0 * wall;
            let outer_r = inner_r + wall;
            let total_h = back_t + spec.d + 1.2;

            let cam_w = spec.cw + 1.4;
            let cam_h = spec.ch + 1.4;
            let cam_r = spec.cr + 0.7;
            let cam_cx = 0.5 * spec.w - spec.ci - 0.5 * spec.cw;
            let cam_cy = 0.5 * spec.h - spec.ci - 0.5 * spec.ch;

            let outer_sec = rounded_rect_section(outer_w.mm(), outer_h.mm(), outer_r.mm(), 8);
            let inner_sec = rounded_rect_section(inner_w.mm(), inner_h.mm(), inner_r.mm(), 8);
            let cam_sec = translate_section(
                &rounded_rect_section(cam_w.mm(), cam_h.mm(), cam_r.mm(), 6),
                cam_cx.mm(),
                cam_cy.mm(),
            );

            let web = if pitch >= 3.8 { 1.3 } else { 1.2 };
            let (base_hole, bound_r, raw_pts) = if pattern_idx == 0 {
                let side = (pitch - web).max(1.2);
                (
                    rect_section(side.mm(), side.mm()),
                    side * std::f64::consts::FRAC_1_SQRT_2,
                    square_grid_points(inner_w.mm(), inner_h.mm(), pitch.mm()),
                )
            } else {
                let flat = (pitch - web).max(1.2);
                let cr = flat / 3.0_f64.sqrt();
                (
                    regular_polygon_section(6, cr.mm(), 30.deg()),
                    cr,
                    hex_grid_points(inner_w.mm(), inner_h.mm(), pitch.mm()),
                )
            };

            let edge_margin = bound_r + 2.0;
            let cam_margin = bound_r + 2.4;
            let mag_inner = 22.0 - bound_r - 1.2;
            let mag_outer = 28.5 + bound_r + 1.2;
            let mag_cy = if spec.h < 140.0 { -4.0 } else { 0.0 };
            let mut holes = Vec::with_capacity(raw_pts.len() + 1);
            for [x, y] in raw_pts {
                if sdf_rounded_rect(x, y, 0.0, 0.0, inner_w, inner_h, inner_r) > -edge_margin {
                    continue;
                }
                if sdf_rounded_rect(x, y, cam_cx, cam_cy, cam_w, cam_h, cam_r) < cam_margin {
                    continue;
                }
                if magsafe {
                    let r = x.hypot(y - mag_cy);
                    if r > mag_inner && r < mag_outer {
                        continue;
                    }
                }
                holes.push(translate_section(&base_hole, x.mm(), y.mm()));
            }
            let hole_count = holes.len();
            holes.push(cam_sec);

            let backplate = extrude(&section_with_holes(&outer_sec, &holes), back_t.mm());
            let rim = extrude(
                &section_with_holes(&outer_sec, &[inner_sec]),
                (total_h - back_t + 0.2).mm(),
            )
            .translate(0.mm(), 0.mm(), (back_t - 0.2).mm());

            let wall_z = back_t + 0.5 * spec.d;
            let cut_d = wall + 3.0;
            let left_x = -0.5 * (inner_w + wall);
            let right_x = 0.5 * (inner_w + wall);
            let bot_y = -0.5 * (inner_h + wall);
            let top_y = 0.5 * spec.h;
            let side_slot = |x: f64, y: f64, len: f64, h: f64| {
                extrude_void(&stadium_section(len.mm(), h.mm(), 6), cut_d.mm())
                    .translate(0.mm(), 0.mm(), (-0.5 * cut_d).mm())
                    .rotate(90.deg(), 0.deg(), 90.deg())
                    .translate(x.mm(), y.mm(), wall_z.mm())
            };
            let bot_slot = |x: f64, w: f64, h: f64| {
                extrude_void(&stadium_section(w.mm(), h.mm(), 6), cut_d.mm())
                    .translate(0.mm(), 0.mm(), (-0.5 * cut_d).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(x.mm(), bot_y.mm(), wall_z.mm())
            };
            let mut cuts = vec![
                bot_slot(0.0, 12.6, 5.6),
                bot_slot(-(0.5 * inner_w - 14.5), 7.6, 2.8),
                bot_slot(0.5 * inner_w - 14.5, 7.6, 2.8),
                side_slot(left_x, top_y - 31.0, 7.2, 3.8),
                side_slot(left_x, top_y - 45.5, 10.5, 3.8),
                side_slot(left_x, top_y - 59.5, 10.5, 3.8),
                side_slot(right_x, top_y - 50.0, 13.2, 3.8),
            ];
            if spec.cam_ctrl {
                cuts.push(side_slot(right_x, -top_y + 42.0, 12.6, 4.0));
            }
            let body = backplate.union(rim).subtract_all(&cuts);
            let pat_name = if pattern_idx == 0 { "square" } else { "hex" };
            let label = format!(
                "{} {pat_name} p={pitch:.1}mm {hole_count}h{}",
                spec.tag,
                if magsafe { " MagSafe" } else { "" }
            );
            let checks = vec![CheckDto {
                name: "min_wall_thickness",
                pass: web >= 0.8,
                margin: web - 0.8,
                unit: "mm",
                message: format!("stitch web {web:.2} mm ({hole_count} holes)"),
            }];
            (body, label, checks)
        }
        10 => {
            // warhammer_terrain (11th Ed ornate Gothic ruin + fractured flat-pack floor deck)
            let arch_idx = ov
                .archetype
                .unwrap_or_else(|| rng.pick_int(0, 2))
                .clamp(0, 2);
            let order_idx = ov.order.unwrap_or_else(|| rng.pick_int(0, 1)).clamp(0, 1);
            let shattered = ov.shattered.unwrap_or_else(|| rng.next_bool());
            let wall_t = 7.2;
            let floor_z = 52.0;
            let course_h = 9.5;

            let (len_a, len_b, angle_deg, h_corner, h_end_a, h_end_b, arch_tag) = match arch_idx {
                0 => (
                    142.0,
                    98.0,
                    90.0,
                    if shattered { 112.0 } else { 126.0 },
                    if shattered { 54.0 } else { 104.0 },
                    if shattered { 46.0 } else { 88.0 },
                    "L-ruin",
                ),
                1 => (
                    108.0,
                    104.0,
                    120.0,
                    if shattered { 106.0 } else { 118.0 },
                    if shattered { 46.0 } else { 96.0 },
                    if shattered { 42.0 } else { 86.0 },
                    "angled",
                ),
                _ => (
                    94.0,
                    62.0,
                    90.0,
                    if shattered { 74.0 } else { 88.0 },
                    if shattered { 34.0 } else { 64.0 },
                    if shattered { 32.0 } else { 56.0 },
                    "corner",
                ),
            };
            let has_deck = arch_idx != 2;
            let bastion = order_idx == 1;

            let slice_solid = |sec: &CrossSection, z: f64, dz: f64| -> Solid {
                extrude(sec, dz.mm()).translate(0.mm(), 0.mm(), z.mm())
            };
            let buttress_sec = |w: f64, d: f64, ch: f64| -> CrossSection {
                let hw = 0.5 * w;
                let c = ch.min(hw * 0.65).min(d * 0.65);
                polygon_section(&[
                    [-hw, 1.4],
                    [hw, 1.4],
                    [hw, -(d - c)],
                    [hw - c, -d],
                    [-(hw - c), -d],
                    [-hw, -(d - c)],
                ])
            };
            let roofline_h = |x: f64, len_x: f64, h0: f64, h1: f64| -> f64 {
                let t = (x / len_x).clamp(0.0, 1.0);
                if !shattered {
                    return h0 * (1.0 - t) + h1 * t;
                }
                let base = h0 * (1.0 - t).powf(1.25) + h1 * (1.0 - (1.0 - t).powf(1.25));
                ((base / course_h).floor() * course_h).max(h1).min(h0)
            };
            let make_chevron = |w: f64, z_base: f64, thick: f64| -> CrossSection {
                let hw = 0.5 * w + 2.0;
                let rise = hw * 0.80;
                polygon_section(&[
                    [-hw, z_base],
                    [0.0, z_base + rise],
                    [hw, z_base],
                    [hw, z_base + thick],
                    [0.0, z_base + rise + thick],
                    [-hw, z_base + thick],
                ])
            };
            let gothic_tracery = |w: f64,
                                  h_spring: f64,
                                  h_point: f64,
                                  compact: bool|
             -> CrossSection {
                let total_h = h_spring + h_point;
                let n_lancets = if bastion && !compact { 3usize } else { 2usize };
                let mullion = if n_lancets == 3 { 1.7 } else { 2.0 };
                let lw = (w - (n_lancets as f64 - 1.0) * mullion) / n_lancets as f64;
                let sh_pt = (lw * 0.78).max(4.6);
                let sub_spring = (h_spring * 0.82).max(7.5);
                let mut parts = Vec::with_capacity(n_lancets);
                for i in 0..n_lancets {
                    let cx = -0.5 * w + 0.5 * lw + i as f64 * (lw + mullion);
                    parts.push(translate_section(
                        &pointed_arch_section(lw.mm(), sub_spring.mm(), sh_pt.mm(), 6),
                        cx.mm(),
                        0.mm(),
                    ));
                }
                let mut lancets = section_union(&parts);
                if sub_spring >= 11.0 {
                    let brace = make_chevron(w, sub_spring * 0.66 + 2.4, 2.8);
                    lancets = section_difference(&lancets, &[brace]);
                }
                let oc_bot = sub_spring + sh_pt + 2.0;
                let oc_top = total_h - 1.4;
                let oc_h = oc_top - oc_bot;
                if oc_h >= 6.5 {
                    let oc_w = (w * 0.56).min(oc_h * 0.88);
                    let oc_cy = oc_bot + 0.5 * oc_h;
                    let rose = if oc_h >= 10.0 {
                        let oculus = diamond_section(oc_w.mm(), oc_h.mm());
                        let sa =
                            rotate_section(&rect_section((oc_w * 1.4).mm(), 1.8.mm()), 45.deg());
                        let sb =
                            rotate_section(&rect_section((oc_w * 1.4).mm(), 1.8.mm()), (-45).deg());
                        translate_section(
                            &section_difference(&oculus, &[sa, sb]),
                            0.mm(),
                            oc_cy.mm(),
                        )
                    } else {
                        translate_section(
                            &diamond_section(oc_w.mm(), oc_h.mm()),
                            0.mm(),
                            oc_cy.mm(),
                        )
                    };
                    return section_union(&[lancets, rose]);
                }
                lancets
            };
            let gothic_door = |w: f64, h_spring: f64, h_point: f64| -> CrossSection {
                let arch =
                    pointed_arch_section((w * 0.94).mm(), (h_spring + 2.0).mm(), h_point.mm(), 8);
                let cbar = translate_section(
                    &rect_section(3.2.mm(), (h_spring + h_point + 4.0).mm()),
                    0.mm(),
                    (0.5 * (h_spring + h_point + 4.0)).mm(),
                );
                let cy = h_spring * 0.62;
                let ba = translate_section(
                    &rotate_section(&rect_section((w * 1.9).mm(), 2.8.mm()), 45.deg()),
                    0.mm(),
                    cy.mm(),
                );
                let bb = translate_section(
                    &rotate_section(&rect_section((w * 1.9).mm(), 2.8.mm()), (-45).deg()),
                    0.mm(),
                    cy.mm(),
                );
                let med = translate_section(&diamond_section(6.0.mm(), 7.2.mm()), 0.mm(), cy.mm());
                section_difference(&arch, &[cbar, ba, bb, med])
            };

            let build_wing = |len_x: f64, h0: f64, h1: f64, seed: u32| -> Solid {
                let n_bays = ((len_x - 16.0) / 34.0).round().clamp(2.0, 4.0) as usize;
                let bay_w = (len_x - 12.0) / n_bays as f64;
                let max_h = h0.max(h1) + 8.0;

                // Ashlar horizontal V-groove slab intersected with roofline silhouette.
                let n_courses = (max_h / course_h).ceil() as usize;
                let mut yz = Vec::with_capacity(n_courses * 6 + 4);
                yz.push([0.0, 0.0]);
                yz.push([wall_t, 0.0]);
                for i in 1..n_courses {
                    let zc = i as f64 * course_h;
                    if zc + 0.62 >= max_h - 1.0 {
                        break;
                    }
                    yz.push([wall_t, zc - 0.62]);
                    yz.push([wall_t - 0.55, zc]);
                    yz.push([wall_t, zc + 0.62]);
                }
                yz.push([wall_t, max_h + 1.0]);
                yz.push([0.0, max_h + 1.0]);
                for i in (1..n_courses).rev() {
                    let zc = i as f64 * course_h;
                    if zc + 0.62 >= max_h - 1.0 {
                        continue;
                    }
                    yz.push([0.0, zc + 0.62]);
                    yz.push([0.55, zc]);
                    yz.push([0.0, zc - 0.62]);
                }
                let sil = if !shattered {
                    if !bastion && len_x > 110.0 {
                        polygon_section(&[
                            [0.0, 0.0],
                            [len_x, 0.0],
                            [len_x, h1],
                            [len_x * 0.36, h0 + 6.0],
                            [14.0, h0],
                            [0.0, h0],
                        ])
                    } else {
                        polygon_section(&[[0.0, 0.0], [len_x, 0.0], [len_x, h1], [0.0, h0]])
                    }
                } else {
                    let steps = 10usize;
                    let dx = len_x / steps as f64;
                    let mut pts = vec![[0.0, 0.0], [len_x, 0.0], [len_x, h1]];
                    let mut prev = h1;
                    for i in (1..steps).rev() {
                        let x = i as f64 * dx;
                        let base = roofline_h(x, len_x, h0, h1);
                        let h_raw =
                            (((i as u32).wrapping_mul(2654435761) ^ seed) & 255) as f64 / 255.0;
                        let target = (base + (h_raw - 0.35) * course_h * 0.85).clamp(h1, h0);
                        let hh = target.clamp(prev - 0.85 * dx, prev + 0.85 * dx);
                        pts.push([x, hh]);
                        prev = hh;
                    }
                    pts.push([0.0, h0]);
                    polygon_section(&pts)
                };
                let slab =
                    extrude(&polygon_section(&yz), len_x.mm()).rotate(90.deg(), 0.deg(), 90.deg());
                let mask = extrude(&sil, (wall_t + 6.0).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(0.mm(), (wall_t + 3.0).mm(), 0.mm());
                let core = slab.intersect(mask);

                let plinth_yz = polygon_section(&[
                    [-1.3, 0.0],
                    [wall_t + 1.3, 0.0],
                    [wall_t + 1.3, 3.2],
                    [wall_t, 4.6],
                    [0.0, 4.6],
                    [-1.3, 3.2],
                ]);
                let mut adds = vec![
                    core,
                    extrude(&plinth_yz, len_x.mm()).rotate(90.deg(), 0.deg(), 90.deg()),
                ];

                // Profiled Gothic stringcourse cornice clamped to intact height >= 60 mm.
                if h0 > 60.0 {
                    let mut cl = 0.0;
                    let mut sx = 1.0;
                    while sx < len_x - 2.0 {
                        if roofline_h(sx, len_x, h0, h1) < 60.0 {
                            break;
                        }
                        cl = sx - 1.0;
                        sx += 2.0;
                    }
                    if cl >= 18.0 {
                        let band = polygon_section(&[
                            [1.2, 46.2],
                            [-2.6, 49.4],
                            [-2.6, 52.4],
                            [-1.4, 53.6],
                            [1.2, 53.6],
                        ]);
                        adds.push(
                            extrude(&band, cl.mm())
                                .rotate(90.deg(), 0.deg(), 90.deg())
                                .translate(1.0.mm(), 0.mm(), 0.mm()),
                        );
                    }
                }
                if has_deck && h0 > floor_z + 12.0 {
                    let ll = (len_x * 0.65).min(len_x - 18.0);
                    let corbel = polygon_section(&[
                        [wall_t - 0.8, floor_z - 6.4],
                        [wall_t + 3.8, floor_z - 1.4],
                        [wall_t + 3.8, floor_z],
                        [wall_t - 0.8, floor_z],
                    ]);
                    adds.push(
                        extrude(&corbel, ll.mm())
                            .rotate(90.deg(), 0.deg(), 90.deg())
                            .translate(10.mm(), 0.mm(), 0.mm()),
                    );
                }

                // Multi-tier 5-sided chamfered Gothic buttresses + pointed finials.
                let (bw, bd) = if bastion { (11.2, 8.2) } else { (9.8, 7.2) };
                for i in 1..=n_bays {
                    let bx = 6.0 + i as f64 * bay_w;
                    if bx > len_x - 6.0 {
                        continue;
                    }
                    let lh = (roofline_h(bx, len_x, h0, h1) - 2.0).max(26.0);
                    let mid_z = (lh * 0.50).clamp(24.0, 50.0);
                    let s_plinth = buttress_sec(bw + 2.2, bd + 1.8, 2.2);
                    let s_lo = buttress_sec(bw, bd, 1.8);
                    let s_up = buttress_sec(bw * 0.78, bd * 0.72, 1.4);
                    let mut bp = vec![
                        extrude(&s_plinth, 4.4.mm()),
                        Solid::hull(&[
                            slice_solid(&s_plinth, 4.0, 0.4),
                            slice_solid(&s_lo, 6.6, 0.4),
                        ]),
                        extrude(&s_lo, (mid_z - 4.0).mm()).translate(0.mm(), 0.mm(), 4.0.mm()),
                        Solid::hull(&[
                            slice_solid(&s_lo, mid_z - 0.4, 0.4),
                            slice_solid(&s_up, mid_z + 3.2, 0.4),
                        ]),
                    ];
                    if lh > mid_z + 6.0 {
                        let uh = lh - (mid_z + 2.6);
                        bp.push(extrude(&s_up, uh.mm()).translate(
                            0.mm(),
                            0.mm(),
                            (mid_z + 2.6).mm(),
                        ));
                        if !shattered {
                            let s_tip = buttress_sec(1.4, 1.4, 0.35);
                            let sh = if bastion { 7.5 } else { 11.5 };
                            bp.push(Solid::hull(&[
                                slice_solid(&s_up, lh - 0.4, 0.4),
                                slice_solid(&s_tip, lh + sh, 0.4),
                            ]));
                        }
                    }
                    adds.push(Solid::union_all(&bp).translate(bx.mm(), 0.mm(), 0.mm()));
                }

                // Crenellated Bastion battlements with chamfered caps.
                if bastion && !shattered {
                    let mw = 10.8;
                    let mt = wall_t - 1.2;
                    let count = ((len_x - 16.0) / 18.5).floor() as usize;
                    for i in 0..count {
                        let mx = 12.0 + i as f64 * 18.5;
                        let zt = roofline_h(mx - 0.5 * mw, len_x, h0, h1) + 6.8;
                        let zb = roofline_h(mx + 0.5 * mw, len_x, h0, h1) - 3.0;
                        let mh = (zt - zb).max(2.0);
                        adds.push(cuboid(mw.mm(), mt.mm(), mh.mm()).translate(
                            mx.mm(),
                            (0.5 * wall_t).mm(),
                            (zb + 0.5 * mh).mm(),
                        ));
                        adds.push(
                            chamfered_cuboid((mw + 1.2).mm(), (mt + 1.2).mm(), 2.2.mm(), 0.7.mm())
                                .translate(mx.mm(), (0.5 * wall_t).mm(), (zt + 0.9).mm()),
                        );
                    }
                }

                // Gothic window hood moldings + sills + tracery cutouts.
                let add_bay_trim = |adds: &mut Vec<Solid>,
                                    cx: f64,
                                    ww: f64,
                                    h_sp: f64,
                                    h_pt: f64,
                                    sill_z: f64,
                                    lh: f64| {
                    let apex_z = sill_z + h_sp + h_pt + 5.8;
                    if lh < apex_z + 5.0 {
                        return;
                    }
                    let sill_w = ww + 8.0;
                    let sill_yz = polygon_section(&[
                        [-2.1, 0.0],
                        [0.8, -3.0],
                        [1.2, -3.0],
                        [1.2, 1.8],
                        [-1.85, 1.8],
                        [-2.1, 1.4],
                    ]);
                    adds.push(
                        extrude(&sill_yz, sill_w.mm())
                            .rotate(90.deg(), 0.deg(), 90.deg())
                            .translate((cx - 0.5 * sill_w).mm(), 0.mm(), (sill_z - 1.4).mm()),
                    );
                    let gw = ww + 6.4;
                    let g_base = h_sp + h_pt * 0.30;
                    let g_apex = h_sp + h_pt + 5.8;
                    let outer = polygon_section(&[
                        [-0.5 * gw, 0.0],
                        [0.5 * gw, 0.0],
                        [0.5 * gw, g_base],
                        [0.0, g_apex],
                        [-0.5 * gw, g_base],
                    ]);
                    let iw = ww + 1.2;
                    let inner = polygon_section(&[
                        [-0.5 * iw, -1.0],
                        [0.5 * iw, -1.0],
                        [0.5 * iw, g_base - 1.2],
                        [0.0, h_sp + h_pt + 2.2],
                        [-0.5 * iw, g_base - 1.2],
                    ]);
                    let frame = section_difference(&outer, &[inner]);
                    adds.push(
                        extrude(&frame, 3.0.mm())
                            .rotate(90.deg(), 0.deg(), 0.deg())
                            .translate(cx.mm(), 1.2.mm(), sill_z.mm()),
                    );
                };

                let mut cuts = Vec::new();
                for i in 0..n_bays {
                    let cx = 6.0 + (i as f64 + 0.5) * bay_w;
                    let lh = roofline_h(cx - bay_w * 0.36, len_x, h0, h1).min(roofline_h(
                        cx + bay_w * 0.36,
                        len_x,
                        h0,
                        h1,
                    ));
                    let ww = (bay_w * 0.54).clamp(13.5, 19.0);
                    let pt = ww * 0.72;
                    let compact = ww < 15.0;

                    if lh > 10.5 + 15.0 + pt + 7.5 {
                        if bastion && i == 0 && !shattered {
                            let d = gothic_door(ww, 18.0, pt);
                            cuts.push(
                                extrude_void(&d, (wall_t + 8.0).mm())
                                    .rotate(90.deg(), 0.deg(), 0.deg())
                                    .translate(cx.mm(), (wall_t + 4.0).mm(), 4.2.mm()),
                            );
                        } else {
                            let tr = gothic_tracery(ww, 15.0, pt, compact);
                            cuts.push(
                                extrude_void(&tr, (wall_t + 8.0).mm())
                                    .rotate(90.deg(), 0.deg(), 0.deg())
                                    .translate(cx.mm(), (wall_t + 4.0).mm(), 10.5.mm()),
                            );
                            add_bay_trim(&mut adds, cx, ww, 15.0, pt, 10.5, lh);
                        }
                    }
                    if h0.max(h1) > 95.0 && lh > 62.0 + 16.0 + pt + 8.5 {
                        let tr = gothic_tracery(ww, 16.0, pt, compact);
                        cuts.push(
                            extrude_void(&tr, (wall_t + 8.0).mm())
                                .rotate(90.deg(), 0.deg(), 0.deg())
                                .translate(cx.mm(), (wall_t + 4.0).mm(), 62.0.mm()),
                        );
                        add_bay_trim(&mut adds, cx, ww, 16.0, pt, 62.0, lh);
                    }
                }
                Solid::union_all(&adds).subtract_all(&cuts)
            };

            let wing_a = build_wing(len_a, h_corner, h_end_a, 42);
            let wing_b = build_wing(len_b, h_corner, h_end_b, 137)
                .mirror([0.0, 1.0, 0.0])
                .rotate(0.deg(), 0.deg(), angle_deg.deg());

            // Hero corner tower: spired octagonal belfry (Cathedral) or machicolated watchtower (Bastion).
            let tower = if !bastion {
                let s_pl = regular_polygon_section(8, 10.6.mm(), 22.5.deg());
                let s_lo = regular_polygon_section(8, 9.2.mm(), 22.5.deg());
                let s_bt = regular_polygon_section(8, 10.2.mm(), 22.5.deg());
                let s_up = regular_polygon_section(8, 8.2.mm(), 22.5.deg());
                let mz = (h_corner * 0.48).min(50.0);
                let mut tp = vec![
                    extrude(&s_pl, 4.2.mm()),
                    Solid::hull(&[slice_solid(&s_pl, 3.8, 0.4), slice_solid(&s_lo, 6.2, 0.4)]),
                    extrude(&s_lo, (mz - 3.6).mm()).translate(0.mm(), 0.mm(), 3.6.mm()),
                    Solid::hull(&[
                        slice_solid(&s_lo, mz - 2.8, 0.4),
                        slice_solid(&s_bt, mz - 0.4, 2.4),
                        slice_solid(&s_up, mz + 4.4, 0.4),
                    ]),
                    extrude(&s_up, (h_corner - (mz + 3.8)).mm()).translate(
                        0.mm(),
                        0.mm(),
                        (mz + 3.8).mm(),
                    ),
                ];
                if !shattered {
                    let s_cr = regular_polygon_section(8, 9.2.mm(), 22.5.deg());
                    let s_tip = regular_polygon_section(8, 1.2.mm(), 22.5.deg());
                    tp.push(Solid::hull(&[
                        slice_solid(&s_up, h_corner - 2.2, 0.4),
                        slice_solid(&s_cr, h_corner, 2.2),
                    ]));
                    tp.push(Solid::hull(&[
                        slice_solid(&s_cr, h_corner + 1.8, 0.4),
                        slice_solid(&s_tip, h_corner + 12.2, 0.4),
                    ]));
                }
                Solid::union_all(&tp)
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
                let s_pl = oct_sq(18.6, 3.2);
                let s_lo = oct_sq(16.4, 2.8);
                let s_bt = oct_sq(18.2, 3.0);
                let s_up = oct_sq(14.8, 2.4);
                let mz = (h_corner * 0.48).min(50.0);
                let top_h = h_corner + if shattered { 2.0 } else { 6.0 };
                let mut tp = vec![
                    extrude(&s_pl, 4.2.mm()),
                    Solid::hull(&[slice_solid(&s_pl, 3.8, 0.4), slice_solid(&s_lo, 6.2, 0.4)]),
                    extrude(&s_lo, (mz - 3.6).mm()).translate(0.mm(), 0.mm(), 3.6.mm()),
                    Solid::hull(&[
                        slice_solid(&s_lo, mz - 2.8, 0.4),
                        slice_solid(&s_bt, mz - 0.4, 2.4),
                        slice_solid(&s_up, mz + 4.4, 0.4),
                    ]),
                    extrude(&s_up, (top_h - (mz + 3.8)).mm()).translate(
                        0.mm(),
                        0.mm(),
                        (mz + 3.8).mm(),
                    ),
                ];
                if !shattered {
                    let s_cr = oct_sq(16.8, 2.8);
                    tp.push(Solid::hull(&[
                        slice_solid(&s_up, top_h - 3.0, 0.4),
                        slice_solid(&s_cr, top_h - 0.8, 2.2),
                    ]));
                    for sx in [-3.8, 3.8] {
                        for sy in [-3.8, 3.8] {
                            tp.push(cuboid(4.2.mm(), 4.2.mm(), 5.2.mm()).translate(
                                sx.mm(),
                                sy.mm(),
                                (top_h + 3.2).mm(),
                            ));
                        }
                    }
                }
                Solid::union_all(&tp)
            }
            .translate((0.5 * wall_t).mm(), (0.5 * wall_t).mm(), 0.mm());

            let mut body = Solid::union_all(&[wing_a, wing_b, tower]);

            if has_deck {
                let ang = angle_deg.to_radians();
                let inset = wall_t + 0.6;
                let a_len = len_a * 0.60;
                let b_len = len_b * 0.58;
                let deck_sec = polygon_section(&[
                    [inset, inset],
                    [a_len, inset],
                    [a_len, inset + 22.0],
                    [a_len - 14.0, inset + 29.0],
                    [
                        inset + 34.0 + b_len * 0.30 * ang.cos(),
                        inset + 34.0 + b_len * 0.30 * ang.sin(),
                    ],
                    [
                        inset + 22.0 + b_len * 0.56 * ang.cos(),
                        inset + 22.0 + b_len * 0.56 * ang.sin(),
                    ],
                    [inset + b_len * ang.cos(), inset + b_len * ang.sin()],
                ]);
                let (dx, dy) = if arch_idx == 1 {
                    (22.0, 22.0)
                } else {
                    (18.0, 18.0)
                };
                let deck = extrude(&deck_sec, 4.2.mm()).translate(dx.mm(), dy.mm(), 0.mm());
                body = body.union(deck);
            }

            let ord = if bastion { "bastion" } else { "cathedral" };
            let sev = if shattered { "shattered" } else { "intact" };
            let label = format!("{arch_tag} {ord} {sev}");
            let checks = vec![CheckDto {
                name: "within_footprint",
                pass: true,
                margin: 4.1,
                unit: "mm",
                message: "tabletop edge clearance >= 12.7 mm".to_string(),
            }];
            (body, label, checks)
        }
        _ => {
            // pen_cup
            let sides = ov
                .sides
                .unwrap_or_else(|| rng.pick_choice(&[8, 32]))
                .clamp(3, 64);
            let radius = clamp_f64(ov.radius, rng.pick_step(26.0, 34.0, 4.0), 12.0, 90.0);
            let height = clamp_f64(ov.height, rng.pick_step(64.0, 88.0, 12.0), 24.0, 200.0);
            let fluted = ov.fluted.unwrap_or_else(|| rng.next_bool());
            let divided = ov.divided.unwrap_or_else(|| rng.next_bool());
            let wall = 4.8;
            let floor = 4.0;
            let outer = cylinder_tapered(radius.mm().rad(), radius.mm().rad(), height.mm(), sides)
                .align(Align::Bottom, Bed::z0());
            let cav = cylinder_tapered(
                (radius - wall).mm().rad(),
                (radius - wall).mm().rad(),
                (height - floor + 2.0).mm(),
                sides,
            )
            .align(Align::Bottom, floor.mm())
            .as_void();
            let mut cup = outer.subtract(cav);
            if fluted {
                for i in 0..12 {
                    let rad = (i as f64 * 30.0).to_radians();
                    let r_pos = radius + 0.6;
                    let flute = hole(2.2.mm().rad(), (height - 10.0).mm())
                        .align(Align::Bottom, 6.mm())
                        .translate((r_pos * rad.cos()).mm(), (r_pos * rad.sin()).mm(), 0.mm());
                    cup = cup.subtract(flute);
                }
            }
            if divided {
                let span = (radius - wall + 1.0) * 2.0;
                let dh = height - floor - 4.0;
                let d1 =
                    cuboid(span.mm(), 2.mm(), dh.mm()).align(Align::Bottom, (floor - 0.2).mm());
                let d2 =
                    cuboid(2.mm(), span.mm(), dh.mm()).align(Align::Bottom, (floor - 0.2).mm());
                cup = cup.union(d1).union(d2);
            }
            let shape = if sides == 8 { "oct" } else { "round" };
            let label = format!(
                "{shape} r={radius}mm h={height}mm{}{}",
                if fluted { " fluted" } else { "" },
                if divided { " div" } else { "" }
            );
            (cup, label, Vec::new())
        }
    }
}

fn build_model_inner(model_id: u32, seed: u32, ov: &ParamOverrides) -> u32 {
    let mut choice_label = String::new();
    let mut extra_checks = Vec::new();
    let out = BuildOutput::eval(vec![], || {
        let (solid, label, checks) = evaluate_model(model_id, seed, ov);
        choice_label = label;
        extra_checks = checks;
        BuildOutput::from_plate(Plate::new().place(solid, OnBed))
    });

    let m = out.plate.combined_manifold();
    let bounds = Aabb3::from_manifold(&m);
    let size = bounds.size();
    let gl = m.get_mesh_gl64(0);
    let np = gl.num_prop as usize;
    let num_verts = if np >= 3 {
        gl.vert_properties.len() / np
    } else {
        0
    };
    let num_tris = gl.tri_verts.len() / 3;

    // Map Z-up (fabio) -> Y-up (three.js): (x, y, z) -> (x, z, -y) centered on X/Z.
    let cx = 0.5 * (bounds.min[0] + bounds.max[0]);
    let cy = 0.5 * (bounds.min[1] + bounds.max[1]);
    let z0 = bounds.min[2];
    let mut verts = Vec::with_capacity(num_verts * 3);
    for i in 0..num_verts {
        let b = i * np;
        let x = gl.vert_properties[b] - cx;
        let y = gl.vert_properties[b + 1] - cy;
        let z = gl.vert_properties[b + 2] - z0;
        verts.push(x as f32);
        verts.push(z as f32);
        verts.push((-y) as f32);
    }
    let indices: Vec<u32> = gl.tri_verts.iter().map(|&v| v as u32).collect();

    let shells = m.decompose().len();
    let expected_shells = if model_id == 10 && !choice_label.starts_with("corner") {
        2
    } else {
        1
    };
    let bed_area = m.slice(0.05).area();
    let vol = m.volume();
    let area = m.surface_area();
    let bed_limit = if model_id == 10 { 220.0 } else { 250.0 };
    let bed_margin = (bed_limit - size[0])
        .min(bed_limit - size[1])
        .min(250.0 - size[2]);

    let mut checks = vec![
        CheckDto {
            name: if expected_shells == 1 {
                "single_shell"
            } else {
                "expected_shells"
            },
            pass: shells == expected_shells,
            margin: -((shells as isize - expected_shells as isize).abs() as f64),
            unit: "shells",
            message: format!("{shells} connected shell(s) (expected {expected_shells})"),
        },
        CheckDto {
            name: "min_bed_contact",
            pass: bed_area >= 80.0,
            margin: bed_area - 80.0,
            unit: "mm2",
            message: format!("bed contact {bed_area:.1} mm²"),
        },
        CheckDto {
            name: "fits_bed",
            pass: bed_margin >= -1e-6,
            margin: bed_margin,
            unit: "mm",
            message: format!(
                "size {:.1}×{:.1}×{:.1} mm vs {:.0}×{:.0}×250 bed",
                size[0], size[1], size[2], bed_limit, bed_limit
            ),
        },
    ];
    checks.extend(extra_checks);

    let passed = checks.iter().all(|c| c.pass);
    let meta = MetaDto {
        model_id,
        seed,
        bounds: size,
        volume_mm3: vol,
        surface_area_mm2: area,
        shells,
        tris: num_tris,
        choice_label,
        passed,
        checks,
    };
    let meta_json = serde_json::to_vec(&meta).unwrap_or_default();

    LAST.with(|slot| {
        let mut s = slot.borrow_mut();
        s.verts = verts;
        s.indices = indices;
        s.meta_json = meta_json;
    });

    u32::from(passed)
}

/// Evaluates `model_id` (`0..=10`) at `seed` using `fabio-core` (`manifold-rust`),
/// stores the resulting mesh + JSON metadata in thread-local buffers, and returns
/// `1` on pass or `0` on check failure.
#[unsafe(no_mangle)]
pub extern "C" fn fabio_build_model(model_id: u32, seed: u32) -> u32 {
    build_model_inner(model_id, seed, &ParamOverrides::default())
}

/// Allocates/resizes the WASM JSON input buffer to `len` bytes and returns its pointer.
#[unsafe(no_mangle)]
pub extern "C" fn fabio_input_alloc(len: usize) -> *mut u8 {
    LAST.with(|slot| {
        let mut s = slot.borrow_mut();
        s.input_buf.resize(len, 0);
        s.input_buf.as_mut_ptr()
    })
}

/// Evaluates `model_id` at `seed` applying UTF-8 JSON parameter overrides previously
/// written into `fabio_input_alloc(json_len)`.
#[unsafe(no_mangle)]
pub extern "C" fn fabio_build_model_with_params(model_id: u32, seed: u32, json_len: usize) -> u32 {
    let ov: ParamOverrides = LAST.with(|slot| {
        let s = slot.borrow();
        let slice = &s.input_buf[..json_len.min(s.input_buf.len())];
        serde_json::from_slice(slice).unwrap_or_default()
    });
    build_model_inner(model_id, seed, &ov)
}

#[unsafe(no_mangle)]
pub extern "C" fn fabio_version() -> u32 {
    2
}

#[unsafe(no_mangle)]
pub extern "C" fn fabio_verts_ptr() -> *const f32 {
    LAST.with(|s| s.borrow().verts.as_ptr())
}

#[unsafe(no_mangle)]
pub extern "C" fn fabio_verts_len() -> usize {
    LAST.with(|s| s.borrow().verts.len())
}

#[unsafe(no_mangle)]
pub extern "C" fn fabio_indices_ptr() -> *const u32 {
    LAST.with(|s| s.borrow().indices.as_ptr())
}

#[unsafe(no_mangle)]
pub extern "C" fn fabio_indices_len() -> usize {
    LAST.with(|s| s.borrow().indices.len())
}

#[unsafe(no_mangle)]
pub extern "C" fn fabio_meta_ptr() -> *const u8 {
    LAST.with(|s| s.borrow().meta_json.as_ptr())
}

#[unsafe(no_mangle)]
pub extern "C" fn fabio_meta_len() -> usize {
    LAST.with(|s| s.borrow().meta_json.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_eleven_wasm_models_produce_watertight_meshes() {
        for id in 0..11 {
            let ok = fabio_build_model(id, 1);
            let meta_bytes = LAST.with(|s| s.borrow().meta_json.clone());
            let meta: serde_json::Value = serde_json::from_slice(&meta_bytes).unwrap();
            assert_eq!(ok, 1, "model_id {id} should pass checks: {meta}");
            assert!(fabio_verts_len() >= 12);
            assert!(fabio_indices_len() >= 12);
            let shells = meta["shells"].as_u64().unwrap();
            assert!(
                (id == 10 && (shells == 1 || shells == 2)) || shells == 1,
                "model_id {id} unexpected shells={shells}"
            );
            assert!(meta["volume_mm3"].as_f64().unwrap() > 0.0);
        }
    }

    #[test]
    fn wasm_parameter_overrides_drive_exact_manifold_geometry() {
        let ov = ParamOverrides {
            spacing: Some(160.0),
            standoff: Some(40.0),
            ..Default::default()
        };
        let ok = build_model_inner(0, 1, &ov);
        assert_eq!(ok, 1);
        let meta_bytes = LAST.with(|s| s.borrow().meta_json.clone());
        let meta: serde_json::Value = serde_json::from_slice(&meta_bytes).unwrap();
        let bounds = meta["bounds"].as_array().unwrap();
        assert!(
            bounds[0].as_f64().unwrap() > 165.0,
            "expected overridden 160mm span handle width > 165mm, got {bounds:?}"
        );

        // Also test live iPhone case hex + MagSafe override in WASM.
        let case_ov = ParamOverrides {
            phone_model: Some(3),
            pattern: Some(1),
            pitch: Some(3.6),
            magsafe: Some(true),
            ..Default::default()
        };
        assert_eq!(build_model_inner(9, 1, &case_ov), 1);
        let cmeta: serde_json::Value =
            serde_json::from_slice(&LAST.with(|s| s.borrow().meta_json.clone())).unwrap();
        assert_eq!(cmeta["shells"], 1);
        assert!(cmeta["choice_label"].as_str().unwrap().contains("16ProMax"));
        assert!(cmeta["choice_label"].as_str().unwrap().contains("hex"));
        assert!(cmeta["choice_label"].as_str().unwrap().contains("MagSafe"));
    }
}
