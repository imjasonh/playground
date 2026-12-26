//! Minimal C-ABI WebAssembly kernel exposing `fabio-core` (`manifold-rust`)
//! geometry evaluation, exact watertight meshes, and metadata JSON to `fabio-web`.
//!
//! Zero `wasm-bindgen` CLI dependency: builds directly with
//! `cargo build --release --target wasm32-unknown-unknown -p fabio-wasm`.

use fabio_core::{
    Aabb3, Align, Bed, BuildOutput, OnBed, Plate, Shape, Solid, UnitExt, cuboid, cuboid_void,
    cylinder, cylinder_tapered, extrude, hole,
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

            let leg_a = cylinder(leg_r.mm(), standoff.mm()).translate(
                (-spacing * 0.5).mm(),
                0.mm(),
                (standoff * 0.5).mm(),
            );
            let leg_b = cylinder(leg_r.mm(), standoff.mm()).translate(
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
                hole((screw * 0.5).mm(), 10.mm()).translate((-spacing * 0.5).mm(), 0.mm(), 5.mm());
            let hb =
                hole((screw * 0.5).mm(), 10.mm()).translate((spacing * 0.5).mm(), 0.mm(), 5.mm());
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
                                let p = hole(3.1.mm(), 2.6.mm()).translate(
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
                let ch = hole((cable_dia * 0.5).mm(), (depth + 2.0).mm())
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
            let h1 = hole(2.2.mm(), (wall + 4.0).mm())
                .rotate(0.deg(), 90.deg(), 0.deg())
                .translate((wall * 0.5).mm(), 38.mm(), (width * 0.5).mm());
            let h2 = hole(2.2.mm(), (wall + 4.0).mm())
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
            let outer = cylinder_tapered(base_r.mm(), top_r.mm(), height.mm(), sides)
                .align(Align::Bottom, Bed::z0());
            let rim = cylinder_tapered((top_r + 2.0).mm(), (top_r + 2.0).mm(), 6.mm(), sides)
                .align(Align::Bottom, (height - 6.0).mm());
            let cav = cylinder_tapered(
                (base_r - wall).mm(),
                (top_r - wall).mm(),
                (height - floor + 2.0).mm(),
                sides,
            )
            .align(Align::Bottom, floor.mm())
            .as_void();
            let mut pot = outer.union(rim).subtract(cav);
            pot = pot.subtract(hole(3.mm(), (floor + 4.0).mm()).translate(
                0.mm(),
                0.mm(),
                (floor * 0.5).mm(),
            ));
            if drains >= 2 {
                let off = base_r * 0.45;
                for sx in [-1.0, 1.0] {
                    pot = pot.subtract(hole(2.2.mm(), (floor + 4.0).mm()).translate(
                        (sx * off).mm(),
                        0.mm(),
                        (floor * 0.5).mm(),
                    ));
                }
            }
            if drains >= 3 {
                let off = base_r * 0.45;
                for sy in [-1.0, 1.0] {
                    pot = pot.subtract(hole(2.2.mm(), (floor + 4.0).mm()).translate(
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
            let h1 = hole(2.2.mm(), (thick + 4.0).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(16.mm(), (drop_h + thick * 0.5).mm(), 7.mm());
            let h2 = hole(2.2.mm(), (thick + 4.0).mm())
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
            let outer = cylinder_tapered(radius.mm(), radius.mm(), height.mm(), sides)
                .align(Align::Bottom, Bed::z0());
            let cav = cylinder_tapered(
                (radius - wall).mm(),
                (radius - wall).mm(),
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
                    let flute = hole(2.2.mm(), (height - 10.0).mm())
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
    let bed_area = m.slice(0.05).area();
    let vol = m.volume();
    let area = m.surface_area();
    let bed_margin = (250.0 - size[0]).min(250.0 - size[1]).min(250.0 - size[2]);

    let mut checks = vec![
        CheckDto {
            name: "single_shell",
            pass: shells == 1,
            margin: if shells == 1 {
                0.0
            } else {
                -(shells as f64 - 1.0)
            },
            unit: "shells",
            message: format!("{shells} connected shell(s)"),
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
                "size {:.1}×{:.1}×{:.1} mm vs 250³ bed",
                size[0], size[1], size[2]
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

/// Evaluates `model_id` (`0..=8`) at `seed` using `fabio-core` (`manifold-rust`),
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
    fn all_nine_wasm_models_produce_watertight_single_shell_meshes() {
        for id in 0..9 {
            let ok = fabio_build_model(id, 1);
            assert_eq!(ok, 1, "model_id {id} should pass checks");
            assert!(fabio_verts_len() >= 12);
            assert!(fabio_indices_len() >= 12);
            let meta_bytes = LAST.with(|s| s.borrow().meta_json.clone());
            let meta: serde_json::Value = serde_json::from_slice(&meta_bytes).unwrap();
            assert_eq!(meta["shells"], 1, "model_id {id} must be 1 shell");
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
    }
}
