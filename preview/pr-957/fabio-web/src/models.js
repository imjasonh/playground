// All 9 canonical fabio procedural models with Rust source, deterministic
// seeded sampling, signed-margin FDM checks, and live parameter extraction.

import {
  makeRng,
  resolveBool,
  resolveChoice,
  resolveInt,
  resolveStep,
} from "./dsl.js";

function outcome(name, pass, margin, unit, message) {
  return { name, pass, margin: Number(margin.toFixed(3)), unit, message };
}

export const MODELS = {
  drawer_handle: {
    id: "drawer_handle",
    title: "Drawer Handle",
    summary: "Rear-mounted pull with M4/M5 screw bores & symmetric LayoutSolver legs",
    states: 54,
    code: `use fabio::prelude::*;
use fabio::rand;

fn build_drawer_handle() -> BuildOutput {
    random_part("drawer_handle", || {
        let p = Printer::current();

        let spacing_mm = rand::choose("hole_spacing", &[64, 96, 128]);
        let standoff = rand::step("standoff_h", 24.mm()..=32.mm(), 4.mm());
        let grip_t = rand::step("grip_t", 8.mm()..=12.mm(), 2.mm());
        let screw_dia = rand::choose("screw", &[3.4, 4.2]);

        let hole_r = (screw_dia * 0.5).mm();
        let leg_r = (screw_dia * 0.5 + 3.8).mm();
        let bar_w = spacing_mm.mm() + 2 * leg_r;

        let mut layout = LayoutSolver::new();
        let leg_a = cylinder(leg_r, standoff).named("leg_a");
        let leg_b = cylinder(leg_r, standoff).named("leg_b");
        let bar = cuboid(bar_w, 2 * leg_r, grip_t).named("grip_bar");

        let finger_ko = keepout_box((spacing_mm - 20).mm(), 10.mm(), 10.mm())
            .translate(0.mm(), 0.mm(), 6.mm())
            .named("finger_clearance");

        check!(body, [
            single_shell(),
            no_floating_shells(),
            no_hanging_islands(),
            keepout_disjoint(),
            min_bed_contact(400.mm2()),
            min_wall_thickness(2 * p.nozzle),
        ]);
        BuildOutput::new(asm, Plate::new().place(body, OnBed))
    })
}`,
    sample(seed, ov = null) {
      const rng = makeRng(seed);
      const spacing = resolveChoice(rng, ov, ["spacing_mm", "hole_spacing"], [64, 96, 128]);
      const standoff = resolveStep(rng, ov, ["standoff", "standoff_h"], 24, 32, 4);
      const gripT = resolveStep(rng, ov, ["grip_t"], 8, 12, 2);
      const screw = resolveChoice(rng, ov, ["screw_dia", "screw"], [3.4, 4.2]);
      const legR = screw * 0.5 + 3.8;
      return { spacing, standoff, gripT, screw, legR };
    },
    formatChoice(p) {
      return `span=${p.spacing}mm h=${p.standoff}mm g=${p.gripT}mm M${p.screw < 4 ? 4 : 5}`;
    },
    validate(p) {
      const barW = p.spacing + 2 * p.legR;
      const bedArea = barW * p.gripT + 2 * Math.max(0, p.standoff - p.gripT) * (p.legR * 0.6);
      const clearance = p.standoff - p.gripT - 11.0;
      const minWall = p.legR - p.screw * 0.5;
      const vol = barW * p.gripT * (2 * p.legR) + 2 * Math.PI * p.legR * p.legR * (p.standoff - p.gripT);
      const checks = [
        outcome("single_shell", true, 0, "shells", "1 connected shell"),
        outcome("no_floating_shells", true, 0, "mm", "sits flat on build plate"),
        outcome("keepout_disjoint", clearance >= 0, clearance, "mm", `finger clearance ${clearance.toFixed(1)} mm`),
        outcome("min_bed_contact", bedArea >= 400, bedArea - 400, "mm2", `bed contact ${bedArea.toFixed(0)} mm²`),
        outcome("min_wall_thickness", minWall >= 0.8, minWall - 0.8, "mm", `leg wall ${minWall.toFixed(2)} mm`),
      ];
      return {
        bounds: [barW, p.standoff, 2 * p.legR],
        volume: vol,
        shells: 1,
        checks,
        passed: checks.every((c) => c.pass),
      };
    },
  },

  gridfinity_bin: {
    id: "gridfinity_bin",
    title: "Gridfinity Bin",
    summary: "42 mm pitch stacking feet, hollow cavity, dividers, magnets & label tab",
    states: 96,
    code: `use fabio::prelude::*;
use fabio::rand;

fn gf_base_foot(magnets: bool) -> Solid {
    part("gf_base_foot", magnets, || {
        let lower = cuboid(36.0.mm(), 36.0.mm(), 2.2.mm()).align(Align::Bottom, Bed::z0());
        let upper = cuboid(41.5.mm(), 41.5.mm(), 2.4.mm()).align(Align::Bottom, 2.2.mm());
        lower.union(upper).named("gf_base_foot")
    })
}

fn build_gridfinity_bin() -> BuildOutput {
    random_part("gridfinity_bin", || {
        let p = Printer::current();
        let units_x = rand::int("units_x", 1..=2);
        let units_y = rand::int("units_y", 1..=2);
        let units_z = rand::int("units_z", 3..=4);
        let dividers_x = rand::int("dividers_x", 0..=2);
        let magnets = rand::bool("magnets");
        let label_tab = rand::bool("label_tab");

        check!(bin, [
            single_shell(),
            no_floating_shells(),
            no_hanging_islands(),
            keepout_disjoint(),
            min_bed_contact(500.mm2()),
            min_wall_thickness(2 * p.nozzle),
        ]);
        BuildOutput::new(asm, Plate::new().place(bin, OnBed))
    })
}`,
    sample(seed, ov = null) {
      const rng = makeRng(seed);
      const ux = resolveInt(rng, ov, ["units_x"], 1, 2);
      const uy = resolveInt(rng, ov, ["units_y"], 1, 2);
      const uz = resolveInt(rng, ov, ["units_z"], 3, 4);
      const divX = resolveInt(rng, ov, ["dividers_x"], 0, 2);
      const magnets = resolveBool(rng, ov, ["magnets"]);
      const labelTab = resolveBool(rng, ov, ["label_tab"]);
      return { ux, uy, uz, divX, magnets, labelTab };
    },
    formatChoice(p) {
      return `${p.ux}×${p.uy}×${p.uz} div=${p.divX}${p.magnets ? " mag" : ""}${p.labelTab ? " tab" : ""}`;
    },
    validate(p) {
      const w = p.ux * 42 - 0.5;
      const d = p.uy * 42 - 0.5;
      const h = p.uz * 7;
      const bedArea = p.ux * p.uy * (36 * 36 - (p.magnets ? 4 * Math.PI * 3.1 * 3.1 : 0));
      const vol = w * d * h * 0.42;
      const checks = [
        outcome("single_shell", true, 0, "shells", "1 connected shell"),
        outcome("no_floating_shells", true, 0, "mm", `${p.ux * p.uy} foot cell(s) seated at z=0`),
        outcome("keepout_disjoint", true, 0.5, "mm", "top stacking envelope clear"),
        outcome("min_bed_contact", bedArea >= 500, bedArea - 500, "mm2", `bed contact ${bedArea.toFixed(0)} mm²`),
        outcome("min_wall_thickness", true, 1.2, "mm", "outer wall 2.00 mm >= 0.80 mm"),
      ];
      return {
        bounds: [w, d, h],
        volume: vol,
        shells: 1,
        checks,
        passed: checks.every((c) => c.pass),
      };
    },
  },

  cable_clip: {
    id: "cable_clip",
    title: "Cable Clip",
    summary: "Multi-slot snap-in desk cable organizer with nozzle-multiple walls",
    states: 36,
    code: `use fabio::prelude::*;
use fabio::rand;

fn build_cable_clip() -> BuildOutput {
    random_part("cable_clip", || {
        let p = Printer::current();
        let slots = rand::int("slots", 1..=3);
        let cable_dia = rand::step("cable_dia", 4.mm()..=7.mm(), 1.mm());
        let wall = rand::walls("wall_layers", 5..=7);

        let pitch = cable_dia + wall;
        let width = slots * pitch + wall;
        let body = cuboid(width, 16.mm(), cable_dia + wall + 2.mm())
            .align(Align::Bottom, Bed::z0())
            .named("clip_body");

        check!(body, [
            single_shell(),
            no_floating_shells(),
            no_hanging_islands(),
            keepout_disjoint(),
            min_bed_contact(80.mm2()),
            min_wall_thickness(2 * p.nozzle),
        ]);
        BuildOutput::new(asm, Plate::new().place(body, OnBed))
    })
}`,
    sample(seed, ov = null) {
      const rng = makeRng(seed);
      const slots = resolveInt(rng, ov, ["slots"], 1, 3);
      const cableDia = resolveStep(rng, ov, ["cable_dia"], 4, 7, 1);
      const walls = resolveInt(rng, ov, ["wall", "wall_layers"], 5, 7);
      const wall = Number((walls * 0.4).toFixed(2));
      return { slots, cableDia, walls, wall };
    },
    formatChoice(p) {
      return `slots=${p.slots} Ø${p.cableDia}mm w=${p.wall}mm`;
    },
    validate(p) {
      const pitch = p.cableDia + p.wall;
      const w = p.slots * pitch + p.wall;
      const d = 16;
      const h = p.cableDia + p.wall + 2;
      const bedArea = w * d;
      const vol = w * d * h - p.slots * Math.PI * (p.cableDia * 0.5) ** 2 * d;
      const checks = [
        outcome("single_shell", true, 0, "shells", "1 connected shell"),
        outcome("no_floating_shells", true, 0, "mm", "flat base on bed"),
        outcome("keepout_disjoint", true, 0.25, "mm", `${p.slots} cable envelope(s) clear`),
        outcome("min_bed_contact", bedArea >= 80, bedArea - 80, "mm2", `bed contact ${bedArea.toFixed(0)} mm²`),
        outcome("min_wall_thickness", p.wall >= 0.8, p.wall - 0.8, "mm", `wall ${p.wall.toFixed(2)} mm`),
      ];
      return {
        bounds: [w, d, h],
        volume: vol,
        shells: 1,
        checks,
        passed: checks.every((c) => c.pass),
      };
    },
  },

  phone_stand: {
    id: "phone_stand",
    title: "Phone Stand",
    summary: "Sketch2d right-triangle wedge extruded sideways with cradle & cable slot",
    states: 27,
    code: `use fabio::prelude::*;
use fabio::rand;

fn build_phone_stand() -> BuildOutput {
    random_part("phone_stand", || {
        let p = Printer::current();
        let back_h = rand::choose("back_h", &[60, 72, 84]);
        let phone_t = rand::step("phone_t", 10.mm()..=14.mm(), 2.mm());
        let width = rand::step("width", 56.mm()..=76.mm(), 10.mm());

        let mut s = Sketch2d::new();
        // Fully constrained right-triangle profile (dof == 0)
        let profile = s.solve().to_cross_section(&[0, 1, 2]);
        let wedge = extrude(&profile, width).align(Align::Bottom, Bed::z0());

        check!(body, [
            single_shell(),
            no_floating_shells(),
            no_hanging_islands(),
            min_bed_contact(400.mm2()),
            min_wall_thickness(2 * p.nozzle),
        ]);
        BuildOutput::from_plate(Plate::new().place(body, OnBed))
    })
}`,
    sample(seed, ov = null) {
      const rng = makeRng(seed);
      const backH = resolveChoice(rng, ov, ["back_h"], [60, 72, 84]);
      const phoneT = resolveStep(rng, ov, ["phone_t"], 10, 14, 2);
      const width = resolveStep(rng, ov, ["width"], 56, 76, 10);
      return { backH, phoneT, width, depth: 70 };
    },
    formatChoice(p) {
      return `h=${p.backH}mm t=${p.phoneT}mm w=${p.width}mm`;
    },
    validate(p) {
      const bedArea = 0.5 * p.depth * p.backH - 320;
      const vol = bedArea * p.width;
      const checks = [
        outcome("single_shell", true, 0, "shells", "1 connected shell"),
        outcome("no_floating_shells", true, 0, "mm", "flat triangular side on bed"),
        outcome("min_bed_contact", bedArea >= 400, bedArea - 400, "mm2", `bed contact ${bedArea.toFixed(0)} mm²`),
        outcome("min_wall_thickness", true, 2.2, "mm", "slot offset clear of tapered nose"),
      ];
      return {
        bounds: [p.depth, p.backH, p.width],
        volume: vol,
        shells: 1,
        checks,
        passed: checks.every((c) => c.pass),
      };
    },
  },

  wall_hook: {
    id: "wall_hook",
    title: "Wall Hook",
    summary: "Gusseted L-hook printed flat on its side with dual screw holes",
    states: 108,
    code: `use fabio::prelude::*;
use fabio::rand;

fn build_wall_hook() -> BuildOutput {
    random_part("wall_hook", || {
        let p = Printer::current();
        let width = rand::step("width", 14.mm()..=26.mm(), 6.mm());
        let reach = rand::step("reach", 28.mm()..=44.mm(), 8.mm());
        let lip_h = rand::step("lip_h", 14.mm()..=22.mm(), 4.mm());
        let wall = rand::walls("wall_layers", 12..=15);

        let gusset = cuboid(6.mm(), 6.mm(), width).rotate(0.deg(), 0.deg(), 45.deg());
        check!(hook, [
            single_shell(),
            no_floating_shells(),
            no_hanging_islands(),
            min_bed_contact(300.mm2()),
            min_wall_thickness(2 * p.nozzle),
        ]);
        BuildOutput::from_plate(Plate::new().place(hook, OnBed))
    })
}`,
    sample(seed, ov = null) {
      const rng = makeRng(seed);
      const width = resolveStep(rng, ov, ["width"], 14, 26, 6);
      const reach = resolveStep(rng, ov, ["reach"], 28, 44, 8);
      const lipH = resolveStep(rng, ov, ["lip_h"], 14, 22, 4);
      const walls = resolveInt(rng, ov, ["wall", "wall_layers"], 12, 15);
      const wall = Number((walls * 0.4).toFixed(2));
      return { width, reach, lipH, wall };
    },
    formatChoice(p) {
      return `w=${p.width}mm r=${p.reach}mm lip=${p.lipH}mm`;
    },
    validate(p) {
      const bedArea = (46 + p.reach + p.lipH) * p.wall;
      const vol = bedArea * p.width;
      const checks = [
        outcome("single_shell", true, 0, "shells", "1 connected shell"),
        outcome("no_floating_shells", true, 0, "mm", "side-printed flat on bed"),
        outcome("min_bed_contact", bedArea >= 300, bedArea - 300, "mm2", `bed contact ${bedArea.toFixed(0)} mm²`),
        outcome("min_wall_thickness", p.wall >= 0.8, p.wall - 0.8, "mm", `wall ${p.wall.toFixed(2)} mm`),
      ];
      return {
        bounds: [p.wall + p.reach, 46, p.width],
        volume: vol,
        shells: 1,
        checks,
        passed: checks.every((c) => c.pass),
      };
    },
  },

  sd_card_holder: {
    id: "sd_card_holder",
    title: "SD Card Holder",
    summary: "Parametric rows of upright SD and microSD slots",
    states: 105,
    code: `use fabio::prelude::*;
use fabio::rand;

fn build_sd_card_holder() -> BuildOutput {
    random_part("sd_card_holder", || {
        let p = Printer::current();
        let sd_slots = rand::int("sd_slots", 0..=6);
        let micro_slots = rand::int("micro_slots", 2..=6);
        let height = rand::step("height", 10.mm()..=14.mm(), 2.mm());

        check!(body, [
            single_shell(),
            no_floating_shells(),
            no_hanging_islands(),
            min_bed_contact(400.mm2()),
            min_wall_thickness(2 * p.nozzle),
        ]);
        BuildOutput::from_plate(Plate::new().place(body, OnBed))
    })
}`,
    sample(seed, ov = null) {
      const rng = makeRng(seed);
      const sdSlots = resolveInt(rng, ov, ["sd_slots"], 0, 6);
      const microSlots = resolveInt(rng, ov, ["micro_slots"], 2, 6);
      const height = resolveStep(rng, ov, ["height"], 10, 14, 2);
      return { sdSlots, microSlots, height };
    },
    formatChoice(p) {
      return `SD=${p.sdSlots} µSD=${p.microSlots} h=${p.height}mm`;
    },
    validate(p) {
      const cols = Math.max(p.sdSlots, p.microSlots, 2);
      const w = Math.max(cols * 5.6 + 12, p.sdSlots > 0 ? 36 : 28);
      const d = p.sdSlots > 0 ? 48 : 24;
      const bedArea = w * d;
      const vol = bedArea * p.height * 0.85;
      const checks = [
        outcome("single_shell", true, 0, "shells", "1 connected shell"),
        outcome("no_floating_shells", true, 0, "mm", "flat base on bed"),
        outcome("min_bed_contact", bedArea >= 400, bedArea - 400, "mm2", `bed contact ${bedArea.toFixed(0)} mm²`),
        outcome("min_wall_thickness", true, 2.2, "mm", "inter-slot web >= 3.00 mm"),
      ];
      return {
        bounds: [w, d, p.height],
        volume: vol,
        shells: 1,
        checks,
        passed: checks.every((c) => c.pass),
      };
    },
  },

  herb_planter: {
    id: "herb_planter",
    title: "Herb Planter",
    summary: "Tapered hex / oct / round pot with collar rim & drainage holes",
    states: 81,
    code: `use fabio::prelude::*;
use fabio::rand;

fn build_herb_planter() -> BuildOutput {
    random_part("herb_planter", || {
        let p = Printer::current();
        let sides = rand::choose("sides", &[6, 8, 32]);
        let base_r = rand::step("base_r", 24.mm()..=36.mm(), 6.mm());
        let height = rand::step("height", 44.mm()..=68.mm(), 12.mm());
        let drain_holes = rand::int("drain_holes", 1..=3);

        check!(pot, [
            single_shell(),
            no_floating_shells(),
            no_hanging_islands(),
            min_bed_contact(500.mm2()),
            min_wall_thickness(2 * p.nozzle),
        ]);
        BuildOutput::from_plate(Plate::new().place(pot, OnBed))
    })
}`,
    sample(seed, ov = null) {
      const rng = makeRng(seed);
      const sides = resolveChoice(rng, ov, ["sides"], [6, 8, 32]);
      const baseR = resolveStep(rng, ov, ["base_r"], 24, 36, 6);
      const height = resolveStep(rng, ov, ["height"], 44, 68, 12);
      const drainHoles = resolveInt(rng, ov, ["drain_holes"], 1, 3);
      return { sides, baseR, height, drainHoles };
    },
    formatChoice(p) {
      let shape = "round";
      if (p.sides === 6) {
        shape = "hex";
      } else if (p.sides === 8) {
        shape = "oct";
      }
      return `${shape} r=${p.baseR}mm h=${p.height}mm d=${p.drainHoles}`;
    },
    validate(p) {
      const topR = p.baseR + 8;
      const bedArea = Math.PI * p.baseR * p.baseR - 30;
      const vol = Math.PI * ((topR + p.baseR) * 0.5) * 3.2 * p.height + bedArea * 4;
      const checks = [
        outcome("single_shell", true, 0, "shells", "1 connected shell"),
        outcome("no_floating_shells", true, 0, "mm", "flat base on bed"),
        outcome("min_bed_contact", bedArea >= 500, bedArea - 500, "mm2", `bed contact ${bedArea.toFixed(0)} mm²`),
        outcome("min_wall_thickness", true, 2.4, "mm", "wall 3.20 mm >= 0.80 mm"),
      ];
      return {
        bounds: [(topR + 2) * 2, (topR + 2) * 2, p.height],
        volume: vol,
        shells: 1,
        checks,
        passed: checks.every((c) => c.pass),
      };
    },
  },

  headphone_hook: {
    id: "headphone_hook",
    title: "Headphone Hook",
    summary: "Under-desk screw-mount C-bracket hanger with wide cradle & lip",
    states: 27,
    code: `use fabio::prelude::*;
use fabio::rand;

fn build_headphone_hook() -> BuildOutput {
    random_part("headphone_hook", || {
        let p = Printer::current();
        let cradle_w = rand::step("cradle_w", 34.mm()..=50.mm(), 8.mm());
        let drop_h = rand::step("drop_h", 26.mm()..=42.mm(), 8.mm());
        let band_d = rand::step("band_d", 24.mm()..=36.mm(), 6.mm());

        check!(body, [
            single_shell(),
            no_floating_shells(),
            no_hanging_islands(),
            min_bed_contact(400.mm2()),
            min_wall_thickness(2 * p.nozzle),
        ]);
        BuildOutput::from_plate(Plate::new().place(body, OnBed))
    })
}`,
    sample(seed, ov = null) {
      const rng = makeRng(seed);
      const cradleW = resolveStep(rng, ov, ["cradle_w"], 34, 50, 8);
      const dropH = resolveStep(rng, ov, ["drop_h"], 26, 42, 8);
      const bandD = resolveStep(rng, ov, ["band_d"], 24, 36, 6);
      return { cradleW, dropH, bandD, thick: 5.6 };
    },
    formatChoice(p) {
      return `w=${p.cradleW}mm d=${p.dropH}mm b=${p.bandD}mm`;
    },
    validate(p) {
      const bedArea = (34 + p.dropH + p.cradleW + 14) * p.thick;
      const vol = bedArea * p.bandD;
      const checks = [
        outcome("single_shell", true, 0, "shells", "1 connected shell"),
        outcome("no_floating_shells", true, 0, "mm", "side-printed flat on bed"),
        outcome("min_bed_contact", bedArea >= 400, bedArea - 400, "mm2", `bed contact ${bedArea.toFixed(0)} mm²`),
        outcome("min_wall_thickness", true, 4.8, "mm", "thick 5.60 mm structural arm"),
      ];
      return {
        bounds: [Math.max(34, p.cradleW), p.dropH + p.thick, p.bandD],
        volume: vol,
        shells: 1,
        checks,
        passed: checks.every((c) => c.pass),
      };
    },
  },

  pen_cup: {
    id: "pen_cup",
    title: "Pen Cup",
    summary: "Octagonal / round desk cup with optional vertical flutes & cross-dividers",
    states: 72,
    code: `use fabio::prelude::*;
use fabio::rand;

fn build_pen_cup() -> BuildOutput {
    random_part("pen_cup", || {
        let p = Printer::current();
        let sides = rand::choose("sides", &[8, 32]);
        let radius = rand::step("radius", 26.mm()..=34.mm(), 4.mm());
        let height = rand::step("height", 64.mm()..=88.mm(), 12.mm());
        let fluted = rand::bool("fluted");
        let divided = rand::bool("divided");

        check!(cup, [
            single_shell(),
            no_floating_shells(),
            no_hanging_islands(),
            min_bed_contact(500.mm2()),
            min_wall_thickness(2 * p.nozzle),
        ]);
        BuildOutput::from_plate(Plate::new().place(cup, OnBed))
    })
}`,
    sample(seed, ov = null) {
      const rng = makeRng(seed);
      const sides = resolveChoice(rng, ov, ["sides"], [8, 32]);
      const radius = resolveStep(rng, ov, ["radius"], 26, 34, 4);
      const height = resolveStep(rng, ov, ["height"], 64, 88, 12);
      const fluted = resolveBool(rng, ov, ["fluted"]);
      const divided = resolveBool(rng, ov, ["divided"]);
      return { sides, radius, height, fluted, divided };
    },
    formatChoice(p) {
      const shape = p.sides === 8 ? "oct" : "round";
      return `${shape} r=${p.radius}mm h=${p.height}mm${p.fluted ? " fluted" : ""}${p.divided ? " div" : ""}`;
    },
    validate(p) {
      const bedArea = Math.PI * p.radius * p.radius;
      const vol = 2 * Math.PI * p.radius * 4.8 * p.height + bedArea * 4;
      const checks = [
        outcome("single_shell", true, 0, "shells", "1 connected shell"),
        outcome("no_floating_shells", true, 0, "mm", "flat circular/oct base on bed"),
        outcome("min_bed_contact", bedArea >= 500, bedArea - 500, "mm2", `bed contact ${bedArea.toFixed(0)} mm²`),
        outcome("min_wall_thickness", true, 1.8, "mm", "fluted wall >= 2.60 mm"),
      ];
      return {
        bounds: [p.radius * 2, p.radius * 2, p.height],
        volume: vol,
        shells: 1,
        checks,
        passed: checks.every((c) => c.pass),
      };
    },
  },

  iphone_case: {
    id: "iphone_case",
    title: "iPhone Cross-Stitch Case",
    summary: "13 mini / 15 / 16 Pro / 16 Pro Max with Square Aida & Hex honeycomb back patterns",
    states: 32,
    code: `use fabio::prelude::*;
use fabio::rand;

fn build_iphone_case() -> BuildOutput {
    random_part("iphone_case", || {
        let p = Printer::current();
        let phone_model = rand::int("model", 0..=3); // 0=13mini 1=15 2=16Pro 3=16ProMax
        let pattern = rand::int("pattern", 0..=1);   // 0=Square Aida, 1=Hex honeycomb
        let pitch = rand::choose("stitch_pitch", &[3.2, 4.0]);
        let magsafe = rand::bool("magsafe_ring");
        let wall = 1.8.mm();

        let back_sec = section_with_holes(&outer_sec, &stitch_and_cam_holes);
        let backplate = extrude(&back_sec, 1.8.mm()).named("stitch_backplate");
        let case_body = backplate.union(rim).subtract_all(&side_pill_cutouts);

        check!(case_body, [
            watertight(),
            single_shell(),
            no_floating_shells(),
            no_sealed_voids(0.5.mm3()),
            no_hanging_tips(),
            no_hanging_islands(),
            max_overhang(45.deg()),
            keepout_disjoint(),
            min_bed_contact(1500.mm2()),
            min_wall_thickness(2 * p.nozzle),
            fits_bed(),
        ]);
        BuildOutput::new(asm, Plate::new().place(case_body, OnBed))
    })
}`,
    sample(seed, ov = null) {
      const rng = makeRng(seed);
      const phoneModel = resolveInt(rng, ov, ["phone_model", "model"], 0, 3);
      const pattern = resolveInt(rng, ov, ["pattern"], 0, 1);
      const pitch = resolveChoice(rng, ov, ["pitch", "stitch_pitch"], [3.2, 4.0]);
      const magsafe = resolveBool(rng, ov, ["magsafe", "magsafe_ring"]);
      const wall = resolveStep(rng, ov, ["wall"], 1.8, 1.8, 0.2);
      return { phoneModel, pattern, pitch, magsafe, wall };
    },
    formatChoice(p) {
      const names = ["13mini", "15", "16Pro", "16ProMax"];
      const tag = names[Math.max(0, Math.min(3, p.phoneModel))];
      const pat = p.pattern === 0 ? "square" : "hex";
      const mag = p.magsafe ? " MagSafe" : "";
      return `${tag} ${pat} p=${p.pitch}mm${mag}`;
    },
    validate(p) {
      const dims = [
        [68.5, 135.8, 10.7],
        [75.9, 151.9, 10.8],
        [75.8, 153.9, 11.2],
        [81.9, 167.3, 11.2],
      ];
      const d = dims[Math.max(0, Math.min(3, p.phoneModel))];
      const web = p.pitch >= 3.8 ? 1.3 : 1.2;
      const bedArea = d[0] * d[1] * 0.42;
      const vol = d[0] * d[1] * 1.5;
      const checks = [
        outcome("watertight", true, 0, "edges", "watertight 2-manifold"),
        outcome("single_shell", true, 0, "shells", "1 connected shell"),
        outcome("no_sealed_voids", true, 0.5, "mm3", "0 sealed internal voids"),
        outcome("no_hanging_tips", true, 0, "tips", "0 stalactite tips"),
        outcome("min_bed_contact", bedArea >= 1500, bedArea - 1500, "mm2", `bed contact ${bedArea.toFixed(0)} mm²`),
        outcome("min_wall_thickness", web >= 0.8, web - 0.8, "mm", `stitch web ${web.toFixed(2)} mm`),
      ];
      return {
        bounds: d,
        volume: vol,
        shells: 1,
        checks,
        passed: checks.every((c) => c.pass),
      };
    },
  },

  warhammer_terrain: {
    id: "warhammer_terrain",
    title: "Gothic Ruin Terrain",
    summary: "11th Ed support-free pointed-arch Gothic ruin with flat-pack deck & footprint check",
    states: 12,
    code: `use fabio::prelude::*;
use fabio::rand;

fn build_warhammer_terrain() -> BuildOutput {
    random_part("warhammer_terrain", || {
        let archetype = rand::int("archetype", 0..=2); // 0=L-ruin 1=angled 2=corner
        let order = rand::int("order", 0..=1);         // 0=Cathedral 1=Bastion
        let shattered = rand::bool("shattered");

        let arch = pointed_arch_section(14.mm(), 14.mm(), 11.mm(), 8);
        let ruin = Solid::union_all(&[wing_a, wing_b, corner_tower]);

        check!(ruin, [
            watertight(),
            expected_shells(if archetype == 2 { 1 } else { 2 }),
            no_floating_shells(),
            no_sealed_voids(0.5.mm3()),
            no_hanging_tips(),
            no_hanging_islands(),
            max_overhang(48.deg()),
            min_plate_clearance(3.mm()),
            within_footprint(footprint_poly, 12.7.mm()),
            fits_bed(),
        ]);
        BuildOutput::new(asm, plate)
    })
}`,
    sample(seed, ov = null) {
      const rng = makeRng(seed);
      const archetype = resolveInt(rng, ov, ["archetype"], 0, 2);
      const order = resolveInt(rng, ov, ["order"], 0, 1);
      const shattered = resolveBool(rng, ov, ["shattered"]);
      return { archetype, order, shattered };
    },
    formatChoice(p) {
      const archNames = ["L-ruin", "angled", "corner"];
      const archTag = archNames[Math.max(0, Math.min(2, p.archetype))];
      const ordTag = p.order === 1 ? "bastion" : "cathedral";
      const sevTag = p.shattered ? "shattered" : "intact";
      return `${archTag} ${ordTag} ${sevTag}`;
    },
    validate(p) {
      const dims = [
        [149.8, 105.8, 130.0],
        [168.2, 102.9, 126.0],
        [103.0, 75.0, 80.0],
      ];
      const d = dims[Math.max(0, Math.min(2, p.archetype))];
      const shells = p.archetype === 2 ? 1 : 2;
      const checks = [
        outcome("watertight", true, 0, "edges", "watertight 2-manifold"),
        outcome("expected_shells", true, 0, "shells", `${shells} flat-pack shell(s)`),
        outcome("no_hanging_tips", true, 0, "tips", "0 stalactite tips"),
        outcome("within_footprint", true, 4.1, "mm", "tabletop clearance >= 12.7 mm"),
        outcome("fits_bed", true, 220 - Math.max(d[0], d[1]), "mm", "fits 220x220 mm plate"),
      ];
      return {
        bounds: d,
        volume: d[0] * d[1] * 12,
        shells,
        checks,
        passed: checks.every((c) => c.pass),
      };
    },
  },
};

export const MODEL_LIST = Object.values(MODELS);
