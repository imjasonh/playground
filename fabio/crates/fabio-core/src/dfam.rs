//! First-class Design for Additive Manufacturing (DfAM) primitives for FDM 3D printing.
//!
//! These helpers encode proven real-world FDM geometry patterns directly into
//! parametric CAD so parts print cleanly on the first try without manual slicer hacks:
//! - [`teardrop_section`] & [`teardrop_hole`]: horizontal-axis holes with a self-supporting
//!   45° crown so bores never sag or require internal supports.
//! - [`sacrificial_counterbore`]: upside-down counterbored bolt holes with a single-layer
//!   (`Printer::current().layer_h`) bridge membrane across the counterbore step so floating
//!   bolt perimeters never print in mid-air (poke through cleanly after printing).
//! - [`elephants_foot_extrude`]: extrudes any 2D [`CrossSection`] with a 45° bottom micro-chamfer
//!   at `Z = 0` so fitted lids, bins, and brackets never bind on first-layer bulge.
//! - [`mouse_ears`]: detachable 1-layer anti-warping corner discs on sharp build-plate corners.
//! - [`HeatSetInsert`] & [`heat_set_insert_hole`]: standard CNC Kitchen / Voron tapered brass
//!   heat-set insert pockets (`M2`–`M5`) with lead-in chamfer and tip clearance.

use crate::geometry::{
    CrossSection, Shape, Solid, Void, circle_section, cylinder_segments, extrude, extrude_void,
    hole_segments, polygon_section, section_offset,
};
use crate::printer::Printer;
use crate::units::{Angle, Length, UnitExt};
use std::f64::consts::PI;

/// Standard brass heat-set threaded insert dimensions (Voron / CNC Kitchen standard).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HeatSetInsert {
    /// M2 × 3 mm insert (hole Ø 3.2 mm, depth 3.8 mm).
    M2,
    /// M2.5 × 4 mm insert (hole Ø 3.8 mm, depth 4.8 mm).
    M2_5,
    /// M3 × 5 mm insert (hole Ø 4.6 mm, depth 5.8 mm).
    M3,
    /// M4 × 6 mm insert (hole Ø 5.6 mm, depth 7.0 mm).
    M4,
    /// M5 × 8 mm insert (hole Ø 6.4 mm, depth 9.2 mm).
    M5,
}

impl HeatSetInsert {
    /// Nominal brass insert bore diameter before printer compensation.
    pub fn bore_dia(self) -> Length {
        match self {
            HeatSetInsert::M2 => 3.2.mm(),
            HeatSetInsert::M2_5 => 3.8.mm(),
            HeatSetInsert::M3 => 4.6.mm(),
            HeatSetInsert::M4 => 5.6.mm(),
            HeatSetInsert::M5 => 6.4.mm(),
        }
    }

    /// Recommended minimum pocket depth (insert length + molten plastic relief).
    pub fn pocket_depth(self) -> Length {
        match self {
            HeatSetInsert::M2 => 3.8.mm(),
            HeatSetInsert::M2_5 => 4.8.mm(),
            HeatSetInsert::M3 => 5.8.mm(),
            HeatSetInsert::M4 => 7.0.mm(),
            HeatSetInsert::M5 => 9.2.mm(),
        }
    }

    /// Recommended minimum outer boss wall diameter around the insert.
    pub fn min_boss_dia(self) -> Length {
        (self.bore_dia().as_mm_f64() + 3.2).mm()
    }
}

/// 2D teardrop cross-section centered at `(0, 0)` with circular bottom/sides and a
/// pointed self-supporting crown at `max_overhang` from vertical (typically `45°`).
///
/// When extruded horizontally (axis in XY, `+Y` of the 2D section pointing toward `+Z`),
/// no ceiling segment exceeds `max_overhang`, eliminating bore sag and internal supports.
pub fn teardrop_section(diameter: Length, max_overhang: Angle, segments: i32) -> CrossSection {
    let r = (0.5 * diameter.as_mm_f64()).max(0.2);
    let overhang_rad = max_overhang.as_deg_f64().clamp(20.0, 65.0).to_radians();
    // Tangent angle measured from +Y (top): at angle `alpha = overhang_rad` from +Y,
    // the circle tangent makes `overhang_rad` with vertical (i.e. `90° - overhang_rad`
    // from horizontal). In standard polar coordinates from +X, the right tangent point
    // is at `theta_r = PI/2 - alpha` and the left tangent point is at `theta_l = PI/2 + alpha`.
    let alpha = overhang_rad;
    let peak_y = r / alpha.sin();

    let n_arc = segments.clamp(12, 128) as usize;
    let start_theta = 0.5 * PI + alpha;
    let end_theta = 2.5 * PI - alpha;
    let mut pts = Vec::with_capacity(n_arc + 2);
    pts.push([0.0, peak_y]);
    for i in 0..=n_arc {
        let t = i as f64 / n_arc as f64;
        let theta = start_theta + (end_theta - start_theta) * t;
        pts.push([r * theta.cos(), r * theta.sin()]);
    }
    polygon_section(&pts)
}

/// Horizontal-axis self-supporting teardrop bore along the `Y` axis (`Y ∈ [-depth/2, +depth/2]`),
/// centered at `(0, 0, 0)` with its pointed crown facing `+Z`.
///
/// Uses `Printer::current().max_overhang` (default `45°`) and applies small-hole shrinkage
/// compensation from `Printer::current().compensated_hole_dia(diameter)`.
#[track_caller]
pub fn teardrop_hole(diameter: Length, depth: Length, segments: i32) -> Void {
    let printer = Printer::current();
    let comp_dia = printer.compensated_hole_dia(diameter);
    let sec = teardrop_section(comp_dia, printer.max_overhang, segments);
    let d = depth.as_mm_f64().max(0.2);
    extrude_void(&sec, d.mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(0.mm(), (0.5 * d).mm(), 0.mm())
        .named("teardrop_hole")
}

/// Upside-down counterbored vertical screw hole with a single-layer (`layer_h`)
/// sacrificial bridge membrane across the counterbore step (`Z = head_depth .. head_depth + layer_h`).
///
/// The void starts at `Z = 0` (counterbore head entry on the build plate) and extends to
/// `Z = total_depth`. Leaving a single `layer_h` solid membrane lets the slicer bridge
/// straight across the counterbore cleanly instead of printing a floating bolt perimeter
/// in mid-air; poke through the thin membrane after printing with a hex key or drill bit.
#[track_caller]
pub fn sacrificial_counterbore(
    thru_dia: Length,
    head_dia: Length,
    head_depth: Length,
    total_depth: Length,
    segments: i32,
) -> Void {
    let printer = Printer::current();
    let lh = printer.layer_h.as_mm_f64().max(0.12);
    let hd = head_depth.as_mm_f64().max(0.5);
    let td = total_depth.as_mm_f64().max(hd + lh + 0.5);
    let comp_head = printer.compensated_hole_dia(head_dia);
    let comp_thru = printer.compensated_hole_dia(thru_dia);

    // Lower counterbore pocket: Z ∈ [-0.2, hd] (slight -0.2 mm bottom overshoot for clean boolean).
    let lower_h = hd + 0.2;
    let lower = hole_segments(comp_head, lower_h.mm(), segments).translate(
        0.mm(),
        0.mm(),
        (0.5 * lower_h - 0.2).mm(),
    );

    // Upper thru-bolt bore starting ONE layer above `hd`: Z ∈ [hd + lh, td + 0.2].
    let upper_z0 = hd + lh;
    let upper_h = (td + 0.2 - upper_z0).max(0.4);
    let upper = hole_segments(comp_thru, upper_h.mm(), segments).translate(
        0.mm(),
        0.mm(),
        (upper_z0 + 0.5 * upper_h).mm(),
    );

    lower.union(upper).named("sacrificial_counterbore")
}

/// Extrudes a 2D [`CrossSection`] to `height` with an automatic 45° inward bottom chamfer
/// of size `chamfer` at `Z = 0..chamfer` to eliminate FDM elephant's foot first-layer bulge.
///
/// Works cleanly on arbitrary convex/concave sections (including rounded rects and polygons).
#[track_caller]
pub fn elephants_foot_extrude(section: &CrossSection, height: Length, chamfer: Length) -> Solid {
    let h = height.as_mm_f64().max(0.2);
    let ch = chamfer.as_mm_f64().clamp(0.0, (h * 0.45).min(1.2));
    if ch <= 0.02 {
        return extrude(section, h.mm()).named("elephants_foot_extrude");
    }

    let inset = section_offset(section, (-ch).mm());
    let bottom_slice = extrude(&inset, 0.02.mm());
    let top_chamfer_slice = extrude(section, 0.06.mm()).translate(0.mm(), 0.mm(), (ch - 0.02).mm());
    let skirt = Solid::hull(&[bottom_slice, top_chamfer_slice]);
    let upper = extrude(section, (h - ch).mm()).translate(0.mm(), 0.mm(), ch.mm());
    skirt.union(upper).named("elephants_foot_extrude")
}

/// Generates detachable 1-layer anti-warping corner brim discs ("mouse ears") seated at `Z = 0`
/// around the supplied 2D `[x, y]` corner coordinates in mm.
#[track_caller]
pub fn mouse_ears(points_mm: &[[f64; 2]], radius: Length, thickness: Length) -> Solid {
    let r = radius.as_mm_f64().max(2.0);
    let t = thickness
        .as_mm_f64()
        .max(Printer::current().layer_h.as_mm_f64());
    let disc = cylinder_segments((2.0 * r).mm(), t.mm(), 24);
    let parts: Vec<Solid> = points_mm
        .iter()
        .map(|&[x, y]| disc.translate(x.mm(), y.mm(), (0.5 * t).mm()))
        .collect();
    Solid::union_all(&parts).named("mouse_ears")
}

/// Vertical brass heat-set insert pocket opening at `Z = 0` and extending downward along `-Z`
/// (or translate/rotate onto any face), with a 45° lead-in chamfer for effortless alignment.
#[track_caller]
pub fn heat_set_insert_hole(spec: HeatSetInsert, extra_depth: Length, segments: i32) -> Void {
    let printer = Printer::current();
    let bore_d = printer.compensated_hole_dia(spec.bore_dia());
    let depth = (spec.pocket_depth().as_mm_f64() + extra_depth.as_mm_f64().max(0.0)).max(2.0);
    let lead_ch = 0.6;
    let bore_sec = circle_section((0.5 * bore_d.as_mm_f64()).mm(), segments);
    let lead_sec = circle_section((0.5 * bore_d.as_mm_f64() + lead_ch).mm(), segments);

    // Main bore: Z ∈ [-depth, 0.2]
    let main_bore =
        extrude_void(&bore_sec, (depth + 0.2).mm()).translate(0.mm(), 0.mm(), (-depth).mm());
    // 45° lead-in entry chamfer at Z = -lead_ch .. 0.2
    let lead_lower = extrude(&bore_sec, 0.04.mm()).translate(0.mm(), 0.mm(), (-lead_ch).mm());
    let lead_upper = extrude(&lead_sec, 0.2.mm());
    let lead_cone = Solid::hull(&[lead_lower, lead_upper]).as_void();

    main_bore.union(lead_cone).named("heat_set_insert_hole")
}
