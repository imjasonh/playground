//! Reusable FDM-ready mechanical primitives: involute & herringbone gears,
//! planetary gearsets, 45°-flank helical threads, print-in-place knuckle hinges,
//! and tapered cantilever snap-fit hooks.

use crate::geometry::{
    Align, Bed, CrossSection, Shape, Solid, Void, circle_section, cuboid, cylinder_segments,
    cylinder_tapered, extrude, extrude_options, hole_segments, polygon_section, rect_section,
    rotate_section, section_difference, section_union, translate_section,
};
use crate::units::{Angle, Diameter, Length, Radius, UnitExt};
use serde::{Deserialize, Serialize};
use std::f64::consts::{PI, TAU};

/// Parametric specification for an involute spur or helical/herringbone gear.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct GearSpec {
    pub teeth: u32,
    pub module: Length,
    pub pressure_angle: Angle,
    /// Total circumferential backlash clearance (split across tooth flanks).
    pub backlash: Length,
}

impl GearSpec {
    /// Creates a standard 20° pressure-angle gear with FDM-friendly `0.20 mm` backlash.
    pub fn standard(teeth: u32, module: Length) -> Self {
        Self {
            teeth,
            module,
            pressure_angle: 20.deg(),
            backlash: 0.20.mm(),
        }
    }

    pub fn pitch_diameter(&self) -> Diameter {
        Length::from_mm_f64(self.module.as_mm_f64() * (self.teeth as f64)).dia()
    }

    pub fn pitch_radius(&self) -> Radius {
        self.pitch_diameter().to_radius()
    }

    pub fn outer_radius(&self) -> Radius {
        Length::from_mm_f64(self.pitch_radius().as_mm_f64() + self.module.as_mm_f64()).rad()
    }

    pub fn root_radius(&self) -> Radius {
        let r = (self.pitch_radius().as_mm_f64() - 1.25 * self.module.as_mm_f64()).max(0.5);
        Length::from_mm_f64(r).rad()
    }
}

/// Generates an exact 2D involute spur gear [`CrossSection`].
///
/// When `internal` is `true`, tooth flanks are widened outward by `backlash` so the
/// resulting section can be subtracted from a solid ring to form an internal ring gear.
pub fn involute_gear_section(spec: &GearSpec, internal: bool) -> CrossSection {
    let z = spec.teeth.max(6) as f64;
    let m = spec.module.as_mm_f64().max(0.4);
    let alpha = spec.pressure_angle.as_rad_f64().clamp(0.15, 0.55);
    let bl = spec.backlash.as_mm_f64().max(0.0);

    let r_pitch = 0.5 * m * z;
    let r_base = r_pitch * alpha.cos();
    let r_add = r_pitch + if internal { 1.15 * m } else { 0.95 * m };
    // Stubbed internal tooth addendum (0.80*m) avoids tip-root interference on small pinions.
    let r_root = (r_pitch - if internal { 0.80 * m } else { 1.25 * m }).max(0.4);

    // Involute angle at the pitch circle: inv(alpha) = tan(alpha) - alpha.
    let inv_alpha = alpha.tan() - alpha;
    // Half tooth angular thickness at the pitch circle, adjusted for backlash.
    let bl_ang = (0.5 * bl) / r_pitch;
    let half_tooth_pitch = if internal {
        (PI / (2.0 * z)) + bl_ang
    } else {
        (PI / (2.0 * z) - bl_ang).max(0.02)
    };
    let half_base_angle = half_tooth_pitch + inv_alpha;

    let r_start = r_base.max(r_root);
    let t_start = if r_start > r_base {
        ((r_start / r_base).powi(2) - 1.0).sqrt()
    } else {
        0.0
    };
    let t_end = ((r_add / r_base).powi(2) - 1.0).max(0.0).sqrt();

    let steps = 5usize;
    let mut pts: Vec<[f64; 2]> = Vec::with_capacity((spec.teeth as usize) * (steps * 2 + 4));

    for tooth in 0..spec.teeth {
        let center_ang = TAU * (tooth as f64) / z;

        // Root fillet start
        let root_ang_a = center_ang - half_base_angle - (0.12 / z);
        pts.push([r_root * root_ang_a.cos(), r_root * root_ang_a.sin()]);

        // Right-hand (ascending) involute flank
        for s in 0..=steps {
            let t = t_start + (t_end - t_start) * (s as f64) / (steps as f64);
            let r = r_base * (1.0 + t * t).sqrt();
            let phi = t - t.atan();
            let ang = center_ang - half_base_angle + phi;
            pts.push([r * ang.cos(), r * ang.sin()]);
        }

        // Left-hand (descending) involute flank
        for s in (0..=steps).rev() {
            let t = t_start + (t_end - t_start) * (s as f64) / (steps as f64);
            let r = r_base * (1.0 + t * t).sqrt();
            let phi = t - t.atan();
            let ang = center_ang + half_base_angle - phi;
            pts.push([r * ang.cos(), r * ang.sin()]);
        }

        // Root fillet end
        let root_ang_b = center_ang + half_base_angle + (0.12 / z);
        pts.push([r_root * root_ang_b.cos(), r_root * root_ang_b.sin()]);
    }

    polygon_section(&pts)
}

/// Extrudes a straight involute spur gear resting on `Z = 0`.
#[track_caller]
pub fn spur_gear(spec: &GearSpec, thickness: Length) -> Solid {
    let sec = involute_gear_section(spec, false);
    extrude(&sec, thickness).align(Align::Bottom, Bed::z0())
}

/// Extrudes a double-helical (herringbone) involute gear resting on `Z = 0`.
///
/// Herringbone teeth self-center axially, making print-in-place planetary gearsets
/// naturally captive without extra retaining clips.
#[track_caller]
pub fn herringbone_gear(spec: &GearSpec, thickness: Length, helix_angle: Angle) -> Solid {
    let sec = involute_gear_section(spec, false);
    herringbone_from_section(&sec, spec.pitch_radius(), thickness, helix_angle)
}

fn herringbone_from_section(
    sec: &CrossSection,
    pitch_r: Radius,
    thickness: Length,
    helix_angle: Angle,
) -> Solid {
    let h = thickness.as_mm_f64().max(0.4);
    let half_h = 0.5 * h;
    let r_p = pitch_r.as_mm_f64().max(1.0);
    let twist_rad = (half_h * helix_angle.as_rad_f64().tan()) / r_p;
    let twist_deg = twist_rad.to_degrees();
    let divs = ((half_h / 0.4).ceil() as i32).clamp(4, 24);

    if twist_deg.abs() < 1e-3 {
        return extrude(sec, thickness).align(Align::Bottom, Bed::z0());
    }

    let bot = extrude_options(sec, half_h.mm(), divs, twist_deg.deg(), [1.0, 1.0])
        .align(Align::Bottom, Bed::z0());
    // Rotate top half's starting section by +twist_deg so it mates seamlessly with the
    // top of the bottom half, then twist back by -twist_deg.
    let sec_mid = rotate_section(sec, twist_deg.deg());
    let top = extrude_options(&sec_mid, half_h.mm(), divs, (-twist_deg).deg(), [1.0, 1.0])
        .align(Align::Bottom, half_h.mm());
    bot.union(top)
}

/// Builds an internal herringbone ring gear with outer wall thickness `ring_wall`.
#[track_caller]
pub fn herringbone_ring_gear(
    spec: &GearSpec,
    ring_wall: Length,
    thickness: Length,
    helix_angle: Angle,
) -> Solid {
    let outer_r =
        Length::from_mm_f64(spec.outer_radius().as_mm_f64() + ring_wall.as_mm_f64()).rad();
    let ring_blank = cylinder_segments(outer_r, thickness, 72).align(Align::Bottom, Bed::z0());

    let inner_sec = involute_gear_section(spec, true);
    // Slightly overshoot Z so the boolean subtraction cuts cleanly through top and bottom faces.
    let cut_h = thickness + 0.4.mm();
    let r_p = spec.pitch_radius().as_mm_f64().max(1.0);
    let h = thickness.as_mm_f64().max(0.4);
    let half_h = 0.5 * h;
    let twist_rad = (half_h * helix_angle.as_rad_f64().tan()) / r_p;
    let twist_deg = twist_rad.to_degrees();
    let divs = ((half_h / 0.4).ceil() as i32).clamp(4, 24);

    let cutter = if twist_deg.abs() < 1e-3 {
        extrude(&inner_sec, cut_h).align(Align::Bottom, (-0.2).mm())
    } else {
        // Extend bottom and top halves by 0.2mm using matching twist rate so no thin skin remains.
        let ext = 0.2;
        let ext_deg = ((ext * helix_angle.as_rad_f64().tan()) / r_p).to_degrees();
        let sec_bot = rotate_section(&inner_sec, (-ext_deg).deg());
        let bot = extrude_options(
            &sec_bot,
            (half_h + ext).mm(),
            divs,
            (twist_deg + ext_deg).deg(),
            [1.0, 1.0],
        )
        .align(Align::Bottom, (-ext).mm());
        let sec_mid = rotate_section(&inner_sec, twist_deg.deg());
        let top = extrude_options(
            &sec_mid,
            (half_h + ext).mm(),
            divs,
            (-(twist_deg + ext_deg)).deg(),
            [1.0, 1.0],
        )
        .align(Align::Bottom, half_h.mm());
        bot.union(top)
    };

    ring_blank.subtract(cutter)
}

/// Complete print-in-place herringbone planetary gearset (sun, planets, and ring gear).
#[derive(Clone, Debug)]
pub struct PlanetaryGearset {
    pub sun: Solid,
    pub planets: Vec<Solid>,
    pub ring: Solid,
    pub sun_spec: GearSpec,
    pub planet_spec: GearSpec,
    pub ring_spec: GearSpec,
    pub orbit_radius: Radius,
}

/// Generates a print-in-place herringbone planetary gearset resting on `Z = 0`.
///
/// Enforces the exact planetary assembly condition:
/// `ring_teeth = sun_teeth + 2 * planet_teeth` and `(sun_teeth + ring_teeth) % num_planets == 0`.
#[allow(clippy::too_many_arguments)]
#[track_caller]
pub fn planetary_gearset(
    sun_teeth: u32,
    planet_teeth: u32,
    num_planets: u32,
    module: Length,
    thickness: Length,
    helix_angle: Angle,
    backlash: Length,
    ring_wall: Length,
) -> Result<PlanetaryGearset, String> {
    if sun_teeth < 6 || planet_teeth < 6 || num_planets < 2 {
        return Err(format!(
            "invalid planetary parameters: sun_teeth={sun_teeth} (>=6), planet_teeth={planet_teeth} (>=6), num_planets={num_planets} (>=2)"
        ));
    }
    let ring_teeth = sun_teeth + 2 * planet_teeth;
    if !(sun_teeth + ring_teeth).is_multiple_of(num_planets) {
        return Err(format!(
            "planetary assembly condition violated: (sun_teeth={sun_teeth} + ring_teeth={ring_teeth}) = {} is not divisible by num_planets={num_planets}",
            sun_teeth + ring_teeth
        ));
    }

    let sun_spec = GearSpec {
        teeth: sun_teeth,
        module,
        pressure_angle: 20.deg(),
        backlash,
    };
    let planet_spec = GearSpec {
        teeth: planet_teeth,
        module,
        pressure_angle: 20.deg(),
        backlash,
    };
    let ring_spec = GearSpec {
        teeth: ring_teeth,
        module,
        pressure_angle: 20.deg(),
        backlash,
    };

    // Sun and ring have matching helix hand; planets have opposite helix hand so flanks mesh!
    let sun_bore = (sun_spec.root_radius().as_mm_f64() * 0.55)
        .max(2.0)
        .mm()
        .rad();
    let sun = herringbone_gear(&sun_spec, thickness, helix_angle)
        .subtract(hole_segments(sun_bore, thickness + 2.mm(), 24).align(Align::Bottom, (-1).mm()))
        .named("planetary_sun");

    // For even planet tooth counts, a planet valley faces both sun and ring simultaneously,
    // so the ring cutter is shifted by half a ring tooth so a ring tooth meets the planet valley.
    let ring_phase_deg = if planet_teeth.is_multiple_of(2) {
        180.0 / (ring_teeth as f64)
    } else {
        0.0
    };
    let ring = herringbone_ring_gear(&ring_spec, ring_wall, thickness, -helix_angle)
        .rotate(0.deg(), 0.deg(), ring_phase_deg.deg())
        .named("planetary_ring");

    let orbit_r_mm = sun_spec.pitch_radius().as_mm_f64() + planet_spec.pitch_radius().as_mm_f64();
    let orbit_radius = Length::from_mm_f64(orbit_r_mm).rad();
    let planet_bore = (planet_spec.root_radius().as_mm_f64() * 0.45)
        .max(1.6)
        .mm()
        .rad();
    let planet_base = herringbone_gear(&planet_spec, thickness, -helix_angle).subtract(
        hole_segments(planet_bore, thickness + 2.mm(), 24).align(Align::Bottom, (-1).mm()),
    );

    let mut planets = Vec::with_capacity(num_planets as usize);
    for k in 0..num_planets {
        let orbit_ang_rad = TAU * (k as f64) / (num_planets as f64);
        let orbit_ang_deg = orbit_ang_rad.to_degrees();
        // Exact phase alignment so planet tooth valley meets sun tooth peak at orbit_ang_rad:
        // ((phi + 180) - alpha) * z_p / 360 == 0.5 - phi * z_s / 360 (mod 1).
        let phase_deg = orbit_ang_deg * (1.0 + (sun_teeth as f64) / (planet_teeth as f64)) + 180.0
            - 180.0 / (planet_teeth as f64);
        let p = planet_base
            .rotate(0.deg(), 0.deg(), phase_deg.deg())
            .translate(
                (orbit_r_mm * orbit_ang_rad.cos()).mm(),
                (orbit_r_mm * orbit_ang_rad.sin()).mm(),
                0.mm(),
            )
            .named(format!("planetary_planet_{}", k + 1));
        planets.push(p);
    }

    Ok(PlanetaryGearset {
        sun,
        planets,
        ring,
        sun_spec,
        planet_spec,
        ring_spec,
        orbit_radius,
    })
}

/// Parametric specification for a 3D-printable 45°-flank trapezoidal helical thread.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct ThreadSpec {
    /// Nominal major diameter of the external thread.
    pub nominal_diameter: Diameter,
    /// Axial pitch per revolution (e.g., `2.5 mm`–`4.0 mm` for FDM jars/caps).
    pub pitch: Length,
    /// Total threaded axial length.
    pub length: Length,
    /// Radial clearance added to internal threads so printed mates screw smoothly.
    pub clearance: Length,
    /// Flank half-angle from horizontal (`45°` prints support-free on FDM).
    pub flank_angle: Angle,
}

impl ThreadSpec {
    /// FDM-friendly coarse 45°-flank thread preset (support-free, `0.25 mm` radial clearance).
    pub fn fdm_coarse(nominal_diameter: Diameter, pitch: Length, length: Length) -> Self {
        Self {
            nominal_diameter,
            pitch,
            length,
            clearance: 0.25.mm(),
            flank_angle: 45.deg(),
        }
    }
}

fn build_helical_thread_solid(
    spec: &ThreadSpec,
    internal: bool,
    segments_per_turn: usize,
) -> Solid {
    let segs = segments_per_turn.clamp(16, 72);
    let pitch = spec.pitch.as_mm_f64().max(0.8);
    let len = spec.length.as_mm_f64().max(pitch * 1.2);
    let clr = if internal {
        spec.clearance.as_mm_f64().max(0.0)
    } else {
        0.0
    };
    let r_major = spec.nominal_diameter.to_radius().as_mm_f64() + clr;
    let flank_tan = spec.flank_angle.as_rad_f64().clamp(0.4, 1.2).tan();
    // Trapezoidal crest/root flats of 0.20*pitch each -> thread depth <= 0.30*pitch/tan(flank)
    let depth = (0.30 * pitch / flank_tan).min(r_major * 0.28).max(0.3);
    let r_minor = (r_major - depth).max(1.0);

    // Sample a smooth helical cylinder mesh by displacing radius as a function of
    // (theta, z) with gentle fade-in/fade-out over the first & last 0.45*pitch!
    let z_steps = ((len / (pitch / 10.0)).ceil() as usize).clamp(16, 200);
    let fade = (0.45 * pitch).min(len * 0.25);

    let mut verts: Vec<[f64; 3]> = Vec::with_capacity((z_steps + 1) * segs + 2);
    for zi in 0..=z_steps {
        let z = len * (zi as f64) / (z_steps as f64);
        let env = (z / fade).min((len - z) / fade).clamp(0.0, 1.0);
        for si in 0..segs {
            let theta = TAU * (si as f64) / (segs as f64);
            // Helical phase in [0, 1)
            let phase = (z / pitch - theta / TAU).rem_euclid(1.0);
            // Trapezoidal profile: 0..0.18 root, 0.18..0.42 ramp up, 0.42..0.58 crest, 0.58..0.82 ramp down, 0.82..1.0 root
            let prof = if phase < 0.18 || phase > 0.82 {
                0.0
            } else if phase < 0.42 {
                (phase - 0.18) / 0.24
            } else if phase <= 0.58 {
                1.0
            } else {
                (0.82 - phase) / 0.24
            };
            let r = r_minor + depth * prof * env;
            verts.push([r * theta.cos(), r * theta.sin(), z]);
        }
    }

    let bot_center = verts.len() as u32;
    verts.push([0.0, 0.0, 0.0]);
    let top_center = verts.len() as u32;
    verts.push([0.0, 0.0, len]);

    let mut tris: Vec<[u32; 3]> = Vec::with_capacity(z_steps * segs * 2 + segs * 2);
    for zi in 0..z_steps {
        let row0 = (zi * segs) as u32;
        let row1 = ((zi + 1) * segs) as u32;
        for si in 0..segs {
            let s0 = si as u32;
            let s1 = ((si + 1) % segs) as u32;
            let a = row0 + s0;
            let b = row0 + s1;
            let c = row1 + s1;
            let d = row1 + s0;
            tris.push([a, b, c]);
            tris.push([a, c, d]);
        }
    }
    // Bottom cap (CCW looking from -Z -> normal -Z)
    for si in 0..segs {
        let s0 = si as u32;
        let s1 = ((si + 1) % segs) as u32;
        tris.push([bot_center, s1, s0]);
    }
    // Top cap (normal +Z)
    let top_row = (z_steps * segs) as u32;
    for si in 0..segs {
        let s0 = top_row + si as u32;
        let s1 = top_row + ((si + 1) % segs) as u32;
        tris.push([top_center, s0, s1]);
    }

    Solid::from_mesh(&verts, &tris).expect("helical thread mesh is closed 2-manifold")
}

/// Generates a watertight, support-free 45°-flank external helical thread solid resting on `Z = 0`.
#[track_caller]
pub fn external_thread(spec: &ThreadSpec, segments_per_turn: usize) -> Solid {
    build_helical_thread_solid(spec, false, segments_per_turn).named("external_thread")
}

/// Generates a watertight internal thread cutter [`Void`] (widened by `spec.clearance`)
/// for subtracting from a cap/nut body.
#[track_caller]
pub fn internal_thread_void(spec: &ThreadSpec, segments_per_turn: usize) -> Void {
    let s = build_helical_thread_solid(spec, true, segments_per_turn);
    s.as_void().named("internal_thread_void")
}

/// Parametric specification for a support-free print-in-place knuckle hinge.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct PipHingeSpec {
    /// Width of each leaf extending outward from the hinge barrel (in X).
    pub leaf_width: Length,
    /// Total length of the hinge along the rotation axis (in Y).
    pub leaf_length: Length,
    /// Leaf thickness and knuckle barrel diameter (in Z).
    pub thickness: Length,
    /// Number of alternating knuckles along Y (odd >= 3 recommended for symmetry).
    pub knuckles: u32,
    /// Radial clearance between captive 45° pin cones and sockets.
    pub radial_clearance: Length,
    /// Axial gap along Y between adjacent interleaved knuckles.
    pub axial_clearance: Length,
}

impl PipHingeSpec {
    /// Standard FDM print-in-place hinge (`0.30 mm` radial / `0.35 mm` axial clearances).
    pub fn standard(leaf_width: Length, leaf_length: Length, thickness: Length) -> Self {
        Self {
            leaf_width,
            leaf_length,
            thickness,
            knuckles: 5,
            radial_clearance: 0.30.mm(),
            axial_clearance: 0.35.mm(),
        }
    }
}

/// Generates a support-free print-in-place knuckle hinge `(leaf_a, leaf_b)` lying flat on `Z = 0`.
///
/// Uses captive 45° conical pins and sockets between alternating knuckles so there are
/// zero floating shells, zero overhangs > 45°, and guaranteed `radial_clearance` /
/// `axial_clearance` between the two moving shells.
#[track_caller]
pub fn pip_knuckle_hinge(spec: &PipHingeSpec) -> (Solid, Solid) {
    let n = spec.knuckles.max(3);
    let len = spec.leaf_length.as_mm_f64().max(12.0);
    let w = spec.leaf_width.as_mm_f64().max(6.0);
    let t = spec.thickness.as_mm_f64().max(4.0);
    let r_barrel = 0.5 * t;
    let clr_r = spec.radial_clearance.as_mm_f64().max(0.2);
    let clr_a = spec.axial_clearance.as_mm_f64().max(0.2);

    let seg_pitch = len / (n as f64);
    let seg_len = (seg_pitch - clr_a).max(2.0);
    let y0 = -0.5 * len;

    // Captive 45° cone pin parameters
    let cone_r = (r_barrel * 0.58).max(1.0);
    let cone_h = (cone_r * 0.95).min(seg_len * 0.38);
    let socket_r = cone_r + clr_r;
    let socket_h = cone_h + clr_r;

    // Base leaves set back from X = 0 by (r_barrel + clr_r) so the opposite knuckles clear cleanly.
    let setback = r_barrel + clr_r;
    let leaf_a_plate = cuboid(w.mm(), len.mm(), t.mm())
        .align(Align::Bottom, Bed::z0())
        .translate((-(setback + 0.5 * w)).mm(), 0.mm(), 0.mm());
    let leaf_b_plate = cuboid(w.mm(), len.mm(), t.mm())
        .align(Align::Bottom, Bed::z0())
        .translate((setback + 0.5 * w).mm(), 0.mm(), 0.mm());

    let mut a_parts = vec![leaf_a_plate];
    let mut b_parts = vec![leaf_b_plate];
    let mut b_cuts: Vec<Void> = Vec::new();

    for i in 0..n {
        let yc = y0 + ((i as f64) + 0.5) * seg_pitch;
        // Horizontal cylinder along Y centered at (0, yc, r_barrel)
        let knuckle = cylinder_segments(r_barrel.mm().rad(), seg_len.mm(), 24)
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(0.mm(), yc.mm(), r_barrel.mm());

        let is_a = i % 2 == 0;
        let bridge_x = if is_a { -0.5 * setback } else { 0.5 * setback };
        let bridge = cuboid((setback + 0.4).mm(), seg_len.mm(), t.mm())
            .align(Align::Bottom, Bed::z0())
            .translate(bridge_x.mm(), yc.mm(), 0.mm());

        if is_a {
            a_parts.push(knuckle);
            a_parts.push(bridge);
            // Add 45° captive conical pins protruding into adjacent B knuckles along ±Y.
            // Embed pin base 0.4mm inside leaf A's knuckle so CSG union is solidly fused (no coplanar split).
            let embed = 0.4;
            let pin_total_h = cone_h + embed;
            let sock_total_h = socket_h + 0.4;
            if i + 1 < n {
                let pin_pos_y = yc + 0.5 * seg_len + 0.5 * (cone_h - embed);
                let pin =
                    cylinder_tapered(cone_r.mm().rad(), 0.25.mm().rad(), pin_total_h.mm(), 20)
                        .rotate((-90).deg(), 0.deg(), 0.deg())
                        .translate(0.mm(), pin_pos_y.mm(), r_barrel.mm());
                a_parts.push(pin);

                let sock_y = yc + 0.5 * seg_len + clr_a + 0.5 * socket_h - 0.2;
                let sock = cylinder_tapered(
                    (socket_r + 0.15).mm().rad(),
                    0.25.mm().rad(),
                    sock_total_h.mm(),
                    20,
                )
                .rotate((-90).deg(), 0.deg(), 0.deg())
                .translate(0.mm(), sock_y.mm(), r_barrel.mm())
                .as_void();
                b_cuts.push(sock);
            }
            if i > 0 {
                let pin_neg_y = yc - 0.5 * seg_len - 0.5 * (cone_h - embed);
                let pin =
                    cylinder_tapered(cone_r.mm().rad(), 0.25.mm().rad(), pin_total_h.mm(), 20)
                        .rotate(90.deg(), 0.deg(), 0.deg())
                        .translate(0.mm(), pin_neg_y.mm(), r_barrel.mm());
                a_parts.push(pin);

                let sock_y = yc - 0.5 * seg_len - clr_a - 0.5 * socket_h + 0.2;
                let sock = cylinder_tapered(
                    (socket_r + 0.15).mm().rad(),
                    0.25.mm().rad(),
                    sock_total_h.mm(),
                    20,
                )
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(0.mm(), sock_y.mm(), r_barrel.mm())
                .as_void();
                b_cuts.push(sock);
            }
        } else {
            b_parts.push(knuckle);
            b_parts.push(bridge);
        }
    }

    let leaf_a = Solid::union_all(&a_parts).named("hinge_leaf_a");
    let leaf_b = Solid::union_all(&b_parts)
        .subtract_all(&b_cuts)
        .named("hinge_leaf_b");
    (leaf_a, leaf_b)
}

/// Parametric specification for a tapered cantilever snap-fit hook (e.g. for project boxes).
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct SnapFitSpec {
    pub beam_length: Length,
    pub beam_width: Length,
    pub base_thickness: Length,
    pub tip_thickness: Length,
    pub undercut: Length,
}

impl SnapFitSpec {
    /// Standard FDM PLA/PETG enclosure snap-fit clip (`10 mm` beam, `1.2 mm` undercut).
    pub fn enclosure_clip() -> Self {
        Self {
            beam_length: 10.mm(),
            beam_width: 6.mm(),
            base_thickness: 2.0.mm(),
            tip_thickness: 1.3.mm(),
            undercut: 1.1.mm(),
        }
    }
}

/// Builds a tapered cantilever snap-fit hook rising in `+Z` from `Z = 0` with the barb
/// facing `+X` (30° lead-in ramp, 45° retention ledge for support-free FDM printing).
#[track_caller]
pub fn snap_fit_hook(spec: &SnapFitSpec) -> Solid {
    let l = spec.beam_length.as_mm_f64().max(4.0);
    let w = spec.beam_width.as_mm_f64().max(2.0);
    let tb = spec.base_thickness.as_mm_f64().max(0.8);
    let tt = spec.tip_thickness.as_mm_f64().max(0.8);
    let u = spec.undercut.as_mm_f64().max(0.4);
    let barb_lead = u * 1.7;
    let barb_ledge = u * 1.0;
    let z_barb_bot = (l - barb_lead - barb_ledge).max(l * 0.45);
    let z_barb_peak = (l - barb_lead).max(z_barb_bot + 0.4);

    // 2D profile in XZ extruded along Y by `beam_width`.
    let pts = [
        [0.0, 0.0],
        [tb, 0.0],
        [tt, z_barb_bot],
        [tt + u, z_barb_peak],
        [tt, l],
        [0.0, l],
    ];
    let sec = polygon_section(&pts);
    extrude(&sec, w.mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(0.mm(), (0.5 * w).mm(), 0.mm())
        .named("snap_fit_hook")
}

// ============================================================================
// 5. Filament-Pin Knuckle Hinge (1.75 mm filament pin, 45° teardrop bore)
// ============================================================================

/// Parametric specification for a support-free horizontal filament-pin knuckle hinge
/// lying flat on `Z = 0` along `Y ∈ [0, length]`.
///
/// Designed for standard **1.75 mm filament** pins threaded through horizontal 45°
/// self-supporting teardrop bores with 45° self-centering lead-in chamfers, a blind
/// bottom end-cap on knuckle `0`, and a gentle top friction pinch on the final knuckle
/// so pins stay captively retained without glue or heat.
///
/// Enforces the teardrop crown wall invariant by construction:
/// `barrel_radius() >= bore_radius() / sin(max_overhang) + min_crown_wall`.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct FilamentPinHingeSpec {
    /// Total hinge length along `+Y` (`Y ∈ [0, length]`).
    pub length: Length,
    /// Number of alternating knuckle segments along Y (odd >= 3 recommended).
    pub segments: usize,
    /// Nominal filament pin diameter (typically `1.75.mm().dia()`).
    pub pin_dia: Diameter,
    /// Radial slide clearance around the filament pin (typically `0.32.mm()`).
    pub slide_clearance: Length,
    /// Axial clearance along Y between interleaved knuckles (typically `0.45.mm()`).
    pub axial_clearance: Length,
    /// Minimum solid wall thickness at the 12-o'clock teardrop apex (`>= 1.2 mm` = 3 perimeters).
    pub min_crown_wall: Length,
    /// Self-supporting overhang angle for the horizontal teardrop bore (default `45.deg()`).
    pub max_overhang: Angle,
    /// 45° self-centering lead-in chamfer depth at each open bore entry (default `0.55.mm()`).
    pub leadin_chamfer: Length,
    /// Blind solid end-cap thickness at `Y = 0` on segment 0 (`0.mm()` = through-bore).
    pub bottom_end_cap: Length,
    /// Radial friction-pinch tightening over the last `top_pinch_length` of the top segment.
    pub top_pinch_radial: Length,
    /// Length of the top friction-pinch zone (`0.mm()` = disabled).
    pub top_pinch_length: Length,
}

impl FilamentPinHingeSpec {
    /// Standard FDM 1.75 mm filament-pin hinge (`0.32 mm` slide / `0.45 mm` axial clearances,
    /// `1.2 mm` minimum teardrop crown wall, `1.6 mm` blind bottom cap, `0.15 mm` top pinch).
    pub fn standard_175(length: Length, segments: usize) -> Self {
        Self {
            length,
            segments: segments.max(3),
            pin_dia: 1.75.mm().dia(),
            slide_clearance: 0.32.mm(),
            axial_clearance: 0.45.mm(),
            min_crown_wall: 1.2.mm(),
            max_overhang: 45.deg(),
            leadin_chamfer: 0.55.mm(),
            bottom_end_cap: 1.6.mm(),
            top_pinch_radial: 0.15.mm(),
            top_pinch_length: 3.5.mm(),
        }
    }

    /// Bore radius (`pin_r + slide_clearance`).
    pub fn bore_radius(&self) -> Radius {
        (self.pin_dia.to_radius().as_mm_f64() + self.slide_clearance.as_mm_f64())
            .mm()
            .rad()
    }

    /// Distance from bore center to the pointed 12-o'clock teardrop apex (`bore_r / sin(max_overhang)`).
    pub fn teardrop_apex_mm(&self) -> f64 {
        let bore_r = self.bore_radius().as_mm_f64();
        let alpha = self
            .max_overhang
            .as_deg_f64()
            .clamp(20.0, 65.0)
            .to_radians();
        bore_r / alpha.sin()
    }

    /// Outer barrel radius guaranteed to preserve at least `min_crown_wall` above the teardrop apex.
    pub fn barrel_radius(&self) -> Radius {
        let apex = self.teardrop_apex_mm();
        let min_wall = self.min_crown_wall.as_mm_f64().max(0.8);
        (apex + min_wall + 0.06).max(2.95).mm().rad()
    }

    /// Builds the alternating **even** knuckle segments (`0, 2, 4, ...`) along `Y ∈ [0, length]`,
    /// centered at `X = 0, Z = barrel_radius()`, with a flat connecting web of size
    /// `(web_len, web_h)` extending in `web_dir` (`+1.0` = `+X`, `-1.0` = `-X`) from `Z = web_z0`.
    ///
    /// Includes the captive blind bottom end-cap on segment `0` and the top friction-pinch zone
    /// on segment `segments - 1` (when odd).
    #[track_caller]
    pub fn even_knuckles(
        &self,
        web_dir: f64,
        web_len: Length,
        web_z0: Length,
        web_h: Length,
    ) -> Solid {
        self.build_knuckles(true, web_dir, web_len, web_z0, web_h)
    }

    /// Builds the alternating **odd** knuckle segments (`1, 3, 5, ...`) along `Y ∈ [0, length]`,
    /// centered at `X = 0, Z = barrel_radius()`, with a flat connecting web extending in `web_dir`.
    #[track_caller]
    pub fn odd_knuckles(
        &self,
        web_dir: f64,
        web_len: Length,
        web_z0: Length,
        web_h: Length,
    ) -> Solid {
        self.build_knuckles(false, web_dir, web_len, web_z0, web_h)
    }

    #[track_caller]
    fn build_knuckles(
        &self,
        is_even: bool,
        web_dir: f64,
        web_len: Length,
        web_z0: Length,
        web_h: Length,
    ) -> Solid {
        let n = self.segments.max(3);
        let total_len = self.length.as_mm_f64().max(12.0);
        let seg_h = total_len / n as f64;
        let barrel_r = self.barrel_radius().as_mm_f64();
        let bore_r = self.bore_radius().as_mm_f64();
        let axial = self.axial_clearance.as_mm_f64().max(0.1);
        let wl = web_len.as_mm_f64().max(1.0);
        let wh = web_h.as_mm_f64().max(1.0);
        let wz0 = web_z0.as_mm_f64();

        let barrel = translate_section(
            &circle_section(barrel_r.mm().rad(), 36),
            0.mm(),
            barrel_r.mm(),
        );
        let web_cx = if web_dir >= 0.0 { 0.5 * wl } else { -0.5 * wl };
        let web = translate_section(
            &rect_section(wl.mm(), wh.mm()),
            web_cx.mm(),
            (wz0 + 0.5 * wh).mm(),
        );
        let outer = section_union(&[barrel, web]);
        let bore = translate_section(
            &crate::dfam::teardrop_section(bore_r.mm().rad(), self.max_overhang, 28),
            0.mm(),
            barrel_r.mm(),
        );
        let profile = section_difference(&outer, &[bore]);

        let pinch_r = (bore_r - self.top_pinch_radial.as_mm_f64().max(0.0)).max(0.4);
        let tight_bore = translate_section(
            &crate::dfam::teardrop_section(pinch_r.mm().rad(), self.max_overhang, 28),
            0.mm(),
            barrel_r.mm(),
        );
        let tight_profile = section_difference(&outer, &[tight_bore]);

        let cap_h = self.bottom_end_cap.as_mm_f64().max(0.0);
        let pinch_h = self.top_pinch_length.as_mm_f64().max(0.0);
        let ch = self.leadin_chamfer.as_mm_f64().max(0.0);

        let extrude_y = |sec: &CrossSection, y0: f64, y1: f64| -> Solid {
            extrude(sec, (y1 - y0).mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(0.mm(), y1.mm(), 0.mm())
        };
        let make_chamfers = |y0: f64, y1: f64, r_bore: f64| -> (Void, Void) {
            let eps = 0.05;
            let h = ch + eps;
            let low = cylinder_tapered((r_bore + ch).mm().rad(), r_bore.mm().rad(), h.mm(), 24)
                .as_void()
                .rotate((-90).deg(), 0.deg(), 0.deg())
                .translate(0.mm(), (y0 - eps + 0.5 * h).mm(), barrel_r.mm());
            let high = cylinder_tapered(r_bore.mm().rad(), (r_bore + ch).mm().rad(), h.mm(), 24)
                .as_void()
                .rotate((-90).deg(), 0.deg(), 0.deg())
                .translate(0.mm(), (y1 - ch + 0.5 * h).mm(), barrel_r.mm());
            (low, high)
        };

        let mut pieces = Vec::new();
        for i in 0..n {
            if (i % 2 == 0) == is_even {
                let y0 = if i == 0 {
                    0.0
                } else {
                    i as f64 * seg_h + 0.5 * axial
                };
                let y1 = if i == n - 1 {
                    total_len
                } else {
                    (i + 1) as f64 * seg_h - 0.5 * axial
                };

                if i == 0 && cap_h > 0.05 && cap_h < (y1 - y0) - 0.5 {
                    let cap = extrude_y(&outer, y0, y0 + cap_h + 0.1);
                    let bore_part = extrude_y(&profile, y0 + cap_h, y1);
                    let body = Solid::union_all(&[cap, bore_part]);
                    if ch > 0.01 {
                        let (_, high_c) = make_chamfers(y0, y1, bore_r);
                        pieces.push(body.subtract(high_c));
                    } else {
                        pieces.push(body);
                    }
                } else if i == n - 1 && pinch_h > 0.05 && self.top_pinch_radial.as_mm_f64() > 0.005
                {
                    let split_y = (y1 - pinch_h).max(y0 + 1.0);
                    let main_part = extrude_y(&profile, y0, split_y + 0.1);
                    let pinch_part = extrude_y(&tight_profile, split_y, y1);
                    let body = Solid::union_all(&[main_part, pinch_part]);
                    if ch > 0.01 {
                        let (low_c, _) = make_chamfers(y0, y1, bore_r);
                        let (_, top_c) = make_chamfers(y0, y1, pinch_r);
                        pieces.push(body.subtract_all(&[low_c, top_c]));
                    } else {
                        pieces.push(body);
                    }
                } else {
                    let body = extrude_y(&profile, y0, y1);
                    if ch > 0.01 {
                        let (low_c, high_c) = make_chamfers(y0, y1, bore_r);
                        pieces.push(body.subtract_all(&[low_c, high_c]));
                    } else {
                        pieces.push(body);
                    }
                }
            }
        }
        Solid::union_all(&pieces).named(if is_even {
            "filament_hinge_even"
        } else {
            "filament_hinge_odd"
        })
    }
}
