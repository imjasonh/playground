//! First-class embedded / captive hardware inserts (`EmbeddedInsert`) for
//! pause-and-insert 3D printing (magnets, hex nuts, steel ballast weights, NFC tags).
//!
//! Workflow:
//! 1. Declare an [`EmbeddedInsert`] (e.g. `EmbeddedInsert::disc_magnet(...)`).
//! 2. Subtract [`EmbeddedInsert::cavity_void`] from your solid (creating a
//!    layer-snapped pocket with drop-in XY clearance, nozzle Z clearance, and
//!    optional anti-steel-nozzle crush ribs).
//! 3. Register the insert on your [`Plate`](crate::scene::Plate) via
//!    [`Plate::with_insert`](crate::scene::Plate::with_insert) so:
//!    - `fabio-export` emits coalesced `Metadata/custom_gcode_per_print_z.xml`
//!      pause commands (`M601`) at exact layer heights in the `.3mf` archive.
//!    - `fabio-verify` validates drop-in open-top access at `Z = pause_z`,
//!      floor/roof/bridge/wall printability, `no_sealed_voids` whitelisting,
//!      exterior skin thickness, and cylindrical N52 axial magnetic flux $B(z)$.

use crate::geometry::{
    Aabb3, CrossSection, Shape, Solid, Void, circle_section, extrude, extrude_void,
    regular_polygon_section, section_difference, translate_section,
};
use crate::printer::Printer;
use crate::units::{Diameter, Length, UnitExt};
use serde::{Deserialize, Serialize};
use std::f64::consts::TAU;

/// Magnetic pole orientation for embedded disc magnets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Polarity {
    /// North pole facing `+Z` (upward when dropped into the open pocket).
    NorthUp,
    /// South pole facing `+Z` (upward when dropped into the open pocket).
    SouthUp,
    /// Orientation does not matter (e.g. ferromagnetic target or unpolarized sensor).
    Any,
}

impl Polarity {
    pub fn label(self) -> &'static str {
        match self {
            Polarity::NorthUp => "N-up",
            Polarity::SouthUp => "S-up",
            Polarity::Any => "any polarity",
        }
    }
}

/// Which exterior surface an embedded magnet must magnetically reach through.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum InsertReachFace {
    /// Through the bottom floor (`Z = 0` face, e.g. Gridfinity base magnet or Kindle inner face).
    Bottom,
    /// Through the sealed bridging roof (`+Z` face above the pocket).
    Top,
    /// Through whichever of Bottom or Top has the thinner plastic skin.
    NearestExterior,
}

/// Physical geometry and material properties of a captive hardware insert.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub enum InsertKind {
    /// Cylindrical neodymium disc magnet (default N52 residual flux density `Br = 1.44 T`).
    DiscMagnet {
        diameter: Diameter,
        height: Length,
        polarity: Polarity,
        /// Residual flux density $B_r$ in Tesla (N35 ≈ 1.17 T, N42 ≈ 1.30 T, N52 ≈ 1.44 T).
        grade_br_t: f64,
    },
    /// Standard hex nut dropped flat into a hexagonal captive pocket.
    HexNut {
        /// Across-flats wrench size (e.g. M3 = `5.5 mm`, M4 = `7.0 mm`, M5 = `8.0 mm`).
        across_flats: Length,
        height: Length,
    },
    /// Cylindrical steel ballast weight / washer / coin for adding base mass.
    Ballast { diameter: Diameter, height: Length },
    /// Thin circular NFC tag / RFID inlay sealed beneath top layers.
    NfcTag { diameter: Diameter, height: Length },
}

impl InsertKind {
    /// Nominal physical height of the insert along Z.
    pub fn height(&self) -> Length {
        match *self {
            InsertKind::DiscMagnet { height, .. }
            | InsertKind::HexNut { height, .. }
            | InsertKind::Ballast { height, .. }
            | InsertKind::NfcTag { height, .. } => height,
        }
    }

    /// Maximum horizontal bridge span (diameter or across-corners width) of the insert.
    pub fn nominal_span_mm(&self) -> f64 {
        match *self {
            InsertKind::DiscMagnet { diameter, .. }
            | InsertKind::Ballast { diameter, .. }
            | InsertKind::NfcTag { diameter, .. } => diameter.as_mm_f64(),
            InsertKind::HexNut { across_flats, .. } => {
                // Circumdiameter = across_flats / cos(30°)
                across_flats.as_mm_f64() / (3.0_f64.sqrt() * 0.5)
            }
        }
    }

    /// Short human-readable description used in slicer pause prompts.
    pub fn short_desc(&self) -> String {
        match *self {
            InsertKind::DiscMagnet {
                diameter,
                height,
                polarity,
                ..
            } => format!(
                "{:.1}x{:.1}mm magnet ({})",
                diameter.as_mm_f64(),
                height.as_mm_f64(),
                polarity.label()
            ),
            InsertKind::HexNut {
                across_flats,
                height,
            } => format!(
                "{:.1}mm AF x {:.1}mm hex nut",
                across_flats.as_mm_f64(),
                height.as_mm_f64()
            ),
            InsertKind::Ballast { diameter, height } => {
                format!(
                    "{:.1}x{:.1}mm ballast",
                    diameter.as_mm_f64(),
                    height.as_mm_f64()
                )
            }
            InsertKind::NfcTag { diameter, height } => {
                format!(
                    "{:.1}x{:.1}mm NFC tag",
                    diameter.as_mm_f64(),
                    height.as_mm_f64()
                )
            }
        }
    }
}

/// Declarative specification of a pause-and-insert captive hardware pocket in build-plate coordinates.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct EmbeddedInsert {
    /// Human-readable label surfaced in slicer `M601` pause prompts and verification reports.
    pub label: String,
    pub kind: InsertKind,
    /// XY center of the insert in build-plate coordinates (mm).
    pub center_xy_mm: [f64; 2],
    /// Bottom Z of the pocket (solid plastic floor thickness beneath the insert).
    pub floor_z: Length,
    /// Per-side horizontal drop-in clearance (default `0.25 mm`).
    pub xy_clearance: Length,
    /// Number of printer layers of Z headroom above the insert before the roof bridges
    /// (default `2` layers so the nozzle never clips the magnet).
    pub z_clearance_layers: usize,
    /// If true, leaves 3 subtle `0.15 mm` perimeter crush ribs inside cylindrical pockets so
    /// magnets click snugly in place and cannot jump onto hardened-steel nozzles.
    pub anti_jump_ribs: bool,
    /// Optional maximum allowed plastic skin thickness from the active face to the exterior.
    pub max_skin: Option<Length>,
    /// Exterior direction through which the insert must magnetically reach.
    pub active_face: InsertReachFace,
    /// Optional minimum required axial magnetic flux density (in millitesla, mT) at
    /// `skin_thickness + external_gap`.
    pub min_flux_mt: Option<f64>,
    /// Additional external air gap beyond the plastic skin when evaluating `min_flux_mt`.
    pub external_gap: Length,
}

impl EmbeddedInsert {
    /// Creates an N52 disc magnet insert (`0.25 mm` XY clearance, 2-layer Z headroom,
    /// anti-jump crush ribs enabled, `0.80 mm` default max skin through `Bottom`).
    pub fn disc_magnet(
        label: impl Into<String>,
        diameter: Diameter,
        height: Length,
        center_xy_mm: [f64; 2],
        floor_z: Length,
        polarity: Polarity,
    ) -> Self {
        Self {
            label: label.into(),
            kind: InsertKind::DiscMagnet {
                diameter,
                height,
                polarity,
                grade_br_t: 1.44, // N52 neodymium
            },
            center_xy_mm,
            floor_z,
            xy_clearance: 0.25.mm(),
            z_clearance_layers: 2,
            anti_jump_ribs: true,
            max_skin: Some(0.80.mm()),
            active_face: InsertReachFace::Bottom,
            min_flux_mt: None,
            external_gap: 0.mm(),
        }
    }

    /// Creates a captive hex nut insert (e.g. M3 = `5.5 mm`, M4 = `7.0 mm`, M5 = `8.0 mm`).
    pub fn hex_nut(
        label: impl Into<String>,
        across_flats: Length,
        height: Length,
        center_xy_mm: [f64; 2],
        floor_z: Length,
    ) -> Self {
        Self {
            label: label.into(),
            kind: InsertKind::HexNut {
                across_flats,
                height,
            },
            center_xy_mm,
            floor_z,
            xy_clearance: 0.20.mm(),
            z_clearance_layers: 2,
            anti_jump_ribs: false,
            max_skin: None,
            active_face: InsertReachFace::NearestExterior,
            min_flux_mt: None,
            external_gap: 0.mm(),
        }
    }

    /// Creates a captive cylindrical steel ballast / washer / coin insert.
    pub fn ballast(
        label: impl Into<String>,
        diameter: Diameter,
        height: Length,
        center_xy_mm: [f64; 2],
        floor_z: Length,
    ) -> Self {
        Self {
            label: label.into(),
            kind: InsertKind::Ballast { diameter, height },
            center_xy_mm,
            floor_z,
            xy_clearance: 0.30.mm(),
            z_clearance_layers: 2,
            anti_jump_ribs: false,
            max_skin: None,
            active_face: InsertReachFace::NearestExterior,
            min_flux_mt: None,
            external_gap: 0.mm(),
        }
    }

    /// Creates a sealed circular NFC / RFID inlay sticker (e.g. standard 25 × 0.30 mm NTAG215).
    ///
    /// Uses `0.35 mm` XY drop-in clearance, `1` layer Z headroom so the bridging roof rests
    /// cleanly on the flat inlay without sagging, and defaults to `InsertReachFace::Top`
    /// with `1.20 mm` max plastic skin for reliable 13.56 MHz smartphone tap reads.
    pub fn nfc_tag(
        label: impl Into<String>,
        diameter: Diameter,
        height: Length,
        center_xy_mm: [f64; 2],
        floor_z: Length,
    ) -> Self {
        Self {
            label: label.into(),
            kind: InsertKind::NfcTag { diameter, height },
            center_xy_mm,
            floor_z,
            xy_clearance: 0.35.mm(),
            z_clearance_layers: 1,
            anti_jump_ribs: false,
            max_skin: Some(1.20.mm()),
            active_face: InsertReachFace::Top,
            min_flux_mt: None,
            external_gap: 0.mm(),
        }
    }

    /// Sets the target exterior reach face and maximum plastic skin thickness.
    pub fn with_reach(mut self, face: InsertReachFace, max_skin: Length) -> Self {
        self.active_face = face;
        self.max_skin = Some(max_skin);
        self
    }

    /// Requires at least `min_flux_mt` millitesla at `plastic_skin + external_gap`.
    pub fn with_min_flux(mut self, min_flux_mt: f64, external_gap: Length) -> Self {
        self.min_flux_mt = Some(min_flux_mt);
        self.external_gap = external_gap;
        self
    }

    /// Exact layer-snapped roof Z (`pause_z`) where the printer must pause before bridging
    /// over the pocket. Always an integer multiple of `printer.layer_h` strictly above
    /// `floor_z + insert.height + z_clearance_layers * layer_h`.
    pub fn pause_z(&self, printer: &Printer) -> Length {
        let lh = printer.layer_h.as_mm_f64().max(0.05);
        let raw_top = self.floor_z.as_mm_f64()
            + self.kind.height().as_mm_f64()
            + (self.z_clearance_layers.max(1) as f64) * lh;
        let layers = (raw_top / lh).ceil().max(2.0);
        (layers * lh).mm()
    }

    /// Total height of the cut cavity (`pause_z - floor_z`).
    pub fn cavity_height(&self, printer: &Printer) -> Length {
        (self.pause_z(printer).as_mm_f64() - self.floor_z.as_mm_f64())
            .max(0.2)
            .mm()
    }

    /// Horizontal bridge span across the top of the pocket (nominal span + `2 * xy_clearance`).
    pub fn cavity_span_mm(&self) -> f64 {
        self.kind.nominal_span_mm() + 2.0 * self.xy_clearance.as_mm_f64()
    }

    /// Axis-aligned bounding box of the pocket in build-plate coordinates (used for
    /// `no_sealed_voids` whitelisting and diagnostic reporting).
    pub fn cavity_aabb(&self, printer: &Printer) -> Aabb3 {
        let half = 0.5 * self.cavity_span_mm();
        let z0 = self.floor_z.as_mm_f64();
        let z1 = self.pause_z(printer).as_mm_f64();
        Aabb3 {
            min: [self.center_xy_mm[0] - half, self.center_xy_mm[1] - half, z0],
            max: [self.center_xy_mm[0] + half, self.center_xy_mm[1] + half, z1],
        }
    }

    /// Builds the printable cavity [`Void`] at `(center_xy_mm, floor_z .. pause_z)` with
    /// drop-in XY clearance and optional 3-point anti-jump perimeter crush ribs.
    #[track_caller]
    pub fn cavity_void(&self, printer: &Printer) -> Void {
        let h = self.cavity_height(printer);
        let clr = self.xy_clearance.as_mm_f64().max(0.05);
        let sec: CrossSection = match self.kind {
            InsertKind::DiscMagnet { diameter, .. }
            | InsertKind::Ballast { diameter, .. }
            | InsertKind::NfcTag { diameter, .. } => {
                let r = diameter.to_radius().as_mm_f64() + clr;
                let base = circle_section(r.mm().rad(), 36);
                if self.anti_jump_ribs {
                    // 3 subtle 0.15 mm radial retention nibs left inside the pocket wall so
                    // magnets click snugly in place and cannot jump onto steel nozzles.
                    let rib_r = 0.35;
                    let rib_offset = r + rib_r - 0.15;
                    let mut ribs = Vec::with_capacity(3);
                    for k in 0..3 {
                        let a = TAU * (k as f64) / 3.0;
                        ribs.push(translate_section(
                            &circle_section(rib_r.mm().rad(), 12),
                            (rib_offset * a.cos()).mm(),
                            (rib_offset * a.sin()).mm(),
                        ));
                    }
                    section_difference(&base, &ribs)
                } else {
                    base
                }
            }
            InsertKind::HexNut { across_flats, .. } => {
                let af = across_flats.as_mm_f64() + 2.0 * clr;
                let circum_r = af / 3.0_f64.sqrt();
                regular_polygon_section(6, circum_r.mm(), 0.deg())
            }
        };

        extrude_void(&sec, h)
            .translate(
                self.center_xy_mm[0].mm(),
                self.center_xy_mm[1].mm(),
                self.floor_z,
            )
            .named(format!("insert_cavity_{}", self.label))
    }

    /// Builds the nominal physical hardware [`Solid`] seated at `Z = floor_z` (used for
    /// cutaway rendering and assembly visualization).
    #[track_caller]
    pub fn hardware_solid(&self) -> Solid {
        let h = self.kind.height();
        let sec = match self.kind {
            InsertKind::DiscMagnet { diameter, .. }
            | InsertKind::Ballast { diameter, .. }
            | InsertKind::NfcTag { diameter, .. } => {
                // Slightly shrink by 0.02 mm so nominal hardware clears anti-jump crush ribs cleanly
                // during rigid-body drop-in verification.
                let r = (diameter.to_radius().as_mm_f64() - 0.02).max(0.2);
                circle_section(r.mm().rad(), 32)
            }
            InsertKind::HexNut { across_flats, .. } => {
                let circum_r = (across_flats.as_mm_f64() - 0.04).max(1.0) / 3.0_f64.sqrt();
                regular_polygon_section(6, circum_r.mm(), 0.deg())
            }
        };
        extrude(&sec, h)
            .translate(
                self.center_xy_mm[0].mm(),
                self.center_xy_mm[1].mm(),
                self.floor_z,
            )
            .named(format!("insert_hardware_{}", self.label))
    }

    /// Builds the nominal physical hardware `Manifold` seated at `Z = floor_z` without
    /// requiring an active eDSL [`Context`](crate::geometry::Context) (used by `fabio-verify`).
    pub fn hardware_manifold(&self) -> manifold_rust::manifold::Manifold {
        let h = self.kind.height().as_mm_f64().max(0.1);
        let base = match self.kind {
            InsertKind::DiscMagnet { diameter, .. }
            | InsertKind::Ballast { diameter, .. }
            | InsertKind::NfcTag { diameter, .. } => {
                let r = (diameter.to_radius().as_mm_f64() - 0.02).max(0.2);
                manifold_rust::manifold::Manifold::cylinder(h, r, r, 32)
            }
            InsertKind::HexNut { across_flats, .. } => {
                let circum_r = (across_flats.as_mm_f64() - 0.04).max(1.0) / 3.0_f64.sqrt();
                manifold_rust::manifold::Manifold::cylinder(h, circum_r, circum_r, 6)
            }
        };
        base.translate(manifold_rust::linalg::Vec3::new(
            self.center_xy_mm[0],
            self.center_xy_mm[1],
            self.floor_z.as_mm_f64(),
        ))
    }

    /// Analytical on-axis magnetic flux density $B(z)$ in **millitesla (mT)** at distance
    /// `distance_from_face_mm` from a cylindrical disc magnet's pole face:
    ///
    /// $$B(z) = \frac{B_r}{2} \left( \frac{L + z}{\sqrt{R^2 + (L + z)^2}} - \frac{z}{\sqrt{R^2 + z^2}} \right)$$
    ///
    /// Returns `None` for non-magnetic inserts (`HexNut`, `Ballast`, `NfcTag`).
    pub fn axial_flux_mt(&self, distance_from_face_mm: f64) -> Option<f64> {
        let InsertKind::DiscMagnet {
            diameter,
            height,
            grade_br_t,
            ..
        } = self.kind
        else {
            return None;
        };
        let r = diameter.to_radius().as_mm_f64().max(0.1);
        let l = height.as_mm_f64().max(0.1);
        let z = distance_from_face_mm.max(0.0);
        let term1 = (l + z) / (r * r + (l + z) * (l + z)).sqrt();
        let term2 = z / (r * r + z * z).sqrt();
        let b_tesla = 0.5 * grade_br_t * (term1 - term2);
        Some(b_tesla * 1000.0)
    }

    /// Center of the physical insert in local print coordinates `(x, y, z)` in mm.
    pub fn center_mm(&self) -> [f64; 3] {
        [
            self.center_xy_mm[0],
            self.center_xy_mm[1],
            self.floor_z.as_mm_f64() + 0.5 * self.kind.height().as_mm_f64(),
        ]
    }

    /// Unit dipole vector (South → North) in local print coordinates, or `None` for non-magnets
    /// or unconstrained `Polarity::Any`.
    pub fn dipole_local_dir(&self) -> Option<[f64; 3]> {
        match self.kind {
            InsertKind::DiscMagnet { polarity, .. } => match polarity {
                Polarity::NorthUp => Some([0.0, 0.0, 1.0]),
                Polarity::SouthUp => Some([0.0, 0.0, -1.0]),
                Polarity::Any => None,
            },
            _ => None,
        }
    }
}

/// Result of evaluating a mated pair of embedded disc magnets in an assembled 3D pose.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct MagneticPairReport {
    /// Center-to-center 3D distance in mm.
    pub center_distance_mm: f64,
    /// Approximate face-to-face air + plastic gap in mm (`center_distance - 0.5*(h_a + h_b)`).
    pub face_gap_mm: f64,
    /// Cosine of angle between the two world-space dipole vectors (`+1.0` = parallel/attracting
    /// head-to-tail along the axis; `-1.0` = opposing/repelling like poles).
    pub dipole_dot: f64,
    /// True when the two coaxial facing magnets attract (opposite poles face each other).
    pub attracts: bool,
}

/// Evaluates whether two [`EmbeddedInsert`] disc magnets, placed in world space by arbitrary
/// sequences of [`RigidTransform`]s (`transforms_a`, `transforms_b`), attract or repel each other
/// and returns their exact center distance and face-to-face gap.
///
/// For coaxial face-to-face disc magnets, opposite poles face each other (head-to-tail
/// attraction) when their world-space dipole vectors point in the **same** direction
/// (`dipole_dot > 0.7`, and both are reasonably aligned with the separation vector).
pub fn evaluate_magnetic_pair(
    a: &EmbeddedInsert,
    transforms_a: &[crate::scene::RigidTransform],
    b: &EmbeddedInsert,
    transforms_b: &[crate::scene::RigidTransform],
) -> Option<MagneticPairReport> {
    let mut pa = a.center_mm();
    let mut da = a.dipole_local_dir()?;
    for t in transforms_a {
        pa = t.transform_point(pa);
        da = t.transform_vector(da);
    }
    let mut pb = b.center_mm();
    let mut db = b.dipole_local_dir()?;
    for t in transforms_b {
        pb = t.transform_point(pb);
        db = t.transform_vector(db);
    }
    let dx = pb[0] - pa[0];
    let dy = pb[1] - pa[1];
    let dz = pb[2] - pa[2];
    let dist = (dx * dx + dy * dy + dz * dz).sqrt();
    let face_gap =
        (dist - 0.5 * (a.kind.height().as_mm_f64() + b.kind.height().as_mm_f64())).max(0.0);
    let dipole_dot = da[0] * db[0] + da[1] * db[1] + da[2] * db[2];
    // For face-to-face coaxial magnets, the axial dipole interaction energy is
    // U ∝ (m_a · m_b) - 3 (m_a · r_hat)(m_b · r_hat), which is negative (attracting)
    // when m_a · m_b > 0 and both dipoles align along the separation vector r_hat.
    let attracts = if dist > 1e-6 {
        let r_hat = [dx / dist, dy / dist, dz / dist];
        let a_r = da[0] * r_hat[0] + da[1] * r_hat[1] + da[2] * r_hat[2];
        let b_r = db[0] * r_hat[0] + db[1] * r_hat[1] + db[2] * r_hat[2];
        let u_proxy = dipole_dot - 3.0 * a_r * b_r;
        u_proxy < -0.5
    } else {
        dipole_dot > 0.5
    };
    Some(MagneticPairReport {
        center_distance_mm: dist,
        face_gap_mm: face_gap,
        dipole_dot,
        attracts,
    })
}

/// Coalesced pause layer emitted into 3MF `Metadata/custom_gcode_per_print_z.xml`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PauseLayer {
    /// Exact print Z height (mm) at which the slicer pauses before printing the bridging roof.
    pub print_z_mm: f64,
    /// Human-readable prompt displayed on the printer screen (e.g. `"Insert front_magnet (6.0x1.5mm magnet (N-up))"`).
    pub message: String,
    /// Number of embedded inserts dropped in during this single pause.
    pub insert_count: usize,
}
