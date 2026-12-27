//! Fixed-point physical units to eliminate floating-point drift in discrete
//! parameter sweeps, hashing, and cache keys.

use serde::{Deserialize, Serialize};
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// Length stored as fixed-point integer micrometers (`1.mm() == Length(1_000)`).
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct Length(pub i64);

impl Length {
    pub const ZERO: Self = Self(0);

    #[inline]
    pub const fn from_um(um: i64) -> Self {
        Self(um)
    }

    #[inline]
    pub const fn from_mm(mm: i64) -> Self {
        Self(mm.saturating_mul(1_000))
    }

    #[inline]
    pub fn from_mm_f64(mm: f64) -> Self {
        Self((mm * 1_000.0).round() as i64)
    }

    #[inline]
    pub const fn um(self) -> i64 {
        self.0
    }

    #[inline]
    pub fn as_mm_f64(self) -> f64 {
        self.0 as f64 / 1_000.0
    }

    #[inline]
    pub const fn abs(self) -> Self {
        Self(self.0.abs())
    }

    /// Tags this length explicitly as a circular [`Radius`].
    #[inline]
    pub const fn rad(self) -> Radius {
        Radius(self)
    }

    /// Tags this length explicitly as a circular [`Diameter`].
    #[inline]
    pub const fn dia(self) -> Diameter {
        Diameter(self)
    }

    /// Tags this length as a single-sided [`RadialClearance`] (per side).
    #[inline]
    pub const fn radial(self) -> RadialClearance {
        RadialClearance(self)
    }

    /// Tags this length as a total [`DiametralClearance`] (across both sides).
    #[inline]
    pub const fn diametral(self) -> DiametralClearance {
        DiametralClearance(self)
    }

    /// Tags this length as a polygon/polyhedron [`Circumradius`] (center to vertex).
    #[inline]
    pub const fn circumradius(self) -> Circumradius {
        Circumradius(self)
    }

    /// Tags this length as a polygon/polyhedron [`Inradius`] (center to face/edge midpoint).
    #[inline]
    pub const fn inradius(self) -> Inradius {
        Inradius(self)
    }

    /// Tags this length as a polyhedron [`Midradius`] (center to edge midpoint).
    #[inline]
    pub const fn midradius(self) -> Midradius {
        Midradius(self)
    }

    /// Tags this length as a polygon/polyhedron [`EdgeLength`] (side length).
    #[inline]
    pub const fn edge_length(self) -> EdgeLength {
        EdgeLength(self)
    }
}

/// Strongly-typed circular radius (`Length` wrapper) preventing silent radius/diameter mixups.
///
/// Circular primitives accept `impl Into<Radius>` (which accepts both [`Radius`] and [`Diameter`],
/// but **not** raw [`Length`]), forcing call sites to declare `.rad()` or `.dia()` explicitly.
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct Radius(pub Length);

impl Radius {
    #[inline]
    pub const fn new(len: Length) -> Self {
        Self(len)
    }

    #[inline]
    pub const fn length(self) -> Length {
        self.0
    }

    #[inline]
    pub fn as_mm_f64(self) -> f64 {
        self.0.as_mm_f64()
    }

    /// Translates this radius to its equivalent [`Diameter`] (`2 * r`).
    #[inline]
    pub const fn to_diameter(self) -> Diameter {
        Diameter(Length(self.0.0.saturating_mul(2)))
    }
}

impl fmt::Display for Radius {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "R{:.3} mm", self.as_mm_f64())
    }
}

/// Strongly-typed circular diameter (`Length` wrapper) preventing silent radius/diameter mixups.
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct Diameter(pub Length);

impl Diameter {
    #[inline]
    pub const fn new(len: Length) -> Self {
        Self(len)
    }

    #[inline]
    pub const fn length(self) -> Length {
        self.0
    }

    #[inline]
    pub fn as_mm_f64(self) -> f64 {
        self.0.as_mm_f64()
    }

    /// Translates this diameter to its equivalent [`Radius`] (`d / 2`).
    #[inline]
    pub const fn to_radius(self) -> Radius {
        Radius(Length(self.0.0 / 2))
    }
}

impl fmt::Display for Diameter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Ø{:.3} mm", self.as_mm_f64())
    }
}

impl From<Diameter> for Radius {
    #[inline]
    fn from(d: Diameter) -> Self {
        d.to_radius()
    }
}

impl From<Radius> for Diameter {
    #[inline]
    fn from(r: Radius) -> Self {
        r.to_diameter()
    }
}

/// Single-sided clearance (gap per side around a shaft or inside a bore).
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct RadialClearance(pub Length);

impl RadialClearance {
    #[inline]
    pub const fn new(len: Length) -> Self {
        Self(len)
    }
    #[inline]
    pub const fn length(self) -> Length {
        self.0
    }
    #[inline]
    pub fn as_mm_f64(self) -> f64 {
        self.0.as_mm_f64()
    }
    /// Converts per-side radial clearance to total diametral clearance (`2 * c`).
    #[inline]
    pub const fn to_diametral(self) -> DiametralClearance {
        DiametralClearance(Length(self.0.0.saturating_mul(2)))
    }
}

/// Total diametral clearance (total gap across both sides of a circular fit).
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct DiametralClearance(pub Length);

impl DiametralClearance {
    #[inline]
    pub const fn new(len: Length) -> Self {
        Self(len)
    }
    #[inline]
    pub const fn length(self) -> Length {
        self.0
    }
    #[inline]
    pub fn as_mm_f64(self) -> f64 {
        self.0.as_mm_f64()
    }
    /// Converts total diametral clearance to single-sided radial clearance (`c / 2`).
    #[inline]
    pub const fn to_radial(self) -> RadialClearance {
        RadialClearance(Length(self.0.0 / 2))
    }
}

impl From<RadialClearance> for DiametralClearance {
    #[inline]
    fn from(c: RadialClearance) -> Self {
        c.to_diametral()
    }
}

impl From<DiametralClearance> for RadialClearance {
    #[inline]
    fn from(c: DiametralClearance) -> Self {
        c.to_radial()
    }
}

impl Add<RadialClearance> for Radius {
    type Output = Radius;
    #[inline]
    fn add(self, rhs: RadialClearance) -> Radius {
        Radius(self.0 + rhs.0)
    }
}

impl Sub<RadialClearance> for Radius {
    type Output = Radius;
    #[inline]
    fn sub(self, rhs: RadialClearance) -> Radius {
        Radius(self.0 - rhs.0)
    }
}

impl Add<DiametralClearance> for Diameter {
    type Output = Diameter;
    #[inline]
    fn add(self, rhs: DiametralClearance) -> Diameter {
        Diameter(self.0 + rhs.0)
    }
}

impl Sub<DiametralClearance> for Diameter {
    type Output = Diameter;
    #[inline]
    fn sub(self, rhs: DiametralClearance) -> Diameter {
        Diameter(self.0 - rhs.0)
    }
}

/// Mechanical fit class that resolves to printer-tuned radial/diametral clearance.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Fit {
    Press,
    Snug,
    Slip,
    Loose,
    Custom(RadialClearance),
}

impl Fit {
    pub fn radial_clearance(self, printer: &crate::printer::Printer) -> RadialClearance {
        let base = printer.default_clearance.as_mm_f64();
        let mm = match self {
            Fit::Press => base * 0.25,
            Fit::Snug => base * 0.60,
            Fit::Slip => base * 1.00,
            Fit::Loose => base * 1.60,
            Fit::Custom(c) => return c,
        };
        Length::from_mm_f64(mm).radial()
    }

    pub fn diametral_clearance(self, printer: &crate::printer::Printer) -> DiametralClearance {
        self.radial_clearance(printer).to_diametral()
    }
}

/// Center-to-vertex circumradius (`or` in BOSL2) for regular polygons and polyhedra.
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct Circumradius(pub Length);

impl Circumradius {
    #[inline]
    pub const fn length(self) -> Length {
        self.0
    }
    #[inline]
    pub fn as_mm_f64(self) -> f64 {
        self.0.as_mm_f64()
    }
    #[inline]
    pub fn to_inradius(self, sides: usize) -> Inradius {
        let n = sides.max(3) as f64;
        Length::from_mm_f64(self.as_mm_f64() * (std::f64::consts::PI / n).cos()).inradius()
    }
    #[inline]
    pub fn to_edge_length(self, sides: usize) -> EdgeLength {
        let n = sides.max(3) as f64;
        Length::from_mm_f64(2.0 * self.as_mm_f64() * (std::f64::consts::PI / n).sin()).edge_length()
    }
}

/// Center-to-face or center-to-edge midpoint apothem (`ir` in BOSL2) for polygons and polyhedra.
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct Inradius(pub Length);

impl Inradius {
    #[inline]
    pub const fn length(self) -> Length {
        self.0
    }
    #[inline]
    pub fn as_mm_f64(self) -> f64 {
        self.0.as_mm_f64()
    }
    #[inline]
    pub fn to_circumradius(self, sides: usize) -> Circumradius {
        let n = sides.max(3) as f64;
        Length::from_mm_f64(self.as_mm_f64() / (std::f64::consts::PI / n).cos()).circumradius()
    }
    #[inline]
    pub fn to_edge_length(self, sides: usize) -> EdgeLength {
        let n = sides.max(3) as f64;
        Length::from_mm_f64(2.0 * self.as_mm_f64() * (std::f64::consts::PI / n).tan()).edge_length()
    }
}

/// Center-to-edge midpoint radius (`mr` in BOSL2) for polyhedra.
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct Midradius(pub Length);

impl Midradius {
    #[inline]
    pub const fn length(self) -> Length {
        self.0
    }
    #[inline]
    pub fn as_mm_f64(self) -> f64 {
        self.0.as_mm_f64()
    }
}

/// Side / edge length (`side` in BOSL2) for regular polygons and polyhedra.
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct EdgeLength(pub Length);

impl EdgeLength {
    #[inline]
    pub const fn length(self) -> Length {
        self.0
    }
    #[inline]
    pub fn as_mm_f64(self) -> f64 {
        self.0.as_mm_f64()
    }
    #[inline]
    pub fn to_circumradius(self, sides: usize) -> Circumradius {
        let n = sides.max(3) as f64;
        Length::from_mm_f64(self.as_mm_f64() / (2.0 * (std::f64::consts::PI / n).sin()))
            .circumradius()
    }
    #[inline]
    pub fn to_inradius(self, sides: usize) -> Inradius {
        let n = sides.max(3) as f64;
        Length::from_mm_f64(self.as_mm_f64() / (2.0 * (std::f64::consts::PI / n).tan())).inradius()
    }
}

/// Whole number of FDM extrusion perimeters (`4.perimeters().to_length(&printer)`).
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct Perimeters(pub u32);

impl Perimeters {
    #[inline]
    pub fn to_length(self, printer: &crate::printer::Printer) -> Length {
        printer.wall_thickness(self.0 as usize)
    }
}

/// Whole number of FDM print layers (`2.layers().to_length(&printer)`).
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct LayerCount(pub u32);

impl LayerCount {
    #[inline]
    pub fn to_length(self, printer: &crate::printer::Printer) -> Length {
        Length(printer.layer_h.0.saturating_mul(self.0 as i64))
    }
}

/// Ergonomic extension trait for FDM perimeter and layer counts (`4.perimeters()`, `2.layers()`).
pub trait CountExt {
    fn perimeters(self) -> Perimeters;
    fn layers(self) -> LayerCount;
}

impl CountExt for u32 {
    #[inline]
    fn perimeters(self) -> Perimeters {
        Perimeters(self)
    }
    #[inline]
    fn layers(self) -> LayerCount {
        LayerCount(self)
    }
}

impl CountExt for usize {
    #[inline]
    fn perimeters(self) -> Perimeters {
        Perimeters(self as u32)
    }
    #[inline]
    fn layers(self) -> LayerCount {
        LayerCount(self as u32)
    }
}

impl CountExt for i32 {
    #[inline]
    fn perimeters(self) -> Perimeters {
        Perimeters(self.max(0) as u32)
    }
    #[inline]
    fn layers(self) -> LayerCount {
        LayerCount(self.max(0) as u32)
    }
}

impl fmt::Display for Length {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:.3} mm", self.as_mm_f64())
    }
}

impl Add for Length {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }
}

impl Sub for Length {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }
}

impl Neg for Length {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Self(self.0.saturating_neg())
    }
}

impl Mul<i64> for Length {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: i64) -> Self {
        Self(self.0.saturating_mul(rhs))
    }
}

impl Mul<Length> for i64 {
    type Output = Length;
    #[inline]
    fn mul(self, rhs: Length) -> Length {
        Length(self.saturating_mul(rhs.0))
    }
}

impl Mul<f64> for Length {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: f64) -> Self {
        Self::from_mm_f64(self.as_mm_f64() * rhs)
    }
}

impl Div<i64> for Length {
    type Output = Self;
    #[inline]
    fn div(self, rhs: i64) -> Self {
        Self(self.0 / rhs)
    }
}

impl Div<Length> for Length {
    type Output = f64;
    #[inline]
    fn div(self, rhs: Length) -> f64 {
        self.0 as f64 / rhs.0 as f64
    }
}

/// Angle stored as fixed-point integer millidegrees (`1.deg() == Angle(1_000)`).
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct Angle(pub i64);

impl Angle {
    pub const ZERO: Self = Self(0);

    #[inline]
    pub const fn from_deg(deg: i64) -> Self {
        Self(deg.saturating_mul(1_000))
    }

    #[inline]
    pub fn from_deg_f64(deg: f64) -> Self {
        Self((deg * 1_000.0).round() as i64)
    }

    #[inline]
    pub fn as_deg_f64(self) -> f64 {
        self.0 as f64 / 1_000.0
    }

    #[inline]
    pub fn as_rad_f64(self) -> f64 {
        self.as_deg_f64().to_radians()
    }
}

impl fmt::Display for Angle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:.2}°", self.as_deg_f64())
    }
}

impl Add for Angle {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }
}

impl Sub for Angle {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }
}

impl Neg for Angle {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Self(self.0.saturating_neg())
    }
}

/// Area in square millimeters.
#[derive(Clone, Copy, Debug, Default, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct Area(pub f64);

impl Area {
    #[inline]
    pub const fn as_mm2(self) -> f64 {
        self.0
    }
}

impl fmt::Display for Area {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:.2} mm²", self.0)
    }
}

/// Volume in cubic millimeters.
#[derive(Clone, Copy, Debug, Default, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct Volume(pub f64);

impl Volume {
    #[inline]
    pub const fn as_mm3(self) -> f64 {
        self.0
    }
}

impl fmt::Display for Volume {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:.2} mm³", self.0)
    }
}

/// Ergonomic unit extension methods for numeric literals.
pub trait UnitExt {
    fn mm(self) -> Length;
    fn um(self) -> Length;
    fn cm(self) -> Length;
    fn inches(self) -> Length;
    fn deg(self) -> Angle;
    fn mm2(self) -> Area;
    fn mm3(self) -> Volume;
}

impl UnitExt for i64 {
    #[inline]
    fn mm(self) -> Length {
        Length::from_mm(self)
    }
    #[inline]
    fn um(self) -> Length {
        Length::from_um(self)
    }
    #[inline]
    fn cm(self) -> Length {
        Length::from_mm(self.saturating_mul(10))
    }
    #[inline]
    fn inches(self) -> Length {
        Length::from_um(self.saturating_mul(25_400))
    }
    #[inline]
    fn deg(self) -> Angle {
        Angle::from_deg(self)
    }
    #[inline]
    fn mm2(self) -> Area {
        Area(self as f64)
    }
    #[inline]
    fn mm3(self) -> Volume {
        Volume(self as f64)
    }
}

impl UnitExt for i32 {
    #[inline]
    fn mm(self) -> Length {
        Length::from_mm(self as i64)
    }
    #[inline]
    fn um(self) -> Length {
        Length::from_um(self as i64)
    }
    #[inline]
    fn cm(self) -> Length {
        Length::from_mm((self as i64).saturating_mul(10))
    }
    #[inline]
    fn inches(self) -> Length {
        Length::from_um((self as i64).saturating_mul(25_400))
    }
    #[inline]
    fn deg(self) -> Angle {
        Angle::from_deg(self as i64)
    }
    #[inline]
    fn mm2(self) -> Area {
        Area(self as f64)
    }
    #[inline]
    fn mm3(self) -> Volume {
        Volume(self as f64)
    }
}

impl UnitExt for f64 {
    #[inline]
    fn mm(self) -> Length {
        Length::from_mm_f64(self)
    }
    #[inline]
    fn um(self) -> Length {
        Length(self.round() as i64)
    }
    #[inline]
    fn cm(self) -> Length {
        Length::from_mm_f64(self * 10.0)
    }
    #[inline]
    fn inches(self) -> Length {
        Length::from_mm_f64(self * 25.4)
    }
    #[inline]
    fn deg(self) -> Angle {
        Angle::from_deg_f64(self)
    }
    #[inline]
    fn mm2(self) -> Area {
        Area(self)
    }
    #[inline]
    fn mm3(self) -> Volume {
        Volume(self)
    }
}
