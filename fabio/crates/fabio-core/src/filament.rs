//! Multi-color filament slots ([`Filament`]) and single-extruder layer color
//! swaps ([`ColorChange`]) for AMS/MMU 3MF export, per-filament STL bundles,
//! and true-color rendering in `fabio-render`.

use crate::printer::Printer;
use crate::units::{Length, UnitExt};
use serde::{Deserialize, Serialize};

/// A filament spool / AMS slot with name, sRGB color, and material type.
///
/// Slots are 1-indexed (`1..=16`) matching Bambu Studio, OrcaSlicer, and
/// PrusaSlicer `extruder` numbering.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Filament {
    /// 1-indexed AMS / MMU extruder slot (`1..=16`).
    pub slot: u8,
    /// Human-readable color/spool label (e.g. `"Forest Green"`, `"Metallic Gold"`).
    pub name: String,
    /// sRGB color `[R, G, B]` used in 3MF `<basematerials>`, `project_settings.config`,
    /// and true-color `fabio-render` previews.
    pub rgb: [u8; 3],
    /// Material family (e.g. `"PLA"`, `"PETG"`, `"TPU"`, `"ABS"`).
    pub material: String,
}

impl Filament {
    /// Creates a PLA filament for 1-indexed `slot` with `[r, g, b]` color.
    pub fn new(slot: u8, name: impl Into<String>, rgb: [u8; 3]) -> Self {
        Self {
            slot,
            name: name.into(),
            rgb,
            material: "PLA".to_string(),
        }
    }

    /// Creates a PLA filament from a `#RRGGBB` (or `RRGGBB`) hex string.
    ///
    /// Panics if `hex` is not a valid 6-digit hex color.
    pub fn from_hex(slot: u8, name: impl Into<String>, hex: &str) -> Self {
        let s = hex.trim().strip_prefix('#').unwrap_or(hex.trim());
        assert_eq!(
            s.len(),
            6,
            "Filament::from_hex expects 6 hex digits (#RRGGBB), got '{hex}'"
        );
        let r = u8::from_str_radix(&s[0..2], 16).expect("valid red hex byte");
        let g = u8::from_str_radix(&s[2..4], 16).expect("valid green hex byte");
        let b = u8::from_str_radix(&s[4..6], 16).expect("valid blue hex byte");
        Self::new(slot, name, [r, g, b])
    }

    /// Overrides the filament material family (default `"PLA"`).
    pub fn with_material(mut self, material: impl Into<String>) -> Self {
        self.material = material.into();
        self
    }

    /// Returns uppercase `#RRGGBB` hex color string (e.g. `"#D4AF37"`).
    pub fn hex(&self) -> String {
        format!("#{:02X}{:02X}{:02X}", self.rgb[0], self.rgb[1], self.rgb[2])
    }

    /// Returns a filesystem-safe lowercase ASCII slug for per-filament STL exports.
    pub fn file_slug(&self) -> String {
        let mut out = String::with_capacity(self.name.len());
        let mut prev_us = false;
        for ch in self.name.chars() {
            if ch.is_ascii_alphanumeric() {
                out.push(ch.to_ascii_lowercase());
                prev_us = false;
            } else if !prev_us && !out.is_empty() {
                out.push('_');
                prev_us = true;
            }
        }
        let trimmed = out.trim_end_matches('_');
        if trimmed.is_empty() {
            format!("slot{}", self.slot)
        } else {
            trimmed.to_string()
        }
    }
}

/// A single-extruder layer-height filament swap (`M600`, `type="1"` in
/// `Metadata/custom_gcode_per_print_z.xml`) for printers without an AMS/MMU.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ColorChange {
    /// Target Z height where the new filament begins printing.
    pub z: Length,
    /// Target filament spool to swap into.
    pub filament: Filament,
    /// Optional custom LCD prompt message.
    pub message: Option<String>,
}

impl ColorChange {
    /// Schedules a manual filament swap to `filament` at height `z`.
    pub fn at_z(z: Length, filament: Filament) -> Self {
        Self {
            z,
            filament,
            message: None,
        }
    }

    /// Sets a custom prompt message shown on the printer display during the swap.
    pub fn with_message(mut self, message: impl Into<String>) -> Self {
        self.message = Some(message.into());
        self
    }

    /// Layer-snapped print Z height (mm) for `printer.layer_h`.
    pub fn snapped_z(&self, printer: &Printer) -> Length {
        let lh = printer.layer_h.as_mm_f64().max(0.05);
        let layers = (self.z.as_mm_f64() / lh).round().max(1.0);
        (layers * lh).mm()
    }

    /// Prompt text emitted in `Metadata/custom_gcode_per_print_z.xml`.
    pub fn prompt(&self) -> String {
        self.message
            .clone()
            .unwrap_or_else(|| format!("Swap to {} ({})", self.filament.name, self.filament.hex()))
    }
}

/// Carves `inlay` out of `base` and clips `inlay` to `base`, returning
/// `(carved_base, clipped_inlay)` — two guaranteed non-overlapping solids that
/// print flush on the same surface in multi-color AMS/MMU slicers.
#[track_caller]
pub fn flush_inlay(
    base: crate::geometry::Solid,
    inlay: crate::geometry::Solid,
) -> (crate::geometry::Solid, crate::geometry::Solid) {
    let clipped = base.intersect(inlay);
    let carved = base.subtract(clipped.as_void());
    (carved, clipped)
}
