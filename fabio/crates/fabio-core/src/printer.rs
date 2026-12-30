//! Ambient fabrication target profiles (FDM printers).

use crate::units::{Angle, Length, UnitExt};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

/// FDM printer capability profile flowing implicitly via thread-local context.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Printer {
    pub name: String,
    pub nozzle: Length,
    pub layer_h: Length,
    pub max_overhang: Angle,
    pub min_wall: Length,
    pub max_bridge: Length,
    pub bed_size: [Length; 3],
    pub default_clearance: Length,
}

impl Printer {
    /// Returns the currently active ambient printer profile for this thread.
    pub fn current() -> Self {
        CURRENT_PRINTER.with(|c| c.borrow().clone())
    }

    /// Computes a stable hash of the printer parameters for pure-part caching.
    pub fn profile_hash(&self) -> u64 {
        let mut h = DefaultHasher::new();
        self.hash(&mut h);
        h.finish()
    }

    /// Returns the build volume extents `[x_mm, y_mm, z_mm]`.
    pub fn bed_size_mm(&self) -> [f64; 3] {
        [
            self.bed_size[0].as_mm_f64(),
            self.bed_size[1].as_mm_f64(),
            self.bed_size[2].as_mm_f64(),
        ]
    }

    /// Returns the exact wall thickness for `perimeters` extrusion lines, avoiding
    /// weak slicer gap-fill dead zones between whole perimeter multiples.
    pub fn wall_thickness(&self, perimeters: usize) -> Length {
        let n = perimeters.max(1) as f64;
        (self.nozzle.as_mm_f64() * n).mm()
    }

    /// Returns a diameter compensated for FDM inward extrusion shrinkage on small
    /// vertical holes (scaled by nozzle width relative to 0.4 mm).
    pub fn compensated_hole_dia(&self, nominal: Length) -> Length {
        let d = nominal.as_mm_f64();
        let scale = (self.nozzle.as_mm_f64() / 0.4).clamp(0.5, 2.0);
        let extra = if d <= 5.0 {
            0.25 * scale
        } else if d <= 12.0 {
            0.15 * scale
        } else {
            0.10 * scale
        };
        (d + extra).mm()
    }

    /// Returns a standard FDM bolt clearance hole diameter (`nominal + default_clearance + 0.15 mm`).
    pub fn clearance_hole_dia(&self, bolt_dia: Length) -> Length {
        (bolt_dia.as_mm_f64() + self.default_clearance.as_mm_f64() + 0.15).mm()
    }
}

impl Default for Printer {
    fn default() -> Self {
        fdm::default_04mm()
    }
}

thread_local! {
    static CURRENT_PRINTER: RefCell<Printer> = RefCell::new(fdm::default_04mm());
}

/// Runs `f` with `printer` set as the ambient target profile on this thread.
pub fn with_printer<R>(printer: Printer, f: impl FnOnce() -> R) -> R {
    struct PrinterGuard(Option<Printer>);
    impl Drop for PrinterGuard {
        fn drop(&mut self) {
            if let Some(prev) = self.0.take() {
                CURRENT_PRINTER.with(|c| c.replace(prev));
            }
        }
    }

    let prev = CURRENT_PRINTER.with(|c| c.replace(printer));
    let _guard = PrinterGuard(Some(prev));
    f()
}

/// Built-in FDM printer profiles.
pub mod fdm {
    use super::*;

    /// Standard 0.4 mm nozzle FDM profile (0.2 mm layer height, 250×250×250 mm bed).
    pub fn default_04mm() -> Printer {
        Printer {
            name: "fdm-0.4mm".to_string(),
            nozzle: 0.4.mm(),
            layer_h: 0.2.mm(),
            max_overhang: 45.deg(),
            min_wall: 0.8.mm(),
            max_bridge: 12.mm(),
            bed_size: [250.mm(), 250.mm(), 250.mm()],
            default_clearance: 0.25.mm(),
        }
    }

    /// Fine-detail 0.2 mm nozzle FDM profile (0.1 mm layer height).
    pub fn default_02mm() -> Printer {
        Printer {
            name: "fdm-0.2mm".to_string(),
            nozzle: 0.2.mm(),
            layer_h: 0.1.mm(),
            max_overhang: 45.deg(),
            min_wall: 0.4.mm(),
            max_bridge: 8.mm(),
            bed_size: [250.mm(), 250.mm(), 250.mm()],
            default_clearance: 0.15.mm(),
        }
    }

    /// Structural 0.6 mm nozzle FDM profile (0.3 mm layer height).
    pub fn default_06mm() -> Printer {
        Printer {
            name: "fdm-0.6mm".to_string(),
            nozzle: 0.6.mm(),
            layer_h: 0.3.mm(),
            max_overhang: 45.deg(),
            min_wall: 1.2.mm(),
            max_bridge: 15.mm(),
            bed_size: [250.mm(), 250.mm(), 250.mm()],
            default_clearance: 0.3.mm(),
        }
    }

    /// Looks up a built-in profile by name.
    pub fn by_name(name: &str) -> Option<Printer> {
        match name {
            "fdm-0.4mm" | "0.4" | "0.4mm" | "default" => Some(default_04mm()),
            "fdm-0.2mm" | "0.2" | "0.2mm" | "fine" => Some(default_02mm()),
            "fdm-0.6mm" | "0.6" | "0.6mm" | "draft" => Some(default_06mm()),
            _ => None,
        }
    }
}
