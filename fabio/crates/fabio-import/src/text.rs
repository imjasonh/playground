//! Custom-font TrueType / OpenType text ingestion via `ttf-parser`.
//!
//! Supports `.ttf`, `.otf`, and `.ttc` fonts loaded from disk or embedded bytes, with kerning,
//! multi-line layout, alignment, letter spacing, and optional 2D stroke thickening (`bold_offset`)
//! to guarantee FDM `min_wall` printability.

use crate::{ImportError, contours_to_cross_section, flatten_cubic, flatten_quad};
use fabio_core::{
    CrossSection, Length, Solid, UnitExt, Void, extrude, extrude_void, section_offset,
    section_union,
};
use manifold_rust::linalg::Vec2;
use std::path::Path;
use ttf_parser::{Face, OutlineBuilder};

/// Loaded TrueType / OpenType font data (owned, cloneable, safe for `include_bytes!`).
#[derive(Clone)]
pub struct Font {
    data: Vec<u8>,
    face_index: u32,
}

impl Font {
    /// Loads a `.ttf` / `.otf` / `.ttc` font from raw bytes (validates header immediately).
    pub fn from_bytes(data: Vec<u8>) -> Result<Self, ImportError> {
        Self::from_bytes_with_index(data, 0)
    }

    /// Loads face `face_index` from a `.ttc` font collection.
    pub fn from_bytes_with_index(data: Vec<u8>, face_index: u32) -> Result<Self, ImportError> {
        Face::parse(&data, face_index)
            .map_err(|e| ImportError::Font(format!("invalid font data: {e}")))?;
        Ok(Self { data, face_index })
    }

    /// Loads a custom `.ttf` / `.otf` / `.ttc` font from disk.
    pub fn from_file(path: impl AsRef<Path>) -> Result<Self, ImportError> {
        let path = path.as_ref();
        let data = std::fs::read(path).map_err(|source| ImportError::Io {
            path: path.display().to_string(),
            source,
        })?;
        Self::from_bytes(data)
    }

    /// Discovers a clean bold sans-serif system font (Linux/macOS/Windows) for quick prototypes.
    pub fn system_default() -> Result<Self, ImportError> {
        const CANDIDATES: &[&str] = &[
            // Linux (Debian/Ubuntu/Fedora/Arch)
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
            "/usr/share/fonts/truetype/freefont/FreeSansBold.ttf",
            "/usr/share/fonts/truetype/noto/NotoSans-Bold.ttf",
            "/usr/share/fonts/TTF/DejaVuSans-Bold.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            // macOS
            "/System/Library/Fonts/Supplemental/Arial Bold.ttf",
            "/System/Library/Fonts/Supplemental/Arial.ttf",
            "/System/Library/Fonts/Helvetica.ttc",
            "/System/Library/Fonts/SFNS.ttf",
            // Windows
            "C:\\Windows\\Fonts\\arialbd.ttf",
            "C:\\Windows\\Fonts\\segoeuib.ttf",
            "C:\\Windows\\Fonts\\arial.ttf",
        ];
        for cand in CANDIDATES {
            if Path::new(cand).exists()
                && let Ok(f) = Self::from_file(cand)
            {
                return Ok(f);
            }
        }
        Err(ImportError::Font(
            "no default system font found; load a custom font with Font::from_file() or Font::from_bytes()"
                .to_string(),
        ))
    }

    fn face(&self) -> Result<Face<'_>, ImportError> {
        Face::parse(&self.data, self.face_index)
            .map_err(|e| ImportError::Font(format!("failed to parse font face: {e}")))
    }
}

/// Horizontal text alignment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextAlign {
    Left,
    Center,
    Right,
}

/// Vertical text block alignment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextVAlign {
    Baseline,
    Middle,
    Top,
    Bottom,
}

/// Layout and FDM-printability options for [`text_section`] / [`text_solid`] / [`text_void`].
#[derive(Clone, Debug)]
pub struct TextOptions {
    /// Em-height (cap/font size) in millimeters (default `10.mm()`).
    pub size: Length,
    /// Horizontal alignment of each line (default `TextAlign::Center`).
    pub h_align: TextAlign,
    /// Vertical alignment of the text block (default `TextVAlign::Middle`).
    pub v_align: TextVAlign,
    /// Extra tracking between characters (default `0.mm()`).
    pub letter_spacing: Length,
    /// Line-height multiplier for multi-line `\n` text (default `1.25`).
    pub line_spacing: f64,
    /// Optional 2D morphological offset to thicken thin strokes for FDM `min_wall` (default `0.mm()`).
    pub bold_offset: Length,
    /// Bezier curve flattening chord tolerance in mm (default `0.04 mm`).
    pub tolerance_mm: f64,
}

impl Default for TextOptions {
    fn default() -> Self {
        Self {
            size: 10.mm(),
            h_align: TextAlign::Center,
            v_align: TextVAlign::Middle,
            letter_spacing: 0.mm(),
            line_spacing: 1.25,
            bold_offset: 0.mm(),
            tolerance_mm: 0.04,
        }
    }
}

impl TextOptions {
    pub fn size(size: Length) -> Self {
        Self {
            size,
            ..Self::default()
        }
    }
}

/// Converts `text` rendered in `font` into a watertight 2D [`CrossSection`].
pub fn text_section(
    font: &Font,
    text: &str,
    opts: &TextOptions,
) -> Result<CrossSection, ImportError> {
    let face = font.face()?;
    let units_per_em = face.units_per_em() as f64;
    if units_per_em <= 0.0 {
        return Err(ImportError::Font("font has zero units_per_em".to_string()));
    }
    let scale = opts.size.as_mm_f64() / units_per_em;
    let letter_sp = opts.letter_spacing.as_mm_f64();
    let line_h = opts.size.as_mm_f64() * opts.line_spacing;
    let tol_fu = (opts.tolerance_mm / scale.max(1e-6)).clamp(0.5, 50.0);

    let lines: Vec<&str> = text.lines().collect();
    if lines.is_empty() {
        return Err(ImportError::Font("empty text string".to_string()));
    }

    // Measure each line's advance width and collect positioned glyph contours.
    let mut glyph_sections: Vec<CrossSection> = Vec::new();
    let mut min_y = f64::INFINITY;
    let mut max_y = f64::NEG_INFINITY;

    for (line_idx, line) in lines.iter().enumerate() {
        let mut advances: Vec<(ttf_parser::GlyphId, f64)> = Vec::new();
        let mut cursor_x = 0.0;
        let mut prev_gid: Option<ttf_parser::GlyphId> = None;

        for ch in line.chars() {
            let gid = face
                .glyph_index(ch)
                .or_else(|| face.glyph_index(' '))
                .ok_or_else(|| ImportError::Font(format!("missing glyph for '{ch}'")))?;

            if let Some(pg) = prev_gid
                && let Some(kern) = kern_pair(&face, pg, gid)
            {
                cursor_x += kern as f64 * scale;
            }
            advances.push((gid, cursor_x));
            let adv = face.glyph_hor_advance(gid).unwrap_or(0) as f64 * scale;
            cursor_x += adv + letter_sp;
            prev_gid = Some(gid);
        }
        let line_w = (cursor_x - letter_sp).max(0.0);
        let x_offset = match opts.h_align {
            TextAlign::Left => 0.0,
            TextAlign::Center => -0.5 * line_w,
            TextAlign::Right => -line_w,
        };
        let baseline_y = -(line_idx as f64) * line_h;

        for (gid, gx) in advances {
            let mut builder = GlyphFlattener::new(tol_fu);
            if face.outline_glyph(gid, &mut builder).is_none() {
                continue;
            }
            let polys: Vec<Vec<[f64; 2]>> = builder
                .contours
                .into_iter()
                .filter(|c| c.len() >= 3)
                .map(|c| {
                    c.into_iter()
                        .map(|[x, y]| {
                            let mx = x * scale + gx + x_offset;
                            let my = y * scale + baseline_y;
                            min_y = min_y.min(my);
                            max_y = max_y.max(my);
                            [mx, my]
                        })
                        .collect()
                })
                .collect();
            let cs = contours_to_cross_section(polys, false);
            if !cs.is_empty() {
                glyph_sections.push(cs);
            }
        }
    }

    if glyph_sections.is_empty() || !min_y.is_finite() {
        return Err(ImportError::Font(format!(
            "text '{text}' produced no drawable glyph outlines"
        )));
    }

    let mut combined = section_union(&glyph_sections);
    let y_shift = match opts.v_align {
        TextVAlign::Baseline => 0.0,
        TextVAlign::Middle => -0.5 * (min_y + max_y),
        TextVAlign::Top => -max_y,
        TextVAlign::Bottom => -min_y,
    };
    if y_shift.abs() > 1e-9 {
        combined = combined.translate(Vec2::new(0.0, y_shift));
    }

    if opts.bold_offset.um() != 0 {
        combined = section_offset(&combined, opts.bold_offset);
    }

    Ok(combined)
}

/// Extrudes custom-font text into a positive 3D [`Solid`] of thickness `height`.
#[track_caller]
pub fn text_solid(
    font: &Font,
    text: &str,
    height: Length,
    opts: &TextOptions,
) -> Result<Solid, ImportError> {
    let sec = text_section(font, text, opts)?;
    Ok(extrude(&sec, height))
}

/// Extrudes custom-font text into a negative 3D [`Void`] cutout of depth `depth` (for engraving/debossing).
#[track_caller]
pub fn text_void(
    font: &Font,
    text: &str,
    depth: Length,
    opts: &TextOptions,
) -> Result<Void, ImportError> {
    let sec = text_section(font, text, opts)?;
    Ok(extrude_void(&sec, depth))
}

fn kern_pair(
    face: &Face<'_>,
    left: ttf_parser::GlyphId,
    right: ttf_parser::GlyphId,
) -> Option<i16> {
    let kern = face.tables().kern?;
    for sub in kern.subtables {
        if sub.horizontal
            && !sub.variable
            && let Some(k) = sub.glyphs_kerning(left, right)
        {
            return Some(k);
        }
    }
    None
}

struct GlyphFlattener {
    tol: f64,
    contours: Vec<Vec<[f64; 2]>>,
    cur: Vec<[f64; 2]>,
    pen: [f64; 2],
}

impl GlyphFlattener {
    fn new(tol: f64) -> Self {
        Self {
            tol,
            contours: Vec::new(),
            cur: Vec::new(),
            pen: [0.0, 0.0],
        }
    }
}

impl OutlineBuilder for GlyphFlattener {
    fn move_to(&mut self, x: f32, y: f32) {
        if self.cur.len() >= 3 {
            self.contours.push(std::mem::take(&mut self.cur));
        } else {
            self.cur.clear();
        }
        let p = [x as f64, y as f64];
        self.pen = p;
        self.cur.push(p);
    }

    fn line_to(&mut self, x: f32, y: f32) {
        let p = [x as f64, y as f64];
        self.cur.push(p);
        self.pen = p;
    }

    fn quad_to(&mut self, x1: f32, y1: f32, x: f32, y: f32) {
        let p1 = [x1 as f64, y1 as f64];
        let p2 = [x as f64, y as f64];
        flatten_quad(self.pen, p1, p2, self.tol, 0, &mut self.cur);
        self.pen = p2;
    }

    fn curve_to(&mut self, x1: f32, y1: f32, x2: f32, y2: f32, x: f32, y: f32) {
        let p1 = [x1 as f64, y1 as f64];
        let p2 = [x2 as f64, y2 as f64];
        let p3 = [x as f64, y as f64];
        flatten_cubic(self.pen, p1, p2, p3, self.tol, 0, &mut self.cur);
        self.pen = p3;
    }

    fn close(&mut self) {
        if self.cur.len() >= 3 {
            self.contours.push(std::mem::take(&mut self.cur));
        } else {
            self.cur.clear();
        }
    }
}
