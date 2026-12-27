//! Grayscale image heightmap / lithophane ingestion (`PNG` or 2D grid → watertight [`Solid`]).

use crate::ImportError;
use fabio_core::{Length, Shape, Solid, UnitExt};
use std::path::Path;

/// Options for converting a 2D grayscale image or height grid into a watertight 3D relief/lithophane.
#[derive(Clone, Debug)]
pub struct HeightmapOptions {
    /// Physical X width of the relief in mm (Y height preserves image aspect ratio).
    pub width: Length,
    /// Solid base floor thickness in mm (e.g. `0.8.mm()` for lithophanes, `2.0.mm()` for relief tiles).
    pub base_thickness: Length,
    /// Maximum relief extrusion height above `base_thickness` in mm (e.g. `2.4.mm()`).
    pub relief_height: Length,
    /// If true, dark pixels are tall and bright pixels are thin (standard backlit lithophane mode).
    pub invert: bool,
    /// Maximum grid sample resolution along the longest axis (downsamples large photos cleanly).
    pub max_grid_res: usize,
    /// Center the generated relief on XY `(0, 0)` with bottom on `Z = 0` (default `true`).
    pub center_xy: bool,
}

impl Default for HeightmapOptions {
    fn default() -> Self {
        Self {
            width: 50.mm(),
            base_thickness: 1.6.mm(),
            relief_height: 2.4.mm(),
            invert: false,
            max_grid_res: 96,
            center_xy: true,
        }
    }
}

/// Result of ingesting a grayscale heightmap or lithophane into a watertight [`Solid`].
#[derive(Clone, Debug)]
pub struct ImportedHeightmap {
    pub solid: Solid,
    pub grid_size: [usize; 2],
    pub size_mm: [f64; 3],
}

/// Ingests a PNG image from bytes into a watertight relief/lithophane [`Solid`].
#[track_caller]
pub fn import_heightmap_png_bytes(
    bytes: &[u8],
    opts: &HeightmapOptions,
) -> Result<ImportedHeightmap, ImportError> {
    let img = image::load_from_memory(bytes)
        .map_err(|e| ImportError::Heightmap(format!("PNG decode failed: {e}")))?
        .to_luma8();
    let (w, h) = img.dimensions();
    if w < 2 || h < 2 {
        return Err(ImportError::Heightmap(
            "heightmap image must be at least 2x2 pixels".to_string(),
        ));
    }
    let max_dim = w.max(h) as usize;
    let target = opts.max_grid_res.max(2);
    let (nx, ny) = if max_dim > target {
        let s = target as f64 / max_dim as f64;
        (
            ((w as f64 * s).round() as usize).max(2),
            ((h as f64 * s).round() as usize).max(2),
        )
    } else {
        (w as usize, h as usize)
    };

    let mut heights = vec![0.0_f64; nx * ny];
    for iy in 0..ny {
        let py = ((iy as f64 / (ny - 1) as f64) * (h - 1) as f64).round() as u32;
        for ix in 0..nx {
            let px = ((ix as f64 / (nx - 1) as f64) * (w - 1) as f64).round() as u32;
            let luma = img.get_pixel(px, py).0[0] as f64 / 255.0;
            heights[iy * nx + ix] = if opts.invert { 1.0 - luma } else { luma };
        }
    }
    import_heightmap_grid(nx, ny, &heights, opts)
}

/// Ingests a PNG image file from disk into a watertight relief/lithophane [`Solid`].
#[track_caller]
pub fn import_heightmap_file(
    path: impl AsRef<Path>,
    opts: &HeightmapOptions,
) -> Result<ImportedHeightmap, ImportError> {
    let path = path.as_ref();
    let bytes = std::fs::read(path).map_err(|source| ImportError::Io {
        path: path.display().to_string(),
        source,
    })?;
    import_heightmap_png_bytes(&bytes, opts)
}

/// Builds a closed, watertight relief/lithophane [`Solid`] from a row-major `[0.0, 1.0]` height grid.
///
/// Row `0` maps to `+Y` (top of image) and row `ny - 1` maps to `-Y` (bottom of image).
#[track_caller]
pub fn import_heightmap_grid(
    nx: usize,
    ny: usize,
    normalized_heights: &[f64],
    opts: &HeightmapOptions,
) -> Result<ImportedHeightmap, ImportError> {
    if nx < 2 || ny < 2 || normalized_heights.len() != nx * ny {
        return Err(ImportError::Heightmap(format!(
            "invalid heightmap grid {nx}x{ny} (len={})",
            normalized_heights.len()
        )));
    }
    let width_mm = opts.width.as_mm_f64().max(1.0);
    let height_mm = width_mm * ((ny - 1) as f64 / (nx - 1) as f64);
    let base_mm = opts.base_thickness.as_mm_f64().max(0.2);
    let relief_mm = opts.relief_height.as_mm_f64().max(0.0);

    let x0 = if opts.center_xy { -0.5 * width_mm } else { 0.0 };
    let y0 = if opts.center_xy {
        -0.5 * height_mm
    } else {
        0.0
    };

    // Top surface vertices [0 .. nx*ny), bottom surface vertices [nx*ny .. 2*nx*ny).
    let n = nx * ny;
    let mut verts: Vec<[f64; 3]> = Vec::with_capacity(2 * n);
    for iy in 0..ny {
        let y = y0 + height_mm * (1.0 - iy as f64 / (ny - 1) as f64);
        for ix in 0..nx {
            let x = x0 + width_mm * (ix as f64 / (nx - 1) as f64);
            let h = normalized_heights[iy * nx + ix].clamp(0.0, 1.0);
            verts.push([x, y, base_mm + relief_mm * h]);
        }
    }
    for iy in 0..ny {
        let y = y0 + height_mm * (1.0 - iy as f64 / (ny - 1) as f64);
        for ix in 0..nx {
            let x = x0 + width_mm * (ix as f64 / (nx - 1) as f64);
            verts.push([x, y, 0.0]);
        }
    }

    let top = |ix: usize, iy: usize| -> u32 { (iy * nx + ix) as u32 };
    let bot = |ix: usize, iy: usize| -> u32 { (n + iy * nx + ix) as u32 };

    let mut tris: Vec<[u32; 3]> = Vec::with_capacity((nx - 1) * (ny - 1) * 4 + (nx + ny) * 4);

    // Top (+Z outward CCW: since iy increases downward in Y, (ix,iy)->(ix,iy+1)->(ix+1,iy+1) is CCW from +Z)
    for iy in 0..(ny - 1) {
        for ix in 0..(nx - 1) {
            let t00 = top(ix, iy);
            let t10 = top(ix + 1, iy);
            let t01 = top(ix, iy + 1);
            let t11 = top(ix + 1, iy + 1);
            tris.push([t00, t01, t11]);
            tris.push([t00, t11, t10]);

            // Bottom (-Z outward CCW: opposite winding)
            let b00 = bot(ix, iy);
            let b10 = bot(ix + 1, iy);
            let b01 = bot(ix, iy + 1);
            let b11 = bot(ix + 1, iy + 1);
            tris.push([b00, b11, b01]);
            tris.push([b00, b10, b11]);
        }
    }

    // 4 boundary skirts (outward CCW)
    // Top edge (iy = 0, normal +Y)
    for ix in 0..(nx - 1) {
        tris.push([top(ix, 0), top(ix + 1, 0), bot(ix + 1, 0)]);
        tris.push([top(ix, 0), bot(ix + 1, 0), bot(ix, 0)]);
    }
    // Bottom edge (iy = ny - 1, normal -Y)
    let by = ny - 1;
    for ix in 0..(nx - 1) {
        tris.push([top(ix, by), bot(ix + 1, by), top(ix + 1, by)]);
        tris.push([top(ix, by), bot(ix, by), bot(ix + 1, by)]);
    }
    // Left edge (ix = 0, normal -X)
    for iy in 0..(ny - 1) {
        tris.push([top(0, iy), bot(0, iy + 1), top(0, iy + 1)]);
        tris.push([top(0, iy), bot(0, iy), bot(0, iy + 1)]);
    }
    // Right edge (ix = nx - 1, normal +X)
    let rx = nx - 1;
    for iy in 0..(ny - 1) {
        tris.push([top(rx, iy), top(rx, iy + 1), bot(rx, iy + 1)]);
        tris.push([top(rx, iy), bot(rx, iy + 1), bot(rx, iy)]);
    }

    let solid = Solid::from_mesh(&verts, &tris)
        .map_err(ImportError::Heightmap)?
        .named("imported_heightmap");

    Ok(ImportedHeightmap {
        solid,
        grid_size: [nx, ny],
        size_mm: [width_mm, height_mm, base_mm + relief_mm],
    })
}
