//! Asset Ingestion Showcase — demonstrates Fabio's pure-Rust `fabio-import` crate:
//! 1. **SVG + Custom TTF Fonts**: Multi-path SVG gear/compass emblem + two custom TrueType
//!    fonts (embossed Sans-Bold headline + debossed Serif-Bold subtitle) on a chamfered badge.
//! 2. **Binary STL + 3MF Remix**: Exports a `TruncatedIcosahedron` to binary STL & 3MF,
//!    ingests them back via `import_stl_file` / `import_3mf_file`, and Booleans a parametric
//!    mounting flange with M4 bolt holes + custom-font label directly onto the imported mesh.
//! 3. **Grayscale PNG Heightmap Relief**: Ingests a grayscale PNG via `import_heightmap_png_bytes`
//!    into a watertight topographic relief medallion framed with a custom-font plaque.
//!
//! All three models are verified watertight & single-shell via `fabio-verify`.

use fabio::export::{ValidationLevel, export_3mf, export_stl};
use fabio::polyhedra::{FaceDown, PolyhedronKind, polyhedron};
use fabio::prelude::*;
use fabio::render::{ViewKind, render_single};
use std::path::PathBuf;

const EMBLEM_SVG: &str = r##"
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100">
  <g transform="translate(50,50)">
    <!-- Outer 8-tooth gear ring with central cutout (evenodd) -->
    <path fill="#111" fill-rule="evenodd" d="
      M 0 -46 L 8 -46 L 11 -36 L 19 -33 L 28 -38 L 34 -32 L 29 -23 L 33 -15
      L 44 -12 L 44 -4 L 34 0 L 34 8 L 44 12 L 44 20 L 33 23 L 29 31
      L 34 40 L 28 46 L 19 41 L 11 44 L 8 54 L 0 54 L -3 44 L -11 41
      L -20 46 L -26 40 L -21 31 L -25 23 L -36 20 L -36 12 L -26 8 L -26 0
      L -36 -4 L -36 -12 L -25 -15 L -21 -23 L -26 -32 L -20 -38 L -11 -33 L -3 -36 Z
      M 4 -12 A 16 16 0 1 0 4 20 A 16 16 0 1 0 4 -12 Z
    "/>
    <!-- Inner 4-point compass star -->
    <path fill="#111" d="M 4 -8 L 8 0 L 16 4 L 8 8 L 4 16 L 0 8 L -8 4 L 0 0 Z"/>
  </g>
</svg>
"##;

fn load_fonts() -> (Font, Font) {
    let sans = Font::from_file("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf")
        .or_else(|_| Font::system_default())
        .expect("need a sans-serif TTF font");
    let serif = Font::from_file("/usr/share/fonts/truetype/dejavu/DejaVuSerif-Bold.ttf")
        .unwrap_or_else(|_| sans.clone());
    (sans, serif)
}

fn generate_demo_heightmap_png() -> Vec<u8> {
    let (w, h) = (72u32, 72u32);
    let mut pixels = vec![0u8; (w * h) as usize];
    for y in 0..h {
        let ny = (y as f64 / (h - 1) as f64) * 2.0 - 1.0;
        for x in 0..w {
            let nx = (x as f64 / (w - 1) as f64) * 2.0 - 1.0;
            let r = (nx * nx + ny * ny).sqrt();
            let theta = ny.atan2(nx);
            // Smooth concentric topographic ripples + 5-pointed star ridge
            let wave = 0.5 + 0.5 * (r * 13.0).cos() * (-r * 1.1).exp();
            let star = (0.5 + 0.5 * (5.0 * theta).cos()) * (1.0 - r).clamp(0.0, 1.0);
            let val = (0.55 * wave + 0.45 * star).clamp(0.0, 1.0);
            pixels[(y * w + x) as usize] = (val * 255.0).round() as u8;
        }
    }
    // Minimal uncompressed-or-compressed PNG via the `image` crate?
    // Build via fabio_import::import_heightmap_grid directly or encode a real PNG!
    // We encode a valid grayscale PNG right here using a tiny CRC32/zlib-stored PNG encoder
    // so `import_heightmap_png_bytes` exercises the full PNG decoder path!
    encode_gray_png(w, h, &pixels)
}

fn encode_gray_png(w: u32, h: u32, pixels: &[u8]) -> Vec<u8> {
    fn crc32(data: &[u8]) -> u32 {
        let mut crc = 0xFFFF_FFFFu32;
        for &b in data {
            crc ^= b as u32;
            for _ in 0..8 {
                let mask = (crc & 1).wrapping_neg();
                crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
            }
        }
        !crc
    }
    fn push_chunk(out: &mut Vec<u8>, tag: &[u8; 4], data: &[u8]) {
        out.extend_from_slice(&(data.len() as u32).to_be_bytes());
        out.extend_from_slice(tag);
        out.extend_from_slice(data);
        let mut crc_buf = Vec::with_capacity(4 + data.len());
        crc_buf.extend_from_slice(tag);
        crc_buf.extend_from_slice(data);
        out.extend_from_slice(&crc32(&crc_buf).to_be_bytes());
    }

    let mut out = vec![137, 80, 78, 71, 13, 10, 26, 10];
    let mut ihdr = Vec::with_capacity(13);
    ihdr.extend_from_slice(&w.to_be_bytes());
    ihdr.extend_from_slice(&h.to_be_bytes());
    ihdr.extend_from_slice(&[8, 0, 0, 0, 0]); // 8-bit grayscale
    push_chunk(&mut out, b"IHDR", &ihdr);

    // Raw scanlines with filter byte 0, wrapped in stored zlib blocks.
    let mut raw = Vec::with_capacity((w as usize + 1) * h as usize);
    for y in 0..h as usize {
        raw.push(0);
        raw.extend_from_slice(&pixels[y * w as usize..(y + 1) * w as usize]);
    }
    let mut zlib = vec![0x78, 0x01];
    let mut adler_s1 = 1u32;
    let mut adler_s2 = 0u32;
    for &b in &raw {
        adler_s1 = (adler_s1 + b as u32) % 65521;
        adler_s2 = (adler_s2 + adler_s1) % 65521;
    }
    let chunks: Vec<&[u8]> = raw.chunks(65535).collect();
    for (idx, ch) in chunks.iter().enumerate() {
        let is_last = if idx + 1 == chunks.len() { 1u8 } else { 0u8 };
        zlib.push(is_last);
        let len = ch.len() as u16;
        zlib.extend_from_slice(&len.to_le_bytes());
        zlib.extend_from_slice(&(!len).to_le_bytes());
        zlib.extend_from_slice(ch);
    }
    zlib.extend_from_slice(&((adler_s2 << 16) | adler_s1).to_be_bytes());
    push_chunk(&mut out, b"IDAT", &zlib);
    push_chunk(&mut out, b"IEND", &[]);
    out
}

fn main() {
    let printer = fdm::default_04mm();
    let (sans, serif) = load_fonts();
    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    let tmp_dir = std::env::temp_dir().join("fabio_asset_ingestion");
    std::fs::create_dir_all(&tmp_dir).expect("create temp dir");

    // Pre-export a real binary STL and 3MF of a Truncated Icosahedron to test mesh ingestion!
    let stl_path = tmp_dir.join("soccer_ball.stl");
    let tmf_path = tmp_dir.join("soccer_ball.3mf");
    let seed_out = BuildOutput::eval(vec![], || {
        let ball = polyhedron(
            PolyhedronKind::TruncatedIcosahedron,
            18.mm().circumradius(),
            FaceDown::Sides(6),
        )
        .solid()
        .align(Align::Bottom, Bed::z0())
        .named("truncated_icosahedron");
        BuildOutput::from_plate(Plate::new().place(ball, OnBed))
    });
    export_stl(&seed_out.plate, &stl_path).expect("export seed binary STL");
    export_3mf(&seed_out.plate, &tmf_path, ValidationLevel::Strict).expect("export seed 3MF");

    let heightmap_png = generate_demo_heightmap_png();

    // -----------------------------------------------------------------------
    // Build all 3 models, verify with fabio-verify, and render individual + combined plates!
    // -----------------------------------------------------------------------
    let badge_out = BuildOutput::eval(vec![], || {
        // 1. Custom-Font + SVG Parametric Badge
        let plate_sec = rounded_rect_section(82.mm(), 34.mm(), 6.mm(), 16);
        let base = elephants_foot_extrude(&plate_sec, 4.0.mm(), 0.35.mm()).named("badge_base");
        let rim_outer = rounded_rect_section(82.mm(), 34.mm(), 6.mm(), 16);
        let rim_inner = rounded_rect_section(77.mm(), 29.mm(), 4.mm(), 16);
        let rim = extrude(&section_difference(&rim_outer, &[rim_inner]), 1.6.mm())
            .translate(0.mm(), 0.mm(), 3.6.mm())
            .named("badge_rim");

        let svg = import_svg_str(EMBLEM_SVG, &SvgOptions::fit_width(22.mm())).expect("SVG");
        let emblem = svg
            .extrude(1.8.mm())
            .translate((-24).mm(), 0.mm(), 3.6.mm())
            .named("svg_gear_emblem");

        let headline = text_solid(
            &sans,
            "FABIO",
            1.8.mm(),
            &TextOptions {
                size: 13.mm(),
                h_align: TextAlign::Left,
                v_align: TextVAlign::Middle,
                bold_offset: 0.12.mm(),
                ..TextOptions::default()
            },
        )
        .expect("sans headline")
        .translate((-8).mm(), 4.5.mm(), 3.6.mm())
        .named("headline_text");

        let subtitle = text_void(
            &serif,
            "RUST CAD",
            1.0.mm(),
            &TextOptions {
                size: 6.5.mm(),
                h_align: TextAlign::Left,
                v_align: TextVAlign::Middle,
                ..TextOptions::default()
            },
        )
        .expect("serif subtitle")
        .translate((-7.5).mm(), (-6.5).mm(), 3.2.mm())
        .named("subtitle_engraving");

        let lanyard_hole = hole(2.6.mm().rad(), 8.mm())
            .translate((-35.5).mm(), 11.5.mm(), 2.mm())
            .named("lanyard_hole");

        let badge = Solid::union_all(&[base, rim, emblem, headline])
            .subtract_all(&[subtitle, lanyard_hole])
            .align(Align::Bottom, Bed::z0())
            .named("svg_font_badge");

        check!(
            badge,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                fits_bed()
            ]
        );
        BuildOutput::from_plate(Plate::new().place(badge, OnBed))
    });
    let badge_rep = verify_build(&badge_out, &printer);
    assert!(
        badge_rep.passed,
        "badge checks failed: {:?}",
        badge_rep.outcomes
    );
    render_single(
        &badge_out,
        None,
        ViewKind::Iso,
        None,
        960,
        docs_dir.join("asset_ingestion_badge.png"),
    )
    .expect("badge render");

    let remix_out = BuildOutput::eval(vec![], || {
        // 2. Binary STL + 3MF Remix Mounting Adapter
        let imported_stl = import_stl_file(
            &stl_path,
            &MeshImportOptions {
                scale: 1.0,
                center_xy: true,
                seat_on_bed: true,
                name: Some("imported_soccer_stl".to_string()),
                ..MeshImportOptions::default()
            },
        )
        .expect("import binary STL");

        // Verify 3MF round-trip matches STL volume cleanly!
        let imported_3mf = import_3mf_file(
            &tmf_path,
            &MeshImportOptions {
                center_xy: true,
                seat_on_bed: true,
                ..MeshImportOptions::default()
            },
        )
        .expect("import 3MF");
        let vol_diff =
            (imported_stl.solid.volume().as_mm3() - imported_3mf.solid.volume().as_mm3()).abs();
        assert!(vol_diff < 5.0, "STL vs 3MF volume mismatch: {vol_diff}");

        let flange = elephants_foot_extrude(
            &rounded_rect_section(58.mm(), 38.mm(), 5.mm(), 16),
            5.0.mm(),
            0.35.mm(),
        )
        .named("remix_flange");
        let collar = cylinder_tapered(16.mm().rad(), 13.mm().rad(), 8.mm(), 32)
            .align(Align::Bottom, 4.mm())
            .named("pedestal_collar");
        let ball = imported_stl.solid.translate(0.mm(), 0.mm(), 7.5.mm());

        let label = text_solid(
            &sans,
            "STL",
            1.4.mm(),
            &TextOptions {
                size: 7.5.mm(),
                bold_offset: 0.1.mm(),
                ..TextOptions::default()
            },
        )
        .expect("stl label")
        .translate(0.mm(), (-14.5).mm(), 4.6.mm());

        let mut bolt_holes = Vec::new();
        for sx in [-22.0, 22.0] {
            for sy in [-12.0, 12.0] {
                bolt_holes.push(hole(2.2.mm().rad(), 10.mm()).translate(
                    sx.mm(),
                    sy.mm(),
                    2.5.mm(),
                ));
            }
        }
        let remix = Solid::union_all(&[flange, collar, ball, label])
            .subtract_all(&bolt_holes)
            .align(Align::Bottom, Bed::z0())
            .named("stl_remix_trophy");

        check!(
            remix,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                tip_stability(2.mm()),
                fits_bed()
            ]
        );
        BuildOutput::from_plate(Plate::new().place(remix, OnBed))
    });
    let remix_rep = verify_build(&remix_out, &printer);
    assert!(
        remix_rep.passed,
        "remix checks failed: {:?}",
        remix_rep.outcomes
    );
    render_single(
        &remix_out,
        None,
        ViewKind::Iso,
        None,
        960,
        docs_dir.join("asset_ingestion_stl_remix.png"),
    )
    .expect("remix render");

    let heightmap_out = BuildOutput::eval(vec![], || {
        // 3. Grayscale PNG Heightmap Relief Medallion + Custom-Font Plaque
        let hm = import_heightmap_png_bytes(
            &heightmap_png,
            &HeightmapOptions {
                width: 44.mm(),
                base_thickness: 2.0.mm(),
                relief_height: 3.2.mm(),
                invert: false,
                max_grid_res: 64,
                center_xy: true,
            },
        )
        .expect("import PNG heightmap");

        let frame_outer = rounded_rect_section(54.mm(), 62.mm(), 5.mm(), 16);
        let frame_base =
            elephants_foot_extrude(&frame_outer, 2.4.mm(), 0.35.mm()).named("medallion_back");
        let bezel_outer = rounded_rect_section(54.mm(), 62.mm(), 5.mm(), 16);
        let bezel_inner = rounded_rect_section(44.mm(), 44.mm(), 2.mm(), 12);
        let bezel = extrude(
            &section_difference(
                &bezel_outer,
                &[translate_section(&bezel_inner, 0.mm(), 4.mm())],
            ),
            5.2.mm(),
        )
        .named("medallion_bezel");

        let relief = hm.solid.translate(0.mm(), 4.mm(), 0.4.mm());
        let caption = text_solid(
            &sans,
            "HEIGHTMAP",
            1.4.mm(),
            &TextOptions {
                size: 5.5.mm(),
                bold_offset: 0.08.mm(),
                ..TextOptions::default()
            },
        )
        .expect("caption")
        .translate(0.mm(), (-24.0).mm(), 4.8.mm());

        let medallion = Solid::union_all(&[frame_base, bezel, relief, caption])
            .align(Align::Bottom, Bed::z0())
            .named("heightmap_medallion");

        check!(
            medallion,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                fits_bed()
            ]
        );
        BuildOutput::from_plate(Plate::new().place(medallion, OnBed))
    });
    let hm_rep = verify_build(&heightmap_out, &printer);
    assert!(
        hm_rep.passed,
        "heightmap checks failed: {:?}",
        hm_rep.outcomes
    );
    render_single(
        &heightmap_out,
        None,
        ViewKind::Iso,
        None,
        960,
        docs_dir.join("asset_ingestion_heightmap.png"),
    )
    .expect("heightmap render");

    println!(
        "asset_ingestion: ALL 3 models verified watertight & single-shell (badge={}, remix={}, heightmap={})",
        badge_rep.passed, remix_rep.passed, hm_rep.passed
    );
}
