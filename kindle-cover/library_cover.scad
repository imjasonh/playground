// ============================================================================
// PARAMETRIC LIBRARY-BOUND E-READER COVER (PRINT-IN-PLACE, BAMBU A1 MINI FIT)
// ============================================================================
// Prints upright as a single print-in-place piece with two vertical cylindrical
// French-groove hinges, woven buckram relief, raised spine hubs, debossed
// typography, and an integrated compliant snap-in e-reader cradle.
//
// Designed to fit within the Bambu Lab A1 mini 180 x 180 x 180 mm build volume
// by standing upright in a stable V-open pose (default 60 deg between boards)
// with auto-clamped vertical board overhang so Z <= 179.2 mm.
//
// Coordinate convention (right-handed, Z up = bottom-to-top of book):
//   - Spine centered at X = 0, outer spine facing -Y.
//   - Boards extend along +Y when closed.
//   - Front cover on +X side (spine on LEFT when viewing closed front cover).
//   - Back cover + Kindle cradle on -X side (Kindle on RIGHT when reading open).
// ============================================================================

/* [Render & Pose] */
// "print"            = upright V-open pose ready to slice on Bambu A1 mini
// "assembled_closed" = closed book with reference Kindle inside
// "assembled_open"   = open book (150 deg) with reference Kindle inside
pose = "print"; // ["print", "assembled_closed", "assembled_open"]

// Total angle between front and back boards in "print" pose (deg)
// 60 deg gives a rock-solid ~155 x 135 mm V footprint on the A1 mini bed.
print_open_angle = 60; // [30:5:90]

// Show translucent reference e-reader in assembled poses
show_device_preview = true;

// "all"   = complete model (use OpenSCAD 2024+ --backend=manifold for fast export)
// "base"  = cover + spine + hinges + cradle without buckram weave
// "weave" = buckram relief panels only (for fast split export on OpenSCAD 2021.01)
part = "all"; // ["all", "base", "weave"]

/* [Device Preset] */
// Select a recent e-reader preset, or "custom" to use the custom dimensions below.
device_preset = "paperwhite_13"; // ["paperwhite_13": "Kindle Paperwhite 13th Gen / Colorsoft (2026)", "paperwhite_12": "Kindle Paperwhite 12th Gen / Colorsoft (2024)", "paperwhite_11": "Kindle Paperwhite 11th Gen (2021)", "kindle_2026": "Kindle Basic 13th Gen 6-inch (2026)", "kindle_2024": "Kindle Basic 11th Gen 6-inch (2022/2024)", "kobo_clara": "Kobo Clara BW / Colour (2024)", "custom": "Custom Dimensions"]

/* [Custom Device Dimensions (used when device_preset == "custom")] */
custom_w = 126.8;         // Width (mm)
custom_h = 174.7;         // Height (mm)
custom_t = 6.8;           // Thickness (mm)
custom_corner_r = 8.5;    // Corner radius (mm)
// "side_right" = upper-right edge (2026 Kindles), "bottom" = bottom edge (2021-2024 Kindles), "none" = back/other
custom_pwr_pos = "side_right"; // ["side_right", "bottom", "none"]
custom_pwr_offset = 34.0; // Distance from top (side_right) or from bottom center +Y (bottom)
custom_usb_offset = 0.0;  // Bottom USB-C offset from horizontal center (mm)

/* [Printer Build Volume] */
// Clamp top/bottom board overhang so total height stays within max_build_z - 0.8 mm
constrain_build_z = true;
max_build_z = 180.0;      // Bambu A1 mini = 180 mm; A1/P1S/X1C = 256 mm

/* [Library Binding Proportions] */
board_t = 3.2;            // Rigid board thickness (mm)
board_overhang_h = 4.0;   // Fore-edge "square" overhang past cradle (mm)
board_overhang_v_target = 3.5; // Target top/bottom overhang (auto-clamped if constrain_build_z)
spine_crown = 2.4;        // Outward curvature crown of the rounded spine (mm)
spine_wall = 3.0;         // Spine shell thickness (mm)
hinge_segments = 11;      // Alternating vertical hinge knuckles (odd recommended)
hinge_clear_xy = 0.30;    // Print-in-place radial hinge clearance (mm)
hinge_clear_z = 0.35;     // Print-in-place vertical gap between knuckles (mm)

/* [Buckram Texture & Typography] */
// Disable weave for fast F5 draft previews; keep true for final STL export.
enable_weave = true;
weave_pitch = 2.0;        // Full weave period (mm); half-pitch 1.0 mm is crisp on 0.4 mm nozzle
weave_depth = 0.30;       // Relief depth of woven threads (mm)
border_margin = 5.5;      // Smooth perimeter frame around buckram panel (mm)

spine_title = "EX LIBRIS";
call_number_1 = "QA76";
call_number_2 = ".K56";
cover_title = "EX LIBRIS";
cover_subtitle = "LIBRARY EDITION";
font_name = "Liberation Sans:style=Bold";
deboss_depth = 0.55;      // Recessed lettering depth (mm)

/* [Cradle & Fit] */
fit_clear = 0.25;         // Per-side clearance around e-reader (mm)
cradle_wall = 2.0;        // Side wall thickness around e-reader (mm)
bezel_lip = 1.3;          // Front bezel grip overhang (mm)
usb_cutout_w = 16.0;      // Bottom USB-C opening width (mm)
pwr_cutout_w = 18.0;      // Power button cutout width/height (mm)

/* [Auto-Wake Magnet Pocket] */
enable_magnet_pocket = true;
magnet_d = 6.3;           // Diameter for 6 mm neodymium magnet (press/glue fit)
magnet_depth = 1.6;       // Depth for 1.5 mm thick magnet
magnet_x_from_fore = 14.0; // Distance inward from front board fore-edge (mm)
magnet_z_ratio = 0.36;    // Vertical position ratio from bottom (0..1)

/* [Quality] */
$fn = 36;

// ============================================================================
// PRESET TABLE: [w, h, t, corner_r, pwr_pos, pwr_offset, usb_offset]
// ============================================================================
function preset_spec(name) =
    name == "paperwhite_13" ? [126.8, 174.7, 6.8,  8.5, "side_right", 34.0, 0.0] :
    name == "paperwhite_12" ? [127.6, 176.7, 7.8,  9.0, "bottom",     22.0, 0.0] :
    name == "paperwhite_11" ? [124.6, 174.2, 8.1,  9.0, "bottom",     22.0, 0.0] :
    name == "kindle_2026"   ? [108.0, 152.8, 6.85, 8.0, "side_right", 30.0, 0.0] :
    name == "kindle_2024"   ? [108.6, 157.8, 8.0,  8.5, "bottom",     20.0, 0.0] :
    name == "kobo_clara"    ? [112.0, 160.0, 9.2,  9.0, "none",        0.0, 0.0] :
                              [custom_w, custom_h, custom_t, custom_corner_r,
                               custom_pwr_pos, custom_pwr_offset, custom_usb_offset];

spec        = preset_spec(device_preset);
dev_w       = spec[0];
dev_h       = spec[1];
dev_t       = spec[2];
dev_r       = spec[3];
pwr_pos     = spec[4];
pwr_offset  = spec[5];
usb_offset  = spec[6];

// ============================================================================
// DERIVED GEOMETRY
// ============================================================================
cav_w = dev_w + 2 * fit_clear;
cav_h = dev_h + 2 * fit_clear;
cav_t = dev_t + 2 * fit_clear;

// Bottom and top cradle ledges sit inside board_h.
// On 7-inch Kindles with constrain_build_z=true, top/bottom ledge is trimmed
// to ~2.0 mm each so total Z <= 179.2 mm (fits Bambu A1 mini 180 mm height).
min_ledge_v = 1.8;
max_board_h = max_build_z - 0.8;
raw_board_h = cav_h + 2 * (min_ledge_v + board_overhang_v_target);
board_h     = constrain_build_z ? min(raw_board_h, max_board_h) : raw_board_h;

ledge_v     = max(1.4, (board_h - cav_h) / 2); // Actual bottom & top margin
cradle_w    = cav_w + 2 * cradle_wall;
cradle_t    = cav_t + 1.4; // Device depth + front bezel lip wall

// Hinge geometry (vertical cylinders in XY)
pin_r       = 1.55;
bore_r      = pin_r + hinge_clear_xy;
barrel_r    = 3.05; // ~1.2 mm barrel wall around bore
groove_gap  = 0.55; // French groove visual channel clearance

// Spine width accommodates closed thickness: cradle_t + air gap between front board & screen
inner_book_t = cradle_t + 1.6;
// Hinge centers sit at X = +/- hinge_x, Y = 0
hinge_x     = inner_book_t / 2 + board_t / 2;
board_w     = cradle_w + board_overhang_h + 2.0; // 2 mm spine-side breathing room

// Rotation angle per board from closed (0 deg = parallel along +Y, 90 deg = flat open)
half_angle  =
    pose == "assembled_closed" ? 0 :
    pose == "assembled_open"   ? 75 :
                                 print_open_angle / 2;

book_color = "#3d6b52"; // Classic library buckram green

// ============================================================================
// MAIN ENTRY
// ============================================================================
library_book_assembly();

module library_book_assembly() {
    // Center the V-open print nicely near the origin for easy bed placement
    center_y = pose == "print" ? -(board_w * cos(half_angle)) / 2 : 0;

    translate([0, center_y, 0]) {
        // 1. SPINE (with raised hubs, call-number patch, title, & central hinge pins)
        if (part != "weave") {
            color(book_color)
                spine_assembly();
        }

        // 2. FRONT COVER (+X side; rotates CW around right hinge at X = +hinge_x, Y = 0)
        //    When closed, viewing +X puts spine (-Y) on the LEFT.
        //    When open, viewing from +Y puts front cover (+X) on the LEFT.
        translate([+hinge_x, 0, 0])
            rotate([0, 0, -half_angle]) {
                color(book_color)
                    front_cover_assembly();
            }

        // 3. BACK COVER + INTEGRATED CRADLE (-X side; rotates CCW around left hinge at X = -hinge_x, Y = 0)
        //    When open, viewing from +Y puts back cover + Kindle (-X) on the RIGHT.
        translate([-hinge_x, 0, 0])
            rotate([0, 0, +half_angle]) {
                color(book_color)
                    back_cover_assembly();

                if (show_device_preview && pose != "print") {
                    reference_kindle();
                }
            }
    }
}

// ============================================================================
// 1. SPINE & VERTICAL HINGE PINS (CENTERED AT X = 0, Y <= -(barrel_r + 0.55))
// ============================================================================
module spine_assembly() {
    spine_outer_w = 2 * (hinge_x + board_t / 2);
    seg_h = board_h / hinge_segments;
    // Inner face of spine shell stays 0.55 mm behind the board knuckle radius (barrel_r)
    // so the board knuckles rotate freely with zero fusion to the spine.
    spine_y_inner = -(barrel_r + 0.55);
    spine_y_outer = spine_y_inner - spine_wall - spine_crown;

    union() {
        // Main curved spine shell with debossed lettering & call-number patch
        difference() {
            union() {
                spine_body(spine_outer_w, board_h, spine_y_inner);

                // Raised false hubs (library binding spine ribs)
                for (z_ratio = [0.22, 0.42, 0.62, 0.82]) {
                    spine_hub(spine_outer_w, board_h * z_ratio, spine_y_inner);
                }
            }

            // Smooth recessed call-number label patch near bottom of spine
            patch_z = board_h * 0.115;
            patch_h = 20.0;
            patch_w = min(spine_outer_w - 5.0, 14.0);
            patch_y_surf = spine_y_outer + 0.55;
            translate([0, patch_y_surf - 1.5, patch_z])
                cube([patch_w, 3.0, patch_h], center = true);

            // Debossed spine title (reads top-to-bottom per US bookbinding convention)
            translate([0, spine_y_outer + deboss_depth, board_h * 0.52])
                rotate([90, 0, 0])
                rotate([0, 0, -90])
                linear_extrude(deboss_depth + 2.0)
                    text(spine_title, size = min(4.2, spine_outer_w * 0.24),
                         font = font_name, halign = "center", valign = "center");

            // Debossed call number inside lower label patch
            translate([0, patch_y_surf + deboss_depth, patch_z + 3.2])
                rotate([90, 0, 0])
                linear_extrude(deboss_depth + 2.0)
                    text(call_number_1, size = 2.9, font = font_name,
                         halign = "center", valign = "center");

            translate([0, patch_y_surf + deboss_depth, patch_z - 3.2])
                rotate([90, 0, 0])
                linear_extrude(deboss_depth + 2.0)
                    text(call_number_2, size = 2.9, font = font_name,
                         halign = "center", valign = "center");
        }

        // Left & Right vertical hinge pins + spine knuckles (odd segments: 1, 3, 5, ...)
        for (sx = [-1, 1]) {
            translate([sx * hinge_x, 0, 0]) {
                // Full-height central pin anchored to spine knuckles
                cylinder(r = pin_r, h = board_h);

                for (i = [0 : hinge_segments - 1]) {
                    if (i % 2 == 1) {
                        z0 = i * seg_h + hinge_clear_z / 2;
                        h_k = seg_h - hinge_clear_z;
                        translate([0, 0, z0]) {
                            // Knuckle barrel with slight chamfered ends for clean break-free
                            chamfered_cylinder(barrel_r, h_k, 0.35);
                            // Web connecting odd spine knuckle straight back (-Y) into spine shell
                            hull() {
                                cylinder(r = barrel_r * 0.65, h = h_k);
                                translate([-sx * (barrel_r * 0.55), spine_y_inner - spine_wall * 0.5, 0])
                                    cylinder(r = barrel_r * 0.55, h = h_k);
                            }
                        }
                    }
                }
            }
        }
    }
}

module spine_body(w, h, y_inner) {
    // 2D cross-section of rounded library spine, extruded vertically along Z
    half_w = w / 2 - barrel_r * 0.35;
    linear_extrude(h)
        polygon(concat(
            // Outer curved arc (from -half_w to +half_w at -Y)
            [for (i = [0 : 24])
                let(t = i / 24, x = -half_w + 2 * half_w * t,
                    y = y_inner - spine_wall - spine_crown * sin(t * 180))
                [x, y]],
            // Inner curved arc (from +half_w back to -half_w)
            [for (i = [24 : -1 : 0])
                let(t = i / 24, x = -half_w + 2 * half_w * t,
                    y = y_inner - spine_crown * 0.55 * sin(t * 180))
                [x, y]]
        ));
}

module spine_hub(w, z_center, y_inner) {
    // Raised horizontal false band with 45-deg self-supporting chamfers
    hub_h = 2.6;
    hub_proj = 0.85;
    half_w = w / 2 - barrel_r * 0.55;

    hull() {
        translate([0, 0, z_center - hub_h / 2])
            linear_extrude(0.01)
                spine_arc_strip(half_w, 0.05, y_inner);
        translate([0, 0, z_center - hub_h / 2 + hub_proj])
            linear_extrude(hub_h - 2 * hub_proj)
                spine_arc_strip(half_w, hub_proj, y_inner);
        translate([0, 0, z_center + hub_h / 2])
            linear_extrude(0.01)
                spine_arc_strip(half_w, 0.05, y_inner);
    }
}

module spine_arc_strip(half_w, proj, y_inner) {
    polygon(concat(
        [for (i = [0 : 20])
            let(t = i / 20, x = -half_w + 2 * half_w * t,
                y = y_inner - spine_wall - (spine_crown + proj) * sin(t * 180))
            [x, y]],
        [for (i = [20 : -1 : 0])
            let(t = i / 20, x = -half_w + 2 * half_w * t,
                y = y_inner - (spine_wall - 0.6) - spine_crown * sin(t * 180))
            [x, y]]
    ));
}

// ============================================================================
// 2. FRONT COVER (LOCAL ORIGIN AT +hinge_x, EXTENDS ALONG +Y)
// ============================================================================
module front_cover_assembly() {
    // Outer face of front board is at X = +board_t / 2
    // Inner face of front board is at X = -board_t / 2
    y_start = barrel_r + groove_gap;
    panel_w = board_w - y_start;
    panel_cy = y_start + panel_w / 2;

    union() {
        // Board knuckles (even segments: 0, 2, 4, ..., hinge_segments - 1)
        if (part != "weave") {
            board_hinge_knuckles();
        }

        // Woven buckram surface relief on outer face (+X), split into 4 panels
        // framing the title cartouche so debossed lettering is never covered.
        if (enable_weave && part != "base") {
            fw = panel_w - 2 * border_margin;
            fh = board_h - 2 * border_margin;
            cart_w = min(panel_w * 0.68, 82.0) + 1.6;
            cart_h = 26.0 + 1.6;
            z_frame_lo = border_margin;
            z_frame_hi = board_h - border_margin;
            z_cart_lo = board_h * 0.72 - cart_h / 2;
            z_cart_hi = board_h * 0.72 + cart_h / 2;
            side_w = (fw - cart_w) / 2;

            // Bottom panel (below cartouche)
            h_bot = z_cart_lo - z_frame_lo;
            if (h_bot > weave_pitch) {
                translate([board_t / 2, panel_cy, z_frame_lo + h_bot / 2])
                    buckram_relief_vertical(fw, h_bot, weave_pitch, weave_depth);
            }
            // Top panel (above cartouche)
            h_top = z_frame_hi - z_cart_hi;
            if (h_top > weave_pitch) {
                translate([board_t / 2, panel_cy, z_cart_hi + h_top / 2])
                    buckram_relief_vertical(fw, h_top, weave_pitch, weave_depth);
            }
            // Left & right strips flanking the cartouche
            if (side_w > weave_pitch) {
                for (sy = [-1, 1]) {
                    translate([board_t / 2, panel_cy + sy * (cart_w / 2 + side_w / 2), board_h * 0.72])
                        buckram_relief_vertical(side_w, cart_h, weave_pitch, weave_depth);
                }
            }
        }

        if (part != "weave") difference() {
            // Main rigid front board with chamfered fore-edge corners
            translate([-board_t / 2, y_start, 0])
                board_slab(board_t, panel_w, board_h);

            // Blind-stamped recessed border frame on outer face (+X)
            frame_w = panel_w - 2 * border_margin;
            frame_h = board_h - 2 * border_margin;
            translate([board_t / 2 + 0.1, panel_cy, board_h / 2])
                difference() {
                    cube([0.9, frame_w + 2.2, frame_h + 2.2], center = true);
                    cube([1.2, frame_w + 0.2, frame_h + 0.2], center = true);
                }

            // Smooth recessed title cartouche plaque on upper outer front board (+X)
            cart_w = min(panel_w * 0.68, 82.0);
            cart_h = 26.0;
            cart_z = board_h * 0.72;
            cart_x_surf = board_t / 2 - 0.15;
            translate([cart_x_surf + (weave_depth + 1.0) / 2, panel_cy, cart_z])
                cube([weave_depth + 1.0, cart_w, cart_h], center = true);

            // Debossed cover title & subtitle inside cartouche (readable from +X)
            translate([cart_x_surf - deboss_depth, panel_cy, cart_z + 4.2])
                rotate([90, 0, 90])
                linear_extrude(deboss_depth + 1.5)
                    text(cover_title, size = 6.4, font = font_name,
                         halign = "center", valign = "center");

            translate([cart_x_surf - deboss_depth, panel_cy, cart_z - 5.2])
                rotate([90, 0, 90])
                linear_extrude(deboss_depth + 1.5)
                    text(cover_subtitle, size = 3.6, font = font_name,
                         halign = "center", valign = "center");

            // Recessed inner endpaper frame on inner face (-X)
            translate([-board_t / 2 + 0.2, panel_cy, board_h / 2])
                cube([0.85, panel_w - 11.0, board_h - 11.0], center = true);

            // Optional press-fit / glue-in auto-wake magnet pocket on inner face (-X)
            if (enable_magnet_pocket) {
                mag_y = board_w - magnet_x_from_fore;
                mag_z = board_h * magnet_z_ratio;
                translate([-board_t / 2 - 0.5, mag_y, mag_z])
                    rotate([0, 90, 0])
                    cylinder(d = magnet_d, h = magnet_depth + 0.5);
            }
        }
    }
}

// ============================================================================
// 3. BACK COVER + INTEGRATED CRADLE (LOCAL ORIGIN AT -hinge_x, EXTENDS ALONG +Y)
// ============================================================================
module back_cover_assembly() {
    // Outer face of back board is at X = -board_t / 2
    // Inner face of back board is at X = +board_t / 2 (cradle builds toward +X)
    y_start = barrel_r + groove_gap;
    panel_w = board_w - y_start;
    panel_cy = y_start + panel_w / 2;

    union() {
        // Board knuckles (even segments)
        if (part != "weave") {
            board_hinge_knuckles();
        }

        // Woven buckram surface relief on outer face (-X), outside difference() for fast CGAL export
        if (enable_weave && part != "base") {
            translate([-board_t / 2, panel_cy, board_h / 2])
                rotate([0, 0, 180])
                buckram_relief_vertical(
                    panel_w - 2 * border_margin,
                    board_h - 2 * border_margin,
                    weave_pitch, weave_depth
                );
        }

        if (part != "weave") difference() {
            union() {
                // Main rigid back board
                translate([-board_t / 2, y_start, 0])
                    board_slab(board_t, panel_w, board_h);

                // Integrated print-in-place e-reader cradle on inner face (+X)
                integrated_cradle();
            }

            // Blind-stamped recessed border frame on outer face (-X)
            frame_w = panel_w - 2 * border_margin;
            frame_h = board_h - 2 * border_margin;
            translate([-board_t / 2 - 0.1, panel_cy, board_h / 2])
                difference() {
                    cube([0.9, frame_w + 2.2, frame_h + 2.2], center = true);
                    cube([1.2, frame_w + 0.2, frame_h + 0.2], center = true);
                }
        }
    }
}

// ============================================================================
// 4. INTEGRATED COMPLIANT SNAP-IN CRADLE (ZERO SUPPORTS UPRIGHT!)
// ============================================================================
module integrated_cradle() {
    // Cradle sits on the inner face of the back board (X = +board_t / 2),
    // extending toward +X by cradle_t.
    c_y0 = barrel_r + groove_gap + 2.0; // Spine-side outer wall Y
    c_y1 = c_y0 + cradle_w;             // Fore-edge outer wall Y
    c_ymid = (c_y0 + c_y1) / 2;
    x_back = board_t / 2;
    lip_wall = 1.4;

    difference() {
        union() {
            // A. BOTTOM SHELF (sits flat at Z = 0..ledge_v -> rock-solid bed adhesion)
            translate([x_back - 0.5, c_y0, 0])
                cube([cradle_t + 0.5, cradle_w, ledge_v]);

            // B. SPINE-SIDE C-CHANNEL WALL (full height, vertical -> zero overhang)
            translate([x_back - 0.5, c_y0, 0])
                cube([cradle_t + 0.5, cradle_wall, board_h]);
            // Front bezel lip on spine side
            translate([x_back + cradle_t - lip_wall, c_y0, 0])
                cube([lip_wall, cradle_wall + bezel_lip, board_h]);

            // C. FORE-EDGE COMPLIANT SNAP-CLIP WALL
            translate([x_back - 0.5, c_y1 - cradle_wall, 0])
                cube([cradle_t + 0.5, cradle_wall, board_h]);
            // Front bezel lip on fore-edge
            translate([x_back + cradle_t - lip_wall, c_y1 - cradle_wall - bezel_lip, 0])
                cube([lip_wall, cradle_wall + bezel_lip, board_h]);

            // D. TOP SELF-SUPPORTING CORNER STOPS (45-deg ramp from back board -> zero supports!)
            for (sy = [c_y0, c_y1 - 18.0]) {
                top_corner_stop(x_back, sy, 18.0, cradle_t, board_h - ledge_v, ledge_v);
            }
        }

        // 1. Bottom USB-C cutout (open slot through bottom shelf, zero overhang!)
        translate([x_back + cradle_t / 2 + 0.5, c_ymid + usb_offset, ledge_v / 2])
            cube([cradle_t + 2.0, usb_cutout_w, ledge_v + 1.0], center = true);

        // 2. Power button cutout (model-aware: side_right for 2026 Kindles, bottom for 2021-2024)
        //    Side cutouts use a 45-deg self-supporting top roof so no supports are needed upright.
        if (pwr_pos == "side_right") {
            pwr_z = board_h - ledge_v - pwr_offset;
            self_supporting_side_cutout(
                x_back + 0.8, c_y1 - cradle_wall - bezel_lip - 0.5,
                cradle_t + 1.0, cradle_wall + bezel_lip + 1.5,
                pwr_z - pwr_cutout_w / 2, pwr_z + pwr_cutout_w / 2
            );
        } else if (pwr_pos == "bottom") {
            translate([x_back + cradle_t / 2 + 0.5, c_ymid + pwr_offset, ledge_v / 2])
                cube([cradle_t + 2.0, pwr_cutout_w, ledge_v + 1.0], center = true);
        }

        // 3. Compliant flexure relief cutouts on fore-edge wall so the Kindle snaps in cleanly.
        //    Each cutout ends with a 45-deg upward roof so the clip above prints support-free.
        for (z_cut = [
            [ledge_v + 10.0, board_h * 0.22],
            [board_h * 0.42, board_h * 0.54],
            [board_h * 0.78, board_h - ledge_v - 10.0]
        ]) {
            z_lo = z_cut[0];
            z_hi = z_cut[1];
            if (z_hi > z_lo + 4.0) {
                self_supporting_side_cutout(
                    x_back + 1.0, c_y1 - cradle_wall - bezel_lip - 0.5,
                    cradle_t + 0.5, cradle_wall + bezel_lip + 1.5,
                    z_lo, z_hi
                );
            }
        }
    }
}

module self_supporting_side_cutout(x0, y0, depth_x, width_y, z_lo, z_hi) {
    // Rectangular slot up to z_hi - depth_x, then tapers back to x0 at 45 degrees
    // so the wall above ramps outward at 45 deg with zero horizontal overhang.
    roof_h = min(depth_x, (z_hi - z_lo) * 0.45);
    hull() {
        translate([x0, y0, z_lo])
            cube([depth_x, width_y, max(0.2, z_hi - z_lo - roof_h)]);
        translate([x0 + depth_x - 0.2, y0, z_hi - 0.2])
            cube([0.2, width_y, 0.2]);
    }
}

module top_corner_stop(x_back, y0, width_y, depth_x, z_bot, h_top) {
    // Ramps out at 45 degrees from back board (+X) up to z_bot so no supports are needed
    ramp_h = depth_x * 0.85;
    hull() {
        translate([x_back - 0.2, y0, z_bot - ramp_h])
            cube([0.4, width_y, 0.2]);
        translate([x_back - 0.2, y0, z_bot])
            cube([depth_x + 0.2, width_y, h_top]);
    }
}

// ============================================================================
// 5. VERTICAL BOARD KNUCKLES (EVEN SEGMENTS: 0, 2, 4, ...)
// ============================================================================
module board_hinge_knuckles() {
    seg_h = board_h / hinge_segments;
    // Web extends from knuckle at (0, 0) into board at Y = barrel_r + groove_gap
    web_len = barrel_r + groove_gap + 1.2;

    for (i = [0 : hinge_segments - 1]) {
        if (i % 2 == 0) {
            z0 = (i == 0) ? 0 : i * seg_h + hinge_clear_z / 2;
            z1 = (i == hinge_segments - 1) ? board_h : (i + 1) * seg_h - hinge_clear_z / 2;
            h_k = z1 - z0;

            translate([0, 0, z0])
                difference() {
                    union() {
                        chamfered_cylinder(barrel_r, h_k, (i == 0 || i == hinge_segments - 1) ? 0.2 : 0.35);
                        // Connecting web into the board
                        translate([-board_t / 2, 0, 0])
                            cube([board_t, web_len, h_k]);
                    }
                    // Bore around the central spine pin
                    translate([0, 0, -0.5])
                        cylinder(r = bore_r, h = h_k + 1.0);
                }
        }
    }
}

// ============================================================================
// 6. PROCEDURAL WOVEN BUCKRAM RELIEF (WATERTIGHT PLAIN-WEAVE POLYHEDRON!)
// ============================================================================
// Builds a single closed, zero-T-junction manifold polyhedron on the +X face:
//   - Back face at X = -0.15 mm (cleanly embedded into the board face)
//   - Front face is an alternating over/under plain-weave buckram relief
//     with gentle <= 20-deg slopes (100% self-supporting when printed upright).
//   - Optional flat cutout window (for the front-cover title cartouche) avoids
//     any expensive CSG boolean against the textured mesh.
module buckram_relief_vertical(w_y, h_z, pitch, depth, cutout_w = 0, cutout_h = 0, cutout_z_off = 0) {
    step = pitch / 2;
    ny = max(4, floor(w_y / step));
    nz = max(4, floor(h_z / step));
    dy = w_y / ny;
    dz = h_z / nz;
    x_back = -0.15;

    function front_x(iy, iz) =
        let(
            y = -w_y / 2 + iy * dy,
            z = -h_z / 2 + iz * dz,
            on_edge = (iy == 0 || iy == ny || iz == 0 || iz == nz),
            in_cutout = (cutout_w > 0 && cutout_h > 0 &&
                         abs(y) <= cutout_w / 2 &&
                         abs(z - cutout_z_off) <= cutout_h / 2)
        )
        (on_edge || in_cutout) ? 0.02 :
        ((iy % 2 == 0) && (iz % 2 == 0)) ? depth :
        ((iy % 2 == 1) && (iz % 2 == 1)) ? depth * 0.88 :
                                           0.04;

    // Front grid vertices: index = iz * (ny + 1) + iy
    n_front = (ny + 1) * (nz + 1);
    front_pts = [
        for (iz = [0 : nz], iy = [0 : ny])
            [front_x(iy, iz), -w_y / 2 + iy * dy, -h_z / 2 + iz * dz]
    ];

    // Perimeter indices around the front grid (CCW in YZ: bottom -> right -> top -> left)
    perim_front = concat(
        [for (iy = [0 : ny - 1]) iy],
        [for (iz = [0 : nz - 1]) iz * (ny + 1) + ny],
        [for (iy = [ny : -1 : 1]) nz * (ny + 1) + iy],
        [for (iz = [nz : -1 : 1]) iz * (ny + 1)]
    );
    n_perim = len(perim_front);

    // Matching back-perimeter vertices at x = x_back (index = n_front + k)
    back_perim_pts = [
        for (idx = perim_front)
            [x_back, front_pts[idx][1], front_pts[idx][2]]
    ];

    // Single center vertex on the back face to fan-triangulate with zero T-junctions
    back_center_idx = n_front + n_perim;
    pts = concat(front_pts, back_perim_pts, [[x_back, 0, 0]]);

    // Front weave triangles (clockwise when viewed from +X)
    front_faces = concat(
        [for (iz = [0 : nz - 1], iy = [0 : ny - 1])
            let(
                v00 = iz * (ny + 1) + iy,
                v10 = v00 + 1,
                v01 = (iz + 1) * (ny + 1) + iy,
                v11 = v01 + 1
            )
            [v00, v01, v11]
        ],
        [for (iz = [0 : nz - 1], iy = [0 : ny - 1])
            let(
                v00 = iz * (ny + 1) + iy,
                v10 = v00 + 1,
                v01 = (iz + 1) * (ny + 1) + iy,
                v11 = v01 + 1
            )
            [v00, v11, v10]
        ]
    );

    // Side skirt quads (clockwise when viewed from outside)
    side_faces = concat(
        [for (k = [0 : n_perim - 1])
            let(
                kn = (k + 1) % n_perim,
                f0 = perim_front[k],
                f1 = perim_front[kn],
                b0 = n_front + k,
                b1 = n_front + kn
            )
            [b0, f0, f1]
        ],
        [for (k = [0 : n_perim - 1])
            let(
                kn = (k + 1) % n_perim,
                f0 = perim_front[k],
                f1 = perim_front[kn],
                b0 = n_front + k,
                b1 = n_front + kn
            )
            [b0, f1, b1]
        ]
    );

    // Back face fan (clockwise when viewed from -X)
    back_faces = [
        for (k = [0 : n_perim - 1])
            let(
                kn = (k + 1) % n_perim,
                b0 = n_front + k,
                b1 = n_front + kn
            )
            [back_center_idx, b0, b1]
    ];

    polyhedron(points = pts, faces = concat(front_faces, side_faces, back_faces), convexity = 4);
}

// ============================================================================
// 7. REFERENCE E-READER MODEL (FOR ASSEMBLED PREVIEW RENDERS ONLY)
// ============================================================================
module reference_kindle() {
    c_y0 = barrel_r + groove_gap + 2.0;
    y_dev = c_y0 + cradle_wall + fit_clear;
    x_dev = board_t / 2 + fit_clear;
    z_dev = ledge_v + fit_clear;

    // Dark graphite Kindle body
    color("#1e2024", 0.94)
        translate([x_dev, y_dev, z_dev])
            rounded_plate_yz(dev_t, dev_w, dev_h, dev_r);

    // E-ink display area on front face (+X)
    bezel_side = 8.5;
    bezel_top  = 11.0;
    bezel_bot  = 18.0;
    color("#eae6dc", 0.98)
        translate([x_dev + dev_t - 0.05, y_dev + bezel_side, z_dev + bezel_bot])
            cube([0.2, dev_w - 2 * bezel_side, dev_h - bezel_top - bezel_bot]);
}

// ============================================================================
// HELPERS
// ============================================================================
module board_slab(t, w_y, h_z) {
    // Rigid board with subtle 0.6 mm chamfer on the outer fore-edge
    ch = 0.6;
    linear_extrude(h_z)
        polygon([
            [0, 0],
            [t, 0],
            [t, w_y - ch],
            [t - ch, w_y],
            [ch, w_y],
            [0, w_y - ch]
        ]);
}

module chamfered_cylinder(r, h, ch) {
    c = min(ch, h / 3);
    union() {
        cylinder(r1 = r - c, r2 = r, h = c);
        translate([0, 0, c])
            cylinder(r = r, h = h - 2 * c);
        translate([0, 0, h - c])
            cylinder(r1 = r, r2 = r - c, h = c);
    }
}

module rounded_plate_yz(t_x, w_y, h_z, r) {
    r_s = min(r, min(w_y, h_z) / 2 - 0.1);
    translate([0, w_y / 2, h_z / 2])
        rotate([0, 90, 0])
        linear_extrude(t_x)
            offset(r = r_s)
            square([h_z - 2 * r_s, w_y - 2 * r_s], center = true);
}
