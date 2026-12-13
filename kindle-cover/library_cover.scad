// ============================================================================
// Project: kindle-cover — Parametric Library-Bound E-Reader Cover
// Description: Single-piece print-in-place hardcover e-reader case with
//              vertical cylindrical French-groove hinges, woven buckram
//              relief, raised spine hubs, debossed typography, and an
//              integrated compliant snap-in cradle. Fits Bambu Lab A1 mini
//              (180 x 180 x 180 mm) upright in a stable 60-deg V-open pose.
//
// Coordinate convention (right-handed, Z up = bottom-to-top of book):
//   - Z = 0 rests flat on the build plate.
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

// Total angle between front and back boards in "print" pose [deg]
// 60 deg gives a rock-solid ~153 x 134 mm V footprint on the A1 mini bed.
print_open_angle = 60; // [30:5:90]

// Show reference e-reader in assembled poses
show_device_preview = true;

// "all"   = complete model (use OpenSCAD 2024+ --backend=manifold for fast export)
// "base"  = cover + spine + hinges + cradle without buckram weave
// "weave" = buckram relief panels only
part = "all"; // ["all", "base", "weave"]

/* [Device Preset] */
// Select a recent e-reader preset, or "custom" to use the custom dimensions below.
device_preset = "paperwhite_13"; // ["paperwhite_13": "Kindle Paperwhite 13th Gen / Colorsoft (2026)", "paperwhite_12": "Kindle Paperwhite 12th Gen / Colorsoft (2024)", "paperwhite_11": "Kindle Paperwhite 11th Gen (2021)", "kindle_2026": "Kindle Basic 13th Gen 6-inch (2026)", "kindle_2024": "Kindle Basic 11th Gen 6-inch (2022/2024)", "kobo_clara": "Kobo Clara BW / Colour (2024)", "custom": "Custom Dimensions"]

/* [Custom Device Dimensions (used when device_preset == "custom")] */
custom_w = 126.8;         // [mm] device width
custom_h = 174.7;         // [mm] device height
custom_t = 6.8;           // [mm] device thickness
custom_corner_r = 8.5;    // [mm] device corner radius
// "side_right" = upper-right edge (2026 Kindles), "bottom" = bottom edge (2021-2024 Kindles), "none" = back/other
custom_pwr_pos = "side_right"; // ["side_right", "bottom", "none"]
custom_pwr_offset = 34.0; // [mm] distance from top (side_right) or bottom center +Y (bottom)
custom_usb_offset = 0.0;  // [mm] bottom USB-C offset from horizontal center

/* [Printer Profile & Tolerances] */
// Declared defaults for a 0.4 mm nozzle on Bambu Lab A1 mini.
// Set profile_measured = true after calibrating clearances on your filament.
profile_measured = false;
bed_size = [180.0, 180.0, 180.0]; // [mm] Bambu A1 mini build volume [X, Y, Z]
constrain_build_z = true;         // clamp top/bottom overhang to fit bed_size.z - 0.8 mm
min_wall = 1.2;                   // [mm] minimum FDM wall thickness (3 perimeters @ 0.4 mm)
min_floor = 0.8;                  // [mm] minimum FDM floor/ledge thickness
xy_expansion = 0.00;              // [mm] per-side horizontal expansion compensation

// Cascading fit clearances (all part fits derive from these tiers)
clearance_press = 0.20;           // [mm] magnet press-fit pocket clearance
clearance_close = 0.25;           // [mm] e-reader cradle per-side fit clearance
clearance_slide = 0.30;           // [mm] print-in-place hinge radial clearance
hinge_clear_z = 0.35;             // [mm] print-in-place vertical gap between knuckles

/* [Library Binding Proportions] */
board_t = 3.2;                    // [mm] rigid board thickness
board_overhang_h = 4.0;           // [mm] fore-edge "square" overhang past cradle
board_overhang_v_target = 3.5;    // [mm] target top/bottom overhang (auto-clamped if constrain_build_z)
spine_crown = 2.4;                // [mm] outward curvature crown of rounded spine
spine_wall = 3.0;                 // [mm] spine shell thickness
hinge_segments = 11;              // alternating vertical hinge knuckles (odd recommended)

/* [Buckram Texture & Typography] */
// Disable weave for fast F5 draft previews; keep true for final STL export.
enable_weave = true;
weave_pitch = 2.0;                // [mm] full weave period (half-pitch 1.0 mm on 0.4 mm nozzle)
weave_depth = 0.30;               // [mm] relief depth of woven threads
border_margin = 5.5;              // [mm] smooth perimeter frame around buckram panel

spine_title = "EX LIBRIS";
call_number_1 = "QA76";
call_number_2 = ".K56";
cover_title = "EX LIBRIS";
cover_subtitle = "LIBRARY EDITION";
font_name = "Liberation Sans:style=Bold";
deboss_depth = 0.55;              // [mm] recessed lettering depth

/* [Cradle & Cutouts] */
cradle_wall = 2.0;                // [mm] side wall thickness around e-reader
bezel_lip = 1.3;                  // [mm] front bezel grip overhang
usb_cutout_w = 16.0;              // [mm] bottom USB-C opening width
pwr_cutout_w = 18.0;              // [mm] power button cutout width/height

/* [Auto-Wake Magnet Pocket] */
enable_magnet_pocket = true;
magnet_nominal_d = 6.0;           // [mm] nominal neodymium disc magnet diameter
magnet_nominal_t = 1.5;           // [mm] nominal magnet thickness
magnet_x_from_fore = 14.0;        // [mm] distance inward from front board fore-edge
magnet_z_ratio = 0.36;            // vertical position ratio from bottom (0..1)

/* [Quality] */
$fn = 64;                         // smooth vertical hinge cylinders & fillets
eps = 0.01;                       // epsilon for clean non-coplanar boolean operations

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
// DERIVED DIMENSIONS & TOLERANCE CHAIN
// ============================================================================
fit_clear      = clearance_close + xy_expansion;
hinge_clear_xy = clearance_slide + xy_expansion;
magnet_d       = magnet_nominal_d + clearance_press + 2 * xy_expansion;
magnet_depth   = magnet_nominal_t + 0.1;

cav_w = dev_w + 2 * fit_clear;
cav_h = dev_h + 2 * fit_clear;
cav_t = dev_t + 2 * fit_clear;

// Bottom and top cradle ledges sit inside board_h.
// On 7-inch Kindles with constrain_build_z=true, top/bottom ledge trims so Z <= bed_size.z - 0.8 mm.
min_ledge_v = 1.8;
max_board_h = bed_size[2] - 0.8;
raw_board_h = cav_h + 2 * (min_ledge_v + board_overhang_v_target);
board_h     = constrain_build_z ? min(raw_board_h, max_board_h) : raw_board_h;

ledge_v     = max(1.4, (board_h - cav_h) / 2); // Actual bottom & top margin
cradle_w    = cav_w + 2 * cradle_wall;
lip_wall    = 1.4;                              // Front bezel retaining wall thickness
cradle_t    = cav_t + lip_wall;

// Vertical hinge geometry (printed in XY for circular precision)
pin_r       = 1.55;
bore_r      = pin_r + hinge_clear_xy;
barrel_r    = max(3.05, bore_r + min_wall);     // Guarantees >= min_wall around bore
groove_gap  = 0.55;                             // French groove clearance

// Spine width accommodates closed thickness: cradle_t + air gap between front board & screen
inner_book_t = cradle_t + 1.6;
hinge_x      = inner_book_t / 2 + board_t / 2;
board_w      = cradle_w + board_overhang_h + 2.0; // 2 mm spine-side breathing room

// Rotation angle per board from closed (0 deg = parallel along +Y, 90 deg = flat open)
half_angle =
    pose == "assembled_closed" ? 0 :
    pose == "assembled_open"   ? 75 :
                                 print_open_angle / 2;

// Derived print-pose bounding box estimate for DFM assertions & echo
est_print_x = 2 * (hinge_x + board_w * sin(print_open_angle / 2) + board_t * cos(print_open_angle / 2));
est_print_y = (barrel_r + groove_gap + spine_wall + spine_crown + 0.85)
              + board_w * cos(print_open_angle / 2) + board_t * sin(print_open_angle / 2);

// ============================================================================
// DETERMINISTIC PRE-FLIGHT ASSERTIONS & DIMENSIONAL ECHO
// ============================================================================
assert(board_t >= min_wall, str("board_t (", board_t, ") must be >= min_wall (", min_wall, ")"));
assert(cradle_wall >= min_wall, str("cradle_wall (", cradle_wall, ") must be >= min_wall (", min_wall, ")"));
assert(lip_wall >= min_wall, str("lip_wall (", lip_wall, ") must be >= min_wall (", min_wall, ")"));
assert(spine_wall >= min_wall, str("spine_wall (", spine_wall, ") must be >= min_wall (", min_wall, ")"));
assert(barrel_r - bore_r >= min_wall - eps, "Hinge barrel wall thinner than min_wall");
assert(ledge_v >= min_floor, str("ledge_v (", ledge_v, ") must be >= min_floor (", min_floor, ")"));
assert(hinge_segments >= 3 && hinge_segments % 2 == 1, "hinge_segments must be an odd integer >= 3");
assert(!constrain_build_z || board_h <= bed_size[2], str("board_h (", board_h, ") exceeds bed Z (", bed_size[2], ")"));
assert(!constrain_build_z || est_print_x <= bed_size[0], str("Print X (", est_print_x, ") exceeds bed X (", bed_size[0], ")"));
assert(!constrain_build_z || est_print_y <= bed_size[1], str("Print Y (", est_print_y, ") exceeds bed Y (", bed_size[1], ")"));

echo(str("kindle-cover preset=", device_preset, " pose=", pose, " part=", part));
echo(str("  device: ", dev_w, " x ", dev_h, " x ", dev_t, " mm (pwr=", pwr_pos, ")"));
echo(str("  board:  ", board_w, " x ", board_h, " x ", board_t, " mm (ledge_v=", ledge_v, " mm)"));
echo(str("  print envelope (est): ", round(est_print_x*10)/10, " x ", round(est_print_y*10)/10, " x ", round(board_h*10)/10, " mm vs bed ", bed_size));
echo(str("  clearances (profile_measured=", profile_measured, "): close=", fit_clear, " slide=", hinge_clear_xy, " press=", clearance_press));

book_color = "#3d6b52"; // Classic library buckram green

// ============================================================================
// MAIN ASSEMBLY (FEATURE TREE)
// ============================================================================
library_book_assembly();

module library_book_assembly() {
    // Center the V-open print near origin for clean bed placement
    center_y = pose == "print" ? -(board_w * cos(half_angle)) / 2 : 0;

    translate([0, center_y, 0]) {
        // 1. SPINE (rounded shell, raised hubs, typography, & vertical hinge pins)
        if (part != "weave") {
            color(book_color)
                spine_assembly();
        }

        // 2. FRONT COVER (+X side; spine on LEFT when closed, cover on LEFT when open)
        translate([+hinge_x, 0, 0])
            rotate([0, 0, -half_angle]) {
                color(book_color)
                    front_cover_assembly();
            }

        // 3. BACK COVER + INTEGRATED CRADLE (-X side; Kindle on RIGHT when open)
        translate([-hinge_x, 0, 0])
            rotate([0, 0, +half_angle]) {
                color(book_color)
                    back_cover_assembly();

                if (show_device_preview && pose != "print" && part != "weave") {
                    reference_kindle();
                }
            }
    }
}

// ============================================================================
// 1. SPINE & VERTICAL HINGE PINS (Y <= -(barrel_r + groove_gap))
// ============================================================================
module spine_assembly() {
    spine_outer_w = 2 * (hinge_x + board_t / 2);
    seg_h = board_h / hinge_segments;
    // Inner spine face stays groove_gap (0.55 mm) behind board knuckles -> zero fusion
    spine_y_inner = -(barrel_r + groove_gap);
    spine_y_outer = spine_y_inner - spine_wall - spine_crown;

    union() {
        // Primary spine body + additive hubs - subtractive label patch & text
        difference() {
            union() {
                spine_body(spine_outer_w, board_h, spine_y_inner);

                // Raised false hubs (library binding spine ribs, 45-deg chamfers)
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

        // Left & Right vertical hinge pins + odd spine knuckles (1, 3, 5, ...)
        for (sx = [-1, 1]) {
            translate([sx * hinge_x, 0, 0]) {
                // Full-height central pin anchored to spine knuckles
                cylinder(r = pin_r, h = board_h);

                for (i = [0 : hinge_segments - 1]) {
                    if (i % 2 == 1) {
                        z0 = i * seg_h + hinge_clear_z / 2;
                        h_k = seg_h - hinge_clear_z;
                        translate([0, 0, z0]) {
                            chamfered_cylinder(barrel_r, h_k, 0.35);
                            // Profile-extruded web connecting spine knuckle straight back into spine shell
                            linear_extrude(h_k)
                                hull() {
                                    circle(r = barrel_r * 0.65);
                                    translate([-sx * (barrel_r * 0.55), spine_y_inner - spine_wall * 0.5])
                                        circle(r = barrel_r * 0.55);
                                }
                        }
                    }
                }
            }
        }
    }
}

module spine_body(w, h, y_inner) {
    // 2D sketch of rounded library spine, extruded along Z
    half_w = w / 2 - barrel_r * 0.35;
    linear_extrude(h)
        polygon(concat(
            [for (i = [0 : 24])
                let(t = i / 24, x = -half_w + 2 * half_w * t,
                    y = y_inner - spine_wall - spine_crown * sin(t * 180))
                [x, y]],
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
            linear_extrude(eps)
                spine_arc_strip(half_w, 0.05, y_inner);
        translate([0, 0, z_center - hub_h / 2 + hub_proj])
            linear_extrude(hub_h - 2 * hub_proj)
                spine_arc_strip(half_w, hub_proj, y_inner);
        translate([0, 0, z_center + hub_h / 2])
            linear_extrude(eps)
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
    y_start = barrel_r + groove_gap;
    panel_w = board_w - y_start;
    panel_cy = y_start + panel_w / 2;

    union() {
        if (part != "weave") {
            board_hinge_knuckles();
        }

        // Woven buckram surface relief on outer face (+X), split into 4 panels
        // framing the title cartouche so debossed lettering is never covered.
        if (enable_weave && part != "base") {
            fw = panel_w - 2 * border_margin;
            cart_w = min(panel_w * 0.68, 82.0) + 1.6;
            cart_h = 26.0 + 1.6;
            z_frame_lo = border_margin;
            z_frame_hi = board_h - border_margin;
            z_cart_lo = board_h * 0.72 - cart_h / 2;
            z_cart_hi = board_h * 0.72 + cart_h / 2;
            side_w = (fw - cart_w) / 2;

            h_bot = z_cart_lo - z_frame_lo;
            if (h_bot > weave_pitch) {
                translate([board_t / 2, panel_cy, z_frame_lo + h_bot / 2])
                    buckram_relief_vertical(fw, h_bot, weave_pitch, weave_depth);
            }
            h_top = z_frame_hi - z_cart_hi;
            if (h_top > weave_pitch) {
                translate([board_t / 2, panel_cy, z_cart_hi + h_top / 2])
                    buckram_relief_vertical(fw, h_top, weave_pitch, weave_depth);
            }
            if (side_w > weave_pitch) {
                for (sy = [-1, 1]) {
                    translate([board_t / 2, panel_cy + sy * (cart_w / 2 + side_w / 2), board_h * 0.72])
                        buckram_relief_vertical(side_w, cart_h, weave_pitch, weave_depth);
                }
            }
        }

        if (part != "weave") difference() {
            // Primary body: rigid front board with chamfered fore-edge corners
            translate([-board_t / 2, y_start, 0])
                board_slab(board_t, panel_w, board_h);

            // Subtractive features (always last)
            // 1. Blind-stamped recessed border frame on outer face (+X)
            frame_w = panel_w - 2 * border_margin;
            frame_h = board_h - 2 * border_margin;
            translate([board_t / 2 + 0.1, panel_cy, board_h / 2])
                difference() {
                    cube([0.9, frame_w + 2.2, frame_h + 2.2], center = true);
                    cube([1.2, frame_w + 0.2, frame_h + 0.2], center = true);
                }

            // 2. Smooth recessed title cartouche plaque on upper outer front board (+X)
            cart_w = min(panel_w * 0.68, 82.0);
            cart_h = 26.0;
            cart_z = board_h * 0.72;
            cart_x_surf = board_t / 2 - 0.15;
            translate([cart_x_surf + (weave_depth + 1.0) / 2, panel_cy, cart_z])
                cube([weave_depth + 1.0, cart_w, cart_h], center = true);

            // 3. Debossed cover title & subtitle inside cartouche (readable from +X)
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

            // 4. Recessed inner endpaper frame on inner face (-X)
            translate([-board_t / 2 + 0.2, panel_cy, board_h / 2])
                cube([0.85, panel_w - 11.0, board_h - 11.0], center = true);

            // 5. Optional press-fit / glue-in auto-wake magnet pocket on inner face (-X)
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
    y_start = barrel_r + groove_gap;
    panel_w = board_w - y_start;
    panel_cy = y_start + panel_w / 2;

    union() {
        if (part != "weave") {
            board_hinge_knuckles();
        }

        // Woven buckram surface relief on outer face (-X)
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
// 4. INTEGRATED COMPLIANT SNAP-IN CRADLE (100% SUPPORT-FREE UPRIGHT)
// ============================================================================
module integrated_cradle() {
    c_y0 = barrel_r + groove_gap + 2.0; // Spine-side outer wall Y
    c_y1 = c_y0 + cradle_w;             // Fore-edge outer wall Y
    c_ymid = (c_y0 + c_y1) / 2;
    x_back = board_t / 2;

    difference() {
        union() {
            // A. BOTTOM SHELF (sits flat on Z = 0..ledge_v for bed adhesion)
            translate([x_back - 0.5, c_y0, 0])
                cube([cradle_t + 0.5, cradle_w, ledge_v]);

            // B. SPINE-SIDE C-CHANNEL WALL (vertical along Z -> zero overhang)
            translate([x_back - 0.5, c_y0, 0])
                cube([cradle_t + 0.5, cradle_wall, board_h]);
            translate([x_back + cradle_t - lip_wall, c_y0, 0])
                cube([lip_wall, cradle_wall + bezel_lip, board_h]);

            // C. FORE-EDGE COMPLIANT SNAP-CLIP WALL
            translate([x_back - 0.5, c_y1 - cradle_wall, 0])
                cube([cradle_t + 0.5, cradle_wall, board_h]);
            translate([x_back + cradle_t - lip_wall, c_y1 - cradle_wall - bezel_lip, 0])
                cube([lip_wall, cradle_wall + bezel_lip, board_h]);

            // D. TOP SELF-SUPPORTING CORNER STOPS (profile-extruded 45-deg ramp -> zero supports)
            for (sy = [c_y0, c_y1 - 18.0]) {
                top_corner_stop(x_back, sy, 18.0, cradle_t, board_h - ledge_v, ledge_v);
            }
        }

        // 1. Bottom USB-C cutout (open slot through bottom shelf, zero overhang)
        translate([x_back + cradle_t / 2 + 0.5, c_ymid + usb_offset, ledge_v / 2])
            cube([cradle_t + 2.0, usb_cutout_w, ledge_v + 2 * eps], center = true);

        // 2. Power button cutout (model-aware: side_right for 2026 Kindles, bottom for 2021-2024)
        if (pwr_pos == "side_right") {
            pwr_z = board_h - ledge_v - pwr_offset;
            self_supporting_side_cutout(
                x_back + 0.8, c_y1 - cradle_wall - bezel_lip - 0.5,
                cradle_t + 1.0, cradle_wall + bezel_lip + 1.5,
                pwr_z - pwr_cutout_w / 2, pwr_z + pwr_cutout_w / 2
            );
        } else if (pwr_pos == "bottom") {
            translate([x_back + cradle_t / 2 + 0.5, c_ymid + pwr_offset, ledge_v / 2])
                cube([cradle_t + 2.0, pwr_cutout_w, ledge_v + 2 * eps], center = true);
        }

        // 3. Compliant flexure relief cutouts on fore-edge wall (45-deg self-supporting top roofs)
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

module top_corner_stop(x_back, y0, width_y, depth_x, z_bot, h_top) {
    // Profile-extruded 45-deg ramp from back board (+X) up to z_bot -> zero supports
    ramp_h = depth_x;
    translate([0, y0, 0])
        rotate([-90, 0, 0])
        linear_extrude(width_y)
            polygon([
                [x_back - 0.2, -(z_bot + h_top)],
                [x_back + depth_x, -(z_bot + h_top)],
                [x_back + depth_x, -z_bot],
                [x_back - 0.2, -(z_bot - ramp_h)]
            ]);
}

module self_supporting_side_cutout(x0, y0, depth_x, width_y, z_lo, z_hi) {
    // Profile-extruded cutout with a 45-deg top roof so the wall above prints support-free
    roof_h = min(depth_x, (z_hi - z_lo) * 0.45);
    translate([0, y0, 0])
        rotate([-90, 0, 0])
        linear_extrude(width_y)
            polygon([
                [x0, -z_lo],
                [x0 + depth_x, -z_lo],
                [x0 + depth_x, -z_hi],
                [x0, -(z_hi - roof_h)]
            ]);
}

// ============================================================================
// 5. VERTICAL BOARD KNUCKLES (EVEN SEGMENTS: 0, 2, 4, ...)
// ============================================================================
module board_hinge_knuckles() {
    seg_h = board_h / hinge_segments;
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
                        translate([-board_t / 2, 0, 0])
                            cube([board_t, web_len, h_k]);
                    }
                    // Bore around the central spine pin (extended by eps to avoid coplanar caps)
                    translate([0, 0, -eps])
                        cylinder(r = bore_r, h = h_k + 2 * eps);
                }
        }
    }
}

// ============================================================================
// 6. PROCEDURAL WOVEN BUCKRAM RELIEF (WATERTIGHT PLAIN-WEAVE POLYHEDRON)
// ============================================================================
module buckram_relief_vertical(w_y, h_z, pitch, depth) {
    step = pitch / 2;
    ny = max(4, floor(w_y / step));
    nz = max(4, floor(h_z / step));
    dy = w_y / ny;
    dz = h_z / nz;
    x_back = -0.15;

    function front_x(iy, iz) =
        (iy == 0 || iy == ny || iz == 0 || iz == nz) ? 0.02 :
        ((iy % 2 == 0) && (iz % 2 == 0)) ? depth :
        ((iy % 2 == 1) && (iz % 2 == 1)) ? depth * 0.88 :
                                           0.04;

    n_front = (ny + 1) * (nz + 1);
    front_pts = [
        for (iz = [0 : nz], iy = [0 : ny])
            [front_x(iy, iz), -w_y / 2 + iy * dy, -h_z / 2 + iz * dz]
    ];

    perim_front = concat(
        [for (iy = [0 : ny - 1]) iy],
        [for (iz = [0 : nz - 1]) iz * (ny + 1) + ny],
        [for (iy = [ny : -1 : 1]) nz * (ny + 1) + iy],
        [for (iz = [nz : -1 : 1]) iz * (ny + 1)]
    );
    n_perim = len(perim_front);

    back_perim_pts = [
        for (idx = perim_front)
            [x_back, front_pts[idx][1], front_pts[idx][2]]
    ];

    back_center_idx = n_front + n_perim;
    pts = concat(front_pts, back_perim_pts, [[x_back, 0, 0]]);

    front_faces = concat(
        [for (iz = [0 : nz - 1], iy = [0 : ny - 1])
            let(v00 = iz * (ny + 1) + iy, v01 = (iz + 1) * (ny + 1) + iy)
            [v00, v01, v01 + 1]
        ],
        [for (iz = [0 : nz - 1], iy = [0 : ny - 1])
            let(v00 = iz * (ny + 1) + iy, v01 = (iz + 1) * (ny + 1) + iy)
            [v00, v01 + 1, v00 + 1]
        ]
    );

    side_faces = concat(
        [for (k = [0 : n_perim - 1])
            let(kn = (k + 1) % n_perim)
            [n_front + k, perim_front[k], perim_front[kn]]
        ],
        [for (k = [0 : n_perim - 1])
            let(kn = (k + 1) % n_perim)
            [n_front + k, perim_front[kn], n_front + kn]
        ]
    );

    back_faces = [
        for (k = [0 : n_perim - 1])
            let(kn = (k + 1) % n_perim)
            [back_center_idx, n_front + k, n_front + kn]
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

    color("#1e2024", 0.94)
        translate([x_dev, y_dev, z_dev])
            rounded_plate_yz(dev_t, dev_w, dev_h, dev_r);

    bezel_side = 8.5;
    bezel_top  = 11.0;
    bezel_bot  = 18.0;
    color("#eae6dc", 0.98)
        translate([x_dev + dev_t - 0.05, y_dev + bezel_side, z_dev + bezel_bot])
            cube([0.2, dev_w - 2 * bezel_side, dev_h - bezel_top - bezel_bot]);
}

// ============================================================================
// HELPERS (PROFILE-FIRST & ROTATE_EXTRUDE)
// ============================================================================
module board_slab(t, w_y, h_z) {
    // 2D sketch with subtle 0.6 mm chamfer on outer fore-edge corners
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
    // Axially symmetric chamfered cylinder via rotate_extrude (no stacked cylinders)
    c = min(ch, h / 3);
    rotate_extrude()
        polygon([
            [0, 0],
            [r - c, 0],
            [r, c],
            [r, h - c],
            [r - c, h],
            [0, h]
        ]);
}

module rounded_plate_yz(t_x, w_y, h_z, r) {
    r_s = min(r, min(w_y, h_z) / 2 - 0.1);
    translate([0, w_y / 2, h_z / 2])
        rotate([0, 90, 0])
        linear_extrude(t_x)
            offset(r = r_s)
            square([h_z - 2 * r_s, w_y - 2 * r_s], center = true);
}
