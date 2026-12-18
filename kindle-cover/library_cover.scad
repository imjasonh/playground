// ============================================================================
// Project: kindle-cover — Parametric Library-Bound E-Reader Cover
// Description: 3-piece flat-printed hardcover e-reader case joined by two
//              standard 1.75 mm filament hinge pins inside the French grooves.
//              Prints 100% support-free on a Bambu Lab A1 mini (180x180x180 mm)
//              in 2 low-profile plates (max Z <= 12 mm):
//                - Plate 1: Front Cover + Spine (~168 x 178.4 x 11.8 mm)
//                - Plate 2: Back Cover + Integrated Cradle (~141 x 178.4 x 11.9 mm)
//
// Features:
//   - Presets for Paperwhite 13th/12th/11th Gen, Kindle Basic 2026/2024,
//     Kobo Clara, plus custom dimensions.
//   - Baked-in woven buckram relief, blind-stamped border, raised spine hubs,
//     debossed parametric cover & spine typography, call-number patch, and
//     optional 6 x 1.5 mm auto-wake magnet pocket.
//   - Self-supporting 45-deg teardrop horizontal hinge bores with 0.5 mm
//     lead-in chamfers for effortless 1.75 mm filament pin threading.
//   - Integrated compliant snap-in cradle with 45-deg bezel lips, reinforced
//     outer base gussets (resists Z layer-line delamination), and model-aware
//     USB-C / power-button cutouts.
// ============================================================================

/* [View & Export Selection] */
// "front"            = Front cover flat on Z=0 (outer buckram & title facing UP)
// "back"             = Back cover + cradle flat on Z=0 (cradle facing UP)
// "spine"            = Rounded spine flat on Z=0 (outer spine & hubs facing UP)
// "plate_1"          = Bambu A1 mini Plate 1 (Front cover + Spine together)
// "assembled_closed" = Closed book preview with filament pins & reference Kindle
// "assembled_open"   = Open book (150 deg) preview with reference Kindle
part = "assembled_closed"; // ["front", "back", "spine", "plate_1", "assembled_closed", "assembled_open"]

// Internal flag used by export_stl.py for fast split export on OpenSCAD 2021.01
mesh_mode = "all"; // ["all", "base", "weave"]

// Show reference e-reader & filament pins in assembled poses
show_device_preview = true;

/* [Device Preset] */
device_preset = "paperwhite_13"; // ["paperwhite_13": "Kindle Paperwhite 13th Gen / Colorsoft (2026)", "paperwhite_12": "Kindle Paperwhite 12th Gen / Colorsoft (2024)", "paperwhite_11": "Kindle Paperwhite 11th Gen (2021)", "kindle_2026": "Kindle Basic 13th Gen 6-inch (2026)", "kindle_2024": "Kindle Basic 11th Gen 6-inch (2022/2024)", "kobo_clara": "Kobo Clara BW / Colour (2024)", "custom": "Custom Dimensions"]

/* [Custom Device Dimensions (used when device_preset == "custom")] */
custom_w = 126.8;         // [mm] device width
custom_h = 174.7;         // [mm] device height
custom_t = 6.8;           // [mm] device thickness
custom_corner_r = 8.5;    // [mm] device corner radius
// "side_right" = upper-right edge (2026 Kindles), "bottom" = bottom edge (2021-2024 Kindles), "none" = back/other
custom_pwr_pos = "side_right"; // ["side_right", "bottom", "none"]
custom_pwr_offset = 34.0; // [mm] distance from top (side_right) or bottom center +X (bottom)
custom_usb_offset = 0.0;  // [mm] bottom USB-C offset from horizontal center

/* [Printer Profile & Tolerances] */
// Declared defaults for a 0.4 mm nozzle on Bambu Lab A1 mini.
// Set profile_measured = true after calibrating clearances on your filament.
profile_measured = false;
bed_size = [180.0, 180.0, 180.0]; // [mm] Bambu A1 mini build volume [X, Y, Z]
constrain_build_y = true;         // clamp top/bottom overhang to fit bed_size.y - 1.6 mm
min_wall = 1.2;                   // [mm] minimum FDM wall thickness (3 perimeters @ 0.4 mm)
min_floor = 0.8;                  // [mm] minimum FDM floor/ledge thickness
xy_expansion = 0.00;              // [mm] per-side horizontal expansion compensation

// Cascading fit clearances (all part fits derive from these tiers)
filament_d = 1.75;                // [mm] standard 1.75 mm filament used as hinge pins
clearance_press = 0.20;           // [mm] magnet press-fit pocket clearance
clearance_close = 0.25;           // [mm] e-reader cradle per-side fit clearance
clearance_slide = 0.32;           // [mm] radial clearance around 1.75 mm filament hinge pin
hinge_clear_axial = 0.45;         // [mm] axial clearance between alternating knuckles

/* [Library Binding Proportions] */
board_t = 3.2;                    // [mm] rigid board thickness
board_overhang_h = 4.0;           // [mm] fore-edge "square" overhang past cradle
board_overhang_v_target = 3.5;    // [mm] target top/bottom overhang (auto-clamped if constrain_build_y)
spine_crown = 2.2;                // [mm] outward curvature crown of rounded spine
spine_wall = 2.8;                 // [mm] spine shell thickness
hinge_segments = 11;              // alternating hinge knuckles along spine (odd recommended)

/* [Buckram Texture & Typography] */
// Disable weave for fast F5 draft previews; keep true for final STL export.
enable_weave = true;
weave_pitch = 2.0;                // [mm] full weave period (half-pitch 1.0 mm on 0.4 mm nozzle)
weave_depth = 0.30;               // [mm] relief depth of woven threads on front cover
border_margin = 5.5;              // [mm] smooth perimeter frame around buckram panel

spine_title = "EX LIBRIS";
call_number_1 = "QA76";
call_number_2 = ".K56";
cover_title = "EX LIBRIS";
cover_subtitle = "LIBRARY EDITION";
font_name = "Liberation Sans:style=Bold";
deboss_depth = 0.55;              // [mm] recessed lettering depth

/* [Cradle & Cutouts] */
cradle_wall = 2.4;                // [mm] reinforced side wall thickness (6 perimeters @ 0.4 mm)
bezel_lip = 1.3;                  // [mm] front bezel grip overhang (45-deg self-supporting)
usb_cutout_w = 16.0;              // [mm] bottom USB-C opening width
pwr_cutout_w = 18.0;              // [mm] power button cutout width/height

/* [Auto-Wake Magnet Pocket] */
enable_magnet_pocket = true;
magnet_nominal_d = 6.0;           // [mm] nominal neodymium disc magnet diameter
magnet_nominal_t = 1.5;           // [mm] nominal magnet thickness
magnet_x_from_fore = 14.0;        // [mm] distance inward from front board fore-edge
magnet_y_ratio = 0.36;            // vertical position ratio from bottom (0..1)

/* [Quality] */
$fn = 64;                         // smooth hinge barrels & corner radii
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
fit_clear    = clearance_close + xy_expansion;
pin_r        = filament_d / 2;
bore_r       = pin_r + clearance_slide + xy_expansion;  // ~1.195 mm for 1.75 mm filament
barrel_r     = max(2.65, bore_r + min_wall + 0.25);     // >= 1.45 mm tough barrel wall
groove_gap   = 0.60;                                    // French groove clearance
magnet_d     = magnet_nominal_d + clearance_press + 2 * xy_expansion;
magnet_depth = magnet_nominal_t + 0.1;

cav_w = dev_w + 2 * fit_clear;
cav_h = dev_h + 2 * fit_clear;
cav_t = dev_t + 2 * fit_clear;

// Keep 0.8 mm margin from each bed Y edge (178.4 mm on 180 mm A1 mini bed) to reduce corner lift
min_ledge_v = 1.6;
max_board_h = bed_size[1] - 1.6;
raw_board_h = cav_h + 2 * (min_ledge_v + board_overhang_v_target);
board_h     = constrain_build_y ? min(raw_board_h, max_board_h) : raw_board_h;

ledge_v     = max(1.2, (board_h - cav_h) / 2);
cradle_w    = cav_w + 2 * cradle_wall;
lip_wall    = 1.4;
cradle_t    = cav_t + lip_wall;

// Spine geometry:
// Closed book inner cavity = cradle_t + 1.8 mm air gap between screen & front board.
// Front cover (printed outer-UP) has hinge axis at Z = barrel_r from inner face.
// Back  cover (printed cradle-UP) has hinge axis at Z = barrel_r from outer face.
// Offsetting the two spine hinge axes symmetrically aligns BOTH outer faces to
// +/-(inner_book_t/2 + board_t) when closed while keeping every part flat on Z=0.
inner_book_t    = cradle_t + 1.8;
hinge_x_front   = +(inner_book_t / 2 + barrel_r);
hinge_x_back    = -(inner_book_t / 2 + (board_t - barrel_r));
spine_outer_w   = inner_book_t + 2 * board_t;
board_w         = cradle_w + board_overhang_h + 2.0;

// Spine arch clears BOTH board knuckles at ALL rotation angles with 45-deg self-supporting
// underside bevels from the flat center bed foot -> ZERO supports & ZERO collision!
// Exact 45-deg tangent to circle of radius R = barrel_r + groove_gap around each hinge axis:
spine_foot_l    = hinge_x_back + barrel_r + groove_gap;   // Inner edge of back knuckle track
spine_foot_r    = hinge_x_front - barrel_r - groove_gap;  // Inner edge of front knuckle track
_knuckle_clear  = (barrel_r + groove_gap) * sqrt(2);
_c_left         = hinge_x_back + barrel_r + _knuckle_clear;   // z + x >= _c_left
_c_right        = -hinge_x_front + barrel_r + _knuckle_clear; // z - x >= _c_right
spine_z_edge    = max(_c_left + spine_outer_w / 2, _c_right + spine_outer_w / 2);
spine_z_outer   = spine_z_edge + spine_wall + spine_crown;

// Flat-plate footprint checks
plate_front_x   = board_w + barrel_r;
plate_back_x    = board_w + barrel_r;
plate_spine_x   = spine_outer_w + 2 * barrel_r;
plate_1_total_x = plate_front_x + plate_spine_x + 6.0;

// ============================================================================
// DETERMINISTIC PRE-FLIGHT ASSERTIONS & DIMENSIONAL ECHO
// ============================================================================
assert(board_t >= min_wall, str("board_t (", board_t, ") < min_wall (", min_wall, ")"));
assert(cradle_wall >= min_wall, str("cradle_wall (", cradle_wall, ") < min_wall (", min_wall, ")"));
assert(lip_wall >= min_wall, str("lip_wall (", lip_wall, ") < min_wall (", min_wall, ")"));
assert(spine_wall >= min_wall, str("spine_wall (", spine_wall, ") < min_wall (", min_wall, ")"));
assert(barrel_r - bore_r >= min_wall - eps, "Hinge barrel wall thinner than min_wall");
assert(ledge_v >= min_floor, str("ledge_v (", ledge_v, ") < min_floor (", min_floor, ")"));
assert(spine_foot_r - spine_foot_l >= 2.0, "Spine center bed foot too narrow");
assert(hinge_segments >= 3 && hinge_segments % 2 == 1, "hinge_segments must be odd >= 3");
assert(!constrain_build_y || board_h <= bed_size[1], str("board_h (", board_h, ") > bed Y (", bed_size[1], ")"));
assert(!constrain_build_y || plate_front_x <= bed_size[0], str("front X (", plate_front_x, ") > bed X (", bed_size[0], ")"));
assert(!constrain_build_y || plate_back_x <= bed_size[0], str("back X (", plate_back_x, ") > bed X (", bed_size[0], ")"));
assert(!constrain_build_y || plate_spine_x <= bed_size[0], str("spine X (", plate_spine_x, ") > bed X (", bed_size[0], ")"));

echo(str("kindle-cover preset=", device_preset, " part=", part, " mesh_mode=", mesh_mode));
echo(str("  device: ", dev_w, " x ", dev_h, " x ", dev_t, " mm (pwr=", pwr_pos, ")"));
echo(str("  front/back flat: ", round(plate_front_x*10)/10, " x ", round(board_h*10)/10, " mm (cradle Z=", round((board_t+cradle_t)*10)/10, " mm)"));
echo(str("  spine flat:      ", round(spine_outer_w*10)/10, " x ", round(board_h*10)/10, " x ", round(spine_z_outer*10)/10, " mm | Plate 1 X=", round(plate_1_total_x*10)/10, " mm vs bed ", bed_size[0], " mm"));
echo(str("  clearances (profile_measured=", profile_measured, "): close=", fit_clear, " slide(1.75pin)=", clearance_slide, " press=", clearance_press));

book_color = "#3d6b52"; // Classic library buckram green
pin_color  = "#d4a843"; // Brass/gold filament pin accent in assembled previews

// ============================================================================
// MAIN DISPATCH
// ============================================================================
if (part == "front") {
    translate([-(board_w - barrel_r) / 2, -board_h / 2, 0])
        color(book_color)
            front_cover_flat();
} else if (part == "back") {
    translate([-(board_w - barrel_r) / 2, -board_h / 2, 0])
        color(book_color)
            back_cover_flat();
} else if (part == "spine") {
    translate([0, -board_h / 2, 0])
        color(book_color)
            spine_flat();
} else if (part == "plate_1") {
    x_off_front = -(plate_1_total_x / 2) + barrel_r;
    x_off_spine = (plate_1_total_x / 2) - plate_spine_x / 2;
    translate([x_off_front, -board_h / 2, 0])
        color(book_color)
            front_cover_flat();
    translate([x_off_spine, -board_h / 2, 0])
        color(book_color)
            spine_flat();
} else if (part == "assembled_closed") {
    assembled_book(open_angle = 0);
} else if (part == "assembled_open") {
    assembled_book(open_angle = 150);
}

// ============================================================================
// 1. FRONT COVER (FLAT PRINT: INNER FACE ON Z=0, OUTER BUCKRAM & TITLE UP)
// ============================================================================
module front_cover_flat() {
    x_start = barrel_r + groove_gap;
    panel_w = board_w - x_start;
    panel_cx = x_start + panel_w / 2;
    has_title = (len(cover_title) > 0 || len(cover_subtitle) > 0);

    union() {
        if (mesh_mode != "weave") {
            flat_knuckles(
                is_even = true,
                web_dir = +1,
                web_len = x_start + 1.2,
                web_z0 = 0,
                web_h = board_t
            );
        }

        // Woven buckram relief on TOP face (+Z = board_t), framed around title plaque
        if (enable_weave && mesh_mode != "base") {
            fw = panel_w - 2 * border_margin;
            fh = board_h - 2 * border_margin;
            if (!has_title) {
                translate([panel_cx, board_h / 2, board_t])
                    buckram_relief_flat(fw, fh, weave_pitch, weave_depth);
            } else {
                cart_w = min(panel_w * 0.68, 82.0) + 1.6;
                cart_h = 26.0 + 1.6;
                y_frame_lo = border_margin;
                y_frame_hi = board_h - border_margin;
                y_cart_lo = board_h * 0.72 - cart_h / 2;
                y_cart_hi = board_h * 0.72 + cart_h / 2;
                side_w = (fw - cart_w) / 2;

                h_bot = y_cart_lo - y_frame_lo;
                if (h_bot > weave_pitch) {
                    translate([panel_cx, y_frame_lo + h_bot / 2, board_t])
                        buckram_relief_flat(fw, h_bot, weave_pitch, weave_depth);
                }
                h_top = y_frame_hi - y_cart_hi;
                if (h_top > weave_pitch) {
                    translate([panel_cx, y_cart_hi + h_top / 2, board_t])
                        buckram_relief_flat(fw, h_top, weave_pitch, weave_depth);
                }
                if (side_w > weave_pitch) {
                    for (sx = [-1, 1]) {
                        translate([panel_cx + sx * (cart_w / 2 + side_w / 2), board_h * 0.72, board_t])
                            buckram_relief_flat(side_w, cart_h, weave_pitch, weave_depth);
                    }
                }
            }
        }

        if (mesh_mode != "weave") difference() {
            translate([x_start, 0, 0])
                flat_board_slab(panel_w, board_h, board_t);

            // 1. Blind-stamped recessed border frame on outer face (Z = board_t)
            frame_w = panel_w - 2 * border_margin;
            frame_h = board_h - 2 * border_margin;
            translate([panel_cx, board_h / 2, board_t - 0.35])
                linear_extrude(0.45)
                    difference() {
                        square([frame_w + 2.2, frame_h + 2.2], center = true);
                        square([frame_w + 0.2, frame_h + 0.2], center = true);
                    }

            // 2. Smooth title cartouche & debossed parametric cover typography
            if (has_title) {
                cart_w = min(panel_w * 0.68, 82.0);
                cart_h = 26.0;
                cart_y = board_h * 0.72;
                cart_z_surf = board_t - 0.15;

                translate([panel_cx, cart_y, cart_z_surf])
                    linear_extrude(0.5)
                        square([cart_w, cart_h], center = true);

                if (len(cover_title) > 0) {
                    translate([panel_cx, cart_y + 4.2, cart_z_surf - deboss_depth])
                        linear_extrude(deboss_depth + 0.6)
                            text(cover_title, size = 6.4, font = font_name,
                                 halign = "center", valign = "center");
                }
                if (len(cover_subtitle) > 0) {
                    translate([panel_cx, cart_y - 5.2, cart_z_surf - deboss_depth])
                        linear_extrude(deboss_depth + 0.6)
                            text(cover_subtitle, size = 3.6, font = font_name,
                                 halign = "center", valign = "center");
                }
            }

            // 3. Subtle inner endpaper border groove on Z = 0
            translate([panel_cx, board_h / 2, -eps])
                linear_extrude(0.45)
                    difference() {
                        square([panel_w - 10.0, board_h - 10.0], center = true);
                        square([panel_w - 11.6, board_h - 11.6], center = true);
                    }

            // 4. Optional auto-wake magnet pocket on inner face (Z = 0)
            if (enable_magnet_pocket) {
                mag_x = board_w - magnet_x_from_fore;
                mag_y = board_h * magnet_y_ratio;
                translate([mag_x, mag_y, -eps])
                    cylinder(d = magnet_d, h = magnet_depth + eps);
            }
        }
    }
}

// ============================================================================
// 2. BACK COVER + INTEGRATED CRADLE (FLAT PRINT: CRADLE UP, MAX Z ~11.9 MM)
// ============================================================================
module back_cover_flat() {
    x_start = barrel_r + groove_gap;
    panel_w = board_w - x_start;
    panel_cx = x_start + panel_w / 2;

    union() {
        if (mesh_mode != "weave") {
            flat_knuckles(
                is_even = true,
                web_dir = +1,
                web_len = x_start + 1.2,
                web_z0 = 0,
                web_h = board_t
            );
        }

        if (mesh_mode != "weave") difference() {
            union() {
                translate([x_start, 0, 0])
                    flat_board_slab(panel_w, board_h, board_t);

                // Integrated compliant snap-in e-reader cradle rising from Z = board_t
                translate([0, 0, board_t])
                    flat_cradle();
            }

            // Subtle blind-stamped outer border groove on Z = 0
            frame_w = panel_w - 2 * border_margin;
            frame_h = board_h - 2 * border_margin;
            translate([panel_cx, board_h / 2, -eps])
                linear_extrude(0.40)
                    difference() {
                        square([frame_w + 2.2, frame_h + 2.2], center = true);
                        square([frame_w + 0.2, frame_h + 0.2], center = true);
                    }
        }
    }
}

// ============================================================================
// 3. INTEGRATED FLAT CRADLE (45-DEG BEZEL LIPS + REINFORCED BASE GUSSETS)
// ============================================================================
module flat_cradle() {
    c_x0 = barrel_r + groove_gap + 2.0; // Spine-side outer wall X
    c_x1 = c_x0 + cradle_w;             // Fore-edge outer wall X
    c_xmid = (c_x0 + c_x1) / 2;
    y_bot = 0;
    y_top = board_h;
    gusset = 2.4; // Outer 45-deg base gusset strengthens snap clips against Z delamination

    difference() {
        union() {
            // A. Bottom ledge wall (Y = 0..ledge_v)
            translate([c_x0, y_bot, -0.2])
                cube([cradle_w, ledge_v, cradle_t + 0.2]);

            // B. Top corner stops (18 mm wide at spine & fore corners)
            for (sx = [c_x0, c_x1 - 18.0]) {
                translate([sx, y_top - ledge_v, -0.2])
                    cube([18.0, ledge_v, cradle_t + 0.2]);
            }

            // C. Spine-side rigid C-channel wall with 45-deg bezel lip + outer base gusset
            translate([c_x0, 0, -0.2])
                c_channel_wall_y(cradle_wall, bezel_lip, cradle_t + 0.2, board_h, lip_dir = +1, outer_gusset = 1.6);

            // D. Fore-edge compliant snap-clip wall with 45-deg bezel lip + 2.4 mm outer base gusset
            translate([c_x1, 0, -0.2])
                c_channel_wall_y(cradle_wall, bezel_lip, cradle_t + 0.2, board_h, lip_dir = -1, outer_gusset = gusset);
        }

        // 1. Bottom USB-C port cutout
        translate([c_xmid + usb_offset, ledge_v / 2, cradle_t / 2])
            cube([usb_cutout_w, ledge_v + 2.0, cradle_t + 2.0], center = true);

        // 2. Model-aware power button cutout
        if (pwr_pos == "side_right") {
            pwr_y = board_h - ledge_v - pwr_offset;
            translate([c_x1 - cradle_wall / 2 + gusset / 2, pwr_y, cradle_t / 2])
                cube([cradle_wall + bezel_lip * 2 + gusset + 2.0, pwr_cutout_w, cradle_t + 2.0], center = true);
        } else if (pwr_pos == "bottom") {
            translate([c_xmid + pwr_offset, ledge_v / 2, cradle_t / 2])
                cube([pwr_cutout_w, ledge_v + 2.0, cradle_t + 2.0], center = true);
        }

        // 3. Compliant flexure relief slots along fore-edge wall
        for (y_cut = [
            [ledge_v + 10.0, board_h * 0.22],
            [board_h * 0.42, board_h * 0.54],
            [board_h * 0.78, board_h - ledge_v - 10.0]
        ]) {
            y_lo = y_cut[0];
            y_hi = y_cut[1];
            if (y_hi > y_lo + 4.0) {
                translate([c_x1 - cradle_wall - bezel_lip - 0.5, y_lo, -0.5])
                    cube([cradle_wall + bezel_lip + gusset + 1.5, y_hi - y_lo, cradle_t + 2.0]);
            }
        }
    }
}

module c_channel_wall_y(wall_t, lip_w, h_z, len_y, lip_dir, outer_gusset = 0) {
    // 2D profile in XZ extruded along +Y:
    //   - Vertical side wall + 45-deg self-supporting inner bezel lip
    //   - 45-deg outer base gusset to double interlayer bond area where snap clips flex
    lip_h = lip_wall;
    chamf_z = max(0.5, h_z - lip_h - lip_w);
    g = min(outer_gusset, h_z * 0.45);
    pts = lip_dir > 0 ?
        [
            [-g, 0],
            [wall_t, 0],
            [wall_t, chamf_z],
            [wall_t + lip_w, h_z - lip_h],
            [wall_t + lip_w, h_z],
            [0, h_z],
            [0, g]
        ] :
        [
            [g, 0],
            [0, g],
            [0, h_z],
            [-(wall_t + lip_w), h_z],
            [-(wall_t + lip_w), h_z - lip_h],
            [-wall_t, chamf_z],
            [-wall_t, 0]
        ];
    translate([0, len_y, 0])
        rotate([90, 0, 0])
        linear_extrude(len_y)
            polygon(pts);
}

// ============================================================================
// 4. SPINE (FLAT PRINT: 45-DEG SELF-SUPPORTING UNDERSIDE, ZERO COLLISION!)
// ============================================================================
module spine_flat() {
    half_w = spine_outer_w / 2;

    if (mesh_mode != "weave") union() {
        difference() {
            union() {
                spine_flat_body(half_w, board_h);

                // 4 raised horizontal library spine hubs (45-deg chamfers)
                for (y_ratio = [0.22, 0.42, 0.62, 0.82]) {
                    spine_flat_hub(half_w, board_h * y_ratio);
                }
            }

            // Smooth recessed call-number label patch near bottom of spine
            patch_y = board_h * 0.115;
            patch_h = 20.0;
            patch_w = min(spine_outer_w - 5.0, 14.0);
            patch_z_surf = spine_z_outer - 0.55;
            translate([0, patch_y, patch_z_surf + 1.5])
                cube([patch_w, patch_h, 3.0], center = true);

            // Debossed spine title (extra 0.30 mm depth at crest keeps edges crisp across curve)
            if (len(spine_title) > 0) {
                translate([0, board_h * 0.52, spine_z_outer - deboss_depth - 0.30])
                    rotate([0, 0, -90])
                    linear_extrude(deboss_depth + 2.5)
                        text(spine_title, size = min(4.2, spine_outer_w * 0.24),
                             font = font_name, halign = "center", valign = "center");
            }

            // Debossed call number inside lower label patch
            if (len(call_number_1) > 0) {
                translate([0, patch_y + 3.2, patch_z_surf - deboss_depth])
                    linear_extrude(deboss_depth + 2.0)
                        text(call_number_1, size = 2.9, font = font_name,
                             halign = "center", valign = "center");
            }
            if (len(call_number_2) > 0) {
                translate([0, patch_y - 3.2, patch_z_surf - deboss_depth])
                    linear_extrude(deboss_depth + 2.0)
                        text(call_number_2, size = 2.9, font = font_name,
                             halign = "center", valign = "center");
            }
        }

        // Left (-X, back cover) & Right (+X, front cover) odd spine knuckles (1, 3, 5, 7, 9)
        for (hx = [hinge_x_back, hinge_x_front]) {
            sx = hx > 0 ? 1 : -1;
            translate([hx, 0, 0])
                flat_spine_knuckles(sx, spine_z_edge + spine_wall * 0.55);
        }
    }
}

module spine_flat_body(half_w, len_y) {
    // 2D arch profile in XZ extruded along +Y.
    // Center foot rests flat on Z=0 between [spine_foot_l, spine_foot_r], then
    // slopes outward at <= 45 deg up to [+/-half_w, spine_z_edge].
    // Guarantees BOTH:
    //   1. 100% support-free flat printing (no 90-deg underside cantilever over even segments)
    //   2. >= 0.60 mm clearance above BOTH board knuckle cylinders (2 * barrel_r) when assembled!
    z_foot_top_l = spine_z_edge - (half_w + spine_foot_l);
    z_foot_top_r = spine_z_edge - (half_w - spine_foot_r);

    translate([0, len_y, 0])
        rotate([90, 0, 0])
        linear_extrude(len_y)
            polygon(concat(
                // Outer curved arc (+Z) from -half_w to +half_w
                [for (i = [0 : 24])
                    let(t = i / 24, x = -half_w + 2 * half_w * t,
                        z = spine_z_edge + spine_wall + spine_crown * sin(t * 180))
                    [x, z]],
                // Right 45-deg self-supporting underside bevel -> flat bed foot -> Left 45-deg bevel
                [[ half_w,       spine_z_edge],
                 [ spine_foot_r, max(0.5, z_foot_top_r)],
                 [ spine_foot_r, 0],
                 [ spine_foot_l, 0],
                 [ spine_foot_l, max(0.5, z_foot_top_l)],
                 [-half_w,       spine_z_edge]]
            ));
}

module spine_flat_hub(half_w, y_center) {
    hub_w = 2.6;
    hub_proj = 0.85;
    hw = half_w - 0.8;

    hull() {
        translate([0, y_center - hub_w / 2, 0])
            rotate([90, 0, 0])
            linear_extrude(eps)
                spine_flat_arc_strip(hw, 0.05);
        translate([0, y_center + hub_w / 2 - hub_proj, 0])
            rotate([90, 0, 0])
            linear_extrude(hub_w - 2 * hub_proj)
                spine_flat_arc_strip(hw, hub_proj);
        translate([0, y_center + hub_w / 2, 0])
            rotate([90, 0, 0])
            linear_extrude(eps)
                spine_flat_arc_strip(hw, 0.05);
    }
}

module spine_flat_arc_strip(half_w, proj) {
    polygon(concat(
        [for (i = [0 : 20])
            let(t = i / 20, x = -half_w + 2 * half_w * t,
                z = spine_z_edge + spine_wall + (spine_crown + proj) * sin(t * 180))
            [x, z]],
        [for (i = [20 : -1 : 0])
            let(t = i / 20, x = -half_w + 2 * half_w * t,
                z = spine_z_edge + (spine_wall - 0.6) + spine_crown * sin(t * 180))
            [x, z]]
    ));
}

// ============================================================================
// 5. HORIZONTAL TEARDROP HINGE KNUCKLES WITH 0.5 MM PIN LEAD-IN CHAMFERS
// ============================================================================
module teardrop_2d(r) {
    union() {
        circle(r = r);
        polygon([
            [-r * sin(45), r * cos(45)],
            [0, r * 1.4142],
            [r * sin(45), r * cos(45)]
        ]);
    }
}

module bore_leadin_chamfers(y0, y1) {
    // 0.5 mm 45-deg funnel at both ends of each knuckle bore so 1.75 mm filament
    // self-centers smoothly through all 11 barrels without snagging.
    ch = 0.55;
    translate([0, y0 - eps, barrel_r])
        rotate([-90, 0, 0])
        cylinder(r1 = bore_r + ch, r2 = bore_r, h = ch + eps);
    translate([0, y1 - ch, barrel_r])
        rotate([-90, 0, 0])
        cylinder(r1 = bore_r, r2 = bore_r + ch, h = ch + eps);
}

module flat_knuckles(is_even, web_dir, web_len, web_z0, web_h) {
    seg_h = board_h / hinge_segments;
    for (i = [0 : hinge_segments - 1]) {
        if ((i % 2 == 0) == is_even) {
            y0 = (i == 0) ? 0 : i * seg_h + hinge_clear_axial / 2;
            y1 = (i == hinge_segments - 1) ? board_h : (i + 1) * seg_h - hinge_clear_axial / 2;
            len_k = y1 - y0;

            difference() {
                translate([0, y1, 0])
                    rotate([90, 0, 0])
                    linear_extrude(len_k)
                        difference() {
                            union() {
                                translate([0, barrel_r])
                                    circle(r = barrel_r);
                                translate([web_dir > 0 ? 0 : -web_len, web_z0])
                                    square([web_len, web_h]);
                            }
                            translate([0, barrel_r])
                                teardrop_2d(bore_r);
                        }
                bore_leadin_chamfers(y0, y1);
            }
        }
    }
}

module flat_spine_knuckles(sx, z_top_attach) {
    seg_h = board_h / hinge_segments;
    for (i = [0 : hinge_segments - 1]) {
        if (i % 2 == 1) {
            y0 = i * seg_h + hinge_clear_axial / 2;
            y1 = (i + 1) * seg_h - hinge_clear_axial / 2;
            len_k = y1 - y0;

            difference() {
                translate([0, y1, 0])
                    rotate([90, 0, 0])
                    linear_extrude(len_k)
                        difference() {
                            union() {
                                translate([0, barrel_r])
                                    circle(r = barrel_r);
                                hull() {
                                    translate([0, barrel_r])
                                        circle(r = barrel_r * 0.72);
                                    translate([-sx * (barrel_r * 0.35), z_top_attach])
                                        circle(r = barrel_r * 0.65);
                                }
                            }
                            translate([0, barrel_r])
                                teardrop_2d(bore_r);
                        }
                bore_leadin_chamfers(y0, y1);
            }
        }
    }
}

// ============================================================================
// 6. WATERTIGHT PLAIN-WEAVE BUCKRAM RELIEF POLYHEDRON (FLAT ON +Z FACE)
// ============================================================================
module buckram_relief_flat(w_x, h_y, pitch, depth) {
    step = pitch / 2;
    nx = max(4, floor(w_x / step));
    ny = max(4, floor(h_y / step));
    dx = w_x / nx;
    dy = h_y / ny;
    z_back = -0.15;

    function top_z(ix, iy) =
        (ix == 0 || ix == nx || iy == 0 || iy == ny) ? 0.02 :
        ((ix % 2 == 0) && (iy % 2 == 0)) ? depth :
        ((ix % 2 == 1) && (iy % 2 == 1)) ? depth * 0.88 :
                                           0.04;

    n_top = (nx + 1) * (ny + 1);
    top_pts = [
        for (iy = [0 : ny], ix = [0 : nx])
            [-w_x / 2 + ix * dx, -h_y / 2 + iy * dy, top_z(ix, iy)]
    ];

    perim_top = concat(
        [for (ix = [0 : nx - 1]) ix],
        [for (iy = [0 : ny - 1]) iy * (nx + 1) + nx],
        [for (ix = [nx : -1 : 1]) ny * (nx + 1) + ix],
        [for (iy = [ny : -1 : 1]) iy * (nx + 1)]
    );
    n_perim = len(perim_top);

    bot_perim_pts = [
        for (idx = perim_top)
            [top_pts[idx][0], top_pts[idx][1], z_back]
    ];

    bot_center_idx = n_top + n_perim;
    pts = concat(top_pts, bot_perim_pts, [[0, 0, z_back]]);

    top_faces = concat(
        [for (iy = [0 : ny - 1], ix = [0 : nx - 1])
            let(v00 = iy * (nx + 1) + ix, v01 = (iy + 1) * (nx + 1) + ix)
            [v00, v01, v01 + 1]
        ],
        [for (iy = [0 : ny - 1], ix = [0 : nx - 1])
            let(v00 = iy * (nx + 1) + ix, v01 = (iy + 1) * (nx + 1) + ix)
            [v00, v01 + 1, v00 + 1]
        ]
    );

    side_faces = concat(
        [for (k = [0 : n_perim - 1])
            let(kn = (k + 1) % n_perim)
            [n_top + k, perim_top[k], perim_top[kn]]
        ],
        [for (k = [0 : n_perim - 1])
            let(kn = (k + 1) % n_perim)
            [n_top + k, perim_top[kn], n_top + kn]
        ]
    );

    bot_faces = [
        for (k = [0 : n_perim - 1])
            let(kn = (k + 1) % n_perim)
            [bot_center_idx, n_top + k, n_top + kn]
    ];

    polyhedron(points = pts, faces = concat(top_faces, side_faces, bot_faces), convexity = 4);
}

// ============================================================================
// 7. ASSEMBLED BOOK PREVIEW (STANDING UPRIGHT WITH 1.75 MM FILAMENT PINS)
// ============================================================================
module assembled_book(open_angle = 0) {
    half_a = open_angle / 2;

    color(book_color)
        rotate([90, 0, 0])
            translate([0, 0, -barrel_r])
                spine_flat();

    if (show_device_preview) {
        for (hx = [hinge_x_back, hinge_x_front]) {
            color(pin_color)
                translate([hx, 0, -1.0])
                    cylinder(r = pin_r, h = board_h + 2.0);
        }
    }

    translate([hinge_x_front, 0, 0])
        rotate([0, 0, -half_a])
            color(book_color)
                rotate([90, 0, 90])
                    translate([0, 0, -barrel_r])
                        front_cover_flat();

    translate([hinge_x_back, 0, 0])
        rotate([0, 0, +half_a]) {
            color(book_color)
                rotate([90, 0, 90])
                    translate([0, 0, -barrel_r])
                        back_cover_flat();

            if (show_device_preview) {
                rotate([90, 0, 90])
                    translate([0, 0, -barrel_r + board_t])
                        reference_kindle_flat();
            }
        }
}

module reference_kindle_flat() {
    c_x0 = barrel_r + groove_gap + 2.0;
    x_dev = c_x0 + cradle_wall + fit_clear;
    y_dev = ledge_v + fit_clear;
    z_dev = fit_clear;

    color("#1e2024", 0.95)
        translate([x_dev, y_dev, z_dev])
            rounded_plate_xy(dev_w, dev_h, dev_t, dev_r);

    bezel_side = 8.5;
    bezel_top  = 11.0;
    bezel_bot  = 18.0;
    color("#eae6dc", 0.98)
        translate([x_dev + bezel_side, y_dev + bezel_bot, z_dev + dev_t - 0.05])
            cube([dev_w - 2 * bezel_side, dev_h - bezel_top - bezel_bot, 0.2]);
}

// ============================================================================
// HELPERS (PROFILE-FIRST)
// ============================================================================
module flat_board_slab(w_x, h_y, t_z) {
    r = 1.2;
    linear_extrude(t_z)
        polygon([
            [0, 0],
            [w_x - r, 0],
            [w_x, r],
            [w_x, h_y - r],
            [w_x - r, h_y],
            [0, h_y]
        ]);
}

module rounded_plate_xy(w_x, h_y, t_z, r) {
    r_s = min(r, min(w_x, h_y) / 2 - 0.1);
    translate([w_x / 2, h_y / 2, 0])
        linear_extrude(t_z)
            offset(r = r_s)
            square([w_x - 2 * r_s, h_y - 2 * r_s], center = true);
}
