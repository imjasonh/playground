// =================================================================================
// LAYER 1: 11TH EDITION RULES & MECHANICAL SKELETON (core_11e.scad)
// Shared footprints, 3-stage RUIN_SEVERITY heightfields, flat-pack 220x220 nesting,
// wobble-free corbel-rail + 45-deg wedge deck retention, and style hook dispatchers.
// Requires BOSL2 (std.scad, walls.scad, beziers.scad, isosurface.scad).
// =================================================================================

// --- INTERNAL CONSTANTS ---
EPS = 0.05;
COURSE_H = 6.5;        // Masonry/panel horizontal course pitch
RUIN_STEP_H = 3.25;    // Half-course stepped fracture quantization
LEDGE_W = 10.5;        // 45-deg continuous interior deck ledger width
CORBEL_D = 16.0;       // Deep 45-deg interior corbel bracket projection

// --- DETAIL MODE & DETERMINISTIC PRNG ---
function is_final() = (DETAIL_MODE == "final");

function h01(x, s=SEED) =
    let(v = sin(x * 127.1 + s * 311.7) * 43758.5453)
    v - floor(v);

function pick_int(x, n, s=SEED) = floor(h01(x, s) * n) % n;

function sev_clamped() = max(0.0, min(1.0, RUIN_SEVERITY));

// =================================================================================
// VARIABLE-WIDTH STRUCTURAL BAY GRAPH
// =================================================================================

function _bay_edges_rec(x, x_end, seed_off, idx=0) =
    (x_end - x <= 46.0) ? [x, x_end] :
    let(
        rem = x_end - x,
        raw_w = 32.0 + h01(idx * 13.7 + 2.3, seed_off) * 14.0,
        w = (rem - raw_w < 30.0) ? (rem / 2.0) : raw_w,
        next_x = round((x + w) * 2.0) / 2.0
    )
    concat([x], _bay_edges_rec(next_x, x_end, seed_off, idx + 1));

function compute_bay_edges(x0, x_end, seed_off) =
    _bay_edges_rec(x0, x_end, seed_off, 0);

function _dist_to_nearest_pier(x, pier_xs, idx=0, best=999) =
    idx >= len(pier_xs) ? best :
    _dist_to_nearest_pier(x, pier_xs, idx + 1, min(best, abs(x - pier_xs[idx])));

// =================================================================================
// TOP-LEVEL PIECE DISPATCHER
// =================================================================================

module build_piece_11e() {
    mirror([MIRROR_PIECE ? 1 : 0, 0, 0]) {
        if (PIECE_TYPE == "large_L_ruin") {
            if (INCLUDE_FOOTPRINT_PREVIEW) %footprint_preview("large_rect");
            translate([16, 16, 0]) build_large_L_ruin();
        } else if (PIECE_TYPE == "angled_center_ruin") {
            if (INCLUDE_FOOTPRINT_PREVIEW) %footprint_preview("angled_poly");
            translate([88, 18, 0]) build_angled_center_ruin();
        } else if (PIECE_TYPE == "medium_corner_ruin") {
            if (INCLUDE_FOOTPRINT_PREVIEW) %footprint_preview("medium_rect");
            translate([14, 14, 0]) build_medium_corner_ruin();
        } else if (PIECE_TYPE == "long_wall_strip") {
            if (INCLUDE_FOOTPRINT_PREVIEW) %footprint_preview("long_strip");
            translate([21, 28, 0]) build_long_wall_strip();
        } else if (PIECE_TYPE == "short_light_barricade") {
            if (INCLUDE_FOOTPRINT_PREVIEW) %footprint_preview("short_strip");
            translate([9, 22, 0]) build_short_light_barricade();
        } else if (PIECE_TYPE == "footprint_template") {
            build_footprint_template(FOOTPRINT_SHAPE);
        }
    }
}

// =================================================================================
// 1. LARGE L-RUIN (Fits 11.5" x 7" / 292.1 x 177.8 mm; flat_pack <= 220x220 mm)
// =================================================================================
module build_large_L_ruin() {
    sev = sev_clamped();
    macro = (SEED + pick_int(11, 6, SEED)) % 6;
    corner_style = (sev <= 0.18 && macro == 1) ? 0 : (macro == 1) ? 3 : (macro == 4) ? 2 : pick_int(23, 3, SEED);
    cren_a = (macro == 4 || (BASE_STYLE == "gothic" && pick_int(31, 3, SEED) == 0));
    cren_b = (macro == 4);

    L_A = 190 + round(h01(31, SEED) * 14); // 190..204mm
    L_B = 130 + round(h01(37, SEED) * 12); // 130..142mm
    deck_a = 134;
    deck_b = 110;
    tol = (PRINT_LAYOUT == "flat_pack") ? FIT_TOL : 0;

    h_corner_mid =
        (macro == 0) ? min(158, CORNER_H + 6)  :
        (macro == 1) ? 104                     :
        (macro == 2) ? min(156, CORNER_H + 4)  :
        (macro == 3) ? min(162, CORNER_H + 10) :
        (macro == 4) ? min(164, CORNER_H + 12) :
                       min(158, CORNER_H + 6);
    h_corner_intact = min(164, CORNER_H + 10);
    h_corner = (sev <= 0.5)
        ? h_corner_intact + (h_corner_mid - h_corner_intact) * (sev / 0.5)
        : max(FLOOR_Z + 18.0, h_corner_mid - 32.0 * ((sev - 0.5) / 0.5));

    h_ceil_a =
        (macro == 0) ? min(164, CORNER_H + 12) :
        (macro == 1) ? min(160, CORNER_H + 8)  :
        (macro == 2) ? 124                     :
        (macro == 3) ? min(162, CORNER_H + 10) :
        (macro == 4) ? 116                     :
                       min(158, CORNER_H + 6);
    h_ceil_b =
        (macro == 0) ? 118                     :
        (macro == 1) ? 136                     :
        (macro == 2) ? min(164, CORNER_H + 12) :
        (macro == 3) ? min(162, CORNER_H + 10) :
        (macro == 4) ? 114                     :
                       132;

    mode_a = (macro == 0) ? 5 : (macro == 1) ? 1 : (macro == 2) ? 3 : (macro == 3) ? 2 : (macro == 4) ? 6 : 4;
    mode_b = (macro == 0) ? 3 : (macro == 1) ? 0 : (macro == 2) ? 5 : (macro == 3) ? 2 : (macro == 4) ? 6 : 3;
    breach_a_mid = (macro == 2 || macro == 4) ? 142 : (macro == 3) ? 160 : 150;
    breach_a = (sev <= 0.5)
        ? breach_a_mid + (L_A - 28 - breach_a_mid) * (1.0 - sev / 0.5)
        : max(deck_a + 6.0, breach_a_mid - 14.0 * ((sev - 0.5) / 0.5));
    // Protect anti-lift wedge rail (z<=FLOOR_Z+4.5) even at RUIN_SEVERITY=1.0
    prot_h_eff = (sev <= 0.5) ? (FLOOR_Z + 12.0) : max(FLOOR_Z + 8.5, (FLOOR_Z + 12.0) - 3.5 * ((sev - 0.5) / 0.5));

    if (PRINT_PART == "all" || PRINT_PART == "walls_only") {
        union() {
            styled_wall_segment(
                len_x = L_A, h_start = h_corner, h_ceil = h_ceil_a, h_end = (sev <= 0.12 ? 42 : 20),
                prot_x = deck_a + 4, prot_h = prot_h_eff,
                breach_x = breach_a, has_deck = true, deck_len = deck_a,
                slide_angle = 45, profile_mode = mode_a,
                crenellated = cren_a, add_ladder = true, seed_off = SEED + 11
            );
            rotate([0, 0, 90]) mirror([0, 1, 0])
                styled_wall_segment(
                    len_x = L_B, h_start = h_corner, h_ceil = h_ceil_b, h_end = prot_h_eff,
                    prot_x = deck_b + 4, prot_h = prot_h_eff,
                    breach_x = L_B + 10, has_deck = true, deck_len = deck_b,
                    slide_angle = 45, profile_mode = mode_b,
                    crenellated = cren_b, add_ladder = false, seed_off = SEED + 53
                );
            style_corner_pier(h_corner, angle_deg = 90, style_idx = corner_style, seed_off = SEED + 7);
            apply_corner_overlays(h_corner, angle_deg = 90, seed_off = SEED + 701);
        }
    }

    if (PRINT_PART == "all" || PRINT_PART == "deck_only") {
        if (PRINT_LAYOUT == "assembled") {
            translate([0, 0, FLOOR_Z - FLOOR_T - 0.15])
                styled_deck_L(deck_a, deck_b, tol, seed_off = SEED + 91);
        } else {
            // Single-plate 220x220mm flat-pack nesting inside L-cavity
            translate([202, 178, 0]) rotate([0, 0, 180])
                styled_deck_L(deck_a, deck_b, tol, seed_off = SEED + 91);
        }
    }
}

// =================================================================================
// 2. ANGLED CENTER RUIN (Fits 11.5" x 8" / 292.1 x 203.2 mm; flat_pack <= 220x220 mm)
// =================================================================================
module build_angled_center_ruin() {
    ANG = 120;
    sev = sev_clamped();
    macro = (SEED + pick_int(21, 6, SEED)) % 6;
    corner_style = (sev <= 0.18 && macro == 1) ? 0 : (macro == 1) ? 3 : (macro == 4) ? 2 : pick_int(35, 3, SEED);
    cren_1 = (macro == 4);
    cren_2 = (macro == 4);

    L_1 = 122 + round(h01(43, SEED) * 12);
    L_2 = 132 + round(h01(47, SEED) * 12);
    deck_1 = 94;
    deck_2 = 86;
    tol = (PRINT_LAYOUT == "flat_pack") ? FIT_TOL : 0;

    h_corner_mid =
        (macro == 0) ? min(158, CORNER_H + 6)  :
        (macro == 1) ? 104                     :
        (macro == 2) ? min(156, CORNER_H + 4)  :
        (macro == 3) ? min(162, CORNER_H + 10) :
        (macro == 4) ? min(164, CORNER_H + 12) :
                       min(156, CORNER_H + 4);
    h_corner_intact = min(162, CORNER_H + 10);
    h_corner = (sev <= 0.5)
        ? h_corner_intact + (h_corner_mid - h_corner_intact) * (sev / 0.5)
        : max(FLOOR_Z + 18.0, h_corner_mid - 32.0 * ((sev - 0.5) / 0.5));

    h_ceil_1 = (macro == 0 || macro == 1 || macro == 3) ? min(162, CORNER_H + 10) : (macro == 4) ? 114 : 126;
    h_ceil_2 = (macro == 2 || macro == 3 || macro == 5) ? min(162, CORNER_H + 10) : (macro == 4) ? 114 : 122;

    mode_1 = (macro == 0) ? 5 : (macro == 1) ? 1 : (macro == 2) ? 3 : (macro == 3) ? 2 : (macro == 4) ? 6 : 4;
    mode_2 = (macro == 0) ? 3 : (macro == 1) ? 0 : (macro == 2) ? 5 : (macro == 3) ? 2 : (macro == 4) ? 6 : 0;
    breach_2_mid = (macro == 3) ? 106 : (macro == 4) ? 92 : 98;
    breach_2 = (sev <= 0.5)
        ? breach_2_mid + (L_2 - 22 - breach_2_mid) * (1.0 - sev / 0.5)
        : max(deck_2 + 6.0, breach_2_mid - 10.0 * ((sev - 0.5) / 0.5));
    prot_h_eff = (sev <= 0.5) ? (FLOOR_Z + 12.0) : max(FLOOR_Z + 8.5, (FLOOR_Z + 12.0) - 3.5 * ((sev - 0.5) / 0.5));

    if (PRINT_PART == "all" || PRINT_PART == "walls_only") {
        union() {
            styled_wall_segment(
                len_x = L_1, h_start = h_corner, h_ceil = h_ceil_1, h_end = prot_h_eff,
                prot_x = deck_1 + 4, prot_h = prot_h_eff,
                breach_x = L_1 + 10, has_deck = true, deck_len = deck_1,
                slide_angle = 60, profile_mode = mode_1,
                crenellated = cren_1, add_ladder = true, seed_off = SEED + 201
            );
            rotate([0, 0, ANG]) mirror([0, 1, 0])
                styled_wall_segment(
                    len_x = L_2, h_start = h_corner, h_ceil = h_ceil_2, h_end = (sev <= 0.12 ? 42 : 20),
                    prot_x = deck_2 + 4, prot_h = prot_h_eff,
                    breach_x = breach_2, has_deck = true, deck_len = deck_2,
                    slide_angle = 60, profile_mode = mode_2,
                    crenellated = cren_2, add_ladder = false, seed_off = SEED + 257
                );
            style_corner_pier(h_corner, angle_deg = ANG, style_idx = corner_style, seed_off = SEED + 211);
            apply_corner_overlays(h_corner, angle_deg = ANG, seed_off = SEED + 731);
        }
    }

    if (PRINT_PART == "all" || PRINT_PART == "deck_only") {
        if (PRINT_LAYOUT == "assembled") {
            translate([0, 0, FLOOR_Z - FLOOR_T - 0.15])
                styled_deck_angled(ANG, deck_1, deck_2, tol, seed_off = SEED + 291);
        } else {
            translate([94, 176, 0]) rotate([0, 0, 180])
                styled_deck_angled(ANG, deck_1, deck_2, tol, seed_off = SEED + 291);
        }
    }
}

// =================================================================================
// 3. MEDIUM CORNER RUIN (Fits 6" x 4" / 152.4 x 101.6 mm)
// =================================================================================
module build_medium_corner_ruin() {
    if (PRINT_PART != "deck_only") {
        sev = sev_clamped();
        macro = (SEED + pick_int(31, 6, SEED)) % 6;
        corner_style = (sev <= 0.18 && macro == 1) ? 0 : (macro == 1) ? 3 : (macro == 4) ? 2 : pick_int(37, 3, SEED);
        cren = (macro == 4);

        L_A = 112 + round(h01(53, SEED) * 14);
        L_B = 66 + round(h01(59, SEED) * 10);

        h_corner_mid = (macro == 0) ? 124 : (macro == 1) ? 86 : (macro == 2) ? 106 : (macro == 3) ? 112 : (macro == 4) ? 128 : 122;
        h_corner = (sev <= 0.5)
            ? 124 + (h_corner_mid - 124) * (sev / 0.5)
            : max(84.0, h_corner_mid - 30.0 * ((sev - 0.5) / 0.5));
        h_ceil_a = (macro == 1) ? 124 : (macro == 4) ? 100 : max(h_corner_mid, h_corner);
        h_ceil_b = (macro == 2) ? 126 : (macro == 4) ? 100 : (macro == 1) ? 112 : max(h_corner_mid, h_corner);
        breach_a_mid = (macro == 0 || macro == 2) ? 72 : (macro == 3) ? 92 : 80;
        breach_a = (sev <= 0.5)
            ? breach_a_mid + (L_A - 18 - breach_a_mid) * (1.0 - sev / 0.5)
            : max(46.0, breach_a_mid - 26.0 * ((sev - 0.5) / 0.5));
        prot_h_a = (sev <= 0.5) ? 80.0 : (80.0 - 50.0 * ((sev - 0.5) / 0.5));
        prot_h_b = (sev <= 0.5) ? 78.0 : (78.0 - 44.0 * ((sev - 0.5) / 0.5));
        mode_a   = (macro == 1) ? 1 : (macro == 2) ? 3 : (macro == 3) ? 2 : (macro == 4) ? 6 : (macro == 5) ? 4 : 0;
        mode_b   = (macro == 2) ? 5 : (macro == 3) ? 2 : (macro == 4) ? 6 : (macro == 1) ? 1 : 0;

        union() {
            styled_wall_segment(
                len_x = L_A, h_start = h_corner, h_ceil = h_ceil_a, h_end = (sev <= 0.12 ? 42 : 20),
                prot_x = 56, prot_h = prot_h_a,
                breach_x = breach_a, has_deck = false, deck_len = 0,
                slide_angle = 45, profile_mode = mode_a,
                crenellated = cren, add_ladder = false, seed_off = SEED + 311
            );
            rotate([0, 0, 90]) mirror([0, 1, 0])
                styled_wall_segment(
                    len_x = L_B, h_start = h_corner, h_ceil = h_ceil_b, h_end = prot_h_b,
                    prot_x = L_B, prot_h = prot_h_b,
                    breach_x = L_B + 10, has_deck = false, deck_len = 0,
                    slide_angle = 45, profile_mode = mode_b,
                    crenellated = cren, add_ladder = false, seed_off = SEED + 353
                );
            style_corner_pier(h_corner, angle_deg = 90, style_idx = corner_style, seed_off = SEED + 307);
            apply_corner_overlays(h_corner, angle_deg = 90, seed_off = SEED + 761);
        }
    }
}

// =================================================================================
// 4. LONG WALL STRIP (Fits 10" x 2.5" / 254.0 x 63.5 mm; <= 214mm fits 220mm bed)
// =================================================================================
module build_long_wall_strip() {
    if (PRINT_PART != "deck_only") {
        macro = (SEED + pick_int(41, 6, SEED)) % 6;
        cren = (macro == 4);
        L_X = 196 + round(h01(61, SEED) * 14); // 196..210mm
        h_ceil = (macro == 0) ? 148 : (macro == 4) ? 106 : (macro == 5) ? 140 : 136;
        bay_edges = compute_bay_edges(12.0, L_X - 12.0, SEED + 403);
        heights = compute_linear_wall_heights(L_X, h_ceil, macro, bay_edges, SEED + 409);

        styled_linear_wall(L_X, h_ceil, bay_edges, heights, crenellated = cren, seed_off = SEED + 451);
    }
}

// =================================================================================
// 5. SHORT LIGHT BARRICADE (Fits 6" x 2" / 152.4 x 50.8 mm, strictly <= BREACH_MAX_H)
// =================================================================================
module build_short_light_barricade() {
    if (PRINT_PART != "deck_only") {
        macro = (SEED + pick_int(51, 5, SEED)) % 5;
        cren = (macro == 4);
        L_X = 124 + round(h01(71, SEED) * 14); // 124..138mm
        h_peak = min(45.5, BREACH_MAX_H);
        peak_x = L_X / 2.0;
        bay_edges = [7.0, peak_x - 42.0, peak_x, peak_x + 42.0, L_X - 7.0];
        heights = compute_barricade_heights(L_X, h_peak, macro, bay_edges, SEED + 503);

        styled_barricade_wall(L_X, h_peak, bay_edges, heights, crenellated = cren, seed_off = SEED + 541);
    }
}

// =================================================================================
// GENERIC STYLED WALL & LINEAR WALL ENGINES (LAYER 1 -> LAYER 2 -> LAYER 3)
// =================================================================================

module styled_wall_segment(len_x, h_start, h_ceil, h_end, prot_x, prot_h, breach_x, has_deck, deck_len, slide_angle=45, profile_mode=0, crenellated=false, add_ladder=false, seed_off=42) {
    bay_edges = compute_bay_edges(13.5, len_x - 8.0, seed_off + 5);
    n_bays = len(bay_edges) - 1;
    heights = compute_wing_heights(len_x, h_start, h_ceil, h_end, prot_x, prot_h, breach_x, bay_edges, profile_mode, seed_off);
    cornice_z = FLOOR_Z - FLOOR_T - 6.5;

    union() {
        intersection() {
            union() {
                difference() {
                    union() {
                        // Base structural wall core + BOSL2 faction surface skin
                        style_wall_skin(len_x, h_ceil, bay_edges, heights, double_sided = false, seed_off = seed_off + 17);

                        // Wobble-free interior deck support system: ledger + 16mm corbels + beveled slide rails + 45-deg anti-lift wedge!
                        if (has_deck && deck_len > 15) {
                            wobble_free_wall_support(deck_len, bay_edges, h_ceil, slide_angle = slide_angle, add_ladder = add_ladder);
                        }

                        // Per-bay exterior trim, sills, hoods & upper window trim
                        for (i = [0 : n_bays - 1]) {
                            x0 = bay_edges[i];
                            x1 = bay_edges[i + 1];
                            bw_bay = x1 - x0;
                            wx = (x0 + x1) / 2.0;
                            inner_w = min(23.0, max(14.0, bw_bay - 14.0));
                            h_min = min(
                                height_at_x(heights, len_x, wx - inner_w * 0.45),
                                height_at_x(heights, len_x, wx),
                                height_at_x(heights, len_x, wx + inner_w * 0.45)
                            );
                            is_br = (h_min <= BREACH_MAX_H + 4.0);

                            style_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, i, double_sided = false, seed_off = seed_off + i * 29);

                            if (has_deck && h_ceil > FLOOR_Z + 20 && wx < breach_x - 14 && h_min > FLOOR_Z + 14) {
                                uw = min(20.0, inner_w);
                                style_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, FLOOR_Z + 10, i, double_sided = false, seed_off = seed_off + 61 + i * 19);
                            }
                        }

                        // Exterior faction buttress piers at bay boundaries
                        for (px = bay_edges) {
                            if (px < len_x - 6) {
                                translate([px, 0, 0])
                                    style_buttress(h_ceil, compact = false, cap_z = (h_ceil > FLOOR_Z ? cornice_z : -1), seed_off = seed_off + round(px));
                            }
                        }

                        // Standardized kitbash plaque frame on solid exterior spandrel when enabled
                        if (ADD_PLAQUE_SOCKETS && n_bays >= 1) {
                            px_mid = (bay_edges[0] + bay_edges[1]) / 2.0;
                            h_pl = height_at_x(heights, len_x, px_mid);
                            if (h_pl > 76 && BASE_STYLE != "ork") {
                                kitbash_plaque_frame_add(px_mid, 67.5, y_face = 0, dir = -1);
                            }
                        }
                    }

                    // Battle scars + Chaos corruption craters (strictly below local roofline & clear of piers!)
                    core_battle_scars_x(len_x, h_ceil, seed_off + 43, both_sides = false, pier_xs = bay_edges, heights = heights);

                    // Standardized recessed kitbash plaque socket cut
                    if (ADD_PLAQUE_SOCKETS && n_bays >= 1) {
                        px_mid = (bay_edges[0] + bay_edges[1]) / 2.0;
                        h_pl = height_at_x(heights, len_x, px_mid);
                        if (h_pl > 76 && BASE_STYLE != "ork") {
                            kitbash_plaque_socket_cut(px_mid, 67.5, y_face = 0, dir = -1);
                        }
                    }

                    // Per-bay ground & upper cutouts (100% support-free <=45 deg apertures)
                    for (i = [0 : n_bays - 1]) {
                        x0 = bay_edges[i];
                        x1 = bay_edges[i + 1];
                        bw_bay = x1 - x0;
                        wx = (x0 + x1) / 2.0;
                        inner_w = min(23.0, max(14.0, bw_bay - 14.0));
                        h_min = min(
                            height_at_x(heights, len_x, wx - inner_w * 0.45),
                            height_at_x(heights, len_x, wx),
                            height_at_x(heights, len_x, wx + inner_w * 0.45)
                        );
                        is_br = (h_min <= BREACH_MAX_H + 4.0);

                        style_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, i, double_sided = false, seed_off = seed_off + i * 29);

                        if (has_deck && h_ceil > FLOOR_Z + 20 && wx < breach_x - 14) {
                            uw = min(20.0, inner_w);
                            style_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, FLOOR_Z + 10, i, double_sided = false, seed_off = seed_off + 61 + i * 19);
                        }
                    }
                }

                // Post-cut fills: rubble spills (exterior-only!), barricaded portals, pipes, etc.
                if (ADD_EXTERIOR_RUBBLE) {
                    style_perimeter_clutter(bay_edges, heights, h_ceil, len_x, seed_off + 19, max_out = 9.5, max_h = 11.4);
                }
                for (i = [0 : n_bays - 1]) {
                    x0 = bay_edges[i];
                    x1 = bay_edges[i + 1];
                    bw_bay = x1 - x0;
                    wx = (x0 + x1) / 2.0;
                    inner_w = min(23.0, max(14.0, bw_bay - 14.0));
                    h_min = min(
                        height_at_x(heights, len_x, wx - inner_w * 0.45),
                        height_at_x(heights, len_x, wx),
                        height_at_x(heights, len_x, wx + inner_w * 0.45)
                    );
                    is_br = (h_min <= BREACH_MAX_H + 4.0);
                    style_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, i, seed_off = seed_off + i * 29);
                }

                // Layer 3: Stackable exterior-only overlays clipped cleanly to wall mask!
                apply_wall_overlays_masked(len_x, bay_edges, heights, breach_x, double_sided = false, seed_off = seed_off + 801);
            }

            style_roofline_mask(heights, len_x, seed_off + 71, extend_left = true, crenellated = crenellated);
        }

        // Layer 3: Roofline-mounted overlays (blunted Chaos spikes strictly <=BREACH_MAX_H on breach tails!)
        apply_roofline_overlays(len_x, bay_edges, heights, breach_x, seed_off = seed_off + 851);
    }
}

module styled_linear_wall(len_x, max_h, bay_edges, heights, crenellated=false, seed_off=451) {
    cornice_z = 66.5;
    n_bays = len(bay_edges) - 1;
    union() {
        intersection() {
            union() {
                difference() {
                    union() {
                        style_wall_skin(len_x, max_h, bay_edges, heights, double_sided = true, seed_off = seed_off + 17);

                        for (i = [0 : n_bays - 1]) {
                            x0 = bay_edges[i];
                            x1 = bay_edges[i + 1];
                            bw_bay = x1 - x0;
                            wx = (x0 + x1) / 2.0;
                            inner_w = min(23.0, max(14.0, bw_bay - 14.0));
                            h_min = min(
                                height_at_x(heights, len_x, wx - inner_w * 0.45),
                                height_at_x(heights, len_x, wx),
                                height_at_x(heights, len_x, wx + inner_w * 0.45)
                            );
                            is_br = (h_min <= BREACH_MAX_H + 2.0);
                            style_ground_bay_add(wx, inner_w, bw_bay, h_min, max_h, cornice_z, is_br, i, double_sided = true, seed_off = seed_off + i * 29);

                            if (h_min > 80) {
                                uw = min(19.0, inner_w);
                                style_upper_bay_add(wx, uw, bw_bay, h_min, max_h, 76, i, double_sided = true, seed_off = seed_off + 61 + i * 13);
                            }
                        }

                        for (px = bay_edges) {
                            if (px > 8 && px < len_x - 8) {
                                translate([px, 0, 0])
                                    style_buttress(max_h, compact = false, cap_z = cornice_z, seed_off = seed_off + round(px));
                                translate([px, WALL_T, 0]) mirror([0, 1, 0])
                                    style_buttress(max_h * 0.78, compact = true, cap_z = cornice_z, seed_off = seed_off + round(px) + 7);
                            }
                        }
                    }

                    core_battle_scars_x(len_x, max_h, seed_off + 37, both_sides = true, pier_xs = bay_edges, heights = heights);

                    for (i = [0 : n_bays - 1]) {
                        x0 = bay_edges[i];
                        x1 = bay_edges[i + 1];
                        bw_bay = x1 - x0;
                        wx = (x0 + x1) / 2.0;
                        inner_w = min(23.0, max(14.0, bw_bay - 14.0));
                        h_min = min(
                            height_at_x(heights, len_x, wx - inner_w * 0.45),
                            height_at_x(heights, len_x, wx),
                            height_at_x(heights, len_x, wx + inner_w * 0.45)
                        );
                        is_br = (h_min <= BREACH_MAX_H + 2.0);
                        style_ground_bay_cut(wx, inner_w, bw_bay, h_min, max_h, is_br, i, double_sided = true, seed_off = seed_off + i * 29);
                        uw = min(19.0, inner_w);
                        style_upper_bay_cut(wx, uw, bw_bay, h_min, max_h, 76, i, double_sided = true, seed_off = seed_off + 61 + i * 13);
                    }
                }

                if (ADD_EXTERIOR_RUBBLE) {
                    style_perimeter_clutter(bay_edges, heights, max_h, len_x, seed_off + 19, max_out = 9.0, max_h = 11.4);
                    translate([0, WALL_T, 0]) mirror([0, 1, 0])
                        style_perimeter_clutter(bay_edges, heights, max_h, len_x, seed_off + 33, max_out = 8.0, max_h = 11.0);
                }

                for (i = [0 : n_bays - 1]) {
                    x0 = bay_edges[i];
                    x1 = bay_edges[i + 1];
                    bw_bay = x1 - x0;
                    wx = (x0 + x1) / 2.0;
                    inner_w = min(23.0, max(14.0, bw_bay - 14.0));
                    h_min = min(
                        height_at_x(heights, len_x, wx - inner_w * 0.45),
                        height_at_x(heights, len_x, wx),
                        height_at_x(heights, len_x, wx + inner_w * 0.45)
                    );
                    is_br = (h_min <= BREACH_MAX_H + 2.0);
                    style_ground_bay_post(wx, inner_w, bw_bay, h_min, max_h, is_br, i, seed_off = seed_off + i * 29);
                }

                apply_wall_overlays_masked(len_x, bay_edges, heights, len_x * 0.87, double_sided = true, seed_off = seed_off + 801);
            }

            style_roofline_mask(heights, len_x, seed_off + 71, extend_left = false, crenellated = crenellated);
        }

        apply_roofline_overlays(len_x, bay_edges, heights, len_x * 0.87, seed_off = seed_off + 851);
    }
}

module styled_barricade_wall(len_x, h_peak, bay_edges, heights, crenellated=false, seed_off=541) {
    peak_x = len_x / 2.0;
    intersection() {
        union() {
            difference() {
                union() {
                    style_wall_skin(len_x, h_peak, bay_edges, heights, double_sided = true, seed_off = seed_off + 11);
                    for (px = bay_edges) {
                        translate([px, 0, 0])
                            style_buttress(h_peak, compact = true, cap_z = -1, seed_off = seed_off + round(px));
                        translate([px, WALL_T, 0]) mirror([0, 1, 0])
                            style_buttress(h_peak, compact = true, cap_z = -1, seed_off = seed_off + round(px) + 5);
                    }
                    // Clean double-sided sill ledge along barricade bays
                    for (k = [-1 : 0]) {
                        bx = peak_x + (k + 0.5) * 42.0;
                        core_sill_x(bx, 31.0, 8.2, both_sides = true);
                    }
                }
                core_battle_scars_x(len_x, h_peak, seed_off + 17, both_sides = true, pier_xs = bay_edges, heights = heights);
                for (k = [-1 : 0]) {
                    bx = peak_x + (k + 0.5) * 42.0;
                    h_loc = min(
                        height_at_x(heights, len_x, bx - 10),
                        height_at_x(heights, len_x, bx),
                        height_at_x(heights, len_x, bx + 10)
                    );
                    if (h_loc > 23) {
                        style_barricade_bay_cut(bx, h_loc, seed_off + k * 19);
                    }
                }
            }
            if (ADD_EXTERIOR_RUBBLE) {
                core_fused_rubble(len_x, 8, seed_off + 21, max_out = 6.5, max_h = 10.5);
                translate([0, WALL_T, 0]) mirror([0, 1, 0])
                    core_fused_rubble(len_x, 8, seed_off + 33, max_out = 6.5, max_h = 10.5);
            }
            apply_wall_overlays_masked(len_x, bay_edges, heights, 0, double_sided = true, seed_off = seed_off + 811);
        }
        style_roofline_mask(heights, len_x, seed_off + 77, extend_left = false, crenellated = crenellated);
    }
}

// =================================================================================
// WOBBLE-FREE UNGLUED DECK RETENTION SYSTEM (ZERO VERTICAL HEADROOM SAG!)
//   1. Continuous 45-deg deck ledger + 16mm deep corbel brackets seated flat at FLOOR_Z - FLOOR_T
//   2. Tapered horizontal beveled guide rails atop corbels aligned with diagonal slide vector
//   3. Zero-play 45-deg anti-lift wall wedge cleat (0.20mm clearance above deck top -> <0.7mm deflection!)
// =================================================================================

module wobble_free_wall_support(deck_len, bay_edges, h_ceil, slide_angle=45, add_ladder=false) {
    z_ledg = FLOOR_Z - FLOOR_T;
    // 1) Continuous <=41-deg ledger beam along deck span (tapers all the way into interior wall, ZERO flat bottom lip!)
    translate([0, WALL_T - 1.4, z_ledg])
        rotate([90, 0, 90])
            linear_extrude(height = deck_len)
                polygon([
                    [0, 0], [LEDGE_W + 1.4, 0], [LEDGE_W + 1.4, -1.8],
                    [LEDGE_W - 0.2, -3.6], [0, -(LEDGE_W + 5.6)]
                ]);

    // 2) Deep 16mm corbel brackets (strictly <=41-deg underside!) + tapered horizontal guide ridges
    for (px = bay_edges) {
        if (px <= deck_len - 8) {
            translate([px, WALL_T - 1.4, z_ledg]) {
                translate([-6.0, 0, 0])
                    rotate([90, 0, 90])
                        linear_extrude(height = 12.0)
                            polygon([
                                [0, 0], [CORBEL_D + 1.4, 0], [CORBEL_D + 1.4, -2.0],
                                [CORBEL_D - 1.0, -4.8], [0, -(CORBEL_D + 6.4)]
                            ]);
                // Tapered anti-wobble guide ridge on top of corbel (45-deg trapezoidal cross-section, prints 100% support-free!)
                if (PRINT_LAYOUT == "flat_pack") {
                    translate([0, CORBEL_D - 5.2, -0.1])
                        rotate([0, 0, slide_angle])
                            prismoid(size1=[7.6, 4.4], size2=[5.2, 2.2], h=2.1, anchor=BOTTOM);
                }
            }
        }
        // Flush interior pilaster rib framing each bay (1mm bottom chamfer + 42-deg upper corbel!)
        if (px < deck_len + 20) {
            translate([px, WALL_T + 0.1, 0])
                cuboid([8.4, 3.0, z_ledg], chamfer = 1.0, edges = BOTTOM, anchor = BOTTOM);
            if (h_ceil > FLOOR_Z + 8) {
                uh = max(1.0, h_ceil - FLOOR_Z - 3.5);
                translate([px - 3.6, WALL_T - 1.4, FLOOR_Z + 3.5])
                    rotate([90, 0, 90])
                        linear_extrude(height = 7.2)
                            polygon([[0, -1.8], [1.4, -1.8], [2.6, 0], [2.6, uh], [0, uh]]);
            }
        }
    }

    // 3) Zero-play 42-deg anti-lift retaining wedge rail along interior wall (only 0.25mm vertical play, strictly <=42 deg!)
    if (PRINT_LAYOUT == "flat_pack") {
        translate([10.0, WALL_T - 1.4, FLOOR_Z + 0.25])
            rotate([90, 0, 90])
                linear_extrude(height = max(10.0, deck_len - 14.0))
                    polygon([
                        [0, 0], [1.4, 0], [4.8, 3.8], [4.8, 5.4], [1.4, 5.4], [0, 5.4]
                    ]);
    }

    // 4) Pier-mounted riveted steel access ladder standing flush on Pier 1 pilaster (zero open-window overlap!)
    if (ADD_ACCESS_LADDER && add_ladder && len(bay_edges) >= 2 && bay_edges[1] <= deck_len - 10) {
        translate([bay_edges[1], WALL_T + 1.6, 0])
            core_access_ladder(z_ledg);
    }
}

module core_access_ladder(top_z) {
    for (rx = [-5.4, 5.4]) {
        translate([rx, 0.2, 0])
            cuboid([2.6, 5.6, top_z - 6.0], chamfer = 1.0, edges = BOTTOM, anchor = BOTTOM);
    }
    for (rz = [10.0 : 11.0 : top_z - 12.0]) {
        translate([-5.4, -0.2, rz])
            rotate([90, 0, 90])
                linear_extrude(height = 10.8)
                    polygon([[0, -3.4], [3.0, 0], [3.0, 1.5], [0, 1.5]]);
    }
}

// =================================================================================
// WOBBLE-FREE SLIDE-IN UPPER DECKS (L-RUIN & ANGLED CENTER RUIN)
// =================================================================================

function jagged_L_deck_pts(inner_min, d_outer, deck_a, deck_b, chamf, seed_off) =
    let(
        sev = sev_clamped(),
        n_a = 7, n_b = 7,
        max_in_a = max(2.0, min(12.0, deck_a - (d_outer + chamf + 4.0))),
        max_in_b = max(2.0, min(10.0, deck_b - (d_outer + chamf + 4.0))),
        end_a = [
            for (k = [0 : n_a])
            let(
                y = inner_min + (d_outer - inner_min) * (k / n_a),
                raw_j = (k > 0 && k < n_a) ? (-max_in_a + h01(k * 3.7, seed_off) * (max_in_a + 1.0)) : -0.8,
                jit = (sev <= 0.05) ? 0.0 : raw_j * pow(sev, 0.9)
            )
            [deck_a + jit, y]
        ],
        end_b = [
            for (k = [0 : n_b])
            let(
                x = d_outer - (d_outer - inner_min) * (k / n_b),
                raw_j = (k > 0 && k < n_b) ? (-max_in_b + h01(k * 4.3 + 11, seed_off + 7) * (max_in_b + 1.0)) : -0.8,
                jit = (sev <= 0.05) ? 0.0 : raw_j * pow(sev, 0.9)
            )
            [x, deck_b + jit]
        ],
        mid_a_x = (deck_a - 0.8 + d_outer + chamf) * 0.50,
        mid_b_y = (deck_b - 0.8 + d_outer + chamf) * 0.50,
        cy_mid = d_outer - (sev > 0.45 ? (sev - 0.45) * 16.0 * (0.4 + 0.6 * h01(17, seed_off + 31)) : 0.0),
        cx_mid = d_outer - (sev > 0.45 ? (sev - 0.45) * 14.0 * (0.4 + 0.6 * h01(23, seed_off + 47)) : 0.0),
        mid_a_pts = (deck_a - (d_outer + chamf) > 16.0 && sev > 0.45) ? [[mid_a_x, cy_mid]] : [],
        mid_b_pts = (deck_b - (d_outer + chamf) > 16.0 && sev > 0.45) ? [[cx_mid, mid_b_y]] : []
    )
    concat(
        [[inner_min, inner_min], [deck_a - (sev <= 0.05 ? 0.0 : 2.0), inner_min]],
        end_a,
        mid_a_pts,
        [[d_outer + chamf, d_outer], [d_outer, d_outer + chamf]],
        mid_b_pts,
        end_b,
        [[inner_min, deck_b - (sev <= 0.05 ? 0.0 : 2.0)]]
    );

function _rot_mirror_pt(p, ang) =
    let(mx = p[0], my = -p[1])
    [mx * cos(ang) - my * sin(ang), mx * sin(ang) + my * cos(ang)];

function angled_deck_pts(ang, deck_1, deck_2, inner_min, d_outer, seed_off) =
    let(
        sev = sev_clamped(),
        // Inner apex intersection of y = inner_min and Wing 2 interior line (ang = 120 deg -> x = -inner_min / tan(60) = -inner_min * 0.57735)
        apex_x = inner_min * (cos(ang) - 1.0) / sin(ang),
        apex_pt = [apex_x, inner_min],
        n_e = 6,
        end_1 = [
            for (k = [0 : n_e])
            let(
                y = inner_min + (d_outer - inner_min) * (k / n_e),
                raw_j = (k > 0 && k < n_e) ? (-8.0 + h01(k * 3.9, seed_off) * 9.0) : -0.6,
                jit = (sev <= 0.05) ? 0.0 : raw_j * pow(sev, 0.9)
            )
            [deck_1 + jit, y]
        ],
        // Smooth obtuse courtyard arc between Wing 1 outer corner and Wing 2 outer corner
        arc_pts = [
            for (k = [1 : 5])
            let(a = 90.0 - (90.0 - (ang - 90.0)) * (1.0 - k / 6.0))
            // Sweep smoothly from Wing 1 (+X, y=d_outer) to Wing 2 (ang, y_loc=d_outer)
            let(ang_deg = 25.0 + (k - 1) * (65.0 / 4.0))
            [d_outer * cos(ang_deg), d_outer * sin(ang_deg)]
        ],
        end_2 = [
            for (k = [0 : n_e])
            let(
                y = d_outer - (d_outer - inner_min) * (k / n_e),
                raw_j = (k > 0 && k < n_e) ? (-8.0 + h01(k * 4.7 + 9, seed_off + 11) * 9.0) : -0.6,
                jit = (sev <= 0.05) ? 0.0 : raw_j * pow(sev, 0.9)
            )
            _rot_mirror_pt([deck_2 + jit, y], ang)
        ]
    )
    concat([apex_pt], end_1, [[d_outer * 0.88, d_outer], [0.0, d_outer]], end_2);

module styled_deck_L(deck_a, deck_b, tol, seed_off=91) {
    inner_min = (PRINT_LAYOUT == "flat_pack") ? (WALL_T + tol) : (WALL_T - 0.8);
    d_outer = WALL_T + DECK_DEPTH;
    chamf = 12 + round(h01(41, SEED) * 16);
    sev = sev_clamped();
    pts = jagged_L_deck_pts(inner_min, d_outer, deck_a, deck_b, chamf, seed_off + 10);

    difference() {
        union() {
            deck_plate_from_pts(pts, seed_off, wall_angle = 90, inner_min = inner_min);
            // Matching 42-deg beveled anti-lift wedge flanges with blunt 1.0mm flat top & >=4.5mm solid thickness (ZERO <0.5mm knife-edges!)
            if (PRINT_LAYOUT == "flat_pack") {
                translate([12.0, inner_min, FLOOR_T - 1.0])
                    rotate([90, 0, 90])
                        linear_extrude(height = deck_a - 20.0)
                            polygon([[0, 0], [4.2, 0], [4.2, 4.4], [3.1, 4.4], [0, 1.0]]);
                rotate([0, 0, 90]) mirror([0, 1, 0])
                    translate([12.0, inner_min, FLOOR_T - 1.0])
                        rotate([90, 0, 90])
                            linear_extrude(height = deck_b - 20.0)
                                polygon([[0, 0], [4.2, 0], [4.2, 4.4], [3.1, 4.4], [0, 1.0]]);
            }
            // Exposed broken steel girder stubs when battle-damaged (1mm bottom chamfer!)
            if (sev > 0.15) {
                g_ext = 17.0 + 3.0 * sev;
                for (gy = [inner_min + 15, inner_min + 36, inner_min + 54]) {
                    translate([deck_a - 16.5 + g_ext/2, gy, 0])
                        cuboid([g_ext, 4.4, FLOOR_T - 1.2], chamfer = 1.0, edges = BOTTOM, anchor = BOTTOM);
                }
                for (gx = [inner_min + 16, inner_min + 42]) {
                    translate([gx, deck_b - 16.5 + g_ext/2, 0])
                        cuboid([4.4, g_ext, FLOOR_T - 1.2], chamfer = 1.0, edges = BOTTOM, anchor = BOTTOM);
                }
            }
        }
        // Underside pointed 42-deg slide-in guide channels mating over the 16mm corbel ridges (ZERO flat ceiling!)
        if (PRINT_LAYOUT == "flat_pack") {
            deck_corbel_guide_grooves(deck_a, deck_b, wall_angle = 90, slide_angle = 45, seed_off = SEED + 11);
        }
    }
}

module styled_deck_angled(ang, deck_1, deck_2, tol, seed_off=291) {
    inner_min = (PRINT_LAYOUT == "flat_pack") ? (WALL_T + tol) : (WALL_T - 0.8);
    d_outer = WALL_T + DECK_DEPTH;
    sev = sev_clamped();
    pts = angled_deck_pts(ang, deck_1, deck_2, inner_min, d_outer, seed_off + 2);

    difference() {
        union() {
            deck_plate_from_pts(pts, seed_off, wall_angle = ang, inner_min = inner_min);
            // Matching 42-deg blunt-top anti-lift wedge flanges along both 120-deg walls (ZERO <0.5mm knife-edges!)
            if (PRINT_LAYOUT == "flat_pack") {
                translate([12.0, inner_min, FLOOR_T - 1.0])
                    rotate([90, 0, 90])
                        linear_extrude(height = deck_1 - 20.0)
                            polygon([[0, 0], [4.2, 0], [4.2, 4.4], [3.1, 4.4], [0, 1.0]]);
                rotate([0, 0, ang]) mirror([0, 1, 0])
                    translate([12.0, inner_min, FLOOR_T - 1.0])
                        rotate([90, 0, 90])
                            linear_extrude(height = deck_2 - 20.0)
                                polygon([[0, 0], [4.2, 0], [4.2, 4.4], [3.1, 4.4], [0, 1.0]]);
            }
            if (sev > 0.15) {
                g_ext = 17.0 + 3.0 * sev;
                for (gy = [inner_min + 16, inner_min + 44]) {
                    translate([deck_1 - 16.5 + g_ext/2, gy, 0])
                        cuboid([g_ext, 4.4, FLOOR_T - 1.2], chamfer = 1.0, edges = BOTTOM, anchor = BOTTOM);
                }
                rotate([0, 0, ang]) mirror([0, 1, 0]) {
                    for (gy = [inner_min + 16, inner_min + 44]) {
                        translate([deck_2 - 16.5 + g_ext/2, gy, 0])
                            cuboid([g_ext, 4.4, FLOOR_T - 1.2], chamfer = 1.0, edges = BOTTOM, anchor = BOTTOM);
                    }
                }
            }
        }
        if (PRINT_LAYOUT == "flat_pack") {
            deck_corbel_guide_grooves(deck_1, deck_2, wall_angle = ang, slide_angle = 60, seed_off = SEED + 201);
        }
    }
}

module deck_corbel_guide_grooves(deck_a, deck_b, wall_angle=90, slide_angle=45, seed_off=53) {
    // Pointed <=43-deg self-supporting underside V-gable channels (ZERO flat ceiling overhang!)
    L_A_approx = (wall_angle == 90) ? 196 : 128;
    L_B_approx = (wall_angle == 90) ? 136 : 138;
    edges_a = compute_bay_edges(13.5, L_A_approx - 8.0, seed_off + 5);
    edges_b = compute_bay_edges(13.5, L_B_approx - 8.0, seed_off + 47);
    for (px = edges_a) {
        if (px > 18 && px <= deck_a - 12) {
            translate([px, WALL_T + CORBEL_D - 6.6, -0.05])
                rotate([0, 0, slide_angle])
                    translate([-3.0, 0, 0])
                        prismoid(size1=[14.6, 5.0], size2=[9.8, 0.02], h=2.75, anchor=BOTTOM);
        }
    }
    rotate([0, 0, wall_angle]) mirror([0, 1, 0]) {
        for (px = edges_b) {
            if (px > 18 && px <= deck_b - 12) {
                translate([px, WALL_T + CORBEL_D - 6.6, -0.05])
                    rotate([0, 0, slide_angle])
                        translate([-3.0, 0, 0])
                            prismoid(size1=[14.6, 5.0], size2=[9.8, 0.02], h=2.75, anchor=BOTTOM);
            }
        }
    }
}

module deck_plate_from_pts(pts, seed_off, wall_angle=90, inner_min=7.35) {
    sev = sev_clamped();
    union() {
        difference() {
            union() {
                // Analytical BOSL2 offset_sweep with 1.0mm 45-deg bottom elephant's-foot chamfer (0% vertical bed edge, 1ms!)
                offset_sweep(pts, height = FLOOR_T, bottom = os_chamfer(width = 1.0));
                // Faction-specific BOSL2 top deck texture (hex_grid, diamonds, wave_ribs, etc.)
                if (is_final()) {
                    intersection() {
                        linear_extrude(height = FLOOR_T + 0.8) offset(r = -1.6) polygon(pts);
                        style_deck_surface_add(inner_min, wall_angle, seed_off);
                    }
                }
            }

            // Battle-damaged stepped spall cut cleanly from outer courtyard top edge (offset from curb base z=2.9!)
            if (sev > 0.10) {
                translate([0, 0, FLOOR_T - 0.85])
                    linear_extrude(height = 1.6)
                        difference() {
                            offset(r = 2.0) polygon(pts);
                            offset(r = -(0.6 + 1.8 * sev)) polygon(pts);
                            translate([-200, -10]) square([450, inner_min + 16.0]);
                            rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                                translate([-200, -10]) square([450, inner_min + 16.0]);
                        }
            }

            // 1-inch (25.4mm) tactical reference V-grooves offset 0.08mm in Z (zero crossing pinch-edge non-manifoldness!)
            translate([0, 0, FLOOR_T - 0.58]) {
                for (x = [-76.2 : 25.4 : 152.4]) {
                    translate([x, -10, 0]) rotate([0, 0, 90]) core_v_groove_x(165, 0.9, 0.62);
                }
            }
            translate([0, 0, FLOOR_T - 0.50]) {
                for (y = [0 : 25.4 : 152.4]) {
                    translate([-85, y, 0]) core_v_groove_x(245, 0.9, 0.56);
                }
            }
            style_deck_surface_cut(inner_min, wall_angle, seed_off);
        }

        // Exposed courtyard-only stone/armor curb seated 0.75mm DEEP into slab (zero floating curbs or coplanar seam!)
        translate([0, 0, FLOOR_T - 1.75])
            if (sev <= 0.12) {
                deck_curb_shell(wall_angle, inner_min) polygon(pts);
            } else {
                n_curb = max(3, round(15 - 11 * sev));
                curb_w = max(14, 34 - 18 * sev);
                intersection() {
                    deck_curb_shell(wall_angle, inner_min) polygon(pts);
                    union() {
                        for (i = [0 : n_curb - 1]) {
                            cx = -80 + h01(i * 5.1, seed_off) * 260;
                            cy = 15 + h01(i * 7.3, seed_off + 13) * 140;
                            translate([cx, cy, -1])
                                rotate([0, 0, h01(i, seed_off + 29) * 180])
                                    cube([curb_w, 20, CURB_H + 5], center = true);
                        }
                    }
                }
            }
    }
}

module deck_curb_shell(wall_angle, inner_min) {
    union() {
        linear_extrude(height = CURB_H * 0.65 + 1.75)
            difference() {
                offset(r = -0.08) children();
                offset(r = -2.65) children();
                translate([-200, -10]) square([450, inner_min + 13.5]);
                rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                    translate([-200, -10]) square([450, inner_min + 13.5]);
            }
        translate([0, 0, CURB_H * 0.65 + 1.65])
            linear_extrude(height = CURB_H * 0.35 + 0.1)
                difference() {
                    offset(r = -0.55) children();
                    offset(r = -2.25) children();
                    translate([-200, -10]) square([450, inner_min + 13.5]);
                    rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                        translate([-200, -10]) square([450, inner_min + 13.5]);
                }
    }
}

// =================================================================================
// SHARED CORE GEOMETRY PRIMITIVES (SILLS, PLINTHS, SCARS, RUBBLE, PLAQUE SOCKETS)
// =================================================================================

module core_v_groove_x(len_x, w, d) {
    rotate([90, 0, 90])
        linear_extrude(height = len_x)
            polygon([[-w/2, d + 0.1], [w/2, d + 0.1], [0, 0]]);
}

module core_wall_plinth_core_x(len_x, max_h, double_sided=false, horizontal_grooves=true) {
    plinth_out = 2.0;
    plinth_in  = double_sided ? 2.0 : 1.5;
    ext_pts = (horizontal_grooves && is_final())
        ? _ashlar_side_pts(0, 13.0, max_h, -1)
        : [[0, max_h]];
    int_pts = (horizontal_grooves && is_final())
        ? _rev_list(_ashlar_side_pts(WALL_T, 13.0, max_h, 1))
        : [[WALL_T, max_h]];
    // Analytical 1.0mm 45-deg bottom elephant's-foot chamfer along both plinth faces!
    base_left = [[-plinth_out + 1.0, 0], [-plinth_out, 1.0], [-plinth_out, 3.8], [-0.9, 4.9], [-0.9, 7.2], [0, 8.1]];
    base_right = [[WALL_T, 8.1], [WALL_T + 0.9, 7.2], [WALL_T + 0.9, 4.9], [WALL_T + plinth_in, 3.8], [WALL_T + plinth_in, 1.0], [WALL_T + plinth_in - 1.0, 0]];
    rotate([90, 0, 90])
        linear_extrude(height = len_x)
            polygon(concat(base_left, ext_pts, int_pts, base_right));
}

function _ashlar_side_pts(y_wall, z_start, z_max, dir, i=0) =
    let(z = z_start + i * COURSE_H)
    (z >= z_max - 1.5) ? [[y_wall, z_max]] :
    concat([[y_wall, z - 0.55], [y_wall - dir * 0.52, z], [y_wall, z + 0.55]],
           _ashlar_side_pts(y_wall, z_start, z_max, dir, i + 1));

function _rev_list(lst) = [for (i = [len(lst) - 1 : -1 : 0]) lst[i]];

module core_sill_x(cx, sw, sz, both_sides=false) {
    depth = 1.35;
    drop  = 1.42; // Strictly <=43.5 deg underside bevel AND clears z=8.1 plinth crease!
    pts = both_sides
        ? [[0, -drop], [WALL_T, -drop], [WALL_T + depth, 0], [WALL_T + depth, 1.5], [WALL_T, 2.7], [0, 2.7], [-depth, 1.5], [-depth, 0]]
        : [[0, -drop], [WALL_T * 0.4, -drop], [WALL_T * 0.4, 2.7], [0, 2.7], [-depth, 1.5], [-depth, 0]];
    translate([cx - sw/2, 0, sz])
        rotate([90, 0, 90])
            linear_extrude(height = sw)
                polygon(pts);
}

// Standardized recessed 12x12mm kitbash plaque socket (41-deg pointed shield-hex bezel & pocket = ZERO overhang!)
module _plaque_shield_2d(w=12.4, h=15.0) {
    pt = w * 0.56; // Roof slope = 48.2 deg from horizontal (strictly <=41.8 deg overhang!)
    polygon([[0, -h/2], [w/2, -h/2 + pt], [w/2, h/2 - pt], [0, h/2], [-w/2, h/2 - pt], [-w/2, -h/2 + pt]]);
}

module kitbash_plaque_frame_add(cx, cz, y_face=0, dir=-1) {
    hull() {
        translate([cx, y_face - dir * 0.6, cz]) rotate([-dir * 90, 0, 0])
            linear_extrude(height = 0.2) _plaque_shield_2d(16.8, 20.6);
        translate([cx, y_face + dir * 2.0, cz]) rotate([-dir * 90, 0, 0])
            linear_extrude(height = 0.2) _plaque_shield_2d(12.8, 16.0);
    }
}

module kitbash_plaque_socket_cut(cx, cz, y_face=0, dir=-1) {
    translate([cx, y_face + dir * 2.1, cz])
        rotate([90, 0, 0])
            linear_extrude(height = 2.4, center = true)
                _plaque_shield_2d(10.6, 13.6);
}

// Sculpted battle scars + Chaos corruption craters (strictly below local roofline & clear of piers!)
module core_battle_scars_x(len_x, max_h, seed_off, both_sides=false, pier_xs=[], heights=[]) {
    sev = max(sev_clamped(), CHAOS_CORRUPTION * 0.85);
    if (sev > 0.08) {
        n_scars = max(2, floor(len_x / 20 * (0.20 + 1.85 * sev * sev)));
        for (i = [0 : n_scars]) {
            sx = 16 + h01(i * 4.7, seed_off) * (len_x - 32);
            sz = 18 + h01(i * 8.3, seed_off + 11) * max(10, max_h - 30);
            sr = (1.8 + h01(i * 6.1, seed_off + 23) * 3.8) * (0.45 + 0.75 * sev);
            h_loc = (len(heights) > 0) ? height_at_x(heights, len_x, sx) : max_h;
            // Keep strictly below local roofline (prevents roofline tetrahedron slivers!), clear of piers & deck rail!
            if (sz + sr < h_loc - 10.0 && (len(pier_xs) == 0 || _dist_to_nearest_pier(sx, pier_xs) > 11.5) && abs(sz - FLOOR_Z) > 9.0) {
                translate([sx, -1.0, sz])
                    rotate([-90, 0, h01(i * 3.3, seed_off) * 360])
                        cylinder(r1 = sr, r2 = 0.15, h = min(2.1, sr * 0.52 + 0.5), $fn = 5);
            }
            if (both_sides) {
                sx2 = 16 + h01(i * 5.3, seed_off + 41) * (len_x - 32);
                sz2 = 18 + h01(i * 9.1, seed_off + 53) * max(10, max_h - 30);
                sr2 = (1.6 + h01(i * 7.7, seed_off + 67) * 3.0) * (0.45 + 0.75 * sev);
                h_loc2 = (len(heights) > 0) ? height_at_x(heights, len_x, sx2) : max_h;
                if (sz2 + sr2 < h_loc2 - 10.0 && (len(pier_xs) == 0 || _dist_to_nearest_pier(sx2, pier_xs) > 11.5)) {
                    translate([sx2, WALL_T + 1.0, sz2])
                        rotate([90, 0, h01(i * 6.7, seed_off + 19) * 360])
                            cylinder(r1 = sr2, r2 = 0.15, h = min(2.1, sr2 * 0.52 + 0.5), $fn = 5);
                }
            }
        }
    }
}

// Z=0-grounded convex correlated rubble heaps with 1.0mm bottom elephant's-foot chamfer!
module core_correlated_rubble(bay_edges, heights, h_ceil, len_x, seed_off, max_out=9.5, max_h=11.4) {
    sev = sev_clamped();
    if (sev > 0.06) {
        n_bays = len(bay_edges) - 1;
        for (i = [0 : n_bays - 1]) {
            x0 = bay_edges[i];
            x1 = bay_edges[i + 1];
            bw = x1 - x0;
            cx = x0 + bw * (0.34 + h01(i * 4.3, seed_off) * 0.32);
            bh = height_at_x(heights, len_x, (x0 + x1) / 2.0);
            collapse_frac = min(1.0, max(0.0, (h_ceil - bh) / max(1.0, h_ceil - 30.0)));
            intensity = min(1.0, (0.12 + 0.88 * collapse_frac) * pow(sev, 0.85) * 1.15);

            if (intensity > 0.16 && cx > 12 && cx < len_x - 10) {
                mw = min(bw * 0.92, 10.0 + 22.0 * intensity);
                md = min(max_out, 3.6 + (max_out - 3.6) * intensity);
                mh = min(min(max_h, 11.4), 3.8 + 7.6 * intensity);

                hull() {
                    // 1.0mm inset base at z=0 -> full footprint at z=1.0 (exact 45-deg bottom chamfer!)
                    translate([cx - (mw - 2.0) * 0.50, -max(1.2, md * 0.88 - 1.0), 0]) cube([mw - 2.0, max(1.2, md * 0.88 - 1.0) + 1.8, 0.1]);
                    translate([cx - mw * 0.50, -1.0, 1.0]) cube([mw, 2.8, 0.4]);
                    translate([cx - mw * 0.34, -1.0, 1.0]) cube([mw * 0.68, 2.8, max(0.8, mh * 0.78 - 1.0)]);
                    translate([cx - mw * 0.44, -md * 0.88, 1.0]) cube([mw * 0.88, md * 0.88 + 1.8, 0.4]);
                }

                n_blk = floor(3 + 5 * intensity);
                for (b = [0 : n_blk - 1]) {
                    frac = b / max(1, n_blk - 1);
                    bx = cx + (h01(i * 11 + b * 3.7, seed_off + 29) - 0.5) * mw * 0.68;
                    by = -2.2 - h01(i * 13 + b * 4.1, seed_off + 37) * (md * (0.20 + 0.38 * frac));
                    bsx = 4.2 + h01(i * 17 + b * 5.1, seed_off + 43) * 4.0;
                    bsy = 3.2 + h01(i * 19 + b * 6.1, seed_off + 47) * 2.8;
                    bsz = min(mh - 0.5, (1.0 - 0.36 * frac) * (3.2 + h01(i * 23 + b * 7.1, seed_off + 53) * (mh * 0.72)));
                    rot_z = (h01(i * 29 + b * 8.3, seed_off + 59) - 0.5) * 75;
                    hull() {
                        translate([bx, by, 0.05]) rotate([0, 0, rot_z]) cube([bsx - 1.8, bsy - 1.8, 0.1], center = true);
                        translate([bx, by, 1.0])  rotate([0, 0, rot_z]) cube([bsx, bsy, 0.3], center = true);
                        translate([bx, by, max(1.8, bsz)]) rotate([0, 0, rot_z + 8]) cube([bsx * 0.70, bsy * 0.68, 0.6], center = true);
                    }
                }
            }
        }
    }
}

module core_fused_rubble(len_x, x_min, seed_off, max_out=6.5, max_h=10.5) {
    sev = sev_clamped();
    if (sev > 0.06) {
        step = 26.0;
        n = floor((len_x - x_min - 12) / step);
        for (i = [0 : n]) {
            if (h01(i * 4.9 + 2.1, seed_off + 3) > (0.68 - 0.58 * sev)) {
                cx = x_min + 14 + i * step + (h01(i * 3.1, seed_off) - 0.5) * 8;
                if (cx > x_min + 4 && cx < len_x - 10) {
                    mw = (9.0 + h01(i * 5.3, seed_off + 7) * 10.0) * (0.55 + 0.55 * sev);
                    md = 3.0 + h01(i * 6.7, seed_off + 13) * (max_out - 3.0) * (0.45 + 0.65 * sev);
                    mh = min(min(max_h, 10.5), (3.4 + h01(i * 7.9, seed_off + 19) * 6.8) * (0.40 + 0.72 * sev));
                    hull() {
                        translate([cx - (mw - 2.0)*0.50, -max(1.0, md*0.84 - 1.0), 0]) cube([mw - 2.0, max(1.0, md*0.84 - 1.0) + 1.6, 0.1]);
                        translate([cx - mw*0.50, -0.8, 1.0]) cube([mw, 2.4, 0.4]);
                        translate([cx - mw*0.32, -0.8, 1.0]) cube([mw*0.64, 2.4, max(0.8, mh * 0.72 - 1.0)]);
                        translate([cx - mw*0.44, -md*0.84, 1.0]) cube([mw*0.88, md*0.84 + 1.6, 0.4]);
                    }
                    n_b = floor(2 + 4 * sev);
                    for (b = [0 : n_b - 1]) {
                        frac = b / max(1, n_b - 1);
                        bx = cx + (h01(i * 11 + b * 3.7, seed_off + 29) - 0.5) * mw * 0.66;
                        by = -1.8 - h01(i * 13 + b * 4.1, seed_off + 37) * (md * (0.20 + 0.38 * frac));
                        bsx = 4.0 + h01(i * 17 + b * 5.1, seed_off + 43) * 3.4;
                        bsy = 3.0 + h01(i * 19 + b * 6.1, seed_off + 47) * 2.4;
                        bsz = min(mh - 0.4, (1.0 - 0.36 * frac) * (2.6 + h01(i * 23 + b * 7.1, seed_off + 53) * (mh * 0.68)));
                        rot_z = (h01(i * 29 + b * 8.3, seed_off + 59) - 0.5) * 75;
                        hull() {
                            translate([bx, by, 0.05]) rotate([0, 0, rot_z]) cube([bsx - 1.8, bsy - 1.8, 0.1], center = true);
                            translate([bx, by, 1.0])  rotate([0, 0, rot_z]) cube([bsx, bsy, 0.3], center = true);
                            translate([bx, by, max(1.8, bsz)]) rotate([0, 0, rot_z + 8]) cube([bsx * 0.70, bsy * 0.68, 0.6], center = true);
                        }
                    }
                }
            }
        }
    }
}

// =================================================================================
// 3-STAGE RUIN_SEVERITY HEIGHTFIELD & SPALLED ROOFLINE MASK ENGINE (0.0 -> 0.5 -> 1.0)
// =================================================================================

function _wing_base_h(t, x, len_x, h_start, h_ceil, h_end, prot_x, prot_h, breach_x, profile_mode) =
    (profile_mode == 1)
        ? (x < breach_x
            ? h_start + (h_ceil - h_start) * sin(min(1.0, x / max(1, prot_x)) * 180)
            : h_end + (BREACH_MAX_H - h_end) * max(0, 1 - (x - breach_x) / max(1, len_x - breach_x)))
    : (profile_mode == 2)
        ? (x <= prot_x - 8
            ? h_ceil - 4.0 * pow(x / max(1, prot_x), 1.5)
            : h_end + (h_ceil - h_end) * pow(max(0, 1 - (x - (prot_x - 8)) / max(1, len_x - (prot_x - 8))), 1.4))
    : (profile_mode == 3)
        ? (h_start * pow(max(0.01, 1 - t), 2.15) + h_end * (1 - pow(max(0.01, 1 - t), 2.15)))
    : (profile_mode == 4)
        ? (x < breach_x
            ? h_ceil - (h_ceil - prot_h - 2) * pow(sin(min(1.0, x / max(1, breach_x * 0.92)) * 180), 1.25)
            : h_end + (BREACH_MAX_H - h_end) * max(0, 1 - (x - breach_x) / max(1, len_x - breach_x)))
    : (profile_mode == 5)
        ? let(gx = min(prot_x * 0.50, 62.0), gable = h_ceil - abs(x - gx) * 0.85)
          (x < breach_x ? max(prot_h + 4, gable)
                        : h_end + (BREACH_MAX_H - h_end) * max(0, 1 - (x - breach_x) / max(1, len_x - breach_x)))
    : (profile_mode == 6)
        ? (x <= prot_x - 4
            ? h_ceil - 4.0
            : h_end + (BREACH_MAX_H - h_end) * max(0, 1 - (x - prot_x) / max(1, len_x - prot_x)))
        : h_start + (h_end - h_start) * pow(t, 1.10);

function _wing_steps(i, n, dx, len_x, h_start, h_ceil, min_tail_h, prot_x, prot_h, breach_x, pier_xs, profile_mode, seed_off) =
    i > n ? [] :
    let(
        x = i * dx,
        t = (n == 0) ? 1 : i / n,
        sev = sev_clamped(),
        ruin_h = _wing_base_h(t, x, len_x, h_start, h_ceil, min_tail_h, prot_x, prot_h, breach_x, profile_mode),
        d_pier = _dist_to_nearest_pier(x, pier_xs),
        lower_cap = (x <= prot_x) ? max(min_tail_h, prot_h) : min_tail_h,
        upper_cap = (x >= breach_x) ? min(h_ceil, BREACH_MAX_H) : h_ceil,

        intact_h = (x < breach_x)
            ? ((profile_mode == 5)
                ? max(h_ceil * 0.78, h_ceil - abs(x - min(prot_x * 0.50, 62.0)) * 0.50)
                : (h_ceil - 2.0))
            : (BREACH_MAX_H - 2.0),

        pier_r = h01(round(x / 18.0) * 5.7 + 3.1, seed_off + 113),
        shatter_bay = lower_cap + h01(floor(i / 2) * 4.3, seed_off + 77) * 9.0,
        shatter_pier_top = (x < breach_x - 4)
            ? (lower_cap + (h_ceil - lower_cap) * (0.28 + 0.62 * pier_r))
            : min(BREACH_MAX_H, 22.0 + 18.0 * pier_r),
        shatter_h = (d_pier < 7.5)
            ? (shatter_bay + (shatter_pier_top - shatter_bay) * (1.0 - d_pier / 7.5))
            : shatter_bay,

        base_h = (sev <= 0.5)
            ? (intact_h + (ruin_h - intact_h) * (sev / 0.5))
            : (ruin_h + (shatter_h - ruin_h) * ((sev - 0.5) / 0.5)),

        fang_scale = (sev <= 0.5) ? (sev / 0.5) : 1.0,
        fang_amp = ((profile_mode == 3) ? (22.0 + 16.0 * sev)
                  : (profile_mode == 5 || profile_mode == 6) ? (2.0 + 10.0 * max(0, sev - 0.5))
                  : (profile_mode == 2) ? (4.0  + 8.0  * sev)
                  :                       (10.0 + 14.0 * sev)) * fang_scale,
        spire_boost = (d_pier < 7.5 && x < breach_x - 4 && sev <= 0.75)
            ? (1.0 - d_pier / 7.5) * fang_amp * (1.0 - max(0, sev - 0.5) * 1.5)
            : -((d_pier > 10 && x < breach_x - 4 && profile_mode != 2 && profile_mode != 5 && profile_mode != 6) ? (8.0 * sev) : 0),
        noise_amp = (profile_mode == 5 || profile_mode == 6) ? (0.25 + 0.55 * max(0, sev - 0.5)) : (profile_mode == 2 ? 0.45 : 1.0),
        coarse_n = (sev <= 0.05) ? 0 : (h01(floor(i / 2) * 3.7 + 1.3, seed_off) - 0.5) * 24.0 * sev * noise_amp,
        fine_n   = (sev <= 0.05) ? 0 : (h01(i * 5.9 + 2.7, seed_off + 31) - 0.5) * 11.0 * sev * noise_amp,
        raw_h = base_h + spire_boost + coarse_n + fine_n,
        snapped = (sev <= 0.05) ? raw_h : round(raw_h / RUIN_STEP_H) * RUIN_STEP_H,
        clamped = (i == 0) ? min(h_start, h_ceil) : max(lower_cap, min(upper_cap, snapped))
    )
    concat([clamped], _wing_steps(i + 1, n, dx, len_x, h_start, h_ceil, min_tail_h, prot_x, prot_h, breach_x, pier_xs, profile_mode, seed_off));

function compute_wing_heights(len_x, h_start, h_ceil, min_tail_h, prot_x, prot_h, breach_x, pier_xs, profile_mode, seed_off) =
    let(n = max(8, round(len_x / 5.0)), dx = len_x / n)
    _wing_steps(0, n, dx, len_x, h_start, h_ceil, min_tail_h, prot_x, prot_h, breach_x, pier_xs, profile_mode, seed_off);

function _linear_base_h(t, h_ceil, macro) =
    (macro == 1) ? 22 + (h_ceil - 22) * pow(max(0, 1 - abs(t - 0.26) / (t < 0.26 ? 0.34 : 0.78)), 1.15)
  : (macro == 2) ? 22 + (h_ceil - 22) * pow(max(0, 1 - abs(t - 0.74) / (t > 0.74 ? 0.34 : 0.78)), 1.15)
  : (macro == 3) ? let(p1 = exp(-pow((t - 0.25)/0.16, 2)), p2 = exp(-pow((t - 0.75)/0.16, 2)), cr = 0.58 * exp(-pow((t - 0.50)/0.13, 2)))
                   22 + (h_ceil - 22) * max(0.05, min(1.0, p1 + p2 - cr))
  : (macro == 4) ? (t > 0.16 && t < 0.84 ? h_ceil - 3.0 : 28.0)
  : (macro == 5) ? 62 + 32 * exp(-pow((t - 0.50) / 0.38, 2))
                 : max(22, h_ceil - abs(t - 0.50) * 2.15 * (h_ceil - 22));

function compute_linear_wall_heights(len_x, h_ceil, macro, pier_xs, seed_off) =
    let(n = max(16, round(len_x / 5.0)), dx = len_x / n, sev = sev_clamped())
    [for (i = [0 : n])
        let(
            x = i * dx, t = i / n,
            ruin_h = _linear_base_h(t, h_ceil, macro),
            d_pier = _dist_to_nearest_pier(x, pier_xs),
            upper_cap = (t < 0.13 || t > 0.87) ? min(h_ceil, BREACH_MAX_H) : h_ceil,
            intact_h = (t < 0.13 || t > 0.87) ? (BREACH_MAX_H - 2.0) :
                       ((macro == 0) ? max(h_ceil * 0.72, h_ceil - abs(t - 0.50) * 0.95 * (h_ceil - 44)) : (h_ceil - 2.0)),
            pier_r = h01(round(x / 20.0) * 6.3 + 1.7, seed_off + 127),
            shatter_bay = 22.0 + h01(floor(i / 2) * 5.1, seed_off + 89) * 14.0,
            shatter_pier_top = (t >= 0.14 && t <= 0.86) ? (56.0 + (h_ceil - 62.0) * (0.25 + 0.72 * pier_r)) : min(BREACH_MAX_H, 24.0 + 16.0 * pier_r),
            shatter_h = (d_pier < 7.5) ? (shatter_bay + (shatter_pier_top - shatter_bay) * (1.0 - d_pier / 7.5)) : shatter_bay,
            base_h = (sev <= 0.5) ? (intact_h + (ruin_h - intact_h) * (sev / 0.5)) : (ruin_h + (shatter_h - ruin_h) * ((sev - 0.5) / 0.5)),
            fang_scale = (sev <= 0.5) ? (sev / 0.5) : (1.0 - (sev - 0.5) * 1.4),
            fang_amp = ((macro == 5) ? (38.0 + 14.0 * sev) : (macro == 0 || macro == 4) ? 2.0 : (8.0 + 12.0 * sev)) * max(0, fang_scale),
            spire_boost = (d_pier < 7.5 && base_h > 48) ? (1.0 - d_pier / 7.5) * fang_amp : 0,
            noise_amp = (macro == 0 || macro == 4) ? (0.28 + 0.55 * max(0, sev - 0.5)) : 1.0,
            coarse_n = (sev <= 0.05) ? 0 : (h01(floor(i / 2) * 3.7 + 1.3, seed_off) - 0.5) * 20.0 * sev * noise_amp,
            fine_n   = (sev <= 0.05) ? 0 : (h01(i * 5.9 + 2.7, seed_off + 31) - 0.5) * 10.0 * sev * noise_amp,
            raw_h = base_h + spire_boost + coarse_n + fine_n,
            snapped = (sev <= 0.05) ? raw_h : round(raw_h / RUIN_STEP_H) * RUIN_STEP_H
        )
        max(20.0, min(upper_cap, snapped))
    ];

function _barricade_base_h(t, h_peak, macro) =
    (macro == 1) ? 16 + (h_peak - 16) * pow(max(0, 1 - pow(max(0, t - 0.15) / 0.88, 1.2)), 1.1)
  : (macro == 2) ? 16 + (h_peak - 16) * pow(max(0, 1 - pow(max(0, 0.85 - t) / 0.88, 1.2)), 1.1)
  : (macro == 3) ? 18 + (h_peak - 18) * max(0.0, min(1.0, exp(-pow((t-0.22)/0.19,2)) + exp(-pow((t-0.78)/0.19,2)) - 0.5*exp(-pow((t-0.50)/0.14,2))))
  : (macro == 4) ? (t > 0.08 && t < 0.92 ? h_peak - 2.0 : 24.0)
                 : 18 + (h_peak - 18) * max(0, 1 - pow(abs(t - 0.50) / 0.54, 1.4));

function compute_barricade_heights(len_x, h_peak, macro, pier_xs, seed_off) =
    let(n = max(12, round(len_x / 5.0)), dx = len_x / n, sev = sev_clamped())
    [for (i = [0 : n])
        let(
            x = i * dx, t = i / n,
            ruin_h = _barricade_base_h(t, h_peak, macro),
            d_pier = _dist_to_nearest_pier(x, pier_xs),
            intact_h = h_peak - 1.5,
            pier_r = h01(round(x / 20.0) * 5.1, seed_off + 97),
            shatter_bay = 16.0 + h01(floor(i / 2) * 3.9, seed_off + 71) * 6.0,
            shatter_h = (d_pier < 6.0) ? (shatter_bay + ((28.0 + 14.0 * pier_r) - shatter_bay) * (1.0 - d_pier / 6.0)) : shatter_bay,
            base_h = (sev <= 0.5) ? (intact_h + (ruin_h - intact_h) * (sev / 0.5)) : (ruin_h + (shatter_h - ruin_h) * ((sev - 0.5) / 0.5)),
            spire_boost = (d_pier < 6.0 && base_h > 26 && macro != 4 && sev > 0.10 && sev <= 0.65) ? (1.0 - d_pier / 6.0) * 4.5 * min(1.0, sev / 0.5) : 0,
            noise_amp = (macro == 4) ? (0.25 + 0.55 * max(0, sev - 0.5)) : 1.0,
            coarse_n = (sev <= 0.05) ? 0 : (h01(floor(i / 2) * 3.7 + 1.3, seed_off) - 0.5) * 10.0 * sev * noise_amp,
            fine_n   = (sev <= 0.05) ? 0 : (h01(i * 5.9 + 2.7, seed_off + 31) - 0.5) * 5.5 * sev * noise_amp,
            raw_h = base_h + spire_boost + coarse_n + fine_n,
            snapped = (sev <= 0.05) ? raw_h : round(raw_h / RUIN_STEP_H) * RUIN_STEP_H
        )
        max(16.0, min(h_peak, snapped))
    ];

function height_at_x(heights, len_x, x) =
    let(n = len(heights) - 1, idx = min(n, max(0, round(x / len_x * n))))
    heights[idx];

function _apply_crenellations(heights, seed_off) =
    [for (i = [0 : len(heights) - 1])
        (i == 0 || i == len(heights) - 1) ? heights[i] :
        (heights[i] > 32 && (i % 3 == 1) && (RUIN_SEVERITY <= 0.12 || h01(i * 5.1, seed_off + 201) > 0.15))
            ? max(20.0, heights[i] - 7.5)
            : heights[i]
    ];

function _jagged_poly_pts(heights, dx, i=0) =
    i >= len(heights) - 1 ? [[(len(heights) - 1) * dx, heights[len(heights) - 1]]] :
    let(
        x0 = i * dx, x1 = (i + 1) * dx,
        h0 = heights[i], h1 = heights[i + 1],
        diff = h1 - h0, ch = min(1.8, abs(diff) * 0.35)
    )
    (diff < -0.1) ? concat([[x0, h0], [x1 - ch, h0], [x1, h0 - ch]], _jagged_poly_pts(heights, dx, i + 1)) :
    (diff > 0.1)  ? concat([[x0, h0], [x0 + ch, h0 + ch], [x0 + ch, h1]], _jagged_poly_pts(heights, dx, i + 1)) :
                    concat([[x0, h0]], _jagged_poly_pts(heights, dx, i + 1));

function _spall_heights(heights, seed_off, amp=3.0) =
    let(sev = sev_clamped())
    (sev <= 0.08) ? heights :
    [for (i = [0 : len(heights) - 1])
        let(
            h0 = heights[i],
            drop = (i == 0) ? 0 :
                (h01(i * 7.1 + 1.9, seed_off) > (0.62 - 0.24 * sev)
                    ? round(h01(i * 4.3, seed_off + 17) * amp * (1.35 * sev) / 1.5) * 1.5
                    : 0),
            safe_floor = (h0 >= FLOOR_Z + 8.0) ? (FLOOR_Z + 6.2) : 14.0
        )
        max(safe_floor, h0 - drop)
    ];

module core_ruin_mask_2d(heights, len_x, extend_left=true) {
    n = len(heights) - 1;
    dx = len_x / n;
    top_pts = _jagged_poly_pts(heights, dx);
    left_base = extend_left
        ? [[-22, -2], [-22, heights[0]]]
        : [[1.0, 0], [0, 1.0], [0, heights[0]]];
    right_base = [[len_x, heights[n]], [len_x, 1.0], [len_x - 1.0, 0]];
    polygon(points = concat(left_base, top_pts, right_base));
}

module core_spalled_mask_3d(heights, len_x, seed_off, extend_left=true, spall_amp=3.0, crenellated=false) {
    h_eff = crenellated ? _apply_crenellations(heights, seed_off) : heights;
    h_ext = _spall_heights(h_eff, seed_off + 11, amp = spall_amp);
    h_int = _spall_heights(h_eff, seed_off + 37, amp = spall_amp * 0.85);
    union() {
        translate([0, 2.2, 0]) rotate([90, 0, 0]) linear_extrude(height = 27.2) core_ruin_mask_2d(h_ext, len_x, extend_left);
        translate([0, WALL_T - 2.0, 0]) rotate([90, 0, 0]) linear_extrude(height = WALL_T - 3.6) core_ruin_mask_2d(h_eff, len_x, extend_left);
        translate([0, WALL_T + 28, 0]) rotate([90, 0, 0]) linear_extrude(height = 30.2) core_ruin_mask_2d(h_int, len_x, extend_left);
    }
}

// =================================================================================
// LAYER 2 STYLE HOOK DISPATCHERS (Delegates cleanly to styles/<BASE_STYLE>.scad)
// =================================================================================

module style_wall_skin(len_x, max_h, bay_edges, heights, double_sided=false, seed_off=42) {
    if      (BASE_STYLE == "tau")     tau_wall_skin(len_x, max_h, bay_edges, double_sided, seed_off);
    else if (BASE_STYLE == "admech")  admech_wall_skin(len_x, max_h, bay_edges, double_sided, seed_off);
    else if (BASE_STYLE == "necron")  necron_wall_skin(len_x, max_h, bay_edges, double_sided, seed_off);
    else if (BASE_STYLE == "ork")     ork_wall_skin(len_x, max_h, bay_edges, double_sided, seed_off);
    else if (BASE_STYLE == "chaos")   chaos_wall_skin(len_x, max_h, bay_edges, double_sided, seed_off);
    else if (BASE_STYLE == "aeldari") aeldari_wall_skin(len_x, max_h, bay_edges, double_sided, seed_off);
    else                              gothic_wall_skin(len_x, max_h, bay_edges, double_sided, seed_off);
}

module style_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided=false, seed_off=42) {
    if      (BASE_STYLE == "tau")     tau_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "admech")  admech_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "necron")  necron_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "ork")     ork_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "chaos")   chaos_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "aeldari") aeldari_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided, seed_off);
    else                              gothic_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided, seed_off);
}

module style_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided=false, seed_off=42) {
    if      (BASE_STYLE == "tau")     tau_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "admech")  admech_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "necron")  necron_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "ork")     ork_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "chaos")   chaos_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "aeldari") aeldari_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided, seed_off);
    else                              gothic_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided, seed_off);
}

module style_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off=42) {
    if      (BASE_STYLE == "tau")     tau_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off);
    else if (BASE_STYLE == "admech")  admech_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off);
    else if (BASE_STYLE == "necron")  necron_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off);
    else if (BASE_STYLE == "ork")     ork_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off);
    else if (BASE_STYLE == "chaos")   chaos_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off);
    else if (BASE_STYLE == "aeldari") aeldari_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off);
    else                              gothic_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off);
}

module style_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    if      (BASE_STYLE == "tau")     tau_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "admech")  admech_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "necron")  necron_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "ork")     ork_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "chaos")   chaos_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "aeldari") aeldari_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else                              gothic_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
}

module style_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    if      (BASE_STYLE == "tau")     tau_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "admech")  admech_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "necron")  necron_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "ork")     ork_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "chaos")   chaos_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else if (BASE_STYLE == "aeldari") aeldari_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
    else                              gothic_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided, seed_off);
}

module style_barricade_bay_cut(bx, h_loc, seed_off=42) {
    if      (BASE_STYLE == "tau")     tau_barricade_bay_cut(bx, h_loc, seed_off);
    else if (BASE_STYLE == "admech")  admech_barricade_bay_cut(bx, h_loc, seed_off);
    else if (BASE_STYLE == "necron")  necron_barricade_bay_cut(bx, h_loc, seed_off);
    else if (BASE_STYLE == "ork")     ork_barricade_bay_cut(bx, h_loc, seed_off);
    else if (BASE_STYLE == "chaos")   chaos_barricade_bay_cut(bx, h_loc, seed_off);
    else if (BASE_STYLE == "aeldari") aeldari_barricade_bay_cut(bx, h_loc, seed_off);
    else                              gothic_barricade_bay_cut(bx, h_loc, seed_off);
}

module style_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    if      (BASE_STYLE == "tau")     tau_buttress(max_h, compact, cap_z, seed_off);
    else if (BASE_STYLE == "admech")  admech_buttress(max_h, compact, cap_z, seed_off);
    else if (BASE_STYLE == "necron")  necron_buttress(max_h, compact, cap_z, seed_off);
    else if (BASE_STYLE == "ork")     ork_buttress(max_h, compact, cap_z, seed_off);
    else if (BASE_STYLE == "chaos")   chaos_buttress(max_h, compact, cap_z, seed_off);
    else if (BASE_STYLE == "aeldari") aeldari_buttress(max_h, compact, cap_z, seed_off);
    else                              gothic_buttress(max_h, compact, cap_z, seed_off);
}

module style_corner_pier(h, angle_deg=90, style_idx=0, seed_off=42) {
    if      (BASE_STYLE == "tau")     tau_corner_pier(h, angle_deg, style_idx, seed_off);
    else if (BASE_STYLE == "admech")  admech_corner_pier(h, angle_deg, style_idx, seed_off);
    else if (BASE_STYLE == "necron")  necron_corner_pier(h, angle_deg, style_idx, seed_off);
    else if (BASE_STYLE == "ork")     ork_corner_pier(h, angle_deg, style_idx, seed_off);
    else if (BASE_STYLE == "chaos")   chaos_corner_pier(h, angle_deg, style_idx, seed_off);
    else if (BASE_STYLE == "aeldari") aeldari_corner_pier(h, angle_deg, style_idx, seed_off);
    else                              gothic_corner_pier(h, angle_deg, style_idx, seed_off);
}

module style_deck_surface_add(inner_min, wall_angle, seed_off) {
    if      (BASE_STYLE == "tau")     tau_deck_surface_add(inner_min, wall_angle, seed_off);
    else if (BASE_STYLE == "admech")  admech_deck_surface_add(inner_min, wall_angle, seed_off);
    else if (BASE_STYLE == "necron")  necron_deck_surface_add(inner_min, wall_angle, seed_off);
    else if (BASE_STYLE == "ork")     ork_deck_surface_add(inner_min, wall_angle, seed_off);
    else if (BASE_STYLE == "chaos")   chaos_deck_surface_add(inner_min, wall_angle, seed_off);
    else if (BASE_STYLE == "aeldari") aeldari_deck_surface_add(inner_min, wall_angle, seed_off);
    else                              gothic_deck_surface_add(inner_min, wall_angle, seed_off);
}

module style_deck_surface_cut(inner_min, wall_angle, seed_off) {
    if      (BASE_STYLE == "tau")     tau_deck_surface_cut(inner_min, wall_angle, seed_off);
    else if (BASE_STYLE == "admech")  admech_deck_surface_cut(inner_min, wall_angle, seed_off);
    else if (BASE_STYLE == "necron")  necron_deck_surface_cut(inner_min, wall_angle, seed_off);
    else if (BASE_STYLE == "ork")     ork_deck_surface_cut(inner_min, wall_angle, seed_off);
    else if (BASE_STYLE == "chaos")   chaos_deck_surface_cut(inner_min, wall_angle, seed_off);
    else if (BASE_STYLE == "aeldari") aeldari_deck_surface_cut(inner_min, wall_angle, seed_off);
    else                              gothic_deck_surface_cut(inner_min, wall_angle, seed_off);
}

module style_perimeter_clutter(bay_edges, heights, h_ceil, len_x, seed_off, max_out=9.5, max_h=11.4) {
    core_correlated_rubble(bay_edges, heights, h_ceil, len_x, seed_off, max_out, max_h);
}

module style_roofline_mask(heights, len_x, seed_off, extend_left=true, crenellated=false) {
    amp = (BASE_STYLE == "tau" || BASE_STYLE == "necron" || BASE_STYLE == "aeldari") ? 1.8 : 3.2;
    core_spalled_mask_3d(heights, len_x, seed_off, extend_left, spall_amp = amp, crenellated = crenellated);
}

// =================================================================================
// OFFICIAL 11TH EDITION FOOTPRINT TEMPLATES & PREVIEWS
// =================================================================================

function footprint_dims(shape) =
    (shape == "large_rect")  ? [292.1, 177.8] : // 11.5" x 7"
    (shape == "angled_poly") ? [292.1, 203.2] : // 11.5" x 8"
    (shape == "medium_rect") ? [152.4, 101.6] : // 6" x 4"
    (shape == "long_strip")  ? [254.0,  63.5] : // 10" x 2.5"
                               [152.4,  50.8];  // 6" x 2"

module footprint_2d(shape) {
    d = footprint_dims(shape);
    if (shape == "angled_poly") {
        polygon([[0, 0], [d[0], 0], [d[0], 130.0], [218.0, d[1]], [0, d[1]]]);
    } else {
        square(d);
    }
}

module footprint_preview(shape) {
    translate([0, 0, -0.8]) linear_extrude(height = 0.8) footprint_2d(shape);
}

module template_2d(shape) {
    if (TEMPLATE_STYLE == "frame") {
        difference() { footprint_2d(shape); offset(r = -12.0) footprint_2d(shape); }
    } else {
        footprint_2d(shape);
    }
}

module dovetail_tabs_2d(mid_x, h, include_mid=false) {
    ys = include_mid ? [6.0, h / 2, h - 6.0] : [6.0, h - 6.0];
    for (cy = ys) {
        translate([mid_x, cy]) polygon([[-1, -2.5], [7, -4.2], [7, 4.2], [-1, 2.5]]);
    }
}

module build_footprint_template(shape) {
    d = footprint_dims(shape);
    mid_x = d[0] / 2;
    use_mid_tab = (TEMPLATE_STYLE == "solid" && d[1] > 80);
    if (!SPLIT_TEMPLATE) {
        linear_extrude(height = TEMPLATE_THICKNESS) template_2d(shape);
    } else {
        linear_extrude(height = TEMPLATE_THICKNESS)
            union() {
                intersection() { template_2d(shape); square([mid_x, d[1] + 2]); }
                dovetail_tabs_2d(mid_x, d[1], use_mid_tab);
            }
        translate([12, 0, 0])
            linear_extrude(height = TEMPLATE_THICKNESS)
                difference() {
                    intersection() { template_2d(shape); translate([mid_x, -1]) square([d[0] - mid_x + 2, d[1] + 2]); }
                    offset(r = 0.25) dovetail_tabs_2d(mid_x, d[1], use_mid_tab);
                }
    }
}
