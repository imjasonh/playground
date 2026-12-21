// AUTO-GENERATED SINGLE-FILE MAKERWORLD BUNDLE from scad/terrain_main.scad
// Edit modular sources under scad/ and regenerate via: python3 bundle_makerworld.py

/* =================================================================================
   WARHAMMER 40,000 (11TH EDITION) MULTI-FACTION BOSL2 TERRAIN GENERATOR (v7)
   All 5 Event Companion footprint archetypes + printable dovetail templates
   7 Faction Base Styles | 4 Stackable Overlays | Wobble-Free Unglued Deck Joint
   100% Manifold (Manifold backend) | Support-Free FDM (<=45 deg) | 220x220mm Bed
   Requires BOSL2 (tested against BelfrySCAD/BOSL2 commit e3d3317)
   ================================================================================= */

include <BOSL2/std.scad>
include <BOSL2/walls.scad>
include <BOSL2/beziers.scad>
include <BOSL2/isosurface.scad>

/* [Archetype, Style & Detail] */
// Select which 11th Edition terrain piece or footprint template to generate
PIECE_TYPE = "large_L_ruin"; // [large_L_ruin, angled_center_ruin, medium_corner_ruin, long_wall_strip, short_light_barricade, footprint_template]

// Base faction architectural style (decoupled from 11th Ed rules skeleton!)
BASE_STYLE = "gothic"; // [gothic, tau, admech, necron, ork, chaos, aeldari]

// "draft" = fast interactive preview (<3s, disables wall heightfield textures); "final" = full BOSL2 surface relief for STL export
DETAIL_MODE = "final"; // [draft, final]

// Mirror geometry left-to-right (use for symmetric boards and angled center pairs)
MIRROR_PIECE = false;

// "assembled" = preview; "flat_pack" = deck nested flat beside walls (support-free FDM <=220x220mm)
PRINT_LAYOUT = "flat_pack"; // [assembled, flat_pack]

// Export both parts together, or isolate walls/deck for separate print plates
PRINT_PART = "all"; // [all, walls_only, deck_only]

// Show official 11th Ed footprint boundary as translucent ghost in OpenSCAD preview (ignored in STL)
INCLUDE_FOOTPRINT_PREVIEW = true;

/* [Procedural Controls] */
// Random seed drives bay graph, macro silhouette, corner pier, rubble & overlay placement
SEED = 42; // [1:1:9999]

// Controls overall devastation: 0.0 = mostly intact building, 0.5 = battle-damaged ruin, 1.0 = shattered shell (barely standing!)
RUIN_SEVERITY = 0.50; // [0.0:0.05:1.0]

// Seal ground-floor windows for 11th Ed tournament Solid LoS (false = realistic open windows)
SOLID_GROUND_WINDOWS = false;

// Add riveted steel access ladder inside two-story ruins (support-free 45-deg rungs)
ADD_ACCESS_LADDER = true;

// Grounded exterior base rubble along outer wall faces (never steals interior staging space)
ADD_EXTERIOR_RUBBLE = true;

// Standardized 12x12mm recessed mounting socket on exterior spandrel for glued plastic bits / emblems
ADD_PLAQUE_SOCKETS = true;

/* [Stackable Overlays (0.0 = Off, 1.0 = Heavy)] */
// Tyranid biomass creep mounds (BOSL2 metaballs), chitin spore chimneys & climbing tendrils
TYRANID_INFESTATION = 0.0; // [0.0:0.1:1.0]

// Gnarled bezier roots gripping plinths, >=45 deg climbing vines & rough moss cushions
JUNGLE_OVERGROWTH = 0.0; // [0.0:0.1:1.0]

// Artillery shell craters, 8-pointed Chaos star plaques & blunted roofline spikes (>=2.4mm tips)
CHAOS_CORRUPTION = 0.0; // [0.0:0.1:1.0]

// Crooked bolted scrap armor plates, corrugated wave_ribs lean-tos & sawtooth "dag" trim
ORK_LOOTING = 0.0; // [0.0:0.1:1.0]

/* [11th Edition Rules Dimensions (mm)] */
// Upper floor height: 82mm (> 76.2mm / 3") triggers Plunging Fire & clears tall ground models
FLOOR_Z = 82.0; // [78:1:96]

// Unobstructed upper deck depth (65mm comfortably holds 32mm, 40mm, and 50mm bases)
DECK_DEPTH = 65.0; // [50:1:75]

// Maximum height of vehicle-crossable breach sections & Light terrain (must stay <= 50.8mm / 2")
BREACH_MAX_H = 46.0; // [36:1:49]

// Maximum wall height at fortified corners
CORNER_H = 148.0; // [125:1:170]

/* [Print Tuning & Tolerances] */
WALL_T = 7.2;          // Structural wall thickness
FLOOR_T = 4.5;         // Drop-in upper deck thickness
FIT_TOL = 0.35;        // Clearance between slide-in deck and walls in flat_pack mode
CURB_H = 3.0;          // Low exposed-edge deck curb (clears overhanging weapons/cloaks)
$fn = (DETAIL_MODE == "final") ? 24 : 14;

/* [Footprint Template Options] */
FOOTPRINT_SHAPE = "large_rect"; // [large_rect, angled_poly, medium_rect, long_strip, short_strip]
TEMPLATE_STYLE = "frame"; // [frame, solid]
TEMPLATE_THICKNESS = 1.4; // [1.0:0.2:2.4]
SPLIT_TEMPLATE = false;

// --- MODULAR 3-LAYER INCLUDES ---

// >>>>>>>>>> BEGIN BUNDLED: scad/core_11e.scad >>>>>>>>>>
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

                    // Battle scars + Chaos corruption craters (strictly y<=1.1mm & clear of piers!)
                    core_battle_scars_x(len_x, h_ceil, seed_off + 43, both_sides = false, pier_xs = bay_edges);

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

                    core_battle_scars_x(len_x, max_h, seed_off + 37, both_sides = true, pier_xs = bay_edges);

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
                core_battle_scars_x(len_x, h_peak, seed_off + 17, both_sides = true, pier_xs = bay_edges);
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
    // 1) Continuous 45-deg ledger beam along deck span (embedded 1.4mm into interior wall)
    translate([0, WALL_T - 1.4, z_ledg])
        rotate([90, 0, 90])
            linear_extrude(height = deck_len)
                polygon([
                    [0, 0], [LEDGE_W + 1.4, 0], [LEDGE_W + 1.4, -2.0],
                    [LEDGE_W - 0.6, -4.0], [LEDGE_W - 1.8, -5.0],
                    [2.4, -(LEDGE_W + 2.4)], [0, -(LEDGE_W + 2.4)]
                ]);

    // 2) Deep 16mm corbel brackets + tapered horizontal guide ridges on corbel tops
    for (px = bay_edges) {
        if (px <= deck_len - 8) {
            translate([px, WALL_T - 1.4, z_ledg]) {
                // Sculpted 45-deg self-supporting corbel bracket (16mm projection)
                translate([-6.0, 0, 0])
                    rotate([90, 0, 90])
                        linear_extrude(height = 12.0)
                            polygon([
                                [0, 0], [CORBEL_D + 1.4, 0], [CORBEL_D + 1.4, -2.4],
                                [CORBEL_D - 1.6, -5.4], [CORBEL_D - 4.4, -7.8],
                                [6.5, -14.8], [0, -21.2]
                            ]);
                // Tapered anti-wobble guide ridge on top of corbel (45-deg trapezoidal cross-section, prints 100% support-free!)
                if (PRINT_LAYOUT == "flat_pack") {
                    translate([0, CORBEL_D - 5.2, -0.1])
                        rotate([0, 0, slide_angle])
                            prismoid(size1=[7.6, 4.4], size2=[5.2, 2.2], h=2.1, anchor=BOTTOM);
                }
            }
        }
        // Flush interior pilaster rib framing each bay (zero staging interference!)
        if (px < deck_len + 20) {
            translate([px - 4.2, WALL_T - 1.4, 0])
                cube([8.4, 3.0, z_ledg]);
            if (h_ceil > FLOOR_Z + 8) {
                translate([px - 3.6, WALL_T - 1.4, FLOOR_Z + 3.5])
                    cube([7.2, 2.6, max(1.0, h_ceil - FLOOR_Z - 3.5)]);
            }
        }
    }

    // 3) Zero-play 45-deg anti-lift retaining wedge rail along interior wall (only 0.25mm vertical play!)
    //    Starts at z = FLOOR_Z + 0.25 and slopes up-and-out at 45 deg (100% support-free FDM!)
    if (PRINT_LAYOUT == "flat_pack") {
        translate([10.0, WALL_T - 1.4, FLOOR_Z + 0.25])
            rotate([90, 0, 90])
                linear_extrude(height = max(10.0, deck_len - 14.0))
                    polygon([
                        [0, 0], [1.4, 0], [5.0, 3.6], [5.0, 5.2], [1.4, 5.2], [0, 5.2]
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
        translate([rx - 1.0, -2.6, 0])
            cube([2.0, 5.6, top_z - 6.0]);
    }
    for (rz = [10.0 : 11.0 : top_z - 12.0]) {
        translate([-5.4, -0.2, rz])
            rotate([90, 0, 90])
                linear_extrude(height = 10.8)
                    polygon([[0, -3.0], [3.0, 0], [3.0, 1.5], [0, 1.5]]);
    }
}

// =================================================================================
// WOBBLE-FREE SLIDE-IN UPPER DECKS (L-RUIN & ANGLED CENTER RUIN)
// =================================================================================

module styled_deck_L(deck_a, deck_b, tol, seed_off=91) {
    inner_min = (PRINT_LAYOUT == "flat_pack") ? (WALL_T + tol) : (WALL_T - 0.8);
    d_outer = WALL_T + DECK_DEPTH;
    chamf = 12 + round(h01(41, SEED) * 16);
    sev = sev_clamped();

    difference() {
        union() {
            deck_plate_from_2d(seed_off, wall_angle = 90, inner_min = inner_min) {
                jagged_L_deck_2d(inner_min, d_outer, deck_a, deck_b, chamf, seed_off + 10);
            }
            // Matching 45-deg beveled anti-lift wedge flanges along BOTH wall-facing edges (slides diagonally under wall rail!)
            if (PRINT_LAYOUT == "flat_pack") {
                // Along Wing A (+X) wall edge
                translate([12.0, inner_min, FLOOR_T - 0.4])
                    rotate([90, 0, 90])
                        linear_extrude(height = deck_a - 20.0)
                            polygon([[0, 0], [3.4, 0], [3.4, 3.4], [0, 0.05]]);
                // Along Wing B (+Y) wall edge
                rotate([0, 0, 90]) mirror([0, 1, 0])
                    translate([12.0, inner_min, FLOOR_T - 0.4])
                        rotate([90, 0, 90])
                            linear_extrude(height = deck_b - 20.0)
                                polygon([[0, 0], [3.4, 0], [3.4, 3.4], [0, 0.05]]);
            }
            // Exposed broken steel girder stubs when battle-damaged (sev > 0.15)
            if (sev > 0.15) {
                g_ext = 17.0 + 3.0 * sev;
                for (gy = [inner_min + 15, inner_min + 36, inner_min + 54]) {
                    translate([deck_a - 16.5, gy - 1.9, 0])
                        cube([g_ext, 3.8, FLOOR_T - 1.5]);
                }
                for (gx = [inner_min + 16, inner_min + 42]) {
                    translate([gx - 1.9, deck_b - 16.5, 0])
                        cube([3.8, g_ext, FLOOR_T - 1.5]);
                }
            }
        }
        // Underside beveled slide-in guide channels mating over the 16mm corbel ridges (45-deg slide axis!)
        if (PRINT_LAYOUT == "flat_pack") {
            deck_corbel_guide_grooves(deck_a, deck_b, wall_angle = 90, slide_angle = 45, seed_off = SEED + 11);
        }
    }
}

module styled_deck_angled(ang, deck_1, deck_2, tol, seed_off=291) {
    inner_min = (PRINT_LAYOUT == "flat_pack") ? (WALL_T + tol) : (WALL_T - 0.8);
    d_outer = WALL_T + DECK_DEPTH;
    sev = sev_clamped();

    difference() {
        union() {
            deck_plate_from_2d(seed_off, wall_angle = ang, inner_min = inner_min) {
                intersection() {
                    translate([-200, inner_min]) square([400, 300]);
                    rotate([0, 0, ang]) mirror([0, 1, 0])
                        translate([-200, inner_min]) square([400, 300]);
                    difference() {
                        union() {
                            translate([-40, 0]) square([deck_1 + 40, d_outer]);
                            rotate([0, 0, ang]) mirror([0, 1, 0])
                                translate([-40, 0]) square([deck_2 + 40, d_outer]);
                            circle(r = d_outer, $fn = 16);
                        }
                        if (sev > 0.06) {
                            jagged_deck_trim_2d(deck_1, inner_min, d_outer, seed_off + 2);
                            rotate([0, 0, ang]) mirror([0, 1, 0])
                                jagged_deck_trim_2d(deck_2, inner_min, d_outer, seed_off + 8);
                        }
                    }
                }
            }
            // Matching 45-deg anti-lift wedge flanges along both 120-deg walls
            if (PRINT_LAYOUT == "flat_pack") {
                translate([12.0, inner_min, FLOOR_T - 0.4])
                    rotate([90, 0, 90])
                        linear_extrude(height = deck_1 - 20.0)
                            polygon([[0, 0], [3.4, 0], [3.4, 3.4], [0, 0.05]]);
                rotate([0, 0, ang]) mirror([0, 1, 0])
                    translate([12.0, inner_min, FLOOR_T - 0.4])
                        rotate([90, 0, 90])
                            linear_extrude(height = deck_2 - 20.0)
                                polygon([[0, 0], [3.4, 0], [3.4, 3.4], [0, 0.05]]);
            }
            if (sev > 0.15) {
                g_ext = 17.0 + 3.0 * sev;
                for (gy = [inner_min + 16, inner_min + 44]) {
                    translate([deck_1 - 16.5, gy - 1.9, 0])
                        cube([g_ext, 3.8, FLOOR_T - 1.5]);
                }
                rotate([0, 0, ang]) mirror([0, 1, 0]) {
                    for (gy = [inner_min + 16, inner_min + 44]) {
                        translate([deck_2 - 16.5, gy - 1.9, 0])
                            cube([g_ext, 3.8, FLOOR_T - 1.5]);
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
    // 45-deg self-supporting underside bevel channels along the bisector slide axis (0.40mm clearance over corbel ridges!)
    L_A_approx = (wall_angle == 90) ? 196 : 128;
    L_B_approx = (wall_angle == 90) ? 136 : 138;
    edges_a = compute_bay_edges(13.5, L_A_approx - 8.0, seed_off + 5);
    edges_b = compute_bay_edges(13.5, L_B_approx - 8.0, seed_off + 47);
    for (px = edges_a) {
        if (px > 18 && px <= deck_a - 12) {
            translate([px, WALL_T + CORBEL_D - 6.6, -0.05])
                rotate([0, 0, slide_angle])
                    translate([-3.0, 0, 0])
                        prismoid(size1=[15.0, 5.2], size2=[10.2, 1.0], h=2.5, anchor=BOTTOM);
        }
    }
    rotate([0, 0, wall_angle]) mirror([0, 1, 0]) {
        for (px = edges_b) {
            if (px > 18 && px <= deck_b - 12) {
                translate([px, WALL_T + CORBEL_D - 6.6, -0.05])
                    rotate([0, 0, slide_angle])
                        translate([-3.0, 0, 0])
                            prismoid(size1=[15.0, 5.2], size2=[10.2, 1.0], h=2.5, anchor=BOTTOM);
            }
        }
    }
}

module jagged_L_deck_2d(inner_min, d_outer, deck_a, deck_b, chamf, seed_off) {
    sev = sev_clamped();
    n_a = 7;
    n_b = 7;
    max_in_a = max(2.0, min(12.0, deck_a - (d_outer + chamf + 4.0)));
    max_in_b = max(2.0, min(10.0, deck_b - (d_outer + chamf + 4.0)));
    end_a = [
        for (k = [0 : n_a])
        let(
            y = inner_min + (d_outer - inner_min) * (k / n_a),
            raw_j = (k > 0 && k < n_a) ? (-max_in_a + h01(k * 3.7, seed_off) * (max_in_a + 1.0)) : -0.8,
            jit = (sev <= 0.05) ? 0.0 : raw_j * pow(sev, 0.9)
        )
        [deck_a + jit, y]
    ];
    end_b = [
        for (k = [0 : n_b])
        let(
            x = d_outer - (d_outer - inner_min) * (k / n_b),
            raw_j = (k > 0 && k < n_b) ? (-max_in_b + h01(k * 4.3 + 11, seed_off + 7) * (max_in_b + 1.0)) : -0.8,
            jit = (sev <= 0.05) ? 0.0 : raw_j * pow(sev, 0.9)
        )
        [x, deck_b + jit]
    ];
    mid_a_x = (deck_a - 0.8 + d_outer + chamf) * 0.50;
    mid_b_y = (deck_b - 0.8 + d_outer + chamf) * 0.50;
    cy_mid = d_outer - (sev > 0.45 ? (sev - 0.45) * 16.0 * (0.4 + 0.6 * h01(17, seed_off + 31)) : 0.0);
    cx_mid = d_outer - (sev > 0.45 ? (sev - 0.45) * 14.0 * (0.4 + 0.6 * h01(23, seed_off + 47)) : 0.0);
    mid_a_pts = (deck_a - (d_outer + chamf) > 16.0 && sev > 0.45) ? [[mid_a_x, cy_mid]] : [];
    mid_b_pts = (deck_b - (d_outer + chamf) > 16.0 && sev > 0.45) ? [[cx_mid, mid_b_y]] : [];
    pts = concat(
        [[inner_min, inner_min], [deck_a - (sev <= 0.05 ? 0.0 : 2.0), inner_min]],
        end_a,
        mid_a_pts,
        [[d_outer + chamf, d_outer], [d_outer, d_outer + chamf]],
        mid_b_pts,
        end_b,
        [[inner_min, deck_b - (sev <= 0.05 ? 0.0 : 2.0)]]
    );
    polygon(points = pts);
}

module jagged_deck_trim_2d(x_end, y_min, y_max, seed_off) {
    sev = sev_clamped();
    if (sev > 0.06) {
        step = 6.5;
        for (y = [y_min + 4 : step : y_max - 4]) {
            depth = (1.5 + h01(y * 1.7, seed_off) * 11.0) * pow(sev, 0.9);
            ang = (h01(y * 2.3 + 5, seed_off) - 0.5) * 48;
            translate([x_end - depth, y])
                rotate([0, 0, ang])
                    square([depth + 6, step * 0.85]);
        }
    }
}

module deck_plate_from_2d(seed_off, wall_angle=90, inner_min=7.35) {
    sev = sev_clamped();
    union() {
        difference() {
            union() {
                if (sev <= 0.10) {
                    linear_extrude(height = FLOOR_T) children();
                } else {
                    linear_extrude(height = FLOOR_T - 1.0) children();
                    translate([0, 0, FLOOR_T - 1.3])
                        linear_extrude(height = 1.3)
                            intersection() {
                                children();
                                union() {
                                    offset(r = -(0.6 + 1.8 * sev)) children();
                                    translate([-200, -10]) square([450, inner_min + 16.0]);
                                    rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                                        translate([-200, -10]) square([450, inner_min + 16.0]);
                                }
                            }
                }
                // Faction-specific BOSL2 top deck texture (hex_grid, diamonds, wave_ribs, etc.)
                if (is_final()) {
                    intersection() {
                        linear_extrude(height = FLOOR_T + 0.8) offset(r = -1.6) children();
                        style_deck_surface_add(inner_min, wall_angle, seed_off);
                    }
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

        // Exposed courtyard-only stone/armor curb seated 0.6mm DEEP into lower slab (zero floating curbs!)
        translate([0, 0, FLOOR_T - 1.6])
            if (sev <= 0.12) {
                deck_curb_shell(wall_angle, inner_min) children();
            } else {
                n_curb = max(3, round(15 - 11 * sev));
                curb_w = max(14, 34 - 18 * sev);
                intersection() {
                    deck_curb_shell(wall_angle, inner_min) children();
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
        linear_extrude(height = CURB_H * 0.65 + 1.6)
            difference() {
                children();
                offset(r = -2.8) children();
                translate([-200, -10]) square([450, inner_min + 13.5]);
                rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                    translate([-200, -10]) square([450, inner_min + 13.5]);
            }
        translate([0, 0, CURB_H * 0.65 + 1.55])
            linear_extrude(height = CURB_H * 0.35 + EPS)
                difference() {
                    offset(r = -0.5) children();
                    offset(r = -2.3) children();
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
    base_left = [[-plinth_out, 0], [-plinth_out, 3.8], [-0.9, 4.9], [-0.9, 7.2], [0, 8.1]];
    base_right = [[WALL_T, 8.1], [WALL_T + 0.9, 7.2], [WALL_T + 0.9, 4.9], [WALL_T + plinth_in, 3.8], [WALL_T + plinth_in, 0]];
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
    pts = both_sides
        ? [[0, -depth], [WALL_T, -depth], [WALL_T + depth, 0], [WALL_T + depth, 1.5], [WALL_T, 2.7], [0, 2.7], [-depth, 1.5], [-depth, 0]]
        : [[0, -depth], [WALL_T * 0.4, -depth], [WALL_T * 0.4, 2.7], [0, 2.7], [-depth, 1.5], [-depth, 0]];
    translate([cx - sw/2, 0, sz])
        rotate([90, 0, 90])
            linear_extrude(height = sw)
                polygon(pts);
}

// Standardized recessed 12x12mm kitbash plaque socket (accepts glued plastic skulls, glyphs, runes, or STL emblems!)
module kitbash_plaque_frame_add(cx, cz, y_face=0, dir=-1) {
    translate([cx, y_face + dir * 0.5, cz])
        cuboid([15.2, 3.4, 15.2], chamfer = 1.0);
}

module kitbash_plaque_socket_cut(cx, cz, y_face=0, dir=-1) {
    // 45-deg self-supporting recessed octagonal/chamfered mounting pocket
    translate([cx, y_face + dir * 2.1, cz])
        rotate([90, 0, 0])
            linear_extrude(height = 2.6, center = true)
                octagon(id = 11.4);
}

// Sculpted battle scars + Chaos corruption craters (strictly y<=1.1mm & clear of piers!)
module core_battle_scars_x(len_x, max_h, seed_off, both_sides=false, pier_xs=[]) {
    sev = max(sev_clamped(), CHAOS_CORRUPTION * 0.85);
    if (sev > 0.08) {
        n_scars = max(2, floor(len_x / 20 * (0.20 + 1.85 * sev * sev)));
        for (i = [0 : n_scars]) {
            sx = 16 + h01(i * 4.7, seed_off) * (len_x - 32);
            sz = 18 + h01(i * 8.3, seed_off + 11) * max(10, max_h - 30);
            sr = (1.8 + h01(i * 6.1, seed_off + 23) * 3.8) * (0.45 + 0.75 * sev);
            // Keep clear of piers, plaque sockets, and deck anti-lift rail zone!
            if ((len(pier_xs) == 0 || _dist_to_nearest_pier(sx, pier_xs) > 11.5) && abs(sz - FLOOR_Z) > 9.0) {
                translate([sx, -1.0, sz])
                    rotate([-90, 0, h01(i * 3.3, seed_off) * 360])
                        cylinder(r1 = sr, r2 = 0.15, h = min(2.1, sr * 0.52 + 0.5), $fn = 5);
            }
            if (both_sides) {
                sx2 = 16 + h01(i * 5.3, seed_off + 41) * (len_x - 32);
                sz2 = 18 + h01(i * 9.1, seed_off + 53) * max(10, max_h - 30);
                sr2 = (1.6 + h01(i * 7.7, seed_off + 67) * 3.0) * (0.45 + 0.75 * sev);
                if (len(pier_xs) == 0 || _dist_to_nearest_pier(sx2, pier_xs) > 11.5) {
                    translate([sx2, WALL_T + 1.0, sz2])
                        rotate([90, 0, h01(i * 6.7, seed_off + 19) * 360])
                            cylinder(r1 = sr2, r2 = 0.15, h = min(2.1, sr2 * 0.52 + 0.5), $fn = 5);
                }
            }
        }
    }
}

// Z=0-grounded convex correlated rubble heaps (strictly <=11.4mm under z=13.0 groove, zero air pockets!)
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
                    translate([cx - mw * 0.50, -1.0, 0]) cube([mw, 2.8, 0.8]);
                    translate([cx - mw * 0.34, -1.0, 0]) cube([mw * 0.68, 2.8, mh * 0.78]);
                    translate([cx - mw * 0.44, -md * 0.88, 0]) cube([mw * 0.88, md * 0.88 + 1.8, 0.8]);
                }

                n_blk = floor(3 + 5 * intensity);
                for (b = [0 : n_blk - 1]) {
                    frac = b / max(1, n_blk - 1);
                    bx = cx + (h01(i * 11 + b * 3.7, seed_off + 29) - 0.5) * mw * 0.68;
                    by = -2.2 - h01(i * 13 + b * 4.1, seed_off + 37) * (md * (0.20 + 0.38 * frac));
                    bsx = 4.0 + h01(i * 17 + b * 5.1, seed_off + 43) * 4.0;
                    bsy = 3.0 + h01(i * 19 + b * 6.1, seed_off + 47) * 2.8;
                    bsz = min(mh - 0.5, (1.0 - 0.36 * frac) * (3.2 + h01(i * 23 + b * 7.1, seed_off + 53) * (mh * 0.72)));
                    rot_z = (h01(i * 29 + b * 8.3, seed_off + 59) - 0.5) * 75;
                    hull() {
                        translate([bx, by, 0.25]) rotate([0, 0, rot_z]) cube([bsx, bsy, 0.5], center = true);
                        translate([bx, by, max(1.6, bsz)]) rotate([0, 0, rot_z + 8]) cube([bsx * 0.70, bsy * 0.68, 0.6], center = true);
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
                        translate([cx - mw*0.50, -0.8, 0]) cube([mw, 2.4, 0.8]);
                        translate([cx - mw*0.32, -0.8, 0]) cube([mw*0.64, 2.4, mh * 0.72]);
                        translate([cx - mw*0.44, -md*0.84, 0]) cube([mw*0.88, md*0.84 + 1.6, 0.8]);
                    }
                    n_b = floor(2 + 4 * sev);
                    for (b = [0 : n_b - 1]) {
                        frac = b / max(1, n_b - 1);
                        bx = cx + (h01(i * 11 + b * 3.7, seed_off + 29) - 0.5) * mw * 0.66;
                        by = -1.8 - h01(i * 13 + b * 4.1, seed_off + 37) * (md * (0.20 + 0.38 * frac));
                        bsx = 3.6 + h01(i * 17 + b * 5.1, seed_off + 43) * 3.4;
                        bsy = 2.6 + h01(i * 19 + b * 6.1, seed_off + 47) * 2.4;
                        bsz = min(mh - 0.4, (1.0 - 0.36 * frac) * (2.6 + h01(i * 23 + b * 7.1, seed_off + 53) * (mh * 0.68)));
                        rot_z = (h01(i * 29 + b * 8.3, seed_off + 59) - 0.5) * 75;
                        hull() {
                            translate([bx, by, 0.25]) rotate([0, 0, rot_z]) cube([bsx, bsy, 0.5], center = true);
                            translate([bx, by, max(1.5, bsz)]) rotate([0, 0, rot_z + 8]) cube([bsx * 0.70, bsy * 0.68, 0.6], center = true);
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
    x_l = extend_left ? -22 : -EPS;
    polygon(points = concat([[x_l, -2], [x_l, heights[0]]], top_pts, [[len_x + 4, heights[n]], [len_x + 4, -2]]));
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
// <<<<<<<<<< END BUNDLED: scad/core_11e.scad <<<<<<<<<<


// >>>>>>>>>> BEGIN BUNDLED: scad/styles/gothic.scad >>>>>>>>>>
// =================================================================================
// STYLE: IMPERIAL GOTHIC (Upgraded BOSL2 Masonry, Chamfered Buttresses & Open Tracery)
// =================================================================================

function _gothic_order(seed_off) = (SEED + pick_int(97, 4, SEED)) % 4;

function _gothic_bay_role(idx, bw, is_breach, order, seed_off) =
    let(r = h01(idx * 17.3 + 5.1, seed_off + 91), sev = sev_clamped())
    (sev <= 0.12) ? (
        is_breach ? ((order == 2) ? 3 : 0) :
        (bw < 34.0 && r < 0.55) ? 2 :
        (order == 2) ? ((r < 0.50) ? 3 : (r < 0.80) ? 2 : 0) :
        (order == 1) ? ((r < 0.50) ? 0 : (r < 0.86) ? 4 : 2) :
                       ((r < 0.58) ? 0 : (r < 0.84) ? 4 : 2)
    ) :
    (sev >= 0.75) ? (
        is_breach ? ((r < 0.82) ? 5 : 1) :
        (r < 0.28 * ((sev - 0.5) * 2.0)) ? 5 :
        (r < 0.58) ? 1 :
        (order == 2) ? ((r < 0.80) ? 3 : 0) :
        (order == 1) ? ((r < 0.82) ? 4 : 0) : 0
    ) :
    is_breach ? ((r < 0.58) ? 5 : 1) :
    (bw < 34.0 && r < 0.60) ? 2 :
    (order == 2) ? ((r < 0.38) ? 3 : (r < 0.64) ? 2 : (r < 0.84) ? 1 : 0) :
    (order == 1) ? ((r < 0.44) ? 0 : (r < 0.72) ? 4 : (r < 0.88) ? 1 : 2) :
                   ((r < 0.42) ? 0 : (r < 0.66) ? 1 : (r < 0.82) ? 2 : (r < 0.94) ? 4 : 3);

// Support-free pointed Gothic lancet arch (all apex tangents >= 45 deg when h_point >= 1.21 * w)
module gothic_arch_2d(w, h_spring, h_point) {
    translate([-w/2, 0]) square([w, h_spring + 0.02]);
    translate([0, h_spring]) {
        R = (w/4) + (h_point * h_point) / w;
        dx = R - w/2;
        intersection() {
            translate([-dx, 0]) circle(r = R);
            translate([dx, 0]) circle(r = R);
            translate([-w/2, 0]) square([w, h_point]);
        }
    }
}

module gothic_oculus_2d(w, h) {
    polygon([[0, -h/2], [w/2, 0], [0, h/2], [-w/2, 0]]);
}

// 4-pointed Gothic rose with 45-deg X-spokes anchoring the central diamond boss (ZERO floating islands!)
module gothic_rose_2d(w, h) {
    difference() {
        union() {
            gothic_oculus_2d(w * 0.62, h);
            gothic_oculus_2d(w, h * 0.64);
        }
        gothic_oculus_2d(w * 0.28, h * 0.28);
        for (a = [45, -45]) rotate([0, 0, a]) square([w * 1.4, 1.9], center = true);
    }
}

// Anchored Imperial Gothic Cross cutout tied solidly into BOTH bottom sill & top arch apex!
module gothic_shrine_cross_cutout_2d(w, h_spring, h_point) {
    difference() {
        gothic_arch_2d(w * 0.88, h_spring, h_point);
        cross_z = h_spring * 0.64;
        cw = w * 0.64;
        translate([-1.8, -1.5]) square([3.6, h_spring + h_point + 3.0]);
        translate([0, cross_z]) polygon([[-cw/2, -1.6], [cw/2, -1.6], [cw/2, 1.6], [0, 3.8], [-cw/2, 1.6]]);
    }
}

module gothic_tracery_2d(w, h_spring, h_point, order=0, compact=false) {
    mull = compact ? 1.8 : 2.3;
    if (order == 2 && !compact) {
        // Bastion armored slits
        rib = 2.6;
        sw = (w - 2 * rib) / 3;
        tot_h = h_spring + h_point * 0.85;
        for (k = [0 : 2]) {
            sx = -w/2 + sw/2 + k * (sw + rib);
            hl = tot_h - (k != 1 ? 4.5 : 0);
            ch = sw * 0.55;
            translate([sx, 0]) polygon([[-sw/2, 0], [sw/2, 0], [sw/2, max(4, hl - ch)], [0, hl], [-sw/2, max(4, hl - ch)]]);
        }
    } else if (order == 1 && !compact) {
        // Triple lancets
        sw = (w - 2 * mull) / 3;
        sh_pt = sw * 1.30;
        c_sp = max(4.0, h_spring + h_point - sh_pt - 1.5);
        s_sp = max(3.5, c_sp - max(6.0, h_point * 0.34));
        gothic_arch_2d(sw, c_sp, sh_pt);
        translate([-(sw + mull), 0]) gothic_arch_2d(sw, s_sp, sh_pt);
        translate([+(sw + mull), 0]) gothic_arch_2d(sw, s_sp, sh_pt);
    } else {
        // Twin lancets + spoked rose/oculus
        sw = (w - mull) / 2;
        sh_pt = sw * 1.28;
        sh_sp = max(2.0, h_spring - 1.2);
        translate([-(sw/2 + mull/2), 0]) gothic_arch_2d(sw, sh_sp, sh_pt);
        translate([+(sw/2 + mull/2), 0]) gothic_arch_2d(sw, sh_sp, sh_pt);
        oc_z = sh_sp + sh_pt + 2.4;
        oc_h = max(0, (h_spring + h_point) - oc_z - 1.4);
        if (oc_h > 4.2) {
            translate([0, oc_z + oc_h * 0.44])
                if (order == 3 && !compact) gothic_rose_2d(min(w * 0.54, oc_h * 0.92), oc_h * 0.92);
                else gothic_oculus_2d(min(w * 0.44, oc_h * 0.72), oc_h * 0.88);
        }
    }
}

module gothic_wall_skin(len_x, max_h, bay_edges, double_sided=false, seed_off=42) {
    union() {
        core_wall_plinth_core_x(len_x, max_h, double_sided = double_sided, horizontal_grooves = !is_final());
        // BOSL2 "bricks" surface heightfield relief on exterior (and interior on double-sided walls) in final mode!
        if (is_final()) {
            h_tex = max(14.0, max_h - 10.0);
            translate([len_x / 2, 0.35, 9.0 + h_tex / 2])
                rotate([90, 0, 0])
                    textured_tile("bricks", [len_x - 2.0, h_tex, 0.95], tex_size = [15.0, 7.5], tex_depth = 0.65, anchor = BOTTOM);
            if (double_sided) {
                translate([len_x / 2, WALL_T - 0.35, 9.0 + h_tex / 2])
                    rotate([-90, 0, 0])
                        textured_tile("bricks", [len_x - 2.0, h_tex, 0.95], tex_size = [15.0, 7.5], tex_depth = 0.65, anchor = BOTTOM);
            }
        }
    }
}

module gothic_cornice_band(len_x, both_sides=false) {
    y_out = 3.2;
    pts = both_sides
        ? [[0,-1.4],[WALL_T,-1.4],[WALL_T+1.4,0],[WALL_T+1.4,1.3],[WALL_T+0.6,2.1],[WALL_T+0.6,4.0],
           [WALL_T+y_out,6.6],[WALL_T+y_out,8.2],[WALL_T+1.6,9.6],[0,9.6],[-1.6,9.6],[-y_out,8.2],[-y_out,6.6],
           [-0.6,4.0],[-0.6,2.1],[-1.4,1.3],[-1.4,0]]
        : [[0,-1.4],[WALL_T*0.5,-1.4],[WALL_T*0.5,9.6],[-1.6,9.6],[-y_out,8.2],[-y_out,6.6],
           [-0.6,4.0],[-0.6,2.1],[-1.4,1.3],[-1.4,0]];
    rotate([90, 0, 90]) linear_extrude(height = len_x) polygon(pts);
}

module gothic_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided=false, seed_off=42) {
    order = _gothic_order(seed_off);
    role = _gothic_bay_role(bay_idx, bw_bay, is_br, order, seed_off);
    h_sp = is_br ? 11.0 : 22.0;
    h_pt = inner_w * 1.24;

    if (h_ceil > FLOOR_Z && h_min > cornice_z + 12.0) {
        translate([wx - bw_bay/2 - 0.6, 0, cornice_z])
            gothic_cornice_band(bw_bay + 1.2, both_sides = double_sided);
    }
    if (role != 2 && h_min > 24) {
        sz = (role == 1 || role == 5) ? 8.4 : 11.5;
        if (role != 1) core_sill_x(wx, inner_w + 5.6, sz - 1.8, both_sides = double_sided || !SOLID_GROUND_WINDOWS);
        // Guarded pointed hood molding strictly below h_min (zero floating apexes!)
        if (role != 5 && h_min >= sz + h_sp + h_pt + 8.5) {
            translate([wx, 1.2, sz]) rotate([90, 0, 0]) linear_extrude(height = 3.2)
                difference() {
                    gothic_arch_2d(inner_w + 6.4, h_sp, h_pt + 4.4);
                    translate([0, -1]) gothic_arch_2d(inner_w + 2.4, h_sp + 1.0, h_pt + 1.6);
                }
            if (double_sided) {
                translate([wx, WALL_T - 1.2, sz]) mirror([0, 1, 0]) rotate([90, 0, 0]) linear_extrude(height = 3.2)
                    difference() {
                        gothic_arch_2d(inner_w + 6.4, h_sp, h_pt + 4.4);
                        translate([0, -1]) gothic_arch_2d(inner_w + 2.4, h_sp + 1.0, h_pt + 1.6);
                    }
            }
        }
    }
}

module gothic_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided=false, seed_off=42) {
    order = _gothic_order(seed_off);
    role = _gothic_bay_role(bay_idx, bw_bay, is_br, order, seed_off);
    h_sp = is_br ? 11.0 : 22.0;
    h_pt = inner_w * 1.24;
    sill_z = 11.5;

    if (role == 2) {
        if (h_min > 30) translate([wx - (inner_w + 1)/2, -1.2, 12.0]) cube([inner_w + 1.0, 2.2, min(50.0, h_min - 14.0)]);
    } else if (role == 1 && h_min > 24) {
        if (SOLID_GROUND_WINDOWS) {
            translate([wx, 3.8, 8.4]) rotate([90, 0, 0]) linear_extrude(height = 5.0) gothic_arch_2d(inner_w, h_sp, h_pt);
        } else if (h_min >= 8.4 + h_sp + h_pt + 6.5) {
            translate([wx, WALL_T + 3.0, 8.4]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0) gothic_arch_2d(inner_w, h_sp, h_pt);
        } else {
            translate([wx - inner_w/2, -3.0, 8.4]) cube([inner_w, WALL_T + 6.0, h_ceil + 10.0]);
        }
    } else if (role == 4 && h_min > 24) {
        if (SOLID_GROUND_WINDOWS || h_min < sill_z + h_sp + h_pt + 6.5) {
            translate([wx, 3.2, sill_z + 0.6]) rotate([90, 0, 0]) linear_extrude(height = 4.6)
                gothic_shrine_cross_cutout_2d(inner_w, h_sp - 0.6, h_pt - 0.6);
        } else {
            translate([wx, WALL_T + 3.0, sill_z + 0.5]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                gothic_shrine_cross_cutout_2d(inner_w, h_sp - 0.6, h_pt - 0.6);
        }
    } else if (role == 5 && h_min > 20) {
        bw_br = min(15.0, inner_w * 0.76);
        if (!SOLID_GROUND_WINDOWS && h_min >= 8.4 + 10.0 + bw_br * 1.22 + 5.5) {
            translate([wx, WALL_T + 3.0, 8.4]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0) gothic_arch_2d(bw_br, 10.0, bw_br * 1.22);
        } else if (!SOLID_GROUND_WINDOWS) {
            translate([wx - bw_br/2, -3.0, 8.4]) cube([bw_br, WALL_T + 6.0, h_ceil + 10.0]);
        } else {
            translate([wx, 2.8, 8.4]) rotate([90, 0, 0]) linear_extrude(height = 4.2) gothic_arch_2d(bw_br, 10.0, bw_br * 1.22);
        }
    } else if (h_min > sill_z + 9.0) {
        if (SOLID_GROUND_WINDOWS) {
            translate([wx, 3.0, sill_z + 0.6]) rotate([90, 0, 0]) linear_extrude(height = 4.4)
                gothic_tracery_2d(inner_w, h_sp - 0.6, h_pt - 0.6, order = (role == 3 ? 2 : order));
            if (double_sided) {
                translate([wx, WALL_T + 1.4, sill_z + 0.6]) rotate([90, 0, 0]) linear_extrude(height = 4.4)
                    gothic_tracery_2d(inner_w, h_sp - 0.6, h_pt - 0.6, order = (role == 3 ? 2 : order));
            }
        } else if (h_min >= sill_z + h_sp + h_pt + 6.5) {
            translate([wx, WALL_T + 3.0, sill_z + 0.6]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                gothic_tracery_2d(inner_w, h_sp - 0.6, h_pt - 0.6, order = (role == 3 ? 2 : order));
        } else {
            // Breached low Gothic embrasure with snapped mullion stump
            difference() {
                translate([wx - inner_w/2, -3.0, sill_z + 0.6]) cube([inner_w, WALL_T + 6.0, h_ceil + 12.0]);
                if (h_min > sill_z + 15.0) {
                    stump_h = 6.5 + h01(wx, seed_off) * 8.0;
                    translate([wx, WALL_T/2, sill_z + 0.4]) rotate([90, 0, 0]) linear_extrude(height = WALL_T - 1.8, center = true)
                        polygon([[-1.6, 0], [1.6, 0], [1.6, stump_h - 1.8], [0.2, stump_h], [-1.6, stump_h - 3.0]]);
                }
            }
        }
    }
}

module gothic_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off=42) {
    order = _gothic_order(seed_off);
    role = _gothic_bay_role(bay_idx, bw_bay, is_br, order, seed_off);
    h_sp = is_br ? 11.0 : 22.0;
    h_pt = inner_w * 1.24;
    if (role == 1 && h_min > 24) {
        gothic_barricade_fill(wx, inner_w, h_sp, h_pt, h_min, seed_off + 31);
    } else if (role == 2 && h_min > 30) {
        admech_conduit_manifold(wx, bw_bay, min(h_min - 12.0, h_ceil - 10.0));
    }
}

module gothic_barricade_fill(cx, w, h_spring, h_point, h_min, seed_off) {
    plate_h = min(SOLID_GROUND_WINDOWS ? 16.5 : 13.8, max(6.0, h_min - 14.0));
    plate_y = 1.2;
    plate_t = SOLID_GROUND_WINDOWS ? 3.0 : (WALL_T - 2.4);
    intersection() {
        union() {
            translate([cx - (w + 0.8)/2, plate_y, 8.2]) cube([w + 0.8, plate_t, plate_h]);
            for (ang = [36, -36]) {
                intersection() {
                    translate([cx, plate_y, 8.2 + plate_h * 0.48]) rotate([0, ang, 0]) cube([w * 1.05, 1.8, 2.6], center = true);
                    translate([cx - (w - 0.4)/2, -0.6, 8.2]) cube([w - 0.4, 5.0, plate_h]);
                }
            }
            for (row = [0 : 1]) {
                rz = (8.2 + plate_h - 1.4) + row * 3.5;
                if (rz + 6.5 < h_min - 4.5) {
                    n_blk = 3 - row;
                    for (j = [0 : n_blk - 1]) {
                        bx = cx + (j - (n_blk - 1)/2) * 6.4;
                        translate([bx, WALL_T * 0.5, rz + 2.8])
                            rotate([0, (h01(row*11+j, seed_off)-0.5)*10, (h01(row*13+j, seed_off)-0.5)*12])
                                cube([6.4, 5.0, 5.6], center = true);
                    }
                }
            }
        }
        translate([cx, WALL_T + 1.0, 8.4]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 2.0)
            gothic_arch_2d(w + 0.8, h_spring, h_point);
    }
}

module gothic_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    core_sill_x(wx, uw + 5.0, sill_z - 1.5, both_sides = true);
    if (h_min >= sill_z + 15 + uw * 1.24 + 8.5) {
        translate([wx, 1.2, sill_z]) rotate([90, 0, 0]) linear_extrude(height = 3.0)
            difference() {
                gothic_arch_2d(uw + 5.6, 15, uw * 1.24 + 4.0);
                translate([0, -1]) gothic_arch_2d(uw + 2.0, 16, uw * 1.24 + 1.4);
            }
    }
}

module gothic_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    order = _gothic_order(seed_off);
    h_sp = 15.0;
    h_pt = uw * 1.24;
    if (h_min >= sill_z + h_sp + h_pt + 5.0) {
        translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
            gothic_tracery_2d(uw, h_sp, h_pt, order = order);
    } else if (h_min > sill_z + 6.0) {
        difference() {
            translate([wx - uw/2, -3.0, sill_z]) cube([uw, WALL_T + 6.0, h_ceil - sill_z + 10.0]);
            if (h_min > sill_z + 13.0) {
                sh = 6.5 + h01(wx, seed_off) * 9.0;
                translate([wx, WALL_T/2, sill_z - EPS]) rotate([90, 0, 0]) linear_extrude(height = WALL_T - 1.8, center = true)
                    polygon([[-1.5, 0], [1.5, 0], [1.5, sh - 1.6], [0, sh], [-1.5, sh - 2.6]]);
            }
        }
    }
}

module gothic_barricade_bay_cut(bx, h_loc, seed_off=42) {
    arch_sp = max(4.5, min(9.0, h_loc - 25.0));
    for (off = [-9.2, 9.2]) {
        for (side = [0, 1]) {
            yy = (side == 0) ? 2.4 : (WALL_T + 1.4);
            translate([bx + off, yy, 10.3]) rotate([90, 0, 0]) linear_extrude(height = 3.8)
                gothic_tracery_2d(10.6, arch_sp - 0.5, 13.8, order = 0, compact = true);
        }
    }
}

// BOSL2-chamfered tiered Gothic buttress pier (45-deg self-supporting collars & clear ground niche)
module gothic_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    w0 = compact ? 10.0 : 12.2;
    d0 = compact ? 7.6  : 10.2;
    w1 = w0 - 2.0; d1 = d0 - 2.6;
    w2 = w0 - 3.6; d2 = d0 - 4.6;
    difference() {
        union() {
            // Plinth foot + lower shaft (embedded 1.8mm into wall, heights clear of plinth z=4.9 crease!)
            translate([0, -(d0 - 2.1)/2, 0]) cuboid([w0 + 2.0, d0 + 2.7, 5.8], chamfer = 1.2, edges = [TOP, "Z"], anchor = BOTTOM);
            translate([0, -(d0 - 2.1)/2, 0]) cuboid([w0, d0 + 2.1, min(max_h, 49.0)], chamfer = 1.6, edges = "Z", anchor = BOTTOM);
            if (max_h > 50) {
                translate([0, -(d0 - 2.1)/2, 46.2])
                    prismoid([w0 + 1.4, d0 + 2.7], [w1 + 0.6, d1 + 2.7], shift = [0, (d0 - d1)/2], h = 5.6, anchor = BOTTOM);
                translate([0, -(d1 - 2.1)/2, 49.8]) cuboid([w1, d1 + 2.1, min(max_h, 100.0) - 49.8], chamfer = 1.4, edges = "Z", anchor = BOTTOM);
            }
            if (max_h > 100) {
                translate([0, -(d1 - 2.1)/2, 97.2])
                    prismoid([w1 + 1.4, d1 + 2.5], [w2 + 0.6, d2 + 2.7], shift = [0, (d1 - d2)/2], h = 5.6, anchor = BOTTOM);
                translate([0, -(d2 - 2.1)/2, 100.8]) cuboid([w2, d2 + 2.1, max_h - 100.8], chamfer = 1.1, edges = "Z", anchor = BOTTOM);
            }
        }
        // Clean exterior lancet niche (strictly outside wall face)
        if (!compact && max_h > 44) {
            translate([0, -(d0 - 1.6), 11.0]) rotate([90, 0, 0]) linear_extrude(height = 4.2)
                gothic_arch_2d(w0 * 0.38, 16.0, 9.5);
        }
    }
}

module gothic_corner_pier(h, angle_deg=90, style_idx=0, seed_off=42) {
    sev = sev_clamped();
    difference() {
        union() {
            if (angle_deg == 90) {
                translate([WALL_T/2 - 2.2, WALL_T/2 - 2.2, 0])
                    cuboid([WALL_T + 3.0, WALL_T + 3.0, h], chamfer = 1.4, edges = "Z", anchor = BOTTOM);
                if (style_idx != 3) {
                    translate([-3.4, -3.4, 0]) cylinder(r = 8.4, h = h * 0.52, $fn = 8);
                    translate([-3.4, -3.4, h * 0.50]) cylinder(r1 = 9.0, r2 = 6.2, h = 4.8, $fn = 8);
                    shaft_top = (style_idx == 2) ? (h - 14.0) : h;
                    translate([-2.0, -2.0, h * 0.52 + 4.0]) cylinder(r = 6.2, h = max(2.0, shaft_top - (h * 0.52 + 4.0)), $fn = 8);
                    if (style_idx == 2 && h > 90) {
                        translate([-2.0, -2.0, shaft_top]) cylinder(r1 = 7.0, r2 = 1.6, h = 19.0, $fn = 8);
                    }
                }
            } else {
                rotate([0, 0, 22.5]) cylinder(r = WALL_T - 0.65, h = h, $fn = 8);
                if (style_idx != 3) {
                    translate([-2.5, -4.33, 0]) cylinder(r = 8.0, h = h * 0.48, $fn = 8);
                    translate([-2.5, -4.33, h * 0.46]) cylinder(r1 = 8.6, r2 = 5.8, h = 4.8, $fn = 8);
                    shaft_top = (style_idx == 2) ? (h - 14.0) : h;
                    translate([-1.3, -2.25, h * 0.48 + 4.0]) cylinder(r = 5.8, h = max(2.0, shaft_top - (h * 0.48 + 4.0)), $fn = 8);
                    if (style_idx == 2 && h > 90) {
                        translate([-1.3, -2.25, shaft_top]) cylinder(r1 = 6.8, r2 = 1.6, h = 19.0, $fn = 8);
                    }
                }
            }
        }
        if (style_idx != 2 && sev > 0.12) {
            bevel_drop = (3.0 + h01(1, seed_off) * 7.0) * (0.4 + 1.45 * sev);
            translate([-8, -8, h - bevel_drop])
                rotate([0, 0, -45 + (h01(3, seed_off) - 0.5) * 30])
                    rotate([32 + 12 * sev, 0, 0])
                        translate([-14, -14, 0]) cube([28, 28, 32]);
        }
    }
}

module gothic_deck_surface_add(inner_min, wall_angle, seed_off) {
    // Clean flagstone surface handled via 1" tactical V-grooves + diagonal scoring
}

module gothic_deck_surface_cut(inner_min, wall_angle, seed_off) {
    sev = sev_clamped();
    if (is_final()) {
        translate([0, 0, FLOOR_T - 0.34]) linear_extrude(height = 0.65) {
            for (ix = [-3 : 5], iy = [0 : 5]) {
                tx = ix * 25.4; ty = iy * 25.4;
                translate([tx + 12.7, ty + 12.7])
                    difference() { rotate([0, 0, 45]) square([16.0, 16.0], center = true); rotate([0, 0, 45]) square([14.7, 14.7], center = true); }
                if (sev > 0.10 && h01(ix * 13.7 + iy * 7.3, seed_off + 19) > (0.95 - 0.65 * sev)) {
                    translate([tx + 12.7, ty + 12.7]) rotate([0, 0, 30 + h01(ix*3+iy, seed_off)*120])
                        square([14.0 + 6.0 * sev, 0.55], center = true);
                }
            }
        }
    }
}
// <<<<<<<<<< END BUNDLED: scad/styles/gothic.scad <<<<<<<<<<


// >>>>>>>>>> BEGIN BUNDLED: scad/styles/tau.scad >>>>>>>>>>
// =================================================================================
// STYLE: T'AU SEPT OUTPOST (Chamfered Armor Panels, Recessed Louvers, Pill/Hex Ports)
// 100% Support-Free (<=45 deg teardrop/hex headers) | BOSL2 cuboid/prismoid/hex_grid
// =================================================================================

// Support-free T'au chamfered pill/hex aperture (all top edges strictly 45 deg!)
module tau_port_2d(w, h) {
    ch = min(w * 0.44, h * 0.32);
    polygon([
        [-w/2 + ch * 0.6, 0], [w/2 - ch * 0.6, 0],
        [w/2, ch * 0.6], [w/2, h - ch],
        [w/2 - ch, h], [-w/2 + ch, h],
        [-w/2, h - ch], [-w/2, ch * 0.6]
    ]);
}

// Support-free T'au circular Sept aperture with 45-deg teardrop peak (zero flat-top bridge!)
module tau_teardrop_port_2d(r) {
    hull() {
        circle(r = r, $fn = 20);
        polygon([[-r * 0.707, r * 0.707], [0, r * 1.414], [r * 0.707, r * 0.707]]);
    }
}

module tau_wall_skin(len_x, max_h, bay_edges, double_sided=false, seed_off=42) {
    // Sleek composite armor core with clean Y-facing recessed T'au horizontal panel seams
    difference() {
        core_wall_plinth_core_x(len_x, max_h, double_sided = double_sided, horizontal_grooves = false);
        if (is_final()) {
            for (z = [21.5 : 22.0 : max_h - 8.0]) {
                translate([WALL_T + 4.0, 0, z]) rotate([90, 0, 90]) linear_extrude(height = max(4.0, len_x - WALL_T - 14.0))
                    polygon([[-0.5, -0.55], [0.55, 0.0], [-0.5, 0.55]]);
                if (double_sided) {
                    translate([WALL_T + 4.0, WALL_T, z]) rotate([90, 0, 90]) linear_extrude(height = max(4.0, len_x - WALL_T - 14.0))
                        polygon([[0.5, -0.55], [-0.55, 0.0], [0.5, 0.55]]);
                }
            }
        }
    }
}

module tau_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided=false, seed_off=42) {
    // Sleek 45-deg chamfered horizontal T'au cornice armor band
    if (h_ceil > FLOOR_Z && h_min > cornice_z + 12.0) {
        translate([wx, 0.2, cornice_z + 3.5])
            cuboid([bw_bay + 1.0, double_sided ? (WALL_T + 3.8) : 4.2, 6.2], chamfer = 1.6, anchor = CENTER);
    }
    // Proud beveled lower armor apron / louver housing
    if (h_min > 28) {
        translate([wx, -0.4, 11.5])
            cuboid([inner_w + 4.4, 3.6, 5.2], chamfer = 1.2, anchor = BOTTOM);
        if (double_sided) {
            translate([wx, WALL_T + 0.4, 11.5])
                cuboid([inner_w + 4.4, 3.6, 5.2], chamfer = 1.2, anchor = BOTTOM);
        }
    }
}

module tau_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided=false, seed_off=42) {
    sill_z = 17.5;
    port_h = min(38.0, inner_w * 1.45);
    mode = (bay_idx + pick_int(bay_idx * 7 + 3, 3, seed_off)) % 3;

    if (h_min > 28) {
        if (SOLID_GROUND_WINDOWS) {
            // Recessed T'au geometric louver panel + Sept emblem medallion
            for (lz = [sill_z + 2 : 5.5 : min(sill_z + 26, h_min - 10)]) {
                translate([wx, 1.8, lz]) rotate([90, 0, 0]) linear_extrude(height = 3.2)
                    tau_port_2d(inner_w * 0.82, 3.2);
            }
        } else if (h_min >= sill_z + port_h + 7.0) {
            if (mode == 0) {
                // Signature T'au beveled hex/pill viewport + flanking vertical sensor slots
                translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    tau_port_2d(inner_w * 0.86, port_h);
            } else if (mode == 1) {
                // T'au circular Sept teardrop viewport + lower twin horizontal louvers
                r_p = min(8.2, inner_w * 0.36);
                translate([wx, WALL_T + 3.0, sill_z + r_p + 10.0]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    tau_teardrop_port_2d(r_p);
                translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    tau_port_2d(inner_w * 0.78, 6.5);
            } else {
                // Twin stacked horizontal T'au pill firing slits
                for (sz = [sill_z, sill_z + 15.0]) {
                    if (sz + 12.0 < h_min - 6.0) {
                        translate([wx, WALL_T + 3.0, sz]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                            tau_port_2d(inner_w * 0.88, 10.5);
                    }
                }
            }
        } else {
            // Clean open stepped breach gap (zero overhanging beaks!)
            bw_c = min(inner_w * 0.78, 16.0);
            translate([wx - bw_c/2, -3.0, sill_z]) cube([bw_c, WALL_T + 6.0, h_ceil + 10.0]);
        }
    }
}

module tau_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off=42) {
    // Sleek angled T'au louver baffle fins inside solid bays
    if (SOLID_GROUND_WINDOWS && h_min > 30) {
        for (lz = [20.0 : 6.0 : min(38.0, h_min - 10.0)]) {
            translate([wx - inner_w * 0.34, 0, lz]) rotate([90, 0, 90]) linear_extrude(height = inner_w * 0.68)
                polygon([[1.6, 0], [-1.8, 0], [-1.8, 1.1], [1.6, 3.0]]);
        }
    }
}

module tau_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    translate([wx, double_sided ? WALL_T/2 : 0.2, sill_z - 1.5])
        cuboid([uw + 4.4, double_sided ? (WALL_T + 3.2) : 3.6, 3.2], chamfer = 1.0, anchor = CENTER);
}

module tau_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    ph = 24.0;
    if (h_min >= sill_z + ph + 5.5) {
        translate([wx, WALL_T + 3.0, sill_z + 1.0]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
            tau_port_2d(uw * 0.88, ph);
    } else if (h_min > sill_z + 6.0) {
        translate([wx - uw * 0.42, -3.0, sill_z + 1.0]) cube([uw * 0.84, WALL_T + 6.0, h_ceil - sill_z + 10.0]);
    }
}

module tau_barricade_bay_cut(bx, h_loc, seed_off=42) {
    for (side = [0, 1]) {
        yy = (side == 0) ? 2.2 : (WALL_T + 1.2);
        translate([bx, yy, 13.0]) rotate([90, 0, 0]) linear_extrude(height = 3.4)
            tau_port_2d(22.0, min(14.0, h_loc - 18.0));
    }
}

// Sleek angular T'au composite armor pylon buttress (45-deg stepped bevels, deeply embedded 1.8mm!)
module tau_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    w0 = compact ? 9.6 : 12.6;
    d0 = compact ? 7.0 : 10.0;
    w1 = w0 - 2.4; d1 = d0 - 2.8;
    union() {
        translate([0, -(d0 - 1.8)/2, 0])
            prismoid([w0 + 1.4, d0 + 2.4], [w0 + 0.4, d0 + 2.2], h = 6.0, anchor = BOTTOM);
        translate([0, -(d0 - 1.8)/2, 4.5])
            cuboid([w0, d0 + 1.8, min(max_h, 52.0) - 4.5], chamfer = 1.8, edges = "Z", anchor = BOTTOM);
        if (max_h > 52) {
            translate([0, -(d0 - 1.8)/2, 50.0])
                prismoid([w0 + 0.6, d0 + 2.2], [w1 + 0.6, d1 + 2.2], shift = [0, (d0 - d1)/2], h = 6.0, anchor = BOTTOM);
            translate([0, -(d1 - 1.8)/2, 54.0])
                cuboid([w1, d1 + 1.8, max_h - 54.0], chamfer = 1.4, edges = "Z", anchor = BOTTOM);
        }
    }
}

module tau_corner_pier(h, angle_deg=90, style_idx=0, seed_off=42) {
    sev = sev_clamped();
    difference() {
        union() {
            if (angle_deg == 90) {
                translate([WALL_T/2 - 2.2, WALL_T/2 - 2.2, 0])
                    cuboid([WALL_T + 3.2, WALL_T + 3.2, h], chamfer = 2.0, edges = "Z", anchor = BOTTOM);
                if (style_idx != 3) {
                    translate([-3.6, -3.6, 0]) prismoid([13.0, 13.0], [11.0, 11.0], h = h * 0.52, anchor = BOTTOM);
                    translate([-2.4, -2.4, h * 0.50]) prismoid([11.0, 11.0], [8.8, 8.8], h = max(4.0, h * 0.50), anchor = BOTTOM);
                }
            } else {
                rotate([0, 0, 22.5]) cylinder(r = WALL_T - 0.65, h = h, $fn = 6);
                if (style_idx != 3) {
                    translate([-2.5, -4.33, 0]) cylinder(r1 = 8.8, r2 = 7.2, h = h * 0.50, $fn = 6);
                    translate([-1.5, -2.60, h * 0.48]) cylinder(r1 = 7.2, r2 = 5.6, h = max(4.0, h * 0.52), $fn = 6);
                }
            }
        }
        if (sev > 0.12) {
            bevel_drop = (3.0 + h01(1, seed_off) * 7.0) * (0.4 + 1.45 * sev);
            translate([-8, -8, h - bevel_drop]) rotate([0, 0, -45]) rotate([34, 0, 0])
                translate([-14, -14, 0]) cube([28, 28, 32]);
        }
    }
}

module tau_deck_surface_add(inner_min, wall_angle, seed_off) {
    // BOSL2 hex_grid hi-tech T'au deck floor texture!
    translate([40, 65, FLOOR_T - 0.35])
        textured_tile("hex_grid", [210, 145, 0.70], tex_size = [11.0, 11.0], tex_depth = 0.45, anchor = BOTTOM);
}

module tau_deck_surface_cut(inner_min, wall_angle, seed_off) {
    // Clean geometric hex deck needs no jagged cracks at low severity
}
// <<<<<<<<<< END BUNDLED: scad/styles/tau.scad <<<<<<<<<<


// >>>>>>>>>> BEGIN BUNDLED: scad/styles/admech.scad >>>>>>>>>>
// =================================================================================
// STYLE: ADEPTUS MECHANICUS MANUFACTORUM (Bulkhead Ribs, Flanged Conduits & Grating)
// 100% Support-Free (<=45 deg octagonal/beveled apertures) | BOSL2 ribs & diamonds
// =================================================================================

module admech_oct_port_2d(w, h) {
    ch = min(w * 0.34, h * 0.28);
    polygon([
        [-w/2 + ch, 0], [w/2 - ch, 0],
        [w/2, ch], [w/2, h - ch],
        [w/2 - ch, h], [-w/2 + ch, h],
        [-w/2, h - ch], [-w/2, ch]
    ]);
}

// Reusable Sector Mechanicus twin armored vertical pipes + bolted clamp collars + 45-deg wall return elbows
module admech_pipe_column(h) {
    hull() {
        translate([0, -2.0, 0]) cylinder(r = 2.6, h = h, $fn = 8);
        translate([0,  1.8, 0]) cylinder(r = 2.2, h = h, $fn = 8);
    }
    hull() {
        translate([0, -2.0, h - 0.6]) cylinder(r = 2.6, h = 0.6, $fn = 8);
        translate([0,  1.8, h - 0.6]) cylinder(r = 2.2, h = 4.4, $fn = 8);
    }
    for (cz = [14 : 18 : h - 8]) {
        hull() {
            translate([0, -2.0, cz - 1.5]) cylinder(r = 2.6, h = 0.5, $fn = 8);
            translate([0, -2.0, cz])       cylinder(r = 3.7, h = 2.7, $fn = 8);
            translate([0, -2.0, cz + 4.2]) cylinder(r = 2.6, h = 0.5, $fn = 8);
        }
    }
}

module admech_conduit_manifold(cx, bw_bay, h_cap) {
    plate_w = max(14.0, bw_bay - 13.0);
    pipe_h = max(24.0, h_cap);
    for (vz = [14.5 : 4.4 : min(30.5, pipe_h - 6.0)]) {
        translate([cx - plate_w * 0.28, 0, vz]) rotate([90, 0, 90]) linear_extrude(height = plate_w * 0.56)
            polygon([[1.8, 0], [-2.1, 0], [-2.1, 1.2], [1.8, 3.4]]);
    }
    for (po = [-plate_w * 0.30, plate_w * 0.30]) {
        translate([cx + po, 0, 0]) admech_pipe_column(pipe_h);
    }
    if (pipe_h > 42.0) {
        mz = 39.0;
        translate([cx - plate_w * 0.40, 0, mz]) rotate([90, 0, 90]) linear_extrude(height = plate_w * 0.80)
            polygon([[1.8, -3.6], [-4.0, 1.0], [-4.0, 7.6], [-2.2, 9.4], [1.8, 9.4]]);
        translate([cx, -3.5, mz + 4.4]) rotate([90, 0, 0]) cylinder(r1 = 3.5, r2 = 2.6, h = 2.0, $fn = 12);
    }
}

module admech_wall_skin(len_x, max_h, bay_edges, double_sided=false, seed_off=42) {
    union() {
        core_wall_plinth_core_x(len_x, max_h, double_sided = double_sided, horizontal_grooves = false);
        // Heavy riveted industrial steel bulkhead rib bands (45-deg bottom chamfers, deeply embedded!)
        for (z = [12.0, 42.0, 68.0, 108.0]) {
            if (z < max_h - 6.0) {
                translate([0, -1.2, z]) rotate([90, 0, 90]) linear_extrude(height = len_x)
                    polygon([[2.2, -1.4], [0, 0], [0, 2.4], [2.2, 3.6]]);
                if (double_sided) {
                    translate([0, WALL_T + 1.2, z]) mirror([0, 1, 0]) rotate([90, 0, 90]) linear_extrude(height = len_x)
                        polygon([[2.2, -1.4], [0, 0], [0, 2.4], [2.2, 3.6]]);
                }
            }
        }
        // Subtle BOSL2 "ribs" industrial plating texture on exterior bulkhead band in final mode
        if (is_final() && max_h > 30) {
            h_tex = max(14.0, max_h - 18.0);
            translate([len_x / 2, 0.90, 10.5 + h_tex / 2]) rotate([90, 0, 0])
                textured_tile("ribs", [len_x - 14.0, h_tex, 1.50], tex_size = [8.0, 16.0], tex_depth = 0.35, anchor = BOTTOM);
        }
    }
}

module admech_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided=false, seed_off=42) {
    if (h_ceil > FLOOR_Z && h_min > cornice_z + 12.0) {
        // Heavy flanged gantry girder cornice
        translate([wx, double_sided ? WALL_T/2 : -0.4, cornice_z + 3.5])
            cuboid([bw_bay + 1.2, double_sided ? (WALL_T + 4.4) : 4.8, 6.8], chamfer = 1.4, anchor = CENTER);
    }
    if (h_min > 28) {
        core_sill_x(wx, inner_w + 5.2, 11.0, both_sides = double_sided || !SOLID_GROUND_WINDOWS);
    }
}

module admech_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided=false, seed_off=42) {
    is_pipe_bay = ((bay_idx % 2) == 0);
    sill_z = 13.5;
    port_h = min(40.0, inner_w * 1.55);

    if (is_pipe_bay) {
        if (h_min > 30) translate([wx - (inner_w + 1)/2, -1.2, 12.0]) cube([inner_w + 1.0, 2.2, min(50.0, h_min - 14.0)]);
    } else if (h_min > 26) {
        if (SOLID_GROUND_WINDOWS) {
            translate([wx, 2.6, sill_z]) rotate([90, 0, 0]) linear_extrude(height = 4.0)
                admech_oct_port_2d(inner_w * 0.86, min(port_h, h_min - sill_z - 8.0));
        } else if (h_min >= sill_z + port_h + 6.5) {
            // Open industrial octagonal factory bay with twin vertical steel mullions
            difference() {
                translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    admech_oct_port_2d(inner_w * 0.88, port_h);
                translate([wx - 1.3, -2.0, sill_z - 1.0]) cube([2.6, WALL_T + 4.0, port_h + 2.0]);
            }
        } else {
            translate([wx - inner_w * 0.40, -3.0, sill_z]) cube([inner_w * 0.80, WALL_T + 6.0, h_ceil + 10.0]);
        }
    }
}

module admech_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off=42) {
    if ((bay_idx % 2) == 0 && h_min > 30) {
        admech_conduit_manifold(wx, bw_bay, min(h_min - 12.0, h_ceil - 10.0));
    }
}

module admech_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    core_sill_x(wx, uw + 4.8, sill_z - 1.5, both_sides = true);
}

module admech_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    if ((bay_idx % 2) != 0) {
        ph = 26.0;
        if (h_min >= sill_z + ph + 5.5) {
            translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                admech_oct_port_2d(uw * 0.88, ph);
        } else if (h_min > sill_z + 6.0) {
            translate([wx - uw * 0.42, -3.0, sill_z]) cube([uw * 0.84, WALL_T + 6.0, h_ceil - sill_z + 10.0]);
        }
    }
}

module admech_barricade_bay_cut(bx, h_loc, seed_off=42) {
    for (side = [0, 1]) {
        yy = (side == 0) ? 2.2 : (WALL_T + 1.2);
        translate([bx, yy, 12.0]) rotate([90, 0, 0]) linear_extrude(height = 3.4)
            admech_oct_port_2d(22.0, min(16.0, h_loc - 16.0));
    }
}

// Heavy industrial Mechanicus I-beam gantry buttress pier + riveted flange plates
module admech_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    w0 = compact ? 10.4 : 13.0;
    d0 = compact ? 7.4  : 10.4;
    union() {
        translate([0, -(d0 - 2.1)/2, 0]) cuboid([w0 + 1.6, d0 + 2.5, 6.2], chamfer = 1.2, anchor = BOTTOM);
        // Central steel web + proud front flange (classic I-beam gantry profile, solidly overlapped!)
        translate([0, -(d0 - 2.1)/2, 0]) cuboid([w0 * 0.58, d0 + 2.1, max_h], chamfer = 0.8, edges = "Z", anchor = BOTTOM);
        translate([0, -(d0 - 1.5), 0])   cuboid([w0, 3.6, min(max_h, 58.0)], chamfer = 0.8, edges = "Z", anchor = BOTTOM);
        if (max_h > 58) {
            translate([0, -(d0 - 2.6), 54.0]) prismoid([w0 + 0.4, 4.0], [w0 - 2.0, 3.2], h = 5.6, anchor = BOTTOM);
            translate([0, -(d0 - 3.0), 58.0]) cuboid([w0 - 2.0, 3.2, max_h - 58.0], chamfer = 0.6, edges = "Z", anchor = BOTTOM);
        }
        // Horizontal bolted girder gusset bands
        for (gz = [24.0, 48.0, 74.0, 106.0]) {
            if (gz < max_h - 6.0) {
                translate([0, -(d0 - 2.1)/2, gz]) cuboid([w0 + 1.4, d0 + 2.3, 4.2], chamfer = 1.1, anchor = BOTTOM);
            }
        }
    }
}

module admech_corner_pier(h, angle_deg=90, style_idx=0, seed_off=42) {
    sev = sev_clamped();
    difference() {
        union() {
            if (angle_deg == 90) {
                translate([WALL_T/2 - 2.2, WALL_T/2 - 2.2, 0]) cuboid([WALL_T + 3.2, WALL_T + 3.2, h], chamfer = 1.2, edges = "Z", anchor = BOTTOM);
                if (style_idx != 3) {
                    translate([-3.8, -3.8, 0]) cuboid([13.2, 13.2, h * 0.54], chamfer = 1.6, edges = "Z", anchor = BOTTOM);
                    translate([-2.8, -2.8, h * 0.52]) cuboid([10.4, 10.4, max(4.0, h * 0.48)], chamfer = 1.2, edges = "Z", anchor = BOTTOM);
                    // Vertical corner exhaust stack pipe!
                    translate([-8.2, -8.2, 0]) cylinder(r = 3.2, h = min(h + 8.0, h * 0.92 + 12.0), $fn = 8);
                }
            } else {
                rotate([0, 0, 22.5]) cylinder(r = WALL_T - 0.65, h = h, $fn = 8);
                if (style_idx != 3) {
                    translate([-2.6, -4.5, 0]) cylinder(r = 8.4, h = h * 0.52, $fn = 8);
                    translate([-1.5, -2.6, h * 0.50]) cylinder(r = 6.2, h = max(4.0, h * 0.50), $fn = 8);
                }
            }
        }
        if (sev > 0.12) {
            bevel_drop = (3.0 + h01(1, seed_off) * 7.0) * (0.4 + 1.45 * sev);
            translate([-8, -8, h - bevel_drop]) rotate([0, 0, -45]) rotate([34, 0, 0])
                translate([-14, -14, 0]) cube([28, 28, 32]);
        }
    }
}

module admech_deck_surface_add(inner_min, wall_angle, seed_off) {
    // BOSL2 diamond-plate industrial grating deck!
    translate([40, 65, FLOOR_T - 0.35])
        textured_tile("diamonds", [210, 145, 0.70], tex_size = [7.0, 7.0], tex_depth = 0.45, anchor = BOTTOM);
}

module admech_deck_surface_cut(inner_min, wall_angle, seed_off) {
    // Industrial diamond-plate grating is additive relief
}
// <<<<<<<<<< END BUNDLED: scad/styles/admech.scad <<<<<<<<<<


// >>>>>>>>>> BEGIN BUNDLED: scad/styles/necron.scad >>>>>>>>>>
// =================================================================================
// STYLE: NECRON TOMB WORLD (Stepped Blackstone Monoliths, 60/45 Pylons & Circuits)
// 100% Support-Free (45-deg diamond/obelisk apertures) | BOSL2 prismoid & channels
// =================================================================================

// Support-free Necron tall diamond-obelisk aperture (45-deg top & bottom vertices!)
module necron_obelisk_port_2d(w, h) {
    pt = min(w * 0.58, h * 0.36);
    polygon([
        [0, 0], [w/2, pt], [w/2, h - pt],
        [0, h], [-w/2, h - pt], [-w/2, pt]
    ]);
}

// Recessed rectilinear Necron Gauss circuit trace pattern (carved 0.8mm deep into blackstone!)
module necron_circuit_traces_2d(len_x, max_h, seed_off) {
    for (x = [16.0 : 22.0 : len_x - 16.0]) {
        z0 = 14.0 + h01(x, seed_off) * 14.0;
        z1 = min(max_h - 14.0, z0 + 28.0 + h01(x + 7, seed_off) * 26.0);
        if (z1 > z0 + 12.0) {
            translate([x - 0.65, z0]) square([1.3, z1 - z0]);
            translate([x, z0]) circle(r = 2.0, $fn = 8);
            translate([x, z1]) circle(r = 2.0, $fn = 8);
            // 45-deg dogleg branch
            dir = (h01(x * 3, seed_off) > 0.5) ? 1 : -1;
            zm = (z0 + z1) * 0.5;
            polygon([[x, zm], [x + dir * 7.0, zm + 7.0], [x + dir * 7.0, zm + 8.6], [x, zm + 1.6]]);
            translate([x + dir * 7.0, zm + 7.8]) circle(r = 1.6, $fn = 8);
        }
    }
}

module necron_wall_skin(len_x, max_h, bay_edges, double_sided=false, seed_off=42) {
    // Razor-crisp stepped blackstone monolith wall with glowing-recess circuit channels!
    difference() {
        core_wall_plinth_core_x(len_x, max_h, double_sided = double_sided, horizontal_grooves = false);
        if (is_final()) {
            translate([0, 0.90, 0]) rotate([90, 0, 0]) linear_extrude(height = 1.8)
                necron_circuit_traces_2d(len_x, max_h, seed_off);
            if (double_sided) {
                translate([0, WALL_T + 0.90, 0]) rotate([90, 0, 0]) linear_extrude(height = 1.8)
                    necron_circuit_traces_2d(len_x, max_h, seed_off + 31);
            }
        }
    }
}

module necron_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided=false, seed_off=42) {
    // Stepped angular monolith string-course band
    if (h_ceil > FLOOR_Z && h_min > cornice_z + 12.0) {
        translate([wx, double_sided ? WALL_T/2 : -0.4, cornice_z + 3.0])
            prismoid([bw_bay + 1.2, double_sided ? (WALL_T + 4.4) : 4.6],
                     [bw_bay + 1.2, double_sided ? (WALL_T + 2.0) : 2.6], h = 6.0, anchor = BOTTOM);
    }
}

module necron_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided=false, seed_off=42) {
    sill_z = 13.0;
    port_h = min(44.0, inner_w * 1.85);
    if (h_min > 26) {
        if (SOLID_GROUND_WINDOWS) {
            translate([wx, 2.5, sill_z]) rotate([90, 0, 0]) linear_extrude(height = 4.0)
                necron_obelisk_port_2d(inner_w * 0.72, min(port_h, h_min - sill_z - 8.0));
        } else if (h_min >= sill_z + port_h + 6.5) {
            // Open diamond-obelisk Tomb portal with anchored central triarch spine!
            difference() {
                translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    necron_obelisk_port_2d(inner_w * 0.80, port_h);
                // Anchored vertical blackstone spine + central orb boss (zero floating pieces!)
                translate([wx - 1.3, -2.0, sill_z - 1.0]) cube([2.6, WALL_T + 4.0, port_h + 2.0]);
                translate([wx, WALL_T/2, sill_z + port_h * 0.50]) rotate([90, 0, 0])
                    cylinder(r = 3.2, h = WALL_T + 2.0, center = true, $fn = 8);
            }
        } else {
            bw_c = min(inner_w * 0.68, 15.0);
            translate([wx - bw_c/2, -3.0, sill_z]) cube([bw_c, WALL_T + 6.0, h_ceil + 10.0]);
        }
    }
}

module necron_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off=42) {
    // Monolithic clean portals (no medieval scrap barricades)
}

module necron_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    // Crisp stepped blackstone sill
    translate([wx, double_sided ? WALL_T/2 : 0.0, sill_z - 1.8])
        prismoid([uw + 4.0, double_sided ? (WALL_T + 3.0) : 3.2], [uw + 2.6, double_sided ? (WALL_T + 1.6) : 2.0], h = 2.8, anchor = BOTTOM);
}

module necron_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    ph = 28.0;
    if (h_min >= sill_z + ph + 5.5) {
        translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
            necron_obelisk_port_2d(uw * 0.72, ph);
    } else if (h_min > sill_z + 6.0) {
        translate([wx - uw * 0.36, -3.0, sill_z]) cube([uw * 0.72, WALL_T + 6.0, h_ceil - sill_z + 10.0]);
    }
}

module necron_barricade_bay_cut(bx, h_loc, seed_off=42) {
    for (side = [0, 1]) {
        yy = (side == 0) ? 2.2 : (WALL_T + 1.2);
        translate([bx, yy, 11.0]) rotate([90, 0, 0]) linear_extrude(height = 3.4)
            necron_obelisk_port_2d(18.0, min(16.0, h_loc - 15.0));
    }
}

// 60-deg/45-deg tapered blackstone Tomb Pylon buttress with recessed vertical glowing slit!
module necron_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    w0 = compact ? 9.8 : 13.4;
    d0 = compact ? 7.4 : 11.2;
    w1 = w0 * 0.74; d1 = d0 * 0.72;
    difference() {
        union() {
            translate([0, -(d0 - 2.1)/2, 0])
                prismoid([w0 + 1.6, d0 + 2.5], [w1 + 0.4, d1 + 2.3], shift = [0, (d0 - d1)/2], h = min(max_h, 58.0), anchor = BOTTOM);
            if (max_h > 58) {
                translate([0, -(d1 - 2.1)/2, 55.0])
                    prismoid([w1 + 0.4, d1 + 2.3], [w0 * 0.56, d0 * 0.52 + 2.1], shift = [0, (d1 - d0*0.52)/2], h = max_h - 55.0, anchor = BOTTOM);
            }
        }
        // Recessed vertical Gauss energy channel strictly shallow on front face (never splits pylon!)
        if (!compact && max_h > 36) {
            translate([0, -(d0 * 0.86), 12.0]) rotate([90, 0, 0]) linear_extrude(height = 3.6)
                necron_obelisk_port_2d(2.4, min(28.0, max_h - 24.0));
        }
    }
}

module necron_corner_pier(h, angle_deg=90, style_idx=0, seed_off=42) {
    sev = sev_clamped();
    difference() {
        union() {
            if (angle_deg == 90) {
                translate([WALL_T/2 - 2.2, WALL_T/2 - 2.2, 0]) cuboid([WALL_T + 3.2, WALL_T + 3.2, h], anchor = BOTTOM);
                if (style_idx != 3) {
                    // Stepped Necron Monolith Obelisk Corner!
                    translate([-3.6, -3.6, 0]) prismoid([14.4, 14.4], [10.6, 10.6], h = h * 0.54, anchor = BOTTOM);
                    translate([-2.4, -2.4, h * 0.52]) prismoid([10.6, 10.6], [6.6, 6.6], h = max(4.0, h * 0.48), anchor = BOTTOM);
                }
            } else {
                rotate([0, 0, 22.5]) cylinder(r = WALL_T - 0.65, h = h, $fn = 4);
                if (style_idx != 3) {
                    translate([-2.6, -4.5, 0]) cylinder(r1 = 9.4, r2 = 6.8, h = h * 0.52, $fn = 4);
                    translate([-1.5, -2.6, h * 0.50]) cylinder(r1 = 6.8, r2 = 4.4, h = max(4.0, h * 0.50), $fn = 4);
                }
            }
        }
        if (sev > 0.12) {
            bevel_drop = (3.0 + h01(1, seed_off) * 7.0) * (0.4 + 1.45 * sev);
            translate([-8, -8, h - bevel_drop]) rotate([0, 0, -45]) rotate([34, 0, 0])
                translate([-14, -14, 0]) cube([28, 28, 32]);
        }
    }
}

module necron_deck_surface_add(inner_min, wall_angle, seed_off) {
    // Crisp blackstone monolith floor uses recessed circuit traces below
}

module necron_deck_surface_cut(inner_min, wall_angle, seed_off) {
    if (is_final()) {
        translate([0, 0, FLOOR_T - 0.42]) linear_extrude(height = 0.65) {
            for (ix = [-2 : 4], iy = [0 : 4]) {
                cx = ix * 25.4 + 12.7; cy = iy * 25.4 + 12.7;
                difference() { circle(r = 5.2, $fn = 8); circle(r = 3.9, $fn = 8); }
                translate([cx - 0.5, cy - 12.0]) square([1.0, 24.0]);
            }
        }
    }
}
// <<<<<<<<<< END BUNDLED: scad/styles/necron.scad <<<<<<<<<<


// >>>>>>>>>> BEGIN BUNDLED: scad/styles/ork.scad >>>>>>>>>>
// =================================================================================
// STYLE: ORK SCRAP FORT (Layered Bolted Plates, Corrugated wave_ribs & Sawtooth Dag)
// 100% Support-Free (<=45 deg jagged gun-slits) | BOSL2 wave_ribs & cuboid rivets
// =================================================================================

module ork_jagged_slit_2d(w, h) {
    ch = min(w * 0.45, h * 0.35);
    polygon([
        [-w/2, 0], [w/2, 0],
        [w/2, h - ch], [w * 0.12, h],
        [-w/2, h - ch * 1.1]
    ]);
}

module ork_wall_skin(len_x, max_h, bay_edges, double_sided=false, seed_off=42) {
    union() {
        core_wall_plinth_core_x(len_x, max_h, double_sided = double_sided, horizontal_grooves = false);
        // Corrugated scrap sheet-metal exterior cladding in final mode!
        if (is_final()) {
            h_tex = max(14.0, max_h - 12.0);
            translate([len_x / 2, 0.35, 9.0 + h_tex / 2]) rotate([90, 0, 0])
                textured_tile("wave_ribs", [len_x - 3.0, h_tex, 1.0], tex_size = [7.5, 14.0], tex_depth = 0.65, anchor = BOTTOM);
            if (double_sided) {
                translate([len_x / 2, WALL_T - 0.35, 9.0 + h_tex / 2]) rotate([-90, 0, 0])
                    textured_tile("wave_ribs", [len_x - 3.0, h_tex, 1.0], tex_size = [7.5, 14.0], tex_depth = 0.65, anchor = BOTTOM);
            }
        }
        // Layered crooked bolted scrap plates welded across the wall face
        n_plates = max(2, floor(len_x / 46));
        for (i = [0 : n_plates - 1]) {
            px = 24.0 + i * ((len_x - 48.0) / max(1, n_plates - 1));
            pz = 18.0 + h01(i * 7.3, seed_off) * max(8.0, min(42.0, max_h - 32.0));
            tilt = (h01(i * 4.9, seed_off + 11) - 0.5) * 12.0;
            pw = 16.0 + h01(i * 6.1, seed_off + 19) * 10.0;
            ph = 9.0 + h01(i * 8.3, seed_off + 23) * 6.0;
            if (pz + ph/2 < max_h - 8.0) {
                translate([px, 0.5, pz]) rotate([0, tilt, 0])
                    cuboid([pw, 3.0, ph], chamfer = 0.6, anchor = CENTER);
            }
        }
    }
}

module ork_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided=false, seed_off=42) {
    // Sawtooth Ork "dag" zigzag cornice strip!
    if (h_ceil > FLOOR_Z && h_min > cornice_z + 12.0) {
        translate([wx, double_sided ? WALL_T/2 : -0.3, cornice_z + 3.0])
            cuboid([bw_bay + 1.2, double_sided ? (WALL_T + 3.6) : 4.0, 5.2], chamfer = 1.2, anchor = CENTER);
        n_t = max(3, floor(bw_bay / 7.5));
        tw = bw_bay / n_t;
        for (t = [0 : n_t - 1]) {
            tx = (wx - bw_bay/2) + (t + 0.5) * tw;
            translate([tx, 1.4, cornice_z + 5.2]) rotate([90, 0, 0]) linear_extrude(height = 3.2)
                polygon([[-tw*0.48, 0], [tw*0.48, 0], [0, 4.6]]);
        }
    }
    if (h_min > 24) {
        core_sill_x(wx, inner_w + 5.0, 10.5, both_sides = double_sided || !SOLID_GROUND_WINDOWS);
    }
}

module ork_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided=false, seed_off=42) {
    sill_z = 13.5;
    slit_h = min(34.0, inner_w * 1.45);
    if (h_min > 26) {
        if (SOLID_GROUND_WINDOWS) {
            translate([wx, 2.5, sill_z]) rotate([90, 0, 0]) linear_extrude(height = 4.0)
                ork_jagged_slit_2d(inner_w * 0.80, min(slit_h, h_min - sill_z - 8.0));
        } else if (h_min >= sill_z + slit_h + 7.0) {
            // Crude jagged Ork firing opening with riveted scrap cross-bar!
            difference() {
                translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    ork_jagged_slit_2d(inner_w * 0.86, slit_h);
                translate([wx, WALL_T/2, sill_z + slit_h * 0.36]) rotate([0, 12, 0])
                    cube([inner_w + 4.0, WALL_T - 2.4, 3.2], center = true);
            }
        } else {
            translate([wx - inner_w * 0.42, -3.0, sill_z]) cube([inner_w * 0.84, WALL_T + 6.0, h_ceil + 10.0]);
        }
    }
}

module ork_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off=42) {
    // Occasional diagonal bolted scrap ram-brace at exterior base (Z=0 grounded!)
    if ((bay_idx % 2 == 1) && h_min > 24) {
        translate([wx, -1.6, 0]) prismoid([inner_w * 0.72, 4.6], [inner_w * 0.50, 2.2], h = 11.0, anchor = BOTTOM);
    }
}

module ork_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    core_sill_x(wx, uw + 4.8, sill_z - 1.5, both_sides = true);
}

module ork_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    sh = 24.0;
    if (h_min >= sill_z + sh + 6.0) {
        translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
            ork_jagged_slit_2d(uw * 0.86, sh);
    } else if (h_min > sill_z + 6.0) {
        translate([wx - uw * 0.42, -3.0, sill_z]) cube([uw * 0.84, WALL_T + 6.0, h_ceil - sill_z + 10.0]);
    }
}

module ork_barricade_bay_cut(bx, h_loc, seed_off=42) {
    for (side = [0, 1]) {
        yy = (side == 0) ? 2.2 : (WALL_T + 1.2);
        translate([bx, yy, 12.0]) rotate([90, 0, 0]) linear_extrude(height = 3.4)
            ork_jagged_slit_2d(20.0, min(14.0, h_loc - 16.0));
    }
}

// Heavy bolted Ork scrap-girder ram buttress with crooked welded iron bands!
module ork_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    w0 = compact ? 10.2 : 13.0;
    d0 = compact ? 7.4  : 10.2;
    union() {
        translate([0, -(d0 - 1.8)/2, 0]) cuboid([w0 + 1.6, d0 + 2.4, 5.5], chamfer = 1.0, anchor = BOTTOM);
        translate([0, -(d0 - 1.8)/2, 0]) cuboid([w0, d0 + 1.8, min(max_h, 54.0)], chamfer = 1.0, edges = "Z", anchor = BOTTOM);
        if (max_h > 54) {
            translate([0, -(d0 - 3.6)/2, 52.0]) cuboid([w0 - 2.2, d0 - 0.4, max_h - 52.0], chamfer = 0.8, edges = "Z", anchor = BOTTOM);
        }
        // Crooked bolted scrap straps across pier face
        for (sz = [18.0, 42.0, 74.0]) {
            if (sz < max_h - 8.0) {
                tilt = (h01(sz + seed_off, seed_off) - 0.5) * 14.0;
                translate([0, -(d0 - 1.2), sz]) rotate([0, tilt, 0])
                    cuboid([w0 + 2.0, 3.0, 4.4], chamfer = 0.7, anchor = CENTER);
            }
        }
    }
}

module ork_corner_pier(h, angle_deg=90, style_idx=0, seed_off=42) {
    sev = sev_clamped();
    difference() {
        union() {
            if (angle_deg == 90) {
                translate([WALL_T/2 - 2.2, WALL_T/2 - 2.2, 0]) cuboid([WALL_T + 3.2, WALL_T + 3.2, h], anchor = BOTTOM);
                if (style_idx != 3) {
                    translate([-3.8, -3.8, 0]) cuboid([13.2, 13.2, h * 0.55], chamfer = 1.2, edges = "Z", anchor = BOTTOM);
                    translate([-2.6, -2.6, h * 0.52]) cuboid([10.4, 10.4, max(4.0, h * 0.48)], chamfer = 1.0, edges = "Z", anchor = BOTTOM);
                }
            } else {
                rotate([0, 0, 22.5]) cylinder(r = WALL_T - 0.65, h = h, $fn = 8);
                if (style_idx != 3) {
                    translate([-2.6, -4.5, 0]) cylinder(r = 8.4, h = h * 0.52, $fn = 8);
                    translate([-1.5, -2.6, h * 0.50]) cylinder(r = 6.2, h = max(4.0, h * 0.50), $fn = 8);
                }
            }
        }
        if (sev > 0.12) {
            bevel_drop = (3.0 + h01(1, seed_off) * 7.0) * (0.4 + 1.45 * sev);
            translate([-8, -8, h - bevel_drop]) rotate([0, 0, -45]) rotate([34, 0, 0])
                translate([-14, -14, 0]) cube([28, 28, 32]);
        }
    }
}

module ork_deck_surface_add(inner_min, wall_angle, seed_off) {
    // Corrugated scrap metal plates welded onto upper deck!
    translate([40, 65, FLOOR_T - 0.35])
        textured_tile("wave_ribs", [210, 145, 0.70], tex_size = [7.0, 14.0], tex_depth = 0.45, anchor = BOTTOM);
}

module ork_deck_surface_cut(inner_min, wall_angle, seed_off) {}
// <<<<<<<<<< END BUNDLED: scad/styles/ork.scad <<<<<<<<<<


// >>>>>>>>>> BEGIN BUNDLED: scad/styles/chaos.scad >>>>>>>>>>
// =================================================================================
// STYLE: CHAOS BASTION (Harsh Beveled Trim, Inverted Arches, Blunted Spikes, Stars)
// 100% Support-Free (<=45 deg harsh chevron arches, flat >=2.4mm blunted spike tips)
// =================================================================================

// Harsh razor-pointed Chaos chevron/inverted-barbed arch (all upper tangents >= 45 deg!)
module chaos_chevron_arch_2d(w, h) {
    pt = min(w * 0.72, h * 0.46);
    polygon([
        [-w/2, 0], [w/2, 0],
        [w * 0.38, h * 0.28], [w/2, h - pt],
        [0, h],
        [-w/2, h - pt], [-w * 0.38, h * 0.28]
    ]);
}

module chaos_wall_skin(len_x, max_h, bay_edges, double_sided=false, seed_off=42) {
    union() {
        core_wall_plinth_core_x(len_x, max_h, double_sided = double_sided, horizontal_grooves = !is_final());
        // Harsh pitted rough stonework relief in final mode (deeply embedded backing!)
        if (is_final()) {
            h_tex = max(14.0, max_h - 12.0);
            translate([len_x / 2, 0.80, 10.0 + h_tex / 2]) rotate([90, 0, 0])
                textured_tile("rough", [len_x - 6.0, h_tex, 1.35], tex_size = [12.0, 12.0], tex_depth = 0.55, anchor = BOTTOM);
            if (double_sided) {
                translate([len_x / 2, WALL_T - 0.80, 10.0 + h_tex / 2]) rotate([-90, 0, 0])
                    textured_tile("rough", [len_x - 6.0, h_tex, 1.35], tex_size = [12.0, 12.0], tex_depth = 0.55, anchor = BOTTOM);
            }
        }
    }
}

module chaos_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided=false, seed_off=42) {
    // Heavy spiked/chamfered Chaos cornice trim
    if (h_ceil > FLOOR_Z && h_min > cornice_z + 12.0) {
        translate([wx, double_sided ? WALL_T/2 : -0.4, cornice_z + 3.5])
            prismoid([bw_bay + 1.2, double_sided ? (WALL_T + 5.2) : 5.2],
                     [bw_bay + 1.2, double_sided ? (WALL_T + 2.4) : 2.8], h = 6.6, anchor = BOTTOM);
        // Raised 8-pointed Chaos Star medallion right above ground bay!
        translate([wx, 1.4, cornice_z + 3.2]) rotate([90, 0, 0]) linear_extrude(height = 3.2)
            chaos_eight_star_2d(r_out = 5.2, r_in = 2.0);
    }
    if (h_min > 24) {
        core_sill_x(wx, inner_w + 6.0, 10.2, both_sides = double_sided || !SOLID_GROUND_WINDOWS);
    }
}

module chaos_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided=false, seed_off=42) {
    sill_z = 12.8;
    ah = min(44.0, inner_w * 1.90);
    if (h_min > 26) {
        if (SOLID_GROUND_WINDOWS) {
            translate([wx, 2.8, sill_z]) rotate([90, 0, 0]) linear_extrude(height = 4.2)
                chaos_chevron_arch_2d(inner_w * 0.86, min(ah, h_min - sill_z - 8.0));
        } else if (h_min >= sill_z + ah + 6.5) {
            // Open barbed Chaos arch with anchored central spiked iron bar!
            difference() {
                translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    chaos_chevron_arch_2d(inner_w * 0.88, ah);
                translate([wx - 1.5, -2.0, sill_z - 1.0]) cube([3.0, WALL_T + 4.0, ah + 2.0]);
                translate([wx, WALL_T/2, sill_z + ah * 0.48]) rotate([0, 45, 0])
                    cube([inner_w * 0.65, WALL_T - 2.2, 2.6], center = true);
                translate([wx, WALL_T/2, sill_z + ah * 0.48]) rotate([0, -45, 0])
                    cube([inner_w * 0.65, WALL_T - 2.2, 2.6], center = true);
            }
        } else {
            translate([wx - inner_w * 0.42, -3.0, sill_z]) cube([inner_w * 0.84, WALL_T + 6.0, h_ceil + 10.0]);
        }
    }
}

module chaos_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off=42) {
    // Low blunted Chaos iron barricades at breach bases (Z=0 grounded!)
    if (is_br && h_min > 20) {
        for (sx = [-inner_w * 0.24, 0, inner_w * 0.24]) {
            translate([wx + sx, -2.2, 0]) prismoid([4.6, 4.6], [2.4, 2.4], h = 10.5, anchor = BOTTOM);
        }
    }
}

module chaos_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    core_sill_x(wx, uw + 5.4, sill_z - 1.5, both_sides = true);
}

module chaos_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    ah = 28.0;
    if (h_min >= sill_z + ah + 5.5) {
        translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
            chaos_chevron_arch_2d(uw * 0.84, ah);
    } else if (h_min > sill_z + 6.0) {
        translate([wx - uw * 0.40, -3.0, sill_z]) cube([uw * 0.80, WALL_T + 6.0, h_ceil - sill_z + 10.0]);
    }
}

module chaos_barricade_bay_cut(bx, h_loc, seed_off=42) {
    for (side = [0, 1]) {
        yy = (side == 0) ? 2.2 : (WALL_T + 1.2);
        translate([bx, yy, 11.0]) rotate([90, 0, 0]) linear_extrude(height = 3.4)
            chaos_chevron_arch_2d(20.0, min(16.0, h_loc - 15.0));
    }
}

// Harsh heavy-beveled Chaos fortress buttress with blunted shoulder horn!
module chaos_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    w0 = compact ? 10.4 : 13.6;
    d0 = compact ? 7.8  : 11.0;
    w1 = w0 - 2.6; d1 = d0 - 3.0;
    union() {
        translate([0, -(d0 - 1.8)/2, 0]) prismoid([w0 + 2.2, d0 + 2.8], [w0 + 0.4, d0 + 2.2], h = 6.5, anchor = BOTTOM);
        translate([0, -(d0 - 1.8)/2, 5.0]) cuboid([w0, d0 + 1.8, min(max_h, 52.0) - 5.0], chamfer = 2.0, edges = "Z", anchor = BOTTOM);
        if (max_h > 52) {
            translate([0, -(d0 - 1.8)/2, 49.5])
                prismoid([w0 + 1.6, d0 + 2.6], [w1 + 0.6, d1 + 2.4], shift = [0, (d0 - d1)/2], h = 6.5, anchor = BOTTOM);
            // Blunted trophy spike rising from shoulder step (>=2.4mm wide tip!)
            if (!compact && max_h > 64) {
                translate([0, -(d0 - 1.0), 53.0]) prismoid([4.8, 4.4], [2.4, 2.4], h = 11.0, anchor = BOTTOM);
            }
            translate([0, -(d1 - 1.8)/2, 53.5]) cuboid([w1, d1 + 1.8, max_h - 53.5], chamfer = 1.6, edges = "Z", anchor = BOTTOM);
        }
    }
}

module chaos_corner_pier(h, angle_deg=90, style_idx=0, seed_off=42) {
    sev = sev_clamped();
    difference() {
        union() {
            if (angle_deg == 90) {
                translate([WALL_T/2 - 2.2, WALL_T/2 - 2.2, 0]) cuboid([WALL_T + 3.2, WALL_T + 3.2, h], chamfer = 1.8, edges = "Z", anchor = BOTTOM);
                if (style_idx != 3) {
                    translate([-3.8, -3.8, 0]) cuboid([13.6, 13.6, h * 0.52], chamfer = 2.4, edges = "Z", anchor = BOTTOM);
                    translate([-2.4, -2.4, h * 0.50]) cuboid([10.0, 10.0, max(4.0, h * 0.50)], chamfer = 1.8, edges = "Z", anchor = BOTTOM);
                    // Blunted corner chaos spire pinnacle (>=2.4mm flat tip!)
                    if (h > 85) {
                        translate([-4.0, -4.0, h - 2.0]) prismoid([8.6, 8.6], [2.6, 2.6], h = 14.0, anchor = BOTTOM);
                    }
                }
            } else {
                rotate([0, 0, 22.5]) cylinder(r = WALL_T - 0.65, h = h, $fn = 8);
                if (style_idx != 3) {
                    translate([-2.6, -4.5, 0]) cylinder(r1 = 9.0, r2 = 7.4, h = h * 0.52, $fn = 8);
                    translate([-1.5, -2.6, h * 0.50]) cylinder(r = 6.0, h = max(4.0, h * 0.50), $fn = 8);
                    if (h > 85) translate([-1.5, -2.6, h - 2.0]) cylinder(r1 = 5.8, r2 = 1.4, h = 14.0, $fn = 8);
                }
            }
        }
        if (sev > 0.25 && !(angle_deg == 90 && h > 85) && !(angle_deg != 90 && h > 85)) {
            bevel_drop = (3.0 + h01(1, seed_off) * 7.0) * (0.4 + 1.45 * sev);
            translate([-8, -8, h - bevel_drop]) rotate([0, 0, -45]) rotate([34, 0, 0])
                translate([-14, -14, 0]) cube([28, 28, 32]);
        }
    }
}

module chaos_deck_surface_add(inner_min, wall_angle, seed_off) {
    translate([40, 65, FLOOR_T - 0.35])
        textured_tile("rough", [210, 145, 0.70], tex_size = [10.0, 10.0], tex_depth = 0.45, anchor = BOTTOM);
}

module chaos_deck_surface_cut(inner_min, wall_angle, seed_off) {}
// <<<<<<<<<< END BUNDLED: scad/styles/chaos.scad <<<<<<<<<<


// >>>>>>>>>> BEGIN BUNDLED: scad/styles/aeldari.scad >>>>>>>>>>
// =================================================================================
// STYLE: AELDARI WRAITHBONE CRAFTWORLD (Swept Ogee/Teardrop Arches & Curved Fins)
// 100% Support-Free (bezier ogee/teardrop apexes >=45 deg) | BOSL2 bezpath_curve
// =================================================================================

// Graceful Aeldari ogee/teardrop arch using BOSL2 bezpath_curve (all upper tangents >= 45 deg!)
module aeldari_ogee_arch_2d(w, h) {
    hw = w / 2.0;
    right_curve = bezpath_curve([
        [hw * 0.72, 0],
        [hw * 1.15, h * 0.28],
        [hw * 0.85, h * 0.68],
        [0, h]
    ], splinesteps = is_final() ? 12 : 7);
    left_curve = [for (i = [len(right_curve) - 1 : -1 : 0]) [-right_curve[i][0], right_curve[i][1]]];
    polygon(points = concat([[0, 0]], right_curve, left_curve));
}

// Recessed Aeldari spirit-stone teardrop gem socket
module aeldari_gem_2d(w, h) {
    polygon([[0, -h/2], [w/2, -h * 0.12], [0, h/2], [-w/2, -h * 0.12]]);
}

module aeldari_wall_skin(len_x, max_h, bay_edges, double_sided=false, seed_off=42) {
    // Smooth organic flowing wraithbone core with graceful horizontal sweeping rib lines
    union() {
        core_wall_plinth_core_x(len_x, max_h, double_sided = double_sided, horizontal_grooves = false);
        for (z = [36.0, 68.0, 106.0]) {
            if (z < max_h - 6.0) {
                translate([0, -1.0, z]) rotate([90, 0, 90]) linear_extrude(height = len_x)
                    polygon([[1.4, -1.2], [0, 0], [0, 1.8], [1.4, 3.0]]);
                if (double_sided) {
                    translate([0, WALL_T + 1.0, z]) mirror([0, 1, 0]) rotate([90, 0, 90]) linear_extrude(height = len_x)
                        polygon([[1.4, -1.2], [0, 0], [0, 1.8], [1.4, 3.0]]);
                }
            }
        }
    }
}

module aeldari_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided=false, seed_off=42) {
    // Swept wraithbone spirit-stone oval medallion above ground arch!
    if (h_ceil > FLOOR_Z && h_min > cornice_z + 12.0) {
        translate([wx, 1.2, cornice_z + 4.5]) rotate([90, 0, 0]) linear_extrude(height = 2.8)
            aeldari_gem_2d(7.5, 11.5);
        if (double_sided) {
            translate([wx, WALL_T + 1.6, cornice_z + 4.5]) rotate([90, 0, 0]) linear_extrude(height = 2.8)
                aeldari_gem_2d(7.5, 11.5);
        }
    }
    if (h_min > 24) {
        core_sill_x(wx, inner_w + 4.4, 10.4, both_sides = double_sided || !SOLID_GROUND_WINDOWS);
    }
}

module aeldari_ground_bay_cut(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, double_sided=false, seed_off=42) {
    sill_z = 12.5;
    ah = min(46.0, inner_w * 2.15);
    if (h_min > 26) {
        if (SOLID_GROUND_WINDOWS) {
            translate([wx, 2.6, sill_z]) rotate([90, 0, 0]) linear_extrude(height = 4.0)
                aeldari_ogee_arch_2d(inner_w * 0.84, min(ah, h_min - sill_z - 8.0));
        } else if (h_min >= sill_z + ah + 6.5) {
            // Swept twin-teardrop Aeldari wraithbone portal (central graceful spine anchored top & bottom!)
            difference() {
                translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    aeldari_ogee_arch_2d(inner_w * 0.90, ah);
                translate([wx - 1.2, -2.0, sill_z - 1.0]) cube([2.4, WALL_T + 4.0, ah + 2.0]);
            }
        } else {
            bw_c = min(inner_w * 0.76, 16.0);
            translate([wx - bw_c/2, -3.0, sill_z]) cube([bw_c, WALL_T + 6.0, h_ceil + 10.0]);
        }
    }
}

module aeldari_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off=42) {}

module aeldari_upper_bay_add(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    core_sill_x(wx, uw + 4.0, sill_z - 1.5, both_sides = true);
}

module aeldari_upper_bay_cut(wx, uw, bw_bay, h_min, h_ceil, sill_z, bay_idx, double_sided=false, seed_off=42) {
    ah = 30.0;
    if (h_min >= sill_z + ah + 5.5) {
        translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
            aeldari_ogee_arch_2d(uw * 0.86, ah);
    } else if (h_min > sill_z + 6.0) {
        translate([wx - uw * 0.38, -3.0, sill_z]) cube([uw * 0.76, WALL_T + 6.0, h_ceil - sill_z + 10.0]);
    }
}

module aeldari_barricade_bay_cut(bx, h_loc, seed_off=42) {
    for (side = [0, 1]) {
        yy = (side == 0) ? 2.2 : (WALL_T + 1.2);
        translate([bx, yy, 11.0]) rotate([90, 0, 0]) linear_extrude(height = 3.4)
            aeldari_ogee_arch_2d(18.0, min(16.0, h_loc - 15.0));
    }
}

// Tall sleek curved Aeldari wraithbone buttress fin (smooth BOSL2 bezier profile extruded in Y-Z!)
module aeldari_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    fw = compact ? 6.4 : 8.6;
    fd = compact ? 7.6 : 11.4;
    profile = bezpath_curve([
        [-fd, 0],
        [-fd * 0.92, max_h * 0.35],
        [-fd * 0.45, max_h * 0.72],
        [-1.8, max_h]
    ], splinesteps = is_final() ? 12 : 7);
    pts = concat([[2.0, 0]], profile, [[2.0, max_h]]);
    union() {
        translate([-fw/2, 0, 0]) rotate([90, 0, 90]) linear_extrude(height = fw) polygon(points = pts);
        // Sculpted spirit-stone boss near mid-fin
        if (!compact && max_h > 44) {
            translate([0, -fd * 0.62, max_h * 0.36]) rotate([90, 0, 0]) linear_extrude(height = 2.6)
                aeldari_gem_2d(4.6, 8.2);
        }
    }
}

module aeldari_corner_pier(h, angle_deg=90, style_idx=0, seed_off=42) {
    sev = sev_clamped();
    difference() {
        union() {
            if (angle_deg == 90) {
                translate([WALL_T/2 - 2.2, WALL_T/2 - 2.2, 0]) cuboid([WALL_T + 3.0, WALL_T + 3.0, h], rounding = 2.0, edges = "Z", anchor = BOTTOM);
                if (style_idx != 3) {
                    // Graceful tapered wraithbone spire column!
                    translate([-3.0, -3.0, 0]) cylinder(r1 = 8.4, r2 = 5.4, h = h * 0.60, $fn = 16);
                    translate([-2.0, -2.0, h * 0.58]) cylinder(r1 = 5.4, r2 = 2.4, h = max(6.0, h * 0.46), $fn = 16);
                }
            } else {
                cylinder(r = WALL_T - 0.65, h = h, $fn = 16);
                if (style_idx != 3) {
                    translate([-2.5, -4.33, 0]) cylinder(r1 = 8.2, r2 = 5.2, h = h * 0.58, $fn = 16);
                    translate([-1.5, -2.60, h * 0.56]) cylinder(r1 = 5.2, r2 = 2.4, h = max(6.0, h * 0.48), $fn = 16);
                }
            }
        }
        if (sev > 0.25 && style_idx == 3) {
            bevel_drop = (3.0 + h01(1, seed_off) * 7.0) * (0.4 + 1.45 * sev);
            translate([-8, -8, h - bevel_drop]) rotate([0, 0, -45]) rotate([34, 0, 0])
                translate([-14, -14, 0]) cube([28, 28, 32]);
        }
    }
}

module aeldari_deck_surface_add(inner_min, wall_angle, seed_off) {}

module aeldari_deck_surface_cut(inner_min, wall_angle, seed_off) {
    if (is_final()) {
        // Flowing concentric wraithbone floor arcs (offset from tactical V-groove Z planes!)
        translate([0, 0, FLOOR_T - 0.34]) linear_extrude(height = 0.65) {
            for (r = [36 : 22 : 124]) {
                difference() { circle(r = r, $fn = 32); circle(r = r - 0.95, $fn = 32); }
            }
        }
    }
}
// <<<<<<<<<< END BUNDLED: scad/styles/aeldari.scad <<<<<<<<<<


// >>>>>>>>>> BEGIN BUNDLED: scad/overlays.scad >>>>>>>>>>
// =================================================================================
// LAYER 3: STACKABLE FACTION & ENVIRONMENT OVERLAYS (overlays.scad)
// Independent 0.0-1.0 sliders: TYRANID_INFESTATION, JUNGLE_OVERGROWTH,
// CHAOS_CORRUPTION, ORK_LOOTING — strictly exterior-only, breach-clamped (<=46mm),
// Z=0-grounded, support-free (<=45 deg), and zero floating islands!
// =================================================================================

// Applied INSIDE the roofline intersection mask (so exterior wall overlays trim cleanly!)
module apply_wall_overlays_masked(len_x, bay_edges, heights, breach_x, double_sided=false, seed_off=801) {
    if (TYRANID_INFESTATION > 0.05) {
        overlay_tyranid_wall(len_x, bay_edges, heights, TYRANID_INFESTATION, seed_off + 11);
        if (double_sided) {
            translate([0, WALL_T, 0]) mirror([0, 1, 0])
                overlay_tyranid_wall(len_x, bay_edges, heights, TYRANID_INFESTATION * 0.75, seed_off + 19);
        }
    }
    if (JUNGLE_OVERGROWTH > 0.05) {
        overlay_jungle_wall(len_x, bay_edges, heights, JUNGLE_OVERGROWTH, seed_off + 31);
        if (double_sided) {
            translate([0, WALL_T, 0]) mirror([0, 1, 0])
                overlay_jungle_wall(len_x, bay_edges, heights, JUNGLE_OVERGROWTH * 0.75, seed_off + 37);
        }
    }
    if (CHAOS_CORRUPTION > 0.05) {
        overlay_chaos_wall(len_x, bay_edges, heights, CHAOS_CORRUPTION, seed_off + 53);
    }
    if (ORK_LOOTING > 0.05) {
        overlay_ork_wall(len_x, bay_edges, heights, breach_x, ORK_LOOTING, seed_off + 71);
    }
}

// Applied AFTER the roofline intersection mask (strictly on tall intact piers, NEVER violating BREACH_MAX_H!)
module apply_roofline_overlays(len_x, bay_edges, heights, breach_x, seed_off=851) {
    if (CHAOS_CORRUPTION > 0.15) {
        overlay_chaos_roof_spikes(len_x, bay_edges, heights, breach_x, CHAOS_CORRUPTION, seed_off);
    }
}

// Exterior corner-pier accents (Tyranid spore chimney / Jungle root grip / Chaos star)
module apply_corner_overlays(h_corner, angle_deg=90, seed_off=701) {
    if (TYRANID_INFESTATION > 0.15) {
        ty_s = min(1.0, TYRANID_INFESTATION);
        // Ribbed Tyranid spore chimney fused against exterior corner foot (Z=0 grounded!)
        translate([-7.5, -7.5, 0])
            overlay_tyranid_chimney(min(h_corner * 0.45, 22.0 + 20.0 * ty_s), r0 = 4.2 + 1.8 * ty_s);
    }
    if (JUNGLE_OVERGROWTH > 0.15) {
        jg_s = min(1.0, JUNGLE_OVERGROWTH);
        // Gnarled root buttress clasping corner foot (clipped cleanly to Z>=0)
        intersection() {
            translate([-5.5, -5.5, 0]) rotate([0, 0, -45]) {
                for (a = [-28, 0, 28]) {
                    rotate([0, 0, a]) {
                        p = bezpath_curve([[0, 2.0, 18.0 * jg_s + 8.0], [0, -2.5, 10.0 * jg_s + 4.0], [0, -6.0, 3.0], [0, -9.5 * jg_s - 2.0, -1.0]], splinesteps = 8);
                        path_sweep(circle(r = 1.6 + 0.7 * jg_s, $fn = 8), p);
                    }
                }
            }
            translate([-24, -24, 0]) cube([36, 36, 48]);
        }
    }
}

// ---------------------------------------------------------------------------------
// 1. TYRANID INFESTATION: BOSL2 metaballs() creep mounds, chitin chimneys & tendrils
// ---------------------------------------------------------------------------------
module overlay_tyranid_wall(len_x, bay_edges, heights, intensity, seed_off) {
    inten = min(1.0, max(0.0, intensity));
    vox = is_final() ? 1.55 : 2.4;
    n_sites = max(1, min(3, floor(1 + 2.2 * inten)));

    for (k = [0 : n_sites - 1]) {
        cx = 22.0 + (len_x - 44.0) * ((k + 0.5) / n_sites) + (h01(k * 7.1, seed_off) - 0.5) * 14.0;
        h_loc = height_at_x(heights, len_x, cx);
        if (cx > 16 && cx < len_x - 16 && h_loc > 20) {
            // 1) Localized BOSL2 metaballs() biomass creep mound seated flat on Z=0 & embedded 1.8mm into wall!
            rm = 4.2 + 2.4 * inten;
            intersection() {
                union() {
                    // Solid grounding core ensures 100% single connected component (no detached micro-droplets!)
                    translate([cx, -1.6, 0]) cuboid([16.0 + 6.0 * inten, 7.6, 4.4], chamfer = 1.0, anchor = BOTTOM);
                    translate([cx, -2.0, 2.8])
                        metaballs([
                            move([0, 2.0, 0.5]),                  mb_sphere(rm * 1.08),
                            move([-rm * 1.02, 0.8, -0.5]),        mb_sphere(rm * 0.88),
                            move([ rm * 1.02, 0.6, -0.4]),        mb_sphere(rm * 0.85),
                            move([0, -1.0, -0.7]),                mb_capsule(h = rm * 1.4, r = rm * 0.60),
                            move([0, 1.6, rm * 0.65]),            mb_sphere(rm * 0.72)
                        ], bounding_box = [[-14, -10, -4], [14, 6, 13]], voxel_size = vox, isovalue = 1.0);
                }
                translate([cx - 16, -11.0, 0]) cube([32, 13.5, min(19.0, h_loc - 3.0)]);
            }

            // 2) Ribbed chitin spore chimney rising cleanly out of biomass mound
            if (inten > 0.35 && h_loc > 28) {
                ch_h = min(h_loc - 8.0, 14.0 + 16.0 * inten);
                translate([cx + (k % 2 == 0 ? 4.2 : -4.2), -3.2, 0])
                    overlay_tyranid_chimney(ch_h, r0 = 3.2 + 1.2 * inten);
            }

            // 3) Creeping BOSL2 bezier path_sweep() tendril fused solidly into exterior wall (back always deep inside wall!)
            if (h_loc > 34) {
                th = min(h_loc - 10.0, 26.0 + 38.0 * inten);
                sw = (k % 2 == 0 ? 1 : -1) * (3.6 + 3.2 * inten);
                p = bezpath_curve([
                    [cx,            1.0, 0.0],
                    [cx + sw * 0.5, 0.8, th * 0.35],
                    [cx - sw * 0.4, 0.8, th * 0.72],
                    [cx + sw * 0.2, 1.2, th]
                ], splinesteps = is_final() ? 10 : 6);
                intersection() {
                    path_sweep(circle(r = 1.9 + 0.5 * inten, $fn = 8), p, scale = [1.0, 0.95]);
                    translate([cx - 18, -6.0, 0]) cube([36, 8.6, h_loc - 6.0]);
                }
            }
        }
    }
}

module overlay_tyranid_chimney(h, r0=4.0) {
    // Self-supporting 45-deg ribbed chitin stack (zero overhangs >45 deg!)
    union() {
        cylinder(r1 = r0, r2 = r0 * 0.58, h = h, $fn = 8);
        for (rz = [4.0 : 5.5 : h - 4.0]) {
            frac = rz / h;
            rr = r0 * (1.0 - 0.42 * frac);
            translate([0, 0, rz]) {
                cylinder(r1 = rr, r2 = rr + 1.1, h = 1.4, $fn = 8);
                translate([0, 0, 1.4]) cylinder(r1 = rr + 1.1, r2 = rr * 0.92, h = 1.4, $fn = 8);
            }
        }
    }
}

// ---------------------------------------------------------------------------------
// 2. JUNGLE OVERGROWTH: Gnarled bezier roots, >=45 deg climbing vines & moss mounds
// ---------------------------------------------------------------------------------
module overlay_jungle_wall(len_x, bay_edges, heights, intensity, seed_off) {
    inten = min(1.0, max(0.0, intensity));
    n_vines = max(2, floor(2 + 4.5 * inten));

    for (i = [0 : n_vines - 1]) {
        vx = 18.0 + (len_x - 36.0) * ((i + 0.5) / n_vines) + (h01(i * 6.3, seed_off) - 0.5) * 10.0;
        h_loc = height_at_x(heights, len_x, vx);
        if (vx > 14 && vx < len_x - 14 && h_loc > 22) {
            // 1) Climbing gnarled vine fused solidly into exterior wall face (strictly ascending >=45 deg!)
            vh = min(h_loc - 8.0, 22.0 + 62.0 * inten * (0.55 + 0.45 * h01(i * 4.1, seed_off + 9)));
            dir = (i % 2 == 0) ? 1 : -1;
            amp = min(6.5, vh * 0.16);
            p = bezpath_curve([
                [vx,            1.0, 0.0],
                [vx + dir*amp,  0.0, vh * 0.34],
                [vx - dir*amp,  0.1, vh * 0.68],
                [vx + dir*2.0,  1.2, vh]
            ], splinesteps = is_final() ? 10 : 6);
            intersection() {
                path_sweep(circle(r = 1.5 + 0.6 * inten, $fn = 8), p, scale = [1.0, 0.72]);
                translate([vx - 16, -6.0, 0]) cube([32, 8.2, h_loc - 5.0]);
            }

            // 2) Spreading ground roots gripping exterior plinth (clipped cleanly to Z>=0!)
            intersection() {
                for (r_ang = [-35, 0, 35]) {
                    rp = bezpath_curve([
                        [vx, 1.2, 6.0 + 4.0 * inten],
                        [vx + sin(r_ang)*2.5, -1.8, 3.8],
                        [vx + sin(r_ang)*5.0, -4.5, 1.5],
                        [vx + sin(r_ang)*7.5, -7.2 * inten - 1.5, -0.8]
                    ], splinesteps = 6);
                    path_sweep(circle(r = 1.45 + 0.5 * inten, $fn = 7), rp, scale = [1.0, 0.70]);
                }
                translate([vx - 14, -10.5, 0]) cube([28, 12.5, 16.0]);
            }

            // 3) Terraced organic moss cushion mounds at plinth base (Z=0 grounded, ZERO floating noise peaks!)
            if (inten > 0.30) {
                mw = 10.0 + 8.0 * inten;
                md = 4.0 + 3.2 * inten;
                mh = 3.2 + 2.8 * inten;
                translate([vx, -md * 0.35, 0])
                    prismoid([mw, md + 2.6], [mw * 0.68, md * 0.65 + 2.0], h = mh, anchor = BOTTOM);
                if (is_final()) {
                    for (m = [-1, 0, 1]) {
                        mx = vx + m * (mw * 0.24);
                        my = -md * (0.35 + 0.22 * abs(m));
                        mr = 2.0 + 1.4 * inten;
                        translate([mx, my, 0]) cylinder(r1 = mr * 1.15, r2 = mr * 0.72, h = mh * (0.78 + 0.22 * (1 - abs(m))), $fn = 8);
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------
// 3. CHAOS CORRUPTION: Heavy beveled trim, 8-pointed star plaques & blunted spikes
// ---------------------------------------------------------------------------------
module chaos_eight_star_2d(r_out=6.5, r_in=2.4) {
    union() {
        for (a = [0 : 45 : 315]) {
            rotate([0, 0, a]) polygon([[0, -r_in * 0.6], [r_out, -0.7], [r_out, 0.7], [0, r_in * 0.6]]);
        }
        circle(r = r_in * 1.15, $fn = 8);
    }
}

module overlay_chaos_wall(len_x, bay_edges, heights, intensity, seed_off) {
    inten = min(1.0, max(0.0, intensity));
    n_bays = len(bay_edges) - 1;
    for (i = [0 : n_bays - 1]) {
        wx = (bay_edges[i] + bay_edges[i + 1]) / 2.0;
        h_loc = height_at_x(heights, len_x, wx);
        // Raised 8-pointed Chaos Star medallion mounted on solid octagonal backing plaque (zero slivers!)
        if (h_loc > 76 && h01(i * 9.3, seed_off) < (0.35 + 0.65 * inten)) {
            translate([wx, 2.0, 67.5]) rotate([90, 0, 0]) linear_extrude(height = 3.2)
                circle(r = 5.2 + 1.2 * inten, $fn = 8);
            translate([wx, 1.8, 67.5]) rotate([90, 0, 0]) linear_extrude(height = 4.2)
                chaos_eight_star_2d(r_out = 5.4 + 1.4 * inten, r_in = 2.2);
        }
        // Heavy chamfered desecration armor chevron near base plinth (Z=0 grounded, embedded 1.8mm!)
        if (inten > 0.35 && h_loc > 20) {
            translate([wx, -1.2, 0]) prismoid([12.0 + 4.0 * inten, 6.2], [7.0, 3.8], h = 7.5 + 3.0 * inten, anchor = BOTTOM);
        }
    }
}

module overlay_chaos_roof_spikes(len_x, bay_edges, heights, breach_x, intensity, seed_off) {
    inten = min(1.0, max(0.0, intensity));
    // Blunted trophy/icon spikes (>=2.4mm flat tip!) strictly atop tall solid piers (>54mm, never on <=2" breach zones!)
    for (px = bay_edges) {
        if (px > 10 && px < len_x - 10 && (breach_x <= 0 || px < breach_x - 6)) {
            hp = height_at_x(heights, len_x, px);
            if (hp > 54.0 && h01(px * 3.1, seed_off) < (0.30 + 0.70 * inten)) {
                sh = 9.0 + 7.0 * inten;
                // Anchor 3.5mm deep into pier crown so spalling NEVER detaches a spike!
                translate([px, WALL_T * 0.5, hp - 3.5])
                    prismoid([5.4, 5.4], [2.4, 2.4], h = sh + 3.5, anchor = BOTTOM);
            }
        }
    }
}

// ---------------------------------------------------------------------------------
// 4. ORK LOOTING: Crooked bolted scrap plates, wave_ribs lean-tos & sawtooth "dag" trim
// ---------------------------------------------------------------------------------
module overlay_ork_wall(len_x, bay_edges, heights, breach_x, intensity, seed_off) {
    inten = min(1.0, max(0.0, intensity));
    n_bays = len(bay_edges) - 1;

    for (i = [0 : n_bays - 1]) {
        wx = (bay_edges[i] + bay_edges[i + 1]) / 2.0;
        bw = bay_edges[i + 1] - bay_edges[i];
        h_loc = height_at_x(heights, len_x, wx);
        in_breach = (breach_x > 0 && wx >= breach_x - 6);
        max_z = in_breach ? min(h_loc - 4.0, BREACH_MAX_H - 3.0) : (h_loc - 6.0);

        if (h01(i * 11.7, seed_off) < (0.35 + 0.65 * inten) && max_z > 16.0) {
            // 1) Corrugated scrap lean-to plate seated flat on Z=0 at exterior wall base!
            pw = min(bw * 0.72, 16.0 + 10.0 * inten);
            ph = min(max_z - 2.0, 12.0 + 10.0 * inten);
            if (is_final()) {
                intersection() {
                    translate([wx, -1.2, ph / 2]) rotate([90, 0, 0])
                        textured_tile("wave_ribs", [pw, ph, 3.2], tex_size = [5.0, 10.0], tex_depth = 0.70, anchor = CENTER);
                    translate([wx - pw/2, -4.5, 0]) cube([pw, 6.4, ph]);
                }
            } else {
                translate([wx, -0.8, 0]) cuboid([pw, 3.8, ph], chamfer = 0.6, anchor = BOTTOM);
            }

            // 2) Crooked bolted scrap armor patch higher on exterior wall (embedded 1.8mm, rivets deeply seated!)
            if (max_z > 38.0 && inten > 0.25) {
                pz = min(max_z - 10.0, 22.0 + h01(i * 5.3, seed_off + 7) * 26.0);
                sw = min(bw * 0.66, 15.0 + 8.0 * inten);
                sh = 9.0 + 5.0 * inten;
                tilt = (h01(i * 8.1, seed_off + 13) - 0.5) * 14.0;
                translate([wx, 0.2, pz]) rotate([0, tilt, 0]) {
                    cuboid([sw, 3.8, sh], chamfer = 0.7, anchor = CENTER);
                    // Proud corner bolt rivets embedded 0.8mm into plate front face (zero floating heads!)
                    for (rx = [-sw*0.36, sw*0.36], rz = [-sh*0.30, sh*0.30]) {
                        translate([rx, -1.2, rz]) rotate([90, 0, 0]) cylinder(r1 = 1.1, r2 = 0.7, h = 1.8, $fn = 6);
                    }
                }
            }

            // 3) Sawtooth Ork "dag" zigzag trim crowning the solid corrugated lean-to plate (zero floating teeth!)
            if (inten > 0.45 && ph > 10.0) {
                n_teeth = max(3, floor(pw / 6.5));
                tw = pw / n_teeth;
                for (t = [0 : n_teeth - 1]) {
                    tx = (wx - pw / 2) + (t + 0.5) * tw;
                    translate([tx, 1.0, ph - 1.45]) rotate([90, 0, 0]) linear_extrude(height = 3.8)
                        polygon([[-tw * 0.46, 0], [tw * 0.46, 0], [0, 4.6]]);
                }
            }
        }
    }
}
// <<<<<<<<<< END BUNDLED: scad/overlays.scad <<<<<<<<<<


// --- BUILD SELECTED PIECE ---
build_piece_11e();
