/* =================================================================================
   WARHAMMER 40,000 (11TH EDITION) PROCEDURAL GOTHIC TERRAIN GENERATOR (v5)
   All 5 Event Companion footprint archetypes + printable templates.
   Ultra-Variety Multi-Order & Multi-Silhouette Sector Imperialis Architecture:
   - 4 Imperial Architectural Orders (Cathedral, Shrine/Gablet, Fortress Bastion,
     High-Gothic Rose Cloister) with distinct window tracery, buttresses & cornices
   - 6 Distinct Superstructure Crowns & Silhouettes per archetype:
       * Steep 45-deg Pitched Cathedral Nave Gables (with gable oculus!)
       * Castellated Fortress Crenellations / Battlements
       * Spired Gothic Belfry Pinnacles & Octagonal Turrets vs Blasted Low Corners
       * Soaring Intact 2nd-Story Open Gothic Windows vs Shattered Mullion Stumps
       * Twin-Tower Blown-Out Gatehouse Breaches & Skewed Bastion Walls
   - Rich Per-Bay & Exterior Feature Variety:
       * Armored X-Braced Sanctum Blast Doors, Shrine Reliquary Cross Alcoves,
         Fortified Arrow-Slit Walls, Industrial Mechanicus Conduit Pipes,
         Gothic Shield Plaques & Shattered Column Drums in Rubble Piles
   - 3 Distinct Upper Deck Floor Patterns (flagstones, diamond parquet, deck plate)
   100% Manifold | Support-Free FDM (<=45 deg overhangs) | Zero Floating Islands
   Self-locking slide-in decks | Single-plate 220x220mm flat-pack nesting
   ================================================================================= */

/* [Archetype & Export Selection] */
// Select which terrain piece or footprint template to generate
PIECE_TYPE = "large_L_ruin"; // [large_L_ruin, angled_center_ruin, medium_corner_ruin, long_wall_strip, short_light_barricade, footprint_template]

// Mirror geometry left-to-right (use for symmetric boards and angled center pairs)
MIRROR_PIECE = false;

// "assembled" = preview/single-piece; "flat_pack" = deck nested flat beside walls (support-free FDM)
PRINT_LAYOUT = "flat_pack"; // [assembled, flat_pack]

// Export both parts together, or isolate walls/deck for separate print plates
PRINT_PART = "all"; // [all, walls_only, deck_only]

// Show official 11th Ed footprint boundary as translucent ghost in OpenSCAD preview (ignored in STL)
INCLUDE_FOOTPRINT_PREVIEW = true;

/* [Procedural Controls] */
// Random seed drives architectural order, silhouette, crown, corner turret, doors, pipes & rubble
SEED = 42; // [1:1:9999]

// Lock a specific Imperial architectural order, or "auto" to randomize per SEED
STYLE_OVERRIDE = "auto"; // [auto, cathedral, shrine, bastion, cloister]

// Controls fracture amplitude (0.0 = cleaner architecture, 1.0 = heavy battle damage)
RUIN_SEVERITY = 0.50; // [0.0:0.05:1.0]

// Visually shutter ground-floor arches (<=3") to match 11th Ed Solid rule & remove bridging
SOLID_GROUND_WINDOWS = true;

// Fused masonry rubble piles + shattered column drums tucked along outer wall footing
ADD_EXTERIOR_RUBBLE = true;

// Carve ashlar masonry joints & shell-impact battle damage into wall faces
SURFACE_DETAIL = true;

/* [11th Edition Rules Dimensions (mm)] */
// Upper floor height: 82mm (> 76.2mm / 3") triggers Plunging Fire & clears tall ground models
FLOOR_Z = 82.0; // [78:1:96]

// Unobstructed upper deck depth (65mm comfortably holds 32mm, 40mm, and 50mm bases)
DECK_DEPTH = 65.0; // [50:1:75]

// Maximum height of vehicle-crossable breach sections & Light terrain (must stay <= 50.8mm / 2")
BREACH_MAX_H = 46.0; // [36:1:49]

// Nominal wall height at fortified corners (seeds vary dramatically across 114..168mm)
CORNER_H = 148.0; // [125:1:165]

/* [Print Tuning & Tolerances] */
WALL_T = 7.0;          // Structural wall thickness
FLOOR_T = 4.5;         // Drop-in upper deck thickness
FIT_TOL = 0.35;        // Clearance between slide-in deck and walls in flat_pack mode
CURB_H = 3.2;          // Low exposed-edge deck curb (clears overhanging weapons/cloaks)
$fn = 24;              // Set to 36-48 for final STL export

/* [Footprint Template Options] */
// Used only when PIECE_TYPE == "footprint_template"
FOOTPRINT_SHAPE = "large_rect"; // [large_rect, angled_poly, medium_rect, long_strip, short_strip]
TEMPLATE_STYLE = "frame"; // [frame, solid]
TEMPLATE_THICKNESS = 1.4; // [1.0:0.2:2.4]
// Split long templates (254mm / 292mm) with dovetail joints to fit 220x220mm beds
SPLIT_TEMPLATE = false;

// --- INTERNAL CONSTANTS ---
EPS = 0.05;
COURSE_H = 6.5;        // Primary ashlar masonry course height
RUIN_STEP_H = 3.25;    // Half-course fracture quantization for jagged masonry
BAY_W = 40.0;          // Horizontal gothic bay pitch
LEDGE_W = 10.0;        // 45-deg continuous interior deck ledger width
TAB_DEPTH = 3.0;       // Anti-tip slide-in locking tab depth into wall
TAB_W = 14.0;          // Locking tab width along wall

// --- HIGH-ENTROPY DETERMINISTIC PRNG (OpenSCAD-safe, degree-aware) ---
function _mix(n) =
    let(
        a = ((n * 1103515245 + 12345) % 2147483647),
        b = ((a * 48271 + 97531) % 2147483647)
    )
    abs(b) / 2147483647.0;

function h01(x, s=SEED) =
    let(
        k = round(x * 137.0) + round(s * 7919.0),
        v = sin(k * 91.37 + s * 43.19) * 18473.619 + _mix(abs(k) + 17)
    )
    v - floor(v);

function pick_int(k, n, s=SEED) =
    floor(h01(k * 7.13 + 2.71, s + k * 13) * n) % n;

// 0=cathedral, 1=shrine (triple lancet + gablets), 2=bastion (bunker ribs + chunky piers), 3=cloister (rose medallion)
function resolved_order(s=SEED) =
    (STYLE_OVERRIDE == "cathedral") ? 0 :
    (STYLE_OVERRIDE == "shrine")    ? 1 :
    (STYLE_OVERRIDE == "bastion")   ? 2 :
    (STYLE_OVERRIDE == "cloister")  ? 3 :
    (s + pick_int(101, 4, s)) % 4;

// =================================================================================
// TOP-LEVEL DISPATCHER
// =================================================================================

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

// =================================================================================
// 1. LARGE L-RUIN (Fits 11.5" x 7" / 292.1 x 177.8 mm)
//    Combined flat_pack print envelope: <= 218 x 192 mm (fits 220x220mm beds)
// =================================================================================
module build_large_L_ruin() {
    order = resolved_order(SEED);
    // 6 genuinely distinct building archetypes cycling cleanly across seeds!
    macro = (SEED + pick_int(11, 6, SEED)) % 6;
    deck_style = pick_int(17, 3, SEED);
    // 0=square watchtower, 1=octagonal turret, 2=spired belfry pinnacle, 3=blasted low corner
    corner_style = (macro == 1) ? 3 : (macro == 4) ? 2 : pick_int(23, 3, SEED);
    // Optional vertical industrial conduit pipes (especially on Bastion/Cathedral ruins)
    has_pipes = (order == 2) || (pick_int(29, 3, SEED) == 0);
    // Optional crenellated battlements along intact top ledges
    cren_a = (macro == 4 || (order == 2 && pick_int(31, 2, SEED) == 0));
    cren_b = (macro == 4 || (macro == 0 && pick_int(33, 2, SEED) == 0));

    L_A = 190 + round(h01(31, SEED) * 16); // 190..206mm
    L_B = 130 + round(h01(37, SEED) * 14); // 130..144mm
    deck_a = 134;
    deck_b = 110;
    tabs_a = [28, 96];
    tabs_b = [28, 76];
    tol = (PRINT_LAYOUT == "flat_pack") ? FIT_TOL : 0;
    pocket_slide = (PRINT_LAYOUT == "flat_pack") ? 4.0 : 0;

    // 6 DRAMATICALLY DIFFERENT MACRO SILHOUETTES:
    //   0: Tall Wing A Cathedral Gable (pitched roof peak!) + Low Shattered Wing B parapet
    //   1: Blasted Low Corner (100mm!) + Soaring Intact Mid-Wing A Tower + Mid Wing B
    //   2: Soaring 2-Story Wing B Cathedral Gallery (intact open upper windows + gable!) + Low Wing A
    //   3: Both Wings Soaring Cathedral Basilica (open upper Gothic windows on BOTH wings!)
    //   4: Crenellated Fortress Keep (low-mid castellated battlements on both wings + towering Belfry Corner Spire!)
    //   5: Twin-Bastion Artillery Saddle (tall corner + huge blasted mid-wing crater + tall end-spire!)
    h_corner =
        (macro == 0) ? min(158, CORNER_H + 6)  :
        (macro == 1) ? 100                     :
        (macro == 2) ? min(156, CORNER_H + 4)  :
        (macro == 3) ? min(162, CORNER_H + 10) :
        (macro == 4) ? min(164, CORNER_H + 12) :
                       min(158, CORNER_H + 6);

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

    // Wing collapse profile modes:
    //   0=tapering, 1=blasted-corner mid-tower, 2=intact gallery, 3=shattered fangs, 4=twin saddle, 5=pitched cathedral gable!
    mode_a = (macro == 0) ? 5 : (macro == 1) ? 1 : (macro == 2) ? 3 : (macro == 3) ? 2 : (macro == 4) ? 6 : 4;
    mode_b = (macro == 0) ? 3 : (macro == 1) ? 0 : (macro == 2) ? 5 : (macro == 3) ? 2 : (macro == 4) ? 6 : 3;
    breach_a = (macro == 2 || macro == 4) ? 142 : (macro == 3) ? 162 : 152;

    if (PRINT_PART == "all" || PRINT_PART == "walls_only") {
        union() {
            gothic_wall_segment(
                len_x = L_A, h_start = h_corner, h_ceil = h_ceil_a, h_end = 22,
                prot_x = deck_a + 4, prot_h = FLOOR_Z + 12,
                breach_x = breach_a, has_deck = true, deck_len = deck_a,
                tab_xs = tabs_a, pocket_slide = pocket_slide,
                order = order, profile_mode = mode_a,
                crenellated = cren_a, has_pipes = has_pipes,
                seed_off = SEED + 11
            );
            rotate([0, 0, 90]) mirror([0, 1, 0])
                gothic_wall_segment(
                    len_x = L_B, h_start = h_corner, h_ceil = h_ceil_b, h_end = FLOOR_Z + 12,
                    prot_x = deck_b + 4, prot_h = FLOOR_Z + 12,
                    breach_x = L_B + 10, has_deck = true, deck_len = deck_b,
                    tab_xs = tabs_b, pocket_slide = pocket_slide,
                    order = order, profile_mode = mode_b,
                    crenellated = cren_b, has_pipes = false,
                    seed_off = SEED + 53
                );
            corner_pier_90(h_corner, order = order, style = corner_style, seed_off = SEED + 7);
        }
    }

    if (PRINT_PART == "all" || PRINT_PART == "deck_only") {
        if (PRINT_LAYOUT == "assembled") {
            translate([0, 0, FLOOR_Z - FLOOR_T])
                large_L_deck(deck_a, deck_b, tabs_a, tabs_b, tol, deck_style);
        } else {
            translate([204, 178, 0]) rotate([0, 0, 180])
                large_L_deck(deck_a, deck_b, tabs_a, tabs_b, tol, deck_style);
        }
    }
}

module large_L_deck(deck_a, deck_b, tabs_a, tabs_b, tol, deck_style=0) {
    inner_min = (PRINT_LAYOUT == "flat_pack") ? (WALL_T + tol) : (WALL_T - 0.8);
    d_outer = WALL_T + DECK_DEPTH;
    chamf = 10 + round(h01(41, SEED) * 20);
    union() {
        deck_plate_from_2d(SEED + 91, wall_angle = 90, inner_min = inner_min, deck_style = deck_style) {
            difference() {
                union() {
                    translate([inner_min, inner_min])
                        square([deck_a - inner_min, d_outer - inner_min]);
                    translate([inner_min, inner_min])
                        square([d_outer - inner_min, deck_b - inner_min]);
                    polygon([
                        [d_outer - 1, d_outer - 1],
                        [d_outer + chamf, d_outer - 1],
                        [d_outer - 1, d_outer + chamf]
                    ]);
                }
                jagged_deck_trim_2d(deck_a, inner_min, d_outer, SEED + 101);
                rotate([0, 0, 90]) mirror([0, 1, 0])
                    jagged_deck_trim_2d(deck_b, inner_min, d_outer, SEED + 107);
                jagged_courtyard_chips_2d(d_outer, deck_a, deck_b, SEED + 113);
            }
        }
        if (PRINT_LAYOUT == "flat_pack") {
            for (tx = tabs_a) {
                translate([tx, inner_min - TAB_DEPTH, 0])
                    cube([TAB_W, TAB_DEPTH + 1.0, FLOOR_T]);
            }
            for (ty = tabs_b) {
                translate([inner_min - TAB_DEPTH, ty, 0])
                    cube([TAB_DEPTH + 1.0, TAB_W, FLOOR_T]);
            }
        }
    }
}

// =================================================================================
// 2. ANGLED CENTER RUIN (Fits 11.5" x 8" / 292.1 x 203.2 mm)
//    Combined flat_pack print envelope: <= 218 x 192 mm (fits 220x220mm beds)
// =================================================================================
module build_angled_center_ruin() {
    ANG = 120;
    order = resolved_order(SEED);
    macro = (SEED + pick_int(21, 6, SEED)) % 6;
    deck_style = pick_int(27, 3, SEED);
    corner_style = (macro == 1) ? 3 : (macro == 4) ? 2 : pick_int(35, 3, SEED);
    has_pipes = (order == 2) || (pick_int(39, 3, SEED) == 0);
    cren_1 = (macro == 4 || (order == 2 && pick_int(43, 2, SEED) == 0));
    cren_2 = (macro == 4);

    L_1 = 122 + round(h01(43, SEED) * 14);
    L_2 = 134 + round(h01(47, SEED) * 12);
    deck_1 = 94;
    deck_2 = 86;
    tabs_1 = [24, 66];
    tabs_2 = [24, 58];
    tol = (PRINT_LAYOUT == "flat_pack") ? FIT_TOL : 0;
    pocket_slide = (PRINT_LAYOUT == "flat_pack") ? 2.6 : 0;

    h_corner =
        (macro == 0) ? min(158, CORNER_H + 6)  :
        (macro == 1) ? 100                     :
        (macro == 2) ? min(156, CORNER_H + 4)  :
        (macro == 3) ? min(162, CORNER_H + 10) :
        (macro == 4) ? min(164, CORNER_H + 12) :
                       min(156, CORNER_H + 4);

    h_ceil_1 = (macro == 0 || macro == 1 || macro == 3) ? min(162, CORNER_H + 10) : (macro == 4) ? 114 : 126;
    h_ceil_2 = (macro == 2 || macro == 3 || macro == 5) ? min(162, CORNER_H + 10) : (macro == 4) ? 114 : 122;

    mode_1 = (macro == 0) ? 5 : (macro == 1) ? 1 : (macro == 2) ? 3 : (macro == 3) ? 2 : (macro == 4) ? 6 : 4;
    mode_2 = (macro == 0) ? 3 : (macro == 1) ? 0 : (macro == 2) ? 5 : (macro == 3) ? 2 : (macro == 4) ? 6 : 0;
    breach_2 = (macro == 3) ? 106 : (macro == 4) ? 92 : 98;

    if (PRINT_PART == "all" || PRINT_PART == "walls_only") {
        union() {
            gothic_wall_segment(
                len_x = L_1, h_start = h_corner, h_ceil = h_ceil_1, h_end = FLOOR_Z + 12,
                prot_x = deck_1 + 4, prot_h = FLOOR_Z + 12,
                breach_x = L_1 + 10, has_deck = true, deck_len = deck_1,
                tab_xs = tabs_1, pocket_slide = pocket_slide,
                order = order, profile_mode = mode_1,
                crenellated = cren_1, has_pipes = has_pipes,
                seed_off = SEED + 201
            );
            rotate([0, 0, ANG]) mirror([0, 1, 0])
                gothic_wall_segment(
                    len_x = L_2, h_start = h_corner, h_ceil = h_ceil_2, h_end = 22,
                    prot_x = deck_2 + 4, prot_h = FLOOR_Z + 12,
                    breach_x = breach_2, has_deck = true, deck_len = deck_2,
                    tab_xs = tabs_2, pocket_slide = pocket_slide,
                    order = order, profile_mode = mode_2,
                    crenellated = cren_2, has_pipes = false,
                    seed_off = SEED + 257
                );
            corner_pier_angled(h_corner, order = order, style = corner_style, seed_off = SEED + 211);
        }
    }

    if (PRINT_PART == "all" || PRINT_PART == "deck_only") {
        if (PRINT_LAYOUT == "assembled") {
            translate([0, 0, FLOOR_Z - FLOOR_T])
                angled_center_deck(ANG, deck_1, deck_2, tabs_1, tabs_2, tol, deck_style);
        } else {
            translate([96, 178, 0]) rotate([0, 0, 180])
                angled_center_deck(ANG, deck_1, deck_2, tabs_1, tabs_2, tol, deck_style);
        }
    }
}

module angled_center_deck(ang, deck_1, deck_2, tabs_1, tabs_2, tol, deck_style=0) {
    inner_min = (PRINT_LAYOUT == "flat_pack") ? (WALL_T + tol) : (WALL_T - 0.8);
    d_outer = WALL_T + DECK_DEPTH;
    union() {
        deck_plate_from_2d(SEED + 291, wall_angle = ang, inner_min = inner_min, deck_style = deck_style) {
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
                    jagged_deck_trim_2d(deck_1, inner_min, d_outer, SEED + 293);
                    rotate([0, 0, ang]) mirror([0, 1, 0])
                        jagged_deck_trim_2d(deck_2, inner_min, d_outer, SEED + 299);
                }
            }
        }
        if (PRINT_LAYOUT == "flat_pack") {
            for (tx = tabs_1) {
                translate([tx, inner_min - TAB_DEPTH, 0])
                    cube([TAB_W, TAB_DEPTH + 1.0, FLOOR_T]);
            }
            rotate([0, 0, ang]) mirror([0, 1, 0]) {
                for (tx = tabs_2) {
                    translate([tx, inner_min - TAB_DEPTH, 0])
                        cube([TAB_W, TAB_DEPTH + 1.0, FLOOR_T]);
                }
            }
        }
    }
}

// =================================================================================
// 3. MEDIUM CORNER RUIN (Fits 6" x 4" / 152.4 x 101.6 mm)
// =================================================================================
module build_medium_corner_ruin() {
    if (PRINT_PART == "deck_only") {
        // Single-story archetype has no separate upper deck
    } else {
        order = resolved_order(SEED);
        macro = (SEED + pick_int(31, 6, SEED)) % 6;
        corner_style = (macro == 1) ? 3 : (macro == 4) ? 2 : pick_int(37, 3, SEED);
        has_pipes = (order == 2) || (pick_int(41, 3, SEED) == 0);
        cren = (macro == 4 || (order == 2 && pick_int(45, 2, SEED) == 0));

        L_A = 112 + round(h01(53, SEED) * 16);
        L_B = 66 + round(h01(59, SEED) * 12);

        // 6 distinct medium-corner profiles:
        //   0: Tall corner watchtower (124mm), steep tapering Wing A, medium Wing B
        //   1: Blasted low corner (82mm), soaring mid-wing gable spire (124mm)
        //   2: Pitched Cathedral Gable on Wing B + low shattered Wing A spur
        //   3: High Fortress L-wall (112mm) with late sheer cliff drop (breach=92)
        //   4: Crenellated Fortress Keep (98mm battlement walls + tall 128mm Belfry Corner Spire!)
        //   5: Jagged Shattered Fangs (deep concave blast notch right off corner!)
        h_corner = (macro == 0) ? 124 : (macro == 1) ? 82  : (macro == 2) ? 106 : (macro == 3) ? 112 : (macro == 4) ? 128 : 122;
        h_ceil_a = (macro == 1) ? 124 : (macro == 4) ? 100 : h_corner;
        h_ceil_b = (macro == 2) ? 126 : (macro == 4) ? 100 : (macro == 1) ? 112 : h_corner;
        breach_a = (macro == 0 || macro == 2) ? 72 : (macro == 3) ? 92 : 80;
        mode_a   = (macro == 1) ? 1 : (macro == 2) ? 3 : (macro == 3) ? 2 : (macro == 4) ? 6 : (macro == 5) ? 4 : 0;
        mode_b   = (macro == 2) ? 5 : (macro == 3) ? 2 : (macro == 4) ? 6 : (macro == 1) ? 1 : 0;

        union() {
            gothic_wall_segment(
                len_x = L_A, h_start = h_corner, h_ceil = h_ceil_a, h_end = 20,
                prot_x = 56, prot_h = 80,
                breach_x = breach_a, has_deck = false, deck_len = 0,
                tab_xs = [], pocket_slide = 0,
                order = order, profile_mode = mode_a,
                crenellated = cren, has_pipes = has_pipes,
                seed_off = SEED + 311
            );
            rotate([0, 0, 90]) mirror([0, 1, 0])
                gothic_wall_segment(
                    len_x = L_B, h_start = h_corner, h_ceil = h_ceil_b, h_end = 78,
                    prot_x = L_B, prot_h = 78,
                    breach_x = L_B + 10, has_deck = false, deck_len = 0,
                    tab_xs = [], pocket_slide = 0,
                    order = order, profile_mode = mode_b,
                    crenellated = cren, has_pipes = false,
                    seed_off = SEED + 353
                );
            corner_pier_90(h_corner, order = order, style = corner_style, seed_off = SEED + 307);
        }
    }
}

// =================================================================================
// 4. LONG WALL STRIP (Fits 10" x 2.5" / 254.0 x 63.5 mm)
// =================================================================================
module build_long_wall_strip() {
    if (PRINT_PART == "deck_only") {
        // Linear wall archetype has no upper deck
    } else {
        order = resolved_order(SEED);
        macro = (SEED + pick_int(41, 6, SEED)) % 6;
        cren = (macro == 4);
        has_pipes = (order == 2) || (pick_int(49, 3, SEED) == 0);
        L_X = 198 + round(h01(61, SEED) * 18); // 198..216mm
        bay_origin = L_X / 2;

        // 6 UNMISTAKABLE LINEAR WALL SILHOUETTES:
        //   0: Steep Pitched Cathedral Nave Gable (150mm pitched triangular roof + intact open upper windows!)
        //   1: Left-Skewed Ruined Belfry Tower sloping down a long arcade to the right
        //   2: Right-Skewed Ruined Belfry Tower sloping down to the left
        //   3: Twin-Tower Blown-Out Gatehouse (two tall towers flanking a massive central artillery breach!)
        //   4: Crenellated Fortress Rampart (horizontal castle battlements at ~104mm + heavy armored bays!)
        //   5: Triple-Spire Skeletal Arcade (three soaring shattered Gothic pier spires w/ collapsed bays!)
        h_ceil = (macro == 0) ? 150 : (macro == 4) ? 106 : (macro == 5) ? 142 : 138;
        pier_xs = [for (k = [-2 : 2]) let(px = bay_origin + k * BAY_W) if (px > 10 && px < L_X - 10) px];
        heights = compute_linear_wall_heights(L_X, h_ceil, macro, pier_xs, SEED + 409);

        intersection() {
            gothic_linear_arcade_raw(L_X, h_ceil, bay_origin, heights, order, has_pipes);
            spalled_ruin_mask_3d(heights, L_X, SEED + 419, extend_left = false, spall_amp = (cren ? 1.5 : 3.2), crenellated = cren);
        }
    }
}

module gothic_linear_arcade_raw(len_x, max_h, bay_origin, heights, order, has_pipes=false) {
    cornice_z = 66.5;
    difference() {
        union() {
            difference() {
                ashlar_wall_core_x(len_x, max_h, double_sided = true);
                if (SURFACE_DETAIL) {
                    wall_vertical_joints_x(len_x, max_h, SEED + 441, both_sides = true);
                }
            }

            translate([0, 0, cornice_z])
                gothic_cornice_ordered(len_x, order = order, both_sides = true);

            for (k = [-2 : 1]) {
                wx = bay_origin + (k + 0.5) * BAY_W;
                if (wx - 13 > 0 && wx + 13 < len_x) {
                    h_min = min(
                        height_at_x(heights, len_x, wx - 11),
                        height_at_x(heights, len_x, wx),
                        height_at_x(heights, len_x, wx + 11)
                    );
                    bay_var = pick_int(wx * 3 + 7, 8, SEED + 451);
                    if (h_min > 24 && bay_var != 7) {
                        gothic_bay_trim_ordered(wx, 22, 23, 27, sill_z = (bay_var == 6 ? 8.4 : 11.5), order = order, skip_sill = (bay_var == 6));
                        translate([wx, WALL_T, 0]) mirror([0, 1, 0])
                            gothic_bay_trim_ordered(0, 22, 23, 27, sill_z = (bay_var == 6 ? 8.4 : 11.5), order = order, skip_sill = (bay_var == 6));
                    }
                    if (h_min > 80) {
                        gothic_sill_x(wx, 24, 74.5, both_sides = true);
                    }
                    if (h_min >= 76 + 14 + 23 + 4.5) {
                        gothic_bay_trim_ordered(wx, 18, 14, 23, sill_z = 76, order = order, skip_sill = true);
                        translate([wx, WALL_T, 0]) mirror([0, 1, 0])
                            gothic_bay_trim_ordered(0, 18, 14, 23, sill_z = 76, order = order, skip_sill = true);
                    }
                }
            }

            for (k = [-2 : 2]) {
                px = bay_origin + k * BAY_W;
                if (px > 10 && px < len_x - 10) {
                    translate([px, 0, 0]) exterior_buttress_ordered(max_h, order = order, cap_z = cornice_z);
                    translate([px, WALL_T, 0]) mirror([0, 1, 0])
                        exterior_buttress_ordered(max_h * 0.78, order = order, compact = true, cap_z = cornice_z);
                    // Optional industrial Mechanicus conduit pipe running vertically up outer pier flank
                    if (has_pipes && k == -1) {
                        translate([px + 7.5, -1.5, 0]) industrial_conduit_pipe(max_h * 0.85);
                    }
                }
            }

            if (ADD_EXTERIOR_RUBBLE) {
                fused_rubble_clusters(len_x, 8, SEED + 421, max_out = 7.5, max_h = 12.0);
                translate([0, WALL_T, 0]) mirror([0, 1, 0])
                    fused_rubble_clusters(len_x, 8, SEED + 433, max_out = 7.5, max_h = 12.0);
            }
        }

        if (SURFACE_DETAIL) {
            battle_scars_x(len_x, max_h, SEED + 457, both_sides = true);
        }

        for (k = [-2 : 1]) {
            wx = bay_origin + (k + 0.5) * BAY_W;
            if (wx - 13 > 0 && wx + 13 < len_x) {
                h_min = min(
                    height_at_x(heights, len_x, wx - 11),
                    height_at_x(heights, len_x, wx),
                    height_at_x(heights, len_x, wx + 11)
                );
                bay_var = pick_int(wx * 3 + 7, 8, SEED + 451);
                ground_bay_cutout(wx, 22, 23, 27, h_min, max_h, order = order, bay_var = bay_var, double_face_tracery = true);
                upper_window_smart(wx, 18, 14, 23, 76, h_min, max_h, order = order, seed_off = SEED + 461 + k * 13);
            }
        }
    }
}

// =================================================================================
// 5. SHORT LIGHT BARRICADE (Fits 6" x 2" / 152.4 x 50.8 mm, strictly <= 2" tall)
// =================================================================================
module build_short_light_barricade() {
    if (PRINT_PART == "deck_only") {
        // Low barricade archetype has no upper deck
    } else {
        order = resolved_order(SEED);
        macro = (SEED + pick_int(51, 5, SEED)) % 5;
        cren = (macro == 4);
        L_X = 124 + round(h01(71, SEED) * 14); // 124..138mm (strictly <= 152.4mm)
        peak_x = L_X / 2;
        h_peak = min(45.5, BREACH_MAX_H);

        pier_xs = [7, peak_x - 42, peak_x, peak_x + 42, L_X - 7];
        // 5 unmistakable low-terrain silhouettes (strictly <= 45.5mm / 2"):
        //   0: Center-peaked ruined Gothic sanctuary wall
        //   1: Left-skewed tall corner tapering down to low shattered rubble stub on right
        //   2: Right-skewed tall corner tapering down to low shattered rubble stub on left
        //   3: Twin-post blown-out gatehouse (two heavy 45mm pillars flanking an 18mm central breach!)
        //   4: Crenellated Imperial Trench / Bastion Defence Line (castle battlements & firing slots!)
        heights = compute_barricade_heights(L_X, h_peak, macro, pier_xs, SEED + 503);

        intersection() {
            difference() {
                union() {
                    difference() {
                        ashlar_wall_core_x(L_X, h_peak, double_sided = true);
                        if (SURFACE_DETAIL) {
                            wall_vertical_joints_x(L_X, h_peak, SEED + 541, both_sides = true);
                        }
                    }

                    for (px = pier_xs) {
                        translate([px, 0, 0]) low_barricade_pier(h_peak, order = order);
                        translate([px, WALL_T, 0]) mirror([0, 1, 0]) low_barricade_pier(h_peak, order = order);
                    }

                    for (k = [-1 : 0]) {
                        bx = peak_x + (k + 0.5) * 42;
                        gothic_sill_x(bx, 33, 8.2, both_sides = true);
                    }

                    if (ADD_EXTERIOR_RUBBLE) {
                        fused_rubble_clusters(L_X, 8, SEED + 521, max_out = 6.5, max_h = 11.0);
                        translate([0, WALL_T, 0]) mirror([0, 1, 0])
                            fused_rubble_clusters(L_X, 8, SEED + 533, max_out = 6.5, max_h = 11.0);
                    }
                }

                if (SURFACE_DETAIL) {
                    battle_scars_x(L_X, h_peak, SEED + 557, both_sides = true);
                }

                for (k = [-1 : 0]) {
                    bx = peak_x + (k + 0.5) * 42;
                    for (off = [-9.2, 9.2]) {
                        ax = bx + off;
                        h_loc = min(
                            height_at_x(heights, L_X, ax - 5),
                            height_at_x(heights, L_X, ax),
                            height_at_x(heights, L_X, ax + 5)
                        );
                        if (h_loc > 23) {
                            arch_spring = max(4.5, min(9.0, h_loc - 25.0));
                            barricade_bay_cutout(ax, arch_spring, order);
                        }
                    }
                }
            }
            spalled_ruin_mask_3d(heights, L_X, SEED + 577, extend_left = false, spall_amp = (cren ? 1.2 : 2.0), crenellated = cren);
        }
    }
}

module barricade_bay_cutout(ax, arch_spring, order) {
    if (order == 2) {
        for (side = [0, 1]) {
            yy = (side == 0) ? 2.4 : (WALL_T + 0.3);
            translate([ax, yy, 10.2])
                rotate([90, 0, 0])
                    linear_extrude(height = 2.7)
                        gothic_bastion_slits_2d(12.2, arch_spring + 8.5, n_slits = 2);
        }
    } else if (order == 1) {
        for (side = [0, 1]) {
            yy = (side == 0) ? 2.4 : (WALL_T + 0.3);
            translate([ax, yy, 10.2])
                rotate([90, 0, 0])
                    linear_extrude(height = 2.7)
                        gothic_triple_lancet_2d(12.6, arch_spring - 1.0, 13.5);
        }
    } else if (order == 3) {
        // High-Gothic Cloister: recessed pointed rose boss panel
        for (side = [0, 1]) {
            yy = (side == 0) ? 2.4 : (WALL_T + 0.3);
            translate([ax, yy, 10.5 + arch_spring * 0.5 + 4.5])
                rotate([90, 0, 0])
                    linear_extrude(height = 2.7)
                        gothic_rose_2d(11.6, 13.5);
        }
    } else {
        for (side = [0, 1]) {
            y1 = (side == 0) ? 0.9 : (WALL_T + 0.3);
            y2 = (side == 0) ? 2.4 : (WALL_T + 0.3);
            translate([ax, y1, 9.8])
                rotate([90, 0, 0])
                    linear_extrude(height = 1.2)
                        difference() {
                            gothic_arch_2d(13.8, arch_spring, 16.5);
                            translate([0, 0.4])
                                gothic_arch_2d(11.0, arch_spring - 0.4, 14.0);
                        }
            translate([ax, y2, 10.3])
                rotate([90, 0, 0])
                    linear_extrude(height = 2.7)
                        gothic_tracery_cutout_2d(10.6, arch_spring - 0.5, 13.8, order = 0, compact = true);
        }
    }
}

// =================================================================================
// CORE MODULAR GOTHIC WALL ENGINE
// =================================================================================

module gothic_wall_segment(len_x, h_start, h_ceil, h_end, prot_x, prot_h, breach_x, has_deck, deck_len, tab_xs, pocket_slide, order, profile_mode, crenellated=false, has_pipes=false, seed_off=42) {
    pier_xs = [for (px = [12 : BAY_W : len_x - 8]) px];
    heights = compute_wing_heights(len_x, h_start, h_ceil, h_end, prot_x, prot_h, breach_x, pier_xs, profile_mode, seed_off);
    cornice_z = FLOOR_Z - FLOOR_T - 6.5;

    intersection() {
        difference() {
            union() {
                difference() {
                    ashlar_wall_core_x(len_x, h_ceil, double_sided = false);
                    if (SURFACE_DETAIL) {
                        wall_vertical_joints_x(len_x, h_ceil, seed_off + 31, both_sides = true);
                    }
                }

                if (h_ceil > FLOOR_Z) {
                    translate([0, 0, cornice_z])
                        gothic_cornice_ordered(len_x, order = order, both_sides = false);
                }

                if (has_deck && deck_len > 15) {
                    translate([0, WALL_T - 1.0, FLOOR_Z - FLOOR_T])
                        gothic_ledger_beam_x(deck_len, LEDGE_W + 1.0);
                    for (px = [12 : BAY_W : deck_len - 8]) {
                        translate([px, WALL_T - 1.0, FLOOR_Z - FLOOR_T])
                            gothic_corbel_bracket();
                    }
                    for (px = [12 : BAY_W : len_x - 8]) {
                        translate([px, WALL_T - 1.0, 0])
                            interior_pilaster_rib(FLOOR_Z - FLOOR_T, has_upper = (h_ceil > FLOOR_Z + 8), upper_top = h_ceil);
                    }
                }

                for (wx = [12 + BAY_W/2 : BAY_W : len_x - 16]) {
                    h_min = min(
                        height_at_x(heights, len_x, wx - 12),
                        height_at_x(heights, len_x, wx),
                        height_at_x(heights, len_x, wx + 12)
                    );
                    bay_var = pick_int(wx * 3 + 11, 8, seed_off + 91);
                    if (wx < breach_x - 6 && h_min > 24 && bay_var != 7) {
                        gothic_bay_trim_ordered(wx, 22, 23, 27, sill_z = (bay_var == 6 ? 8.4 : 11.5), order = order, skip_sill = (bay_var == 6));
                    } else if (h_min > 20 && bay_var != 7) {
                        gothic_bay_trim_ordered(wx, 18, 12, 22, sill_z = 11.5, order = order);
                    }
                    if (has_deck && h_ceil > FLOOR_Z + 20 && wx < breach_x - 14 && h_min > FLOOR_Z + 14) {
                        gothic_sill_x(wx, 24, FLOOR_Z + 8.5, both_sides = false);
                        if (h_min >= FLOOR_Z + 10 + 16 + 25 + 4.5) {
                            gothic_bay_trim_ordered(wx, 20, 16, 25, sill_z = FLOOR_Z + 10, order = order, skip_sill = true);
                        }
                    }
                }

                // Exterior order-matched buttresses + optional industrial conduit pipes
                for (px = [12 : BAY_W : len_x - 8]) {
                    translate([px, 0, 0])
                        exterior_buttress_ordered(h_ceil, order = order, cap_z = (h_ceil > FLOOR_Z ? cornice_z : -1));
                }
                if (has_pipes && len_x > 80) {
                    pipe_x = 12 + BAY_W + 8.5;
                    translate([pipe_x, -1.5, 0]) industrial_conduit_pipe(min(h_ceil, FLOOR_Z + 24));
                }

                if (ADD_EXTERIOR_RUBBLE) {
                    fused_rubble_clusters(len_x, 14, seed_off + 19, max_out = 8.5, max_h = 13.5);
                }
            }

            if (SURFACE_DETAIL) {
                battle_scars_x(len_x, h_ceil, seed_off + 43, both_sides = false);
            }

            if (has_deck && pocket_slide > 0 && len(tab_xs) > 0) {
                for (tx = tab_xs) {
                    deck_lock_pocket_x(tx, TAB_W, TAB_DEPTH + 0.4, pocket_slide);
                }
            }

            for (wx = [12 + BAY_W/2 : BAY_W : len_x - 16]) {
                h_min = min(
                    height_at_x(heights, len_x, wx - 12),
                    height_at_x(heights, len_x, wx),
                    height_at_x(heights, len_x, wx + 12)
                );
                bay_var = pick_int(wx * 3 + 11, 8, seed_off + 91);
                if (wx < breach_x - 6) {
                    ground_bay_cutout(wx, 22, 23, 27, h_min, h_ceil, order = order, bay_var = bay_var, double_face_tracery = false);
                } else {
                    ground_bay_cutout(wx, 18, 12, 22, h_min, h_ceil, order = order, bay_var = min(3, bay_var), double_face_tracery = false);
                }
            }

            if (has_deck && h_ceil > FLOOR_Z + 20) {
                for (wx = [12 + BAY_W/2 : BAY_W : min(len_x - 16, breach_x - 14)]) {
                    h_min = min(
                        height_at_x(heights, len_x, wx - 12),
                        height_at_x(heights, len_x, wx),
                        height_at_x(heights, len_x, wx + 12)
                    );
                    upper_window_smart(wx, 20, 16, 25, FLOOR_Z + 10, h_min, h_ceil, order = order, seed_off = seed_off + wx);
                }
            }
        }

        spalled_ruin_mask_3d(heights, len_x, seed_off + 71, extend_left = true, spall_amp = (crenellated ? 1.5 : 3.2), crenellated = crenellated);
    }
}

// =================================================================================
// ARCHITECTURAL DETAILS (100% SUPPORT-FREE <= 45 DEG OVERHANGS)
// =================================================================================

// Vertical Sector Mechanicus Armored Conduit Pipe + 45-deg bolted wall clamps (zero overhangs!)
module industrial_conduit_pipe(h) {
    // Octagonal vertical conduit shaft fused cleanly into the wall face
    hull() {
        translate([0, -1.6, 0]) cylinder(r = 2.4, h = h, $fn = 8);
        translate([0,  1.2, 0]) cylinder(r = 1.6, h = h, $fn = 8);
    }
    // 45-deg flared armored clamp collars every 24mm (zero flat bottom lips!)
    for (cz = [14 : 24 : h - 10]) {
        hull() {
            translate([0, -1.6, cz - 1.6]) cylinder(r = 2.4, h = 0.4, $fn = 8);
            translate([0, -1.6, cz])       cylinder(r = 3.4, h = 2.6, $fn = 8);
            translate([0, -1.6, cz + 4.2]) cylinder(r = 2.4, h = 0.4, $fn = 8);
        }
    }
}

function _ashlar_side_pts(y_wall, z_start, z_max, dir, i=0) =
    let(z = z_start + i * COURSE_H)
    (z >= z_max - 1.5) ? [[y_wall, z_max]] :
    concat([
        [y_wall, z - 0.55],
        [y_wall - dir * 0.52, z],
        [y_wall, z + 0.55]
    ], _ashlar_side_pts(y_wall, z_start, z_max, dir, i + 1));

function _rev_list(lst) = [for (i = [len(lst) - 1 : -1 : 0]) lst[i]];

module ashlar_wall_core_x(len_x, max_h, double_sided=false) {
    plinth_out = 2.0;
    plinth_in  = double_sided ? 2.0 : 1.5;
    ext_pts = SURFACE_DETAIL
        ? _ashlar_side_pts(0, 13.0, max_h, -1)
        : [[0, max_h]];
    int_pts = SURFACE_DETAIL
        ? _rev_list(_ashlar_side_pts(WALL_T, 13.0, max_h, 1))
        : [[WALL_T, max_h]];

    base_left = [
        [-plinth_out, 0],
        [-plinth_out, 3.8],
        [-0.9, 4.9],
        [-0.9, 7.2],
        [0, 8.1]
    ];
    base_right = [
        [WALL_T, 8.1],
        [WALL_T + 0.9, 7.2],
        [WALL_T + 0.9, 4.9],
        [WALL_T + plinth_in, 3.8],
        [WALL_T + plinth_in, 0]
    ];
    pts = concat(base_left, ext_pts, int_pts, base_right);
    rotate([90, 0, 90])
        linear_extrude(height = len_x)
            polygon(pts);
}

module wall_vertical_joints_x(len_x, max_h, seed_off, both_sides=true) {
    block_w = 17.5;
    translate([0, 0.50, 0])
        rotate([90, 0, 0])
            linear_extrude(height = 0.80) {
                for (row = [0 : floor((max_h - 13) / COURSE_H)]) {
                    z0 = 13.0 + row * COURSE_H + 0.72;
                    zh = COURSE_H - 1.44;
                    x_off = (row % 2 == 0) ? 4.0 : 4.0 + block_w * 0.5;
                    if (z0 + zh < max_h) {
                        for (x = [x_off : block_w : len_x - 3]) {
                            jx = x + (h01(x * 0.31 + row * 7.1, seed_off) - 0.5) * 3.0;
                            if (jx > 3 && jx < len_x - 3) {
                                translate([jx, z0]) square([0.75, zh]);
                            }
                        }
                    }
                }
            }
    if (both_sides) {
        translate([0, WALL_T + 0.30, 0])
            rotate([90, 0, 0])
                linear_extrude(height = 0.80) {
                    for (row = [0 : floor((max_h - 13) / COURSE_H)]) {
                        z0 = 13.0 + row * COURSE_H + 0.72;
                        zh = COURSE_H - 1.44;
                        x_off = (row % 2 == 0) ? 9.0 : 9.0 + block_w * 0.5;
                        if (z0 + zh < max_h) {
                            for (x = [x_off : block_w : len_x - 3]) {
                                jx = x + (h01(x * 0.47 + row * 5.3, seed_off + 99) - 0.5) * 3.0;
                                if (jx > 3 && jx < len_x - 3) {
                                    translate([jx, z0]) square([0.75, zh]);
                                }
                            }
                        }
                    }
                }
    }
}

module battle_scars_x(len_x, max_h, seed_off, both_sides=false) {
    n_scars = max(3, floor(len_x / 28 * (0.4 + RUIN_SEVERITY)));
    for (i = [0 : n_scars]) {
        sx = 18 + h01(i * 4.7, seed_off) * (len_x - 36);
        sz = 18 + h01(i * 8.3, seed_off + 11) * max(10, max_h - 32);
        sr = 1.8 + h01(i * 6.1, seed_off + 23) * 2.4;
        bay_phase = ((sx - 12) % BAY_W + BAY_W) % BAY_W;
        if (bay_phase > 10 && bay_phase < BAY_W - 10) {
            translate([sx, -EPS, sz])
                rotate([-90, 0, 0])
                    cylinder(r1 = sr, r2 = 0.1, h = min(1.8, sr * 0.7), $fn = 4);
        }
        if (both_sides) {
            sx2 = 18 + h01(i * 5.3, seed_off + 41) * (len_x - 36);
            sz2 = 18 + h01(i * 9.1, seed_off + 53) * max(10, max_h - 32);
            sr2 = 1.6 + h01(i * 7.7, seed_off + 67) * 2.0;
            bay_phase2 = ((sx2 - 12) % BAY_W + BAY_W) % BAY_W;
            if (bay_phase2 > 10 && bay_phase2 < BAY_W - 10) {
                translate([sx2, WALL_T + EPS, sz2])
                    rotate([90, 0, 0])
                        cylinder(r1 = sr2, r2 = 0.1, h = min(1.8, sr2 * 0.7), $fn = 4);
            }
        }
    }
}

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
    polygon([
        [0, -h/2],
        [w/2, 0],
        [0, h/2],
        [-w/2, 0]
    ]);
}

module gothic_rose_2d(w, h) {
    difference() {
        union() {
            gothic_oculus_2d(w * 0.62, h);
            gothic_oculus_2d(w, h * 0.64);
        }
        gothic_oculus_2d(w * 0.26, h * 0.26);
    }
}

module gothic_triple_lancet_2d(w, h_spring, h_point) {
    mull = 2.0;
    sw = (w - 2 * mull) / 3;
    sh_pt = sw * 1.32;
    total_h = h_spring + h_point;
    c_spring = max(4.0, total_h - sh_pt - 1.5);
    s_spring = max(3.5, c_spring - max(6.0, h_point * 0.34));
    gothic_arch_2d(sw, c_spring, sh_pt);
    translate([-(sw + mull), 0]) gothic_arch_2d(sw, s_spring, sh_pt);
    translate([+(sw + mull), 0]) gothic_arch_2d(sw, s_spring, sh_pt);
}

module gothic_bastion_slits_2d(w, total_h, n_slits=3) {
    rib = 2.6;
    sw = (w - (n_slits - 1) * rib) / n_slits;
    for (k = [0 : n_slits - 1]) {
        sx = -w/2 + sw/2 + k * (sw + rib);
        h_loc = total_h - ((n_slits == 3 && k != 1) ? 4.5 : 0);
        ch = sw * 0.55;
        translate([sx, 0])
            polygon([
                [-sw/2, 0],
                [sw/2, 0],
                [sw/2, max(4.0, h_loc - ch)],
                [0, h_loc],
                [-sw/2, max(4.0, h_loc - ch)]
            ]);
    }
}

module gothic_shrine_cross_cutout_2d(w, h_spring, h_point) {
    difference() {
        gothic_arch_2d(w * 0.88, h_spring, h_point);
        cross_z = h_spring * 0.62;
        cw = w * 0.56;
        translate([-1.6, 2.0]) square([3.2, h_spring + h_point * 0.58 - 2.0]);
        polygon([
            [-1.6, cross_z - cw * 0.42],
            [ 1.6, cross_z - cw * 0.42],
            [ cw/2, cross_z],
            [ cw/2, cross_z + 3.0],
            [ 1.6, cross_z + 4.4],
            [-1.6, cross_z + 4.4],
            [-cw/2, cross_z + 3.0],
            [-cw/2, cross_z]
        ]);
    }
}

// Special Bay Variant 6: Armored X-Braced Imperial Sanctum Blast Door (100% support-free 45-deg X-braces!)
module gothic_blast_door_cutout_2d(w, h_spring, h_point) {
    difference() {
        gothic_arch_2d(w * 0.94, h_spring + 5.0, h_point);
        // Central vertical twin-door seam frame + 45-deg X-bracing bars + diamond lock boss!
        translate([-1.4, 0]) square([2.8, h_spring + h_point]);
        for (ang = [45, -45]) {
            translate([0, h_spring * 0.65])
                rotate([0, 0, ang])
                    square([w * 1.4, 2.6], center = true);
        }
        // Central armored imperial lock medallion
        translate([0, h_spring * 0.65])
            gothic_oculus_2d(7.5, 9.5);
    }
}

module gothic_tracery_cutout_2d(w, h_spring, h_point, order=0, compact=false) {
    if (compact) {
        mullion_w = 2.2;
        sub_w = (w - mullion_w) / 2;
        sub_h_pt = sub_w * 1.28;
        sub_spring = max(3.0, h_spring);
        translate([-(sub_w + mullion_w) / 2, 0])
            gothic_arch_2d(sub_w, sub_spring, min(sub_h_pt, h_point * 0.85));
        translate([(sub_w + mullion_w) / 2, 0])
            gothic_arch_2d(sub_w, sub_spring, min(sub_h_pt, h_point * 0.85));
    } else if (order == 1) {
        gothic_triple_lancet_2d(w, h_spring, h_point);
    } else if (order == 2) {
        gothic_bastion_slits_2d(w, h_spring + h_point * 0.88, n_slits = 3);
    } else if (order == 3) {
        mullion_w = 2.8;
        sub_w = (w - mullion_w) / 2;
        sub_h_pt = sub_w * 1.28;
        total_h = h_spring + h_point;
        sub_top = total_h - max(18.5, h_point * 0.72);
        sub_spring = max(4.0, sub_top - sub_h_pt);
        translate([-(sub_w + mullion_w) / 2, 0])
            gothic_arch_2d(sub_w, sub_spring, sub_h_pt);
        translate([(sub_w + mullion_w) / 2, 0])
            gothic_arch_2d(sub_w, sub_spring, sub_h_pt);
        oc_bot = sub_spring + sub_h_pt + 1.8;
        oc_top = total_h - 2.0;
        oc_h = oc_top - oc_bot;
        if (oc_h >= 10.0) {
            oc_w = min(w * 0.78, oc_h * 0.92);
            translate([0, oc_bot + oc_h / 2])
                gothic_rose_2d(oc_w, oc_h);
        }
    } else {
        mullion_w = 3.0;
        sub_w = (w - mullion_w) / 2;
        sub_h_pt = sub_w * 1.28;
        total_h = h_spring + h_point;
        sub_top = total_h - max(14.5, h_point * 0.58);
        sub_spring = max(5.0, sub_top - sub_h_pt);
        translate([-(sub_w + mullion_w) / 2, 0])
            gothic_arch_2d(sub_w, sub_spring, sub_h_pt);
        translate([(sub_w + mullion_w) / 2, 0])
            gothic_arch_2d(sub_w, sub_spring, sub_h_pt);
        oc_bot = sub_spring + sub_h_pt + 2.0;
        oc_top = total_h - 2.6;
        oc_h = oc_top - oc_bot;
        if (oc_h >= 7.0) {
            oc_w = min(w * 0.50, oc_h * 0.80);
            translate([0, oc_bot + oc_h / 2])
                gothic_oculus_2d(oc_w, oc_h);
        }
    }
}

module gothic_bay_trim_ordered(cx, w, h_spring, h_point, sill_z=11.5, order=0, skip_sill=false) {
    if (!skip_sill) {
        gothic_sill_x(cx, w + 7.6, sill_z - 1.8, both_sides = false);
    }

    hood_out = 2.0;
    if (order == 2) {
        tot_h = h_spring + h_point * 0.90;
        bw = w + 4.4;
        translate([cx, EPS, sill_z])
            rotate([90, 0, 0])
                linear_extrude(height = hood_out + 0.4 + EPS)
                    difference() {
                        polygon([
                            [-bw/2, 0], [bw/2, 0],
                            [bw/2, tot_h - bw * 0.34],
                            [0, tot_h + 3.5],
                            [-bw/2, tot_h - bw * 0.34]
                        ]);
                        polygon([
                            [-(w+1.0)/2, -1], [(w+1.0)/2, -1],
                            [(w+1.0)/2, tot_h - (w+1.0)*0.34 - 1.2],
                            [0, tot_h + 0.2],
                            [-(w+1.0)/2, tot_h - (w+1.0)*0.34 - 1.2]
                        ]);
                    }
    } else if (order == 1 || order == 3) {
        gw = w + 7.6;
        g_base = h_spring + h_point * 0.32;
        g_apex = h_spring + h_point + 7.5;
        translate([cx, EPS, sill_z])
            rotate([90, 0, 0])
                linear_extrude(height = hood_out + EPS)
                    difference() {
                        polygon([
                            [-gw/2, 0], [gw/2, 0],
                            [gw/2, g_base],
                            [0, g_apex],
                            [-gw/2, g_base]
                        ]);
                        translate([0, -1])
                            gothic_arch_2d(w + 2.4, h_spring + 1.0, h_point + 1.8);
                    }
        translate([cx, -hood_out + 0.1, sill_z + g_apex - 1.5])
            rotate([90, 0, 0])
                linear_extrude(height = 1.2)
                    gothic_oculus_2d(4.4, 7.0);
    } else {
        translate([cx, EPS, sill_z])
            rotate([90, 0, 0])
                linear_extrude(height = hood_out + EPS)
                    difference() {
                        gothic_arch_2d(w + 6.8, h_spring, h_point + 4.8);
                        translate([0, -1])
                            gothic_arch_2d(w + 2.6, h_spring + 1.0, h_point + 1.8);
                    }
        translate([cx, -hood_out + 0.1, sill_z + h_spring + h_point + 3.4])
            rotate([90, 0, 0])
                linear_extrude(height = 1.1)
                    gothic_oculus_2d(4.6, 6.2);
    }
}

module gothic_sill_x(cx, sw, sz, both_sides=false) {
    depth = 2.0;
    pts = both_sides
        ? [
            [0, -depth], [WALL_T, -depth],
            [WALL_T + depth, 0], [WALL_T + depth, 1.5], [WALL_T, 2.7],
            [0, 2.7], [-depth, 1.5], [-depth, 0]
          ]
        : [
            [0, -depth], [WALL_T * 0.4, -depth], [WALL_T * 0.4, 2.7],
            [0, 2.7], [-depth, 1.5], [-depth, 0]
          ];
    translate([cx - sw/2, 0, sz])
        rotate([90, 0, 90])
            linear_extrude(height = sw)
                polygon(pts);
}

// Ground-floor bay: order-matched tracery + Blast Door (6) + Shrine Cross (5) + Arrow-Slit Wall (7)
module ground_bay_cutout(cx, w, h_spring, h_point, h_min, max_h, order=0, bay_var=0, double_face_tracery=false) {
    sill_z = 11.5;
    if (SOLID_GROUND_WINDOWS) {
        if (bay_var == 7) {
            // Fortified Solid Masonry Bay: narrow recessed firing arrow-loop slit!
            translate([cx, 2.8, sill_z + 4.0])
                rotate([90, 0, 0])
                    linear_extrude(height = 3.0)
                        gothic_arch_2d(4.8, max(8.0, h_spring * 0.85), 8.5);
            if (double_face_tracery) {
                translate([cx, WALL_T + 0.2, sill_z + 4.0])
                    rotate([90, 0, 0])
                        linear_extrude(height = 3.0)
                            gothic_arch_2d(4.8, max(8.0, h_spring * 0.85), 8.5);
            }
        } else if (bay_var == 6) {
            // Armored X-Braced Imperial Sanctum Blast Door (sits cleanly atop stone plinth steps at Z=8.4!)
            translate([cx, 2.9, 8.4])
                rotate([90, 0, 0])
                    linear_extrude(height = 3.1)
                        gothic_blast_door_cutout_2d(w, h_spring - 1.5, h_point);
            translate([cx, WALL_T + 0.2, 8.4])
                rotate([90, 0, 0])
                    linear_extrude(height = 2.7)
                        gothic_blast_door_cutout_2d(w - 1.0, h_spring - 1.5, h_point - 1.0);
        } else if (bay_var == 5) {
            // Imperial Shrine Reliquary Alcove: deep gothic niche with raised Imperial Cross relief!
            translate([cx, 2.9, sill_z + 0.6])
                rotate([90, 0, 0])
                    linear_extrude(height = 3.1)
                        gothic_shrine_cross_cutout_2d(w, h_spring - 0.6, h_point - 0.6);
            translate([cx - (w * 0.40), -1.2, 5.2])
                cube([w * 0.80, 1.8, 3.6]);
            translate([cx, WALL_T + 0.2, sill_z + 0.6])
                rotate([90, 0, 0])
                    linear_extrude(height = 2.6)
                        gothic_tracery_cutout_2d(w - 1.2, h_spring - 0.8, h_point - 1.2, order = order);
        } else {
            // Standard Order-Matched Architectural Bay
            if (order != 2) {
                translate([cx, 1.0, sill_z])
                    rotate([90, 0, 0])
                        linear_extrude(height = 1.2)
                            difference() {
                                gothic_arch_2d(w + 2.8, h_spring, h_point + 1.8);
                                translate([0, 0.5])
                                    gothic_arch_2d(w + 0.2, h_spring - 0.5, h_point - 0.2);
                            }
            }
            translate([cx, 2.9, sill_z + 0.6])
                rotate([90, 0, 0])
                    linear_extrude(height = 3.1)
                        gothic_tracery_cutout_2d(w, h_spring - 0.6, h_point - 0.6, order = order);
            translate([cx - (w * 0.40), -1.2, 5.2])
                cube([w * 0.80, 1.8, 3.6]);

            if (double_face_tracery && order != 2) {
                translate([cx, WALL_T + 0.2, sill_z])
                    rotate([90, 0, 0])
                        linear_extrude(height = 1.2)
                            difference() {
                                gothic_arch_2d(w + 2.8, h_spring, h_point + 1.8);
                                translate([0, 0.5])
                                    gothic_arch_2d(w + 0.2, h_spring - 0.5, h_point - 0.2);
                            }
            }
            translate([cx, WALL_T + 0.2, sill_z + 0.6])
                rotate([90, 0, 0])
                    linear_extrude(height = double_face_tracery ? 3.1 : 2.6)
                        gothic_tracery_cutout_2d(w - (double_face_tracery ? 0 : 1.2), h_spring - 0.8, h_point - 1.2, order = order);
        }
    } else if (h_min >= h_spring + 6 + h_point + 4) {
        translate([cx, 1.1, 0])
            rotate([90, 0, 0])
                linear_extrude(height = 1.3)
                    gothic_arch_2d(w + 3.2, h_spring + 6, h_point + 2.0);
        translate([cx, WALL_T + 2, 0])
            rotate([90, 0, 0])
                linear_extrude(height = WALL_T + 4)
                    gothic_arch_2d(w, h_spring + 6, h_point);
    } else if (h_min > 18) {
        translate([cx - (w + 3.0)/2, -2, 0])
            cube([w + 3.0, 3.1, max_h + 10]);
        translate([cx - w/2, -2, 0])
            cube([w, WALL_T + 4, max_h + 10]);
    }
}

module upper_window_smart(cx, w, h_spring, h_point, sill_z, h_min, max_h, order=0, seed_off=42) {
    win_top = sill_z + h_spring + h_point;
    if (h_min >= win_top + 4.5) {
        if (order != 2) {
            translate([cx, 1.0, sill_z])
                rotate([90, 0, 0])
                    linear_extrude(height = 1.2)
                        gothic_arch_2d(w + 3.2, h_spring, h_point + 2.0);
            translate([cx, WALL_T + 0.2, sill_z])
                rotate([90, 0, 0])
                    linear_extrude(height = 1.2)
                        gothic_arch_2d(w + 3.2, h_spring, h_point + 2.0);
        }
        translate([cx, WALL_T + 2, sill_z])
            rotate([90, 0, 0])
                linear_extrude(height = WALL_T + 4)
                    gothic_tracery_cutout_2d(w, h_spring, h_point, order = order);
    } else if (h_min > sill_z + 6) {
        translate([cx - (w + 3.0)/2, -2, sill_z])
            cube([w + 3.0, 3.0, max_h - sill_z + 10]);
        translate([cx - (w + 3.0)/2, WALL_T - 1.0, sill_z])
            cube([w + 3.0, 3.0, max_h - sill_z + 10]);

        stump_h = (h_min > sill_z + 13) ? (6.5 + h01(cx, seed_off) * 10.5) : 0;
        difference() {
            translate([cx - w/2, -2, sill_z])
                cube([w, WALL_T + 4, max_h - sill_z + 10]);
            if (stump_h > 4) {
                if (order == 1 || order == 2) {
                    for (sx = [-w * 0.18, w * 0.18]) {
                        sh = stump_h * (0.65 + 0.55 * h01(cx + sx * 7, seed_off + 17));
                        translate([cx + sx, WALL_T/2, sill_z - EPS])
                            rotate([90, 0, 0])
                                linear_extrude(height = WALL_T - 1.8, center = true)
                                    polygon([
                                        [-1.3, 0], [1.3, 0],
                                        [1.3, sh - 1.5], [0, sh], [-1.3, sh - 2.6]
                                    ]);
                    }
                } else {
                    translate([cx, WALL_T/2, sill_z - EPS])
                        rotate([90, 0, 0])
                            linear_extrude(height = WALL_T - 1.8, center = true)
                                polygon([
                                    [-1.6, 0], [1.6, 0],
                                    [1.6, stump_h - 1.8],
                                    [0.2, stump_h],
                                    [-1.6, stump_h - 3.2]
                                ]);
                }
            }
        }
    }
}

module gothic_cornice_ordered(len_x, order=0, both_sides=false) {
    y_out = (order == 2) ? 3.8 : 3.2;
    pts = both_sides
        ? [
            [0, -1.4], [WALL_T, -1.4],
            [WALL_T + 1.4, 0], [WALL_T + 1.4, 1.3],
            [WALL_T + 0.6, 2.1], [WALL_T + 0.6, 4.0],
            [WALL_T + y_out, 6.6 + (y_out - 3.2)], [WALL_T + y_out, 8.2 + (y_out - 3.2)],
            [WALL_T + 1.6, 9.6 + (y_out - 3.2)],
            [WALL_T, 9.6 + (y_out - 3.2)], [0, 9.6 + (y_out - 3.2)], [-1.6, 9.6 + (y_out - 3.2)],
            [-y_out, 8.2 + (y_out - 3.2)], [-y_out, 6.6 + (y_out - 3.2)],
            [-0.6, 4.0], [-0.6, 2.1],
            [-1.4, 1.3], [-1.4, 0]
          ]
        : [
            [0, -1.4], [WALL_T * 0.5, -1.4], [WALL_T * 0.5, 9.6 + (y_out - 3.2)],
            [0, 9.6 + (y_out - 3.2)], [-1.6, 9.6 + (y_out - 3.2)],
            [-y_out, 8.2 + (y_out - 3.2)], [-y_out, 6.6 + (y_out - 3.2)],
            [-0.6, 4.0], [-0.6, 2.1],
            [-1.4, 1.3], [-1.4, 0]
          ];
    rotate([90, 0, 90])
        linear_extrude(height = len_x)
            polygon(pts);

    if (order == 2) {
        for (dx = [6.0 : 12.0 : len_x - 6.0]) {
            translate([dx - 3.0, 0.2, 7.2])
                rotate([90, 0, 90])
                    linear_extrude(height = 6.0)
                        polygon([[0, 0], [-y_out + 0.1, 0], [-y_out + 0.1, -1.8], [0, -(y_out + 2.0)]]);
            if (both_sides) {
                translate([dx - 3.0, WALL_T - 0.2, 7.2])
                    rotate([90, 0, 90])
                        linear_extrude(height = 6.0)
                            polygon([[0, 0], [y_out - 0.1, 0], [y_out - 0.1, -1.8], [0, -(y_out + 2.0)]]);
            }
        }
    } else if (order == 1 || order == 3) {
        for (dx = [6.0 : 10.0 : len_x - 6.0]) {
            translate([dx, -1.2, 4.2])
                rotate([90, 0, 0])
                    linear_extrude(height = 1.4)
                        gothic_oculus_2d(4.4, 5.2);
            if (both_sides) {
                translate([dx, WALL_T + 2.6, 4.2])
                    rotate([90, 0, 0])
                        linear_extrude(height = 1.4)
                            gothic_oculus_2d(4.4, 5.2);
            }
        }
    } else {
        for (dx = [4.0 : 7.5 : len_x - 4.0]) {
            translate([dx - 1.7, 0.2, 6.6])
                rotate([90, 0, 90])
                    linear_extrude(height = 3.4)
                        polygon([[0, 0], [-y_out + 0.1, 0], [-y_out + 0.1, -1.2], [0, -(y_out + 1.4)]]);
            if (both_sides) {
                translate([dx - 1.7, WALL_T - 0.2, 6.6])
                    rotate([90, 0, 90])
                        linear_extrude(height = 3.4)
                            polygon([[0, 0], [y_out - 0.1, 0], [y_out - 0.1, -1.2], [0, -(y_out + 1.4)]]);
            }
        }
    }
}

module deck_lock_pocket_x(tx, tab_w, depth, slide_extra) {
    pw = tab_w + slide_extra + 0.8;
    z0 = FLOOR_Z - FLOOR_T - 0.25;
    ph = FLOOR_T + 0.6;
    translate([tx - 0.4, WALL_T, z0])
        rotate([90, 0, 90])
            linear_extrude(height = pw)
                polygon([
                    [-depth, 0],
                    [EPS, 0],
                    [EPS, ph + depth],
                    [-depth, ph]
                ]);
}

module gothic_ledger_beam_x(len_x, d_out) {
    rotate([90, 0, 90])
        linear_extrude(height = len_x)
            polygon([
                [0, 0],
                [d_out, 0],
                [d_out, -2.0],
                [d_out - 2.4, -4.4],
                [d_out - 2.4, -6.0],
                [0, -(d_out + 3.6)]
            ]);
}

module gothic_corbel_bracket() {
    translate([-5.5, 0, 0])
        rotate([90, 0, 90])
            linear_extrude(height = 11.0)
                polygon([
                    [0, 0], [16.5, 0], [16.5, -2.6],
                    [12.0, -7.1], [12.0, -9.8],
                    [7.2, -14.6], [7.2, -17.5],
                    [0, -24.7]
                ]);
    translate([-2.4, 0, 0])
        rotate([90, 0, 90])
            linear_extrude(height = 4.8)
                polygon([
                    [0, 0], [18.0, 0], [18.0, -3.5],
                    [13.5, -8.0], [13.5, -11.5],
                    [8.5, -16.5], [8.5, -20.5],
                    [0, -29.0]
                ]);
}

module interior_pilaster_rib(lower_h, has_upper=false, upper_top=148) {
    translate([-3.6, 0, 0])
        linear_extrude(height = lower_h)
            polygon([
                [0, 0], [7.2, 0],
                [7.2, 2.0], [5.8, 3.2],
                [1.4, 3.2], [0, 2.0]
            ]);
    if (has_upper && upper_top > FLOOR_Z + 6) {
        hull() {
            translate([-3.6, 0, FLOOR_Z + 0.8])
                linear_extrude(height = 0.4)
                    polygon([[0, 0], [7.2, 0], [7.2, 1.0], [0, 1.0]]);
            translate([-3.6, 0, FLOOR_Z + 3.2])
                linear_extrude(height = 0.4)
                    polygon([[0, 0], [7.2, 0], [7.2, 2.0], [5.8, 3.2], [1.4, 3.2], [0, 2.0]]);
        }
        translate([-3.6, 0, FLOOR_Z + 3.2])
            linear_extrude(height = upper_top - (FLOOR_Z + 3.2))
                polygon([
                    [0, 0], [7.2, 0],
                    [7.2, 2.0], [5.8, 3.2],
                    [1.4, 3.2], [0, 2.0]
                ]);
    }
}

module chamfered_pier_2d(w, d, ch=2.0) {
    polygon([
        [-w/2, 1.0],
        [w/2, 1.0],
        [w/2, -(d - ch)],
        [w/2 - ch, -d],
        [-(w/2 - ch), -d],
        [-w/2, -(d - ch)]
    ]);
}

module exterior_buttress_ordered(max_h, order=0, compact=false, cap_z=-1) {
    w0 = compact ? 10.0 : (order == 2 ? 13.2 : (order == 1 ? 11.2 : 12.2));
    d0 = compact ? 7.8  : (order == 2 ? 10.8 : (order == 1 ? 9.6  : 10.2));
    w1 = w0 - 2.0;
    d1 = d0 - 2.6;
    w2 = w0 - 3.6;
    d2 = d0 - 4.8;

    difference() {
        union() {
            hull() {
                linear_extrude(height = 4.0) chamfered_pier_2d(w0 + 2.4, d0 + 1.6, ch = 2.4);
                translate([0, 0, 6.2])
                    linear_extrude(height = 0.5) chamfered_pier_2d(w0 + 0.6, d0 + 0.4, ch = 2.0);
            }
            linear_extrude(height = 49.0) chamfered_pier_2d(w0, d0, ch = (order == 2 ? 2.6 : 2.0));
            hull() {
                translate([0, 0, 45.2])
                    linear_extrude(height = 0.4) chamfered_pier_2d(w0, d0, ch = 2.0);
                translate([0, 0, 46.8])
                    linear_extrude(height = 2.4) chamfered_pier_2d(w0 + 1.4, d0 + 1.0, ch = 2.2);
                translate([0, 0, 52.5])
                    linear_extrude(height = 0.5) chamfered_pier_2d(w1, d1, ch = 1.6);
            }
            if (order == 2) {
                hull() {
                    translate([0, 0, 24.0])
                        linear_extrude(height = 0.4) chamfered_pier_2d(w0, d0, ch = 2.6);
                    translate([0, 0, 25.6])
                        linear_extrude(height = 3.2) chamfered_pier_2d(w0 + 1.4, d0 + 1.1, ch = 2.8);
                    translate([0, 0, 30.4])
                        linear_extrude(height = 0.4) chamfered_pier_2d(w0, d0, ch = 2.6);
                }
            }
            if (order == 1 || order == 3) {
                translate([0, -d0 + 0.2, 34.0])
                    rotate([90, 0, 0])
                        linear_extrude(height = 1.4)
                            gothic_oculus_2d(w0 * 0.58, 9.5);
            }
            if (max_h > 53) {
                linear_extrude(height = min(max_h, 100.0)) chamfered_pier_2d(w1, d1, ch = 1.6);
                if (cap_z > 55 && max_h > cap_z + 6) {
                    hull() {
                        translate([0, 0, cap_z + 1.5])
                            linear_extrude(height = 0.5) chamfered_pier_2d(w1, d1, ch = 1.6);
                        translate([0, 0, cap_z + 5.2])
                            linear_extrude(height = 2.4) chamfered_pier_2d(w1 + 2.2, d1 + 1.6, ch = 2.0);
                        translate([0, 0, cap_z + 9.2])
                            linear_extrude(height = 0.5) chamfered_pier_2d(w1, d1, ch = 1.6);
                    }
                }
                if (max_h > 100) {
                    hull() {
                        translate([0, 0, 96.2])
                            linear_extrude(height = 0.4) chamfered_pier_2d(w1, d1, ch = 1.6);
                        translate([0, 0, 97.8])
                            linear_extrude(height = 2.4) chamfered_pier_2d(w1 + 1.4, d1 + 1.0, ch = 1.8);
                        translate([0, 0, 103.5])
                            linear_extrude(height = 0.5) chamfered_pier_2d(w2, d2, ch = 1.3);
                    }
                    translate([0, 0, 103.5])
                        linear_extrude(height = max_h - 103.5)
                            chamfered_pier_2d(w2, d2, ch = 1.3);
                }
            }
        }

        if (order == 2) {
            for (sx = [-2.2, 2.2]) {
                translate([sx, -(d0 - 1.5), 10.5])
                    rotate([90, 0, 0])
                        linear_extrude(height = 2.2)
                            gothic_arch_2d(2.4, 9.5, 3.8);
            }
        } else {
            niche_w = (order == 1) ? w0 * 0.30 : w0 * 0.42;
            translate([0, -(d0 - 1.6), 11.0])
                rotate([90, 0, 0])
                    linear_extrude(height = 2.4)
                        gothic_arch_2d(niche_w, (order == 1 ? 14.0 : 22.0), 10.0);
        }

        if (max_h > 92) {
            z_n2 = (cap_z > 55) ? (cap_z + 11.5) : 58.0;
            h_n2 = max(8.0, 94.0 - z_n2 - 9.0);
            if (h_n2 >= 8.0) {
                translate([0, -(d1 - 1.5), z_n2])
                    rotate([90, 0, 0])
                        linear_extrude(height = 2.4)
                            gothic_arch_2d(w1 * 0.42, h_n2, 8.5);
            }
        }
    }
}

module low_barricade_pier(h, order=0) {
    w = (order == 2) ? 11.2 : 9.8;
    d = (order == 2) ? 7.4  : 6.8;
    difference() {
        union() {
            hull() {
                linear_extrude(height = 3.8) chamfered_pier_2d(w + 1.8, d + 1.2, ch = 1.8);
                translate([0, 0, 5.5])
                    linear_extrude(height = 0.5) chamfered_pier_2d(w, d, ch = 1.6);
            }
            linear_extrude(height = h * 0.54) chamfered_pier_2d(w, d, ch = 1.6);
            hull() {
                translate([0, 0, h * 0.50])
                    linear_extrude(height = 0.4) chamfered_pier_2d(w, d, ch = 1.6);
                translate([0, 0, h * 0.52 + 0.6])
                    linear_extrude(height = 1.6) chamfered_pier_2d(w + 0.8, d + 0.6, ch = 1.8);
                translate([0, 0, h * 0.52 + 4.2])
                    linear_extrude(height = 0.5) chamfered_pier_2d(w - 2.0, d - 2.0, ch = 1.3);
            }
            translate([0, 0, h * 0.52 + 4.2])
                linear_extrude(height = max(2.0, h * 0.48 - 4.2))
                    chamfered_pier_2d(w - 2.0, d - 2.0, ch = 1.3);
        }
        if (order == 2) {
            translate([0, -(d - 1.4), 8.0])
                rotate([90, 0, 0])
                    linear_extrude(height = 2.2)
                        gothic_bastion_slits_2d(5.2, 12.0, n_slits = 2);
        } else {
            translate([0, -(d - 1.4), 7.5])
                rotate([90, 0, 0])
                    linear_extrude(height = 2.2)
                        gothic_arch_2d(3.8, 7.5, 6.0);
        }
    }
}

// 4 Corner Bastion Styles:
//   0 = Square Watchtower, 1 = Octagonal Turret, 2 = Spired Gothic Belfry Pinnacle, 3 = Blasted Low Corner!
module corner_pier_90(h, order=0, style=0, seed_off=42) {
    difference() {
        union() {
            if (style == 3) {
                // Blasted low corner: minimal raw corner masonry flush with walls, no giant protruding tower!
                translate([-2.5, -2.5, 0]) cube([WALL_T + 2.5, WALL_T + 2.5, h]);
            } else {
                translate([-4.5, -4.5, 0]) cube([WALL_T + 4.5, WALL_T + 4.5, h]);
                if (style == 1 || style == 2) {
                    // Octagonal Turret (1) or Tapered Gothic Belfry Spire (2)
                    hull() {
                        translate([-3.8, -3.8, 0]) cylinder(r = 9.4, h = 4.2, $fn = 8);
                        translate([-3.2, -3.2, 6.2]) cylinder(r = 8.0, h = 0.5, $fn = 8);
                    }
                    translate([-3.2, -3.2, 0]) cylinder(r = 8.0, h = h * 0.52, $fn = 8);
                    hull() {
                        translate([-3.2, -3.2, h * 0.48]) cylinder(r = 8.0, h = 0.4, $fn = 8);
                        translate([-3.5, -3.5, h * 0.50]) cylinder(r = 8.8, h = 2.6, $fn = 8);
                        translate([-2.0, -2.0, h * 0.52 + 4.2]) cylinder(r = 6.2, h = 0.5, $fn = 8);
                    }
                    shaft_top = (style == 2) ? (h - 14.0) : h;
                    translate([-2.0, -2.0, h * 0.52 + 4.2])
                        cylinder(r = 6.2, h = max(2.0, shaft_top - (h * 0.52 + 4.2)), $fn = 8);
                    // Pointed 45-deg Gothic Belfry Spire Pinnacle crowning style 2!
                    if (style == 2 && h > 90) {
                        hull() {
                            translate([-2.0, -2.0, shaft_top - 1.5]) cylinder(r = 6.2, h = 0.4, $fn = 8);
                            translate([-2.0, -2.0, shaft_top])       cylinder(r = 7.2, h = 2.0, $fn = 8);
                            translate([-2.0, -2.0, h + 6.0])         cylinder(r = 1.6, h = 0.5, $fn = 8);
                        }
                    }
                    if (h > FLOOR_Z) {
                        hull() {
                            translate([-2.0, -2.0, FLOOR_Z - FLOOR_T - 3.2]) cylinder(r = 6.2, h = 0.5, $fn = 8);
                            translate([-2.6, -2.6, FLOOR_Z - FLOOR_T - 0.2]) cylinder(r = 7.6, h = 2.4, $fn = 8);
                            translate([-2.0, -2.0, FLOOR_Z - FLOOR_T + 4.2]) cylinder(r = 6.2, h = 0.5, $fn = 8);
                        }
                    }
                } else {
                    // Chamfered Square Watchtower
                    hull() {
                        translate([-8.8, -8.8, 0])
                            linear_extrude(height = 4.2)
                                polygon([[2.4,0],[12,0],[12,12],[0,12],[0,2.4]]);
                        translate([-7.6, -7.6, 6.2])
                            linear_extrude(height = 0.5)
                                polygon([[2.0,0],[10.6,0],[10.6,10.6],[0,10.6],[0,2.0]]);
                    }
                    translate([-7.6, -7.6, 0])
                        linear_extrude(height = h * 0.50)
                            polygon([[2.2,0],[11.2,0],[11.2,11.2],[0,11.2],[0,2.2]]);
                    hull() {
                        translate([-7.6, -7.6, h * 0.46])
                            linear_extrude(height = 0.4)
                                polygon([[2.2,0],[11.2,0],[11.2,11.2],[0,11.2],[0,2.2]]);
                        translate([-8.2, -8.2, h * 0.48])
                            linear_extrude(height = 2.6)
                                polygon([[2.4,0],[11.8,0],[11.8,11.8],[0,11.8],[0,2.4]]);
                        translate([-5.4, -5.4, h * 0.50 + 4.2])
                            linear_extrude(height = 0.5)
                                polygon([[1.8,0],[9.0,0],[9.0,9.0],[0,9.0],[0,1.8]]);
                    }
                    translate([-5.4, -5.4, h * 0.50 + 4.2])
                        linear_extrude(height = max(2.0, h * 0.50 - 4.2))
                            polygon([[1.8,0],[9.0,0],[9.0,9.0],[0,9.0],[0,1.8]]);
                    if (h > FLOOR_Z) {
                        hull() {
                            translate([-5.4, -5.4, FLOOR_Z - FLOOR_T - 3.2])
                                linear_extrude(height = 0.5)
                                    polygon([[1.8,0],[9.0,0],[9.0,9.0],[0,9.0],[0,1.8]]);
                            translate([-7.4, -7.4, FLOOR_Z - FLOOR_T - 0.2])
                                linear_extrude(height = 2.4)
                                    polygon([[2.2,0],[11.0,0],[11.0,11.0],[0,11.0],[0,2.2]]);
                            translate([-5.4, -5.4, FLOOR_Z - FLOOR_T + 4.2])
                                linear_extrude(height = 0.5)
                                    polygon([[1.8,0],[9.0,0],[9.0,9.0],[0,9.0],[0,1.8]]);
                        }
                    }
                }
            }
        }
        if (style != 3) {
            translate([-6.5, -6.5, 13.0])
                rotate([0, 0, -45])
                    translate([0, 1.2, 0])
                        rotate([90, 0, 0])
                            linear_extrude(height = 3.2)
                                gothic_arch_2d(4.4, 30.0, 10.0);
        }
        // Fractured jagged crown bevel (skip on intact pointed belfry spire style 2!)
        if (style != 2) {
            translate([-10, -10, h - 5.0 - h01(1, seed_off) * 9.5])
                rotate([0, 0, -45 + (h01(3, seed_off) - 0.5) * 30])
                    rotate([36, 0, 0])
                        translate([-12, -12, 0])
                            cube([24, 24, 24]);
        }
    }
}

module corner_pier_angled(h, order=0, style=0, seed_off=211) {
    r_base = (order == 2) ? 8.6 : 7.8;
    difference() {
        union() {
            cylinder(r = WALL_T, h = h, $fn = 8);
            if (style != 3) {
                hull() {
                    translate([-2.8, -4.85, 0]) cylinder(r = r_base + 1.2, h = 4.2, $fn = 8);
                    translate([-2.5, -4.33, 6.2]) cylinder(r = r_base, h = 0.5, $fn = 8);
                }
                translate([-2.5, -4.33, 0]) cylinder(r = r_base, h = h * 0.46, $fn = 8);
                hull() {
                    translate([-2.5, -4.33, h * 0.42]) cylinder(r = r_base, h = 0.4, $fn = 8);
                    translate([-2.6, -4.50, h * 0.44]) cylinder(r = r_base + 0.8, h = 2.6, $fn = 8);
                    translate([-1.3, -2.25, h * 0.46 + 4.5]) cylinder(r = 5.8, h = 0.5, $fn = 8);
                }
                shaft_top = (style == 2) ? (h - 14.0) : h;
                translate([-1.3, -2.25, h * 0.46 + 4.5])
                    cylinder(r = 5.8, h = max(2.0, shaft_top - (h * 0.46 + 4.5)), $fn = 8);
                if (style == 2 && h > 90) {
                    hull() {
                        translate([-1.3, -2.25, shaft_top - 1.5]) cylinder(r = 5.8, h = 0.4, $fn = 8);
                        translate([-1.3, -2.25, shaft_top])       cylinder(r = 6.8, h = 2.0, $fn = 8);
                        translate([-1.3, -2.25, h + 6.0])         cylinder(r = 1.6, h = 0.5, $fn = 8);
                    }
                }
                if (h > FLOOR_Z) {
                    hull() {
                        translate([-1.3, -2.25, FLOOR_Z - FLOOR_T - 3.2]) cylinder(r = 5.8, h = 0.5, $fn = 8);
                        translate([-1.6, -2.77, FLOOR_Z - FLOOR_T - 0.2]) cylinder(r = 7.4, h = 2.4, $fn = 8);
                        translate([-1.3, -2.25, FLOOR_Z - FLOOR_T + 4.2]) cylinder(r = 5.8, h = 0.5, $fn = 8);
                    }
                }
            }
        }
        if (style != 3) {
            translate([-2.5, -4.33, 13.0])
                rotate([0, 0, -30])
                    translate([0, -(r_base - 1.4), 0])
                        rotate([90, 0, 0])
                            linear_extrude(height = 2.8)
                                gothic_arch_2d(4.4, 30.0, 10.0);
        }
        if (style != 2) {
            translate([-2.5, -4.33, h - 5.0 - h01(2, seed_off) * 9.5])
                rotate([0, 0, -30 + (h01(5, seed_off) - 0.5) * 30])
                    rotate([36, 0, 0])
                        translate([-12, -12, 0])
                            cube([24, 24, 24]);
        }
    }
}

// =================================================================================
// CLUSTERED FUSED MASONRY RUBBLE + SHATTERED COLUMN DRUMS (ZERO DETACHED PIECES)
// =================================================================================

module fused_rubble_clusters(len_x, x_min, seed_off, max_out=8.5, max_h=12.5) {
    step = 26.0;
    n = floor((len_x - x_min - 12) / step);
    for (i = [0 : n]) {
        if (h01(i * 4.9 + 2.1, seed_off + 3) > 0.22) {
            cx = x_min + 14 + i * step + (h01(i * 3.1, seed_off) - 0.5) * 8;
            if (cx > x_min + 4 && cx < len_x - 10) {
                mw = 11.0 + h01(i * 5.3, seed_off + 7) * 10.0;
                md = 4.2 + h01(i * 6.7, seed_off + 13) * (max_out - 4.2);
                mh = min(max_h, 5.2 + h01(i * 7.9, seed_off + 19) * 7.5 * (0.45 + 0.55 * RUIN_SEVERITY));

                hull() {
                    translate([cx - mw*0.50, 0.8, 0]) cube([mw, 1.0, 0.8]);
                    translate([cx - mw*0.32, 0.8, 0]) cube([mw*0.64, 1.0, mh * 0.58]);
                    translate([cx - mw*0.44, -md*0.82, 0]) cube([mw*0.88, md*0.82 + 1.0, 0.8]);
                }

                // Occasional fallen octagonal Gothic column drum half-buried in the rubble pile!
                if (h01(i * 8.7 + 1.1, seed_off + 77) > 0.68) {
                    intersection() {
                        translate([cx, -md * 0.35, 2.2])
                            rotate([8, 72, (h01(i, seed_off + 83) - 0.5) * 70])
                                cylinder(r = 3.2, h = 8.5, center = true, $fn = 8);
                        translate([cx - 12, -14, 0]) cube([24, 16, 18]);
                    }
                }

                for (b = [0 : 5]) {
                    frac = b / 5.0;
                    bx = cx + (h01(i * 11 + b * 3.7, seed_off + 29) - 0.5) * mw * 0.68;
                    by = -0.6 - h01(i * 13 + b * 4.1, seed_off + 37) * (md * (0.28 + 0.36 * frac));
                    bsx = 4.4 + h01(i * 17 + b * 5.1, seed_off + 43) * 4.4;
                    bsy = 3.4 + h01(i * 19 + b * 6.1, seed_off + 47) * 3.0;
                    bsz = (1.0 - 0.40 * frac) * (3.4 + h01(i * 23 + b * 7.1, seed_off + 53) * (mh * 0.65));
                    rot_z = (h01(i * 29 + b * 8.3, seed_off + 59) - 0.5) * 75;
                    tilt_x = (h01(i * 31 + b * 9.7, seed_off + 61) - 0.5) * 26;
                    tilt_y = (h01(i * 37 + b * 11.3, seed_off + 67) - 0.5) * 20;
                    intersection() {
                        translate([bx, by, bsz * 0.42])
                            rotate([tilt_x, tilt_y, rot_z])
                                cube([bsx, bsy, bsz * 1.4], center = true);
                        translate([bx - 12, by - 12, 0]) cube([24, 24, 24]);
                    }
                }
            }
        }
    }
}

// =================================================================================
// SLIDE-IN UPPER DECK BUILDER (3 DISTINCT FLOOR PATTERNS + BEVELED BROKEN CURBS)
// =================================================================================

module deck_plate_from_2d(seed_off, wall_angle=90, inner_min=7.35, deck_style=0) {
    union() {
        difference() {
            linear_extrude(height = FLOOR_T) children();

            translate([0, 0, FLOOR_T - 0.55]) {
                for (x = [-76.2 : 25.4 : 152.4]) {
                    translate([x, -10, 0])
                        rotate([0, 0, 90])
                            v_groove_x(165, 0.9, 0.55);
                }
                for (y = [0 : 25.4 : 152.4]) {
                    translate([-85, y, 0])
                        v_groove_x(245, 0.9, 0.55);
                }
            }

            if (SURFACE_DETAIL) {
                translate([0, 0, FLOOR_T - 0.38])
                    linear_extrude(height = 0.6) {
                        for (ix = [-3 : 5]) {
                            for (iy = [0 : 5]) {
                                tx = ix * 25.4;
                                ty = iy * 25.4;
                                if (deck_style == 1) {
                                    translate([tx + 12.7, ty + 12.7])
                                        difference() {
                                            rotate([0, 0, 45]) square([16.0, 16.0], center = true);
                                            rotate([0, 0, 45]) square([14.7, 14.7], center = true);
                                        }
                                } else if (deck_style == 2) {
                                    translate([tx + 12.7, ty + 12.7])
                                        difference() {
                                            square([21.0, 21.0], center = true);
                                            square([19.7, 19.7], center = true);
                                        }
                                    if ((ix + iy) % 2 == 0) {
                                        translate([tx + 12.7, ty + 12.7])
                                            for (oy = [-5, 0, 5]) translate([0, oy]) square([12.0, 0.7], center = true);
                                    }
                                } else {
                                    if ((ix + iy) % 2 == 0) {
                                        translate([tx + 12.7, ty + 0.5]) square([0.55, 24.4]);
                                    } else {
                                        translate([tx + 0.5, ty + 12.7]) square([24.4, 0.55]);
                                    }
                                }
                                if (h01(ix * 13.7 + iy * 7.3, seed_off + 19) > 0.72) {
                                    translate([tx + 12.7, ty + 12.7])
                                        rotate([0, 0, 30 + h01(ix * 3 + iy, seed_off) * 120])
                                            square([16.0, 0.5], center = true);
                                }
                            }
                        }
                    }
            }
        }

        translate([0, 0, FLOOR_T - 0.8])
            intersection() {
                union() {
                    linear_extrude(height = CURB_H * 0.65 + 0.8)
                        difference() {
                            children();
                            offset(r = -2.8) children();
                            translate([-200, -10]) square([450, inner_min + 13.5]);
                            rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                                translate([-200, -10]) square([450, inner_min + 13.5]);
                        }
                    translate([0, 0, CURB_H * 0.65 + 0.75])
                        linear_extrude(height = CURB_H * 0.35 + EPS)
                            difference() {
                                offset(r = -0.5) children();
                                offset(r = -2.3) children();
                                translate([-200, -10]) square([450, inner_min + 13.5]);
                                rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                                    translate([-200, -10]) square([450, inner_min + 13.5]);
                            }
                }
                union() {
                    for (i = [0 : 11]) {
                        cx = -80 + h01(i * 5.1, seed_off) * 260;
                        cy = 15 + h01(i * 7.3, seed_off + 13) * 140;
                        translate([cx, cy, -1])
                            rotate([0, 0, h01(i, seed_off + 29) * 180])
                                cube([24, 20, CURB_H + 4], center = true);
                    }
                }
            }
    }
}

module v_groove_x(len_x, w, d) {
    rotate([90, 0, 90])
        linear_extrude(height = len_x)
            polygon([[-w/2, d + 0.1], [w/2, d + 0.1], [0, 0]]);
}

module jagged_deck_trim_2d(x_end, y_min, y_max, seed_off) {
    step = 6.5;
    for (y = [y_min + 4 : step : y_max - 4]) {
        depth = (1.2 + h01(y * 1.7, seed_off) * 5.8) * (0.35 + 0.65 * RUIN_SEVERITY);
        ang = (h01(y * 2.3 + 5, seed_off) - 0.5) * 48;
        translate([x_end - depth, y])
            rotate([0, 0, ang])
                square([depth + 6, step * 0.85]);
    }
}

module jagged_courtyard_chips_2d(d_outer, deck_a, deck_b, seed_off) {
    for (x = [d_outer + 26 : 16 : deck_a - 10]) {
        if (h01(x * 1.9, seed_off) > 0.45) {
            d = (1.0 + h01(x * 3.1, seed_off + 7) * 2.4) * RUIN_SEVERITY;
            translate([x, d_outer - d])
                rotate([0, 0, (h01(x, seed_off + 11) - 0.5) * 40])
                    square([7.0, d + 3.0]);
        }
    }
    for (y = [d_outer + 26 : 16 : deck_b - 10]) {
        if (h01(y * 2.1, seed_off + 19) > 0.45) {
            d = (1.0 + h01(y * 3.7, seed_off + 23) * 2.4) * RUIN_SEVERITY;
            translate([d_outer - d, y])
                rotate([0, 0, (h01(y, seed_off + 29) - 0.5) * 40])
                    square([d + 3.0, 7.0]);
        }
    }
}

// =================================================================================
// MULTI-PROFILE DRAMATIC RUIN SILHOUETTE & GABLE / CRENELLATION ENGINE
// =================================================================================

function _dist_to_nearest_pier(x, pier_xs, idx=0, best=999) =
    idx >= len(pier_xs) ? best :
    _dist_to_nearest_pier(x, pier_xs, idx + 1, min(best, abs(x - pier_xs[idx])));

// 7 distinct wing skyline curves:
//   0=tapering, 1=blasted-corner mid-tower, 2=intact gallery, 3=shattered fangs,
//   4=twin saddle, 5=steep 45-deg pitched Cathedral Gable!, 6=flat Castellated Fortress Rampart!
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
        // Mode 5: Dramatic Steep Pitched Cathedral Nave Gable peaking near prot_x * 0.48!
        ? let(
            gx = min(prot_x * 0.50, 62.0),
            gable = h_ceil - abs(x - gx) * 0.85
          )
          (x < breach_x ? max(prot_h + 4, gable)
                        : h_end + (BREACH_MAX_H - h_end) * max(0, 1 - (x - breach_x) / max(1, len_x - breach_x)))
    : (profile_mode == 6)
        // Mode 6: Castellated Fortress Rampart (flat horizontal battlement wall over deck -> sharp drop)
        ? (x <= prot_x - 4
            ? h_ceil - 4.0
            : h_end + (BREACH_MAX_H - h_end) * max(0, 1 - (x - prot_x) / max(1, len_x - prot_x)))
        : h_start + (h_end - h_start) * pow(t, 1.10);

function _wing_steps(i, n, dx, len_x, h_start, h_ceil, min_tail_h, prot_x, prot_h, breach_x, pier_xs, profile_mode, seed_off) =
    i > n ? [] :
    let(
        x = i * dx,
        t = (n == 0) ? 1 : i / n,
        base_h = _wing_base_h(t, x, len_x, h_start, h_ceil, min_tail_h, prot_x, prot_h, breach_x, profile_mode),
        d_pier = _dist_to_nearest_pier(x, pier_xs),
        fang_amp = (profile_mode == 3) ? (24.0 + 18.0 * RUIN_SEVERITY)
                 : (profile_mode == 5 || profile_mode == 6) ? 2.0
                 : (profile_mode == 2) ? (4.0  + 6.0  * RUIN_SEVERITY)
                 :                       (10.0 + 14.0 * RUIN_SEVERITY),
        spire_boost = (d_pier < 7.5 && x < breach_x - 4)
            ? (1.0 - d_pier / 7.5) * fang_amp
            : -((d_pier > 10 && x < breach_x - 4 && profile_mode != 2 && profile_mode != 5 && profile_mode != 6) ? (6.0 * RUIN_SEVERITY) : 0),
        noise_amp = (profile_mode == 5 || profile_mode == 6) ? 0.28 : (profile_mode == 2 ? 0.45 : 1.0),
        coarse_n = (h01(floor(i / 2) * 3.7 + 1.3, seed_off) - 0.5) * 22.0 * RUIN_SEVERITY * noise_amp,
        fine_n   = (h01(i * 5.9 + 2.7, seed_off + 31) - 0.5) * 10.0 * RUIN_SEVERITY * noise_amp,
        raw_h = base_h + spire_boost + coarse_n + fine_n,
        snapped = round(raw_h / RUIN_STEP_H) * RUIN_STEP_H,
        lower_cap = (x <= prot_x) ? max(min_tail_h, prot_h) : min_tail_h,
        upper_cap = (x >= breach_x) ? min(h_ceil, BREACH_MAX_H) : h_ceil,
        clamped = (i == 0) ? min(h_start, h_ceil) : max(lower_cap, min(upper_cap, snapped))
    )
    concat([clamped], _wing_steps(i + 1, n, dx, len_x, h_start, h_ceil, min_tail_h, prot_x, prot_h, breach_x, pier_xs, profile_mode, seed_off));

function compute_wing_heights(len_x, h_start, h_ceil, min_tail_h, prot_x, prot_h, breach_x, pier_xs, profile_mode, seed_off) =
    let(n = max(8, round(len_x / 5.0)), dx = len_x / n)
    _wing_steps(0, n, dx, len_x, h_start, h_ceil, min_tail_h, prot_x, prot_h, breach_x, pier_xs, profile_mode, seed_off);

// 6 Linear Long Wall Strip Silhouettes
function _linear_base_h(t, h_ceil, macro) =
    (macro == 1)
        ? 22 + (h_ceil - 22) * pow(max(0, 1 - abs(t - 0.26) / (t < 0.26 ? 0.34 : 0.78)), 1.15)
    : (macro == 2)
        ? 22 + (h_ceil - 22) * pow(max(0, 1 - abs(t - 0.74) / (t > 0.74 ? 0.34 : 0.78)), 1.15)
    : (macro == 3)
        // Twin-Tower Blown-Out Gatehouse
        ? let(
            p1 = exp(-pow((t - 0.25) / 0.16, 2)),
            p2 = exp(-pow((t - 0.75) / 0.16, 2)),
            crater = 0.58 * exp(-pow((t - 0.50) / 0.13, 2))
          )
          22 + (h_ceil - 22) * max(0.05, min(1.0, p1 + p2 - crater))
    : (macro == 4)
        // Castellated Fortress Rampart (flat battlement center + sharp stepped flanks)
        ? (t > 0.16 && t < 0.84 ? h_ceil - 3.0 : 28.0)
    : (macro == 5)
        // Triple-Spire Skeletal Arcade (low collapsed bays between tall shattered pier spires!)
        ? 62 + 32 * exp(-pow((t - 0.50) / 0.38, 2))
        // Mode 0: Steep Pitched Cathedral Nave Gable Roof (45-deg triangular cathedral facade!)
        : max(22, h_ceil - abs(t - 0.50) * 2.15 * (h_ceil - 22));

function compute_linear_wall_heights(len_x, h_ceil, macro, pier_xs, seed_off) =
    let(n = max(16, round(len_x / 5.0)), dx = len_x / n)
    [for (i = [0 : n])
        let(
            x = i * dx,
            t = i / n,
            base_h = _linear_base_h(t, h_ceil, macro),
            d_pier = _dist_to_nearest_pier(x, pier_xs),
            fang_amp = (macro == 5) ? (38.0 + 14.0 * RUIN_SEVERITY)
                     : (macro == 0 || macro == 4) ? 2.0
                     : (8.0 + 12.0 * RUIN_SEVERITY),
            spire_boost = (d_pier < 7.5 && base_h > 48)
                ? (1.0 - d_pier / 7.5) * fang_amp
                : 0,
            noise_amp = (macro == 0 || macro == 4) ? 0.30 : 1.0,
            coarse_n = (h01(floor(i / 2) * 3.7 + 1.3, seed_off) - 0.5) * 18.0 * RUIN_SEVERITY * noise_amp,
            fine_n   = (h01(i * 5.9 + 2.7, seed_off + 31) - 0.5) * 9.0 * RUIN_SEVERITY * noise_amp,
            raw_h = base_h + spire_boost + coarse_n + fine_n,
            snapped = round(raw_h / RUIN_STEP_H) * RUIN_STEP_H,
            upper_cap = (t < 0.13 || t > 0.87) ? min(h_ceil, BREACH_MAX_H) : h_ceil
        )
        max(20.0, min(upper_cap, snapped))
    ];

// 5 Short Light Barricade Silhouettes (strictly <= 45.5mm)
function _barricade_base_h(t, h_peak, macro) =
    (macro == 1)
        ? 16 + (h_peak - 16) * pow(max(0, 1 - pow(max(0, t - 0.15) / 0.88, 1.2)), 1.1)
    : (macro == 2)
        ? 16 + (h_peak - 16) * pow(max(0, 1 - pow(max(0, 0.85 - t) / 0.88, 1.2)), 1.1)
    : (macro == 3)
        ? 18 + (h_peak - 18) * max(0.0, min(1.0,
            exp(-pow((t - 0.22) / 0.19, 2)) + exp(-pow((t - 0.78) / 0.19, 2)) - 0.5 * exp(-pow((t - 0.50) / 0.14, 2))
          ))
    : (macro == 4)
        // Castellated Low Fortress Trench Wall
        ? (t > 0.08 && t < 0.92 ? h_peak - 2.0 : 24.0)
        : 18 + (h_peak - 18) * max(0, 1 - pow(abs(t - 0.50) / 0.54, 1.4));

function compute_barricade_heights(len_x, h_peak, macro, pier_xs, seed_off) =
    let(n = max(12, round(len_x / 5.0)), dx = len_x / n)
    [for (i = [0 : n])
        let(
            x = i * dx,
            t = i / n,
            base_h = _barricade_base_h(t, h_peak, macro),
            d_pier = _dist_to_nearest_pier(x, pier_xs),
            spire_boost = (d_pier < 6.0 && base_h > 26 && macro != 4) ? (1.0 - d_pier / 6.0) * 4.5 : 0,
            noise_amp = (macro == 4) ? 0.25 : 1.0,
            coarse_n = (h01(floor(i / 2) * 3.7 + 1.3, seed_off) - 0.5) * 9.0 * RUIN_SEVERITY * noise_amp,
            fine_n   = (h01(i * 5.9 + 2.7, seed_off + 31) - 0.5) * 5.0 * RUIN_SEVERITY * noise_amp,
            snapped = round((base_h + spire_boost + coarse_n + fine_n) / RUIN_STEP_H) * RUIN_STEP_H
        )
        max(16.0, min(h_peak, snapped))
    ];

// Add castellated fortress battlements (crenellation notches) to a heightfield when crenellated=true!
function _apply_crenellations(heights, seed_off) =
    [for (i = [0 : len(heights) - 1])
        (i == 0 || i == len(heights) - 1) ? heights[i] :
        (heights[i] > 32 && (i % 3 == 1) && h01(i * 5.1, seed_off + 201) > 0.15)
            ? max(20.0, heights[i] - 7.5)
            : heights[i]
    ];

function height_at_x(heights, len_x, x) =
    let(n = len(heights) - 1, idx = min(n, max(0, round(x / len_x * n))))
    heights[idx];

function _jagged_poly_pts(heights, dx, i=0) =
    i >= len(heights) - 1 ? [[(len(heights) - 1) * dx, heights[len(heights) - 1]]] :
    let(
        x0 = i * dx,
        x1 = (i + 1) * dx,
        h0 = heights[i],
        h1 = heights[i + 1],
        diff = h1 - h0,
        ch = min(1.8, abs(diff) * 0.35)
    )
    (diff < -0.1)
        ? concat([[x0, h0], [x1 - ch, h0], [x1, h0 - ch]], _jagged_poly_pts(heights, dx, i + 1))
        : (diff > 0.1)
            ? concat([[x0, h0], [x0 + ch, h0 + ch], [x0 + ch, h1]], _jagged_poly_pts(heights, dx, i + 1))
            : concat([[x0, h0]], _jagged_poly_pts(heights, dx, i + 1));

function _spall_heights(heights, seed_off, amp=3.0) =
    [for (i = [0 : len(heights) - 1])
        (i == 0) ? heights[i] :
        max(12.0, heights[i] - (h01(i * 7.1 + 1.9, seed_off) > 0.48
            ? round(h01(i * 4.3, seed_off + 17) * amp * (0.35 + 0.65 * RUIN_SEVERITY) / 1.5) * 1.5
            : 0))
    ];

module ruin_mask_2d(heights, len_x, extend_left=true) {
    n = len(heights) - 1;
    dx = len_x / n;
    top_pts = _jagged_poly_pts(heights, dx);
    x_l = extend_left ? -22 : -EPS;
    pts = concat(
        [[x_l, -2], [x_l, heights[0]]],
        top_pts,
        [[len_x + 4, heights[n]], [len_x + 4, -2]]
    );
    polygon(points = pts);
}

module spalled_ruin_mask_3d(heights, len_x, seed_off, extend_left=true, spall_amp=3.2, crenellated=false) {
    h_eff = crenellated ? _apply_crenellations(heights, seed_off) : heights;
    h_ext = _spall_heights(h_eff, seed_off + 11, amp = spall_amp);
    h_int = _spall_heights(h_eff, seed_off + 37, amp = spall_amp * 0.85);

    union() {
        translate([0, 2.2, 0])
            rotate([90, 0, 0])
                linear_extrude(height = 27.2)
                    ruin_mask_2d(h_ext, len_x, extend_left = extend_left);
        translate([0, WALL_T - 2.0, 0])
            rotate([90, 0, 0])
                linear_extrude(height = WALL_T - 4.0 + 0.4)
                    ruin_mask_2d(h_eff, len_x, extend_left = extend_left);
        translate([0, WALL_T + 28, 0])
            rotate([90, 0, 0])
                linear_extrude(height = 30.2)
                    ruin_mask_2d(h_int, len_x, extend_left = extend_left);
    }
}

// =================================================================================
// OFFICIAL 11TH EDITION FOOTPRINT TEMPLATES & PREVIEWS
// =================================================================================

function footprint_dims(shape) =
    (shape == "large_rect")  ? [292.1, 177.8] : // 11.5" x 7"
    (shape == "angled_poly") ? [292.1, 203.2] : // 11.5" x 8"
    (shape == "medium_rect") ? [152.4, 101.6] : // 6" x 4"
    (shape == "long_strip")  ? [254.0,  63.5] : // 10" x 2.5"
                               [152.4,  50.8];  // 6" x 2" (short_strip)

module footprint_2d(shape) {
    d = footprint_dims(shape);
    if (shape == "angled_poly") {
        polygon([
            [0, 0],
            [d[0], 0],
            [d[0], 130.0],
            [218.0, d[1]],
            [0, d[1]]
        ]);
    } else {
        square(d);
    }
}

module footprint_preview(shape) {
    translate([0, 0, -0.8])
        linear_extrude(height = 0.8)
            footprint_2d(shape);
}

module template_2d(shape) {
    if (TEMPLATE_STYLE == "frame") {
        difference() {
            footprint_2d(shape);
            offset(r = -12.0) footprint_2d(shape);
        }
    } else {
        footprint_2d(shape);
    }
}

module dovetail_tabs_2d(mid_x, h, include_mid=false) {
    ys = include_mid ? [6.0, h / 2, h - 6.0] : [6.0, h - 6.0];
    for (cy = ys) {
        translate([mid_x, cy])
            polygon([[-1, -2.5], [7, -4.2], [7, 4.2], [-1, 2.5]]);
    }
}

module build_footprint_template(shape) {
    d = footprint_dims(shape);
    mid_x = d[0] / 2;
    use_mid_tab = (TEMPLATE_STYLE == "solid" && d[1] > 80);

    if (!SPLIT_TEMPLATE) {
        linear_extrude(height = TEMPLATE_THICKNESS)
            template_2d(shape);
    } else {
        linear_extrude(height = TEMPLATE_THICKNESS)
            union() {
                intersection() {
                    template_2d(shape);
                    square([mid_x, d[1] + 2]);
                }
                dovetail_tabs_2d(mid_x, d[1], use_mid_tab);
            }
        translate([12, 0, 0])
            linear_extrude(height = TEMPLATE_THICKNESS)
                difference() {
                    intersection() {
                        template_2d(shape);
                        translate([mid_x, -1]) square([d[0] - mid_x + 2, d[1] + 2]);
                    }
                    offset(r = 0.25) dovetail_tabs_2d(mid_x, d[1], use_mid_tab);
                }
    }
}
