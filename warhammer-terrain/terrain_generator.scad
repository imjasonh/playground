/* =================================================================================
   WARHAMMER 40,000 (11TH EDITION) PROCEDURAL GOTHIC TERRAIN GENERATOR (v6)
   MakerWorld Parametric Model Maker & OpenSCAD Customizer Edition
   All 5 Event Companion footprint archetypes, light corner walls + printable dovetail templates.
   Structural Bay-Graph Architecture (breaks fixed 40mm grid):
   - Variable-width structural bays (30..46mm) independently typed per bay:
       * Open Vaulted Cathedral / Rose Cloister Gothic tracery windows
       * Half-Barricaded Breaches (open arch above, X-braced blast plate & rubble below)
       * Sector Mechanicus Conduit Bays (twin collared pipes, 45-deg elbows, louvres & valve)
       * Fortress Casemates (glacis armor apron & open firing slits)
       * Open Shrine Reliquary Windows (silhouetted 45-deg Imperial Cross)
       * Collapsed Breach Bays with physically CORRELATED rubble spills & fallen drums
   - 4 Imperial Architectural Orders + 6 Distinct Silhouettes per archetype
   - Functional Interior: pier-mounted riveted steel access ladder, tiered Gothic corbels,
     and multi-layer fractured upper deck with exposed structural girder stubs
   - OpenSCAD-native ashlar masonry relief & sculpted 3D shell-impact craters
   100% Manifold | Support-Free FDM (<=45 deg overhangs) | Zero Floating Islands
   Self-locking slide-in decks | Single-plate 220x220mm flat-pack nesting
   ================================================================================= */

/* [Archetype & Export Selection] */
// Select which terrain piece or footprint template to generate
PIECE_TYPE = "large_L_ruin"; // [large_L_ruin, angled_center_ruin, medium_corner_ruin, long_wall_strip, short_light_barricade, light_corner_wall, footprint_template]

// Area the light corner wall shares with a dense ruin: sets its arm lengths and assembled position
LIGHT_WALL_AREA = "large_rect"; // [large_rect, angled_poly]

// Mirror geometry left-to-right (use for symmetric boards and angled center pairs)
MIRROR_PIECE = false;

// "assembled" = preview/single-piece; "flat_pack" = deck nested flat beside walls (support-free FDM)
PRINT_LAYOUT = "flat_pack"; // [assembled, flat_pack]

// Export both parts together, or isolate walls/deck for separate print plates
PRINT_PART = "all"; // [all, walls_only, deck_only]

// Show official 11th Ed footprint boundary as translucent ghost in OpenSCAD preview (ignored in STL)
INCLUDE_FOOTPRINT_PREVIEW = true;

/* [Procedural Controls] */
// Random seed drives bay graph, architectural order, silhouette, corner turret, conduits & rubble
SEED = 42; // [1:1:9999]

// Lock a specific Imperial architectural order, or "auto" to randomize per SEED
STYLE_OVERRIDE = "auto"; // [auto, cathedral, shrine, bastion, cloister]

// Controls devastation: 0.0 = mostly intact building, 0.5 = battle-damaged ruin, 1.0 = shattered shell (barely standing!)
RUIN_SEVERITY = 0.50; // [0.0:0.05:1.0]

// Seal ground-floor windows for 11th Ed tournament Solid LoS (false = realistic open Gothic windows)
SOLID_GROUND_WINDOWS = false;

// Add riveted Imperial steel access ladder inside two-story ruins (support-free 45-deg rungs)
ADD_ACCESS_LADDER = true;

// Correlated masonry rubble piles + fallen column drums scaled to wall collapse above each bay
ADD_EXTERIOR_RUBBLE = true;

// Carve ashlar masonry joints, weathered stone block relief & shell-impact battle craters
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

// Minimum gap between an assembled piece and its terrain area edge (0.5")
FOOTPRINT_EDGE_CLEARANCE = 12.7;

/* [Print Tuning & Tolerances] */
WALL_T = 7.2;          // Structural wall thickness
FLOOR_T = 4.6;         // Drop-in upper deck thickness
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

/* [Hidden] */
// "installed" puts a flat_pack deck where it sits in the walls, for fit checks (check_fit.py).
DECK_POSE = "print"; // [print, installed]

// --- INTERNAL CONSTANTS ---
EPS = 0.05;
// How far an opening's through-cut reaches past each wall face. It must clear every trim,
// so no sliver of a hood or frame is left standing in front of the opening.
THRU_CUT = 12.0;
COURSE_H = 6.5;        // Primary ashlar masonry course height
RUIN_STEP_H = 3.25;    // Half-course fracture quantization for jagged masonry
BAY_W = 40.0;          // Nominal bay pitch (barricades/fallback)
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

// --- PURE-OPENSCAD 1.0mm 45-DEG BOTTOM CHAMFER PRIMITIVES (ZERO EXTERNAL LIBRARIES) ---
BOT_CH = 1.0;

// Box resting on Z=0 with exact 1.0mm 45-deg bottom elephant's-foot chamfer on all 4 vertical sides
module chamfered_cube_bot(sz, ch=BOT_CH) {
    c = min(ch, sz[0] * 0.38, sz[1] * 0.38, sz[2] * 0.45);
    pts = [
        [c,         c,         0],
        [sz[0] - c, c,         0],
        [sz[0] - c, sz[1] - c, 0],
        [c,         sz[1] - c, 0],
        [0,         0,         c],
        [sz[0],     0,         c],
        [sz[0],     sz[1],     c],
        [0,         sz[1],     c],
        [0,         0,         sz[2]],
        [sz[0],     0,         sz[2]],
        [sz[0],     sz[1],     sz[2]],
        [0,         sz[1],     sz[2]]
    ];
    faces = [
        [3, 2, 1], [3, 1, 0],
        [0, 1, 5], [0, 5, 4], [1, 2, 6], [1, 6, 5], [2, 3, 7], [2, 7, 6], [3, 0, 4], [3, 4, 7],
        [4, 5, 9], [4, 9, 8], [5, 6, 10], [5, 10, 9], [6, 7, 11], [6, 11, 10], [7, 4, 8], [7, 8, 11],
        [8, 9, 10], [8, 10, 11]
    ];
    polyhedron(points = pts, faces = faces, convexity = 4);
}

// Cylinder resting on Z=0 with exact 1.0mm 45-deg bottom chamfer
module chamfered_cyl_bot(r, h, fn=8, ch=BOT_CH) {
    c = min(ch, r * 0.45, h * 0.45);
    union() {
        cylinder(r1 = r - c, r2 = r, h = c + 0.05, $fn = fn);
        translate([0, 0, c]) cylinder(r = r, h = max(0.2, h - c), $fn = fn);
    }
}

// Remove consecutive near-duplicate vertices (<0.4mm apart) from a closed 2D polygon
function _clean_poly_2d(pts) =
    let(n = len(pts))
    [for (i = [0 : n - 1])
        let(p0 = pts[i], p1 = pts[(i + 1) % n])
        if (norm(p1 - p0) > 0.4) p0
    ];

// Exact inward miter offset for any simple CCW 2D polygon (clamped for sharp corners)
function _inset_poly_ccw(pts, d) =
    let(n = len(pts))
    [for (i = [0 : n - 1])
        let(
            p_prev = pts[(i + n - 1) % n],
            p      = pts[i],
            p_next = pts[(i + 1) % n],
            e1 = p - p_prev, l1 = max(1e-6, norm(e1)),
            e2 = p_next - p, l2 = max(1e-6, norm(e2)),
            n1 = [-e1[1] / l1, e1[0] / l1],
            n2 = [-e2[1] / l2, e2[0] / l2],
            b  = [n1[0] + n2[0], n1[1] + n2[1]],
            bn = norm(b),
            denom = n1[0] * b[0] + n1[1] * b[1],
            raw_v = (bn < 1e-4 || abs(denom) < 0.25) ? [n1[0] * d, n1[1] * d] : [b[0] * (d / denom), b[1] * (d / denom)],
            vn = norm(raw_v),
            v  = (vn > d * 2.4) ? [raw_v[0] * (d * 2.4 / vn), raw_v[1] * (d * 2.4 / vn)] : raw_v
        )
        [p[0] + v[0], p[1] + v[1]]
    ];

// Watertight 3D extrusion of any simple CCW 2D polygon with exact 1.0mm 45-deg bottom chamfer!
// Every chamfer and side quad is explicitly triangulated for 100% CGAL & Manifold compatibility!
module chamfered_poly_extrude(pts_raw, h, ch=BOT_CH) {
    pts = _clean_poly_2d(pts_raw);
    n = len(pts);
    c = min(ch, h * 0.45);
    in_pts = _inset_poly_ccw(pts, c);
    v_bot = [for (p = in_pts) [p[0], p[1], 0]];
    v_mid = [for (p = pts)    [p[0], p[1], c]];
    v_top = [for (p = pts)    [p[0], p[1], h]];
    all_v = concat(v_bot, v_mid, v_top);
    f_bot = [[for (i = [n - 1 : -1 : 0]) i]];
    f_top = [[for (i = [0 : n - 1]) 2 * n + i]];
    f_ch  = [for (i = [0 : n - 1]) each
        let(j = (i + 1) % n)
        [[i, j, n + j], [i, n + j, n + i]]
    ];
    f_side = [for (i = [0 : n - 1]) each
        let(j = (i + 1) % n)
        [[n + i, n + j, 2 * n + j], [n + i, 2 * n + j, 2 * n + i]]
    ];
    polyhedron(points = all_v, faces = concat(f_bot, f_ch, f_side, f_top), convexity = 10);
}

// --- VARIABLE-WIDTH STRUCTURAL BAY GRAPH PLANNER ---
// Subdivides [x0 .. x_end] into variable-width bays (31..46mm), breaking the rigid 40mm grid!
function _bay_edges_rec(x, x_end, seed_off, idx=0) =
    let(rem = x_end - x)
    (rem <= 52.0) ? ((rem >= 24.0) ? [x, x_end] : [x]) :
    let(
        raw_w = 32.0 + h01(idx * 9.7 + 3.1, seed_off) * 14.0,
        w = ((x_end - (x + raw_w)) < 28.0) ? (rem / 2.0) : raw_w,
        next_x = round((x + w) * 2.0) / 2.0
    )
    concat([x], _bay_edges_rec(next_x, x_end, seed_off, idx + 1));

function compute_bay_edges(x0, x_end, seed_off) =
    _bay_edges_rec(x0, x_end, seed_off, 0);

// Assign each structural bay an independent architectural role:
//   0 = vaulted_cathedral   (open Gothic tracery lancets + rose/oculus)
//   1 = barricaded_breach   (open arch above, X-braced blast plate + stacked blocks below)
//   2 = mechanicus_conduit  (Sector Mechanicus twin armored pipes, louvres & valve manifold)
//   3 = fortress_casemate   (beveled glacis armor apron + open armored firing slits)
//   4 = shrine_reliquary    (open Gothic window with silhouetted Imperial Cross)
//   5 = collapsed_crater    (low blown-out vehicle breach doorway)
function resolve_bay_role(idx, bw, is_breach, order, seed_off) =
    let(
        r = h01(idx * 17.3 + 5.1, seed_off + 91),
        sev = max(0.0, min(1.0, RUIN_SEVERITY))
    )
    // Near-zero severity: pure intact Imperial architecture (no blown-out craters or improvised barricades!)
    (sev <= 0.12) ? (
        is_breach ? ((order == 2) ? 3 : 0) :
        (bw < 34.0 && r < 0.60) ? 2 :
        (order == 2) ? ((r < 0.48) ? 3 : (r < 0.78) ? 2 : 0) :
        (order == 1) ? ((r < 0.52) ? 0 : (r < 0.86) ? 4 : 2) :
        (order == 3) ? ((r < 0.62) ? 0 : (r < 0.88) ? 4 : 3) :
                       ((r < 0.56) ? 0 : (r < 0.76) ? 2 : (r < 0.90) ? 4 : 3)
    ) :
    // High severity (>=0.75): heavy artillery breaches & improvised barricades dominate!
    (sev >= 0.75) ? (
        is_breach ? ((r < 0.82) ? 5 : 1) :
        (r < 0.30 * ((sev - 0.5) * 2.0)) ? 5 :
        (r < 0.58) ? 1 :
        (bw < 34.0 && r < 0.76) ? 2 :
        (order == 2) ? ((r < 0.78) ? 3 : 0) :
        (order == 1) ? ((r < 0.80) ? 4 : 0) :
                       0
    ) :
    // Mid severity (default ~0.5): balanced battle-damaged mix
    is_breach ? ((r < 0.58) ? 5 : 1) :
    (bw < 34.0 && r < 0.65) ? 2 :
    (order == 2) ? ((r < 0.36) ? 3 : (r < 0.62) ? 2 : (r < 0.84) ? 1 : 0) :
    (order == 1) ? ((r < 0.44) ? 0 : (r < 0.72) ? 4 : (r < 0.88) ? 1 : 2) :
    (order == 3) ? ((r < 0.48) ? 0 : (r < 0.72) ? 1 : (r < 0.90) ? 4 : 3) :
                   ((r < 0.40) ? 0 : (r < 0.64) ? 1 : (r < 0.80) ? 2 : (r < 0.92) ? 4 : 3);

function long_wall_len(seed) = 198 + round(h01(61, seed) * 16); // 198..214mm
function barricade_len(seed) = 112 + round(h01(71, seed) * 14);  // 112..126mm

// Farthest that corner piers, buttresses, and rubble reach outside a wing's wall line.
OUTWARD_REACH = 13.2;
// Same for the low piers and rubble of the light corner wall.
LIGHT_OUTWARD_REACH = 9.0;

// Assembled x of the wedge's dense-ruin corner and of the light wall's corner in the narrow end.
WEDGE_RUIN_X = 207.5;
WEDGE_LIGHT_X = 56;

// Places a piece on its terrain area when assembled. Flat-pack centers the piece on the
// origin, which slicers and MakerWorld treat as the middle of the plate.
module place(assembled_xy, flat_pack_xy, rot=0) {
    if (PRINT_LAYOUT == "assembled") {
        translate([assembled_xy[0], assembled_xy[1], 0]) rotate([0, 0, rot]) children();
    } else {
        translate([flat_pack_xy[0], flat_pack_xy[1], 0]) children();
    }
}

// =================================================================================
// TOP-LEVEL DISPATCHER
// =================================================================================

corner_inset = FOOTPRINT_EDGE_CLEARANCE + OUTWARD_REACH;

mirror([MIRROR_PIECE ? 1 : 0, 0, 0]) {
    if (PIECE_TYPE == "large_L_ruin") {
        if (INCLUDE_FOOTPRINT_PREVIEW) %footprint_preview("large_rect");
        place([corner_inset, corner_inset], [-84, -86]) build_large_L_ruin();
    } else if (PIECE_TYPE == "angled_center_ruin") {
        if (INCLUDE_FOOTPRINT_PREVIEW) %footprint_preview("angled_poly");
        // Corner in the wedge's tall end, both wings angled away from the sloped edge.
        place([WEDGE_RUIN_X, 28.5], [-27, -80], rot = 60) build_angled_center_ruin();
    } else if (PIECE_TYPE == "medium_corner_ruin") {
        if (INCLUDE_FOOTPRINT_PREVIEW) %footprint_preview("medium_rect");
        place([corner_inset, corner_inset], [-45, -22]) build_medium_corner_ruin();
    } else if (PIECE_TYPE == "long_wall_strip") {
        if (INCLUDE_FOOTPRINT_PREVIEW) %footprint_preview("long_strip");
        place([(254.0 - long_wall_len(SEED)) / 2, 28], [-long_wall_len(SEED) / 2, -2.4]) build_long_wall_strip();
    } else if (PIECE_TYPE == "short_light_barricade") {
        if (INCLUDE_FOOTPRINT_PREVIEW) %footprint_preview("short_strip");
        place([(152.4 - barricade_len(SEED)) / 2, 22], [-barricade_len(SEED) / 2, -3.6]) build_short_light_barricade();
    } else if (PIECE_TYPE == "light_corner_wall") {
        if (INCLUDE_FOOTPRINT_PREVIEW) %footprint_preview(LIGHT_WALL_AREA);
        light_inset = FOOTPRINT_EDGE_CLEARANCE + LIGHT_OUTWARD_REACH;
        if (LIGHT_WALL_AREA == "angled_poly") {
            // Wedge: the narrow end, arms along the bottom edge and up toward the slope.
            place([WEDGE_LIGHT_X, light_inset], [-15, -15], rot = 90) build_light_corner_wall();
        } else {
            // Large area: the corner diagonally opposite the dense L-ruin.
            place([292.1 - light_inset, 177.8 - light_inset], [-34.5, -18], rot = 180) build_light_corner_wall();
        }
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

    // Sized like the Battlefields: Armageddon EF ruin (6" x 5") so the 7" x 11.5" area keeps open ground.
    L_A = 152 + round(h01(31, SEED) * 12); // 152..164mm
    L_B = 108 + round(h01(37, SEED) * 8);  // 108..116mm
    deck_a = 106;
    deck_b = 86;
    tabs_a = [26, 74];
    tabs_b = [26, 58];
    tol = (PRINT_LAYOUT == "flat_pack") ? FIT_TOL : 0;
    pocket_slide = (PRINT_LAYOUT == "flat_pack") ? 4.0 : 0;

    // 6 DRAMATICALLY DIFFERENT MACRO SILHOUETTES:
    //   0: Tall Wing A Cathedral Gable (pitched roof peak!) + Low Shattered Wing B parapet
    //   1: Blasted Low Corner (100mm!) + Soaring Intact Mid-Wing A Tower + Mid Wing B
    //   2: Soaring 2-Story Wing B Cathedral Gallery (intact open upper windows + gable!) + Low Wing A
    //   3: Both Wings Soaring Cathedral Basilica (open upper Gothic windows on BOTH wings!)
    //   4: Crenellated Fortress Keep (low-mid castellated battlements on both wings + towering Belfry Corner Spire!)
    //   5: Twin-Bastion Artillery Saddle (tall corner + huge blasted mid-wing crater + tall end-spire!)
    sev = max(0.0, min(1.0, RUIN_SEVERITY));
    h_corner_mid =
        (macro == 0) ? min(158, CORNER_H + 6)  :
        (macro == 1) ? 100                     :
        (macro == 2) ? min(156, CORNER_H + 4)  :
        (macro == 3) ? min(162, CORNER_H + 10) :
        (macro == 4) ? min(164, CORNER_H + 12) :
                       min(158, CORNER_H + 6);
    h_corner_intact = min(164, CORNER_H + 10);
    h_corner = (sev <= 0.5)
        ? h_corner_intact + (h_corner_mid - h_corner_intact) * (sev / 0.5)
        : max(FLOOR_Z + 18.0, h_corner_mid - 32.0 * ((sev - 0.5) / 0.5));
    // At low severity, keep intact corner turret even on macro==1!
    eff_corner_style = (sev <= 0.18 && corner_style == 3) ? 0 : corner_style;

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
    breach_a_mid = (macro == 2 || macro == 4) ? 116 : (macro == 3) ? 124 : 120;
    breach_a = (sev <= 0.5)
        ? breach_a_mid + (L_A - 28 - breach_a_mid) * (1.0 - sev / 0.5)
        : max(deck_a + 6.0, breach_a_mid - 14.0 * ((sev - 0.5) / 0.5));
    // Keep deck locking pockets (z<=85.4) 100% enclosed even at RUIN_SEVERITY=1.0 (prot_h >= FLOOR_Z + 8.5 = 90.5)
    prot_h_eff = (sev <= 0.5) ? (FLOOR_Z + 12.0) : max(FLOOR_Z + 8.5, (FLOOR_Z + 12.0) - 3.5 * ((sev - 0.5) / 0.5));

    if (PRINT_PART == "all" || PRINT_PART == "walls_only") {
        union() {
            gothic_wall_segment(
                len_x = L_A, h_start = h_corner, h_ceil = h_ceil_a, h_end = (sev <= 0.12 ? 42 : 20),
                prot_x = deck_a + 4, prot_h = prot_h_eff,
                breach_x = breach_a, has_deck = true, deck_len = deck_a,
                tab_xs = tabs_a, pocket_slide = pocket_slide,
                order = order, profile_mode = mode_a,
                crenellated = cren_a, has_pipes = has_pipes,
                add_ladder = true, seed_off = SEED + 11
            );
            rotate([0, 0, 90]) mirror([0, 1, 0])
                gothic_wall_segment(
                    len_x = L_B, h_start = h_corner, h_ceil = h_ceil_b, h_end = prot_h_eff,
                    prot_x = deck_b + 4, prot_h = prot_h_eff,
                    breach_x = L_B + 10, has_deck = true, deck_len = deck_b,
                    tab_xs = tabs_b, pocket_slide = pocket_slide,
                    order = order, profile_mode = mode_b,
                    crenellated = cren_b, has_pipes = false,
                    seed_off = SEED + 53
                );
            corner_pier_90(h_corner, order = order, style = eff_corner_style, seed_off = SEED + 7);
        }
    }

    if (PRINT_PART == "all" || PRINT_PART == "deck_only") {
        if (PRINT_LAYOUT == "assembled") {
            translate([0, 0, FLOOR_Z - FLOOR_T - 0.25])
                large_L_deck(deck_a, deck_b, tabs_a, tabs_b, tol, deck_style);
        } else if (DECK_POSE == "installed") {
            translate([0, 0, FLOOR_Z - FLOOR_T])
                large_L_deck(deck_a, deck_b, tabs_a, tabs_b, tol, deck_style);
        } else {
            translate([186, 190, 0]) rotate([0, 0, 180])
                large_L_deck(deck_a, deck_b, tabs_a, tabs_b, tol, deck_style);
        }
    }
}

module large_L_deck(deck_a, deck_b, tabs_a, tabs_b, tol, deck_style=0) {
    inner_min = (PRINT_LAYOUT == "flat_pack") ? (WALL_T + tol) : (WALL_T - 0.8);
    d_outer = WALL_T + DECK_DEPTH;
    chamf = 12 + round(h01(41, SEED) * 16);
    sev = max(0.0, min(1.0, RUIN_SEVERITY));
    pts = jagged_L_deck_pts(inner_min, d_outer, deck_a, deck_b, chamf, SEED + 101);
    union() {
        deck_plate_from_pts(pts, SEED + 91, wall_angle = 90, inner_min = inner_min, deck_style = deck_style);
        // Snapped steel I-beams sticking out of the broken ends.
        if (sev > 0.15) {
            for (idx = [4, 6, 8]) {
                p = pts[idx];
                translate([p[0], p[1], 0])
                    girder_stub();
            }
            nb_base = len(pts) - 9;
            for (idx = [nb_base + 2, nb_base + 5]) {
                p = pts[idx];
                translate([p[0], p[1], 0])
                    rotate([0, 0, 90]) girder_stub();
            }
        }
        if (PRINT_LAYOUT == "flat_pack") {
            for (tx = tabs_a) {
                translate([tx, inner_min - TAB_DEPTH, 0])
                    chamfered_cube_bot([TAB_W, TAB_DEPTH + 2.6, FLOOR_T]);
            }
            for (ty = tabs_b) {
                translate([inner_min - TAB_DEPTH, ty, 0])
                    chamfered_cube_bot([TAB_DEPTH + 2.6, TAB_W, FLOOR_T]);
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

    // Sized to stand 0.5" inside the official 8" x 11.5" wedge polygon.
    L_1 = 114 + round(h01(43, SEED) * 12);
    L_2 = 124 + round(h01(47, SEED) * 10);
    deck_1 = 86;
    deck_2 = 78;
    tabs_1 = [24, 60];
    tabs_2 = [24, 52];
    tol = (PRINT_LAYOUT == "flat_pack") ? FIT_TOL : 0;
    pocket_slide = (PRINT_LAYOUT == "flat_pack") ? 2.6 : 0;

    sev = max(0.0, min(1.0, RUIN_SEVERITY));
    h_corner_mid =
        (macro == 0) ? min(158, CORNER_H + 6)  :
        (macro == 1) ? 100                     :
        (macro == 2) ? min(156, CORNER_H + 4)  :
        (macro == 3) ? min(162, CORNER_H + 10) :
        (macro == 4) ? min(164, CORNER_H + 12) :
                       min(156, CORNER_H + 4);
    h_corner_intact = min(162, CORNER_H + 10);
    h_corner = (sev <= 0.5)
        ? h_corner_intact + (h_corner_mid - h_corner_intact) * (sev / 0.5)
        : max(FLOOR_Z + 18.0, h_corner_mid - 32.0 * ((sev - 0.5) / 0.5));
    eff_corner_style = (sev <= 0.18 && corner_style == 3) ? 0 : corner_style;

    h_ceil_1 = (macro == 0 || macro == 1 || macro == 3) ? min(162, CORNER_H + 10) : (macro == 4) ? 114 : 126;
    h_ceil_2 = (macro == 2 || macro == 3 || macro == 5) ? min(162, CORNER_H + 10) : (macro == 4) ? 114 : 122;

    mode_1 = (macro == 0) ? 5 : (macro == 1) ? 1 : (macro == 2) ? 3 : (macro == 3) ? 2 : (macro == 4) ? 6 : 4;
    mode_2 = (macro == 0) ? 3 : (macro == 1) ? 0 : (macro == 2) ? 5 : (macro == 3) ? 2 : (macro == 4) ? 6 : 0;
    breach_2_mid = (macro == 3) ? 98 : (macro == 4) ? 88 : 92;
    breach_2 = (sev <= 0.5)
        ? breach_2_mid + (L_2 - 22 - breach_2_mid) * (1.0 - sev / 0.5)
        : max(deck_2 + 6.0, breach_2_mid - 10.0 * ((sev - 0.5) / 0.5));
    prot_h_eff = (sev <= 0.5) ? (FLOOR_Z + 12.0) : max(FLOOR_Z + 8.5, (FLOOR_Z + 12.0) - 3.5 * ((sev - 0.5) / 0.5));

    if (PRINT_PART == "all" || PRINT_PART == "walls_only") {
        union() {
            gothic_wall_segment(
                len_x = L_1, h_start = h_corner, h_ceil = h_ceil_1, h_end = prot_h_eff,
                prot_x = deck_1 + 4, prot_h = prot_h_eff,
                breach_x = L_1 + 10, has_deck = true, deck_len = deck_1,
                tab_xs = tabs_1, pocket_slide = pocket_slide,
                order = order, profile_mode = mode_1,
                crenellated = cren_1, has_pipes = has_pipes,
                add_ladder = true, seed_off = SEED + 201
            );
            rotate([0, 0, ANG]) mirror([0, 1, 0])
                gothic_wall_segment(
                    len_x = L_2, h_start = h_corner, h_ceil = h_ceil_2, h_end = (sev <= 0.12 ? 42 : 20),
                    prot_x = deck_2 + 4, prot_h = prot_h_eff,
                    breach_x = breach_2, has_deck = true, deck_len = deck_2,
                    tab_xs = tabs_2, pocket_slide = pocket_slide,
                    order = order, profile_mode = mode_2,
                    crenellated = cren_2, has_pipes = false,
                    seed_off = SEED + 257
                );
            corner_pier_angled(h_corner, order = order, style = eff_corner_style, seed_off = SEED + 211);
        }
    }

    if (PRINT_PART == "all" || PRINT_PART == "deck_only") {
        if (PRINT_LAYOUT == "assembled") {
            translate([0, 0, FLOOR_Z - FLOOR_T - 0.25])
                angled_center_deck(ANG, deck_1, deck_2, tabs_1, tabs_2, tol, deck_style);
        } else if (DECK_POSE == "installed") {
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
    sev = max(0.0, min(1.0, RUIN_SEVERITY));
    pts = angled_deck_pts(ang, deck_1, deck_2, inner_min, d_outer, SEED + 293);
    union() {
        deck_plate_from_pts(pts, SEED + 291, wall_angle = ang, inner_min = inner_min, deck_style = deck_style);
        // Snapped steel I-beams sticking out of the broken ends.
        if (sev > 0.15) {
            for (idx = [3, 5]) {
                p = pts[idx];
                translate([p[0], p[1], 0])
                    girder_stub();
            }
            rotate([0, 0, ang]) mirror([0, 1, 0]) {
                for (k = [2, 4]) {
                    gy = d_outer - (d_outer - inner_min) * (k / 6);
                    jit = (-8.0 + h01(k * 4.7 + 9, SEED + 304) * 9.0) * pow(sev, 0.9);
                    translate([deck_2 + jit, gy, 0])
                        girder_stub();
                }
            }
        }
        if (PRINT_LAYOUT == "flat_pack") {
            for (tx = tabs_1) {
                translate([tx, inner_min - TAB_DEPTH, 0])
                    chamfered_cube_bot([TAB_W, TAB_DEPTH + 2.6, FLOOR_T]);
            }
            rotate([0, 0, ang]) mirror([0, 1, 0]) {
                for (tx = tabs_2) {
                    translate([tx, inner_min - TAB_DEPTH, 0])
                        chamfered_cube_bot([TAB_W, TAB_DEPTH + 2.6, FLOOR_T]);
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
        sev = max(0.0, min(1.0, RUIN_SEVERITY));

        // Leaves 0.5" clear to the 6" x 4" area edges once outward buttresses and rubble are included.
        L_A = 96 + round(h01(53, SEED) * 10);
        L_B = 52 + round(h01(59, SEED) * 6);

        // 6 distinct medium-corner profiles, scaling from intact bastion (sev=0) to barely-standing shell (sev=1):
        h_corner_mid = (macro == 0) ? 124 : (macro == 1) ? 82  : (macro == 2) ? 106 : (macro == 3) ? 112 : (macro == 4) ? 128 : 122;
        h_corner = (sev <= 0.5)
            ? 124 + (h_corner_mid - 124) * (sev / 0.5)
            : max(84.0, h_corner_mid - 30.0 * ((sev - 0.5) / 0.5));
        eff_corner_style = (sev <= 0.18 && corner_style == 3) ? 0 : corner_style;
        h_ceil_a = (macro == 1) ? 124 : (macro == 4) ? 100 : max(h_corner_mid, h_corner);
        h_ceil_b = (macro == 2) ? 126 : (macro == 4) ? 100 : (macro == 1) ? 112 : max(h_corner_mid, h_corner);
        breach_a_mid = (macro == 0 || macro == 2) ? 62 : (macro == 3) ? 74 : 68;
        breach_a = (sev <= 0.5)
            ? breach_a_mid + (L_A - 18 - breach_a_mid) * (1.0 - sev / 0.5)
            : max(42.0, breach_a_mid - 22.0 * ((sev - 0.5) / 0.5));
        // Deckless medium ruin collapses dramatically at high severity while staying >3" Solid at the corner!
        prot_h_a = (sev <= 0.5) ? 80.0 : (80.0 - 50.0 * ((sev - 0.5) / 0.5));
        prot_h_b = (sev <= 0.5) ? 78.0 : (78.0 - 44.0 * ((sev - 0.5) / 0.5));
        mode_a   = (macro == 1) ? 1 : (macro == 2) ? 3 : (macro == 3) ? 2 : (macro == 4) ? 6 : (macro == 5) ? 4 : 0;
        mode_b   = (macro == 2) ? 5 : (macro == 3) ? 2 : (macro == 4) ? 6 : (macro == 1) ? 1 : 0;

        union() {
            gothic_wall_segment(
                len_x = L_A, h_start = h_corner, h_ceil = h_ceil_a, h_end = (sev <= 0.12 ? 42 : 20),
                prot_x = 56, prot_h = prot_h_a,
                breach_x = breach_a, has_deck = false, deck_len = 0,
                tab_xs = [], pocket_slide = 0,
                order = order, profile_mode = mode_a,
                crenellated = cren, has_pipes = has_pipes,
                seed_off = SEED + 311
            );
            rotate([0, 0, 90]) mirror([0, 1, 0])
                gothic_wall_segment(
                    len_x = L_B, h_start = h_corner, h_ceil = h_ceil_b, h_end = prot_h_b,
                    prot_x = L_B, prot_h = prot_h_b,
                    breach_x = L_B + 10, has_deck = false, deck_len = 0,
                    tab_xs = [], pocket_slide = 0,
                    order = order, profile_mode = mode_b,
                    crenellated = cren, has_pipes = false,
                    seed_off = SEED + 353
                );
            corner_pier_90(h_corner, order = order, style = eff_corner_style, seed_off = SEED + 307);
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
        L_X = long_wall_len(SEED);

        // 6 UNMISTAKABLE LINEAR WALL SILHOUETTES:
        //   0: Steep Pitched Cathedral Nave Gable (150mm pitched triangular roof + intact open upper windows!)
        //   1: Left-Skewed Ruined Belfry Tower sloping down a long arcade to the right
        //   2: Right-Skewed Ruined Belfry Tower sloping down to the left
        //   3: Twin-Tower Blown-Out Gatehouse (two tall towers flanking a massive central artillery breach!)
        //   4: Crenellated Fortress Rampart (horizontal castle battlements at ~106mm + heavy armored bays!)
        //   5: Triple-Spire Skeletal Arcade (three soaring shattered Gothic pier spires w/ collapsed bays!)
        h_ceil = (macro == 0) ? 150 : (macro == 4) ? 106 : (macro == 5) ? 142 : 138;
        bay_edges = compute_bay_edges(12.0, L_X - 12.0, SEED + 403);
        heights = compute_linear_wall_heights(L_X, h_ceil, macro, bay_edges, SEED + 409);

        intersection() {
            gothic_linear_arcade_raw(L_X, h_ceil, bay_edges, heights, order, SEED + 451);
            spalled_ruin_mask_3d(heights, L_X, SEED + 419, extend_left = false, spall_amp = (cren ? 1.5 : 3.2), crenellated = cren);
        }
    }
}

// Rubble, barricades and pipe manifolds added after the bay cuts, so the cuts never hollow them.
module arcade_post_cut_fills(len_x, max_h, bay_edges, heights, order, seed_off) {
    n_bays = len(bay_edges) - 1;
    if (ADD_EXTERIOR_RUBBLE) {
        correlated_bay_rubble(bay_edges, heights, max_h, len_x, SEED + 421, max_out = 9.0, max_h = 11.5);
        translate([0, WALL_T, 0]) mirror([0, 1, 0])
            correlated_bay_rubble(bay_edges, heights, max_h, len_x, SEED + 433, max_out = 8.0, max_h = 11.0);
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
        role = resolve_bay_role(i, bw_bay, is_br, order, seed_off);
        h_sp = is_br ? 11.0 : 22.0;
        h_pt = inner_w * 1.24;

        if (role == 1 && h_min > 24) {
            barricaded_breach_fill(wx, inner_w, h_sp, h_pt, seed_off + i * 31, h_min = h_min);
        } else if (role == 2 && h_min > 30) {
            mechanicus_bay_hardware(wx, bw_bay, min(h_min - 12.0, max_h - 10.0));
        }
    }
}

module gothic_linear_arcade_raw(len_x, max_h, bay_edges, heights, order, seed_off=451) {
    cornice_z = 66.5;
    n_bays = len(bay_edges) - 1;
    difference() {
      union() {
        difference() {
            joints_clear_of_trim(len_x, max_h, seed_off + 11) {
                ashlar_wall_core_x(len_x, max_h, double_sided = true);
              union() {
                if (SURFACE_DETAIL) {
                    ashlar_stone_relief_x(len_x, max_h, bay_edges, seed_off + 19, both_sides = true);
                }

                // Per-bay exterior & interior framing based on variable-width Bay Graph role!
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
                    role = resolve_bay_role(i, bw_bay, is_br, order, seed_off);
                    h_sp = is_br ? 11.0 : 22.0;
                    h_pt = inner_w * 1.24;

                    // Per-bay cornice strictly where wall survives solidly above cornice + spall band!
                    if (h_min > cornice_z + 12.0) {
                        translate([x0 - 0.6, 0, cornice_z])
                            gothic_cornice_ordered(bw_bay + 1.2, order = order, both_sides = true);
                    }

                    if (role == 3 && h_min > 36) {
                        casemate_bay_trim(wx, min(22.0, inner_w), h_min);
                        translate([wx, WALL_T, 0]) mirror([0, 1, 0])
                            casemate_bay_trim(0, min(22.0, inner_w), h_min);
                    } else if (role != 2 && role != 5 && h_min > 24) {
                        sz = (role == 1) ? 8.4 : 11.5;
                        gothic_bay_trim_ordered(wx, inner_w, h_sp, h_pt, sill_z = sz, order = (role == 4 ? 1 : order), skip_sill = (role == 1), h_min = h_min);
                        translate([wx, WALL_T, 0]) mirror([0, 1, 0])
                            gothic_bay_trim_ordered(0, inner_w, h_sp, h_pt, sill_z = sz, order = (role == 4 ? 1 : order), skip_sill = (role == 1), h_min = h_min);
                    } else if (role == 5 && h_min > 22) {
                        gothic_sill_x(wx, inner_w + 5.0, 9.7, both_sides = true);
                    }

                    // Upper-story window sill & hood (skip above Mechanicus conduits so pipes stay clean!)
                    if (role != 2 && h_min > 80) {
                        uw = min(19.0, inner_w);
                        gothic_sill_x(wx, uw + 5.2, 74.5, both_sides = true);
                        if (h_min >= 76 + 14 + uw * 1.24 + 8.0) {
                            gothic_bay_trim_ordered(wx, uw, 14, uw * 1.24, sill_z = 76, order = order, skip_sill = true, h_min = h_min);
                            translate([wx, WALL_T, 0]) mirror([0, 1, 0])
                                gothic_bay_trim_ordered(0, uw, 14, uw * 1.24, sill_z = 76, order = order, skip_sill = true, h_min = h_min);
                        }
                    }
                }

                // Structural piers strictly at variable bay boundaries!
                for (px = bay_edges) {
                    if (px > 8 && px < len_x - 8) {
                        translate([px, 0, 0]) exterior_buttress_ordered(max_h, order = order, cap_z = cornice_z);
                        translate([px, WALL_T, 0]) mirror([0, 1, 0])
                            exterior_buttress_ordered(max_h * 0.78, order = order, compact = true, cap_z = cornice_z);
                    }
                }
              }
                arcade_post_cut_fills(len_x, max_h, bay_edges, heights, order, seed_off);
            }

            // Bay-role cutouts (open Gothic windows by default!)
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
                role = resolve_bay_role(i, bw_bay, is_br, order, seed_off);
                h_sp = is_br ? 11.0 : 22.0;
                h_pt = inner_w * 1.24;

                ground_bay_cutout(wx, inner_w, h_sp, h_pt, h_min, max_h, order = order, role = role, double_face_tracery = true, seed_off = seed_off + i * 29);
                if (role != 2) {
                    uw = min(19.0, inner_w);
                    upper_window_smart(wx, uw, 14, uw * 1.24, 76, h_min, max_h, order = order, seed_off = seed_off + 61 + i * 13);
                }
            }
        }

        arcade_post_cut_fills(len_x, max_h, bay_edges, heights, order, seed_off);
      }
        if (SURFACE_DETAIL) {
            battle_scars_x(len_x, max_h, seed_off + 37, both_sides = true, pier_xs = bay_edges, heights = heights, reach = 14);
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
        L_X = barricade_len(SEED);
        peak_x = L_X / 2;
        h_peak = min(45.5, BREACH_MAX_H);

        pier_xs = [7, peak_x - 42, peak_x, peak_x + 42, L_X - 7];
        // 5 unmistakable low-terrain silhouettes (strictly <= 45.5mm / 2"):
        //   0: Center-peaked ruined Gothic sanctuary wall
        //   1: Left-skewed tall corner tapering down to low shattered rubble stub on right
        //   2: Right-skewed tall corner tapering down to low shattered rubble stub on left
        //   3: Twin-post blown-out gatehouse (two heavy 45mm pillars flanking an 18mm central breach!)
        //   4: Crenellated Imperial Trench / Bastion Defence Line (castle battlements & firing slots!)
        low_wall_wing(L_X, h_peak, macro, pier_xs, [peak_x - 21, peak_x + 21], order, SEED);
    }
}

// One low (<= 2") double-sided wall run along +X, shared by the barricade and the light
// corner wall. bay_xs lists window bay centres; s offsets every seeded detail.
module low_wall_wing(L_X, h_peak, macro, pier_xs, bay_xs, order, s) {
    cren = (macro == 4);
    heights = compute_barricade_heights(L_X, h_peak, macro, pier_xs, s + 503);

    union() {
        intersection() {
            difference() {
                joints_clear_of_trim(L_X, h_peak, s + 541) {
                    ashlar_wall_core_x(L_X, h_peak, double_sided = true);
                  union() {
                    for (px = pier_xs) {
                        translate([px, 0, 0]) low_barricade_pier(h_peak, order = order);
                        translate([px, WALL_T, 0]) mirror([0, 1, 0]) low_barricade_pier(h_peak, order = order);
                    }

                    for (bx = bay_xs) {
                        gothic_sill_x(bx, 33, 8.2, both_sides = true);
                    }
                  }
                }

                if (SURFACE_DETAIL) {
                    battle_scars_x(L_X, h_peak, s + 557, both_sides = true, pier_xs = pier_xs, heights = heights);
                }

                for (bx = bay_xs) {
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
            spalled_ruin_mask_3d(heights, L_X, s + 577, extend_left = false, spall_amp = (cren ? 1.2 : 2.0), crenellated = cren);
        }

        // Grounded post-mask rubble clusters (zero clipping into floating slivers!)
        if (ADD_EXTERIOR_RUBBLE) {
            fused_rubble_clusters(L_X, 8, s + 521, max_out = 6.5, max_h = 6.2);
            translate([0, WALL_T, 0]) mirror([0, 1, 0])
                fused_rubble_clusters(L_X, 8, s + 533, max_out = 6.5, max_h = 6.2);
        }
    }
}

// =================================================================================
// 6. LIGHT CORNER WALL (the small light L that shares a large or wedge area with the
//    dense ruin; strictly <= 2" tall). Large areas get 3" x 1.5-2" arms; the wedge's
//    narrow end only fits 1.5" x 1.5".
// =================================================================================
function light_wall_arms(area, seed) =
    (area == "angled_poly") ? [38, 38]
                            : [72 + round(h01(81, seed) * 8), 38 + round(h01(83, seed) * 13)];

module build_light_corner_wall() {
    if (PRINT_PART == "deck_only") {
        // Light walls have no upper deck
    } else {
        order = resolved_order(SEED);
        arms = light_wall_arms(LIGHT_WALL_AREA, SEED);
        // Macros that keep the wall tallest at the corner and falling away along each arm.
        macro = [1, 4, 1, 0][pick_int(87, 4, SEED)];
        h_peak = min(45.5, BREACH_MAX_H);

        union() {
            low_wall_wing(arms[0], h_peak, macro, [7, arms[0] - 7],
                          (arms[0] >= 64) ? [(WALL_T + arms[0]) / 2 + 2] : [], order, SEED + 601);
            rotate([0, 0, 90]) mirror([0, 1, 0])
                low_wall_wing(arms[1], h_peak, macro, [7, arms[1] - 7], [], order, SEED + 653);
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
            y1 = (side == 0) ? 0.9 : (WALL_T + 0.6);
            y2 = (side == 0) ? 2.4 : (WALL_T + 0.3);
            h1 = (side == 0) ? 1.5 : 1.5;
            h2 = (side == 0) ? 2.8 : 2.7;
            translate([ax, y1, 9.8])
                rotate([90, 0, 0])
                    linear_extrude(height = h1)
                        difference() {
                            gothic_arch_2d(13.0, arch_spring, 16.5);
                            translate([0, 0.4])
                                gothic_arch_2d(10.6, arch_spring - 0.4, 14.0);
                        }
            translate([ax, y2, 10.3])
                rotate([90, 0, 0])
                    linear_extrude(height = h2)
                        gothic_tracery_cutout_2d(10.2, arch_spring - 0.5, 13.8, order = 0, compact = true);
        }
    }
}

// =================================================================================
// CORE MODULAR GOTHIC WALL ENGINE
// =================================================================================

module gothic_wall_segment(len_x, h_start, h_ceil, h_end, prot_x, prot_h, breach_x, has_deck, deck_len, tab_xs, pocket_slide, order, profile_mode, crenellated=false, has_pipes=false, add_ladder=false, seed_off=42) {
    bay_edges = compute_bay_edges(13.5, len_x - 8.0, seed_off + 5);
    n_bays = len(bay_edges) - 1;
    heights = compute_wing_heights(len_x, h_start, h_ceil, h_end, prot_x, prot_h, breach_x, bay_edges, profile_mode, seed_off);
    cornice_z = FLOOR_Z - FLOOR_T - 6.5;

    intersection() {
        union() {
            difference() {
                joints_clear_of_trim(len_x, h_ceil, seed_off + 31) {
                    ashlar_wall_core_x(len_x, h_ceil, double_sided = false);
                  union() {
                    if (SURFACE_DETAIL) {
                        ashlar_stone_relief_x(len_x, h_ceil, bay_edges, seed_off + 37, both_sides = false);
                    }

                    if (has_deck && deck_len > 15) {
                        translate([0, WALL_T - 1.0, FLOOR_Z - FLOOR_T])
                            gothic_ledger_beam_x(deck_len, LEDGE_W + 1.0);
                        for (px = bay_edges) {
                            if (px <= deck_len - 6) {
                                translate([px, WALL_T - 1.0, FLOOR_Z - FLOOR_T])
                                    gothic_corbel_bracket();
                            }
                            if (px < len_x - 6) {
                                translate([px, WALL_T - 1.0, 0])
                                    interior_pilaster_rib(FLOOR_Z - FLOOR_T, has_upper = (h_ceil > FLOOR_Z + 8), upper_top = h_ceil);
                            }
                        }
                        // Pier-mounted riveted steel access ladder standing proudly in front of Pier 1 pilaster!
                        if (ADD_ACCESS_LADDER && add_ladder && len(bay_edges) >= 2 && bay_edges[1] <= deck_len - 10) {
                            translate([bay_edges[1], WALL_T + 1.6, 0])
                                interior_access_ladder(FLOOR_Z - FLOOR_T);
                        }
                    }

                    // Per-bay exterior & upper-floor trim driven by Structural Bay Graph!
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
                        // Only treat bay as a collapsed breach when its wall height actually drops below BREACH_MAX_H!
                        is_br = (h_min <= BREACH_MAX_H + 4.0);
                        role = resolve_bay_role(i, bw_bay, is_br, order, seed_off);
                        h_sp = is_br ? 11.0 : 22.0;
                        h_pt = inner_w * 1.24;

                        // Per-bay cornice strictly where wall survives solidly above cornice + spall band!
                        if (h_ceil > FLOOR_Z && h_min > cornice_z + 12.0) {
                            translate([x0 - 0.6, 0, cornice_z])
                                gothic_cornice_ordered(bw_bay + 1.2, order = order, both_sides = false);
                        }

                        if (role == 3 && h_min > 36) {
                            casemate_bay_trim(wx, min(22.0, inner_w), h_min);
                        } else if (role != 2 && role != 5 && h_min > 24) {
                            sz = (role == 1) ? 8.4 : 11.5;
                            gothic_bay_trim_ordered(wx, inner_w, h_sp, h_pt, sill_z = sz, order = (role == 4 ? 1 : order), skip_sill = (role == 1), both_sides_sill = (!SOLID_GROUND_WINDOWS && role != 1), h_min = h_min);
                        } else if (role == 5 && h_min > 22) {
                            gothic_sill_x(wx, inner_w + 5.0, 9.7, both_sides = !SOLID_GROUND_WINDOWS);
                        }

                        // Upper-floor shooting windows (skip above Mechanicus conduits!)
                        if (role != 2 && has_deck && h_ceil > FLOOR_Z + 20 && wx < breach_x - 14 && h_min > FLOOR_Z + 14) {
                            uw = min(20.0, inner_w);
                            gothic_sill_x(wx, uw + 5.0, FLOOR_Z + 8.5, both_sides = true);
                            if (h_min >= FLOOR_Z + 10 + 16 + uw * 1.24 + 8.0) {
                                gothic_bay_trim_ordered(wx, uw, 16, uw * 1.24, sill_z = FLOOR_Z + 10, order = order, skip_sill = true, h_min = h_min);
                            }
                        }
                    }

                    // Exterior order-matched buttresses strictly at variable bay boundaries
                    for (px = bay_edges) {
                        if (px < len_x - 6) {
                            translate([px, 0, 0])
                                exterior_buttress_ordered(h_ceil, order = order, cap_z = (h_ceil > FLOOR_Z ? cornice_z : -1));
                        }
                    }
                  }
                }

                if (SURFACE_DETAIL) {
                    battle_scars_x(len_x, h_ceil, seed_off + 43, both_sides = false, pier_xs = bay_edges, heights = heights);
                }

                if (has_deck && pocket_slide > 0 && len(tab_xs) > 0) {
                    for (tx = tab_xs) {
                        deck_lock_pocket_x(tx, TAB_W, TAB_DEPTH + 0.4, pocket_slide);
                    }
                }

                // Per-bay ground & upper cutouts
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
                    role = resolve_bay_role(i, bw_bay, is_br, order, seed_off);
                    h_sp = is_br ? 11.0 : 22.0;
                    h_pt = inner_w * 1.24;

                    ground_bay_cutout(wx, inner_w, h_sp, h_pt, h_min, h_ceil, order = order, role = role, double_face_tracery = false, seed_off = seed_off + i * 29);

                    if (role != 2 && has_deck && h_ceil > FLOOR_Z + 20 && wx < breach_x - 14) {
                        uw = min(20.0, inner_w);
                        upper_window_smart(wx, uw, 16, uw * 1.24, FLOOR_Z + 10, h_min, h_ceil, order = order, seed_off = seed_off + i * 19 + wx);
                    }
                }
            }

            // POST-CUT STRUCTURAL FILLS: rubble spills, half-barricades & Mechanicus pipe manifolds (never carved hollow by dado cuts!)
            if (ADD_EXTERIOR_RUBBLE) {
                correlated_bay_rubble(bay_edges, heights, h_ceil, len_x, seed_off + 19, max_out = 9.5, max_h = 11.5);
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
                role = resolve_bay_role(i, bw_bay, is_br, order, seed_off);
                h_sp = is_br ? 11.0 : 22.0;
                h_pt = inner_w * 1.24;

                if (role == 1 && h_min > 24) {
                    barricaded_breach_fill(wx, inner_w, h_sp, h_pt, seed_off + i * 31, h_min = h_min);
                } else if (role == 2 && h_min > 30) {
                    mechanicus_bay_hardware(wx, bw_bay, min(h_min - 12.0, (has_deck ? FLOOR_Z + 16.0 : h_ceil - 10.0)));
                }
            }
        }

        spalled_ruin_mask_3d(heights, len_x, seed_off + 71, extend_left = true, spall_amp = (crenellated ? 1.5 : 3.2), crenellated = crenellated);
    }
}

// =================================================================================
// ARCHITECTURAL DETAILS (100% SUPPORT-FREE <= 45 DEG OVERHANGS)
// =================================================================================

// Vertical Sector Mechanicus Armored Conduit Pipe + 41-deg bolted wall clamps + 45-deg wall return elbow
module industrial_conduit_pipe(h) {
    // 1.0mm bottom chamfer + deep uniform back anchor (y=1.8, r=2.2) across stem & elbow
    hull() {
        translate([0, -2.14, 0]) cylinder(r1 = 1.6, r2 = 2.6, h = 1.05, $fn = 8);
        translate([0,  1.8, 0]) cylinder(r1 = 1.2, r2 = 2.2, h = 1.05, $fn = 8);
    }
    hull() {
        translate([0, -2.14, 1.0]) cylinder(r = 2.6, h = h - 1.0, $fn = 8);
        translate([0,  1.8, 1.0]) cylinder(r = 2.2, h = h - 1.0, $fn = 8);
    }
    // 45-deg armored elbow cap returning pipe cleanly back into wall masonry
    hull() {
        translate([0, -2.14, h - 0.6]) cylinder(r = 2.6, h = 0.6, $fn = 8);
        translate([0,  1.8, h - 0.6]) cylinder(r = 2.2, h = 4.4, $fn = 8);
    }
    for (cz = [14 : 18 : h - 8]) {
        hull() {
            translate([0, -2.14, cz - 1.6]) cylinder(r = 2.6, h = 0.5, $fn = 8);
            translate([0, -2.14, cz])       cylinder(r = 3.7, h = 2.7, $fn = 8);
            translate([0, -2.14, cz + 4.3]) cylinder(r = 2.6, h = 0.5, $fn = 8);
        }
    }
}

// Sector Mechanicus Industrial Conduit Bay: louvre vents + twin collared pipes + flanged valve manifold!
module mechanicus_bay_hardware(cx, bw_bay, h_cap) {
    plate_w = max(14.0, bw_bay - 13.0);
    pipe_h = max(24.0, h_cap);
    // Angled 38-deg self-supporting industrial louvre vent slats (ZERO flat undersides!)
    for (vz = [14.5 : 4.8 : min(30.5, pipe_h - 6.0)]) {
        translate([cx - plate_w * 0.28, 0, vz])
            rotate([90, 0, 90])
                linear_extrude(height = plate_w * 0.56)
                    polygon([[1.8, -4.4], [-2.1, 0.6], [-2.1, 1.8], [1.8, 3.6]]);
    }
    // Twin vertical armored pipes with clamp collars & wall-return elbows
    for (po = [-plate_w * 0.30, plate_w * 0.30]) {
        translate([cx + po, 0, 0])
            industrial_conduit_pipe(pipe_h);
    }
    // Flanged horizontal manifold junction box (mz=37.8 -> top 47.2 cleanly clear of z=48.4 pipe collar!)
    if (pipe_h > 42.0) {
        mz = 37.8;
        translate([cx - plate_w * 0.40, 0, mz])
            rotate([90, 0, 90])
                linear_extrude(height = plate_w * 0.80)
                    polygon([[1.8, -6.0], [-4.0, 1.0], [-4.0, 7.6], [-2.2, 9.4], [1.8, 9.4]]);
        translate([cx, -3.5, mz + 4.4])
            rotate([90, 0, 0])
                cylinder(r1 = 3.5, r2 = 2.0, h = 1.6, $fn = 12);
    }
}

// Half-Barricaded Breach Fill: welded X-braced steel blast plate + tumbled ferrocrete blocks inside carved Gothic portal!
module barricaded_breach_fill(cx, w, h_spring, h_point, seed_off, h_min=999) {
    plate_h = min(SOLID_GROUND_WINDOWS ? 16.5 : 13.8, max(6.0, h_min - 14.0));
    plate_y = SOLID_GROUND_WINDOWS ? 1.4 : 1.2;
    plate_t = SOLID_GROUND_WINDOWS ? 3.0 : (WALL_T - 2.4);
    n_rows  = SOLID_GROUND_WINDOWS ? 3 : 2;
    intersection() {
        union() {
            // 1) Welded steel blast plate across lower doorway (z=8.0 cleanly clears z=8.2 plinth top!)
            translate([cx - (w + 0.8) / 2, plate_y, 8.0])
                cube([w + 0.8, plate_t, plate_h + 0.2]);
            // Proud 45-deg diagonal steel X-bracing straps on exterior face
            for (ang = [36, -36]) {
                intersection() {
                    translate([cx, plate_y, 8.0 + plate_h * 0.48])
                        rotate([0, ang, 0])
                            cube([w * 1.05, 1.8, 2.6], center = true);
                    translate([cx - (w - 0.4) / 2, -0.6, 8.0])
                        cube([w - 0.4, 5.0, plate_h + 0.2]);
                }
            }
            // Horizontal 41-deg beveled armor lip over top of blast plate
            translate([cx - (w + 0.6) / 2, 0, 8.2 + plate_h - 1.2])
                rotate([90, 0, 90])
                    linear_extrude(height = w + 0.6)
                        polygon([[plate_y + 1.5, -2.8], [plate_y - 0.8, 0.2], [plate_y - 0.8, 2.2], [plate_y + 1.5, 2.2]]);
            // 2) Tumbled broken ferrocrete barricade blocks tightly overlapped (>=1.6mm) strictly below roofline!
            for (row = [0 : n_rows - 1]) {
                rz = (8.2 + plate_h - 1.4) + row * 3.5;
                if (rz + 6.5 < h_min - 4.5) {
                    n_blk = 3 - (row % 2);
                    for (j = [0 : n_blk - 1]) {
                        skip_gap = (!SOLID_GROUND_WINDOWS && row == n_rows - 1 && j == 0 && h01(row * 7 + j, seed_off + 19) < 0.55);
                        if (!skip_gap) {
                            bx = cx + (j - (n_blk - 1) / 2.0) * 6.4 + (h01(row * 13 + j * 5, seed_off) - 0.5) * 1.0;
                            bsx = 6.2 + h01(row * 17 + j * 3, seed_off + 3) * 1.4;
                            bsy = SOLID_GROUND_WINDOWS ? (3.8 + h01(row * 19 + j, seed_off + 7) * 0.8) : (4.8 + h01(row * 19 + j, seed_off + 7) * 1.0);
                            bsz = 5.4 + h01(row * 23 + j * 7, seed_off + 11) * 0.8;
                            by = SOLID_GROUND_WINDOWS ? 2.4 : (WALL_T * 0.5);
                            translate([bx, by, rz + bsz * 0.5])
                                rotate([0, (h01(row * 29 + j, seed_off + 13) - 0.5) * 10, (h01(row * 31 + j, seed_off + 17) - 0.5) * 14])
                                    cube([bsx, bsy, bsz], center = true);
                        }
                    }
                }
            }
        }
        // Clip cleanly to the carved Gothic portal opening
        translate([cx, WALL_T + 1.0, 8.4])
            rotate([90, 0, 0])
                linear_extrude(height = WALL_T + 2.0)
                    gothic_arch_2d(w + 0.8, h_spring, h_point);
    }
}

// Fortress Casemate Exterior Trim: 40-deg beveled glacis armor apron (ZERO flat underside!) + armored chevron gun-port collar
module casemate_bay_trim(cx, w, h_min) {
    tot_h = min(38.0, h_min - 24.0);
    if (tot_h > 14.0) {
        // Projecting 40-deg glacis armor apron embedded 1.4mm into wall core (strictly clear of z=8.2 plinth crease!)
        gw = w + 3.6;
        translate([cx - gw / 2, 0, 7.6])
            rotate([90, 0, 90])
                linear_extrude(height = gw)
                    polygon([[1.4, -4.4], [-3.6, 1.4], [-3.6, 5.6], [-2.0, 12.6], [1.4, 12.6]]);
        // Heavy armored chevron casemate frame embedded 1.2mm into wall core
        fw = w + 4.2;
        translate([cx, 1.2, 19.5])
            rotate([90, 0, 0])
                linear_extrude(height = 3.2)
                    difference() {
                        polygon([[-fw/2, 0], [fw/2, 0], [fw/2, tot_h - fw*0.30], [0, tot_h + 4.4], [-fw/2, tot_h - fw*0.30]]);
                        // The opening clears the firing slits by 0.5 mm at the sides and 1.4 mm at
                        // the apex; a slit edge on the frame edge shaves it into unprintable slivers.
                        fi = w + 1.0;
                        polygon([[-fi/2, -1], [fi/2, -1], [fi/2, tot_h - fi*0.30 - 1], [0, tot_h + 1.9], [-fi/2, tot_h - fi*0.30 - 1]]);
                    }
    }
}

// Pier-mounted riveted Imperial steel access ladder (grounded to Z=0 w/ 1mm bottom chamfer + 40-deg trapezoidal rungs!)
module interior_access_ladder(top_z) {
    for (rx = [-5.4, 5.4]) {
        translate([rx - 1.1, -2.8, 0])
            chamfered_cube_bot([2.2, 5.8, top_z - 6.0]);
    }
    for (rz = [10.0 : 11.0 : top_z - 12.0]) {
        translate([-5.4, -0.4, rz])
            rotate([90, 0, 90])
                linear_extrude(height = 10.8)
                    polygon([[0, -3.6], [3.0, 0], [3.0, 1.5], [0, 1.5]]);
    }
}

// OpenSCAD-native ashlar stone block relief on solid masonry spandrel bands (<=40 deg underside chamfers!)
module ashlar_stone_relief_x(len_x, max_h, bay_edges, seed_off, both_sides=false) {
    block_w = 17.5;
    for (row = [0 : floor((max_h - 16) / COURSE_H)]) {
        z0 = 13.0 + row * COURSE_H + 0.75;
        zh = COURSE_H - 1.50;
        // Restrict proud relief strictly to solid masonry spandrels clear of all ground windows (<=63.5) & cornices (>=71)!
        in_solid_band = (z0 >= 65.0 && z0 + zh <= 70.9) || (z0 >= FLOOR_Z + 52.0);
        if (in_solid_band && z0 + zh < max_h - 5.5) {
            x_off = (row % 2 == 0) ? 5.0 : 5.0 + block_w * 0.5;
            for (x = [x_off : block_w : len_x - 14]) {
                r = h01(x * 0.73 + row * 11.3, seed_off);
                if (r > 0.70) {
                    bw = 8.5 + h01(x * 1.3 + row, seed_off + 5) * 6.5;
                    bx = x + 1.0;
                    if (bx > 8 && bx + bw < len_x - 8 && _dist_to_nearest_pier(bx + bw / 2, bay_edges) > 11.0) {
                        depth = 0.45 + (r - 0.70) * 0.8;
                        bevel = depth * 1.30;
                        translate([bx, 0, z0])
                            rotate([90, 0, 90])
                                linear_extrude(height = bw)
                                    polygon([[0.9, -bevel], [-depth, 0], [-depth, zh - depth], [0.9, zh]]);
                        if (both_sides && h01(x * 0.91 + row * 7.7, seed_off + 53) > 0.45) {
                            translate([bx, WALL_T, z0])
                                rotate([90, 0, 90])
                                    linear_extrude(height = bw)
                                        polygon([[-0.9, -bevel], [depth, 0], [depth, zh - depth], [-0.9, zh]]);
                        }
                    }
                }
            }
        }
    }
}

function _ashlar_side_pts(y_wall, z_start, z_max, dir, i=0) =
    let(z = z_start + i * COURSE_H)
    (z >= z_max - 1.5) ? [[y_wall, z_max]] :
    concat([
        [y_wall, z - 0.65],
        [y_wall - dir * 0.48, z],
        [y_wall, z + 0.65]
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

    // Exact 1.0mm 45-deg bottom elephant's-foot chamfer on both sides of wall footing!
    base_left = [
        [-plinth_out + BOT_CH, 0],
        [-plinth_out, BOT_CH],
        [-plinth_out, 3.8],
        [-0.9, 5.1],
        [-0.9, 7.1],
        [0, 8.2]
    ];
    base_right = [
        [WALL_T, 8.2],
        [WALL_T + 0.9, 7.1],
        [WALL_T + 0.9, 5.1],
        [WALL_T + plinth_in, 3.8],
        [WALL_T + plinth_in, BOT_CH],
        [WALL_T + plinth_in - BOT_CH, 0]
    ];
    pts = concat(base_left, ext_pts, int_pts, base_right);
    rotate([90, 0, 90])
        linear_extrude(height = len_x)
            polygon(pts);
}

// Unions children(0), the bare wall, with children(1), everything mounted on its faces,
// and cuts the vertical joints only where nothing mounted covers the face. A trim laid
// over a joint groove would seal part of the groove and leave a void inside the wall.
// The keep-out is the mounted parts shifted 0.4 mm sideways and 0.6 mm deep, past the
// groove depth, so a slanted flank can't trap a wedge of groove behind it. Any further
// children are parts the caller adds after its own cuts. The joints keep clear of them
// too, but this module doesn't union them.
module joints_clear_of_trim(len_x, max_h, seed_off) {
    difference() {
        children(0);
        if (SURFACE_DETAIL) {
            difference() {
                wall_vertical_joints_x(len_x, max_h, seed_off, both_sides = true);
                for (dx = [-0.4, 0.4], dy = [-0.6, 0.6]) translate([dx, dy, 0]) children([1 : $children - 1]);
            }
        }
    }
    children(1);
}

module wall_vertical_joints_x(len_x, max_h, seed_off, both_sides=true) {
    block_w = 17.5;
    translate([0, 0.48, 0])
        rotate([90, 0, 0])
            linear_extrude(height = 0.80) {
                for (row = [0 : floor((max_h - 13) / COURSE_H)]) {
                    z0 = 13.0 + row * COURSE_H + 0.78;
                    zh = COURSE_H - 1.56;
                    x_off = (row % 2 == 0) ? 4.0 : 4.0 + block_w * 0.5;
                    if (z0 + zh < max_h) {
                        for (x = [x_off : block_w : len_x - 3]) {
                            jx = x + (h01(x * 0.31 + row * 7.1, seed_off) - 0.5) * 3.0;
                            if (jx > 3 && jx < len_x - 3) {
                                translate([jx, z0])
                                    polygon([[0, 0], [0.75, 0], [0.75, zh - 0.52], [0.375, zh], [0, zh - 0.52]]);
                            }
                        }
                    }
                }
            }
    if (both_sides) {
        translate([0, WALL_T + 0.32, 0])
            rotate([90, 0, 0])
                linear_extrude(height = 0.80) {
                    for (row = [0 : floor((max_h - 13) / COURSE_H)]) {
                        z0 = 13.0 + row * COURSE_H + 0.78;
                        zh = COURSE_H - 1.56;
                        x_off = (row % 2 == 0) ? 9.0 : 9.0 + block_w * 0.5;
                        if (z0 + zh < max_h) {
                            for (x = [x_off : block_w : len_x - 3]) {
                                jx = x + (h01(x * 0.47 + row * 5.3, seed_off + 99) - 0.5) * 3.0;
                                if (jx > 3 && jx < len_x - 3) {
                                    translate([jx, z0])
                                        polygon([[0, 0], [0.75, 0], [0.75, zh - 0.52], [0.375, zh], [0, zh - 0.52]]);
                                }
                            }
                        }
                    }
                }
    }
}

// Sculpted <=40-deg self-supporting battle-scar craters strictly below roofline & clear of piers and cornices!
// reach lengthens each crater outward past the face, so that it also cuts through anything mounted
// on the face after the wall's own cuts, which would otherwise seal the crater into a hidden void.
module battle_scars_x(len_x, max_h, seed_off, both_sides=false, pier_xs=[], heights=[], reach=0) {
    sev = max(0.0, min(1.0, RUIN_SEVERITY));
    if (sev > 0.08) {
        n_scars = max(2, floor(len_x / 22 * (0.20 + 1.65 * sev * sev)));
        for (i = [0 : n_scars]) {
            sx = 18 + h01(i * 4.7, seed_off) * max(4, len_x - 36);
            h_loc = (len(heights) > 1) ? height_at_x(heights, len_x, sx) : max_h;
            sz = 16 + h01(i * 8.3, seed_off + 11) * max(8, min(max_h, h_loc) - 26);
            sr = (1.6 + h01(i * 6.1, seed_off + 23) * 2.8) * (0.45 + 0.65 * sev);
            in_cornice = (sz > 64.0 && sz < 84.0);
            if (!in_cornice && sz < h_loc - 8.5 && (len(pier_xs) == 0 || _dist_to_nearest_pier(sx, pier_xs) > 13.0)) {
                // Pointed Gothic-diamond spall crater (<=40 deg top edges, ZERO overhanging ceilings or corner slivers!)
                translate([sx, 1.0, sz])
                    rotate([90, 0, 0])
                        linear_extrude(height = 1.9 + reach)
                            gothic_oculus_2d(sr * 1.45, sr * 1.95);
            }
            if (both_sides) {
                sx2 = 18 + h01(i * 5.3, seed_off + 41) * max(4, len_x - 36);
                h_loc2 = (len(heights) > 1) ? height_at_x(heights, len_x, sx2) : max_h;
                sz2 = 16 + h01(i * 9.1, seed_off + 53) * max(8, min(max_h, h_loc2) - 26);
                sr2 = (1.5 + h01(i * 7.7, seed_off + 67) * 2.4) * (0.45 + 0.65 * sev);
                in_cornice2 = (sz2 > 64.0 && sz2 < 84.0);
                if (!in_cornice2 && sz2 < h_loc2 - 8.5 && (len(pier_xs) == 0 || _dist_to_nearest_pier(sx2, pier_xs) > 13.0)) {
                    translate([sx2, WALL_T + 0.9 + reach, sz2])
                        rotate([90, 0, 0])
                            linear_extrude(height = 1.9 + reach)
                                gothic_oculus_2d(sr2 * 1.45, sr2 * 1.95);
                }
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
    // 4-pointed Gothic rose with 45-deg diagonal stone X-spokes anchoring the central boss (ZERO floating islands!)
    difference() {
        union() {
            gothic_oculus_2d(w * 0.62, h);
            gothic_oculus_2d(w, h * 0.64);
        }
        // Clip the boss to the V under the spokes: a boss point below the crossing would
        // start in mid-air when printed upright.
        intersection() {
            gothic_oculus_2d(w * 0.28, h * 0.28);
            polygon([[-w, w - 1.3], [0, -1.3], [w, w - 1.3]]);
        }
        for (a = [45, -45]) {
            rotate([0, 0, a]) square([w * 1.4, 1.9], center = true);
        }
    }
}

// 38.6-deg upward-pointing Gothic chevron transom brace (cuts tall window mullion slenderness in half, 100% support-free!)
module gothic_transom_brace_2d(w, z_mid, bar_h=3.0) {
    hw = w * 0.56;
    rise = hw * 1.25; // atan(1.25) = 51.3 deg from horizontal = 38.7 deg overhang from vertical!
    polygon([
        [-hw, z_mid - rise],
        [  0, z_mid],
        [ hw, z_mid - rise],
        [ hw, z_mid - rise + bar_h],
        [  0, z_mid + bar_h],
        [-hw, z_mid - rise + bar_h]
    ]);
}

module gothic_triple_lancet_2d(w, h_spring, h_point) {
    // Same rule as the bastion slits: narrow windows thin the mullions so the outer
    // lancets stay inside w, past the ends of the transom brace.
    mull = max(2.0, min(3.4, (w - 3 * 3.2) / 2));
    sw = max(3.2, (w - 2 * mull) / 3);
    sh_pt = sw * 1.32;
    total_h = h_spring + h_point;
    c_spring = max(4.0, total_h - sh_pt - 1.5);
    s_spring = max(3.5, c_spring - max(6.0, h_point * 0.34));
    difference() {
        union() {
            gothic_arch_2d(sw, c_spring, sh_pt);
            translate([-(sw + mull), 0]) gothic_arch_2d(sw, s_spring, sh_pt);
            translate([+(sw + mull), 0]) gothic_arch_2d(sw, s_spring, sh_pt);
        }
        if (s_spring >= 10.0) {
            gothic_transom_brace_2d(w, s_spring * 0.62 + 3.0, bar_h = 3.6);
        }
    }
}

module gothic_bastion_slits_2d(w, total_h, n_slits=3) {
    // Narrow bays thin the ribs rather than push the outer slits past w, where the
    // through-cut would notch the neighbouring buttress and leave a hanging tooth.
    rib = max(2.0, min(3.6, (w - n_slits * 3.0) / (n_slits - 1)));
    sw = max(3.0, (w - (n_slits - 1) * rib) / n_slits);
    difference() {
        union() {
            for (k = [0 : n_slits - 1]) {
                sx = -w/2 + sw/2 + k * (sw + rib);
                h_loc = total_h - ((n_slits == 3 && k != 1) ? 4.5 : 0);
                ch = sw * 0.62; // <=39 deg pointed slit top!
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
        if (total_h >= 20.0) {
            gothic_transom_brace_2d(w, total_h * 0.48, bar_h = 3.6);
        }
    }
}

module gothic_shrine_cross_cutout_2d(w, h_spring, h_point) {
    // Anchored Imperial Gothic Cross mullion tied solidly into BOTH bottom sill and top arch apex!
    difference() {
        gothic_arch_2d(w * 0.88, h_spring, h_point);
        cross_z = h_spring * 0.62;
        cw = w * 0.62;
        // Full-height central stone stem anchored into bottom sill (y=-1.5) & arch apex!
        translate([-1.9, -1.5]) square([3.8, h_spring + h_point + 3.0]);
        // 41-deg self-supporting flared cross arms extending from central stem
        polygon([
            [-1.9, cross_z - cw * 0.48],
            [ 1.9, cross_z - cw * 0.48],
            [ cw/2, cross_z],
            [ cw/2, cross_z + 3.2],
            [ 1.9, cross_z + 4.8],
            [-1.9, cross_z + 4.8],
            [-cw/2, cross_z + 3.2],
            [-cw/2, cross_z]
        ]);
    }
}

// Special Bay Variant 6: Armored X-Braced Imperial Sanctum Blast Door (100% support-free 45-deg X-braces!)
module gothic_blast_door_cutout_2d(w, h_spring, h_point) {
    difference() {
        gothic_arch_2d(w * 0.94, h_spring + 5.0, h_point);
        // Central vertical twin-door seam frame + 45-deg X-bracing bars + diamond lock boss!
        translate([-1.8, 0]) square([3.6, h_spring + h_point]);
        for (ang = [45, -45]) {
            translate([0, h_spring * 0.65])
                rotate([0, 0, ang])
                    square([w * 1.4, 3.0], center = true);
        }
        // Central armored imperial lock medallion
        translate([0, h_spring * 0.65])
            gothic_oculus_2d(7.5, 9.5);
    }
}

module gothic_tracery_cutout_2d(w, h_spring, h_point, order=0, compact=false) {
    if (compact) {
        mullion_w = 2.8;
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
        mullion_w = 3.6;
        sub_w = (w - mullion_w) / 2;
        sub_h_pt = sub_w * 1.28;
        total_h = h_spring + h_point;
        sub_top = total_h - max(18.5, h_point * 0.72);
        sub_spring = max(4.0, sub_top - sub_h_pt);
        difference() {
            union() {
                translate([-(sub_w + mullion_w) / 2, 0])
                    gothic_arch_2d(sub_w, sub_spring, sub_h_pt);
                translate([(sub_w + mullion_w) / 2, 0])
                    gothic_arch_2d(sub_w, sub_spring, sub_h_pt);
            }
            if (sub_spring >= 10.0) {
                gothic_transom_brace_2d(w, sub_spring * 0.65 + 2.5, bar_h = 3.6);
            }
        }
        oc_bot = sub_spring + sub_h_pt + 1.8;
        oc_top = total_h - 2.0;
        oc_h = oc_top - oc_bot;
        if (oc_h >= 10.0) {
            oc_w = min(w * 0.78, oc_h * 0.92);
            translate([0, oc_bot + oc_h / 2])
                gothic_rose_2d(oc_w, oc_h);
        }
    } else {
        mullion_w = 3.6;
        sub_w = (w - mullion_w) / 2;
        sub_h_pt = sub_w * 1.28;
        total_h = h_spring + h_point;
        sub_top = total_h - max(14.5, h_point * 0.58);
        sub_spring = max(5.0, sub_top - sub_h_pt);
        difference() {
            union() {
                translate([-(sub_w + mullion_w) / 2, 0])
                    gothic_arch_2d(sub_w, sub_spring, sub_h_pt);
                translate([(sub_w + mullion_w) / 2, 0])
                    gothic_arch_2d(sub_w, sub_spring, sub_h_pt);
            }
            if (sub_spring >= 10.0) {
                gothic_transom_brace_2d(w, sub_spring * 0.65 + 2.5, bar_h = 3.6);
            }
        }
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

module gothic_bay_trim_ordered(cx, w, h_spring, h_point, sill_z=11.5, order=0, skip_sill=false, both_sides_sill=false, h_min=999) {
    if (!skip_sill) {
        // Sill top sits at sill_z + 0.30 & wider than w+7.6 gable hood -> zero coplanar edges at z=11.5/11.8!
        gothic_sill_x(cx, w + 8.6, sill_z - 1.5, both_sides = both_sides_sill);
    }

    hood_out = 2.0;
    if (order == 2) {
        // The triple slits' tips rise up to 2.05 mm above the height the gable
        // opening was drawn for, and the window cut behind the hood would leave its
        // face hanging there. The lift clears them with 0.55 mm to spare.
        tot_h = h_spring + h_point * 0.90 + 2.6;
        // Wider than w + 4.4: at that width the hood's sides land exactly on the order-2
        // buttress spire's sides, and the coincident faces pinch the course grooves open.
        bw = w + 5.0;
        if (h_min >= sill_z + tot_h + 7.5) {
            translate([cx, 1.0, sill_z - 0.8])
                rotate([90, 0, 0])
                    linear_extrude(height = hood_out + 1.0)
                        difference() {
                            polygon([
                                [-bw/2, 0], [bw/2, 0],
                                [bw/2, tot_h - bw * 0.34],
                                [0, tot_h + 3.5],
                                [-bw/2, tot_h - bw * 0.34]
                            ]);
                            polygon([
                                [-(w+1.4)/2, -1], [(w+1.4)/2, -1],
                                [(w+1.4)/2, tot_h - (w+1.4)*0.34 - 1.2],
                                [0, tot_h + 0.2],
                                [-(w+1.4)/2, tot_h - (w+1.4)*0.34 - 1.2]
                            ]);
                        }
        }
    } else if (order == 1 || order == 3) {
        gw = w + 7.6;
        g_base = h_spring + h_point * 0.32;
        g_apex = h_spring + h_point + 7.5;
        if (h_min >= sill_z + g_apex + 4.5) {
            translate([cx, 1.0, sill_z - 0.8])
                rotate([90, 0, 0])
                    linear_extrude(height = hood_out + 1.0)
                        difference() {
                            union() {
                                polygon([
                                    [-gw/2, 0], [gw/2, 0],
                                    [gw/2, g_base],
                                    [0, g_apex],
                                    [-gw/2, g_base]
                                ]);
                                if (h_min >= sill_z + g_apex + 6.5) {
                                    translate([0, g_apex - 1.5])
                                        gothic_oculus_2d(4.4, 7.0);
                                }
                            }
                            translate([0, -1])
                                gothic_arch_2d(w + 3.6, h_spring + 1.35, h_point + 1.8);
                        }
        }
    } else {
        if (h_min >= sill_z + h_spring + h_point + 8.5) {
            translate([cx, 1.0, sill_z - 0.8])
                rotate([90, 0, 0])
                    linear_extrude(height = hood_out + 1.0)
                        // The boss's lower point reaches into the arch opening, so cut the
                        // opening after adding it; otherwise the point dangles in the hole.
                        difference() {
                            union() {
                                gothic_arch_2d(w + 7.6, h_spring + 0.35, h_point + 4.8);
                                if (h_min >= sill_z + h_spring + h_point + 11.0) {
                                    translate([0, h_spring + h_point + 3.75])
                                        gothic_oculus_2d(4.6, 6.2);
                                }
                            }
                            translate([0, -1])
                                gothic_arch_2d(w + 3.6, h_spring + 1.35, h_point + 1.8);
                        }
        }
    }
}

module gothic_sill_x(cx, sw, sz, both_sides=false) {
    // Wide 39-deg self-supporting sill (flat top reaches y=-2.05 to fully support 2.0mm hood frame!)
    depth = 2.3;
    drop = 3.35;
    pts = both_sides
        ? [
            [0.4, -drop], [WALL_T - 0.4, -drop],
            [WALL_T + depth, 0], [WALL_T + depth, 1.45], [WALL_T + depth - 0.25, 1.8],
            [-depth + 0.25, 1.8], [-depth, 1.45], [-depth, 0]
          ]
        : [
            [0.4, -drop], [WALL_T * 0.4, -drop], [WALL_T * 0.4, 1.8],
            [-depth + 0.25, 1.8], [-depth, 1.45], [-depth, 0]
          ];
    translate([cx - sw/2, 0, sz])
        rotate([90, 0, 90])
            linear_extrude(height = sw)
                polygon(pts);
}

// 39-deg sloped-top dado recess cutter (eliminates flat horizontal ceiling under window sills!)
module sloped_dado_cut_x(cx, rw, z0, rh, depth=0.65) {
    slope_drop = (depth + 1.2) * 1.22;
    translate([cx - rw / 2, 0, z0])
        rotate([90, 0, 90])
            linear_extrude(height = rw)
                polygon([[-1.2, 0], [depth, 0], [depth, max(0.8, rh - slope_drop)], [-1.2, rh]]);
}

// Ground-floor bay driven by Structural Bay Graph role:
//   0 = vaulted_cathedral   (open Gothic tracery lancets + rose/oculus)
//   1 = barricaded_breach   (open Gothic portal; post-cut fills lower half with blast plate + blocks)
//   2 = mechanicus_conduit  (recessed industrial armor bulkhead channel)
//   3 = fortress_casemate   (open armored firing slits)
//   4 = shrine_reliquary    (open Gothic window with silhouetted Imperial Cross)
//   5 = collapsed_crater    (open blown-out vehicle breach doorway)
module ground_bay_cutout(cx, w, h_spring, h_point, h_min, max_h, order=0, role=0, double_face_tracery=false, seed_off=42) {
    sill_z = 11.5;

    if (role == 2) {
        // Mechanicus Conduit Bay: recessed armored bulkhead panel channel with 41-deg pointed top (ZERO flat ceiling!)
        plate_h = min(max(18.0, h_min - 14.0), 52.0);
        if (h_min > 30) {
            rw = w + 1.0;
            pt_h = min(rw * 0.62, plate_h * 0.40);
            translate([cx, 1.2, 12.0])
                rotate([90, 0, 0])
                    linear_extrude(height = 2.6)
                        polygon([[-rw/2, 0], [rw/2, 0], [rw/2, max(4, plate_h - pt_h)], [0, plate_h], [-rw/2, max(4, plate_h - pt_h)]]);
        }
    } else if (role == 1) {
        // Barricaded Breach Portal: open Gothic archway through-cut (or >=2.4mm web if SOLID_GROUND_WINDOWS)
        if (h_min > 24) {
            if (SOLID_GROUND_WINDOWS) {
                translate([cx, 2.4, 8.4])
                    rotate([90, 0, 0])
                        linear_extrude(height = 3.2)
                            gothic_arch_2d(w, h_spring, h_point);
                translate([cx, WALL_T + 0.6, 8.4])
                    rotate([90, 0, 0])
                        linear_extrude(height = 2.8)
                            gothic_arch_2d(w - 1.0, h_spring, h_point - 1.0);
            } else if (h_min >= 8.4 + h_spring + h_point + 6.5) {
                translate([cx, 1.1, 8.4])
                    rotate([90, 0, 0])
                        linear_extrude(height = 2.0)
                            gothic_arch_2d(w + 2.0, h_spring, h_point + 1.2);
                translate([cx, WALL_T + 0.8, 8.4])
                    rotate([90, 0, 0])
                        linear_extrude(height = 1.9)
                            gothic_arch_2d(w + 2.0, h_spring, h_point + 1.2);
                translate([cx, WALL_T + THRU_CUT, 8.4])
                    rotate([90, 0, 0])
                        linear_extrude(height = WALL_T + 2 * THRU_CUT)
                            gothic_arch_2d(w, h_spring, h_point);
            } else {
                translate([cx - w / 2, -THRU_CUT, 8.4])
                    cube([w, WALL_T + 2 * THRU_CUT, max_h + 10.0]);
            }
        }
    } else if (role == 3) {
        // Fortress Casemate: armored chevron firing slit ports (open through-cut by default!)
        tot_h = min(38.0, h_min - 24.0);
        if (h_min > 36 && tot_h > 14.0) {
            if (SOLID_GROUND_WINDOWS) {
                translate([cx, 2.4, 20.0])
                    rotate([90, 0, 0])
                        linear_extrude(height = 3.2)
                            gothic_bastion_slits_2d(w, tot_h, n_slits = 3);
                if (double_face_tracery) {
                    translate([cx, WALL_T + 0.6, 20.0])
                        rotate([90, 0, 0])
                            linear_extrude(height = 2.8)
                                gothic_bastion_slits_2d(w, tot_h, n_slits = 3);
                }
            } else {
                translate([cx, WALL_T + THRU_CUT, 20.0])
                    rotate([90, 0, 0])
                        linear_extrude(height = WALL_T + 2 * THRU_CUT)
                            gothic_bastion_slits_2d(w, tot_h, n_slits = 3);
            }
        }
    } else if (role == 4) {
        // Shrine Reliquary Window: open Gothic window with silhouetted 41-deg Imperial Cross!
        if (h_min > 24) {
            sloped_dado_cut_x(cx, w * 0.78, 5.2, 3.4, depth = 0.65);
            if (SOLID_GROUND_WINDOWS || h_min < sill_z + h_spring + h_point + 6.5) {
                translate([cx, 2.4, sill_z + 0.6])
                    rotate([90, 0, 0])
                        linear_extrude(height = 3.2)
                            gothic_shrine_cross_cutout_2d(w, h_spring - 0.6, h_point - 0.6);
                translate([cx, WALL_T + 0.6, sill_z + 0.6])
                    rotate([90, 0, 0])
                        linear_extrude(height = 2.8)
                            gothic_tracery_cutout_2d(w - 1.2, h_spring - 0.8, h_point - 1.2, order = order);
            } else {
                translate([cx, 1.1, sill_z])
                    rotate([90, 0, 0])
                        linear_extrude(height = 2.0)
                            gothic_arch_2d(w + 2.0, h_spring, h_point + 1.2);
                translate([cx, WALL_T + 0.8, sill_z])
                    rotate([90, 0, 0])
                        linear_extrude(height = 1.9)
                            gothic_arch_2d(w + 2.0, h_spring, h_point + 1.2);
                translate([cx, WALL_T + THRU_CUT, sill_z + 0.5])
                    rotate([90, 0, 0])
                        linear_extrude(height = WALL_T + 2 * THRU_CUT)
                            gothic_shrine_cross_cutout_2d(w, h_spring - 0.6, h_point - 0.6);
            }
        }
    } else if (role == 5) {
        // Collapsed Breach Bay: intact Gothic breach arch when lintel survives, else clean open U-breach (zero arch beaks!)
        bw_br = min(15.0, w * 0.76);
        if (h_min > 20) {
            if (SOLID_GROUND_WINDOWS) {
                translate([cx, 2.4, 8.4])
                    rotate([90, 0, 0])
                        linear_extrude(height = 3.2)
                            gothic_arch_2d(bw_br, 10.0, bw_br * 1.22);
                if (double_face_tracery) {
                    translate([cx, WALL_T + 0.6, 8.4])
                        rotate([90, 0, 0])
                            linear_extrude(height = 2.8)
                                gothic_arch_2d(bw_br, 10.0, bw_br * 1.22);
                }
            } else if (h_min >= 8.4 + 10.0 + bw_br * 1.22 + 5.5) {
                translate([cx, WALL_T + THRU_CUT, 8.4])
                    rotate([90, 0, 0])
                        linear_extrude(height = WALL_T + 2 * THRU_CUT)
                            gothic_arch_2d(bw_br, 10.0, bw_br * 1.22);
            } else {
                translate([cx - bw_br / 2, -THRU_CUT, 8.4])
                    cube([bw_br, WALL_T + 2 * THRU_CUT, max_h + 10.0]);
            }
        }
    } else {
        // Role 0: Vaulted Cathedral / Rose Cloister — FULL OPEN GOTHIC TRACERY WINDOWS!
        sloped_dado_cut_x(cx, w * 0.78, 5.2, 3.4, depth = 0.65);

        if (SOLID_GROUND_WINDOWS) {
            if (order != 2) {
                translate([cx, 1.0, sill_z])
                    rotate([90, 0, 0])
                        linear_extrude(height = 1.8)
                            difference() {
                                gothic_arch_2d(w + 2.6, h_spring, h_point + 1.6);
                                translate([0, 0.5])
                                    gothic_arch_2d(w + 0.2, h_spring - 0.5, h_point - 0.2);
                            }
            }
            translate([cx, 2.4, sill_z + 0.6])
                rotate([90, 0, 0])
                    linear_extrude(height = 3.2)
                        gothic_tracery_cutout_2d(w, h_spring - 0.6, h_point - 0.6, order = order);
            translate([cx, WALL_T + 0.6, sill_z + 0.6])
                rotate([90, 0, 0])
                    linear_extrude(height = 2.8)
                        gothic_tracery_cutout_2d(w - (double_face_tracery ? 0 : 1.2), h_spring - 0.8, h_point - 1.2, order = order);
        } else if (h_min >= sill_z + h_spring + h_point + 6.5) {
            // FULL OPEN THROUGH-CUT GOTHIC TRACERY WINDOW WITH STEPPED OUTER & INNER REVEALS!
            if (order != 2) {
                translate([cx, 1.1, sill_z])
                    rotate([90, 0, 0])
                        linear_extrude(height = 2.0)
                            gothic_arch_2d(w + 2.0, h_spring, h_point + 1.2);
                translate([cx, WALL_T + 0.8, sill_z])
                    rotate([90, 0, 0])
                        linear_extrude(height = 1.9)
                            gothic_arch_2d(w + 2.0, h_spring, h_point + 1.2);
            }
            translate([cx, WALL_T + THRU_CUT, sill_z + 0.6])
                rotate([90, 0, 0])
                    linear_extrude(height = WALL_T + 2 * THRU_CUT)
                        gothic_tracery_cutout_2d(w, h_spring - 0.6, h_point - 0.6, order = order);
        } else if (h_min > sill_z + 9.0) {
            // Breached low Gothic window with snapped stone mullion stump (zero floating arch beaks!)
            stump_h = 6.5 + h01(cx, seed_off) * 9.0;
            difference() {
                translate([cx - w / 2, -THRU_CUT, sill_z + 0.6])
                    cube([w, WALL_T + 2 * THRU_CUT, max_h + 12.0]);
                if (h_min > sill_z + 15.0) {
                    translate([cx, WALL_T / 2, sill_z + 0.4])
                        rotate([90, 0, 0])
                            linear_extrude(height = WALL_T - 1.8, center = true)
                                polygon([[-1.6, 0], [1.6, 0], [1.6, stump_h - 1.8], [0.2, stump_h], [-1.6, stump_h - 3.0]]);
                }
            }
        }
    }
}

module upper_window_smart(cx, w, h_spring, h_point, sill_z, h_min, max_h, order=0, seed_off=42) {
    win_top = sill_z + h_spring + h_point;
    if (h_min >= win_top + 4.5) {
        if (order != 2) {
            translate([cx, 1.0, sill_z])
                rotate([90, 0, 0])
                    linear_extrude(height = 1.2)
                        gothic_arch_2d(w + 2.0, h_spring, h_point + 1.2);
            translate([cx, WALL_T + 0.2, sill_z])
                rotate([90, 0, 0])
                    linear_extrude(height = 1.2)
                        gothic_arch_2d(w + 2.0, h_spring, h_point + 1.2);
        }
        translate([cx, WALL_T + THRU_CUT, sill_z])
            rotate([90, 0, 0])
                linear_extrude(height = WALL_T + 2 * THRU_CUT)
                    gothic_tracery_cutout_2d(w, h_spring, h_point, order = order);
    } else if (h_min > sill_z + 6) {
        translate([cx - (w + 3.0)/2, -2, sill_z])
            cube([w + 3.0, 3.0, max_h - sill_z + 10]);
        translate([cx - (w + 3.0)/2, WALL_T - 1.0, sill_z])
            cube([w + 3.0, 3.0, max_h - sill_z + 10]);

        stump_h = (h_min > sill_z + 13) ? (6.5 + h01(cx, seed_off) * 10.5) : 0;
        difference() {
            translate([cx - w/2, -THRU_CUT, sill_z])
                cube([w, WALL_T + 2 * THRU_CUT, max_h - sill_z + 10]);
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
    dz_top = (y_out - 0.6) * 1.22; // strictly <=39.5 deg underside bevel!
    pts = both_sides
        ? [
            [0.4, -2.1], [WALL_T - 0.4, -2.1],
            [WALL_T + 1.4, 0], [WALL_T + 1.4, 1.3],
            [WALL_T + 0.6, 2.2], [WALL_T + 0.6, 4.0],
            [WALL_T + y_out, 4.0 + dz_top], [WALL_T + y_out, 5.6 + dz_top],
            [WALL_T + 1.6, 7.0 + dz_top],
            [WALL_T, 7.0 + dz_top], [0, 7.0 + dz_top], [-1.6, 7.0 + dz_top],
            [-y_out, 5.6 + dz_top], [-y_out, 4.0 + dz_top],
            [-0.6, 4.0], [-0.6, 2.2],
            [-1.4, 1.3], [-1.4, 0]
          ]
        : [
            [0.4, -2.1], [WALL_T * 0.5, -2.1], [WALL_T * 0.5, 7.0 + dz_top],
            [0, 7.0 + dz_top], [-1.6, 7.0 + dz_top],
            [-y_out, 5.6 + dz_top], [-y_out, 4.0 + dz_top],
            [-0.6, 4.0], [-0.6, 2.2],
            [-1.4, 1.3], [-1.4, 0]
          ];
    rotate([90, 0, 90])
        linear_extrude(height = len_x)
            polygon(pts);

    if (order == 2) {
        for (dx = [6.0 : 12.0 : len_x - 6.0]) {
            translate([dx - 3.0, 0.2, 4.8 + dz_top])
                rotate([90, 0, 90])
                    linear_extrude(height = 6.0)
                        polygon([[0, 0], [-y_out + 0.1, 0], [-y_out + 0.1, -1.6], [0, -(y_out * 1.25 + 1.8)]]);
            if (both_sides) {
                translate([dx - 3.0, WALL_T - 0.2, 4.8 + dz_top])
                    rotate([90, 0, 90])
                        linear_extrude(height = 6.0)
                            polygon([[0, 0], [y_out - 0.1, 0], [y_out - 0.1, -1.6], [0, -(y_out * 1.25 + 1.8)]]);
            }
        }
    } else if (order == 1 || order == 3) {
        for (dx = [6.0 : 10.0 : len_x - 6.0]) {
            // Each diamond runs back into the cornice core, so its bottom point grows out of
            // the wall instead of starting in mid-air in front of the stepped underside.
            translate([dx, 0.5, 4.2])
                rotate([90, 0, 0])
                    linear_extrude(height = 3.1)
                        gothic_oculus_2d(4.4, 5.2);
            if (both_sides) {
                translate([dx, WALL_T + 2.6, 4.2])
                    rotate([90, 0, 0])
                        linear_extrude(height = 3.1)
                            gothic_oculus_2d(4.4, 5.2);
            }
        }
    } else {
        for (dx = [4.0 : 7.5 : len_x - 4.0]) {
            translate([dx - 1.7, 0.2, 4.2 + dz_top])
                rotate([90, 0, 90])
                    linear_extrude(height = 3.4)
                        polygon([[0, 0], [-y_out + 0.1, 0], [-y_out + 0.1, -1.2], [0, -(y_out * 1.25 + 1.4)]]);
            if (both_sides) {
                translate([dx - 1.7, WALL_T - 0.2, 4.2 + dz_top])
                    rotate([90, 0, 90])
                        linear_extrude(height = 3.4)
                            polygon([[0, 0], [y_out - 0.1, 0], [y_out - 0.1, -1.2], [0, -(y_out * 1.25 + 1.4)]]);
            }
        }
    }
}

module deck_lock_pocket_x(tx, tab_w, depth, slide_extra) {
    // The roof is flat over the tab tip, so the installed deck lifts at most FIT_TOL before
    // the tab catches, then rises at 39 deg from vertical toward the wall face so the
    // upright wall prints without supports. The flat part is a short bridge across pw.
    // +0.45 interior clearance & 0.43 X-offset avoids pilaster coplanar grazes.
    pw = tab_w + slide_extra + 0.86;
    z0 = FLOOR_Z - FLOOR_T - 0.25;
    ph = FLOOR_T + 0.6;
    flat = min(depth, depth - (TAB_DEPTH - FIT_TOL) + 1.0);
    roof_rise = (depth - flat + 0.45) * 1.24;
    translate([tx - 0.43, WALL_T, z0])
        rotate([90, 0, 90])
            linear_extrude(height = pw)
                polygon([
                    [-depth, 0],
                    [0.45, 0],
                    [0.45, ph + roof_rise],
                    [-depth + flat, ph],
                    [-depth, ph]
                ]);
}

module gothic_ledger_beam_x(len_x, d_out) {
    // Strictly <=39.5 deg stepped Gothic ledger (ZERO >45-deg overhangs!)
    rotate([90, 0, 90])
        linear_extrude(height = len_x)
            polygon([
                [0, 0],
                [d_out, 0],
                [d_out, -2.0],
                [d_out - 2.4, -5.0],
                [d_out - 2.4, -6.6],
                [0, -(6.6 + (d_out - 2.4) * 1.22)]
            ]);
}

module gothic_corbel_bracket() {
    // Strictly <=39.5 deg tiered Gothic corbel brackets!
    translate([-5.5, 0, 0])
        rotate([90, 0, 90])
            linear_extrude(height = 11.0)
                polygon([
                    [0, 0], [16.5, 0], [16.5, -2.6],
                    [12.0, -8.1], [12.0, -10.8],
                    [7.2, -16.7], [7.2, -19.5],
                    [0, -28.4]
                ]);
    translate([-2.4, 0, 0])
        rotate([90, 0, 90])
            linear_extrude(height = 4.8)
                polygon([
                    [0, 0], [18.0, 0], [18.0, -3.5],
                    [13.5, -9.0], [13.5, -12.4],
                    [8.5, -18.5], [8.5, -22.2],
                    [0, -32.6]
                ]);
}

module interior_pilaster_rib(lower_h, has_upper=false, upper_top=148) {
    // 1.0mm <=43-deg bottom chamfer + main pilaster shaft
    hull() {
        translate([-3.6, 0, 0])
            linear_extrude(height = 0.05)
                polygon([[1.0, 0], [6.2, 0], [6.2, 1.4], [5.2, 2.2], [2.0, 2.2], [1.0, 1.4]]);
        translate([-3.6, 0, BOT_CH + 0.12])
            linear_extrude(height = 0.25)
                polygon([[0, 0], [7.2, 0], [7.2, 2.0], [5.8, 3.2], [1.4, 3.2], [0, 2.0]]);
    }
    translate([-3.6, 0, BOT_CH + 0.12])
        linear_extrude(height = max(0.5, lower_h - (BOT_CH + 0.12)))
            polygon([
                [0, 0], [7.2, 0],
                [7.2, 2.0], [5.8, 3.2],
                [1.4, 3.2], [0, 2.0]
            ]);
    // The upper rib flares out above the deck tab pockets, whose roofs reach FLOOR_Z + 2.95
    // at the wall face; a flare starting lower would begin inside a pocket with nothing under it.
    if (has_upper && upper_top > FLOOR_Z + 9) {
        hull() {
            translate([-3.6, 0, FLOOR_Z + 3.2])
                linear_extrude(height = 0.4)
                    polygon([[0, 0], [7.2, 0], [7.2, 0.4], [0, 0.4]]);
            translate([-3.6, 0, FLOOR_Z + 6.4])
                linear_extrude(height = 0.4)
                    polygon([[0, 0], [7.2, 0], [7.2, 2.0], [5.8, 3.2], [1.4, 3.2], [0, 2.0]]);
        }
        translate([-3.6, 0, FLOOR_Z + 6.4])
            linear_extrude(height = upper_top - (FLOOR_Z + 6.4))
                polygon([
                    [0, 0], [7.2, 0],
                    [7.2, 2.0], [5.8, 3.2],
                    [1.4, 3.2], [0, 2.0]
                ]);
    }
}

module chamfered_pier_2d(w, d, ch=2.0) {
    polygon([
        [-w/2, 1.4],
        [w/2, 1.4],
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
            // 1.0mm <=43-deg bottom chamfer plinth (z=4.2 avoids z=3.8 wall-plinth coplanar seam!)
            // It flares no wider than the z=46.8 band: on the angled wall a wider plinth
            // reaches into the 0.5" edge margin.
            hull() {
                linear_extrude(height = 0.05) chamfered_pier_2d(w0 + 0.4, d0 + 0.6, ch = 2.0);
                translate([0, 0, BOT_CH + 0.12])
                    linear_extrude(height = 3.08) chamfered_pier_2d(w0 + 1.4, d0 + 1.0, ch = 2.2);
            }
            hull() {
                translate([0, 0, 4.0])
                    linear_extrude(height = 0.25) chamfered_pier_2d(w0 + 1.4, d0 + 1.0, ch = 2.2);
                translate([0, 0, 6.4])
                    linear_extrude(height = 0.5) chamfered_pier_2d(w0 + 0.6, d0 + 0.4, ch = 2.0);
            }
            translate([0, 0, BOT_CH + 0.12])
                linear_extrude(height = 49.0 - (BOT_CH + 0.12)) chamfered_pier_2d(w0, d0, ch = (order == 2 ? 2.6 : 2.0));
            hull() {
                translate([0, 0, 44.6])
                    linear_extrude(height = 0.4) chamfered_pier_2d(w0, d0, ch = 2.0);
                translate([0, 0, 46.8])
                    linear_extrude(height = 2.4) chamfered_pier_2d(w0 + 1.4, d0 + 1.0, ch = 2.2);
                translate([0, 0, 52.5])
                    linear_extrude(height = 0.5) chamfered_pier_2d(w1, d1, ch = 1.6);
            }
            if (order == 2) {
                hull() {
                    translate([0, 0, 23.4])
                        linear_extrude(height = 0.4) chamfered_pier_2d(w0, d0, ch = 2.6);
                    translate([0, 0, 25.6])
                        linear_extrude(height = 3.2) chamfered_pier_2d(w0 + 1.4, d0 + 1.1, ch = 2.8);
                    translate([0, 0, 31.0])
                        linear_extrude(height = 0.4) chamfered_pier_2d(w0, d0, ch = 2.6);
                }
            }
            if (order == 1 || order == 3) {
                // Place diamond boss cleanly ABOVE ground niche (z=36.8..44.3 > niche top 34.5)
                translate([0, -d0 + 0.2, 40.5])
                    rotate([90, 0, 0])
                        linear_extrude(height = 1.4)
                            gothic_oculus_2d(w0 * 0.56, 7.5);
            }
            if (max_h > 53) {
                translate([0, 0, 48.0])
                    linear_extrude(height = min(max_h, 100.0) - 48.0) chamfered_pier_2d(w1, d1, ch = 1.6);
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
                        translate([0, 0, 95.1])
                            linear_extrude(height = 0.4) chamfered_pier_2d(w1, d1, ch = 1.6);
                        translate([0, 0, 97.35])
                            linear_extrude(height = 2.4) chamfered_pier_2d(w1 + 1.4, d1 + 1.0, ch = 1.8);
                        translate([0, 0, 103.1])
                            linear_extrude(height = 0.5) chamfered_pier_2d(w2, d2, ch = 1.3);
                    }
                    translate([0, 0, 103.1])
                        linear_extrude(height = max_h - 103.1)
                            chamfered_pier_2d(w2, d2, ch = 1.3);
                }
            }
        }

        if (order == 2) {
            for (sx = [-2.2, 2.2]) {
                translate([sx, -(d0 - 1.5), 10.5])
                    rotate([90, 0, 0])
                        linear_extrude(height = 3.2)
                            gothic_arch_2d(2.4, 9.5, 3.8);
            }
        } else {
            niche_w = (order == 1) ? w0 * 0.30 : w0 * 0.42;
            niche_sp = (order == 1 || order == 3) ? 14.0 : 22.0;
            niche_pt = (order == 1 || order == 3) ? 9.5 : 10.0;
            translate([0, -(d0 - 1.6), 11.0])
                rotate([90, 0, 0])
                    linear_extrude(height = 4.0)
                        gothic_arch_2d(niche_w, niche_sp, niche_pt);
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
            // 1.0mm <=43-deg bottom chamfer + z=4.2 plinth (cleanly clears wall plinth z=3.8!)
            hull() {
                linear_extrude(height = 0.05) chamfered_pier_2d(w - 0.2, d + 0.2, ch = 1.4);
                translate([0, 0, BOT_CH + 0.12])
                    linear_extrude(height = 3.08) chamfered_pier_2d(w + 1.4, d + 0.8, ch = 1.8);
            }
            hull() {
                translate([0, 0, 4.0])
                    linear_extrude(height = 0.25) chamfered_pier_2d(w + 1.4, d + 0.8, ch = 1.8);
                translate([0, 0, 5.8])
                    linear_extrude(height = 0.5) chamfered_pier_2d(w, d, ch = 1.6);
            }
            translate([0, 0, BOT_CH + 0.12])
                linear_extrude(height = h * 0.54 - (BOT_CH + 0.12)) chamfered_pier_2d(w, d, ch = 1.6);
            hull() {
                translate([0, 0, h * 0.49])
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

// 4 Corner Bastion Styles (all grounded with exact 1.0mm bottom chamfer + <=40 deg collars!):
//   0 = Square Watchtower, 1 = Octagonal Turret, 2 = Spired Gothic Belfry Pinnacle, 3 = Blasted Low Corner!
module corner_pier_90(h, order=0, style=0, seed_off=42) {
    difference() {
        union() {
            if (style == 3) {
                // Blasted low corner: recessed 0.70mm inside WALL_T so it clears interior ashlar V-grooves cleanly
                translate([-2.5, -2.5, 0]) chamfered_cube_bot([WALL_T + 1.8, WALL_T + 1.8, h]);
            } else {
                translate([-4.5, -4.5, 0]) chamfered_cube_bot([WALL_T + 3.8, WALL_T + 3.8, h]);
                if (style == 1 || style == 2) {
                    // Octagonal Turret (1) or Tapered Gothic Belfry Spire (2)
                    translate([-3.8, -3.8, 0]) chamfered_cyl_bot(9.4, 4.2, fn = 8);
                    hull() {
                        translate([-3.8, -3.8, 4.0]) cylinder(r = 9.4, h = 0.25, $fn = 8);
                        translate([-3.2, -3.2, 6.4]) cylinder(r = 8.0, h = 0.5, $fn = 8);
                    }
                    translate([-3.2, -3.2, BOT_CH]) cylinder(r = 8.0, h = h * 0.52 - BOT_CH, $fn = 8);
                    hull() {
                        translate([-3.2, -3.2, h * 0.48 - 0.6]) cylinder(r = 8.0, h = 0.4, $fn = 8);
                        translate([-3.5, -3.5, h * 0.50]) cylinder(r = 8.8, h = 2.6, $fn = 8);
                        translate([-2.0, -2.0, h * 0.52 + 4.2]) cylinder(r = 6.2, h = 0.5, $fn = 8);
                    }
                    shaft_top = (style == 2) ? (h - 14.0) : h;
                    translate([-2.0, -2.0, h * 0.52 + 4.2])
                        cylinder(r = 6.2, h = max(2.0, shaft_top - (h * 0.52 + 4.2)), $fn = 8);
                    // Pointed 45-deg Gothic Belfry Spire Pinnacle crowning style 2!
                    if (style == 2 && h > 90) {
                        hull() {
                            translate([-2.0, -2.0, shaft_top - 1.8]) cylinder(r = 6.2, h = 0.4, $fn = 8);
                            translate([-2.0, -2.0, shaft_top])       cylinder(r = 7.2, h = 2.0, $fn = 8);
                            translate([-2.0, -2.0, h + 6.0])         cylinder(r = 1.6, h = 0.5, $fn = 8);
                        }
                    }
                    if (h > FLOOR_Z && abs(h * 0.50 - (FLOOR_Z - FLOOR_T)) >= 7.0) {
                        hull() {
                            translate([-2.0, -2.0, FLOOR_Z - FLOOR_T - 3.6]) cylinder(r = 6.2, h = 0.5, $fn = 8);
                            translate([-2.6, -2.6, FLOOR_Z - FLOOR_T - 0.2]) cylinder(r = 7.6, h = 2.4, $fn = 8);
                            translate([-2.0, -2.0, FLOOR_Z - FLOOR_T + 4.2]) cylinder(r = 6.2, h = 0.5, $fn = 8);
                        }
                    }
                } else {
                    // Chamfered Square Watchtower (exact 1.0mm <=43-deg bottom chamfer + staggered buried inner edges!)
                    hull() {
                        translate([-7.8, -7.8, 0])
                            linear_extrude(height = 0.05)
                                polygon([[2.0,0],[10.0,0],[10.0,10.0],[0,10.0],[0,2.0]]);
                        translate([-8.8, -8.8, BOT_CH + 0.12])
                            linear_extrude(height = 3.08)
                                polygon([[2.4,0],[12,0],[12,12],[0,12],[0,2.4]]);
                    }
                    hull() {
                        translate([-8.8, -8.8, 4.0])
                            linear_extrude(height = 0.25)
                                polygon([[2.4,0],[12,0],[12,12],[0,12],[0,2.4]]);
                        translate([-7.6, -7.6, 6.4])
                            linear_extrude(height = 0.5)
                                polygon([[2.0,0],[10.6,0],[10.6,10.6],[0,10.6],[0,2.0]]);
                    }
                    translate([-7.6, -7.6, BOT_CH + 0.12])
                        linear_extrude(height = h * 0.50 - (BOT_CH + 0.12))
                            polygon([[2.2,0],[11.0,0],[11.0,11.0],[0,11.0],[0,2.2]]);
                    hull() {
                        translate([-7.6, -7.6, h * 0.46 - 0.6])
                            linear_extrude(height = 0.4)
                                polygon([[2.2,0],[11.0,0],[11.0,11.0],[0,11.0],[0,2.2]]);
                        translate([-8.2, -8.2, h * 0.48])
                            linear_extrude(height = 2.6)
                                polygon([[2.4,0],[11.8,0],[11.8,11.8],[0,11.8],[0,2.4]]);
                        translate([-5.4, -5.4, h * 0.50 + 4.2])
                            linear_extrude(height = 0.5)
                                polygon([[1.8,0],[8.8,0],[8.8,8.8],[0,8.8],[0,1.8]]);
                    }
                    translate([-5.4, -5.4, h * 0.50 + 4.2])
                        linear_extrude(height = max(2.0, h * 0.50 - 4.2))
                            polygon([[1.8,0],[8.8,0],[8.8,8.8],[0,8.8],[0,1.8]]);
                    if (h > FLOOR_Z && abs(h * 0.49 - (FLOOR_Z - FLOOR_T)) >= 7.5) {
                        hull() {
                            translate([-5.4, -5.4, FLOOR_Z - FLOOR_T - 3.6])
                                linear_extrude(height = 0.5)
                                    polygon([[1.8,0],[8.6,0],[8.6,8.6],[0,8.6],[0,1.8]]);
                            translate([-7.4, -7.4, FLOOR_Z - FLOOR_T - 0.2])
                                linear_extrude(height = 2.4)
                                    polygon([[2.2,0],[10.7,0],[10.7,10.7],[0,10.7],[0,2.2]]);
                            translate([-5.4, -5.4, FLOOR_Z - FLOOR_T + 4.2])
                                linear_extrude(height = 0.5)
                                    polygon([[1.8,0],[8.6,0],[8.6,8.6],[0,8.6],[0,1.8]]);
                        }
                    }
                }
            }
        }
        if (style != 3) {
            // Cut cleanly from outside the turret outer face inward by ~2.5mm (never buried inside!)
            niche_pos = (style == 1 || style == 2) ? -8.4 : -7.6;
            translate([niche_pos, niche_pos, 13.0])
                rotate([0, 0, -45])
                    translate([0, 2.0, 0])
                        rotate([90, 0, 0])
                            linear_extrude(height = 7.0)
                                gothic_arch_2d(4.4, 30.0, 10.0);
        }
        // Fractured jagged crown bevel (absent on intact buildings RUIN_SEVERITY<=0.12 & intact belfry spires; deep shear at 1.0!)
        if (style != 2 && RUIN_SEVERITY > 0.12) {
            sev = max(0.0, min(1.0, RUIN_SEVERITY));
            bevel_drop = (3.0 + h01(1, seed_off) * 7.0) * (0.4 + 1.45 * sev);
            translate([-10, -10, h - bevel_drop])
                rotate([0, 0, -45 + (h01(3, seed_off) - 0.5) * 30])
                    rotate([32 + 12 * sev, 0, 0])
                        translate([-12, -12, 0])
                            cube([24, 24, 30]);
        }
    }
}

module corner_pier_angled(h, order=0, style=0, seed_off=211) {
    r_base = (order == 2) ? 8.6 : 7.8;
    difference() {
        union() {
            rotate([0, 0, 22.5]) chamfered_cyl_bot(WALL_T - 0.65, h, fn = 8);
            if (style != 3) {
                translate([-2.8, -4.85, 0]) chamfered_cyl_bot(r_base + 1.2, 4.2, fn = 8);
                hull() {
                    translate([-2.8, -4.85, 4.0]) cylinder(r = r_base + 1.2, h = 0.25, $fn = 8);
                    translate([-2.5, -4.33, 6.4]) cylinder(r = r_base, h = 0.5, $fn = 8);
                }
                translate([-2.5, -4.33, BOT_CH]) cylinder(r = r_base, h = h * 0.46 - BOT_CH, $fn = 8);
                hull() {
                    translate([-2.5, -4.33, h * 0.42 - 0.6]) cylinder(r = r_base, h = 0.4, $fn = 8);
                    translate([-2.6, -4.50, h * 0.44]) cylinder(r = r_base + 0.8, h = 2.6, $fn = 8);
                    translate([-1.3, -2.25, h * 0.46 + 4.5]) cylinder(r = 5.8, h = 0.5, $fn = 8);
                }
                shaft_top = (style == 2) ? (h - 14.0) : h;
                translate([-1.3, -2.25, h * 0.46 + 4.5])
                    cylinder(r = 5.8, h = max(2.0, shaft_top - (h * 0.46 + 4.5)), $fn = 8);
                if (style == 2 && h > 90) {
                    hull() {
                        translate([-1.3, -2.25, shaft_top - 1.8]) cylinder(r = 5.8, h = 0.4, $fn = 8);
                        translate([-1.3, -2.25, shaft_top])       cylinder(r = 6.8, h = 2.0, $fn = 8);
                        translate([-1.3, -2.25, h + 6.0])         cylinder(r = 1.6, h = 0.5, $fn = 8);
                    }
                }
                if (h > FLOOR_Z && abs(h * 0.45 - (FLOOR_Z - FLOOR_T)) >= 7.5) {
                    hull() {
                        translate([-1.3, -2.25, FLOOR_Z - FLOOR_T - 3.6]) cylinder(r = 5.8, h = 0.5, $fn = 8);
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
        if (style != 2 && RUIN_SEVERITY > 0.12) {
            sev = max(0.0, min(1.0, RUIN_SEVERITY));
            bevel_drop = (3.0 + h01(2, seed_off) * 7.0) * (0.4 + 1.45 * sev);
            translate([-2.5, -4.33, h - bevel_drop])
                rotate([0, 0, -30 + (h01(5, seed_off) - 0.5) * 30])
                    rotate([32 + 12 * sev, 0, 0])
                        translate([-12, -12, 0])
                            cube([24, 24, 30]);
        }
    }
}

// =================================================================================
// CLUSTERED FUSED MASONRY RUBBLE + SHATTERED COLUMN DRUMS (ZERO DETACHED PIECES)
// =================================================================================

module fused_rubble_clusters(len_x, x_min, seed_off, max_out=8.5, max_h=11.0) {
    sev = max(0.0, min(1.0, RUIN_SEVERITY));
    if (sev > 0.06) {
        step = 26.0;
        n = floor((len_x - x_min - 12) / step);
        for (i = [0 : n]) {
            if (h01(i * 4.9 + 2.1, seed_off + 3) > (0.68 - 0.58 * sev)) {
                cx = x_min + 14 + i * step + (h01(i * 3.1, seed_off) - 0.5) * 8;
                if (cx > x_min + 4 && cx < len_x - 10) {
                    mw = (9.0 + h01(i * 5.3, seed_off + 7) * 11.0) * (0.55 + 0.55 * sev);
                    md = 3.2 + h01(i * 6.7, seed_off + 13) * (max_out - 3.2) * (0.45 + 0.65 * sev);
                    mh = min(min(max_h, 11.0), (3.5 + h01(i * 7.9, seed_off + 19) * 7.2) * (0.40 + 0.72 * sev));

                    // 1.0mm bottom-chamfered talus apron
                    hull() {
                        translate([cx - (mw*0.44 - BOT_CH), -(md*0.84 - BOT_CH), 0])
                            cube([max(2.0, mw*0.88 - 2*BOT_CH), max(1.6, md*0.84 + 1.6 - BOT_CH), 0.1]);
                        translate([cx - mw*0.50, -0.8, BOT_CH]) cube([mw, 2.4, 0.4]);
                        translate([cx - mw*0.32, -0.8, BOT_CH]) cube([mw*0.64, 2.4, max(0.6, mh * 0.72 - BOT_CH)]);
                        translate([cx - mw*0.44, -md*0.84, BOT_CH]) cube([mw*0.88, md*0.84 + 1.6, 0.4]);
                    }

                    // Fallen octagonal column drum grounded with 1.0mm bottom chamfer
                    if (sev > 0.35 && h01(i * 8.7 + 1.1, seed_off + 77) > (0.85 - 0.45 * sev)) {
                        rot_d = (h01(i, seed_off + 83) - 0.5) * 70;
                        hull() {
                            translate([cx, -md * 0.44, 0.05])
                                rotate([0, 0, rot_d])
                                    cube([6.0, 2.6, 0.1], center = true);
                            translate([cx, -md * 0.44, BOT_CH + 0.1])
                                rotate([0, 0, rot_d])
                                    cube([8.0, 4.6, 0.2], center = true);
                            intersection() {
                                translate([cx, -md * 0.44, 2.2])
                                    rotate([0, 82, rot_d])
                                        cylinder(r = 2.8, h = 8.2, center = true, $fn = 8);
                                translate([cx - 12, -14, BOT_CH]) cube([24, 15, mh]);
                            }
                        }
                    }

                    n_b = floor(2 + 5 * sev);
                    for (b = [0 : n_b - 1]) {
                        frac = b / max(1, n_b - 1);
                        bx = cx + (h01(i * 11 + b * 3.7, seed_off + 29) - 0.5) * mw * 0.66;
                        bsx = 3.8 + h01(i * 17 + b * 5.1, seed_off + 43) * 3.8;
                        bsy = 2.8 + h01(i * 19 + b * 6.1, seed_off + 47) * 2.6;
                        bsz = min(mh - 0.4, (1.0 - 0.36 * frac) * (2.8 + h01(i * 23 + b * 7.1, seed_off + 53) * (mh * 0.68)));
                        rot_z = (h01(i * 29 + b * 8.3, seed_off + 59) - 0.5) * 75;
                        // Keeps the rotated boulder within max_out + 2.5 of the wall line, the
                        // reach that LIGHT_OUTWARD_REACH allows for max_out = 6.5.
                        reach_y = abs(bsx / 2 * sin(rot_z)) + abs(bsy / 2 * cos(rot_z));
                        by = max(-(max_out + 2.5) + reach_y,
                                 -1.8 - h01(i * 13 + b * 4.1, seed_off + 37) * (md * (0.20 + 0.38 * frac)));
                        tx = (h01(i * 31 + b * 9.7, seed_off + 61) - 0.5) * 1.2;
                        ty = (h01(i * 37 + b * 11.3, seed_off + 67) - 0.5) * 0.9;
                        hull() {
                            translate([bx, by, 0.05])
                                rotate([0, 0, rot_z])
                                    cube([max(1.2, bsx - 2*BOT_CH), max(1.0, bsy - 2*BOT_CH), 0.1], center = true);
                            translate([bx, by, BOT_CH])
                                rotate([0, 0, rot_z])
                                    cube([bsx, bsy, 0.25], center = true);
                            translate([bx + tx, by + ty, max(1.8, bsz)])
                                rotate([0, 0, rot_z + 8])
                                    cube([bsx * 0.70, bsy * 0.68, 0.5], center = true);
                        }
                    }
                }
            }
        }
    }
}

// Physically CORRELATED bay rubble spills: collapsed/breach bays spill heavy talus heaps
// and cracked octagonal Gothic column drums directly beneath the collapse!
// Grounded with 1.0mm bottom chamfer on every stone & strictly below z=11.4 (ZERO trapped pockets!)
module correlated_bay_rubble(bay_edges, heights, h_ceil, len_x, seed_off, max_out=9.5, max_h=11.5) {
    sev = max(0.0, min(1.0, RUIN_SEVERITY));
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

                // Solidly embedded 1.0mm bottom-chamfered talus apron
                hull() {
                    translate([cx - (mw * 0.44 - BOT_CH), -(md * 0.88 - BOT_CH), 0])
                        cube([max(2.0, mw * 0.88 - 2*BOT_CH), max(1.8, md * 0.88 + 1.8 - BOT_CH), 0.1]);
                    translate([cx - mw * 0.50, -1.0, BOT_CH]) cube([mw, 2.8, 0.4]);
                    translate([cx - mw * 0.34, -1.0, BOT_CH]) cube([mw * 0.68, 2.8, max(0.6, mh * 0.78 - BOT_CH)]);
                    translate([cx - mw * 0.44, -md * 0.88, BOT_CH]) cube([mw * 0.88, md * 0.88 + 1.8, 0.4]);
                }

                // Fallen cracked octagonal column drum bedded solidly into talus (1.0mm bottom chamfer!)
                if (intensity > 0.42) {
                    rot_d = (h01(i * 6.1, seed_off + 83) - 0.5) * 80;
                    hull() {
                        translate([cx, -md * 0.46, 0.05])
                            rotate([0, 0, rot_d])
                                cube([7.0, 3.2, 0.1], center = true);
                        translate([cx, -md * 0.46, BOT_CH + 0.1])
                            rotate([0, 0, rot_d])
                                cube([9.0, 5.2, 0.2], center = true);
                        intersection() {
                            translate([cx, -md * 0.46, 2.8])
                                rotate([0, 82, rot_d])
                                    cylinder(r = 3.2, h = 9.5, center = true, $fn = 8);
                            translate([cx - 12, -14, BOT_CH]) cube([24, 15, mh]);
                        }
                    }
                }

                // Convex Z=0-grounded 1.0mm bottom-chamfered broken stone blocks
                n_blk = floor(3 + 6 * intensity);
                for (b = [0 : n_blk - 1]) {
                    frac = b / max(1, n_blk - 1);
                    bx = cx + (h01(i * 11 + b * 3.7, seed_off + 29) - 0.5) * mw * 0.68;
                    by = -2.2 - h01(i * 13 + b * 4.1, seed_off + 37) * (md * (0.20 + 0.38 * frac));
                    bsx = 4.0 + h01(i * 17 + b * 5.1, seed_off + 43) * 4.0;
                    bsy = 3.0 + h01(i * 19 + b * 6.1, seed_off + 47) * 2.8;
                    bsz = min(mh - 0.5, (1.0 - 0.36 * frac) * (3.2 + h01(i * 23 + b * 7.1, seed_off + 53) * (mh * 0.72)));
                    rot_z = (h01(i * 29 + b * 8.3, seed_off + 59) - 0.5) * 75;
                    tx = (h01(i * 31 + b * 9.7, seed_off + 61) - 0.5) * 1.4;
                    ty = (h01(i * 37 + b * 11.3, seed_off + 67) - 0.5) * 1.0;
                    hull() {
                        translate([bx, by, 0.05])
                            rotate([0, 0, rot_z])
                                cube([max(1.2, bsx - 2*BOT_CH), max(1.0, bsy - 2*BOT_CH), 0.1], center = true);
                        translate([bx, by, BOT_CH])
                            rotate([0, 0, rot_z])
                                cube([bsx, bsy, 0.25], center = true);
                        translate([bx + tx, by + ty, max(1.9, bsz)])
                            rotate([0, 0, rot_z + 8])
                                cube([bsx * 0.70, bsy * 0.68, 0.5], center = true);
                    }
                }
            }
        }
    }
}

// =================================================================================
// SLIDE-IN UPPER DECK BUILDER (1.0mm BOTTOM CHAMFER + FRACTURED SLAB + 3 PATTERNS)
// =================================================================================

function jagged_L_deck_pts(inner_min, d_outer, deck_a, deck_b, chamf, seed_off) =
    let(
        sev = max(0.0, min(1.0, RUIN_SEVERITY)),
        n_a = 7,
        n_b = 7,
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

// Chevron deck inside the 120-deg corner: one strip along each wall, meeting on the
// bisector. The room-side corner is cut back by a short chamfer, and the free ends
// break off in jagged steps that deepen with RUIN_SEVERITY.
function angled_deck_pts(ang, deck_1, deck_2, inner_min, d_outer, seed_off) =
    let(
        sev = max(0.0, min(1.0, RUIN_SEVERITY)),
        // Distance along a wall from the corner to where two offset lines meet.
        miter = (1.0 + cos(ang)) / sin(ang),
        apex_pt = [inner_min * miter, inner_min],
        corner_x = d_outer * miter,
        chamf = 8 + round(h01(13, seed_off) * 8),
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
        end_2 = [
            for (k = [0 : n_e])
            let(
                y = d_outer - (d_outer - inner_min) * (k / n_e),
                raw_j = (k > 0 && k < n_e) ? (-8.0 + h01(k * 4.7 + 9, seed_off + 11) * 9.0) : -0.6,
                jit = (sev <= 0.05) ? 0.0 : raw_j * pow(sev, 0.9)
            )
            _rot_mirror_pt([deck_2 + jit, y], ang)
        ],
        // A shallow crack bites into each room-side edge once the ruin is badly damaged.
        bite_1 = (sev > 0.45) ? (sev - 0.45) * 12.0 * (0.4 + 0.6 * h01(17, seed_off + 31)) : 0.0,
        bite_2 = (sev > 0.45) ? (sev - 0.45) * 12.0 * (0.4 + 0.6 * h01(23, seed_off + 47)) : 0.0,
        mid_1 = (sev > 0.45) ? [[(deck_1 - 8.0 + corner_x + chamf) * 0.5, d_outer - bite_1]] : [],
        mid_2 = (sev > 0.45) ? [_rot_mirror_pt([(deck_2 - 8.0 + corner_x + chamf) * 0.5, d_outer - bite_2], ang)] : []
    )
    concat(
        [apex_pt],
        end_1,
        mid_1,
        [[corner_x + chamf, d_outer], _rot_mirror_pt([corner_x + chamf, d_outer], ang)],
        mid_2,
        end_2
    );

// Snapped steel I-beam lying along +X: embedded `back` mm in the slab, sticking out `out` mm.
// The bottom flange sits on the bed and the top flange flares at 45 deg, so it prints unsupported.
module girder_stub(out = 4.0, back = 7.0) {
    translate([-back, 0, 0])
        rotate([90, 0, 90])
            linear_extrude(height = back + out)
                polygon([
                    [-1.7, 0], [1.7, 0], [1.7, 0.8], [0.6, 0.8], [0.6, 2.4], [1.7, 3.5],
                    [1.7, 4.0], [-1.7, 4.0], [-1.7, 3.5], [-0.6, 2.4], [-0.6, 0.8], [-1.7, 0.8]
                ]);
}

// Flagstone grooves and surface engraving in one wing's frame (the wall runs along +X).
module deck_surface_cuts(seed_off, deck_style, sev) {
    // Offset X vs Y V-grooves by 0.04mm with flat-bottom trapezoid (ZERO crossing knife-edge non-manifold seams!)
    translate([0, 0, FLOOR_T - 0.56]) {
        for (x = [-76.2 : 25.4 : 152.4]) {
            translate([x, -10, 0])
                rotate([0, 0, 90])
                    v_groove_x(165, 0.9, 0.56);
        }
    }
    translate([0, 0, FLOOR_T - 0.52]) {
        for (y = [0 : 25.4 : 152.4]) {
            translate([-85, y, 0])
                v_groove_x(245, 0.9, 0.52);
        }
    }

    if (SURFACE_DETAIL) {
        translate([0, 0, FLOOR_T - 0.34])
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
                                translate([tx + 12.7, ty + 1.4]) square([0.55, 22.6]);
                            } else {
                                translate([tx + 1.4, ty + 12.7]) square([22.6, 0.55]);
                            }
                        }
                        if (sev > 0.10 && h01(ix * 13.7 + iy * 7.3, seed_off + 19) > (0.95 - 0.65 * sev)) {
                            translate([tx + 12.7, ty + 12.7])
                                rotate([0, 0, 30 + h01(ix * 3 + iy, seed_off) * 120])
                                    square([14.0 + 4.0 * sev, 0.5 + 0.25 * sev], center = true);
                        }
                    }
                }
            }
    }
}

// Surface cuts for a deck in a corner of angle wall_angle. Past 90 deg, each wing gets its
// own grid, mitred on the corner bisector with a seam groove.
module deck_surface_cuts_mitred(seed_off, deck_style, sev, wall_angle) {
    if (wall_angle == 90) {
        deck_surface_cuts(seed_off, deck_style, sev);
    } else {
        intersection() {
            deck_surface_cuts(seed_off, deck_style, sev);
            rotate([0, 0, wall_angle / 2]) translate([-300, -300, -1]) cube([600, 300, FLOOR_T + 2]);
        }
        intersection() {
            rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                deck_surface_cuts(seed_off + 7, deck_style, sev);
            rotate([0, 0, wall_angle / 2]) translate([-300, 0, -1]) cube([600, 300, FLOOR_T + 2]);
        }
        translate([0, 0, FLOOR_T - 0.56]) rotate([0, 0, wall_angle / 2]) v_groove_x(300, 0.9, 0.56);
    }
}

module deck_plate_from_pts(pts, seed_off, wall_angle=90, inner_min=7.35, deck_style=0) {
    sev = max(0.0, min(1.0, RUIN_SEVERITY));
    union() {
        difference() {
            // Single watertight slab with exact analytical 1.0mm 45-deg bottom chamfer (ZERO BOSL2, ZERO seams!)
            chamfered_poly_extrude(pts, FLOOR_T, ch = BOT_CH);

            // Battle-damaged peeled flagstone step cut cleanly from outer courtyard top rim (zero internal union seams!)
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

            deck_surface_cuts_mitred(seed_off, deck_style, sev, wall_angle);
        }

        // Exposed-edge stone curb inset 0.15mm from deck outer edge & seated deep into slab (ZERO coplanar side seams!)
        translate([0, 0, FLOOR_T - 1.75])
            if (sev <= 0.12) {
                union() {
                    linear_extrude(height = CURB_H * 0.65 + 1.75)
                        difference() {
                            offset(r = -0.15) polygon(pts);
                            offset(r = -3.15) polygon(pts);
                            translate([-200, -10]) square([450, inner_min + 13.5]);
                            rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                                translate([-200, -10]) square([450, inner_min + 13.5]);
                        }
                    translate([0, 0, CURB_H * 0.65 + 1.65])
                        linear_extrude(height = CURB_H * 0.35 + 0.1)
                            difference() {
                                offset(r = -0.55) polygon(pts);
                                offset(r = -2.75) polygon(pts);
                                translate([-200, -10]) square([450, inner_min + 13.5]);
                                rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                                    translate([-200, -10]) square([450, inner_min + 13.5]);
                            }
                }
            } else {
                n_curb = max(3, round(15 - 11 * sev));
                curb_w = max(14, 34 - 18 * sev);
                intersection() {
                    union() {
                        linear_extrude(height = CURB_H * 0.65 + 1.75)
                            difference() {
                                offset(r = -0.15) polygon(pts);
                                offset(r = -3.15) polygon(pts);
                                translate([-200, -10]) square([450, inner_min + 13.5]);
                                rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                                    translate([-200, -10]) square([450, inner_min + 13.5]);
                            }
                        translate([0, 0, CURB_H * 0.65 + 1.65])
                            linear_extrude(height = CURB_H * 0.35 + 0.1)
                                difference() {
                                    offset(r = -0.55) polygon(pts);
                                    offset(r = -2.75) polygon(pts);
                                    translate([-200, -10]) square([450, inner_min + 13.5]);
                                    rotate([0, 0, wall_angle]) mirror([0, 1, 0])
                                        translate([-200, -10]) square([450, inner_min + 13.5]);
                                }
                    }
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

module v_groove_x(len_x, w, d) {
    rotate([90, 0, 90])
        linear_extrude(height = len_x)
            polygon([[-w/2, d + 0.12], [w/2, d + 0.12], [0.09, 0], [-0.09, 0]]);
}

module jagged_deck_trim_2d(x_end, y_min, y_max, seed_off) {
    sev = max(0.0, min(1.0, RUIN_SEVERITY));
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
        sev = max(0.0, min(1.0, RUIN_SEVERITY)),
        ruin_h = _wing_base_h(t, x, len_x, h_start, h_ceil, min_tail_h, prot_x, prot_h, breach_x, profile_mode),
        d_pier = _dist_to_nearest_pier(x, pier_xs),
        lower_cap = (x <= prot_x) ? max(min_tail_h, prot_h) : min_tail_h,
        upper_cap = (x >= breach_x) ? min(h_ceil, BREACH_MAX_H) : h_ceil,

        // Stage 0 (sev=0.0): mostly intact full-story architecture (crisp level parapet or intact gable + clean dwarf breach wall)
        intact_h = (x < breach_x)
            ? ((profile_mode == 5)
                ? max(h_ceil * 0.78, h_ceil - abs(x - min(prot_x * 0.50, 62.0)) * 0.50)
                : (h_ceil - 2.0))
            : (BREACH_MAX_H - 2.0),

        // Stage 2 (sev=1.0): shattered barely-standing skeletal shell — bays blasted to floor/stump, only jagged pier fangs claw upward!
        pier_r = h01(round(x / 18.0) * 5.7 + 3.1, seed_off + 113),
        shatter_bay = lower_cap + h01(floor(i / 2) * 4.3, seed_off + 77) * 9.0,
        shatter_pier_top = (x < breach_x - 4)
            ? (lower_cap + (h_ceil - lower_cap) * (0.28 + 0.62 * pier_r))
            : min(BREACH_MAX_H, 22.0 + 18.0 * pier_r),
        shatter_h = (d_pier < 7.5)
            ? (shatter_bay + (shatter_pier_top - shatter_bay) * (1.0 - d_pier / 7.5))
            : shatter_bay,

        // Smooth 3-stage severity blend: 0.0 (intact) -> 0.5 (battle-damaged ruin) -> 1.0 (barely standing!)
        base_h = (sev <= 0.5)
            ? (intact_h + (ruin_h - intact_h) * (sev / 0.5))
            : (ruin_h + (shatter_h - ruin_h) * ((sev - 0.5) / 0.5)),

        // Zero fangs/jitter at sev=0.0; dramatic skeletal fangs & deep bay collapses at high severity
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
    let(
        n = max(16, round(len_x / 5.0)),
        dx = len_x / n,
        sev = max(0.0, min(1.0, RUIN_SEVERITY))
    )
    [for (i = [0 : n])
        let(
            x = i * dx,
            t = i / n,
            ruin_h = _linear_base_h(t, h_ceil, macro),
            d_pier = _dist_to_nearest_pier(x, pier_xs),
            upper_cap = (t < 0.13 || t > 0.87) ? min(h_ceil, BREACH_MAX_H) : h_ceil,

            // Stage 0 (sev=0.0): intact grand 2-story cathedral/fortress wall + tidy 44mm end spurs
            intact_h = (t < 0.13 || t > 0.87)
                ? (BREACH_MAX_H - 2.0)
                : ((macro == 0)
                    ? max(h_ceil * 0.72, h_ceil - abs(t - 0.50) * 0.95 * (h_ceil - 44))
                    : (h_ceil - 2.0)),

            // Stage 2 (sev=1.0): skeletal shell — inter-pier bays blown down to 22-36mm rubble, 2-3 pier fangs jutting skyward!
            pier_r = h01(round(x / 20.0) * 6.3 + 1.7, seed_off + 127),
            shatter_bay = 22.0 + h01(floor(i / 2) * 5.1, seed_off + 89) * 14.0,
            shatter_pier_top = (t >= 0.14 && t <= 0.86)
                ? (56.0 + (h_ceil - 62.0) * (0.25 + 0.72 * pier_r))
                : min(BREACH_MAX_H, 24.0 + 16.0 * pier_r),
            shatter_h = (d_pier < 7.5)
                ? (shatter_bay + (shatter_pier_top - shatter_bay) * (1.0 - d_pier / 7.5))
                : shatter_bay,

            base_h = (sev <= 0.5)
                ? (intact_h + (ruin_h - intact_h) * (sev / 0.5))
                : (ruin_h + (shatter_h - ruin_h) * ((sev - 0.5) / 0.5)),

            fang_scale = (sev <= 0.5) ? (sev / 0.5) : (1.0 - (sev - 0.5) * 1.4),
            fang_amp = ((macro == 5) ? (38.0 + 14.0 * sev)
                     : (macro == 0 || macro == 4) ? 2.0
                     : (8.0 + 12.0 * sev)) * max(0, fang_scale),
            spire_boost = (d_pier < 7.5 && base_h > 48)
                ? (1.0 - d_pier / 7.5) * fang_amp
                : 0,
            noise_amp = (macro == 0 || macro == 4) ? (0.28 + 0.55 * max(0, sev - 0.5)) : 1.0,
            coarse_n = (sev <= 0.05) ? 0 : (h01(floor(i / 2) * 3.7 + 1.3, seed_off) - 0.5) * 20.0 * sev * noise_amp,
            fine_n   = (sev <= 0.05) ? 0 : (h01(i * 5.9 + 2.7, seed_off + 31) - 0.5) * 10.0 * sev * noise_amp,
            raw_h = base_h + spire_boost + coarse_n + fine_n,
            snapped = (sev <= 0.05) ? raw_h : round(raw_h / RUIN_STEP_H) * RUIN_STEP_H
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
    let(
        n = max(12, round(len_x / 5.0)),
        dx = len_x / n,
        sev = max(0.0, min(1.0, RUIN_SEVERITY))
    )
    [for (i = [0 : n])
        let(
            x = i * dx,
            t = i / n,
            ruin_h = _barricade_base_h(t, h_peak, macro),
            d_pier = _dist_to_nearest_pier(x, pier_xs),

            // Stage 0 (sev=0.0): intact level defense wall across full length
            intact_h = h_peak - 1.5,

            // Stage 2 (sev=1.0): blasted low rubble line (16-22mm bays, jagged 30-42mm pier teeth)
            pier_r = h01(round(x / 20.0) * 5.1, seed_off + 97),
            shatter_bay = 16.0 + h01(floor(i / 2) * 3.9, seed_off + 71) * 6.0,
            shatter_h = (d_pier < 6.0)
                ? (shatter_bay + ((28.0 + 14.0 * pier_r) - shatter_bay) * (1.0 - d_pier / 6.0))
                : shatter_bay,

            base_h = (sev <= 0.5)
                ? (intact_h + (ruin_h - intact_h) * (sev / 0.5))
                : (ruin_h + (shatter_h - ruin_h) * ((sev - 0.5) / 0.5)),

            spire_boost = (d_pier < 6.0 && base_h > 26 && macro != 4 && sev > 0.10 && sev <= 0.65)
                ? (1.0 - d_pier / 6.0) * 4.5 * min(1.0, sev / 0.5)
                : 0,
            noise_amp = (macro == 4) ? (0.25 + 0.55 * max(0, sev - 0.5)) : 1.0,
            coarse_n = (sev <= 0.05) ? 0 : (h01(floor(i / 2) * 3.7 + 1.3, seed_off) - 0.5) * 10.0 * sev * noise_amp,
            fine_n   = (sev <= 0.05) ? 0 : (h01(i * 5.9 + 2.7, seed_off + 31) - 0.5) * 5.5 * sev * noise_amp,
            raw_h = base_h + spire_boost + coarse_n + fine_n,
            snapped = (sev <= 0.05) ? raw_h : round(raw_h / RUIN_STEP_H) * RUIN_STEP_H
        )
        max(16.0, min(h_peak, snapped))
    ];

// Add castellated fortress battlements (crenellation notches) to a heightfield when crenellated=true!
function _apply_crenellations(heights, seed_off) =
    [for (i = [0 : len(heights) - 1])
        (i == 0 || i == len(heights) - 1) ? heights[i] :
        (heights[i] > 32 && (i % 3 == 1) && (RUIN_SEVERITY <= 0.12 || h01(i * 5.1, seed_off + 201) > 0.15))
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
    let(sev = max(0.0, min(1.0, RUIN_SEVERITY)))
    (sev <= 0.08) ? heights :
    [for (i = [0 : len(heights) - 1])
        let(
            h0 = heights[i],
            drop = (i == 0) ? 0 :
                (h01(i * 7.1 + 1.9, seed_off) > (0.62 - 0.24 * sev)
                    ? round(h01(i * 4.3, seed_off + 17) * amp * (1.35 * sev) / 1.5) * 1.5
                    : 0),
            // Keep deck-bearing spans strictly above 38-deg deck locking pocket roof (z<=88.1)!
            safe_floor = (h0 >= FLOOR_Z + 8.0) ? (FLOOR_Z + 7.4) : 14.0
        )
        max(safe_floor, h0 - drop)
    ];

module ruin_mask_2d(heights, len_x, extend_left=true) {
    n = len(heights) - 1;
    dx = len_x / n;
    top_pts = _jagged_poly_pts(heights, dx);
    left_base = extend_left
        ? [[-22, -2], [-22, heights[0]]]
        : [[BOT_CH, 0], [0, BOT_CH], [0, heights[0]]];
    right_base = [[len_x, heights[n]], [len_x, BOT_CH], [len_x - BOT_CH, 0]];
    pts = concat(left_base, top_pts, right_base);
    polygon(points = pts);
}

module spalled_ruin_mask_3d(heights, len_x, seed_off, extend_left=true, spall_amp=3.2, crenellated=false) {
    h_eff = crenellated ? _apply_crenellations(heights, seed_off) : heights;
    h_ext = _spall_heights(h_eff, seed_off + 11, amp = spall_amp);
    h_int = _spall_heights(h_eff, seed_off + 37, amp = spall_amp * 0.85);

    union() {
        translate([0.04, 2.2, 0])
            rotate([90, 0, 0])
                linear_extrude(height = 27.2)
                    ruin_mask_2d(h_ext, len_x, extend_left = extend_left);
        translate([0, WALL_T - 2.0, 0])
            rotate([90, 0, 0])
                linear_extrude(height = WALL_T - 4.0 + 0.4)
                    ruin_mask_2d(h_eff, len_x, extend_left = extend_left);
        translate([-0.04, WALL_T + 28, 0])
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

// The 8" x 11.5" polygon from the Terrain Area Footprints PDF, traced with its rubble bumps
// left off: 2" tall at the narrow end, sloping to a 1" flat top above the 8" tall end.
WEDGE_NARROW_H = 50.8;
WEDGE_TOP_FLAT = 25.4;

function footprint_height_at(shape, x) =
    let(d = footprint_dims(shape))
    (shape == "angled_poly")
        ? min(d[1], WEDGE_NARROW_H + (d[1] - WEDGE_NARROW_H) * x / (d[0] - WEDGE_TOP_FLAT))
        : d[1];

module footprint_2d(shape) {
    d = footprint_dims(shape);
    if (shape == "angled_poly") {
        polygon([
            [0, 0],
            [d[0], 0],
            [d[0], d[1]],
            [d[0] - WEDGE_TOP_FLAT, d[1]],
            [0, WEDGE_NARROW_H]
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

// The top tab is sheared to follow a sloped top edge so it stays centred in the 12mm frame band.
module dovetail_tabs_2d(mid_x, h, include_mid=false, top_slope=0) {
    top_y = h - 6.0 * sqrt(1 + top_slope * top_slope);
    ys = include_mid ? [6.0, h / 2] : [6.0];
    for (cy = ys) {
        translate([mid_x, cy])
            polygon([[-1, -2.5], [7, -4.2], [7, 4.2], [-1, 2.5]]);
    }
    translate([mid_x, top_y])
        multmatrix([[1, 0, 0, 0], [top_slope, 1, 0, 0], [0, 0, 1, 0]])
            polygon([[-1, -2.5], [7, -4.2], [7, 4.2], [-1, 2.5]]);
}

module build_footprint_template(shape) {
    d = footprint_dims(shape);
    mid_x = d[0] / 2;
    mid_h = footprint_height_at(shape, mid_x);
    top_slope = footprint_height_at(shape, mid_x + 1) - mid_h;
    use_mid_tab = (TEMPLATE_STYLE == "solid" && mid_h > 80);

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
                dovetail_tabs_2d(mid_x, mid_h, use_mid_tab, top_slope);
            }
        translate([12, 0, 0])
            linear_extrude(height = TEMPLATE_THICKNESS)
                difference() {
                    intersection() {
                        template_2d(shape);
                        translate([mid_x, -1]) square([d[0] - mid_x + 2, d[1] + 2]);
                    }
                    offset(r = 0.25) dovetail_tabs_2d(mid_x, mid_h, use_mid_tab, top_slope);
                }
    }
}
