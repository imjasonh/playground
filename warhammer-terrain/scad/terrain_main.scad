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
include <core_11e.scad>
include <styles/gothic.scad>
include <styles/tau.scad>
include <styles/admech.scad>
include <styles/necron.scad>
include <styles/ork.scad>
include <styles/chaos.scad>
include <styles/aeldari.scad>
include <overlays.scad>

// --- BUILD SELECTED PIECE ---
build_piece_11e();
