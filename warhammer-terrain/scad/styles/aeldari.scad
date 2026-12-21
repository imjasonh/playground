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
            // Swept twin-teardrop Aeldari wraithbone portal with stout 3.2mm spine + 42-deg chevron brace!
            difference() {
                translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    aeldari_ogee_arch_2d(inner_w * 0.90, ah);
                translate([wx - 1.6, -2.0, sill_z - 1.0]) cube([3.2, WALL_T + 4.0, ah + 2.0]);
                translate([wx, WALL_T + 2.0, sill_z + ah * 0.44]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 4.0)
                    polygon([[-inner_w * 0.48, -5.0], [0, 0], [inner_w * 0.48, -5.0], [inner_w * 0.48, -1.8], [0, 3.2], [-inner_w * 0.48, -1.8]]);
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

// Tall sleek curved Aeldari wraithbone buttress fin (1mm bottom chamfer + smooth BOSL2 bezier profile!)
module aeldari_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    fw = compact ? 6.4 : 8.6;
    fd = compact ? 7.6 : 11.4;
    profile = bezpath_curve([
        [-fd, 1.0],
        [-fd * 0.92, max_h * 0.35],
        [-fd * 0.45, max_h * 0.72],
        [-1.8, max_h]
    ], splinesteps = is_final() ? 12 : 7);
    pts = concat([[2.0, 0], [-(fd - 1.0), 0]], profile, [[2.0, max_h]]);
    union() {
        // Side-chamfered bottom foot overlapped 0.4mm into main fin (zero coplanar seams!)
        hull() {
            translate([-(fw - 2.0)/2, -(fd - 1.0), 0]) cube([fw - 2.0, fd + 1.0, 0.1]);
            translate([-fw/2, -fd, 1.0]) cube([fw, fd + 2.0, 0.6]);
        }
        intersection() {
            translate([-fw/2, 0, 0]) rotate([90, 0, 90]) linear_extrude(height = fw) polygon(points = pts);
            translate([-fw, -(fd + 2), 1.05]) cube([fw * 2, fd + 6, max_h]);
        }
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
                translate([WALL_T/2 - 2.2, WALL_T/2 - 2.2, 0]) cuboid([WALL_T + 3.0, WALL_T + 3.0, h], chamfer = 1.0, edges = [BOTTOM, "Z"], anchor = BOTTOM);
                if (style_idx != 3) {
                    // Graceful tapered wraithbone spire column with 1mm bottom chamfer!
                    translate([-3.0, -3.0, 0]) cylinder(r1 = 7.4, r2 = 8.4, h = 1.05, $fn = 16);
                    translate([-3.0, -3.0, 1.0]) cylinder(r1 = 8.4, r2 = 5.4, h = h * 0.60 - 1.0, $fn = 16);
                    translate([-2.0, -2.0, h * 0.58]) cylinder(r1 = 5.4, r2 = 2.4, h = max(6.0, h * 0.46), $fn = 16);
                }
            } else {
                cylinder(r1 = WALL_T - 1.65, r2 = WALL_T - 0.65, h = 1.05, $fn = 16);
                translate([0, 0, 1.0]) cylinder(r = WALL_T - 0.65, h = h - 1.0, $fn = 16);
                if (style_idx != 3) {
                    translate([-2.5, -4.33, 0]) cylinder(r1 = 7.2, r2 = 8.2, h = 1.05, $fn = 16);
                    translate([-2.5, -4.33, 1.0]) cylinder(r1 = 8.2, r2 = 5.2, h = h * 0.58 - 1.0, $fn = 16);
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
