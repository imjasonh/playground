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
    // Heavy spiked/chamfered Chaos cornice trim with full-depth 41-deg underside bevel (ZERO flat overhang!)
    if (h_ceil > FLOOR_Z && h_min > cornice_z + 12.0) {
        d_out = 2.8;
        pts = double_sided
            ? [[0,-3.2],[WALL_T,-3.2],[WALL_T+d_out,0],[WALL_T+d_out,2.2],[WALL_T+1.0,6.6],[0,6.6],[-1.0,6.6],[-d_out,2.2],[-d_out,0]]
            : [[0,-3.2],[WALL_T*0.4,-3.2],[WALL_T*0.4,6.6],[-1.0,6.6],[-d_out,2.2],[-d_out,0]];
        translate([wx - (bw_bay + 1.2)/2, 0, cornice_z + 2.8])
            rotate([90, 0, 90]) linear_extrude(height = bw_bay + 1.2) polygon(pts);
        // Raised 8-pointed Chaos Star medallion mounted on 42-deg chamfered octagonal plaque (ZERO flat underside!)
        translate([wx, 0.8, cornice_z + 3.2]) rotate([90, 0, 0]) rotate([0, 0, 22.5])
            cylinder(r1 = 6.2, r2 = 4.4, h = 2.2, $fn = 8);
        translate([wx, 1.4, cornice_z + 3.2]) rotate([90, 0, 0]) linear_extrude(height = 2.4)
            chaos_eight_star_2d(r_out = 4.6, r_in = 1.9);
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
            // Open barbed Chaos arch with stout 3.2mm spine + 45-deg X-braces!
            difference() {
                translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    chaos_chevron_arch_2d(inner_w * 0.88, ah);
                translate([wx - 1.6, -2.0, sill_z - 1.0]) cube([3.2, WALL_T + 4.0, ah + 2.0]);
                translate([wx, WALL_T/2, sill_z + ah * 0.48]) rotate([0, 45, 0])
                    cube([inner_w * 0.65, WALL_T - 2.2, 2.8], center = true);
                translate([wx, WALL_T/2, sill_z + ah * 0.48]) rotate([0, -45, 0])
                    cube([inner_w * 0.65, WALL_T - 2.2, 2.8], center = true);
            }
        } else {
            translate([wx - inner_w * 0.42, -3.0, sill_z]) cube([inner_w * 0.84, WALL_T + 6.0, h_ceil + 10.0]);
        }
    }
}

module chaos_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off=42) {
    // Low blunted Chaos iron barricades at breach bases (1mm bottom chamfer!)
    if (is_br && h_min > 20) {
        for (sx = [-inner_w * 0.24, 0, inner_w * 0.24]) {
            translate([wx + sx, -2.2, 0]) prismoid([2.6, 2.6], [4.6, 4.6], h = 1.05, anchor = BOTTOM);
            translate([wx + sx, -2.2, 1.0]) prismoid([4.6, 4.6], [2.4, 2.4], h = 9.5, anchor = BOTTOM);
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

// Harsh heavy-beveled Chaos fortress buttress (1mm bottom chamfer + matched hull collar + blunted horn!)
module chaos_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    w0 = compact ? 10.4 : 13.6;
    d0 = compact ? 7.8  : 11.0;
    w1 = w0 - 2.6; d1 = d0 - 3.0;
    union() {
        translate([0, -(d0 - 1.8)/2, 0]) cuboid([w0 + 2.2, d0 + 2.8, 6.5], chamfer = 1.0, edges = [BOTTOM, TOP, "Z"], anchor = BOTTOM);
        translate([0, -(d0 - 1.8)/2, 1.0]) cuboid([w0, d0 + 1.8, min(max_h, 52.0) - 1.0], chamfer = 2.0, edges = "Z", anchor = BOTTOM);
        if (max_h > 52) {
            hull() {
                translate([0, -(d0 - 1.8)/2, 47.4]) cuboid([w0, d0 + 1.8, 0.4], chamfer = 2.0, edges = "Z", anchor = BOTTOM);
                translate([0, -(d0 - 1.8)/2, 49.6]) cuboid([w0 + 1.6, d0 + 2.6, 0.6], chamfer = 2.0, edges = "Z", anchor = BOTTOM);
            }
            hull() {
                translate([0, -(d0 - 1.8)/2, 49.8]) cuboid([w0 + 1.6, d0 + 2.6, 0.6], chamfer = 2.0, edges = "Z", anchor = BOTTOM);
                translate([0, -(d1 - 1.8)/2, 54.0]) cuboid([w1, d1 + 1.8, 0.6], chamfer = 1.6, edges = "Z", anchor = BOTTOM);
            }
            // Blunted trophy spike rising from shoulder step (>=2.4mm wide tip!)
            if (!compact && max_h > 64) {
                translate([0, -(d0 - 1.0), 53.0]) prismoid([4.8, 4.4], [2.4, 2.4], h = 11.0, anchor = BOTTOM);
            }
            translate([0, -(d1 - 1.8)/2, 53.6]) cuboid([w1, d1 + 1.8, max_h - 53.6], chamfer = 1.6, edges = "Z", anchor = BOTTOM);
        }
    }
}

module chaos_corner_pier(h, angle_deg=90, style_idx=0, seed_off=42) {
    sev = sev_clamped();
    difference() {
        union() {
            if (angle_deg == 90) {
                translate([WALL_T/2 - 2.2, WALL_T/2 - 2.2, 0]) cuboid([WALL_T + 3.2, WALL_T + 3.2, h], chamfer = 1.0, edges = [BOTTOM, "Z"], anchor = BOTTOM);
                if (style_idx != 3) {
                    translate([-3.8, -3.8, 0]) cuboid([13.6, 13.6, h * 0.52], chamfer = 1.0, edges = [BOTTOM, "Z"], anchor = BOTTOM);
                    translate([-2.4, -2.4, h * 0.50]) cuboid([10.0, 10.0, max(4.0, h * 0.50)], chamfer = 1.8, edges = "Z", anchor = BOTTOM);
                    // Blunted corner chaos spire pinnacle (>=2.4mm flat tip!)
                    if (h > 85) {
                        translate([-4.0, -4.0, h - 2.0]) prismoid([8.6, 8.6], [2.6, 2.6], h = 14.0, anchor = BOTTOM);
                    }
                }
            } else {
                rotate([0, 0, 22.5]) {
                    cylinder(r1 = WALL_T - 1.65, r2 = WALL_T - 0.65, h = 1.05, $fn = 8);
                    translate([0, 0, 1.0]) cylinder(r = WALL_T - 0.65, h = h - 1.0, $fn = 8);
                }
                if (style_idx != 3) {
                    translate([-2.6, -4.5, 0]) cylinder(r1 = 8.0, r2 = 9.0, h = 1.05, $fn = 8);
                    translate([-2.6, -4.5, 1.0]) cylinder(r1 = 9.0, r2 = 7.4, h = h * 0.52 - 1.0, $fn = 8);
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
