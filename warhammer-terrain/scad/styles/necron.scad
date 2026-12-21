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
    // Stepped angular monolith string-course band with full-depth 41-deg underside bevel (ZERO flat overhang!)
    if (h_ceil > FLOOR_Z && h_min > cornice_z + 12.0) {
        d_out = 2.4;
        pts = double_sided
            ? [[0,-2.8],[WALL_T,-2.8],[WALL_T+d_out,0],[WALL_T+d_out,2.2],[WALL_T+0.8,6.2],[0,6.2],[-0.8,6.2],[-d_out,2.2],[-d_out,0]]
            : [[0,-2.8],[WALL_T*0.4,-2.8],[WALL_T*0.4,6.2],[-0.8,6.2],[-d_out,2.2],[-d_out,0]];
        translate([wx - (bw_bay + 1.2)/2, 0, cornice_z + 2.5])
            rotate([90, 0, 90]) linear_extrude(height = bw_bay + 1.2) polygon(pts);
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
            // Open diamond-obelisk Tomb portal with stout 3.2mm triarch spine + 42-deg chevron brace!
            difference() {
                translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    necron_obelisk_port_2d(inner_w * 0.80, port_h);
                translate([wx - 1.6, -2.0, sill_z - 1.0]) cube([3.2, WALL_T + 4.0, port_h + 2.0]);
                translate([wx, WALL_T/2, sill_z + port_h * 0.50]) rotate([90, 0, 0])
                    cylinder(r = 3.4, h = WALL_T + 2.0, center = true, $fn = 8);
                // 42-deg Triarch chevron transom brace (zero slender column!)
                translate([wx, WALL_T + 2.0, sill_z + port_h * 0.50]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 4.0)
                    polygon([[-inner_w * 0.44, -5.0], [0, 0], [inner_w * 0.44, -5.0], [inner_w * 0.44, -1.8], [0, 3.2], [-inner_w * 0.44, -1.8]]);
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
    core_sill_x(wx, uw + 4.0, sill_z - 1.5, both_sides = true);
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

// 60-deg/45-deg tapered blackstone Tomb Pylon buttress with 1mm bottom chamfer & recessed glowing slit!
module necron_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    w0 = compact ? 9.8 : 13.4;
    d0 = compact ? 7.4 : 11.2;
    w1 = w0 * 0.74; d1 = d0 * 0.72;
    difference() {
        union() {
            translate([0, -(d0 - 2.1)/2, 0])
                prismoid([w0 - 0.4, d0 + 0.5], [w0 + 1.6, d0 + 2.5], h = 1.05, anchor = BOTTOM);
            translate([0, -(d0 - 2.1)/2, 1.0])
                prismoid([w0 + 1.6, d0 + 2.5], [w1 + 0.4, d1 + 2.3], shift = [0, (d0 - d1)/2], h = min(max_h, 58.0) - 1.0, anchor = BOTTOM);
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
                translate([WALL_T/2 - 2.2, WALL_T/2 - 2.2, 0]) cuboid([WALL_T + 3.2, WALL_T + 3.2, h], chamfer = 1.0, edges = BOTTOM, anchor = BOTTOM);
                if (style_idx != 3) {
                    // Stepped Necron Monolith Obelisk Corner with 1mm bottom chamfer!
                    translate([-3.6, -3.6, 0]) prismoid([12.4, 12.4], [14.4, 14.4], h = 1.05, anchor = BOTTOM);
                    translate([-3.6, -3.6, 1.0]) prismoid([14.4, 14.4], [10.6, 10.6], h = h * 0.54 - 1.0, anchor = BOTTOM);
                    translate([-2.4, -2.4, h * 0.52]) prismoid([10.6, 10.6], [6.6, 6.6], h = max(4.0, h * 0.48), anchor = BOTTOM);
                }
            } else {
                rotate([0, 0, 22.5]) {
                    cylinder(r1 = WALL_T - 1.65, r2 = WALL_T - 0.65, h = 1.05, $fn = 4);
                    translate([0, 0, 1.0]) cylinder(r = WALL_T - 0.65, h = h - 1.0, $fn = 4);
                }
                if (style_idx != 3) {
                    translate([-2.6, -4.5, 0]) cylinder(r1 = 8.4, r2 = 9.4, h = 1.05, $fn = 4);
                    translate([-2.6, -4.5, 1.0]) cylinder(r1 = 9.4, r2 = 6.8, h = h * 0.52 - 1.0, $fn = 4);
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
