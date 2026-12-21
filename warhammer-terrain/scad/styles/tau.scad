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
