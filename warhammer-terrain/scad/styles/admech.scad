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
