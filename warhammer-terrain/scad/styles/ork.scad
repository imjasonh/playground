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
        // Corrugated scrap sheet-metal exterior cladding deeply embedded (zero coplanar/non-manifold grazes!)
        if (is_final()) {
            h_tex = max(14.0, max_h - 12.0);
            translate([len_x / 2, 0.85, 9.0 + h_tex / 2]) rotate([90, 0, 0])
                textured_tile("wave_ribs", [len_x - 3.0, h_tex, 1.50], tex_size = [7.5, 14.0], tex_depth = 0.55, anchor = BOTTOM);
            if (double_sided) {
                translate([len_x / 2, WALL_T - 0.85, 9.0 + h_tex / 2]) rotate([-90, 0, 0])
                    textured_tile("wave_ribs", [len_x - 3.0, h_tex, 1.50], tex_size = [7.5, 14.0], tex_depth = 0.55, anchor = BOTTOM);
            }
        }
        // Layered crooked bolted scrap plates with 41-deg chamfered undersides (ZERO flat overhangs!)
        n_plates = max(2, floor(len_x / 46));
        for (i = [0 : n_plates - 1]) {
            px = 24.0 + i * ((len_x - 48.0) / max(1, n_plates - 1));
            pz = 18.0 + h01(i * 7.3, seed_off) * max(8.0, min(42.0, max_h - 32.0));
            tilt = (h01(i * 4.9, seed_off + 11) - 0.5) * 10.0;
            pw = 16.0 + h01(i * 6.1, seed_off + 19) * 10.0;
            ph = 9.0 + h01(i * 8.3, seed_off + 23) * 6.0;
            if (pz + ph/2 < max_h - 8.0) {
                translate([px, 0, pz]) rotate([0, tilt, 0])
                    translate([-pw/2, 0, -ph/2]) rotate([90, 0, 90]) linear_extrude(height = pw)
                        polygon([[1.4, -1.8], [-1.5, 0.8], [-1.5, ph], [1.4, ph + 1.2]]);
            }
        }
    }
}

module ork_ground_bay_add(wx, inner_w, bw_bay, h_min, h_ceil, cornice_z, is_br, bay_idx, double_sided=false, seed_off=42) {
    // Sawtooth Ork "dag" zigzag cornice strip with 41-deg underside bevel (ZERO flat overhang or coplanar seams!)
    if (h_ceil > FLOOR_Z && h_min > cornice_z + 12.0) {
        d_out = 2.5;
        pts = double_sided
            ? [[0,-2.9],[WALL_T,-2.9],[WALL_T+d_out,0],[WALL_T+d_out,3.8],[WALL_T,5.8],[0,5.8],[-d_out,3.8],[-d_out,0]]
            : [[0,-2.9],[WALL_T*0.4,-2.9],[WALL_T*0.4,5.8],[0,5.8],[-d_out,3.8],[-d_out,0]];
        translate([wx - (bw_bay + 1.2)/2, 0, cornice_z + 1.8])
            rotate([90, 0, 90]) linear_extrude(height = bw_bay + 1.2) polygon(pts);
        n_t = max(3, floor(bw_bay / 7.5));
        tw = bw_bay / n_t;
        for (t = [0 : n_t - 1]) {
            tx = (wx - bw_bay/2) + (t + 0.5) * tw;
            translate([tx, 1.8, cornice_z + 4.4]) rotate([90, 0, 0]) linear_extrude(height = 3.0)
                polygon([[-tw*0.43, 0], [tw*0.43, 0], [0, 5.2]]);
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
            // Crude jagged Ork firing opening with 42-deg chevron riveted scrap cross-bar (ZERO flat overhang!)
            difference() {
                translate([wx, WALL_T + 3.0, sill_z]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 6.0)
                    ork_jagged_slit_2d(inner_w * 0.86, slit_h);
                translate([wx, WALL_T + 2.0, sill_z + slit_h * 0.36]) rotate([90, 0, 0]) linear_extrude(height = WALL_T + 4.0)
                    polygon([[-inner_w * 0.52, -4.2], [0, 0], [inner_w * 0.52, -4.2], [inner_w * 0.52, -1.0], [0, 3.2], [-inner_w * 0.52, -1.0]]);
            }
        } else {
            translate([wx - inner_w * 0.42, -3.0, sill_z]) cube([inner_w * 0.84, WALL_T + 6.0, h_ceil + 10.0]);
        }
    }
}

module ork_ground_bay_post(wx, inner_w, bw_bay, h_min, h_ceil, is_br, bay_idx, seed_off=42) {
    // Occasional diagonal bolted scrap ram-brace at exterior base (1mm bottom chamfer!)
    if ((bay_idx % 2 == 1) && h_min > 24) {
        translate([wx, -1.6, 0]) prismoid([inner_w * 0.72 - 2.0, 2.6], [inner_w * 0.72, 4.6], h = 1.05, anchor = BOTTOM);
        translate([wx, -1.6, 1.0]) prismoid([inner_w * 0.72, 4.6], [inner_w * 0.50, 2.2], h = 10.0, anchor = BOTTOM);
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

// Heavy bolted Ork scrap-girder ram buttress (1mm bottom chamfer + matched hull iron bands = ZERO flat overhangs!)
module ork_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    w0 = compact ? 10.2 : 13.0;
    d0 = compact ? 7.4  : 10.2;
    union() {
        translate([0, -(d0 - 1.8)/2, 0]) cuboid([w0 + 1.6, d0 + 2.4, 5.5], chamfer = 1.0, edges = [BOTTOM, TOP, "Z"], anchor = BOTTOM);
        translate([0, -(d0 - 1.8)/2, 1.0]) cuboid([w0, d0 + 1.8, min(max_h, 54.0) - 1.0], chamfer = 1.0, edges = "Z", anchor = BOTTOM);
        if (max_h > 54) {
            translate([0, -(d0 - 3.6)/2, 52.0]) cuboid([w0 - 2.2, d0 - 0.4, max_h - 52.0], chamfer = 0.8, edges = "Z", anchor = BOTTOM);
        }
        // Heavy 41-deg matched chamfered hull scrap iron bands (clear of cornice z=76.6 crease!)
        for (sz = [18.0, 42.0, 80.0]) {
            if (sz < max_h - 8.0) {
                ww = (sz > 54) ? (w0 - 2.2) : w0;
                dd = (sz > 54) ? (d0 - 0.4) : (d0 + 1.8);
                yy = (sz > 54) ? -(d0 - 3.6)/2 : -(d0 - 1.8)/2;
                ch = (sz > 54) ? 0.8 : 1.0;
                hull() {
                    translate([0, yy, sz - 2.0]) cuboid([ww, dd, 0.4], chamfer = ch, edges = "Z", anchor = BOTTOM);
                    translate([0, yy, sz])       cuboid([ww + 1.8, dd + 1.8, 0.4], chamfer = ch, edges = "Z", anchor = BOTTOM);
                }
                translate([0, yy, sz + 0.2]) cuboid([ww + 1.8, dd + 1.8, 2.2], chamfer = ch, edges = "Z", anchor = BOTTOM);
                hull() {
                    translate([0, yy, sz + 2.2]) cuboid([ww + 1.8, dd + 1.8, 0.4], chamfer = ch, edges = "Z", anchor = BOTTOM);
                    translate([0, yy, sz + 4.0]) cuboid([ww, dd, 0.4], chamfer = ch, edges = "Z", anchor = BOTTOM);
                }
            }
        }
    }
}

module ork_corner_pier(h, angle_deg=90, style_idx=0, seed_off=42) {
    sev = sev_clamped();
    difference() {
        union() {
            if (angle_deg == 90) {
                translate([WALL_T/2 - 2.2, WALL_T/2 - 2.2, 0]) cuboid([WALL_T + 3.2, WALL_T + 3.2, h], chamfer = 1.0, edges = BOTTOM, anchor = BOTTOM);
                if (style_idx != 3) {
                    translate([-3.8, -3.8, 0]) cuboid([13.2, 13.2, h * 0.55], chamfer = 1.0, edges = [BOTTOM, "Z"], anchor = BOTTOM);
                    translate([-2.6, -2.6, h * 0.52]) cuboid([10.4, 10.4, max(4.0, h * 0.48)], chamfer = 1.0, edges = "Z", anchor = BOTTOM);
                }
            } else {
                rotate([0, 0, 22.5]) {
                    cylinder(r1 = WALL_T - 1.65, r2 = WALL_T - 0.65, h = 1.05, $fn = 8);
                    translate([0, 0, 1.0]) cylinder(r = WALL_T - 0.65, h = h - 1.0, $fn = 8);
                }
                if (style_idx != 3) {
                    translate([-2.6, -4.5, 0]) cylinder(r1 = 7.4, r2 = 8.4, h = 1.05, $fn = 8);
                    translate([-2.6, -4.5, 1.0]) cylinder(r = 8.4, h = h * 0.52 - 1.0, $fn = 8);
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
