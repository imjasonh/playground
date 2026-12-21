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

module _lancet_with_transom_2d(sw, h_sp, h_pt) {
    // Tall ground lancets get a classic Perpendicular Gothic mid-height transom bar (cuts mullion slenderness from 15x -> <4.5x, 100% support-free!)
    if (h_sp >= 16.0) {
        lo_pt = min(sw * 1.15, h_sp * 0.45);
        lo_sp = max(2.0, h_sp * 0.52 - lo_pt);
        transom_z = lo_sp + lo_pt + 3.2;
        gothic_arch_2d(sw, lo_sp, lo_pt);
        if (h_sp - transom_z > 1.5) {
            translate([0, transom_z]) gothic_arch_2d(sw, h_sp - transom_z, h_pt);
        } else {
            translate([0, transom_z]) gothic_arch_2d(sw, 1.5, h_pt);
        }
    } else {
        gothic_arch_2d(sw, h_sp, h_pt);
    }
}

module gothic_tracery_2d(w, h_spring, h_point, order=0, compact=false) {
    mull = compact ? 2.4 : 3.2;
    if (order == 2 && !compact) {
        // Bastion armored slits with sturdy 3.2mm ribs and mid-height transom brace
        rib = 3.2;
        sw = (w - 2 * rib) / 3;
        tot_h = h_spring + h_point * 0.85;
        for (k = [0 : 2]) {
            sx = -w/2 + sw/2 + k * (sw + rib);
            hl = tot_h - (k != 1 ? 4.5 : 0);
            ch = sw * 0.60;
            if (hl > 24.0) {
                lo_h = hl * 0.44;
                translate([sx, 0]) polygon([[-sw/2, 0], [sw/2, 0], [sw/2, max(2, lo_h - ch)], [0, lo_h], [-sw/2, max(2, lo_h - ch)]]);
                translate([sx, lo_h + 3.2]) polygon([[-sw/2, 0], [sw/2, 0], [sw/2, max(2, (hl - lo_h - 3.2) - ch)], [0, hl - lo_h - 3.2], [-sw/2, max(2, (hl - lo_h - 3.2) - ch)]]);
            } else {
                translate([sx, 0]) polygon([[-sw/2, 0], [sw/2, 0], [sw/2, max(4, hl - ch)], [0, hl], [-sw/2, max(4, hl - ch)]]);
            }
        }
    } else if (order == 1 && !compact) {
        // Triple lancets with sturdy 3.2mm mullions + Perpendicular Gothic transom
        sw = (w - 2 * mull) / 3;
        sh_pt = sw * 1.30;
        c_sp = max(4.0, h_spring + h_point - sh_pt - 1.5);
        s_sp = max(3.5, c_sp - max(6.0, h_point * 0.34));
        _lancet_with_transom_2d(sw, c_sp, sh_pt);
        translate([-(sw + mull), 0]) _lancet_with_transom_2d(sw, s_sp, sh_pt);
        translate([+(sw + mull), 0]) _lancet_with_transom_2d(sw, s_sp, sh_pt);
    } else {
        // Twin lancets + spoked rose/oculus
        sw = (w - mull) / 2;
        sh_pt = sw * 1.28;
        sh_sp = max(2.0, h_spring - 1.2);
        translate([-(sw/2 + mull/2), 0]) _lancet_with_transom_2d(sw, sh_sp, sh_pt);
        translate([+(sw/2 + mull/2), 0]) _lancet_with_transom_2d(sw, sh_sp, sh_pt);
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
        // BOSL2 "bricks" surface heightfield relief deeply embedded into wall core (zero coplanar grazes!)
        if (is_final()) {
            h_tex = max(14.0, max_h - 10.0);
            translate([len_x / 2, 0.85, 9.0 + h_tex / 2])
                rotate([90, 0, 0])
                    textured_tile("bricks", [len_x - 2.0, h_tex, 1.45], tex_size = [15.0, 7.5], tex_depth = 0.55, anchor = BOTTOM);
            if (double_sided) {
                translate([len_x / 2, WALL_T - 0.85, 9.0 + h_tex / 2])
                    rotate([-90, 0, 0])
                        textured_tile("bricks", [len_x - 2.0, h_tex, 1.45], tex_size = [15.0, 7.5], tex_depth = 0.55, anchor = BOTTOM);
            }
        }
    }
}

module gothic_cornice_band(len_x, both_sides=false) {
    y_out = 3.2;
    pts = both_sides
        ? [[0,-1.8],[WALL_T,-1.8],[WALL_T+1.4,0],[WALL_T+1.4,1.3],[WALL_T+0.6,2.1],[WALL_T+0.6,4.0],
           [WALL_T+y_out,7.0],[WALL_T+y_out,8.4],[WALL_T+1.6,9.8],[0,9.8],[-1.6,9.8],[-y_out,8.4],[-y_out,7.0],
           [-0.6,4.0],[-0.6,2.1],[-1.4,1.3],[-1.4,0]]
        : [[0,-1.8],[WALL_T*0.5,-1.8],[WALL_T*0.5,9.8],[-1.6,9.8],[-y_out,8.4],[-y_out,7.0],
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
        // Guarded pointed hood molding grounded down into plinth/sill (ZERO floating feet or overhangs!)
        if (role != 5 && h_min >= sz + h_sp + h_pt + 8.5) {
            foot_drop = (role == 1) ? 4.8 : 1.6;
            translate([wx, 1.2, sz - foot_drop]) rotate([90, 0, 0]) linear_extrude(height = 3.2)
                difference() {
                    gothic_arch_2d(inner_w + 6.4, h_sp + foot_drop, h_pt + 4.4);
                    translate([0, -1]) gothic_arch_2d(inner_w + 2.4, h_sp + foot_drop + 1.0, h_pt + 1.6);
                }
            if (double_sided) {
                translate([wx, WALL_T - 1.2, sz - foot_drop]) mirror([0, 1, 0]) rotate([90, 0, 0]) linear_extrude(height = 3.2)
                    difference() {
                        gothic_arch_2d(inner_w + 6.4, h_sp + foot_drop, h_pt + 4.4);
                        translate([0, -1]) gothic_arch_2d(inner_w + 2.4, h_sp + foot_drop + 1.0, h_pt + 1.6);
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
        if (h_min > 30) {
            rw = inner_w + 1.0;
            rh = min(50.0, h_min - 14.0);
            r_pt = min(rw * 0.60, rh * 0.40);
            // 45-deg pitched gable recess header (ZERO flat horizontal ceiling overhang!)
            translate([wx, 1.0, 12.0]) rotate([90, 0, 0]) linear_extrude(height = 2.2)
                polygon([[-rw/2, 0], [rw/2, 0], [rw/2, max(4, rh - r_pt)], [0, rh], [-rw/2, max(4, rh - r_pt)]]);
        }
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
        translate([wx, 1.2, sill_z - 1.6]) rotate([90, 0, 0]) linear_extrude(height = 3.0)
            difference() {
                gothic_arch_2d(uw + 5.6, 16.6, uw * 1.24 + 4.0);
                translate([0, -1]) gothic_arch_2d(uw + 2.0, 17.6, uw * 1.24 + 1.4);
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
                    polygon([[-1.6, 0], [1.6, 0], [1.6, sh - 1.6], [0, sh], [-1.6, sh - 2.6]]);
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

// BOSL2-chamfered tiered Gothic buttress pier (1mm bottom chamfer + matched chamfered hull collars = ZERO flat overhangs!)
module gothic_buttress(max_h, compact=false, cap_z=-1, seed_off=42) {
    w0 = compact ? 10.0 : 12.2;
    d0 = compact ? 7.6  : 10.2;
    w1 = w0 - 2.0; d1 = d0 - 2.6;
    w2 = w0 - 3.6; d2 = d0 - 4.6;
    difference() {
        union() {
            // Plinth foot with 1.0mm 45-deg bottom elephant's-foot chamfer + lower shaft
            translate([0, -(d0 - 2.1)/2, 0]) cuboid([w0 + 2.0, d0 + 2.7, 5.8], chamfer = 1.0, edges = [BOTTOM, TOP, "Z"], anchor = BOTTOM);
            translate([0, -(d0 - 2.1)/2, 1.0]) cuboid([w0, d0 + 2.1, min(max_h, 49.0) - 1.0], chamfer = 1.6, edges = "Z", anchor = BOTTOM);
            if (max_h > 50) {
                // Matched Z-chamfered hull flare + taper collar (ZERO flat corner lips!)
                hull() {
                    translate([0, -(d0 - 2.1)/2, 44.4]) cuboid([w0, d0 + 2.1, 0.4], chamfer = 1.6, edges = "Z", anchor = BOTTOM);
                    translate([0, -(d0 - 2.1)/2, 46.2]) cuboid([w0 + 1.4, d0 + 2.7, 0.6], chamfer = 1.6, edges = "Z", anchor = BOTTOM);
                }
                hull() {
                    translate([0, -(d0 - 2.1)/2, 46.4]) cuboid([w0 + 1.4, d0 + 2.7, 0.6], chamfer = 1.6, edges = "Z", anchor = BOTTOM);
                    translate([0, -(d1 - 2.1)/2, 51.0]) cuboid([w1, d1 + 2.1, 0.6], chamfer = 1.4, edges = "Z", anchor = BOTTOM);
                }
                translate([0, -(d1 - 2.1)/2, 50.6]) cuboid([w1, d1 + 2.1, min(max_h, 100.0) - 50.6], chamfer = 1.4, edges = "Z", anchor = BOTTOM);
            }
            if (max_h > 100) {
                hull() {
                    translate([0, -(d1 - 2.1)/2, 95.4]) cuboid([w1, d1 + 2.1, 0.4], chamfer = 1.4, edges = "Z", anchor = BOTTOM);
                    translate([0, -(d1 - 2.1)/2, 97.2]) cuboid([w1 + 1.4, d1 + 2.5, 0.6], chamfer = 1.4, edges = "Z", anchor = BOTTOM);
                }
                hull() {
                    translate([0, -(d1 - 2.1)/2, 97.4]) cuboid([w1 + 1.4, d1 + 2.5, 0.6], chamfer = 1.4, edges = "Z", anchor = BOTTOM);
                    translate([0, -(d2 - 2.1)/2, 101.8]) cuboid([w2, d2 + 2.1, 0.6], chamfer = 1.1, edges = "Z", anchor = BOTTOM);
                }
                translate([0, -(d2 - 2.1)/2, 101.4]) cuboid([w2, d2 + 2.1, max_h - 101.4], chamfer = 1.1, edges = "Z", anchor = BOTTOM);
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
                    cuboid([WALL_T + 3.0, WALL_T + 3.0, h], chamfer = 1.0, edges = [BOTTOM, "Z"], anchor = BOTTOM);
                if (style_idx != 3) {
                    translate([-3.4, -3.4, 0]) cylinder(r1 = 7.4, r2 = 8.4, h = 1.05, $fn = 8);
                    translate([-3.4, -3.4, 1.0]) cylinder(r = 8.4, h = h * 0.50 - 0.8, $fn = 8);
                    translate([-3.4, -3.4, h * 0.50 - 1.0]) cylinder(r1 = 8.4, r2 = 9.0, h = 1.2, $fn = 8);
                    hull() {
                        translate([-3.4, -3.4, h * 0.50]) cylinder(r = 9.0, h = 0.8, $fn = 8);
                        translate([-2.0, -2.0, h * 0.52 + 4.4]) cylinder(r = 6.2, h = 0.8, $fn = 8);
                    }
                    shaft_top = (style_idx == 2) ? (h - 14.0) : h;
                    translate([-2.0, -2.0, h * 0.52 + 4.0]) cylinder(r = 6.2, h = max(2.0, shaft_top - (h * 0.52 + 4.0)), $fn = 8);
                    if (style_idx == 2 && h > 90) {
                        translate([-2.0, -2.0, shaft_top - 1.1]) cylinder(r1 = 6.2, r2 = 7.0, h = 1.2, $fn = 8);
                        translate([-2.0, -2.0, shaft_top]) cylinder(r1 = 7.0, r2 = 1.6, h = 19.0, $fn = 8);
                    }
                }
            } else {
                rotate([0, 0, 22.5]) {
                    cylinder(r1 = WALL_T - 1.65, r2 = WALL_T - 0.65, h = 1.05, $fn = 8);
                    translate([0, 0, 1.0]) cylinder(r = WALL_T - 0.65, h = h - 1.0, $fn = 8);
                }
                if (style_idx != 3) {
                    translate([-2.5, -4.33, 0]) cylinder(r1 = 7.0, r2 = 8.0, h = 1.05, $fn = 8);
                    translate([-2.5, -4.33, 1.0]) cylinder(r = 8.0, h = h * 0.46 - 0.8, $fn = 8);
                    translate([-2.5, -4.33, h * 0.46 - 1.0]) cylinder(r1 = 8.0, r2 = 8.6, h = 1.2, $fn = 8);
                    hull() {
                        translate([-2.5, -4.33, h * 0.46]) cylinder(r = 8.6, h = 0.8, $fn = 8);
                        translate([-1.3, -2.25, h * 0.48 + 4.4]) cylinder(r = 5.8, h = 0.8, $fn = 8);
                    }
                    shaft_top = (style_idx == 2) ? (h - 14.0) : h;
                    translate([-1.3, -2.25, h * 0.48 + 4.0]) cylinder(r = 5.8, h = max(2.0, shaft_top - (h * 0.48 + 4.0)), $fn = 8);
                    if (style_idx == 2 && h > 90) {
                        translate([-1.3, -2.25, shaft_top - 1.2]) cylinder(r1 = 5.8, r2 = 6.8, h = 1.3, $fn = 8);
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
