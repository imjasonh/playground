// =================================================================================
// LAYER 3: STACKABLE FACTION & ENVIRONMENT OVERLAYS (overlays.scad)
// Independent 0.0-1.0 sliders: TYRANID_INFESTATION, JUNGLE_OVERGROWTH,
// CHAOS_CORRUPTION, ORK_LOOTING — strictly exterior-only, breach-clamped (<=46mm),
// Z=0-grounded, support-free (<=45 deg), and zero floating islands!
// =================================================================================

// Applied INSIDE the roofline intersection mask (so exterior wall overlays trim cleanly!)
module apply_wall_overlays_masked(len_x, bay_edges, heights, breach_x, double_sided=false, seed_off=801) {
    if (TYRANID_INFESTATION > 0.05) {
        overlay_tyranid_wall(len_x, bay_edges, heights, TYRANID_INFESTATION, seed_off + 11);
        if (double_sided) {
            translate([0, WALL_T, 0]) mirror([0, 1, 0])
                overlay_tyranid_wall(len_x, bay_edges, heights, TYRANID_INFESTATION * 0.75, seed_off + 19);
        }
    }
    if (JUNGLE_OVERGROWTH > 0.05) {
        overlay_jungle_wall(len_x, bay_edges, heights, JUNGLE_OVERGROWTH, seed_off + 31);
        if (double_sided) {
            translate([0, WALL_T, 0]) mirror([0, 1, 0])
                overlay_jungle_wall(len_x, bay_edges, heights, JUNGLE_OVERGROWTH * 0.75, seed_off + 37);
        }
    }
    if (CHAOS_CORRUPTION > 0.05) {
        overlay_chaos_wall(len_x, bay_edges, heights, CHAOS_CORRUPTION, seed_off + 53);
    }
    if (ORK_LOOTING > 0.05) {
        overlay_ork_wall(len_x, bay_edges, heights, breach_x, ORK_LOOTING, seed_off + 71);
    }
}

// Applied AFTER the roofline intersection mask (strictly on tall intact piers, NEVER violating BREACH_MAX_H!)
module apply_roofline_overlays(len_x, bay_edges, heights, breach_x, seed_off=851) {
    if (CHAOS_CORRUPTION > 0.15) {
        overlay_chaos_roof_spikes(len_x, bay_edges, heights, breach_x, CHAOS_CORRUPTION, seed_off);
    }
}

// Exterior corner-pier accents (Tyranid spore chimney / Jungle root grip / Chaos star)
module apply_corner_overlays(h_corner, angle_deg=90, seed_off=701) {
    if (TYRANID_INFESTATION > 0.15) {
        ty_s = min(1.0, TYRANID_INFESTATION);
        // Ribbed Tyranid spore chimney fused against exterior corner foot (Z=0 grounded!)
        translate([-7.5, -7.5, 0])
            overlay_tyranid_chimney(min(h_corner * 0.45, 22.0 + 20.0 * ty_s), r0 = 4.2 + 1.8 * ty_s);
    }
    if (JUNGLE_OVERGROWTH > 0.15) {
        jg_s = min(1.0, JUNGLE_OVERGROWTH);
        // Gnarled root buttress clasping corner foot (clipped cleanly to Z>=0)
        intersection() {
            translate([-5.5, -5.5, 0]) rotate([0, 0, -45]) {
                for (a = [-28, 0, 28]) {
                    rotate([0, 0, a]) {
                        p = bezpath_curve([[0, 2.0, 18.0 * jg_s + 8.0], [0, -2.5, 10.0 * jg_s + 4.0], [0, -6.0, 3.0], [0, -9.5 * jg_s - 2.0, -1.0]], splinesteps = 8);
                        path_sweep(circle(r = 1.6 + 0.7 * jg_s, $fn = 8), p);
                    }
                }
            }
            translate([-24, -24, 0]) cube([36, 36, 48]);
        }
    }
}

// ---------------------------------------------------------------------------------
// 1. TYRANID INFESTATION: BOSL2 metaballs() creep mounds, chitin chimneys & tendrils
// ---------------------------------------------------------------------------------
module overlay_tyranid_wall(len_x, bay_edges, heights, intensity, seed_off) {
    inten = min(1.0, max(0.0, intensity));
    vox = is_final() ? 1.55 : 2.4;
    n_sites = max(1, min(3, floor(1 + 2.2 * inten)));

    for (k = [0 : n_sites - 1]) {
        cx = 22.0 + (len_x - 44.0) * ((k + 0.5) / n_sites) + (h01(k * 7.1, seed_off) - 0.5) * 14.0;
        h_loc = height_at_x(heights, len_x, cx);
        if (cx > 16 && cx < len_x - 16 && h_loc > 20) {
            // 1) Localized BOSL2 metaballs() biomass creep mound seated flat on Z=0 & tightly fused (ZERO detached voxel specks!)
            rm = 4.2 + 2.2 * inten;
            intersection() {
                union() {
                    // Solid grounding core with 1mm bottom chamfer (zero detached micro-droplets!)
                    translate([cx, -1.6, 0]) cuboid([16.0 + 6.0 * inten, 7.6, 4.8], chamfer = 1.0, edges = [BOTTOM, TOP, "Z"], anchor = BOTTOM);
                    translate([cx, -1.8, 2.8])
                        metaballs([
                            move([0, 1.8, 0.3]),                  mb_sphere(rm * 1.12),
                            move([-rm * 0.88, 0.9, -0.3]),        mb_sphere(rm * 0.90),
                            move([ rm * 0.88, 0.8, -0.3]),        mb_sphere(rm * 0.88),
                            move([0, -0.6, -0.5]),                mb_capsule(h = rm * 1.3, r = rm * 0.62),
                            move([0, 1.6, rm * 0.48]),            mb_sphere(rm * 0.74)
                        ], bounding_box = [[-13, -9, -3.5], [13, 6, 12.5]], voxel_size = vox, isovalue = 1.0);
                }
                translate([cx - 15, -10.5, 0]) cube([30, 13.0, min(18.5, h_loc - 3.0)]);
            }

            // 2) Ribbed chitin spore chimney rising cleanly out of biomass mound
            if (inten > 0.35 && h_loc > 28) {
                ch_h = min(h_loc - 8.0, 14.0 + 16.0 * inten);
                translate([cx + (k % 2 == 0 ? 4.2 : -4.2), -3.2, 0])
                    overlay_tyranid_chimney(ch_h, r0 = 3.2 + 1.2 * inten);
            }

            // 3) Creeping BOSL2 bezier path_sweep() tendril fused solidly into exterior wall (back always deep inside wall!)
            if (h_loc > 34) {
                th = min(h_loc - 10.0, 26.0 + 38.0 * inten);
                sw = (k % 2 == 0 ? 1 : -1) * (3.6 + 3.2 * inten);
                p = bezpath_curve([
                    [cx,            1.0, 1.0],
                    [cx + sw * 0.5, 0.8, th * 0.35],
                    [cx - sw * 0.4, 0.8, th * 0.72],
                    [cx + sw * 0.2, 1.2, th]
                ], splinesteps = is_final() ? 10 : 6);
                intersection() {
                    path_sweep(circle(r = 1.9 + 0.5 * inten, $fn = 8), p, scale = [1.0, 0.95]);
                    translate([cx - 18, -6.0, 0.8]) cube([36, 8.6, h_loc - 6.8]);
                }
            }
        }
    }
}

module overlay_tyranid_chimney(h, r0=4.0) {
    // Self-supporting 45-deg ribbed chitin stack with 1mm bottom chamfer!
    union() {
        cylinder(r1 = max(1.2, r0 - 1.0), r2 = r0, h = 1.05, $fn = 8);
        translate([0, 0, 1.0]) cylinder(r1 = r0, r2 = r0 * 0.58, h = max(2.0, h - 1.0), $fn = 8);
        for (rz = [4.0 : 5.5 : h - 4.0]) {
            frac = rz / h;
            rr = r0 * (1.0 - 0.42 * frac);
            translate([0, 0, rz]) {
                cylinder(r1 = rr, r2 = rr + 1.1, h = 1.4, $fn = 8);
                translate([0, 0, 1.4]) cylinder(r1 = rr + 1.1, r2 = rr * 0.92, h = 1.4, $fn = 8);
            }
        }
    }
}

// ---------------------------------------------------------------------------------
// 2. JUNGLE OVERGROWTH: Gnarled bezier roots, >=45 deg climbing vines & moss mounds
// ---------------------------------------------------------------------------------
module overlay_jungle_wall(len_x, bay_edges, heights, intensity, seed_off) {
    inten = min(1.0, max(0.0, intensity));
    n_vines = max(2, floor(2 + 4.5 * inten));

    for (i = [0 : n_vines - 1]) {
        vx = 18.0 + (len_x - 36.0) * ((i + 0.5) / n_vines) + (h01(i * 6.3, seed_off) - 0.5) * 10.0;
        h_loc = height_at_x(heights, len_x, vx);
        if (vx > 14 && vx < len_x - 14 && h_loc > 22) {
            // 1) Climbing gnarled vine fused solidly into exterior wall face (strictly ascending >=45 deg!)
            vh = min(h_loc - 8.0, 22.0 + 62.0 * inten * (0.55 + 0.45 * h01(i * 4.1, seed_off + 9)));
            dir = (i % 2 == 0) ? 1 : -1;
            amp = min(6.5, vh * 0.16);
            p = bezpath_curve([
                [vx,            1.0, 1.0],
                [vx + dir*amp,  0.0, vh * 0.34],
                [vx - dir*amp,  0.1, vh * 0.68],
                [vx + dir*2.0,  1.2, vh]
            ], splinesteps = is_final() ? 10 : 6);
            intersection() {
                path_sweep(circle(r = 1.5 + 0.6 * inten, $fn = 8), p, scale = [1.0, 0.72]);
                translate([vx - 16, -6.0, 0.8]) cube([32, 8.2, h_loc - 5.8]);
            }

            // 2) Spreading ground roots gripping exterior plinth (clipped cleanly to Z>=0!)
            intersection() {
                for (r_ang = [-35, 0, 35]) {
                    rp = bezpath_curve([
                        [vx, 1.2, 6.0 + 4.0 * inten],
                        [vx + sin(r_ang)*2.5, -1.8, 3.8],
                        [vx + sin(r_ang)*5.0, -4.5, 1.5],
                        [vx + sin(r_ang)*7.5, -7.2 * inten - 1.5, -0.8]
                    ], splinesteps = 6);
                    path_sweep(circle(r = 1.45 + 0.5 * inten, $fn = 7), rp, scale = [1.0, 0.70]);
                }
                translate([vx - 14, -10.5, 0]) cube([28, 12.5, 16.0]);
            }

            // 3) Terraced organic moss cushion mounds at plinth base (1mm bottom chamfer!)
            if (inten > 0.30) {
                mw = 10.0 + 8.0 * inten;
                md = 4.0 + 3.2 * inten;
                mh = 3.2 + 2.8 * inten;
                translate([vx, -md * 0.35, 0])
                    prismoid([mw - 2.0, md + 0.6], [mw, md + 2.6], h = 1.05, anchor = BOTTOM);
                translate([vx, -md * 0.35, 1.0])
                    prismoid([mw, md + 2.6], [mw * 0.68, md * 0.65 + 2.0], h = max(1.2, mh - 1.0), anchor = BOTTOM);
                if (is_final()) {
                    for (m = [-1, 0, 1]) {
                        mx = vx + m * (mw * 0.24);
                        my = -md * (0.35 + 0.22 * abs(m));
                        mr = 2.0 + 1.4 * inten;
                        translate([mx, my, 0]) cylinder(r1 = max(0.8, mr * 1.15 - 1.0), r2 = mr * 1.15, h = 1.05, $fn = 8);
                        translate([mx, my, 1.0]) cylinder(r1 = mr * 1.15, r2 = mr * 0.72, h = max(1.0, mh * (0.78 + 0.22 * (1 - abs(m))) - 1.0), $fn = 8);
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------
// 3. CHAOS CORRUPTION: Heavy beveled trim, 8-pointed star plaques & blunted spikes
// ---------------------------------------------------------------------------------
module chaos_eight_star_2d(r_out=6.5, r_in=2.4) {
    union() {
        for (a = [0 : 45 : 315]) {
            rotate([0, 0, a]) polygon([[0, -r_in * 0.6], [r_out, -0.7], [r_out, 0.7], [0, r_in * 0.6]]);
        }
        circle(r = r_in * 1.15, $fn = 8);
    }
}

module overlay_chaos_wall(len_x, bay_edges, heights, intensity, seed_off) {
    inten = min(1.0, max(0.0, intensity));
    n_bays = len(bay_edges) - 1;
    for (i = [0 : n_bays - 1]) {
        wx = (bay_edges[i] + bay_edges[i + 1]) / 2.0;
        h_loc = height_at_x(heights, len_x, wx);
        // Raised 8-pointed Chaos Star medallion mounted on oversized beveled octagonal plaque (zero slivers & zero overhang!)
        if (h_loc > 76 && h01(i * 9.3, seed_off) < (0.35 + 0.65 * inten)) {
            translate([wx, 1.6, 67.5]) rotate([90, 0, 0]) rotate([0, 0, 22.5])
                cylinder(r1 = 6.8 + 1.4 * inten, r2 = 5.4 + 1.2 * inten, h = 3.2, $fn = 8);
            translate([wx, 1.6, 67.5]) rotate([90, 0, 0]) linear_extrude(height = 3.8)
                chaos_eight_star_2d(r_out = 4.6 + 1.1 * inten, r_in = 2.0);
        }
        // Heavy chamfered desecration armor chevron near base plinth (1mm bottom chamfer!)
        if (inten > 0.35 && h_loc > 20) {
            translate([wx, -1.2, 0]) prismoid([10.0 + 4.0 * inten, 4.2], [12.0 + 4.0 * inten, 6.2], h = 1.05, anchor = BOTTOM);
            translate([wx, -1.2, 1.0]) prismoid([12.0 + 4.0 * inten, 6.2], [7.0, 3.8], h = 6.5 + 3.0 * inten, anchor = BOTTOM);
        }
    }
}

module overlay_chaos_roof_spikes(len_x, bay_edges, heights, breach_x, intensity, seed_off) {
    inten = min(1.0, max(0.0, intensity));
    // Blunted trophy/icon spikes (>=2.4mm flat tip!) strictly atop tall solid piers (>54mm, never on <=2" breach zones!)
    for (px = bay_edges) {
        if (px > 10 && px < len_x - 10 && (breach_x <= 0 || px < breach_x - 6)) {
            hp = height_at_x(heights, len_x, px);
            if (hp > 54.0 && h01(px * 3.1, seed_off) < (0.30 + 0.70 * inten)) {
                sh = 9.0 + 7.0 * inten;
                // Anchor 3.5mm deep into pier crown so spalling NEVER detaches a spike!
                translate([px, WALL_T * 0.5, hp - 3.5])
                    prismoid([5.4, 5.4], [2.4, 2.4], h = sh + 3.5, anchor = BOTTOM);
            }
        }
    }
}

// ---------------------------------------------------------------------------------
// 4. ORK LOOTING: Crooked bolted scrap plates, wave_ribs lean-tos & sawtooth "dag" trim
// ---------------------------------------------------------------------------------
module overlay_ork_wall(len_x, bay_edges, heights, breach_x, intensity, seed_off) {
    inten = min(1.0, max(0.0, intensity));
    n_bays = len(bay_edges) - 1;

    for (i = [0 : n_bays - 1]) {
        wx = (bay_edges[i] + bay_edges[i + 1]) / 2.0;
        bw = bay_edges[i + 1] - bay_edges[i];
        h_loc = height_at_x(heights, len_x, wx);
        in_breach = (breach_x > 0 && wx >= breach_x - 6);
        max_z = in_breach ? min(h_loc - 4.0, BREACH_MAX_H - 3.0) : (h_loc - 6.0);

        if (h01(i * 11.7, seed_off) < (0.35 + 0.65 * inten) && max_z > 16.0) {
            // 1) Corrugated scrap lean-to plate seated flat on Z=0 at exterior wall base!
            pw = min(bw * 0.72, 16.0 + 10.0 * inten);
            ph = min(max_z - 2.0, 12.0 + 10.0 * inten);
            if (is_final()) {
                intersection() {
                    translate([wx, -1.2, ph / 2]) rotate([90, 0, 0])
                        textured_tile("wave_ribs", [pw, ph, 3.2], tex_size = [5.0, 10.0], tex_depth = 0.70, anchor = CENTER);
                    translate([wx - pw/2, -4.5, 0]) cube([pw, 6.4, ph]);
                }
            } else {
                translate([wx, -0.8, 0]) cuboid([pw, 3.8, ph], chamfer = 0.6, edges = [TOP, "Z"], anchor = BOTTOM);
            }

            // 2) Crooked bolted scrap armor patch higher on exterior wall with 41-deg chamfered underside (ZERO overhang!)
            if (max_z > 38.0 && inten > 0.25) {
                pz = min(max_z - 10.0, 22.0 + h01(i * 5.3, seed_off + 7) * 26.0);
                sw = min(bw * 0.66, 15.0 + 8.0 * inten);
                sh = 9.0 + 5.0 * inten;
                tilt = (h01(i * 8.1, seed_off + 13) - 0.5) * 12.0;
                translate([wx, 0, pz]) rotate([0, tilt, 0]) {
                    translate([-sw/2, 0, -sh/2]) rotate([90, 0, 90]) linear_extrude(height = sw)
                        polygon([[1.6, -2.0], [-1.7, 0.8], [-1.7, sh], [1.6, sh + 1.2]]);
                    // Proud 45-deg tapered corner bolt rivets embedded into plate front face (zero floating heads!)
                    for (rx = [-sw*0.36, sw*0.36], rz = [-sh*0.26, sh*0.26]) {
                        translate([rx, -1.2, rz]) rotate([90, 0, 0]) cylinder(r1 = 1.2, r2 = 0.5, h = 1.1, $fn = 6);
                    }
                }
            }

            // 3) Sawtooth Ork "dag" zigzag trim crowning the solid corrugated lean-to plate (zero floating teeth!)
            if (inten > 0.45 && ph > 10.0) {
                n_teeth = max(3, floor(pw / 6.5));
                tw = pw / n_teeth;
                for (t = [0 : n_teeth - 1]) {
                    tx = (wx - pw / 2) + (t + 0.5) * tw;
                    translate([tx, 1.0, ph - 1.45]) rotate([90, 0, 0]) linear_extrude(height = 3.8)
                        polygon([[-tw * 0.46, 0], [tw * 0.46, 0], [0, 4.6]]);
                }
            }
        }
    }
}
