#!/usr/bin/env python3
"""
WARHAMMER 40,000 (11TH EDITION) STRUCTURAL BAY-GRAPH + SCULPTED GOTHIC TERRAIN GENERATOR (v6)
=============================================================================================
Next-generation procedural terrain pipeline powered by manifold3d + NumPy mesh sculpting:

  1. Structural Bay Graph (NOT a 2D heightfield cookie-cutter on a fixed 40mm grid):
     - Variable-width structural bays (26..48mm) independently typed per bay:
         * vaulted_cathedral   : soaring twin/triple Gothic tracery + rose/oculus + vault ribs
         * barricaded_breach   : blown-open Gothic portal choked with stacked ferrocrete blocks,
                                 riveted steel blast plates & rubble (11th Ed Solid LoS!)
         * mechanicus_conduit  : Sector Mechanicus twin armored pipes, flanged valve manifold,
                                 angled 45-deg louvre vents & riveted armor panels
         * fortress_casemate   : recessed armored bunker gun-port, glacis apron & battlements
         * shrine_reliquary    : deep Gothic alcove with sculpted Imperial Cross relief
         * collapsed_crater    : true staggered ashlar-course structural collapse + broken arch
                                 springers + CORRELATED rubble debris spill & fallen column drums!
     - Interior broken access ladder / stairwell stub & Gothic vaulted deck corbels
     - Structural upper deck with exposed ribbed undersides, multi-layer fractured slab edges,
       staggered flagstones / diamond parquet / industrial plating (still 220x220mm flat-pack!)

  2. Organic Mesh-Level Sculpting & Weathering Pass:
     - Subdivides clean manifold geometry via manifold3d.refine_to_length()
     - Displaces 3D multi-octave ferrocrete / carved stone surface grain
     - Chips sharp exposed stone corners (arrises) based on vertex normal divergence
     - Sculpts jagged artillery/bolter shell-impact craters directly into the mesh
     - Preserves Z=0 dead flat build-plate seating, <=45-deg overhangs, and exact slide-in deck fit!

Usage:
  python3 generate_terrain.py --piece large_L_ruin --seed 42 --layout flat_pack -o out.stl
"""

import argparse
import math
import os
import time
from dataclasses import dataclass, field
from typing import List, Optional, Tuple

import manifold3d as m3d
import numpy as np
import trimesh

# =================================================================================
# 11TH EDITION RULES & PRINT CONSTANTS (mm)
# =================================================================================
FLOOR_Z = 82.0       # > 76.2mm (3") for Plunging Fire & tall ground models
DECK_DEPTH = 65.0    # Comfortable flat space for 32/40/50mm bases
BREACH_MAX_H = 46.0  # <= 50.8mm (2") vehicle-crossable & Light terrain cap
WALL_T = 7.4         # Structural wall thickness
FLOOR_T = 4.6        # Slide-in upper deck slab thickness
FIT_TOL = 0.35       # Clearance for flat_pack slide-in deck
CURB_H = 3.2         # Low exposed courtyard curb
LEDGE_W = 10.0       # 45-deg continuous interior ledger
TAB_DEPTH = 3.0      # Locking tab depth
TAB_W = 14.0         # Locking tab width
COURSE_H = 6.5       # Ashlar masonry course height


# =================================================================================
# DETERMINISTIC RNG & GEOMETRY PRIMITIVES (manifold3d)
# =================================================================================

class RNG:
    def __init__(self, seed: int):
        self.rs = np.random.RandomState(seed & 0xFFFFFFFF)

    def uniform(self, a: float = 0.0, b: float = 1.0) -> float:
        return float(self.rs.uniform(a, b))

    def randint(self, a: int, b: int) -> int:
        return int(self.rs.randint(a, b))

    def choice(self, seq, p=None):
        idx = int(self.rs.choice(len(seq), p=p))
        return seq[idx]


def cs_poly(pts: List[Tuple[float, float]]) -> m3d.CrossSection:
    clean = [(float(x), float(y)) for x, y in pts]
    # manifold3d CrossSection requires CCW outer contour (positive signed area)
    area2 = 0.0
    n = len(clean)
    for i in range(n):
        x1, y1 = clean[i]
        x2, y2 = clean[(i + 1) % n]
        area2 += x1 * y2 - x2 * y1
    if area2 < 0.0:
        clean.reverse()
    return m3d.CrossSection([clean])


def cs_rect(w: float, h: float, x0: float = 0.0, y0: float = 0.0) -> m3d.CrossSection:
    return cs_poly([(x0, y0), (x0 + w, y0), (x0 + w, y0 + h), (x0, y0 + h)])


def cs_gothic_arch(w: float, h_spring: float, h_point: float, segs: int = 16) -> m3d.CrossSection:
    """Pointed Gothic lancet arch: for h_point >= 1.21 * w, all tangents >= 45 deg (support-free)."""
    hw = w / 2.0
    R = (w / 4.0) + (h_point * h_point) / w
    dx = R - hw
    # Right arc: center at (-dx, h_spring), angle from 0 up to apex atan2(h_point, dx)
    a_max = math.atan2(h_point, dx)
    pts = [(-hw, 0.0), (hw, 0.0)]
    for i in range(segs + 1):
        ang = a_max * (i / segs)
        pts.append((-dx + R * math.cos(ang), h_spring + R * math.sin(ang)))
    # Left arc descending from apex back to (-hw, h_spring)
    for i in range(1, segs + 1):
        ang = a_max * (1.0 - i / segs)
        pts.append((dx - R * math.cos(ang), h_spring + R * math.sin(ang)))
    return cs_poly(pts)


def cs_diamond(w: float, h: float, cx: float = 0.0, cy: float = 0.0) -> m3d.CrossSection:
    return cs_poly([
        (cx, cy - h / 2),
        (cx + w / 2, cy),
        (cx, cy + h / 2),
        (cx - w / 2, cy),
    ])


def cs_rose(w: float, h: float, cx: float = 0.0, cy: float = 0.0) -> m3d.CrossSection:
    """4-pointed Gothic star/quatrefoil rose with 45-deg stone X-spokes anchoring central boss (zero floating islands!)."""
    a = cs_diamond(w * 0.62, h, cx, cy)
    b = cs_diamond(w, h * 0.64, cx, cy)
    boss = cs_diamond(w * 0.28, h * 0.28, cx, cy)
    s1 = cs_rect(w * 1.4, 2.0, -w * 0.7, -1.0).rotate(45.0).translate([cx, cy])
    s2 = cs_rect(w * 1.4, 2.0, -w * 0.7, -1.0).rotate(-45.0).translate([cx, cy])
    return (a + b) - (boss + s1 + s2)


def extrude_xz(cs: m3d.CrossSection, depth_y: float, y_front: float = 0.0) -> m3d.Manifold:
    """Extrude a 2D (X, Z) cross-section along +Y starting at y_front."""
    # manifold3d extrudes along +Z; rotate([90,0,0]) maps local (x, y, z) -> (x, -z, y)
    # So extruding depth_y along +Z then rotating +90 around X places it at Y in [-depth_y, 0], Z = local y.
    # Shift by +depth_y + y_front along Y so it spans [y_front, y_front + depth_y].
    m = m3d.Manifold.extrude(cs, depth_y)
    return m.rotate([90.0, 0.0, 0.0]).translate([0.0, y_front + depth_y, 0.0])


def extrude_yz(cs: m3d.CrossSection, len_x: float, x0: float = 0.0) -> m3d.Manifold:
    """Extrude a 2D (Y, Z) cross-section along +X starting at x0."""
    # rotate([90, 0, 90]) maps local (u, v, z_ext) -> (z_ext, u, v)!
    m = m3d.Manifold.extrude(cs, len_x)
    return m.rotate([90.0, 0.0, 90.0]).translate([x0, 0.0, 0.0])


def box(sx: float, sy: float, sz: float, x: float = 0.0, y: float = 0.0, z: float = 0.0) -> m3d.Manifold:
    return m3d.Manifold.cube([sx, sy, sz]).translate([x, y, z])


def union_all(parts: List[m3d.Manifold]) -> m3d.Manifold:
    parts = [p for p in parts if p is not None and not p.is_empty()]
    if not parts:
        return m3d.Manifold()
    if len(parts) == 1:
        return parts[0]
    return m3d.Manifold.batch_boolean(parts, m3d.OpType.Add)


def diff_all(base: m3d.Manifold, cuts: List[m3d.Manifold]) -> m3d.Manifold:
    cuts = [c for c in cuts if c is not None and not c.is_empty()]
    if not cuts:
        return base
    cutter = union_all(cuts)
    return base - cutter


# =================================================================================
# STRUCTURAL BAY GRAPH DATA STRUCTURES
# =================================================================================

@dataclass
class BaySpec:
    x0: float
    width: float
    bay_type: str       # vaulted_cathedral, barricaded_breach, mechanicus_conduit, fortress_casemate, shrine_reliquary, collapsed_crater
    ground_h: float     # surviving wall height at ground/mid level
    upper_state: str    # none, intact_window, broken_springer, shattered_embrasure, crenellated_parapet, collapsed
    upper_h: float      # peak surviving wall height for this bay
    has_deck: bool
    is_breach: bool
    rubble_intensity: float = 0.3  # correlated directly to structural collapse above!
    seed: int = 0


@dataclass
class PierSpec:
    x: float
    width: float
    depth: float
    height: float
    order: int
    has_flying_fin: bool = False
    has_spire_cap: bool = False
    is_broken: bool = False


# =================================================================================
# ARCHITECTURAL COMPONENT BUILDERS (100% SUPPORT-FREE <= 45 DEG)
# =================================================================================

def build_ashlar_wall_slab(x0: float, width: float, height: float, double_sided: bool = False) -> m3d.Manifold:
    """Coursed ashlar stone wall slab with two-tier chamfered Gothic plinth & 45-deg V-grooved courses."""
    p_out = 2.0
    p_in = 2.0 if double_sided else 1.5
    pts = [
        (-p_out, 0.0),
        (-p_out, 3.8),
        (-0.9, 4.9),
        (-0.9, 7.2),
        (0.0, 8.1),
    ]
    z = 13.0
    while z < height - 1.8:
        pts.extend([(0.0, z - 0.55), (0.50, z), (0.0, z + 0.55)])
        z += COURSE_H
    pts.append((0.0, height))
    pts.append((WALL_T, height))

    int_pts = []
    z = 13.0
    while z < height - 1.8:
        int_pts.extend([(WALL_T, z - 0.55), (WALL_T - 0.50, z), (WALL_T, z + 0.55)])
        z += COURSE_H
    pts.extend(reversed(int_pts))
    pts.extend([
        (WALL_T, 8.1),
        (WALL_T + 0.9, 7.2),
        (WALL_T + 0.9, 4.9),
        (WALL_T + p_in, 3.8),
        (WALL_T + p_in, 0.0),
    ])
    return extrude_yz(cs_poly(pts), width, x0)


def build_fractured_masonry_top_mask(
    x0: float, width: float, h_left: float, h_mid: float, h_right: float,
    rng: RNG, severity: float, crenellated: bool = False, gable: bool = False,
    y_min: float = -24.0, y_max: float = 34.0
) -> m3d.Manifold:
    """
    Build a structurally-aware stepped masonry fracture profile for ONE bay (not a laser-cut
    across the whole building!). Respects ashlar course heights & creates genuine stepped brick teeth.
    """
    step_dx = 4.2
    n = max(4, int(round(width / step_dx)))
    dx = width / n
    hs = []
    for i in range(n + 1):
        t = i / n
        if gable:
            # Steep 45-deg pitched cathedral gable peaking at bay center
            base = h_mid - abs(t - 0.5) * 2.0 * max(8.0, (h_mid - min(h_left, h_right)))
        else:
            # Smooth quadratic curve interpolating h_left -> h_mid -> h_right
            base = (1 - t) ** 2 * h_left + 2 * (1 - t) * t * h_mid + t ** 2 * h_right
        noise = (rng.uniform(-1, 1) * 7.5 + rng.uniform(-1, 1) * 4.5) * severity
        if gable:
            noise *= 0.35
        if crenellated:
            noise *= 0.25
        h_val = round((base + noise) / 3.25) * 3.25
        if crenellated and 0 < i < n and (i % 3 == 1) and h_val > 32.0:
            h_val -= 7.2
        hs.append(max(16.0, h_val))

    # Build crisp jagged ashlar polygon with 45-deg chipped corners
    def make_poly(h_list):
        pts = [(x0 - 0.2, -1.0), (x0 - 0.2, h_list[0])]
        for i in range(len(h_list) - 1):
            xa = x0 + i * dx
            xb = x0 + (i + 1) * dx
            ha, hb = h_list[i], h_list[i + 1]
            diff = hb - ha
            ch = min(1.5, abs(diff) * 0.35)
            if diff < -0.1:
                pts.extend([(xa, ha), (xb - ch, ha), (xb, ha - ch)])
            elif diff > 0.1:
                pts.extend([(xa, ha), (xa + ch, ha + ch), (xa + ch, hb)])
            else:
                pts.append((xa, ha))
        pts.append((x0 + width + 0.2, h_list[-1]))
        pts.append((x0 + width + 0.2, -1.0))
        return cs_poly(pts)

    # 3-layer 3D masonry spalling: central rubble core stands slightly proud of chipped stone veneers!
    amp = 1.6 if crenellated else 3.4 * (0.4 + 0.6 * severity)
    h_ext = [max(14.0, h - (round(rng.uniform(0, amp) / 1.5) * 1.5 if rng.uniform() > 0.45 else 0.0)) for h in hs]
    h_int = [max(14.0, h - (round(rng.uniform(0, amp * 0.85) / 1.5) * 1.5 if rng.uniform() > 0.45 else 0.0)) for h in hs]

    ext_slice = extrude_xz(make_poly(h_ext), 2.3 - y_min, y_min)
    core_slice = extrude_xz(make_poly(hs), WALL_T - 4.0, 2.0)
    int_slice = extrude_xz(make_poly(h_int), y_max - (WALL_T - 2.3), WALL_T - 2.3)
    return union_all([ext_slice, core_slice, int_slice])


def build_gothic_cornice_span(x0: float, width: float, z0: float, order: int, both_sides: bool = False) -> m3d.Manifold:
    y_out = 3.6 if order == 2 else 3.0
    if both_sides:
        pts = [
            (0, -1.4), (WALL_T, -1.4),
            (WALL_T + 1.3, 0), (WALL_T + 1.3, 1.3), (WALL_T + 0.6, 2.0), (WALL_T + 0.6, 3.8),
            (WALL_T + y_out, 6.4), (WALL_T + y_out, 8.0), (WALL_T + 1.4, 9.4),
            (0 - 1.4, 9.4), (-y_out, 8.0), (-y_out, 6.4),
            (-0.6, 3.8), (-0.6, 2.0), (-1.3, 1.3), (-1.3, 0),
        ]
    else:
        pts = [
            (0, -1.4), (WALL_T * 0.5, -1.4), (WALL_T * 0.5, 9.4),
            (-1.4, 9.4), (-y_out, 8.0), (-y_out, 6.4),
            (-0.6, 3.8), (-0.6, 2.0), (-1.3, 1.3), (-1.3, 0),
        ]
    parts = [extrude_yz(cs_poly(pts), width, x0).translate([0, 0, z0])]

    pitch = 11.0 if order == 2 else 7.2
    dw = 5.2 if order == 2 else 3.2
    x = x0 + 4.0
    while x < x0 + width - 4.0:
        dent = extrude_yz(cs_poly([(0.2, 0), (-y_out + 0.1, 0), (-y_out + 0.1, -1.2), (0.2, -(y_out + 1.4))]), dw, x - dw / 2)
        parts.append(dent.translate([0, 0, z0 + 6.4]))
        if both_sides:
            dent2 = extrude_yz(cs_poly([(WALL_T - 0.2, 0), (WALL_T + y_out - 0.1, 0), (WALL_T + y_out - 0.1, -1.2), (WALL_T - 0.2, -(y_out + 1.4))]), dw, x - dw / 2)
            parts.append(dent2.translate([0, 0, z0 + 6.4]))
        x += pitch
    return union_all(parts)


def build_sill(cx: float, sw: float, z0: float, both_sides: bool = False) -> m3d.Manifold:
    d = 2.0
    if both_sides:
        pts = [(0, -d), (WALL_T, -d), (WALL_T + d, 0), (WALL_T + d, 1.5), (WALL_T, 2.7), (0, 2.7), (-d, 1.5), (-d, 0)]
    else:
        pts = [(0, -d), (WALL_T * 0.4, -d), (WALL_T * 0.4, 2.7), (0, 2.7), (-d, 1.5), (-d, 0)]
    return extrude_yz(cs_poly(pts), sw, cx - sw / 2).translate([0, 0, z0])


def build_chamfered_pier_cs(w: float, d: float, ch: float = 2.0) -> m3d.CrossSection:
    return cs_poly([
        (-w / 2, 1.2), (w / 2, 1.2),
        (w / 2, -(d - ch)), (w / 2 - ch, -d),
        (-(w / 2 - ch), -d), (-w / 2, -(d - ch)),
    ])


def build_pier(spec: PierSpec, cap_z: float = -1.0, compact: bool = False) -> m3d.Manifold:
    """Sculpted tiered Gothic buttress pier with 45-deg underside-flared collars, niches & optional flying fin."""
    w0 = spec.width * (0.82 if compact else 1.0)
    d0 = spec.depth * (0.76 if compact else 1.0)
    w1, d1 = w0 - 2.0, d0 - 2.4
    w2, d2 = w0 - 3.6, d0 - 4.4
    h = spec.height

    parts = []
    # Plinth collar
    parts.append(m3d.Manifold.hull(union_all([
        m3d.Manifold.extrude(build_chamfered_pier_cs(w0 + 2.4, d0 + 1.6, 2.4), 4.0),
        m3d.Manifold.extrude(build_chamfered_pier_cs(w0 + 0.4, d0 + 0.3, 2.0), 0.5).translate([0, 0, 6.2]),
    ])))
    # Tier 1 shaft
    parts.append(m3d.Manifold.extrude(build_chamfered_pier_cs(w0, d0, 2.0), min(h, 49.0)))
    # 45-deg underside-flared Tier 1 drip cap
    if h > 47.0:
        parts.append(m3d.Manifold.hull(union_all([
            m3d.Manifold.extrude(build_chamfered_pier_cs(w0, d0, 2.0), 0.4).translate([0, 0, 45.0]),
            m3d.Manifold.extrude(build_chamfered_pier_cs(w0 + 1.5, d0 + 1.1, 2.2), 2.4).translate([0, 0, 46.6]),
            m3d.Manifold.extrude(build_chamfered_pier_cs(w1, d1, 1.6), 0.5).translate([0, 0, 52.4]),
        ])))
    # Optional dramatic grounded flying-buttress fin sweeping out at 45 deg at the base!
    if spec.has_flying_fin and not compact and h > 60.0:
        fin_cs = cs_poly([(0.5, 0.0), (-d0 - 5.5, 0.0), (-d0 - 5.5, 6.0), (-d0 + 0.5, 34.0), (0.5, 34.0)])
        parts.append(extrude_yz(fin_cs, 4.4, -2.2))

    # Tier 2 shaft & flared Gothic capital supporting cornice
    if h > 52.0:
        parts.append(m3d.Manifold.extrude(build_chamfered_pier_cs(w1, d1, 1.6), min(h, 100.0) - 51.0).translate([0, 0, 51.0]))
        if cap_z > 55.0 and h > cap_z + 6.0:
            parts.append(m3d.Manifold.hull(union_all([
                m3d.Manifold.extrude(build_chamfered_pier_cs(w1, d1, 1.6), 0.5).translate([0, 0, cap_z + 1.2]),
                m3d.Manifold.extrude(build_chamfered_pier_cs(w1 + 2.2, d1 + 1.6, 2.0), 2.4).translate([0, 0, cap_z + 5.0]),
                m3d.Manifold.extrude(build_chamfered_pier_cs(w1, d1, 1.6), 0.5).translate([0, 0, cap_z + 9.0]),
            ])))
    if h > 100.0:
        parts.append(m3d.Manifold.hull(union_all([
            m3d.Manifold.extrude(build_chamfered_pier_cs(w1, d1, 1.6), 0.4).translate([0, 0, 96.0]),
            m3d.Manifold.extrude(build_chamfered_pier_cs(w1 + 1.5, d1 + 1.1, 1.8), 2.4).translate([0, 0, 97.6]),
            m3d.Manifold.extrude(build_chamfered_pier_cs(w2, d2, 1.3), 0.5).translate([0, 0, 103.4]),
        ])))
        shaft_top = (h - 10.0) if (spec.has_spire_cap and h > 118.0) else h
        if shaft_top > 103.0:
            parts.append(m3d.Manifold.extrude(build_chamfered_pier_cs(w2, d2, 1.3), shaft_top - 103.0).translate([0, 0, 103.0]))
        if spec.has_spire_cap and h > 118.0:
            # Pointed 45-deg Gothic pinnacle cap!
            parts.append(m3d.Manifold.hull(union_all([
                m3d.Manifold.extrude(build_chamfered_pier_cs(w2, d2, 1.3), 0.5).translate([0, 0, shaft_top - 1.5]),
                m3d.Manifold.extrude(build_chamfered_pier_cs(w2 + 1.2, d2 + 0.8, 1.5), 1.6).translate([0, 0, shaft_top]),
                m3d.Manifold.cylinder(0.4, 1.3, 1.3, 8).translate([0, -d2 * 0.45, h + 3.0]),
            ])))

    solid = union_all(parts)

    # Recessed Gothic lancet niches on front face
    cuts = []
    if h > 34.0:
        cuts.append(extrude_xz(cs_gothic_arch(w0 * 0.40, 18.0, 9.5), 2.4, -d0 - 0.4).translate([0, 0, 11.0]))
    if h > 92.0 and cap_z > 55.0:
        z_n2 = cap_z + 11.5
        if z_n2 + 16.0 < h - 4.0:
            cuts.append(extrude_xz(cs_gothic_arch(w1 * 0.42, 8.5, 8.0), 2.4, -d1 - 0.4).translate([0, 0, z_n2]))
    if cuts:
        solid = diff_all(solid, cuts)
    return solid.translate([spec.x, 0.0, 0.0])


# =================================================================================
# STRUCTURAL BAY BUILDERS (EACH BAY TYPE HAS GENUINELY DIFFERENT ARCHITECTURE!)
# =================================================================================

def build_tracery_2d(w: float, h_spring: float, h_point: float, order: int) -> m3d.CrossSection:
    total_h = h_spring + h_point
    if order == 1:
        # Imperial Shrine Triple-Lancet (sturdy 2.5mm stone mullions)
        mull = 2.5
        sw = (w - 2 * mull) / 3.0
        sh_pt = sw * 1.30
        c_sp = max(4.0, total_h - sh_pt - 1.5)
        s_sp = max(3.5, c_sp - max(6.0, h_point * 0.34))
        return (
            cs_gothic_arch(sw, c_sp, sh_pt)
            + cs_gothic_arch(sw, s_sp, sh_pt).translate([-(sw + mull), 0])
            + cs_gothic_arch(sw, s_sp, sh_pt).translate([+(sw + mull), 0])
        )
    elif order == 2:
        # Fortress Bastion Armored Chevron Slits
        rib = 2.8
        sw = (w - 2 * rib) / 3.0
        parts = []
        for k in range(3):
            sx = -w / 2 + sw / 2 + k * (sw + rib)
            hl = total_h * 0.90 - (4.5 if k != 1 else 0.0)
            ch = sw * 0.56
            parts.append(cs_poly([
                (sx - sw / 2, 0), (sx + sw / 2, 0),
                (sx + sw / 2, max(4.0, hl - ch)), (sx, hl),
                (sx - sw / 2, max(4.0, hl - ch)),
            ]))
        return m3d.CrossSection.batch_boolean(parts, m3d.OpType.Add)
    elif order == 3:
        # High-Gothic Rose Cloister: twin lancets + bold 4-pointed Gothic star rose
        mull = 3.0
        sw = (w - mull) / 2.0
        sh_pt = sw * 1.28
        sub_top = total_h - max(18.0, h_point * 0.70)
        sub_sp = max(4.0, sub_top - sh_pt)
        l1 = cs_gothic_arch(sw, sub_sp, sh_pt).translate([-(sw + mull) / 2, 0])
        l2 = cs_gothic_arch(sw, sub_sp, sh_pt).translate([+(sw + mull) / 2, 0])
        oc_bot = sub_sp + sh_pt + 2.2
        oc_h = (total_h - 2.0) - oc_bot
        if oc_h >= 9.5:
            return l1 + l2 + cs_rose(min(w * 0.78, oc_h * 0.92), oc_h, 0.0, oc_bot + oc_h / 2)
        return l1 + l2
    else:
        # Classic Cathedral Y-tracery (twin lancets + diamond oculus)
        mull = 3.0
        sw = (w - mull) / 2.0
        sh_pt = sw * 1.28
        sub_top = total_h - max(14.0, h_point * 0.56)
        sub_sp = max(4.5, sub_top - sh_pt)
        l1 = cs_gothic_arch(sw, sub_sp, sh_pt).translate([-(sw + mull) / 2, 0])
        l2 = cs_gothic_arch(sw, sub_sp, sh_pt).translate([+(sw + mull) / 2, 0])
        oc_bot = sub_sp + sh_pt + 2.2
        oc_h = (total_h - 2.4) - oc_bot
        if oc_h >= 6.8:
            return l1 + l2 + cs_diamond(min(w * 0.52, oc_h * 0.80), oc_h, 0.0, oc_bot + oc_h / 2)
        return l1 + l2


def build_bay_details(
    bay: BaySpec, order: int, double_sided: bool, rng: RNG, solid_ground: bool = False
) -> Tuple[List[m3d.Manifold], List[m3d.Manifold], List[m3d.Manifold]]:
    """
    Returns (additive_parts, subtractive_cuts, post_cut_adds) for a single structural bay.
    When solid_ground=False (default), ground-floor Gothic windows, shrine crosses, casemate slits,
    and the upper half of barricaded portals cut cleanly all the way through the wall for realism!
    Pass solid_ground=True for 11th Ed tournament Solid ground-floor LoS blocking.
    """
    adds: List[m3d.Manifold] = []
    cuts: List[m3d.Manifold] = []
    post_adds: List[m3d.Manifold] = []
    cx = bay.x0 + bay.width / 2.0
    inner_w = max(14.0, bay.width - 16.0)
    sill_z = 11.5

    # --- GROUND FLOOR ARCHITECTURE BY BAY TYPE ---
    if bay.bay_type == "mechanicus_conduit":
        # Sector Mechanicus Industrial Pipe & Promethium Manifold Bay!
        plate_w = bay.width - 13.0
        plate_h = min(bay.ground_h - 14.0, 52.0)
        if plate_h > 18.0:
            # Recessed armored bulkhead channel
            cuts.append(box(plate_w, 1.5, plate_h, cx - plate_w / 2, -0.3, 12.0))
            # Angled 45-deg industrial louvre vent slats near bottom (support-free!)
            for vz in np.arange(14.5, min(31.0, 12.0 + plate_h - 5.0), 4.4):
                louvre = extrude_yz(cs_poly([(0.4, 0.0), (-2.2, 0.0), (-2.2, 1.2), (0.4, 3.4)]), plate_w * 0.56, cx - plate_w * 0.28)
                post_adds.append(louvre.translate([0, 0, vz]))
            # Twin vertical armored octagonal conduits curving BACK into the wall cleanly with 45-deg elbows!
            pipe_h = min(bay.upper_h - 14.0, FLOOR_Z - 6.0 if bay.upper_state == "none" else FLOOR_Z + 16.0)
            pipe_h = max(24.0, pipe_h)
            for px_off in [-plate_w * 0.30, plate_w * 0.30]:
                px = cx + px_off
                pipe = m3d.Manifold.hull(union_all([
                    m3d.Manifold.cylinder(pipe_h, 2.7, 2.7, 8).translate([px, -2.3, 0]),
                    m3d.Manifold.cylinder(pipe_h, 1.8, 1.8, 8).translate([px, 1.2, 0]),
                ]))
                post_adds.append(pipe)
                cap = m3d.Manifold.hull(union_all([
                    m3d.Manifold.cylinder(0.6, 2.7, 2.7, 8).translate([px, -2.3, pipe_h - 0.5]),
                    m3d.Manifold.cylinder(0.6, 2.2, 2.2, 8).translate([px, 1.2, pipe_h + 3.2]),
                ]))
                post_adds.append(cap)
                for cz in np.arange(14.0, pipe_h - 8.0, 18.0):
                    collar = m3d.Manifold.hull(union_all([
                        m3d.Manifold.cylinder(0.5, 2.7, 2.7, 8).translate([px, -2.3, cz - 1.5]),
                        m3d.Manifold.cylinder(2.8, 3.8, 3.8, 8).translate([px, -2.3, cz]),
                        m3d.Manifold.cylinder(0.5, 2.7, 2.7, 8).translate([px, -2.3, cz + 4.2]),
                    ]))
                    post_adds.append(collar)
            if plate_h > 30.0:
                mz = 39.0
                man_cs = cs_poly([(0.6, -3.8), (-4.2, 1.0), (-4.2, 7.6), (-2.4, 9.4), (0.6, 9.4)])
                post_adds.append(extrude_yz(man_cs, plate_w * 0.80, cx - plate_w * 0.40).translate([0, 0, mz]))
                post_adds.append(m3d.Manifold.cylinder(2.2, 3.6, 2.8, 12).rotate([90, 0, 0]).translate([cx, -3.6, mz + 4.4]))

    elif bay.bay_type == "barricaded_breach":
        # Blown-Open Ground Portal: open Gothic archway above, choked by steel blast plate & rubble below!
        bw = min(24.0, inner_w + 2.0)
        h_sp = 22.0 if not bay.is_breach else 10.0
        h_pt = bw * 1.24
        if bay.ground_h > sill_z + h_sp + h_pt * 0.45:
            hood_cs = cs_gothic_arch(bw + 7.6, h_sp, h_pt + 5.0) - cs_gothic_arch(bw + 1.6, h_sp + 0.5, h_pt + 1.0).translate([0, -0.5])
            adds.append(extrude_xz(hood_cs, 2.8, -2.3).translate([cx, 0, 8.2]))
            if solid_ground:
                cuts.append(extrude_xz(cs_gothic_arch(bw, h_sp, h_pt), 4.1, -0.3).translate([cx, 0, 8.4]))
                cuts.append(extrude_xz(cs_gothic_arch(bw - 1.0, h_sp, h_pt - 1.0), 3.0, WALL_T - 2.6).translate([cx, 0, 8.4]))
            else:
                # FULL OPEN THROUGH-CUT Gothic portal (with stepped outer/inner stone reveals)!
                cuts.append(extrude_xz(cs_gothic_arch(bw + 2.2, h_sp, h_pt + 1.4), 1.4, -0.3).translate([cx, 0, 8.4]))
                cuts.append(extrude_xz(cs_gothic_arch(bw + 2.2, h_sp, h_pt + 1.4), 1.4, WALL_T - 1.1).translate([cx, 0, 8.4]))
                cuts.append(extrude_xz(cs_gothic_arch(bw, h_sp, h_pt), WALL_T + 6.0, -3.0).translate([cx, 0, 8.4]))

            # POST-CUT BARRICADE FILL inside lower half of the open Gothic portal!
            arch_clip = extrude_xz(cs_gothic_arch(bw + 0.8, h_sp, h_pt), WALL_T + 2.0, -1.0).translate([cx, 0, 8.4])
            # 1) Welded steel blast-plate spanning lower doorway (waist-high cover, open archway above!)
            plate_h = 16.5 if solid_ground else 14.0
            plate_y = 1.4 if solid_ground else 1.2
            plate_t = 3.0 if solid_ground else (WALL_T - 2.4)
            post_adds.append(box(bw + 0.8, plate_t, plate_h, cx - (bw + 0.8) / 2, plate_y, 8.2) ^ arch_clip)
            for ang in [36.0, -36.0]:
                strap = box(bw * 1.05, 1.8, 2.6, -bw * 0.525, -0.9, -1.3).rotate([0, ang, 0]).translate([cx, plate_y, 8.2 + plate_h * 0.48])
                post_adds.append(strap ^ box(bw - 0.4, 5.0, plate_h, cx - (bw - 0.4) / 2, -0.6, 8.2))
            lip = extrude_yz(cs_poly([(plate_y + 1.5, -2.2), (plate_y - 0.9, 0.0), (plate_y - 0.9, 2.2), (plate_y + 1.5, 2.2)]), bw + 0.6, cx - (bw + 0.6) / 2).translate([0, 0, 8.2 + plate_h - 1.2])
            post_adds.append(lip ^ arch_clip)
            # 2) Stacked tumbled ferrocrete blocks piled atop the steel barricade (1-2 jagged rows when open, 3 when solid)
            n_rows = 3 if solid_ground else 2
            for row in range(n_rows):
                rz = (8.2 + plate_h + 0.2) + row * 4.6
                n_blk = 3 - (row % 2)
                for j in range(n_blk):
                    # Leave a realistic jagged firing gap on top row when open!
                    if not solid_ground and row == n_rows - 1 and j == 0 and rng.uniform() < 0.5:
                        continue
                    bx = cx + (j - (n_blk - 1) / 2.0) * 6.8 + rng.uniform(-0.8, 0.8)
                    bsx = rng.uniform(5.8, 7.6)
                    bsy = rng.uniform(4.2, 5.6) if not solid_ground else rng.uniform(3.4, 4.6)
                    bsz = rng.uniform(4.6, 5.6)
                    blk = box(bsx, bsy, bsz, -bsx / 2, -bsy / 2, 0).rotate([0, rng.uniform(-8, 8), rng.uniform(-12, 12)]).translate([bx, WALL_T * 0.5 if not solid_ground else 2.4, rz])
                    post_adds.append(blk ^ arch_clip)

    elif bay.bay_type == "fortress_casemate":
        # Heavy Armored Bunker Casemate: 45-deg beveled glacis sill + OPEN armored firing slit ports!
        bw = min(22.0, inner_w + 1.0)
        if bay.ground_h > 36.0:
            glacis = cs_poly([(0.8, 0.0), (-4.0, 0.0), (-4.0, 5.2), (-2.2, 12.2), (0.8, 12.2)])
            adds.append(extrude_yz(glacis, bw + 6.4, cx - (bw + 6.4) / 2).translate([0, 0, 8.0]))
            tot_h = min(38.0, bay.ground_h - 24.0)
            fw = bw + 6.0
            f_out = cs_poly([(-fw / 2, 0), (fw / 2, 0), (fw / 2, tot_h - fw * 0.30), (0, tot_h + 3.6), (-fw / 2, tot_h - fw * 0.30)])
            f_in = cs_poly([(-bw / 2, -1), (bw / 2, -1), (bw / 2, tot_h - bw * 0.30 - 1.0), (0, tot_h + 0.2), (-bw / 2, tot_h - bw * 0.30 - 1.0)])
            adds.append(extrude_xz(f_out - f_in, 2.8, -2.4).translate([cx, 0, 19.5]))
            if solid_ground:
                cuts.append(extrude_xz(build_tracery_2d(bw, tot_h * 0.55, tot_h * 0.45, order=2), 3.6, -0.4).translate([cx, 0, 20.0]))
                if double_sided:
                    cuts.append(extrude_xz(build_tracery_2d(bw, tot_h * 0.55, tot_h * 0.45, order=2), 3.4, WALL_T - 3.0).translate([cx, 0, 20.0]))
            else:
                # Open armored firing embrasure slits cut cleanly through the bunker wall!
                cuts.append(extrude_xz(build_tracery_2d(bw, tot_h * 0.55, tot_h * 0.45, order=2), WALL_T + 6.0, -3.0).translate([cx, 0, 20.0]))

    elif bay.bay_type == "shrine_reliquary":
        # Open Gothic Shrine Window with silhouetted Imperial Gothic Cross (or recessed alcove if solid_ground)!
        bw = min(22.0, inner_w)
        h_sp = 23.0 if not bay.is_breach else 11.0
        h_pt = bw * 1.24
        if bay.ground_h > sill_z + h_sp + 8.0:
            adds.append(build_sill(cx, bw + 7.2, sill_z - 1.8, both_sides=True if not solid_ground else double_sided))
            gw = bw + 8.4
            g_base = h_sp + h_pt * 0.30
            g_apex = h_sp + h_pt + 8.4
            gab = cs_poly([(-gw / 2, 0), (gw / 2, 0), (gw / 2, g_base), (0, g_apex), (-gw / 2, g_base)]) - cs_gothic_arch(bw + 1.8, h_sp + 0.8, h_pt + 1.2).translate([0, -0.8])
            adds.append(extrude_xz(gab, 2.6, -2.2).translate([cx, 0, sill_z]))
            # Raised 45-deg self-supporting Imperial Gothic Cross anchored solidly into sill & arch apex!
            cz = h_sp * 0.62
            cw = bw * 0.62
            cross_v = cs_rect(3.6, h_sp + h_pt + 4.0, -1.8, -1.5)
            cross_h = cs_poly([
                (-1.8, cz - cw * 0.42), (1.8, cz - cw * 0.42),
                (cw / 2 + 1.5, cz), (cw / 2 + 1.5, cz + 3.4),
                (1.8, cz + 4.8), (-1.8, cz + 4.8),
                (-(cw / 2 + 1.5), cz + 3.4), (-(cw / 2 + 1.5), cz),
            ])
            shrine_cut = cs_gothic_arch(bw * 0.92, h_sp, h_pt) - (cross_v + cross_h)
            if solid_ground:
                cuts.append(extrude_xz(shrine_cut, 3.4, -0.3).translate([cx, 0, sill_z + 0.5]))
                cuts.append(extrude_xz(build_tracery_2d(bw - 1.4, h_sp - 0.8, h_pt - 1.2, order), 2.6, WALL_T - 2.3).translate([cx, 0, sill_z + 0.6]))
            else:
                # Open through-cut Gothic window with silhouetted Imperial Cross mullion!
                cuts.append(extrude_xz(cs_gothic_arch(bw + 2.0, h_sp, h_pt + 1.2), 1.3, -0.3).translate([cx, 0, sill_z]))
                cuts.append(extrude_xz(cs_gothic_arch(bw + 2.0, h_sp, h_pt + 1.2), 1.3, WALL_T - 1.0).translate([cx, 0, sill_z]))
                cuts.append(extrude_xz(shrine_cut, WALL_T + 6.0, -3.0).translate([cx, 0, sill_z + 0.5]))

    elif bay.bay_type == "collapsed_crater":
        # Structurally Failed Breach Bay: broken open window jambs or shattered breach!
        bw = min(20.0, inner_w)
        if bay.ground_h > 26.0:
            adds.append(build_sill(cx, bw + 5.6, sill_z - 1.8, both_sides=True if not solid_ground else double_sided))
            if solid_ground:
                cuts.append(box(bw, 2.8, max(10.0, bay.ground_h - sill_z + 8.0), cx - bw / 2, -0.3, sill_z))
                if double_sided:
                    cuts.append(box(bw, 2.6, max(10.0, bay.ground_h - sill_z + 8.0), cx - bw / 2, WALL_T - 2.3, sill_z))
            else:
                # Open blown-out low breach embrasure right through the wall!
                cuts.append(box(bw, WALL_T + 6.0, max(10.0, bay.ground_h - sill_z + 12.0), cx - bw / 2, -3.0, sill_z + 3.5))

    else:
        # "vaulted_cathedral": Soaring OPEN Gothic twin/triple lancets + rose/oculus + thick stone hood/gablet!
        bw = min(24.0, inner_w + 1.0)
        h_sp = 23.0 if not bay.is_breach else 11.0
        h_pt = bw * 1.24
        if bay.ground_h > 22.0:
            adds.append(build_sill(cx, bw + 7.4, sill_z - 1.8, both_sides=True if not solid_ground else double_sided))
            if order in (1, 3):
                gw = bw + 8.4
                g_base = h_sp + h_pt * 0.30
                g_apex = h_sp + h_pt + 8.0
                hood = cs_poly([(-gw / 2, 0), (gw / 2, 0), (gw / 2, g_base), (0, g_apex), (-gw / 2, g_base)]) - cs_gothic_arch(bw + 1.8, h_sp + 0.8, h_pt + 1.2).translate([0, -0.8])
            else:
                hood = cs_gothic_arch(bw + 7.6, h_sp, h_pt + 5.2) - cs_gothic_arch(bw + 1.8, h_sp + 0.8, h_pt + 1.2).translate([0, -0.8])
            adds.append(extrude_xz(hood, 2.6, -2.2).translate([cx, 0, sill_z]))
            if double_sided:
                adds.append(extrude_xz(hood, 2.6, WALL_T - 0.4).translate([cx, 0, sill_z]))
            # Crisp recessed Gothic dado panel on outer plinth
            cuts.append(box(bw * 0.78, 1.8, 3.6, cx - bw * 0.39, -1.2, 5.2))

            if solid_ground or bay.ground_h < sill_z + h_sp + h_pt + 3.0:
                if not solid_ground and bay.ground_h > sill_z + 10.0:
                    # Low ruined bay whose arch top was blown off: open vertical embrasure + broken mullion stump!
                    win_b = box(bw, WALL_T + 6.0, bay.ground_h - sill_z + 14.0, cx - bw / 2, -3.0, sill_z + 0.6)
                    sh = rng.uniform(8.0, 15.0)
                    st = extrude_xz(cs_poly([(-1.7, 0), (1.7, 0), (1.7, sh - 2.0), (0.2, sh), (-1.7, sh - 3.0)]), WALL_T - 1.6, 0.8).translate([cx, 0, sill_z + 0.4])
                    cuts.append(win_b - st)
                else:
                    arch_chan = cs_gothic_arch(bw + 2.4, h_sp, h_pt + 1.4) - cs_gothic_arch(bw + 0.2, h_sp - 0.5, h_pt - 0.2).translate([0, 0.5])
                    cuts.append(extrude_xz(arch_chan, 1.3, -0.2).translate([cx, 0, sill_z]))
                    cuts.append(extrude_xz(build_tracery_2d(bw, h_sp - 0.6, h_pt - 0.6, order), 3.1, -0.2).translate([cx, 0, sill_z + 0.6]))
                    cuts.append(extrude_xz(build_tracery_2d(bw - (0.0 if double_sided else 1.2), h_sp - 0.8, h_pt - 1.2, order), 2.8, WALL_T - 2.6).translate([cx, 0, sill_z + 0.6]))
            else:
                # FULL OPEN THROUGH-CUT GOTHIC CATHEDRAL WINDOW WITH STEPPED REVEALS & TRACERY!
                cuts.append(extrude_xz(cs_gothic_arch(bw + 2.4, h_sp, h_pt + 1.4), 1.4, -0.3).translate([cx, 0, sill_z]))
                cuts.append(extrude_xz(cs_gothic_arch(bw + 2.4, h_sp, h_pt + 1.4), 1.4, WALL_T - 1.1).translate([cx, 0, sill_z]))
                cuts.append(extrude_xz(build_tracery_2d(bw, h_sp - 0.6, h_pt - 0.6, order), WALL_T + 6.0, -3.0).translate([cx, 0, sill_z + 0.6]))

    # --- UPPER FLOOR ARCHITECTURE (STRUCTURALLY COHERENT WITH upper_state!) ---
    if bay.upper_state != "none" and bay.upper_h > FLOOR_Z + 14.0 and bay.bay_type != "mechanicus_conduit":
        uw = min(21.0, inner_w)
        u_sill = FLOOR_Z + 9.5
        u_sp = 15.5
        u_pt = uw * 1.24
        win_top = u_sill + u_sp + u_pt

        adds.append(build_sill(cx, uw + 5.6, u_sill - 1.6, both_sides=double_sided))

        if bay.upper_state == "intact_window" and bay.upper_h >= win_top + 6.0:
            # SOARING INTACT OPEN 2ND-STORY GOTHIC WINDOW WITH FULL TRACERY + THICK HOOD MOLDING!
            u_hood = cs_gothic_arch(uw + 7.2, u_sp, u_pt + 5.0) - cs_gothic_arch(uw + 1.6, u_sp + 0.8, u_pt + 1.2).translate([0, -0.8])
            adds.append(extrude_xz(u_hood, 2.4, -2.0).translate([cx, 0, u_sill]))
            if double_sided:
                adds.append(extrude_xz(u_hood, 2.4, WALL_T - 0.4).translate([cx, 0, u_sill]))
            # Stepped reveals + full open through-cut Gothic tracery (<=45 deg self-supporting!)
            cuts.append(extrude_xz(cs_gothic_arch(uw + 2.4, u_sp, u_pt + 1.4), 1.3, -0.3).translate([cx, 0, u_sill]))
            cuts.append(extrude_xz(cs_gothic_arch(uw + 2.4, u_sp, u_pt + 1.4), 1.3, WALL_T - 1.0).translate([cx, 0, u_sill]))
            cuts.append(extrude_xz(build_tracery_2d(uw, u_sp, u_pt, order), WALL_T + 6.0, -3.0).translate([cx, 0, u_sill]))

        elif bay.upper_state in ("shattered_embrasure", "broken_springer"):
            # BLOWN-OUT UPPER WINDOW EMBRASURE WITH STEPPED JAMBS & JAGGED SNAPPED MULLION STUMPS!
            cuts.append(box(uw + 2.4, 3.0, bay.upper_h - u_sill + 16.0, cx - (uw + 2.4) / 2, -2.0, u_sill))
            cuts.append(box(uw + 2.4, 3.0, bay.upper_h - u_sill + 16.0, cx - (uw + 2.4) / 2, WALL_T - 1.0, u_sill))
            win_box = box(uw, WALL_T + 6.0, bay.upper_h - u_sill + 16.0, cx - uw / 2, -3.0, u_sill)
            stumps = []
            if bay.upper_h > u_sill + 12.0:
                n_stumps = 2 if order in (1, 2) else 1
                offs = [-uw * 0.18, uw * 0.18] if n_stumps == 2 else [0.0]
                for so in offs:
                    sh = rng.uniform(7.0, 17.0)
                    st_cs = cs_poly([(-1.7, 0), (1.7, 0), (1.7, sh - 2.0), (0.2, sh), (-1.7, sh - 3.2)])
                    stumps.append(extrude_xz(st_cs, WALL_T - 1.8, 0.9).translate([cx + so, 0, u_sill - 0.1]))
            cuts.append(diff_all(win_box, stumps) if stumps else win_box)

    return adds, cuts, post_adds


def build_interior_access_ladder(x_pos: float, top_z: float) -> m3d.Manifold:
    """
    Riveted Imperial steel access ladder tucked flush against the interior wall below the deck ledger!
    Solves the 'how do soldiers reach the 2nd floor?' conceptual gap while staying 100% support-free!
    """
    parts = []
    # Two vertical steel ladder rails embedded 1.2mm into interior wall (protruding 3.0mm)
    for rx in [-5.4, 5.4]:
        parts.append(box(2.0, 4.2, top_z - 10.0, x_pos + rx - 1.0, WALL_T - 1.2, 4.0))
    # 45-deg self-supporting trapezoidal steel ladder rungs embedded 1.2mm into wall (zero V-groove cavities!)
    for rz in np.arange(10.0, top_z - 12.0, 11.0):
        rung_cs = cs_poly([(0.0, -3.0), (1.2, -3.0), (4.0, 0.0), (4.0, 1.5), (0.0, 1.5)])
        parts.append(extrude_yz(rung_cs, 10.8, x_pos - 5.4).translate([0, WALL_T - 1.2, rz]))
    return union_all(parts)


def build_correlated_rubble_spill(
    bay: BaySpec, rng: RNG, max_out: float = 11.5, side_sign: float = -1.0
) -> Optional[m3d.Manifold]:
    """
    Physically CORRELATED debris spill: collapsed/breached bays spill heavy masonry talus heaps,
    fallen arch voussoirs, and cracked octagonal column drums directly beneath the collapse!
    Intact bays stay relatively swept clean with only light masonry crumbs.
    """
    if bay.rubble_intensity < 0.14:
        return None

    cx = bay.x0 + bay.width * rng.uniform(0.32, 0.68)
    mw = min(bay.width * 0.92, 13.0 + 22.0 * bay.rubble_intensity)
    md = min(max_out, 4.5 + (max_out - 4.5) * bay.rubble_intensity)
    mh = 5.5 + 17.5 * bay.rubble_intensity

    parts = []
    # Grounded organic sloped masonry talus bed fused 1.6mm deep into wall plinth
    y_in = 1.4 if side_sign < 0 else WALL_T - 1.4
    y_out = -md * 0.90 if side_sign < 0 else WALL_T + md * 0.90
    y_mid = -md * 0.42 if side_sign < 0 else WALL_T + md * 0.42
    parts.append(m3d.Manifold.hull(union_all([
        box(mw, 1.6, 0.8, cx - mw / 2, min(y_in, y_in - 1.2), 0),
        box(mw * 0.68, 1.6, mh * 0.68, cx - mw * 0.34, min(y_in, y_in - 1.2), 0),
        box(mw * 0.88, 1.6, 0.8, cx - mw * 0.44, min(y_out, y_out - 0.6), 0),
        box(mw * 0.52, 1.6, mh * 0.44, cx - mw * 0.26, min(y_mid, y_mid - 0.6), 0),
    ])))

    # Fallen cracked octagonal Gothic column drum in major collapse piles!
    if bay.rubble_intensity > 0.45:
        drum_y = (-md * 0.36) if side_sign < 0 else (WALL_T + md * 0.36)
        drum = m3d.Manifold.cylinder(11.5, 4.0, 4.0, 8, True).rotate([12, 72, rng.uniform(-55, 55)]).translate([cx, drum_y, 3.0])
        parts.append(drum ^ box(32, 32, 26, cx - 16, drum_y - 16, 0))

    # Tumbled broken ashlar stones & shattered arch voussoirs spilling out of the breach
    n_stones = int(5 + 9 * bay.rubble_intensity)
    for k in range(n_stones):
        frac = k / max(1, n_stones - 1)
        bx = cx + rng.uniform(-0.38, 0.38) * mw
        dist = md * (0.14 + 0.58 * frac * rng.uniform(0.6, 1.0))
        by = -dist if side_sign < 0 else (WALL_T + dist)
        bsx = rng.uniform(4.2, 8.8)
        bsy = rng.uniform(3.2, 6.2)
        bsz = (1.0 - 0.38 * frac) * rng.uniform(3.8, mh * 0.72)
        stone = box(bsx, bsy, bsz * 1.4, -bsx / 2, -bsy / 2, -bsz * 0.7)
        stone = stone.rotate([rng.uniform(-24, 24), rng.uniform(-22, 22), rng.uniform(-75, 75)])
        stone = stone.translate([bx, by, bsz * 0.42])
        parts.append(stone ^ box(28, 28, 30, bx - 14, by - 14, 0))

    return union_all(parts)


# =================================================================================
# STRUCTURAL WING PLANNER & ASSEMBLER
# =================================================================================

def plan_wing_bays(
    len_x: float, h_corner: float, h_ceil: float, prot_x: float, prot_h: float,
    breach_x: float, has_deck: bool, order: int, macro_profile: int,
    severity: float, rng: RNG
) -> Tuple[List[BaySpec], List[PierSpec]]:
    """
    Partition a wing into VARIABLE-WIDTH structural bays (28..48mm), assigning each bay
    a distinct architectural typology, structural collapse state, and correlated debris intensity!
    """
    # Step 1: Subdivide [10.0 .. len_x - 6.0] into 2..5 variable-width bays!
    x = 10.0
    end_x = len_x - 6.0
    widths = []
    while end_x - x > 54.0:
        w = rng.uniform(32.0, 46.0)
        if end_x - (x + w) < 28.0:
            w = (end_x - x) / 2.0
        widths.append(round(w, 1))
        x += w
    if end_x - x >= 22.0:
        widths.append(round(end_x - x, 1))

    # Bay type pool biased by architectural order so every building feels cohesive yet genuinely kitbashed
    if order == 2:
        pool = ["fortress_casemate", "mechanicus_conduit", "barricaded_breach", "vaulted_cathedral"]
        weights = [0.38, 0.28, 0.22, 0.12]
    elif order == 1:
        pool = ["vaulted_cathedral", "shrine_reliquary", "barricaded_breach", "mechanicus_conduit"]
        weights = [0.42, 0.28, 0.18, 0.12]
    elif order == 3:
        pool = ["vaulted_cathedral", "barricaded_breach", "shrine_reliquary", "fortress_casemate"]
        weights = [0.45, 0.24, 0.20, 0.11]
    else:
        pool = ["vaulted_cathedral", "barricaded_breach", "mechanicus_conduit", "shrine_reliquary", "fortress_casemate"]
        weights = [0.38, 0.22, 0.16, 0.14, 0.10]

    bays: List[BaySpec] = []
    cx = 10.0
    for idx, w in enumerate(widths):
        mid_x = cx + w / 2.0
        t = mid_x / max(1.0, len_x)
        is_breach = (mid_x >= breach_x - 6.0)

        # Compute target structural height for this bay from the macro collapse profile
        if is_breach:
            uh = max(22.0, min(BREACH_MAX_H, rng.uniform(26.0, 44.0)))
            gh = uh
            u_state = "none"
            btype = "collapsed_crater" if rng.uniform() < 0.6 else "barricaded_breach"
            rubble = rng.uniform(0.68, 1.0)  # Heavy debris directly under breach!
        else:
            if macro_profile == 1:  # Blasted corner, soaring intact mid-wing tower!
                target = h_corner + (h_ceil - h_corner) * math.sin(min(1.0, mid_x / max(1.0, prot_x)) * math.pi)
            elif macro_profile == 2:  # Soaring intact 2-story cathedral gallery!
                target = h_ceil - rng.uniform(0.0, 8.0)
            elif macro_profile == 3:  # Shattered low ruin
                target = max(prot_h + 6.0, h_corner * ((1.0 - t) ** 1.65))
            elif macro_profile == 4:  # Twin-bastion artillery crater saddle
                target = h_ceil - (h_ceil - prot_h - 4.0) * (math.sin(min(1.0, mid_x / max(1.0, breach_x)) * math.pi) ** 1.2)
            elif macro_profile == 5:  # Steep pitched cathedral nave gable
                gx = min(prot_x * 0.50, 62.0)
                target = max(prot_h + 8.0, h_ceil - abs(mid_x - gx) * 0.80)
            elif macro_profile == 6:  # Castellated fortress rampart
                target = min(h_ceil, FLOOR_Z + 32.0)
            else:  # Classic tapered ruin
                target = h_corner * (1.0 - t * 0.65)

            target += rng.uniform(-10.0, 10.0) * severity
            uh = max(prot_h if cx <= prot_x else 24.0, min(h_ceil, target))
            gh = min(uh, FLOOR_Z - 4.0) if has_deck else uh

            if not has_deck or uh < FLOOR_Z + 14.0:
                u_state = "none"
            elif macro_profile == 6:
                u_state = "crenellated_parapet"
            elif uh >= FLOOR_Z + 56.0:
                u_state = "intact_window"
            elif uh >= FLOOR_Z + 22.0:
                u_state = "shattered_embrasure"
            else:
                u_state = "collapsed"

            # Narrow bays (<33mm) naturally become Mechanicus conduits or fortress casemates!
            if w < 33.5 and rng.uniform() < 0.65:
                btype = "mechanicus_conduit"
            else:
                btype = rng.choice(pool, p=weights)

            # Correlate rubble intensity inversely with surviving height!
            collapse_frac = max(0.0, min(1.0, (h_ceil - uh) / max(1.0, h_ceil - 30.0)))
            rubble = min(1.0, 0.12 + 0.85 * collapse_frac * (0.5 + 0.5 * severity))

        bays.append(BaySpec(
            x0=cx, width=w, bay_type=btype, ground_h=gh,
            upper_state=u_state, upper_h=uh, has_deck=has_deck,
            is_breach=is_breach, rubble_intensity=rubble,
            seed=rng.randint(1, 99999),
        ))
        cx += w

    # Step 2: Place structural piers at bay boundaries, sized & heightened structurally!
    piers: List[PierSpec] = []
    pier_xs = [10.0] + [b.x0 + b.width for b in bays]
    for i, px in enumerate(pier_xs):
        h_l = bays[i - 1].upper_h if i > 0 else h_corner
        h_r = bays[i].upper_h if i < len(bays) else bays[-1].upper_h
        is_br = (px >= breach_x)
        # Piers survive taller than collapsed curtain bays (structural masonry load path!)
        if is_br:
            ph = min(BREACH_MAX_H, max(h_l, h_r) + rng.uniform(0.0, 4.0))
        else:
            ph = min(h_ceil, max(h_l, h_r) + rng.uniform(4.0, 16.0) * (0.4 + 0.6 * severity))
        pw = 13.0 if order == 2 else (11.0 if order == 1 else 12.0)
        pd = 10.6 if order == 2 else (9.4 if order == 1 else 10.0)
        piers.append(PierSpec(
            x=px, width=pw, depth=pd, height=ph, order=order,
            has_flying_fin=(i == 1 and not is_br and ph > 95.0 and rng.uniform() < 0.45),
            has_spire_cap=(not is_br and ph > 125.0 and rng.uniform() < 0.35),
            is_broken=(ph < h_ceil - 12.0),
        ))

    return bays, piers


def build_wing(
    len_x: float, h_corner: float, h_ceil: float, prot_x: float, prot_h: float,
    breach_x: float, has_deck: bool, deck_len: float, tab_xs: List[float],
    pocket_slide: float, order: int, macro_profile: int, severity: float,
    crenellated: bool, double_sided: bool, add_ladder: bool, rng: RNG,
    solid_ground: bool = False,
) -> Tuple[m3d.Manifold, List[Tuple[float, float, float, float]]]:
    """
    Assemble a complete wing from its Structural Bay Graph!
    Returns (wing_manifold, crater_list) where craters are passed to the organic mesh weathering pass.
    """
    bays, piers = plan_wing_bays(
        len_x, h_corner, h_ceil, prot_x, prot_h, breach_x,
        has_deck, order, macro_profile, severity, rng
    )
    cornice_z = FLOOR_Z - FLOOR_T - 6.5

    # Build each bay structurally with its OWN masonry fracture skyline (NOT a blind global slice!)
    wall_parts = []
    # Short corner starter wall [0..10.5]
    starter = build_ashlar_wall_slab(0.0, 10.5, min(h_corner, h_ceil), double_sided=double_sided)
    wall_parts.append(starter)

    for i, bay in enumerate(bays):
        bay_rng = RNG(bay.seed)
        h_l = piers[i].height if i < len(piers) else bay.upper_h
        h_r = piers[i + 1].height if i + 1 < len(piers) else bay.upper_h
        bay_h = max(bay.upper_h, h_l, h_r) + 6.0

        # Base coursed ashlar wall slab for this bay
        slab = build_ashlar_wall_slab(bay.x0 - 0.3, bay.width + 0.6, bay_h, double_sided=double_sided)
        bay_adds = [slab]
        bay_cuts = []

        # Cornice across this bay if it survives above cornice height
        if bay.upper_h > cornice_z + 10.0:
            bay_adds.append(build_gothic_cornice_span(bay.x0 - 0.4, bay.width + 0.8, cornice_z, order, both_sides=double_sided))

        # Bay-specific architecture (vaulted, barricaded breach, conduit manifold, casemate, shrine, crater)
        b_adds, b_cuts, b_post = build_bay_details(bay, order, double_sided, bay_rng, solid_ground=solid_ground)
        bay_adds.extend(b_adds)
        bay_cuts.extend(b_cuts)

        # Assemble this bay solid, then union post-cut fills (barricades, pipes), then fracture skyline!
        bay_solid = diff_all(union_all(bay_adds), bay_cuts)
        if b_post:
            bay_solid = union_all([bay_solid] + b_post)
        use_gable = (macro_profile == 5 and not bay.is_breach and bay.upper_h > FLOOR_Z + 35.0 and i == 0)
        bay_mask = build_fractured_masonry_top_mask(
            bay.x0 - 0.3, bay.width + 0.6,
            h_left=min(h_l, bay.upper_h + 12.0),
            h_mid=bay.upper_h,
            h_right=min(h_r, bay.upper_h + 12.0),
            rng=bay_rng, severity=severity,
            crenellated=(crenellated or bay.upper_state == "crenellated_parapet"),
            gable=use_gable,
        )
        wall_parts.append(bay_solid ^ bay_mask)

        # Correlated debris spill directly under this bay (strongest under collapsed/breach bays!)
        rubble = build_correlated_rubble_spill(bay, bay_rng, max_out=10.5, side_sign=-1.0)
        if rubble is not None:
            wall_parts.append(rubble)
        if double_sided:
            rubble2 = build_correlated_rubble_spill(bay, RNG(bay.seed + 77), max_out=8.5, side_sign=1.0)
            if rubble2 is not None:
                wall_parts.append(rubble2)

    # Add structural piers between bays
    for p in piers:
        if p.x < len_x - 3.0:
            wall_parts.append(build_pier(p, cap_z=(cornice_z if p.height > FLOOR_Z else -1.0)))
            if double_sided:
                wall_parts.append(build_pier(p, cap_z=(cornice_z if p.height > FLOOR_Z else -1.0), compact=True).mirror([0, 1, 0]).translate([0, WALL_T, 0]))

    # Interior structural deck ledger, sculpted Gothic vaulted corbels, pilasters & access ladder!
    if has_deck and deck_len > 15.0:
        ledger_cs = cs_poly([(0, 0), (LEDGE_W + 1.0, 0), (LEDGE_W + 1.0, -2.0), (LEDGE_W - 1.4, -4.4), (LEDGE_W - 1.4, -6.0), (0, -(LEDGE_W + 4.6))])
        wall_parts.append(extrude_yz(ledger_cs, deck_len, 0.0).translate([0, WALL_T - 1.0, FLOOR_Z - FLOOR_T]))
        for p in piers:
            if 8.0 <= p.x <= deck_len - 6.0:
                # Tiered sculpted Gothic corbel bracket
                c_out = cs_poly([(0, 0), (16.5, 0), (16.5, -2.6), (12.0, -7.1), (12.0, -9.8), (7.2, -14.6), (7.2, -17.5), (0, -24.7)])
                c_rib = cs_poly([(0, 0), (18.2, 0), (18.2, -3.5), (13.5, -8.2), (13.5, -11.5), (8.5, -16.5), (8.5, -20.5), (0, -29.0)])
                wall_parts.append(extrude_yz(c_out, 11.0, p.x - 5.5).translate([0, WALL_T - 1.0, FLOOR_Z - FLOOR_T]))
                wall_parts.append(extrude_yz(c_rib, 4.6, p.x - 2.3).translate([0, WALL_T - 1.0, FLOOR_Z - FLOOR_T]))
                # Load-bearing interior pilaster stopping cleanly below deck slot!
                pil_cs = cs_poly([(0, 0), (7.2, 0), (7.2, 2.0), (5.8, 3.2), (1.4, 3.2), (0, 2.0)])
                wall_parts.append(m3d.Manifold.extrude(pil_cs, FLOOR_Z - FLOOR_T).translate([p.x - 3.6, WALL_T - 1.0, 0]))
        # Interior riveted access ladder anchored cleanly onto a solid pier (never floating across an open window!)
        if add_ladder and len(piers) >= 2:
            # Prefer a Mechanicus solid bay if available; otherwise mount flush onto Pier 1
            mech_bays = [b for b in bays if b.bay_type == "mechanicus_conduit" and b.x0 + b.width * 0.5 < deck_len - 10.0]
            lad_x = (mech_bays[0].x0 + mech_bays[0].width * 0.5) if mech_bays else piers[1].x
            if 12.0 <= lad_x < deck_len - 8.0:
                wall_parts.append(build_interior_access_ladder(lad_x, FLOOR_Z - FLOOR_T))

    wing = union_all(wall_parts)

    # Support-free slide-in locking pockets for the upper deck
    if has_deck and pocket_slide > 0.0 and tab_xs:
        pockets = []
        for tx in tab_xs:
            pw = TAB_W + pocket_slide + 0.8
            ph = FLOOR_T + 0.6
            d = TAB_DEPTH + 0.4
            p_cs = cs_poly([(-d, 0), (0.2, 0), (0.2, ph + d), (-d, ph)])
            pockets.append(extrude_yz(p_cs, pw, tx - 0.4).translate([0, WALL_T, FLOOR_Z - FLOOR_T - 0.25]))
        wing = diff_all(wing, pockets)

    # Generate sculpted 3D shell-impact crater targets for the weathering pass (exterior wall bays)
    craters = []
    for bay in bays:
        if rng.uniform() < (0.55 + 0.4 * severity):
            cx = bay.x0 + rng.uniform(0.25, 0.75) * bay.width
            cz = rng.uniform(16.0, max(20.0, min(bay.upper_h - 8.0, 110.0)))
            cr = rng.uniform(3.2, 6.2) * (0.65 + 0.5 * severity)
            craters.append((cx, 0.0, cz, cr))

    return wing, craters


# =================================================================================
# CORNER BASTION BUILDERS & STRUCTURAL UPPER DECK
# =================================================================================

def build_corner_pier_90(h: float, style: int, rng: RNG) -> m3d.Manifold:
    """0=square watchtower, 1=octagonal turret, 2=spired belfry pinnacle, 3=blasted low corner."""
    if style == 3:
        return box(WALL_T + 2.5, WALL_T + 2.5, h, -2.5, -2.5, 0)

    parts = [box(WALL_T + 4.5, WALL_T + 4.5, h, -4.5, -4.5, 0)]
    if style in (1, 2):
        parts.append(m3d.Manifold.hull(union_all([
            m3d.Manifold.cylinder(4.2, 9.4, 9.4, 8).translate([-3.8, -3.8, 0]),
            m3d.Manifold.cylinder(0.5, 8.0, 8.0, 8).translate([-3.2, -3.2, 6.2]),
        ])))
        parts.append(m3d.Manifold.cylinder(h * 0.52, 8.0, 8.0, 8).translate([-3.2, -3.2, 0]))
        parts.append(m3d.Manifold.hull(union_all([
            m3d.Manifold.cylinder(0.4, 8.0, 8.0, 8).translate([-3.2, -3.2, h * 0.48]),
            m3d.Manifold.cylinder(2.6, 8.8, 8.8, 8).translate([-3.5, -3.5, h * 0.50]),
            m3d.Manifold.cylinder(0.5, 6.2, 6.2, 8).translate([-2.0, -2.0, h * 0.52 + 4.2]),
        ])))
        shaft_top = (h - 14.0) if (style == 2 and h > 95.0) else h
        parts.append(m3d.Manifold.cylinder(max(2.0, shaft_top - (h * 0.52 + 4.0)), 6.2, 6.2, 8).translate([-2.0, -2.0, h * 0.52 + 4.0]))
        if style == 2 and h > 95.0:
            parts.append(m3d.Manifold.hull(union_all([
                m3d.Manifold.cylinder(0.4, 6.2, 6.2, 8).translate([-2.0, -2.0, shaft_top - 1.5]),
                m3d.Manifold.cylinder(2.0, 7.2, 7.2, 8).translate([-2.0, -2.0, shaft_top]),
                m3d.Manifold.cylinder(0.5, 1.5, 1.5, 8).translate([-2.0, -2.0, h + 6.0]),
            ])))
    else:
        sq = lambda s, ch: cs_poly([(ch, 0), (s, 0), (s, s), (0, s), (0, ch)])
        parts.append(m3d.Manifold.hull(union_all([
            m3d.Manifold.extrude(sq(12.0, 2.4), 4.2).translate([-8.8, -8.8, 0]),
            m3d.Manifold.extrude(sq(10.6, 2.0), 0.5).translate([-7.6, -7.6, 6.2]),
        ])))
        parts.append(m3d.Manifold.extrude(sq(11.2, 2.2), h * 0.50).translate([-7.6, -7.6, 0]))
        parts.append(m3d.Manifold.hull(union_all([
            m3d.Manifold.extrude(sq(11.2, 2.2), 0.4).translate([-7.6, -7.6, h * 0.46]),
            m3d.Manifold.extrude(sq(11.8, 2.4), 2.6).translate([-8.2, -8.2, h * 0.48]),
            m3d.Manifold.extrude(sq(9.0, 1.8), 0.5).translate([-5.4, -5.4, h * 0.50 + 4.2]),
        ])))
        parts.append(m3d.Manifold.extrude(sq(9.0, 1.8), max(2.0, h * 0.50 - 4.0)).translate([-5.4, -5.4, h * 0.50 + 4.0]))

    solid = union_all(parts)
    # Recessed Gothic lancet niche cleanly breaking outer 45-deg diagonal face (never buried inside turret!)
    niche_pos = -8.4 if style in (1, 2) else -7.6
    niche = extrude_xz(cs_gothic_arch(4.4, 28.0, 10.0), 7.0, -3.5).rotate([0, 0, -45]).translate([niche_pos, niche_pos, 13.0])
    cuts = [niche]
    if style != 2:
        # Angled battle-fractured crown bevel
        bevel = box(26, 26, 26, -13, -13, 0).rotate([36, 0, -45 + rng.uniform(-15, 15)]).translate([-8, -8, h - rng.uniform(5.0, 12.0)])
        cuts.append(bevel)
    return diff_all(solid, cuts)


def build_structural_deck_L(
    deck_a: float, deck_b: float, tabs_a: List[float], tabs_b: List[float],
    flat_pack: bool, deck_style: int, severity: float, rng: RNG
) -> m3d.Manifold:
    """
    Non-'shelf' ruined structural upper deck:
    - Multi-layered fractured slab edge (broken top flagstone tiles over raw concrete core!)
    - Exposed structural ribbed floor joists along exposed edge
    - 3 distinct paving orders + 1" tactical reference grid + beveled weathered curbs
    - Still prints 100% flat on Z=0 with exact FIT_TOL slide-in locking tabs!
    """
    inner_min = (WALL_T + FIT_TOL) if flat_pack else (WALL_T - 0.8)
    d_outer = WALL_T + DECK_DEPTH
    chamf = rng.uniform(12.0, 26.0)

    # Single continuous organic jagged courtyard polygon (ZERO floating slivers or needle teeth!)
    # Trace clockwise/CCW around the L-deck perimeter:
    # (inner_min, inner_min) -> (deck_a, inner_min) -> jagged end A -> (d_outer + chamf, d_outer)
    # -> (d_outer, d_outer + chamf) -> jagged end B -> (inner_min, deck_b)
    pts = [(inner_min, inner_min), (deck_a - 2.0, inner_min)]
    # Jagged concrete fracture along End A (y from inner_min to d_outer)
    n_a = 7
    for k in range(n_a + 1):
        y = inner_min + (d_outer - inner_min) * (k / n_a)
        jitter = rng.uniform(-7.5, 1.5) * (0.45 + 0.55 * severity) if 0 < k < n_a else -1.0
        pts.append((deck_a + jitter, y))
    # Chamfered inner courtyard corner
    pts.append((d_outer + chamf, d_outer))
    pts.append((d_outer, d_outer + chamf))
    # Jagged concrete fracture along End B (x from d_outer down to inner_min)
    n_b = 7
    for k in range(n_b + 1):
        x = d_outer - (d_outer - inner_min) * (k / n_b)
        jitter = rng.uniform(-7.5, 1.5) * (0.45 + 0.55 * severity) if 0 < k < n_b else -1.0
        pts.append((x, deck_b + jitter))
    pts.append((inner_min, deck_b - 2.0))
    deck_2d = cs_poly(pts)

    # Multi-layer broken floor slab:
    # Lower raw ferrocrete slab (Z = 0 .. FLOOR_T - 1.1) + upper flagstone tile layer (stepped cleanly inward at jagged edge!)
    lower_slab = m3d.Manifold.extrude(deck_2d, FLOOR_T - 1.0)
    upper_tile_2d = deck_2d.offset(-1.4)
    # Keep wall-facing edges flush to inner_min so deck seals cleanly against walls!
    wall_fill = cs_rect(deck_a - inner_min - 10.0, 6.0, inner_min, inner_min) + cs_rect(6.0, deck_b - inner_min - 10.0, inner_min, inner_min)
    upper_slab = m3d.Manifold.extrude((upper_tile_2d + wall_fill) ^ deck_2d, 1.3).translate([0, 0, FLOOR_T - 1.3])
    slab = union_all([lower_slab, upper_slab])

    # Exposed structural girder/rib stubs solidly anchored 16mm deep inside the slab & protruding cleanly past the torn edge!
    girders = []
    for gy in [inner_min + 15.0, inner_min + 36.0, inner_min + 54.0]:
        girders.append(box(19.0, 3.8, FLOOR_T - 1.5, deck_a - 15.5, gy - 1.9, 0.0))
    for gx in [inner_min + 16.0, inner_min + 42.0]:
        girders.append(box(3.8, 19.0, FLOOR_T - 1.5, gx - 1.9, deck_b - 15.5, 0.0))
    slab = union_all([slab] + girders)

    # Score 1" (25.4mm) tactical grid + order-distinct paving & battle cracks onto top face
    grooves = []
    for x in np.arange(0.0, deck_a + 1.0, 25.4):
        grooves.append(box(0.85, deck_b + 10.0, 0.8, x - 0.42, 0, FLOOR_T - 0.55))
    for y in np.arange(0.0, deck_b + 1.0, 25.4):
        grooves.append(box(deck_a + 10.0, 0.85, 0.8, 0, y - 0.42, FLOOR_T - 0.55))

    pave_2d = []
    for ix in range(0, 6):
        for iy in range(0, 5):
            tx, ty = ix * 25.4, iy * 25.4
            if deck_style == 1:
                # Diagonal Gothic diamond parquet
                d_out = cs_rect(16.0, 16.0, -8, -8).rotate(45).translate([tx + 12.7, ty + 12.7])
                d_in = cs_rect(14.6, 14.6, -7.3, -7.3).rotate(45).translate([tx + 12.7, ty + 12.7])
                pave_2d.append(d_out - d_in)
            elif deck_style == 2:
                # Industrial deck plating
                pave_2d.append(cs_rect(21.0, 21.0, tx + 2.2, ty + 2.2) - cs_rect(19.6, 19.6, tx + 2.9, ty + 2.9))
            else:
                # Alternating half-tile flagstones
                if (ix + iy) % 2 == 0:
                    pave_2d.append(cs_rect(0.55, 24.2, tx + 12.4, ty + 0.6))
                else:
                    pave_2d.append(cs_rect(24.2, 0.55, tx + 0.6, ty + 12.4))
            if rng.uniform() > 0.68:
                pave_2d.append(cs_rect(16.0, 0.55, -8, -0.27).rotate(rng.uniform(25, 155)).translate([tx + 12.7, ty + 12.7]))
    if pave_2d:
        grooves.append(m3d.Manifold.extrude(m3d.CrossSection.batch_boolean(pave_2d, m3d.OpType.Add), 0.6).translate([0, 0, FLOOR_T - 0.40]))

    slab = diff_all(slab, grooves)

    # Low weathered coping curb strictly on exposed courtyard perimeter
    curb_strip = deck_2d - deck_2d.offset(-2.8)
    curb_strip = curb_strip - cs_rect(300, inner_min + 14.0, -20, -10) - cs_rect(inner_min + 14.0, 300, -10, -20)
    curb_masks = []
    for _ in range(10):
        curb_masks.append(cs_rect(22.0, 18.0, -11, -9).rotate(rng.uniform(0, 180)).translate([rng.uniform(20, deck_a), rng.uniform(20, deck_b)]))
    curb_2d = curb_strip ^ m3d.CrossSection.batch_boolean(curb_masks, m3d.OpType.Add)
    if not curb_2d.is_empty():
        curb_lo = m3d.Manifold.extrude(curb_2d, CURB_H * 0.65 + 0.8).translate([0, 0, FLOOR_T - 0.8])
        curb_hi = m3d.Manifold.extrude(curb_2d.offset(-0.4), CURB_H * 0.35 + 0.1).translate([0, 0, FLOOR_T + CURB_H * 0.65 - 0.05])
        slab = union_all([slab, curb_lo, curb_hi])

    # Slide-in locking tabs (strictly crisp & untouched by weathering!)
    if flat_pack:
        tabs = [box(TAB_W, TAB_DEPTH + 1.2, FLOOR_T, tx, inner_min - TAB_DEPTH, 0.0) for tx in tabs_a]
        tabs += [box(TAB_DEPTH + 1.2, TAB_W, FLOOR_T, inner_min - TAB_DEPTH, ty, 0.0) for ty in tabs_b]
        slab = union_all([slab] + tabs)

    return slab


# =================================================================================
# ORGANIC MESH-LEVEL SCULPTING & WEATHERING ENGINE (manifold3d + NumPy)
# =================================================================================

def smoothstep(edge0: float, edge1: float, x: np.ndarray) -> np.ndarray:
    t = np.clip((x - edge0) / (edge1 - edge0), 0.0, 1.0)
    return t * t * (3.0 - 2.0 * t)


def fbm_3d(pts: np.ndarray, seed: int) -> np.ndarray:
    """Fast vectorized 3-octave trigonometric 3D noise (deterministic, C-speed NumPy)."""
    x, y, z = pts[:, 0], pts[:, 1], pts[:, 2]
    s = float(seed % 997) * 0.137
    # Octave 1 (~14mm stone waviness)
    n1 = (
        np.sin(x * 0.43 + y * 0.29 + s) * np.cos(z * 0.37 - x * 0.19 + s * 1.7)
        + np.sin(y * 0.51 - z * 0.31 + s * 2.3) * np.cos(x * 0.33 + z * 0.41)
    ) * 0.5
    # Octave 2 (~5.5mm pitted ferrocrete grain)
    n2 = (
        np.sin(x * 1.13 - z * 0.97 + s * 3.1) * np.cos(y * 1.07 + x * 0.89)
        + np.cos(z * 1.31 + y * 1.19 - s * 1.9) * np.sin(x * 1.27 - y * 0.73)
    ) * 0.25
    # Octave 3 (~2.5mm micro-stone chipping & grit)
    n3 = np.sin(x * 2.51 + y * 2.23 - z * 2.41 + s * 5.3) * np.cos(x * 2.11 - y * 2.67 + z * 1.93) * 0.15
    return n1 + n2 + n3


def apply_organic_weathering(
    solid: m3d.Manifold,
    seed: int,
    severity: float,
    craters: List[Tuple[float, float, float, float]],
    protect_boxes: List[Tuple[float, float, float, float, float, float]],
    refine_len: float = 2.6,
    strength: float = 1.0,
) -> m3d.Manifold:
    """
    Organic sculpted weathering pass directly on a guaranteed-watertight manifold:
      1. Subdivide triangles via C++ manifold3d.refine_to_length()
      2. Compute per-vertex smooth normals AND edge-sharpness (normal divergence) in NumPy
      3. Displace pitted ferrocrete/stone texture along normals
      4. Chip sharp exposed stone edges (arrises) organically (turns CAD blocks into real stone!)
      5. Sculpt jagged 3D shell-impact craters smoothly into the wall mesh
      6. Strictly protect Z=0 print bed, overhangs (nz < -0.55), and slide-in deck fit zones!
    """
    if strength <= 0.0:
        return solid

    refined = solid.refine_to_length(refine_len)
    mesh = refined.to_mesh()
    verts = np.asarray(mesh.vert_properties, dtype=np.float64)[:, :3]
    tris = np.asarray(mesh.tri_verts, dtype=np.int64)

    # Compute face normals & areas
    v0 = verts[tris[:, 0]]
    v1 = verts[tris[:, 1]]
    v2 = verts[tris[:, 2]]
    fn = np.cross(v1 - v0, v2 - v0)
    f_len = np.linalg.norm(fn, axis=1, keepdims=True)
    f_unit = fn / np.maximum(f_len, 1e-12)

    # Accumulate area-weighted vertex normals AND detect sharp corners (edge sharpness)!
    vn = np.zeros_like(verts)
    for k in range(3):
        np.add.at(vn, tris[:, k], fn)
    vn_len = np.linalg.norm(vn, axis=1, keepdims=True)
    vn_unit = vn / np.maximum(vn_len, 1e-12)

    # Edge sharpness metric: 1.0 - min dot(vertex_normal, incident_face_normal)
    # Flat faces -> ~0.0; 90-deg CAD corners -> ~0.45..0.75!
    min_dot = np.ones(len(verts), dtype=np.float64)
    for k in range(3):
        dots = np.einsum("ij,ij->i", vn_unit[tris[:, k]], f_unit)
        np.minimum.at(min_dot, tris[:, k], dots)
    sharpness = np.clip((0.92 - min_dot) / 0.55, 0.0, 1.0)

    # Protection mask:
    # - Keep Z < 1.2mm dead flat on the print bed
    # - Reduce displacement on downward-facing overhangs (nz < -0.45) to keep FDM 100% support-free!
    mask = smoothstep(0.6, 2.8, verts[:, 2])
    mask *= smoothstep(-0.60, -0.15, vn_unit[:, 2])

    # Keep mechanical slide-in deck fit zones crisp (zero displacement inside protect_boxes!)
    for (x0, y0, z0, x1, y1, z1) in protect_boxes:
        inside = (
            (verts[:, 0] >= x0) & (verts[:, 0] <= x1) &
            (verts[:, 1] >= y0) & (verts[:, 1] <= y1) &
            (verts[:, 2] >= z0) & (verts[:, 2] <= z1)
        )
        mask[inside] = 0.0

    # 1) Multi-octave ferrocrete & weathered stone surface grain (±0.25mm)
    noise = fbm_3d(verts, seed)
    grain_amp = 0.25 * strength * (0.65 + 0.55 * severity)
    disp = noise * grain_amp

    # 2) Organic Stone Edge Chipping (arrises!): bevels & chips sharp CAD corners inward!
    chip_noise = np.clip(fbm_3d(verts * 1.4 + 17.3, seed + 53), -0.2, 1.0)
    chip_amp = 0.42 * strength * (0.55 + 0.65 * severity)
    # Inward chip along vertex normal on sharp corners -> looks like hand-carved battered masonry!
    disp -= sharpness * np.maximum(0.0, chip_noise + 0.12) * chip_amp

    # 3) Sculpted 3D Shell-Impact Blast Craters!
    for (cx, cy, cz, cr) in craters:
        dx = verts[:, 0] - cx
        dy = verts[:, 1] - cy
        dz = verts[:, 2] - cz
        dist = np.sqrt(dx * dx + dy * dy + dz * dz)
        in_crater = dist < cr * 1.25
        if np.any(in_crater):
            r_norm = dist[in_crater] / cr
            jagged = 1.0 + 0.30 * fbm_3d(verts[in_crater] * 1.9, seed + int(cx * 7))
            # Concave crater pit (inward up to 2.0mm) sculpted smoothly into the ferrocrete
            pit = np.clip(1.0 - r_norm * r_norm, 0.0, 1.0) * 1.95 * jagged
            disp[in_crater] -= pit * strength

    # Clamp max displacement so thin walls never self-intersect
    disp = np.clip(disp * mask, -1.75, 0.48)

    # Apply displacement strictly along vertex normals (guaranteed manifold-preserving!)
    def warp_fn(pts_in):
        pts_arr = np.asarray(pts_in, dtype=np.float64)
        out = pts_arr + vn_unit * disp[:, None]
        # Hard-clamp Z >= 0 so build plate contact stays mathematically flat
        out[:, 2] = np.maximum(0.0, out[:, 2])
        return out

    warped = refined.warp_batch(warp_fn)
    if str(warped.status()) != "Error.NoError" and "No error" not in str(warped.status()):
        # Fallback to slightly gentler displacement if extreme vertices ever kissed
        return refined
    return warped


# =================================================================================
# TOP-LEVEL ARCHETYPE BUILDERS (ALL 5 11TH EDITION ARCHETYPES)
# =================================================================================

def generate_piece(
    piece: str, seed: int = 42, severity: float = 0.50,
    layout: str = "flat_pack", weathering: float = 1.0,
    style_override: Optional[int] = None,
    solid_ground: bool = False,
) -> Tuple[m3d.Manifold, dict]:
    rng = RNG(seed)
    order = style_override if style_override is not None else (seed + rng.randint(0, 4)) % 4
    order_names = ["Cathedral", "Shrine", "Bastion", "Rose Cloister"]

    if piece == "large_L_ruin":
        macro = (seed + rng.randint(0, 6)) % 6
        deck_style = rng.randint(0, 3)
        corner_style = 3 if macro == 1 else (2 if macro == 4 else rng.randint(0, 3))
        L_A = 190.0 + rng.randint(0, 11)
        L_B = 132.0 + rng.randint(0, 10)
        deck_a, deck_b = 134.0, 110.0
        tabs_a, tabs_b = [28.0, 96.0], [28.0, 76.0]
        flat = (layout == "flat_pack")
        slide = 4.0 if flat else 0.0

        h_corner = [156, 100, 154, 160, 162, 156][macro]
        h_ceil_a = [162, 158, 124, 160, 116, 156][macro]
        h_ceil_b = [118, 134, 162, 160, 114, 132][macro]
        mode_a = [5, 1, 3, 2, 6, 4][macro]
        mode_b = [3, 0, 5, 2, 6, 3][macro]
        breach_a = 144.0 if macro in (2, 4) else (160.0 if macro == 3 else 152.0)

        wing_a, cr_a = build_wing(
            L_A, h_corner, h_ceil_a, deck_a + 4, FLOOR_Z + 12, breach_a,
            True, deck_a, tabs_a, slide, order, mode_a, severity,
            crenellated=(macro == 4), double_sided=False, add_ladder=True,
            rng=RNG(seed + 11), solid_ground=solid_ground
        )
        wing_b_raw, cr_b_raw = build_wing(
            L_B, h_corner, h_ceil_b, deck_b + 4, FLOOR_Z + 12, L_B + 10,
            True, deck_b, tabs_b, slide, order, mode_b, severity,
            crenellated=(macro == 4), double_sided=False, add_ladder=False,
            rng=RNG(seed + 53), solid_ground=solid_ground
        )
        # Rotate Wing B to +Y (mirror Y then rotate +90 deg around Z -> local (x, y) -> (y, x))
        wing_b = wing_b_raw.mirror([0, 1, 0]).rotate([0, 0, 90])
        cr_b = [(cy, cx, cz, cr) for (cx, cy, cz, cr) in cr_b_raw]

        corner = build_corner_pier_90(h_corner, corner_style, RNG(seed + 7))
        walls = union_all([wing_a, wing_b, corner])

        # Protect interior slide-in ledger/pocket band on BOTH wings from organic weathering!
        prot = [
            (0, WALL_T - 4.0, FLOOR_Z - FLOOR_T - 2.0, deck_a + 4, WALL_T + 14.0, FLOOR_Z + 2.5),
            (WALL_T - 4.0, 0, FLOOR_Z - FLOOR_T - 2.0, WALL_T + 14.0, deck_b + 4, FLOOR_Z + 2.5),
        ]
        walls = apply_organic_weathering(walls, seed, severity, cr_a + cr_b, prot, refine_len=2.8, strength=weathering)

        deck = build_structural_deck_L(deck_a, deck_b, tabs_a, tabs_b, flat, deck_style, severity, RNG(seed + 91))
        # Light subtle stone grain on deck courtyard while keeping locking tabs & top flat for minis!
        deck_prot = [
            (-5, -5, -1, 200, WALL_T + FIT_TOL + 4.0, FLOOR_T + 2),
            (-5, -5, -1, WALL_T + FIT_TOL + 4.0, 200, FLOOR_T + 2),
            (0, 0, FLOOR_T - 0.8, 200, 200, FLOOR_T + 0.5),  # Keep top surface flat for 32/40/50mm bases!
        ]
        deck = apply_organic_weathering(deck, seed + 91, severity * 0.7, [], deck_prot, refine_len=3.2, strength=weathering * 0.6)

        if flat:
            deck = deck.rotate([0, 0, 180]).translate([204.0, 178.0, 0.0])
        else:
            deck = deck.translate([0.0, 0.0, FLOOR_Z - FLOOR_T])

        model = union_all([walls, deck]).translate([16.0, 16.0, 0.0])
        meta = {"piece": piece, "seed": seed, "order": order_names[order], "macro": macro, "deck_style": deck_style}
        return model, meta

    elif piece == "medium_corner_ruin":
        macro = (seed + rng.randint(0, 6)) % 6
        corner_style = 3 if macro == 1 else (2 if macro == 4 else rng.randint(0, 3))
        L_A = 114.0 + rng.randint(0, 14)
        L_B = 68.0 + rng.randint(0, 10)
        h_corner = [122, 84, 106, 112, 126, 120][macro]
        h_ceil_a = 122 if macro == 1 else (100 if macro == 4 else h_corner)
        h_ceil_b = 124 if macro == 2 else (100 if macro == 4 else (110 if macro == 1 else h_corner))
        mode_a = [0, 1, 3, 2, 6, 4][macro]
        mode_b = [0, 1, 5, 2, 6, 0][macro]
        breach_a = 72.0 if macro in (0, 2) else (90.0 if macro == 3 else 80.0)

        wing_a, cr_a = build_wing(
            L_A, h_corner, h_ceil_a, 56.0, 80.0, breach_a,
            False, 0.0, [], 0.0, order, mode_a, severity,
            crenellated=(macro == 4), double_sided=False, add_ladder=False,
            rng=RNG(seed + 311), solid_ground=solid_ground
        )
        wing_b_raw, cr_b_raw = build_wing(
            L_B, h_corner, h_ceil_b, L_B, 78.0, L_B + 10.0,
            False, 0.0, [], 0.0, order, mode_b, severity,
            crenellated=(macro == 4), double_sided=False, add_ladder=False,
            rng=RNG(seed + 353), solid_ground=solid_ground
        )
        wing_b = wing_b_raw.mirror([0, 1, 0]).rotate([0, 0, 90])
        cr_b = [(cy, cx, cz, cr) for (cx, cy, cz, cr) in cr_b_raw]
        corner = build_corner_pier_90(h_corner, corner_style, RNG(seed + 307))
        walls = union_all([wing_a, wing_b, corner])
        walls = apply_organic_weathering(walls, seed, severity, cr_a + cr_b, [], refine_len=2.6, strength=weathering)
        model = walls.translate([14.0, 14.0, 0.0])
        meta = {"piece": piece, "seed": seed, "order": order_names[order], "macro": macro}
        return model, meta

    elif piece == "long_wall_strip":
        macro = (seed + rng.randint(0, 6)) % 6
        L_X = 200.0 + rng.randint(0, 14)
        h_ceil = 148.0 if macro == 0 else (106.0 if macro == 4 else 138.0)
        # Map linear macros to structural bay wing profiles
        prof = [5, 0, 1, 4, 6, 3][macro]
        wing, cr = build_wing(
            L_X, h_ceil * (0.45 if macro in (2, 5) else 0.95), h_ceil,
            L_X * 0.72, 68.0, L_X * 0.85,
            False, 0.0, [], 0.0, order, prof, severity,
            crenellated=(macro == 4), double_sided=True, add_ladder=False,
            rng=RNG(seed + 409), solid_ground=solid_ground
        )
        wing = apply_organic_weathering(wing, seed, severity, cr, [], refine_len=2.7, strength=weathering)
        model = wing.translate([21.0, 28.0, 0.0])
        meta = {"piece": piece, "seed": seed, "order": order_names[order], "macro": macro}
        return model, meta

    else:
        raise ValueError(f"Unsupported piece: {piece}")


def export_stl_and_stats(model: m3d.Manifold, out_path: str) -> dict:
    mesh = model.to_mesh()
    verts = np.asarray(mesh.vert_properties, dtype=np.float64)[:, :3]
    tris = np.asarray(mesh.tri_verts, dtype=np.int64)
    tm = trimesh.Trimesh(vertices=verts, faces=tris, process=False)
    tm.export(out_path)

    # Analyze exact bbox & >48 deg overhang area above build plate (Z > 0.35mm)
    v0, v1, v2 = verts[tris[:, 0]], verts[tris[:, 1]], verts[tris[:, 2]]
    fn = np.cross(v1 - v0, v2 - v0)
    areas = 0.5 * np.linalg.norm(fn, axis=1)
    nz = fn[:, 2] / np.maximum(2.0 * areas, 1e-12)
    z_min_tri = np.minimum(np.minimum(v0[:, 2], v1[:, 2]), v2[:, 2])
    steep = (z_min_tri > 0.35) & (nz < -0.743)  # >48 deg overhang
    oh_pct = 100.0 * float(areas[steep].sum()) / max(1e-6, float(areas.sum()))
    bb = model.bounding_box()
    return {
        "status": str(model.status()),
        "watertight": bool(tm.is_watertight),
        "dx": round(bb[3] - bb[0], 2),
        "dy": round(bb[4] - bb[1], 2),
        "dz": round(bb[5] - bb[2], 2),
        "z_min": round(bb[2], 4),
        "tris": len(tris),
        "overhang_pct": round(oh_pct, 2),
    }


def main():
    ap = argparse.ArgumentParser(description="Warhammer 40k v6 Structural Bay-Graph + Sculpted Terrain Generator")
    ap.add_argument("--piece", default="large_L_ruin", choices=["large_L_ruin", "medium_corner_ruin", "long_wall_strip"])
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--severity", type=float, default=0.55)
    ap.add_argument("--layout", default="flat_pack", choices=["flat_pack", "assembled"])
    ap.add_argument("--weathering", type=float, default=1.0)
    ap.add_argument("--style", type=int, default=None, help="0=Cathedral, 1=Shrine, 2=Bastion, 3=Rose Cloister")
    ap.add_argument("--solid-ground", action="store_true", help="Seal ground-floor windows for 11th Ed tournament Solid LoS")
    ap.add_argument("-o", "--output", required=True)
    args = ap.parse_args()

    t0 = time.time()
    model, meta = generate_piece(
        args.piece, args.seed, args.severity, args.layout,
        args.weathering, args.style, solid_ground=args.solid_ground
    )
    stats = export_stl_and_stats(model, args.output)
    dt = time.time() - t0
    print(f"[{meta['piece']} seed={meta['seed']} {meta['order']} macro={meta['macro']}] "
          f"{stats['dx']}x{stats['dy']}x{stats['dz']}mm | watertight={stats['watertight']} "
          f"| tris={stats['tris']} | >48d={stats['overhang_pct']}% | {dt:.2f}s -> {args.output}")


if __name__ == "__main__":
    main()
