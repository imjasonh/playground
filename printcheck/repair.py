"""Repairs the non-manifold geometry that OpenSCAD 2021.01 (CGAL) writes to STL.

The repairs run in this order, and `repair_stl` runs all of them:

1. `weld_short_edges` merges vertices that export rounding split by a fraction of a micron.
2. `split_edge_contacts` drops zero-volume fins, then separates solids that touch along
   only an edge, so that every edge has exactly two faces.
3. The result is written as binary STL, which keeps float32 coordinates instead of the six
   significant digits of OpenSCAD's ASCII STL.
"""

import numpy as np
import trimesh

# Larger than weld_short_edges' tolerance, so a reload doesn't weld the copies back.
SPLIT_NUDGE = 0.01


def weld_short_edges(tm, tol: float = 1e-3):
    """Collapses edges shorter than tol, as slicers do when they import an STL.

    OpenSCAD 2021 rounds CGAL's exact coordinates when it writes an STL, which can split
    one vertex into two a fraction of a micron apart and leave a mesh open along that edge.
    """
    short = tm.edges_unique[tm.edges_unique_length < tol]
    if len(short) == 0:
        return tm
    parent = np.arange(len(tm.vertices))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in short:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[max(ra, rb)] = min(ra, rb)
    root = np.array([find(i) for i in range(len(parent))])
    f = root[tm.faces]
    keep = (f[:, 0] != f[:, 1]) & (f[:, 1] != f[:, 2]) & (f[:, 0] != f[:, 2])
    out = trimesh.Trimesh(tm.vertices, f[keep], process=False)
    out.remove_unreferenced_vertices()
    return out


def _quad_fin_faces(tm) -> list:
    """Returns the faces of quads that appear twice, once facing each way."""
    adj = tm.face_adjacency
    # STL rounding tilts the triangles of a fin 0.05 mm wide by about 0.012 radians. Four
    # faces on four vertices could also close a real tetrahedron, but not one this flat.
    flat = adj[tm.face_adjacency_angles < 0.1]
    quads = {}
    for f1, f2 in flat:
        key = tuple(np.unique(np.concatenate([tm.faces[f1], tm.faces[f2]])))
        if len(key) == 4:
            quads.setdefault(key, []).append((f1, f2))
    normals = tm.face_normals
    drop = []
    for pairs in quads.values():
        for i, p in enumerate(pairs):
            for q in pairs[i + 1:]:
                if normals[p[0]] @ normals[q[0]] < -0.99:
                    drop += [*p, *q]
    return sorted(set(drop))


def split_edge_contacts(tm):
    """Makes a mesh 2-manifold where two solids touch along an edge.

    OpenSCAD 2021's CGAL union keeps such an edge with four faces on it, which slicers
    flag as non-manifold. Around each such edge, the faces that bound one solid wedge
    become neighbours, and every vertex gets one copy for each surface fan around it.
    The shape is unchanged. Returns the new mesh and the number of edges split.
    """
    # A triangle listed twice with opposite winding is a zero-volume fin; drop both.
    faces = np.asarray(tm.faces)
    _, inv_f, count_f = np.unique(np.sort(faces, axis=1), axis=0, return_inverse=True, return_counts=True)
    keep = count_f[inv_f.ravel()] == 1
    if not keep.all():
        tm = trimesh.Trimesh(tm.vertices, faces[keep], process=False)
    # A fin can also be a flat quad whose two sides are split along different diagonals.
    quad_fins = _quad_fin_faces(tm)
    if len(quad_fins):
        keep = np.ones(len(tm.faces), dtype=bool)
        keep[quad_fins] = False
        tm = trimesh.Trimesh(tm.vertices, np.asarray(tm.faces)[keep], process=False)
    faces = np.asarray(tm.faces)
    verts = np.asarray(tm.vertices, dtype=np.float64)
    nf = len(faces)
    he = np.concatenate([faces[:, [0, 1]], faces[:, [1, 2]], faces[:, [2, 0]]])
    he_face = np.tile(np.arange(nf), 3)
    he_corner = np.concatenate([np.arange(nf) * 3 + k for k in range(3)])
    he_third = np.concatenate([faces[:, 2], faces[:, 0], faces[:, 1]])
    _, inv, counts = np.unique(np.sort(he, axis=1), axis=0, return_inverse=True, return_counts=True)
    inv = inv.ravel()
    groups = np.split(np.argsort(inv, kind="stable"), np.cumsum(counts)[:-1])
    normals = tm.face_normals

    twin = np.full(len(he), -1)
    n_split = 0
    for g in groups:
        if len(g) == 2:
            twin[g[0]], twin[g[1]] = g[1], g[0]
        elif len(g) > 2 and len(g) % 2 == 0:
            n_split += 1
            a, b = sorted(he[g[0]])
            u = verts[b] - verts[a]
            u /= np.linalg.norm(u)
            e1 = np.cross(u, [1.0, 0.0, 0.0] if abs(u[0]) < 0.9 else [0.0, 1.0, 0.0])
            e1 /= np.linalg.norm(e1)
            e2 = np.cross(u, e1)
            w = verts[he_third[g]] - verts[a]
            ang = np.arctan2(w @ e2, w @ e1)
            ring = g[np.argsort(ang)]
            k = len(ring)
            # Angles grow toward the outward normal of a face whose half-edge runs a->b,
            # so a face running b->a has its solid between it and the next face.
            start = next(i for i in range(k) if he[ring[i]][0] == b)
            for i in range(start, start + k, 2):
                h1, h2 = ring[i % k], ring[(i + 1) % k]
                twin[h1], twin[h2] = h2, h1

    parent = np.arange(nf * 3)

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[max(rx, ry)] = min(rx, ry)

    def end_corner(h):
        c = he_corner[h]
        return c - c % 3 + (c % 3 + 1) % 3

    for h in np.nonzero(twin > np.arange(len(he)))[0]:
        t = twin[h]
        h0, h1 = he_corner[h], end_corner(h)
        t0, t1 = he_corner[t], end_corner(t)
        if he[h][0] == he[t][1]:
            union(h0, t1)
            union(h1, t0)
        else:
            union(h0, t0)
            union(h1, t1)

    roots = np.array([find(c) for c in range(nf * 3)])
    _, new_index = np.unique(roots, return_inverse=True)
    new_index = new_index.ravel()
    new_verts = np.zeros((new_index.max() + 1, 3))
    new_verts[new_index] = verts[faces.ravel()]

    # STL has no vertex indices, so readers merge copies that share a position. Move
    # each copy of a split vertex into its own solid, along its fan's inward normal.
    copies = np.bincount(np.unique(np.stack([new_index, faces.ravel()], 1), axis=0)[:, 1], minlength=len(verts))
    split = np.nonzero(copies[faces.ravel()] > 1)[0]
    if len(split):
        fan_n = np.zeros_like(new_verts)
        np.add.at(fan_n, new_index[split], (normals * tm.area_faces[:, None])[split // 3])
        moved = np.unique(new_index[split])
        d = fan_n[moved]
        d /= np.maximum(np.linalg.norm(d, axis=1, keepdims=True), 1e-12)
        new_verts[moved] -= d * SPLIT_NUDGE
    out = trimesh.Trimesh(new_verts, new_index.reshape(-1, 3), process=False)
    return out, n_split


def repair_stl(path: str) -> int:
    """Welds and splits edge contacts in an OpenSCAD STL, then rewrites it as binary STL.

    Binary STL keeps float32 coordinates; OpenSCAD 2021's ASCII STL keeps six significant
    digits, which can snap two nearby edges onto each other. Returns the edges split.
    """
    tm, n_split = split_edge_contacts(weld_short_edges(trimesh.load(path, force="mesh")))
    tm.export(path, file_type="stl")
    return n_split
