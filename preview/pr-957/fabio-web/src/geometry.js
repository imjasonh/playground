// three.js geometry builders for all 9 fabio procedural models.
// Coordinates: Z-up in fabio -> Y-up in three.js.

import * as THREE from "../vendor/three.module.min.js";

const DEFAULT_MAT = new THREE.MeshStandardMaterial({
  color: 0x6c8eb2,
  roughness: 0.55,
  metalness: 0.08,
});

const SELECTED_MAT = new THREE.MeshStandardMaterial({
  color: 0x4ea1ff,
  roughness: 0.45,
  metalness: 0.12,
});

const FAIL_MAT = new THREE.MeshStandardMaterial({
  color: 0xe6194b,
  roughness: 0.5,
  metalness: 0.05,
});

const EDGE_MAT = new THREE.LineBasicMaterial({ color: 0x1c242e, transparent: true, opacity: 0.72 });

function addPart(group, geom, x, y, z, mat, rx = 0, ry = 0, rz = 0) {
  const mesh = new THREE.Mesh(geom, mat);
  mesh.position.set(x, y, z);
  mesh.rotation.set(rx, ry, rz);
  const edges = new THREE.LineSegments(new THREE.EdgesGeometry(geom, 25), EDGE_MAT);
  mesh.add(edges);
  group.add(mesh);
  return mesh;
}

function pickMaterial(options) {
  if (options.failed) {
    return FAIL_MAT;
  }
  if (options.selected) {
    return SELECTED_MAT;
  }
  return DEFAULT_MAT;
}

/** Builds a three.js Group from exact watertight `fabio-wasm` mesh buffers. */
export function buildThreeGroupFromWasm(verts, indices, options = {}) {
  const mat = pickMaterial(options);
  const geom = new THREE.BufferGeometry();
  geom.setAttribute("position", new THREE.BufferAttribute(verts, 3));
  geom.setIndex(new THREE.BufferAttribute(indices, 1));
  geom.computeVertexNormals();
  const group = new THREE.Group();
  const mesh = new THREE.Mesh(geom, mat);
  const edges = new THREE.LineSegments(new THREE.EdgesGeometry(geom, 25), EDGE_MAT);
  mesh.add(edges);
  group.add(mesh);
  return group;
}

export function buildThreeGroup(modelId, params, options = {}) {
  const mat = pickMaterial(options);
  const group = new THREE.Group();

  switch (modelId) {
    case "drawer_handle": {
      const { spacing, standoff, gripT, legR } = params;
      const barW = spacing + 2 * legR;
      const barD = 2 * legR;
      addPart(group, new THREE.BoxGeometry(barW, barD, gripT), 0, barD * 0.5, gripT * 0.5, mat);
      for (const sx of [-1, 1]) {
        const legH = Math.max(2, standoff - gripT);
        addPart(
          group,
          new THREE.CylinderGeometry(legR, legR, legH, 24),
          sx * spacing * 0.5,
          barD * 0.5,
          gripT + legH * 0.5,
          mat,
          Math.PI * 0.5,
          0,
          0
        );
      }
      break;
    }

    case "gridfinity_bin": {
      const { ux, uy, uz, divX, labelTab } = params;
      const w = ux * 42 - 0.5;
      const d = uy * 42 - 0.5;
      const h = uz * 7;
      const wall = 2.0;
      const footH = 4.6;
      const bodyH = h - footH;
      // Stepped feet
      for (let ix = 0; ix < ux; ix++) {
        const cx = (ix - (ux - 1) * 0.5) * 42;
        for (let iy = 0; iy < uy; iy++) {
          const cz = (iy - (uy - 1) * 0.5) * 42;
          addPart(group, new THREE.BoxGeometry(36, 2.2, 36), cx, 1.1, cz, mat);
          addPart(group, new THREE.BoxGeometry(41.5, 2.4, 41.5), cx, 3.4, cz, mat);
        }
      }
      // Solid floor + 4 perimeter walls
      addPart(group, new THREE.BoxGeometry(w, 4, d), 0, footH + 2, 0, mat);
      addPart(group, new THREE.BoxGeometry(w, bodyH, wall), 0, footH + bodyH * 0.5, d * 0.5 - wall * 0.5, mat);
      addPart(group, new THREE.BoxGeometry(w, bodyH, wall), 0, footH + bodyH * 0.5, -d * 0.5 + wall * 0.5, mat);
      addPart(group, new THREE.BoxGeometry(wall, bodyH, d - 2 * wall), -w * 0.5 + wall * 0.5, footH + bodyH * 0.5, 0, mat);
      addPart(group, new THREE.BoxGeometry(wall, bodyH, d - 2 * wall), w * 0.5 - wall * 0.5, footH + bodyH * 0.5, 0, mat);
      // Dividers
      const cavW = w - 2 * wall;
      const cavD = d - 2 * wall;
      const divH = Math.max(4, h - footH - 5);
      for (let i = 1; i <= divX; i++) {
        const dx = -cavW * 0.5 + (i / (divX + 1)) * cavW;
        addPart(group, new THREE.BoxGeometry(1.6, divH, cavD), dx, footH + 4 + divH * 0.5, 0, mat);
      }
      if (labelTab) {
        addPart(group, new THREE.BoxGeometry(cavW, 2.4, 9), 0, h - 1.6, d * 0.5 - wall - 4.5, mat);
      }
      break;
    }

    case "cable_clip": {
      const { slots, cableDia, wall } = params;
      const pitch = cableDia + wall;
      const w = slots * pitch + wall;
      const d = 16;
      const h = cableDia + wall + 2;
      // Base + vertical fingers between slots
      addPart(group, new THREE.BoxGeometry(w, wall, d), 0, wall * 0.5, 0, mat);
      const pillarH = h - wall;
      for (let i = 0; i <= slots; i++) {
        const px = -w * 0.5 + wall * 0.5 + i * pitch;
        addPart(group, new THREE.BoxGeometry(wall, pillarH, d), px, wall + pillarH * 0.5, 0, mat);
      }
      // Retention lips along top edges
      for (let i = 0; i < slots; i++) {
        const cx = (i - (slots - 1) * 0.5) * pitch;
        const lipW = Math.max(0.6, cableDia * 0.14);
        addPart(group, new THREE.BoxGeometry(lipW, 1.8, d), cx - cableDia * 0.5 + lipW * 0.5, h - 0.9, 0, mat);
        addPart(group, new THREE.BoxGeometry(lipW, 1.8, d), cx + cableDia * 0.5 - lipW * 0.5, h - 0.9, 0, mat);
      }
      break;
    }

    case "phone_stand": {
      const { backH, phoneT, width, depth } = params;
      const shape = new THREE.Shape();
      shape.moveTo(-depth * 0.5, -backH * 0.5);
      shape.lineTo(depth * 0.5, -backH * 0.5);
      shape.lineTo(depth * 0.5, backH * 0.5);
      shape.closePath();
      const geom = new THREE.ExtrudeGeometry(shape, { depth: width, bevelEnabled: false });
      geom.rotateX(Math.PI * 0.5);
      geom.translate(0, width, 0);
      addPart(group, geom, 0, 0, 0, mat);
      // Highlight cradle notch
      const slotMat = new THREE.MeshStandardMaterial({ color: 0x161b23, roughness: 0.9 });
      addPart(
        group,
        new THREE.BoxGeometry(depth * 0.35, width + 0.4, Math.max(4, phoneT * 0.7)),
        depth * 0.15,
        width * 0.5,
        0,
        slotMat
      );
      break;
    }

    case "wall_hook": {
      const { width, reach, lipH, wall } = params;
      addPart(group, new THREE.BoxGeometry(wall, width, 46), -reach * 0.5, width * 0.5, 0, mat);
      addPart(group, new THREE.BoxGeometry(reach, width, wall), 0, width * 0.5, -17, mat);
      addPart(group, new THREE.BoxGeometry(wall, width, lipH), reach * 0.5 - wall * 0.5, width * 0.5, -17 + lipH * 0.5, mat);
      addPart(group, new THREE.BoxGeometry(6, width, 6), -reach * 0.5 + wall, width * 0.5, -17 + wall, mat, 0, Math.PI * 0.25, 0);
      break;
    }

    case "sd_card_holder": {
      const { sdSlots, microSlots, height } = params;
      const cols = Math.max(sdSlots, microSlots, 2);
      const w = Math.max(cols * 5.6 + 12, sdSlots > 0 ? 36 : 28);
      const d = sdSlots > 0 ? 48 : 24;
      addPart(group, new THREE.BoxGeometry(w, height, d), 0, height * 0.5, 0, mat);
      const slotMat = new THREE.MeshStandardMaterial({ color: 0x161b23, roughness: 0.95 });
      if (sdSlots > 0) {
        const sy = microSlots > 0 ? -9.5 : 0;
        for (let i = 0; i < sdSlots; i++) {
          const x = (i - (sdSlots - 1) * 0.5) * 5.6;
          addPart(group, new THREE.BoxGeometry(2.6, 1.2, 25), x, height - 0.5, sy, slotMat);
        }
      }
      const my = sdSlots > 0 ? 14 : 0;
      for (let i = 0; i < microSlots; i++) {
        const x = (i - (microSlots - 1) * 0.5) * 4.6;
        addPart(group, new THREE.BoxGeometry(1.6, 1.2, 12), x, height - 0.5, my, slotMat);
      }
      break;
    }

    case "herb_planter": {
      const { sides, baseR, height } = params;
      const topR = baseR + 8;
      const wall = 3.2;
      addPart(group, new THREE.CylinderGeometry(topR, baseR, height, sides), 0, height * 0.5, 0, mat);
      addPart(group, new THREE.CylinderGeometry(topR + 2, topR + 2, 6, sides), 0, height - 3, 0, mat);
      const innerMat = new THREE.MeshStandardMaterial({ color: 0x263241, roughness: 0.9 });
      addPart(group, new THREE.CylinderGeometry(topR - wall, baseR - wall, 1.2, sides), 0, height - 0.4, 0, innerMat);
      break;
    }

    case "headphone_hook": {
      const { cradleW, dropH, bandD, thick } = params;
      addPart(group, new THREE.BoxGeometry(34, bandD, thick), 17 - cradleW * 0.5, bandD * 0.5, dropH * 0.5, mat);
      addPart(group, new THREE.BoxGeometry(thick, bandD, dropH), -cradleW * 0.5 + thick * 0.5, bandD * 0.5, 0, mat);
      addPart(group, new THREE.BoxGeometry(cradleW, bandD, thick), 0, bandD * 0.5, -dropH * 0.5, mat);
      addPart(group, new THREE.BoxGeometry(thick, bandD, 14), cradleW * 0.5 - thick * 0.5, bandD * 0.5, -dropH * 0.5 + 7, mat);
      break;
    }

    case "pen_cup": {
      const { sides, radius, height, fluted, divided } = params;
      addPart(group, new THREE.CylinderGeometry(radius, radius, height, sides), 0, height * 0.5, 0, mat);
      const innerMat = new THREE.MeshStandardMaterial({ color: 0x263241, roughness: 0.9 });
      addPart(group, new THREE.CylinderGeometry(radius - 4.8, radius - 4.8, 1.2, sides), 0, height - 0.4, 0, innerMat);
      if (fluted) {
        const fluteMat = new THREE.MeshStandardMaterial({ color: 0x425b76, roughness: 0.65 });
        for (let i = 0; i < 12; i++) {
          const ang = (i / 12) * Math.PI * 2;
          addPart(
            group,
            new THREE.CylinderGeometry(1.8, 1.8, height - 10, 10),
            Math.cos(ang) * (radius - 0.4),
            height * 0.5 + 1,
            Math.sin(ang) * (radius - 0.4),
            fluteMat
          );
        }
      }
      if (divided) {
        const span = (radius - 4.8) * 2;
        addPart(group, new THREE.BoxGeometry(span, height - 6, 2), 0, height * 0.5 + 1, 0, mat);
        addPart(group, new THREE.BoxGeometry(2, height - 6, span), 0, height * 0.5 + 1, 0, mat);
      }
      break;
    }

    case "iphone_case": {
      const dims = [
        [68.5, 135.8, 10.7],
        [75.9, 151.9, 10.8],
        [75.8, 153.9, 11.2],
        [81.9, 167.3, 11.2],
      ];
      const d = dims[Math.max(0, Math.min(3, params.phoneModel || 0))];
      addPart(group, new THREE.BoxGeometry(d[0], 1.8, d[1]), 0, 0.9, 0, mat);
      addPart(group, new THREE.BoxGeometry(d[0], d[2], 1.8), 0, d[2] * 0.5, d[1] * 0.5 - 0.9, mat);
      addPart(group, new THREE.BoxGeometry(d[0], d[2], 1.8), 0, d[2] * 0.5, -d[1] * 0.5 + 0.9, mat);
      addPart(group, new THREE.BoxGeometry(1.8, d[2], d[1]), d[0] * 0.5 - 0.9, d[2] * 0.5, 0, mat);
      addPart(group, new THREE.BoxGeometry(1.8, d[2], d[1]), -d[0] * 0.5 + 0.9, d[2] * 0.5, 0, mat);
      break;
    }

    case "warhammer_terrain": {
      const h = params.shattered ? 96 : 122;
      addPart(group, new THREE.BoxGeometry(130, h, 7.2), 0, h * 0.5, -38, mat);
      addPart(group, new THREE.BoxGeometry(7.2, h * 0.85, 92), -61, h * 0.425, 4, mat);
      if (params.archetype !== 2) {
        addPart(group, new THREE.BoxGeometry(68, 4, 42), 14, 2, 16, mat);
      }
      break;
    }

    default:
      addPart(group, new THREE.BoxGeometry(30, 16, 20), 0, 8, 0, mat);
  }

  return group;
}

/** Exports a three.js Group to an ASCII STL string for direct slicer download. */
export function groupToStl(group) {
  group.updateMatrixWorld(true);
  const lines = ["solid fabio_model"];
  const a = new THREE.Vector3();
  const b = new THREE.Vector3();
  const c = new THREE.Vector3();
  const ab = new THREE.Vector3();
  const ac = new THREE.Vector3();
  const n = new THREE.Vector3();

  group.traverse((obj) => {
    if (!obj.isMesh || !obj.geometry) {
      return;
    }
    const geom = obj.geometry.index ? obj.geometry.toNonIndexed() : obj.geometry;
    const pos = geom.getAttribute("position");
    if (!pos) {
      return;
    }
    for (let i = 0; i < pos.count; i += 3) {
      a.fromBufferAttribute(pos, i).applyMatrix4(obj.matrixWorld);
      b.fromBufferAttribute(pos, i + 1).applyMatrix4(obj.matrixWorld);
      c.fromBufferAttribute(pos, i + 2).applyMatrix4(obj.matrixWorld);
      ab.subVectors(b, a);
      ac.subVectors(c, a);
      n.crossVectors(ab, ac).normalize();
      lines.push(`  facet normal ${n.x.toFixed(5)} ${n.y.toFixed(5)} ${n.z.toFixed(5)}`);
      lines.push("    outer loop");
      lines.push(`      vertex ${a.x.toFixed(4)} ${a.y.toFixed(4)} ${a.z.toFixed(4)}`);
      lines.push(`      vertex ${b.x.toFixed(4)} ${b.y.toFixed(4)} ${b.z.toFixed(4)}`);
      lines.push(`      vertex ${c.x.toFixed(4)} ${c.y.toFixed(4)} ${c.z.toFixed(4)}`);
      lines.push("    endloop");
      lines.push("  endfacet");
    }
  });
  lines.push("endsolid fabio_model");
  return lines.join("\n");
}
