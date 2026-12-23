// One three.js viewport for every rendered STL. OpenSCAD is Z-up, so the
// camera is too; models sit on a 220 mm plate, Slant 3D's build volume.
import * as THREE from 'three';
import { OrbitControls } from './vendor/OrbitControls.js';

const PLATE_MM = 220;
const GAP_MM = 10;

export function parseStl(buffer) {
  const view = new DataView(buffer);
  const count = buffer.byteLength >= 84 ? view.getUint32(80, true) : 0;
  if (buffer.byteLength === 84 + count * 50) {
    const positions = new Float32Array(count * 9);
    for (let i = 0; i < count; i++) {
      const base = 84 + i * 50 + 12;
      for (let j = 0; j < 9; j++) {
        positions[i * 9 + j] = view.getFloat32(base + j * 4, true);
      }
    }
    return geometryFrom(positions);
  }
  const text = new TextDecoder().decode(buffer);
  const nums = [...text.matchAll(/vertex\s+(\S+)\s+(\S+)\s+(\S+)/g)].flatMap((m) => [Number(m[1]), Number(m[2]), Number(m[3])]);
  return geometryFrom(new Float32Array(nums));
}

function geometryFrom(positions) {
  const geometry = new THREE.BufferGeometry();
  geometry.setAttribute('position', new THREE.BufferAttribute(positions, 3));
  geometry.computeVertexNormals();
  geometry.computeBoundingBox();
  return geometry;
}

export function dimensions(geometry) {
  const size = new THREE.Vector3();
  geometry.boundingBox.getSize(size);
  return { x: size.x, y: size.y, z: size.z };
}

export class Viewer {
  constructor(container) {
    this.container = container;
    this.renderer = new THREE.WebGLRenderer({ antialias: true, alpha: true });
    this.renderer.setPixelRatio(Math.min(devicePixelRatio, 2));
    container.appendChild(this.renderer.domElement);

    this.scene = new THREE.Scene();
    this.camera = new THREE.PerspectiveCamera(40, 1, 0.5, 5000);
    this.camera.up.set(0, 0, 1);
    this.controls = new OrbitControls(this.camera, this.renderer.domElement);
    this.controls.enableDamping = true;

    this.scene.add(new THREE.HemisphereLight(0xf2f6ff, 0x3a4150, 1.2));
    const key = new THREE.DirectionalLight(0xffffff, 1.6);
    key.position.set(1, -1.5, 2.5);
    this.scene.add(key);
    const rim = new THREE.DirectionalLight(0xbfd4ff, 0.6);
    rim.position.set(-2, 2, 1);
    this.scene.add(rim);

    const grid = new THREE.GridHelper(PLATE_MM, 22, 0x7d8797, 0x3b4250);
    grid.rotation.x = Math.PI / 2;
    grid.material.transparent = true;
    grid.material.opacity = 0.45;
    this.scene.add(grid);

    this.models = new THREE.Group();
    this.scene.add(this.models);

    new ResizeObserver(() => this.resize()).observe(container);
    this.resize();
    this.frame = this.frame.bind(this);
    requestAnimationFrame(this.frame);
  }

  resize() {
    const w = this.container.clientWidth;
    const h = this.container.clientHeight;
    if (w === 0 || h === 0) {
      return;
    }
    this.renderer.setSize(w, h);
    this.camera.aspect = w / h;
    this.camera.updateProjectionMatrix();
  }

  frame() {
    this.controls.update();
    this.renderer.render(this.scene, this.camera);
    requestAnimationFrame(this.frame);
  }

  // Lay the given geometries out left to right on the plate and frame them.
  show(items) {
    this.models.clear();
    let x = 0;
    const placed = [];
    for (const { geometry, color } of items) {
      const box = geometry.boundingBox;
      const size = new THREE.Vector3();
      box.getSize(size);
      const mesh = new THREE.Mesh(
        geometry,
        new THREE.MeshStandardMaterial({ color: color ?? 0x4f8cff, metalness: 0.05, roughness: 0.55, side: THREE.DoubleSide }),
      );
      mesh.position.set(x - box.min.x, -(box.min.y + box.max.y) / 2, -box.min.z);
      this.models.add(mesh);
      placed.push(size);
      x += size.x + GAP_MM;
    }
    const width = Math.max(0, x - GAP_MM);
    this.models.position.x = -width / 2;

    const bounds = new THREE.Box3().setFromObject(this.models);
    if (bounds.isEmpty()) {
      return;
    }
    const center = new THREE.Vector3();
    const extent = new THREE.Vector3();
    bounds.getCenter(center);
    bounds.getSize(extent);
    const radius = Math.max(extent.length() / 2, 10);
    const distance = radius / Math.sin(THREE.MathUtils.degToRad(this.camera.fov / 2)) * 1.1;
    this.controls.target.copy(center);
    this.camera.position.copy(center).add(new THREE.Vector3(0.9, -1.4, 1.0).normalize().multiplyScalar(distance));
    this.camera.near = distance / 100;
    this.camera.far = distance * 20;
    this.camera.updateProjectionMatrix();
  }
}
