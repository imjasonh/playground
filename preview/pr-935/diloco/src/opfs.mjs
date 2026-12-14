// OPFS Checkpoint Manager:
// - Caches immutable `base_v1.bin` once in Origin Private File System (OPFS)
// - Applies incremental `delta_t.bin` (`DLCOPTCH`) patches in-place into a
//   working `Float32Array` buffer without re-downloading `base_v1.bin`
// - Gracefully falls back to an in-memory map in Node tests or restricted tabs

import { decodeFp16Blob, MAGIC_BASE, MAGIC_PATCH } from "./quant.mjs";

export class OpfsCheckpointStore {
  constructor(rootDirProvider = null) {
    this._rootDirProvider = rootDirProvider;
    this._memory = new Map();
    this._usingOpfs = false;
  }

  get usingOpfs() {
    return this._usingOpfs;
  }

  async _getDir() {
    if (this._rootDirProvider) {
      this._usingOpfs = true;
      return this._rootDirProvider();
    }
    if (typeof navigator !== "undefined" && navigator.storage?.getDirectory) {
      const root = await navigator.storage.getDirectory();
      this._usingOpfs = true;
      return root.getDirectoryHandle("diloco-checkpoints", { create: true });
    }
    this._usingOpfs = false;
    return null;
  }

  async putBytes(name, bytes) {
    const u8 = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
    const dir = await this._getDir();
    if (!dir) {
      this._memory.set(name, new Uint8Array(u8));
      return;
    }
    const fh = await dir.getFileHandle(name, { create: true });
    const writable = await fh.createWritable();
    await writable.write(u8);
    await writable.close();
  }

  async getBytes(name) {
    const dir = await this._getDir();
    if (!dir) {
      return this._memory.get(name) ?? null;
    }
    try {
      const fh = await dir.getFileHandle(name);
      const file = await fh.getFile();
      return new Uint8Array(await file.arrayBuffer());
    } catch {
      return null;
    }
  }

  /**
   * Ensure `base_v1.bin` is cached in OPFS, fetching via `fetcher` only on a cache miss.
   */
  async loadOrFetchBase(version, fetcher) {
    const key = `base_${version}.bin`;
    let bytes = await this.getBytes(key);
    let cacheHit = true;
    if (!bytes) {
      cacheHit = false;
      bytes = await fetcher();
      await this.putBytes(key, bytes);
    }
    const { header, weights } = decodeFp16Blob(bytes, MAGIC_BASE);
    return { header, weights, cacheHit, byteLength: bytes.byteLength };
  }

  /**
   * Apply a `delta_t.bin` (`DLCOPTCH`) patch onto a cached `baseWeights` array
   * in-place into `target` (or a freshly allocated Float32Array).
   */
  applyPatchInPlace(baseWeights, patchBytes, target = null) {
    const { header, weights: patch } = decodeFp16Blob(patchBytes, MAGIC_PATCH);
    if (patch.length !== baseWeights.length) {
      throw new Error(
        `patch length mismatch: got ${patch.length}, expected ${baseWeights.length}`
      );
    }
    const out = target && target.length === baseWeights.length
      ? target
      : new Float32Array(baseWeights.length);
    for (let i = 0; i < baseWeights.length; i++) {
      out[i] = baseWeights[i] + patch[i];
    }
    return { step: header.step, weights: out };
  }
}
