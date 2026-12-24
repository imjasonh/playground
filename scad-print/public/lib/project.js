// Turn uploaded files (loose .scad files and .zip archives) into a project.
// Anything that isn't .scad, such as a README.md, is skipped.

import { MAX_FILES, MAX_FILE_BYTES, MAX_PROJECT_BYTES, isIgnoredPath, isScadPath, normalizePath, pickTargets, validateProject } from './scad.js';
import { readZip } from './zip.js';

const decoder = new TextDecoder();

// `uploads` are File-like: { name, arrayBuffer() }, with an optional
// webkitRelativePath when the browser picked a whole directory.
export async function projectFromUploads(uploads) {
  const files = {};
  const skipped = [];
  // Limits across every upload, so many zips can't add up to more than one.
  let count = 0;
  let bytes = 0;
  const add = (path, data) => {
    if (++count > MAX_FILES) {
      throw new Error(`more than ${MAX_FILES} .scad files`);
    }
    bytes += data.byteLength;
    if (bytes > MAX_PROJECT_BYTES) {
      throw new Error(`the project's files add up to more than ${MAX_PROJECT_BYTES} bytes`);
    }
    files[path] = decoder.decode(data);
  };
  for (const upload of uploads) {
    const name = upload.webkitRelativePath || upload.name;
    if (/\.zip$/i.test(name)) {
      const limits = { maxEntryBytes: MAX_FILE_BYTES, maxEntries: Math.max(1, MAX_FILES - count), maxTotalBytes: Math.max(1, MAX_PROJECT_BYTES - bytes) };
      const entries = await readZip(await upload.arrayBuffer(), (p) => {
        if (isScadPath(normalizePath(p) ?? '')) {
          return true;
        }
        if (!p.endsWith('/') && !isIgnoredPath(p)) {
          skipped.push(p);
        }
        return false;
      }, limits);
      for (const { path, data } of entries) {
        const clean = normalizePath(path);
        if (clean) {
          add(clean, data);
        }
      }
    } else if (isScadPath(name)) {
      const clean = normalizePath(name);
      if (clean) {
        if (upload.size > MAX_FILE_BYTES) {
          throw new Error(`${clean}: larger than ${MAX_FILE_BYTES} bytes`);
        }
        add(clean, new Uint8Array(await upload.arrayBuffer()));
      }
    } else {
      skipped.push(name);
    }
  }
  const project = validateProject(files);
  return { files: project, targets: pickTargets(project), skipped };
}
