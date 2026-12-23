// Turn uploaded files (loose .scad files and .zip archives) into a project.
// Anything that isn't .scad, such as a README.md, is skipped.

import { isIgnoredPath, isScadPath, normalizePath, pickTargets, validateProject } from './scad.js';
import { readZip } from './zip.js';

const decoder = new TextDecoder();

// `uploads` are File-like: { name, arrayBuffer() }, with an optional
// webkitRelativePath when the browser picked a whole directory.
export async function projectFromUploads(uploads) {
  const files = {};
  const skipped = [];
  for (const upload of uploads) {
    const name = upload.webkitRelativePath || upload.name;
    if (/\.zip$/i.test(name)) {
      const entries = await readZip(await upload.arrayBuffer(), (p) => {
        if (isScadPath(normalizePath(p) ?? '')) {
          return true;
        }
        if (!p.endsWith('/') && !isIgnoredPath(p)) {
          skipped.push(p);
        }
        return false;
      });
      for (const { path, data } of entries) {
        const clean = normalizePath(path);
        if (clean) {
          files[clean] = decoder.decode(data);
        }
      }
    } else if (isScadPath(name)) {
      const clean = normalizePath(name);
      if (clean) {
        files[clean] = decoder.decode(await upload.arrayBuffer());
      }
    } else {
      skipped.push(name);
    }
  }
  const project = validateProject(files);
  return { files: project, targets: pickTargets(project), skipped };
}
