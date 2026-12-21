import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");

test("vendored three.js files are present and non-empty", () => {
  for (const f of ["three.core.min.js", "three.module.min.js", "OrbitControls.js"]) {
    const p = path.join(root, "vendor", f);
    assert.ok(fs.existsSync(p), `missing vendor/${f}`);
    assert.ok(fs.statSync(p).size > 10_000, `vendor/${f} unexpectedly small`);
  }
});

test("index.html exists at root of fabio-web", () => {
  const html = fs.readFileSync(path.join(root, "index.html"), "utf8");
  assert.match(html, /Side-by-Side 3D/);
  assert.match(html, /Contact Sheet/);
  assert.match(html, /type="importmap"/);
  assert.match(html, /"three"\s*:\s*"\.\/vendor\/three\.module\.min\.js"/);
  assert.match(html, /src="\.\/src\/app\.js"/);
});
