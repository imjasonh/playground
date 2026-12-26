import assert from "node:assert/strict";
import test from "node:test";
import { parseCodeOverrides } from "../src/dsl.js";
import { MODEL_LIST, MODELS } from "../src/models.js";

test("all 11 procedural models produce valid bounded output across seeds 0..20", () => {
  assert.equal(MODEL_LIST.length, 11);
  for (const model of MODEL_LIST) {
    assert.ok(model.code.includes("random_part"), `${model.id} should include random_part`);
    for (let seed = 0; seed < 20; seed++) {
      const p = model.sample(seed);
      const r = model.validate(p);
      assert.equal(r.bounds.length, 3);
      assert.ok(r.bounds.every((v) => v > 0), `${model.id} seed ${seed} bounds must be positive`);
      assert.ok(r.volume > 0, `${model.id} seed ${seed} volume must be positive`);
      assert.ok(r.passed, `${model.id} seed ${seed} should pass all checks: ${JSON.stringify(r.checks)}`);
      assert.ok(model.formatChoice(p).length > 0);
    }
  }
});

test("live code overrides change sampled parameters and bounds immediately", () => {
  const handleOv = parseCodeOverrides(`
    let spacing_mm = 160.mm();
    let standoff = 40.mm();
  `);
  const hpBase = MODELS.drawer_handle.sample(0);
  const hpEdit = MODELS.drawer_handle.sample(0, handleOv);
  assert.equal(hpEdit.spacing, 160);
  assert.equal(hpEdit.standoff, 40);
  assert.notEqual(
    MODELS.drawer_handle.validate(hpEdit).bounds[0],
    MODELS.drawer_handle.validate(hpBase).bounds[0]
  );

  const binOv = parseCodeOverrides(`
    let units_x = 3;
    let magnets = true;
  `);
  const bpEdit = MODELS.gridfinity_bin.sample(0, binOv);
  assert.equal(bpEdit.ux, 3);
  assert.equal(bpEdit.magnets, true);
  assert.ok(MODELS.gridfinity_bin.validate(bpEdit).bounds[0] >= 120);

  const clipOv = parseCodeOverrides(`
    let slots = 5;
  `);
  const cpEdit = MODELS.cable_clip.sample(0, clipOv);
  assert.equal(cpEdit.slots, 5);
  assert.ok(
    MODELS.cable_clip.validate(cpEdit).bounds[0] >
      MODELS.cable_clip.validate(MODELS.cable_clip.sample(0)).bounds[0]
  );

  const caseOv = parseCodeOverrides(`
    let phone_model = 3;
    let pattern = 1;
    let magsafe = true;
  `);
  const icEdit = MODELS.iphone_case.sample(0, caseOv);
  assert.equal(icEdit.phoneModel, 3);
  assert.equal(icEdit.pattern, 1);
  assert.equal(icEdit.magsafe, true);
  assert.ok(MODELS.iphone_case.validate(icEdit).bounds[1] > 160);
});
