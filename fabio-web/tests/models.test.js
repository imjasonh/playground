import assert from "node:assert/strict";
import test from "node:test";
import { MODEL_LIST } from "../src/models.js";

test("all 9 procedural models produce valid bounded output across seeds 0..20", () => {
  assert.equal(MODEL_LIST.length, 9);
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
