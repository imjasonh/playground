import assert from "node:assert/strict";
import test from "node:test";
import {
  analyzeCode,
  completePrefix,
  highlightRust,
  lookupSymbol,
  makeRng,
} from "../src/dsl.js";

test("highlightRust highlights keywords, macros, rand draws, and units", () => {
  const html = highlightRust('let n = rand::int("n", 1..=3);\ncheck!(body, [single_shell()]);');
  assert.match(html, /class="tok-kw">let</);
  assert.match(html, /class="tok-rand">rand::int</);
  assert.match(html, /class="tok-macro">check!</);
  assert.match(html, /class="tok-string">&quot;|"n"/);
});

test("analyzeCode catches rand inside pure part() scope", () => {
  const bad = `fn x() {
    part("pure_box", 1, || {
        let w = rand::int("w", 10..=20);
        cuboid(w.mm(), 10.mm(), 10.mm())
    })
}`;
  const { diagnostics } = analyzeCode(bad);
  assert.ok(diagnostics.some((d) => d.code === "FAB001" && d.severity === "error"));
});

test("analyzeCode catches inverted rand range and unmatched delimiter", () => {
  const bad = `let x = rand::int("cols", 8..=2);\nlet b = cuboid(10.mm(), 10.mm(), 10.mm()`;
  const { diagnostics } = analyzeCode(bad);
  assert.ok(diagnostics.some((d) => d.code === "FAB002"));
  assert.ok(diagnostics.some((d) => d.code === "E0002"));
});

test("analyzeCode surfaces allow_check as warning", () => {
  const code = `allow_check("max_overhang", "bridge", || { cuboid(10.mm(), 10.mm(), 4.mm()) });`;
  const { diagnostics } = analyzeCode(code);
  assert.ok(diagnostics.some((d) => d.code === "FAB003" && d.severity === "warning"));
});

test("lookupSymbol and completePrefix provide LSP metadata", () => {
  const sym = lookupSymbol("single_shell");
  assert.ok(sym && sym.sig.includes("single_shell"));
  const hits = completePrefix("rand::");
  assert.ok(hits.length >= 4);
});

test("makeRng is deterministic per seed", () => {
  const a = makeRng(42);
  const b = makeRng(42);
  const c = makeRng(43);
  assert.equal(a(), b());
  assert.notEqual(makeRng(42)(), c());
});
