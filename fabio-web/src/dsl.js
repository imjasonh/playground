// Pure-JS Rust / fabio DSL lexer, syntax highlighter, live diagnostic analyzer,
// and LSP-style hover/autocomplete symbol database.

export const FABIO_SYMBOLS = [
  {
    name: "cuboid",
    kind: "fn",
    sig: "pub fn cuboid(x: Length, y: Length, z: Length) -> Solid",
    doc: "Creates a centered axis-aligned solid box with OriginalID provenance.",
  },
  {
    name: "cuboid_void",
    kind: "fn",
    sig: "pub fn cuboid_void(x: Length, y: Length, z: Length) -> Void",
    doc: "Creates a centered axis-aligned negative cutout box.",
  },
  {
    name: "keepout_box",
    kind: "fn",
    sig: "pub fn keepout_box(x: Length, y: Length, z: Length) -> KeepOut",
    doc: "Creates a protected clearance envelope omitted from 3MF export.",
  },
  {
    name: "cylinder",
    kind: "fn",
    sig: "pub fn cylinder(radius: Length, height: Length) -> Solid",
    doc: "Creates a centered cylinder along Z.",
  },
  {
    name: "cylinder_tapered",
    kind: "fn",
    sig: "pub fn cylinder_tapered(r_low: Length, r_high: Length, height: Length, segments: i32) -> Solid",
    doc: "Creates a centered tapered cylinder or polygonal prism along Z.",
  },
  {
    name: "hole",
    kind: "fn",
    sig: "pub fn hole(radius: Length, height: Length) -> Void",
    doc: "Creates a cylindrical Void cutout along Z.",
  },
  {
    name: "sphere",
    kind: "fn",
    sig: "pub fn sphere(radius: Length) -> Solid",
    doc: "Creates a sphere centered at the origin.",
  },
  {
    name: "extrude",
    kind: "fn",
    sig: "pub fn extrude(section: &CrossSection, height: Length) -> Solid",
    doc: "Extrudes a solved 2D CrossSection vertically along +Z.",
  },
  {
    name: "part",
    kind: "fn",
    sig: "pub fn part<K: Hash>(name: &str, args: K, f: impl FnOnce() -> Solid) -> Solid",
    doc: "Memoizes a deterministic pure part. Calling fabio::rand::* inside panics.",
  },
  {
    name: "random_part",
    kind: "fn",
    sig: "pub fn random_part<R>(name: &str, f: impl FnOnce() -> R) -> R",
    doc: "Opens a path-scoped stochastic decision frame managed by ChoiceTape.",
  },
  {
    name: "allow_check",
    kind: "fn",
    sig: "pub fn allow_check<R>(check_name: &str, reason: &str, f: impl FnOnce() -> R) -> R",
    doc: "Attaches a scoped suppression reported transparently in fab verify.",
  },
  {
    name: "check!",
    kind: "macro",
    sig: "check!(body, [single_shell(), no_hanging_islands(), ...])",
    doc: "Registers Tier-1 signed-margin FDM verification checks against a shape.",
  },
  {
    name: "single_shell",
    kind: "check",
    sig: "pub const fn single_shell() -> CheckKind",
    doc: "Verifies the manifold consists of exactly 1 connected shell.",
  },
  {
    name: "no_floating_shells",
    kind: "check",
    sig: "pub const fn no_floating_shells() -> CheckKind",
    doc: "Verifies every disconnected shell contacts the build bed at z = layer_h * 0.5.",
  },
  {
    name: "no_hanging_islands",
    kind: "check",
    sig: "pub const fn no_hanging_islands() -> CheckKind",
    doc: "Bottom-up 2D slice sweep catching mid-air keystones and floating bases.",
  },
  {
    name: "max_overhang",
    kind: "check",
    sig: "pub const fn max_overhang(deg: Angle) -> CheckKind",
    doc: "Flags downward-facing triangles steeper than `deg` from vertical.",
  },
  {
    name: "min_bed_contact",
    kind: "check",
    sig: "pub const fn min_bed_contact(area: Area) -> CheckKind",
    doc: "Verifies cross-sectional bed adhesion area at z = 0.05 mm.",
  },
  {
    name: "min_clearance",
    kind: "check",
    sig: "pub fn min_clearance(other: impl Shape, min: Length) -> CheckKind",
    doc: "parry3d-f64 BVH minimum distance plus overlap volume check in Assembly space.",
  },
  {
    name: "keepout_disjoint",
    kind: "check",
    sig: "pub const fn keepout_disjoint() -> CheckKind",
    doc: "Verifies solids do not intrude into any protected KeepOut volume.",
  },
  {
    name: "min_wall_thickness",
    kind: "check",
    sig: "pub const fn min_wall_thickness(mm: Length) -> CheckKind",
    doc: "Inward face-centroid BVH raycasts supplemented by 2D slice erosion.",
  },
  {
    name: "rand::int",
    kind: "rand",
    sig: "pub fn int(label: &str, range: RangeInclusive<i64>) -> i64",
    doc: "Draws a quantized discrete integer in `range` (inclusive).",
  },
  {
    name: "rand::step",
    kind: "rand",
    sig: "pub fn step(label: &str, range: RangeInclusive<Length>, step: Length) -> Length",
    doc: "Draws a discrete fixed-point Length in `range` stepping by `step`.",
  },
  {
    name: "rand::walls",
    kind: "rand",
    sig: "pub fn walls(label: &str, range: RangeInclusive<i64>) -> Length",
    doc: "Draws a multiple of the active printer's nozzle diameter.",
  },
  {
    name: "rand::layers",
    kind: "rand",
    sig: "pub fn layers(label: &str, range: RangeInclusive<i64>) -> Length",
    doc: "Draws a multiple of the active printer's layer height.",
  },
  {
    name: "rand::bool",
    kind: "rand",
    sig: "pub fn bool(label: &str) -> bool",
    doc: "Draws a discrete boolean (false / true).",
  },
  {
    name: "rand::choose",
    kind: "rand",
    sig: "pub fn choose<T: Copy>(label: &str, items: &[T]) -> T",
    doc: "Draws one item from a finite slice.",
  },
  {
    name: "LayoutSolver",
    kind: "type",
    sig: "struct LayoutSolver (kasuari)",
    doc: "3D axis-aligned linear layout solver with minimal unsatisfiable core extraction.",
  },
  {
    name: "Sketch2d",
    kind: "type",
    sig: "struct Sketch2d (sketch-solver)",
    doc: "2D nonlinear geometric sketch solver lowering closed loops to CrossSection.",
  },
  {
    name: "Assembly",
    kind: "type",
    sig: "struct Assembly",
    doc: "In-use mating coordinate space for keepout_disjoint and min_clearance checks.",
  },
  {
    name: "Plate",
    kind: "type",
    sig: "struct Plate",
    doc: "Build-bed coordinate space for printability invariants and Core 3MF export.",
  },
  {
    name: "Solid",
    kind: "type",
    sig: "struct Solid(NodeId) // Copy",
    doc: "Printed material volume handle implementing trait Shape.",
  },
  {
    name: "Void",
    kind: "type",
    sig: "struct Void(NodeId) // Copy",
    doc: "Negative cutout handle; subtracting with zero overlap warns UnusedCutout.",
  },
  {
    name: "KeepOut",
    kind: "type",
    sig: "struct KeepOut(NodeId) // Copy",
    doc: "Protected clearance envelope checked for disjointness in Assembly space.",
  },
];

const KNOWN_CHECKS = new Set([
  "single_shell",
  "no_floating_shells",
  "no_hanging_islands",
  "max_overhang",
  "min_bed_contact",
  "min_clearance",
  "keepout_disjoint",
  "min_wall_thickness",
]);

const RUST_KEYWORDS = new Set([
  "fn", "let", "mut", "const", "pub", "use", "struct", "enum", "impl", "trait",
  "if", "else", "for", "in", "while", "loop", "match", "return", "true", "false",
  "as", "mod", "where", "type", "ref", "self", "Self", "super", "crate",
]);

const FABIO_TYPES = new Set([
  "Solid", "Void", "KeepOut", "Datum", "FaceRef", "FaceDir", "Align", "Bed",
  "Length", "Angle", "Area", "Volume", "Printer", "Assembly", "Plate",
  "BuildOutput", "RigidTransform", "Placement", "OnBed", "LayoutSolver",
  "Sketch2d", "Axis", "Along", "Vec", "Option", "Result", "Some", "None", "Ok", "Err",
]);

export function escapeHtml(s) {
  return s
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;");
}

/** Tokenizes and highlights Rust/fabio source code to safe HTML. */
export function highlightRust(code) {
  const re =
    /(\/\/[^\n]*|"(?:\\.|[^"\\])*"|\b\d+(?:\.\d+)?(?:\.(?:mm|mm2|mm3|um|cm|deg)\(\))?|\bcheck!|\brand::[a-z_]+|\b[A-Za-z_][A-Za-z0-9_]*)/g;
  let out = "";
  let last = 0;
  let m;
  while ((m = re.exec(code)) !== null) {
    out += escapeHtml(code.slice(last, m.index));
    const tok = m[0];
    if (tok.startsWith("//")) {
      out += `<span class="tok-comment">${escapeHtml(tok)}</span>`;
    } else if (tok.startsWith('"')) {
      out += `<span class="tok-string">${escapeHtml(tok)}</span>`;
    } else if (/^\d/.test(tok)) {
      out += `<span class="tok-number">${escapeHtml(tok)}</span>`;
    } else if (tok === "check!") {
      out += `<span class="tok-macro">${escapeHtml(tok)}</span>`;
    } else if (tok.startsWith("rand::")) {
      out += `<span class="tok-rand">${escapeHtml(tok)}</span>`;
    } else if (RUST_KEYWORDS.has(tok)) {
      out += `<span class="tok-kw">${escapeHtml(tok)}</span>`;
    } else if (FABIO_TYPES.has(tok)) {
      out += `<span class="tok-type">${escapeHtml(tok)}</span>`;
    } else if (code[re.lastIndex] === "(") {
      out += `<span class="tok-fn">${escapeHtml(tok)}</span>`;
    } else {
      out += escapeHtml(tok);
    }
    last = re.lastIndex;
  }
  out += escapeHtml(code.slice(last));
  return out;
}

/**
 * Runs fast client-side static diagnostics over fabio Rust source code.
 * Returns { diagnostics: [{ line, col, endCol, severity, code, message, help }] }.
 */
export function analyzeCode(code) {
  const diagnostics = [];
  const lines = code.split("\n");

  // 1. Delimiter balance check across whole buffer.
  const stack = [];
  const pairs = { "(": ")", "{": "}", "[": "]" };
  const closers = { ")": "(", "}": "{", "]": "[" };
  let inStr = false;
  for (let li = 0; li < lines.length; li++) {
    const line = lines[li];
    for (let ci = 0; ci < line.length; ci++) {
      const ch = line[ci];
      if (!inStr && ch === "/" && line[ci + 1] === "/") {
        break;
      }
      if (ch === '"' && line[ci - 1] !== "\\") {
        inStr = !inStr;
        continue;
      }
      if (inStr) {
        continue;
      }
      if (pairs[ch]) {
        stack.push({ ch, line: li + 1, col: ci + 1 });
      } else if (closers[ch]) {
        const top = stack.pop();
        if (!top || top.ch !== closers[ch]) {
          diagnostics.push({
            line: li + 1,
            col: ci + 1,
            endCol: ci + 2,
            severity: "error",
            code: "E0001",
            message: `unmatched closing delimiter '${ch}'`,
            help: top ? `expected '${pairs[top.ch]}' for opening '${top.ch}' at line ${top.line}` : "remove the extra delimiter",
          });
        }
      }
    }
  }
  for (const open of stack) {
    diagnostics.push({
      line: open.line,
      col: open.col,
      endCol: open.col + 1,
      severity: "error",
      code: "E0002",
      message: `unclosed delimiter '${open.ch}'`,
      help: `add matching '${pairs[open.ch]}'`,
    });
  }

  // 2. Semantic fabio rules: pure part() containing rand::*, inverted ranges,
  //    allow_check transparency notes, and unknown checks in check!(...).
  let pureDepth = 0;
  let braceDepth = 0;
  let pureStartDepth = -1;

  for (let li = 0; li < lines.length; li++) {
    const raw = lines[li];
    const trimmed = raw.trim();
    if (trimmed.startsWith("//")) {
      continue;
    }

    if (/\bpart\s*\(/.test(raw) && !/\brandom_part\s*\(/.test(raw)) {
      if (pureDepth === 0) {
        pureStartDepth = braceDepth;
      }
      pureDepth++;
    }

    const randMatch = raw.match(/\brand::(int|step|walls|layers|bool|choose)\b/);
    if (randMatch && pureDepth > 0) {
      const col = randMatch.index + 1;
      diagnostics.push({
        line: li + 1,
        col,
        endCol: col + randMatch[0].length,
        severity: "error",
        code: "FAB001",
        message: `\`${randMatch[0]}\` called inside pure \`part(...)\` scope`,
        help: "wrap stochastic draws in `random_part(\"name\", || { ... })` instead",
      });
    }

    // Check inverted integer ranges: rand::int("x", 6..=3)
    const intRange = raw.match(/rand::(?:int|walls|layers)\s*\([^,]+,\s*(-?\d+)\.\.=(-?\d+)\)/);
    if (intRange) {
      const lo = Number(intRange[1]);
      const hi = Number(intRange[2]);
      if (hi < lo) {
        const col = intRange.index + 1;
        diagnostics.push({
          line: li + 1,
          col,
          endCol: col + intRange[0].length,
          severity: "error",
          code: "FAB002",
          message: `inverted range ${lo}..=${hi} in \`rand\` draw`,
          help: `swap bounds to ${hi}..=${lo}`,
        });
      }
    }

    // Surface allow_check suppressions transparently.
    const allowMatch = raw.match(/\ballow_check\s*\(\s*"([^"]+)"/);
    if (allowMatch) {
      const col = allowMatch.index + 1;
      diagnostics.push({
        line: li + 1,
        col,
        endCol: col + allowMatch[0].length,
        severity: "warning",
        code: "FAB003",
        message: `active check suppression \`allow_check("${allowMatch[1]}")\``,
        help: "suppressions are reported transparently in `fab verify`",
      });
    }

    // Check unknown check names inside check! blocks / lines.
    const checkCalls = raw.matchAll(/\b([a-z_][a-z0-9_]*)\s*\(/g);
    if (trimmed.endsWith("),") && raw.includes("    ")) {
      for (const cm of checkCalls) {
        const fnName = cm[1];
        if (
          fnName.endsWith("_shell") ||
          fnName.endsWith("_shells") ||
          fnName.endsWith("_islands") ||
          fnName.startsWith("max_") ||
          fnName.startsWith("min_") ||
          fnName.endsWith("_disjoint")
        ) {
          if (!KNOWN_CHECKS.has(fnName)) {
            const col = cm.index + 1;
            diagnostics.push({
              line: li + 1,
              col,
              endCol: col + fnName.length,
              severity: "warning",
              code: "FAB004",
              message: `unknown check \`${fnName}()\``,
              help: `known checks: ${Array.from(KNOWN_CHECKS).join(", ")}`,
            });
          }
        }
      }
    }

    // Zero or negative cuboid/cylinder dimensions.
    const zeroDim = raw.match(/\b(?:cuboid|cylinder|hole|cube)\s*\([^)]*\b0(?:\.0+)?\.mm\(\)/);
    if (zeroDim) {
      const col = zeroDim.index + 1;
      diagnostics.push({
        line: li + 1,
        col,
        endCol: col + zeroDim[0].length,
        severity: "error",
        code: "FAB005",
        message: "zero-length primitive dimension produces empty/invalid geometry",
        help: "use a positive millimeter value (e.g., `2.0.mm()`)",
      });
    }

    for (const ch of raw) {
      if (ch === "{") {
        braceDepth++;
      } else if (ch === "}") {
        braceDepth = Math.max(0, braceDepth - 1);
        if (pureDepth > 0 && braceDepth <= pureStartDepth) {
          pureDepth--;
          if (pureDepth === 0) {
            pureStartDepth = -1;
          }
        }
      }
    }
  }

  return { diagnostics };
}

/** Finds LSP-style hover documentation for the symbol under cursor. */
export function lookupSymbol(word) {
  if (!word) {
    return null;
  }
  return (
    FABIO_SYMBOLS.find((s) => s.name === word) ||
    FABIO_SYMBOLS.find((s) => s.name.endsWith(`::${word}`)) ||
    null
  );
}

/** Returns autocomplete candidates matching the current prefix. */
export function completePrefix(prefix) {
  if (!prefix) {
    return FABIO_SYMBOLS.slice(0, 12);
  }
  const low = prefix.toLowerCase();
  return FABIO_SYMBOLS.filter(
    (s) => s.name.toLowerCase().startsWith(low) || s.name.toLowerCase().includes(low)
  ).slice(0, 10);
}

/** Deterministic PRNG (Mulberry32) used for reproducible browser seed flipping. */
export function makeRng(seed) {
  let state = (seed >>> 0) || 1;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

export function pickInt(rng, lo, hi) {
  return lo + Math.floor(rng() * (hi - lo + 1));
}

export function pickStep(rng, lo, hi, step) {
  const count = Math.floor((hi - lo) / step + 1e-9) + 1;
  return Number((lo + Math.floor(rng() * count) * step).toFixed(3));
}

export function pickChoice(rng, items) {
  return items[Math.floor(rng() * items.length)];
}

/**
 * Extracts live parameter overrides from edited `fabio` Rust code so changes
 * made in the browser sidebar immediately drive the 3D preview and checks.
 *
 * Returns `{ scalars: Map<string, number>, bools: Map<string, boolean>, ranges: Map<string, object>, lists: Map<string, number[]> }`.
 */
export function parseCodeOverrides(code) {
  const scalars = new Map();
  const bools = new Map();
  const ranges = new Map();
  const lists = new Map();

  for (const rawLine of code.split("\n")) {
    const line = rawLine.replace(/\/\/.*$/, "").trim();
    if (!line) {
      continue;
    }

    // let x = rand::choose("label", &[64, 96, 128]);
    let m = line.match(
      /^let\s+(?:mut\s+)?([a-z_][a-z0-9_]*)\s*=\s*rand::choose\s*\(\s*"([^"]+)"\s*,\s*&\[([^\]]+)\]\s*\)/
    );
    if (m) {
      const vals = m[3]
        .split(",")
        .map((s) => Number(s.trim()))
        .filter((n) => Number.isFinite(n));
      if (vals.length > 0) {
        lists.set(m[1], vals);
        lists.set(m[2], vals);
      }
      continue;
    }

    // let x = rand::step("label", 24.mm()..=32.mm(), 4.mm());
    m = line.match(
      /^let\s+(?:mut\s+)?([a-z_][a-z0-9_]*)\s*=\s*rand::step\s*\(\s*"([^"]+)"\s*,\s*(-?\d+(?:\.\d+)?)(?:\.mm\(\))?\.\.=(-?\d+(?:\.\d+)?)(?:\.mm\(\))?\s*,\s*(\d+(?:\.\d+)?)(?:\.mm\(\))?\s*\)/
    );
    if (m) {
      const lo = Number(m[3]);
      const hi = Number(m[4]);
      const step = Number(m[5]);
      if (Number.isFinite(lo) && Number.isFinite(hi) && Number.isFinite(step) && step > 0 && hi >= lo) {
        const entry = { lo, hi, step };
        ranges.set(m[1], entry);
        ranges.set(m[2], entry);
      }
      continue;
    }

    // let x = rand::int("label", 1..=3); / rand::walls(...) / rand::layers(...)
    m = line.match(
      /^let\s+(?:mut\s+)?([a-z_][a-z0-9_]*)\s*=\s*rand::(?:int|walls|layers)\s*\(\s*"([^"]+)"\s*,\s*(-?\d+)\.\.=(-?\d+)\s*\)/
    );
    if (m) {
      const lo = Number(m[3]);
      const hi = Number(m[4]);
      if (Number.isFinite(lo) && Number.isFinite(hi) && hi >= lo) {
        const entry = { lo, hi, step: 1 };
        ranges.set(m[1], entry);
        ranges.set(m[2], entry);
      }
      continue;
    }

    // let x = true; / let x = false;
    m = line.match(/^let\s+(?:mut\s+)?([a-z_][a-z0-9_]*)\s*=\s*(true|false)\s*;/);
    if (m) {
      bools.set(m[1], m[2] === "true");
      continue;
    }

    // let x = 42.mm(); / let x = 42.5;
    m = line.match(
      /^let\s+(?:mut\s+)?([a-z_][a-z0-9_]*)\s*=\s*(-?\d+(?:\.\d+)?)(?:\.(?:mm|cm|um|deg)\(\))?\s*;/
    );
    if (m) {
      const val = Number(m[2]);
      if (Number.isFinite(val)) {
        scalars.set(m[1], val);
      }
    }
  }

  return { scalars, bools, ranges, lists };
}

export function resolveInt(rng, ov, names, lo, hi) {
  for (const name of names) {
    if (ov?.scalars?.has(name)) {
      return Math.round(ov.scalars.get(name));
    }
    if (ov?.ranges?.has(name)) {
      const r = ov.ranges.get(name);
      return pickInt(rng, Math.round(r.lo), Math.round(r.hi));
    }
  }
  return pickInt(rng, lo, hi);
}

export function resolveStep(rng, ov, names, lo, hi, step) {
  for (const name of names) {
    if (ov?.scalars?.has(name)) {
      return ov.scalars.get(name);
    }
    if (ov?.ranges?.has(name)) {
      const r = ov.ranges.get(name);
      return pickStep(rng, r.lo, r.hi, r.step);
    }
  }
  return pickStep(rng, lo, hi, step);
}

export function resolveChoice(rng, ov, names, items) {
  for (const name of names) {
    if (ov?.scalars?.has(name)) {
      return ov.scalars.get(name);
    }
    if (ov?.lists?.has(name) && ov.lists.get(name).length > 0) {
      return pickChoice(rng, ov.lists.get(name));
    }
  }
  return pickChoice(rng, items);
}

export function resolveBool(rng, ov, names) {
  for (const name of names) {
    if (ov?.bools?.has(name)) {
      return ov.bools.get(name);
    }
  }
  return rng() >= 0.5;
}
