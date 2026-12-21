#!/usr/bin/env python3
"""
Bundle modular scad/ files into a single MakerWorld Parametric Model Maker-ready
terrain_generator.scad file while preserving BOSL2 includes at the top.
"""

import os
import re

ROOT = os.path.dirname(os.path.abspath(__file__))
SCAD_DIR = os.path.join(ROOT, "scad")
MAIN_FILE = os.path.join(SCAD_DIR, "terrain_main.scad")
OUT_FILE = os.path.join(ROOT, "terrain_generator.scad")

LOCAL_INCLUDE_RE = re.compile(r'^\s*include\s*<([^>]+)>\s*$')


def bundle():
    with open(MAIN_FILE, "r", encoding="utf-8") as f:
        lines = f.readlines()

    out = [
        "// AUTO-GENERATED SINGLE-FILE MAKERWORLD BUNDLE from scad/terrain_main.scad\n",
        "// Edit modular sources under scad/ and regenerate via: python3 bundle_makerworld.py\n\n",
    ]
    for line in lines:
        m = LOCAL_INCLUDE_RE.match(line)
        if m and not m.group(1).startswith("BOSL2/"):
            rel = m.group(1)
            inc_path = os.path.join(SCAD_DIR, rel)
            out.append(f"\n// >>>>>>>>>> BEGIN BUNDLED: scad/{rel} >>>>>>>>>>\n")
            with open(inc_path, "r", encoding="utf-8") as inc:
                out.append(inc.read().rstrip() + "\n")
            out.append(f"// <<<<<<<<<< END BUNDLED: scad/{rel} <<<<<<<<<<\n\n")
        else:
            out.append(line)

    with open(OUT_FILE, "w", encoding="utf-8") as f:
        f.writelines(out)
    print(f"Bundled {OUT_FILE} ({sum(len(s) for s in out)} bytes)")


if __name__ == "__main__":
    bundle()
