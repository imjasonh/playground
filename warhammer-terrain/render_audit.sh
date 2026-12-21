#!/usr/bin/env bash
# Phase 5 Automated Render & Slicer Audit for Warhammer 40k (11th Ed) BOSL2 Terrain
# Sweeps all 7 BASE_STYLEs, all 5 PIECE_TYPEs, DETAIL_MODE draft/final,
# RUIN_SEVERITY extremes, and all 4 stackable overlays (Tyranid, Jungle, Chaos, Ork).
set -euo pipefail

cd "$(dirname "$0")"

echo "==> 1. Rebuilding single-file MakerWorld bundle (terrain_generator.scad)"
python3 bundle_makerworld.py

echo "==> 2. Running 16-model BOSL2 Multi-Faction & Overlay Audit (--v7-audit)"
python3 validate_stl.py --v7-audit

echo "==> 3. Running 15-model RUIN_SEVERITY 0.0 / 0.5 / 1.0 Sweep (--severity-suite)"
python3 validate_stl.py --severity-suite

echo "==> All audits PASSED!"
