"""Command line: `python3 -m printcheck FILE.stl`."""

import argparse
import sys

from printcheck.check import check_stl


def main() -> int:
    ap = argparse.ArgumentParser(prog="printcheck", description="Repair and check STL files for FDM printing.")
    ap.add_argument("stl", nargs="+", help="STL files to check")
    ap.add_argument("--expected-parts", type=int, default=1, help="separate solids each file must hold")
    ap.add_argument("--max-bed", type=float, default=220.0, help="largest X or Y extent in mm; 0 skips the check")
    ap.add_argument("--no-repair", action="store_true", help="check the file as it is; the default rewrites it repaired")
    args = ap.parse_args()

    failed = 0
    for path in args.stl:
        issues = check_stl(path, args.expected_parts, args.max_bed, repair=not args.no_repair)
        print(f"{'FAIL' if issues else 'ok  '} {path}" + (f": {' '.join(issues[:8])}" if issues else ""))
        failed += bool(issues)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
