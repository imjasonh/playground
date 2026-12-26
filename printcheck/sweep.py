"""Checks many random draws of each case and reports the failures.

A project supplies one function for each case. The function renders and checks one draw and
returns its issue codes. The harness draws seeds and severities, runs the draws in
processes, prints failures as they arrive, keeps failing STLs, and can rerun only the draws
that failed before.

    def check_wall(draw: Draw, out_dir: str) -> list[str]:
        ...

    sys.exit(run_sweep({"wall": check_wall}, count=100, out_dir="/tmp/sweep"))

Check functions must be defined at module level so that worker processes can import them.
"""

import json
import os
import random
import time
from collections.abc import Callable, Mapping
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import asdict, dataclass


@dataclass(frozen=True)
class Draw:
    """One random draw of a case. `sev` runs from 0 to 1."""

    case: str
    idx: int
    seed: int
    sev: float

    @property
    def tag(self) -> str:
        return f"{self.case}_i{self.idx:03d}_s{self.seed}_v{int(round(self.sev * 100)):03d}"


CheckFn = Callable[[Draw, str], list[str]]


def draw_all(cases: list[str], count: int, rng_seed: int = 1) -> list[Draw]:
    """Draws `count` seeds and severities for each case.

    The first two draws of a case are severity 0 and 1, and the rest are uniform between.
    Every case consumes the same random numbers, so a run of one case checks the draws that
    a run of all cases gives it.
    """
    rng = random.Random(rng_seed)
    draws = []
    for case in cases:
        for i in range(count):
            sev = [0.0, 1.0][i] if i < 2 else round(rng.uniform(0, 1), 2)
            draws.append(Draw(case, i, rng.randint(1, 9999), sev))
    return draws


def _run(fn: CheckFn, draw: Draw, out_dir: str) -> dict:
    try:
        issues = fn(draw, out_dir)
    except Exception as e:  # noqa: BLE001 a crash in a check is a finding, not a harness failure
        issues = [f"error:{e}"]
    return {**asdict(draw), "tag": draw.tag, "issues": issues}


def run_sweep(
    checks: Mapping[str, CheckFn],
    count: int = 100,
    out_dir: str = "/tmp/printcheck_sweep",
    jobs: int | None = None,
    rng_seed: int = 1,
    only: list[str] | None = None,
    rerun: str | None = None,
) -> int:
    """Runs the sweep and returns 0 when every draw passes, and 1 otherwise.

    `only` limits the run to some cases. `rerun` is the path of an earlier `results.json`;
    only its failing draws run again. Results go to `out_dir/results.json`.
    """
    os.makedirs(out_dir, exist_ok=True)
    wanted = only or list(checks)
    draws = [d for d in draw_all(list(checks), count, rng_seed) if d.case in wanted]
    if rerun:
        with open(rerun) as f:
            failed = {(r["case"], r["idx"]) for r in json.load(f) if r["issues"]}
        draws = [d for d in draws if (d.case, d.idx) in failed]

    t0 = time.time()
    results = []
    with ProcessPoolExecutor(jobs or os.cpu_count() or 4) as ex:
        futs = [ex.submit(_run, checks[d.case], d, out_dir) for d in draws]
        for n, fut in enumerate(as_completed(futs), 1):
            r = fut.result()
            results.append(r)
            if r["issues"]:
                print(f"FAIL {r['tag']}: {' '.join(r['issues'][:6])}", flush=True)
            if n % 50 == 0:
                print(f"... {n}/{len(draws)} in {time.time() - t0:.0f}s", flush=True)

    print()
    for case in wanted:
        rs = [r for r in results if r["case"] == case]
        print(f"{case:24s} {len(rs) - sum(bool(r['issues']) for r in rs):3d}/{len(rs)} valid")
    with open(os.path.join(out_dir, "results.json"), "w") as f:
        json.dump(sorted(results, key=lambda r: (r["case"], r["idx"])), f, indent=1)
    failed_n = sum(bool(r["issues"]) for r in results)
    print(f"\n{len(results) - failed_n}/{len(results)} valid in {time.time() - t0:.0f}s; details in {out_dir}/results.json")
    return 1 if failed_n else 0
