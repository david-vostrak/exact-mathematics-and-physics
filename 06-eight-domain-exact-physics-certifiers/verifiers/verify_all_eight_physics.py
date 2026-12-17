#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostrak. Licensed under the Apache License, Version 2.0.
"""Master runner for all eight zero-float exact rational physics verifiers."""
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SCRIPTS = sorted(ROOT.glob("verify_phys*.py"))

def main() -> int:
    t_all = time.perf_counter()
    for sp in SCRIPTS:
        t0 = time.perf_counter()
        res = subprocess.run(
            [sys.executable, "-I", "-X", "utf8", "-B", "-O", "-W", "error", str(sp)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
        )
        dt = time.perf_counter() - t0
        if res.returncode != 0:
            print(f"FAIL {sp.name} (rc={res.returncode}): {res.stderr}", file=sys.stderr)
            return 1
        last = (res.stdout.strip().splitlines() or ["OK"])[-1]
        print(f"PASS {sp.name:40s} ({dt:5.3f}s) | {last}")
    print(f"ALL {len(SCRIPTS)}/{len(SCRIPTS)} PHYSICS VERIFIERS PASSED ({time.perf_counter() - t_all:.3f}s)")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
