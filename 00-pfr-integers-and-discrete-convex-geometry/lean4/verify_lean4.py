#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák
"""Build all 10 standalone Init-only Lean 4.34.1 modules and check MonographReadingOrderIndex.lean."""
from __future__ import annotations

import os
import pathlib
import subprocess
import sys
import tempfile

MODULES = [
    "FinitaryPrimitives",
    "SymmetryCenterZeroWrap",
    "FreimanQuotientLift",
    "ZeroWrapAndReductionCore",
    "TypeLikelihoodAndLift",
    "RationalDFTBohrPFRZ",
    "StepConcavePeelVolume",
    "DiscreteConvexRigidity",
    "BarnesWallMinimalNorm",
    "SublatticePeeling",
]


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="lean4_pfr_olean_") as tmpdir:
        env = dict(os.environ)
        sep = os.pathsep
        existing = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = tmpdir + (sep + existing if existing else "")

        for idx, mod in enumerate(MODULES, 1):
            src = here / f"{mod}.lean"
            olean = pathlib.Path(tmpdir) / f"{mod}.olean"
            print(f"[{idx:02d}/11] Building {mod}.lean ...", flush=True)
            res = subprocess.run(
                ["lean", "-o", str(olean), str(src)],
                cwd=here,
                env=env,
            )
            if res.returncode != 0:
                print(f"FAILED building {mod}.lean (exit {res.returncode})", file=sys.stderr)
                return res.returncode

        print("[11/11] Checking MonographReadingOrderIndex.lean ...", flush=True)
        res = subprocess.run(
            ["lean", str(here / "MonographReadingOrderIndex.lean")],
            cwd=here,
            env=env,
        )
        if res.returncode != 0:
            print(f"FAILED checking MonographReadingOrderIndex.lean (exit {res.returncode})", file=sys.stderr)
            return res.returncode

    print("PASS: All 10 standalone Lean 4 modules + MonographReadingOrderIndex.lean verified (0 errors).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
