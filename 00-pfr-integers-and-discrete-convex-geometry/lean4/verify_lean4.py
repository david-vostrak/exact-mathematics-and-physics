#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák
"""Build all 14 standalone Init-only Lean 4.34.1 modules (10 monograph-core modules
imported by MonographReadingOrderIndex.lean plus 4 companion pure-Init modules) and
check MonographReadingOrderIndex.lean (15 build/check steps total)."""
from __future__ import annotations

import os
import pathlib
import subprocess
import sys
import tempfile

CORE_MODULES = [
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

COMPANION_MODULES = [
    "Mod2RankAndProperization",
    "ClusterRectificationAndMatrixFisher",
    "SpectralF2LaplacianAndL4Doubling",
    "StrongPFRInterleavedLyapunov",
]


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    total = len(CORE_MODULES) + 1 + len(COMPANION_MODULES)
    step = 0
    with tempfile.TemporaryDirectory(prefix="lean4_pfr_olean_") as tmpdir:
        env = dict(os.environ)
        sep = os.pathsep
        existing = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = tmpdir + (sep + existing if existing else "")

        for mod in CORE_MODULES:
            step += 1
            src = here / f"{mod}.lean"
            olean = pathlib.Path(tmpdir) / f"{mod}.olean"
            print(f"[{step:02d}/{total:02d}] Building core module {mod}.lean ...", flush=True)
            res = subprocess.run(
                ["lean", "-o", str(olean), str(src)],
                cwd=here,
                env=env,
            )
            if res.returncode != 0:
                print(f"FAILED building {mod}.lean (exit {res.returncode})", file=sys.stderr)
                return res.returncode

        step += 1
        print(
            f"[{step:02d}/{total:02d}] Checking MonographReadingOrderIndex.lean (10 core imports) ...",
            flush=True,
        )
        res = subprocess.run(
            ["lean", str(here / "MonographReadingOrderIndex.lean")],
            cwd=here,
            env=env,
        )
        if res.returncode != 0:
            print(
                f"FAILED checking MonographReadingOrderIndex.lean (exit {res.returncode})",
                file=sys.stderr,
            )
            return res.returncode

        for mod in COMPANION_MODULES:
            step += 1
            src = here / f"{mod}.lean"
            olean = pathlib.Path(tmpdir) / f"{mod}.olean"
            print(f"[{step:02d}/{total:02d}] Building companion module {mod}.lean ...", flush=True)
            res = subprocess.run(
                ["lean", "-o", str(olean), str(src)],
                cwd=here,
                env=env,
            )
            if res.returncode != 0:
                print(f"FAILED building {mod}.lean (exit {res.returncode})", file=sys.stderr)
                return res.returncode

    print(
        f"PASS: All {len(CORE_MODULES)} monograph-core modules + "
        f"MonographReadingOrderIndex.lean + {len(COMPANION_MODULES)} companion pure-Init "
        f"modules verified ({total}/{total} steps, 0 errors)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
