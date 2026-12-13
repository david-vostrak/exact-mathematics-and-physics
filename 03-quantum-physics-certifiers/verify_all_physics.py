#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák
"""
One-command cold runner for all ten pure-stdlib zero-float physics & chemistry certifiers.

Executes every standalone exact-rational verifier in isolated Python mode
(`python -I -X utf8 -B -W error`) and prints a summary table with exact runtimes
and exit codes. Returns EXIT 0 if and only if 100% of verifiers pass.
"""

from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent

VERIFIERS = [
    (
        "TFIM-3D C_33 R2 5-pt Lambda [5.0208, 5.4180]",
        "tfim-3d-ising-5p0208-5p4180",
        "verify_wallbreaker_r2_zero_float.py",
        [],
    ),
    (
        "TFIM-3D Lambda-SL UB (C_27<=5.4250, C_33<=5.4200)",
        "tfim-3d-lambda-simon-lieb",
        "verify_wallbreaker_r2_zero_float.py",
        [],
    ),
    (
        "TFIM-3D Ehrenfest-Deflated LB (h_c >= 5.00)",
        "tfim-3d-ehrenfest-5plus",
        "verify_tfim3d_5plus_zero_float.py",
        [],
    ),
    (
        "Quantum Chemistry VT-6 Reduced-Support T2",
        "quantum-chemistry-2rdm",
        "verify_vt6_zero_float.py",
        ["--test-mutations"],
    ),
    (
        "Quantum Chemistry VT-6B Multireference Curves + BeH2",
        "quantum-chemistry-2rdm",
        "verify_vt6b_zero_float.py",
        ["--test-mutations"],
    ),
    (
        "Quantum Chemistry VT-6C K8/K10 Split-Valence",
        "quantum-chemistry-2rdm",
        "verify_vt6c_zero_float.py",
        ["--test-mutations"],
    ),
    (
        "2D Hubbard VT-PHYS-1 DQG+T1+T2 Hardened",
        "hubbard-2d-3d",
        "verify_vt_phys1_hubbard.py",
        [],
    ),
    (
        "Reduced-Support Energy Witnesses (K18/K25 & Models)",
        "reduced-support-energy-witness",
        "verify_reduced_support_energy_witness.py",
        [],
    ),
    (
        "Yang-Mills VT-5 Excited Spectral Crossover",
        "yang-mills-mass-gaps",
        "verify_vt5_zero_float.py",
        [],
    ),
    (
        "Yang-Mills VT-PHYS-2 D=3 SU(3) & SU(2) D=2 Gap",
        "yang-mills-mass-gaps",
        "verify_vt_phys2_ym.py",
        [],
    ),
]


def main() -> int:
    print("=== EXACT-RATIONAL ZERO-FLOAT PHYSICS & CHEMISTRY CERTIFIER SUITE ===")
    print(f"Python: {sys.version.splitlines()[0]}")
    print("Mode:   python -I -X utf8 -B -W error")
    print("")

    results: list[tuple[str, str, int, float]] = []
    t_suite_start = time.perf_counter()
    all_ok = True

    for label, subdir, script, extra_args in VERIFIERS:
        work_dir = ROOT.joinpath(subdir)
        script_path = work_dir.joinpath(script)
        cmd = [sys.executable, "-I", "-X", "utf8", "-B", "-W", "error", str(script_path)] + extra_args
        print(f"--- [{subdir}/{script}] {label} ---", flush=True)
        t0 = time.perf_counter()
        proc = subprocess.run(
            cmd,
            cwd=str(work_dir),
            text=True,
            encoding="utf-8",
            errors="replace",
            capture_output=True,
        )
        dt = time.perf_counter() - t0
        status = "PASS" if proc.returncode == 0 else "FAIL"
        print(f"  Result: {status} (EXIT={proc.returncode}, {dt:.2f}s)", flush=True)
        if proc.returncode != 0:
            all_ok = False
            print("  --- STDOUT (tail) ---")
            for ln in proc.stdout.splitlines()[-30:]:
                print("   ", ln)
            print("  --- STDERR (tail) ---")
            for ln in proc.stderr.splitlines()[-30:]:
                print("   ", ln)
        results.append((label, f"{subdir}/{script}", proc.returncode, dt))

    total_s = time.perf_counter() - t_suite_start
    passed = sum(1 for _, _, rc, _ in results if rc == 0)

    print("\n" + "=" * 96)
    print(f"{'Status':<6} | {'Time':>7} | {'Script':<54} | {'Certificate Suite'}")
    print("-" * 96)
    for label, rel, rc, dt in results:
        st = "PASS" if rc == 0 else f"E={rc}"
        print(f"{st:<6} | {dt:6.2f}s | {rel:<54} | {label}")
    print("-" * 96)
    print(f"SUMMARY: {passed}/{len(results)} PASSED | TOTAL WALL TIME: {total_s:.2f}s | EXIT={0 if all_ok else 1}")
    print("=" * 96)

    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
