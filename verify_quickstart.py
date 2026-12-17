#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák
"""Offline quickstart verifier (< 20 s, Python 3 stdlib only, zero floats).

Checks:
  1. SHA-256 integrity of 00-pfr-integers-and-discrete-convex-geometry/ against SHA256SUMS.txt
     (or every tracked file in SHA256SUMS.txt when --full-hash is passed).
  2. Fast exact-arithmetic Python verifiers for the flagship PFR(Z)
     and discrete convex geometry monograph (Sections 4-9 & Paper 12).
  3. The eight-domain exact rational physics certifier suite (8/8 domains).
"""
from __future__ import annotations

import argparse
import hashlib
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_manifest(manifest: pathlib.Path, prefix: str | None) -> tuple[bool, str]:
    if not manifest.is_file():
        return False, f"missing {manifest.name}"
    checked = 0
    for raw in manifest.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            return False, f"malformed manifest line: {line[:80]}"
        expected = parts[0].lower()
        rel = parts[1].lstrip("*").replace("\\", "/")
        if rel.startswith("./"):
            rel = rel[2:]
        if prefix is not None and not rel.startswith(prefix):
            continue
        target = manifest.parent.joinpath(rel)
        if not target.is_file():
            return False, f"missing file: {rel}"
        actual = sha256_file(target)
        if actual != expected:
            return False, f"SHA-256 mismatch: {rel}"
        checked += 1
    if checked == 0:
        return False, f"no entries matched prefix {prefix!r}"
    scope = f"prefix '{prefix}'" if prefix is not None else "full repository"
    return True, f"{checked} files matched ({scope})"


def run_verifier(cmd: list[str], cwd: pathlib.Path) -> tuple[bool, int, str]:
    t0 = time.monotonic_ns()
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    ms = (time.monotonic_ns() - t0) // 1_000_000
    ok = proc.returncode == 0
    if ok:
        return True, ms, f"PASS ({ms} ms)"
    err = (proc.stderr.strip() or proc.stdout.strip()).replace("\n", " | ")
    return False, ms, f"FAIL (exit {proc.returncode}, {ms} ms): {err[:220]}"


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Offline exact-arithmetic quickstart verifier (zero floats)."
    )
    parser.add_argument(
        "--full-hash",
        action="store_true",
        help="Verify every entry in SHA256SUMS.txt (default: 00-pfr-integers-and-discrete-convex-geometry/).",
    )
    args = parser.parse_args()

    t_start = time.monotonic_ns()
    py = [sys.executable, "-I", "-B", "-u"]
    results: list[tuple[str, bool, str]] = []

    manifest_prefix = None if args.full_hash else "00-pfr-integers-and-discrete-convex-geometry/"
    ok_hash, msg_hash = verify_manifest(ROOT.joinpath("SHA256SUMS.txt"), manifest_prefix)
    results.append(("SHA-256 manifest check", ok_hash, msg_hash))

    fast_verifiers = [
        (
            "Flagship Sec 4: M-ary universal embedding",
            "00-pfr-integers-and-discrete-convex-geometry/verifiers/sec04_mary_universal_lift_klogk_verify.py",
        ),
        (
            "Flagship Sec 5: Rational DFT & Bohr closure",
            "00-pfr-integers-and-discrete-convex-geometry/verifiers/sec05_rational_dft_bohr_closure_verify.py",
        ),
        (
            "Flagship Sec 6: General symmetric Cov-LLL",
            "00-pfr-integers-and-discrete-convex-geometry/verifiers/sec06_general_symmetric_covlll_verify.py",
        ),
        (
            "Flagship Sec 7: Reverse Minkowski bounds",
            "00-pfr-integers-and-discrete-convex-geometry/verifiers/sec07_zero_c2_reverse_minkowski_verify.py",
        ),
        (
            "Flagship Sec 8: Barnes-Wall barrier & parity",
            "00-pfr-integers-and-discrete-convex-geometry/verifiers/sec08_bw_ambient_barrier_parity_verify.py",
        ),
        (
            "Flagship Paper 12: Interleaved Lyapunov & spectral core (8/8)",
            "00-pfr-integers-and-discrete-convex-geometry/verifiers/verify_12_strong_pfr_interleaved_lyapunov.py",
        ),
        (
            "Flagship Paper 12: Half-space w<=1 & non-comm gates (6/6)",
            "00-pfr-integers-and-discrete-convex-geometry/verifiers/verify_12_halfspace_w_le_1_and_noncomm.py",
        ),
        (
            "Flagship Paper 12: Holonomy & odd s-rank (6/6)",
            "00-pfr-integers-and-discrete-convex-geometry/verifiers/verify_12_holonomy_and_odd_srank.py",
        ),
        (
            "Eight-domain exact physics (8/8)",
            "06-eight-domain-exact-physics-certifiers/verifiers/verify_all_eight_physics.py",
        ),
    ]

    for label, rel_script in fast_verifiers:
        script_path = ROOT.joinpath(rel_script)
        if not script_path.is_file():
            results.append((label, False, f"missing {rel_script}"))
            continue
        ok, _ms, detail = run_verifier(py + [str(script_path)], cwd=script_path.parent)
        results.append((label, ok, detail))

    total_ms = (time.monotonic_ns() - t_start) // 1_000_000
    width = max(len(lbl) for lbl, _, _ in results) + 2
    failed = 0
    for lbl, ok, detail in results:
        status = "PASS" if ok else "FAIL"
        print(f"[{status}] {lbl:<{width}} {detail}")
        if not ok:
            failed += 1

    print(f"\nQuickstart summary: {len(results) - failed}/{len(results)} PASS in {total_ms} ms.")
    if failed:
        return 1

    print("\nAdditional full offline verification commands:")
    print("  Flagship Lean 4 index:    python -I -B 00-pfr-integers-and-discrete-convex-geometry/lean4/verify_lean4.py")
    print("  Atomic Lean 4 seed (406): python -I -X utf8 -B 02-atomic-lean4/audit_all_atomic_packages.py --check-only")
    print("  Quantum physics (10/10):  python -I -X utf8 -B -W error 03-quantum-physics-certifiers/verify_all_physics.py")
    print("  Full SHA-256 manifest:    python -I -B -u verify_quickstart.py --full-hash")
    print("  Historical .ots (8b2dc54): git show 8b2dc54:SHA256SUMS.txt > SHA256SUMS.8b2dc54.txt && ots verify OPENTIMESTAMPS/SHA256SUMS.txt.ots -f SHA256SUMS.8b2dc54.txt")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
