#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""
Standalone Automated Verification & Axiom Audit Driver
for the 6-Package Atomic Choice-Free Lean 4 Seed Ecosystem.

Verifies:
1. Clean `lake build` EXIT 0 for every package in topological DAG order.
2. Exact `#print axioms` output for 100% of public theorems across all 6 packages,
   written verbatim to `AXIOM_AUDIT_LOG.txt`.
3. Zero occurrences of `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`,
   `Lean.trustCompiler`, `propext`, `Quot.sound`, `sorry`, `axiom`, `native_decide`,
   or `Mathlib` imports.
4. Zero duplicate public definitions/theorems across distinct packages in the DAG.
5. SHA-256 cryptographic digest of every `.lean` source file.

Usage:
  python audit_all_atomic_packages.py               regenerate AXIOM_AUDIT_LOG.txt and audit_summary.json
  python audit_all_atomic_packages.py --check-only  read-only: compare the committed log and summary
                                                    with a fresh audit and write nothing (alias --no-write)
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent

# --check-only / --no-write: verify without modifying any tracked file (used by CI).
CHECK_ONLY = any(a in ("--check-only", "--no-write") for a in sys.argv[1:])

PACKAGES = [
    ("atomic-rat", "AtomicRat", []),
    ("atomic-matrix", "AtomicMatrix", ["atomic-rat"]),
    ("atomic-poly", "AtomicPoly", ["atomic-rat"]),
    ("atomic-transcendental", "AtomicTranscendental", ["atomic-rat"]),
    ("atomic-dynamics", "AtomicDynamics", ["atomic-rat", "atomic-matrix"]),
    ("atomic-discrete", "AtomicDiscrete", ["atomic-rat", "atomic-matrix"]),
]

FORBIDDEN_AXIOMS = [
    "Classical.choice",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "propext",
    "Quot.sound",
]

FORBIDDEN_SOURCE_PATTERNS = [
    (r"\bimport\s+Mathlib\b", "Mathlib import"),
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"^\s*axiom\s+", "axiom declaration"),
    (r"\bnative_decide\b", "native_decide"),
]


def strip_lean_comments(text: str) -> str:
    """Remove Lean block comments `/- ... -/` (non-nested/simple) and line comments `-- ...`."""
    out = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def extract_public_declarations(lean_file: Path) -> tuple[list[str], list[str]]:
    """
    Extract fully-qualified names of all public `theorem` declarations and all
    public `def`/`abbrev`/`structure`/`inductive` declarations from a `.lean` file.
    """
    text = strip_lean_comments(lean_file.read_text(encoding="utf-8"))
    ns_stack: list[str] = []
    public_theorems: list[str] = []
    public_defs: list[str] = []

    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line:
            continue

        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.']+)", line)
        if m_ns:
            for part in m_ns.group(1).split("."):
                ns_stack.append(part)
            continue

        m_end = re.match(r"^end\s+([A-Za-z0-9_.']+)", line)
        if m_end:
            parts = m_end.group(1).split(".")
            for part in reversed(parts):
                if ns_stack and ns_stack[-1] == part:
                    ns_stack.pop()
            continue

        if line.startswith("private ") or line.startswith("protected "):
            continue

        m_thm = re.match(r"^theorem\s+([A-Za-z0-9_']+)", line)
        if m_thm:
            fq = ".".join(ns_stack + [m_thm.group(1)])
            public_theorems.append(fq)
            continue

        m_def = re.match(r"^(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_']+)", line)
        if m_def:
            fq = ".".join(ns_stack + [m_def.group(1)])
            public_defs.append(fq)
            continue

    return public_theorems, public_defs


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_cmd(cmd: list[str], cwd: Path, stdin_text: str | None = None) -> tuple[int, str, str, float]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        input=stdin_text,
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
    )
    dt = time.perf_counter() - t0
    return proc.returncode, proc.stdout, proc.stderr, dt


def main() -> int:
    print("=== ATOMIC CHOICE-FREE LEAN 4 SEED ECOSYSTEM — FULL AUDIT ===")
    lean_ver_rc, lean_ver_out, _, _ = run_cmd(["lean", "--version"], ROOT)
    lake_ver_rc, lake_ver_out, _, _ = run_cmd(["lake", "--version"], ROOT)
    assert lean_ver_rc == 0 and lake_ver_rc == 0
    print(f"Toolchain: {lean_ver_out.strip()} | {lake_ver_out.strip()}")

    # 1. Clean every package first (ensuring 100% clean rebuild in DAG order)
    for pkg_dir, _, _ in PACKAGES:
        p = ROOT / pkg_dir
        rc, out, err, _ = run_cmd(["lake", "clean"], p)
        if rc != 0:
            print(f"[FAIL] lake clean failed for {pkg_dir}: {out}\n{err}")
            return 1

    all_log_lines: list[str] = []
    all_log_lines.append(f"# ATOMIC CHOICE-FREE LEAN 4 SEED — FULL COMPILER AXIOM AUDIT LOG")
    all_log_lines.append(f"# Toolchain: {lean_ver_out.strip()} | {lake_ver_out.strip()}")
    all_log_lines.append("")

    summary: dict = {
        "lean_version": lean_ver_out.strip(),
        "lake_version": lake_ver_out.strip(),
        "packages": [],
        "total_public_theorems": 0,
        "total_zero_axiom_theorems": 0,
        "total_public_defs": 0,
        "total_lean_files": 0,
        "total_loc": 0,
        "duplicate_declarations": [],
        "source_violations": [],
        "axiom_violations": [],
    }

    seen_decls: dict[str, str] = {}
    all_ok = True

    # 2. Build & audit each package in topological DAG order
    for pkg_dir, lib_name, deps in PACKAGES:
        p = ROOT / pkg_dir
        print(f"\n--- [{pkg_dir}] (deps: {deps or ['NONE']}) ---")

        # Verify lakefile.toml dependencies strictly match DAG
        lakefile_text = (p / "lakefile.toml").read_text(encoding="utf-8")
        declared_reqs = re.findall(r'name\s*=\s*"([^"]+)"', lakefile_text)
        # First match is package name, library name is also matched; check path requires explicitly
        req_blocks = re.findall(r'\[\[require\]\]\s*name\s*=\s*"([^"]+)"\s*path\s*=\s*"([^"]+)"', lakefile_text)
        req_names = [r[0] for r in req_blocks]
        if sorted(req_names) != sorted(deps):
            print(f"[FAIL] DAG mismatch in {pkg_dir}/lakefile.toml: found {req_names}, expected {deps}")
            all_ok = False

        # Clean build
        rc, out, err, build_s = run_cmd(["lake", "build"], p)
        print(f"lake build: EXIT={rc}, time={build_s:.2f}s")
        if rc != 0:
            print(out)
            print(err)
            all_ok = False
            continue

        # Collect all .lean files in this package
        lean_files = sorted(
            [f for f in p.rglob("*.lean") if ".lake" not in f.parts]
        )

        pkg_theorems: list[str] = []
        pkg_defs: list[str] = []
        pkg_files_info: list[dict] = []

        for lf in lean_files:
            rel = lf.relative_to(ROOT).as_posix()
            raw = lf.read_text(encoding="utf-8")
            loc = len(raw.splitlines())
            digest = sha256_file(lf)
            summary["total_lean_files"] += 1
            summary["total_loc"] += loc

            # Source static scan (strip comments so docstrings mentioning e.g. "zero sorry" don't false-trigger)
            stripped = strip_lean_comments(raw)
            for pat, label in FORBIDDEN_SOURCE_PATTERNS:
                if re.search(pat, stripped, flags=re.MULTILINE):
                    msg = f"{rel}: forbidden source pattern ({label})"
                    summary["source_violations"].append(msg)
                    print(f"[FAIL] {msg}")
                    all_ok = False

            thms, defs = extract_public_declarations(lf)
            pkg_theorems.extend(thms)
            pkg_defs.extend(defs)

            for dname in thms + defs:
                if dname in seen_decls and seen_decls[dname] != pkg_dir:
                    dup = f"{dname} duplicated in {seen_decls[dname]} and {pkg_dir}"
                    summary["duplicate_declarations"].append(dup)
                    print(f"[FAIL] {dup}")
                    all_ok = False
                else:
                    seen_decls[dname] = pkg_dir

            pkg_files_info.append(
                {
                    "path": rel,
                    "loc": loc,
                    "sha256": digest,
                    "public_theorems": len(thms),
                    "public_defs": len(defs),
                }
            )

        # Run `#print axioms` on EVERY SINGLE PUBLIC THEOREM in this package
        stdin_script = f"import {lib_name}\n" + "\n".join(
            f"#print axioms {t}" for t in pkg_theorems
        ) + "\n"

        arc, aout, aerr, audit_s = run_cmd(["lake", "env", "lean", "--stdin"], p, stdin_text=stdin_script)
        if arc != 0:
            print(f"[FAIL] axiom audit command failed for {pkg_dir} (EXIT={arc}):\n{aout}\n{aerr}")
            all_ok = False
            continue

        all_log_lines.append(f"## Package: {pkg_dir} ({lib_name}) — {len(pkg_theorems)} public theorems (build: {build_s:.2f}s)")
        zero_axiom_count = 0
        out_lines = [ln.strip() for ln in aout.splitlines() if ln.strip()]
        for ln in out_lines:
            all_log_lines.append(ln)
            if ln.endswith("does not depend on any axioms"):
                zero_axiom_count += 1
            else:
                for forb in FORBIDDEN_AXIOMS:
                    if forb in ln:
                        summary["axiom_violations"].append(f"[{pkg_dir}] {ln}")
                        all_ok = False
                if "depends on axioms:" in ln:
                    summary["axiom_violations"].append(f"[{pkg_dir}] {ln}")
                    all_ok = False
        all_log_lines.append("")

        if zero_axiom_count != len(pkg_theorems):
            msg = f"[{pkg_dir}] Expected {len(pkg_theorems)} zero-axiom lines, got {zero_axiom_count}"
            summary["axiom_violations"].append(msg)
            print(f"[FAIL] {msg}")
            all_ok = False
        else:
            print(f"Axiom audit: {zero_axiom_count}/{len(pkg_theorems)} public theorems literally `[]` (audit: {audit_s:.2f}s)")

        summary["total_public_theorems"] += len(pkg_theorems)
        summary["total_zero_axiom_theorems"] += zero_axiom_count
        summary["total_public_defs"] += len(pkg_defs)
        summary["packages"].append(
            {
                "name": pkg_dir,
                "library": lib_name,
                "dependencies": deps,
                "build_seconds": round(build_s, 3),
                "audit_seconds": round(audit_s, 3),
                "public_theorems": len(pkg_theorems),
                "zero_axiom_theorems": zero_axiom_count,
                "public_defs": len(pkg_defs),
                "files": pkg_files_info,
            }
        )

    if CHECK_ONLY:
        # Read-only mode (CI): never modify tracked files. Instead require that the
        # committed log and summary agree with this fresh run. Build timings and the
        # platform-specific toolchain banner are the only fields excluded.
        def _norm_log(lines: list[str]) -> list[str]:
            out = []
            for ln in lines:
                if ln.startswith("# Toolchain:"):
                    continue
                out.append(re.sub(r" \(build: [0-9.]+s\)$", "", ln.rstrip()))
            while out and out[-1] == "":
                out.pop()
            return out

        stored_log = (ROOT / "AXIOM_AUDIT_LOG.txt").read_text(encoding="utf-8").splitlines()
        if _norm_log(stored_log) != _norm_log(all_log_lines):
            fresh, stored = _norm_log(all_log_lines), _norm_log(stored_log)
            only_fresh = sorted(set(fresh) - set(stored))
            only_stored = sorted(set(stored) - set(fresh))
            print("\n[CHECK-ONLY] AXIOM_AUDIT_LOG.txt differs from the fresh audit:")
            for ln in only_fresh[:20]:
                print("  + " + ln)
            for ln in only_stored[:20]:
                print("  - " + ln)
            all_ok = False
        else:
            print("\n[CHECK-ONLY] AXIOM_AUDIT_LOG.txt matches the fresh audit (timings and toolchain banner excluded).")
        stored_sum = json.loads((ROOT / "audit_summary.json").read_text(encoding="utf-8"))
        for key in ("total_public_theorems", "total_zero_axiom_theorems", "total_public_defs", "total_lean_files", "total_loc"):
            if stored_sum.get(key) != summary.get(key):
                print(f"[CHECK-ONLY] audit_summary.json field {key}: stored {stored_sum.get(key)} != fresh {summary.get(key)}")
                all_ok = False
        print("[CHECK-ONLY] No tracked file was written.")
    else:
        # Write AXIOM_AUDIT_LOG.txt and audit_summary.json
        (ROOT / "AXIOM_AUDIT_LOG.txt").write_text("\n".join(all_log_lines) + "\n", encoding="utf-8")
        (ROOT / "audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print("\n=== FINAL AUDIT SUMMARY ===")
    print(f"Packages built:         {len(summary['packages'])}/6")
    print(f"Total .lean files:      {summary['total_lean_files']} ({summary['total_loc']} LOC)")
    print(f"Public theorems:        {summary['total_public_theorems']}")
    print(f"Literal-`[]` theorems:  {summary['total_zero_axiom_theorems']}/{summary['total_public_theorems']}")
    print(f"Public defs/types:      {summary['total_public_defs']}")
    print(f"Source violations:      {len(summary['source_violations'])}")
    print(f"Duplicate decls:        {len(summary['duplicate_declarations'])}")
    print(f"Axiom violations:       {len(summary['axiom_violations'])}")

    if not all_ok or summary["source_violations"] or summary["duplicate_declarations"] or summary["axiom_violations"]:
        print("\n[AUDIT FAILED]")
        return 1

    print("\n[AUDIT PASSED: 100% ZERO-AXIOM, ZERO-DUPLICATION, ZERO-MATHLIB]")
    return 0


if __name__ == "__main__":
    sys.exit(main())
