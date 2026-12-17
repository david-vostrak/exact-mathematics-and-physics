# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Standalone Init-only Lean 4.34.1 verification suite for 05-choice-free-entropy-and-pfr.

Verifies all seven Init-only Lean 4 packages (zero Mathlib, zero Classical.choice,
zero sorry, zero native_decide):
  1. Static soundness & Apache-2.0 license scan across all .lean and .toml files.
  2. Sequential `lake build` across all seven packages in dependency order.
  3. Exhaustive `#print axioms` kernel audit of every public theorem.
  4. Adversarial negative tamper suite (all tampers must be rejected by the Lean kernel).

Usage:
  python3 verify_all_lean4.py [--clean] [--json verify_all_lean4_results.json]
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent

PACKAGES = [
    ("w8_abelian_tower", "AbelianTowerCore", ["Sub5FarkasSlot", "F2SpaceV8", "Z4AndStep2ExtensionBridge", "AbelianTowerCore"]),
    ("w10_entropy_bridge", "EntropyBridgeW10", ["EntropyBridgeW10"]),
    ("w11_zero_defect_shannon", "ZeroDefectShannonW11", ["ZeroDefectShannonW11"]),
    ("matus_nonpolyhedral", "MatusNonPolyhedralW7", ["MatusNonPolyhedralW7"]),
    ("pair_decrement_certs", "PairDecrementCerts", ["PairDecrementCerts"]),
    ("kl_split_certs", "KlSplitCerts", ["KlSplitCerts"]),
    ("nonabelian_farkas", "NonAbelianCentralFarkas", ["NonAbelianCentralFarkas"]),
]

ALLOWED_AXIOMS = {"propext", "Quot.sound"}

FORBIDDEN_CODE = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "axiom_decl": re.compile(r"^\s*axiom\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "implemented_by": re.compile(r"\bimplemented_by\b"),
    "Classical": re.compile(r"\bClassical\b"),
    "Mathlib": re.compile(r"\bMathlib\b"),
    "Real": re.compile(r"\bReal\b"),
    "Float": re.compile(r"\bFloat\b"),
    "grind": re.compile(r"\bgrind\b"),
}

PUB_THM_RE = re.compile(r"^(?!\s*private\b)\s*theorem\s+([A-Za-z_][A-Za-z0-9_'.]*)")
NS_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)")
NS_END_RE = re.compile(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_'.]*)")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if in_str:
            c = src[i]
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
        elif depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i] == '"':
                in_str = True
                out.append('"')
                i += 1
            elif src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def parse_lake_roots(lakefile: Path) -> list[str]:
    txt = lakefile.read_text(encoding="utf-8")
    m = re.search(r"roots\s*=\s*\[(.*?)\]", txt, re.S)
    if not m:
        return []
    return re.findall(r'"([A-Za-z0-9_]+)"', m.group(1))


def extract_public_theorems(lean_file: Path) -> list[str]:
    code = strip_lean_comments(lean_file.read_text(encoding="utf-8"))
    ns_stack: list[str] = []
    out: list[str] = []
    for ln in code.splitlines():
        m_open = NS_OPEN_RE.match(ln)
        if m_open:
            ns_stack.append(m_open.group(1))
            continue
        m_end = NS_END_RE.match(ln)
        if m_end:
            target = m_end.group(1)
            if ns_stack and ns_stack[-1] == target:
                ns_stack.pop()
            continue
        m_thm = PUB_THM_RE.match(ln)
        if m_thm:
            name = m_thm.group(1)
            full = ".".join(ns_stack + [name]) if ns_stack else name
            out.append(full)
    return out


def run_cmd(cmd: list[str], cwd: Path) -> dict:
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env,
        check=False,
    )
    dt = round(time.perf_counter() - t0, 3)
    return {
        "rc": proc.returncode,
        "seconds": dt,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
    }


def static_scan() -> dict:
    total_violations = 0
    checked_files = 0
    issues = []
    for pkg_dir, _, _ in PACKAGES:
        pdir = ROOT / pkg_dir
        for f in sorted(pdir.rglob("*")):
            if f.is_dir() or ".lake" in f.parts:
                continue
            if f.suffix == ".toml":
                checked_files += 1
                first = f.read_text(encoding="utf-8").splitlines()[:1]
                if not first or "SPDX-License-Identifier: Apache-2.0" not in first[0]:
                    total_violations += 1
                    issues.append({"file": str(f.relative_to(ROOT)), "issue": "missing_apache_spdx"})
            elif f.suffix == ".lean":
                checked_files += 1
                raw = f.read_text(encoding="utf-8")
                lines = raw.splitlines()
                if not lines or lines[0].strip() != "-- SPDX-License-Identifier: Apache-2.0":
                    total_violations += 1
                    issues.append({"file": str(f.relative_to(ROOT)), "issue": "missing_apache_spdx"})
                code = strip_lean_comments(raw)
                for lineno, ln in enumerate(code.splitlines(), 1):
                    for k, rx in FORBIDDEN_CODE.items():
                        if rx.search(ln):
                            total_violations += 1
                            issues.append({
                                "file": str(f.relative_to(ROOT)),
                                "line": lineno,
                                "issue": f"forbidden:{k}",
                            })
    return {
        "checked_files": checked_files,
        "total_violations": total_violations,
        "issues": issues,
    }


def build_packages(clean: bool) -> dict:
    if clean:
        for pkg_dir, _, _ in PACKAGES:
            run_cmd(["lake", "clean"], ROOT / pkg_dir)
    results = {}
    for pkg_dir, _, _ in PACKAGES:
        pdir = ROOT / pkg_dir
        roots = parse_lake_roots(pdir / "lakefile.toml")
        pkg_t0 = time.perf_counter()
        pkg_rc = 0
        pkg_errs = []
        batch_size = 4
        for i in range(0, len(roots), batch_size):
            batch = roots[i : i + batch_size]
            r = run_cmd(["lake", "build"] + batch, pdir)
            if r["rc"] != 0:
                pkg_rc = r["rc"]
                pkg_errs.append((r["stderr"] + "\n" + r["stdout"]).strip()[-400:])
                break
        dt = round(time.perf_counter() - pkg_t0, 3)
        results[pkg_dir] = {
            "rc": pkg_rc,
            "modules": len(roots),
            "seconds": dt,
            "error_tail": pkg_errs[-1] if pkg_errs else "",
        }
        print(f"  build {pkg_dir}: rc={pkg_rc} modules={len(roots)} ({dt}s)", flush=True)
    return results


def audit_axioms() -> dict:
    per_pkg = {}
    total_thms = 0
    total_missing = 0
    total_bad = 0
    breakdown = {"none": 0, "propext": 0, "propext_quot": 0, "other": 0}
    all_bad = []
    all_missing = []

    for pkg_dir, _, imports in PACKAGES:
        pdir = ROOT / pkg_dir
        roots = parse_lake_roots(pdir / "lakefile.toml")
        thms: list[str] = []
        for mod in roots:
            f = pdir / f"{mod}.lean"
            if f.exists():
                thms.extend(extract_public_theorems(f))
        with tempfile.TemporaryDirectory() as td:
            probe = Path(td) / "AxiomProbe.lean"
            body = "".join(f"import {m}\n" for m in imports) + "".join(f"#print axioms {t}\n" for t in thms)
            probe.write_text(body, encoding="utf-8", newline="\n")
            r = run_cmd(["lake", "env", "lean", str(probe)], pdir)
        joined = " ".join((r["stdout"] + "\n" + r["stderr"]).split())
        found = dict(re.findall(r"'(\S+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", joined))
        pkg_bd = {"none": 0, "propext": 0, "propext_quot": 0, "other": 0}
        pkg_missing = []
        pkg_bad = []
        for t in thms:
            a = found.get(t)
            if a is None:
                pkg_missing.append(t)
                continue
            if a == "does not depend on any axioms":
                pkg_bd["none"] += 1
                continue
            axs = {x.strip() for x in a.split("[", 1)[1].rstrip("]").split(",") if x.strip()}
            if axs - ALLOWED_AXIOMS:
                pkg_bad.append({"theorem": t, "axioms": sorted(axs)})
                pkg_bd["other"] += 1
            elif axs == {"propext"}:
                pkg_bd["propext"] += 1
            else:
                pkg_bd["propext_quot"] += 1
        total_thms += len(thms)
        total_missing += len(pkg_missing)
        total_bad += len(pkg_bad)
        for k in breakdown:
            breakdown[k] += pkg_bd[k]
        all_missing.extend(f"{pkg_dir}:{t}" for t in pkg_missing)
        all_bad.extend({**b, "package": pkg_dir} for b in pkg_bad)
        per_pkg[pkg_dir] = {
            "rc": r["rc"],
            "seconds": r["seconds"],
            "theorems": len(thms),
            "missing": len(pkg_missing),
            "violations": len(pkg_bad),
            "breakdown": pkg_bd,
        }
        print(f"  axioms {pkg_dir}: {len(thms)} thms, missing={len(pkg_missing)}, bad={len(pkg_bad)}, {pkg_bd}", flush=True)

    return {
        "total_theorems": total_thms,
        "total_missing": total_missing,
        "total_violations": total_bad,
        "breakdown": breakdown,
        "missing": all_missing,
        "violations": all_bad,
        "per_package": per_pkg,
    }


def run_tampers() -> dict:
    tests = []

    # 1. Staged standalone negative tamper files
    standalone = [
        ("T1_pair_decrement_eta19_tamper", "pair_decrement_certs",
         ROOT / "pair_decrement_certs" / "tampers" / "PairDecrementEta19Tamper.lean"),
        ("T2_f3_neg_base_tamper", "pair_decrement_certs",
         ROOT / "pair_decrement_certs" / "tampers" / "F3NegBaseTamper.lean"),
        ("T3_p_collapse_tamper", "pair_decrement_certs",
         ROOT / "pair_decrement_certs" / "tampers" / "PCollapseTamper.lean"),
        ("T4_kl_split_one_sym_tamper", "kl_split_certs",
         ROOT / "kl_split_certs" / "tampers" / "KlSplitOneSymTamper.lean"),
    ]
    for tid, pkg_dir, tpath in standalone:
        r = run_cmd(["lake", "env", "lean", str(tpath)], ROOT / pkg_dir)
        combined = r["stdout"] + "\n" + r["stderr"]
        rejected = (
            r["rc"] != 0
            and "unknown module prefix" not in combined
            and ("decide" in combined or "proved that the proposition" in combined)
        )
        first = next((ln.strip() for ln in combined.splitlines() if "error:" in ln), "")
        tests.append({"id": tid, "rc": r["rc"], "rejected": rejected, "seconds": r["seconds"], "first_error": first[-180:]})
        print(f"  tamper {tid}: rejected={rejected} ({r['seconds']}s)", flush=True)

    # 2. Inline cross-package negative tampers
    inline = [
        ("T5_w10_h21_row1_dropped", "w10_entropy_bridge",
         "import H21ConcreteW10\n"
         "theorem t5 : FarkasTransferW10.verifySlackedFarkas H21ConcreteW10.h2GenuineTarget "
         "(H21ConcreteW10.h2GenuineUbRows.drop 1) [] = true := by decide\n"),
        ("T6_w11_kv_reversed_forged", "w11_zero_defect_shannon",
         "import ZeroDefectShannonW11\n"
         "def kvL : EntropyW10.Law ((Nat × Nat) × Nat) :=\n"
         "  ((⟨[0, 1], by decide⟩ : EntropyW10.Law Nat).prod ⟨[0], by decide⟩).prod ⟨[0, 1], by decide⟩\n"
         "theorem t6 : EntropyW10.S 2 kvL (fun t => (t.1.1 + t.1.2) % 2) +\n"
         "    EntropyW10.S 2 kvL (fun t => (t.1.2 + t.2) % 2) ≤\n"
         "    EntropyW10.S 2 kvL (fun t => (t.1.1 + t.1.2 + t.2) % 2) +\n"
         "    EntropyW10.S 2 kvL (fun t => t.1.2) := by decide\n"),
        ("T7_w11_cplus_without_mi_forged", "w11_zero_defect_shannon",
         "import ZeroDefectShannonW11\n"
         "def cpL : EntropyW10.Law (Nat × (Nat × Nat)) :=\n"
         "  (⟨[0, 1], by decide⟩ : EntropyW10.Law Nat).prod ⟨[(0, 0), (1, 1)], by decide⟩\n"
         "theorem t7 : 2 * (EntropyW10.S 2 cpL (fun t => ((t.1 + t.2.1) % 2, t.2.2)) -\n"
         "      EntropyW10.S 2 cpL (fun t => t.2.2)) -\n"
         "    EntropyW10.S 2 cpL (fun t => t.1) -\n"
         "    (EntropyW10.S 2 cpL (fun t => (t.2.1, t.2.2)) - EntropyW10.S 2 cpL (fun t => t.2.2)) ≤\n"
         "    2 * EntropyW10.S 2 cpL (fun t => (t.1 + t.2.1) % 2) -\n"
         "    EntropyW10.S 2 cpL (fun t => t.1) - EntropyW10.S 2 cpL (fun t => t.2.1) := by decide\n"),
        ("T8_matus_tangent_ingleton_forged", "matus_nonpolyhedral",
         "import MatusNonPolyhedralW7\n"
         "open DecisionW11 NonShannonDemoW11 TangentLawW11 in\n"
         "theorem t8 : lhsW ingP ingN (tangentLaw 1) ≤ rhsW ingP ingN (tangentLaw 1) := by decide\n"),
    ]
    for tid, pkg_dir, src_body in inline:
        with tempfile.TemporaryDirectory() as td:
            tf = Path(td) / f"{tid}.lean"
            tf.write_text(src_body, encoding="utf-8", newline="\n")
            r = run_cmd(["lake", "env", "lean", str(tf)], ROOT / pkg_dir)
        combined = r["stdout"] + "\n" + r["stderr"]
        rejected = (
            r["rc"] != 0
            and "unknown module prefix" not in combined
            and ("decide" in combined or "proved that the proposition" in combined)
        )
        first = next((ln.strip() for ln in combined.splitlines() if "error:" in ln), "")
        tests.append({"id": tid, "rc": r["rc"], "rejected": rejected, "seconds": r["seconds"], "first_error": first[-180:]})
        print(f"  tamper {tid}: rejected={rejected} ({r['seconds']}s)", flush=True)

    return {
        "total": len(tests),
        "rejected": sum(1 for x in tests if x["rejected"]),
        "tests": tests,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--clean", action="store_true", help="Run `lake clean` before building each package.")
    ap.add_argument("--json", default="", help="Optional output path for JSON audit report.")
    args = ap.parse_args()

    t0 = time.perf_counter()
    print("[1/4] Static soundness & Apache-2.0 header scan...", flush=True)
    scan = static_scan()
    print(f"  checked_files={scan['checked_files']} total_violations={scan['total_violations']}", flush=True)

    print("[2/4] Building all 7 Init-only Lean 4.34.1 packages...", flush=True)
    builds = build_packages(clean=args.clean)

    print("[3/4] Running exhaustive #print axioms audit...", flush=True)
    axioms = audit_axioms()

    print("[4/4] Running adversarial tamper suite...", flush=True)
    tampers = run_tampers()

    wall_s = round(time.perf_counter() - t0, 2)
    file_hashes = {}
    for p in sorted(ROOT.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        file_hashes[str(p.relative_to(ROOT)).replace("\\", "/")] = sha256_file(p)

    ok = (
        scan["total_violations"] == 0
        and all(v["rc"] == 0 for v in builds.values())
        and axioms["total_missing"] == 0
        and axioms["total_violations"] == 0
        and all(v["rc"] == 0 for v in axioms["per_package"].values())
        and tampers["rejected"] == tampers["total"]
    )
    report = {
        "verdict": "PASS" if ok else "FAIL",
        "toolchain": "leanprover/lean4:v4.34.1",
        "wall_seconds": wall_s,
        "static_scan": scan,
        "builds": builds,
        "axiom_audit": axioms,
        "tamper_suite": tampers,
        "lean_file_count": len(file_hashes),
        "sha256": file_hashes,
    }
    if args.json:
        Path(args.json).write_text(json.dumps(report, indent=2), encoding="utf-8", newline="\n")
    print(f"\nSUMMARY: theorems={axioms['total_theorems']} breakdown={axioms['breakdown']} "
          f"tampers={tampers['rejected']}/{tampers['total']} wall_s={wall_s} VERDICT={report['verdict']}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
