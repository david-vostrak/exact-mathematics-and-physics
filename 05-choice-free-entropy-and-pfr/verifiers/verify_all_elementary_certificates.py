# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Master runner for all elementary Python exact-Fraction and interval certificate verifiers.

Executes every verifier in isolated mode (`python -I -X utf8 -B`), checks exit codes and expected
verification markers, records exact wall-clock timings and SHA-256 digests, and exits 0 iff all pass.
"""
import hashlib
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CERTS = os.path.join(HERE, "certs")

CHECKS = [
    ("verify_na_o114", "verify_na_o114.py", [], "EXIT 0"),
    ("verify_heis_constants", "verify_heis_constants.py", [], "EXIT 0"),
    ("verify_2group_regimes", "verify_2group_regimes.py", [], "EXIT 0"),
    ("verify_frattini_pfr", "verify_frattini_pfr.py", [], "EXIT 0"),
    ("pair_decrement_eta_1_9", "check_pair_decrement_cert.py", [os.path.join(CERTS, "pair_decrement_cert_full_eta_1_9.json")], "PASS eta=1/9"),
    ("pair_decrement_eta_2_17", "check_pair_decrement_cert.py", [os.path.join(CERTS, "pair_decrement_cert_full_eta_2_17.json")], "PASS eta=2/17"),
    ("pair_decrement_eta_4033_32768", "check_pair_decrement_cert.py", [os.path.join(CERTS, "pair_decrement_cert_full_eta_4033_32768.json")], "PASS eta=4033/32768"),
    ("p_collapse_exact", "p_collapse_exact.py", [], "ALL_PASS"),
    ("kl_cert_one_sym", "check_kl_cert.py", [os.path.join(CERTS, "cert_one_sym_eta_139291_1048576.json")], "PASS model=one_sym"),
    ("kl_cert_two_sym_k2e0", "check_kl_cert.py", [os.path.join(CERTS, "cert_two_sym_k2e0_eta_4033_32768.json")], "PASS model=two_sym"),
    ("f3_witness_one_sym_eta_1_1000", "check_kl_witness_p.py", [os.path.join(CERTS, "witp3_1212_one_sym_eta_1_1000.json")], "PASS p=3"),
    ("f3_witness_two_sym_eta_0_to_1", "check_kl_witness_p.py", [os.path.join(CERTS, "witp3_1212_two_sym_eta_0_to_1.json")], "PASS p=3"),
    ("binomial_primes_5_to_6000", "binomial_orders_interval_check.py", ["primes", "6000"], '"pmax": 6000'),
    ("binomial_orders_5_to_3000", "binomial_orders_interval_check.py", ["orders", "5", "3000"], '"mmax": 3000'),
    ("matus_python_checks", "run_matus_python_checks.py", [], "ALL PASS"),
]


def sha256_file(path):
    with open(path, "rb") as fh:
        data = fh.read()
    return len(data), hashlib.sha256(data).hexdigest()


def main():
    t_all = time.monotonic()
    results = []
    all_ok = True

    print("=== ELEMENTARY CERTIFICATE VERIFIER SUITE (python -I -X utf8 -B) ===")
    for label, script, args, marker in CHECKS:
        script_path = os.path.join(HERE, script)
        t0 = time.monotonic()
        proc = subprocess.run(
            [sys.executable, "-I", "-X", "utf8", "-B", script_path] + args,
            capture_output=True,
            text=True,
            timeout=900,
        )
        dt = time.monotonic() - t0
        ok = (proc.returncode == 0) and (marker in proc.stdout)
        status = "PASS" if ok else "FAIL"
        last_line = ""
        for ln in reversed(proc.stdout.strip().splitlines()):
            if ln.strip():
                last_line = ln.strip()
                break
        print("[%s] %-32s rc=%d time=%6.2fs | %s" % (status, label, proc.returncode, dt, last_line[:110]), flush=True)
        if not ok:
            print("  STDOUT:", proc.stdout[-800:])
            print("  STDERR:", proc.stderr[-800:])
            all_ok = False
        results.append(
            {
                "label": label,
                "script": script,
                "args": [os.path.basename(a) if os.path.sep in a else a for a in args],
                "exit_code": proc.returncode,
                "elapsed_s": round(dt, 3),
                "passed": ok,
                "summary_line": last_line,
            }
        )

    total_s = round(time.monotonic() - t_all, 3)
    print("\nTotal checks: %d/%d PASS in %.2fs" % (sum(1 for r in results if r["passed"]), len(results), total_s))
    if not all_ok:
        raise SystemExit(1)

    # Record SHA-256 manifest of all verifier scripts and JSON certificates:
    manifest = {}
    for root, _, files in os.walk(HERE):
        for fn in sorted(files):
            if fn.endswith((".py", ".json")) and fn != "elementary_verifiers_report.json":
                full = os.path.join(root, fn)
                rel = os.path.relpath(full, HERE).replace("\\", "/")
                sz, dig = sha256_file(full)
                manifest[rel] = {"bytes": sz, "sha256": dig}

    report = {
        "suite": "05-choice-free-entropy-and-pfr/verifiers",
        "python_flags": "-I -X utf8 -B",
        "all_passed": all_ok,
        "total_checks": len(results),
        "total_elapsed_s": total_s,
        "checks": results,
        "files_sha256": manifest,
    }
    out_path = os.path.join(HERE, "elementary_verifiers_report.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(report, fh, indent=2)
    print("Saved report:", out_path)


if __name__ == "__main__":
    main()
