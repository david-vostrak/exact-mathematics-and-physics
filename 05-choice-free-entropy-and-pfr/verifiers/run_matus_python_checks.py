# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Python-only runner for the four exact Matúš tangent-curve / non-polyhedrality certificates."""
import hashlib
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PY_CHECKS = [
    ("tangent_curve_cert.py", ["1000"], "CHECK3 PASS"),
    ("sqrt_law_cert.py", [], "PASS: on all 8 scales"),
    ("active_member_cert.py", ["60"], "PASS s=1..60"),
    ("gamma_coeff_cert.py", [], "s=1000000"),
]


def sha12(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()[:12]


def main():
    ok_all = True
    for name, args, marker in PY_CHECKS:
        path = os.path.join(HERE, name)
        out = subprocess.run(
            [sys.executable, "-I", "-X", "utf8", "-B", path] + args,
            capture_output=True,
            text=True,
            timeout=600,
        )
        ok = out.returncode == 0 and marker in out.stdout
        print("%s %s %s" % ("PASS" if ok else "FAIL", sha12(path), name))
        if not ok:
            print(out.stdout)
            print(out.stderr)
        ok_all = ok_all and ok
    if not ok_all:
        raise SystemExit(1)
    print("ALL PASS")


if __name__ == "__main__":
    main()
