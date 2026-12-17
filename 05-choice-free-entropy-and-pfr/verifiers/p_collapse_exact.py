# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Exact rational-interval verification of the p -> infinity entropic torsion-collapse bound (zero floats).

For X uniform on {0, ..., L-1} inside Z/pZ (p prime), subgroups of Z/pZ are {0} and Z/pZ.
Computes exact rational intervals for:
  d[X;X] = H(X - X') - H(X)   (< ln 2 always),
  d[X;U_{0}] = H(X)/2,   d[X;U_{Z/p}] = (ln p - H(X))/2,
and verifies lower bounds on min_H d[X;U_H] / d[X;X] <= C_ent(F_p^n) for p in {11, 101, 1009, 10007, 100003}.
"""
import hashlib
import json
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from rational_entropy_lib import H_nats_iv, audit_zero_float_ast, check, dec_ceil, dec_floor, ln2_iv, ln_iv


def main():
    sz, dig = audit_zero_float_ast(os.path.abspath(__file__))
    print("AST zero-float PASS", sz, dig[:12])
    ln2 = ln2_iv()
    rows = []
    for p, L in ((11, 3), (101, 10), (1009, 31), (10007, 100), (100003, 316)):
        D = {}
        for a in range(L):
            for b in range(L):
                k = (a - b) % p
                D[k] = D.get(k, F(0)) + F(1, L * L)
        hd = H_nats_iv(D.values())
        hx = ln_iv(L)
        dxx = (hd[0] - hx[1], hd[1] - hx[0])
        lnp = ln_iv(p)
        d0 = (hx[0] / 2, hx[1] / 2)
        dU = ((lnp[0] - hx[1]) / 2, (lnp[1] - hx[0]) / 2)
        mn_lo = min(d0[0], dU[0])
        ratio_lo = mn_lo / dxx[1]
        check(dxx[1] < F(1, 2) and dxx[1] < ln2[0], "d[X;X] < 1/2 < ln 2 failed at p=%d" % p)
        check(ratio_lo > F(1, 4) * lnp[0] / ln2[1], "quarter log2 p bound failed at p=%d" % p)
        row = {
            "p": p,
            "L": L,
            "dXX_hi": dec_ceil(dxx[1], 10),
            "min_dXUH_lo": dec_floor(mn_lo, 10),
            "C_ent_lower_bound_lo": dec_floor(ratio_lo, 10),
            "quarter_log2_p": dec_floor(F(1, 4) * lnp[0] / ln2[1], 10),
        }
        # Outward-rounding sanity check on every serialized field:
        check(F(row["dXX_hi"]) >= dxx[1], "dXX_hi inward rounding at p=%d" % p)
        check(F(row["min_dXUH_lo"]) <= mn_lo, "min_dXUH_lo inward rounding at p=%d" % p)
        check(F(row["C_ent_lower_bound_lo"]) <= ratio_lo, "C_ent_lower_bound_lo inward rounding at p=%d" % p)
        check(F(row["quarter_log2_p"]) <= F(1, 4) * lnp[0] / ln2[1], "quarter_log2_p inward rounding at p=%d" % p)
        rows.append(row)
        print(json.dumps(row))
    blob = json.dumps(rows, sort_keys=True).encode("utf-8")
    h = hashlib.sha256(blob).hexdigest()
    cert_path = os.path.join(HERE, "certs", "p_collapse_cert.json")
    if "--write-cert" in sys.argv[1:]:
        os.makedirs(os.path.dirname(cert_path), exist_ok=True)
        with open(cert_path, "w", encoding="utf-8", newline="\n") as fh:
            json.dump({"rows": rows, "sha256": h}, fh, indent=1, sort_keys=True)
            fh.write("\n")
    if os.path.exists(cert_path):
        stored = json.load(open(cert_path, encoding="utf-8"))
        check(len(stored["rows"]) == len(rows), "stored cert row count mismatch")
        for srow, crow in zip(stored["rows"], rows):
            check(srow == crow, "stored cert row value mismatch: %r != %r" % (srow, crow))
        check(stored.get("sha256") == h, "stored cert sha256 mismatch: %s != %s" % (stored.get("sha256"), h))
    print("ALL_PASS sha256", h)


if __name__ == "__main__":
    main()
