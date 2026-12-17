# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Exact rational-interval certificate for the square-root regime near the face Ing = gamma = 0:
integer-count laws {0000^(3m), 0110^(5m), 1001^3, 0011^1} across 8 scales m = 10^2 .. 10^20.
"""
from fractions import Fraction as Fr
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import tangent_curve_cert as T

T.K_TERMS = 90
_c, _r = T.atanh_series(Fr(1, 3), T.K_TERMS)
T.LN2 = (_c - _r, _c + _r)


def law_counts(m):
    return [((0, 0, 0, 0), 3 * m), ((0, 1, 1, 0), 5 * m), ((1, 0, 0, 1), 3), ((0, 0, 1, 1), 1)]


def hvec(m):
    pts = law_counts(m)
    N = sum(w for _, w in pts)
    h = [(Fr(0), Fr(0))]
    for S in range(1, 16):
        cl = T.classes(S, pts)
        h.append(T.H_counts(list(cl.values()), N))
    return h, N


def main():
    t0 = time.time()
    for e in [2, 3, 4, 6, 9, 12, 16, 20]:
        m = 10 ** e
        h, N = hvec(m)
        ing, gam, bet = T.lin_Ing(h), T.lin_gam(h), T.lin_beta(h)
        assert ing[1] < 0 and gam[0] > 0 and bet[0] > 0, e
        R_lo = ing[1] * ing[1] / (2 * bet[1] * gam[1])
        ratio_hi = gam[1] / bet[0]
        eps = Fr(1, N)
        lin = max(abs(ing[0] + gam[0] / 2), abs(ing[1] + gam[1] / 2))
        envelope_slack_lo = bet[0] - lin * lin / (2 * gam[0])
        assert envelope_slack_lo > 0
        print(
            "m=10^%d N=%d: Ing/eps in [%.6f,%.6f]  gam/eps^2 in [%.6f,%.6f]  R >= %.6f  gam/beta <= %.3e"
            % (e, N, float(ing[0] / eps), float(ing[1] / eps), float(gam[0] / eps ** 2), float(gam[1] / eps ** 2), float(R_lo), float(ratio_hi))
        )
        assert R_lo > Fr(29, 100), e
    print("PASS: on all 8 scales R >= 0.29 while gam/beta -> 0 (down to below 1e-40)")
    print("elapsed %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
