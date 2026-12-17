# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Exact rational-interval lower bounds on the gamma-coefficient of any valid inequality
s*Ing + I(B;C|A) + c*[I(A;C|B)+I(A;B|C)] >= 0 from explicit rational laws {0000^(a0*M), 0110^(a1*M), 1001^k, 0011^1}.
"""
from fractions import Fraction as Fr
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import tangent_curve_cert as T

T.K_TERMS = 80
_c, _r = T.atanh_series(Fr(1, 3), T.K_TERMS)
T.LN2 = (_c - _r, _c + _r)


def hv(pts):
    N = sum(w for _, w in pts)
    h = [(Fr(0), Fr(0))]
    for S in range(1, 16):
        h.append(T.H_counts(list(T.classes(S, pts).values()), N))
    return h


def lower_c(s, pts):
    h = hv(pts)
    ing, gam, bet = T.lin_Ing(h), T.lin_gam(h), T.lin_beta(h)
    num_lo = -s * ing[1] - bet[1]
    if num_lo <= 0 or gam[0] <= 0:
        return None
    return num_lo / gam[1]


def best_for(s):
    best = None
    for (a0, a1, k) in [(3, 5, 3), (2, 3, 2), (3, 5, 2), (2, 3, 3), (1, 2, 1), (3, 4, 3)]:
        base = a0 + a1
        Mstar = max(1, (27 * s) // (20 * base))
        for M in sorted(
            set([max(1, Mstar // 2), max(1, Mstar - 1), Mstar, Mstar + 1, 2 * Mstar, max(1, (3 * Mstar) // 4), (5 * Mstar) // 4 + 1])
        ):
            pts = [((0, 0, 0, 0), a0 * M), ((0, 1, 1, 0), a1 * M), ((1, 0, 0, 1), k), ((0, 0, 1, 1), 1)]
            c = lower_c(s, pts)
            if c is not None and (best is None or c > best[0]):
                best = (c, (a0, a1, k, M))
    return best


def main():
    t0 = time.time()
    for s in [1, 2, 3, 5, 10, 20, 50, 100, 1000, 10 ** 4, 10 ** 5, 10 ** 6]:
        b = best_for(s)
        Ts = Fr(s * (s + 1), 2)
        if b is None:
            print("s=%d: no certified lower bound from this family" % s)
            continue
        c, par = b
        print(
            "s=%d: certified c >= %.6g; T(s)=%d; ratio c/T(s) >= %.4f; law (a0,a1,k,M)=%s"
            % (s, float(c), Ts, float(c / Ts), par)
        )
    print("elapsed %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
