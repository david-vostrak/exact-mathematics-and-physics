# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Exact rational-interval certificate that for each s in 1..SMAX there is a rational law on the
tangent curve (counts m,m,m,1) at which E_s is the unique strict minimum of {E_t : t >= 0}.
"""
from decimal import Decimal, getcontext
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
getcontext().prec = 60


def phi(t):
    return -t * t.ln() if t > 0 else Decimal(0)


def f_approx(m):
    N = 3 * m + 1
    e = Decimal(1) / N
    q = Decimal(m) / N
    ing = 2 * phi(2 * q) + 3 * phi(q + e) - 3 * phi(q) - 2 * phi(2 * q + e) - phi(e)
    g = phi(q + e) + phi(2 * q) - phi(q) - phi(2 * q + e)
    return -ing / g


def certify(m, s):
    h = [T.hcurve_interval(S, m) for S in range(16)]
    ing, gam = T.lin_Ing(h), T.lin_gam(h)
    lo_ok = ing[1] + s * gam[1] < 0
    hi_ok = ing[0] + (s + 1) * gam[0] > 0
    return lo_ok and hi_ok, ing, gam


def find_m(s):
    target = Decimal(s) + Decimal("0.5")
    lo, hi = 1, 2
    while f_approx(hi) < target:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if f_approx(mid) < target:
            lo = mid
        else:
            hi = mid
    return hi


def main(smax):
    t0 = time.time()
    h1 = [T.hcurve_interval(S, 1) for S in range(16)]
    i1, g1 = T.lin_Ing(h1), T.lin_gam(h1)
    assert i1[0] + g1[0] > 0 and g1[0] > 0
    for s in range(1, smax + 1):
        m = find_m(s)
        ok, ing, gam = certify(m, s)
        assert ok, (s, m)
    print("PASS s=1..%d, elapsed %.1fs" % (smax, time.time() - t0))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 60)
