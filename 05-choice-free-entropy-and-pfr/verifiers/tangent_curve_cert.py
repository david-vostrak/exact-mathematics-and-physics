# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Exact rational-interval certificate for the entropic tangent curve and big-integer Ingleton violations.

Uses Fractions and exact atanh-series rational interval logarithms only; no floating-point number enters any verdict.
"""
from fractions import Fraction as Fr
import sys
import time

CELLS = [(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1)]
X = (0, 0, 1, 1)
A, B, C, D = 1, 2, 4, 8


def proj(c, S):
    return tuple(c[i] for i in range(4) if (S >> i) & 1)


def atanh_series(z, K):
    s = Fr(0)
    zp = z
    z2 = z * z
    for k in range(K):
        s += zp / (2 * k + 1)
        zp *= z2
    rem = abs(zp) / ((2 * K + 1) * (1 - z2))
    return 2 * s, 2 * rem


K_TERMS = 60
_l2c, _l2r = atanh_series(Fr(1, 3), K_TERMS)
LN2 = (_l2c - _l2r, _l2c + _l2r)


def ln_int(n):
    """Rational interval containing ln n for an integer n >= 1."""
    if n == 1:
        return (Fr(0), Fr(0))
    k = n.bit_length() - 1
    y = Fr(n, 1 << k)
    c, r = atanh_series((y - 1) / (y + 1), K_TERMS)
    return (k * LN2[0] + c - r, k * LN2[1] + c + r)


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iscale(q, a):
    return (q * a[0], q * a[1]) if q >= 0 else (q * a[1], q * a[0])


def nlogn(n):
    return iscale(Fr(n), ln_int(n)) if n > 0 else (Fr(0), Fr(0))


def H_counts(counts, N):
    """Interval for the Shannon entropy (nats) of a count vector with total N."""
    tot = iscale(Fr(N), ln_int(N))
    for n in counts:
        tot = iadd(tot, iscale(Fr(-1), nlogn(n)))
    return iscale(Fr(1, N), tot)


def classes(S, pts):
    m = {}
    for c, w in pts:
        k = proj(c, S)
        m[k] = m.get(k, 0) + w
    return m


def Lvec():
    out = [0] * 16
    for S in range(16):
        out[S] = 0 if proj(X, S) in {proj(c, S) for c in CELLS} else 1
    return out


def h0_interval(S):
    if S == 0:
        return (Fr(0), Fr(0))
    m = classes(S, [(c, 1) for c in CELLS])
    return H_counts(list(m.values()), 3)


def hcurve_interval(S, mm):
    if S == 0:
        return (Fr(0), Fr(0))
    m = classes(S, [(c, mm) for c in CELLS] + [(X, 1)])
    return H_counts(list(m.values()), 3 * mm + 1)


def I_(h, x, y, z=0):
    return iadd(iadd(h[x | z], h[y | z]), iscale(Fr(-1), iadd(h[x | y | z], h[z])))


def lin_Ing(h):
    t = iadd(iadd(I_(h, A, B, C), I_(h, A, B, D)), I_(h, C, D))
    return iadd(t, iscale(Fr(-1), I_(h, A, B)))


def lin_beta(h):
    return I_(h, B, C, A)


def lin_gam(h):
    return iadd(I_(h, A, C, B), I_(h, A, B, C))


def main():
    t0 = time.time()
    L = Lvec()
    print("L support (A=bit0,B=bit1,C=bit2,D=bit3):", [S for S in range(16) if L[S]])
    Lf = [(Fr(v), Fr(v)) for v in L]
    assert lin_Ing(Lf) == (-1, -1) and lin_gam(Lf) == (0, 0) and lin_beta(Lf) == (-1, -1)
    print("CHECK1 PASS Ing(L)=-1 gam(L)=0 beta(L)=-1, so E_s(L) = -(s+1) for every s")
    h0 = [h0_interval(S) for S in range(16)]
    ing0, gam0, bet0 = lin_Ing(h0), lin_gam(h0), lin_beta(h0)
    width = Fr(1, 10 ** 30)
    assert ing0[0] <= 0 <= ing0[1] and ing0[1] - ing0[0] < width
    assert gam0[0] <= 0 <= gam0[1] and gam0[1] - gam0[0] < width
    b_lo = iscale(Fr(2, 3), LN2)
    assert bet0[0] <= b_lo[1] and b_lo[0] <= bet0[1] and bet0[0] > Fr(46, 100)
    print("CHECK2 PASS h0: |Ing|,|gam| enclosed in width<1e-30 around 0; beta0 in", float(bet0[0]), float(bet0[1]))
    ms = [1, 2, 3, 10, 100, 1000, 10 ** 4, 10 ** 6, 10 ** 9, 10 ** 12]
    for mm in ms:
        N = 3 * mm + 1
        h = [hcurve_interval(S, mm) for S in range(16)]
        lnN = ln_int(N)
        tau = iscale(Fr(1, N), lnN)
        worst = Fr(0)
        for S in range(1, 16):
            r = iadd(iadd(h[S], iscale(Fr(-1), h0[S])), iscale(Fr(-L[S]), tau))
            mag = max(abs(r[0]), abs(r[1]))
            worst = max(worst, mag * N)
            assert mag <= Fr(3, N), (mm, S)
        ing = lin_Ing(h)
        gam = lin_gam(h)
        bet = lin_beta(h)
        assert ing[1] < 0, mm
        assert gam[0] >= 0 and gam[1] <= Fr(3, N), mm
        a, b, g = ing, bet, gam
        smin = None
        s0 = int((-a[0]) // max(g[0], Fr(1, 10 ** 40)))
        for s in sorted(
            set(
                [
                    1,
                    2,
                    3,
                    max(1, s0 - 1),
                    max(1, s0),
                    s0 + 1,
                ]
            )
        ):
            T = Fr(s * (s + 1), 2)
            lo = s * a[0] + b[0] + T * g[0]
            assert lo > 0, (mm, s)
            smin = lo if smin is None else min(smin, lo)
        lin = (abs(a[0] + g[0] / 2), abs(a[1] + g[1] / 2))
        lin_hi = max(lin)
        realmin_lo = b[0] - lin_hi * lin_hi / (2 * g[0])
        assert realmin_lo > 0, mm
        print(
            "m=%d eps=1/%d PASS max_S |R_S|*N <= %.4f; Ing < 0; gam*N <= %.4f; beta >= %.6f; realmin_lo >= %.6f"
            % (mm, N, float(worst), float(gam[1] * N), float(b[0]), float(realmin_lo))
        )
    print("elapsed %.1fs" % (time.time() - t0))


def bigint_ingleton(M):
    for m in range(1, M + 1):
        lhs = m ** (3 * m) * (2 * m + 1) ** (4 * m + 2)
        rhs = (2 * m) ** (4 * m) * (m + 1) ** (3 * m + 3)
        assert lhs < rhs, m
    print("CHECK3 PASS exact big-integer Ingleton violation for every m in 1..%d" % M)


if __name__ == "__main__":
    main()
    bigint_ingleton(int(sys.argv[1]) if len(sys.argv) > 1 else 1000)
