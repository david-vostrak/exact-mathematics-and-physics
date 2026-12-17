# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Certified interval lower bounds for entropic PFR constants on finite groups with high-order elements
(100% Python stdlib, zero third-party packages; uses directed-rounding Decimal atanh-series intervals).

Two modes:
  primes <pmax>         : For every prime 5 <= p <= pmax (default 6000), certifies a lower bound on
                          C_ent(F_p^n) from X = Bin(m, 1/2) on a line of F_p (2m < p).
  orders <mmin> <mmax>  : For every integer order m in [mmin, mmax] (default 5..3000), certifies a lower
                          bound on C_ent(G) over all subgroups H of any finite abelian group G containing
                          an element of order m (testing all divisors e | m).
"""
import json
import math
import sys
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from math import comb

PREC = 30
CLO = Context(prec=PREC, rounding=ROUND_FLOOR)
CHI = Context(prec=PREC, rounding=ROUND_CEILING)
D0 = Decimal(0)
D1 = Decimal(1)
D2 = Decimal(2)
Q10 = Decimal("0.0000000001")


def dec_floor_decimal(val):
    """Outward 10-digit lower-bound formatter for Decimal (exact ROUND_FLOOR toward -infinity)."""
    q = CLO.quantize(val, Q10)
    if not (q <= val):
        raise RuntimeError(f"inward rounding detected: {q} > {val}")
    return format(q, "f")


def _atanh2_iv(y_lo, y_hi, terms=20):
    """Outward-rounded interval for ln((1+y)/(1-y)) for 0 <= y_lo <= y_hi <= 1/3."""
    if y_hi == D0:
        return D0, D0
    s_lo = D0
    p_lo = y_lo
    y2_lo = CLO.multiply(y_lo, y_lo)
    s_hi = D0
    p_hi = y_hi
    y2_hi = CHI.multiply(y_hi, y_hi)
    for j in range(terms):
        dj = Decimal(2 * j + 1)
        s_lo = CLO.add(s_lo, CLO.divide(p_lo, dj))
        p_lo = CLO.multiply(p_lo, y2_lo)
        s_hi = CHI.add(s_hi, CHI.divide(p_hi, dj))
        p_hi = CHI.multiply(p_hi, y2_hi)
    one_m_y2_lo = CLO.subtract(D1, y2_hi)
    rem = CHI.divide(p_hi, CLO.multiply(Decimal(2 * terms + 1), one_m_y2_lo))
    return CLO.multiply(D2, s_lo), CHI.multiply(D2, CHI.add(s_hi, rem))


LN2_LO, LN2_HI = _atanh2_iv(CLO.divide(D1, Decimal(3)), CHI.divide(D1, Decimal(3)), terms=22)


def ln_int_iv(n):
    """Outward-rounded 30-digit Decimal interval [lo, hi] containing ln(n) for exact integer n >= 1."""
    if n == 1:
        return D0, D0
    k = n.bit_length() - 1
    if (n & (n - 1)) == 0:
        dk = Decimal(k)
        return CLO.multiply(dk, LN2_LO), CHI.multiply(dk, LN2_HI)
    pow2 = 1 << k
    # Scale large n to top 100 bits inside an exact integer bracket [u_lo, u_hi] for speed, or use direct Decimal:
    # Here Decimal(n - pow2) / Decimal(n + pow2) with directed rounding is exact for all integer sizes!
    num = Decimal(n - pow2)
    den = Decimal(n + pow2)
    y_lo = CLO.divide(num, den)
    y_hi = CHI.divide(num, den)
    a_lo, a_hi = _atanh2_iv(y_lo, y_hi, terms=20)
    dk = Decimal(k)
    return CLO.add(CLO.multiply(dk, LN2_LO), a_lo), CHI.add(CHI.multiply(dk, LN2_HI), a_hi)


_LNFACT_LO = [D0]
_LNFACT_HI = [D0]


def _ensure_lnfact(nmax):
    cur = len(_LNFACT_LO) - 1
    if nmax <= cur:
        return
    lo = _LNFACT_LO[-1]
    hi = _LNFACT_HI[-1]
    for i in range(cur + 1, nmax + 1):
        il, ih = ln_int_iv(i)
        lo = CLO.add(lo, il)
        hi = CHI.add(hi, ih)
        _LNFACT_LO.append(lo)
        _LNFACT_HI.append(hi)


_HBIN_CACHE = {}


def Hbin_iv(m):
    """Certified interval [lo, hi] for H(Bin(m, 1/2)) in nats using exact binomial coefficients."""
    if m in _HBIN_CACHE:
        return _HBIN_CACHE[m]
    _ensure_lnfact(m)
    tot_d = Decimal(1 << m)
    lf_m_lo = _LNFACT_LO[m]
    lf_m_hi = _LNFACT_HI[m]
    acc_lo = D0
    acc_hi = D0
    c = 1
    half = m // 2
    for k in range(half + 1):
        if k > 0:
            c = (c * (m - k + 1)) // k
        lc_lo = CLO.subtract(CLO.subtract(lf_m_lo, _LNFACT_HI[k]), _LNFACT_HI[m - k])
        lc_hi = CHI.subtract(CHI.subtract(lf_m_hi, _LNFACT_LO[k]), _LNFACT_LO[m - k])
        if lc_lo < D0:
            lc_lo = D0
        if lc_hi < D0:
            lc_hi = D0
        md = Decimal(c if 2 * k == m else 2 * c)
        acc_lo = CLO.add(acc_lo, CLO.multiply(md, lc_lo))
        acc_hi = CHI.add(acc_hi, CHI.multiply(md, lc_hi))
    dm = Decimal(m)
    h_lo = CLO.subtract(CLO.multiply(dm, LN2_LO), CHI.divide(acc_hi, tot_d))
    h_hi = CHI.subtract(CHI.multiply(dm, LN2_HI), CLO.divide(acc_lo, tot_d))
    res = (h_lo, h_hi)
    _HBIN_CACHE[m] = res
    return res


def H_counts_lo(counts, m):
    """Certified lower bound for H of exact integer counts summing to 2^m (in nats)."""
    tot_d = Decimal(1 << m)
    acc_hi = D0
    for c in counts:
        if c > 0:
            _, lc_hi = ln_int_iv(c)
            acc_hi = CHI.add(acc_hi, CHI.multiply(Decimal(c), lc_hi))
    return CLO.subtract(CLO.multiply(Decimal(m), LN2_LO), CHI.divide(acc_hi, tot_d))


_COMB_ROW_CACHE = {}


def _comb_row(k):
    row = _COMB_ROW_CACHE.get(k)
    if row is None:
        row = [1] * (k + 1)
        c = 1
        for j in range(1, k + 1):
            c = (c * (k - j + 1)) // j
            row[j] = c
        _COMB_ROW_CACHE[k] = row
    return row


def run_primes(pmax):
    sieve = bytearray(b"\x01") * (pmax + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, math.isqrt(pmax) + 1):
        if sieve[i]:
            sieve[i * i : pmax + 1 : i] = bytearray(len(range(i * i, pmax + 1, i)))
    primes = [q for q in range(5, pmax + 1) if sieve[q]]
    worst = None
    two_ln2_lo = CLO.multiply(D2, LN2_LO)
    for p in primes:
        lnp = ln_int_iv(p)
        m0 = max(1, (20000 * p + 42698) // 85397)
        best = None
        for m in range(max(1, m0 - 3), m0 + 4):
            if 2 * m >= p:
                continue
            Hm = Hbin_iv(m)
            H2 = Hbin_iv(2 * m)
            dd_hi = CHI.subtract(H2[1], Hm[0])
            num_lo = min(CLO.divide(Hm[0], D2), CLO.divide(CLO.subtract(lnp[0], Hm[1]), D2))
            if not (num_lo > D0 and dd_hi > D0):
                raise RuntimeError(f"nonpositive quotient inputs: p={p}, m={m}, num_lo={num_lo}, dd_hi={dd_hi}")
            lo = CLO.divide(num_lo, dd_hi)
            if best is None or lo > best:
                best = lo
        half_log2p_hi = CHI.divide(lnp[1], two_ln2_lo)
        gap = CLO.subtract(best, half_log2p_hi)
        if worst is None or gap < worst[0]:
            worst = (gap, p)
    if not (worst is not None and worst[0] > Decimal("-0.35")):
        raise RuntimeError(f"unexpected prime worst gap: {worst}")
    out = {
        "mode": "primes",
        "pmax": pmax,
        "n_primes": len(primes),
        "worst_certified_bound_minus_half_log2p": dec_floor_decimal(worst[0]),
        "at_p": worst[1],
    }
    print(json.dumps(out))


def run_orders(mmin, mmax):
    worst = None
    two_ln2_lo = CLO.multiply(D2, LN2_LO)
    ln_small = [D0] + [ln_int_iv(i)[0] for i in range(1, mmax + 1)]
    for m in range(mmin, mmax + 1):
        lnm = ln_int_iv(m)
        k0 = max(1, (20000 * m + 42698) // 85397)
        divs = [e for e in range(1, m + 1) if m % e == 0]
        best = None
        for k in range(max(1, k0 - 2), k0 + 3):
            if 2 * k >= m:
                continue
            Hx = Hbin_iv(k)
            H2 = Hbin_iv(2 * k)
            dd_hi = CHI.subtract(H2[1], Hx[0])
            half_hx_hi = CHI.divide(Hx[1], D2)
            row = _comb_row(k)
            lo_num = None
            for e in divs:
                if e >= 2 * k + 1:
                    Hmod_lo = Hx[0]
                elif e == 1:
                    Hmod_lo = D0
                else:
                    cnt = [0] * e
                    for j, cj in enumerate(row):
                        cnt[j % e] += cj
                    Hmod_lo = H_counts_lo(cnt, k)
                ln_me_lo = ln_small[m // e]
                val = CLO.subtract(CLO.add(Hmod_lo, CLO.divide(ln_me_lo, D2)), half_hx_hi)
                if lo_num is None or val < lo_num:
                    lo_num = val
            if not (lo_num > D0 and dd_hi > D0):
                raise RuntimeError(f"nonpositive quotient inputs: m={m}, k={k}, lo_num={lo_num}, dd_hi={dd_hi}")
            lo = CLO.divide(lo_num, dd_hi)
            if best is None or lo > best:
                best = lo
        half_log2m_hi = CHI.divide(lnm[1], two_ln2_lo)
        gap = CLO.subtract(best, half_log2m_hi)
        if worst is None or gap < worst[0]:
            worst = (gap, m)
    if not (worst is not None and worst[0] > Decimal("-0.60")):
        raise RuntimeError(f"unexpected order worst gap: {worst}")
    out = {
        "mode": "orders",
        "mmin": mmin,
        "mmax": mmax,
        "worst_certified_bound_minus_half_log2m": dec_floor_decimal(worst[0]),
        "at_m": worst[1],
    }
    print(json.dumps(out))


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "both"
    if mode == "primes":
        run_primes(int(sys.argv[2]) if len(sys.argv) > 2 else 6000)
    elif mode == "orders":
        run_orders(int(sys.argv[2]) if len(sys.argv) > 2 else 5, int(sys.argv[3]) if len(sys.argv) > 3 else 3000)
    elif mode == "both":
        run_primes(6000)
        run_orders(5, 3000)
    else:
        raise SystemExit("Usage: binomial_orders_interval_check.py [primes <pmax> | orders <mmin> <mmax> | both]")


if __name__ == "__main__":
    main()
