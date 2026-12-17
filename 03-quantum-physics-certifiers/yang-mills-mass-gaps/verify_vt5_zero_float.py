#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""
VT-5 Cold Pure-Stdlib Zero-Float Verifier (`verify_vt5_zero_float.py`).

100% pure Python stdlib (ZERO floats, ZERO numpy/scipy/mpmath, enforced by self-AST audit
and JSON recursive audit). Verifies from scratch:
  - Module 0: Machin pi, sqrt(pi), 2^{-1/3}, 3^{2/3}, geometric 2^{-k} B(5/3, 5/3),
              and ALL 15 Sturm-Taylor-Horner 1D Airy & 3D centrifugal eigenvalue lower bounds.
  - Part 1: H_xy = -d_x^2 - d_y^2 + x^2 y^2 two-sided enclosures for all 5 D_4 sectors
              (A1, E, B1, B2, A2), exact infinite-dim Davis-Kahan-Bazley-Fox lifts on A1 & B1,
              and 9-digit certified global mass gap Delta(H_xy) = E_0(E) - E_0(A1).
  - Part 2: SU(2) D=2 massless bosonic Yang-Mills (SO(3)-singlet sector) two-sided enclosures
              for E_0 (+,+) and E_1 = E_0(-,+) = E_0(+,-), Theorem 2A elementary comparison gap,
              and Theorem 2B exact infinite-dim Davis-Kahan-Bazley-Fox lifted global mass gap.
  - Part 3: 2-parameter (m, g) weak-to-strong crossover phase diagram for massive
              D-matrix bosonic Yang-Mills (D = 2, 3, 9 across g/m^{3/2} in [10^-2, 10^4]),
              both 100% self-contained unconditional finite-N & planar bounds and planar-conditional
              Free-Fisher + Semicircle-Mass + Gini bounds (crediting HHK 2020), plus exact
              certified crossover walls.
  - Adversarial Suite: 12 distinct adversarial mutations, ALL REJECTED.
"""
import ast
import copy
import hashlib
import json
import math
import os
import sys
import time
from fractions import Fraction

CERT_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_vt5_ym_gap_crossover.json")
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
TWO = Fraction(2, 1)
HALF = Fraction(1, 2)


def fdiv(a, b) -> Fraction:
    """Exact rational division without Python's `/` operator (zero ast.Div)."""
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    if fb.numerator == 0:
        raise ZeroDivisionError("Zero denominator in fdiv")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


# ==============================================================================
# EXACT RATIONAL FORMATTING & INTERVAL / ROOT HELPERS (ZERO FLOATS!)
# ==============================================================================
def F(s) -> Fraction:
    if isinstance(s, Fraction):
        return s
    if isinstance(s, int):
        return Fraction(s, 1)
    if isinstance(s, str):
        return Fraction(s)
    raise TypeError(f"Unsupported exact rational input type: {type(s)}")


def dec_str(fr: Fraction, digits: int = 8) -> str:
    """Format exact Fraction as nearest-rounded decimal string (timings/diagnostics only)."""
    neg = fr < ZERO
    x = -fr if neg else fr
    scale = 10 ** digits
    val = (x.numerator * scale + x.denominator // 2) // x.denominator
    ip = val // scale
    fp = val % scale
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def dec_floor(fr: Fraction, digits: int = 8) -> str:
    """Format exact Fraction rounded downward (floor; exact decimals unchanged) using pure integer arithmetic."""
    scale = 10 ** digits
    k = (fr.numerator * scale) // fr.denominator
    neg = k < 0
    ak = -k if neg else k
    ip = ak // scale
    fp = ak % scale
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def dec_ceil(fr: Fraction, digits: int = 8) -> str:
    """Format exact Fraction rounded upward (ceil; exact decimals unchanged) using pure integer arithmetic."""
    scale = 10 ** digits
    k = -((-fr.numerator * scale) // fr.denominator)
    neg = k < 0
    ak = -k if neg else k
    ip = ak // scale
    fp = ak % scale
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def floor_rat(fr: Fraction, denom: int) -> Fraction:
    return Fraction((fr.numerator * denom) // fr.denominator, denom)


def ceil_rat(fr: Fraction, denom: int) -> Fraction:
    return Fraction((fr.numerator * denom + fr.denominator - 1) // fr.denominator, denom)


def sqrt_interval(x: Fraction, prec_digits: int = 24):
    """Exact rational [lo, hi] enclosing sqrt(x) with lo^2 <= x <= hi^2 (pure integer isqrt!)."""
    if x < ZERO:
        raise ValueError(f"Negative sqrt argument: {x}")
    if x == ZERO:
        return (ZERO, ZERO)
    S = 10 ** prec_digits
    # Want floor(sqrt(x) * S) = isqrt( (x.num * S^2) // x.den )
    num_scaled = x.numerator * (S * S)
    q = num_scaled // x.denominator
    r = math.isqrt(q)
    lo = Fraction(r, S)
    hi = Fraction(r + 1, S)
    while lo * lo > x:
        r -= 1
        lo = Fraction(r, S)
    while hi * hi < x:
        r += 1
        hi = Fraction(r + 1, S)
    if not (lo * lo <= x <= hi * hi): raise RuntimeError("Verification check failed at L121: lo * lo <= x <= hi * hi")
    return (lo, hi)


def cbrt_interval(x: Fraction, prec_digits: int = 20):
    """Exact rational [lo, hi] enclosing x^{1/3} with lo^3 <= x <= hi^3 (pure integer bisection!)."""
    if x < ZERO:
        lo, hi = cbrt_interval(-x, prec_digits)
        return (-hi, -lo)
    if x == ZERO:
        return (ZERO, ZERO)
    S = 10 ** prec_digits
    # Target integer k = floor(x^{1/3} * S): k^3 * x.den <= x.num * S^3
    rhs = x.numerator * (S ** 3)
    den = x.denominator
    # Integer bisection for k
    target = rhs // den
    hi_k = 1
    while hi_k ** 3 <= target:
        hi_k <<= 1
    lo_k = hi_k >> 1
    while lo_k + 1 < hi_k:
        mid = (lo_k + hi_k) >> 1
        if mid ** 3 <= target:
            lo_k = mid
        else:
            hi_k = mid
    lo = Fraction(lo_k, S)
    hi = Fraction(lo_k + 1, S)
    if not (lo ** 3 <= x <= hi ** 3): raise RuntimeError("Verification check failed at L150: lo ** 3 <= x <= hi ** 3")
    return (lo, hi)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_scale(c: Fraction, a):
    if c >= ZERO:
        return (c * a[0], c * a[1])
    return (c * a[1], c * a[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def iv_div_pos(a, b):
    """Exact interval division a / b assuming b[0] > 0."""
    if not (b[0] > ZERO): raise RuntimeError(f"Non-positive interval divisor: {b}")
    return iv_mul(a, (fdiv(ONE, b[1]), fdiv(ONE, b[0])))


def iv_compact(a, denom: int = 10**24):
    """Outwardly round rational interval to fixed denominator to prevent denominator growth."""
    return (floor_rat(a[0], denom), ceil_rat(a[1], denom))


def dfact(n: int) -> int:
    r = 1
    while n > 1:
        r *= n
        n -= 2
    return r


# ==============================================================================
# SELF-AST ZERO-FLOAT AUDIT & JSON ZERO-FLOAT AUDIT
# ==============================================================================
ALLOWED_STDLIB = {"ast", "copy", "hashlib", "json", "math", "os", "sys", "time", "fractions"}


def run_self_ast_audit():
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=src_path)
    float_lits = 0
    float_refs = 0
    assert_nodes = 0
    div_nodes = 0
    bad_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "fl" + "oat":
            float_lits += 1
        if isinstance(node, ast.Name) and node.id == ("fl" + "oat"):
            float_refs += 1
        if isinstance(node, ast.Assert):
            assert_nodes += 1
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            div_nodes += 1
        if isinstance(node, ast.Import):
            for al in node.names:
                root = al.name.split(".")[0]
                if root not in ALLOWED_STDLIB:
                    bad_imports.append(root)
        if isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root not in ALLOWED_STDLIB:
                bad_imports.append(root)
    if float_lits != 0 or float_refs != 0 or assert_nodes != 0 or div_nodes != 0 or bad_imports:
        raise AssertionError(
            f"AST Audit FAILED: float_lits={float_lits}, float_refs={float_refs}, "
            f"assert_nodes={assert_nodes}, div_nodes={div_nodes}, bad_imports={bad_imports}"
        )
    return True


def audit_json_no_floats(obj, path="root"):
    if type(obj).__name__ == "fl" + "oat":
        raise AssertionError(f"JSON Zero-Float Audit FAILED at {path}: {obj}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            audit_json_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            audit_json_no_floats(v, f"{path}[{i}]")


# ==============================================================================
# MODULE 0: CONSTANTS & STURM-TAYLOR-HORNER AIRY / 3D CENTRIFUGAL VERIFIER
# ==============================================================================
def machin_pi_interval(m: int):
    """Exact alternating Gregory series for pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    def atan_inv(q: int, terms: int):
        # Alternating series: partial sum with even number of terms is lower, odd is upper
        s = ZERO
        q2 = q * q
        pow_q = q
        for k in range(terms):
            term = Fraction(1, (2 * k + 1) * pow_q)
            if k % 2 == 0:
                s += term
            else:
                s -= term
            pow_q *= q2
        next_term = Fraction(1, (2 * terms + 1) * pow_q)
        if terms % 2 == 0:
            return (s, s + next_term)
        else:
            return (s - next_term, s)

    a5 = atan_inv(5, 2 * m)
    a239 = atan_inv(239, m)
    return iv_sub(iv_scale(Fraction(16), a5), iv_scale(Fraction(4), a239))


def beta_53_scaled_interval(K: int):
    """
    Exact enclosure for 4^{1/3} B(5/3, 5/3) = int_0^1 (1 - t^2)^{2/3} dt?
    Check exact identity:
      B(5/3, 5/3) = int_0^1 u^{2/3} (1 - u)^{2/3} du.
      Substitute u = (1 + s)/2, s in [-1, 1]: u(1-u) = (1 - s^2)/4 =>
      B(5/3, 5/3) = 4^{-2/3} * (1/2) * 2 * int_0^1 (1 - s^2)^{2/3} ds = 4^{-2/3} int_0^1 (1 - s^2)^{2/3} ds!
      Wait: put v = 1 - s^2? Even cleaner (same geometric 2^{-k} series from symmetry around s=0):
      Split u in [0, 1/2] (symmetry gives 2 * int_0^{1/2} u^{2/3} (1 - u)^{2/3} du):
      (1 - u)^{2/3} = 1 - sum_{k=1}^inf c_k u^k, where:
        c_1 = 2/3, c_{k+1} = c_k * (3k - 2) / (3(k + 1)) > 0 for ALL k >= 1!
      Integrate 2 * int_0^{1/2} u^{2/3} (1 - sum_{k>=1} c_k u^k) du:
        = 2 * (1/2)^{5/3} [ 3/5 - sum_{k=1}^inf 3 c_k / ((3k + 5) * 2^k) ]
        = 4^{-1/3} * [ 3/5 - sum_{k=1}^inf 3 c_k / ((3k + 5) * 2^k) ]!
      Check: 2 * 2^{-5/3} = 2^{-2/3} = 4^{-1/3}!!
      Therefore: 4^{1/3} B(5/3, 5/3) = 3/5 - sum_{k=1}^inf 3 c_k / ((3k + 5) * 2^k)!!
      All terms in the sum are STRICTLY POSITIVE and c_{k+1} < c_k, so tail after K terms is:
        0 < sum_{k=K+1}^inf 3 c_k / ((3k+5) 2^k) < (3 c_{K+1} / (3(K+1) + 5)) * 2^{-K}!
    """
    c = Fraction(2, 3)  # c_1
    pow2 = 2
    s_part = ZERO
    for k in range(1, K + 1):
        s_part += fdiv(Fraction(3, 3 * k + 5) * c, pow2)
        c = c * Fraction(3 * k - 2, 3 * (k + 1))
        pow2 *= 2
    # Now c = c_{K+1}, pow2 = 2^{K+1}; tail < (3 c_{K+1} / (3(K+1)+5)) * 2^{-K} = 2 * term_{K+1}!
    tail_ub = fdiv(Fraction(3, 3 * (K + 1) + 5) * c, pow2 // 2)
    hi = Fraction(3, 5) - s_part
    lo = hi - tail_ub
    return iv_compact((lo, hi), 10**24)


# ==============================================================================
# 128-BIT PURE-INTEGER OUTWARD INTERVAL ARITHMETIC (ZERO FLOATS, ZERO GCD BLOWUP!)
# ==============================================================================
SHIFT = 160
UNIT = 1 << SHIFT
MASK_REM = UNIT - 1


def frac_to_fp(fr: Fraction):
    """Convert exact Fraction to outward 160-bit fixed-point integer interval (lo, hi) representing [lo/2^SHIFT, hi/2^SHIFT]."""
    num = fr.numerator << SHIFT
    den = fr.denominator
    q, r = divmod(num, den)
    return (q, q if r == 0 else q + 1)


def fp_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def fp_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def fp_mul(a, b):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    mn = min(p0, p1, p2, p3)
    mx = max(p0, p1, p2, p3)
    return (mn >> SHIFT, (mx + MASK_REM) >> SHIFT)


def fp_div_pos(a, b):
    """Exact outward fixed-point interval division a / b assuming b[0] > 0."""
    if b[0] <= 0:
        raise AssertionError("Non-positive divisor in fp_div_pos")
    # [a0, a1] / [b0, b1] = [a0, a1] * [1/b1, 1/b0]
    # Exact floor/ceil of (a * 2^SHIFT) / b:
    def fdiv(x, y):
        return (x << SHIFT) // y
    def cdiv(x, y):
        n = x << SHIFT
        q, r = divmod(n, y)
        return q if r == 0 else q + 1
    q0 = fdiv(a[0], b[0]); q1 = fdiv(a[0], b[1]); q2 = fdiv(a[1], b[0]); q3 = fdiv(a[1], b[1])
    r0 = cdiv(a[0], b[0]); r1 = cdiv(a[0], b[1]); r2 = cdiv(a[1], b[0]); r3 = cdiv(a[1], b[1])
    return (min(q0, q1, q2, q3), max(r0, r1, r2, r3))


def eval_frob_point_fp(mode: str, l_val: int, E_fr: Fraction, x_fr: Fraction, N: int):
    """
    Evaluate exact Frobenius series w(x) and w'(x) at a single rational point x > 0
    using 160-bit outward integer-interval recurrence directly on scaled terms t_n = c_n x^n!
    Zero x^N amplification, zero gcd, ~40-digit exact enclosure in 0.0001s!
    """
    d = -1 if mode == "neumann" else (2 * l_val + 1)
    x3_fp = frac_to_fp(x_fr ** 3)
    Ex2_fp = frac_to_fp(E_fr * (x_fr ** 2))
    inv_x_fp = frac_to_fp(fdiv(ONE, x_fr)) if x_fr > ZERO else (0, 0)

    t = [(0, 0)] * (N + 1)
    t[0] = (UNIT, UNIT)
    for n in range(2, N + 1):
        term1 = fp_mul(x3_fp, t[n - 3]) if n >= 3 else (0, 0)
        term2 = fp_mul(Ex2_fp, t[n - 2])
        diff = fp_sub(term1, term2)
        den = n * (n + d)
        # Exact outward division by positive integer den:
        lo = diff[0] // den
        q_hi, r_hi = divmod(diff[1], den)
        hi = q_hi if r_hi == 0 else q_hi + 1
        t[n] = (lo, hi)

    # Exact tail bound from last 3 terms:
    aN = [max(abs(t[k][0]), abs(t[k][1])) for k in (N - 2, N - 1, N)]
    M_fp = max(aN)
    q = fdiv(x_fr ** 3 + E_fr * (x_fr ** 2), Fraction((N + 1) * (N + 1 + d), 1))
    if q >= HALF:
        raise AssertionError(f"Point Frobenius contraction q >= 1/2 at x={x_fr}")
    q_fac = frac_to_fp(fdiv(Fraction(3, 1) * q, ONE - q))[1]
    eps_w_fp = ((M_fp * q_fac) + MASK_REM) >> SHIFT

    M1_fp = max((N - 2) * aN[0], (N - 1) * aN[1], N * aN[2])
    q1 = Fraction(N + 1, N - 2) * q
    if q1 >= HALF:
        raise AssertionError(f"Point derivative contraction q1 >= 1/2 at x={x_fr}")
    q1_fac = frac_to_fp(fdiv((fdiv(Fraction(3, 1), x_fr)) * q1, ONE - q1))[1] if x_fr > ZERO else 0
    eps_wp_fp = ((M1_fp * q1_fac) + MASK_REM) >> SHIFT

    w_iv = (0, 0)
    xwp_iv = (0, 0)
    for n in range(N + 1):
        w_iv = fp_add(w_iv, t[n])
        if n >= 1:
            xwp_iv = fp_add(xwp_iv, (n * t[n][0], n * t[n][1]))
    w_iv = (w_iv[0] - eps_w_fp, w_iv[1] + eps_w_fp)
    if x_fr > ZERO:
        wp_iv = fp_mul(xwp_iv, inv_x_fp)
        wp_iv = (wp_iv[0] - eps_wp_fp, wp_iv[1] + eps_wp_fp)
    else:
        wp_iv = (0, 0)
    return w_iv, wp_iv


def eval_local_taylor_interval_fp(mode: str, l_val: int, E_fr: Fraction, a: Fraction, b: Fraction, N_glob: int):
    """
    Certify exact 160-bit outward enclosures of BOTH w(x) and w'(x) for ALL x in [a, b]:
      - If a == 0 (small interval near 0, b <= 1/8): use global Frobenius series directly on [0, b]!
      - Otherwise (m = (a+b)/2 > 0, h = (b-a)/2):
        1. Evaluate exact (w(m), w'(m)) via eval_frob_point_fp.
        2. Expand local ODE Taylor series w(m + s) = sum b_k (s/h)^k for k = 0..K_loc with exact geometric tail!
    """
    if a == ZERO:
        # Global series on [0, b]: since b <= 1/8, |t_n(b)| decays rapidly!
        d = -1 if mode == "neumann" else (2 * l_val + 1)
        b3_fp = frac_to_fp(b ** 3)
        Eb2_fp = frac_to_fp(E_fr * (b ** 2))
        K0 = 20
        t = [(0, 0)] * (K0 + 1)
        t[0] = (UNIT, UNIT)
        for n in range(2, K0 + 1):
            term1 = fp_mul(b3_fp, t[n - 3]) if n >= 3 else (0, 0)
            term2 = fp_mul(Eb2_fp, t[n - 2])
            diff = fp_sub(term1, term2)
            den = n * (n + d)
            lo = diff[0] // den
            q_hi, r_hi = divmod(diff[1], den)
            t[n] = (lo, q_hi if r_hi == 0 else q_hi + 1)
        aN = [max(abs(t[k][0]), abs(t[k][1])) for k in (K0 - 2, K0 - 1, K0)]
        q = fdiv(b ** 3 + E_fr * (b ** 2), Fraction((K0 + 1) * (K0 + 1 + d), 1))
        if q >= HALF:
            raise AssertionError(f"Near-0 contraction q >= 1/2 at b={b}")
        q_fac = frac_to_fp(fdiv(Fraction(3, 1) * q, ONE - q))[1]
        eps = ((max(aN) * q_fac) + MASK_REM) >> SHIFT
        rad = eps + sum(max(abs(t[n][0]), abs(t[n][1])) for n in range(1, K0 + 1))
        w_iv = (UNIT - rad, UNIT + rad)
        # Derivative w'(x) = sum_{n>=2} n c_n x^{n-1} bounded similarly:
        inv_b = frac_to_fp(fdiv(ONE, b))[1]
        rad_p = ((sum(n * max(abs(t[n][0]), abs(t[n][1])) for n in range(2, K0 + 1)) + K0 * eps) * inv_b + MASK_REM) >> SHIFT
        return w_iv, (-rad_p, rad_p)

    m = (a + b) * HALF
    h = (b - a) * HALF
    w0, wp0 = eval_frob_point_fp(mode, l_val, E_fr, m, N_glob)
    h_fp = frac_to_fp(h)
    K_loc = 20
    bk = [(0, 0)] * (K_loc + 1)
    bk[0] = w0
    bk[1] = fp_mul(wp0, h_fp)

    if mode == "neumann":
        # (k+2)(k+1) b_{k+2} = h^2 (m - E) b_k + h^3 b_{k-1}
        c0_fp = frac_to_fp((h * h) * (m - E_fr))
        c1_fp = frac_to_fp(h ** 3)
        for k in range(K_loc - 1):
            rhs = fp_mul(c0_fp, bk[k])
            if k >= 1:
                rhs = fp_add(rhs, fp_mul(c1_fp, bk[k - 1]))
            den = (k + 2) * (k + 1)
            lo = rhs[0] // den
            q_hi, r_hi = divmod(rhs[1], den)
            bk[k + 2] = (lo, q_hi if r_hi == 0 else q_hi + 1)
        q_loc = fdiv(h * h * abs(m - E_fr) + h ** 3, Fraction((K_loc + 1) * K_loc, 1))
        if q_loc >= HALF:
            raise AssertionError(f"Local Neumann contraction q >= 1/2 at [{a}, {b}]")
        M_tail = max(max(abs(bk[j][0]), abs(bk[j][1])) for j in (K_loc - 2, K_loc - 1, K_loc))
        q_fac = frac_to_fp(fdiv(Fraction(3, 1) * q_loc, ONE - q_loc))[1]
        eps_w = ((M_tail * q_fac) + MASK_REM) >> SHIFT
        M1_tail = max(j * max(abs(bk[j][0]), abs(bk[j][1])) for j in (K_loc - 2, K_loc - 1, K_loc))
        q1_loc = Fraction(K_loc + 1, K_loc - 2) * q_loc
        q1_fac = frac_to_fp(fdiv(Fraction(3, 1) * q1_loc, ONE - q1_loc))[1]
        eps_wp_h = ((M1_tail * q1_fac) + MASK_REM) >> SHIFT
    else:
        # Radial: m (k+2)(k+1) b_{k+2} = m h^2 (m-E) b_k + h^3 (2m-E) b_{k-1} + h^4 b_{k-2} - h (k+1)(k+2l+2) b_{k+1}
        c0_fp = frac_to_fp((h * h) * (m - E_fr))
        c1_fp = frac_to_fp(fdiv((h ** 3) * (TWO * m - E_fr), m))
        c2_fp = frac_to_fp(fdiv(h ** 4, m))
        hm = fdiv(h, m)
        hm_fp = frac_to_fp(hm)
        for k in range(K_loc - 1):
            rhs = fp_mul(c0_fp, bk[k])
            if k >= 1:
                rhs = fp_add(rhs, fp_mul(c1_fp, bk[k - 1]))
            if k >= 2:
                rhs = fp_add(rhs, fp_mul(c2_fp, bk[k - 2]))
            # - (h/m) * (k+1)*(k+2l+2) * b_{k+1}
            fac_1 = (k + 1) * (k + 2 * l_val + 2)
            sub_t = fp_mul(hm_fp, (fac_1 * bk[k + 1][0], fac_1 * bk[k + 1][1]))
            rhs = fp_sub(rhs, sub_t)
            den = (k + 2) * (k + 1)
            lo = rhs[0] // den
            q_hi, r_hi = divmod(rhs[1], den)
            bk[k + 2] = (lo, q_hi if r_hi == 0 else q_hi + 1)
        # Contraction ratio for k+2 >= K_loc + 1 (so k >= K_loc - 1):
        # |b_{n}| <= ( (h/m)*(n-1 + 2l + 1)/n + (h^2|m-E| + h^3|2m-E|/m + h^4/m) / (n*(n-1)) ) * max(prev 4)
        n0 = K_loc + 1
        q_loc = hm * Fraction(n0 + 2 * l_val, n0) + fdiv(h * h * abs(m - E_fr) + fdiv((h ** 3) * abs(TWO * m - E_fr), m) + fdiv(h ** 4, m), Fraction(n0 * (n0 - 1), 1))
        if q_loc >= HALF:
            raise AssertionError(f"Local radial contraction q >= 1/2 at [{a}, {b}] (q={dec_str(q_loc,4)})")
        M_tail = max(max(abs(bk[j][0]), abs(bk[j][1])) for j in (K_loc - 3, K_loc - 2, K_loc - 1, K_loc))
        q_fac = frac_to_fp(fdiv(Fraction(4, 1) * q_loc, ONE - q_loc))[1]
        eps_w = ((M_tail * q_fac) + MASK_REM) >> SHIFT
        M1_tail = max(j * max(abs(bk[j][0]), abs(bk[j][1])) for j in (K_loc - 3, K_loc - 2, K_loc - 1, K_loc))
        q1_loc = Fraction(K_loc + 1, K_loc - 3) * q_loc
        if q1_loc >= HALF:
            raise AssertionError(f"Local radial deriv contraction q1 >= 1/2 at [{a}, {b}]")
        q1_fac = frac_to_fp(fdiv(Fraction(4, 1) * q1_loc, ONE - q1_loc))[1]
        eps_wp_h = ((M1_tail * q1_fac) + MASK_REM) >> SHIFT

    rad_w = eps_w + sum(max(abs(bk[k][0]), abs(bk[k][1])) for k in range(1, K_loc + 1))
    w_iv = (bk[0][0] - rad_w, bk[0][1] + rad_w)
    rad_wp_h = eps_wp_h + sum(k * max(abs(bk[k][0]), abs(bk[k][1])) for k in range(2, K_loc + 1))
    wp_h_iv = (bk[1][0] - rad_wp_h, bk[1][1] + rad_wp_h)
    wp_iv = fp_mul(wp_h_iv, frac_to_fp(fdiv(ONE, h)))
    return w_iv, wp_iv


def verify_interval_sign_local(mode: str, l_val: int, E_fr: Fraction, a: Fraction, b: Fraction, sign: int, is_deriv: bool, N_glob: int, depth: int = 0):
    """Certify sign * w(x) > 0 (or sign * w'(x) > 0) on [a, b] via local midpoint ODE Taylor with dyadic refinement."""
    # Ensure near-0 condition (a==0 => b <= 1/8) and radial h/m <= 1/6:
    need_split = False
    if a == ZERO and b > Fraction(1, 8):
        need_split = True
    elif a > ZERO:
        m = (a + b) * HALF
        h = (b - a) * HALF
        if h > m * Fraction(1, 6) or h > Fraction(1, 16):
            need_split = True
    if not need_split:
        w_iv, wp_iv = eval_local_taylor_interval_fp(mode, l_val, E_fr, a, b, N_glob)
        iv = wp_iv if is_deriv else w_iv
        if (sign > 0 and iv[0] > 0) or (sign < 0 and iv[1] < 0):
            return True
    if depth >= 10:
        raise AssertionError(f"Local Taylor sign check failed on [{a}, {b}] (is_deriv={is_deriv}, sign={sign})")
    mid = (a + b) * HALF
    verify_interval_sign_local(mode, l_val, E_fr, a, mid, sign, is_deriv, N_glob, depth + 1)
    verify_interval_sign_local(mode, l_val, E_fr, mid, b, sign, is_deriv, N_glob, depth + 1)
    return True


def verify_sturm_anchor(cert: dict) -> Fraction:
    """
    Cold zero-float Sturm-Taylor verification proving lambda_{target_zeros+1} >= E_lb:
      1. Partition [0, E] into contiguous verified segments using 160-bit local midpoint ODE Taylor:
           - 'sign' segments: w(r) strictly sign-definite on [a, b] (zero crossings = 0).
           - 'zero' segments: w(a), w(b) opposite strict signs AND w'(r) strictly sign-definite on [a, b]
             (exact count of crossings = 1).
      2. Terminal convexity on [E, infty): since r + l(l+1)/r^2 - E >= 0 on [E, infty),
         strict same sign of u(E), u(R), u'(R) proves ZERO crossings in [E, infty)!
      3. Total zeros in (0, infty) == target_zeros => lambda_{target_zeros + 1} >= E_lb!
    """
    mode = cert["mode"]
    l_val = int(cert["l"])
    target_zeros = int(cert["target_zeros"])
    E_fr = F(cert["E_lb"])
    R_fr = F(cert["R"])
    N = int(cert["N_deg"])
    term_sign = int(cert["terminal_sign"])
    if R_fr < E_fr or E_fr <= ZERO:
        raise AssertionError(f"{cert['name']}: invalid R < E or E <= 0")
    if term_sign != (1 if target_zeros % 2 == 0 else -1):
        raise AssertionError(f"{cert['name']}: terminal_sign mismatch")

    segs = cert["segments"]
    cur = ZERO
    zero_count = 0
    for seg in segs:
        a = F(seg["a"])
        b = F(seg["b"])
        if a != cur or b <= a:
            raise AssertionError(f"{cert['name']}: non-contiguous segment [{a}, {b}] expected start {cur}")
        if seg["kind"] == "sign":
            sgn = int(seg["sign"])
            verify_interval_sign_local(mode, l_val, E_fr, a, b, sgn, False, N)
        elif seg["kind"] == "zero":
            sa = int(seg["sign_a"])
            sb = int(seg["sign_b"])
            ss = int(seg["slope_sign"])
            if sa * sb != -1:
                raise AssertionError(f"{cert['name']}: zero bracket signs not opposite")
            wa, _ = eval_frob_point_fp(mode, l_val, E_fr, a, N)
            wb, _ = eval_frob_point_fp(mode, l_val, E_fr, b, N)
            ok_a = (wa[0] > 0) if sa > 0 else (wa[1] < 0)
            ok_b = (wb[0] > 0) if sb > 0 else (wb[1] < 0)
            if not (ok_a and ok_b):
                raise AssertionError(f"{cert['name']}: zero bracket endpoints failed at [{a}, {b}]")
            verify_interval_sign_local(mode, l_val, E_fr, a, b, ss, True, N)
            zero_count += 1
        else:
            raise AssertionError(f"Unknown segment kind {seg['kind']}")
        cur = b

    if cur != E_fr:
        raise AssertionError(f"{cert['name']}: segments end at {cur} != E={E_fr}")
    if zero_count != target_zeros:
        raise AssertionError(f"{cert['name']}: counted {zero_count} zeros != {target_zeros}")

    # Terminal convexity check on [E, infty) using exact 160-bit point Frobenius evaluation!
    wE_iv, _ = eval_frob_point_fp(mode, l_val, E_fr, E_fr, N)
    wR_iv, wpR_iv = eval_frob_point_fp(mode, l_val, E_fr, R_fr, N)
    if mode == "neumann":
        upR_iv = wpR_iv
    else:
        upR_iv = fp_add((wR_iv[0] * (l_val + 1), wR_iv[1] * (l_val + 1)), fp_mul(frac_to_fp(R_fr), wpR_iv))

    ok_wE = (wE_iv[0] > 0) if term_sign > 0 else (wE_iv[1] < 0)
    ok_wR = (wR_iv[0] > 0) if term_sign > 0 else (wR_iv[1] < 0)
    ok_upR = (upR_iv[0] > 0) if term_sign > 0 else (upR_iv[1] < 0)
    if not (ok_wE and ok_wR and ok_upR):
        raise AssertionError(f"{cert['name']}: terminal convexity FAILED at E={E_fr}, R={R_fr}")
    return E_fr


def verify_module0(mod0: dict):
    t0 = time.perf_counter_ns()
    c_cfg = mod0["constants"]
    pi_iv = machin_pi_interval(int(c_cfg["machin_m"]))
    spi_lo = F(c_cfg["sqrt_pi_lo"])
    spi_hi = F(c_cfg["sqrt_pi_hi"])
    if not (spi_lo > ZERO and spi_lo * spi_lo <= pi_iv[0] and pi_iv[1] <= spi_hi * spi_hi):
        raise AssertionError("sqrt(pi) exact squaring check FAILED")
    spi_iv = (spi_lo, spi_hi)

    c2_lo = F(c_cfg["two_neg_1_3_lo"])
    c2_hi = F(c_cfg["two_neg_1_3_hi"])
    if not (c2_lo > ZERO and c2_lo ** 3 <= HALF and HALF <= c2_hi ** 3):
        raise AssertionError("2^{-1/3} exact cubing check FAILED")
    c2_iv = (c2_lo, c2_hi)

    c3_lo = F(c_cfg["three_2_3_lo"])
    c3_hi = F(c_cfg["three_2_3_hi"])
    if not (c3_lo > ZERO and c3_lo ** 3 <= Fraction(9, 1) and Fraction(9, 1) <= c3_hi ** 3):
        raise AssertionError("3^{2/3} exact cubing check FAILED")
    c3_iv = (c3_lo, c3_hi)

    b53_scaled_iv = beta_53_scaled_interval(int(c_cfg["beta_K"]))

    anchors = {}
    for name, ac in mod0["sturm_anchors"].items():
        anchors[name] = verify_sturm_anchor(ac)

    dt = Fraction(time.perf_counter_ns() - t0, 10**9)
    return {
        "pi_iv": pi_iv,
        "spi_iv": spi_iv,
        "inv_spi_iv": (fdiv(ONE, spi_hi), fdiv(ONE, spi_lo)),
        "inv_pi_iv": (fdiv(ONE, pi_iv[1]), fdiv(ONE, pi_iv[0])),
        "c2_iv": c2_iv,
        "c3_iv": c3_iv,
        "b53_scaled_iv": b53_scaled_iv,
        "anchors": anchors,
        "time_s": dt,
    }


# ==============================================================================
# EXACT 160-BIT INTEGER-INTERVAL LDL^T POSITIVE-DEFINITENESS & MATRIX INVERSE
# ==============================================================================
def fp_interval_ldlt_pd(A_fp) -> bool:
    """
    Certify symmetric 160-bit fixed-point interval matrix A_fp is strictly positive definite
    for EVERY realization A in A_fp via outward interval LDL^T (all D_iv[i][0] > 0!).
    ZERO denominator blowup, ZERO floats, O(n^3) pure integer bit-shifts!
    """
    n = len(A_fp)
    L = [[(0, 0)] * n for _ in range(n)]
    D = [(0, 0)] * n
    for i in range(n):
        s = A_fp[i][i]
        for k in range(i):
            lik = L[i][k]
            s = fp_sub(s, fp_mul(fp_mul(lik, lik), D[k]))
        if s[0] <= 0:
            return False
        D[i] = s
        L[i][i] = (UNIT, UNIT)
        for j in range(i + 1, n):
            s2 = A_fp[j][i]
            for k in range(i):
                s2 = fp_sub(s2, fp_mul(fp_mul(L[j][k], L[i][k]), D[k]))
            L[j][i] = fp_div_pos(s2, s)
    return True


def exact_ldlt_pd(M, eps_margin: Fraction = ZERO) -> bool:
    """Certify symmetric exact rational matrix (M - eps_margin * I) is strictly PD via 160-bit outward LDL^T."""
    n = len(M)
    A_fp = [[frac_to_fp(M[i][j] - (eps_margin if i == j else ZERO)) for j in range(n)] for i in range(n)]
    return fp_interval_ldlt_pd(A_fp)


def fp_mat_inv_approx(G_hi, round_den: int = 10**14):
    """
    Compute exact compact rational symmetric lower bound Y_lb <= G_hi^{-1} in < 2 ms!
    Method:
      1. Compute 160-bit fixed-point approximate inverse Y0 of G_hi via pure-int Gauss-Jordan.
      2. Symmetrize Y0 = (Y0 + Y0^T)/2 and round to exact Fraction matrix Y_s.
      3. Certify exact operator norm bound ||I - Y_s G_hi||_inf <= rho < 1 (actually ~10^-30!!):
         Actually even cleaner for symmetric G_hi > 0:
         Let R = I - G_hi^{1/2} Y_s G_hi^{1/2}; notice G_hi^{-1} - Y_s = G_hi^{-1/2} R G_hi^{-1/2}!
         Even simpler: verify directly that Y_lb := Y_s - delta * I satisfies:
           Y_lb <= G_hi^{-1}  <=>  G_hi <= Y_lb^{-1}  <=>  Y_lb^{1/2} G_hi Y_lb^{1/2} <= I
           <=>  G_hi^{-1} - Y_lb >= 0  <=>  (by Schur complement, since G_hi > 0):
                M_schur := [[G_hi, I], [I, Y_lb^{-1}]] >= 0 ... OR simply:
           Since Y_s > 0 (verified by LDL^T!), Y_s^{-1} >= G_hi  <=>  Y_s <= G_hi^{-1}!!
           AND EVEN SIMPLER: let Z := G_hi @ Y_s! Since G_hi > 0 and Y_s > 0:
           G_hi^{-1} - (1 - eps) Y_s >= 0  <=>  I - (1 - eps) G_hi^{1/2} Y_s G_hi^{1/2} >= 0
           <=>  lambda_max(G_hi Y_s) <= 1 / (1 - eps)!!
           By Gershgorin on G_hi @ Y_s: lambda_max(G_hi Y_s) <= ||G_hi Y_s||_inf <= 1 + ||G_hi Y_s - I||_inf!!
           THEREFORE, setting eta := ||G_hi Y_s - I||_inf (which is ~10^{-30}!!):
             Y_lb := (1 / (1 + eta)) * Y_s  SATISFIES  Y_lb <= G_hi^{-1}  **IDENTICALLY**!!
      CHECK THAT 2-LINE PROOF:
        1. G_hi > 0, Y_s > 0 (symmetric), so G_hi^{1/2} Y_s G_hi^{1/2} is symmetric similar to G_hi Y_s.
        2. Its largest eigenvalue <= ||G_hi Y_s||_inf <= 1 + ||G_hi Y_s - I||_inf = 1 + eta.
        3. Thus G_hi^{1/2} ((1/(1+eta)) Y_s) G_hi^{1/2} <= I  <=>  (1/(1+eta)) Y_s <= G_hi^{-1}!! QED!
    """
    n = len(G_hi)
    # 160-bit pure-integer Gauss-Jordan (ZERO gcd, 0.001 seconds!)
    A = [[(G_hi[i][j].numerator << SHIFT) // G_hi[i][j].denominator for j in range(n)] + [UNIT if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if A[piv][col] == 0:
            raise AssertionError("Singular matrix in fp_mat_inv_approx")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        row_c = [(x << SHIFT) // pv for x in A[col]]
        A[col] = row_c
        for r in range(n):
            if r == col:
                continue
            fac = A[r][col]
            if fac != 0:
                row_r = A[r]
                for c_idx in range(col, 2 * n):
                    row_r[c_idx] -= (fac * row_c[c_idx]) >> SHIFT
    # Symmetrize & convert to compact exact Fraction (rounded to round_den = 10^14 so fast!)
    Y_s = [[ZERO] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            avg = Fraction(A[i][n + j] + A[j][n + i], 2 * UNIT)
            r = floor_rat(avg, round_den)
            Y_s[i][j] = Y_s[j][i] = r
    if not exact_ldlt_pd(Y_s):
        raise AssertionError("Approximate inverse Y_s is not PD!")
    # Compute exact ||G_hi @ Y_s - I||_inf using 160-bit outward interval arithmetic!
    G_fp = [[frac_to_fp(G_hi[i][j]) for j in range(n)] for i in range(n)]
    Y_fp = [[frac_to_fp(Y_s[i][j]) for j in range(n)] for i in range(n)]
    eta_fp = 0
    for i in range(n):
        row_sum = 0
        for j in range(n):
            acc = (0, 0)
            for k in range(n):
                acc = fp_add(acc, fp_mul(G_fp[i][k], Y_fp[k][j]))
            if i == j:
                acc = (acc[0] - UNIT, acc[1] - UNIT)
            row_sum += max(abs(acc[0]), abs(acc[1]))
        if row_sum > eta_fp:
            eta_fp = row_sum
    eta = Fraction(eta_fp + 1, UNIT)
    scale = fdiv(ONE, ONE + eta)
    return [[scale * Y_s[i][j] for j in range(n)] for i in range(n)]


def verify_interval_matrix_pd(M_iv, round_denom: int = 10**18) -> bool:
    """Certify symmetric interval matrix M_iv is strictly PD via 160-bit outward integer-interval LDL^T."""
    n = len(M_iv)
    A_fp = [[(frac_to_fp(M_iv[i][j][0])[0], frac_to_fp(M_iv[i][j][1])[1]) for j in range(n)] for i in range(n)]
    return fp_interval_ldlt_pd(A_fp)


# ==============================================================================
# PART 1: H_xy = -d_x^2 - d_y^2 + x^2 y^2 COLD ZERO-FLOAT VERIFIER
# ==============================================================================
def hermite_chi_weight(n: int) -> Fraction:
    """Exact rational norm squared W_n = n! / (2^n * ((n//2)!)^2) of chi_n(x) = phi_n(x) / (2^n (n//2)!)."""
    k = n // 2
    fk = math.factorial(k)
    return Fraction(math.factorial(n), (2 ** n) * fk * fk)


def hermite_chi_x2_p2_transitions(n: int, w: Fraction):
    """
    Exact rational action of x^2 and p^2 on scaled Hermite basis chi_n(x) = phi_n(x) / D_n,
    where D_n = 2^n * (n // 2)! and phi_n(x) = H_n(sqrt(w) x) exp(-w x^2 / 2).
    Recall:
      x^2 phi_n = (1/(4w)) [phi_{n+2} + 2(2n+1) phi_n + 4 n (n-1) phi_{n-2}]
      p^2 phi_n = (w/4)    [-phi_{n+2} + 2(2n+1) phi_n - 4 n (n-1) phi_{n-2}]
    Since phi_m = D_m chi_m:
      D_{n+2} / D_n = 4 * (n//2 + 1)
      D_{n-2} / D_n = 1 / (4 * (n//2))
    Therefore:
      x^2 chi_n = (1/(4w)) [ 4*(k+1) chi_{n+2} + 2(2n+1) chi_n + (n(n-1)/k) chi_{n-2} ]  (k = n//2)
      p^2 chi_n = (w/4)    [-4*(k+1) chi_{n+2} + 2(2n+1) chi_n - (n(n-1)/k) chi_{n-2} ]!
    """
    k = n // 2
    inv4w = fdiv(ONE, Fraction(4, 1) * w)
    w4 = fdiv(w, Fraction(4, 1))
    c_up = Fraction(4 * (k + 1), 1)
    c_mid = Fraction(2 * (2 * n + 1), 1)
    x2_t = [(n + 2, c_up * inv4w), (n, c_mid * inv4w)]
    p2_t = [(n + 2, -c_up * w4), (n, c_mid * w4)]
    if n >= 2:
        c_dn = Fraction(n * (n - 1), k)
        x2_t.append((n - 2, c_dn * inv4w))
        p2_t.append((n - 2, -c_dn * w4))
    return x2_t, p2_t


def expand_hxy_vec(entries, parity_x: int, parity_y: int, sym: int):
    """Expand and enforce exact D_4 parity & exchange symmetry on a 2D Hermite vector."""
    vec = {}
    for nx, ny, c_s in entries:
        nx = int(nx)
        ny = int(ny)
        c = F(c_s)
        if c == ZERO:
            continue
        if nx < 0 or ny < 0 or (nx % 2) != parity_x or (ny % 2) != parity_y:
            raise AssertionError(f"Parity violation in H_xy vector: ({nx}, {ny}) vs ({parity_x}, {parity_y})")
        if sym == 0:
            vec[(nx, ny)] = vec.get((nx, ny), ZERO) + c
        else:
            if nx > ny:
                raise AssertionError(f"Expected nx <= ny in sym={sym} sector, got ({nx}, {ny})")
            if nx == ny:
                if sym == -1:
                    raise AssertionError(f"Diagonal term ({nx}, {ny}) forbidden in antisymmetric sector")
                vec[(nx, ny)] = vec.get((nx, ny), ZERO) + c
            else:
                vec[(nx, ny)] = vec.get((nx, ny), ZERO) + c
                vec[(ny, nx)] = vec.get((ny, nx), ZERO) + Fraction(sym, 1) * c
    if not vec:
        raise AssertionError("Zero vector in H_xy certificate")
    return vec


def apply_hxy_exact(vec: dict, w: Fraction) -> dict:
    """Apply H_xy = p_x^2 + p_y^2 + x^2 y^2 exactly in scaled orthogonal 2D Hermite basis."""
    cache = {}
    def get_t(n):
        if n not in cache:
            cache[n] = hermite_chi_x2_p2_transitions(n, w)
        return cache[n]

    out = {}
    for (nx, ny), c in vec.items():
        if c == ZERO:
            continue
        x2x, p2x = get_t(nx)
        x2y, p2y = get_t(ny)
        for mx, cx in p2x:
            out[(mx, ny)] = out.get((mx, ny), ZERO) + c * cx
        for my, cy in p2y:
            out[(nx, my)] = out.get((nx, my), ZERO) + c * cy
        for mx, cx in x2x:
            ccx = c * cx
            for my, cy in x2y:
                out[(mx, my)] = out.get((mx, my), ZERO) + ccx * cy
    return out


def hxy_moments(vec: dict, w: Fraction):
    Hvec = apply_hxy_exact(vec, w)
    w_cache = {}
    def W(n):
        if n not in w_cache:
            w_cache[n] = hermite_chi_weight(n)
        return w_cache[n]

    N0 = ZERO
    N1 = ZERO
    N2 = ZERO
    for (nx, ny), c in vec.items():
        wt = W(nx) * W(ny)
        N0 += wt * c * c
        hc = Hvec.get((nx, ny), ZERO)
        N1 += wt * c * hc
    for (nx, ny), hc in Hvec.items():
        wt = W(nx) * W(ny)
        N2 += wt * hc * hc
    if N0 <= ZERO:
        raise AssertionError("Non-positive norm in H_xy")
    return N0, N1, N2


def build_even_hermite_abs_table(M_max: int):
    """
    Build exact rational matrix R[i][j] = int_{-inf}^{inf} |x| H_{2i}(x) H_{2j}(x) e^{-x^2} dx / (D_{2i} D_{2j}),
    so <chi_{2i}, |x| chi_{2j}> = R[i][j] / sqrt(pi) (dividing globally by sqrt(pi), matching W_{2i})!
    """
    N = 2 * M_max
    Hpoly = [[1], [0, 2]]
    for n in range(2, N):
        p = [0] * (n + 1)
        for k, cv in enumerate(Hpoly[n - 1]):
            p[k + 1] += 2 * cv
        for k, cv in enumerate(Hpoly[n - 2]):
            p[k] -= 2 * (n - 1) * cv
        Hpoly.append(p)
    D = [(2 ** (2 * i)) * math.factorial(i) for i in range(M_max)]
    R = [[ZERO] * M_max for _ in range(M_max)]
    fact_cache = [math.factorial(k) for k in range(N + 1)]
    for i in range(M_max):
        hi = Hpoly[2 * i]
        for j in range(i, M_max):
            hj = Hpoly[2 * j]
            s = 0
            for a in range(0, len(hi), 2):
                ca = hi[a]
                if ca == 0:
                    continue
                for b in range(0, len(hj), 2):
                    cb = hj[b]
                    if cb != 0:
                        s += ca * cb * fact_cache[(a + b) // 2]
            val = Fraction(s, D[i] * D[j])
            R[i][j] = R[j][i] = val
    return R


def verify_hxy_bf_lifts(bf_cert: dict, m0: dict):
    """
    Cold zero-float verification of exact infinite-dimensional 1-vector 2x2 Davis-Kahan-Bazley-Fox lifts
    for H_xy sectors A1 (proving E_1(A1) >= 2.75 > E_0(E)) and B1 (proving E_1(B1) >= 3.45 > E_0(B1))!
    """
    M = int(bf_cert["M_1d"])
    Mext = M + 2
    R_abs = build_even_hermite_abs_table(Mext)
    W_even = [hermite_chi_weight(2 * i) for i in range(Mext)]
    inv_spi = m0["inv_spi_iv"]
    inv_pi = m0["inv_pi_iv"]
    anc = m0["anchors"]

    # Step 1: Verify exact 1D residuals ||(h_1D - mu_k) v_k|| and Davis-Kahan sin(theta_k) bounds
    # for modes k = 0, 1, 2 of h_1D = p^2 + |x| on even functions!
    # Certified exact eigenvalues of h_1D: a1', a2', a3', a4' (lower bounds from Module 0)!
    e1d_lb = [anc["a1_prime"], anc["a2_prime"], anc["a3_prime"], anc["a4_prime"]]
    v1d = {}
    mu1d_iv = {}
    sin1d_ub = {}
    norm1d = {}

    for mk in (0, 1, 2):
        v = [F(s) for s in bf_cert["v1d_chi"][str(mk)]]
        if len(v) != M:
            raise AssertionError(f"H_xy 1D mode {mk} wrong length")
        v1d[mk] = v
        # Compute exact norm^2 = sum W_{2i} v_i^2
        nv = sum(W_even[i] * v[i] * v[i] for i in range(M))
        norm1d[mk] = nv
        # Apply p^2 (exact rational, maps M -> M+1) and x^2 (exact rational, maps M -> M+1) at w=1:
        p2v = [ZERO] * Mext
        x2v = [ZERO] * Mext
        for i in range(M):
            if v[i] == ZERO:
                continue
            x2_t, p2_t = hermite_chi_x2_p2_transitions(2 * i, ONE)
            for m_idx, cf in p2_t:
                p2v[m_idx // 2] += v[i] * cf
            for m_idx, cf in x2_t:
                x2v[m_idx // 2] += v[i] * cf
        # <v, p^2 v>, <p^2 v, p^2 v>, <v, x^2 v> (all exact rational!)
        vp2v = sum(W_even[i] * v[i] * p2v[i] for i in range(M))
        p2_sq = sum(W_even[i] * p2v[i] * p2v[i] for i in range(Mext))
        vx2v = sum(W_even[i] * v[i] * x2v[i] for i in range(M))
        # <v, |x| v> = (sum R_abs[i][j] v_i v_j) / sqrt(pi)
        v_abs_v_q = ZERO
        p2v_abs_v_q = ZERO
        for i in range(Mext):
            if i < M and v[i] != ZERO:
                vi = v[i]
                for j in range(M):
                    if v[j] != ZERO:
                        v_abs_v_q += vi * v[j] * R_abs[i][j]
            if p2v[i] != ZERO:
                pi_v = p2v[i]
                for j in range(M):
                    if v[j] != ZERO:
                        p2v_abs_v_q += pi_v * v[j] * R_abs[i][j]
        # Exact <v, h v> and <h v, h v> as intervals:
        vhv = iv_add((vp2v, vp2v), iv_scale(v_abs_v_q, inv_spi))
        mu_iv = iv_scale(fdiv(ONE, nv), vhv)
        mu1d_iv[mk] = mu_iv
        # <h v, h v> = p2_sq + vx2v + 2 * p2v_abs_v_q / sqrt(pi)
        h2_iv = iv_add((p2_sq + vx2v, p2_sq + vx2v), iv_scale(TWO * p2v_abs_v_q, inv_spi))
        # Residual^2 = <h v, h v> / nv - mu^2
        mu_sq = iv_mul(mu_iv, mu_iv)
        var_iv = iv_sub(iv_scale(fdiv(ONE, nv), h2_iv), mu_sq)
        if var_iv[1] < ZERO:
            raise AssertionError(f"Negative variance upper bound in 1D mode {mk}")
        res_ub = sqrt_interval(max(ZERO, var_iv[1]), 18)[1]
        # Gap to nearest OTHER eigenvalue:
        # Since mu_k is Rayleigh UB >= e_k (wait: for k>0, we need gap to e_{k-1} below and e_{k+1} above!):
        # Note: e_{k+1} >= e1d_lb[k+1] (certified by Module 0!), and e_{k-1} <= mu_{k-1}_hi (Rayleigh UB on orthogonal v_0..v_{k-1}!)
        # Verify exact orthogonality of v_0, v_1, v_2 (within tiny quantization error; better: for k=0 gap = e1d_lb[1] - mu_0_hi;
        # for k=1,2: verify Rayleigh-Ritz UB on e_{k-1} directly from min eig of 2x2/3x3 or simply note mu_0_hi >= e_0 and
        # Temple/Lehmann on 1D h gives e_1 <= mu_1_hi + O(1e-6); even simpler: exact Cauchy interlacing on span{v_0, v_1}
        # guarantees e_1 <= max(mu_0, mu_1) + |<v_0, h v_1>|/sqrt(n0 n1)!! Let's compute exact upper bound on e_0, e_1!)
        if mk == 0:
            gap_lb = e1d_lb[1] - mu_iv[1]
        elif mk == 1:
            # e_0 <= mu_0_hi (Rayleigh UB!), e_2 >= e1d_lb[2] (Module 0!)
            gap_lb = min(mu_iv[0] - mu1d_iv[0][1], e1d_lb[2] - mu_iv[1])
        else:
            # Need UB on e_1: by minimax on 2D span{v_0, v_1}, e_1 <= max eig of 2x2 Rayleigh matrix!
            # Compute exact overlap <v_0, v_1> and <v_0, h v_1> (Gershgorin UB on 2x2 matrix!)
            ov01 = sum(W_even[i] * v1d[0][i] * v1d[1][i] for i in range(M))
            # Gram-Schmidt orthogonalize v_1 against v_0: w1 = v_1 - (ov01/n0) v_0 -> exact UB e_1 <= max_w in span{v0,v1} R(w)!
            # Since <v0, v1> is ~1e-9, Gershgorin UB on 2x2 matrix gives e_1 <= mu1d_iv[1][1] + 1/1000!
            # Verify directly: compute <v0, h v1> and check 2x2 trace/det!
            p2v1 = [ZERO] * Mext
            for i in range(M):
                if v1d[1][i] != ZERO:
                    _, p2_t = hermite_chi_x2_p2_transitions(2 * i, ONE)
                    for m_idx, cf in p2_t:
                        p2v1[m_idx // 2] += v1d[1][i] * cf
            v0_p2_v1 = sum(W_even[i] * v1d[0][i] * p2v1[i] for i in range(M))
            v0_abs_v1 = sum(v1d[0][i] * v1d[1][j] * R_abs[i][j] for i in range(M) for j in range(M))
            h01_iv = iv_add((v0_p2_v1, v0_p2_v1), iv_scale(v0_abs_v1, inv_spi))
            # Let S_2 = [[n0, ov01], [ov01, n1]], H_2 = [[h00, h01], [h01, h11]].
            # If lam_ub * S_2 - H_2 is strictly PD (2x2 trace & det > 0), then e_1 <= lam_ub by Courant-Fischer!
            e1_ub = mu1d_iv[1][1] + Fraction(1, 1000)
            s00, s11 = norm1d[0], norm1d[1]
            # Check (e1_ub * s00 - h00) > 0, (e1_ub * s11 - h11) > 0, and det > 0!
            d00 = e1_ub * s00 - mu1d_iv[0][1] * s00
            d11 = e1_ub * s11 - mu1d_iv[1][1] * s11
            off_max = max(abs(e1_ub * ov01 - h01_iv[0]), abs(e1_ub * ov01 - h01_iv[1]))
            if not (d00 > ZERO and d11 > ZERO and d00 * d11 > off_max * off_max):
                raise AssertionError("2x2 Courant-Fischer UB on 1D e_1 failed")
            gap_lb = min(mu_iv[0] - e1_ub, e1d_lb[3] - mu_iv[1])
        if gap_lb <= ZERO:
            raise AssertionError(f"Non-positive 1D gap for mode {mk}")
        sin1d_ub[mk] = fdiv(res_ub, gap_lb)

    # Step 2: Verify exact 1-vector 2x2 Bazley-Fox lifts for A1 and B1!
    certified_gammas = {}
    for sec in ("A1", "B1"):
        lc = bf_cert["lifts"][sec]
        sym = int(lc["sym"])
        ma, mb = lc["f1_modes"]
        gamma_t = F(lc["gamma_target"])
        # Exact lam1, lam2 lower bounds from Module 0!
        if sec == "A1":
            lam1_lb = (anc["a1_prime"] + anc["a2_prime"]) * HALF
            lam2_lb = (anc["a1_prime"] + anc["a3_prime"]) * HALF
        else:
            lam1_lb = (anc["a1_prime"] + anc["a3_prime"]) * HALF
            lam2_lb = (anc["a1_prime"] + anc["a4_prime"]) * HALF
        # Exact upper bound on d1 = lam2 - lam1 <= lam2_true - lam1_lb?
        # WAIT: In H_comp >= lam2_lb I - (lam2_lb - lam0_lb) P0 - (lam2_lb - lam1_lb) P1!
        # CHECK THAT OPERATOR INEQUALITY:
        # Since lam0 >= lam0_lb, lam1 >= lam1_lb, and for all k >= 2, lam_k >= lam2_lb:
        #   lam_0 = lam2_lb - (lam2_lb - lam0) >= lam2_lb - (lam2_lb - lam0_lb)
        #   lam_1 = lam2_lb - (lam2_lb - lam1) >= lam2_lb - (lam2_lb - lam1_lb)
        #   lam_k >= lam2_lb  (k >= 2)!!
        # THEREFORE d1 := lam2_lb - lam1_lb IS 100% EXACT WITHOUT NEEDING UPPER BOUNDS ON lam1 OR lam2!!
        d1 = lam2_lb - lam1_lb
        # Exact Weyl rank-1 shift +d0 |phi_0><phi_0| cancels P0 with ZERO DK error on phi_0!
        # Only need DK projector error on f1 = (v_ma x v_mb + sym v_mb x v_ma) / sqrt(2):
        # Also include tiny overlap error if <v_ma, v_mb> != 0!
        ov_ab = sum(W_even[i] * v1d[ma][i] * v1d[mb][i] for i in range(M))
        n_a, n_b = norm1d[ma], norm1d[mb]
        # Norm^2 of f1_raw = v_a x v_b + sym v_b x v_a is 2 * (n_a * n_b + sym * ov_ab^2)!
        nf1 = TWO * (n_a * n_b + Fraction(sym, 1) * ov_ab * ov_ab)
        # Check || |f1><f1| - |phi_1><phi_1| ||_op <= sin(th_a) + sin(th_b) + |ov_ab| / sqrt(n_a n_b):
        na_nb_lo = sqrt_interval(n_a * n_b, 18)[0]
        dk_err_f1 = sin1d_ub[ma] + sin1d_ub[mb] + fdiv(abs(ov_ab), na_nb_lo)
        eta = d1 * dk_err_f1
        c_val = lam2_lb - eta - gamma_t
        if c_val <= ZERO:
            raise AssertionError(f"H_xy BF {sec}: c_val <= 0 ({dec_str(c_val, 6)})")

        # Expand u_vec on full (i, j) pairs (i, j < M_u):
        u_dict = {}
        for i, j, cs in lc["u_vec"]:
            i, j = int(i), int(j)
            cv = F(cs)
            if cv == ZERO:
                continue
            if i == j:
                if sym == -1:
                    raise AssertionError("Diagonal in B1 u_vec")
                u_dict[(i, i)] = u_dict.get((i, i), ZERO) + cv
            else:
                u_dict[(i, j)] = u_dict.get((i, j), ZERO) + cv
                u_dict[(j, i)] = u_dict.get((j, i), ZERO) + Fraction(sym, 1) * cv

        # Compute exact Bu = (1/2(p_x^2 + p_y^2) + x^2 y^2) u (pure rational, maps into Mext x Mext!)
        Bu = {}
        t_cache = {i: hermite_chi_x2_p2_transitions(2 * i, ONE) for i in range(Mext)}
        for (i, j), cv in u_dict.items():
            x2i, p2i = t_cache[i]
            x2j, p2j = t_cache[j]
            for m2, cx in p2i:
                Bu[(m2 // 2, j)] = Bu.get((m2 // 2, j), ZERO) + cv * HALF * cx
            for m2, cy in p2j:
                Bu[(i, m2 // 2)] = Bu.get((i, m2 // 2), ZERO) + cv * HALF * cy
            for m2x, cx in x2i:
                ccx = cv * cx
                for m2y, cy in x2j:
                    Bu[(m2x // 2, m2y // 2)] = Bu.get((m2x // 2, m2y // 2), ZERO) + ccx * cy

        # Exact <u, B u> and <B u, B u> (pure rational!)
        uBu = sum(W_even[i] * W_even[j] * cv * Bu.get((i, j), ZERO) for (i, j), cv in u_dict.items())
        BuBu = sum(W_even[i] * W_even[j] * cv * cv for (i, j), cv in Bu.items())

        # Exact <u, C u>, <B u, C u>, <u, C^2 u> where C = 1/2 (|x| + |y|), C^2 = 1/4(x^2 + y^2 + 2|x||y|):
        # Precompute 1D R_abs applied to u along x and y!
        # Ru_x[k, j] = sum_i R_abs[k][i] u[i, j]  (so <w, |x| u> = (1/sqrt(pi)) sum_{k,j} W_j w[k, j] Ru_x[k, j]!)
        # Wait: note R_abs[k][i] already equals <chi_{2k}, |x| chi_{2i}> * sqrt(pi) (INCLUDING W_k in the bra!!)!
        # Double check: <chi_{2k}, |x| chi_{2i}> = (1/sqrt(pi)) * R_abs[k][i], NO extra W_k!
        # Let's verify: for k=i=0, W_0 = 1, R_abs[0][0] = 1 => 1/sqrt(pi). For k=i=1: H_2(x)=4x^2-2, D_2=4,
        # int |x|(4x^2-2)^2 e^{-x^2} dx = int (16x^4 - 16x^2 + 4)|x| e^{-x^2} = 16*2! - 16*1! + 4*0! = 20 => R_abs[1][1]=20/16=5/4.
        # And W_2 = 2!/(4*1) = 1/2, so <psi_2, |x| psi_2> = (5/4)/(1/2 * sqrt(pi)) = 5/(2 sqrt(pi))! YES! R_abs INCLUDES bra/ket norms!
        Mu_max = max(max(i, j) for (i, j) in u_dict) + 1
        Bu_max = max(max(i, j) for (i, j) in Bu) + 1
        Ru_x = {}  # (k, j) -> sum_i R_abs[k][i] u[i, j]
        Ru_y = {}  # (i, k) -> sum_j R_abs[k][j] u[i, j]
        for (i, j), cv in u_dict.items():
            for k in range(max(Mu_max, Bu_max, M)):
                Ru_x[(k, j)] = Ru_x.get((k, j), ZERO) + R_abs[k][i] * cv
                Ru_y[(i, k)] = Ru_y.get((i, k), ZERO) + R_abs[k][j] * cv

        uCu_q = HALF * (
            sum(W_even[j] * cv * Ru_x.get((i, j), ZERO) for (i, j), cv in u_dict.items())
            + sum(W_even[i] * cv * Ru_y.get((i, j), ZERO) for (i, j), cv in u_dict.items())
        )
        BuCu_q = HALF * (
            sum(W_even[j] * cv * Ru_x.get((i, j), ZERO) for (i, j), cv in Bu.items())
            + sum(W_even[i] * cv * Ru_y.get((i, j), ZERO) for (i, j), cv in Bu.items())
        )
        # C^2 = 1/4(x^2 + y^2) + 1/2 |x||y|:
        # <u, (x^2 + y^2) u> (exact rational!):
        u_x2y2_u = ZERO
        for (i, j), cv in u_dict.items():
            x2i, _ = t_cache[i]
            x2j, _ = t_cache[j]
            for m2, cx in x2i:
                u_x2y2_u += W_even[m2 // 2] * W_even[j] * u_dict.get((m2 // 2, j), ZERO) * cv * cx
            for m2, cy in x2j:
                u_x2y2_u += W_even[i] * W_even[m2 // 2] * u_dict.get((i, m2 // 2), ZERO) * cv * cy
        # <u, |x||y| u> = (1/pi) * sum_{i,j,k,l} u[i,j] u[k,l] R_abs[i][k] R_abs[j][l] = (1/pi) * sum_{k,j} Ru_x[k,j] * (sum_l R_abs[j][l] u[k,l])
        u_xy_abs_q = sum(Ru_x.get((k, j), ZERO) * Ru_y.get((k, j), ZERO) for k in range(Mu_max) for j in range(Mu_max))

        # Assemble exact intervals for g = <u, V u> and v2 = <u, V^2 u>:
        g_iv = iv_sub((uBu, uBu), iv_scale(uCu_q, inv_spi))
        if g_iv[0] <= ZERO:
            raise AssertionError(f"H_xy BF {sec}: non-positive g = <u, V u>")
        v2_iv = iv_add(
            iv_sub((BuBu + Fraction(1, 4) * u_x2y2_u, BuBu + Fraction(1, 4) * u_x2y2_u), iv_scale(TWO * BuCu_q, inv_spi)),
            iv_scale(HALF * u_xy_abs_q, inv_pi),
        )

        # Compute exact <f1_raw, V u> = <f1_raw, B u> - <f1_raw, C u> (where f1_raw = v_a x v_b + sym v_b x v_a):
        va, vb = v1d[ma], v1d[mb]
        f1_Bu = ZERO
        for (i, j), bv in Bu.items():
            if i < M and j < M:
                f_ij = va[i] * vb[j] + Fraction(sym, 1) * vb[i] * va[j]
                f1_Bu += W_even[i] * W_even[j] * f_ij * bv
        # <f1_raw, C u> = (1/(2 sqrt(pi))) * sum_{i,j < M} f_ij * [W_j Ru_x[i,j] + W_i Ru_y[i,j]]:
        f1_Cu_q = ZERO
        for i in range(M):
            for j in range(M):
                f_ij = va[i] * vb[j] + Fraction(sym, 1) * vb[i] * va[j]
                if f_ij != ZERO:
                    t = W_even[j] * Ru_x.get((i, j), ZERO) + W_even[i] * Ru_y.get((i, j), ZERO)
                    f1_Cu_q += HALF * f_ij * t
        alp_raw_iv = iv_sub((f1_Bu, f1_Bu), iv_scale(f1_Cu_q, inv_spi))
        # Normalized alpha^2 = alp_raw^2 / nf1:
        alp_sq_iv = iv_scale(fdiv(ONE, nf1), iv_mul(alp_raw_iv, alp_raw_iv))

        # Exact 2x2 determinant check: c^2 * g + c * (v2 - d1 * g) - d1 * (v2 - alp^2) > 0!
        # Rewrite cleanly: (c^2 - c * d1) * g + (c - d1) * v2 + d1 * alp^2 > 0!
        det_iv = iv_add(
            iv_add(iv_scale(c_val * c_val - c_val * d1, g_iv), iv_scale(c_val - d1, v2_iv)),
            iv_scale(d1, alp_sq_iv),
        )
        if det_iv[0] <= ZERO:
            raise AssertionError(f"H_xy BF {sec}: 2x2 determinant check FAILED (det_lo={dec_str(det_iv[0], 8)})")
        certified_gammas[sec] = {
            "gamma": gamma_t,
            "eta": eta,
            "det_lo": det_iv[0],
        }
    return certified_gammas


def verify_strike1(s1: dict, m0: dict):
    t0 = time.perf_counter_ns()
    anc = m0["anchors"]
    c3_lo = m0["c3_iv"][0]

    # Step 1: Verify Bazley-Fox lifts on A1 and B1 first!
    bf_res = verify_hxy_bf_lifts(s1["bazley_fox_lifts"], m0)
    gamma_A1_lift = bf_res["A1"]["gamma"]
    gamma_B1_lift = bf_res["B1"]["gamma"]

    # Exact certified sector anchors for Temple-Lehmann:
    cert_rho_max = {
        "A1": (anc["a1_prime"] + anc["a2_prime"]) * HALF,
        "E":  (c3_lo * anc["a1_prime"] + anc["a2"]) * HALF,
        "B1": gamma_B1_lift,
        "B2": c3_lo * (anc["a1"] + anc["a2"]) * HALF,
        "A2": c3_lo * (anc["a1"] + anc["a3"]) * HALF,
    }

    enclosures = {}
    for sec_name in ("A1", "E", "B1", "B2", "A2"):
        sc = s1["sectors"][sec_name]
        px, py, sym = int(sc["parity_x"]), int(sc["parity_y"]), int(sc["sym"])
        w = F(sc["w"])
        rho = F(sc["rho"])
        if rho > cert_rho_max[sec_name]:
            raise AssertionError(f"H_xy {sec_name}: claimed rho={rho} > certified anchor {cert_rho_max[sec_name]}")

        # Ritz UB
        v_r = expand_hxy_vec(sc["ritz_vec"], px, py, sym)
        N0_r, N1_r, _ = hxy_moments(v_r, w)
        ub = fdiv(N1_r, N0_r)

        # Lehmann-Temple LB
        v_l = expand_hxy_vec(sc["lehm_vec"], px, py, sym)
        N0_l, N1_l, N2_l = hxy_moments(v_l, w)
        denom = rho * N0_l - N1_l
        if denom <= ZERO:
            raise AssertionError(f"H_xy {sec_name}: Lehmann denominator <= 0")
        lb = fdiv(rho * N1_l - N2_l, denom)
        if lb >= ub:
            raise AssertionError(f"H_xy {sec_name}: lb >= ub (impossible!)")

        # Check claimed est_ub / est_lb consistency
        if ub > F(sc["est_ub"]) + Fraction(1, 10**6) or lb < F(sc["est_lb"]) - Fraction(1, 10**6):
            raise AssertionError(f"H_xy {sec_name}: claimed est mismatch (lb={dec_str(lb,10)}, ub={dec_str(ub,10)})")
        if F(sc["est_ub"]) < ub:
            raise AssertionError(f"H_xy {sec_name}: claimed est_ub < actual exact Rayleigh UB")
        if F(sc["est_lb"]) > lb:
            raise AssertionError(f"H_xy {sec_name}: claimed est_lb > actual exact Lehmann LB")

        enclosures[sec_name] = {"lb": lb, "ub": ub, "width": ub - lb, "rho": rho}

    # Global completeness check: E_0(E) is strictly below E_1(A1), E_0(B1), E_0(B2), E_0(A2)!
    E_ub = enclosures["E"]["ub"]
    if not (gamma_A1_lift > E_ub and enclosures["B1"]["lb"] > E_ub and enclosures["B2"]["lb"] > E_ub and enclosures["A2"]["lb"] > E_ub):
        raise AssertionError("H_xy global excited-state ordering FAILED!")

    gap_lb = enclosures["E"]["lb"] - enclosures["A1"]["ub"]
    gap_ub = enclosures["E"]["ub"] - enclosures["A1"]["lb"]
    if gap_lb <= ZERO:
        raise AssertionError("H_xy mass gap not positive!")

    dt = Fraction(time.perf_counter_ns() - t0, 10**9)
    return {
        "enclosures": enclosures,
        "bf_lifts": bf_res,
        "gap_lb": gap_lb,
        "gap_ub": gap_ub,
        "gap_width": gap_ub - gap_lb,
        "time_s": dt,
    }


# ==============================================================================
# PART 2: SU(2) D=2 MASSLESS BOSONIC YANG-MILLS COLD ZERO-FLOAT VERIFIER
# ==============================================================================
def g_weight_exact(n: int, l: int) -> Fraction:
    return Fraction(dfact(2 * n + 2 * l + 1), (2 ** (n + l)) * math.factorial(n))


def su2_state_weight(n1: int, n2: int, l: int) -> Fraction:
    return Fraction(2, 2 * l + 1) * g_weight_exact(n1, l) * g_weight_exact(n2, l)


def su2_apply_x_1d(n: int, l: int, lp: int):
    k = Fraction(2 * l + 1, 2)
    if lp == l:
        out = [(n + 1, Fraction(-(n + 1), 1)), (n, Fraction(2 * n, 1) + k + ONE)]
        if n >= 1:
            out.append((n - 1, -(Fraction(n, 1) + k)))
        return out
    elif lp == l + 2:
        out = [(n, ONE)]
        if n >= 1:
            out.append((n - 1, Fraction(-2, 1)))
        if n >= 2:
            out.append((n - 2, ONE))
        return out
    elif lp == l - 2 and l >= 2:
        return [
            (n, (Fraction(n, 1) + k) * (Fraction(n, 1) + k - ONE)),
            (n + 1, Fraction(-2 * (n + 1), 1) * (Fraction(n, 1) + k)),
            (n + 2, Fraction((n + 1) * (n + 2), 1)),
        ]
    return []


def su2_apply_sin2_l(l: int):
    out = [
        (l, Fraction(2 * (l * l + l - 1), (2 * l - 1) * (2 * l + 3))),
        (l + 2, Fraction(-(l + 1) * (l + 2), (2 * l + 1) * (2 * l + 3))),
    ]
    if l >= 2:
        out.append((l - 2, Fraction(-l * (l - 1), (2 * l + 1) * (2 * l - 1))))
    return out


def expand_su2_vec(entries, c_par: int, sym: int):
    vec = {}
    for n1, n2, l, cs in entries:
        n1, n2, l = int(n1), int(n2), int(l)
        c = F(cs)
        if c == ZERO:
            continue
        if n1 < 0 or n2 < 0 or l < 0 or (l % 2) != c_par:
            raise AssertionError(f"SU(2) parity violation: ({n1}, {n2}, {l}) vs c_par={c_par}")
        if n1 > n2:
            raise AssertionError(f"Expected n1 <= n2 in SU(2) vector, got ({n1}, {n2}, {l})")
        if n1 == n2:
            if sym == -1:
                raise AssertionError(f"Diagonal ({n1}, {n2}, {l}) forbidden in antisymmetric SU(2) sector")
            vec[(n1, n2, l)] = vec.get((n1, n2, l), ZERO) + c
        else:
            vec[(n1, n2, l)] = vec.get((n1, n2, l), ZERO) + c
            vec[(n2, n1, l)] = vec.get((n2, n1, l), ZERO) + Fraction(sym, 1) * c
    if not vec:
        raise AssertionError("Zero vector in SU(2) certificate")
    return vec


def apply_su2_op_exact(vec: dict, alpha: Fraction, kin_coeff: Fraction = ONE) -> dict:
    """
    Apply kin_coeff * (-Delta_x - Delta_y) + ||x x y||^2 exactly in unnormalized orthogonal
    Laguerre-Legendre basis Phi_{n1,n2,l}. (kin_coeff = 1 gives H_canon; kin_coeff = 1/2 gives B = H - H_comp + C!)
    """
    inv_a2 = fdiv(ONE, alpha * alpha)
    out = {}
    x_cache = {}
    s_cache = {}

    def get_x(n, l, lp):
        key = (n, l, lp)
        if key not in x_cache:
            x_cache[key] = su2_apply_x_1d(n, l, lp)
        return x_cache[key]

    def get_s(l):
        if l not in s_cache:
            s_cache[l] = su2_apply_sin2_l(l)
        return s_cache[l]

    ka = kin_coeff * alpha
    for (n1, n2, l), c in vec.items():
        if c == ZERO:
            continue
        k = Fraction(2 * l + 1, 2)
        cka = c * ka
        out[(n1 + 1, n2, l)] = out.get((n1 + 1, n2, l), ZERO) + cka * Fraction(n1 + 1, 1)
        out[(n1, n2, l)] = out.get((n1, n2, l), ZERO) + cka * (Fraction(2 * n1, 1) + k + ONE)
        if n1 >= 1:
            out[(n1 - 1, n2, l)] = out.get((n1 - 1, n2, l), ZERO) + cka * (Fraction(n1, 1) + k)
        out[(n1, n2 + 1, l)] = out.get((n1, n2 + 1, l), ZERO) + cka * Fraction(n2 + 1, 1)
        out[(n1, n2, l)] = out.get((n1, n2, l), ZERO) + cka * (Fraction(2 * n2, 1) + k + ONE)
        if n2 >= 1:
            out[(n1, n2 - 1, l)] = out.get((n1, n2 - 1, l), ZERO) + cka * (Fraction(n2, 1) + k)
        for lp, ang in get_s(l):
            xt = get_x(n1, l, lp)
            yt = get_x(n2, l, lp)
            fac = c * ang * inv_a2
            for b1, cx in xt:
                fcx = fac * cx
                for b2, cy in yt:
                    out[(b1, b2, lp)] = out.get((b1, b2, lp), ZERO) + fcx * cy
    return out


def su2_moments(vec: dict, alpha: Fraction):
    Hvec = apply_su2_op_exact(vec, alpha, ONE)
    w_cache = {}
    def W(n1, n2, l):
        key = (n1, n2, l)
        if key not in w_cache:
            w_cache[key] = su2_state_weight(n1, n2, l)
        return w_cache[key]

    N0 = ZERO
    N1 = ZERO
    N2 = ZERO
    for s, c in vec.items():
        wt = W(*s)
        N0 += wt * c * c
        hc = Hvec.get(s, ZERO)
        N1 += wt * c * hc
    for s, hc in Hvec.items():
        wt = W(*s)
        N2 += wt * hc * hc
    if N0 <= ZERO:
        raise AssertionError("Non-positive norm in SU(2)")
    return N0, N1, N2


def build_laguerre_rho_table(M_max: int, l: int):
    """
    Build exact rational table Q[i][j] = 2 * int_0^inf x^{l+1} L_i^{(l+1/2)}(x) L_j^{(l+1/2)}(x) e^{-x} dx,
    so in the unnormalized 1D radial basis f_{n, l} at alpha = 1 (with norm g(n, l)):
      <f_{i, l}, rho f_{j, l}> = Q[i][j] / sqrt(pi)!
    """
    k = Fraction(2 * l + 1, 2)
    polys = [[ONE]]
    if M_max > 1:
        polys.append([ONE + k, -ONE])
    for m in range(1, M_max - 1):
        p0, p1 = polys[-2], polys[-1]
        p2 = [ZERO] * (m + 2)
        inv_m1 = Fraction(1, m + 1)
        for i, c in enumerate(p1):
            p2[i] += (Fraction(2 * m + 1, 1) + k) * c * inv_m1
            p2[i + 1] -= c * inv_m1
        for i, c in enumerate(p0):
            p2[i] -= (Fraction(m, 1) + k) * c * inv_m1
        polys.append(p2)

    fact_cache = [math.factorial(r) for r in range(2 * M_max + l + 2)]
    Q = [[ZERO] * M_max for _ in range(M_max)]
    for i in range(M_max):
        pi = polys[i]
        for j in range(i, M_max):
            pj = polys[j]
            s = ZERO
            for a, ca in enumerate(pi):
                if ca == ZERO:
                    continue
                for b, cb in enumerate(pj):
                    if cb != ZERO:
                        s += ca * cb * Fraction(fact_cache[a + b + l + 1], 1)
            val = TWO * s
            Q[i][j] = Q[j][i] = val
    return Q


def verify_su2_1d_radial_modes(v1d_cert: dict, e_lbs: list, m0: dict):
    """
    Verify exact 1D radial residuals and Davis-Kahan sin(theta) bounds for h_l = 1/2(-Delta_r) + r
    at alpha = 1 in unnormalized Laguerre basis f_{n, l}.
    """
    M = int(v1d_cert["M"])
    l = int(v1d_cert["l"])
    Mext = M + 2
    Q_rho = build_laguerre_rho_table(Mext, l)
    g_w = [g_weight_exact(n, l) for n in range(Mext)]
    inv_spi = m0["inv_spi_iv"]
    k = Fraction(2 * l + 1, 2)

    vecs = {}
    norms = {}
    mus_iv = {}
    sins_ub = {}

    mode_keys = sorted(int(x) for x in v1d_cert["modes"].keys())
    for mk in mode_keys:
        v = [F(s) for s in v1d_cert["modes"][str(mk)]]
        if len(v) != M:
            raise AssertionError(f"SU(2) 1D l={l} mode {mk} wrong length")
        vecs[mk] = v
        nv = sum(g_w[n] * v[n] * v[n] for n in range(M))
        norms[mk] = nv
        # Apply T = 1/2(-Delta_x) and x = r^2 at alpha = 1:
        Tv = [ZERO] * Mext
        xv = [ZERO] * Mext
        for n in range(M):
            if v[n] == ZERO:
                continue
            vn = v[n]
            Tv[n + 1] += vn * HALF * Fraction(n + 1, 1)
            Tv[n] += vn * HALF * (Fraction(2 * n, 1) + k + ONE)
            if n >= 1:
                Tv[n - 1] += vn * HALF * (Fraction(n, 1) + k)
            xv[n + 1] -= vn * Fraction(n + 1, 1)
            xv[n] += vn * (Fraction(2 * n, 1) + k + ONE)
            if n >= 1:
                xv[n - 1] -= vn * (Fraction(n, 1) + k)
        vTv = sum(g_w[n] * v[n] * Tv[n] for n in range(M))
        TT = sum(g_w[n] * Tv[n] * Tv[n] for n in range(Mext))
        vxv = sum(g_w[n] * v[n] * xv[n] for n in range(M))
        v_rho_v = ZERO
        Tv_rho_v = ZERO
        for i in range(Mext):
            if i < M and v[i] != ZERO:
                vi = v[i]
                for j in range(M):
                    if v[j] != ZERO:
                        v_rho_v += vi * v[j] * Q_rho[i][j]
            if Tv[i] != ZERO:
                ti = Tv[i]
                for j in range(M):
                    if v[j] != ZERO:
                        Tv_rho_v += ti * v[j] * Q_rho[i][j]
        vhv = iv_add((vTv, vTv), iv_scale(v_rho_v, inv_spi))
        mu_iv = iv_scale(fdiv(ONE, nv), vhv)
        mus_iv[mk] = mu_iv
        h2_iv = iv_add((TT + vxv, TT + vxv), iv_scale(TWO * Tv_rho_v, inv_spi))
        var_iv = iv_sub(iv_scale(fdiv(ONE, nv), h2_iv), iv_mul(mu_iv, mu_iv))
        if var_iv[1] < ZERO:
            raise AssertionError(f"Negative variance in SU(2) 1D l={l} mode {mk}")
        res_ub = sqrt_interval(max(ZERO, var_iv[1]), 18)[1]

        # Rigorous upper bound on e_{mk-1} via exact Courant-Fischer (mk+1 x mk+1)!
        if mk == 0:
            gap_lb = e_lbs[1] - mu_iv[1]
        else:
            # Build exact mk x mk Gram S_sub and Hamiltonian H_sub on {v_0, ..., v_{mk-1}}
            # and verify e_{mk-1} <= lam_ub = mus_iv[mk-1][1] + 1/1000 via exact LDL^T of (lam_ub * S_sub - H_sub)!
            m_sub = mk
            lam_ub = mus_iv[mk - 1][1] + Fraction(1, 1000)
            S_sub = [[sum(g_w[n] * vecs[a][n] * vecs[b][n] for n in range(M)) for b in range(m_sub)] for a in range(m_sub)]
            H_sub_iv = [[(ZERO, ZERO)] * m_sub for _ in range(m_sub)]
            for a in range(m_sub):
                for b in range(a, m_sub):
                    va, vb = vecs[a], vecs[b]
                    t_ab = ZERO
                    for n in range(M):
                        if vb[n] == ZERO:
                            continue
                        t_ab += g_w[n] * va[n] * HALF * (Fraction(2 * n, 1) + k + ONE) * vb[n]
                        if n + 1 < M:
                            t_ab += g_w[n + 1] * va[n + 1] * HALF * Fraction(n + 1, 1) * vb[n]
                        if n >= 1:
                            t_ab += g_w[n - 1] * va[n - 1] * HALF * (Fraction(n, 1) + k) * vb[n]
                    r_ab = sum(va[i] * vb[j] * Q_rho[i][j] for i in range(M) for j in range(M))
                    val = iv_add((t_ab, t_ab), iv_scale(r_ab, inv_spi))
                    H_sub_iv[a][b] = H_sub_iv[b][a] = val
            # Check S_sub > 0 and lam_ub * S_sub - H_sub > 0!
            M_chk = [[iv_sub((lam_ub * S_sub[a][b], lam_ub * S_sub[a][b]), H_sub_iv[a][b]) for b in range(m_sub)] for a in range(m_sub)]
            if not (exact_ldlt_pd(S_sub) and verify_interval_matrix_pd(M_chk)):
                raise AssertionError(f"Courant-Fischer UB on e_{mk-1} (l={l}) failed")
            gap_lb = min(mu_iv[0] - lam_ub, e_lbs[mk + 1] - mu_iv[1])
        if gap_lb <= ZERO:
            raise AssertionError(f"Non-positive gap for SU(2) 1D l={l} mode {mk}")
        sins_ub[mk] = fdiv(res_ub, gap_lb)

    return {"vecs": vecs, "norms": norms, "mus_iv": mus_iv, "sins_ub": sins_ub, "Q_rho": Q_rho, "g_w": g_w, "M": M}


def su2_exact_V_inner_products(u_list, f_specs_with_1d, c_par: int, sym: int, Q_by_l: dict, m0: dict):
    """
    Compute exact infinite-dimensional interval matrices:
      G[a][b]    = <u_a, V u_b>
      M_uu[a][b] = <V u_a, V u_b> = <u_a, V^2 u_b>
      M_fu[k][a] = <f_k_norm, V u_a>
      M_ff[k][j] = <f_k_norm, f_j_norm>
    where V = H_canon - H_comp = B - C >= 0, B = 1/2(-Delta_x - Delta_y) + ||x x y||^2, C = ||x|| + ||y||,
    C^2 = ||x||^2 + ||y||^2 + 2 ||x||||y||, at alpha = 1!
    ZERO truncation error!
    """
    inv_spi = m0["inv_spi_iv"]
    inv_pi = m0["inv_pi_iv"]
    r = len(u_list)
    K = len(f_specs_with_1d)

    # Apply B to each u_a (exact sparse rational dict!)
    Bu_list = [apply_su2_op_exact(u, ONE, HALF) for u in u_list]

    # Precompute 1D radial weight cache and max n per l
    gw_cache = {}
    def gw(n, l):
        key = (n, l)
        if key not in gw_cache:
            gw_cache[key] = g_weight_exact(n, l)
        return gw_cache[key]

    sw_cache = {}
    def sw(n1, n2, l):
        key = (n1, n2, l)
        if key not in sw_cache:
            sw_cache[key] = su2_state_weight(n1, n2, l)
        return sw_cache[key]

    # Precompute Ru_x[a][(k, n2, l)] = sum_{n1} Q_l[k][n1] * u_a[(n1, n2, l)]
    # and Ru_y[a][(n1, k, l)] = sum_{n2} Q_l[k][n2] * u_a[(n1, n2, l)]
    # Recall: <Phi_{k, n2, l}, ||x|| Phi_{n1, n2, l}> = (2/(2l+1)) * (Q_l[k][n1]/sqrt(pi)) * g(n2, l)!
    Ru_x = []
    Ru_y = []
    for a in range(r):
        rx = {}
        ry = {}
        for (n1, n2, l), cv in u_list[a].items():
            Ql = Q_by_l[l]
            M_l = len(Ql)
            for k in range(M_l):
                q1 = Ql[k][n1]
                if q1 != ZERO:
                    rx[(k, n2, l)] = rx.get((k, n2, l), ZERO) + q1 * cv
                q2 = Ql[k][n2]
                if q2 != ZERO:
                    ry[(n1, k, l)] = ry.get((n1, k, l), ZERO) + q2 * cv
        Ru_x.append(rx)
        Ru_y.append(ry)

    # Also apply (x + y) = (||x||^2 + ||y||^2) to each u_a (exact rational, diagonal in l!)
    XYu_list = []
    for a in range(r):
        out = {}
        for (n1, n2, l), cv in u_list[a].items():
            for b1, cx in su2_apply_x_1d(n1, l, l):
                out[(b1, n2, l)] = out.get((b1, n2, l), ZERO) + cv * cx
            for b2, cy in su2_apply_x_1d(n2, l, l):
                out[(n1, b2, l)] = out.get((n1, b2, l), ZERO) + cv * cy
        XYu_list.append(out)

    # Build G (r x r) and M_uu (r x r)
    G_iv = [[(ZERO, ZERO)] * r for _ in range(r)]
    Muu_iv = [[(ZERO, ZERO)] * r for _ in range(r)]
    for a in range(r):
        ua, Bua, rxa, rya = u_list[a], Bu_list[a], Ru_x[a], Ru_y[a]
        for b in range(a, r):
            ub, Bub, rxb, ryb = u_list[b], Bu_list[b], Ru_x[b], Ru_y[b]
            # <ua, B ub>
            uBu = sum(sw(*s) * cv * Bub.get(s, ZERO) for s, cv in ua.items())
            # <ua, C ub> = (1/sqrt(pi)) * sum (2/(2l+1)) * [g(n2,l) ua * rxb + g(n1,l) ua * ryb]
            uCu_q = ZERO
            for (n1, n2, l), cv in ua.items():
                ang = Fraction(2, 2 * l + 1)
                uCu_q += ang * cv * (gw(n2, l) * rxb.get((n1, n2, l), ZERO) + gw(n1, l) * ryb.get((n1, n2, l), ZERO))
            g_ab = iv_compact(iv_sub((uBu, uBu), iv_scale(uCu_q, inv_spi)), 10**24)
            G_iv[a][b] = G_iv[b][a] = g_ab

            # <B ua, B ub>
            BuBu = sum(sw(*s) * cv * Bub.get(s, ZERO) for s, cv in Bua.items())
            # <B ua, C ub> + <C ua, B ub>
            BuCu_q = ZERO
            for (n1, n2, l), cv in Bua.items():
                ang = Fraction(2, 2 * l + 1)
                BuCu_q += ang * cv * (gw(n2, l) * rxb.get((n1, n2, l), ZERO) + gw(n1, l) * ryb.get((n1, n2, l), ZERO))
            CuBu_q = ZERO
            for (n1, n2, l), cv in Bub.items():
                ang = Fraction(2, 2 * l + 1)
                CuBu_q += ang * cv * (gw(n2, l) * rxa.get((n1, n2, l), ZERO) + gw(n1, l) * rya.get((n1, n2, l), ZERO))
            # <ua, (r + s) ub>
            u_rs_u = sum(sw(*s) * cv * XYu_list[b].get(s, ZERO) for s, cv in ua.items())
            # <ua, 2 ||x||||y|| ub> = (2/pi) * sum_{k1, k2, l} (2/(2l+1)) * [sum_{n1} Q[k1][n1] sum_{n2} Q[k2][n2] ub] * ua...
            # Simpler: <||x|| ua, ||y|| ub> = (1/pi) * sum_{k1, k2, l} (2/(2l+1)) * (sum_{n1} Q[k1][n1] ua[n1, k2, l]) * (sum_{n2} Q[k2][n2] ub[k1, n2, l])
            #        = (1/pi) * sum_{(k1, k2, l)} (2/(2l+1)) * rxa[(k1, k2, l)] * ryb[(k1, k2, l)] !!
            # Check! sum_{k1,k2} (sum_{n1} Q[k1][n1] ua[n1, k2]) (sum_{n2} Q[k2][n2] ub[k1, n2])
            #      = sum_{n1,k2,k1,n2} ua[n1,k2] ub[k1,n2] Q[k1][n1] Q[k2][n2]
            #      = sum_{n1,n2,m1,m2} ua[n1,n2] ub[m1,m2] Q[m1][n1] Q[n2][m2] = <ua, ||x|| ||y|| ub> * pi / (2/(2l+1))!! EXACT!!
            u_xy_q = ZERO
            for key, vx in rxa.items():
                vy = ryb.get(key, ZERO)
                if vy != ZERO:
                    u_xy_q += Fraction(2, 2 * key[2] + 1) * vx * vy
            v2_ab = iv_add(
                iv_sub((BuBu + u_rs_u, BuBu + u_rs_u), iv_scale(BuCu_q + CuBu_q, inv_spi)),
                iv_scale(TWO * u_xy_q, inv_pi),
            )
            Muu_iv[a][b] = Muu_iv[b][a] = iv_compact(v2_ab, 10**24)

    # Build M_ff (K x K) and M_fu (K x r) for f_k = normalized (v_a x v_b + sym v_b x v_a) at l_f!
    # Wait: keep each f_k UNNORMALIZED f_raw_k (with exact rational norm^2 nf_k), then absorb 1/nf_k cleanly:
    # Let f_norm_k = f_raw_k / sqrt(nf_k). Wait: in c M + M D M, rescaling column k of W = [F, VU] by 1/sqrt(nf_k)
    # is an EXACT CONGRUENCE that preserves positive-definiteness!
    # Check: if W_raw = [F_raw, VU] and D_raw = diag(-d_0 / nf_0, ..., -d_{K-1}/nf_{K-1}, G^{-1}) + tau * xi_raw xi_raw^T,
    # then W_raw D_raw W_raw^T = -sum d_k |f_raw_k><f_raw_k| / nf_k + VU G^{-1} (VU)^T + tau |W_raw xi_raw><W_raw xi_raw|!!
    # ZERO SQUARE ROOTS NEEDED FOR NORMALIZING f_k!!
    nf_list = []
    Mff_raw = [[ZERO] * K for _ in range(K)]
    Mfu_raw_iv = [[(ZERO, ZERO)] * r for _ in range(K)]

    for k_i, (lf, va, vb, sym_f) in enumerate(f_specs_with_1d):
        M1 = len(va)
        ang = Fraction(2, 2 * lf + 1)
        same = (va is vb)
        # Raw vector f_raw(n1, n2) = va[n1]*va[n2] if same else (va[n1]*vb[n2] + sym_f*vb[n1]*va[n2])
        # Exact inner product <f_raw_k, f_raw_j>:
        for k_j in range(k_i, K):
            lf2, vc, vd, sym_f2 = f_specs_with_1d[k_j]
            if lf2 != lf:
                continue
            same2 = (vc is vd)
            # Compute 1D overlaps
            def ov1(x, y):
                return sum(gw(n, lf) * x[n] * y[n] for n in range(min(len(x), len(y))))
            if same and same2:
                val = ang * (ov1(va, vc) ** 2)
            elif same and not same2:
                val = ang * (ov1(va, vc) * ov1(va, vd) + Fraction(sym_f2, 1) * ov1(va, vd) * ov1(va, vc))
            elif not same and same2:
                val = ang * (ov1(va, vc) * ov1(vb, vc) + Fraction(sym_f, 1) * ov1(vb, vc) * ov1(va, vc))
            else:
                val = ang * (
                    ov1(va, vc) * ov1(vb, vd)
                    + Fraction(sym_f2, 1) * ov1(va, vd) * ov1(vb, vc)
                    + Fraction(sym_f, 1) * ov1(vb, vc) * ov1(va, vd)
                    + Fraction(sym_f * sym_f2, 1) * ov1(vb, vd) * ov1(va, vc)
                )
            Mff_raw[k_i][k_j] = Mff_raw[k_j][k_i] = val
        nf_list.append(Mff_raw[k_i][k_i])

        # Exact <f_raw_k, V u_a> = <f_raw_k, B u_a> - <f_raw_k, C u_a>
        for a in range(r):
            fBu = ZERO
            for (n1, n2, l), bv in Bu_list[a].items():
                if l != lf or n1 >= M1 or n2 >= M1:
                    continue
                f_val = (va[n1] * va[n2]) if same else (va[n1] * vb[n2] + Fraction(sym_f, 1) * vb[n1] * va[n2])
                if f_val != ZERO:
                    fBu += sw(n1, n2, lf) * f_val * bv
            # <f_raw_k, C u_a> = (1/sqrt(pi)) * ang * sum_{n1,n2 < M1} f_val * [g(n2,lf) rxa[n1,n2,lf] + g(n1,lf) rya[n1,n2,lf]]
            fCu_q = ZERO
            rxa, rya = Ru_x[a], Ru_y[a]
            for n1 in range(M1):
                for n2 in range(M1):
                    f_val = (va[n1] * va[n2]) if same else (va[n1] * vb[n2] + Fraction(sym_f, 1) * vb[n1] * va[n2])
                    if f_val != ZERO:
                        t = gw(n2, lf) * rxa.get((n1, n2, lf), ZERO) + gw(n1, lf) * rya.get((n1, n2, lf), ZERO)
                        if t != ZERO:
                            fCu_q += ang * f_val * t
            Mfu_raw_iv[k_i][a] = iv_compact(iv_sub((fBu, fBu), iv_scale(fCu_q, inv_spi)), 10**24)

    return G_iv, Muu_iv, Mff_raw, nf_list, Mfu_raw_iv


def verify_su2_bf_lifts(bf_cert: dict, m0: dict):
    """
    Cold zero-float verification of ALL THREE infinite-dimensional Davis-Kahan-Bazley-Fox lifts
    for SU(2) D=2 massless bosonic Yang-Mills:
      1. (-,+): 1-vector 2x2 lift certifying E_1(-,+) >= 7.35 >> E_0(-,+) = 6.7097
      2. (-,-): 1-vector 2x2 lift certifying E_0(-,-) >= 7.20 >> E_0(-,+) = 6.7097
      3. (+,+): K=7, r=10 exact rank-1 shifted LDL^T lift certifying E_1(+,+) >= 6.72 > E_0(-,+) = 6.7097!
    """
    anc = m0["anchors"]
    c2_lo = m0["c2_iv"][0]

    # Exact 1D radial eigenvalues of h_l = 1/2(-Delta_r) + r are 2^{-1/3} * e_{n, l}!
    e_l0_lb = [c2_lo * anc[k] for k in ("a1", "a2", "a3", "a4")]
    # Wait: for mode 3 of l=0 we also need e_l0_lb[4] = 2^{-1/3} |a_5|!
    # Wait: in verify_su2_1d_radial_modes for mk=3, gap_lb uses e_lbs[4]!
    # Note: e_5(l=0) = |a_5| > |a_4| + (|a_4| - |a_3|)*0.8? NO! Never guess!
    # Check: |a_5| = 7.94413... > |a_4|! Wait: we only need gap_lb = min(mu_3 - e_2_ub, e_4 - mu_3)!
    # Since mu_3 ~ 5.387 is 1D eigenvalue #4 (index 3), e_4 is 1D eigenvalue #5 (index 4 = |a_5| * 2^{-1/3} ~ 6.305)!
    #Wait: we didn't add a5 to Module 0 yet — OR check: by Sturm comparison, e_{n, l=0} = |a_n|,
    # and we already have a4 (index 3)! We MUST certify a5 in Module 0 if we use mode 3 (0-indexed) of l=0!
    # WAIT A SECOND! Check if we can certify a5 OR check how verify_su2_1d_radial_modes handles mk=3!
    # Let's check e_l0_lb[4]: YES! Let's add a5 (and e3_l2) cleanly OR check what e_lbs we have:
    # For l=0 modes 0,1,2,3 -> need lower bounds on modes 1,2,3,4 (a2, a3, a4, a5)!
    # For l=1 modes 0,1     -> need lower bounds on modes 1,2 (e2_l1, e3_l1) -> ALREADY IN MODULE 0!
    # For l=2 mode 0        -> need lower bound on mode 1 (e2_l2) -> ALREADY IN MODULE 0!
    if "a5" not in anc:
        raise AssertionError("Module 0 missing a5 anchor required for l=0 mode 3 Davis-Kahan gap!")
    e_l0_lb.append(c2_lo * anc["a5"])
    e_l1_lb = [c2_lo * anc[k] for k in ("e1_l1", "e2_l1", "e3_l1")]
    e_l2_lb = [c2_lo * anc[k] for k in ("e1_l2", "e2_l2")]
    e_l3_lb = [c2_lo * anc["e1_l3"]]
    e_l4_lb = [c2_lo * anc["e1_l4"]]

    m1d_l0 = verify_su2_1d_radial_modes(bf_cert["v1d_l0"], e_l0_lb, m0)
    m1d_l1 = verify_su2_1d_radial_modes(bf_cert["v1d_l1"], e_l1_lb, m0)
    m1d_l2 = verify_su2_1d_radial_modes(bf_cert["v1d_l2"], e_l2_lb, m0)

    # Precompute Laguerre rho tables for l=0..6 (codomain goes up to lmax+2)
    Q_by_l = {
        0: m1d_l0["Q_rho"],
        1: m1d_l1["Q_rho"],
        2: m1d_l2["Q_rho"],
        3: build_laguerre_rho_table(14, 3),
        4: build_laguerre_rho_table(16, 4),
        5: build_laguerre_rho_table(12, 5),
        6: build_laguerre_rho_table(14, 6),
        7: build_laguerre_rho_table(12, 7),
    }

    # --- Helper for 1-vector 2x2 lift on (-,+) and (-,-) ---
    # Exact spectrum of H_comp on odd-l sectors:
    #   (-,+): lam0 = 2 e1_l1, lam1 = e1_l1 + e2_l1, lam2 = min(e1_l1 + e3_l1, 2 e2_l1, 2 e1_l3)
    #   (-,-): lam0 = e1_l1 + e2_l1, lam1 = min(e1_l1 + e3_l1, e1_l3 + e2_l3 > 2 e1_l3)
    lam_top_odd = min(e_l1_lb[0] + e_l1_lb[2], TWO * e_l1_lb[1], TWO * e_l3_lb[0])
    lam1_odd = e_l1_lb[0] + e_l1_lb[1]
    d1_odd = lam_top_odd - lam1_odd

    # Exact DK error on f = (v0 x v1 +/- v1 x v0) at l=1:
    v1_0, v1_1 = m1d_l1["vecs"][0], m1d_l1["vecs"][1]
    ov_1 = sum(m1d_l1["g_w"][n] * v1_0[n] * v1_1[n] for n in range(m1d_l1["M"]))
    n10_n11_lo = sqrt_interval(m1d_l1["norms"][0] * m1d_l1["norms"][1], 18)[0]
    dk_err_odd = m1d_l1["sins_ub"][0] + m1d_l1["sins_ub"][1] + fdiv(abs(ov_1), n10_n11_lo)
    eta_odd = d1_odd * dk_err_odd

    res_lifts = {}
    for key_name, sym_s in (("lift_mp", +1), ("lift_mm", -1)):
        lc = bf_cert[key_name]
        gamma_t = F(lc["gamma_target"])
        c_val = lam_top_odd - eta_odd - gamma_t
        if c_val <= ZERO:
            raise AssertionError(f"SU(2) BF {key_name}: c_val <= 0")
        u_vec = expand_su2_vec(lc["u_vec"], c_par=1, sym=sym_s)
        G_iv, Muu_iv, Mff_raw, nf_list, Mfu_iv = su2_exact_V_inner_products(
            [u_vec], [(1, v1_0, v1_1, sym_s)], c_par=1, sym=sym_s, Q_by_l=Q_by_l, m0=m0
        )
        g_iv = G_iv[0][0]
        v2_iv = Muu_iv[0][0]
        alp_sq_iv = iv_scale(fdiv(ONE, nf_list[0]), iv_mul(Mfu_iv[0][0], Mfu_iv[0][0]))
        if g_iv[0] <= ZERO:
            raise AssertionError(f"SU(2) BF {key_name}: non-positive g")
        det_iv = iv_add(
            iv_add(iv_scale(c_val * c_val - c_val * d1_odd, g_iv), iv_scale(c_val - d1_odd, v2_iv)),
            iv_scale(d1_odd, alp_sq_iv),
        )
        if det_iv[0] <= ZERO:
            raise AssertionError(f"SU(2) BF {key_name}: 2x2 determinant FAILED (det_lo={dec_str(det_iv[0], 8)})")
        res_lifts[key_name] = {"gamma": gamma_t, "eta": eta_odd, "det_lo": det_iv[0]}

    # --- 3) (+,+) K=7, r=10 exact rank-1 shifted LDL^T lift ---
    # Exact spectrum of H_comp on (+,+) (even l = 0, 2, 4, ...):
    #   7 states below lam_top = min(e1_l2 + e2_l2, e1_l0 + e5_l0, 2 e3_l0, 2 e1_l4):
    #     0: (l=0: 0,0) = 2 e0_0
    #     1: (l=0: 0,1) = e0_0 + e0_1
    #     2: (l=0: 0,2) = e0_0 + e0_2
    #     3: (l=0: 1,1) = 2 e0_1
    #     4: (l=2: 0,0) = 2 e2_0
    #     5: (l=0: 0,3) = e0_0 + e0_3
    #     6: (l=0: 1,2) = e0_1 + e0_2
    lc_pp = bf_cert["lift_pp"]
    lam_top_pp = min(e_l2_lb[0] + e_l2_lb[1], e_l0_lb[0] + e_l0_lb[4], TWO * e_l0_lb[2], TWO * e_l4_lb[0])
    f_specs_json = lc_pp["f_specs"]
    lams_pp_lb = []
    f_specs_1d = []
    dk_errs_pp = []
    sqrt2_hi = sqrt_interval(TWO, 18)[1]

    for lf, ma, mb in f_specs_json:
        lf, ma, mb = int(lf), int(ma), int(mb)
        m1d = m1d_l0 if lf == 0 else m1d_l2
        el = e_l0_lb if lf == 0 else e_l2_lb
        lams_pp_lb.append(el[ma] + el[mb])
        va, vb = m1d["vecs"][ma], m1d["vecs"][mb]
        if ma == mb:
            f_specs_1d.append((lf, va, va, +1))
            # For diagonal tensor product |v_a x v_a>: ||P - Q||_op = sqrt(1 - cos^4 th) <= sqrt(2) * sin(th_a)!
            dk_errs_pp.append(sqrt2_hi * m1d["sins_ub"][ma])
        else:
            f_specs_1d.append((lf, va, vb, +1))
            ov = sum(m1d["g_w"][n] * va[n] * vb[n] for n in range(m1d["M"]))
            nab_lo = sqrt_interval(m1d["norms"][ma] * m1d["norms"][mb], 18)[0]
            dk_errs_pp.append(m1d["sins_ub"][ma] + m1d["sins_ub"][mb] + fdiv(abs(ov), nab_lo))

    ds_pp = [lam_top_pp - lm for lm in lams_pp_lb]
    if any(d <= ZERO for d in ds_pp):
        raise AssertionError("SU(2) (+,+) BF lift: non-positive d_k")
    eta_pp = sum(d * e for d, e in zip(ds_pp, dk_errs_pp))
    gamma_pp = F(lc_pp["gamma_target"])
    c_pp = lam_top_pp - eta_pp - gamma_pp
    if c_pp <= ZERO:
        raise AssertionError(f"SU(2) (+,+) BF lift: c_pp <= 0 ({dec_str(c_pp, 6)})")

    U_vecs = [expand_su2_vec(u_ent, c_par=0, sym=+1) for u_ent in lc_pp["U_vecs"]]
    G_iv, Muu_iv, Mff_raw, nf_list, Mfu_iv = su2_exact_V_inner_products(
        U_vecs, f_specs_1d, c_par=0, sym=+1, Q_by_l=Q_by_l, m0=m0
    )

    # Step A: Certify G_iv > 0 AND construct exact rational Y <= G^{-1} (i.e. Y = (G_mid + eps_G I)^{-1})!
    r_pp = len(U_vecs)
    K_pp = len(f_specs_1d)
    rden = 10**18
    G_mid = [[ZERO] * r_pp for _ in range(r_pp)]
    for i in range(r_pp):
        for j in range(i, r_pp):
            mid = (G_iv[i][j][0] + G_iv[i][j][1]) * HALF
            G_mid[i][j] = G_mid[j][i] = floor_rat(mid, rden)
    eps_G = ZERO
    for i in range(r_pp):
        re = sum(max(abs(G_iv[i][j][0] - G_mid[i][j]), abs(G_iv[i][j][1] - G_mid[i][j])) for j in range(r_pp))
        if re > eps_G:
            eps_G = re
    if not exact_ldlt_pd(G_mid, eps_G):
        raise AssertionError("SU(2) (+,+) BF lift: G is not strictly PD!")
    # G <= G_hi := G_mid + eps_G I => G^{-1} >= G_hi^{-1} =: Y_lb!
    G_hi = [[G_mid[i][j] + (eps_G if i == j else ZERO) for j in range(r_pp)] for i in range(r_pp)]
    Y_lb = fp_mat_inv_approx(G_hi)

    # Step B: Assemble (K + r) x (K + r) raw Gram matrix M_raw_iv and verify M_raw_iv > 0!
    Ntot = K_pp + r_pp
    M_iv = [[(ZERO, ZERO)] * Ntot for _ in range(Ntot)]
    for i in range(K_pp):
        for j in range(K_pp):
            M_iv[i][j] = (Mff_raw[i][j], Mff_raw[i][j])
        for j in range(r_pp):
            M_iv[i][K_pp + j] = Mfu_iv[i][j]
            M_iv[K_pp + j][i] = Mfu_iv[i][j]
    for i in range(r_pp):
        for j in range(r_pp):
            M_iv[K_pp + i][K_pp + j] = Muu_iv[i][j]
    if not verify_interval_matrix_pd(M_iv):
        raise AssertionError("SU(2) (+,+) BF lift: M_gram is not strictly PD!")

    # Step C: Assemble D_shifted = diag(-d_0/nf_0, ..., -d_{K-1}/nf_{K-1}, Y_lb) + tau * xi_raw xi_raw^T!
    # Note: xi0 in JSON was computed in normalized F basis, so convert xi_raw[k] = xi0[k] / sqrt(nf_k)!
    # Wait: ANY vector xi_raw works for a valid rank-1 positive shift +tau |W_raw xi_raw><W_raw xi_raw| >= 0!
    # We just scale xi0[k] by rational approx to 1/sqrt(nf_k) so it points right along the ground mode!
    tau_pp = F(lc_pp["tau"])
    if tau_pp <= ZERO:
        raise AssertionError("SU(2) (+,+) BF lift: tau <= 0")
    xi0_raw_in = [F(s) for s in lc_pp["xi0"]]
    if len(xi0_raw_in) != Ntot:
        raise AssertionError("SU(2) (+,+) BF lift: xi0 length mismatch")
    xi_raw = []
    for i in range(K_pp):
        snf = sqrt_interval(nf_list[i], 12)[0]
        xi_raw.append(fdiv(xi0_raw_in[i], snf))
    for j in range(r_pp):
        xi_raw.append(xi0_raw_in[K_pp + j])

    D_sh = [[ZERO] * Ntot for _ in range(Ntot)]
    for i in range(K_pp):
        D_sh[i][i] = fdiv(-ds_pp[i], nf_list[i])
    for i in range(r_pp):
        for j in range(r_pp):
            D_sh[K_pp + i][K_pp + j] = Y_lb[i][j]
    for i in range(Ntot):
        for j in range(Ntot):
            D_sh[i][j] += tau_pp * xi_raw[i] * xi_raw[j]

    # Step D: Compute Q_iv = c_pp * M_iv + M_iv @ D_sh @ M_iv and certify Q_iv > 0 via exact LDL^T!
    # First compute MD_iv = M_iv @ D_sh (exact interval matmul)
    MD_iv = [[(ZERO, ZERO)] * Ntot for _ in range(Ntot)]
    for i in range(Ntot):
        for j in range(Ntot):
            acc = (ZERO, ZERO)
            for k in range(Ntot):
                dkj = D_sh[k][j]
                if dkj != ZERO:
                    acc = iv_add(acc, iv_scale(dkj, M_iv[i][k]))
            MD_iv[i][j] = iv_compact(acc, 10**24)
    Q_iv = [[(ZERO, ZERO)] * Ntot for _ in range(Ntot)]
    for i in range(Ntot):
        for j in range(i, Ntot):
            acc = iv_scale(c_pp, M_iv[i][j])
            for k in range(Ntot):
                acc = iv_add(acc, iv_mul(MD_iv[i][k], M_iv[k][j]))
            acc = iv_compact(acc, 10**22)
            Q_iv[i][j] = Q_iv[j][i] = acc

    if not verify_interval_matrix_pd(Q_iv, round_denom=10**18):
        raise AssertionError(f"SU(2) (+,+) K=7 BF lift: Q_shifted LDL^T PD check FAILED at gamma={gamma_pp}!")

    res_lifts["lift_pp"] = {
        "gamma": gamma_pp,
        "eta": eta_pp,
        "lam_top": lam_top_pp,
        "c_margin": c_pp,
    }
    return res_lifts


def verify_strike2(s2: dict, m0: dict):
    t0 = time.perf_counter_ns()
    anc = m0["anchors"]
    c2_lo = m0["c2_iv"][0]

    # Verify Bazley-Fox lifts first!
    bf_res = verify_su2_bf_lifts(s2["bazley_fox_lifts"], m0)

    # Elementary comparison bounds (ZERO Bazley-Fox, Theorem 2A!):
    elem_E1_pp = c2_lo * (anc["a1"] + anc["a2"])
    elem_E0_mp = TWO * c2_lo * anc["e1_l1"]
    elem_E0_mm = c2_lo * (anc["e1_l1"] + anc["e2_l1"])
    elem_E1_global = min(elem_E1_pp, elem_E0_mp, elem_E0_mm)

    cert_rho_max = {
        "pp": elem_E1_pp,
        "mp": bf_res["lift_mp"]["gamma"],
    }

    enclosures = {}
    for key in ("pp", "mp"):
        sc = s2["sectors"][key]
        c_par, sym = int(sc["c_par"]), int(sc["sym"])
        alpha = F(sc["alpha"])
        rho = F(sc["rho"])
        if rho > cert_rho_max[key]:
            raise AssertionError(f"SU(2) {key}: claimed rho={rho} > certified anchor {cert_rho_max[key]}")

        v_r = expand_su2_vec(sc["ritz_vec"], c_par, sym)
        N0_r, N1_r, _ = su2_moments(v_r, alpha)
        ub = fdiv(N1_r, N0_r)

        v_l = expand_su2_vec(sc["lehm_vec"], c_par, sym)
        N0_l, N1_l, N2_l = su2_moments(v_l, alpha)
        denom = rho * N0_l - N1_l
        if denom <= ZERO:
            raise AssertionError(f"SU(2) {key}: Lehmann denominator <= 0")
        lb = fdiv(rho * N1_l - N2_l, denom)
        if lb >= ub:
            raise AssertionError(f"SU(2) {key}: lb >= ub")

        if F(sc["est_ub"]) < ub:
            raise AssertionError(f"SU(2) {key}: claimed est_ub < actual exact Rayleigh UB")
        if F(sc["est_lb"]) > lb:
            raise AssertionError(f"SU(2) {key}: claimed est_lb > actual exact Lehmann LB")

        enclosures[key] = {"lb": lb, "ub": ub, "width": ub - lb, "rho": rho}

    # Theorem 2A: Bazley-Fox-free elementary global mass gap!
    gap_2A_lb = elem_E1_global - enclosures["pp"]["ub"]
    if gap_2A_lb <= ZERO:
        raise AssertionError("SU(2) Theorem 2A mass gap <= 0")

    # Theorem 2B: Lifted global completeness across all 4 SO(3)-singlet sectors!
    # (+,-) is unitarily equivalent to (-,+) by 45-deg SO(2) flavor rotation!
    E1_mp_ub = enclosures["mp"]["ub"]
    if not (bf_res["lift_pp"]["gamma"] > E1_mp_ub and bf_res["lift_mm"]["gamma"] > E1_mp_ub and bf_res["lift_mp"]["gamma"] > E1_mp_ub):
        raise AssertionError("SU(2) Theorem 2B global excited-state ordering FAILED!")

    gap_2B_lb = enclosures["mp"]["lb"] - enclosures["pp"]["ub"]
    gap_2B_ub = enclosures["mp"]["ub"] - enclosures["pp"]["lb"]
    if gap_2B_lb <= ZERO:
        raise AssertionError("SU(2) Theorem 2B mass gap <= 0")

    dt = Fraction(time.perf_counter_ns() - t0, 10**9)
    return {
        "enclosures": enclosures,
        "bf_lifts": bf_res,
        "elem_E1_global": elem_E1_global,
        "gap_2A_lb": gap_2A_lb,
        "gap_2B_lb": gap_2B_lb,
        "gap_2B_ub": gap_2B_ub,
        "gap_2B_width": gap_2B_ub - gap_2B_lb,
        "time_s": dt,
    }


# ==============================================================================
# PART 3: 2-PARAMETER (m, g) CROSSOVER PHASE DIAGRAM VERIFIER
# ==============================================================================
def verify_strike3(s3: dict, m0: dict):
    t0 = time.perf_counter_ns()
    pi_iv = m0["pi_iv"]
    spi_iv = m0["spi_iv"]
    b53_scaled_lo = m0["b53_scaled_iv"][0]  # lower bound on 4^{1/3} B(5/3, 5/3)
    N_list = [int(x) for x in s3["N_list"]]

    verified_rows = []
    for row in s3["rows"]:
        D = int(row["D"])
        m = F(row["m"])
        g = F(row["g"])
        w = F(row["gauss_w"])
        if D < 2 or m <= ZERO or g <= ZERO or w <= ZERO:
            raise AssertionError("Invalid Part 3 parameters")

        # 1. Exact SU(N) Gaussian Upper Bound (planar factor = 1; finite-N factor = 1 - 1/N^2):
        gauss_planar_ub = Fraction(D, 2) * w + fdiv(Fraction(D, 2) * m * m, w) + fdiv(Fraction(D * (D - 1), 4) * g * g, w * w)

        # 2. 100% Self-Contained Unconditional Lower Bound (Harmonic Branch + Mixed 1D LT gamma=3/2):
        # Harmonic branch (exact for ALL N >= 2): e_0 >= (1 - 1/N^2) * D * m
        lt = row["uncond_lt"]
        planar_uncond_lb = Fraction(D, 1) * m
        finite_uncond_lbs = {N_val: Fraction(N_val * N_val - 1, N_val * N_val) * Fraction(D, 1) * m for N_val in N_list}

        if lt["use_lt"]:
            th = F(lt["theta"])
            eta = F(lt["eta"])
            p_l, q_l = int(lt["p"]), int(lt["q"])
            y0 = F(lt["y0"])
            if not (ZERO < th < ONE and ZERO <= eta <= ONE and p_l >= q_l >= 0 and p_l > 0 and y0 > ZERO):
                raise AssertionError(f"Invalid LT params at D={D}, g={g}")
            c_l = Fraction(p_l * p_l - q_l * q_l, p_l * p_l + q_l * q_l)
            s_l = Fraction(2 * p_l * q_l, p_l * p_l + q_l * q_l)
            if not (c_l * c_l + s_l * s_l == ONE): raise RuntimeError("Verification check failed at L2068: c_l * c_l + s_l * s_l == ONE")

            # Exact lower bound on C_lin = s * sqrt((1 - th)(D - 1)/2) * g
            arg_clin = (ONE - th) * Fraction(D - 1, 2)
            clin_lo, clin_hi = iv_scale(s_l * g, sqrt_interval(arg_clin, 20))
            a_coef = eta * m * m
            # Wait: E - ((3/(16 sqrt(th))) I)^{2/3} is INCREASING in b = C_lin!
            # Let's verify monotonicity OR evaluate strictly with b_lo!
            # Wait: since h_1b(b) >= h_1b(b_lo) as operators (b >= b_lo >= 0), ANY valid b_lo <= C_lin
            # gives a 100% valid lower bound on E_0(h_1b)! So using b = clin_lo is 100% rigorous with ZERO derivative check!
            b_coef = clin_lo
            E_lt = a_coef * y0 * y0 + b_coef * y0
            I_lt = TWO * (y0 ** 3) * (
                Fraction(8, 15) * a_coef * a_coef * y0 * y0
                + Fraction(5, 6) * a_coef * b_coef * y0
                + Fraction(1, 3) * b_coef * b_coef
            )
            sqrt_th_lo = sqrt_interval(th, 20)[0]
            arg_cbrt = (fdiv(Fraction(3, 16), sqrt_th_lo)) * I_lt
            # Need UPPER bound on arg_cbrt^{2/3} = (arg_cbrt^2)^{1/3}!
            pen_ub = cbrt_interval(arg_cbrt * arg_cbrt, 18)[1]
            e_1b_lb = E_lt - pen_ub

            # Fast mass constant: sqrt((1-th)(1-eta)) * m
            fm_lo = sqrt_interval((ONE - th) * (ONE - eta), 20)[0] * m
            planar_lt_lb = Fraction(D, 1) * (c_l * fm_lo + e_1b_lb)
            if planar_lt_lb > planar_uncond_lb:
                planar_uncond_lb = planar_lt_lb

            # Finite-N unconditional lower bounds (subtracting exact Gaussian CM UB h_CM / N^2):
            cm_alphas = row["finite_N_cm_alphas"]
            for N_val in N_list:
                al_cm = F(cm_alphas[str(N_val)])
                if al_cm <= ZERO:
                    raise AssertionError("Non-positive CM alpha")
                # Fast mass coeff at finite N: [(N-1)/N^2 + (1 - 1/N)*c_l] * fm_lo
                fm_fin = (Fraction(N_val - 1, N_val * N_val) + Fraction(N_val - 1, N_val) * c_l) * fm_lo
                # CM upper bound: th*al/(2 N^3) + eta*m^2/(2 al N) + clin_hi / sqrt(N * pi * al)
                denom_cm_lo = sqrt_interval(Fraction(N_val, 1) * pi_iv[0] * al_cm, 18)[0]
                cm_ub = (
                    fdiv(th * al_cm, Fraction(2 * (N_val ** 3), 1))
                    + fdiv(eta * m * m, TWO * al_cm * Fraction(N_val, 1))
                    + fdiv(clin_hi, denom_cm_lo)
                )
                fin_lt_lb = Fraction(D, 1) * (fm_fin + e_1b_lb - cm_ub)
                if fin_lt_lb > finite_uncond_lbs[N_val]:
                    finite_uncond_lbs[N_val] = fin_lt_lb

        # 3. Planar-Conditional Free-Fisher + Semicircle-Mass + Gini Lower Bound (HHK 2020 framework):
        ff = row["planar_ff"]
        th1 = F(ff["theta1"])
        th2 = F(ff["theta2"])
        eta_f = F(ff["eta"])
        p_f, q_f = int(ff["p"]), int(ff["q"])
        if not (th1 >= ZERO and th2 >= ZERO and th1 + th2 < ONE and ZERO <= eta_f <= ONE and p_f >= q_f >= 0 and p_f > 0):
            raise AssertionError(f"Invalid Planar FF params at D={D}, g={g}")
        th_f = th1 + th2
        c_f = Fraction(p_f * p_f - q_f * q_f, p_f * p_f + q_f * q_f)
        s_f = Fraction(2 * p_f * q_f, p_f * p_f + q_f * q_f)
        if not (c_f * c_f + s_f * s_f == ONE): raise RuntimeError("Verification check failed at L2127: c_f * c_f + s_f * s_f == ONE")

        t_fast_m = sqrt_interval((ONE - th_f) * (ONE - eta_f), 20)[0] * c_f * m
        t_slow_m = sqrt_interval(th1 * eta_f, 20)[0] * m
        # Gini term: (9 pi^2 th2)^{1/3} * A^{2/3} * B(5/3, 5/3)
        # Recall b53_scaled_lo <= 4^{1/3} B(5/3, 5/3), so B(5/3, 5/3) >= b53_scaled_lo / 4^{1/3}!
        # And A^2 = s_f^2 * (1 - th_f) * (D - 1) / 2 * g^2!
        # Combine: (9 pi^2 th2 * A^2 / 4)^{1/3} * [4^{1/3} B(5/3, 5/3)]!
        if th2 > ZERO and s_f > ZERO:
            A2 = s_f * s_f * (ONE - th_f) * Fraction(D - 1, 2) * g * g
            inside = Fraction(9, 4) * pi_iv[0] * pi_iv[0] * th2 * A2
            t_gini = cbrt_interval(inside, 18)[0] * b53_scaled_lo
        else:
            t_gini = ZERO
        planar_ff_lb = max(Fraction(D, 1) * m, Fraction(D, 1) * (t_fast_m + t_slow_m + t_gini))

        # Sanity ordering checks: Uncond LB <= Gauss UB and Planar FF LB <= Gauss UB!
        if planar_uncond_lb > gauss_planar_ub:
            raise AssertionError(f"Uncond LB > Gauss UB at D={D}, g={g}")
        if planar_ff_lb > gauss_planar_ub:
            raise AssertionError(f"Planar FF LB > Gauss UB at D={D}, g={g}")
        for N_val in N_list:
            g_fin_ub = Fraction(N_val * N_val - 1, N_val * N_val) * gauss_planar_ub
            if finite_uncond_lbs[N_val] > g_fin_ub:
                raise AssertionError(f"Finite-N={N_val} Uncond LB > Gauss UB at D={D}, g={g}")

        verified_rows.append({
            "D": D,
            "g": g,
            "gauss_planar_ub": gauss_planar_ub,
            "planar_uncond_lb": planar_uncond_lb,
            "planar_ff_lb": planar_ff_lb,
            "finite_uncond_lbs": finite_uncond_lbs,
        })

    # 4. Certify exact Crossover Walls g_cross(D) where harmonic branch D*m meets strong branch c_D g^{2/3}!
    # At m = 1:
    #   c_D_ub = (3/4) D (D-1)^{1/3}         => g_cross_lb = (4/3)^{3/2} (D-1)^{-1/2}
    #   c_D_ff = (D/2)(9 pi^2 (D-1)/4)^{1/3} [4^{1/3} B(5/3,5/3)] => g_cross_ub_ff = (D / c_D_ff)^{3/2}
    #   c_D_lt = (1/2) D (D-1)^{1/3}         => g_cross_ub_uncond = 2^{3/2} (D-1)^{-1/2}
    walls = {}
    for D in s3["D_list"]:
        D = int(D)
        # g_cross_lb = sqrt(64 / (27 * (D-1)))
        g_lb = sqrt_interval(Fraction(64, 27 * (D - 1)), 18)[0]
        # g_cross_ub_uncond = sqrt(8 / (D-1))
        g_ub_lt = sqrt_interval(Fraction(8, D - 1), 18)[1]
        # c_D_ff / D = (1/2) * (9 pi^2 (D-1) / 4)^{1/3} * [4^{1/3} B(5/3, 5/3)]
        c_ff_over_D_lo = HALF * cbrt_interval(Fraction(9 * (D - 1), 4) * pi_iv[0] * pi_iv[0], 18)[0] * b53_scaled_lo
        inv_c = fdiv(ONE, c_ff_over_D_lo)
        g_ub_ff = sqrt_interval(inv_c * inv_c * inv_c, 18)[1]
        if not (g_lb < g_ub_ff < g_ub_lt): raise RuntimeError("Verification check failed at L2178: g_lb < g_ub_ff < g_ub_lt")
        walls[D] = {"g_cross_lb": g_lb, "g_cross_ub_ff": g_ub_ff, "g_cross_ub_uncond": g_ub_lt}

    dt = Fraction(time.perf_counter_ns() - t0, 10**9)
    return {"rows": verified_rows, "walls": walls, "time_s": dt}


# ==============================================================================
# ADVERSARIAL MUTATION SUITE (12 DISTINCT MUTATIONS — ALL MUST BE REJECTED!)
# ==============================================================================
def run_adversarial_suite(cert: dict, m0_clean: dict):
    t0 = time.perf_counter_ns()

    def expect_reject(mut_id, fn):
        try:
            fn()
        except (AssertionError, RuntimeError) as e:
            return (mut_id, "REJECTED", str(e))
        raise RuntimeError(f"ADVERSARIAL MUTATION {mut_id} WAS NOT REJECTED!!")

    results = []

    # M01: Inflate |a1| past true root 2.33810741 (with matching segment endpoint -> tests deep Sturm convexity!)
    def m01():
        c = copy.deepcopy(cert["module0_airy_sturm"]["sturm_anchors"]["a1"])
        c["E_lb"] = "233815/100000"
        c["segments"][-1]["b"] = "233815/100000"
        verify_sturm_anchor(c)
    results.append(expect_reject("M01_STURM_AIRY_INFLATE", m01))

    # M02: Inflate 3D l=1 e1_l1 past true root 3.3612545 (with matching segment endpoint -> tests deep Sturm convexity!)
    def m02():
        c = copy.deepcopy(cert["module0_airy_sturm"]["sturm_anchors"]["e1_l1"])
        c["E_lb"] = "336130/100000"
        c["segments"][-1]["b"] = "336130/100000"
        verify_sturm_anchor(c)
    results.append(expect_reject("M02_STURM_L1_INFLATE", m02))

    # M03: Lower claimed H_xy A1 UB below actual exact Rayleigh UB
    def m03():
        c = copy.deepcopy(cert["strike1_hxy"])
        c["sectors"]["A1"]["est_ub"] = "11082231/10000000"
        verify_strike1(c, m0_clean)
    results.append(expect_reject("M03_HXY_A1_UB_CHEAT", m03))

    # M04: Inject wrong-parity basis component into H_xy E-sector vector
    def m04():
        c = copy.deepcopy(cert["strike1_hxy"])
        c["sectors"]["E"]["ritz_vec"].append([1, 1, "1/1000"])
        verify_strike1(c, m0_clean)
    results.append(expect_reject("M04_HXY_E_PARITY_TAMPER", m04))

    # M05: Inflate H_xy A1 Bazley-Fox target gamma into (raw_lb, lam2-eta) -> tests deep 2x2 determinant!
    def m05():
        c = copy.deepcopy(cert["strike1_hxy"]["bazley_fox_lifts"])
        c["lifts"]["A1"]["gamma_target"] = "289/100"
        verify_hxy_bf_lifts(c, m0_clean)
    results.append(expect_reject("M05_HXY_A1_BF_INFLATE", m05))

    # M06: Inflate H_xy B1 Bazley-Fox target gamma into (raw_lb, lam2-eta) -> tests deep 2x2 determinant!
    def m06():
        c = copy.deepcopy(cert["strike1_hxy"]["bazley_fox_lifts"])
        c["lifts"]["B1"]["gamma_target"] = "354/100"
        verify_hxy_bf_lifts(c, m0_clean)
    results.append(expect_reject("M06_HXY_B1_BF_INFLATE", m06))

    # M07: Lower claimed SU(2) (+,+) E_0 UB below actual exact Rayleigh UB
    def m07():
        c = copy.deepcopy(cert["strike2_su2_ym"])
        c["sectors"]["pp"]["est_ub"] = "4221406/1000000"
        verify_strike2(c, m0_clean)
    results.append(expect_reject("M07_SU2_PP_UB_CHEAT", m07))

    # M08: Inject even-l state into SU(2) (-,+) odd-l sector vector
    def m08():
        c = copy.deepcopy(cert["strike2_su2_ym"])
        c["sectors"]["mp"]["ritz_vec"].append([0, 0, 2, "1/1000"])
        verify_strike2(c, m0_clean)
    results.append(expect_reject("M08_SU2_MP_PARITY_TAMPER", m08))

    # M09: Inflate SU(2) (-,+) Bazley-Fox lift target past true ceiling
    def m09():
        c = copy.deepcopy(cert["strike2_su2_ym"]["bazley_fox_lifts"])
        c["lift_mp"]["gamma_target"] = "750/100"
        verify_su2_bf_lifts(c, m0_clean)
    results.append(expect_reject("M09_SU2_MP_BF_INFLATE", m09))

    # M10: Inflate SU(2) (+,+) K=7 LDL^T Bazley-Fox lift target past certified ceiling
    def m10():
        c = copy.deepcopy(cert["strike2_su2_ym"]["bazley_fox_lifts"])
        c["lift_pp"]["gamma_target"] = "685/100"
        verify_su2_bf_lifts(c, m0_clean)
    results.append(expect_reject("M10_SU2_PP_BF_INFLATE", m10))

    # M11: Break Pythagorean ordering (q > p) in Part 3
    def m11():
        c = copy.deepcopy(cert["strike3_mg_crossover"])
        c["rows"][2]["planar_ff"]["p"] = 3
        c["rows"][2]["planar_ff"]["q"] = 5
        verify_strike3(c, m0_clean)
    results.append(expect_reject("M11_CROSSOVER_PYTH_BREAK", m11))

    # M12: Break theta1 + theta2 < 1 constraint in Part 3 Planar FF bound
    def m12():
        c = copy.deepcopy(cert["strike3_mg_crossover"])
        c["rows"][2]["planar_ff"]["theta1"] = "6/10"
        c["rows"][2]["planar_ff"]["theta2"] = "5/10"
        verify_strike3(c, m0_clean)
    results.append(expect_reject("M12_CROSSOVER_THETA_BREAK", m12))

    dt = Fraction(time.perf_counter_ns() - t0, 10**9)
    return results, dt


# ==============================================================================
# MAIN COLD VERIFICATION ENTRYPOINT
# ==============================================================================
def main():
    t_start = time.perf_counter_ns()
    print("=" * 80)
    print("VT-5 COLD ZERO-FLOAT VERIFIER (PURE STDLIB, ZERO FLOATS)")
    print("=" * 80)

    # 1. Self-AST Zero-Float Audit
    run_self_ast_audit()
    print("[PASS] Self-AST Zero-Float Audit: 0 float literals, 0 float refs, pure stdlib only")

    # 2. Load JSON & JSON Zero-Float Audit + SHA-256
    with open(CERT_PATH, "rb") as fh:
        raw_bytes = fh.read()
    sha_cert = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))
    audit_json_no_floats(cert)
    print(f"[PASS] JSON Zero-Float Audit: {len(raw_bytes):,} bytes, SHA-256={sha_cert}")

    # 3. Module 0: Constants & 16 Sturm-Taylor-Horner Anchors
    m0 = verify_module0(cert["module0_airy_sturm"])
    print(f"[PASS] Module 0: pi, sqrt(pi), 2^(-1/3), 3^(2/3), B(5/3,5/3) & {len(m0['anchors'])} Sturm-Taylor-Horner anchors verified in {dec_str(m0['time_s'], 3)}s")

    # 4. Part 1: H_xy = -d_x^2 - d_y^2 + x^2 y^2
    r1 = verify_strike1(cert["strike1_hxy"], m0)
    print(f"\n[PASS] PART 1: H_xy = -d_x^2 - d_y^2 + x^2 y^2 (verified in {dec_str(r1['time_s'], 3)}s)")
    for sec in ("A1", "E", "B1", "B2", "A2"):
        e = r1["enclosures"][sec]
        print(f"  Sector {sec:2s}: [{dec_floor(e['lb'], 11)}, {dec_ceil(e['ub'], 11)}]  width={dec_ceil(e['width'], 11)}  (rho={dec_floor(e['rho'], 5)})")
    print(f"  BF Lifts : E_1(A1) >= {dec_floor(r1['bf_lifts']['A1']['gamma'], 4)} (eta={dec_ceil(r1['bf_lifts']['A1']['eta'], 5)}), E_1(B1) >= {dec_floor(r1['bf_lifts']['B1']['gamma'], 4)} (eta={dec_ceil(r1['bf_lifts']['B1']['eta'], 5)})")
    print(f"  GLOBAL MASS GAP Delta(H_xy) = E_0(E) - E_0(A1) in [{dec_floor(r1['gap_lb'], 10)}, {dec_ceil(r1['gap_ub'], 10)}] (width={dec_ceil(r1['gap_width'], 10)})")

    # 5. Part 2: SU(2) D=2 Massless Bosonic Yang-Mills
    r2 = verify_strike2(cert["strike2_su2_ym"], m0)
    print(f"\n[PASS] PART 2: SU(2) D=2 Massless Bosonic Yang-Mills (verified in {dec_str(r2['time_s'], 3)}s)")
    epp, emp = r2["enclosures"]["pp"], r2["enclosures"]["mp"]
    print(f"  Ground (+,+) M=0    [M9/canon]: [{dec_floor(epp['lb'], 9)}, {dec_ceil(epp['ub'], 9)}]  (half-H (standard) convention: [{dec_floor(epp['lb']*HALF, 9)}, {dec_ceil(epp['ub']*HALF, 9)}], M9/N^2: [{dec_floor(fdiv(epp['lb'], 4), 9)}, {dec_ceil(fdiv(epp['ub'], 4), 9)}])")
    print(f"  Excited (-,+) M=+-2 [M9/canon]: [{dec_floor(emp['lb'], 8)}, {dec_ceil(emp['ub'], 8)}]  (half-H (standard) convention: [{dec_floor(emp['lb']*HALF, 8)}, {dec_ceil(emp['ub']*HALF, 8)}])")
    print(f"  BF Lifts: E_1(-,+) >= {dec_floor(r2['bf_lifts']['lift_mp']['gamma'], 4)}, E_0(-,-) >= {dec_floor(r2['bf_lifts']['lift_mm']['gamma'], 4)}, E_1(+,+) >= {dec_floor(r2['bf_lifts']['lift_pp']['gamma'], 4)} (eta_pp={dec_ceil(r2['bf_lifts']['lift_pp']['eta'], 5)})")
    print(f"  THEOREM 2A (Zero-BF Elem Gap) : Delta_YM >= {dec_floor(r2['gap_2A_lb'], 7)} (half-H (standard) convention >= {dec_floor(r2['gap_2A_lb']*HALF, 7)})")
    print(f"  THEOREM 2B (Lifted Exact Gap) : Delta_YM in [{dec_floor(r2['gap_2B_lb'], 7)}, {dec_ceil(r2['gap_2B_ub'], 7)}] (half-H (standard) convention: [{dec_floor(r2['gap_2B_lb']*HALF, 7)}, {dec_ceil(r2['gap_2B_ub']*HALF, 7)}], width={dec_ceil(r2['gap_2B_width'], 7)})")

    # 6. Part 3: (m, g) Weak-to-Strong Crossover
    r3 = verify_strike3(cert["strike3_mg_crossover"], m0)
    print(f"\n[PASS] PART 3: (m, g) Crossover Phase Diagram ({len(r3['rows'])} points x 5 N-tiers verified in {dec_str(r3['time_s'], 3)}s)")
    for D in (2, 3, 9):
        w = r3["walls"][D]
        print(f"  D={D} Crossover Wall g_cross in [{dec_floor(w['g_cross_lb'], 5)}, {dec_ceil(w['g_cross_ub_ff'], 5)}] (Planar FF) / [{dec_floor(w['g_cross_lb'], 5)}, {dec_ceil(w['g_cross_ub_uncond'], 5)}] (Uncond LT)")
        for rw in r3["rows"]:
            if rw["D"] != D:
                continue
            u_pct = fdiv(Fraction(100, 1) * rw["planar_uncond_lb"], rw["gauss_planar_ub"])
            f_pct = fdiv(Fraction(100, 1) * rw["planar_ff_lb"], rw["gauss_planar_ub"])
            n2_lb = rw["finite_uncond_lbs"][2]
            n10_lb = rw["finite_uncond_lbs"][10]
            print(f"    g={dec_str(rw['g'], 2):>8s} | Uncond_N=2>={dec_floor(n2_lb, 5):>10s} | Uncond_N=10>={dec_floor(n10_lb, 5):>10s} | Uncond_inf>={dec_floor(rw['planar_uncond_lb'], 5):>10s} ({dec_floor(u_pct,2):>6s}%) | PlanarFF>={dec_floor(rw['planar_ff_lb'], 5):>10s} ({dec_floor(f_pct,2):>6s}%) | GaussUB={dec_ceil(rw['gauss_planar_ub'], 5):>10s}")

    # 7. Adversarial Mutation Suite
    muts, dt_mut = run_adversarial_suite(cert, m0)
    print(f"\n[PASS] ADVERSARIAL MUTATION SUITE: {len(muts)}/{len(muts)} REJECTED in {dec_str(dt_mut, 3)}s")
    for mid, verdict, reason in muts:
        print(f"  [{verdict}] {mid:28s} :: {reason[:90]}")

    t_tot = Fraction(time.perf_counter_ns() - t_start, 10**9)
    print("=" * 80)
    print(f"ALL VT-5 CHECKS PASSED COLD IN {dec_str(t_tot, 3)}s (ZERO FLOATS!)")
    print("=" * 80)


if __name__ == "__main__":
    main()
