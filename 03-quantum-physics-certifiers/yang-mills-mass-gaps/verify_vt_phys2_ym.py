#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""
VT-PHYS-2 Cold Zero-Float Verifier (100% Pure Python Stdlib):
STRICT AST-AUDITED:
  - 0 float literals
  - 0 float references
  - 0 `/` (ast.Div) operators
  - 0 `**` (ast.Pow) operators
  - 0 non-stdlib imports, 0 float math.* functions (only isqrt, gcd, factorial, comb)
  - 0 float values anywhere in cert_vt_phys2_ym.json

Cold-verifies:
  - Module 0: 17 Sturm-Taylor-Frobenius radial linear-confining eigenvalue anchors
              (12 3D radial l=0..4 + 5 8D SU(3) radial l=5/2, 7/2, 9/2) + Machin pi & roots
  - Target 1: 3+1D Spatially-Reduced SU(2) (D=3, 9-Boson) Bosonic Yang-Mills QM
              * 1D radial l=0 Davis-Kahan modes v0, v1
              * Infinite-dimensional 1-vector 2x2 Bazley-Fox lifts on A1+ (0++) & E+ (2++)
                using explicit Lemma A.2 (3-fold) & Lemma A.1 (2-fold) angle bounds
              * Exact 3-invariant O(3)xO(3) 0++ 6-7 digit enclosure (both elem & BF anchors),
                2x2 Courant-Fischer Min-Max UB on E_1(0++), 1-vec UB on E_0(0-+)
              * Certified global, scalar (0++), and tensor (2++) glueball mass gaps
  - Target 2: SU(3) (D=2, 16-Boson, QCD!) Bosonic Yang-Mills QM
              * Theorem 2A: Exact su(3) root-system 8D isotropic lower bound
              * Theorem 2B: Exact 2D Cartan-Weyl 60-deg wedge 1-mode Temple LBs on E_1 & E_0
                + S^7 angular-momentum exclusion on all R != 1 irreps
              * Theorem 2C: Exact rational SU(3) Fierz trace-Laplacian variational UB (dim=13)
                -> 89.45% tight two-sided enclosure & strictly positive (+,+) scalar mass gap!
  - Bonus Appendix: Explicit Lemma A.1 & cold zero-float re-certification of VT-5 Thm 2B
                    (SU(2) D=2 5-digit global mass gap [2.4881057, 2.4883012]).
  - Adversarial Mutation Suite: 10/10 deep mathematical mutations rejected!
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
from itertools import permutations

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
TWO = Fraction(2, 1)
HALF = Fraction(1, 2)

SHIFT = 160
UNIT = 1 << SHIFT
MASK_REM = UNIT - 1

WORK_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(WORK_DIR, "cert_vt_phys2_ym.json")


# ==============================================================================
# PURE INTEGER / RATIONAL PRIMITIVES (ZERO `/`, ZERO `**`, ZERO FLOATS!)
# ==============================================================================
def qdiv(a: Fraction, b: Fraction) -> Fraction:
    if b.numerator == 0:
        raise ZeroDivisionError("qdiv by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def qinv(a: Fraction) -> Fraction:
    if a.numerator == 0:
        raise ZeroDivisionError("qinv of zero")
    return Fraction(a.denominator, a.numerator)


def ipow_int(base: int, exp: int) -> int:
    if exp < 0:
        raise ValueError("Negative exponent in ipow_int")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def ipow_frac(base: Fraction, exp: int) -> Fraction:
    if exp < 0:
        return qinv(ipow_frac(base, -exp))
    res = ONE
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        b = b * b
        e >>= 1
    return res


TEN_6 = ipow_int(10, 6)
TEN_12 = ipow_int(10, 12)
TEN_18 = ipow_int(10, 18)
TEN_22 = ipow_int(10, 22)
TEN_24 = ipow_int(10, 24)


def F(s) -> Fraction:
    if isinstance(s, Fraction):
        return s
    if isinstance(s, int):
        return Fraction(s, 1)
    if isinstance(s, str):
        if "/" in s:
            p_s, q_s = s.split("/", 1)
            return Fraction(int(p_s), int(q_s))
        return Fraction(int(s), 1)
    raise TypeError(f"Unsupported rational input: {type(s).__name__}")


def dec_str(fr: Fraction, digits: int = 8) -> str:
    neg = fr < ZERO
    a = -fr if neg else fr
    scale = ipow_int(10, digits)
    val = (a.numerator * scale + (a.denominator >> 1)) // a.denominator
    ip = val // scale
    fp = val % scale
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def dec_floor(fr: Fraction, digits: int = 8) -> str:
    """Format exact Fraction rounded downward (floor; exact decimals unchanged) using pure integer arithmetic."""
    scale = ipow_int(10, digits)
    k = (fr.numerator * scale) // fr.denominator
    neg = k < 0
    ak = -k if neg else k
    ip = ak // scale
    fp = ak % scale
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def dec_ceil(fr: Fraction, digits: int = 8) -> str:
    """Format exact Fraction rounded upward (ceil; exact decimals unchanged) using pure integer arithmetic."""
    scale = ipow_int(10, digits)
    k = -((-fr.numerator * scale) // fr.denominator)
    neg = k < 0
    ak = -k if neg else k
    ip = ak // scale
    fp = ak % scale
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def floor_rat(fr: Fraction, denom: int) -> Fraction:
    return Fraction((fr.numerator * denom) // fr.denominator, denom)


def ceil_rat(fr: Fraction, denom: int) -> Fraction:
    return -floor_rat(-fr, denom)


def sqrt_interval(x: Fraction, prec_digits: int = 24):
    if x < ZERO:
        raise AssertionError("sqrt_interval on negative rational")
    if x == ZERO:
        return ZERO, ZERO
    K = ipow_int(10, prec_digits)
    K2 = K * K
    p, q = x.numerator, x.denominator
    num = p * q * K2
    r = math.isqrt(num)
    lo = Fraction(r, q * K)
    hi = Fraction(r + 1, q * K)
    if lo * lo > x or hi * hi < x:
        raise AssertionError("sqrt_interval enclosure failure")
    return lo, hi


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_scale(c: Fraction, a):
    if c >= ZERO:
        return (c * a[0], c * a[1])
    return (c * a[1], c * a[0])


def iv_mul(a, b):
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(prods), max(prods))


def iv_div_pos(a, b):
    if b[0] <= ZERO:
        raise AssertionError("Non-positive divisor in iv_div_pos")
    return iv_mul(a, (qinv(b[1]), qinv(b[0])))


def iv_compact(a, denom: int = TEN_24):
    return (floor_rat(a[0], denom), ceil_rat(a[1], denom))


def dfact(n: int) -> int:
    r = 1
    while n > 1:
        r *= n
        n -= 2
    return r


# ==============================================================================
# STRICT SELF-AST & JSON ZERO-FLOAT AUDIT (0 FLOATS, 0 `/`, 0 `**`, PURE STDLIB!)
# ==============================================================================
ALLOWED_STDLIB = {"ast", "copy", "hashlib", "json", "math", "os", "sys", "time", "fractions", "itertools"}
ALLOWED_MATH_ATTRS = {"isqrt", "gcd", "factorial", "comb"}


def run_self_ast_audit():
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=src_path)
    float_lits = 0
    float_refs = 0
    div_ops = 0
    pow_ops = 0
    bad_imports = []
    bad_math_attrs = []
    fl_name = "fl" + "oat"
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == fl_name:
            float_lits += 1
        elif isinstance(node, ast.Name) and node.id == fl_name:
            float_refs += 1
        elif isinstance(node, ast.Div):
            div_ops += 1
        elif isinstance(node, ast.Pow):
            pow_ops += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] not in ALLOWED_STDLIB:
                    bad_imports.append(al.name)
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod not in ALLOWED_STDLIB:
                bad_imports.append(mod)
        elif isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name) and node.value.id == "math":
                if node.attr not in ALLOWED_MATH_ATTRS:
                    bad_math_attrs.append(node.attr)
    if float_lits or float_refs or div_ops or pow_ops or bad_imports or bad_math_attrs:
        raise AssertionError(
            f"AST Audit FAILED: float_lits={float_lits}, float_refs={float_refs}, "
            f"div_ops={div_ops}, pow_ops={pow_ops}, bad_imports={bad_imports}, bad_math={bad_math_attrs}"
        )


def audit_json_no_floats(obj, path="root"):
    fl_name = "fl" + "oat"
    if type(obj).__name__ == fl_name:
        raise AssertionError(f"JSON Zero-Float Audit FAILED at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            audit_json_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            audit_json_no_floats(v, f"{path}[{i}]")


# ==============================================================================
# MACHIN PI & 160-BIT PURE-INTEGER OUTWARD FIXED-POINT INTERVAL ARITHMETIC
# ==============================================================================
def machin_pi_interval(m: int):
    def atan_inv(q: int, terms: int):
        s = ZERO
        q_pow = q
        q2 = q * q
        for k in range(terms):
            t = Fraction(1, (2 * k + 1) * q_pow)
            s = s + t if (k % 2 == 0) else s - t
            q_pow *= q2
        nxt = Fraction(1, (2 * terms + 1) * q_pow)
        if terms % 2 == 0:
            return (s, s + nxt)
        return (s - nxt, s)

    a5 = atan_inv(5, 2 * m)
    a239 = atan_inv(239, m)
    return iv_sub(iv_scale(Fraction(16, 1), a5), iv_scale(Fraction(4, 1), a239))


def frac_to_fp(fr: Fraction):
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
    return (min(p0, p1, p2, p3) >> SHIFT, (max(p0, p1, p2, p3) + MASK_REM) >> SHIFT)


# ==============================================================================
# MODULE 0: 160-BIT STURM-TAYLOR-FROBENIUS RADIAL EIGENVALUE CERTIFIER
# ==============================================================================
def eval_frob_point_fp(two_l: int, E_fr: Fraction, x_fr: Fraction, N: int):
    d = two_l + 1
    x2 = x_fr * x_fr
    x3 = x2 * x_fr
    x3_fp = frac_to_fp(x3)
    Ex2_fp = frac_to_fp(E_fr * x2)
    inv_x_fp = frac_to_fp(qinv(x_fr)) if x_fr > ZERO else (0, 0)

    t = [(0, 0)] * (N + 1)
    t[0] = (UNIT, UNIT)
    for n in range(2, N + 1):
        term1 = fp_mul(x3_fp, t[n - 3]) if n >= 3 else (0, 0)
        term2 = fp_mul(Ex2_fp, t[n - 2])
        diff = fp_sub(term1, term2)
        den = n * (n + d)
        lo = diff[0] // den
        q_hi, r_hi = divmod(diff[1], den)
        t[n] = (lo, q_hi if r_hi == 0 else q_hi + 1)

    aN = [max(abs(t[k][0]), abs(t[k][1])) for k in (N - 2, N - 1, N)]
    M_fp = max(aN)
    q = qdiv(x3 + E_fr * x2, Fraction((N + 1) * (N + 1 + d), 1))
    if q >= HALF:
        raise AssertionError(f"Point Frobenius contraction q >= 1/2 at x={x_fr}")
    q_fac = frac_to_fp(qdiv(Fraction(3, 1) * q, ONE - q))[1]
    eps_w_fp = ((M_fp * q_fac) + MASK_REM) >> SHIFT

    M1_fp = max((N - 2) * aN[0], (N - 1) * aN[1], N * aN[2])
    q1 = Fraction(N + 1, N - 2) * q
    if q1 >= HALF:
        raise AssertionError(f"Point derivative contraction q1 >= 1/2 at x={x_fr}")
    q1_fac = frac_to_fp(qdiv(Fraction(3, 1) * qinv(x_fr) * q1, ONE - q1))[1] if x_fr > ZERO else 0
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


def eval_local_taylor_interval_fp(two_l: int, E_fr: Fraction, a: Fraction, b: Fraction, N_glob: int):
    d = two_l + 1
    if a == ZERO:
        b2 = b * b
        b3 = b2 * b
        b3_fp = frac_to_fp(b3)
        Eb2_fp = frac_to_fp(E_fr * b2)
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
        q = qdiv(b3 + E_fr * b2, Fraction((K0 + 1) * (K0 + 1 + d), 1))
        if q >= HALF:
            raise AssertionError(f"Near-0 contraction q >= 1/2 at b={b}")
        q_fac = frac_to_fp(qdiv(Fraction(3, 1) * q, ONE - q))[1]
        eps = ((max(aN) * q_fac) + MASK_REM) >> SHIFT
        rad = eps + sum(max(abs(t[n][0]), abs(t[n][1])) for n in range(1, K0 + 1))
        w_iv = (UNIT - rad, UNIT + rad)
        inv_b = frac_to_fp(qinv(b))[1]
        rad_p = ((sum(n * max(abs(t[n][0]), abs(t[n][1])) for n in range(2, K0 + 1)) + K0 * eps) * inv_b + MASK_REM) >> SHIFT
        return w_iv, (-rad_p, rad_p)

    m = (a + b) * HALF
    h = (b - a) * HALF
    w0, wp0 = eval_frob_point_fp(two_l, E_fr, m, N_glob)
    h_fp = frac_to_fp(h)
    h2 = h * h
    h3 = h2 * h
    h4 = h2 * h2
    K_loc = 20
    bk = [(0, 0)] * (K_loc + 1)
    bk[0] = w0
    bk[1] = fp_mul(wp0, h_fp)

    inv_m = qinv(m)
    c0_fp = frac_to_fp(h2 * (m - E_fr))
    c1_fp = frac_to_fp(h3 * (TWO * m - E_fr) * inv_m)
    c2_fp = frac_to_fp(h4 * inv_m)
    hm = h * inv_m
    hm_fp = frac_to_fp(hm)
    for k in range(K_loc - 1):
        rhs = fp_mul(c0_fp, bk[k])
        if k >= 1:
            rhs = fp_add(rhs, fp_mul(c1_fp, bk[k - 1]))
        if k >= 2:
            rhs = fp_add(rhs, fp_mul(c2_fp, bk[k - 2]))
        fac_1 = (k + 1) * (k + two_l + 2)
        sub_t = fp_mul(hm_fp, (fac_1 * bk[k + 1][0], fac_1 * bk[k + 1][1]))
        rhs = fp_sub(rhs, sub_t)
        den = (k + 2) * (k + 1)
        lo = rhs[0] // den
        q_hi, r_hi = divmod(rhs[1], den)
        bk[k + 2] = (lo, q_hi if r_hi == 0 else q_hi + 1)

    n0 = K_loc + 1
    q_loc = hm * Fraction(n0 + two_l, n0) + qdiv(
        h2 * abs(m - E_fr) + h3 * abs(TWO * m - E_fr) * inv_m + h4 * inv_m,
        Fraction(n0 * (n0 - 1), 1),
    )
    if q_loc >= HALF:
        raise AssertionError(f"Local radial contraction q >= 1/2 at [{a}, {b}]")
    M_tail = max(max(abs(bk[j][0]), abs(bk[j][1])) for j in (K_loc - 3, K_loc - 2, K_loc - 1, K_loc))
    q_fac = frac_to_fp(qdiv(Fraction(4, 1) * q_loc, ONE - q_loc))[1]
    eps_w = ((M_tail * q_fac) + MASK_REM) >> SHIFT
    M1_tail = max(j * max(abs(bk[j][0]), abs(bk[j][1])) for j in (K_loc - 3, K_loc - 2, K_loc - 1, K_loc))
    q1_loc = Fraction(K_loc + 1, K_loc - 3) * q_loc
    if q1_loc >= HALF:
        raise AssertionError(f"Local radial deriv contraction q1 >= 1/2 at [{a}, {b}]")
    q1_fac = frac_to_fp(qdiv(Fraction(4, 1) * q1_loc, ONE - q1_loc))[1]
    eps_wp_h = ((M1_tail * q1_fac) + MASK_REM) >> SHIFT

    rad_w = eps_w + sum(max(abs(bk[k][0]), abs(bk[k][1])) for k in range(1, K_loc + 1))
    w_iv = (bk[0][0] - rad_w, bk[0][1] + rad_w)
    rad_wp_h = eps_wp_h + sum(k * max(abs(bk[k][0]), abs(bk[k][1])) for k in range(2, K_loc + 1))
    wp_h_iv = (bk[1][0] - rad_wp_h, bk[1][1] + rad_wp_h)
    wp_iv = fp_mul(wp_h_iv, frac_to_fp(qinv(h)))
    return w_iv, wp_iv


def verify_interval_sign_local(two_l: int, E_fr: Fraction, a: Fraction, b: Fraction, sign: int, is_deriv: bool, N_glob: int, depth: int = 0):
    need_split = False
    if a == ZERO and b > Fraction(1, 8):
        need_split = True
    elif a > ZERO:
        m = (a + b) * HALF
        h = (b - a) * HALF
        if h * Fraction(6, 1) > m:
            need_split = True
    if need_split:
        if depth > 12:
            raise AssertionError(f"Exceeded max refinement depth on [{a}, {b}]")
        mid = (a + b) * HALF
        verify_interval_sign_local(two_l, E_fr, a, mid, sign, is_deriv, N_glob, depth + 1)
        verify_interval_sign_local(two_l, E_fr, mid, b, sign, is_deriv, N_glob, depth + 1)
        return
    w_iv, wp_iv = eval_local_taylor_interval_fp(two_l, E_fr, a, b, N_glob)
    iv = wp_iv if is_deriv else w_iv
    ok = (iv[0] > 0) if sign > 0 else (iv[1] < 0)
    if not ok:
        if depth >= 10:
            raise AssertionError(f"Sturm sign certification FAILED on [{a}, {b}] (sign={sign}, is_deriv={is_deriv})")
        mid = (a + b) * HALF
        verify_interval_sign_local(two_l, E_fr, a, mid, sign, is_deriv, N_glob, depth + 1)
        verify_interval_sign_local(two_l, E_fr, mid, b, sign, is_deriv, N_glob, depth + 1)


def verify_sturm_anchor(anchor: dict) -> Fraction:
    name = anchor["name"]
    two_l = int(anchor["two_l"])
    target_zeros = int(anchor["target_zeros"])
    E_fr = F(anchor["E_lb"])
    R_fr = F(anchor["R"])
    N = int(anchor["N_deg"])
    term_sign = int(anchor["terminal_sign"])
    segs = anchor["segments"]
    if E_fr <= ZERO or R_fr < E_fr:
        raise AssertionError(f"{name}: invalid E_lb or R")

    cur = ZERO
    zeros_found = 0
    for seg in segs:
        a = F(seg["a"])
        b = F(seg["b"])
        if a != cur or b <= a:
            raise AssertionError(f"{name}: discontinuous segments")
        kind = seg["kind"]
        subdivs = max(1, int(seg["subdivs"]))
        step = qdiv(b - a, Fraction(subdivs, 1))
        if kind == "sign":
            sg = int(seg["sign"])
            for j in range(subdivs):
                sa = a + step * Fraction(j, 1)
                sb = b if j == subdivs - 1 else a + step * Fraction(j + 1, 1)
                verify_interval_sign_local(two_l, E_fr, sa, sb, sg, False, N)
        elif kind == "zero":
            sa_sgn = int(seg["sign_a"])
            sb_sgn = int(seg["sign_b"])
            sl_sgn = int(seg["slope_sign"])
            if sa_sgn * sb_sgn != -1:
                raise AssertionError(f"{name}: zero segment endpoints must have opposite signs")
            wa, _ = eval_frob_point_fp(two_l, E_fr, a, N)
            wb, _ = eval_frob_point_fp(two_l, E_fr, b, N)
            if not ((wa[0] > 0 if sa_sgn > 0 else wa[1] < 0) and (wb[0] > 0 if sb_sgn > 0 else wb[1] < 0)):
                raise AssertionError(f"{name}: zero endpoint sign check failed on [{a}, {b}]")
            for j in range(subdivs):
                sa = a + step * Fraction(j, 1)
                sb = b if j == subdivs - 1 else a + step * Fraction(j + 1, 1)
                verify_interval_sign_local(two_l, E_fr, sa, sb, sl_sgn, True, N)
            zeros_found += 1
        else:
            raise AssertionError(f"{name}: unknown segment kind {kind}")
        cur = b

    if cur != E_fr:
        raise AssertionError(f"{name}: segments end at {cur} != E_lb={E_fr}")
    if zeros_found != target_zeros:
        raise AssertionError(f"{name}: certified {zeros_found} zeros != {target_zeros}")

    # Terminal convexity on [E, inf): w(E), w(R), and (two_l + 2) w(R) + 2 R w'(R) all share strict sign!
    wE, _ = eval_frob_point_fp(two_l, E_fr, E_fr, N)
    wR, wpR = eval_frob_point_fp(two_l, E_fr, R_fr, N)
    R2_fp = frac_to_fp(TWO * R_fr)
    upR = fp_add(((two_l + 2) * wR[0], (two_l + 2) * wR[1]), fp_mul(R2_fp, wpR))
    ok_E = (wE[0] > 0) if term_sign > 0 else (wE[1] < 0)
    ok_R = (wR[0] > 0) if term_sign > 0 else (wR[1] < 0)
    ok_up = (upR[0] > 0) if term_sign > 0 else (upR[1] < 0)
    if not (ok_E and ok_R and ok_up):
        raise AssertionError(f"{name}: terminal convexity FAILED at E={E_fr}, R={R_fr}")
    return E_fr


def verify_module0(m0: dict):
    t0 = time.perf_counter_ns()
    consts = m0["constants"]
    pi_iv = machin_pi_interval(int(consts["machin_m"]))

    c2_lo, c2_hi = F(consts["two_neg_1_3_lo"]), F(consts["two_neg_1_3_hi"])
    if not (ZERO < c2_lo < c2_hi and TWO * ipow_frac(c2_lo, 3) <= ONE <= TWO * ipow_frac(c2_hi, 3)):
        raise AssertionError("Module 0: 2^{-1/3} bracket failed")

    c32_lo, c32_hi = F(consts["three_halves_1_3_lo"]), F(consts["three_halves_1_3_hi"])
    three_halves = Fraction(3, 2)
    if not (ZERO < c32_lo < c32_hi and ipow_frac(c32_lo, 3) <= three_halves <= ipow_frac(c32_hi, 3)):
        raise AssertionError("Module 0: (3/2)^{1/3} bracket failed")

    s2_lo, s2_hi = F(consts["sqrt2_lo"]), F(consts["sqrt2_hi"])
    if not (ZERO < s2_lo < s2_hi and s2_lo * s2_lo <= TWO <= s2_hi * s2_hi):
        raise AssertionError("Module 0: sqrt(2) bracket failed")

    s3_lo, s3_hi = F(consts["sqrt3_lo"]), F(consts["sqrt3_hi"])
    if not (ZERO < s3_lo < s3_hi and s3_lo * s3_lo <= Fraction(3, 1) <= s3_hi * s3_hi):
        raise AssertionError("Module 0: sqrt(3) bracket failed")

    spi_lo, spi_hi = F(consts["sqrt_pi_lo"]), F(consts["sqrt_pi_hi"])
    if not (ZERO < spi_lo < spi_hi and spi_lo * spi_lo <= pi_iv[0] and spi_hi * spi_hi >= pi_iv[1]):
        raise AssertionError("Module 0: sqrt(pi) bracket failed")

    anchors = {}
    for name, ac in m0["sturm_anchors"].items():
        anchors[name] = verify_sturm_anchor(ac)

    dt_ms = (time.perf_counter_ns() - t0) // 1000000
    return {
        "pi_iv": pi_iv,
        "c2_iv": (c2_lo, c2_hi),
        "c32_iv": (c32_lo, c32_hi),
        "s2_iv": (s2_lo, s2_hi),
        "s3_iv": (s3_lo, s3_hi),
        "spi_iv": (spi_lo, spi_hi),
        "anchors": anchors,
        "ms": dt_ms,
    }


# ==============================================================================
# EXACT RATIONAL 3D LAGUERRE-LEGENDRE TABLES (SHARED BY TARGET 1 & APPENDIX)
# ==============================================================================
def g_rad(n: int, l: int) -> Fraction:
    return Fraction(dfact(2 * n + 2 * l + 1), ipow_int(2, n + l) * math.factorial(n))


def build_laguerre_rho_table(M: int, l: int):
    Lpoly = []
    for n in range(M):
        row = []
        for k in range(n + 1):
            b_q = Fraction(dfact(2 * n + 2 * l + 1), ipow_int(2, n - k) * math.factorial(n - k) * dfact(2 * k + 2 * l + 1))
            coeff = b_q * Fraction(-1 if (k % 2 == 1) else 1, math.factorial(k))
            row.append(coeff)
        Lpoly.append(row)
    Q = [[ZERO] * M for _ in range(M)]
    for m in range(M):
        for n in range(m, M):
            s = ZERO
            for i in range(m + 1):
                for j in range(n + 1):
                    s += Lpoly[m][i] * Lpoly[n][j] * Fraction(math.factorial(l + 1 + i + j), 1)
            Q[m][n] = Q[n][m] = TWO * s
    return Q


# ==============================================================================
# TARGET 1: 3+1D SPATIALLY-REDUCED SU(2) (D=3, 9-BOSON) YANG-MILLS QM
# ==============================================================================
def verify_su2_d3_1d_modes(v1d_cert: dict, e_lbs: list, m0: dict):
    """
    Certify exact 1D Davis-Kahan sin(theta_0), sin(theta_1) for h = -1/2 Delta_3D + sqrt(2) r
    in l=0 Laguerre basis phi_n(r) = L_n^{(1/2)}(r^2) e^{-r^2/2} (zero basis truncation error!).
    """
    M = int(v1d_cert["M"])
    Q_ext = build_laguerre_rho_table(M + 2, 0)
    gw = [g_rad(n, 0) for n in range(M + 2)]
    inv_spi = (qinv(m0["spi_iv"][1]), qinv(m0["spi_iv"][0]))
    c_r_iv = iv_mul(m0["s2_iv"], inv_spi)  # sqrt(2/pi)

    vecs = [[F(s) for s in v1d_cert["v0"]], [F(s) for s in v1d_cert["v1"]]]
    norms = []
    mus_iv = []
    sins_ub = []

    for mk, v in enumerate(vecs):
        if len(v) != M:
            raise AssertionError(f"SU(2) D=3 1D mode {mk}: length mismatch")
        # Exact T v = (-1/2 Delta_3D) v in extended basis 0..M:
        Tv = [ZERO] * (M + 1)
        R2v = [ZERO] * (M + 1)
        for n in range(M):
            vn = v[n]
            if vn == ZERO:
                continue
            Tv[n] += vn * Fraction(4 * n + 3, 4)
            Tv[n + 1] += vn * Fraction(n + 1, 2)
            if n >= 1:
                Tv[n - 1] += vn * Fraction(2 * n + 1, 4)
            R2v[n] += vn * Fraction(4 * n + 3, 2)
            R2v[n + 1] += -vn * Fraction(n + 1, 1)
            if n >= 1:
                R2v[n - 1] += -vn * Fraction(2 * n + 1, 2)

        n0 = sum(gw[n] * v[n] * v[n] for n in range(M))
        if n0 <= ZERO:
            raise AssertionError(f"SU(2) D=3 1D mode {mk}: zero norm")
        norms.append(n0)

        vTv = sum(gw[n] * v[n] * Tv[n] for n in range(M))
        vQv = ZERO
        for m in range(M):
            if v[m] == ZERO:
                continue
            for n in range(M):
                if v[n] != ZERO:
                    vQv += v[m] * Q_ext[m][n] * v[n]
        n1_iv = iv_add((vTv, vTv), iv_scale(vQv, c_r_iv))

        # Exact <h v, h v> = <Tv, Tv> + 2*sqrt(2/pi)*<Tv, Q v> + 2*<v, r^2 v>
        TvTv = sum(gw[n] * Tv[n] * Tv[n] for n in range(M + 1))
        TvQv = ZERO
        for m in range(M + 1):
            if Tv[m] == ZERO:
                continue
            for n in range(M):
                if v[n] != ZERO:
                    TvQv += Tv[m] * Q_ext[m][n] * v[n]
        vR2v = sum(gw[n] * v[n] * R2v[n] for n in range(M))
        n2_iv = iv_add((TvTv + TWO * vR2v, TvTv + TWO * vR2v), iv_scale(TWO * TvQv, c_r_iv))

        mu_iv = iv_scale(qinv(n0), n1_iv)
        mus_iv.append(mu_iv)
        # Residual norm^2 / ||v||^2 = n2/n0 - mu^2:
        res2_iv = iv_sub(iv_scale(qinv(n0), n2_iv), iv_mul(mu_iv, mu_iv))
        res_hi = sqrt_interval(max(ZERO, res2_iv[1]), 18)[1]

        # Spectral isolation gap to all other eigenvalues of h:
        #   mk == 0: gap_lb = e_lbs[1] - mu_hi
        #   mk == 1: gap_lb = min(mu_lo - e0_ub, e_lbs[2] - mu_hi) where e0_ub = mus_iv[0][1]!
        if mk == 0:
            gap_lb = e_lbs[1] - mu_iv[1]
        else:
            gap_lb = min(mu_iv[0] - mus_iv[0][1], e_lbs[2] - mu_iv[1])
        if gap_lb <= ZERO:
            raise AssertionError(f"SU(2) D=3 1D mode {mk}: non-positive Davis-Kahan gap")
        sin_ub = qdiv(res_hi, gap_lb)
        if sin_ub >= HALF:
            raise AssertionError(f"SU(2) D=3 1D mode {mk}: sin_ub too large")
        sins_ub.append(sin_ub)

    ov01 = sum(gw[n] * vecs[0][n] * vecs[1][n] for n in range(M))
    n0n1_lo = sqrt_interval(norms[0] * norms[1], 18)[0]
    delta_ub = qdiv(abs(ov01), n0n1_lo)
    return {
        "M": M,
        "vecs": vecs,
        "norms": norms,
        "mus_iv": mus_iv,
        "sins_ub": sins_ub,
        "delta_ub": delta_ub,
        "Q_ext": Q_ext,
        "gw": gw,
    }


def verify_su2_d3_bf_lifts(t1: dict, m0: dict):
    anc = m0["anchors"]
    e_lbs = [anc["a1"], anc["a2"], anc["a3"]]
    m1d = verify_su2_d3_1d_modes(t1["v1d_l0"], e_lbs, m0)
    M1d = m1d["M"]
    v0, v1 = m1d["vecs"][0], m1d["vecs"][1]
    n0, n1 = m1d["norms"][0], m1d["norms"][1]
    s0, s1 = m1d["sins_ub"][0], m1d["sins_ub"][1]
    delta_ub = m1d["delta_ub"]

    # Explicit Lemma A.2 (3-fold symmetrized tensor product angle bound for A1+):
    #   phi_1 = (phi_a x phi_b x phi_b + cyc)/sqrt(3) with phi_a = 1D mode 1, phi_b = 1D mode 0.
    #   f_1 = (v1_hat x v0_hat x v0_hat + cyc) / sqrt(3(1 + 2 delta^2))
    #   <f_1, phi_1> >= (cos(th_1) cos^2(th_0) - 2 sin(th_1) sin(th_0)) / sqrt(1 + 2 delta^2) = c_lo > 0
    #   => sin(angle(f_1, phi_1)) <= sqrt(1 - c_lo^2)!
    c0_sq_lo = ONE - s0 * s0
    c1_lo = sqrt_interval(ONE - s1 * s1, 18)[0]
    denom_A1_hi = sqrt_interval(ONE + TWO * delta_ub * delta_ub, 18)[1]
    c_A1_lo = qdiv(c1_lo * c0_sq_lo - TWO * s1 * s0, denom_A1_hi)
    if c_A1_lo <= ZERO:
        raise AssertionError("SU(2) D=3 Lemma A.2: non-positive cosine bound")
    sin_A1_ub = sqrt_interval(ONE - c_A1_lo * c_A1_lo, 18)[1]

    # Explicit Lemma A.1 (2-fold antisymmetrized tensor product x v0 for E+):
    #   phi_Ep = (phi_1 x phi_0 - phi_0 x phi_1)/sqrt(2) x phi_0
    #   f_Ep   = [(v1_hat x v0_hat - v0_hat x v1_hat)/sqrt(2(1 - delta^2))] x v0_hat
    #   <f_Ep, phi_Ep> = [(cos(th_1) cos(th_0) - <v1_hat,phi_0><v0_hat,phi_1>) / sqrt(1 - delta^2)] * cos(th_0)
    #                  >= (cos(th_1) cos(th_0) - sin(th_1) sin(th_0)) * cos(th_0)  (since 1/sqrt(1-delta^2) >= 1!)
    #   => sin(angle(f_Ep, phi_Ep)) <= sqrt(1 - c_Ep_lo^2)!
    c0_lo = sqrt_interval(c0_sq_lo, 18)[0]
    if delta_ub >= ONE:
        raise AssertionError("SU(2) D=3 E+: delta_ub >= 1")
    c_Ep_lo = (c1_lo * c0_lo - s1 * s0) * c0_lo
    if c_Ep_lo <= ZERO:
        raise AssertionError("SU(2) D=3 E+ Lemma A.1: non-positive cosine bound")
    sin_Ep_ub = sqrt_interval(ONE - c_Ep_lo * c_Ep_lo, 18)[1]

    lam_top = TWO * anc["a1"] + anc["a3"]
    lam_low = TWO * anc["a1"] + anc["a2"]
    d1 = lam_top - lam_low
    eta_A1 = d1 * sin_A1_ub
    eta_Ep = d1 * sin_Ep_ub

    Q_ext = build_laguerre_rho_table(M1d + 6, 0)
    gw = [g_rad(n, 0) for n in range(M1d + 6)]
    inv_spi = (qinv(m0["spi_iv"][1]), qinv(m0["spi_iv"][0]))
    inv_pi = (qinv(m0["pi_iv"][1]), qinv(m0["pi_iv"][0]))
    s2_inv_spi = iv_compact(iv_mul(m0["s2_iv"], inv_spi), TEN_24)

    # Exact 9D l=(0,0,0) operators on sparse dicts {(i,j,k): Fraction}
    def act_T1_q(vec, axis):
        out = {}
        for idx, cv in vec.items():
            n = idx[axis]
            for dn, fac in ((1, Fraction(n + 1, 1)), (0, Fraction(4 * n + 3, 2)), (-1, Fraction(2 * n + 1, 2))):
                if n + dn >= 0:
                    ni = list(idx); ni[axis] = n + dn; ni = tuple(ni)
                    out[ni] = out.get(ni, ZERO) + cv * fac
        return out

    def act_R2_q(vec, axis):
        out = {}
        for idx, cv in vec.items():
            n = idx[axis]
            for dn, fac in ((1, Fraction(-(n + 1), 1)), (0, Fraction(4 * n + 3, 2)), (-1, Fraction(-(2 * n + 1), 2))):
                if n + dn >= 0:
                    ni = list(idx); ni[axis] = n + dn; ni = tuple(ni)
                    out[ni] = out.get(ni, ZERO) + cv * fac
        return out

    def add_q(d_a, d_b, scale_b=ONE):
        out = dict(d_a)
        for k, val in d_b.items():
            nv = out.get(k, ZERO) + scale_b * val
            if nv == ZERO:
                out.pop(k, None)
            else:
                out[k] = nv
        return out

    def ip_3d_q(d_a, d_b):
        s = ZERO
        for (i, j, k), va in d_a.items():
            vb = d_b.get((i, j, k), ZERO)
            if vb != ZERO:
                s += gw[i] * gw[j] * gw[k] * va * vb
        return s

    def ip_r_sum_q(d_a, d_b):
        # Returns exact rational S such that <d_a, (r1+r2+r3) d_b> = (1/sqrt(pi)) * S!
        # Group d_b by each pair of other axes for O(nnz) speed:
        tot = ZERO
        for axis in (0, 1, 2):
            o1, o2 = (1, 2) if axis == 0 else ((0, 2) if axis == 1 else (0, 1))
            grp_b = {}
            for idx, vb in d_b.items():
                key = (idx[o1], idx[o2])
                grp_b.setdefault(key, []).append((idx[axis], vb))
            for idx, va in d_a.items():
                lst = grp_b.get((idx[o1], idx[o2]))
                if lst is None:
                    continue
                w12 = gw[idx[o1]] * gw[idx[o2]] * va
                a1 = idx[axis]
                for a2, vb in lst:
                    tot += w12 * Q_ext[a1][a2] * vb
        return tot

    def ip_rirj_sum_q(d_a, d_b):
        # Returns exact rational S such that <d_a, (r1 r2 + r2 r3 + r3 r1) d_b> = (1/pi) * S!
        tot = ZERO
        for ax1, ax2, ax3 in ((0, 1, 2), (1, 2, 0), (0, 2, 1)):
            grp_b = {}
            for idx, vb in d_b.items():
                grp_b.setdefault(idx[ax3], []).append((idx[ax1], idx[ax2], vb))
            for idx, va in d_a.items():
                lst = grp_b.get(idx[ax3])
                if lst is None:
                    continue
                w3 = gw[idx[ax3]] * va
                i1, i2 = idx[ax1], idx[ax2]
                for j1, j2, vb in lst:
                    tot += w3 * Q_ext[i1][j1] * Q_ext[i2][j2] * vb
        return tot

    def verify_1vec_lift(u_dict, f_raw, nf_exact, eta_val, gamma_t, label):
        c_val = lam_top - eta_val - gamma_t
        if c_val <= ZERO:
            raise AssertionError(f"SU(2) D=3 BF {label}: c_val <= 0")
        T_u = add_q(add_q(act_T1_q(u_dict, 0), act_T1_q(u_dict, 1)), act_T1_q(u_dict, 2))
        r12 = act_R2_q(act_R2_q(u_dict, 0), 1)
        r23 = act_R2_q(act_R2_q(u_dict, 1), 2)
        r31 = act_R2_q(act_R2_q(u_dict, 2), 0)
        u2_rad = add_q(add_q(r12, r23), r31)
        Br_u = add_q({k: HALF * val for k, val in T_u.items()}, u2_rad, Fraction(2, 3))

        # g = <u, V u> = <u, Br_u> - sqrt(2/pi) * <u, (r1+r2+r3) u>_q
        uBu = ip_3d_q(u_dict, Br_u)
        uCu_q = ip_r_sum_q(u_dict, u_dict)
        g_iv = iv_compact(iv_sub((uBu, uBu), iv_scale(uCu_q, s2_inv_spi)), TEN_24)
        if g_iv[0] <= ZERO:
            raise AssertionError(f"SU(2) D=3 BF {label}: non-positive g")

        # v2 = <V u, V u> = <Br u, Br u> + (4/45)(||r12||^2 + ||r23||^2 + ||r31||^2)
        #                   - 2 sqrt(2/pi) <Br u, (r1+r2+r3) u>_q
        #                   + 2 <u, (r1^2+r2^2+r3^2) u> + (4/pi) <u, (r1r2+r2r3+r3r1) u>_q
        BB = ip_3d_q(Br_u, Br_u) + Fraction(4, 45) * (ip_3d_q(r12, r12) + ip_3d_q(r23, r23) + ip_3d_q(r31, r31))
        BC_q = ip_r_sum_q(Br_u, u_dict)
        CC_diag = TWO * (
            ip_3d_q(u_dict, act_R2_q(u_dict, 0))
            + ip_3d_q(u_dict, act_R2_q(u_dict, 1))
            + ip_3d_q(u_dict, act_R2_q(u_dict, 2))
        )
        CC_off_q = Fraction(4, 1) * ip_rirj_sum_q(u_dict, u_dict)
        v2_iv = iv_compact(
            iv_add(iv_sub((BB + CC_diag, BB + CC_diag), iv_scale(TWO * BC_q, s2_inv_spi)), iv_scale(CC_off_q, inv_pi)),
            TEN_24,
        )

        # alpha = <f_raw, V u> / sqrt(nf_exact) => alpha^2 = <f_raw, V u>^2 / nf_exact (ZERO SQRT!)
        fBu = ip_3d_q(f_raw, Br_u)
        fCu_q = ip_r_sum_q(f_raw, u_dict)
        fVu_iv = iv_compact(iv_sub((fBu, fBu), iv_scale(fCu_q, s2_inv_spi)), TEN_24)
        alp_sq_iv = iv_scale(qinv(nf_exact), iv_mul(fVu_iv, fVu_iv))

        # Exact 2x2 Bazley-Fox determinant criterion:
        #   (c^2 - c d1) g + (c - d1) v2 + d1 alpha^2 > 0
        det_iv = iv_add(
            iv_add(iv_scale(c_val * c_val - c_val * d1, g_iv), iv_scale(c_val - d1, v2_iv)),
            iv_scale(d1, alp_sq_iv),
        )
        if det_iv[0] <= ZERO:
            raise AssertionError(f"SU(2) D=3 BF {label}: 2x2 determinant FAILED (det_lo={dec_str(det_iv[0], 8)})")
        return {"gamma": gamma_t, "eta": eta_val, "det_lo": det_iv[0], "g_lo": g_iv[0]}

    # 1) A1+ lift (symmetric under S_3 permutations!)
    lc_A1 = t1["bf_lifts"]["lift_A1p"]
    u_A1 = {}
    for ent in lc_A1["u_vec"]:
        rep = tuple(int(x) for x in ent["rep"])
        if not (rep[0] >= rep[1] >= rep[2] >= 0):
            raise AssertionError("SU(2) D=3 A1+ rep invalid")
        cv = F(ent["c"])
        for p in set(permutations(rep)):
            u_A1[p] = u_A1.get(p, ZERO) + cv
    # f_raw_A1 = v1 x v0 x v0 + v0 x v1 x v0 + v0 x v0 x v1 (exact norm^2 = 3 n1 n0^2 + 6 ov01^2 n0!)
    ov01 = sum(gw[n] * v0[n] * v1[n] for n in range(M1d))
    nf_A1 = Fraction(3, 1) * n1 * n0 * n0 + Fraction(6, 1) * ov01 * ov01 * n0
    f_raw_A1 = {}
    for i in range(M1d):
        for j in range(M1d):
            for k in range(M1d):
                val = v1[i] * v0[j] * v0[k] + v0[i] * v1[j] * v0[k] + v0[i] * v0[j] * v1[k]
                if val != ZERO:
                    f_raw_A1[(i, j, k)] = val
    res_A1 = verify_1vec_lift(u_A1, f_raw_A1, nf_A1, eta_A1, F(lc_A1["gamma_target"]), "lift_A1p")

    # 2) E+ lift (strictly antisymmetric under 1 <-> 2!)
    lc_Ep = t1["bf_lifts"]["lift_Ep"]
    u_Ep = {}
    for ent in lc_Ep["u_vec"]:
        n1_i, n2_i, n3_i = (int(x) for x in ent["rep"])
        if not (n1_i > n2_i >= 0 and n3_i >= 0):
            raise AssertionError("SU(2) D=3 E+ rep violates antisymmetry n1 > n2")
        cv = F(ent["c"])
        u_Ep[(n1_i, n2_i, n3_i)] = u_Ep.get((n1_i, n2_i, n3_i), ZERO) + cv
        u_Ep[(n2_i, n1_i, n3_i)] = u_Ep.get((n2_i, n1_i, n3_i), ZERO) - cv
    # Verify exact antisymmetry u(i,j,k) == -u(j,i,k):
    for (i, j, k), val in u_Ep.items():
        if u_Ep.get((j, i, k), ZERO) != -val:
            raise AssertionError("SU(2) D=3 E+ antisymmetry violation")
    # f_raw_Ep = (v1 x v0 - v0 x v1) x v0 (exact norm^2 = 2 (n1 n0 - ov01^2) n0!)
    nf_Ep = TWO * (n1 * n0 - ov01 * ov01) * n0
    f_raw_Ep = {}
    for i in range(M1d):
        for j in range(M1d):
            d_ij = v1[i] * v0[j] - v0[i] * v1[j]
            if d_ij == ZERO:
                continue
            for k in range(M1d):
                val = d_ij * v0[k]
                if val != ZERO:
                    f_raw_Ep[(i, j, k)] = val
    res_Ep = verify_1vec_lift(u_Ep, f_raw_Ep, nf_Ep, eta_Ep, F(lc_Ep["gamma_target"]), "lift_Ep")

    return {"m1d": m1d, "lift_A1p": res_A1, "lift_Ep": res_Ep, "sin_A1_ub": sin_A1_ub, "sin_Ep_ub": sin_Ep_ub}


def build_su2_d3_moments_exact(D_total: int):
    M = {(0, 0, 0): ONE}
    for d in range(1, D_total + 1):
        for c in range(d // 3 + 1):
            for b in range((d - 3 * c) // 2 + 1):
                a = d - 2 * b - 3 * c
                val = ZERO
                if a >= 1:
                    val += Fraction(2 * a * (2 * a + 8 * b + 12 * c + 7), 1) * M[(a - 1, b, c)]
                if b >= 1:
                    val += Fraction(4 * b * (b + 4 * c + 1), 1) * M[(a + 1, b - 1, c)]
                if c >= 1:
                    val += Fraction(2 * c * (2 * c - 1), 1) * M[(a, b + 1, c - 1)]
                if b >= 2:
                    val += Fraction(12 * b * (b - 1), 1) * M[(a, b - 2, c + 1)]
                M[(a, b, c)] = qdiv(val, Fraction(2 * d, 1))
    return M


def su2_d3_act_H_dict(vec_dict: dict, alpha: Fraction, odd_det: bool = False):
    al2 = alpha * alpha
    out = {}

    def add(k, v):
        if v == ZERO:
            return
        nv = out.get(k, ZERO) + v
        if nv == ZERO:
            out.pop(k, None)
        else:
            out[k] = nv

    for (a, b, c), cv in vec_dict.items():
        if cv == ZERO:
            continue
        d = a + 2 * b + 3 * c
        add((a, b, c), cv * alpha * Fraction(4 * d + (15 if odd_det else 9), 1))
        add((a + 1, b, c), -cv * al2)
        add((a, b + 1, c), cv)
        if a >= 1:
            add((a - 1, b, c), -cv * Fraction(2 * a * (2 * a + 8 * b + 12 * c + 7) + (12 * a if odd_det else 0), 1))
        if b >= 1:
            add((a + 1, b - 1, c), -cv * Fraction(4 * b * (b + 4 * c + 1) + (8 * b if odd_det else 0), 1))
        if c >= 1:
            add((a, b + 1, c - 1), -cv * Fraction(2 * c * (2 * c - 1) + (4 * c if odd_det else 0), 1))
        if b >= 2:
            add((a, b - 2, c + 1), -cv * Fraction(12 * b * (b - 1), 1))
    return out


def su2_d3_ip_fast(p_dict: dict, q_dict: dict, E_al: dict, extra_c: int = 0) -> Fraction:
    """Fast exact rational inner product <p, q> by clearing denominators to pure Python int!"""
    if not p_dict or not q_dict:
        return ZERO
    lcm_p = 1
    for v in p_dict.values():
        g = math.gcd(lcm_p, v.denominator)
        lcm_p = (lcm_p // g) * v.denominator
    lcm_q = 1
    for v in q_dict.values():
        g = math.gcd(lcm_q, v.denominator)
        lcm_q = (lcm_q // g) * v.denominator
    p_int = [(k, v.numerator * (lcm_p // v.denominator)) for k, v in p_dict.items()]
    q_int = [(k, v.numerator * (lcm_q // v.denominator)) for k, v in q_dict.items()]
    prod = {}
    for (a1, b1, c1), i1 in p_int:
        for (a2, b2, c2), i2 in q_int:
            key = (a1 + a2, b1 + b2, c1 + c2 + extra_c)
            prod[key] = prod.get(key, 0) + i1 * i2
    tot = ZERO
    for key, iv in prod.items():
        if iv != 0:
            tot += Fraction(iv, 1) * E_al[key]
    return qdiv(tot, Fraction(lcm_p * lcm_q, 1))


def verify_target1_su2_d3(t1: dict, m0: dict):
    t0 = time.perf_counter_ns()
    anc = m0["anchors"]
    bf = verify_su2_d3_bf_lifts(t1, m0)

    # Elementary comparison anchors (ZERO Bazley-Fox!):
    elem_E0_lb = Fraction(3, 1) * anc["a1"]
    elem_E1_global = TWO * anc["a1"] + anc["a2"]
    elem_odd_axes_lb = TWO * anc["e1_l1"] + anc["a1"]
    elem_A2p_lb = anc["a1"] + anc["a2"] + anc["a3"]
    elem_0mp_lb = Fraction(3, 1) * anc["e1_l1"]

    # Lifted anchors:
    bf_E1_0pp = bf["lift_A1p"]["gamma"]
    bf_E0_Ep = bf["lift_Ep"]["gamma"]
    lifted_E1_global = min(bf_E1_0pp, bf_E0_Ep, elem_odd_axes_lb, elem_A2p_lb)

    # Verify 0++ enclosure (K=12) and 0-+ UB (K=8)
    s0p = t1["sector_0pp"]
    K_0p = int(s0p["K"])
    al_0p = F(s0p["alpha"])
    M_tab = build_su2_d3_moments_exact(2 * K_0p + 6)
    two_al_inv = qinv(TWO * al_0p)
    pow_al = [ONE]
    for _ in range(2 * K_0p + 7):
        pow_al.append(pow_al[-1] * two_al_inv)
    E_al = {k: v * pow_al[k[0] + 2 * k[1] + 3 * k[2]] for k, v in M_tab.items()}

    basis_0p = [tuple(int(x) for x in t) for t in s0p["basis"]]
    if len(set(basis_0p)) != len(basis_0p):
        raise AssertionError("SU(2) D=3 0++ duplicate basis entries")

    def to_dict(vec_strs, basis):
        if len(vec_strs) != len(basis):
            raise AssertionError("SU(2) D=3 vector length mismatch")
        d = {}
        for k, s in zip(basis, vec_strs):
            v = F(s)
            if v != ZERO:
                d[k] = v
        return d

    # 1) Ground-state Ritz UB E0_UB
    v_r0 = to_dict(s0p["ritz0_vec"], basis_0p)
    Hv_r0 = su2_d3_act_H_dict(v_r0, al_0p, False)
    S00 = su2_d3_ip_fast(v_r0, v_r0, E_al)
    H00 = su2_d3_ip_fast(v_r0, Hv_r0, E_al)
    if S00 <= ZERO:
        raise AssertionError("SU(2) D=3 0++ ritz0 norm <= 0")
    E0_ub = qdiv(H00, S00)

    # 2) Rigorous 2x2 Courant-Fischer Min-Max UB on E1(0++):
    #    Check E1_ub_target * S_2x2 - H_2x2 > 0 (strictly PD: M00 > 0 and det > 0)!
    v_r1 = to_dict(s0p["ritz1_vec"], basis_0p)
    Hv_r1 = su2_d3_act_H_dict(v_r1, al_0p, False)
    S01 = su2_d3_ip_fast(v_r0, v_r1, E_al)
    S11 = su2_d3_ip_fast(v_r1, v_r1, E_al)
    H01 = su2_d3_ip_fast(v_r0, Hv_r1, E_al)
    H11 = su2_d3_ip_fast(v_r1, Hv_r1, E_al)
    if S00 * S11 - S01 * S01 <= ZERO:
        raise AssertionError("SU(2) D=3 0++ 2x2 subspace linearly dependent")
    E1_ub = F(s0p["e1_ub_target"])
    M00 = E1_ub * S00 - H00
    M01 = E1_ub * S01 - H01
    M11 = E1_ub * S11 - H11
    if not (M00 > ZERO and (M00 * M11 - M01 * M01) > ZERO):
        raise AssertionError(f"SU(2) D=3 0++ 2x2 Courant-Fischer E1 UB check FAILED at {dec_str(E1_ub, 6)}")

    # 3) Single-vector Temple-Lehmann LBs on E0(0++) using BOTH elem and BF anchors!
    def check_lehm(rho_fr, rho_max, vec_strs, tag):
        if rho_fr > rho_max:
            raise AssertionError(f"SU(2) D=3 {tag}: claimed rho > certified anchor")
        vl = to_dict(vec_strs, basis_0p)
        Hvl = su2_d3_act_H_dict(vl, al_0p, False)
        n0 = su2_d3_ip_fast(vl, vl, E_al)
        n1 = su2_d3_ip_fast(vl, Hvl, E_al)
        n2 = su2_d3_ip_fast(Hvl, Hvl, E_al)
        den = rho_fr * n0 - n1
        if den <= ZERO:
            raise AssertionError(f"SU(2) D=3 {tag}: Lehmann denominator <= 0")
        lb = qdiv(rho_fr * n1 - n2, den)
        if lb > E0_ub:
            raise AssertionError(f"SU(2) D=3 {tag}: impossible LB > UB")
        return lb

    E0_lb_elem = check_lehm(F(s0p["rho_elem"]), elem_E1_global, s0p["lehm_elem_vec"], "lehm_elem")
    E0_lb_bf = check_lehm(F(s0p["rho_bf"]), bf_E1_0pp, s0p["lehm_bf_vec"], "lehm_bf")

    # 4) Pseudoscalar 0-+ Ritz UB (K=8):
    s0m = t1["sector_0mp"]
    al_0m = F(s0m["alpha"])
    if al_0m != al_0p:
        raise AssertionError("SU(2) D=3 0-+ alpha mismatch")
    basis_0m = [tuple(int(x) for x in t) for t in s0m["basis"]]
    v_0m = to_dict(s0m["ritz0_vec"], basis_0m)
    Hv_0m = su2_d3_act_H_dict(v_0m, al_0m, True)
    S_0m = su2_d3_ip_fast(v_0m, v_0m, E_al, extra_c=1)
    H_0m = su2_d3_ip_fast(v_0m, Hv_0m, E_al, extra_c=1)
    if S_0m <= ZERO:
        raise AssertionError("SU(2) D=3 0-+ norm <= 0")
    E0_0mp_ub = qdiv(H_0m, S_0m)
    if elem_0mp_lb > E0_0mp_ub:
        raise AssertionError("SU(2) D=3 0-+ impossible LB > UB")

    gap_global_elem = elem_E1_global - E0_ub
    gap_global_lift = lifted_E1_global - E0_ub
    gap_0pp_lb = bf_E1_0pp - E0_ub
    gap_0pp_ub = E1_ub - E0_lb_bf
    gap_2pp_lb = bf_E0_Ep - E0_ub
    if not (gap_global_elem > ZERO and gap_global_lift > ZERO and gap_0pp_lb > ZERO and gap_2pp_lb > ZERO):
        raise AssertionError("SU(2) D=3 mass gap not strictly positive")

    dt_ms = (time.perf_counter_ns() - t0) // 1000000
    return {
        "E0_lb_elem": E0_lb_elem,
        "E0_lb_bf": E0_lb_bf,
        "E0_ub": E0_ub,
        "E1_0pp_lb": bf_E1_0pp,
        "E1_0pp_ub": E1_ub,
        "E0_2pp_lb": bf_E0_Ep,
        "E0_0mp_lb": elem_0mp_lb,
        "E0_0mp_ub": E0_0mp_ub,
        "elem_E0_lb": elem_E0_lb,
        "elem_E1_global": elem_E1_global,
        "lifted_E1_global": lifted_E1_global,
        "gap_global_elem": gap_global_elem,
        "gap_global_lift": gap_global_lift,
        "gap_0pp_lb": gap_0pp_lb,
        "gap_0pp_ub": gap_0pp_ub,
        "gap_2pp_lb": gap_2pp_lb,
        "bf": bf,
        "ms": dt_ms,
    }


# ==============================================================================
# TARGET 2: SU(3) (D=2, 16-BOSON, QCD!) BOSONIC YANG-MILLS QUANTUM MECHANICS
# ==============================================================================
def verify_su3_h_weyl(hw_cert: dict, m0: dict):
    """
    Cold zero-float verification of 1-mode exact Temple bounds on the 2D Cartan-Weyl 60-deg wedge
    operator h_Weyl = -1/2(d_r^2 + 35/(4 r^2) + (-d_t^2 - 9)/r^2) + 2 r cos(t):
      1) E_1(h_Weyl) >= lb1 via 1-line Temple (h_Weyl - E_1)(h_Weyl - rho2) >= 0 at rho2 = (3/2)^{1/3} e_{3, 5/2}
      2) E_0(h_Weyl) >= lb0 via 1-line Temple (h_Weyl - E_0)(h_Weyl - rho1) >= 0 at rho1 <= lb1
    Zero angular truncation error because <e1|cos(t)|e1> = 108/(35 pi) and <e1|cos^2(t)|e1> = 1/2 + 27 sqrt(3)/(32 pi)
    are exact!
    """
    M = int(hw_cert["M"])
    anc = m0["anchors"]
    c32_lo = m0["c32_iv"][0]
    pi_iv = m0["pi_iv"]
    inv_pi = (qinv(pi_iv[1]), qinv(pi_iv[0]))
    spi_iv = m0["spi_iv"]
    s3_iv = m0["s3_iv"]

    # Exact intervals for C1_11 = 108 / (35 pi) and C2_11 = 1/2 + 27 sqrt(3) / (32 pi)
    C1_iv = iv_compact(iv_scale(Fraction(108, 35), inv_pi), TEN_24)
    C2_iv = iv_compact(iv_add((HALF, HALF), iv_scale(Fraction(27, 32), iv_mul(s3_iv, inv_pi))), TEN_24)
    C1_spi_iv = iv_compact(iv_mul(C1_iv, spi_iv), TEN_24)  # C1_11 * sqrt(pi)

    k_lag = 3
    nw = [Fraction(math.factorial(n + k_lag), 2 * math.factorial(n)) for n in range(M + 2)]
    Lpoly = [[Fraction((-1 if j % 2 == 1 else 1) * math.comb(n + k_lag, n - j), math.factorial(j)) for j in range(n + 1)]
             for n in range(M + 2)]

    def gamma_half_q(p):
        return Fraction(dfact(2 * p + 1), ipow_int(2, p + 1))

    R1_q = [[ZERO] * (M + 2) for _ in range(M + 2)]
    for m in range(M + 2):
        for n in range(m, M + 2):
            s = ZERO
            for i in range(m + 1):
                for j in range(n + 1):
                    s += Lpoly[m][i] * Lpoly[n][j] * gamma_half_q(3 + i + j)
            R1_q[m][n] = R1_q[n][m] = s * HALF

    def eval_weyl_temple(psi_strs, rho_fr, rho_max, tag):
        if rho_fr > rho_max:
            raise AssertionError(f"SU(3) h_Weyl {tag}: rho={dec_str(rho_fr,6)} > certified {dec_str(rho_max,6)}")
        v = [F(s) for s in psi_strs]
        if len(v) != M:
            raise AssertionError(f"SU(3) h_Weyl {tag}: vector length mismatch")
        h0v = [ZERO] * (M + 1)
        r2v = [ZERO] * (M + 1)
        for n in range(M):
            vn = v[n]
            if vn == ZERO:
                continue
            h0v[n] += vn * Fraction(n + 2, 1)
            h0v[n + 1] += vn * Fraction(n + 1, 2)
            if n >= 1:
                h0v[n - 1] += vn * Fraction(n + 3, 2)
            r2v[n] += vn * Fraction(2 * n + 4, 1)
            r2v[n + 1] += -vn * Fraction(n + 1, 1)
            if n >= 1:
                r2v[n - 1] += -vn * Fraction(n + 3, 1)

        n0 = sum(nw[n] * v[n] * v[n] for n in range(M))
        if n0 <= ZERO:
            raise AssertionError(f"SU(3) h_Weyl {tag}: norm <= 0")
        vh0v = sum(nw[n] * v[n] * h0v[n] for n in range(M))
        vR1v = ZERO
        for m in range(M):
            if v[m] == ZERO:
                continue
            for n in range(M):
                if v[n] != ZERO:
                    vR1v += v[m] * R1_q[m][n] * v[n]
        n1_iv = iv_compact(iv_add((vh0v, vh0v), iv_scale(TWO * vR1v, C1_spi_iv)), TEN_24)

        h0h0 = sum(nw[p] * h0v[p] * h0v[p] for p in range(M + 1))
        h0R1 = ZERO
        for p in range(M + 1):
            if h0v[p] == ZERO:
                continue
            for n in range(M):
                if v[n] != ZERO:
                    h0R1 += h0v[p] * R1_q[p][n] * v[n]
        vr2v = sum(nw[n] * v[n] * r2v[n] for n in range(M))
        n2_iv = iv_compact(
            iv_add(iv_add((h0h0, h0h0), iv_scale(Fraction(4, 1) * h0R1, C1_spi_iv)), iv_scale(Fraction(4, 1) * vr2v, C2_iv)),
            TEN_24,
        )

        # Temple: LB = (rho * n1 - n2) / (rho * n0 - n1), verified outward!
        den_iv = iv_sub((rho_fr * n0, rho_fr * n0), n1_iv)
        if den_iv[0] <= ZERO:
            raise AssertionError(f"SU(3) h_Weyl {tag}: Temple denominator <= 0")
        num_iv = iv_sub(iv_scale(rho_fr, n1_iv), n2_iv)
        lb_iv = iv_div_pos(num_iv, den_iv)
        ub_iv = iv_scale(qinv(n0), n1_iv)
        return lb_iv[0], ub_iv[1]

    # Step 1: E_2(h_Weyl) >= (3/2)^{1/3} e_{3, 5/2} -> certify E_1(h_Weyl) >= E1_w_lb!
    rho2_max = c32_lo * anc["e3_l5h"]
    E1_w_lb, E1_w_ub = eval_weyl_temple(hw_cert["psi1"], F(hw_cert["rho2"]), rho2_max, "E1_weyl")
    # Step 2: Using rho1 <= E1_w_lb -> certify E_0(h_Weyl) >= E0_w_lb!
    E0_w_lb, E0_w_ub = eval_weyl_temple(hw_cert["psi0"], F(hw_cert["rho1"]), E1_w_lb, "E0_weyl")
    return {"E0_w_lb": E0_w_lb, "E0_w_ub": E0_w_ub, "E1_w_lb": E1_w_lb, "E1_w_ub": E1_w_ub}


def verify_su3_fierz_ub(fz_cert: dict):
    """
    Cold zero-float exact rational verification of the 16-dimensional SU(3) D=2 (+,+)
    variational upper bound using the exact SU(3) Fierz trace-Laplacian recurrence:
      E_alpha[W] = (2*alpha)^{-deg(W)/2} * E_{1/2}[W],   E_{1/2}[W] = E_{1/2}[Delta_16 W] / deg(W).
    Zero floats, zero Gell-Mann matrices, zero square roots!
    """
    N_su = 3
    alpha = F(fz_cert["alpha"])
    if alpha <= ZERO:
        raise AssertionError("SU(3) Fierz UB: alpha <= 0")

    def canon_word(w):
        if not w:
            return ()
        n = len(w)
        best = w
        for i in range(1, n):
            cand = w[i:] + w[:i]
            if cand < best:
                best = cand
        return best

    def add_poly(acc, key, val):
        if val == ZERO:
            return
        nv = acc.get(key, ZERO) + val
        if nv == ZERO:
            acc.pop(key, None)
        else:
            acc[key] = nv

    def simplify_traces(traces_list):
        fac = ONE
        out = []
        for w in traces_list:
            if len(w) == 0:
                fac = fac * Fraction(N_su, 1)
            elif len(w) == 1:
                return None
            else:
                out.append(canon_word(w))
        return fac, tuple(sorted(out))

    def laplacian_var(traces, var):
        out = {}
        m = len(traces)
        for t_idx in range(m):
            w = traces[t_idx]
            other = traces[:t_idx] + traces[t_idx + 1:]
            pos = [i for i, ch in enumerate(w) if ch == var]
            for idx1 in range(len(pos)):
                p = pos[idx1]
                for idx2 in range(idx1 + 1, len(pos)):
                    q = pos[idx2]
                    A = w[q + 1:] + w[:p]
                    B = w[p + 1:q]
                    r1 = simplify_traces(list(other) + [A, B])
                    if r1 is not None:
                        add_poly(out, r1[1], TWO * r1[0])
                    r2 = simplify_traces(list(other) + [A + B])
                    if r2 is not None:
                        add_poly(out, r2[1], Fraction(-2, N_su) * r2[0])
        for i in range(m):
            wi = traces[i]
            pi_list = [p for p, ch in enumerate(wi) if ch == var]
            if not pi_list:
                continue
            for j in range(i + 1, m):
                wj = traces[j]
                pj_list = [q for q, ch in enumerate(wj) if ch == var]
                if not pj_list:
                    continue
                other = traces[:i] + traces[i + 1:j] + traces[j + 1:]
                for p in pi_list:
                    A = wi[p + 1:] + wi[:p]
                    for q in pj_list:
                        B = wj[q + 1:] + wj[:q]
                        r1 = simplify_traces(list(other) + [A + B])
                        if r1 is not None:
                            add_poly(out, r1[1], TWO * r1[0])
                        r2 = simplify_traces(list(other) + [A, B])
                        if r2 is not None:
                            add_poly(out, r2[1], Fraction(-2, N_su) * r2[0])
        return out

    def laplacian_16(traces):
        out = laplacian_var(traces, "X")
        for k, v in laplacian_var(traces, "Y").items():
            add_poly(out, k, v)
        return out

    memo = {(): ONE}

    def E_half(traces):
        res = memo.get(traces)
        if res is not None:
            return res
        deg = sum(len(w) for w in traces)
        if (deg & 1) == 1:
            memo[traces] = ZERO
            return ZERO
        nx = sum(w.count("X") for w in traces)
        if (nx & 1) == 1:
            memo[traces] = ZERO
            return ZERO
        tot = ZERO
        for k, c in laplacian_16(traces).items():
            tot += c * E_half(k)
        ans = qdiv(tot, Fraction(deg, 1))
        memo[traces] = ans
        return ans

    def mul_poly(p1, p2):
        out = {}
        for k1, v1 in p1.items():
            for k2, v2 in p2.items():
                add_poly(out, tuple(sorted(k1 + k2)), v1 * v2)
        return out

    def lin_comb(terms):
        out = {}
        for c, p in terms:
            cf = Fraction(c, 1) if isinstance(c, int) else c
            for k, v in p.items():
                add_poly(out, k, cf * v)
        return out

    # Strict whitelist of manifestly (+, +) SU(3) x O(2) parity-even invariants:
    ONE_p = {(): ONE}
    R1_p = {(("X", "X"),): ONE}
    R2_p = {(("Y", "Y"),): ONE}
    Q_p = {(("X", "Y"),): ONE}
    I2_p = lin_comb([(1, R1_p), (1, R2_p)])
    V_p = {(("X", "X", "Y", "Y"),): ONE, (("X", "Y", "X", "Y"),): -ONE}
    Q4_p = lin_comb([(1, mul_poly(R1_p, R1_p)), (1, mul_poly(R2_p, R2_p)),
                     (-2, mul_poly(R1_p, R2_p)), (4, mul_poly(Q_p, Q_p))])
    I2_2 = mul_poly(I2_p, I2_p)
    I2_V = mul_poly(I2_p, V_p)
    I2_3 = mul_poly(I2_2, I2_p)
    V_2 = mul_poly(V_p, V_p)
    I2_Q4 = mul_poly(I2_p, Q4_p)
    I2_4 = mul_poly(I2_2, I2_2)
    I2_2_V = mul_poly(I2_2, V_p)
    T3_p = {(("X", "X", "X"), ("X", "X", "X")): ONE, (("Y", "Y", "Y"), ("Y", "Y", "Y")): ONE}
    T3m_p = {(("X", "X", "Y"), ("X", "X", "Y")): ONE, (("X", "Y", "Y"), ("X", "Y", "Y")): ONE}

    INV_MAP = {
        "1": ONE_p, "I2": I2_p, "V": V_p, "I2^2": I2_2, "Q4": Q4_p,
        "I2*V": I2_V, "I2^3": I2_3, "V^2": V_2, "I2*Q4": I2_Q4,
        "T3": T3_p, "T3m": T3m_p, "I2^4": I2_4, "I2^2*V": I2_2_V,
    }

    names = fz_cert["invariants"]
    coeffs = [F(s) for s in fz_cert["coeffs"]]
    if len(names) != len(coeffs):
        raise AssertionError("SU(3) Fierz UB: invariants/coeffs length mismatch")

    psi = {}
    for nm, cv in zip(names, coeffs):
        if nm not in INV_MAP:
            raise AssertionError(f"SU(3) Fierz UB: disallowed invariant '{nm}' (parity/gauge whitelist violation)")
        for k, v in INV_MAP[nm].items():
            add_poly(psi, k, cv * v)

    # Verify every trace term in psi is parity-even in X and parity-even in Y separately (+,+ sector)!
    for tr_tuple in psi.keys():
        nx = sum(w.count("X") for w in tr_tuple)
        ny = sum(w.count("Y") for w in tr_tuple)
        if (nx & 1) != 0 or (ny & 1) != 0:
            raise AssertionError("SU(3) Fierz UB: (+,+) parity violation in trial polynomial")

    # Compute H psi = [-Delta_16 P + alpha*(2*deg + 16)*P - alpha^2 I2 P + V P]
    Hpsi = {}
    al2 = alpha * alpha
    for k, v in psi.items():
        deg = sum(len(w) for w in k)
        add_poly(Hpsi, k, v * alpha * Fraction(2 * deg + 16, 1))
        for kk, cc in laplacian_16(k).items():
            add_poly(Hpsi, kk, -v * cc)
    for k, v in mul_poly(I2_p, psi).items():
        add_poly(Hpsi, k, -al2 * v)
    for k, v in mul_poly(V_p, psi).items():
        add_poly(Hpsi, k, v)

    two_al_inv = qinv(TWO * alpha)

    def eval_E(poly):
        tot = ZERO
        for k, v in poly.items():
            deg = sum(len(w) for w in k)
            tot += v * E_half(k) * ipow_frac(two_al_inv, deg >> 1)
        return tot

    N0 = eval_E(mul_poly(psi, psi))
    N1 = eval_E(mul_poly(psi, Hpsi))
    if N0 <= ZERO:
        raise AssertionError("SU(3) Fierz UB: trial norm <= 0")
    return qdiv(N1, N0), len(memo)


def verify_target2_su3_d2(t2: dict, m0: dict):
    t0 = time.perf_counter_ns()
    anc = m0["anchors"]
    c32_lo = m0["c32_iv"][0]

    # Theorem 2A: Elementary 8D isotropic root-system lower bound
    E0_lb_iso = TWO * c32_lo * anc["e1_l5h"]

    # Theorem 2B: Exact 2D Cartan-Weyl 60-deg wedge + S^7 angular-momentum exclusion on all R != 1!
    hw = verify_su3_h_weyl(t2["h_weyl_1mode"], m0)
    R_nontriv_global_lb = TWO * c32_lo * anc["e1_l7h"]
    R_nontriv_pp_lb = TWO * c32_lo * anc["e1_l9h"]
    R_nontriv_mp_lb = c32_lo * (anc["e1_l7h"] + anc["e1_l9h"])

    E0_lb_weyl = min(TWO * hw["E0_w_lb"], R_nontriv_global_lb)
    E1_pp_lb = min(hw["E0_w_lb"] + hw["E1_w_lb"], R_nontriv_pp_lb)

    # Theorem 2C: Exact rational SU(3) Fierz trace-Laplacian variational UB
    E0_ub, cache_sz = verify_su3_fierz_ub(t2["fierz_ritz_ub"])
    if E0_lb_weyl > E0_ub:
        raise AssertionError("SU(3) D=2: impossible LB > UB")
    gap_pp_lb = E1_pp_lb - E0_ub
    if gap_pp_lb <= ZERO:
        raise AssertionError("SU(3) D=2: (+,+) mass gap not strictly positive")

    dt_ms = (time.perf_counter_ns() - t0) // 1000000
    return {
        "E0_lb_iso": E0_lb_iso,
        "E0_lb_weyl": E0_lb_weyl,
        "E0_ub": E0_ub,
        "E1_pp_lb": E1_pp_lb,
        "gap_pp_lb": gap_pp_lb,
        "R_nontriv_global_lb": R_nontriv_global_lb,
        "R_nontriv_pp_lb": R_nontriv_pp_lb,
        "R_nontriv_mp_lb": R_nontriv_mp_lb,
        "hw": hw,
        "cache_sz": cache_sz,
        "ms": dt_ms,
    }


# ==============================================================================
# BONUS APPENDIX: EXPLICIT LEMMA A.1 RE-CERTIFICATION OF VT-5 THM 2B (SU(2) D=2)
# ==============================================================================
def exact_ldlt_pd(A_mid, eps_rad: Fraction) -> bool:
    n = len(A_mid)
    M = [[A_mid[i][j] - (eps_rad if i == j else ZERO) for j in range(n)] for i in range(n)]
    L = [[ZERO] * n for _ in range(n)]
    D = [ZERO] * n
    for i in range(n):
        L[i][i] = ONE
        s = M[i][i]
        for k in range(i):
            s -= L[i][k] * L[i][k] * D[k]
        if s <= ZERO:
            return False
        D[i] = s
        for j in range(i + 1, n):
            sj = M[j][i]
            for k in range(i):
                sj -= L[j][k] * L[i][k] * D[k]
            L[j][i] = qdiv(sj, D[i])
    return True


def verify_interval_matrix_pd(A_iv, round_denom: int = TEN_18) -> bool:
    n = len(A_iv)
    A_mid = [[ZERO] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            mid = (A_iv[i][j][0] + A_iv[i][j][1]) * HALF
            A_mid[i][j] = A_mid[j][i] = floor_rat(mid, round_denom)
    eps = ZERO
    for i in range(n):
        re = ZERO
        for j in range(n):
            re += max(abs(A_iv[i][j][0] - A_mid[i][j]), abs(A_iv[i][j][1] - A_mid[i][j]))
        if re > eps:
            eps = re
    return exact_ldlt_pd(A_mid, eps)


def fp_mat_inv_approx(A):
    n = len(A)
    aug = [[frac_to_fp(A[i][j])[0] for j in range(n)] + [UNIT if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if aug[piv][col] == 0:
            raise AssertionError("Singular matrix in fp_mat_inv_approx")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(2 * n):
            aug[col][j] = (aug[col][j] << SHIFT) // pv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(2 * n):
                    aug[r][j] -= (fac * aug[col][j]) >> SHIFT
    rden = TEN_12
    Y_s = [[ZERO] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            val = qdiv(Fraction(aug[i][n + j] + aug[j][n + i], 2), Fraction(UNIT, 1))
            Y_s[i][j] = Y_s[j][i] = floor_rat(val, rden)
    # Rigorous residual norm ||A Y_s - I||_inf:
    res_inf = ZERO
    for i in range(n):
        row_s = ZERO
        for j in range(n):
            acc = ZERO
            for k in range(n):
                acc += A[i][k] * Y_s[k][j]
            row_s += abs(acc - (ONE if i == j else ZERO))
        if row_s > res_inf:
            res_inf = row_s
    if res_inf >= HALF:
        raise AssertionError("fp_mat_inv_approx residual >= 1/2")
    scale = qinv(ONE + res_inf)
    return [[scale * Y_s[i][j] for j in range(n)] for i in range(n)]


def su2_d2_weight(n1: int, n2: int, l: int) -> Fraction:
    return Fraction(2, 2 * l + 1) * g_rad(n1, l) * g_rad(n2, l)


def expand_su2_d2_vec(entries, c_par: int, sym: int):
    d = {}
    for ent in entries:
        n1, n2, l = int(ent[0]), int(ent[1]), int(ent[2])
        cv = F(ent[3])
        if (l & 1) != c_par:
            raise AssertionError(f"SU(2) D=2 parity violation: l={l} vs c_par={c_par}")
        if sym == -1 and n1 == n2:
            raise AssertionError("SU(2) D=2 antisym diagonal violation")
        if n1 == n2:
            d[(n1, n2, l)] = d.get((n1, n2, l), ZERO) + cv
        else:
            d[(n1, n2, l)] = d.get((n1, n2, l), ZERO) + cv
            d[(n2, n1, l)] = d.get((n2, n1, l), ZERO) + Fraction(sym, 1) * cv
    return d


def su2_d2_apply_H(v_dict: dict, alpha: Fraction, c_kin: Fraction = ONE, c_pot: Fraction = ONE):
    inv_a2 = qinv(alpha * alpha)
    out = {}

    def add(key, val):
        if val == ZERO:
            return
        nv = out.get(key, ZERO) + val
        if nv == ZERO:
            out.pop(key, None)
        else:
            out[key] = nv

    for (n1, n2, l), cv in v_dict.items():
        if cv == ZERO:
            continue
        if c_kin != ZERO:
            ck = c_kin * cv * alpha
            # -Delta_x + -Delta_y
            add((n1 + 1, n2, l), ck * Fraction(n1 + 1, 1))
            add((n1, n2, l), ck * Fraction(2 * n1 + l + 2 * n2 + l + 3, 1))
            if n1 >= 1:
                add((n1 - 1, n2, l), ck * Fraction(2 * n1 + 2 * l + 1, 2))
            add((n1, n2 + 1, l), ck * Fraction(n2 + 1, 1))
            if n2 >= 1:
                add((n1, n2 - 1, l), ck * Fraction(2 * n2 + 2 * l + 1, 2))
        if c_pot != ZERO:
            cp = c_pot * cv * inv_a2
            # (1 - cos^2 theta) P_l = a_same P_l + a_up P_{l+2} + a_dn P_{l-2}
            a_same = Fraction(2 * (l * l + l - 1), (2 * l - 1) * (2 * l + 3))
            a_up = Fraction(-(l + 1) * (l + 2), (2 * l + 1) * (2 * l + 3))
            a_dn = Fraction(-l * (l - 1), (2 * l - 1) * (2 * l + 1)) if l >= 2 else ZERO

            # l -> l: multiply each coordinate by x: -(n+1)|n+1> + (2n+l+3/2)|n> - (n+l+1/2)|n-1>
            def x_terms(n, lv):
                res = [(n + 1, Fraction(-(n + 1), 1)), (n, Fraction(4 * n + 2 * lv + 3, 2))]
                if n >= 1:
                    res.append((n - 1, Fraction(-(2 * n + 2 * lv + 1), 2)))
                return res

            if a_same != ZERO:
                t1 = x_terms(n1, l)
                t2 = x_terms(n2, l)
                fac = cp * a_same
                for m1, c1 in t1:
                    for m2, c2 in t2:
                        add((m1, m2, l), fac * c1 * c2)

            # l -> l+2: L_n^{(k)} = L_n^{(k+2)} - 2 L_{n-1}^{(k+2)} + L_{n-2}^{(k+2)}
            if a_up != ZERO:
                def up_terms(n):
                    res = [(n, ONE)]
                    if n >= 1:
                        res.append((n - 1, -TWO))
                    if n >= 2:
                        res.append((n - 2, ONE))
                    return res

                t1 = up_terms(n1)
                t2 = up_terms(n2)
                fac = cp * a_up
                for m1, c1 in t1:
                    for m2, c2 in t2:
                        add((m1, m2, l + 2), fac * c1 * c2)

            # l -> l-2: x^2 L_n^{(k)} into L^{(k-2)} via two steps of x L_n^{(k)} = (n+k) L_n^{(k-1)} - (n+1) L_{n+1}^{(k-1)}
            if a_dn != ZERO:
                def dn_terms(n, lv):
                    k = Fraction(2 * lv + 1, 2)
                    # Step 1: x L_n^{(k)} = (n+k) L_n^{(k-1)} - (n+1) L_{n+1}^{(k-1)}
                    # Step 2: x L_m^{(k-1)} = (m+k-1) L_m^{(k-2)} - (m+1) L_{m+1}^{(k-2)}
                    c_a = Fraction(n, 1) + k
                    c_b = Fraction(-(n + 1), 1)
                    d_out = {}
                    for m, cm in ((n, c_a), (n + 1, c_b)):
                        d_out[m] = d_out.get(m, ZERO) + cm * (Fraction(m, 1) + k - ONE)
                        d_out[m + 1] = d_out.get(m + 1, ZERO) - cm * Fraction(m + 1, 1)
                    return list(d_out.items())

                t1 = dn_terms(n1, l)
                t2 = dn_terms(n2, l)
                fac = cp * a_dn
                for m1, c1 in t1:
                    for m2, c2 in t2:
                        add((m1, m2, l - 2), fac * c1 * c2)
    return out


def verify_vt5_1d_radial(v1d_cert: dict, e_lbs: list, m0: dict):
    l_val = int(v1d_cert["l"])
    M = int(v1d_cert["M"])
    Q_ext = build_laguerre_rho_table(M + 2, l_val)
    gw = [g_rad(n, l_val) for n in range(M + 2)]
    inv_spi = (qinv(m0["spi_iv"][1]), qinv(m0["spi_iv"][0]))
    modes_dict = v1d_cert["modes"]
    vecs = [[F(s) for s in modes_dict[str(k)]] for k in range(len(modes_dict))]
    norms, mus_iv, sins_ub = [], [], []
    for mk, v in enumerate(vecs):
        Tv = [ZERO] * (M + 1)
        R2v = [ZERO] * (M + 1)
        for n in range(M):
            vn = v[n]
            if vn == ZERO:
                continue
            Tv[n] += vn * Fraction(4 * n + 2 * l_val + 3, 4)
            Tv[n + 1] += vn * Fraction(n + 1, 2)
            if n >= 1:
                Tv[n - 1] += vn * Fraction(2 * n + 2 * l_val + 1, 4)
            R2v[n] += vn * Fraction(4 * n + 2 * l_val + 3, 2)
            R2v[n + 1] += -vn * Fraction(n + 1, 1)
            if n >= 1:
                R2v[n - 1] += -vn * Fraction(2 * n + 2 * l_val + 1, 2)
        n0 = sum(gw[n] * v[n] * v[n] for n in range(M))
        norms.append(n0)
        vTv = sum(gw[n] * v[n] * Tv[n] for n in range(M))
        vQv = ZERO
        for m in range(M):
            if v[m] == ZERO:
                continue
            for n in range(M):
                if v[n] != ZERO:
                    vQv += v[m] * Q_ext[m][n] * v[n]
        n1_iv = iv_add((vTv, vTv), iv_scale(vQv, inv_spi))
        TvTv = sum(gw[n] * Tv[n] * Tv[n] for n in range(M + 1))
        TvQv = ZERO
        for m in range(M + 1):
            if Tv[m] == ZERO:
                continue
            for n in range(M):
                if v[n] != ZERO:
                    TvQv += Tv[m] * Q_ext[m][n] * v[n]
        vR2v = sum(gw[n] * v[n] * R2v[n] for n in range(M))
        n2_iv = iv_add((TvTv + vR2v, TvTv + vR2v), iv_scale(TWO * TvQv, inv_spi))
        mu_iv = iv_scale(qinv(n0), n1_iv)
        mus_iv.append(mu_iv)
        res2_iv = iv_sub(iv_scale(qinv(n0), n2_iv), iv_mul(mu_iv, mu_iv))
        res_hi = sqrt_interval(max(ZERO, res2_iv[1]), 18)[1]
        if mk == 0:
            gap_lb = e_lbs[1] - mu_iv[1]
        else:
            gap_lb = min(mu_iv[0] - mus_iv[mk - 1][1], e_lbs[mk + 1] - mu_iv[1])
        if gap_lb <= ZERO:
            raise AssertionError(f"VT-5 Appendix 1D l={l_val} mk={mk}: non-positive gap")
        sins_ub.append(qdiv(res_hi, gap_lb))
    return {"l": l_val, "M": M, "vecs": vecs, "norms": norms, "mus_iv": mus_iv, "sins_ub": sins_ub, "Q_rho": Q_ext, "gw": gw}


def lemma_A1_sin_bound(sin_a: Fraction, sin_b: Fraction, delta_ub: Fraction, sym: int):
    """
    EXPLICITLY PROVED LEMMA A.1 (2-Fold Symmetrized/Antisymmetrized Tensor-Product Angle Bound):
      Given orthogonal unit eigenstates phi_a perp phi_b, unit trial states v_a, v_b with
      sin(theta_a) <= sin_a, sin(theta_b) <= sin_b, sin_a + sin_b < 1, |<v_a, v_b>| <= delta_ub < 1:
        cos angle(f_pm, Phi_pm) >= (cos(theta_a) cos(theta_b) - sin(theta_a) sin(theta_b)) / sqrt(1 + delta_ub^2)
      (even stronger: for sym == -1, denominator is sqrt(1 - delta^2) <= 1 so denom_hi = 1!).
      Hence sin angle(f_pm, Phi_pm) <= sqrt(1 - c_lo^2) <= sin_a + sin_b + delta_ub!
      Returns (tight_sin_ub, vt5_linear_ub) after certifying BOTH hypotheses & tight <= linear!
    """
    if not (ZERO <= sin_a and ZERO <= sin_b and sin_a + sin_b < ONE and ZERO <= delta_ub < ONE):
        raise AssertionError("Lemma A.1 hypothesis violation")
    ca_lo = sqrt_interval(ONE - sin_a * sin_a, 18)[0]
    cb_lo = sqrt_interval(ONE - sin_b * sin_b, 18)[0]
    num_lo = ca_lo * cb_lo - sin_a * sin_b
    if num_lo <= ZERO:
        raise AssertionError("Lemma A.1: cos(theta_a + theta_b) <= 0")
    den_hi = ONE if sym == -1 else sqrt_interval(ONE + delta_ub * delta_ub, 18)[1]
    c_lo = qdiv(num_lo, den_hi)
    sin_tight = sqrt_interval(ONE - c_lo * c_lo, 18)[1]
    sin_linear = sin_a + sin_b + delta_ub
    if sin_tight > sin_linear + Fraction(1, TEN_12):
        raise AssertionError("Lemma A.1 internal consistency check failed")
    return sin_tight, sin_linear


def verify_appendix_vt5_thm2b(app: dict, m0: dict):
    t0 = time.perf_counter_ns()
    anc = m0["anchors"]
    c2_lo = m0["c2_iv"][0]
    inv_spi = (qinv(m0["spi_iv"][1]), qinv(m0["spi_iv"][0]))
    inv_pi = (qinv(m0["pi_iv"][1]), qinv(m0["pi_iv"][0]))

    bf_cert = app["bazley_fox_lifts"]
    e_l0_lb = [c2_lo * anc[k] for k in ("a1", "a2", "a3", "a4", "a5")]
    e_l1_lb = [c2_lo * anc[k] for k in ("e1_l1", "e2_l1", "e3_l1")]
    e_l2_lb = [c2_lo * anc[k] for k in ("e1_l2", "e2_l2")]
    e_l3_lb = [c2_lo * anc["e1_l3"]]
    e_l4_lb = [c2_lo * anc["e1_l4"]]

    m1d_l0 = verify_vt5_1d_radial(bf_cert["v1d_l0"], e_l0_lb, m0)
    m1d_l1 = verify_vt5_1d_radial(bf_cert["v1d_l1"], e_l1_lb, m0)
    m1d_l2 = verify_vt5_1d_radial(bf_cert["v1d_l2"], e_l2_lb, m0)

    Q_by_l = {
        0: m1d_l0["Q_rho"], 1: m1d_l1["Q_rho"], 2: m1d_l2["Q_rho"],
        3: build_laguerre_rho_table(14, 3), 4: build_laguerre_rho_table(16, 4),
        5: build_laguerre_rho_table(12, 5), 6: build_laguerre_rho_table(14, 6),
        7: build_laguerre_rho_table(12, 7),
    }

    def exact_V_ips(u_list, f_specs):
        r = len(u_list)
        K = len(f_specs)
        Bu_list = [su2_d2_apply_H(u, ONE, c_kin=HALF, c_pot=ONE) for u in u_list]
        XYu_list = []
        Ru_x, Ru_y = [], []
        for u in u_list:
            xy = {}
            rx, ry = {}, {}
            for (n1, n2, l), cv in u.items():
                if cv == ZERO:
                    continue
                for m1, c1 in ((n1 + 1, Fraction(-(n1 + 1), 1)), (n1, Fraction(4 * n1 + 2 * l + 3, 2)),
                               (n1 - 1, Fraction(-(2 * n1 + 2 * l + 1), 2))):
                    if m1 >= 0:
                        xy[(m1, n2, l)] = xy.get((m1, n2, l), ZERO) + cv * c1
                for m2, c2 in ((n2 + 1, Fraction(-(n2 + 1), 1)), (n2, Fraction(4 * n2 + 2 * l + 3, 2)),
                               (n2 - 1, Fraction(-(2 * n2 + 2 * l + 1), 2))):
                    if m2 >= 0:
                        xy[(n1, m2, l)] = xy.get((n1, m2, l), ZERO) + cv * c2
                Ql = Q_by_l[l]
                Ml = len(Ql)
                for k1 in range(Ml):
                    q1 = Ql[k1][n1]
                    if q1 != ZERO:
                        rx[(k1, n2, l)] = rx.get((k1, n2, l), ZERO) + q1 * cv
                for k2 in range(Ml):
                    q2 = Ql[k2][n2]
                    if q2 != ZERO:
                        ry[(n1, k2, l)] = ry.get((n1, k2, l), ZERO) + q2 * cv
            XYu_list.append(xy)
            Ru_x.append(rx)
            Ru_y.append(ry)

        G_iv = [[(ZERO, ZERO)] * r for _ in range(r)]
        Muu_iv = [[(ZERO, ZERO)] * r for _ in range(r)]
        for a in range(r):
            ua, Bua, rxa, rya = u_list[a], Bu_list[a], Ru_x[a], Ru_y[a]
            for b in range(a, r):
                ub, Bub, rxb, ryb = u_list[b], Bu_list[b], Ru_x[b], Ru_y[b]
                uBu = sum(su2_d2_weight(*s) * cv * Bub.get(s, ZERO) for s, cv in ua.items())
                uCu_q = ZERO
                for (n1, n2, l), cv in ua.items():
                    ang = Fraction(2, 2 * l + 1)
                    uCu_q += ang * cv * (g_rad(n2, l) * rxb.get((n1, n2, l), ZERO) + g_rad(n1, l) * ryb.get((n1, n2, l), ZERO))
                G_iv[a][b] = G_iv[b][a] = iv_compact(iv_sub((uBu, uBu), iv_scale(uCu_q, inv_spi)), TEN_24)

                BuBu = sum(su2_d2_weight(*s) * cv * Bub.get(s, ZERO) for s, cv in Bua.items())
                BuCu_q = ZERO
                for (n1, n2, l), cv in Bua.items():
                    ang = Fraction(2, 2 * l + 1)
                    BuCu_q += ang * cv * (g_rad(n2, l) * rxb.get((n1, n2, l), ZERO) + g_rad(n1, l) * ryb.get((n1, n2, l), ZERO))
                CuBu_q = ZERO
                for (n1, n2, l), cv in Bub.items():
                    ang = Fraction(2, 2 * l + 1)
                    CuBu_q += ang * cv * (g_rad(n2, l) * rxa.get((n1, n2, l), ZERO) + g_rad(n1, l) * rya.get((n1, n2, l), ZERO))
                u_rs_u = sum(su2_d2_weight(*s) * cv * XYu_list[b].get(s, ZERO) for s, cv in ua.items())
                u_xy_q = ZERO
                for key, vx in rxa.items():
                    vy = ryb.get(key, ZERO)
                    if vy != ZERO:
                        u_xy_q += Fraction(2, 2 * key[2] + 1) * vx * vy
                v2_ab = iv_add(
                    iv_sub((BuBu + u_rs_u, BuBu + u_rs_u), iv_scale(BuCu_q + CuBu_q, inv_spi)),
                    iv_scale(TWO * u_xy_q, inv_pi),
                )
                Muu_iv[a][b] = Muu_iv[b][a] = iv_compact(v2_ab, TEN_24)

        nf_list = []
        Mff_raw = [[ZERO] * K for _ in range(K)]
        Mfu_raw_iv = [[(ZERO, ZERO)] * r for _ in range(K)]
        for k_i, (lf, va, vb, sym_f) in enumerate(f_specs):
            M1 = len(va)
            ang = Fraction(2, 2 * lf + 1)
            same = (va is vb)
            for k_j in range(k_i, K):
                lf2, vc, vd, sym_f2 = f_specs[k_j]
                if lf2 != lf:
                    continue
                same2 = (vc is vd)

                def ov1(x, y):
                    return sum(g_rad(n, lf) * x[n] * y[n] for n in range(min(len(x), len(y))))

                if same and same2:
                    o = ov1(va, vc)
                    val = ang * o * o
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

            for a in range(r):
                fBu = ZERO
                for (n1, n2, l), bv in Bu_list[a].items():
                    if l != lf or n1 >= M1 or n2 >= M1:
                        continue
                    f_val = (va[n1] * va[n2]) if same else (va[n1] * vb[n2] + Fraction(sym_f, 1) * vb[n1] * va[n2])
                    if f_val != ZERO:
                        fBu += su2_d2_weight(n1, n2, lf) * f_val * bv
                fCu_q = ZERO
                rxa, rya = Ru_x[a], Ru_y[a]
                for n1 in range(M1):
                    for n2 in range(M1):
                        f_val = (va[n1] * va[n2]) if same else (va[n1] * vb[n2] + Fraction(sym_f, 1) * vb[n1] * va[n2])
                        if f_val != ZERO:
                            t = g_rad(n2, lf) * rxa.get((n1, n2, lf), ZERO) + g_rad(n1, lf) * rya.get((n1, n2, lf), ZERO)
                            if t != ZERO:
                                fCu_q += ang * f_val * t
                Mfu_raw_iv[k_i][a] = iv_compact(iv_sub((fBu, fBu), iv_scale(fCu_q, inv_spi)), TEN_24)
        return G_iv, Muu_iv, Mff_raw, nf_list, Mfu_raw_iv

    # 1) Odd-l lifts (-,+) and (-,-) with EXPLICIT Lemma A.1!
    lam_top_odd = min(e_l1_lb[0] + e_l1_lb[2], TWO * e_l1_lb[1], TWO * e_l3_lb[0])
    lam1_odd = e_l1_lb[0] + e_l1_lb[1]
    d1_odd = lam_top_odd - lam1_odd
    v1_0, v1_1 = m1d_l1["vecs"][0], m1d_l1["vecs"][1]
    ov_1 = sum(m1d_l1["gw"][n] * v1_0[n] * v1_1[n] for n in range(m1d_l1["M"]))
    n10_n11_lo = sqrt_interval(m1d_l1["norms"][0] * m1d_l1["norms"][1], 18)[0]
    delta_odd = qdiv(abs(ov_1), n10_n11_lo)
    sin_mp_tight, sin_mp_lin = lemma_A1_sin_bound(m1d_l1["sins_ub"][0], m1d_l1["sins_ub"][1], delta_odd, +1)
    sin_mm_tight, sin_mm_lin = lemma_A1_sin_bound(m1d_l1["sins_ub"][0], m1d_l1["sins_ub"][1], delta_odd, -1)

    res_lifts = {}
    for key_name, sym_s, sin_use in (("lift_mp", +1, sin_mp_tight), ("lift_mm", -1, sin_mm_tight)):
        lc = bf_cert[key_name]
        gamma_t = F(lc["gamma_target"])
        eta_val = d1_odd * sin_use
        c_val = lam_top_odd - eta_val - gamma_t
        if c_val <= ZERO:
            raise AssertionError(f"VT-5 Appendix {key_name}: c_val <= 0")
        u_vec = expand_su2_d2_vec(lc["u_vec"], c_par=1, sym=sym_s)
        G_iv, Muu_iv, _, nf_list, Mfu_iv = exact_V_ips([u_vec], [(1, v1_0, v1_1, sym_s)])
        g_iv, v2_iv = G_iv[0][0], Muu_iv[0][0]
        alp_sq_iv = iv_scale(qinv(nf_list[0]), iv_mul(Mfu_iv[0][0], Mfu_iv[0][0]))
        det_iv = iv_add(
            iv_add(iv_scale(c_val * c_val - c_val * d1_odd, g_iv), iv_scale(c_val - d1_odd, v2_iv)),
            iv_scale(d1_odd, alp_sq_iv),
        )
        if det_iv[0] <= ZERO:
            raise AssertionError(f"VT-5 Appendix {key_name}: 2x2 det FAILED")
        res_lifts[key_name] = {"gamma": gamma_t, "eta_tight": eta_val, "det_lo": det_iv[0]}

    # 2) (+,+) K=7, r=10 LDL^T lift with EXPLICIT Lemma A.1!
    lc_pp = bf_cert["lift_pp"]
    lam_top_pp = min(e_l2_lb[0] + e_l2_lb[1], e_l0_lb[0] + e_l0_lb[4], TWO * e_l0_lb[2], TWO * e_l4_lb[0])
    lams_pp_lb, f_specs_1d, dk_tight, dk_lin = [], [], [], []
    s2_hi = m0["s2_iv"][1]
    for lf, ma, mb in lc_pp["f_specs"]:
        lf, ma, mb = int(lf), int(ma), int(mb)
        m1d = m1d_l0 if lf == 0 else m1d_l2
        el = e_l0_lb if lf == 0 else e_l2_lb
        lams_pp_lb.append(el[ma] + el[mb])
        va, vb = m1d["vecs"][ma], m1d["vecs"][mb]
        if ma == mb:
            f_specs_1d.append((lf, va, va, +1))
            err = s2_hi * m1d["sins_ub"][ma]
            dk_tight.append(err)
            dk_lin.append(err)
        else:
            f_specs_1d.append((lf, va, vb, +1))
            ov = sum(m1d["gw"][n] * va[n] * vb[n] for n in range(m1d["M"]))
            nab_lo = sqrt_interval(m1d["norms"][ma] * m1d["norms"][mb], 18)[0]
            st, sl = lemma_A1_sin_bound(m1d["sins_ub"][ma], m1d["sins_ub"][mb], qdiv(abs(ov), nab_lo), +1)
            dk_tight.append(st)
            dk_lin.append(sl)
    ds_pp = [lam_top_pp - lm for lm in lams_pp_lb]
    eta_pp_tight = sum(d * e for d, e in zip(ds_pp, dk_tight))
    eta_pp_lin = sum(d * e for d, e in zip(ds_pp, dk_lin))
    gamma_pp = F(lc_pp["gamma_target"])
    c_pp = lam_top_pp - eta_pp_tight - gamma_pp
    if c_pp <= ZERO:
        raise AssertionError("VT-5 Appendix (+,+): c_pp <= 0")

    U_vecs = [expand_su2_d2_vec(u_ent, c_par=0, sym=+1) for u_ent in lc_pp["U_vecs"]]
    G_iv, Muu_iv, Mff_raw, nf_list, Mfu_iv = exact_V_ips(U_vecs, f_specs_1d)
    r_pp, K_pp = len(U_vecs), len(f_specs_1d)
    G_mid = [[ZERO] * r_pp for _ in range(r_pp)]
    for i in range(r_pp):
        for j in range(i, r_pp):
            G_mid[i][j] = G_mid[j][i] = floor_rat((G_iv[i][j][0] + G_iv[i][j][1]) * HALF, TEN_18)
    eps_G = ZERO
    for i in range(r_pp):
        re = sum(max(abs(G_iv[i][j][0] - G_mid[i][j]), abs(G_iv[i][j][1] - G_mid[i][j])) for j in range(r_pp))
        if re > eps_G:
            eps_G = re
    if not exact_ldlt_pd(G_mid, eps_G):
        raise AssertionError("VT-5 Appendix (+,+): G not PD")
    G_hi = [[G_mid[i][j] + (eps_G if i == j else ZERO) for j in range(r_pp)] for i in range(r_pp)]
    Y_lb = fp_mat_inv_approx(G_hi)

    Ntot = K_pp + r_pp
    M_iv = [[(ZERO, ZERO)] * Ntot for _ in range(Ntot)]
    for i in range(K_pp):
        for j in range(K_pp):
            M_iv[i][j] = (Mff_raw[i][j], Mff_raw[i][j])
        for j in range(r_pp):
            M_iv[i][K_pp + j] = M_iv[K_pp + j][i] = Mfu_iv[i][j]
    for i in range(r_pp):
        for j in range(r_pp):
            M_iv[K_pp + i][K_pp + j] = Muu_iv[i][j]
    if not verify_interval_matrix_pd(M_iv):
        raise AssertionError("VT-5 Appendix (+,+): M_gram not PD")

    tau_pp = F(lc_pp["tau"])
    xi0_in = [F(s) for s in lc_pp["xi0"]]
    xi_raw = [qdiv(xi0_in[i], sqrt_interval(nf_list[i], 12)[0]) for i in range(K_pp)] + xi0_in[K_pp:]
    D_sh = [[ZERO] * Ntot for _ in range(Ntot)]
    for i in range(K_pp):
        D_sh[i][i] = qdiv(-ds_pp[i], nf_list[i])
    for i in range(r_pp):
        for j in range(r_pp):
            D_sh[K_pp + i][K_pp + j] = Y_lb[i][j]
    for i in range(Ntot):
        for j in range(Ntot):
            D_sh[i][j] += tau_pp * xi_raw[i] * xi_raw[j]

    MD_iv = [[(ZERO, ZERO)] * Ntot for _ in range(Ntot)]
    for i in range(Ntot):
        for j in range(Ntot):
            acc = (ZERO, ZERO)
            for k in range(Ntot):
                if D_sh[k][j] != ZERO:
                    acc = iv_add(acc, iv_scale(D_sh[k][j], M_iv[i][k]))
            MD_iv[i][j] = iv_compact(acc, TEN_24)
    Q_iv = [[(ZERO, ZERO)] * Ntot for _ in range(Ntot)]
    for i in range(Ntot):
        for j in range(i, Ntot):
            acc = iv_scale(c_pp, M_iv[i][j])
            for k in range(Ntot):
                acc = iv_add(acc, iv_mul(MD_iv[i][k], M_iv[k][j]))
            Q_iv[i][j] = Q_iv[j][i] = iv_compact(acc, TEN_22)
    if not verify_interval_matrix_pd(Q_iv):
        raise AssertionError(f"VT-5 Appendix (+,+) K=7 LDL^T FAILED at gamma={gamma_pp}")
    res_lifts["lift_pp"] = {"gamma": gamma_pp, "eta_tight": eta_pp_tight, "eta_lin": eta_pp_lin}

    # 3) Verify SU(2) D=2 (+,+) E0 and (-,+) E1 enclosures directly -> 5-digit gap!
    def su2_d2_moments(v_d, al):
        Hv = su2_d2_apply_H(v_d, al)
        n0 = sum(su2_d2_weight(*s) * cv * cv for s, cv in v_d.items())
        n1 = sum(su2_d2_weight(*s) * cv * Hv.get(s, ZERO) for s, cv in v_d.items())
        n2 = sum(su2_d2_weight(*s) * cv * cv for s, cv in Hv.items())
        return n0, n1, n2

    enc = {}
    rho_caps = {"pp": c2_lo * (anc["a1"] + anc["a2"]), "mp": res_lifts["lift_mp"]["gamma"]}
    for key in ("pp", "mp"):
        sc = app["sectors"][key]
        c_par, sym = int(sc["c_par"]), int(sc["sym"])
        al, rho = F(sc["alpha"]), F(sc["rho"])
        if rho > rho_caps[key]:
            raise AssertionError(f"VT-5 Appendix {key}: rho > certified cap")
        vr = expand_su2_d2_vec(sc["ritz_vec"], c_par, sym)
        n0r, n1r, _ = su2_d2_moments(vr, al)
        ub = qdiv(n1r, n0r)
        vl = expand_su2_d2_vec(sc["lehm_vec"], c_par, sym)
        n0l, n1l, n2l = su2_d2_moments(vl, al)
        lb = qdiv(rho * n1l - n2l, rho * n0l - n1l)
        enc[key] = {"lb": lb, "ub": ub}

    if not (res_lifts["lift_pp"]["gamma"] > enc["mp"]["ub"] and res_lifts["lift_mm"]["gamma"] > enc["mp"]["ub"]):
        raise AssertionError("VT-5 Appendix Thm 2B ordering check failed")
    gap_lb = enc["mp"]["lb"] - enc["pp"]["ub"]
    gap_ub = enc["mp"]["ub"] - enc["pp"]["lb"]
    dt_ms = (time.perf_counter_ns() - t0) // 1000000
    return {"lifts": res_lifts, "enc": enc, "gap_lb": gap_lb, "gap_ub": gap_ub, "ms": dt_ms}


# ==============================================================================
# ADVERSARIAL MUTATION SUITE (10 DEEP MATHEMATICAL MUTATIONS -> 100% REJECTED!)
# ==============================================================================
def run_adversarial_suite(cert: dict, m0_clean: dict):
    results = []

    def expect_reject(mut_id, fn):
        try:
            fn()
        except AssertionError as exc:
            results.append((mut_id, "REJECTED", str(exc)))
            return
        raise AssertionError(f"ADVERSARIAL MUTATION {mut_id} WAS NOT REJECTED!")

    def m01():
        c = copy.deepcopy(cert["module0_sturm"]["sturm_anchors"]["e1_l5h"])
        c["E_lb"] = "465825/100000"
        c["segments"][-1]["b"] = "465825/100000"
        verify_sturm_anchor(c)
    expect_reject("M01_STURM_SU3_8D_INFLATE", m01)

    def m02():
        c = copy.deepcopy(cert["module0_sturm"]["sturm_anchors"]["a2"])
        c["E_lb"] = "408810/100000"
        c["segments"][-1]["b"] = "408810/100000"
        verify_sturm_anchor(c)
    expect_reject("M02_STURM_A2_INFLATE", m02)

    def m03():
        c = copy.deepcopy(cert["target1_su2_d3"])
        c["bf_lifts"]["lift_A1p"]["gamma_target"] = "996/100"
        verify_su2_d3_bf_lifts(c, m0_clean)
    expect_reject("M03_SU2_D3_A1P_BF_INFLATE", m03)

    def m04():
        c = copy.deepcopy(cert["target1_su2_d3"])
        c["bf_lifts"]["lift_Ep"]["gamma_target"] = "982/100"
        verify_su2_d3_bf_lifts(c, m0_clean)
    expect_reject("M04_SU2_D3_EP_BF_INFLATE", m04)

    def m05():
        c = copy.deepcopy(cert["target1_su2_d3"])
        c["sector_0pp"]["e1_ub_target"] = "1277000/100000"
        verify_target1_su2_d3(c, m0_clean)
    expect_reject("M05_SU2_D3_0PP_E1_UB_CHEAT", m05)

    def m06():
        c = copy.deepcopy(cert["target1_su2_d3"])
        c["sector_0pp"]["rho_bf"] = "995/100"
        verify_target1_su2_d3(c, m0_clean)
    expect_reject("M06_SU2_D3_RHO_CHEAT", m06)

    def m07():
        c = copy.deepcopy(cert["target2_su3_d2"])
        c["h_weyl_1mode"]["rho1"] = "74500/10000"
        verify_su3_h_weyl(c["h_weyl_1mode"], m0_clean)
    expect_reject("M07_SU3_D2_WEYL_RHO1_CHEAT", m07)

    def m08():
        c = copy.deepcopy(cert["target2_su3_d2"]["fierz_ritz_ub"])
        c["invariants"].append("X_odd")
        c["coeffs"].append("1/10")
        verify_su3_fierz_ub(c)
    expect_reject("M08_SU3_D2_FIERZ_INV_TAMPER", m08)

    def m09():
        c = copy.deepcopy(cert["appendix_vt5_thm2b_fix"])
        c["bazley_fox_lifts"]["lift_pp"]["gamma_target"] = "137/20"
        verify_appendix_vt5_thm2b(c, m0_clean)
    expect_reject("M09_VT5_APP_PP_LDLT_INFLATE", m09)

    def m10():
        c = copy.deepcopy(cert["appendix_vt5_thm2b_fix"])
        c["bazley_fox_lifts"]["lift_mp"]["gamma_target"] = "15/2"
        verify_appendix_vt5_thm2b(c, m0_clean)
    expect_reject("M10_VT5_APP_MP_BF_INFLATE", m10)

    return results


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def main():
    t_all = time.perf_counter_ns()
    run_self_ast_audit()
    print("[PASS] Self-AST Zero-Float Audit: 0 float lits, 0 float refs, 0 `/`, 0 `**`, pure stdlib integer math only")

    with open(CERT_PATH, "r", encoding="utf-8") as fh:
        cert = json.load(fh)
    audit_json_no_floats(cert)
    print(f"[PASS] JSON Zero-Float Audit: 0 float values across {os.path.getsize(CERT_PATH):,} bytes")

    m0 = verify_module0(cert["module0_sturm"])
    print(f"[PASS] Module 0 ({m0['ms']} ms): 17/17 Sturm-Taylor-Frobenius anchors verified (12 3D + 5 8D SU(3) radial)")

    r1 = verify_target1_su2_d3(cert["target1_su2_d3"], m0)
    print(f"[PASS] Target 1 — SU(2) D=3 (9-Boson, 3+1D Reduced YM) ({r1['ms']} ms):")
    print(f"       E0(0++) [elem rho] : [{dec_floor(r1['E0_lb_elem'], 8)}, {dec_ceil(r1['E0_ub'], 8)}] (width {dec_ceil(r1['E0_ub']-r1['E0_lb_elem'], 8)})")
    print(f"       E0(0++) [BF   rho] : [{dec_floor(r1['E0_lb_bf'], 8)}, {dec_ceil(r1['E0_ub'], 8)}] (width {dec_ceil(r1['E0_ub']-r1['E0_lb_bf'], 8)})")
    print(f"       E0(0++) [Luscher]  : [{dec_floor(r1['E0_lb_bf']*HALF, 8)}, {dec_ceil(r1['E0_ub']*HALF, 8)}] (published: 4.1167)")
    print(f"       BF Lifts           : E1(0++) >= {dec_floor(r1['E1_0pp_lb'], 4)} (eta={dec_ceil(r1['bf']['lift_A1p']['eta'], 5)}), "
          f"E0(2++) >= {dec_floor(r1['E0_2pp_lb'], 4)} (eta={dec_ceil(r1['bf']['lift_Ep']['eta'], 5)})")
    print(f"       E1(0++) enclosure  : [{dec_floor(r1['E1_0pp_lb'], 5)}, {dec_ceil(r1['E1_0pp_ub'], 5)}] (Luscher: [{dec_floor(r1['E1_0pp_lb']*HALF, 5)}, {dec_ceil(r1['E1_0pp_ub']*HALF, 5)}])")
    print(f"       E0(0-+) enclosure  : [{dec_floor(r1['E0_0mp_lb'], 5)}, {dec_ceil(r1['E0_0mp_ub'], 5)}] (Luscher: [{dec_floor(r1['E0_0mp_lb']*HALF, 5)}, {dec_ceil(r1['E0_0mp_ub']*HALF, 5)}])")
    print(f"       Mass Gaps (canon)  : Global_elem >= {dec_floor(r1['gap_global_elem'], 5)}, Global_lift >= {dec_floor(r1['gap_global_lift'], 5)}, "
          f"Delta_2++ >= {dec_floor(r1['gap_2pp_lb'], 5)}, Delta_0++ in [{dec_floor(r1['gap_0pp_lb'], 5)}, {dec_ceil(r1['gap_0pp_ub'], 5)}]")

    r2 = verify_target2_su3_d2(cert["target2_su3_d2"], m0)
    print(f"[PASS] Target 2 — SU(3) D=2 (16-Boson, Two-Matrix YM QM) ({r2['ms']} ms, Fierz cache={r2['cache_sz']}):")
    print(f"       Thm 2A 8D Iso LB   : E0 >= {dec_floor(r2['E0_lb_iso'], 6)}")
    print(f"       Thm 2B Weyl Wedge  : E0(h_Weyl) >= {dec_floor(r2['hw']['E0_w_lb'], 6)}, E1(h_Weyl) >= {dec_floor(r2['hw']['E1_w_lb'], 6)}")
    print(f"       Thm 2B+2C E0 Encl. : [{dec_floor(r2['E0_lb_weyl'], 6)}, {dec_ceil(r2['E0_ub'], 6)}] "
          f"(std 1/2 H: [{dec_floor(r2['E0_lb_weyl']*HALF, 6)}, {dec_ceil(r2['E0_ub']*HALF, 6)}])")
    print(f"       Thm 2B+2C (+,+) Gap: E1(+,+) >= {dec_floor(r2['E1_pp_lb'], 6)} => Delta(+,+) >= {dec_floor(r2['gap_pp_lb'], 6)} > 0!")

    rapp = verify_appendix_vt5_thm2b(cert["appendix_vt5_thm2b_fix"], m0)
    print(f"[PASS] Bonus Appendix — VT-5 Thm 2B Re-Certification w/ Explicit Lemma A.1 ({rapp['ms']} ms):")
    print(f"       SU(2) D=2 Lifts    : E1(+,+) >= {dec_floor(rapp['lifts']['lift_pp']['gamma'], 4)} "
          f"(eta_tight={dec_ceil(rapp['lifts']['lift_pp']['eta_tight'], 5)} <= eta_lin={dec_ceil(rapp['lifts']['lift_pp']['eta_lin'], 5)}), "
          f"E1(-,+) >= {dec_floor(rapp['lifts']['lift_mp']['gamma'], 4)}, E0(-,-) >= {dec_floor(rapp['lifts']['lift_mm']['gamma'], 4)}")
    print(f"       SU(2) D=2 Gap      : Delta_YM in [{dec_floor(rapp['gap_lb'], 7)}, {dec_ceil(rapp['gap_ub'], 7)}]")

    t_adv = time.perf_counter_ns()
    adv = run_adversarial_suite(cert, m0)
    adv_ms = (time.perf_counter_ns() - t_adv) // 1000000
    print(f"[PASS] Adversarial Suite ({adv_ms} ms): {len(adv)}/{len(adv)} deep mutations REJECTED:")
    for mid, st, msg in adv:
        print(f"       - {mid}: {st} ({msg})")

    tot_ms = (time.perf_counter_ns() - t_all) // 1000000
    print(f"\n[ALL PASS] VT-PHYS-2 Cold Zero-Float Verification Complete in {tot_ms} ms!")
    print(f"SHA-256 cert_vt_phys2_ym.json  : {sha256_file(CERT_PATH)}")
    print(f"SHA-256 verify_vt_phys2_ym.py  : {sha256_file(os.path.abspath(__file__))}")


if __name__ == "__main__":
    main()
