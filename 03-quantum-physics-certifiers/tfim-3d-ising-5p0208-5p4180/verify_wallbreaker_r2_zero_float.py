# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""
ZERO-FLOAT, PURE-STDLIB INDEPENDENT COLD VERIFIER FOR 3D TFIM C_33 CRITICAL WINDOW
(C_33 O_h, 2^33 = 8,589,934,592 STATES — TWO-SIDED RIGOROUS CRITICAL-FIELD BOUNDS):
  - Self-contained 17-digit zero-float Franel-series + asymptotic I_3 upper bound:
        I_3 <= 0.643953733382001804
  - 3D C_33 (L_2^2 <= 4, 33 sites, O_h symmetry |G|=48, 2^33 = 8.59B states):
      * Lower bound certificate: h_c^{3D} >= 3138/625 = 5.0208
        (Theorem 1-Prime Amplitude-Split Exact V_up + Theorem 2-Prime Zero-Vacuum-Penalty M_k
         + Theorem 3 Adjoint Quadratic Cancellation + GKS + DLS)
      * Upper bound certificate (5-point lambda-integral): h_c^{3D} <= 2709/500 = 5.4180
        (5-Point Exact Convex Lambda-Integral Boundary Shift D_bdry(lambda) on 26/26 Vertex-Disjoint
         Boundary Stars + Theorem 1-Prime Split Exact V_up + Theorem 2-Prime M_k
         + Theorem 3 Adjoint Cancellation + Theorem 4 Zero-Tail Dual-Residual Bilinear Simon-Lieb)

  NEW CERTIFIED RIGOROUS TWO-SIDED 3D TFIM SANDWICH:
      h_c^{3D} in [3138/625, 2709/500] = [5.0208, 5.4180]   (QMC: 5.15813(6))

STRICT ZERO-FLOAT & HARDENING GUARANTEES:
  - 0 float literals, 0 float() calls, 0 '/' (ast.Div), 0 '**' (ast.Pow)
  - Pure Python stdlib only (no numpy, scipy, math, decimal, sympy, mpmath)
  - Strict JSON parse_float ban (rejects any floating-point literal in certificates)
  - Refuses python -O execution (__debug__ guard) + explicit require() checks
  - Explicit distinct-coordinates check, bijection/origin/edge/weight/d_disj symmetry checks,
    vertex-disjointness and nearest-neighbor L1=1 checks on disj_pairs, and exact k-star proofs
  - Built-in 12-mutation adversarial rejection suite with exact error-substring assertions
"""
import ast
import gc
import hashlib
import itertools
import json
import os
import sys
import time
from fractions import Fraction

if not __debug__:
    sys.stderr.write("REFUSED: verify_wallbreaker_r2_zero_float.py must NOT be executed with -O\n")
    sys.exit(1)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))

D10_8 = 100000000
D10_10 = 10000000000
D10_12 = 1000000000000
D10_18 = 1000000000000000000


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def forbid_json_float(s):
    raise ValueError("JSON float literal forbidden: " + str(s))


def pow_int(base, exp):
    require(isinstance(exp, int) and exp >= 0, "pow_int requires nonnegative int exp")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        e >>= 1
        if e > 0:
            b = b * b
    return res


def fact_int(n):
    require(isinstance(n, int) and n >= 0, "fact_int requires nonnegative int")
    res = 1
    for i in range(2, n + 1):
        res = res * i
    return res


def binom_int(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num = num * (n - k + i)
        den = den * i
    return num // den


def inv_frac(x):
    require(x != 0, "inv_frac division by zero")
    if x.numerator > 0:
        return Fraction(x.denominator, x.numerator)
    return Fraction(-x.denominator, -x.numerator)


def fmt_frac(f, digits=7):
    scale = pow_int(10, digits)
    neg = f < 0
    af = -f if neg else f
    val = (af.numerator * scale + (af.denominator >> 1)) // af.denominator
    ip = val // scale
    fp = val % scale
    s_fp = str(fp).zfill(digits)
    return ("-" if neg else "") + str(ip) + "." + s_fp


def isqrt_ceil(n):
    require(isinstance(n, int) and n >= 0, "isqrt_ceil requires nonnegative int")
    if n == 0:
        return 0
    r = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        r2 = (r + n // r) >> 1
        if r2 >= r:
            break
        r = r2
    while r * r < n:
        r += 1
    return r


def isqrt_floor(n):
    require(isinstance(n, int) and n >= 0, "isqrt_floor requires nonnegative int")
    if n == 0:
        return 0
    r = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        r2 = (r + n // r) >> 1
        if r2 >= r:
            break
        r = r2
    while (r + 1) * (r + 1) <= n:
        r += 1
    while r * r > n:
        r -= 1
    return r


def frac_sqrt_ub(x, prec_den=D10_12):
    require(x >= 0, "frac_sqrt_ub requires x >= 0")
    if x == 0:
        return Fraction(0, 1)
    num = x.numerator * prec_den * prec_den
    den = x.denominator
    q = (num + den - 1) // den
    p = isqrt_ceil(q)
    res = Fraction(p, prec_den)
    require(res * res >= x, "sqrt_ub self-check failed")
    return res


def frac_sqrt_lb(x, prec_den=D10_12):
    require(x >= 0, "frac_sqrt_lb requires x >= 0")
    if x == 0:
        return Fraction(0, 1)
    num = x.numerator * prec_den * prec_den
    den = x.denominator
    q = num // den
    p = isqrt_floor(q)
    res = Fraction(p, prec_den)
    require(res * res <= x, "sqrt_lb self-check failed")
    return res


def round_up_frac(x, den=D10_10):
    p = (x.numerator * den + x.denominator - 1) // x.denominator
    res = Fraction(p, den)
    require(res >= x, "round_up_frac failed")
    return res


def round_down_frac(x, den=D10_8):
    p = (x.numerator * den) // x.denominator
    res = Fraction(p, den)
    require(res <= x, "round_down_frac failed")
    return res


# =============================================================================
# PART 1: SELF-CONTAINED 17-DIGIT ZERO-FLOAT I_3 CERTIFIER (FRANEL + ASYMPTOTIC)
# =============================================================================
def certify_I3_17digit():
    SQRT_T = 5
    T = 25
    NASY = 8
    NMAX = 760

    def atan_inv(k, terms):
        s = Fraction(0, 1)
        kp = k
        k2 = k * k
        for j in range(terms):
            term = Fraction(1, (2 * j + 1) * kp)
            if j & 1:
                s -= term
            else:
                s += term
            kp = kp * k2
        nxt = Fraction(1, (2 * terms + 1) * kp)
        # Alternating Leibniz tail: after even `terms`, next term (+nxt) is positive -> s < atan(1/k) < s + nxt;
        # after odd `terms`, next term (-nxt) is negative -> s - nxt < atan(1/k) < s.
        if (terms & 1) == 0:
            return s, s + nxt
        return s - nxt, s

    a5 = atan_inv(5, 40)
    a239 = atan_inv(239, 20)
    pi_lo = Fraction(16, 1) * a5[0] - Fraction(4, 1) * a239[1]
    pi_hi = Fraction(16, 1) * a5[1] - Fraction(4, 1) * a239[0]
    require(pi_lo < pi_hi and pi_hi - pi_lo < Fraction(1, pow_int(10, 40)), "pi bracket failed")
    # Independent odd-term Machin nesting gate + 39-digit and 60-digit exact pi inclusion gates:
    a5_odd = atan_inv(5, 41)
    a239_odd = atan_inv(239, 21)
    pi_lo_odd = Fraction(16, 1) * a5_odd[0] - Fraction(4, 1) * a239_odd[1]
    pi_hi_odd = Fraction(16, 1) * a5_odd[1] - Fraction(4, 1) * a239_odd[0]
    pi_ref39_lo = Fraction(3141592653589793238462643383279502884197, pow_int(10, 39))
    pi_ref39_hi = Fraction(3141592653589793238462643383279502884198, pow_int(10, 39))
    pi_ref60_lo = Fraction(3141592653589793238462643383279502884197169399375105820974944, pow_int(10, 60))
    pi_ref60_hi = Fraction(3141592653589793238462643383279502884197169399375105820974945, pow_int(10, 60))
    require(
        pi_ref39_lo < pi_lo < pi_lo_odd < pi_ref60_lo < pi_ref60_hi < pi_hi_odd < pi_hi < pi_ref39_hi,
        "pi Machin odd/even nesting and 60-digit inclusion gate failed",
    )

    e_lo = Fraction(0, 1)
    f_acc = 1
    for j in range(60):
        if j > 0:
            f_acc = f_acc * j
        e_lo += Fraction(1, f_acc)
    require(e_lo > Fraction(2718281828, 1000000000), "e lower bound failed")

    def franel3(m):
        s = 0
        cmk = 1
        c2k = 1
        for k in range(m + 1):
            s += cmk * cmk * c2k
            if k < m:
                cmk = (cmk * (m - k)) // (k + 1)
                c2k = (c2k * (2 * k + 1) * (2 * k + 2)) // ((k + 1) * (k + 1))
        return s

    def franel3_direct(m):
        facts = [fact_int(i) for i in range(m + 1)]
        fm = facts[m]
        s = 0
        for i in range(m + 1):
            for j in range(m + 1 - i):
                l = m - i - j
                q = fm // (facts[i] * facts[j] * facts[l])
                s += q * q
        return s

    for m in range(9):
        require(franel3(m) == franel3_direct(m), "franel3 identity check failed at m=" + str(m))

    half_n = NMAX >> 1
    S = [None] * (half_n + 1)
    c2m = 1
    p4 = 1
    for m in range(half_n + 1):
        S[m] = Fraction(c2m * franel3(m), p4)
        if m < half_n:
            c2m = (c2m * (2 * m + 1) * (2 * m + 2)) // ((m + 1) * (m + 1))
            p4 = p4 * 4

    neg3_pows = [1] * (NMAX + 1)
    for k in range(1, NMAX + 1):
        neg3_pows[k] = neg3_pows[k - 1] * (-3)

    tot = Fraction(0, 1)
    Tp = 1
    fact = 1
    binom_row = [1]
    for n in range(NMAX + 1):
        if n > 0:
            Tp = Tp * T
            fact = fact * n
            nxt_row = [1] * (n + 1)
            for j in range(1, n):
                nxt_row[j] = binom_row[j - 1] + binom_row[j]
            binom_row = nxt_row
        en = Fraction(0, 1)
        for m in range((n >> 1) + 1):
            en += S[m] * (binom_row[2 * m] * neg3_pows[n - 2 * m])
        tot += en * Fraction(2 * Tp, fact * (2 * n + 1))

    q_geo = 6 * T
    require(2 * q_geo <= NMAX + 1, "head series geometric ratio check failed")
    rem_head = Fraction(2 * SQRT_T * pow_int(q_geo, NMAX + 1), fact * (NMAX + 1))
    head_hi = Fraction(SQRT_T, 1) * tot + rem_head

    def psum_mul(a, b):
        out = {}
        for ea, ca in a.items():
            for eb, cb in b.items():
                key = ea + eb
                out[key] = out.get(key, Fraction(0, 1)) + ca * cb
        return out

    def psum_tail_int(p):
        s = Fraction(0, 1)
        for e, c in p.items():
            k = e - Fraction(1, 2)
            require(k > 0, "tail exponent must be positive")
            twice = Fraction(-2, 1) * k
            require(twice.denominator == 1, "half-integer exponent required")
            tw = twice.numerator
            if tw >= 0:
                tpow = Fraction(pow_int(SQRT_T, tw), 1)
            else:
                tpow = Fraction(1, pow_int(SQRT_T, -tw))
            s += c * tpow * inv_frac(k)
        return s

    beta = {}
    for n in range(NASY):
        cn = Fraction(binom_int(2 * n, n), pow_int(4, n))
        gam = Fraction(fact_int(2 * n), pow_int(4, n) * fact_int(n))
        beta[Fraction(2 * n + 1, 2)] = cn * gam * Fraction(1, pow_int(2, n))
    gN = Fraction(fact_int(2 * NASY), pow_int(4, NASY) * fact_int(NASY))
    rem_coef = Fraction(2, pow_int(2, NASY)) * gN
    up = dict(beta)
    k_rem = Fraction(2 * NASY + 1, 2)
    up[k_rem] = up.get(k_rem, Fraction(0, 1)) + rem_coef
    e_lo_T = Fraction(pow_int(e_lo.numerator, T), pow_int(e_lo.denominator, T))
    eT_inv_ub = inv_frac(e_lo_T)
    up[Fraction(2, 1)] = up.get(Fraction(2, 1), Fraction(0, 1)) + Fraction(3 * T * T, 1) * eT_inv_ub
    Pup3 = psum_mul(psum_mul(up, up), up)
    Qup = psum_tail_int(Pup3)

    prec_bits = 1 << 120
    inv_sqrt_pi_hi = inv_frac(frac_sqrt_lb(pi_lo, prec_bits))
    c_tail_hi = frac_sqrt_ub(Fraction(2, 1), prec_bits) * inv_frac(Fraction(4, 1) * pi_lo * pi_lo)
    I3_hi_exact = inv_sqrt_pi_hi * head_hi + c_tail_hi * Qup
    I3_ub = round_up_frac(I3_hi_exact, D10_18)
    require(I3_ub <= Fraction(643953733383, D10_12), "I3_ub exceeded 12-digit target")
    return I3_ub


# =============================================================================
# PART 2: HARDENED GEOMETRY, DISJOINT BOUNDARY STARS, BIJECTION & K_{2,3}-FREE
# =============================================================================
def verify_perm_bijection(pm, N, edge_set, site_w, d_disj, require_w_sym):
    require(isinstance(pm, list) and len(pm) == N, "permutation length mismatch")
    seen = set()
    for x in pm:
        require(isinstance(x, int) and 0 <= x < N, "permutation target out of range")
        require(x not in seen, "permutation is NOT a bijection (duplicate target)")
        seen.add(x)
    require(len(seen) == N, "permutation is NOT surjective")
    require(pm[0] == 0, "symmetry permutation does NOT fix origin site 0")
    mapped_edges = set()
    for (i, j) in edge_set:
        a = pm[i]
        b = pm[j]
        mapped_edges.add((a, b) if a < b else (b, a))
    require(mapped_edges == edge_set, "symmetry permutation does NOT preserve cluster edges")
    if require_w_sym:
        for i in range(N):
            require(site_w[pm[i]] == site_w[i], "symmetry permutation does NOT preserve boundary weights")
            if d_disj is not None:
                require(d_disj[pm[i]] == d_disj[i], "symmetry permutation does NOT preserve d_disj")


def build_geometry_and_tables(coords, d, disj_pairs=None, require_w_sym=True):
    require(isinstance(coords, list) and len(coords) > 0, "coords must be non-empty list")
    N = len(coords)
    coords_t = []
    for c in coords:
        require(isinstance(c, list) and len(c) == d and all(isinstance(v, int) for v in c), "invalid site coordinate")
        coords_t.append(tuple(c))
    idx = {}
    for i, ct in enumerate(coords_t):
        require(ct not in idx, "duplicate site coordinate detected: " + str(ct))
        idx[ct] = i
    require(len(idx) == N, "site coordinate count mismatch")
    require(coords_t[0] == (0,) * d, "site 0 must be origin")

    edges = []
    site_w = [0] * N
    for i, c in enumerate(coords_t):
        for ax in range(d):
            for delta in (-1, 1):
                nb = list(c)
                nb[ax] += delta
                nb = tuple(nb)
                if nb in idx:
                    j = idx[nb]
                    if i < j:
                        edges.append((i, j))
                else:
                    site_w[i] += 1
    edge_set = set(edges)

    d_disj = None
    if disj_pairs is not None:
        require(isinstance(disj_pairs, list) and len(disj_pairs) > 0, "disj_pairs must be non-empty list")
        d_disj = [0] * N
        seen_ext = set()
        for entry in disj_pairs:
            require(isinstance(entry, list) and len(entry) == 2, "invalid disj_pairs entry")
            u_idx, q_list = entry
            require(isinstance(u_idx, int) and 0 <= u_idx < N, "disj_pairs site index out of range")
            require(isinstance(q_list, list) and len(q_list) == d and all(isinstance(v, int) for v in q_list),
                    "invalid disj_pairs external coord")
            q_t = tuple(q_list)
            require(q_t not in idx, "disj_pairs external site lies inside cluster: " + str(q_t))
            l1 = sum(abs(coords_t[u_idx][k] - q_t[k]) for k in range(d))
            require(l1 == 1, "disj_pairs entry is NOT a nearest-neighbor boundary edge (L1=" + str(l1) + ")")
            require(q_t not in seen_ext, "disj_pairs external site shared by two stars (NOT vertex-disjoint): " + str(q_t))
            seen_ext.add(q_t)
            d_disj[u_idx] += 1

    perms = []
    for ap in itertools.permutations(range(d)):
        for signs in itertools.product((1, -1), repeat=d):
            ok = True
            p = []
            for i, c in enumerate(coords_t):
                nc = tuple(signs[k] * c[ap[k]] for k in range(d))
                if nc not in idx:
                    ok = False
                    break
                j = idx[nc]
                if require_w_sym:
                    if site_w[i] != site_w[j]:
                        ok = False
                        break
                    if d_disj is not None and d_disj[i] != d_disj[j]:
                        ok = False
                        break
                p.append(j)
            if ok and p not in perms:
                perms.append(p)

    id_perm = list(range(N))
    require(id_perm in perms, "identity permutation missing from symmetry group")
    for p in perms:
        verify_perm_bijection(p, N, edge_set, site_w, d_disj, require_w_sym)

    chunk_bits = 11
    n_chunks = (N + chunk_bits - 1) // chunk_bits
    mask = (1 << chunk_bits) - 1
    other_perms = [pm for pm in perms if pm != id_perm]
    if n_chunks == 3:
        c1 = min(chunk_bits, N)
        c2 = min(chunk_bits, max(0, N - c1))
        c3 = max(0, N - c1 - c2)
        m1 = (1 << c1) - 1
        m2 = (1 << c2) - 1
        pt1 = []
        pt2 = []
        pt3 = []
        for pm in other_perms:
            t1 = [0] * (1 << c1)
            for s in range(1 << c1):
                v = 0
                for b in range(c1):
                    if (s >> b) & 1:
                        v |= 1 << pm[b]
                t1[s] = v
            t2 = [0] * (1 << c2)
            for s in range(1 << c2):
                v = 0
                for b in range(c2):
                    if (s >> b) & 1:
                        v |= 1 << pm[c1 + b]
                t2[s] = v
            t3 = [0] * (1 << c3)
            for s in range(1 << c3):
                v = 0
                for b in range(c3):
                    if (s >> b) & 1:
                        v |= 1 << pm[c1 + c2 + b]
                t3[s] = v
            pt1.append(t1)
            pt2.append(t2)
            pt3.append(t3)
        tables = (3, c1, c1 + c2, m1, m2, list(zip(pt1, pt2, pt3)))
    else:
        pts = []
        for pm in other_perms:
            p_chunks = []
            for ch in range(n_chunks):
                base = ch * chunk_bits
                clen = min(chunk_bits, N - base)
                tbl = [0] * (1 << clen)
                for s in range(1 << clen):
                    v = 0
                    for b in range(clen):
                        if (s >> b) & 1:
                            v |= 1 << pm[base + b]
                    tbl[s] = v
                p_chunks.append(tbl)
            pts.append(p_chunks)
        tables = (n_chunks, chunk_bits, mask, pts)

    # Precompute upper-triangular adjacency bitmasks adj_hi[u] for fast exact downward-edge discovery
    adj_hi = [0] * N
    for (i, j) in edges:
        if i < j:
            adj_hi[i] |= 1 << j
        else:
            adj_hi[j] |= 1 << i

    return N, edges, site_w, d_disj, len(perms), tables, adj_hi


def verify_stars_5pt(stars_json, max_d_disj, h_num, h_den):
    """
    Exact zero-float verification of k-star boundary-shift lower bounds Delta_k^LB(lambda) > 0
    for lambda in {0, 1/4, 1/2, 3/4, 1} and all k in 1..=max_d_disj!
    Returns dict {k: [d0_int, d1_int, d2_int, d3_int, 0]} scaled by D10_8 (strictly <= Delta_k^LB(lam)).
    """
    require(isinstance(stars_json, list) and len(stars_json) >= max_d_disj, "missing star certificates")
    h_frac = Fraction(h_num, h_den)
    lam_fracs = [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)]
    deltas_sc = {}
    for entry in stars_json:
        k = entry["k"]
        u1 = entry["u1"]
        v_lams = entry["v_lams"]
        require(isinstance(k, int) and k >= 1, "invalid star k")
        dim = 1 << (k + 1)
        evens = [s for s in range(dim) if (s.bit_count() & 1) == 0]
        m = len(evens)
        idx = {}
        for pos, s in enumerate(evens):
            idx[s] = pos
        require(isinstance(u1, list) and len(u1) == m, "star u1 length mismatch for k=" + str(k))
        for val in u1:
            require(isinstance(val, int) and val > 0, "star u1 entries must be positive ints")
        # 1. Exact Rayleigh upper bound E_UB(k, 1) >= E_0(H_{star, k}(1))
        num1 = 0
        den1 = 0
        for i, s in enumerate(evens):
            ui = u1[i]
            diag_sc = -h_num * ((k + 1) - 2 * s.bit_count())
            off = 0
            for j in range(1, k + 1):
                off += u1[idx[s ^ 1 ^ (1 << j)]]
            num1 += ui * (diag_sc * ui - h_den * off)
            den1 += ui * ui
        e_ub1 = Fraction(num1, h_den * den1)

        # 2. Exact lam=0: E_0(H_{star, k}(0)) = -(k+1)*h
        d0 = -Fraction(k + 1, 1) * h_frac - e_ub1
        require(d0 > 0, "star Delta_k(0) lower bound is not positive for k=" + str(k))
        d0_int = (d0.numerator * D10_8) // d0.denominator
        require(d0_int > 0 and Fraction(d0_int, D10_8) <= d0, "star Delta_k(0) floor scaling failed")
        d_list = [d0_int]

        # 3. Exact CW lower bounds for lam in {1/4, 1/2, 3/4}
        require(isinstance(v_lams, list) and len(v_lams) == 3, "star v_lams length mismatch for k=" + str(k))
        for li in range(3):
            vl = v_lams[li]
            lam = lam_fracs[li]
            require(isinstance(vl, list) and len(vl) == m, "star v_lam length mismatch")
            for val in vl:
                require(isinstance(val, int) and val > 0, "star v_lam entries must be positive ints")
            e_lb = None
            for i, s in enumerate(evens):
                vi = vl[i]
                diag = -h_frac * Fraction((k + 1) - 2 * s.bit_count(), 1)
                off = 0
                for j in range(1, k + 1):
                    off += vl[idx[s ^ 1 ^ (1 << j)]]
                rq = diag - lam * Fraction(off, vi)
                if e_lb is None or rq < e_lb:
                    e_lb = rq
            dl = e_lb - e_ub1
            require(dl > 0, "star Delta_k(lam) lower bound is not positive for k=" + str(k) + " li=" + str(li))
            dl_int = (dl.numerator * D10_8) // dl.denominator
            require(dl_int > 0 and Fraction(dl_int, D10_8) <= dl, "star Delta_k(lam) floor scaling failed")
            d_list.append(dl_int)
        d_list.append(0)
        deltas_sc[k] = d_list

    for k in range(1, max_d_disj + 1):
        require(k in deltas_sc, "missing star cert for k=" + str(k))
    return deltas_sc


def d_down_z3(k, n_edges):
    best = 0
    for a in range(k + 1):
        b = k - a
        e_cap = min(6 * a, 6 * b, a * b, n_edges)
        for e in range(e_cap, best, -1):
            if b == 0:
                ok_b = (e == 0)
            else:
                q = e // b
                r = e % b
                f_be = (r * (q + 1) * q) // 2 + ((b - r) * q * (q - 1)) // 2
                ok_b = (f_be <= a * (a - 1))
            if not ok_b:
                continue
            if a == 0:
                ok_a = (e == 0)
            else:
                q = e // a
                r = e % a
                f_ae = (r * (q + 1) * q) // 2 + ((a - r) * q * (q - 1)) // 2
                ok_a = (f_ae <= b * (b - 1))
            if ok_a:
                best = e
                break
    return best


def max_tail_off_ratio(k, n_edges, N, beta_den):
    dd = d_down_z3(k, n_edges)
    r_prev = Fraction(beta_den, 1)
    r_next = Fraction(1, beta_den) if (k + 2) <= N else Fraction(0, 1)
    best = Fraction(0, 1)
    for xd in range(dd + 1):
        x0 = min(n_edges - xd, 6 * k - 2 * xd)
        if x0 < 0:
            continue
        xu = n_edges - xd - x0
        val = Fraction(xd, 1) * r_prev + Fraction(x0, 1) + Fraction(xu, 1) * r_next
        if val > best:
            best = val
    return best


def verify_and_index_active_orbits(reps, N, expected_parity, k_full, tables):
    n_orb = len(reps)
    require(n_orb > 0, "empty active orbit list")
    sizes = [0] * n_orb
    pops = [0] * n_orb
    s2o = {}
    shell_counts = [0] * (N + 1)
    prev_r = -1
    max_state = (1 << N) - 1

    if tables[0] == 3:
        _, c1, c12, m1, m2, pt_triples = tables
        s2o_upd = s2o.update
        d_fromkeys = dict.fromkeys
        for oid in range(n_orb):
            r = reps[oid]
            require(isinstance(r, int) and 0 <= r <= max_state, "orbit rep out of range")
            require(r > prev_r, "orbit reps must be strictly increasing")
            prev_r = r
            pc = r.bit_count()
            require((pc & 1) == expected_parity, "orbit rep parity mismatch")
            pops[oid] = pc
            s1 = r & m1
            s2 = (r >> c1) & m2
            s3 = r >> c12
            orb = {t1[s1] | t2[s2] | t3[s3] for t1, t2, t3 in pt_triples}
            orb.add(r)
            if min(orb) < r:
                raise ValueError("orbit rep is not canonical minimum at oid " + str(oid))
            sz = len(orb)
            sizes[oid] = sz
            shell_counts[pc] += sz
            s2o_upd(d_fromkeys(orb, oid))
    else:
        n_chunks, cb, mask, pts = tables
        for oid in range(n_orb):
            r = reps[oid]
            require(isinstance(r, int) and 0 <= r <= max_state, "orbit rep out of range")
            require(r > prev_r, "orbit reps must be strictly increasing")
            prev_r = r
            pc = r.bit_count()
            require((pc & 1) == expected_parity, "orbit rep parity mismatch")
            pops[oid] = pc
            chunks = [(r >> (ch * cb)) & mask for ch in range(n_chunks)]
            orb = {r}
            for p_ch in pts:
                t = 0
                for ch in range(n_chunks):
                    t |= p_ch[ch][chunks[ch]]
                if t < r:
                    raise ValueError("orbit rep is not canonical minimum at oid " + str(oid))
                orb.add(t)
            sz = len(orb)
            sizes[oid] = sz
            shell_counts[pc] += sz
            for t in orb:
                s2o[t] = oid

    for k in range(expected_parity, k_full + 1, 2):
        expected_cnt = binom_int(N, k)
        require(shell_counts[k] == expected_cnt,
                "combinatorial shell completeness failed at k=" + str(k) + ": got " + str(shell_counts[k]) + " != " + str(expected_cnt))
    return sizes, pops, s2o


def verify_geometric_tail_cw_reusing_s2o(
    reps, q, q_tail, N, edge_masks, h_num, h_den, min_pop, max_pop, beta_den,
    active_reps, active_sz, active_s2o
):
    require(isinstance(beta_den, int) and beta_den >= 1, "beta_den must be positive int")
    require(len(reps) == len(q) and len(reps) > 0, "CW witness length mismatch")
    require(isinstance(q_tail, int) and q_tail > 0, "q_tail must be positive int")
    for val in q:
        require(isinstance(val, int) and val > 0, "CW witness entries must be positive ints")

    n_q = len(reps)
    n_edges = len(edge_masks)
    par = min_pop & 1
    prev_r = -1
    max_q_bdry = 0
    shell_counts = [0] * (N + 1)
    a2q = {}
    pops = [0] * n_q

    for i in range(n_q):
        r = reps[i]
        require(isinstance(r, int) and r > prev_r, "CW reps must be strictly increasing")
        prev_r = r
        pc = r.bit_count()
        require((pc & 1) == par and min_pop <= pc <= max_pop, "CW rep popcount out of range")
        pops[i] = pc
        if pc == max_pop and q[i] > max_q_bdry:
            max_q_bdry = q[i]
        a_oid = active_s2o.get(r, -1)
        require(a_oid >= 0 and active_reps[a_oid] == r, "CW rep not a canonical active orbit rep at " + str(i))
        a2q[a_oid] = i
        shell_counts[pc] += active_sz[a_oid]

    for k in range(min_pop, max_pop + 1, 2):
        expected_cnt = binom_int(N, k)
        require(shell_counts[k] == expected_cnt,
                "CW shell completeness failed at k=" + str(k) + ": got " + str(shell_counts[k]) + " != " + str(expected_cnt))
    require(beta_den * q_tail >= max_q_bdry, "geometric CW tail monotonicity violated: beta_den * q_tail < max_q_bdry")

    h_frac = Fraction(h_num, h_den)
    tail_bounds = {}
    lb_frac = None
    for k in range(max_pop + 2, N + 1, 2):
        off_ub = max_tail_off_ratio(k, n_edges, N, beta_den)
        rq_k = -h_frac * Fraction(N - 2 * k, 1) - off_ub
        tail_bounds[k] = rq_k
        if lb_frac is None or rq_k < lb_frac:
            lb_frac = rq_k

    # Interior minimum Rayleigh quotient over min_pop..=max_pop
    in_min_frac = None
    in_num = 0
    in_den = 1
    for i in range(n_q):
        r = reps[i]
        qi = q[i]
        val_sc = (-h_num * (N - 2 * pops[i])) * qi
        off = 0
        for em in edge_masks:
            t = r ^ em
            a2 = active_s2o.get(t, -1)
            j = a2q.get(a2, -1) if a2 >= 0 else -1
            if j >= 0:
                off += q[j]
            elif t.bit_count() > max_pop:
                off += q_tail
        val_sc -= h_den * off
        if in_min_frac is None or val_sc * in_den < in_num * h_den * qi:
            in_min_frac = Fraction(val_sc, h_den * qi)
            in_num = in_min_frac.numerator
            in_den = in_min_frac.denominator

    total_lb = in_min_frac if in_min_frac < lb_frac else lb_frac
    return total_lb, in_min_frac, tail_bounds


def compute_t2p_even_mk(
    p_reps, p_vec, p_tail, p_beta_den, N, edge_masks, h_num, h_den, k_fe,
    E_UB, gap_e, active_reps, active_sz, active_s2o
):
    """
    Theorem 2-Prime (Zero-Vacuum-Penalty Secondary Laplacian Lower Bounds M_k):
      Verify strictly positive integer vector p on ALL complete even shells 0, 2, ..., k_fe
      extended to k >= k_fe+2 by p_tail * p_beta_den^{-((k - (k_fe+2))/2)}.
      By generalized Laplacian L_p >= 0:
        H_e - E_0 I >= H_e - E_UB I >= -eps0 * I + sum_{k >= k_fe+2} (mu_{p,k} + eps0) P_k,
      where eps0 = max(0, E_UB - min_{|s|<=k_fe} (H_e p)_s / p_s).
      Combining with the spectral-gap inequality <x | (H_e - E_0 I) | x> >= gap_e ||x||_2^2
      (valid for EVERY x perp |u_hat> with E_0, NEVER E_UB!) gives:
        M_k = gap_e * (mu_{p,k} + eps0) / (gap_e + eps0) for every even tail shell k >= k_fe+2.
    """
    _, p_in_min, p_tail_bounds = verify_geometric_tail_cw_reusing_s2o(
        p_reps, p_vec, p_tail, N, edge_masks, h_num, h_den,
        0, k_fe, p_beta_den, active_reps, active_sz, active_s2o
    )
    eps0 = E_UB - p_in_min if p_in_min < E_UB else Fraction(0, 1)
    mk = {}
    for k in range(0, N + 1, 2):
        mk[k] = gap_e
    inv_denom = inv_frac(gap_e + eps0)
    for k, tb in p_tail_bounds.items():
        mu_k = tb - E_UB
        if mu_k > gap_e:
            mk[k] = gap_e * (mu_k + eps0) * inv_denom
    return mk, eps0


LANE_BITS = 64
LANE_OFF = 1 << 48
LANE_MASK = (1 << 64) - 1


def pack_lanes(vecs):
    """Bit-exact 64-bit integer lane packing for parallel integer matvec (zero float, zero carry)."""
    n_v = len(vecs)
    n_o = len(vecs[0])
    for v in vecs:
        for val in v:
            require(-LANE_OFF < val < LANE_OFF, "lane packing value out of bounds")
    packed = [0] * n_o
    shifts = [k * LANE_BITS for k in range(n_v)]
    for i in range(n_o):
        acc = 0
        for k in range(n_v):
            acc |= (vecs[k][i] + LANE_OFF) << shifts[k]
        packed[i] = acc
    return packed


def compute_split_exact_vup_paired(
    vecs_a, tau_a, denom_a, vecs_b, tau_b, denom_b,
    reps, sizes, pops, deg_out_dir, s2o, edge_masks, adj_hi, N, n_edges, d_down_tbl
):
    """
    Theorem 1-Prime (Amplitude-Split Exact V_up External Residual — Fused Dual-Group Pass):
      Evaluates Group A (vecs_a, tau_a, denom_a) and Group B (vecs_b, tau_b, denom_b)
      in ONE shared downward-edge bitwise scan over H_A union H_B with 64-bit lane-packed
      exact integer accumulation. Bit-for-bit identical to two independent calls!
    """
    require(isinstance(tau_a, int) and tau_a >= 0, "tau_a must be nonnegative int")
    require(isinstance(tau_b, int) and tau_b >= 0, "tau_b must be nonnegative int")
    n_va = len(vecs_a)
    n_vb = len(vecs_b)
    n_orb = len(reps)
    max_pop = max(pops)

    ref_a = vecs_a[n_va - 1]
    ref_b = vecs_b[n_vb - 1]
    is_hi_a = [False] * n_orb
    is_hi_b = [False] * n_orb
    hi_union = []
    for a in range(n_orb):
        if deg_out_dir[a][2] > 0:
            ha = abs(ref_a[a]) >= tau_a
            hb = abs(ref_b[a]) >= tau_b
            if ha or hb:
                is_hi_a[a] = ha
                is_hi_b[a] = hb
                hi_union.append(a)

    pack_a = vecs_a[0] if n_va == 1 else pack_lanes(vecs_a)
    pack_b = vecs_b[0] if n_vb == 1 else pack_lanes(vecs_b)
    adj_hi_lsb = {1 << i: adj_hi[i] for i in range(N)}
    s2o_get = s2o.get

    exact_a = [[0] * (max_pop + 3) for _ in range(n_va)]
    exact_b = [[0] * (max_pop + 3) for _ in range(n_vb)]
    shifts_a = [k * LANE_BITS for k in range(n_va)]
    shifts_b = [k * LANE_BITS for k in range(n_vb)]

    for a in hi_union:
        r = reps[a]
        k_tgt = pops[a] + 2
        sa = sizes[a]
        ha = is_hi_a[a]
        hb = is_hi_b[a]
        acc_a = 0
        cnt_a = 0
        acc_b = 0
        cnt_b = 0
        for em in edge_masks:
            if not (r & em):
                t = r ^ em
                if t not in s2o:
                    x = t
                    while x:
                        lsb = x & (-x)
                        x ^= lsb
                        m = t & adj_hi_lsb[lsb]
                        while m:
                            lsb2 = m & (-m)
                            m ^= lsb2
                            b = s2o_get(t ^ lsb ^ lsb2)
                            if b is not None:
                                if ha and is_hi_a[b]:
                                    acc_a += pack_a[b]
                                    cnt_a += 1
                                if hb and is_hi_b[b]:
                                    acc_b += pack_b[b]
                                    cnt_b += 1
        if ha and cnt_a > 0:
            require(cnt_a <= 32768, "lane accumulation count overflow in group A")
            if n_va == 1:
                exact_a[0][k_tgt] += sa * vecs_a[0][a] * acc_a
            else:
                off_tot = cnt_a * LANE_OFF
                for li in range(n_va):
                    val_li = ((acc_a >> shifts_a[li]) & LANE_MASK) - off_tot
                    exact_a[li][k_tgt] += sa * vecs_a[li][a] * val_li
        if hb and cnt_b > 0:
            require(cnt_b <= 32768, "lane accumulation count overflow in group B")
            if n_vb == 1:
                exact_b[0][k_tgt] += sa * vecs_b[0][a] * acc_b
            else:
                off_tot = cnt_b * LANE_OFF
                for li in range(n_vb):
                    val_li = ((acc_b >> shifts_b[li]) & LANE_MASK) - off_tot
                    exact_b[li][k_tgt] += sa * vecs_b[li][a] * val_li

    def finish_group(vecs, is_hi, exact_num, denom_sq):
        res_g = []
        for li in range(len(vecs)):
            v = vecs[li]
            sd_lo = [0] * (max_pop + 3)
            s0_num = [0] * (max_pop + 3)
            su_num = [0] * (max_pop + 3)
            for a in range(n_orb):
                va = v[a]
                if va == 0:
                    continue
                dd, ds, du = deg_out_dir[a]
                if dd == 0 and ds == 0 and du == 0:
                    continue
                pa = pops[a]
                sv2 = sizes[a] * va * va
                if du > 0 and not is_hi[a]:
                    sd_lo[pa + 2] += du * sv2
                if ds > 0:
                    s0_num[pa] += ds * sv2
                if dd > 0:
                    su_num[pa - 2] += dd * sv2

            en_li = exact_num[li]
            norm_by_k = {}
            sq_by_k = {}
            for k in range(0, max_pop + 3):
                require(en_li[k] >= 0, "exact V_up squared norm negative (internal bug)")
                if en_li[k] == 0 and sd_lo[k] == 0 and s0_num[k] == 0 and su_num[k] == 0:
                    continue
                a_hi = frac_sqrt_ub(Fraction(en_li[k], denom_sq), D10_10) if en_li[k] > 0 else Fraction(0, 1)
                a_lo = frac_sqrt_ub(Fraction(d_down_tbl[k] * sd_lo[k], denom_sq), D10_10) if sd_lo[k] > 0 else Fraction(0, 1)
                b_ub = frac_sqrt_ub(Fraction(min(n_edges, 6 * k) * s0_num[k], denom_sq), D10_10) if s0_num[k] > 0 else Fraction(0, 1)
                c_ub = frac_sqrt_ub(Fraction(n_edges * su_num[k], denom_sq), D10_10) if su_num[k] > 0 else Fraction(0, 1)
                tot = a_hi + a_lo + b_ub + c_ub
                norm_by_k[k] = tot
                sq_by_k[k] = tot * tot
            res_g.append((sq_by_k, norm_by_k))
        return res_g

    return finish_group(vecs_a, is_hi_a, exact_a, denom_a), finish_group(vecs_b, is_hi_b, exact_b, denom_b)


def compute_split_exact_vup_multi(
    vecs, tau, reps, sizes, pops, deg_out_dir, s2o, edge_masks, adj_hi,
    N, n_edges, denom_sq, d_down_tbl
):
    """Single-group wrapper over compute_split_exact_vup_paired (with empty group B)."""
    res_a, _ = compute_split_exact_vup_paired(
        vecs, tau, denom_sq, [vecs[0]], (1 << 62), denom_sq,
        reps, sizes, pops, deg_out_dir, s2o, edge_masks, adj_hi, N, n_edges, d_down_tbl
    )
    return res_a


# =============================================================================
# PART 3: 3D TFIM C_33 LOWER-BOUND ZERO-FLOAT VERIFIER (T1' + T2' + T3 + GKS + DLS)
# =============================================================================
def verify_lb_r2_cert(cert, I3_ub, _mut_cache=None, _return_cache=False):
    require(cert["type"] == "LB_WALLBREAKER_R2" and cert["d"] == 3, "invalid LB_WALLBREAKER_R2 cert")
    h_num = cert["h_num"]
    h_den = cert["h_den"]
    k_fe = cert["k_full_even"]
    cw_beta_den = cert["cw_beta_den"]
    p_beta_den = cert["p_beta_den"]
    scale_y = cert["scale_y"]
    tau_u = cert["tau_u"]
    tau_y = cert["tau_y"]
    require(isinstance(h_num, int) and isinstance(h_den, int) and h_num > 0 and h_den > 0, "invalid h")
    require(isinstance(k_fe, int) and k_fe >= 4 and (k_fe & 1) == 0, "invalid k_full_even")
    require(isinstance(cw_beta_den, int) and cw_beta_den >= 1, "invalid cw_beta_den")
    require(isinstance(p_beta_den, int) and p_beta_den >= 1, "invalid p_beta_den")
    require(isinstance(scale_y, int) and scale_y > 0, "invalid scale_y")

    u_reps = cert["u_reps"]
    u = cert["u"]
    y = cert["y"]
    require(len(u_reps) == len(u) == len(y) and len(u) > 0, "u/y length mismatch")
    for val in u:
        require(isinstance(val, int) and val > 0, "u must be strictly positive integers")
    for val in y:
        require(isinstance(val, int), "y must be integers")

    if _mut_cache is None:
        N, edges, site_w, _, n_g, tables, adj_hi = build_geometry_and_tables(cert["coords"], 3, None, False)
        edge_masks = [(1 << i) | (1 << j) for (i, j) in edges]
        n_edges = len(edge_masks)
        d_down_tbl = [d_down_z3(k, n_edges) for k in range(N + 3)]
        e_sz, e_pop, e_s2o = verify_and_index_active_orbits(u_reps, N, 0, k_fe, tables)
        require(u_reps[0] == 0 and e_sz[0] == 1, "orbit 0 must be vacuum {|0..0>}")
        n_e = len(u_reps)
    else:
        (N, edges, site_w, n_g, edge_masks, n_edges, adj_hi, d_down_tbl, e_sz, e_pop, e_s2o, n_e,
         c_u, c_y, c_tu, c_ty, c_r2_sh, c_rn_sh, c_ry_sq, c_ry_n,
         c_off_u, c_off_y, c_deg_e, c_uDu, c_uDX0u, c_yDu, c_yDy) = _mut_cache

    # 1. Exact CW spectral gap lam1_lb on |s| >= 2
    lam1_lb, _, _ = verify_geometric_tail_cw_reusing_s2o(
        cert["q_reps"], cert["q"], cert["q_tail"], N, edge_masks, h_num, h_den,
        2, k_fe, cw_beta_den, u_reps, e_sz, e_s2o
    )

    # 2. Single pass over A_e (bit-exact 2-lane packed integer matvec)
    if _mut_cache is not None and u is c_u and y is c_y:
        off_u_arr, off_y_arr, deg_out_dir, uDu, uDX0u, yDu, yDy = c_off_u, c_off_y, c_deg_e, c_uDu, c_uDX0u, c_yDu, c_yDy
        Hu_sc = [-h_num * (N - 2 * e_pop[a]) * u[a] - h_den * off_u_arr[a] for a in range(n_e)]
        Hy_sc = [-h_num * (N - 2 * e_pop[a]) * y[a] - h_den * off_y_arr[a] for a in range(n_e)]
        uDHu_sc = 0
        for a in range(n_e):
            uDHu_sc += e_sz[a] * u[a] * Hu_sc[a]
    else:
        require(n_edges <= 32768, "n_edges exceeds lane headroom")
        uy2_pack = pack_lanes([u, y])
        off_u_arr = [0] * n_e
        off_y_arr = [0] * n_e
        Hu_sc = [0] * n_e
        Hy_sc = [0] * n_e
        deg_out_dir = [None] * n_e
        uDu = 0
        uDHu_sc = 0
        uDX0u = 0
        yDu = 0
        yDy = 0
        e_get = e_s2o.get
        for a in range(n_e):
            r = u_reps[a]
            pa = e_pop[a]
            sa = e_sz[a]
            ua = u[a]
            ya = y[a]
            diag_h = -h_num * (N - 2 * pa)
            acc = 0
            cnt_in = 0
            dd = 0
            ds = 0
            du = 0
            for em in edge_masks:
                t = r ^ em
                b = e_get(t)
                if b is not None:
                    acc += uy2_pack[b]
                    cnt_in += 1
                else:
                    pt = t.bit_count()
                    if pt < pa:
                        dd += 1
                    elif pt == pa:
                        ds += 1
                    else:
                        du += 1
            off_tot = cnt_in * LANE_OFF
            off_u = (acc & LANE_MASK) - off_tot
            off_y = ((acc >> 64) & LANE_MASK) - off_tot
            off_u_arr[a] = off_u
            off_y_arr[a] = off_y
            val_u = diag_h * ua - h_den * off_u
            val_y = diag_h * ya - h_den * off_y
            Hu_sc[a] = val_u
            Hy_sc[a] = val_y
            deg_out_dir[a] = (dd, ds, du)
            su2 = sa * ua * ua
            uDu += su2
            uDHu_sc += sa * ua * val_u
            if (r & 1) == 0:
                uDX0u += su2
            else:
                uDX0u -= su2
            yDu += sa * ya * ua
            yDy += sa * ya * ya
        del uy2_pack

    E_UB = Fraction(uDHu_sc, h_den * uDu)
    gap_e = lam1_lb - E_UB
    require(gap_e > 0, "even Cauchy-interlacing spectral gap not positive")

    # 3. Exact Theorem 2-Prime zero-vacuum-penalty M_k!
    mk, eps0 = compute_t2p_even_mk(
        cert["p_reps"], cert["p"], cert["p_tail"], p_beta_den, N, edge_masks,
        h_num, h_den, k_fe, E_UB, gap_e, u_reps, e_sz, e_s2o
    )

    # 4. Exact Theorem 1-Prime Split Exact V_up external residuals (fused single pass for u and y!)
    if _mut_cache is not None and u is c_u and y is c_y and tau_u == c_tu and tau_y == c_ty:
        r2_sh, rn_sh = c_r2_sh, c_rn_sh
        rhoy_raw_sq, rhoy_raw_n = c_ry_sq, c_ry_n
    else:
        res_u_list, res_y_list = compute_split_exact_vup_paired(
            [u], tau_u, uDu, [y], tau_y, scale_y * scale_y * uDu,
            u_reps, e_sz, e_pop, deg_out_dir, e_s2o, edge_masks, adj_hi, N, n_edges, d_down_tbl
        )
        r2_sh, rn_sh = res_u_list[0]
        rhoy_raw_sq, rhoy_raw_n = res_y_list[0]

    ret_cache = None
    if _return_cache:
        ret_cache = (N, edges, site_w, n_g, edge_masks, n_edges, adj_hi, d_down_tbl, e_sz, e_pop, e_s2o, n_e,
                     u, y, tau_u, tau_y, r2_sh, rn_sh, rhoy_raw_sq, rhoy_raw_n,
                     off_u_arr, off_y_arr, deg_out_dir, uDu, uDX0u, yDu, yDy)
    elif _mut_cache is None:
        del e_s2o
        gc.collect()

    # 5. Exact interior residuals r_in, y_dot_r, rho_in
    res_in_num = 0
    y_dot_r_num = 0
    rho_in_num = 0
    hs_uDu = h_den * scale_y * uDu
    for a in range(n_e):
        sa = e_sz[a]
        ua = u[a]
        ya = y[a]
        diff_u = Hu_sc[a] * uDu - uDHu_sc * ua
        res_in_num += sa * diff_u * diff_u
        y_dot_r_num += sa * ya * diff_u
        diff_y = Hy_sc[a] * uDu - uDHu_sc * ya
        sgn_a = 1 if (u_reps[a] & 1) == 0 else -1
        diff_rho = uDu * diff_y - yDu * diff_u - hs_uDu * (sgn_a * uDu - uDX0u) * ua
        rho_in_num += sa * diff_rho * diff_rho

    r_in_sq = Fraction(res_in_num, h_den * h_den * pow_int(uDu, 3))
    r_in_ub = frac_sqrt_ub(r_in_sq, D10_10)
    y_dot_r_abs = Fraction(abs(y_dot_r_num), h_den * scale_y * uDu * uDu)
    rho_in_sq = Fraction(rho_in_num, h_den * h_den * scale_y * scale_y * pow_int(uDu, 5))
    rho_in_ub = frac_sqrt_ub(rho_in_sq, D10_10)

    y_orth_sq = Fraction(yDy * uDu - yDu * yDu, scale_y * scale_y * uDu * uDu)
    require(y_orth_sq >= 0, "y_orth_sq negative")
    y_nrm_ub = frac_sqrt_ub(y_orth_sq, D10_10)
    alpha_abs = Fraction(abs(yDu), scale_y * uDu)

    r_ext_sq_tot = Fraction(0, 1)
    rw_sq = Fraction(0, 1)
    rhoy_ext_sq_tot = Fraction(0, 1)
    rhoy_w_sq = Fraction(0, 1)
    all_ext_k = sorted(set(r2_sh.keys()) | set(rhoy_raw_sq.keys()))
    for k in all_ext_k:
        require(k >= k_fe + 2 and (k & 1) == 0, "unexpected external even shell k=" + str(k))
        rk = rn_sh.get(k, Fraction(0, 1))
        r2k = r2_sh.get(k, Fraction(0, 1))
        mk_k = mk[k]
        r_ext_sq_tot += r2k
        rw_sq += r2k * inv_frac(mk_k)
        rhok = rhoy_raw_n.get(k, Fraction(0, 1)) + alpha_abs * rk
        rhok2 = rhok * rhok
        rhoy_ext_sq_tot += rhok2
        rhoy_w_sq += rhok2 * inv_frac(mk_k)

    r_ext_ub = frac_sqrt_ub(r_ext_sq_tot, D10_10)
    rw_ub = frac_sqrt_ub(rw_sq, D10_10)
    rhoy_ext_ub = frac_sqrt_ub(rhoy_ext_sq_tot, D10_10)
    rhoy_w_ub = frac_sqrt_ub(rhoy_w_sq, D10_10)

    s1_ub = r_in_ub * inv_frac(gap_e)
    s2_ub = frac_sqrt_ub(rw_sq * inv_frac(gap_e), D10_10)
    s_tot_ub = s1_ub + s2_ub
    e_drop_ub = r_in_ub * s_tot_ub + r_ext_ub * s1_ub + rw_sq

    x0_hat = Fraction(uDX0u, uDu)
    require(Fraction(-1, 1) <= x0_hat <= Fraction(1, 1), "x0_hat out of [-1, 1]")
    x0_ub = (
        x0_hat
        + Fraction(2, 1) * y_dot_r_abs
        + Fraction(2, 1) * (rho_in_ub * s_tot_ub + rhoy_ext_ub * s1_ub + rhoy_w_ub * rw_ub)
        + Fraction(2, 1) * e_drop_ub * y_nrm_ub * s_tot_ub
        + (Fraction(1, 1) - x0_hat) * s_tot_ub * s_tot_ub
    )

    h_frac = Fraction(h_num, h_den)
    lhs_crit = h_frac * x0_ub * I3_ub * I3_ub
    require(lhs_crit < Fraction(2, 1), "DLS LRO criterion h * x0_ub * I3_ub^2 < 2 FAILED")
    res = {
        "name": cert["name"], "N": N, "n_e": n_e, "n_g": n_g,
        "h": h_frac, "E_UB": E_UB, "gap": gap_e, "eps0": eps0, "M8": mk[8],
        "s_tot": s_tot_ub, "x0_hat": x0_hat, "x0_ub": x0_ub, "lhs_crit": lhs_crit,
    }
    if _return_cache:
        return res, ret_cache
    return res


# =============================================================================
# PART 4: 3D TFIM C_33 5-POINT LAMBDA UPPER-BOUND ZERO-FLOAT VERIFIER
# =============================================================================
def verify_ub_r2_5pt_cert(cert, _mut_cache=None, _return_cache=False):
    require(cert["type"] == "UB_WALLBREAKER_R2_5PT_LAMBDA" and cert["d"] == 3, "invalid UB_WALLBREAKER_R2_5PT_LAMBDA cert")
    h_num = cert["h_num"]
    h_den = cert["h_den"]
    k_fe = cert["k_full_even"]
    k_fo = cert["k_full_odd"]
    cw_beta_den = cert["cw_beta_den"]
    p_beta_den = cert["p_beta_den"]
    cw_beta_den_o = cert["cw_beta_den_o"]
    scale_w = cert["scale_w"]
    scale_y = cert["scale_y"]
    tau_u = cert["tau_u"]
    tau_y = cert["tau_y"]
    tau_w = cert["tau_w"]
    tau_w0 = cert["tau_w0"]
    require(isinstance(h_num, int) and isinstance(h_den, int) and h_num > 0 and h_den > 0, "invalid h")
    require(isinstance(k_fe, int) and k_fe >= 4 and (k_fe & 1) == 0, "invalid k_full_even")
    require(isinstance(k_fo, int) and k_fo >= 3 and (k_fo & 1) == 1, "invalid k_full_odd")
    require(isinstance(scale_w, int) and scale_w > 0 and isinstance(scale_y, int) and scale_y > 0, "invalid scales")

    u_reps = cert["u_reps"]
    u = cert["u"]
    y_lams = cert["y_lams"]
    o_reps = cert["o_reps"]
    w_lams = cert["w_lams"]
    w0_lams = cert["w0_lams"]
    require(len(u_reps) == len(u) and len(u) > 0, "even u length mismatch")
    require(isinstance(y_lams, list) and len(y_lams) == 5, "y_lams must have 5 entries")
    require(isinstance(w_lams, list) and len(w_lams) == 5, "w_lams must have 5 entries")
    require(isinstance(w0_lams, list) and len(w0_lams) == 5, "w0_lams must have 5 entries")
    for val in u:
        require(isinstance(val, int) and val > 0, "u must be positive ints")
    for li in range(5):
        require(len(y_lams[li]) == len(u_reps), "y_lams length mismatch")
        require(len(w_lams[li]) == len(o_reps) and len(w0_lams[li]) == len(o_reps), "w/w0 length mismatch")
        for val in y_lams[li]:
            require(isinstance(val, int), "y entries must be ints")
        for val in w_lams[li]:
            require(isinstance(val, int), "w entries must be ints")
        for val in w0_lams[li]:
            require(isinstance(val, int), "w0 entries must be ints")

    if _mut_cache is None:
        N, edges, site_w, d_disj, n_g, tables, adj_hi = build_geometry_and_tables(
            cert["coords"], 3, cert["disj_pairs"], True
        )
        require(n_g == 48, "expected full O_h symmetry |G|=48 preserving edges, site_w, and d_disj (got " + str(n_g) + ")")
        edge_masks = [(1 << i) | (1 << j) for (i, j) in edges]
        n_edges = len(edge_masks)
        W_norm = sum(site_w)
        bdry_sites = [(i, wi) for i, wi in enumerate(site_w) if wi > 0]
        w_sorted = sorted(site_w, reverse=True)
        d_down_tbl = [d_down_z3(k, n_edges) for k in range(N + 3)]
        max_d_disj = max(d_disj)
        require(max_d_disj >= 1, "no boundary stars covered")

        # 1. Verify even active core + even CW gap + Theorem 2-Prime M_k!
        e_sz, e_pop, e_s2o = verify_and_index_active_orbits(u_reps, N, 0, k_fe, tables)
        require(u_reps[0] == 0 and e_sz[0] == 1, "orbit 0 must be vacuum")
        n_e = len(u_reps)
        max_pop_e = max(e_pop)

        lam1_lb, _, _ = verify_geometric_tail_cw_reusing_s2o(
            cert["q_reps"], cert["q"], cert["q_tail"], N, edge_masks, h_num, h_den,
            2, k_fe, cw_beta_den, u_reps, e_sz, e_s2o
        )

        # Single pass over A_e for u and all 5 y_lams using bit-exact 64-bit lane packing!
        require(n_edges <= 32768, "n_edges exceeds lane headroom")
        uy_pack = pack_lanes([u, y_lams[0], y_lams[1], y_lams[2], y_lams[3], y_lams[4]])
        Hu_sc = [0] * n_e
        Hy_sc = [[0] * n_e for _ in range(5)]
        deg_out_e = [None] * n_e
        uDu = 0
        uDHu_sc = 0
        yDu = [0] * 5
        yDy = [0] * 5
        y0, y1, y2, y3, y4 = y_lams
        Hy0, Hy1, Hy2, Hy3, Hy4 = Hy_sc
        e_get = e_s2o.get
        for a in range(n_e):
            r = u_reps[a]
            pa = e_pop[a]
            sa = e_sz[a]
            ua = u[a]
            diag_h = -h_num * (N - 2 * pa)
            acc = 0
            cnt_in = 0
            dd = 0
            ds = 0
            du = 0
            for em in edge_masks:
                t = r ^ em
                b = e_get(t)
                if b is not None:
                    acc += uy_pack[b]
                    cnt_in += 1
                else:
                    pt = t.bit_count()
                    if pt < pa:
                        dd += 1
                    elif pt == pa:
                        ds += 1
                    else:
                        du += 1
            off_tot = cnt_in * LANE_OFF
            off_u = (acc & LANE_MASK) - off_tot
            oy0 = ((acc >> 64) & LANE_MASK) - off_tot
            oy1 = ((acc >> 128) & LANE_MASK) - off_tot
            oy2 = ((acc >> 192) & LANE_MASK) - off_tot
            oy3 = ((acc >> 256) & LANE_MASK) - off_tot
            oy4 = ((acc >> 320) & LANE_MASK) - off_tot
            val_u = diag_h * ua - h_den * off_u
            Hu_sc[a] = val_u
            Hy0[a] = diag_h * y0[a] - h_den * oy0
            Hy1[a] = diag_h * y1[a] - h_den * oy1
            Hy2[a] = diag_h * y2[a] - h_den * oy2
            Hy3[a] = diag_h * y3[a] - h_den * oy3
            Hy4[a] = diag_h * y4[a] - h_den * oy4
            deg_out_e[a] = (dd, ds, du)
            uDu += sa * ua * ua
            uDHu_sc += sa * ua * val_u
            saua = sa * ua
            yDu[0] += saua * y0[a]
            yDu[1] += saua * y1[a]
            yDu[2] += saua * y2[a]
            yDu[3] += saua * y3[a]
            yDu[4] += saua * y4[a]
            yDy[0] += sa * y0[a] * y0[a]
            yDy[1] += sa * y1[a] * y1[a]
            yDy[2] += sa * y2[a] * y2[a]
            yDy[3] += sa * y3[a] * y3[a]
            yDy[4] += sa * y4[a] * y4[a]
        del uy_pack

        E_UB = Fraction(uDHu_sc, h_den * uDu)
        gap_e = lam1_lb - E_UB
        require(gap_e > 0, "even spectral gap not positive")
        E_UB_c = round_up_frac(E_UB, D10_10)

        mk, eps0 = compute_t2p_even_mk(
            cert["p_reps"], cert["p"], cert["p_tail"], p_beta_den, N, edge_masks,
            h_num, h_den, k_fe, E_UB, gap_e, u_reps, e_sz, e_s2o
        )

        # Even Split Exact V_up for u and all 5 y_lams in ONE fused pass!
        res_u_list, rhoy_raw_list = compute_split_exact_vup_paired(
            [u], tau_u, uDu, y_lams, tau_y, scale_y * scale_y * uDu,
            u_reps, e_sz, e_pop, deg_out_e, e_s2o, edge_masks, adj_hi, N, n_edges, d_down_tbl
        )
        r2_sh, rn_sh = res_u_list[0]

        # Verify odd active core!
        o_sz, o_pop, o_s2o = verify_and_index_active_orbits(o_reps, N, 1, k_fo, tables)
        n_o = len(o_reps)
    else:
        (N, edges, site_w, d_disj, n_g, edge_masks, n_edges, adj_hi, W_norm, bdry_sites, w_sorted, d_down_tbl, max_d_disj,
         e_sz, e_pop, e_s2o, n_e, max_pop_e, Hu_sc, Hy_sc, deg_out_e, uDu, uDHu_sc, yDu, yDy,
         E_UB, gap_e, E_UB_c, mk, eps0, r2_sh, rn_sh, rhoy_raw_list,
         o_sz, o_pop, o_s2o, n_o,
         c_vreps, c_v, c_vtail, c_Delta_odd, c_mu_odd, c_w0, c_tw0, c_hw0_list,
         c_rhs_w, c_rhs_0, c_rw_ext, c_r0_ext, c_gw0) = _mut_cache

    # 2. Verify k-star Delta_k^LB(lambda) for lambda in {0, 1/4, 1/2, 3/4, 1}!
    deltas_sc = verify_stars_5pt(cert["stars"], max_d_disj, h_num, h_den)

    # 3. Verify odd CW gap Delta_odd (valid for all lambda >= 0 since D_bdry(lambda) >= 0!)
    if (_mut_cache is not None and cert["v_reps"] is c_vreps and cert["v"] is c_v
            and cert["v_tail"] == c_vtail):
        Delta_odd, mu_odd = c_Delta_odd, c_mu_odd
    else:
        E_odd_lb, _, tail_bounds_o = verify_geometric_tail_cw_reusing_s2o(
            cert["v_reps"], cert["v"], cert["v_tail"], N, edge_masks, h_num, h_den,
            1, k_fo, cw_beta_den_o, o_reps, o_sz, o_s2o
        )
        Delta_odd = E_odd_lb - E_UB_c
        require(Delta_odd > 0, "odd-sector M-matrix gap not positive")
        mu_odd = {}
        for k in range(1, N + 1, 2):
            mu_odd[k] = Delta_odd
        for k, tb in tail_bounds_o.items():
            m_k = tb - E_UB_c
            if m_k > Delta_odd:
                mu_odd[k] = m_k

    # 4. Accumulate exact RHS (T_W u and T_0 u) on A_o, phi_core, AND exact G-symmetric transpose g_core on A_e!
    #    By verified G-invariance of site_w and site 0, for any orbits O_a (even) and O_b (odd):
    #      s_a * sum_{i: r_a ^ e_i in O_b} w_i == s_b * sum_{i: r_b ^ e_i in O_a} w_i,
    #    so accumulating g_core[a] directly in this pass is bit-for-bit identical to scattering from A_o!
    w0_l, w1_l, w2_l, w3_l, w4_l = w_lams
    v0_l, v1_l, v2_l, v3_l, v4_l = w0_lams
    bdry_masks = [(1 << i, wi) for (i, wi) in bdry_sites]
    o_get = o_s2o.get
    phi_core_num = [0] * 5
    g_core_num = [[0] * n_e for _ in range(5)]
    gc0, gc1, gc2, gc3, gc4 = g_core_num
    if _mut_cache is not None and w0_lams is c_w0:
        rhs_w_num, rhs_0_num, rhs_w_ext_num, rhs_0_ext_num, g_w0_part = c_rhs_w, c_rhs_0, c_rw_ext, c_r0_ext, c_gw0
        gw0_0, gw0_1, gw0_2, gw0_3, gw0_4 = g_w0_part
        for a in range(n_e):
            sa = e_sz[a]
            b0 = o_get(u_reps[a] ^ 1)
            if b0 is not None:
                saua = sa * u[a]
                w0b = w0_l[b0]
                w1b = w1_l[b0]
                w2b = w2_l[b0]
                w3b = w3_l[b0]
                w4b = w4_l[b0]
                phi_core_num[0] += saua * w0b
                phi_core_num[1] += saua * w1b
                phi_core_num[2] += saua * w2b
                phi_core_num[3] += saua * w3b
                phi_core_num[4] += saua * w4b
                gc0[a] = sa * w0b + gw0_0[a]
                gc1[a] = sa * w1b + gw0_1[a]
                gc2[a] = sa * w2b + gw0_2[a]
                gc3[a] = sa * w3b + gw0_3[a]
                gc4[a] = sa * w4b + gw0_4[a]
            else:
                gc0[a] = gw0_0[a]
                gc1[a] = gw0_1[a]
                gc2[a] = gw0_2[a]
                gc3[a] = gw0_3[a]
                gc4[a] = gw0_4[a]
    else:
        rhs_w_num = [0] * n_o
        rhs_0_num = [0] * n_o
        rhs_w_ext_num = {}
        rhs_0_ext_num = {}
        g_w0_part = [[0] * n_e for _ in range(5)]
        gw0_0, gw0_1, gw0_2, gw0_3, gw0_4 = g_w0_part
        v5_pack = pack_lanes([v0_l, v1_l, v2_l, v3_l, v4_l])
        for a in range(n_e):
            r = u_reps[a]
            ua = u[a]
            sa = e_sz[a]
            saua = sa * ua
            su2 = saua * ua
            t0 = r ^ 1
            b0 = o_get(t0)
            if b0 is not None:
                rhs_0_num[b0] += saua
                w0b = w0_l[b0]
                w1b = w1_l[b0]
                w2b = w2_l[b0]
                w3b = w3_l[b0]
                w4b = w4_l[b0]
                phi_core_num[0] += saua * w0b
                phi_core_num[1] += saua * w1b
                phi_core_num[2] += saua * w2b
                phi_core_num[3] += saua * w3b
                phi_core_num[4] += saua * w4b
                g0a = sa * w0b
                g1a = sa * w1b
                g2a = sa * w2b
                g3a = sa * w3b
                g4a = sa * w4b
            else:
                k0 = t0.bit_count()
                rhs_0_ext_num[k0] = rhs_0_ext_num.get(k0, 0) + su2
                g0a = 0
                g1a = 0
                g2a = 0
                g3a = 0
                g4a = 0
            g_acc = 0
            w_cnt = 0
            for (bm, wi) in bdry_masks:
                ti = r ^ bm
                bi = o_get(ti)
                if bi is not None:
                    rhs_w_num[bi] += wi * saua
                    g_acc += wi * v5_pack[bi]
                    w_cnt += wi
                else:
                    ki = ti.bit_count()
                    cs_fac = sum(w_sorted[:ki]) if ki == max_pop_e + 1 else W_norm
                    rhs_w_ext_num[ki] = rhs_w_ext_num.get(ki, 0) + cs_fac * wi * su2
            if w_cnt > 0:
                off_tot = w_cnt * LANE_OFF
                p0 = sa * ((g_acc & LANE_MASK) - off_tot)
                p1 = sa * (((g_acc >> 64) & LANE_MASK) - off_tot)
                p2 = sa * (((g_acc >> 128) & LANE_MASK) - off_tot)
                p3 = sa * (((g_acc >> 192) & LANE_MASK) - off_tot)
                p4 = sa * (((g_acc >> 256) & LANE_MASK) - off_tot)
                gw0_0[a] = p0
                gw0_1[a] = p1
                gw0_2[a] = p2
                gw0_3[a] = p3
                gw0_4[a] = p4
                gc0[a] = g0a + p0
                gc1[a] = g1a + p1
                gc2[a] = g2a + p2
                gc3[a] = g3a + p3
                gc4[a] = g4a + p4
            else:
                gc0[a] = g0a
                gc1[a] = g1a
                gc2[a] = g2a
                gc3[a] = g3a
                gc4[a] = g4a
        del v5_pack

    # 5. Single pass over A_o for ALL 5 lambda values simultaneously!
    #    D_bdry(lam)_b = d_shift_sc / D10_8; E_UB_c = E_c_num / E_c_den; h = h_num / h_den.
    #    Since E_c_den divides D10_10, use E_c_num_10 = E_UB_c * D10_10 (exact int!), so:
    #    diag_int(lam) * D_com = -h_num * D10_10 * (N - 2*pb) - h_den * E_c_num_10 + h_den * 100 * d_shift_sc!
    E_c_num_10 = (E_UB_c * D10_10).numerator
    require((E_UB_c * D10_10).denominator == 1, "E_UB_c must have denominator dividing 10^10")
    hE_den = h_den * D10_10
    sc_hE = scale_w * hE_den
    h_den_100 = h_den * 100

    rw_in_ng = [0] * 5
    rw0_in_ng = [0] * 5
    w0_dot_rw_num = [0] * 5
    deg_out_o = [None] * n_o
    z0w_ext_num = [0] * 5
    ww0_ext_num = [0] * 5

    # Bit-exact 10-lane integer packing of all 5 w_lams and 5 w0_lams for single-addition odd matvec!
    w10_pack = pack_lanes([w0_l, w1_l, w2_l, w3_l, w4_l, v0_l, v1_l, v2_l, v3_l, v4_l])
    # Precompute bitmask of sites with d_disj == 0 so we can test D_bdry eligibility in 1 bitwise AND!
    zero_disj_mask = 0
    for i in range(N):
        if d_disj[i] == 0:
            zero_disj_mask |= 1 << i

    for b in range(n_o):
        r = o_reps[b]
        pb = o_pop[b]
        sb = o_sz[b]
        # Compute D_bdry(lam) shift (scaled by D10_8) in O(popcount) when r has zero interior bits
        if (r & zero_disj_mask) == 0:
            mn_d = 99
            x = r
            while x:
                lsb = x & (-x)
                di = d_disj[lsb.bit_length() - 1]
                if di < mn_d:
                    mn_d = di
                x ^= lsb
            ds_arr = deltas_sc[mn_d]
        else:
            ds_arr = (0, 0, 0, 0, 0)

        diag_base = -h_num * D10_10 * (N - 2 * pb) - h_den * E_c_num_10
        acc = 0
        cnt_in = 0
        dd = 0
        ds = 0
        du = 0
        for em in edge_masks:
            t = r ^ em
            b2 = o_get(t)
            if b2 is not None:
                acc += w10_pack[b2]
                cnt_in += 1
            else:
                pt = t.bit_count()
                if pt < pb:
                    dd += 1
                elif pt == pb:
                    ds += 1
                else:
                    du += 1
        off_tot = cnt_in * LANE_OFF
        ow0 = (acc & LANE_MASK) - off_tot
        ow1 = ((acc >> 64) & LANE_MASK) - off_tot
        ow2 = ((acc >> 128) & LANE_MASK) - off_tot
        ow3 = ((acc >> 192) & LANE_MASK) - off_tot
        ow4 = ((acc >> 256) & LANE_MASK) - off_tot
        ov0 = ((acc >> 320) & LANE_MASK) - off_tot
        ov1 = ((acc >> 384) & LANE_MASK) - off_tot
        ov2 = ((acc >> 448) & LANE_MASK) - off_tot
        ov3 = ((acc >> 512) & LANE_MASK) - off_tot
        ov4 = ((acc >> 576) & LANE_MASK) - off_tot
        deg_out_o[b] = (dd, ds, du)
        require(n_g % sb == 0, "odd orbit size must divide |G|")
        ng_div_sb = n_g // sb
        rhw = sc_hE * rhs_w_num[b]
        rh0 = sc_hE * rhs_0_num[b]

        ow_tup = (ow0, ow1, ow2, ow3, ow4)
        ov_tup = (ov0, ov1, ov2, ov3, ov4)
        wb_tup = (w0_l[b], w1_l[b], w2_l[b], w3_l[b], w4_l[b])
        vb_tup = (v0_l[b], v1_l[b], v2_l[b], v3_l[b], v4_l[b])
        for li in range(5):
            d_li = diag_base + h_den_100 * ds_arr[li]
            wb = wb_tup[li]
            vb = vb_tup[li]
            res_w = (d_li * wb - hE_den * ow_tup[li]) * sb - rhw
            res_0 = (d_li * vb - hE_den * ov_tup[li]) * sb - rh0
            rw_in_ng[li] += res_w * res_w * ng_div_sb
            rw0_in_ng[li] += res_0 * res_0 * ng_div_sb
            w0_dot_rw_num[li] += vb * res_w

        # Single-bit flips of r can exit A_e ONLY when pb >= k_fe + 1 (since shells 0..k_fe are complete!)
        if pb >= k_fe + 1:
            if (r ^ 1) not in e_s2o:
                for li in range(5):
                    z0w_ext_num[li] += sb * wb_tup[li] * wb_tup[li]
            w_out = 0
            for (bm, wi) in bdry_masks:
                if (r ^ bm) not in e_s2o:
                    w_out += wi
            if w_out > 0:
                fac_out = W_norm * sb * w_out
                for li in range(5):
                    ww0_ext_num[li] += fac_out * vb_tup[li] * vb_tup[li]
    del w10_pack

    # 6. Odd Split Exact V_up for all 5 w_lams and all 5 w0_lams in ONE fused pass!
    denom_w_sq = scale_w * scale_w * uDu
    if _mut_cache is not None and w0_lams is c_w0 and tau_w0 == c_tw0:
        hw_list = compute_split_exact_vup_multi(
            w_lams, tau_w, o_reps, o_sz, o_pop, deg_out_o, o_s2o, edge_masks, adj_hi, N, n_edges, denom_w_sq, d_down_tbl
        )
        hw0_list = c_hw0_list
    else:
        hw_list, hw0_list = compute_split_exact_vup_paired(
            w_lams, tau_w, denom_w_sq, w0_lams, tau_w0, denom_w_sq,
            o_reps, o_sz, o_pop, deg_out_o, o_s2o, edge_masks, adj_hi, N, n_edges, d_down_tbl
        )

    ret_cache = None
    if _return_cache:
        ret_cache = (
            N, edges, site_w, d_disj, n_g, edge_masks, n_edges, adj_hi, W_norm, bdry_sites, w_sorted, d_down_tbl, max_d_disj,
            e_sz, e_pop, e_s2o, n_e, max_pop_e, Hu_sc, Hy_sc, deg_out_e, uDu, uDHu_sc, yDu, yDy,
            E_UB, gap_e, E_UB_c, mk, eps0, r2_sh, rn_sh, rhoy_raw_list,
            o_sz, o_pop, o_s2o, n_o,
            cert["v_reps"], cert["v"], cert["v_tail"], Delta_odd, mu_odd, w0_lams, tau_w0, hw0_list,
            rhs_w_num, rhs_0_num, rhs_w_ext_num, rhs_0_ext_num, g_w0_part
        )
    elif _mut_cache is None:
        del e_s2o
        del o_s2o
        gc.collect()

    # 7. Even residuals independent of lambda
    res_in_num = 0
    for a in range(n_e):
        diff_u = Hu_sc[a] * uDu - uDHu_sc * u[a]
        res_in_num += e_sz[a] * diff_u * diff_u
    r_in_sq = Fraction(res_in_num, h_den * h_den * pow_int(uDu, 3))
    r_in_ub = frac_sqrt_ub(r_in_sq, D10_10)

    r_ext_sq_tot = Fraction(0, 1)
    rw_e_sq = Fraction(0, 1)
    for k, r2k in r2_sh.items():
        require(k >= k_fe + 2 and (k & 1) == 0, "unexpected external even shell k=" + str(k))
        r_ext_sq_tot += r2k
        rw_e_sq += r2k * inv_frac(mk[k])
    r_ext_ub = frac_sqrt_ub(r_ext_sq_tot, D10_10)
    rw_e_ub = frac_sqrt_ub(rw_e_sq, D10_10)
    s1_ub = r_in_ub * inv_frac(gap_e)
    s2_ub = frac_sqrt_ub(rw_e_sq * inv_frac(gap_e), D10_10)
    s_tot_ub = s1_ub + s2_ub
    min_mk_ext = min(mk[k] for k in range(k_fe + 2, N + 1, 2))
    s_ext_ub = s1_ub + frac_sqrt_ub(rw_e_sq * inv_frac(min_mk_ext), D10_10)
    e_drop_ub = r_in_ub * s_tot_ub + r_ext_ub * s1_ub + rw_e_sq
    inv_sq_delta_odd = inv_frac(frac_sqrt_lb(Delta_odd, D10_10))
    err_quad = Fraction(2 * W_norm, 1) * inv_frac(Delta_odd) * s_tot_ub * s_tot_ub

    # Precompute rhs_w_ext_ub and rhs_0_ext_ub per odd shell
    rhs_w_ext_ub = {}
    for k, val in rhs_w_ext_num.items():
        rhs_w_ext_ub[k] = frac_sqrt_ub(Fraction(val, uDu), D10_10)
    rhs_0_ext_ub = {}
    for k, val in rhs_0_ext_num.items():
        rhs_0_ext_ub[k] = frac_sqrt_ub(Fraction(val, uDu), D10_10)

    # 8. Combine exact 5-point convex trapezoidal upper bound: (1/8)Phi(0) + (1/4)Phi(1/4) + (1/4)Phi(1/2) + (1/4)Phi(3/4) + (1/8)Phi(1)
    wts = [Fraction(1, 8), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 8)]
    phi_5pt_core = Fraction(0, 1)
    phi_5pt_ub = Fraction(0, 1)
    phi_by_lam = []
    hsy_uDu = h_den * scale_y * uDu
    rho_den = n_g * h_den * h_den * scale_y * scale_y * scale_w * scale_w * pow_int(uDu, 5)
    for li in range(5):
        rw_in_sq = Fraction(rw_in_ng[li], n_g * hE_den * hE_den * denom_w_sq)
        rw0_in_sq = Fraction(rw0_in_ng[li], n_g * hE_den * hE_den * denom_w_sq)
        w0_dot_rw = Fraction(w0_dot_rw_num[li], hE_den * denom_w_sq)

        hw_sq, hw_n = hw_list[li]
        hw0_sq, hw0_n = hw0_list[li]
        qw_sq = rw_in_sq * inv_frac(Delta_odd)
        qw0_sq = rw0_in_sq * inv_frac(Delta_odd)
        all_odd_k = sorted(set(hw_sq.keys()) | set(hw0_sq.keys()) | set(rhs_w_ext_ub.keys()) | set(rhs_0_ext_ub.keys()))
        for k in all_odd_k:
            require(k >= k_fo + 2 and (k & 1) == 1, "unexpected external odd shell k=" + str(k))
            mu_k = mu_odd[k]
            rw_k = hw_n.get(k, Fraction(0, 1)) + rhs_w_ext_ub.get(k, Fraction(0, 1))
            rw0_k = hw0_n.get(k, Fraction(0, 1)) + rhs_0_ext_ub.get(k, Fraction(0, 1))
            qw_sq += (rw_k * rw_k) * inv_frac(mu_k)
            qw0_sq += (rw0_k * rw0_k) * inv_frac(mu_k)
        qw_ub = frac_sqrt_ub(qw_sq, D10_10)
        qw0_ub = frac_sqrt_ub(qw0_sq, D10_10)

        phi_core = Fraction(2 * phi_core_num[li], scale_w * uDu)
        phi_main_ub = phi_core - Fraction(2, 1) * w0_dot_rw + Fraction(2, 1) * qw0_ub * qw_ub

        # Exact even adjoint residual for y_lams[li]
        gc_li = g_core_num[li]
        g_dot_u_num = 0
        for a in range(n_e):
            g_dot_u_num += u[a] * gc_li[a]
        y_li = y_lams[li]
        Hy_li = Hy_sc[li]
        yDu_li = yDu[li]
        y_dot_r_num = 0
        rho_in_ng = 0
        for a in range(n_e):
            sa = e_sz[a]
            ua = u[a]
            ya = y_li[a]
            diff_u = Hu_sc[a] * uDu - uDHu_sc * ua
            y_dot_r_num += sa * ya * diff_u
            diff_y = Hy_li[a] * uDu - uDHu_sc * ya
            diff_rho_sa = (
                sa * scale_w * (uDu * diff_y - yDu_li * diff_u)
                - hsy_uDu * (gc_li[a] * uDu - g_dot_u_num * sa * ua)
            )
            require(n_g % sa == 0, "even orbit size must divide |G|")
            rho_in_ng += diff_rho_sa * diff_rho_sa * (n_g // sa)

        y_dot_r_abs = Fraction(abs(y_dot_r_num), h_den * scale_y * uDu * uDu)
        rho_in_ub = frac_sqrt_ub(Fraction(rho_in_ng, rho_den), D10_10)
        y_orth_sq = Fraction(yDy[li] * uDu - yDu_li * yDu_li, scale_y * scale_y * uDu * uDu)
        require(y_orth_sq >= 0, "y_orth_sq negative")
        y_nrm_ub = frac_sqrt_ub(y_orth_sq, D10_10)
        alpha_abs = Fraction(abs(yDu_li), scale_y * uDu)

        rhoy_raw_sq, rhoy_raw_n = rhoy_raw_list[li]
        rhoy_ext_sq_tot = Fraction(0, 1)
        rhoy_w_sq = Fraction(0, 1)
        for k in sorted(set(r2_sh.keys()) | set(rhoy_raw_sq.keys())):
            rk = rn_sh.get(k, Fraction(0, 1))
            rhok = rhoy_raw_n.get(k, Fraction(0, 1)) + alpha_abs * rk
            rhok2 = rhok * rhok
            rhoy_ext_sq_tot += rhok2
            rhoy_w_sq += rhok2 * inv_frac(mk[k])
        rhoy_ext_ub = frac_sqrt_ub(rhoy_ext_sq_tot, D10_10)
        rhoy_w_ub = frac_sqrt_ub(rhoy_w_sq, D10_10)

        err_adj = (
            Fraction(2, 1) * y_dot_r_abs
            + Fraction(2, 1) * (rho_in_ub * s_tot_ub + rhoy_ext_ub * s1_ub + rhoy_w_ub * rw_e_ub)
            + Fraction(2, 1) * e_drop_ub * y_nrm_ub * s_tot_ub
        )
        err_odd_diff = Fraction(2, 1) * s_tot_ub * (qw_ub + Fraction(W_norm, 1) * qw0_ub) * inv_sq_delta_odd
        z0w_ext_ub = frac_sqrt_ub(Fraction(z0w_ext_num[li], denom_w_sq), D10_10)
        ww0_ext_ub = frac_sqrt_ub(Fraction(ww0_ext_num[li], denom_w_sq), D10_10)
        err_core_exit = Fraction(2, 1) * s_ext_ub * (z0w_ext_ub + ww0_ext_ub)
        phi_ub_li = phi_main_ub + err_adj + err_odd_diff + err_core_exit + err_quad
        phi_by_lam.append((phi_core, phi_ub_li))
        phi_5pt_core += wts[li] * phi_core
        phi_5pt_ub += wts[li] * phi_ub_li

    require(phi_5pt_ub < Fraction(1, 1), "5-Point Lambda-Integral Simon-Lieb contraction FAILED: Phi_5PT_UB >= 1")

    res = {
        "name": cert["name"], "N": N, "n_e": n_e, "n_o": n_o, "n_g": n_g,
        "h": Fraction(h_num, h_den), "phi_plain_core": phi_by_lam[4][0],
        "phi_5pt_core": phi_5pt_core, "phi_5pt_ub": phi_5pt_ub,
        "gap_e": gap_e, "Delta_odd": Delta_odd, "eps0": eps0, "M8": mk[8],
    }
    if _return_cache:
        return res, ret_cache
    return res


# =============================================================================
# PART 5: BUILT-IN AST ZERO-FLOAT / ZERO-DIV / ZERO-POW SELF-AUDIT
# =============================================================================
def run_ast_audit():
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src)
    forbidden_imports = {"numpy", "scipy", "math", "decimal", "cmath", "mpmath", "sympy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise RuntimeError("AST AUDIT FAILED: float literal at line " + str(node.lineno))
        if isinstance(node, ast.Assert):
            raise RuntimeError("AST AUDIT FAILED: bare assert at line " + str(node.lineno))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise RuntimeError("AST AUDIT FAILED: float() call at line " + str(node.lineno))
        if isinstance(node, ast.Div):
            raise RuntimeError("AST AUDIT FAILED: '/' operator at line " + str(node.lineno))
        if isinstance(node, ast.Pow):
            raise RuntimeError("AST AUDIT FAILED: '**' operator at line " + str(node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    raise RuntimeError("AST AUDIT FAILED: forbidden import " + alias.name)
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_imports:
                raise RuntimeError("AST AUDIT FAILED: forbidden import " + node.module)


def file_sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def load_json_strict(name):
    p = os.path.join(BASE_DIR, name)
    with open(p, "r", encoding="utf-8") as f:
        return json.load(f, parse_float=forbid_json_float), p


# =============================================================================
# PART 6: 12-MUTATION ADVERSARIAL REJECTION SUITE (EXACT ERROR ASSERTIONS!)
# =============================================================================
def expect_reject_sub(label, expected_sub, fn, mutations):
    try:
        fn()
    except ValueError as e:
        msg = str(e)
        require(expected_sub in msg, "MUTATION " + label + " threw wrong error: " + msg)
        print("  [REJECTED] " + label + " -> " + msg)
        mutations.append((label, True, msg))
        return
    raise RuntimeError("MUTATION WAS NOT REJECTED: " + label)


def run_lb_mutations(lb_cert, lb_cache, I3_ub):
    mutations = []
    # M1: Duplicate site coordinate
    m1_coords = list(lb_cert["coords"])
    m1_coords[2] = list(m1_coords[1])
    expect_reject_sub("M1_duplicate_site_coords", "duplicate site coordinate detected",
                      lambda: build_geometry_and_tables(m1_coords, 3, None, False), mutations)

    # M2: Non-bijective symmetry permutation
    N_tmp, edges_tmp, sw_tmp, _, _, _, _ = build_geometry_and_tables(lb_cert["coords"], 3, None, True)
    bad_perm = list(range(N_tmp))
    bad_perm[2] = 1
    expect_reject_sub("M2_non_bijective_perm", "NOT a bijection",
                      lambda: verify_perm_bijection(bad_perm, N_tmp, set(edges_tmp), sw_tmp, None, True), mutations)

    # M3: Edge-breaking bijection
    bad_edge_perm = list(range(N_tmp))
    bad_edge_perm[1], bad_edge_perm[N_tmp - 1] = bad_edge_perm[N_tmp - 1], bad_edge_perm[1]
    expect_reject_sub("M3_edge_breaking_perm", "NOT preserve cluster edges",
                      lambda: verify_perm_bijection(bad_edge_perm, N_tmp, set(edges_tmp), sw_tmp, None, True), mutations)

    # M4: Nonpositive u[0] on LB cert
    m4 = dict(lb_cert)
    m4["u"] = [0] + list(lb_cert["u"][1:])
    expect_reject_sub("M4_lb_nonpositive_u", "u must be strictly positive",
                      lambda: verify_lb_r2_cert(m4, I3_ub), mutations)

    # M5: Drop 1 shell-6 orbit on LB cert
    m5 = dict(lb_cert)
    drop_idx = next(i for i, r in enumerate(lb_cert["u_reps"]) if r.bit_count() == 6)
    m5["u_reps"] = lb_cert["u_reps"][:drop_idx] + lb_cert["u_reps"][drop_idx + 1:]
    m5["u"] = lb_cert["u"][:drop_idx] + lb_cert["u"][drop_idx + 1:]
    m5["y"] = lb_cert["y"][:drop_idx] + lb_cert["y"][drop_idx + 1:]
    expect_reject_sub("M5_lb_missing_shell6_orbit", "combinatorial shell completeness failed",
                      lambda: verify_lb_r2_cert(m5, I3_ub), mutations)

    # M6: Corrupted q_tail = 1 on LB cert
    m6 = dict(lb_cert)
    m6["q_tail"] = 1
    expect_reject_sub("M6_lb_corrupted_q_tail", "geometric CW tail monotonicity violated",
                      lambda: verify_lb_r2_cert(m6, I3_ub, lb_cache), mutations)

    # M7: Corrupted p_tail = 1 on Theorem 2-Prime secondary witness
    m7 = dict(lb_cert)
    m7["p_tail"] = 1
    expect_reject_sub("M7_lb_corrupted_p_tail", "geometric CW tail monotonicity violated",
                      lambda: verify_lb_r2_cert(m7, I3_ub, lb_cache), mutations)

    # M8: Forged h = 5025/1000 on LB cert -> fails explicit Fraction DLS criterion
    m8 = dict(lb_cert)
    m8["h_num"] = 5025
    m8["h_den"] = 1000
    expect_reject_sub("M8_lb_forged_h_5p025", "DLS LRO criterion h * x0_ub * I3_ub^2 < 2 FAILED",
                      lambda: verify_lb_r2_cert(m8, I3_ub, lb_cache), mutations)

    require(len(mutations) == 8, "expected 8 LB mutations")
    return len(mutations)


def run_ub_mutations(ub_cert, ub_cache):
    mutations = []
    # M9: Overlapping external site in disj_pairs (breaches vertex-disjoint stars)
    m9_dp = [list(x) for x in ub_cert["disj_pairs"]]
    m9_dp[1] = [m9_dp[1][0], list(m9_dp[0][1])]
    expect_reject_sub("M9_ub_overlapping_disj_pairs", "NOT a nearest-neighbor",
                      lambda: build_geometry_and_tables(ub_cert["coords"], 3, m9_dp, True), mutations)

    # M9b: Actual shared external neighbor (two sites sharing (2,1,0)) -> vertex-disjointness catch!
    m9b_dp = [list(x) for x in ub_cert["disj_pairs"]]
    # Find index of (2,0,0) and (1,1,0) — both are L1=1 from (2,1,0)!
    c_list = ub_cert["coords"]
    i_200 = c_list.index([2, 0, 0])
    i_110 = c_list.index([1, 1, 0])
    m9b_dp.append([i_200, [2, 1, 0]])
    m9b_dp.append([i_110, [2, 1, 0]])
    expect_reject_sub("M10_ub_shared_ext_disj_star", "NOT vertex-disjoint",
                      lambda: build_geometry_and_tables(ub_cert["coords"], 3, m9b_dp, True), mutations)

    # M11: Corrupted k=1 star CW witness -> star Delta_k(lam) fails
    m11 = dict(ub_cert)
    bad_stars = [dict(s) for s in ub_cert["stars"]]
    bad_stars[0] = dict(bad_stars[0])
    bad_stars[0]["v_lams"] = [[1, 1000000000], list(bad_stars[0]["v_lams"][1]), list(bad_stars[0]["v_lams"][2])]
    m11["stars"] = bad_stars
    expect_reject_sub("M11_ub_corrupted_star_cw", "star Delta_k(lam) lower bound is not positive",
                      lambda: verify_ub_r2_5pt_cert(m11, ub_cache), mutations)

    # M12: Forged w_lams[0][0] halved -> fails 5-point Simon-Lieb contraction
    m12 = dict(ub_cert)
    bad_w = [list(arr) for arr in ub_cert["w_lams"]]
    bad_w[0][0] = bad_w[0][0] // 2
    m12["w_lams"] = bad_w
    expect_reject_sub("M12_ub_forged_w_phi_ge_1", "Phi_5PT_UB >= 1",
                      lambda: verify_ub_r2_5pt_cert(m12, ub_cache), mutations)

    require(len(mutations) == 4, "expected 4 UB mutations")
    return len(mutations)


def main():
    t_all = time.perf_counter()
    run_ast_audit()
    print("[AST AUDIT] PASS: 0 floats, 0 float(), 0 '/', 0 '**', pure stdlib only, strict JSON parse_float ban.")

    # 1. Self-contained 17-digit zero-float I_3 bound
    t0 = time.perf_counter()
    I3_ub = certify_I3_17digit()
    print("[I3 CERT]   I_3 <= " + fmt_frac(I3_ub, 18) + " (" + str(I3_ub) + ") in " + str(int((time.perf_counter() - t0) * 1000)) + " ms")

    # 2. C_33 R2 Lower Bound (3138/625 = 5.0208)
    t0 = time.perf_counter()
    c33_lb, p_lb = load_json_strict("cert_c33_r2_lb.json")
    r_lb, lb_cache = verify_lb_r2_cert(c33_lb, I3_ub, None, True)
    print("[PASS] " + r_lb["name"] + ": h_c^{3D} >= " + str(r_lb["h"]) + " (" + fmt_frac(r_lb["h"], 5)
          + ") | N=" + str(r_lb["N"]) + " |G|=" + str(r_lb["n_g"]) + " | |A_e|=" + str(r_lb["n_e"])
          + " | M8=" + fmt_frac(r_lb["M8"], 2) + " | x0_ub=" + fmt_frac(r_lb["x0_ub"], 7)
          + " | h*x0_ub*I3^2=" + fmt_frac(r_lb["lhs_crit"], 7) + " < 2 | " + str(int((time.perf_counter() - t0) * 1000)) + " ms")

    print("\n=== ADVERSARIAL MUTATION REJECTION SUITE (12 MUTATIONS) ===")
    t_m1 = time.perf_counter()
    n_m1 = run_lb_mutations(c33_lb, lb_cache, I3_ub)
    m1_ms = int((time.perf_counter() - t_m1) * 1000)
    del lb_cache
    del c33_lb
    gc.collect()

    # 3. C_33 R2 5-Point Lambda-Integral Upper Bound (2709/500 = 5.4180)
    t0 = time.perf_counter()
    c33_ub, p_ub = load_json_strict("cert_c33_r2_ub_5pt.json")
    r_ub, ub_cache = verify_ub_r2_5pt_cert(c33_ub, None, True)
    print("\n[PASS] " + r_ub["name"] + ": h_c^{3D} <= " + str(r_ub["h"]) + " (" + fmt_frac(r_ub["h"], 5)
          + ") | N=" + str(r_ub["N"]) + " |G|=" + str(r_ub["n_g"]) + " | |A_e|=" + str(r_ub["n_e"])
          + ", |A_o|=" + str(r_ub["n_o"]) + " | plain_core=" + fmt_frac(r_ub["phi_plain_core"], 6)
          + " | 5pt_core=" + fmt_frac(r_ub["phi_5pt_core"], 6) + " | Phi_5PT_UB=" + fmt_frac(r_ub["phi_5pt_ub"], 6)
          + " < 1 | " + str(int((time.perf_counter() - t0) * 1000)) + " ms")

    t_m2 = time.perf_counter()
    n_m2 = run_ub_mutations(c33_ub, ub_cache)
    m2_ms = int((time.perf_counter() - t_m2) * 1000)
    require(n_m1 + n_m2 == 12, "expected 12 total mutations")
    print("ALL 12/12 ADVERSARIAL MUTATIONS REJECTED! (total mutation time: " + str(m1_ms + m2_ms) + " ms)")
    del ub_cache
    del c33_ub
    gc.collect()

    total_ms = int((time.perf_counter() - t_all) * 1000)
    print("\n======================================================================")
    print("ALL ZERO-FLOAT R2 THEOREMS (I_3 + C_33 R2 LB + C_33 R2 5-PT UB) + 12/12 MUTATIONS VERIFIED COLD!")
    print("NEW ALL-TIME CERTIFIED 3D TFIM SANDWICH (C_33, 2^33 = 8.59 BILLION STATES):")
    print("  h_c^{3D} in [" + str(r_lb["h"]) + ", " + str(r_ub["h"]) + "] = ["
          + fmt_frac(r_lb["h"], 4) + ", " + fmt_frac(r_ub["h"], 4) + "]")
    print("TOTAL COLD VERIFICATION RUNTIME: " + str(total_ms) + " ms")
    print("======================================================================")

    print("\nSHA-256 CHECKSUMS:")
    for p in [os.path.abspath(__file__), p_lb, p_ub]:
        print("  " + os.path.basename(p) + " (" + str(os.path.getsize(p)) + " bytes): " + file_sha256(p))


if __name__ == "__main__":
    main()
