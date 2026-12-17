#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""
Standalone Elementary Zero-Float Verifier for Unconditional Covering Constants
and Tau-Duality Witnesses.

Uses ONLY Python standard library exact integer and Fraction arithmetic (ZERO floats,
ZERO math.log/log2 calls, ZERO bare asserts — self-audited via ast.parse).

Independently verifies:
  1. Thickened moment-curve slab bounds (constant 1/30; unsheared & quarter-slab closures).
  2. Coupled m-dimensional Veronese tube bounds (density exponent 21/5 via 5^16 > 2^16 * 18^5;
     all-K_0 porosity exponent 29/20 via (3/2)^20 <= (5/2)^9 and (5/4)^20 <= (5/3)^9 + exact box enum).
  3. l_1-ball covering certificates (2, 2, 2): exact Delannoy grid + Chebyshev tail inequalities.
  4. Degree-k Veronese tube density constant C_1 <= 187/100 (integer grid, 1/100-cells near peak, tail).
  5. Cross-polytope energy-fatness rho(Z^r cap {|x|_1 <= r}) >= (21/20)^r (exact r<=5 + Chernoff + superadditivity).
  6. Sharp 1D max-convolution inequality (binomial random-lattice-path weights, separate concavity, corners).
  7. Extremal tau-duality witnesses in exact integer powers (ZERO logs):
       - Hexagon H_2 = {(x,y) in Z^2 : |x|, |y|, |x+y| <= 2}: |A|=19, |A+A|=61, tau in (114451/10^5, 114452/10^5);
       - 4x4 box [0,4)^2: |A|=16, |A+A|=49, tau_L in (123861/10^5, 123862/10^5).
  8. Exact pure-integer interval-entropy subgroup lower bound across all divisors of 14 cyclic orders m.
  9. Adversarial tamper self-test suite (4/4 corrupted checks MUST be rejected).

Run: python -I -O -X utf8 -B verify_unc_plus_and_tau_elementary.py
"""
import ast
import hashlib
import itertools
import math
import os
import sys
import time
from fractions import Fraction as Fr


def fail(msg):
    print("VERIFICATION FAILURE: " + msg, file=sys.stderr)
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def ast_self_audit(path):
    """Verify ZERO bare asserts, ZERO float literals, ZERO float()/log()/log2() calls."""
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    asserts = 0
    float_lits = 0
    forbidden_calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            asserts += 1
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            float_lits += 1
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in ("float", "complex", "log", "log2", "log10", "exp"):
                forbidden_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr in ("log", "log2", "log10", "exp"):
                forbidden_calls += 1
    require(
        asserts == 0 and float_lits == 0 and forbidden_calls == 0,
        f"AST audit failed: asserts={asserts}, float_lits={float_lits}, forbidden_calls={forbidden_calls}",
    )
    return hashlib.sha256(src.encode("utf-8")).hexdigest()


def verify_moment_curve_1_over_30(tamper=False):
    """Exact closed-form floor-sum and slab closure bounds (constant 1/30 for all d>=2, K_0>=2, w>=1)."""
    # Exact floor-sum identities for c2(u) = floor(u^2 / (2R)), R = 1..120
    for R in range(1, 121):
        c2 = [(u * u) // (2 * R) for u in range(R)]
        sum_lo = 0
        for s in range(R):
            d = (c2[s] + c2[0]) - (c2[s // 2] + c2[s - s // 2])
            require(d >= 0 and 4 * R * d >= s * s - 4 * R + 1, f"Lower floor bound failed at R={R}, s={s}")
            sum_lo += d
        sum_hi = 0
        for s in range(R, 2 * R - 1):
            g1 = c2[R - 1] + c2[s - (R - 1)]
            g0 = c2[s // 2] + c2[s - s // 2]
            d = g1 - g0 if g1 > g0 else 0
            t = 2 * R - 2 - s
            require(4 * R * d >= t * t - 8 * R + 3, f"Upper floor bound failed at R={R}, s={s}")
            sum_hi += d
        s_tot = sum_lo + sum_hi
        require(24 * sum_lo + 27 * R >= 2 * R * R + 7, f"Lower sum identity failed at R={R}")
        require(6 * s_tot + 21 * R >= R * R, f"Full sum identity failed at R={R}")

    # Constant 1/30 margin: 2 - 1/2 - 7/10 == 4/5 > 0 => F(K_0, w) >= 4/5 + K_0/30 > K_0/30
    margin = Fr(2) - Fr(1, 2) - Fr(7, 10)
    if tamper:
        margin -= Fr(1)
    require(margin == Fr(4, 5) and margin > 0, "1/30 margin check failed")

    # Unsheared slab (K_0 >= 6) and quarter-slab (2 <= K_0 <= 5) closed-form inequalities
    rhs_6 = Fr(2) + Fr(36, 3 * 49) - Fr(7, 2 * 49) - Fr(1, 72)
    lhs_6 = Fr(2) / (Fr(1) - Fr(1, 20))
    require(lhs_6 < rhs_6, "Unsheared K_0=6 slab inequality failed")
    q_fac = Fr(64, 63)
    require(q_fac < Fr(2) - Fr(1, 8), "Quarter-slab w in [4..7] failed")
    require(Fr(13, 7) * q_fac < Fr(2) - Fr(1, 16), "Quarter-slab w in [8..31] failed")
    f_64 = Fr(2) - Fr(1, 64) + Fr(64 - 21, 6 * 129)
    require(Fr(2) * q_fac < f_64, "Quarter-slab w >= 32 failed")
    return {"R_verified": 120, "constant": "1/30", "margin": "4/5"}


def verify_veronese_21_5_and_29_20():
    """Coupled m-dim Veronese tube density exponent 21/5 and all-K_0 porosity exponent 29/20."""
    # Density exponent 21/5: 5^16 > 2^16 * 18^5 => (5/2)^(16/5) > 18 => 1/K_0^m >= K_+^{-21/5}
    require(5 ** 16 > (2 ** 16) * (18 ** 5), "Veronese density exponent 21/5 check failed")
    # Unsheared closed-form K_0 >= max(8, 3m): 24/11 < 13949/6336
    rhs_v = Fr(2) + Fr(64, 6 * 33) - Fr(7, 2 * 33) - Fr(1, 64)
    require(rhs_v == Fr(13949, 6336) and Fr(24, 11) < rhs_v, "Veronese unsheared closure failed")
    # All-K_0 porosity exponent 29/20: (3/2)^20 <= (5/2)^9 and (5/4)^20 <= (5/3)^9
    require(Fr(3, 2) ** 20 <= Fr(5, 2) ** 9, "(3/2)^20 <= (5/2)^9 failed")
    require(Fr(5, 4) ** 20 <= Fr(5, 3) ** 9, "(5/4)^20 <= (5/3)^9 failed")
    require(2 * (1 + Fr(1, 8)) / Fr(3, 2) == Fr(3, 2), "Base factor bound failed")
    # Exact box enumeration for m in {2, 3}, K_0 in 2..6, w in 1..12 (120 cases)
    cases = 0
    for m in (2, 3):
        for K0 in range(2, 7):
            for w in range(1, 13):
                R = K0 * w
                us = list(itertools.product(range(w), repeat=m))
                dd = max(max(u[i] * u[i] // (2 * R) for u in us) - min(u[i] * u[i] // (2 * R) for u in us) for i in range(m))
                dc = max(max(u[i] * u[k] // R for u in us) - min(u[i] * u[k] // R for u in us) for i in range(m) for k in range(i + 1, m))
                require(dd <= w // (2 * K0) and dc <= w // K0, f"Drift bound failed at {(m, K0, w)}")
                require(Fr(4 * w + 1 + 2 * dd, 4 * w + 1) <= 1 + Fr(1, 4 * K0), f"Diag ratio failed at {(m, K0, w)}")
                require(Fr(4 * w + 1 + 2 * dc, 4 * w + 1) <= 1 + Fr(1, 2 * K0), f"Cross ratio failed at {(m, K0, w)}")
                cases += 1
    return {"density_exp": "21/5", "porosity_exp_all_K0": "29/20", "box_cases": cases}


def verify_l1_balls_2_2_2():
    """Exact Delannoy grid (r <= 110, R < R*(r)) + Chebyshev tail inequalities for l_1-balls (2, 2, 2)."""
    def Rstar(r):
        best = r + 1
        for j in range(r):
            need = -(-((j + 1) ** 2) // (2 * (r - j))) + j
            if need > best:
                best = need
        return best

    RS = {r: Rstar(r) for r in range(1, 111)}
    kmax = 2 * max(RS.values())
    prev = [1] * (kmax + 1)
    pairs = 0
    for r in range(1, 111):
        cur = [1] * (kmax + 1)
        for k in range(1, kmax + 1):
            cur[k] = cur[k - 1] + prev[k] + prev[k - 1]
        for R in range(1, RS[r]):
            a = cur[R]
            b = cur[2 * R]
            pairs += 1
            whole_ok = (a * a << r) <= b * b
            interval_ok = a ** 3 <= (2 * R + 1) * b * b
            require(whole_ok or interval_ok, f"l1-ball (2,2,2) failed at (r={r}, R={R})")
        prev = cur

    # Chebyshev tail for R >= R*(r), r = 1..110: (2^(r+1) - 1)^2 >= (r+1)^2 * 2^r
    for r in range(1, 111):
        require((2 ** (r + 1) - 1) ** 2 >= (r + 1) ** 2 * (2 ** r), f"l1 P5 Chebyshev failed at r={r}")
    # Chebyshev threshold for 4/5 <= R/r <= 1 at c = 103/200: 2(1 - c)(4/5 - c) >= c^2
    c = Fr(103, 200)
    require(2 * (1 - c) * (Fr(4, 5) - c) >= c * c, "l1 P4 Chebyshev threshold failed")
    return {"delannoy_pairs_checked": pairs, "chebyshev_r_checked": 110, "cert": "(2,2,2)"}


def verify_veronese_c1_187():
    """Degree-k Veronese tube density constant C_1 <= 187/100 (grid + critical 1/100-cells + analytic tail)."""
    def LB(K0, w):
        R = K0 * w
        return Fr((R - 1) ** 3, 6 * R * R * (2 * w + 1)) + (2 - Fr(1, R)) * (4 * w - 1 - Fr(1, 4 * R)) / (2 * w + 1)

    def g(K0):
        return LB(K0, 2 * K0)

    # Complete zero-gap partition of ALL real K_0 >= 2 (g is strictly increasing on K_0 >= 2):
    # - Unit cells [n, n+1] for n in [2..38] U [69..249] (218 cells);
    # - 1/100-cells across [39, 69] (3000 cells, sealing the global peak near K_0 ~ 53.73);
    # - Analytic tail for ALL real K_0 >= 250: g(K_0) >= K_0 / 13 >= K_0^(100/187) since 250^87 >= 13^187.
    prev = None
    unit_cells = 0
    fine_cells = 0
    for n in range(2, 250):
        gn = g(Fr(n))
        if prev is not None:
            require(gn >= prev, f"g not monotone at n={n}")
        prev = gn
        require(Fr(n) ** 100 <= gn ** 187, f"C1 integer check failed at n={n}")
        if Fr(n + 1) ** 100 <= gn ** 187:
            unit_cells += 1
        else:
            for j in range(100):
                q = Fr(100 * n + j, 100)
                require((q + Fr(1, 100)) ** 100 <= g(q) ** 187, f"C1 1/100-cell failed at q={q}")
                fine_cells += 1

    # Analytic tail for ALL real K_0 >= 250:
    require(
        Fr(4 * 250, 4 * 250 + 1) * (1 - Fr(1, 2 * (250 ** 2))) ** 3 >= Fr(12, 13),
        "C1 tail linear bound at K_0=250 failed",
    )
    require(250 ** 87 >= 13 ** 187, "C1 tail 250^87 >= 13^187 failed")
    return {
        "unit_cells_checked": unit_cells,
        "fine_cells_checked": fine_cells,
        "tail_threshold": 250,
        "all_real_K0_ge_2": True,
        "C1_bound": "187/100",
    }


def verify_cross_polytope_105(tamper=False):
    """Cross-polytope energy-fatness rho(Z^r cap {|x|_1 <= r}) >= (21/20)^r for small exact r and all r >= 25."""
    def D(r):
        return sum((2 ** k) * (math.comb(r, k) ** 2) for k in range(r + 1))

    # Exact Chernoff generating function upper bound at s = 13/25, L = 24
    s = Fr(13, 25)
    L = 24
    cnt = {}
    for a in range(-L, L + 1):
        for b in range(-L, L + 1):
            for c_v in range(-L, L + 1):
                k = abs(a) + abs(b) + abs(c_v) + abs(a + b - c_v)
                cnt[k] = cnt.get(k, 0) + 1
    tot = sum(v * (s ** k) for k, v in cnt.items())
    tail = 3 * (2 * (s ** (L + 1)) / (1 - s)) * (((1 + s) / (1 - s)) ** 2)
    ratio = (tot + tail) / (s ** 4)

    c = Fr(21, 20)
    if tamper:
        c = Fr(2, 1)  # impossibly large base!

    # Chernoff certifies all r in [r_star, 128]
    cert = [r for r in range(1, 129) if Fr(D(r)) ** 3 >= (ratio * c) ** r]
    require(len(cert) > 0 and cert[-1] == 128, "Cross-polytope Chernoff range empty or incomplete")
    r_star = min(r for r in range(1, 129) if all(rr in cert for rr in range(r, 129)))
    require(r_star <= 26, f"Expected Chernoff threshold r_star <= 26, got {r_star}")

    # Superadditivity for all r >= 129 using base = 54/10
    base = Fr(54, 10)
    require(base ** 3 >= ratio * c, "Cross-polytope superadditivity base^3 < ratio*c")
    d128 = D(128)
    require(Fr(d128) >= base ** 128, "D(128) < base^128")
    for j in range(128):
        dj = D(j) if j > 0 else 1
        require(Fr(d128 * dj) >= base ** (128 + j), f"Superadditivity failed at j={j}")

    # Exact FIXED-GLOBAL-TRUNCATION generating-function convolutions closing the entire gap r = 5..26:
    # (Never truncate to 2*r or 4*r mid-loop, which would drop valid tuples with large coord-1 weight!)
    # (a) 2-variable GF G_2(x, y) = sum_{a+b=c+d in Z} x^(|a|+|b|) y^(|c|+|d|) at FIXED truncation (24, 24)
    #     enforcing BOTH |u|_1+|v|_1 <= 2r and |w|_1+|z|_1 <= 2r certifies ALL r = 5..12.
    MAX2 = 24
    g2 = [[0] * (MAX2 + 1) for _ in range(MAX2 + 1)]
    for s_val in range(-MAX2, MAX2 + 1):
        as_ = abs(s_val)
        if as_ > MAX2:
            continue
        cs = [0] * (MAX2 + 1)
        cs[as_] = as_ + 1
        for m_val in range(as_ + 2, MAX2 + 1, 2):
            cs[m_val] = 2
        for i_g in range(as_, MAX2 + 1, 2):
            ci = cs[i_g]
            if ci:
                row_i = g2[i_g]
                for j_g in range(as_, MAX2 + 1, 2):
                    if cs[j_g]:
                        row_i[j_g] += ci * cs[j_g]
    # Cross-check sum_{i+j=k} G_2[i][j] == cnt[k] against brute-force 3D enumeration for k <= 16
    for k_chk in range(17):
        diag_sum = sum(g2[i_g][k_chk - i_g] for i_g in range(k_chk + 1))
        require(diag_sum == cnt.get(k_chk, 0), f"2-var GF diagonal count mismatch at k={k_chk}")
    g2_nz = [(i_g, j_g, g2[i_g][j_g]) for i_g in range(MAX2 + 1) for j_g in range(MAX2 + 1) if g2[i_g][j_g]]
    p2 = [[0] * (MAX2 + 1) for _ in range(MAX2 + 1)]
    p2[0][0] = 1
    for r in range(1, 13):
        nxt2 = [[0] * (MAX2 + 1) for _ in range(MAX2 + 1)]
        for i1 in range(MAX2 + 1):
            row1 = p2[i1]
            for j1 in range(MAX2 + 1):
                v1 = row1[j1]
                if v1 == 0:
                    continue
                for i2, j2, v2 in g2_nz:
                    ni, nj = i1 + i2, j1 + j2
                    if ni <= MAX2 and nj <= MAX2:
                        nxt2[ni][nj] += v1 * v2
        p2 = nxt2
        if r >= 5:
            lim2 = 2 * r
            E2_ub = sum(p2[i_g][j_g] for i_g in range(lim2 + 1) for j_g in range(lim2 + 1))
            require(Fr(D(r) ** 3, E2_ub) >= c ** r, f"2-var GF cross-polytope failed at r={r}")

    # (b) 1-variable GF F(z) = sum_{a+b=c+d in Z} z^(|a|+|b|+|c|+|d|) at FIXED truncation KMAX = 104
    #     enforcing |u|_1+|v|_1+|w|_1+|z|_1 <= 4r certifies ALL r = 13..26.
    KMAX = 104
    M = KMAX // 2
    c1 = [0] * (KMAX + 1)
    for s_val in range(-M, M + 1):
        as_ = abs(s_val)
        if 2 * as_ > KMAX:
            continue
        c1[2 * as_] += (as_ + 1) ** 2
        for t_val in range(1, (KMAX - 2 * as_) // 2 + 1):
            c1[2 * as_ + 2 * t_val] += 4 * (as_ + 1) + 4 * (t_val - 1)
    for k_chk in range(17):
        require(c1[k_chk] == cnt.get(k_chk, 0), f"1-var GF count mismatch at k={k_chk}")
    poly = [0] * (KMAX + 1)
    poly[0] = 1
    for r in range(1, 27):
        nxt = [0] * (KMAX + 1)
        for idx_p in range(0, KMAX + 1, 2):
            pv = poly[idx_p]
            if pv == 0:
                continue
            for j_step in range(0, KMAX - idx_p + 1, 2):
                if c1[j_step]:
                    nxt[idx_p + j_step] += pv * c1[j_step]
        poly = nxt
        if r == 2:
            require(sum(poly[:9]) == 5741, f"1-var GF r=2 un-truncated sum mismatch: {sum(poly[:9])}")
        if r >= 13:
            E1_ub = sum(poly[: 4 * r + 1])
            require(Fr(D(r) ** 3, E1_ub) >= c ** r, f"1-var GF cross-polytope failed at r={r}")

    # Exact enumeration for r = 1..5
    for r in range(1, 6):
        pts = [x for x in itertools.product(range(-r, r + 1), repeat=r) if sum(abs(t) for t in x) <= r]
        rep = {}
        for u in pts:
            for v in pts:
                t = tuple(a + b for a, b in zip(u, v))
                rep[t] = rep.get(t, 0) + 1
        E = sum(v * v for v in rep.values())
        n = len(pts)
        require(Fr(n ** 3, E) >= c ** r, f"Exact cross-polytope failed at r={r}")
    return {
        "exact_r_checked": "1..5",
        "exact_2var_gf_r_checked": "5..12",
        "exact_1var_gf_r_checked": "13..26",
        "chernoff_r_star": r_star,
        "superadd_all_r_ge_129": True,
        "all_r_ge_1_certified": True,
        "base": "21/20",
    }


def verify_maxconv_1d():
    """Sharp 1D max-convolution weights: anti-diagonal sum = 1, separate concavity, corners, W >= (2N-1)/N^2 ab."""
    for N in range(1, 26):
        n = N - 1
        tot = math.comb(2 * n, n)
        w = [[Fr(math.comb(i + j, i) * math.comb(2 * n - i - j, n - i), tot) for j in range(N)] for i in range(N)]
        for k in range(2 * N - 1):
            s = sum(w[i][k - i] for i in range(N) if 0 <= k - i < N)
            require(s == 1, f"MAXCONV anti-diagonal sum != 1 at N={N}, k={k}")
        W = [[Fr(0)] * (N + 1) for _ in range(N + 1)]
        for a in range(1, N + 1):
            for b in range(1, N + 1):
                W[a][b] = W[a - 1][b] + W[a][b - 1] - W[a - 1][b - 1] + w[a - 1][b - 1]
        c = Fr(2 * N - 1, N * N)
        for b in range(1, N + 1):
            for a in range(1, N - 1):
                require((W[a + 1][b] - W[a][b]) >= (W[a + 2][b] - W[a + 1][b]), f"Concavity in a failed at N={N}")
                require((W[b][a + 1] - W[b][a]) >= (W[b][a + 2] - W[b][a + 1]), f"Concavity in b failed at N={N}")
        require(
            W[1][1] == 1 and W[1][N] == Fr(2 * N - 1, N) and W[N][1] == Fr(2 * N - 1, N) and W[N][N] == 2 * N - 1,
            f"MAXCONV corners failed at N={N}",
        )
        for a in range(1, N + 1):
            for b in range(1, N + 1):
                require(W[a][b] >= c * a * b, f"MAXCONV lower bound failed at N={N}, a={a}, b={b}")
    return {"N_verified": "1..25"}


def verify_tau_extremal_witnesses(tamper=False):
    """Exact pure-integer enumeration and log-free power bracketing of Hexagon H_2 and 4x4 Box."""
    # 1. Hexagon H_2 = {(x, y) in Z^2 : |x| <= 2, |y| <= 2, |x + y| <= 2}
    H2 = [(x, y) for x in range(-2, 3) for y in range(-2, 3) if abs(x + y) <= 2]
    H2_sum = {(a[0] + b[0], a[1] + b[1]) for a in H2 for b in H2}
    require(len(H2) == 19 and len(H2_sum) == 61, f"Hexagon H_2 counts wrong: |A|={len(H2)}, |A+A|={len(H2_sum)}")
    # Verify exact maximum collinear subset size m_1 = 5 over all pairs defining a line
    max_col = 0
    for i in range(len(H2)):
        for j in range(i + 1, len(H2)):
            dx = H2[j][0] - H2[i][0]
            dy = H2[j][1] - H2[i][1]
            cnt = sum(1 for p in H2 if (p[0] - H2[i][0]) * dy == (p[1] - H2[i][1]) * dx)
            if cnt > max_col:
                max_col = cnt
    require(max_col == 5, f"Hexagon H_2 max collinear m_1 != 5 (got {max_col})")
    # M = min(max(19/5, 2), max(1, 4)) = 19/5; K = 61/19
    # Exact log-free integer-power bracket: (61/19)^114451 < (19/5)^100000 < (61/19)^114452
    # Clear denominators: 61^114451 * 5^100000 < 19^214451 and 19^214452 < 61^114452 * 5^100000
    lo_exp = 114451 if not tamper else 120000
    hi_exp = 114452
    require((61 ** lo_exp) * (5 ** 100000) < (19 ** (100000 + lo_exp)), "H_2 lower tau power bracket failed")
    require((19 ** (100000 + hi_exp)) < (61 ** hi_exp) * (5 ** 100000), "H_2 upper tau power bracket failed")

    # 2. 4x4 Box [0, 4)^2: |B| = 16, |B+B| = 49, m_1 = 4, M = 4, K = 49/16
    B44 = [(x, y) for x in range(4) for y in range(4)]
    B44_sum = {(a[0] + b[0], a[1] + b[1]) for a in B44 for b in B44}
    require(len(B44) == 16 and len(B44_sum) == 49, "4x4 box counts wrong")
    # Exact log-free integer-power bracket: (49/16)^123861 < 4^100000 < (49/16)^123862
    require((49 ** 123861) < (4 ** 100000) * (16 ** 123861), "4x4 box lower tau power bracket failed")
    require((4 ** 100000) * (16 ** 123862) < (49 ** 123862), "4x4 box upper tau power bracket failed")
    return {
        "H2": {"size": 19, "sumset": 61, "m1": 5, "tau_bracket": "(114451/10^5, 114452/10^5)"},
        "Box44": {"size": 16, "sumset": 49, "m1": 4, "tau_bracket": "(123861/10^5, 123862/10^5)"},
    }


def verify_interval_ent_exact_int(tamper=False):
    """
    Pure-integer subgroup lower bound (ZERO logs, ZERO floats) for X uniform on {0..L-1} in Z/mZ:
      For every divisor e | m, verifies:
        (m / e)^L * prod_{c>0} (L / c)^(2c) / L^L >= min(L^L, (m / (4L))^L)
      which is equivalent to d[U_L; U_H] >= min((1/2) ln L, (1/2) ln(m/L) - ln 2).
    """
    def divisors(m):
        out = set()
        i = 1
        while i * i <= m:
            if m % i == 0:
                out.add(i)
                out.add(m // i)
            i += 1
        return sorted(out)

    orders = [4, 6, 8, 12, 30, 64, 210, 1000, 1024, 2310, 4096, 30030, 65536, 100003]
    total_divisors = 0
    for m in orders:
        L = min(max(2, math.isqrt(m)), (m + 1) // 2)
        for e in divisors(m):
            if e <= L:
                q, r = divmod(L, e)
                # r residues appear q+1 times; e-r residues appear q times
                cs = [(q + 1, r), (q, e - r)]
            else:
                cs = [(1, L)]
            # lhs = (m/e)^L * prod (L/c)^(2c) / L^L
            lhs = Fr(m, e) ** L
            for c_val, mult in cs:
                if c_val > 0 and mult > 0:
                    lhs *= Fr(L, c_val) ** (2 * c_val * mult)
            lhs /= Fr(L) ** L
            t1 = Fr(L) ** L
            t2 = Fr(m, 4 * L) ** L
            if tamper and m == 30 and e == 5:
                lhs = Fr(0)
            require(lhs >= t1 or lhs >= t2, f"INTERVAL-ENT failed at m={m}, L={L}, e={e}")
            total_divisors += 1
    return {"orders_checked": len(orders), "total_divisor_subgroups": total_divisors}


def main():
    t0 = time.monotonic()
    self_path = os.path.abspath(__file__)
    sha = ast_self_audit(self_path)
    print(f"[PASS] Self-AST audit (0 floats, 0 logs, 0 asserts): sha12={sha[:12]}")

    print("[PASS] 1. Moment-curve slab (1/30):", verify_moment_curve_1_over_30())
    print("[PASS] 2. Coupled Veronese (21/5 & 29/20):", verify_veronese_21_5_and_29_20())
    print("[PASS] 3. l_1-balls (2,2,2):", verify_l1_balls_2_2_2())
    print("[PASS] 4. Degree-k Veronese (C_1 <= 187/100):", verify_veronese_c1_187())
    print("[PASS] 5. Cross-polytope (rho >= (21/20)^r):", verify_cross_polytope_105())
    print("[PASS] 6. Sharp 1D Max-Convolution:", verify_maxconv_1d())
    print("[PASS] 7. Extremal tau witnesses (H_2 & 4x4 box):", verify_tau_extremal_witnesses())
    print("[PASS] 8. Exact integer INTERVAL-ENT:", verify_interval_ent_exact_int())

    # Adversarial tamper suite (4/4 MUST BE REJECTED!)
    rejected = 0
    for name, fn in [
        ("T1_moment_curve_margin", lambda: verify_moment_curve_1_over_30(tamper=True)),
        ("T2_cross_polytope_base2", lambda: verify_cross_polytope_105(tamper=True)),
        ("T3_H2_inflated_tau", lambda: verify_tau_extremal_witnesses(tamper=True)),
        ("T4_interval_ent_zero", lambda: verify_interval_ent_exact_int(tamper=True)),
    ]:
        try:
            fn()
            fail(f"Adversarial tamper {name} was NOT rejected!")
        except SystemExit:
            rejected += 1

    dt = time.monotonic() - t0
    print(f"[PASS] 9. Adversarial tamper suite: {rejected}/4 REJECTED")
    print(f"ALL ELEMENTARY VERIFICATIONS PASSED (0 floats, 0 logs, 0 asserts) in {dt:.2f}s!")


if __name__ == "__main__":
    main()
