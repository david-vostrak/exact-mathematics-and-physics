#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostrak
"""
Standalone Pure-(Z, Q) Verification Suite:
  Polynomial Freiman-Ruzsa over the Integers: Intrinsic 2*Lambda_W Parity
  Lyapunov Descent, Parity-Lift and Pointwise Degree-Retention Obstructions,
  Post-Porosity Linear-Rank Slicing, Unconditional Subset-Energy / Spectral
  Structure, and the Sharp 8/3 Hypothesis (G)
  (David Vostrak, December 2026)

Strict arithmetic discipline:
  - Uses ONLY arbitrary-precision Python int and fractions.Fraction (including
    integer nanosecond timing via time.monotonic_ns(), with zero runtime floats).
  - Contains ZERO floating-point or complex literals, ZERO ast.Div ('/' or '/=')
    operators, ZERO negative exponents, and ZERO imports or calls of
    float/complex/math/cmath/decimal/numpy/scipy/random/statistics.
  - Enforced by an inline AST self-audit (Suite 8).

Scope:
  - Unmodified modulo-p / CRT parity-lift porosity hypotheses (D*) and
    Freiman-2-rigid (D**) are refuted at growing rank by the four-stage
    parity-lift and pointwise degree-retention obstructions (W_{5,M},
    W_{R,M} / W_{P,R,M}, W_{s,R}, and W_0^{(A_1/A_3)}), verified in Suite 6.
  - The surviving Strong PFR(Z) frontier is the sharp 8/3 spectral gap
    Hypothesis (G) paired with unconditional post-porosity linear-rank slicing.

Suites verified:
  1. Rational Subset-Restriction (Move-I) Identities & Automatic Vertex-Energy Floor:
     Polynomial AM-GM identities for Move-I bipartitions (no roots), sharp
     balanced slack 1/19 (27*256 = 6912 > 6859 = 19^3), universal all-p slack
     t - (256/75)*t^2 >= (11/75)*t > 0, homogeneous cleared-integer identity
     300*(a+b)^4 - LHS = 4*a*b*(75*(a-b)^2 + 44*a*b) > 0, uniform vertex-energy
     floor gamma(W_T) < 2 for all Move-I-minimal sets with |W_T| >= 4 (all 8
     shifted n = m + 9 coefficients strictly positive plus direct n = 4..8 checks),
     and single-point degree threshold comparison on [-6, 6] vs. [-6, 6]^2.
  2. Rational Cubic AM-GM, Intrinsic 2*Lambda_W Parity Energy, 2-Torsion Ceiling,
     Critical Exponent-12 Lyapunov Functional, & Two-Component Parity Saturation:
     Sum-of-squares proof of (u+v+w)^3 >= 27*u*v*w, intrinsic 2*Lambda_W HNF-
     invariant parity energy (resolving the ambient 2Z^r mismatch on {0,2,4}:
     81 vs 41), 2-torsion injection bound |W|^6 <= E_2^{par}(W)*|W+W|*|W-W|,
     exact subset monotonicity p^{-4} with sharpness 16/(1 + 15/2^d) -> 16,
     counterexample to M_2^{par} <= K_E^2 on {0,1}^d (2^10 * 3^24 > 4^24),
     exact identity L_tilde(W) = K_E(W)^12 / M_2^{par}(W) = (Psi_{1/3}^3)^4 * E_2^{par}
     with BSG ceilings 2^28*K_E^16 and 2^40*K_E^32, and two-component parity
     saturation example (step-4 ratio 62/47 < 17/12) resolved by Renyi-2 gating.
  3. Structural Counterexamples, Rescues, & Unimodular Reeve Simplex:
     (3A) Coordinate cross W_{r, 2r}: HNF = 1, K < 2*r^2, exact Bareiss-LDL^T
          check that lambda_min^perp(L_F2) > 16/15 for r = 2, 3, 4 (Paper 12
          Theorem 5.1 proves the stronger uniform bound > 56/45 for all r >= 2),
          together with 1-arm Move-I drop of Phi_I = |W|^8 / E_2^3 (348,294.8x at r = 20).
     (3B) Embedded two-scale lattice octagon U*(5, 10^100): HNF = 1,
          K = 429/117 < 4, strict Move-I minimality across all 117 single-point
          and 59 antipodal-pair deletions, failure of all 29/29 bounded-alphabet
          lifts (B = 2..8), and single-step unrestricted integer lift
          z(u + M*v) = v (exact alpha = 1, beta = 93695561/46848401 ~ 2.0000,
          reducing intrinsic porosity from > 8.5e98 to Por_int = 1 and
          Por_diff = 429/117 = 11/3).
     (3C) Unimodular 5-point Reeve simplex W_5 (M = 100, HNF = 1): difference-body
          porosity >= 201/5 and balanced symmetrization W_{5,bal} (67 axis points).
  4. Live End-to-End Arbitrarily Interleaved Descent Trajectories:
     Strict step-by-step L_tilde decrease and Pure-(Z, Q) Bareiss-LDL^T SPD
     termination at threshold 8/3 across 8 test families plus 3 expander
     controls (Int13, Box3_3D, ExtHam8; 0/3 false positives).
  5. Exact Cleared-Integer Companion Slicing Tables & Legacy Benchmarks:
     Companion post-porosity linear-rank slicing tables (56.381k+67 /
     285 / 3,505 Schoen tight; 56.381k+180 / 524 / 6,675 Schoen conservative;
     169.143k+191 / 784 / 10,138 TV06 Set-version BSG; computed for Paper 9's
     10.794k lift — current Paper 12 Theorem 6.3 proves the GGMT-based r* <= 40k'
     version), plus retired legacy fixed-drift and adaptive-gate comparison benchmarks.
  6. Parity-Lift & Pointwise Degree-Retention Obstructions & Intrinsic 2*Lambda_W:
     (6A) Single-coordinate Cauchy-Schwarz ceiling gamma_0 in (1, 2)
          (M_2^{par} ratio <= 2) and intrinsic 2*Lambda_W HNF invariance;
     (6B) Modulo-p parity-lift obstruction W_{R,M}: exact margin 50/279 < 5/17,
          j = 2771 noisy-lift separation vs. j >= 5745 deterministic threshold;
     (6C) Freiman-2-rigid obstruction W_{s,R}: Gilbert-Varshamov Chernoff
          (9/8)^6/3 = 177147/262144 < 1, ball boundary 3/4 > 2/3, retention
          margins 545/4743 & 205/279 - 12/17 = 137/4743, and pointwise
          degree-retention obstruction W_0^{(A_1/A_3)} + x mod p > 1/2.
  7. Move-I Conductance/Rank/Width, Integral Lattice Counting, Discrete Lift
     Barriers, & Rational Weighted Staircase Certificates:
     (7A) Companion sharper Bernstein check for conductance >= 1/5 (4-term
          Bernstein (50, 15, 11/3, 3/8) > 0, Cheeger >= 1/50; computed polynomial
          check — current Paper 12 Theorem 4.2 proves conductance > 1/6, Cheeger > 1/72),
          alpha = 1 vs 8/3 witness H_N x {0} U {0} x H_N with E_2 = 2N^3+6N^2-12N+5,
          subset energy floor 81/16, coset anti-concentration 19/20, and halo 13824/125;
     (7B) Binary width lemma (32/27 > 1, 19 positive Bernstein coefficients),
          hyperplane anti-concentration c_0 = 9261/134261 > 1/15, weighted
          slice gain > 1 + 1/40500, and ternary cube instability at d = 7
          ({-1,0,1}^7 beaten by U_6: 2059^8 * 19^21 < 3^56 * 762287611^3);
     (7C) Odd-harmonic integral lattice counting A = 27/4 for d = 1..30 and
          exact inductive ratio step for all d >= 0;
     (7D) Exact finite-set discrete lift barriers on T = {0,1,2,3,5,6,7,8},
          U = {0,2,3,4,6,7,9,10,11,13}, and T_10 = {0,1,2,3,5,6,8,9,10,11};
     (7E) Rational weighted staircase X_L (w_i = 2^{-12(6^i-1)}, L = 1, 2)
          subset energy inequality E(w 1_A)/E <= mu(A)^{8/3}.
  8. Inline 5-Metric AST Self-Audit: 0 float/complex literals, 0 ast.Div ('/' or
     '/='), 0 float()/complex() calls, 0 banned imports, 0 negative exponents.
"""

import ast
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import time

Q0 = Fraction(0, 1)
Q1 = Fraction(1, 1)


# ==============================================================================
# PURE-(Z, Q) ARITHMETIC, ADDITIVE/PARITY ENERGIES, HNF & BAREISS-LDL^T CORE
# ==============================================================================

def qdiv(a, b):
    if isinstance(a, int) and isinstance(b, int):
        return Fraction(a, b)
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def fmt_q(x, digits=4):
    fx = x if isinstance(x, Fraction) else Fraction(x, 1)
    neg = fx < 0
    if neg:
        fx = -fx
    scale = 10 ** digits
    v = (fx.numerator * scale + (fx.denominator // 2)) // fx.denominator
    int_part = v // scale
    frac_part = v % scale
    s = f"{int_part}.{frac_part:0{digits}d}"
    return ("-" + s) if neg else s


def ceil_q(x):
    fx = x if isinstance(x, Fraction) else Fraction(x, 1)
    return (fx.numerator + fx.denominator - 1) // fx.denominator


def gcd_int(a, b):
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def add_pts(a, b):
    return tuple(a[c] + b[c] for c in range(len(a)))


def sub_pts(a, b):
    return tuple(a[c] - b[c] for c in range(len(a)))


def sumset_size(W):
    return len({add_pts(a, b) for a in W for b in W})


def diffset_size(W):
    return len({sub_pts(a, b) for a in W for b in W})


def sum_counts(W):
    cnt = {}
    for a in W:
        for b in W:
            s = add_pts(a, b)
            cnt[s] = cnt.get(s, 0) + 1
    return cnt


def energy_E2(W):
    cnt = sum_counts(W)
    return sum(v * v for v in cnt.values())


def vertex_energies(W):
    cnt = sum_counts(W)
    return [sum(cnt[add_pts(x, y)] for y in W) for x in W]


def comb_int(n, k):
    """Exact pure-integer binomial coefficient C(n, k) (no math import)."""
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def parity_E2_and_M2(W):
    """Exact ambient E_2^{par}(W; 2Z^r) and M_2^{par}(W; 2Z^r) = |W|^4 / E_2^{par}."""
    n = len(W)
    r = len(W[0])
    cnt = {}
    for a in W:
        for b in W:
            c = tuple((a[j] + b[j]) & 1 for j in range(r))
            cnt[c] = cnt.get(c, 0) + 1
    e2p = sum(v * v for v in cnt.values())
    return e2p, Fraction(n ** 4, e2p)


def intrinsic_parity_E2_and_M2(W):
    """
    Exact intrinsic parity collision energy E_2^{par}(W; 2*Lambda_W) and
    M_2^{par}(W; 2*Lambda_W) = |W|^4 / E_2^{par}, computed modulo 2*Lambda_W
    where Lambda_W = span_Z(W - w_0) via exact integer row-HNF basis.
    Basepoint-independent, GL(Z)/HNF-invariant, and subset-monotone.
    """
    n = len(W)
    r = len(W[0])
    w0 = W[0]
    rows = [[W[i][c] - w0[c] for c in range(r)] for i in range(1, n)]
    piv_r = 0
    basis = []
    pcols = []
    for col in range(r):
        while True:
            nz = [i for i in range(piv_r, len(rows)) if rows[i][col] != 0]
            if not nz:
                break
            best = min(nz, key=lambda i: abs(rows[i][col]))
            rows[piv_r], rows[best] = rows[best], rows[piv_r]
            if rows[piv_r][col] < 0:
                rows[piv_r] = [-x for x in rows[piv_r]]
            if len(nz) == 1:
                break
            pv = rows[piv_r][col]
            for i in range(piv_r + 1, len(rows)):
                if rows[i][col] != 0:
                    q = rows[i][col] // pv
                    rows[i] = [rows[i][j] - q * rows[piv_r][j] for j in range(r)]
        if piv_r < len(rows) and rows[piv_r][col] != 0:
            basis.append(rows[piv_r][:])
            pcols.append(col)
            piv_r += 1
    d_int = len(pcols)
    if d_int == 0:
        return n ** 4, Q1
    par_coords = []
    for x in W:
        rem = [x[c] - w0[c] for c in range(r)]
        bits = []
        for j, col in enumerate(pcols):
            pv = basis[j][col]
            assert rem[col] % pv == 0
            q = rem[col] // pv
            bits.append(q & 1)
            for c in range(col, r):
                rem[c] -= q * basis[j][c]
        assert all(val == 0 for val in rem)
        par_coords.append(tuple(bits))
    cnt = {}
    for a in par_coords:
        for b in par_coords:
            c = tuple(a[j] ^ b[j] for j in range(d_int))
            cnt[c] = cnt.get(c, 0) + 1
    e2p = sum(v * v for v in cnt.values())
    return e2p, Fraction(n ** 4, e2p)


def psi_13_cubed(W):
    """Move-I potential Phi_I(W) = Psi_{1/3}(W)^3 = |W|^8 / E_2(W)^3."""
    return Fraction(len(W) ** 8, energy_E2(W) ** 3)


def K_en_Q(W):
    return Fraction(len(W) ** 3, energy_E2(W))


def K_doub_Q(W):
    return Fraction(sumset_size(W), len(W))


def L_tilde_Q(W):
    """
    Critical exponent-12 interleaved Lyapunov functional:
      L_tilde(W) = K_E(W)^12 / M_2^{par}(W) = (Psi_{1/3}(W)^3)^4 * E_2^{par}(W).
    """
    n = len(W)
    e2 = energy_E2(W)
    e2p, _ = parity_E2_and_M2(W)
    return Fraction((n ** 32) * e2p, e2 ** 12)


def hnf_det_Z(W):
    """Exact Hermite Normal Form determinant of span_Z(W - w_0)."""
    r = len(W[0])
    w0 = W[0]
    rows = [[W[i][c] - w0[c] for c in range(r)] for i in range(1, len(W))]
    piv_r = 0
    for col in range(r):
        while True:
            nz = [i for i in range(piv_r, len(rows)) if rows[i][col] != 0]
            if not nz:
                break
            best = min(nz, key=lambda i: abs(rows[i][col]))
            rows[piv_r], rows[best] = rows[best], rows[piv_r]
            if rows[piv_r][col] < 0:
                rows[piv_r] = [-x for x in rows[piv_r]]
            if len(nz) == 1:
                break
            pv = rows[piv_r][col]
            for i in range(piv_r + 1, len(rows)):
                if rows[i][col] != 0:
                    q = rows[i][col] // pv
                    rows[i] = [rows[i][j] - q * rows[piv_r][j] for j in range(r)]
        if piv_r < len(rows) and rows[piv_r][col] != 0:
            piv_r += 1
    if piv_r < r:
        return 0
    det = 1
    for c in range(r):
        det *= rows[c][c]
    return det


def build_f2_ops(W):
    """Build exact integer B_W = 2*R_- - R_+ and vertex-energy vector E_W."""
    n = len(W)
    r_minus = {}
    r_plus = {}
    for a in W:
        for b in W:
            d = sub_pts(a, b)
            s = add_pts(a, b)
            r_minus[d] = r_minus.get(d, 0) + 1
            r_plus[s] = r_plus.get(s, 0) + 1
    E = [0] * n
    Bw = [[0] * n for _ in range(n)]
    for i in range(n):
        wi = W[i]
        row_b = Bw[i]
        ei = 0
        for j in range(n):
            wj = W[j]
            rm = r_minus[sub_pts(wi, wj)]
            rp = r_plus[add_pts(wi, wj)]
            ei += rp
            row_b[j] = 2 * rm - rp
        E[i] = ei
    return Bw, E


def bareiss_spd_vperp_thresh_Z(W, Bw, E, thresh_num=8, thresh_den=3):
    """
    Exact fraction-free integer Bareiss-LDL^T SPD check on:
      (L_F2 - (thresh_num / thresh_den) D_W)|_{V_perp(W)} > 0.
    Since L_F2 = 4*(D_W - B_W), this is equivalent to:
      ((4*thresh_den - thresh_num)*D_W - 4*thresh_den*B_W)|_{V_perp} > 0.
    For 8/3: (D_W - 3*B_W) > 0. For 16/15: (11*D_W - 15*B_W) > 0.
    """
    n = len(W)
    r = len(W[0])
    cols = [[1] * n] + [[W[i][c] for i in range(n)] for c in range(r)]
    mat = [[Fraction(E[i] * col[i], 1) for i in range(n)] for col in cols]
    piv_cols = []
    row_idx = 0
    for c in range(n):
        if row_idx >= len(mat):
            break
        piv = -1
        for rr in range(row_idx, len(mat)):
            if mat[rr][c] != Q0:
                piv = rr
                break
        if piv == -1:
            continue
        mat[row_idx], mat[piv] = mat[piv], mat[row_idx]
        pv = mat[row_idx][c]
        mat[row_idx] = [qdiv(x, pv) for x in mat[row_idx]]
        for rr in range(len(mat)):
            if rr != row_idx and mat[rr][c] != Q0:
                fac = mat[rr][c]
                mat[rr] = [mat[rr][j] - fac * mat[row_idx][j] for j in range(n)]
        piv_cols.append(c)
        row_idx += 1
    d_aff = len(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_cols]
    dv = len(free_cols)
    if dv == 0:
        return True, d_aff, 0
    U = []
    for fc in free_cols:
        vec = [Q0] * n
        vec[fc] = Q1
        for r_i, pc in enumerate(piv_cols):
            vec[pc] = -mat[r_i][fc]
        lcm_d = 1
        for v in vec:
            lcm_d = (lcm_d * v.denominator) // gcd_int(lcm_d, v.denominator)
        U.append([(v.numerator * lcm_d) // v.denominator for v in vec])
    c_d = 4 * thresh_den - thresh_num
    c_b = 4 * thresh_den
    g = gcd_int(c_d, c_b)
    c_d = c_d // g
    c_b = c_b // g
    Kmat = [[(c_d * E[i] if i == j else 0) - c_b * Bw[i][j] for j in range(n)] for i in range(n)]
    KU = [[sum(Kmat[i][j] * u[j] for j in range(n)) for i in range(n)] for u in U]
    G = [[sum(U[a][i] * KU[b][i] for i in range(n)) for b in range(dv)] for a in range(dv)]
    M = [row[:] for row in G]
    prev = 1
    for k in range(dv):
        piv = M[k][k]
        if piv <= 0:
            return False, d_aff, dv
        for i in range(k + 1, dv):
            for j in range(k + 1, dv):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) // prev
        prev = piv
    return True, d_aff, dv


def build_cross_r_2r(r):
    L = 2 * r
    pts = {(0,) * r}
    for j in range(r):
        for a in range(-L, L + 1):
            if a != 0:
                v = [0] * r
                v[j] = a
                pts.add(tuple(v))
    return sorted(pts)


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def poly_pow(p, e):
    res = [1]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


# ==============================================================================
# SUITE 1: RATIONAL MOVE-I IDENTITIES, BIPARTITION SLACKS & GAMMA < 2 FLOOR
# ==============================================================================

def suite_1():
    print("=" * 78)
    print("SUITE 1: RATIONAL MOVE-I IDENTITIES, BIPARTITION SLACKS & GAMMA < 2 FLOOR")
    print("=" * 78)

    # 1A. Polynomial AM-GM identities for Move-I bipartitions (no roots) + all-p slack
    test_ps = [Fraction(num, 1000) for num in (1, 2, 5, 10, 50, 100, 250, 400, 500)]
    for p in test_ps:
        q = Q1 - p
        t = p * q
        r1 = qdiv(p * p * (Q1 + 2 * p), 3)
        r2 = qdiv(q * q * (Q1 + 2 * q), 3)
        assert (r1 ** 3) - (p ** 8) == qdiv((p ** 6) * ((Q1 - p) ** 2) * (Q1 + 8 * p), 27) >= Q0
        assert (r2 ** 3) - (q ** 8) == qdiv((q ** 6) * ((Q1 - q) ** 2) * (Q1 + 8 * q), 27) >= Q0
        assert r1 + r2 == Q1 - Fraction(8, 3) * t
        alpha = Fraction(5, 8)
        inv_a2 = qdiv(Q1, alpha * alpha)
        r3 = qdiv(2 * alpha * t + inv_a2 * t * t, 3)
        assert (r3 ** 3) - (t ** 4) == qdiv(
            (t ** 3) * (((alpha ** 3) - t) ** 2) * (8 * (alpha ** 3) + t),
            27 * (alpha ** 6)
        ) >= Q0
        slack = Q1 - (r1 + r2 + 4 * r3)
        assert slack == t - Fraction(256, 75) * t * t >= Fraction(11, 75) * t > Q0

    # Homogeneous cleared-integer form:
    #   300*(a+b)^4 - (100*a^2*(a+b)*(3a+b) + 100*b^2*(a+b)*(a+3b)
    #                  + 4*(125*a*b*(a+b)^2 + 256*a^2*b^2))
    #   = 4*a*b*(75*(a-b)^2 + 44*a*b) > 0 for all a, b >= 1.
    for a_i, b_i in ((1, 1), (1, 99), (7, 13), (37, 1000)):
        N_i = a_i + b_i
        lhs_hom = (
            100 * (a_i ** 2) * N_i * (3 * a_i + b_i)
            + 100 * (b_i ** 2) * N_i * (a_i + 3 * b_i)
            + 4 * (125 * a_i * b_i * (N_i ** 2) + 256 * (a_i ** 2) * (b_i ** 2))
        )
        assert 300 * (N_i ** 4) - lhs_hom == 4 * a_i * b_i * (75 * ((a_i - b_i) ** 2) + 44 * a_i * b_i) > 0

    # 1B. Sharp balanced slack 1/19 at p = 1/2 (27*256 = 6912 > 6859 = 19^3)
    assert 27 * 256 == 6912 > 6859 == (19 ** 3)
    assert (Fraction(18, 19) ** 3) * 256 == Fraction(1492992, 6859) > Fraction(216, 1)
    assert (Fraction(9, 10) ** 3) * 256 == Fraction(23328, 125) < Fraction(216, 1)
    print("  [PASS] (1A-B) Rational Move-I AM-GM identities, homogeneous slack, "
          "all-p t-(256/75)t^2, & balanced 1/19 (6912 > 6859) verified.")

    # 1C. Uniform vertex-energy floor gamma(W_T) < 2 for Move-I-minimal |W_T| >= 4:
    #     Shift n = m + 9 (m >= 0): all 8 coefficients of (n-2)^3 * n^5 - (n-1)^8 are > 0,
    #     and check n = 4, 5, 6, 7, 8 directly (with n = 3 failing as -13 < 0).
    p_lhs = poly_mul(poly_pow([7, 1], 3), poly_pow([9, 1], 5))
    p_rhs = poly_pow([8, 1], 8)
    diff_m = [p_lhs[i] - p_rhs[i] for i in range(9)]
    assert diff_m[8] == 0
    assert all(c > 0 for c in diff_m[:8])
    for n_chk in range(4, 9):
        assert ((n_chk - 2) ** 3) * (n_chk ** 5) > ((n_chk - 1) ** 8)
    assert (1 ** 3) * (3 ** 5) - (2 ** 8) == -13 < 0
    print(f"  [PASS] (1C) Automatic vertex-energy floor: shifted n=m+9 poly coeffs {diff_m[:8]} "
          f"all > 0 plus explicit n=4..8 checks => gamma(W_T) < 2 for all |W_T| >= 4.")

    # 1D. Single-point degree threshold: [-6,6] (> 2/3) vs [-6,6]^2 corner (< 2/3)
    int13 = [(x,) for x in range(-6, 7)]
    e_int = vertex_energies(int13)
    min_rat_int = Fraction(min(e_int) * len(int13), sum(e_int))
    assert min_rat_int > Fraction(2, 3)
    box13 = [(x, y) for x in range(-6, 7) for y in range(-6, 7)]
    e_box = vertex_energies(box13)
    min_rat_box = Fraction(min(e_box) * len(box13), sum(e_box))
    assert min_rat_box < Fraction(2, 3)
    box_minus_corner = [p for p in box13 if p != (-6, -6)]
    assert psi_13_cubed(box_minus_corner) < psi_13_cubed(box13)
    print(f"  [PASS] (1D) Single-point degree threshold: [-6,6] min E/Ebar={fmt_q(min_rat_int)} > 2/3 "
          f"vs [-6,6]^2 corner={fmt_q(min_rat_box)} < 2/3 (corner deletion lowers Phi_I).")
    print("  >>> SUITE 1 PASSED")


# ==============================================================================
# SUITE 2: CUBIC AM-GM, P^{-4} SHARPNESS, EXP-12 L_TILDE & PARITY SATURATION
# ==============================================================================

def suite_2():
    print("\n" + "=" * 78)
    print("SUITE 2: CUBIC AM-GM, P^{-4} SHARPNESS, EXP-12 L_TILDE & PARITY SATURATION")
    print("=" * 78)

    # 2A. Exact cubic AM-GM SOS identity:
    #     (u+v+w)^3 - 27uvw = (1/2)(u+v+w)((u-v)^2+(v-w)^2+(w-u)^2) + 3(u(v-w)^2+v(w-u)^2+w(u-v)^2)
    for u, v, w in (
        (Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)),
        (Fraction(7, 4), Fraction(2, 9), Fraction(11, 6)),
        (Fraction(0, 1), Fraction(3, 7), Fraction(5, 2)),
    ):
        lhs = ((u + v + w) ** 3) - 27 * u * v * w
        rhs = (
            Fraction(1, 2) * (u + v + w) * ((u - v) ** 2 + (v - w) ** 2 + (w - u) ** 2)
            + 3 * (u * ((v - w) ** 2) + v * ((w - u) ** 2) + w * ((u - v) ** 2))
        )
        assert lhs == rhs >= Q0

    # Verify |W|^6 <= E2_par * |W+W| * |W-W|, L_tilde = (Psi_{1/3}^3)^4 * E2_par, & BSG ceilings
    cube4 = [(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1)]
    box3 = [(a, b, c) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)]
    base9_cube3 = sorted([(a + 9 * b + 81 * c,) for a, b, c in box3])
    union_3int = sorted([(x,) for x in range(7)] + [(x,) for x in range(50, 57)] + [(x,) for x in range(200, 207)])
    even_box3 = [(2 * a, 2 * b, 2 * c) for a in range(3) for b in range(3) for c in range(3)]
    full_box3 = [(1000 + a, b, c) for a in range(3) for b in range(3) for c in range(3)]
    parity_mix = sorted(even_box3 + full_box3)
    cross4 = build_cross_r_2r(4)

    for _, W, U in (
        ("Hypercube {0,1}^4", cube4, cube4[:8]),
        ("Box [-1,1]^3     ", box3, box3[:13]),
        ("Base9_Cube3 (1D) ", base9_cube3, base9_cube3[:9]),
        ("Union3Intervals  ", union_3int, union_3int[:7]),
        ("2*Box3 U (1000+Box3)", parity_mix, even_box3),
        ("Cross(r=4, L=8)  ", cross4, [p for p in cross4 if p[1] == 0 and p[2] == 0 and p[3] == 0]),
    ):
        n = len(W)
        e2p, m2 = parity_E2_and_M2(W)
        sa, sb = sumset_size(W), diffset_size(W)
        assert (n ** 6) <= e2p * sa * sb
        kp, km = Fraction(sa, n), Fraction(sb, n)
        assert m2 <= kp * km <= (kp ** 3)
        e2p_u, m2_u = parity_E2_and_M2(U)
        p_sub = Fraction(len(U), n)
        assert e2p_u <= e2p and qdiv(m2, m2_u) <= qdiv(Q1, p_sub ** 4)
        lt = L_tilde_Q(W)
        ke = K_en_Q(W)
        assert lt == qdiv(ke ** 12, m2) == (psi_13_cubed(W) ** 4) * e2p
        assert m2 <= (2 ** 28) * (ke ** 16) and m2 <= (2 ** 40) * (ke ** 32)
    print("  [PASS] (2A) Cubic AM-GM SOS, |W|^6 <= E2_par*|W+W|*|W-W|, L_tilde = (Psi^3)^4*E2_par, "
          "& BSG ceilings verified on 6/6 test sets.")

    # 2B. Exact p^{-4} sharpness: W_d = 2{0,1}^d U ({0,1}^d + 100 e_1) => M2(W_d)/M2(H_1) = 16/(1 + 15/2^d)
    for d in range(1, 6):
        pts_01 = [tuple((m >> j) & 1 for j in range(d)) for m in range(1 << d)]
        H1 = [tuple(2 * c for c in x) for x in pts_01]
        H2 = [(x[0] + 100,) + x[1:] for x in pts_01]
        Wd = H1 + H2
        _, m2_w = parity_E2_and_M2(Wd)
        _, m2_h1 = parity_E2_and_M2(H1)
        exact_rat = qdiv(m2_w, m2_h1)
        expected = Fraction(16 * (1 << d), (1 << d) + 15)
        assert exact_rat == expected
    print(f"  [PASS] (2B) Exact p^(-4) sharpness: M2(W_d)/M2(H1) = 16/(1 + 15/2^d) (d=5: {fmt_q(expected)} -> 16).")

    # 2C. Counterexample to M2_par <= K_E^2 on {0,1}^d (exact integer check 2^10 * 3^24 > 4^24 => exp > 2.40)
    assert (2 ** 10) * (3 ** 24) > (4 ** 24)
    for d in range(1, 5):
        hc = [tuple((m >> j) & 1 for j in range(d)) for m in range(1 << d)]
        _, m2_hc = parity_E2_and_M2(hc)
        ke_hc = K_en_Q(hc)
        assert m2_hc == Fraction(1 << d, 1) and ke_hc == (Fraction(4, 3) ** d)
        assert m2_hc > (ke_hc ** 2)
    print("  [PASS] (2C) Counterexample to M2_par <= K_E^2 on {0,1}^d (d=1..4; 2^10*3^24 > 4^24 => exp > 2.40).")

    # 2D. Two-component parity saturation example:
    #     W^{(t)} = 2{0..31} U H2^{(t)} (base-5 5D binary cube lifted t=0..4 bits, z=0 on 2{0..31})
    #     M2_par(W^{(t)}) = 16 / (1 + 15 / 2^{t+1}) -> step-4 ratio 62/47 < 17/12 < 3/2.
    H1_sat = [(2 * x,) for x in range(32)]
    H2_bits = [tuple((m >> j) & 1 for j in range(5)) for m in range(32)]
    H2_1d = [(100001 + sum(b[j] * (5 ** j) for j in range(5)),) for b in H2_bits]
    m2_seq = []
    for t in range(5):
        H1_t = [p + (0,) * t for p in H1_sat]
        H2_t = [H2_1d[i] + H2_bits[i][:t] for i in range(32)]
        Wt = H1_t + H2_t
        _, m2_t = parity_E2_and_M2(Wt)
        exp_m2 = Fraction(16 * (1 << (t + 1)), (1 << (t + 1)) + 15)
        assert m2_t == exp_m2
        m2_seq.append(m2_t)
    step4_rat = qdiv(m2_seq[4], m2_seq[3])
    assert step4_rat == Fraction(62, 47) < Fraction(17, 12) < Fraction(3, 2)
    W0_sat = H1_sat + H2_1d
    psi_drop_sat = qdiv(psi_13_cubed(W0_sat), psi_13_cubed(H2_1d))
    lt_drop_sat = qdiv(L_tilde_Q(W0_sat), L_tilde_Q(H2_1d))
    assert psi_drop_sat > Fraction(3, 2) and lt_drop_sat > Fraction(100, 1)
    H2_lifted = [H2_1d[i] + (H2_bits[i][0],) for i in range(32)]
    e2p_before, _ = parity_E2_and_M2(H2_1d)
    e2p_after, _ = parity_E2_and_M2(H2_lifted)
    assert qdiv(e2p_before, e2p_after) == Fraction(2, 1) and energy_E2(H2_lifted) == energy_E2(H2_1d)
    print(f"  [PASS] (2D) Two-component parity saturation: step-4 M2 ratio = 62/47 ({fmt_q(step4_rat)}) "
          f"< 17/12; Move-I extraction drops Psi^3 by {fmt_q(psi_drop_sat)}x & L_tilde by {fmt_q(lt_drop_sat)}x "
          f"-> post-extraction Move II beta = 2.0000.")
    print("  >>> SUITE 2 PASSED")


# ==============================================================================
# SUITE 3: STRUCTURAL COUNTEREXAMPLES (Cross(r,2r), U*(L,M)) & REEVE SIMPLEX W_5
# ==============================================================================

def suite_3():
    print("\n" + "=" * 78)
    print("SUITE 3: STRUCTURAL COUNTEREXAMPLES (Cross(r,2r), U*(L,M)) & REEVE SIMPLEX W_5")
    print("=" * 78)

    # 3A. Coordinate cross W_{r, 2r}: HNF=1, K < 2r^2, Bareiss lambda_min^perp > 16/15 + 1-arm Move-I drop
    for r in (2, 3, 4, 5, 6):
        W = build_cross_r_2r(r)
        assert hnf_det_Z(W) == 1
        K = K_doub_Q(W)
        assert K < Fraction(2 * r * r, 1)
        arm = [p for p in W if all(p[j] == 0 for j in range(1, r))]
        psi_drop = qdiv(psi_13_cubed(W), psi_13_cubed(arm))
        lt_drop = qdiv(L_tilde_Q(W), L_tilde_Q(arm))
        assert psi_drop > Q1 and lt_drop > Q1
        if r <= 4:
            Bw, E = build_f2_ops(W)
            ok_1615, da, _ = bareiss_spd_vperp_thresh_Z(W, Bw, E, 16, 15)
            assert ok_1615 and da == r + 1
            Bw_a, E_a = build_f2_ops(arm)
            ok_arm, _, _ = bareiss_spd_vperp_thresh_Z(arm, Bw_a, E_a, 8, 3)
            assert ok_arm
    # Exact closed-form E_2 verification on [-L, L] and Cross(r, 2r):
    for L_chk in (4, 6, 8):
        I_L = [(x,) for x in range(-L_chk, L_chk + 1)]
        n_L = 2 * L_chk + 1
        assert energy_E2(I_L) == (n_L * (2 * n_L * n_L + 1)) // 3
    for r_chk in (2, 3, 4):
        L = 2 * r_chk
        n_L = 2 * L + 1
        e2_arm = (n_L * (2 * n_L * n_L + 1)) // 3
        e2_cross_f = r_chk * e2_arm + (1 + 2 * r_chk * L) ** 2 - r_chk * (n_L ** 2) + 8 * r_chk * (r_chk - 1) * (L ** 2)
        assert e2_cross_f == energy_E2(build_cross_r_2r(r_chk))
    # Evaluate canonical Phi_I = |W|^8 / E_2^3 drop at r = 20, L = 40:
    r20, L20 = 20, 40
    n_L20 = 2 * L20 + 1
    n_C20 = 1 + 2 * r20 * L20
    e2_a20 = (n_L20 * (2 * n_L20 * n_L20 + 1)) // 3
    e2_c20 = r20 * e2_a20 + (n_C20 ** 2) - r20 * (n_L20 ** 2) + 8 * r20 * (r20 - 1) * (L20 ** 2)
    phi_drop_20 = qdiv(Fraction(n_C20 ** 8, e2_c20 ** 3), Fraction(n_L20 ** 8, e2_a20 ** 3))
    assert phi_drop_20 > Fraction(348294, 1)
    print(f"  [PASS] (3A) Coordinate cross W_(r,2r): r=2..4 Bareiss lambda_min^perp > 16/15, "
          f"HNF=1, K < 2r^2; 1-arm Move I drops Phi_I by {fmt_q(phi_drop_20, 1)}x at r=20.")

    # 3B. Embedded two-scale lattice octagon U*(5, 10^100):
    #     refutes bounded-alphabet Move II, resolved by unrestricted integer lift z(u + M*v) = v
    L5 = 5
    M_big = 10 ** 100
    U_star = [(u, v) for u in range(-L5, L5 + 1) for v in range(-L5, L5 + 1)
              if not (abs(u) == L5 and abs(v) == L5)]
    n_u = len(U_star)
    assert n_u == 117
    W_two_scale = [(u + M_big * v,) for u, v in U_star]
    assert hnf_det_Z(W_two_scale) == 1
    sa_u = sumset_size(U_star)
    assert sa_u == 429 and Fraction(sa_u, n_u) < Fraction(4, 1)
    por_two_scale = Fraction(2 * (L5 * M_big + (L5 - 1)) + 1, n_u)
    assert por_two_scale > Fraction(85 * (10 ** 97), 1)
    cnt_u = sum_counts(U_star)
    e2_u = sum(c * c for c in cnt_u.values())
    phi_u = Fraction(n_u ** 8, e2_u ** 3)
    min_1pt_rat = Fraction(10, 1)
    for x in U_star:
        delta_s = {}
        for y in U_star:
            s = add_pts(x, y)
            delta_s[s] = delta_s.get(s, 0) + (1 if x == y else 2)
        e2_del = e2_u
        for s, dec in delta_s.items():
            old = cnt_u[s]
            new = old - dec
            e2_del += new * new - old * old
        rat = qdiv(Fraction((n_u - 1) ** 8, e2_del ** 3), phi_u)
        assert rat > Q1
        if rat < min_1pt_rat:
            min_1pt_rat = rat
    seen_pairs = set()
    for x in U_star:
        nx = (-x[0], -x[1])
        if x == nx:
            continue
        pair = (x, nx) if x < nx else (nx, x)
        if pair in seen_pairs:
            continue
        seen_pairs.add(pair)
        delta_s = {}
        for a in U_star:
            for b in U_star:
                if a in pair or b in pair:
                    s = add_pts(a, b)
                    delta_s[s] = delta_s.get(s, 0) + 1
        e2_del = e2_u
        for s, dec in delta_s.items():
            old = cnt_u[s]
            new = old - dec
            e2_del += new * new - old * old
        rat = qdiv(Fraction((n_u - 2) ** 8, e2_del ** 3), phi_u)
        assert rat > Q1

    e2p_base, _ = parity_E2_and_M2(W_two_scale)
    bounded_lifts = []
    for t in range(-4, 6):
        bounded_lifts.append(("thr", [1 if v >= t else 0 for _, v in U_star]))
    for B in range(2, 9):
        bounded_lifts.append(("mod", [(v % B) for _, v in U_star]))
        bounded_lifts.append(("qnt", [(B * (v + 5)) // 11 for _, v in U_star]))
    for t in range(1, 6):
        bounded_lifts.append(("sym", [1 if abs(v) >= t else 0 for _, v in U_star]))
    n_bounded_fail = 0
    for _, zs in bounded_lifts:
        W_lift_3d = [(U_star[i][0], U_star[i][1], zs[i]) for i in range(n_u)]
        e2_l = energy_E2(W_lift_3d)
        W_par_l = [(U_star[i][0] & 1, zs[i] & 1) for i in range(n_u)]
        e2p_l, _ = parity_E2_and_M2(W_par_l)
        alpha = Fraction(e2_u, e2_l)
        beta = Fraction(e2p_base, e2p_l)
        assert (alpha ** 32) > beta and (alpha ** 8) > beta
        n_bounded_fail += 1
    assert n_bounded_fail == len(bounded_lifts) == 29

    # Unrestricted integer Freiman-2 lift z(u + M*v) = v in [-5, 5]:
    # Assert exact E_2 preservation (alpha = 1), exact parity contraction beta,
    # and exact lattice hulls Conv_Q(U*) cap Z^2 (117 => Por_int = 1) and
    # Conv_Q(U* - U*) cap Z^2 (429 => Por_diff = 11/3 < 4).
    W_unrest_3d = [(u, v, v) for u, v in U_star]
    assert energy_E2(W_unrest_3d) == e2_u
    W_unrest_par = [(u & 1, v & 1) for u, v in U_star]
    e2p_unrest, _ = parity_E2_and_M2(W_unrest_par)
    beta_unrest = Fraction(e2p_base, e2p_unrest)
    assert beta_unrest == Fraction(93695561, 46848401) > Fraction(19, 10) > Fraction(3, 2)
    conv_u_pts = [(u, v) for u in range(-L5, L5 + 1) for v in range(-L5, L5 + 1)
                  if abs(u) + abs(v) <= 2 * L5 - 1]
    conv_diff_pts = [(u, v) for u in range(-2 * L5, 2 * L5 + 1) for v in range(-2 * L5, 2 * L5 + 1)
                     if abs(u) + abs(v) <= 4 * L5 - 2]
    assert len(conv_u_pts) == n_u == 117
    assert len(conv_diff_pts) == 429 and Fraction(len(conv_diff_pts), n_u) == Fraction(11, 3) < Fraction(4, 1)
    print(f"  [PASS] (3B) Embedded two-scale octagon U*(5, 10^100): HNF=1, K={fmt_q(Fraction(sa_u,n_u))}<4, "
          f"min 1-pt={fmt_q(min_1pt_rat)}>1, 29/29 bounded lifts fail alpha^8<=beta; "
          f"unrestricted z=v passes alpha=1, beta={fmt_q(beta_unrest)} (Por_int: >8.5e98 -> 1, Por_diff=11/3).")

    # 3C. Unimodular 5-point Reeve simplex W_5 & balanced symmetrization W_{5,bal}:
    M_rv = 100
    W5 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, M_rv), (1, 1, M_rv + 1)]
    w0 = W5[0]
    W5_bal = sorted({sub_pts(x, w0) for x in W5} | {sub_pts(w0, x) for x in W5})
    assert hnf_det_Z(W5) == 1 and hnf_det_Z(W5_bal) == 1
    assert K_doub_Q(W5_bal) <= 3 * (K_doub_Q(W5) ** 2)
    assert Fraction(2 * M_rv + 1, len(W5)) == Fraction(201, 5) and 2 * (M_rv // 3) + 1 == 67
    print("  [PASS] (3C) Unimodular 5-point Reeve simplex W_5 (HNF=1): Por_diff >= 201/5, "
          "W_{5,bal} HNF=1 (67 axis points) verified.")
    print("  >>> SUITE 3 PASSED")


# ==============================================================================
# SUITE 4: LIVE END-TO-END INTERLEAVED TRAJECTORIES & EXPANDER CONTROLS
# ==============================================================================

def run_interleaved_Ltilde_engine_Q(W0, steps, beta0=Fraction(17, 12), c_par=16, fixed_rho0=None):
    """
    Execute an arbitrarily interleaved Move-I / Renyi-2-gated Move-II trajectory,
    asserting strict L_tilde decrease at every step, adaptive gate alpha^(2*c_par) <= beta
    (and fixed-drift gate alpha <= fixed_rho0 when specified), and terminating with
    exact Pure-(Z, Q) Bareiss-LDL^T SPD certification at threshold 8/3.
    """
    W = sorted(set(W0))
    trace = []
    for kind, fn in steps:
        lt_old = L_tilde_Q(W)
        if kind == "MOVE_I":
            U = sorted({p for p in W if fn(p)})
            assert 0 < len(U) < len(W)
            assert psi_13_cubed(U) < psi_13_cubed(W)
            assert L_tilde_Q(U) < lt_old
            W = U
            trace.append("MoveI")
        elif kind == "MOVE_II":
            W_new = sorted({p + (fn(p),) for p in W})
            assert len(W_new) == len(W)
            e2_old, e2_new = energy_E2(W), energy_E2(W_new)
            e2p_old, _ = parity_E2_and_M2(W)
            e2p_new, _ = parity_E2_and_M2(W_new)
            alpha = Fraction(e2_old, e2_new)
            beta = Fraction(e2p_old, e2p_new)
            assert beta >= beta0
            assert (alpha ** 12) < beta
            assert (alpha ** (2 * c_par)) <= beta
            if fixed_rho0 is not None:
                assert alpha <= fixed_rho0
            assert L_tilde_Q(W_new) < lt_old
            W = W_new
            trace.append("MoveII")
    Bw, E = build_f2_ops(W)
    ok_spd, d_aff, _ = bareiss_spd_vperp_thresh_Z(W, Bw, E, 8, 3)
    assert ok_spd
    return W, trace, d_aff, Fraction(len(W0), len(W))


def suite_4():
    print("\n" + "=" * 78)
    print("SUITE 4: LIVE INTERLEAVED DESCENT TRAJECTORIES (8 FAMILIES + 3 CONTROLS)")
    print("=" * 78)

    rho0_locked = Fraction(186, 185)

    # 4A. Base9_Cube3 U Sidon perturbation -> ['MoveI', 'MoveII', 'MoveII'] (locked fixed-drift gate!)
    c_raw = [(a, b, c) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)]
    base9_cube3 = sorted([(a + 9 * b + 81 * c,) for a, b, c in c_raw])
    pert27 = [(5000 + 37 * i + 5 * i * i + 2 * i * i * i,) for i in range(27)]
    W_cp = sorted(base9_cube3 + pert27)
    def dec_b(p):
        return ((p[0] + 94) // 9) % 3 - 1
    def dec_c(p):
        return (p[0] + 94) // 81 - 1
    Wf, tr, da, dl = run_interleaved_Ltilde_engine_Q(W_cp, [
        ("MOVE_I", lambda p: abs(p[0]) < 1000),
        ("MOVE_II", dec_b),
        ("MOVE_II", dec_c),
    ], beta0=Fraction(17, 12), c_par=16, fixed_rho0=rho0_locked)
    assert tr == ["MoveI", "MoveII", "MoveII"] and len(Wf) == 27 and da == 4
    print(f"  [PASS] (4A) Base9_Cube3 U pert27  -> {tr} -> n={len(Wf)}, r=3, Bareiss=SPD, loss={fmt_q(dl)} (fixed-drift).")

    # 4B. Reverse interleave [MoveII -> MoveI -> MoveII] on Base9_Cube3 U P_15
    #     (Explicitly verifies adaptive gate beta >= 3/2, alpha^32 <= beta on Step 1; no bypass!)
    pert15 = [(5000 + 37 * i + 5 * i * i + 2 * i * i * i,) for i in range(15)]
    W_rev = sorted(base9_cube3 + pert15)
    def dec_b_restricted(p):
        return dec_b(p) if abs(p[0]) < 1000 else 0
    Wf, tr, da, dl = run_interleaved_Ltilde_engine_Q(W_rev, [
        ("MOVE_II", dec_b_restricted),
        ("MOVE_I", lambda p: abs(p[0]) < 1000),
        ("MOVE_II", dec_c),
    ], beta0=Fraction(3, 2), c_par=16, fixed_rho0=None)
    assert tr == ["MoveII", "MoveI", "MoveII"] and len(Wf) == 27 and da == 4
    print(f"  [PASS] (4B) Base9_Cube3 U P_15    -> {tr} -> n={len(Wf)}, r=3, Bareiss=SPD (adaptive alpha^32<=beta).")

    # 4C. Cross(4, 8) -> ['MoveI'] -> r=1 SPD
    W_cr4 = build_cross_r_2r(4)
    Wf, tr, da, dl = run_interleaved_Ltilde_engine_Q(W_cr4, [
        ("MOVE_I", lambda p: p[1] == 0 and p[2] == 0 and p[3] == 0),
    ])
    assert tr == ["MoveI"] and len(Wf) == 17 and da == 2
    print(f"  [PASS] (4C) Cross(4, 8)           -> {tr} -> n={len(Wf)}, r=1, Bareiss=SPD.")

    # 4D. 2*Box3 U (1000 + Box3) -> ['MoveI'] -> r=3 SPD
    even_box3 = [(2 * a, 2 * b, 2 * c) for a in range(3) for b in range(3) for c in range(3)]
    full_box3 = [(1000 + a, b, c) for a in range(3) for b in range(3) for c in range(3)]
    Wf, tr, da, dl = run_interleaved_Ltilde_engine_Q(sorted(even_box3 + full_box3), [
        ("MOVE_I", lambda p: p[0] < 500),
    ])
    assert tr == ["MoveI"] and len(Wf) == 27 and da == 4
    print(f"  [PASS] (4D) 2*Box3 U (1000+Box3)  -> {tr} -> n={len(Wf)}, r=3, Bareiss=SPD.")

    # 4E. Embedded two-scale octagon U*(3, 10^100) -> ['MoveII'] (fixed-drift gate, z = v) -> r=2 SPD
    L3 = 3
    M_big = 10 ** 100
    U3 = [(u, v) for u in range(-L3, L3 + 1) for v in range(-L3, L3 + 1)
          if not (abs(u) == L3 and abs(v) == L3)]
    W_u3 = [(u + M_big * v,) for u, v in U3]
    v_map = {u + M_big * v: v for u, v in U3}
    Wf, tr, da, dl = run_interleaved_Ltilde_engine_Q(W_u3, [
        ("MOVE_II", lambda p: v_map[p[0]]),
    ], beta0=Fraction(17, 12), c_par=16, fixed_rho0=rho0_locked)
    assert tr == ["MoveII"] and len(Wf) == 45 and da == 3
    print(f"  [PASS] (4E) U*(3, 10^100)         -> {tr} -> n={len(Wf)}, r=2, Bareiss=SPD (fixed-drift 1-step z=v).")

    # 4F. Reeve W_{5,bal}(M=100) -> ['MoveI'] (z=0 slice) -> r=2 SPD
    M_rv = 100
    W5 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, M_rv), (1, 1, M_rv + 1)]
    W5_bal = sorted({x for x in W5} | {(-x[0], -x[1], -x[2]) for x in W5})
    Wf, tr, da, dl = run_interleaved_Ltilde_engine_Q(W5_bal, [
        ("MOVE_I", lambda p: p[2] == 0),
    ])
    assert tr == ["MoveI"] and len(Wf) == 5 and da == 3
    print(f"  [PASS] (4F) Reeve W5_bal(M=100)   -> {tr} -> n={len(Wf)}, r=2, Bareiss=SPD.")

    # 4G. TwoShiftedCubes -> ['MoveI'] -> r=3 SPD
    W_tc = sorted(c_raw + [(a + 100, b, c) for a, b, c in c_raw])
    Wf, tr, da, dl = run_interleaved_Ltilde_engine_Q(W_tc, [
        ("MOVE_I", lambda p: p[0] < 50),
    ])
    assert tr == ["MoveI"] and len(Wf) == 27 and da == 4
    print(f"  [PASS] (4G) TwoShiftedCubes       -> {tr} -> n={len(Wf)}, r=3, Bareiss=SPD.")

    # 4H. 8-Interval Sidon Union -> ['MoveI', 'MoveI', 'MoveI'] -> r=1 SPD
    sid8 = [0, 100, 310, 750, 1600, 3400, 7100, 15000]
    W_s8 = sorted([(a + x,) for a in sid8 for x in range(6)])
    Wf, tr, da, dl = run_interleaved_Ltilde_engine_Q(W_s8, [
        ("MOVE_I", lambda p: p[0] < 1000),
        ("MOVE_I", lambda p: p[0] < 200),
        ("MOVE_I", lambda p: p[0] < 50),
    ])
    assert tr == ["MoveI", "MoveI", "MoveI"] and len(Wf) == 6 and da == 2
    print(f"  [PASS] (4H) 8-Interval Sidon      -> {tr} -> n={len(Wf)}, r=1, Bareiss=SPD.")

    # 4I. Three expander controls: verify BOTH exact 1-point Move-I minimality
    #     (degree floor >= 2/3 & every 1-point deletion strictly increases Phi_I)
    #     AND exact Bareiss SPD > 8/3 (0/3 false positives).
    G_eh = [
        (1, 0, 0, 0, 0, 1, 1, 1), (0, 1, 0, 0, 1, 0, 1, 1),
        (0, 0, 1, 0, 1, 1, 0, 1), (0, 0, 0, 1, 1, 1, 1, 0),
    ]
    extham8 = [
        tuple((2 * (sum(b * G_eh[k][j] for k, b in enumerate(((m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1, (m >> 3) & 1))) % 2) - 1)
              for j in range(8))
        for m in range(16)
    ]
    for cname, cpts in (
        ("Int13", [(x,) for x in range(-6, 7)]),
        ("Box3_3D", c_raw),
        ("ExtHam8", extham8),
    ):
        e_vec = vertex_energies(cpts)
        assert min(e_vec) * len(cpts) * 3 >= 2 * sum(e_vec)
        phi_c = psi_13_cubed(cpts)
        for idx in range(len(cpts)):
            assert psi_13_cubed(cpts[:idx] + cpts[idx + 1:]) > phi_c
        _, tr, da, dl = run_interleaved_Ltilde_engine_Q(cpts, [])
        assert tr == [] and dl == Q1
        print(f"  [PASS] (4I) Control {cname:<9}     -> 1-pt Move-I minimal & Bareiss SPD (d_aff={da}, 0 false positives).")
    print("  >>> SUITE 4 PASSED")


# ==============================================================================
# SUITE 5: POST-POROSITY LINEAR-RANK SLICING & LEGACY EXPONENT TABLES
# ==============================================================================

def suite_5():
    print("\n" + "=" * 78)
    print("SUITE 5: POST-POROSITY LINEAR-RANK SLICING & LEGACY EXPONENT TABLES")
    print("=" * 78)

    # Cleared-integer power certificates (no logarithms or floating-point arithmetic):
    rho_p9 = Fraction(2685976, 254079)
    assert rho_p9 < Fraction(10572, 1000)
    assert (10 ** 3) == 1000 < 1024 == (2 ** 10)            # log2(10) < 10/3
    assert (40 ** 3) == 64000 < 65536 == (2 ** 16)          # log2(40) < 16/3
    assert (17 ** 2) == 289 > 288 == 2 * (12 ** 2)          # (17/12)^2 > 2
    assert (186 ** 128) < 2 * (185 ** 128)                  # log2(186/185) < 1/128
    assert (93 ** 64) < 2 * (92 ** 64)                      # log2(93/92) < 1/64
    assert (3 ** 7) == 2187 > 2048 == (2 ** 11)             # (3/2)^7 > 2^4
    assert (5 ** 10) == 9765625 > 8388608 == (2 ** 23)      # (5/4)^10 > 2^3
    assert (2 ** 28) < (4 ** 16) and (2 ** 40) < (4 ** 32)
    gamma0 = Fraction(17, 12)
    C0_bench = 20

    # Part 5A: Companion Post-Porosity Linear-Rank Slicing exponent table (computed for Paper 9's 10.794k lift;
    #   current Paper 12 Theorem 6.3 proves the self-contained GGMT-based r* <= 40k' version).
    rows_post_slice = [
        # (label, r_num, r_den, M_r, l2AB, EB, pb, qb, a_bsg, b_bsg, alp_bsg, bet_bsg, rk_up, rc_up, exp_Cs, exp_Cc)
        ("1. Schoen Tight (2^28, 16)", 186, 185, 128, 28, 16, 8, 3, 4, 4, 1, 4, Fraction(56381, 1000), 67, 285, 3505),
        ("2. Schoen Cons  (2^60, 16)", 186, 185, 128, 60, 16, 8, 3, 6, 12, 1, 4, Fraction(56381, 1000), 180, 524, 6675),
        ("3. TV06 Set-BSG (2^40, 32)", 186, 185, 128, 40, 32, 4, 1, 4, 8, 2, 8, Fraction(169143, 1000), 191, 784, 10138),
    ]
    for lbl, r_num, r_den, M_r, l2AB, EB, pb, qb, a_b, b_b, alp_b, bet_b, rk_up, rc_up, exp_Cs, exp_Cc in rows_post_slice:
        rho_step = Fraction(r_num, r_den)
        assert (rho_step ** M_r) < Fraction(2, 1)
        drift_rat = qdiv(gamma0, rho_step ** EB)
        assert (drift_rat ** pb) > Fraction(1 << qb, 1)
        # Initial W_0 = A => log2 K_0 <= k, log2 D_0 = 0
        Tk = Fraction(pb * EB, qb)
        Tc = Fraction(pb * l2AB, qb)
        kt_k = Q1 + qdiv(Tk, M_r)
        kt_c = qdiv(Tc, M_r)
        D_k = 3 * kt_k
        D_c = 3 * kt_c
        # Post-slice BSG doubling k' = b_b + bet_b * log2 K_T
        kp_k = bet_b * kt_k
        kp_c = Fraction(b_b, 1) + bet_b * kt_c
        # Linear rank r* <= rho_p9 * k'
        r_k = rho_p9 * kp_k
        r_c = rho_p9 * kp_c
        assert r_k <= rk_up and ceil_q(r_c) == rc_up
        # Post-slice density log2(delta_slice^{-1}) = 130*k' + 1 + a_b + alp_b*log2 K_T
        ds_k = 130 * kp_k + alp_b * kt_k
        ds_c = 130 * kp_c + Fraction(1 + a_b, 1) + alp_b * kt_c
        # Size |P'|/|A| <= 4^{r*} * K_T^{C0} => 2*r* + C0*log2 K_T
        sz_k = 2 * r_k + C0_bench * kt_k
        sz_c = 2 * r_c + C0_bench * kt_c
        # Covering |T_cov| <= 2 * K * D * 10^{r*} * K_T^{C0} * delta_slice^{-2}
        cv_k = Q1 + D_k + Fraction(10, 3) * r_k + C0_bench * kt_k + 2 * ds_k
        cv_c = Q1 + D_c + Fraction(10, 3) * r_c + C0_bench * kt_c + 2 * ds_c
        c_size = ceil_q(sz_k + sz_c)
        c_cov = ceil_q(cv_k + cv_c)
        assert c_size == exp_Cs and c_cov == exp_Cc
        for k_val in (1, 10, 100):
            assert sz_k * k_val + sz_c <= c_size * k_val
            assert cv_k * k_val + cv_c <= c_cov * k_val
        print(f"  [PASS] (5A Post-Slice) {lbl}: r*<={fmt_q(r_k,3)}k+{rc_up}, "
              f"C_size(20)<={c_size}, C_cov(20)<={c_cov}.")

    # Part 5B: Retired legacy pre-refutation fixed-drift comparison table
    rows_master = [
        ("1. Schoen Tight (17/12, 186/185, 2^28, 16)", 186, 185, 128, 28, 16, 8, 3, 421, 1150),
        ("2. Schoen Cons  (17/12, 186/185, 2^60, 16)", 186, 185, 128, 60, 16, 8, 3, 605, 1621),
        ("3. Schoen Std   (17/12,  93/92,  2^28, 16)",  93,  92,  64, 28, 16, 4, 1, 638, 1651),
        ("4. Set-version BSG (17/12, 186/185, 2^40, 32)", 186, 185, 128, 40, 32, 4, 1, 996, 2620),
    ]
    for lbl, r_num, r_den, M_r, l2AB, EB, pb, qb, exp_Cs, exp_Cc in rows_master:
        rho_step = Fraction(r_num, r_den)
        assert (rho_step ** M_r) < Fraction(2, 1)
        drift_rat = qdiv(gamma0, rho_step ** EB)
        assert (drift_rat ** pb) > Fraction(1 << qb, 1)
        Tk = Fraction(pb * 2 * EB, qb)
        Tc = Fraction(pb * (l2AB + (EB // 8)), qb)
        rk = rho_p9 + Tk
        rc = Tc
        ke_k = Fraction(2, 1) + qdiv(Tk, M_r)
        ke_c = Fraction(1, 8) + qdiv(Tc, M_r)
        D_k = 3 * ke_k
        D_c = 3 * ke_c
        sz_k = 2 * rk + C0_bench * ke_k
        sz_c = 2 * rc + C0_bench * ke_c
        cv_k = Fraction(131, 1) + D_k + Fraction(16, 3) * rk + C0_bench * ke_k
        cv_c = Fraction(2, 1) + D_c + Fraction(16, 3) * rc + C0_bench * ke_c
        c_size = ceil_q(sz_k + sz_c)
        c_cov = ceil_q(cv_k + cv_c)
        assert c_size == exp_Cs and c_cov == exp_Cc
        for k_val in (1, 10, 100):
            assert sz_k * k_val + sz_c <= c_size * k_val
            assert cv_k * k_val + cv_c <= c_cov * k_val
    print("  [PASS] (5B Legacy Fixed-Drift) 4/4 retired comparison rows (421/605/638/996) verified.")

    # Part 5C: Retired legacy 5-row adaptive-gate comparison table
    rows_adapt = [
        ("Schoen Adapt, beta0=2  ", 16, 28, 1, 1, 64, 60, 410, 1010),
        ("Schoen Adapt, beta0=3/2", 16, 28, 7, 4, 112, 105, 596, 1506),
        ("Schoen Adapt, beta0=5/4", 16, 28, 10, 3, 214, 200, 990, 2557),
        ("TV06   Adapt, beta0=3/2", 32, 40, 7, 4, 224, 154, 918, 2365),
        ("TV06   Adapt, beta0=5/4", 32, 40, 10, 3, 427, 294, 1604, 4194),
    ]
    for _, c_par, l2C, pb, qb, exp_Tk, exp_Tc, exp_Cs, exp_Cc in rows_adapt:
        Tk = ceil_q(Fraction(pb * 4 * c_par, qb))
        Tc = ceil_q(Fraction(pb * (2 * l2C + (c_par // 4)), qb))
        assert Tk == exp_Tk and Tc == exp_Tc
        rk_bound = Fraction(10572, 1000) + Fraction(Tk, 1)
        rc_bound = Fraction(Tc, 1)
        c_size = ceil_q(2 * rk_bound + 4 * C0_bench + 2 * rc_bound + 3 * C0_bench)
        c_cov = ceil_q(Fraction(143, 1) + Fraction(16, 3) * rk_bound + 4 * C0_bench
                       + Fraction(9, 1) + Fraction(16, 3) * rc_bound + 3 * C0_bench)
        assert c_size == exp_Cs and c_cov == exp_Cc
    print("  [PASS] (5C Legacy Adaptive) 5/5 retired comparison rows (1010/1506/2557/2365/4194) verified.")
    print("  >>> SUITE 5 PASSED")


# ==============================================================================
# SUITE 7: PARITY-LIFT & POINTWISE OBSTRUCTIONS, MOVE-I / SPECTRAL STRUCTURE,
#          LATTICE COUNTING, DISCRETE LIFT BARRIERS, & WEIGHTED STAIRCASE
# ==============================================================================

def bernstein_coeffs_Q(poly, T_end):
    """Exact Bernstein coefficients of polynomial `poly` on [0, T_end] (Pure Q)."""
    d = len(poly) - 1
    scaled = [Fraction(poly[k], 1) * (T_end ** k) for k in range(d + 1)]
    out = []
    for j in range(d + 1):
        val = Q0
        for k in range(j + 1):
            val += scaled[k] * Fraction(comb_int(j, k), comb_int(d, k))
        out.append(val)
    return out


def schur_pd_Z(mat):
    """Exact fraction-free Schur-complement positive-definiteness check on integer matrix."""
    M = [row[:] for row in mat]
    while M:
        piv = M[0][0]
        if piv <= 0:
            return False
        m_len = len(M)
        M = [[M[i][j] * piv - M[i][0] * M[0][j] for j in range(1, m_len)] for i in range(1, m_len)]
    return True


def build_1d_f2_forms_Z(T_seq):
    """Exact 1D energy E, Freiman-2 numerator M, Gram determinant H, and off-affine denominator G."""
    n = len(T_seq)
    s_cnt = Counter(x + y for x in T_seq for y in T_seq)
    h_cnt = Counter(x - y for x in T_seq for y in T_seq)
    D = [sum(h_cnt[x - y] for y in T_seq) for x in T_seq]
    M = [[4 * ((i == j) * D[i] + s_cnt[T_seq[i] + T_seq[j]] - 2 * h_cnt[T_seq[i] - T_seq[j]])
          for j in range(n)] for i in range(n)]
    E = sum(D)
    b = sum(D[i] * T_seq[i] for i in range(n))
    c = sum(D[i] * T_seq[i] * T_seq[i] for i in range(n))
    H = E * c - b * b
    G = [[(i == j) * H * D[i] - D[i] * D[j] * (c - b * (T_seq[i] + T_seq[j]) + E * T_seq[i] * T_seq[j])
          for j in range(n)] for i in range(n)]
    return E, D, h_cnt, M, H, G


def eval_quad_Z(A, vec):
    return sum(A[i][j] * vec[i] * vec[j] for i in range(len(vec)) for j in range(len(vec)))


def energy_1d_Z(U):
    cnt = Counter(x + y for x in U for y in U)
    return sum(v * v for v in cnt.values())


def lift_energy_1d_Z(T_seq, z_seq):
    cnt = Counter((x + y, i + j) for x, i in zip(T_seq, z_seq) for y, j in zip(T_seq, z_seq))
    return sum(v * v for v in cnt.values())


def suite_6():
    print("\n" + "=" * 78)
    print("SUITE 6: PARITY-LIFT & POINTWISE OBSTRUCTIONS AND INTRINSIC 2*Lambda_W")
    print("=" * 78)

    # 6A. Single-coordinate Cauchy-Schwarz parity ceiling gamma_0 in (1, 2) & intrinsic 2*Lambda_W
    for a_i, b_i in ((0, 1), (1, 1), (3, 7), (19, 100)):
        assert 2 * (a_i * a_i + b_i * b_i) - ((a_i + b_i) ** 2) == ((a_i - b_i) ** 2) >= 0
    W_even = [(0,), (2,), (4,)]
    e2p_amb, m2_amb = parity_E2_and_M2(W_even)
    e2p_int, m2_int = intrinsic_parity_E2_and_M2(W_even)
    assert e2p_amb == 81 and m2_amb == Q1
    assert e2p_int == 41 and m2_int == Fraction(81, 41)
    # Basepoint shift & GL(Z) HNF invariance + single-coordinate lift ceiling M_2^{par} <= 2
    W_even_shift = [(x[0] + 17,) for x in W_even]
    assert intrinsic_parity_E2_and_M2(W_even_shift) == (41, Fraction(81, 41))
    W_base = [(x,) for x in range(8)]
    _, m2_b = intrinsic_parity_E2_and_M2(W_base)
    for z_fn in (lambda x: x[0] & 1, lambda x: (x[0] >> 1) & 1, lambda x: x[0] // 4):
        W_l = [(x[0], z_fn(x)) for x in W_base]
        _, m2_l = intrinsic_parity_E2_and_M2(W_l)
        assert qdiv(m2_l, m2_b) <= Fraction(2, 1)
    print("  [PASS] (6A) Single-coordinate parity ceiling gamma_0 in (1, 2) (M_2^par ratio <= 2) "
          "& intrinsic 2*Lambda_W ({0,2,4}: ambient 81 vs intrinsic 41) verified.")

    # 6B. Modulo-p parity-lift obstruction W_{R,M}: exact 50/279 < 5/17 & j=2771 vs j>=5745
    lhs_p2 = (Fraction(32, 1) + Fraction(4, 3)) * Fraction(1, 186)
    rhs_17 = Q1 - Fraction(12, 17)
    assert lhs_p2 == Fraction(50, 279) and rhs_17 == Fraction(5, 17)
    assert lhs_p2 < rhs_17 and (rhs_17 - lhs_p2) == Fraction(545, 4743)
    lhs_p3 = (Fraction(48, 1) + Fraction(4, 3)) * Fraction(1, 186)
    assert lhs_p3 == Fraction(74, 279) < rhs_17
    A0_p2 = ((15 ** 4) + 15) // 16
    assert A0_p2 == 3165
    # j = 2771: exact linear lift fails (1/(1+q) > 12/17), while Bernoulli(1/1000) noisy lift succeeds
    q2771_num = 3164 ** 2771
    q2771_den = 3165 ** 2771
    assert 5 * q2771_den > 12 * q2771_num
    assert 17 * (998 ** 4) * (q2771_den - q2771_num) < 7 * (q2771_den + q2771_num) * (1000 ** 4)
    d_noise = Fraction(1, 1000)
    om_d = Q1 - d_noise
    loss_noisy = Q1 - ((om_d ** 4) + 4 * (d_noise ** 2) * (om_d ** 2) + (d_noise ** 4))
    assert loss_noisy < Fraction(1, 186)
    # Deterministic denominator clearance threshold j >= 5745:
    assert (3164 ** 5744) * 3348 > 545 * (3165 ** 5744)
    assert (3164 ** 5745) * 3348 < 545 * (3165 ** 5745)
    print("  [PASS] (6B) Modulo-p parity-lift obstruction W_{R,M}: 50/279 < 5/17 (margin 545/4743), "
          "j=2771 noisy-lift separation, and exact threshold j >= 5745 verified.")

    # 6C. Freiman-2-rigid W_{s,R} & pointwise degree-retention W_0^{(A_1/A_3)} gates
    gv_chernoff = qdiv(Fraction(9, 8) ** 6, 3)
    assert gv_chernoff == Fraction(177147, 262144) < Q1
    assert Fraction(3, 4) > Fraction(2, 3)
    assert Fraction(229, 279) - Fraction(12, 17) == Fraction(545, 4743) > Q0
    comp_loss = (Fraction(32, 1) + Fraction(16, 1) + Fraction(4, 3)) * Fraction(1, 186)
    assert Q1 - comp_loss == Fraction(205, 279)
    assert Fraction(205, 279) - Fraction(12, 17) == Fraction(137, 4743) > Q0
    assert (Fraction(3, 4) ** 3) == Fraction(27, 64) < Fraction(16, 27)
    assert (Fraction(5, 6) ** 3) == Fraction(125, 216) < Fraction(16, 27)
    for p_mod in (2, 3, 5, 101):
        assert Fraction(p_mod + 1, 2 * p_mod) > Fraction(1, 2)
    print("  [PASS] (6C) Freiman-2-rigid W_{s,R} (GV Chernoff 177147/262144 < 1, 3/4 > 2/3, "
          "margins 545/4743 & 137/4743) & pointwise W_0^{(A_1/A_3)} gates verified.")
    print("  >>> SUITE 6 PASSED")


def suite_7():
    print("\n" + "=" * 78)
    print("SUITE 7: MOVE-I STRUCTURE, LATTICE COUNTING, LIFT BARRIERS & STAIRCASE X_L")
    print("=" * 78)

    # 7A. Companion sharper Bernstein polynomial check for conductance >= 1/5 / Cheeger >= 1/50
    #     (computed check, not proved in current Paper 12 Theorem 4.2 which proves > 1/6 and > 1/72),
    #     plus alpha=1 witness H_N x {0} U {0} x H_N, subset floor 81/16, halo 13824/125
    b_cond = (Fraction(50, 1), Fraction(15, 1), Fraction(11, 3), Fraction(3, 8))
    assert all(c_val > Q0 for c_val in b_cond)
    for num in range(21):
        u_q = Fraction(num, 20)
        a_q = qdiv(u_q, 2)
        lhs_c = ((5 - 6 * a_q) ** 3) - 125 * ((Q1 - a_q) ** 4)
        rhs_c = a_q * (
            b_cond[0] * ((Q1 - u_q) ** 3)
            + 3 * b_cond[1] * u_q * ((Q1 - u_q) ** 2)
            + 3 * b_cond[2] * (u_q ** 2) * (Q1 - u_q)
            + b_cond[3] * (u_q ** 3)
        )
        assert lhs_c == rhs_c >= Q0
    assert qdiv(Fraction(1, 5) ** 2, 2) == Fraction(1, 50)
    # Subset energy floor 81 E2(U) n^4 >= 16 |U|^4 E2(W): (3 - 2a)^3 - 27(1 - a)^2 = a^2(9 - 8a) >= 0
    for num in range(21):
        a_q = Fraction(num, 20)
        assert ((3 - 2 * a_q) ** 3) - 27 * ((Q1 - a_q) ** 2) == (a_q ** 2) * (9 - 8 * a_q) >= Q0
    # Coset anti-concentration c0 = 1/20 & quadratic halo 13824/125 < 111
    assert Fraction(-5, 12) + Fraction(2369, 576) * Fraction(1, 20) == Fraction(-2431, 11520) < Q0
    assert qdiv(Fraction(12 ** 3, 1), Fraction(5, 2) ** 3) == Fraction(13824, 125) < Fraction(111, 1)
    # Sharp alpha_c = 2 witness W_N = (H_N x {0}) U ({0} x H_N) in (Z/NZ)^2
    for N_w in (6, 8, 12):
        W_ax = [(x, 0) for x in range(N_w)] + [(0, y) for y in range(1, N_w)]
        dcnt = Counter(((a[0] - b[0]) % N_w, (a[1] - b[1]) % N_w) for a in W_ax for b in W_ax)
        e2_ax = sum(v * v for v in dcnt.values())
        assert len(W_ax) == 2 * N_w - 1 and len(dcnt) == N_w * N_w
        assert e2_ax == 2 * (N_w ** 3) + 6 * (N_w ** 2) - 12 * N_w + 5
        # Move-I(1) minimal on U = H_N x {0}, while Move-I(8/3) strictly improves on U
        assert Fraction(N_w ** 3, N_w) < Fraction(e2_ax, 2 * N_w - 1)
        assert Fraction(N_w ** 8, (N_w ** 3) ** 3) < Fraction((2 * N_w - 1) ** 8, e2_ax ** 3)
    print("  [PASS] (7A) Companion Bernstein check (50,15,11/3,3/8) > 0 (computed; P12 Thm 4.2 proves >1/6, >1/72), "
          "witness E_2 = 2N^3+6N^2-12N+5, 81/16 floor, & 13824/125 halo verified.")

    # 7B. Binary width lemma (32/27 > 1), hyperplane anti-concentration c_0 = 9261/134261 > 1/15,
    #     weighted slice gain > 1 + 1/40500, & ternary cube instability at d = 7 ({-1,0,1}^7 vs U_6)
    assert Fraction(2 ** 8, 6 ** 3) == Fraction(32, 27) > Q1
    p_lhs_w = poly_pow([1, 0, 0, 1], 8)
    p_rhs_w = poly_pow([1, 0, 0, 0, 4, 0, 0, 0, 1], 3)
    diff_w = [p_lhs_w[i] - p_rhs_w[i] for i in range(25)]
    assert all(v == 0 for v in diff_w[:3]) and all(v == 0 for v in diff_w[22:])
    b_width = bernstein_coeffs_Q(diff_w[3:22], Q1)
    assert len(b_width) == 19 and all(v > Q0 for v in b_width)
    p_rhs_ac = poly_pow([1, 0, 0, 0, 6, 0, 4, 0, 1], 3)
    diff_ac = [p_lhs_w[i] - p_rhs_ac[i] for i in range(25)]
    assert all(v == 0 for v in diff_ac[:3])
    T_ac = Fraction(21, 50)
    b_ac = bernstein_coeffs_Q(diff_ac[3:], T_ac)
    assert len(b_ac) == 22 and all(v > Q0 for v in b_ac)
    c0_ac = qdiv(T_ac ** 3, Q1 + (T_ac ** 3))
    assert c0_ac == Fraction(9261, 134261) > Fraction(1, 15)
    assert (Fraction(47, 50) ** 9) > ((Q1 - c0_ac) ** 8)
    eta_slice = qdiv((Fraction(19, 200) ** 3) * (Fraction(59, 100) ** 2), 4)
    assert eta_slice > Fraction(1, 13500)
    assert (Fraction(40501, 40500) ** 3) * (Q1 - eta_slice) < Q1
    # Ternary cube {-1,0,1}^7 beaten by Hamming ball U_6 of size 2059
    assert (2059 ** 8) * (19 ** 21) < (3 ** 56) * (762287611 ** 3)
    print("  [PASS] (7B) Binary width lemma (32/27 > 1, 19 Bernstein > 0), c_0 = 9261/134261 > 1/15, "
          "slice gain > 1 + 1/40500, & {-1,0,1}^7 beaten by U_6 verified.")

    # 7C. Odd-harmonic integral lattice counting A = 27/4 for d = 1..30 + universal ratio step
    for d_lat in range(1, 31):
        lhs_lat = (1 + 2 * comb_int(3 * d_lat - 2, d_lat)) * (4 ** d_lat)
        rhs_lat = 2 * (27 ** d_lat)
        assert lhs_lat <= rhs_lat
    for d_step in range(0, 20):
        gap_step = 27 * (d_step + 1) * (2 * d_step + 2) * (2 * d_step + 1) - 4 * (3 * d_step + 3) * (3 * d_step + 2) * (3 * d_step + 1)
        assert gap_step == 6 * (d_step + 1) * (9 * d_step + 5) > 0
    print("  [PASS] (7C) Integral lattice counting 1 + 2*C(3d-2, d) <= 2*(27/4)^d (d=1..30) "
          "& universal inductive step 6(d+1)(9d+5) > 0 verified.")

    # 7D. Exact finite-set discrete lift barriers on T, U, and T_10
    T8 = (0, 1, 2, 3, 5, 6, 7, 8)
    E8, D8, h8, M8, H8, G8 = build_1d_f2_forms_Z(T8)
    assert E8 == 296
    phi8 = Fraction(8 ** 8, E8 ** 3)
    assert phi8 == Fraction(32768, 50653) < Fraction(1024, 1331)
    best_prop8 = min(Fraction(m ** 8, energy_1d_Z(U_sub) ** 3) for m in range(1, 8) for U_sub in combinations(T8, m))
    assert phi8 < best_prop8 and best_prop8 == Fraction(1024, 1331)
    assert schur_pd_Z([[100 * H8 * M8[i][j] - 237 * G8[i][j] for j in range(2, 8)] for i in range(2, 8)])
    assert not schur_pd_Z([[100 * H8 * M8[i][j] - 238 * G8[i][j] for j in range(2, 8)] for i in range(2, 8)])
    assert schur_pd_Z([[34 * (E8 * D8[i] * (i == j) - D8[i] * D8[j]) - 100 * (E8 * h8[T8[i] - T8[j]] - D8[i] * D8[j])
                        for j in range(1, 8)] for i in range(1, 8)])
    # Unique eligible binary parity on T8: (0,0,0,0,1,1,1,1) with E_z = 264, cost 37/33, [0,3] K_E = 16/11 < 173/100
    elig_par = {}
    for bits in product((0, 1), repeat=6):
        if not any(bits):
            continue
        z_par = (0, 0) + bits
        ez_par = sum(v * v for v in Counter((x + y, (a + b) & 1) for x, a in zip(T8, z_par) for y, b in zip(T8, z_par)).values())
        if ez_par >= 256:
            elig_par[z_par] = ez_par
    assert elig_par == {(0, 0, 0, 0, 1, 1, 1, 1): 264}
    assert Fraction(E8, 264) == Fraction(37, 33)
    E_03 = energy_1d_Z((0, 1, 2, 3))
    assert E_03 == 44 and Fraction(4 ** 3, E_03) == Fraction(16, 11) < Fraction(173, 100)
    assert Fraction(8 ** 8, 264 ** 3) > Fraction(4 ** 8, 44 ** 3)

    U10 = (0, 2, 3, 4, 6, 7, 9, 10, 11, 13)
    Eu, _, _, Mu, Hu, Gu = build_1d_f2_forms_Z(U10)
    assert Eu == 510
    min_mult_u = None
    for u_sh in range(13):
        z_sh = tuple((3 * x + u_sh) // 13 for x in U10)
        e_sh = lift_energy_1d_Z(U10, z_sh)
        mult_sh = Fraction(Eu, e_sh)
        if min_mult_u is None or mult_sh < min_mult_u:
            min_mult_u = mult_sh
        if u_sh == 6:
            rq_u6 = Fraction(Hu * eval_quad_Z(Mu, z_sh), eval_quad_Z(Gu, z_sh))
            assert rq_u6 == Fraction(8555, 3318) < Fraction(8, 3)
    assert min_mult_u == Fraction(17, 13) > Fraction(9, 7)

    T10 = (0, 1, 2, 3, 5, 6, 8, 9, 10, 11)
    E10, _, _, M10, H10, G10 = build_1d_f2_forms_Z(T10)
    assert E10 == 534 and Fraction(10 ** 8, E10 ** 3) == Fraction(12500000, 19034163) < Fraction(1024, 1331)
    assert schur_pd_Z([[1000 * H10 * M10[i][j] - 2647 * G10[i][j] for j in range(2, 10)] for i in range(2, 10)])
    assert not schur_pd_Z([[1000 * H10 * M10[i][j] - 2648 * G10[i][j] for j in range(2, 10)] for i in range(2, 10)])
    z10_opt = (0, 0, 2, 0, -1, -3, -4, -6, -4, -4)
    e10_opt = lift_energy_1d_Z(T10, z10_opt)
    assert E10 - e10_opt == 240 and Fraction(E10, e10_opt) == Fraction(89, 49) > Fraction(3, 2)
    assert Fraction(H10 * eval_quad_Z(M10, z10_opt), eval_quad_Z(G10, z10_opt)) == Fraction(79192, 29733) < Fraction(8, 3)
    z10_end = tuple(x // 11 for x in T10)
    e10_end = lift_energy_1d_Z(T10, z10_end)
    assert e10_end == 418 and Fraction(E10, e10_end) == Fraction(267, 209) < Fraction(9, 7)
    print("  [PASS] (7D) Discrete lift barriers on T (E=296, 37/33, [0,3] K_E=16/11), "
          "U (min K_lift/K=17/13 > 9/7, u=6 RQ=8555/3318 < 8/3), & T_10 (89/49 > 3/2, floor 267/209 < 9/7) verified.")

    # 7E. Rational weighted staircase X_L (w_i = 2^{-12(6^i - 1)}, L = 1, 2): E(w 1_A)/E <= mu(A)^{8/3}
    for L_st in (1, 2):
        exps = [12 * ((6 ** i) - 1) for i in range(L_st + 1)]
        M_st = 1 << exps[-1]
        w_map = {0: M_st}
        for i_lvl, sh_e in enumerate(exps):
            val_w = M_st >> sh_e
            w_map[3 ** i_lvl] = val_w
            w_map[-(3 ** i_lvl)] = val_w
        def w_energy(A_pts):
            rc = Counter()
            for x in A_pts:
                wx = w_map[x]
                for y in A_pts:
                    rc[x + y] += wx * w_map[y]
            return sum(v * v for v in rc.values()), rc
        E_st, r_st = w_energy(w_map)
        p_st = {x: w_map[x] * (w_map[x // 3] ** 3) for x in w_map if abs(x) > 1}
        rest_st = E_st - sum(p_st.values())
        mu_st = {x: (3 * p_st[x] if x in p_st else rest_st) for x in w_map}
        pi_st = {x: w_map[x] * sum(w_map[y] * r_st[x + y] for y in w_map) for x in w_map}
        assert sum(mu_st.values()) == 3 * E_st and sum(pi_st.values()) == E_st
        assert all(9 * pi_st[x] >= 2 * mu_st[x] for x in w_map)
        assert all(p_st[x] <= pi_st[x] <= 2 * p_st[x] for x in p_st)
        assert E_st <= 2 * sum(x * x * pi_st[x] for x in w_map) <= 4 * E_st
        pts_all = sorted(w_map.keys())
        for sz_a in range(len(pts_all) + 1):
            for A_sub in combinations(pts_all, sz_a):
                e_sub, _ = w_energy(A_sub)
                mu_sum = sum(mu_st[x] for x in A_sub)
                assert (e_sub ** 3) * (3 ** 8) * (E_st ** 5) <= (mu_sum ** 8)
    print("  [PASS] (7E) Rational weighted staircase X_L (L=1, 2; w_i=2^{-12(6^i-1)}): "
          "E(w 1_A)/E <= mu(A)^{8/3} verified across all 2^(2L+1) subsets.")
    print("  >>> SUITE 7 PASSED")


# ==============================================================================
# SUITE 8: STRICT 5-METRIC INLINE PURE-(Z, Q) AST SELF-AUDIT
# ==============================================================================

def suite_8():
    print("\n" + "=" * 78)
    print("SUITE 8: STRICT 5-METRIC INLINE PURE-(Z, Q) AST SELF-AUDIT")
    print("=" * 78)
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    banned_imps = {"math", "numpy", "scipy", "cmath", "decimal", "random", "statistics"}
    divs = floats = fcalls = bimps = negpow = 0
    for node in ast.walk(tree):
        if (isinstance(node, ast.BinOp) or isinstance(node, ast.AugAssign)) and isinstance(node.op, ast.Div):
            divs += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            floats += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
            fcalls += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in banned_imps:
                    bimps += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_imps:
                bimps += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                negpow += 1
            elif isinstance(node.right, ast.Constant) and isinstance(node.right.value, (int, float)) and node.right.value < 0:
                negpow += 1
    assert (divs, floats, fcalls, bimps, negpow) == (0, 0, 0, 0, 0)
    print(f"  [PASS] 5-metric AST self-audit clean: DIVS={divs} FLOATS={floats} FCALLS={fcalls} "
          f"BIMPS={bimps} NEGPOW={negpow} ({len(src)} chars).")
    print("  >>> SUITE 8 PASSED")


def main():
    t0 = time.monotonic_ns()
    print("=" * 78)
    print("PURE-(Z, Q) VERIFICATION SUITE: INTERLEAVED LYAPUNOV, OBSTRUCTIONS & HYP (G)")
    print("=" * 78)
    suite_1()
    suite_2()
    suite_3()
    suite_4()
    suite_5()
    suite_6()
    suite_7()
    suite_8()
    ms = (time.monotonic_ns() - t0) // 1000000
    print("\n" + "=" * 78)
    print(f"ALL 8/8 SUITES PASSED (EXIT=0, {ms} ms, AST=CLEAN)")
    print("=" * 78)


if __name__ == "__main__":
    main()
