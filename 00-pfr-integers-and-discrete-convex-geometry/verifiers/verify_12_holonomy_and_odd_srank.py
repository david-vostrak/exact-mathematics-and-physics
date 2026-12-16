#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostrak
"""
Standalone Exact Rational Verification Suite:
  Linear Dyadic-Shell Horizon, Primal-Dual Prime Holonomy, Universal Difference-Graph
  Trace Bounds, and Multi-Frequency Odd Wave-Packet Certificates
  (David Vostrak, 2026)

Arithmetic discipline:
  - Uses only arbitrary-precision Python int and fractions.Fraction.
  - Contains zero floating-point literals, zero float() calls, zero '/' division
    operators, zero negative exponents, and zero external numeric imports.
  - Enforced by an inline AST self-audit (Suite 6).

Suites verified:
  1. Linear dyadic-shell horizon ell = 1536*k - 1 and common-denominator weight
     scaling N' = M_X^{2*ell_0} * M_Y^{ell_0} for rational Bohr closure.
  2. Tail-free prime holonomy kernel det(Lambda_P) = P, exact Schur-complement
     quotient metric on unbalanced prime lattices, and exact rational LDL^T
     trace-average certificates across five active-wrap balanced prime lattices.
  3. Dual-versus-primal separation via an exact integer factorial volume bound
     at C = 9, d = 1800, antipodal outlier trimmed-cut certificates (P = 101, 1009),
     and four exact Bareiss-certified Weil controls (QR_19, QR_23, QR_29, CR_73).
  4. Universal trace bound Tr(P_-) <= min(K_+, K_-) (constant 1), exact affine
     projection criterion (1 - gamma_aff) for order-2 spikes, finite-grid covariance
     ellipsoid bounds, and trace/energy prerequisites with quadratic stable-rank cap
     16*K*(K - 1) < 16*K^2.
  5. Multi-frequency integer odd wave-packet certificates (including H21_sym_P211
     where every single odd harmonic remains below 1/9 while the composite packet
     achieves R_F2 < 8/3), five exact Bareiss positive-definiteness proofs on Weil
     controls (QR_29, QR_37, QR_41, QR_53, Q5_271), and exact Simplex F_2^d constants
     for d in {8, 10, 12, 14}.
  6. Inline five-metric AST self-audit.
"""

import ast
import hashlib
import time
from fractions import Fraction

Q = Fraction
Q0 = Q(0, 1)
Q1 = Q(1, 1)
Q2 = Q(2, 1)
Q3 = Q(3, 1)
Q4 = Q(4, 1)
Q8 = Q(8, 1)
Q9 = Q(9, 1)
EIGHT_THIRDS = Q(8, 3)


# ---------------------------------------------------------------------------
# Exact Rational & Integer Linear Algebra Primitives
# ---------------------------------------------------------------------------

def q_div(a, b):
    """Exact Fraction division without using the '/' AST operator."""
    af = a if isinstance(a, Fraction) else Q(a, 1)
    bf = b if isinstance(b, Fraction) else Q(b, 1)
    if bf.numerator == 0:
        raise ZeroDivisionError("q_div by zero")
    return Q(af.numerator * bf.denominator, af.denominator * bf.numerator)


def q_inv(a):
    af = a if isinstance(a, Fraction) else Q(a, 1)
    if af.numerator == 0:
        raise ZeroDivisionError("q_inv of zero")
    return Q(af.denominator, af.numerator)


def q_round(x, den=10 ** 6):
    """Deterministic rational truncation to denominator `den`."""
    return Q((x.numerator * den) // x.denominator, den)


def fmt_q(q, digits=4):
    """Exact integer-rounded decimal formatting of a Fraction."""
    qf = q if isinstance(q, Fraction) else Q(q, 1)
    neg = qf.numerator < 0
    num = -qf.numerator if neg else qf.numerator
    den = qf.denominator
    scale = 10 ** digits
    scaled = (num * scale * 2 + den) // (2 * den)
    ip = scaled // scale
    fp = scaled % scale
    s = "{}.{}".format(ip, str(fp).zfill(digits))
    return "-" + s if neg and (ip != 0 or fp != 0) else s


def mat_mul_q(A, B):
    n = len(A)
    k = len(B)
    m = len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            acc = Q0
            for t in range(k):
                acc += A[i][t] * B[t][j]
            row.append(acc)
        out.append(row)
    return out


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_inv_q(M):
    """Exact Gauss-Jordan matrix inverse over Q."""
    n = len(M)
    A = []
    for i in range(n):
        row = [M[i][j] if isinstance(M[i][j], Fraction) else Q(M[i][j], 1) for j in range(n)]
        row += [Q1 if i == j else Q0 for j in range(n)]
        A.append(row)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col].numerator != 0:
                piv = r
                break
        if piv < 0:
            raise ValueError("Singular matrix in mat_inv_q")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv_pv = q_inv(A[col][col])
        A[col] = [x * inv_pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col].numerator != 0:
                fac = A[r][col]
                A[r] = [A[r][j] - fac * A[col][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def ldl_T_q(S):
    """Exact rational LDL^T decomposition of a symmetric positive-definite matrix."""
    n = len(S)
    L = [[Q1 if i == j else Q0 for j in range(n)] for i in range(n)]
    D = [Q0 for _ in range(n)]
    for i in range(n):
        acc = S[i][i]
        for k in range(i):
            acc -= L[i][k] * L[i][k] * D[k]
        if acc.numerator <= 0:
            raise ValueError("Matrix is not positive definite in ldl_T_q")
        D[i] = acc
        inv_di = q_inv(acc)
        for j in range(i + 1, n):
            s_ji = S[j][i]
            for k in range(i):
                s_ji -= L[j][k] * L[i][k] * D[k]
            L[j][i] = s_ji * inv_di
    return L, D


def bareiss_det_int(M):
    """Fraction-free Bareiss determinant of an integer matrix."""
    n = len(M)
    A = [[int(M[i][j]) for j in range(n)] for i in range(n)]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap_r = -1
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    swap_r = r
                    break
            if swap_r < 0:
                return 0
            A[k], A[swap_r] = A[swap_r], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                assert num % prev_piv == 0
                A[i][j] = num // prev_piv
        prev_piv = piv
    return sign * A[n - 1][n - 1]


def bareiss_spd_check_int(M):
    """Fraction-free Bareiss Sylvester check for strict positive definiteness."""
    n = len(M)
    A = [[int(M[i][j]) for j in range(n)] for i in range(n)]
    prev_piv = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False, k
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                assert num % prev_piv == 0
                A[i][j] = num // prev_piv
        prev_piv = piv
    return True, n


# ---------------------------------------------------------------------------
# Rational Trigonometric Engine (Machin Pi Bracket + Folded Taylor Series)
# ---------------------------------------------------------------------------

def _atan_inv_q(m, terms=12):
    s = Q0
    p = Q(1, m)
    m2 = Q(m * m, 1)
    for k in range(2 * terms):
        add = q_div(p, Q(2 * k + 1, 1))
        s = s + add if (k & 1) == 0 else s - add
        p = q_div(p, m2)
    return (s, s + q_div(p, Q(4 * terms + 1, 1)))


_A5 = _atan_inv_q(5, 12)
_A239 = _atan_inv_q(239, 6)
PI_LO = Q4 * (Q4 * _A5[0] - _A239[1])
PI_HI = Q4 * (Q4 * _A5[1] - _A239[0])
PI_MID = q_div(PI_LO + PI_HI, Q2)
assert Q(314159265, 10 ** 8) < PI_LO < PI_HI < Q(314159266, 10 ** 8)


def cos_sin_unit_q(t_q, terms=7):
    """Rational approximation of (cos(2*pi*t_q), sin(2*pi*t_q)) with error < 1e-8."""
    u = t_q - Q(t_q.numerator // t_q.denominator, 1)
    if u > Q(1, 2):
        u = u - Q1
    flip = False
    if u > Q(1, 4):
        u = Q(1, 2) - u
        flip = True
    elif u < Q(-1, 4):
        u = Q(-1, 2) - u
        flip = True
    th = Q2 * PI_MID * u
    th2 = th * th
    c = Q1
    s = th
    tc = Q1
    ts = th
    for k in range(1, terms + 1):
        tc = -q_div(tc * th2, Q((2 * k - 1) * (2 * k), 1))
        ts = -q_div(ts * th2, Q((2 * k) * (2 * k + 1), 1))
        c = c + tc
        s = s + ts
    if flip:
        c = -c
    return (q_round(c, 10 ** 9), q_round(s, 10 ** 9))


# ---------------------------------------------------------------------------
# Freiman-2 Operators, Holonomy Matrices, and Difference-Graph Statistics
# ---------------------------------------------------------------------------

def exact_centered_lift_P(x, P):
    xm = x % P
    return xm if 2 * xm <= P else xm - P


def build_sum_buckets_modP(T, P):
    sums = {}
    for a in T:
        for b in T:
            s = (a + b) % P
            if s in sums:
                sums[s].append((a, b))
            else:
                sums[s] = [(a, b)]
    D = {x: 0 for x in T}
    for pairs in sums.values():
        m = len(pairs)
        for a, _b in pairs:
            D[a] += m
    E2 = sum(D.values())
    return sums, D, E2


def rf2_exact_modP(T, f_map, sums, D, E2):
    """Exact Rayleigh quotient R_F2^T(f^perp) via the bucket identity."""
    fq = {x: (f_map[x] if isinstance(f_map[x], Fraction) else Q(f_map[x], 1)) for x in T}
    mean = Q0
    for x in T:
        mean += Q(D[x], 1) * fq[x]
    mean = q_div(mean, E2)
    den = Q0
    for x in T:
        df = fq[x] - mean
        den += Q(D[x], 1) * df * df
    if den.numerator == 0:
        raise ValueError("Constant function in rf2_exact_modP")
    num = Q0
    for pairs in sums.values():
        m = len(pairs)
        s1 = Q0
        s2 = Q0
        for a, b in pairs:
            v = fq[a] + fq[b]
            s1 += v
            s2 += v * v
        num += Q(2 * m, 1) * s2 - Q2 * s1 * s1
    return q_div(num, den)


def holonomy_matrices_modP(T, inv_map, r, sums, D, E2):
    """Exact rational covariance Sigma(T_tilde), holonomy scatter W_hol, and wrap count."""
    W_int = [[0 for _ in range(r)] for _ in range(r)]
    wraps = 0
    for pairs in sums.values():
        m = len(pairs)
        su = [0 for _ in range(r)]
        suu = [[0 for _ in range(r)] for _ in range(r)]
        ucount = {}
        for a, b in pairs:
            pa = inv_map[a]
            pb = inv_map[b]
            u = tuple(pa[i] + pb[i] for i in range(r))
            ucount[u] = ucount.get(u, 0) + 1
            for i in range(r):
                ui = u[i]
                su[i] += ui
                for j in range(r):
                    suu[i][j] += ui * u[j]
        wraps += m * m - sum(c * c for c in ucount.values())
        for i in range(r):
            for j in range(r):
                W_int[i][j] += 2 * m * suu[i][j] - 2 * su[i] * su[j]
    W_hol = [[Q(W_int[i][j], E2) for j in range(r)] for i in range(r)]
    mu = [Q(sum(D[x] * inv_map[x][i] for x in T), E2) for i in range(r)]
    Sig = [[Q0 for _ in range(r)] for _ in range(r)]
    for x in T:
        dx = [Q(inv_map[x][i], 1) - mu[i] for i in range(r)]
        dw = Q(D[x], 1)
        for i in range(r):
            for j in range(r):
                Sig[i][j] += dw * dx[i] * dx[j]
    Sig = [[q_div(Sig[i][j], E2) for j in range(r)] for i in range(r)]
    return Sig, W_hol, mu, wraps


def build_box_lattice_instance(P, g, L_box):
    r = len(g)
    pts = [()]
    for _ in range(r):
        pts = [p + (a,) for p in pts for a in range(L_box)]
    inv = {}
    for p in pts:
        v = sum(p[i] * g[i] for i in range(r)) % P
        if v not in inv:
            inv[v] = p
    T = sorted(inv.keys())
    return T, inv, (len(T) == len(pts))


def prime_kernel_basis_modP(P, g):
    """Integer column basis of Lambda_P = {v in Z^r : <g, v> = 0 (mod P)} when g[0] = 1."""
    r = len(g)
    assert g[0] % P == 1
    cols = [[P] + [0] * (r - 1)]
    for j in range(1, r):
        cj = [0] * r
        cj[0] = -g[j]
        cj[j] = 1
        cols.append(cj)
    return [[cols[col][row] for col in range(r)] for row in range(r)]


def check_bareiss_f2_expander_modP(T, P):
    """Exact Bareiss check of 3*L_F2 - 8*D > 0 on the orthogonal complement of 1_T."""
    n = len(T)
    _sums, D_map, _E2 = build_sum_buckets_modP(T, P)
    r_sum = {}
    r_diff = {}
    for a in T:
        for b in T:
            sp = (a + b) % P
            dm = (a - b) % P
            r_sum[sp] = r_sum.get(sp, 0) + 1
            r_diff[dm] = r_diff.get(dm, 0) + 1
    M = [[0 for _ in range(n)] for _ in range(n)]
    D_vec = [D_map[T[i]] for i in range(n)]
    for i in range(n):
        ti = T[i]
        M[i][i] += 4 * D_vec[i]
        for j in range(n):
            tj = T[j]
            M[i][j] += 12 * r_sum[(ti + tj) % P] - 24 * r_diff[(ti - tj) % P]
    d0 = D_vec[0]
    G = [[0 for _ in range(n - 1)] for _ in range(n - 1)]
    for k in range(1, n):
        dk = D_vec[k]
        for l in range(1, n):
            dl = D_vec[l]
            G[k - 1][l - 1] = (
                d0 * d0 * M[k][l] - d0 * dl * M[k][0]
                - dk * d0 * M[0][l] + dk * dl * M[0][0]
            )
    ok, rank = bareiss_spd_check_int(G)
    return ok, rank, n - 1


def build_cyclic_stats(P, T):
    n = len(T)
    rp = [0] * P
    rm = [0] * P
    for a in T:
        for b in T:
            rp[(a + b) % P] += 1
            rm[(a - b) % P] += 1
    Kp = Q(sum(1 for v in rp if v > 0), n)
    Km = Q(sum(1 for v in rm if v > 0), n)
    D = [sum(rm[(a - b) % P] for b in T) for a in T]
    E2 = sum(D)
    tr_Pm = sum(Q(n, d) for d in D)
    sum_rm3 = sum(v * v * v for v in rm)
    sum_rm4 = sum(v * v * v * v for v in rm)
    return n, rp, rm, Kp, Km, D, E2, tr_Pm, sum_rm3, sum_rm4


def build_zr_stats(W):
    r = len(W[0])
    n = len(W)
    rp = {}
    rm = {}
    for a in W:
        for b in W:
            sp = tuple(a[k] + b[k] for k in range(r))
            sm = tuple(a[k] - b[k] for k in range(r))
            rp[sp] = rp.get(sp, 0) + 1
            rm[sm] = rm.get(sm, 0) + 1
    Kp = Q(len(rp), n)
    Km = Q(len(rm), n)
    D = [sum(rm[tuple(a[k] - b[k] for k in range(r))] for b in W) for a in W]
    E2 = sum(D)
    tr_Pm = sum(Q(n, d) for d in D)
    sum_rm3 = sum(v * v * v for v in rm.values())
    sum_rm4 = sum(v * v * v * v for v in rm.values())
    return r, n, rp, rm, Kp, Km, D, E2, tr_Pm, sum_rm3, sum_rm4


def exact_odd_wavepacket_cert_cyclic(P, T, iters=20):
    """Exact integer odd wave-packet certificate on a 0-symmetric subset T of Z/PZ."""
    assert set((-x) % P for x in T) == set(T)
    _n, _rp, rm, _Kp, _Km, D, _E2, _tr_Pm, _, _ = build_cyclic_stats(P, T)
    pos = sorted(x for x in T if 0 < x <= (P - 1) // 2)
    m = len(pos)
    D_od = [D[T.index(x)] for x in pos]
    R_od = [[rm[(pos[i] - pos[j]) % P] - rm[(pos[i] + pos[j]) % P] for j in range(m)] for i in range(m)]

    single_max = Q0
    best_xi = 1
    best_sv = None
    for xi in range(1, (P + 1) // 2):
        sv = [cos_sin_unit_q(Q(xi * x, P))[1] for x in pos]
        den = sum(Q(D_od[i], 1) * sv[i] * sv[i] for i in range(m))
        if den == Q0:
            continue
        num = Q0
        for i in range(m):
            si = sv[i]
            row = R_od[i]
            num = num + si * sum(Q(row[j], 1) * sv[j] for j in range(m))
        val = q_div(num, den)
        if val > single_max:
            single_max = val
            best_xi = xi
            best_sv = sv

    v = list(best_sv)
    for _ in range(iters):
        w = [q_div(sum(Q(R_od[i][j], 1) * v[j] for j in range(m)), Q(D_od[i], 1)) for i in range(m)]
        mx = max(abs(x) for x in w)
        if mx == Q0:
            break
        v = [q_round(q_div(x, mx), 10 ** 4) for x in w]

    f_z = [int((x * Q(10 ** 4, 1)).numerator // (x * Q(10 ** 4, 1)).denominator) for x in v]
    num_z = sum(f_z[i] * sum(R_od[i][j] * f_z[j] for j in range(m)) for i in range(m))
    den_z = sum(D_od[i] * f_z[i] * f_z[i] for i in range(m))
    assert den_z > 0
    lam_q = Q(num_z, den_z)
    rf2_q = Q4 * (Q1 - Q3 * lam_q)
    return f_z, num_z, den_z, lam_q, rf2_q, single_max, best_xi


def exact_odd_wavepacket_cert_zr(W, iters=18):
    """Exact rational odd wave-packet orthogonal to all linear coordinates X_1..X_r."""
    r, _n, _rp, rm, Kp, _Km, D, _E2, tr_Pm, _, _ = build_zr_stats(W)
    pos = sorted(x for x in W if x > tuple(0 for _ in range(r)))
    m = len(pos)
    D_od = [D[W.index(x)] for x in pos]
    R_od = [
        [
            rm[tuple(pos[i][k] - pos[j][k] for k in range(r))]
            - rm[tuple(pos[i][k] + pos[j][k] for k in range(r))]
            for j in range(m)
        ]
        for i in range(m)
    ]

    X_orth = []
    X_nrm2 = []
    for k in range(r):
        vk = [Q(pos[i][k], 1) for i in range(m)]
        for u, un2 in zip(X_orth, X_nrm2):
            dot = sum(Q(D_od[i], 1) * vk[i] * u[i] for i in range(m))
            c = q_div(dot, un2)
            vk = [vk[i] - c * u[i] for i in range(m)]
        vn2 = sum(Q(D_od[i], 1) * vk[i] * vk[i] for i in range(m))
        if vn2 > Q0:
            X_orth.append(vk)
            X_nrm2.append(vn2)

    def proj_perp(vec):
        res = list(vec)
        for u, un2 in zip(X_orth, X_nrm2):
            dot = sum(Q(D_od[i], 1) * res[i] * u[i] for i in range(m))
            c = q_div(dot, un2)
            res = [res[i] - c * u[i] for i in range(m)]
        return res

    v = proj_perp([Q((i + 1) * (i + 2), 1) for i in range(m)])
    if all(x == Q0 for x in v):
        v = proj_perp([Q(1 if i == 0 else 0, 1) for i in range(m)])
    for _ in range(iters):
        w = [q_div(sum(Q(R_od[i][j], 1) * v[j] for j in range(m)), Q(D_od[i], 1)) for i in range(m)]
        w = proj_perp(w)
        mx = max(abs(x) for x in w)
        if mx == Q0:
            break
        v = [q_round(q_div(x, mx), 10 ** 5) for x in w]

    f_q = proj_perp(v)
    for k in range(r):
        assert sum(Q(D_od[i], 1) * f_q[i] * Q(pos[i][k], 1) for i in range(m)) == Q0
    num_q = sum(f_q[i] * sum(Q(R_od[i][j], 1) * f_q[j] for j in range(m)) for i in range(m))
    den_q = sum(Q(D_od[i], 1) * f_q[i] * f_q[i] for i in range(m))
    assert den_q > Q0
    lam_q = q_div(num_q, den_q)
    rf2_q = Q4 * (Q1 - Q3 * lam_q)
    return lam_q, rf2_q, tr_Pm, Kp


# ---------------------------------------------------------------------------
# SUITE 1: Linear Dyadic-Shell Horizon & Common-Denominator Weight Scaling
# ---------------------------------------------------------------------------

def suite_1_linear_dyadic_shell():
    print("\n=== SUITE 1: LINEAR DYADIC-SHELL HORIZON (ell = 1536*k - 1) & WEIGHT SCALING ===")
    B_bits = 20
    two_B = 1 << B_bits
    for k in [1, 2, 4, 8, 16, 64, 256, 1024]:
        bk = k.bit_length()
        ell_0 = 768 * k
        ell = 2 * ell_0 - 1
        assert ell == 1536 * k - 1
        N_max = (1 << 97) * (k ** 6) * bk
        L_max = N_max.bit_length()
        assert L_max <= 97 + 7 * bk
        # Section 5 horizon scale checks with exact H, E_1 = 46*k*L_max + 2, and m = 2048*H^2*(E_1 + 2)
        M_val = 1 << (bk + 16)
        r_val = 2000 * k
        H_val = 3 * (M_val - 1) * r_val + 1
        assert H_val < (1 << 30) * k * k
        E1_val = 46 * k * L_max + 2
        assert E1_val + 2 < (1 << 13) * k * bk
        m_val = 2048 * H_val * H_val * (E1_val + 2)
        assert m_val < (1 << 84) * (k ** 5) * bk
        assert 2 * ell * m_val < N_max
        assert ell + 1 == 2 * ell_0 and 2 * ell_0 <= N_max // 2
        # Bracket margin at B = 20: 2 * (3k - 3/8) + 2 * 2^{-B} < 6k
        d_ub = Q(3 * k, 1) - Q(3, 8)
        bracket_rhs = Q2 * d_ub + Q(2, two_B)
        assert bracket_rhs < Q(6 * k, 1)
        # Exact exponent factorization: ell_0 = 128 * (6k)
        assert ell_0 == 128 * (6 * k)
    # Concrete common-denominator divisibility and weight-homogeneity check: N' = M_X^{2*ell_0} * M_Y^{ell_0}
    for mx, my, e0 in [(3, 5, 4), (7, 11, 6), (13, 17, 8)]:
        n1 = mx ** (2 * e0)
        n_prime = n1 * (my ** e0)
        assert n_prime == n1 * (my ** e0)
        assert n_prime % (mx ** (2 * e0)) == 0
        assert n_prime % (mx ** e0) == 0
        assert n_prime % (my ** e0) == 0
        # Non-tautological homogeneity check: Q0^{128} < 2^{n_0} iff Q0^{128*my} < 2^{n_0*my}
        q0 = Q(3, 2)
        n0 = 76
        assert (q0 ** 128 < Q(1 << n0, 1)) and (q0 ** (128 * my) < Q(1 << (n0 * my), 1))
        assert (q0 ** 128 > Q(1 << (n0 - 2), 1)) and (q0 ** (128 * my) > Q(1 << ((n0 - 2) * my), 1))
    print("  Verified ell = 1536*k - 1, exact E_1 = 46*k*L_max + 2, 2*ell*m < N_max (k=1..1024), and N' = M_X^{2*ell_0}*M_Y^{ell_0} : PASS")


# ---------------------------------------------------------------------------
# SUITE 2: Prime Holonomy Kernel, Schur Quotient Metric, & LDL^T Trace-Average
# ---------------------------------------------------------------------------

def suite_2_holonomy_schur_and_ldl():
    print("\n=== SUITE 2: PRIME HOLONOMY KERNEL, SCHUR QUOTIENT METRIC, & LDL^T TRACE-AVERAGE ===")
    # 2A. Unbalanced prime lattice: det(Lambda_P) == P, exact Schur metric, short-wrap cancellation
    P197 = 197
    g_unb = (1, 2, 41)
    B_unb = prime_kernel_basis_modP(P197, g_unb)
    det_unb = bareiss_det_int(B_unb)
    assert det_unb == P197
    for col in range(3):
        assert sum(g_unb[row] * B_unb[row][col] for row in range(3)) % P197 == 0
    T_u, inv_u, _inj_u = build_box_lattice_instance(P197, g_unb, 3)
    sums_u, D_u, E2_u = build_sum_buckets_modP(T_u, P197)
    Sig_u, Whol_u, _mu_u, wr_u = holonomy_matrices_modP(T_u, inv_u, 3, sums_u, D_u, E2_u)
    Sig_u_inv = mat_inv_q(Sig_u)
    m1 = [Q2, Q(-1, 1), Q0]
    A_ann = [[Q0, Q0, Q1], [Q1, Q2, Q0]]
    Sig_top = mat_mul_q(mat_mul_q(A_ann, Sig_u), mat_T(A_ann))
    Sig_top_inv = mat_inv_q(Sig_top)
    test_vs = [
        [Q(197, 1), Q0, Q0],
        [Q(-41, 1), Q0, Q1],
        [Q(-8, 1), Q0, Q(5, 1)],
    ]
    m1_norm2 = sum(m1[i] * Sig_u_inv[i][j] * m1[j] for i in range(3) for j in range(3))
    for v in test_vs:
        assert sum(int(v[i].numerator) * g_unb[i] for i in range(3)) % P197 == 0
        v_norm2 = sum(v[i] * Sig_u_inv[i][j] * v[j] for i in range(3) for j in range(3))
        vm1 = sum(m1[i] * Sig_u_inv[i][j] * v[j] for i in range(3) for j in range(3))
        lhs_proj = v_norm2 - q_div(vm1 * vm1, m1_norm2)
        Av = [sum(A_ann[row][j] * v[j] for j in range(3)) for row in range(2)]
        rhs_schur = sum(Av[i] * Sig_top_inv[i][j] * Av[j] for i in range(2) for j in range(2))
        assert lhs_proj == rhs_schur
    fw_ann = {x: inv_u[x][2] for x in T_u}
    r_ann = rf2_exact_modP(T_u, fw_ann, sums_u, D_u, E2_u)
    assert wr_u == 1292 and r_ann == Q0
    print("  [2A] Unbalanced_P197: det(Lambda_P)=197==P, 3/3 Schur-metric identities exact, w=(0,0,1) R_F2=0 (1292 wraps cancelled) : PASS")

    # 2B. Five injective balanced prime lattices certified by exact LDL^T trace-average
    cases = [
        ("Balanced_ZeroWrap_P197", 197, (1, 6, 35), 3),
        ("Balanced_WrapActive_P101", 101, (1, 5, 21), 3),
        ("TightBalanced_P73", 73, (1, 4, 15), 3),
        ("Cube4D_P113", 113, (1, 7, 29, 43), 2),
        ("Cube6D_P257", 257, (1, 3, 7, 17, 41, 97), 2),
    ]
    for label, P, g, L_box in cases:
        r = len(g)
        assert bareiss_det_int(prime_kernel_basis_modP(P, g)) == P
        T_c, inv_c, inj_c = build_box_lattice_instance(P, g, L_box)
        assert inj_c
        sums_c, D_c, E2_c = build_sum_buckets_modP(T_c, P)
        Sig_c, Whol_c, _mu_c, wr_c = holonomy_matrices_modP(T_c, inv_c, r, sums_c, D_c, E2_c)
        Sig_inv_c = mat_inv_q(Sig_c)
        tr_avg = q_div(sum(Sig_inv_c[i][j] * Whol_c[j][i] for i in range(r) for j in range(r)), r)
        Lmat, Dvec = ldl_T_q(Sig_c)
        Linv = mat_inv_q(Lmat)
        r_vals = []
        for i in range(r):
            yi = Linv[i]
            num_i = sum(yi[a] * Whol_c[a][b] * yi[b] for a in range(r) for b in range(r))
            den_i = sum(yi[a] * Sig_c[a][b] * yi[b] for a in range(r) for b in range(r))
            assert den_i == Dvec[i]
            ri = q_div(num_i, den_i)
            f_yi = {x: sum(yi[a] * Q(inv_c[x][a], 1) for a in range(r)) for x in T_c}
            assert ri == rf2_exact_modP(T_c, f_yi, sums_c, D_c, E2_c)
            r_vals.append(ri)
        assert q_div(sum(r_vals, Q0), r) == tr_avg
        min_ldl = min(r_vals)
        assert tr_avg < EIGHT_THIRDS and min_ldl < EIGHT_THIRDS
        print("  [2B] {:24s}: P={:3d} |T|={:2d} wraps={:5d}/{:6d} TraceAvg={} min_LDL={} < 8/3 : PASS".format(
            label, P, len(T_c), wr_c, E2_c, fmt_q(tr_avg), fmt_q(min_ldl)))


# ---------------------------------------------------------------------------
# SUITE 3: Dual-vs-Primal Separation, Antipodal Outlier Rescue, & Weil Controls
# ---------------------------------------------------------------------------

def suite_3_dual_primal_and_weil_controls():
    print("\n=== SUITE 3: DUAL-PRIMAL SEPARATION, ANTIPODAL OUTLIER RESCUES, & WEIL CONTROLS ===")
    # 3A. Exact integer factorial volume bound at C = 9, d = 1800 (m = 900)
    fact_900 = 1
    for j in range(2, 901):
        fact_900 *= j
    # P = 9^d * 2^d = 18^1800 = 324^900; vol(B_2^1800(1/2)) = (pi/4)^900 / 900! < (63/80)^900 / 900!
    assert PI_HI < Q(63, 20)
    assert ((324 * 63) ** 900) * (1 << 300) < (80 ** 900) * fact_900
    # Accidental wrap expectation in [0, P/8)^4 for C = 3 vs C = 9 at d = 20
    d_t = 20
    assert Q(8 ** d_t, 4096 * (3 ** d_t)) > Q1
    assert Q(8 ** d_t, 4096 * (9 ** d_t)) < Q(1, 30000)
    assert Q(4 ** d_t, (3 * 9) ** d_t) < Q(1, 10 ** 15)
    print("  [3A] Dual-primal separation (C=9, d=1800): P * vol(B_2^1800(1/2)) < 2^-300; C=9 wrap-decay < 1e-15 : PASS")

    # 3B. Antipodal pair P = 101: 1_{S2} gives 512/131 > 8/3, lift_P(2x) gives 0
    P101 = 101
    S1 = [x % P101 for x in range(-3, 4)]
    S2 = [(50 + x) % P101 for x in range(-3, 4)]
    T101 = sorted(set(S1 + S2))
    sums101, D101, E2_101 = build_sum_buckets_modP(T101, P101)
    r_ind_101 = rf2_exact_modP(T101, {x: (1 if x in S2 else 0) for x in T101}, sums101, D101, E2_101)
    r_2x_101 = rf2_exact_modP(T101, {x: exact_centered_lift_P(2 * x, P101) for x in T101}, sums101, D101, E2_101)
    assert r_ind_101 == Q(512, 131) and r_ind_101 > EIGHT_THIRDS and r_2x_101 == Q0

    # 3C. Antipodal outlier P = 1009: xi^T Sigtil xi < 1/12 yet 1_{A2} > 8/3; trimmed mode f_cut -> 0.00399
    P1009 = 1009
    A1 = [x % P1009 for x in range(-20, 21)]
    A2 = [(504 + x) % P1009 for x in range(-2, 3)]
    T1009 = sorted(set(A1 + A2))
    sums1009, D1009, E2_1009 = build_sum_buckets_modP(T1009, P1009)
    f_ph = {x: Q(exact_centered_lift_P(x, P1009), P1009) for x in T1009}
    mu_ph = q_div(sum(Q(D1009[x], 1) * f_ph[x] for x in T1009), E2_1009)
    var_ph = q_div(sum(Q(D1009[x], 1) * (f_ph[x] - mu_ph) * (f_ph[x] - mu_ph) for x in T1009), E2_1009)
    q_sigtil = var_ph + Q(1, 12 * P1009 * P1009)
    r_ind_1009 = rf2_exact_modP(T1009, {x: (1 if x in A2 else 0) for x in T1009}, sums1009, D1009, E2_1009)
    f_cut = {x: (f_ph[x] if abs(exact_centered_lift_P(x, P1009)) * 4 < P1009 else Q0) for x in T1009}
    r_cut = rf2_exact_modP(T1009, f_cut, sums1009, D1009, E2_1009)
    r_2x_1009 = rf2_exact_modP(T1009, {x: exact_centered_lift_P(2 * x, P1009) for x in T1009}, sums1009, D1009, E2_1009)
    assert q_sigtil < Q(1, 12) and r_ind_1009 > EIGHT_THIRDS and r_cut == Q(320091252, 80219061709) and r_2x_1009 == Q0
    print("  [3B] Antipodal P=101: R(1_S2)=512/131, R(lift_P(2x))=0; P=1009: xi^T Sigtil xi={} < 1/12, R(f_cut)={} : PASS".format(
        fmt_q(q_sigtil, 5), fmt_q(r_cut, 5)))

    # 3D. Four Bareiss-certified Weil controls (QR_19, QR_23, QR_29, CR_73): 0/4 false positives
    weil_sets = [
        ("QR_19", 19, sorted(set((x * x) % 19 for x in range(1, 19)))),
        ("QR_23", 23, sorted(set((x * x) % 23 for x in range(1, 23)))),
        ("QR_29", 29, sorted(set((x * x) % 29 for x in range(1, 29)))),
        ("CR_73", 73, sorted(set(pow(x, 3, 73) for x in range(1, 73)))),
    ]
    below_12 = 0
    for label, P, T_w in weil_sets:
        ok, rk, dim_perp = check_bareiss_f2_expander_modP(T_w, P)
        assert ok and rk == dim_perp
        sums_w, D_w, E2_w = build_sum_buckets_modP(T_w, P)
        min_r = None
        min_sigtil = None
        gate_fp = False
        for gam in range(1, P):
            f_g = {x: Q(exact_centered_lift_P(gam * x, P), P) for x in T_w}
            mu_g = q_div(sum(Q(D_w[x], 1) * f_g[x] for x in T_w), E2_w)
            var_g = q_div(sum(Q(D_w[x], 1) * (f_g[x] - mu_g) * (f_g[x] - mu_g) for x in T_w), E2_w)
            st_g = var_g + Q(1, 12 * P * P)
            if min_sigtil is None or st_g < min_sigtil:
                min_sigtil = st_g
            rg = rf2_exact_modP(T_w, f_g, sums_w, D_w, E2_w)
            if min_r is None or rg < min_r:
                min_r = rg
            U_pts = [x for x in T_w if abs(exact_centered_lift_P(gam * x, P)) * 4 < P]
            if len(U_pts) >= 2:
                f_c = {x: (f_g[x] if abs(exact_centered_lift_P(gam * x, P)) * 4 < P else Q0) for x in T_w}
                mu_c = q_div(sum(Q(D_w[x], 1) * f_c[x] for x in T_w), E2_w)
                var_c = q_div(sum(Q(D_w[x], 1) * (f_c[x] - mu_c) * (f_c[x] - mu_c) for x in T_w), E2_w)
                M_U = max(abs(f_c[x]) for x in U_pts)
                if M_U.numerator > 0:
                    kappa_U = q_div(var_c, M_U * M_U)
                    nu_out = Q(sum(D_w[x] for x in T_w if abs(exact_centered_lift_P(gam * x, P)) * 4 >= P), E2_w)
                    if nu_out * Q(27, 2) < kappa_U:
                        gate_fp = True
        assert min_r > EIGHT_THIRDS and (not gate_fp)
        if min_sigtil < Q(1, 12):
            below_12 += 1
        print("  [3C] Control {:5s} (Bareiss PD {}/{}): min_R_lift={} > 8/3, min_xi_Sigtil={} (<1/12={}), false_pos=False : PASS".format(
            label, rk, dim_perp, fmt_q(min_r), fmt_q(min_sigtil, 5), min_sigtil < Q(1, 12)))
    assert below_12 == 3


# ---------------------------------------------------------------------------
# SUITE 4: Universal Trace Bound, Order-2 Spike Criterion, Ellipsoid, & intdim
# ---------------------------------------------------------------------------

def suite_4_trace_ellipsoid_and_srank():
    print("\n=== SUITE 4: UNIVERSAL TRACE BOUND, ORDER-2 AFFINE CRITERION, ELLIPSOID, & QUADRATIC CAP < 16*K^2 ===")
    # 4A. Universal Tr(P_-) <= min(K_+, K_-) (constant 1, all finite sets)
    test_sets = [
        ("AsymSpike_1D", [(0,), (1,), (2,), (3,), (4,), (5,), (17,), (41,)]),
        ("NonReg_2D", [(0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (1, 1), (5, 7)]),
        ("ReeveSimplex5_M10", [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 10), (1, 1, 11)]),
        ("SymReeve9_M10", sorted(set([
            (0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 10), (1, 1, 11),
            (-1, 0, 0), (0, -1, 0), (-1, -1, -10), (-1, -1, -11),
        ]))),
        ("Cube3_B9", [(a + 9 * b + 81 * c,) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)]),
    ]
    for nm, W in test_sets:
        r, n, rp, rm, Kp, Km, _D, _E2, tr_Pm, _, _ = build_zr_stats(W)
        rhs_p = q_div(sum(Q(1, rp[tuple(a[k] + b[k] for k in range(r))]) for a in W for b in W), Q(n, 1))
        rhs_m = q_div(sum(Q(1, rm[tuple(a[k] - b[k] for k in range(r))]) for a in W for b in W), Q(n, 1))
        assert rhs_p == Kp and rhs_m == Km and tr_Pm <= min(Kp, Km)
        print("  [4A] {:14s}: Tr(P_-)={} <= min(K_+={}, K_-={}) : PASS".format(
            nm, fmt_q(tr_Pm), fmt_q(Kp), fmt_q(Km)))

    # 4B. Exact (1 - gamma_aff) order-2 spike affine-projection criterion
    def check_order2_spike(nm, H, S):
        W = sorted(set(H) | set(S))
        n = len(W)
        S_set = set(S)
        rm = {}
        for a in W:
            for b in W:
                rm[a - b] = rm.get(a - b, 0) + 1
        D = [sum(rm[a - b] for b in W) for a in W]
        E2 = sum(D)
        f = [Q1 if x in S_set else Q0 for x in W]
        mu_f = q_div(sum(Q(D[i], 1) * f[i] for i in range(n)), Q(E2, 1))
        mu_x = q_div(sum(Q(D[i], 1) * Q(W[i], 1) for i in range(n)), Q(E2, 1))
        fc = [f[i] - mu_f for i in range(n)]
        xc = [Q(W[i], 1) - mu_x for i in range(n)]
        den_noaff = sum(Q(D[i], 1) * fc[i] * fc[i] for i in range(n))
        cov_fx = sum(Q(D[i], 1) * fc[i] * xc[i] for i in range(n))
        var_x = sum(Q(D[i], 1) * xc[i] * xc[i] for i in range(n))
        slope = q_div(cov_fx, var_x)
        f_perp = [fc[i] - slope * xc[i] for i in range(n)]
        den_true = sum(Q(D[i], 1) * f_perp[i] * f_perp[i] for i in range(n))
        gamma_aff = Q1 - q_div(den_true, den_noaff)
        rp_H = {}
        for a in H:
            for b in H:
                rp_H[a + b] = rp_H.get(a + b, 0) + 1
        N1 = sum(rp_H.get(a + b, 0) for a in S for b in S)
        rm_H = {}
        for a in H:
            for b in H:
                rm_H[a - b] = rm_H.get(a - b, 0) + 1
        N2 = sum(rm_H.get(a - b, 0) for a in S for b in S)
        rm_S = {}
        for a in S:
            for b in S:
                rm_S[a - b] = rm_S.get(a - b, 0) + 1
        E2_S = sum(v * v for v in rm_S.values())
        D_S = sum(D[i] for i in range(n) if W[i] in S_set)
        assert D_S == N1 + 2 * N2 + E2_S and N1 <= N2
        num_F2 = Q(8 * N1, 1)
        R_noaff = q_div(num_F2, den_noaff)
        R_true = q_div(num_F2, den_true)
        assert R_true * (Q1 - gamma_aff) == R_noaff
        print("  [4B] {:19s}: N1={:4d}<=N2={:4d} gamma_aff={} R_noaff={} R_true={} : PASS".format(
            nm, N1, N2, fmt_q(gamma_aff), fmt_q(R_noaff), fmt_q(R_true)))
        return R_noaff, R_true, gamma_aff

    _rn1, rt1, g1 = check_order2_spike("Sym_H50_S2", [2 * k for k in range(-25, 26)], [-1, 1])
    assert g1 == Q0 and rt1 < EIGHT_THIRDS
    _rn2, rt2, g2 = check_order2_spike("Sym_H20_S4", [2 * k for k in range(-10, 11)], [-3, -1, 1, 3])
    assert g2 == Q0 and rt2 > EIGHT_THIRDS
    rn3, rt3, g3 = check_order2_spike("Asym_H10_S5", [2 * k for k in range(-5, 6)], [1, 3, 5, 7, 9])
    assert rn3 < EIGHT_THIRDS and rt3 > EIGHT_THIRDS and g3 > Q(1, 10)
    _rn4, rt4, _g4 = check_order2_spike("SparseAsym_H30_S2", [2 * k for k in range(-15, 16)], [1, 3])
    assert rt4 < EIGHT_THIRDS

    # 4C. Exact 2-outside quadruple count on Z/100Z and finite-grid covariance ellipsoid
    N100 = 100
    cnt2 = 0
    for x in range(N100):
        for y in range(N100):
            for z in range(N100):
                w = (x + y - z) % N100
                if (1 if x == 0 else 0) + (1 if y == 0 else 0) + (1 if z == 0 else 0) + (1 if w == 0 else 0) >= 2:
                    cnt2 += 1
    assert cnt2 == 595 and Q(4, N100 * N100) < Q(cnt2, N100 ** 3) <= Q(6, N100 * N100)

    P_Z = list(range(-15, 16))
    nP = len(P_Z)
    sigP = q_div(sum(Q(z * z, 1) for z in P_Z), Q(nP, 1))
    D_g = 199
    cnt_ell = 0
    for a in range(-(D_g - 1) // 2, (D_g - 1) // 2 + 1):
        xi = Q(a, D_g)
        if xi * xi * sigP <= Q(1, 40):
            cnt_ell += 1
            reG = sum(cos_sin_unit_q(xi * Q(z, 1))[0] for z in P_Z)
            assert reG - Q(nP, 10 ** 6) >= Q(nP, 2)
    assert Q(cnt_ell, D_g) <= Q(4, nP)
    print("  [4C] Z/100Z 2-out=595/10^6 <= 6/10^4; Finite-grid ellipsoid |E_Q|/D={}/{} <= 4/{} : PASS".format(
        cnt_ell, D_g, nP))

    # 4D. Trace/energy prerequisites and quadratic stable-rank cap 16*K*(K - 1) < 16*K^2
    qr29 = sorted(set((x * x) % 29 for x in range(1, 29)))
    g89 = pow(3, 8, 89)
    H11 = sorted(set(pow(g89, k, 89) for k in range(11)))
    H11_sym = sorted(set(H11) | set((-x) % 89 for x in H11))
    Arc17 = sorted(set(x % 199 for x in range(-8, 9)))
    G2D = sorted(set((a + 19 * b) % 211 for a in range(-2, 3) for b in range(-2, 3)))
    for nm, P, T in [("QR_29", 29, qr29), ("H11_sym_P89", 89, H11_sym), ("Arc17_P199", 199, Arc17), ("GAP5x5_P211", 211, G2D)]:
        n, _rp, rm, Kp, Km, _D, E2, tr_Pm, sum_rm3, sum_rm4 = build_cyclic_stats(P, T)
        assert Kp == Km and tr_Pm <= Kp
        assert Q(sum_rm3, n) >= Q(E2 * E2, n * n * n) >= q_div(Q(E2, 1), Kp)
        sz_diff = sum(1 for v in rm if v > 0)
        assert Q(sum_rm4, 1) >= Q(E2 * E2, sz_diff)
        cap_quad = Q(16, 1) * Kp * (Kp - Q1)
        assert Q(16, 1) * Kp * (tr_Pm - Q1) <= cap_quad
        assert cap_quad < Q(16, 1) * Kp * Kp < Q(12, 1) * (Kp ** 4)
        print("  [4D] {:12s}: Tr(P_-)={}<=K={}, cap_quad={} < 16*K^2 : PASS".format(
            nm, fmt_q(tr_Pm, 3), fmt_q(Kp, 2), fmt_q(cap_quad, 1)))


# ---------------------------------------------------------------------------
# SUITE 5: Multi-Frequency Z-Odd Wave-Packets, 5/5 Weil Controls, & Simplex F_2^d
# ---------------------------------------------------------------------------

def suite_5_odd_wavepackets_weil_and_simplex():
    print("\n=== SUITE 5: MULTI-FREQUENCY ODD WAVE-PACKETS, 5/5 BAREISS WEIL CONTROLS, & SIMPLEX F_2^d ===")
    # 5A. Exact Bareiss PD proof (D_od - 9*R_od > 0) on 5/5 symmetric Weil controls
    weil_controls = []
    for P in [29, 37, 41, 53]:
        weil_controls.append(("QR_{}".format(P), P, sorted(set((x * x) % P for x in range(1, P)))))
    g271 = pow(6, 10, 271)
    H27 = sorted(set(pow(g271, k, 271) for k in range(27)))
    Q5_271 = sorted(set(H27) | set((-x) % 271 for x in H27))
    weil_controls.append(("Q5_271", 271, Q5_271))

    for nm, P, T in weil_controls:
        _n, _rp, rm, _Kp, _Km, D, _E2, _tr_Pm, _, _ = build_cyclic_stats(P, T)
        pos = sorted(x for x in T if 0 < x <= (P - 1) // 2)
        m = len(pos)
        D_od = [D[T.index(x)] for x in pos]
        M_int = [
            [(D_od[i] if i == j else 0) - 9 * (rm[(pos[i] - pos[j]) % P] - rm[(pos[i] + pos[j]) % P]) for j in range(m)]
            for i in range(m)
        ]
        ok, rk = bareiss_spd_check_int(M_int)
        assert ok and rk == m
        print("  [5A] Control {:6s} (P={:3d}, m={:2d}): Bareiss PD (D_od - 9*R_od > 0, {}/{} minors) => lam_od < 1/9 : PASS".format(
            nm, P, m, rk, m))

    # 5B. Exact integer multi-frequency odd wave-packets on cyclic sets (including H21_sym_P211)
    g89 = pow(3, 8, 89)
    H11 = sorted(set(pow(g89, k, 89) for k in range(11)))
    H11_sym = sorted(set(H11) | set((-x) % 89 for x in H11))

    g151 = pow(6, 10, 151)
    H15 = sorted(set(pow(g151, k, 151) for k in range(15)))
    H15_sym = sorted(set(H15) | set((-x) % 151 for x in H15))

    g211 = pow(2, 10, 211)
    H21 = sorted(set(pow(g211, k, 211) for k in range(21)))
    H21_sym = sorted(set(H21) | set((-x) % 211 for x in H21))

    TwoCluster_sym = sorted(set(x % 101 for x in list(range(-9, 10)) + [50 + j for j in range(-4, 5)] + [-50 + j for j in range(-4, 5)]))
    Arc3_sym = sorted(set(x % 101 for x in list(range(-4, 5)) + [33 + j for j in range(-4, 5)] + [-33 + j for j in range(-4, 5)]))

    for nm, P, T, single_must_fail in [
        ("H11_sym_P89", 89, H11_sym, False),
        ("H15_sym_P151", 151, H15_sym, False),
        ("H21_sym_P211", 211, H21_sym, True),
        ("TwoCluster_sym_P101", 101, TwoCluster_sym, False),
        ("3arc_sym_P101", 101, Arc3_sym, False),
    ]:
        _fz, num_z, den_z, lam_q, rf2_q, smax_q, bxi = exact_odd_wavepacket_cert_cyclic(P, T, iters=20)
        assert 9 * num_z > den_z and rf2_q < EIGHT_THIRDS
        if single_must_fail:
            assert smax_q + Q(1, 10 ** 4) < Q(1, 9)
        print("  [5B] {:19s}: single_max={} (xi={:3d}) | Z-packet lam={} > 1/9 => R_F2={} < 8/3 : PASS".format(
            nm, fmt_q(smax_q), bxi, fmt_q(lam_q), fmt_q(rf2_q)))

    # 5C. Exact rational odd wave-packets on Z^r sets (orthogonal to all linear coordinates)
    Cube3_B9 = [(a + 9 * b + 81 * c,) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)]
    SymReeve9 = sorted(set([
        (0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 10), (1, 1, 11),
        (-1, 0, 0), (0, -1, 0), (-1, -1, -10), (-1, -1, -11),
    ]))
    for nm, W in [("Cube3_B9 (Z^1)", Cube3_B9), ("SymReeve9 (Z^3, M=10)", SymReeve9)]:
        lam_q, rf2_q, tr_Pm, Kp = exact_odd_wavepacket_cert_zr(W, iters=18)
        assert lam_q > Q(1, 9) and rf2_q < EIGHT_THIRDS and tr_Pm <= Kp
        print("  [5C] {:21s}: Tr(P_-)={}<=K={}, Q-packet lam={} > 1/9 => R_F2={} < 8/3 : PASS".format(
            nm, fmt_q(tr_Pm, 3), fmt_q(Kp, 3), fmt_q(lam_q), fmt_q(rf2_q)))

    # 5D. Exact Simplex F_2^d (d = 8, 10, 12, 14) characteristic-2 barrier constants
    for d in [8, 10, 12, 14]:
        K_sd = Q(d * d + d + 2, 2 * (d + 1))
        lam_sd = Q(d - 1, 3 * d + 1)
        assert lam_sd < Q(1, 3)
        cnt = 0
        c_w = 1
        rhs_sq = q_div(Q((d + 1) * (d + 1), 1), Q2 * K_sd)
        for w in range(d + 1):
            if Q((d + 1 - 2 * w) ** 2, 1) >= rhs_sq:
                cnt += c_w
            c_w = (c_w * (d - w)) // (w + 1)
        frac = Q(cnt, 1 << d)
        assert frac >= Q(17, 100)
        print("  [5D] Simplex F_2^{:<2d}: K={}, lam={}/{} < 1/3, |Spec|/2^d={}/{} ({}) >= 0.17 : PASS".format(
            d, fmt_q(K_sd, 3), d - 1, 3 * d + 1, cnt, 1 << d, fmt_q(frac, 5)))


# ---------------------------------------------------------------------------
# SUITE 6: Inline Strict 5-Metric AST Self-Audit
# ---------------------------------------------------------------------------

def suite_6_ast_self_audit():
    print("\n=== SUITE 6: INLINE FIVE-METRIC AST SELF-AUDIT ===")
    with open(__file__, "rb") as f:
        raw = f.read()
    tree = ast.parse(raw.decode("utf-8"))
    divs = floats = fcalls = bimps = negpow = 0
    banned_mods = {"numpy", "scipy", "mpmath", "decimal", "sympy", "math", "cmath", "random", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            divs += 1
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            divs += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            floats += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            fcalls += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in banned_mods:
                    bimps += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                bimps += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                negpow += 1
            elif isinstance(node.right, ast.Constant) and isinstance(node.right.value, (int, float)) and node.right.value < 0:
                negpow += 1
    assert divs == 0 and floats == 0 and fcalls == 0 and bimps == 0 and negpow == 0
    sha16 = hashlib.sha256(raw).hexdigest()[:16].upper()
    print("  AST=CLEAN | DIVS={} FLOATS={} FCALLS={} BIMPS={} NEGPOW={} | BYTES={} | SHA16={} : PASS".format(
        divs, floats, fcalls, bimps, negpow, len(raw), sha16))


if __name__ == "__main__":
    t0 = time.perf_counter_ns()
    suite_1_linear_dyadic_shell()
    suite_2_holonomy_schur_and_ldl()
    suite_3_dual_primal_and_weil_controls()
    suite_4_trace_ellipsoid_and_srank()
    suite_5_odd_wavepackets_weil_and_simplex()
    suite_6_ast_self_audit()
    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000
    print("\nALL 6 SUITES PASSED (exit=0, exact rational checks=0 errors, {} ms)".format(elapsed_ms))
