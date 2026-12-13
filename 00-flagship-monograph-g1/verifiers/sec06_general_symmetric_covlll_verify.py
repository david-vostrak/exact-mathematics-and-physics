#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák
"""
sec06_general_symmetric_covlll_verify.py -- Exact-(Z, Q) General 0-Symmetric Convex Rigidity Verifier (Section 6).

Verifies:
  1. Exact rational constant check for Theorem 6.6:
     |B_2^r(8r) cap Z^r| <= 12^r (via b = 16/15 geometric tail bound) and
     |E_Sigma^{cov}(2r) cap Z^r|^2 <= 36^{2r} * prod_i max(1, d_i(U))
     without C_2, tau_0 > 0, or coordinate-sign-invariance, for arbitrary center mu.
  2. Exact point-by-point verification of the triangular modulo injection (q, c):
     strict injectivity (100% inverse recovery) and ||q||_2^2 <= 8r on every point,
     including non-zero rational centers mu != 0.
  3. Exact rational LDL^T + primal Cov-LLL(Sigma^{-1}) + dual Cov-LLL(Sigma) +
     exact Fincke-Pohst lattice counting of |E_Sigma^{opt} cap Z^r| and |E_Sigma^{cov}(2r) cap Z^r|.
  4. Theorem 6.7 verification: Blichfeldt lower bounds, Cramer-optimal basis V,
     and exact rational Minkowski lemma.
  5. Full benchmark suite across five non-sign-invariant symmetric convex families
     (sheared diagonal strips, SL_r(Z)-sheared cross-polytopes and boxes, non-unimodular
     parallelepipeds, symmetric zonotopes, and D_4 / A_3 Voronoi cells).

Exact arithmetic specification:
  - 0 floats, 0 bare '/' (ast.Div), 0 transcendentals; inline AST self-audit runs first.
"""

import ast
from fractions import Fraction
from itertools import combinations, product
from math import factorial, gcd, isqrt
import os
import time


def ast_exact_arithmetic_self_audit(filepath: str) -> None:
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=filepath)
    bad = []
    banned_calls = {
        "float", "pow", "log", "log2", "log10", "exp",
        "sqrt", "sin", "cos", "tan", "pi", "e",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad.append(f"ast.Div at line {node.lineno}")
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            bad.append(f"float literal {node.value!r} at line {node.lineno}")
        elif isinstance(node, ast.Call):
            fn = node.func
            name = (
                fn.id if isinstance(fn, ast.Name)
                else (fn.attr if isinstance(fn, ast.Attribute) else None)
            )
            if name in banned_calls:
                bad.append(f"banned call {name}() at line {node.lineno}")
    if bad:
        raise AssertionError("Exact-arithmetic AST check failed: " + "; ".join(bad))


def qdiv(a, b) -> Fraction:
    fa = a if isinstance(a, Fraction) else Fraction(a)
    fb = b if isinstance(b, Fraction) else Fraction(b)
    if fb == 0:
        raise ZeroDivisionError("qdiv by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def qfloor(q: Fraction) -> int:
    return q.numerator // q.denominator


def qceil(q: Fraction) -> int:
    return -((-q.numerator) // q.denominator)


def qround_nearest(q: Fraction) -> int:
    return qfloor(q + Fraction(1, 2))


def fmt_dec(q: Fraction, digits: int = 4) -> str:
    q = q if isinstance(q, Fraction) else Fraction(q)
    neg = q < 0
    if neg:
        q = -q
    scale = 10 ** digits
    scaled = (q.numerator * scale + (q.denominator // 2)) // q.denominator
    ip = scaled // scale
    fp = scaled % scale
    sign = "-" if neg and scaled != 0 else ""
    if digits == 0:
        return f"{sign}{ip}"
    return f"{sign}{ip}.{fp:0{digits}d}"


# ==============================================================================
# Exact Pure-Q Linear Algebra: Inverse, Det, LDL^T, Gram-Schmidt, Cov-LLL
# ==============================================================================

def mat_T(A):
    m = len(A)
    n = len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_vec(A, v):
    return [sum(row[j] * v[j] for j in range(len(v))) for row in A]


def mat_det_exact(M) -> Fraction:
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = qdiv(A[r][col], pv)
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    return det


def mat_inv_exact(M):
    n = len(M)
    A = [
        [Fraction(M[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for c in range(2 * n):
            A[col][c] = qdiv(A[col][c], pv)
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for c in range(2 * n):
                    A[r][c] -= fac * A[col][c]
    return [row[n:] for row in A]


def ldlt_exact(S):
    """Exact rational LDL^T of SPD matrix S: S = L * diag(d) * L^T, L unit lower-triangular."""
    n = len(S)
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    d = [Fraction(0)] * n
    for j in range(n):
        s_jj = Fraction(S[j][j])
        for k in range(j):
            s_jj -= L[j][k] * L[j][k] * d[k]
        if s_jj <= 0:
            raise ValueError(f"Matrix not SPD at pivot {j}: {s_jj}")
        d[j] = s_jj
        for i in range(j + 1, n):
            s_ij = Fraction(S[i][j])
            for k in range(j):
                s_ij -= L[i][k] * L[j][k] * d[k]
            L[i][j] = qdiv(s_ij, d[j])
    return L, d


def rt_d_r_exact(G):
    """Exact rational R^T * diag(lam) * R of SPD matrix G (R unit upper-triangular)."""
    L, lam = ldlt_exact(G)
    return mat_T(L), lam


def gram_lll_exact(M, delta: Fraction = Fraction(3, 4)):
    """
    Exact pure-Q LLL reduction of Z^r with respect to SPD Gram matrix M.
    Returns U (r x r integer unimodular matrix whose COLUMNS are reduced basis b_1..b_r),
    reduced Gram matrix G_red = U^T M U, Gram-Schmidt R (unit upper-tri), and lam = ||b_i*||_M^2.
    """
    r = len(M)
    B = [[1 if i == j else 0 for i in range(r)] for j in range(r)]

    def inner_M(u, v) -> Fraction:
        total = Fraction(0)
        for i in range(r):
            ui = u[i]
            if ui:
                row_i = M[i]
                acc = Fraction(0)
                for j in range(r):
                    vj = v[j]
                    if vj:
                        acc += row_i[j] * vj
                total += ui * acc
        return total

    def compute_gs():
        G = [[inner_M(B[i], B[j]) for j in range(r)] for i in range(r)]
        R, lam = rt_d_r_exact(G)
        return G, R, lam

    G, R, lam = compute_gs()
    k = 1
    while k < r:
        changed = False
        for j in range(k - 1, -1, -1):
            mu_kj = R[j][k]
            if abs(mu_kj) > Fraction(1, 2):
                q = qround_nearest(mu_kj)
                if q != 0:
                    B[k] = [B[k][t] - q * B[j][t] for t in range(r)]
                    changed = True
                    for i in range(j):
                        R[i][k] -= q * R[i][j]
                    R[j][k] -= q
        if changed:
            G, R, lam = compute_gs()
        mu_prev = R[k - 1][k]
        if lam[k] >= (delta - mu_prev * mu_prev) * lam[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            G, R, lam = compute_gs()
            k = max(k - 1, 1)

    U = [[B[j][i] for j in range(r)] for i in range(r)]
    det_u = mat_det_exact(U)
    assert det_u in (Fraction(1), Fraction(-1)), f"Non-unimodular LLL U: det={det_u}"
    for j in range(r):
        for i in range(j):
            assert abs(R[i][j]) <= Fraction(1, 2)
    for k_idx in range(1, r):
        mu_p = R[k_idx - 1][k_idx]
        assert lam[k_idx] >= (delta - mu_p * mu_p) * lam[k_idx - 1]
    return U, G, R, lam


# ==============================================================================
# Exact Covariance, Fincke-Pohst Enumeration, & Theorem G1 Injection Verifier
# ==============================================================================

def exact_covariance(pts, r: int):
    N = len(pts)
    mu = [qdiv(sum(p[i] for p in pts), N) for i in range(r)]
    Sigma = [[Fraction(0)] * r for _ in range(r)]
    for p in pts:
        d = [p[i] - mu[i] for i in range(r)]
        for i in range(r):
            di = d[i]
            if di:
                for j in range(i, r):
                    Sigma[i][j] += di * d[j]
    for i in range(r):
        for j in range(i, r):
            val = qdiv(Sigma[i][j], N)
            Sigma[i][j] = val
            Sigma[j][i] = val
    return mu, Sigma


def enumerate_ellipsoid_fp(G_red, rho: Fraction, center=None, limit: int = 200000):
    """Exact pure-Q Fincke-Pohst enumeration of {z in Z^r : (z - c)^T G_red (z - c) <= rho}."""
    r = len(G_red)
    R, lam = rt_d_r_exact(G_red)
    c_tilde = [Fraction(0)] * r if center is None else mat_vec(R, center)

    pts = []
    count = [0]
    z = [0] * r

    def rec(i: int, rem: Fraction):
        alpha = -c_tilde[i]
        for j in range(i + 1, r):
            alpha += R[i][j] * z[j]
        bound_sq = qdiv(rem, lam[i])
        if bound_sq < 0:
            return
        m = qround_nearest(-alpha)
        rad = isqrt(qfloor(bound_sq)) + 1
        lo = m - rad
        hi = m + rad
        while lo <= hi:
            v = lo + alpha
            if v * v <= bound_sq:
                break
            lo += 1
        while hi >= lo:
            v = hi + alpha
            if v * v <= bound_sq:
                break
            hi -= 1
        if lo > hi:
            return
        if i == 0:
            cnt_here = hi - lo + 1
            count[0] += cnt_here
            if pts is not None:
                if count[0] <= limit:
                    for val in range(lo, hi + 1):
                        z[0] = val
                        pts.append(tuple(z))
                else:
                    pts.clear()
                    pts.append("OVER_LIMIT")
            return
        for val in range(lo, hi + 1):
            z[i] = val
            diff = val + alpha
            nrem = rem - lam[i] * diff * diff
            if nrem >= 0:
                rec(i - 1, nrem)

    rec(r - 1, rho)
    if pts and pts[0] == "OVER_LIMIT":
        return count[0], None
    return count[0], pts


def verify_thm_g1_injection(G_red, rho: Fraction, pts_ell, center=None):
    """Point-by-point verification of Theorem G1 injection Phi(z) = (q, c) and exact inverse."""
    r = len(G_red)
    R, lam = rt_d_r_exact(G_red)
    d = [qdiv(1, li) for li in lam]
    s = [isqrt(qfloor(di)) for di in d]
    M = [2 * si + 1 for si in s]
    c_tilde = [Fraction(0)] * r if center is None else mat_vec(R, center)

    seen = set()
    max_q2 = 0
    for z in pts_ell:
        q_vec = [0] * r
        c_vec = [0] * r
        for i in range(r - 1, -1, -1):
            alpha = -c_tilde[i]
            for j in range(i + 1, r):
                alpha += R[i][j] * z[j]
            m_i = qround_nearest(-alpha)
            delta_i = alpha + m_i
            assert abs(delta_i) <= Fraction(1, 2)
            u_i = z[i] - m_i
            q_i = (u_i + s[i]) // M[i]
            c_i = u_i - M[i] * q_i
            assert -s[i] <= c_i <= s[i]
            q_vec[i] = q_i
            c_vec[i] = c_i
        q2 = sum(qi * qi for qi in q_vec)
        assert q2 <= 4 * rho, f"Injection norm bound violated: ||q||^2={q2} > 4*rho={4 * rho}"
        if q2 > max_q2:
            max_q2 = q2
        key = (tuple(q_vec), tuple(c_vec))
        assert key not in seen, "Injection collision!"
        seen.add(key)

        z_rec = [0] * r
        for i in range(r - 1, -1, -1):
            alpha = -c_tilde[i]
            for j in range(i + 1, r):
                alpha += R[i][j] * z_rec[j]
            m_i = qround_nearest(-alpha)
            z_rec[i] = m_i + M[i] * q_vec[i] + c_vec[i]
        assert tuple(z_rec) == z, f"Inverse mismatch: {z_rec} != {z}"
    return max_q2


# ==============================================================================
# Exact Pure-Q Proof Verifiers: Constant C_0 = 36, Pure-Q Minkowski Lemma
# ==============================================================================

def verify_constant_b_bound():
    b = Fraction(16, 15)
    inv_b = qdiv(1, b)
    K = 16
    S_upper = Fraction(1)
    for k in range(1, K):
        S_upper += 2 * (inv_b ** (k * k))
    tail = qdiv(2 * (inv_b ** (K * K)), Fraction(1) - (inv_b ** (2 * K)))
    S_upper += tail
    per_dim = (b ** 8) * S_upper
    assert per_dim < Fraction(12), f"per_dim = {fmt_dec(per_dim, 6)} >= 12"
    for s in range(1, 51):
        assert 16 * (2 * s + 1) * (2 * s + 1) >= 36 * (s + 1) * (s + 1)
        assert (2 * s + 1) * (2 * s + 1) <= 9 * s * s
    return b, K, per_dim


def verify_pure_q_minkowski_lemma():
    """
    Tests the 6-line Pure-Q Minkowski Lemma:
      For SPD Q in Q^{m x m} with det(Q) <= 1, construct dyadic a_j = 2^{k_j + 1}
      with 4^{k_j} <= 1/q_j < 4^{k_j + 1}, verify prod(a_j) > 1 and a_j^2 * q_j <= 4,
      and verify via LLL/Fincke-Pohst that there exists v in Z^m - {0} with v^T Q v < 4*m.
    """
    test_Q = [
        ("D_4 normalized (m=4)", [
            [Fraction(2), Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(1), Fraction(2), Fraction(1), Fraction(1)],
            [Fraction(0), Fraction(1), Fraction(2), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0), Fraction(2)],
        ]),
        ("Sheared Aniso (m=3)", [
            [Fraction(17, 10), Fraction(11, 5), Fraction(7, 10)],
            [Fraction(11, 5), Fraction(31, 10), Fraction(9, 10)],
            [Fraction(7, 10), Fraction(9, 10), Fraction(1, 2)],
        ]),
    ]
    results = []
    for label, Q_raw in test_Q:
        m = len(Q_raw)
        # Scale Q_raw by exact integer power of 1/2 so det(Q) <= 1
        d0 = mat_det_exact(Q_raw)
        scale = Fraction(1)
        while d0 * (scale ** m) > 1:
            scale = qdiv(scale, 2)
        Q = [[Q_raw[i][j] * scale for j in range(m)] for i in range(m)]
        detQ = mat_det_exact(Q)
        assert 0 < detQ <= 1
        R, q_piv = rt_d_r_exact(Q)
        # Dyadic a_j = 2^{k_j + 1} with 4^{k_j} <= 1/q_j < 4^{k_j + 1}
        a = []
        for qj in q_piv:
            inv_q = qdiv(1, qj)
            kj = 0
            p4 = Fraction(1)
            while p4 > inv_q:
                kj -= 1
                p4 = qdiv(p4, 4)
            while p4 * 4 <= inv_q:
                kj += 1
                p4 *= 4
            assert p4 <= inv_q < p4 * 4
            aj = Fraction(1 << (kj + 1)) if kj + 1 >= 0 else Fraction(1, 1 << (-1 - kj))
            assert aj * aj * qj <= 4
            assert aj * aj > inv_q
            a.append(aj)
        prod_a = Fraction(1)
        for aj in a:
            prod_a *= aj
        assert prod_a > 1
        # Verify nonzero vector with v^T Q v < 4*m via LLL
        U_lll, G_lll, _, _ = gram_lll_exact(Q)
        v_norm2 = G_lll[0][0]
        assert 0 < v_norm2 < 4 * m
        results.append((label, m, detQ, prod_a, v_norm2))
    return results


# ==============================================================================
# Pure-Z Geometry Builders & Checks
# ==============================================================================

def is_coord_sign_invariant(pts, r: int) -> bool:
    pset = set(pts)
    for p in pts:
        for i in range(r):
            if p[i] != 0:
                q = list(p)
                q[i] = -q[i]
                if tuple(q) not in pset:
                    return False
    return True


def nullspace_1d_int(rows, r: int):
    A = [[Fraction(rows[i][j]) for j in range(r)] for i in range(r - 1)]
    piv_cols = []
    row_idx = 0
    for col in range(r):
        piv = None
        for i in range(row_idx, r - 1):
            if A[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[row_idx], A[piv] = A[piv], A[row_idx]
        pv = A[row_idx][col]
        for c in range(col, r):
            A[row_idx][c] = qdiv(A[row_idx][c], pv)
        for i in range(r - 1):
            if i != row_idx and A[i][col] != 0:
                fac = A[i][col]
                for c in range(col, r):
                    A[i][c] -= fac * A[row_idx][c]
        piv_cols.append(col)
        row_idx += 1
        if row_idx == r - 1:
            break
    if len(piv_cols) != r - 1:
        return None
    free_cols = [c for c in range(r) if c not in piv_cols]
    fc = free_cols[0]
    vec = [Fraction(0)] * r
    vec[fc] = Fraction(1)
    for i, pc in enumerate(piv_cols):
        vec[pc] = -A[i][fc]
    lcm_d = 1
    for x in vec:
        lcm_d = (lcm_d * x.denominator) // gcd(lcm_d, x.denominator)
    ivec = [int(x * lcm_d) for x in vec]
    g = 0
    for x in ivec:
        g = gcd(g, abs(x))
    ivec = [x // g for x in ivec]
    for x in ivec:
        if x != 0:
            if x < 0:
                ivec = [-v for v in ivec]
            break
    return tuple(ivec)


def enumerate_zonotope_points(gens, r: int):
    m = len(gens)
    normals = {}
    for comb in combinations(range(m), r - 1):
        n = nullspace_1d_int([gens[idx] for idx in comb], r)
        if n is not None and n not in normals:
            rhs = sum(abs(sum(n[t] * g[t] for t in range(r))) for g in gens)
            normals[n] = rhs
    facets = list(normals.items())
    box = [sum(abs(g[i]) for g in gens) for i in range(r)]
    rem_max = []
    for n, rhs in facets:
        rm = [0] * r
        acc = 0
        for i in range(r - 1, -1, -1):
            rm[i] = acc
            acc += abs(n[i]) * box[i]
        rem_max.append(rm)

    pts = []
    cur = [0] * r
    n_facets = len(facets)
    dot_cur = [0] * n_facets

    def dfs(i: int):
        if i == r:
            pts.append(tuple(cur))
            return
        bi = box[i]
        for val in range(-bi, bi + 1):
            ok = True
            for f_idx in range(n_facets):
                nv = dot_cur[f_idx] + facets[f_idx][0][i] * val
                if abs(nv) - rem_max[f_idx][i] > facets[f_idx][1]:
                    ok = False
                    break
            if ok:
                cur[i] = val
                for f_idx in range(n_facets):
                    dot_cur[f_idx] += facets[f_idx][0][i] * val
                dfs(i + 1)
                for f_idx in range(n_facets):
                    dot_cur[f_idx] -= facets[f_idx][0][i] * val

    dfs(0)
    zono_vol_half = 0
    for comb in combinations(range(m), r):
        mat = [[gens[comb[col]][row] for col in range(r)] for row in range(r)]
        d = mat_det_exact(mat)
        assert d.denominator == 1
        zono_vol_half += abs(d.numerator)
    return pts, zono_vol_half


def enumerate_parallelepiped_points(A_cols):
    r = len(A_cols)
    A = [[A_cols[c][row] for c in range(r)] for row in range(r)]
    detA = mat_det_exact(A)
    assert detA != 0 and detA.denominator == 1
    det_abs = abs(detA.numerator)
    Ainv = mat_inv_exact(A)
    Adj = [[int(Ainv[i][j] * det_abs) for j in range(r)] for i in range(r)]
    box = [sum(abs(A[i][c]) for c in range(r)) for i in range(r)]
    rem_max = []
    for i in range(r):
        rm = [0] * r
        acc = 0
        for j in range(r - 1, -1, -1):
            rm[j] = acc
            acc += abs(Adj[i][j]) * box[j]
        rem_max.append(rm)
    pts = []
    cur = [0] * r
    dot_cur = [0] * r

    def dfs(j: int):
        if j == r:
            pts.append(tuple(cur))
            return
        bj = box[j]
        for val in range(-bj, bj + 1):
            ok = True
            for i in range(r):
                nv = dot_cur[i] + Adj[i][j] * val
                if abs(nv) - rem_max[i][j] > det_abs:
                    ok = False
                    break
            if ok:
                cur[j] = val
                for i in range(r):
                    dot_cur[i] += Adj[i][j] * val
                dfs(j + 1)
                for i in range(r):
                    dot_cur[i] -= Adj[i][j] * val

    dfs(0)
    return pts, det_abs


def greedy_cramer_basis(pts, r: int):
    """Finds local Cramer-optimal basis V in S^r satisfying |V^{-1} x|_inf <= 1 for EVERY x in S."""
    basis = [max(pts, key=lambda p: sum(x * x for x in p))]
    for _ in range(1, r):
        k = len(basis)
        G_b = [[Fraction(sum(basis[a][t] * basis[b][t] for t in range(r))) for b in range(k)] for a in range(k)]
        G_inv = mat_inv_exact(G_b)
        best_p = None
        best_res = Fraction(-1)
        for p in pts:
            dots = [Fraction(sum(basis[a][t] * p[t] for t in range(r))) for a in range(k)]
            proj = sum(dots[a] * G_inv[a][b] * dots[b] for a in range(k) for b in range(k))
            res = Fraction(sum(x * x for x in p)) - proj
            if res > best_res:
                best_res = res
                best_p = p
        assert best_res > 0
        basis.append(best_p)

    while True:
        V = [[basis[c][row] for c in range(r)] for row in range(r)]
        Vinv = mat_inv_exact(V)
        best_gain = Fraction(1)
        best_swap = None
        for p in pts:
            for j in range(r):
                val = abs(sum(Vinv[j][t] * p[t] for t in range(r)))
                if val > best_gain:
                    best_gain = val
                    best_swap = (j, p)
        if best_swap is None:
            break
        basis[best_swap[0]] = best_swap[1]

    V = [[basis[c][row] for c in range(r)] for row in range(r)]
    d_v = abs(mat_det_exact(V).numerator)
    Vinv = mat_inv_exact(V)
    for p in pts:
        for j in range(r):
            assert abs(sum(Vinv[j][t] * p[t] for t in range(r))) <= 1
    return V, d_v


def exact_l1_centroid_vol_r2(pts) -> Fraction:
    """Exact pure-Q Vol(1/2 Z_1(S)) = (1/(2*N^2)) * sum_{a,b in S} |det(a, b)| for r=2."""
    N = len(pts)
    total = 0
    for i in range(N):
        x1, y1 = pts[i]
        for j in range(i + 1, N):
            x2, y2 = pts[j]
            total += abs(x1 * y2 - y1 * x2)
    return qdiv(total, N * N)


def build_sl_shear(r: int, steps):
    U = [[1 if a == b else 0 for b in range(r)] for a in range(r)]
    for i, j, k in steps:
        for col in range(r):
            U[i][col] += k * U[j][col]
    assert mat_det_exact(U) == 1
    return U


def apply_int_mat(U, pts):
    r = len(U)
    return [tuple(sum(U[i][j] * p[j] for j in range(r)) for i in range(r)) for p in pts]


# ==============================================================================
# Unified Evaluator
# ==============================================================================

def evaluate_body(
    name: str,
    pts,
    r: int,
    allow_nonzero_mu: bool = False,
    extra_lb_label: str = "",
    extra_lb_val: int = 0,
    do_cramer: bool = True,
    do_z1_r2: bool = False,
    verify_inj_limit: int = 25000,
):
    N = len(pts)
    sign_inv_raw = is_coord_sign_invariant(pts, r)
    mu, Sigma = exact_covariance(pts, r)
    if not allow_nonzero_mu:
        assert all(m == 0 for m in mu), f"Non-symmetric body {name}: mu={mu}"
    G = mat_inv_exact(Sigma)
    det_Sigma = mat_det_exact(Sigma)

    tr_sum = Fraction(0)
    r_cov2 = Fraction(0)
    for p in pts:
        dp = [p[i] - mu[i] for i in range(r)]
        qval = Fraction(0)
        for i in range(r):
            di = dp[i]
            if di:
                row_i = G[i]
                acc = Fraction(0)
                for j in range(r):
                    dj = dp[j]
                    if dj:
                        acc += row_i[j] * dj
                qval += di * acc
        tr_sum += qval
        if qval > r_cov2:
            r_cov2 = qval
    assert qdiv(tr_sum, N) == r, "Trace identity failed!"
    rho_opt = min(r_cov2, Fraction(2 * r))

    # Diagonal variance product (what D2-A sees without LDLT/Cov-LLL)
    prod_diag = Fraction(1)
    for i in range(r):
        if Sigma[i][i] > 1:
            prod_diag *= Sigma[i][i]

    # 1. Unreduced LDL^T pivots of Sigma
    _, d_unred = ldlt_exact(Sigma)
    prod_max_unred = Fraction(1)
    unred_M = 1
    for di in d_unred:
        if di > 1:
            prod_max_unred *= di
        unred_M *= (2 * isqrt(qfloor(di)) + 1)

    # 2. Primal Cov-LLL on G = Sigma^{-1}
    U_primal, G_primal, _, lam_primal = gram_lll_exact(G)
    d_primal = [qdiv(1, li) for li in lam_primal]
    prod_max_primal = Fraction(1)
    prod_M_primal = 1
    for di in d_primal:
        if di > 1:
            prod_max_primal *= di
        prod_M_primal *= (2 * isqrt(qfloor(di)) + 1)

    # 3. Dual Cov-LLL on Sigma
    _, _, _, d_dual = gram_lll_exact(Sigma)
    prod_max_dual = Fraction(1)
    prod_M_dual = 1
    for di in d_dual:
        if di > 1:
            prod_max_dual *= di
        prod_M_dual *= (2 * isqrt(qfloor(di)) + 1)

    U_primal_inv = mat_inv_exact(U_primal)
    U_pinv_int = [[int(U_primal_inv[i][j]) for j in range(r)] for i in range(r)]
    mu_primal = mat_vec(U_primal_inv, mu)
    pts_red = apply_int_mat(U_pinv_int, pts)
    sign_inv_red = is_coord_sign_invariant(pts_red, r)

    best_prod_max = min(prod_max_primal, prod_max_dual)
    best_prod_M = min(prod_M_primal, prod_M_dual)

    cnt_2r, pts_2r = enumerate_ellipsoid_fp(
        G_primal, Fraction(2 * r), center=mu_primal, limit=verify_inj_limit
    )
    if rho_opt == Fraction(2 * r):
        cnt_opt = cnt_2r
    else:
        cnt_opt, _ = enumerate_ellipsoid_fp(G_primal, rho_opt, center=mu_primal, limit=0)

    # Verify Theorem G1 upper bounds on BOTH Cov-LLL and unreduced bases
    g1_exact_ub = (12 ** r) * best_prod_M
    assert cnt_2r <= g1_exact_ub
    assert Fraction(cnt_2r * cnt_2r) <= (36 ** (2 * r)) * best_prod_max
    assert cnt_2r <= (12 ** r) * unred_M
    assert Fraction(cnt_2r * cnt_2r) <= (36 ** (2 * r)) * prod_max_unred

    inj_status = "skip(>lim)"
    if pts_2r is not None:
        max_q2 = verify_thm_g1_injection(G_primal, Fraction(2 * r), pts_2r, center=mu_primal)
        inj_status = f"OK(max||q||^2={max_q2}<={8 * r})"

    cramer_str = ""
    if do_cramer and not allow_nonzero_mu:
        _, d_v = greedy_cramer_basis(pts, r)
        rfact = factorial(r)
        cross_lb = qceil(qdiv(d_v, rfact))
        assert N >= cross_lb
        assert det_Sigma <= Fraction(d_v * d_v)
        assert det_Sigma <= Fraction((rfact * N) ** 2)
        cramer_str = f" | D_V={d_v}, crLB={cross_lb}<=N"

    if do_z1_r2 and r == 2 and not allow_nonzero_mu:
        z1_vol = exact_l1_centroid_vol_r2(pts)
        z1_lb = qceil(z1_vol)
        assert N >= z1_lb, f"Z_1 Blichfeldt failed: N={N} < {z1_lb}"
        cramer_str += f", Z1_LB={z1_lb}<=N"

    if extra_lb_label:
        assert N >= extra_lb_val, f"{extra_lb_label} failed: N={N} < {extra_lb_val}"
        cramer_str += f", {extra_lb_label}={extra_lb_val}<=N"

    ratio_opt = qdiv(cnt_opt, N)
    ratio_2r = qdiv(cnt_2r, N)
    diag_vs_N2 = qdiv(prod_diag, N * N)
    unred_vs_N2 = qdiv(prod_max_unred, N * N)
    lll_vs_N2 = qdiv(best_prod_max, N * N)
    min_d_lll = min(min(d_primal), min(d_dual))

    print(
        f"  [{name}] r={r}, N={N}, signInv(raw={sign_inv_raw}, LLL={sign_inv_red}), min_d={fmt_dec(min_d_lll, 4)}\n"
        f"    diag/N^2={fmt_dec(diag_vs_N2, 3)} | unred_LDLT/N^2={fmt_dec(unred_vs_N2, 4)} | Cov-LLL/N^2={fmt_dec(lll_vs_N2, 6)}\n"
        f"    |E_opt|/N={cnt_opt}/{N} ({fmt_dec(ratio_opt, 4)}x) | |E(2r)|/N={cnt_2r}/{N} ({fmt_dec(ratio_2r, 4)}x) | R_cov^2={fmt_dec(r_cov2, 3)}\n"
        f"    Thm G1: |E(2r)|={cnt_2r} <= {g1_exact_ub} (inj={inj_status}){cramer_str}"
    )
    return {
        "name": name, "r": r, "N": N, "cnt_opt": cnt_opt, "cnt_2r": cnt_2r,
        "ratio_opt": ratio_opt, "ratio_2r": ratio_2r,
        "diag_vs_N2": diag_vs_N2, "unred_vs_N2": unred_vs_N2, "lll_vs_N2": lll_vs_N2,
    }


def main() -> int:
    t0 = time.monotonic_ns()
    ast_exact_arithmetic_self_audit(os.path.abspath(__file__))
    print("=== SECTION 6: GENERAL NON-SIGN-INVARIANT SYMMETRIC CONVEX BODIES (0 FLOATS) ===")
    print("EXACT-ARITHMETIC AST SELF-AUDIT: PASS (0 floats, 0 ast.Div, 0 banned calls)\n")

    # PART 0: Exact Pure-Q Constants & Pure-Q Minkowski Lemma
    b, K, per_dim = verify_constant_b_bound()
    mink_res = verify_pure_q_minkowski_lemma()
    print(
        f"[PART 0: Exact Pure-Q Constants & Pure-Q Minkowski Lemma]\n"
        f"  Thm G1: b={b}, K={K} => b^8 * S_upper(b) = {fmt_dec(per_dim, 6)} < 12\n"
        f"    => |B_2^r(8r) cap Z^r| <= 12^r, M_i = 2*s_i+1 <= 3*max(1,d_i)^(1/2)\n"
        f"    => |E_Sigma^{{cov}}(2r) cap Z^r|^2 <= 36^(2r) * prod_i max(1, d_i(U))  [0 C_2, 0 tau_0, any mu]"
    )
    for lbl, m, dQ, pa, vn2 in mink_res:
        print(
            f"  Pure-Q Minkowski [{lbl}]: m={m}, det(Q)={fmt_dec(dQ, 4)}<=1, prod(a_j)={fmt_dec(pa, 3)}>1 "
            f"=> v^T Q v = {fmt_dec(vn2, 4)} < {4 * m}"
        )

    # PART 1: Family A -- Sheared Diagonal Strips (raw, coordinate-flipped, 4D, thin slab)
    print("\n[PART 1: Family A -- Sheared Diagonal Strips & Thin Sheared Slab]")
    pts_adv1_10 = [(x, 10 * x + e) for x in range(-100, 101) for e in (-1, 0, 1)]
    evaluate_body("Sheared-Strip (x, 10x+e)", pts_adv1_10, 2, do_z1_r2=True)

    pts_adv1_10_flip = [(10 * x + e, x) for x in range(-100, 101) for e in (-1, 0, 1)]
    evaluate_body("Sheared-Strip Flipped (10x+e, x)", pts_adv1_10_flip, 2, do_z1_r2=True)

    pts_adv1_10k_flip = [(10000 * x + e, x) for x in range(-100, 101) for e in (-1, 0, 1)]
    evaluate_body("Sheared-Strip Flipped (10000x+e, x)", pts_adv1_10k_flip, 2)

    pts_strip4 = []
    for x1 in range(-10, 11):
        for e2 in (-1, 0, 1):
            x2 = 7 * x1 + e2
            for e3 in (-1, 0, 1):
                x3 = 5 * x2 - 3 * x1 + e3
                for e4 in (-1, 0, 1):
                    x4 = 11 * x3 + e4
                    pts_strip4.append((x4, x3, x2, x1))  # flipped worst-case unreduced order!
    evaluate_body("Sheared Strip 4D (worst-order)", pts_strip4, 4)

    # Ultra-thin tau_0 -> 0 sheared slab: {(20x + e, x) : |x| <= 50, |e| <= 1, and e=0 except at x=0}
    # Actually convex ultra-thin sheared diamond: conv(+/-(50, 1000), +/-(0, 1)) -> only e=0 for |x|>=1, e in {-1,0,1} at x=0!
    # Convex with d_2 = 2/103 (~0.0194 << 1, defeating any fixed pivot floor 32/tau_0)
    pts_ultrathin = [(0, -1), (0, 0), (0, 1)] + [(x, 50 * x) for x in range(-50, 51) if x != 0]
    pts_ultrathin_flip = [(y, x) for (x, y) in pts_ultrathin]
    evaluate_body("Ultra-Thin Sheared Diamond (tau_0=2/103)", pts_ultrathin_flip, 2, do_z1_r2=True)

    # PART 2: Family B -- SL_r(Z)-Sheared B_1^r(8), B_1^r(4), and [-r, r]^r
    print("\n[PART 2: Family B -- SL_r(Z)-Sheared B_1^r(R) and [-r, r]^r]")

    def gen_b1(r: int, R: int):
        res = []
        cur = [0] * r
        def dfs(i: int, rem: int):
            if i == r - 1:
                for v in range(-rem, rem + 1):
                    cur[i] = v
                    res.append(tuple(cur))
                return
            for v in range(-rem, rem + 1):
                cur[i] = v
                dfs(i + 1, rem - abs(v))
        dfs(0, R)
        return res

    U2 = build_sl_shear(2, [(0, 1, 7), (1, 0, -5)])
    U3 = build_sl_shear(3, [(0, 1, 4), (1, 2, -3), (2, 0, 5), (0, 2, -2)])
    U4 = build_sl_shear(4, [(0, 1, 3), (1, 2, -4), (2, 3, 5), (3, 0, -2), (0, 3, 3)])
    U5 = build_sl_shear(5, [(0, 1, 2), (1, 2, -3), (2, 3, 2), (3, 4, -2), (4, 0, 3)])

    b1_3_8 = gen_b1(3, 8)
    r_b1_3_raw = evaluate_body("B_1^3(8) raw", b1_3_8, 3)
    r_b1_3_sh = evaluate_body("SL_3(Z)-Sheared B_1^3(8)", apply_int_mat(U3, b1_3_8), 3)
    assert r_b1_3_raw["cnt_opt"] == r_b1_3_sh["cnt_opt"] and r_b1_3_raw["cnt_2r"] == r_b1_3_sh["cnt_2r"]

    b1_4_8 = gen_b1(4, 8)
    r_b1_4_raw = evaluate_body("B_1^4(8) raw", b1_4_8, 4, do_cramer=False, verify_inj_limit=0)
    r_b1_4_sh = evaluate_body("SL_4(Z)-Sheared B_1^4(8)", apply_int_mat(U4, b1_4_8), 4, do_cramer=False, verify_inj_limit=0)
    assert r_b1_4_raw["cnt_opt"] == r_b1_4_sh["cnt_opt"] and r_b1_4_raw["cnt_2r"] == r_b1_4_sh["cnt_2r"]

    b1_5_4 = gen_b1(5, 4)
    evaluate_body("SL_5(Z)-Sheared B_1^5(4)", apply_int_mat(U5, b1_5_4), 5, do_cramer=False, verify_inj_limit=0)

    cube2 = list(product(range(-2, 3), repeat=2))
    evaluate_body("SL_2(Z)-Sheared [-2,2]^2", apply_int_mat(U2, cube2), 2, do_z1_r2=True)

    cube3 = list(product(range(-3, 4), repeat=3))
    r_c3_raw = evaluate_body("[-3,3]^3 raw", cube3, 3)
    r_c3_sh = evaluate_body("SL_3(Z)-Sheared [-3,3]^3", apply_int_mat(U3, cube3), 3)
    assert r_c3_raw["cnt_opt"] == r_c3_sh["cnt_opt"] and r_c3_raw["cnt_2r"] == r_c3_sh["cnt_2r"]

    cube4 = list(product(range(-4, 5), repeat=4))
    evaluate_body("SL_4(Z)-Sheared [-4,4]^4", apply_int_mat(U4, cube4), 4, do_cramer=False, verify_inj_limit=0)

    # PART 3: Family C -- Non-Unimodular Lattice Parallelepipeds P(A) (|det A| > 1)
    print("\n[PART 3: Family C -- Non-Unimodular Lattice Parallelepipeds P(A) (Genuinely Non-Sign-Invariant)]")
    A2_cols = [(5, 1), (2, 4)]  # det = 18
    pts_p2, det2 = enumerate_parallelepiped_points(A2_cols)
    evaluate_body(
        f"Parallelepiped P(A2) det={det2}", pts_p2, 2,
        extra_lb_label="ParLB(|detA|)", extra_lb_val=det2, do_z1_r2=True,
    )

    A3_cols = [(3, 1, 0), (1, 4, 2), (2, 1, 3)]  # det = 31
    pts_p3, det3 = enumerate_parallelepiped_points(A3_cols)
    r_p3_raw = evaluate_body(
        f"Parallelepiped P(A3) det={det3}", pts_p3, 3,
        extra_lb_label="ParLB(|detA|)", extra_lb_val=det3,
    )
    r_p3_sh = evaluate_body(
        f"SL_3-Sheared P(A3) det={det3}", apply_int_mat(U3, pts_p3), 3,
        extra_lb_label="ParLB(|detA|)", extra_lb_val=det3,
    )
    assert r_p3_raw["cnt_opt"] == r_p3_sh["cnt_opt"] and r_p3_raw["cnt_2r"] == r_p3_sh["cnt_2r"]

    # Non-zero rational center test (Thm G1 arbitrary center mu != 0): shift P(A3) + drop 1 corner so mu is non-integer!
    pts_p3_shift = [(x + 17, y - 9, z + 23) for (x, y, z) in pts_p3[:-1]]
    evaluate_body("Asymmetric Shifted P(A3)-{1pt}+(17,-9,23) [mu not in Z^3]", pts_p3_shift, 3, allow_nonzero_mu=True)

    A4_cols = [(2, 1, 0, 1), (1, 3, 1, 0), (0, 1, 2, 1), (1, 0, 1, 3)]  # det = 12
    pts_p4, det4 = enumerate_parallelepiped_points(A4_cols)
    evaluate_body(
        f"Parallelepiped P(A4) det={det4}", pts_p4, 4,
        extra_lb_label="ParLB(|detA|)", extra_lb_val=det4,
    )

    # PART 4: Family D -- Symmetric Zonotopes Z(v_1..v_m) (Genuinely Non-Sign-Invariant)
    print("\n[PART 4: Family D -- Symmetric Zonotopes Z(v_1..v_m) (Genuinely Non-Sign-Invariant)]")
    z2_gens = [(3, 1), (1, 4), (-2, 3), (4, -1)]
    pts_z2, zlb2 = enumerate_zonotope_points(z2_gens, 2)
    evaluate_body(
        "Zonotope Z_2 (m=4 gens)", pts_z2, 2,
        extra_lb_label="ZonoLB", extra_lb_val=zlb2, do_z1_r2=True,
    )

    z3_gens = [(2, 1, 0), (0, 2, 1), (1, 0, 2), (1, -1, 1), (2, 1, -1)]
    pts_z3, zlb3 = enumerate_zonotope_points(z3_gens, 3)
    r_z3_raw = evaluate_body("Zonotope Z_3 (m=5 gens)", pts_z3, 3, extra_lb_label="ZonoLB", extra_lb_val=zlb3)
    r_z3_sh = evaluate_body(
        "SL_3-Sheared Zonotope Z_3", apply_int_mat(U3, pts_z3), 3,
        extra_lb_label="ZonoLB", extra_lb_val=zlb3,
    )
    assert r_z3_raw["cnt_opt"] == r_z3_sh["cnt_opt"] and r_z3_raw["cnt_2r"] == r_z3_sh["cnt_2r"]

    z4_gens = [
        (1, 1, 0, 0), (0, 1, 1, 0), (0, 0, 1, 1),
        (1, 0, 0, -1), (1, -1, 1, 0), (0, 1, -1, 1),
    ]
    pts_z4, zlb4 = enumerate_zonotope_points(z4_gens, 4)
    evaluate_body("Zonotope Z_4 (m=6 gens)", pts_z4, 4, extra_lb_label="ZonoLB", extra_lb_val=zlb4)

    # PART 5: Family E -- D_4 Voronoi Cell (M=1,2,3,4 + SL_4-Sheared) & A_3 Voronoi Cell
    print("\n[PART 5: Family E -- D_4 Voronoi Cell (Standard & Sheared) and A_3 Voronoi Cell]")
    for M in (1, 2, 3, 4):
        pts_d4 = []
        for x0 in range(-M, M + 1):
            a0 = abs(x0)
            for x1 in range(-M, M + 1):
                a1 = abs(x1)
                if a0 + a1 > M:
                    continue
                m01 = max(a0, a1)
                for x2 in range(-M, M + 1):
                    a2 = abs(x2)
                    if m01 + a2 > M:
                        continue
                    m012 = max(m01, a2)
                    lim3 = M - m012
                    for x3 in range(-lim3, lim3 + 1):
                        pts_d4.append((x0, x1, x2, x3))
        res_d4 = evaluate_body(f"D_4 Voronoi Cell M={M}", pts_d4, 4, do_cramer=(M <= 3))
        if M == 3:
            res_d4_sh = evaluate_body(
                "SL_4(Z)-Sheared D_4 Voronoi M=3",
                apply_int_mat(U4, pts_d4), 4, do_cramer=True,
            )
            assert res_d4["cnt_opt"] == res_d4_sh["cnt_opt"] and res_d4["cnt_2r"] == res_d4_sh["cnt_2r"]

    G_A3 = [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]
    min_A3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1), (1, 1, 1)]
    fac_A3 = [tuple(sum(G_A3[i][j] * v[j] for j in range(3)) for i in range(3)) for v in min_A3]
    for M in (2, 4):
        pts_a3 = []
        for x0 in range(-2 * M, 2 * M + 1):
            for x1 in range(-2 * M, 2 * M + 1):
                for x2 in range(-2 * M, 2 * M + 1):
                    ok = True
                    for w in fac_A3:
                        if abs(w[0] * x0 + w[1] * x1 + w[2] * x2) > M:
                            ok = False
                            break
                    if ok:
                        pts_a3.append((x0, x1, x2))
        evaluate_body(f"A_3 Voronoi Cell (Basis Coords, Non-Sign-Inv) M={M}", pts_a3, 3)

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"\nALL ASSERTIONS PASSED! DONE IN {elapsed_ms} ms (0 FLOATS, 0 AST_DIV, EXIT 0).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
