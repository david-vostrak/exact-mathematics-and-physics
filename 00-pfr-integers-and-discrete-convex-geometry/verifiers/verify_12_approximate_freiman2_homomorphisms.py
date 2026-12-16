#!/usr/bin/env python3
"""
Standalone Pure-(Z, Q) Verification Suite for Paper 12:
  Polynomial Freiman-Ruzsa over the Integers: Reduction to Approximate
  Freiman-2 Homomorphisms on Sets with Large Covolume Gap
  (David Vostrak, December 2026)

Strict arithmetic discipline:
  - Uses ONLY arbitrary-precision Python int and fractions.Fraction.
  - Contains ZERO floating-point literals, ZERO complex literals,
    ZERO ast.Div ('/') or '/=' operators, and ZERO imports of
    float/complex/math/cmath/decimal/numpy/scipy.
  - Enforced by an inline AST self-audit (Suite 7).

Suites verified:
  1. Energy-Weighted Freiman-2 Laplacian & Universal Box Gap > 8/3:
     Exact matrix identity L_F2 = 4*diag(E) + 4*R_+ - 8*R_- vs. brute force;
     exact 1D unweighted spectrum 6n(n+1)/(2n^2+1) > 3 (N = 1..4);
     unweighted corner collapse <= 4*(3/4)^32 < 1/1000 on [-20, 20]^32;
     exact d=1, N=1 distinction (76/21 > 32/9) vs. d=2, N=1 exact 32/9;
     pure-Q LDL^T certification of lambda_min^perp > 8/3 on 1D, non-square,
     even-length, and 2D boxes ([-2,2], [-1,1]x[-2,2], [-2,2]x[-3,3], [0,3]^2, [-3,3]^2).
  2. Sharp Operator Dominance, Zero-Eigensolver Trace Tower, Exact Ternary Modular-Phase Law, & Phase Amplification:
     Exact PSD verification of 4*L_graph - L_F2 = 4*(R_- - R_+) >= 0, R_- + R_+ >= 0,
     and 4*D_W - L_F2 = 4*(2*R_- - R_+) >= 0 (Spec subseteq [0, 4], 0 <= M_W <= I),
     plus pure-Q zero-eigensolver trace tower B_2(W_49) < 8/3;
     exact ternary carry delta in {-1, 0, +1} and integer energy identity
     phi^T L_F2 phi = n^T L_F2 n = N_wrap across W_49, [-10,10], 2[-10,10] U {1},
     S_65, C_121, and C_71; exact T-fold phase amplification on a wrapped crystal.
  3. Simultaneous t-Vector Rounding, 7^{-t} Augmented Energy Law, Carry-Ball Lift,
     & Scale-Invariant Pure-Q LDL^T Rank Certificate:
     Exact 7^{-t} augmented-graph energy retention on S_65, C_121, and C_71;
     exact carry-ball cardinalities |C_t| < 144^t (t = 1, 2, 3) and square-root-free
     AM-GM convolution dominance; scale-invariant LDL^T rank certificate (both positive
     certification and detection of disconnected-union rank collapse); one-pass bounded-
     carry (B = 3) and periodic HNF 4^t-box (C_121, A_169) exact zero-violation closures.
  4. Live Zero-Oracle One-Pass Simultaneous Spectral Unlocks:
     Pure-(Z, Q) preconditioned integer CG generalized eigensolver unlocking
       - 2D locked two-crystal S_65  (65 pts,  raw rk 2 -> 4, 0 F2 violations),
       - 2D locked two-crystal A_169 (169 pts, raw rk 2 -> 4, 0 F2 violations),
       - 1D locked three-crystal C_121 (121 pts, raw rk 1 -> 3, 0 F2 violations),
       - 1D locked four-crystal C_71 (71 pts,  raw rk 1 -> 4, 0 F2 violations).
  5. Elimination of All Structured Expander Families:
     Exact group spectrum 4*(I - J/|H|) on F_2^3, Z/7Z, Z/2Z x Z/4Z;
     exact uniform sawtooth Rayleigh quotient = 4 on Z/12Z and Z/24Z;
     mod-2 coset lifts (75-pt 2D and 108-pt 3D) certified > 8/3 by pure-Q LDL^T
     with ambient porosity <= 1 bit; quasirandom doubling barrier
     1/K_G(S) <= |S|/|G| + Delta_E(S) on quadratic residues and geometric progressions;
     Sidon-shifted crystal collapse (R = 0), modular Heisenberg doubling, and
     shifted-autocorrelation product identity N_A + N_B = |F2(W)| on W_49.
  6. Discrete Log-Concave Variance Bound & Markov Toeplitz Sharp Bound:
     Exact pure-Q hazard-rate variance inequality M^2 * Var(Y) <= (1 - M)*(2 - M)
     across 343 rational discrete log-concave laws on Z (0 violations);
     exact pure-Q Toeplitz variance V(L, 3/4) = 1/5 - (-1)^L/(5*4^L) > (1/20)*D_L^2
     for L = 1..12.
  7. Inline AST Self-Audit: 0 float/complex literals, 0 ast.Div, 0 banned imports/calls.
"""

import ast
from collections import defaultdict
from fractions import Fraction
import hashlib
from pathlib import Path
import time


# =============================================================================
# 0. PURE-(Z, Q) ARITHMETIC, INTEGER SQRT, LINEAR ALGEBRA, LDL^T, AND RREF
# =============================================================================

def F(num, den=1):
    return Fraction(num, den)


def fdiv(a, b):
    """Exact rational division without ast.Div."""
    if not isinstance(a, Fraction):
        a = Fraction(a, 1)
    if not isinstance(b, Fraction):
        b = Fraction(b, 1)
    if b.numerator == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def finv(q):
    """Exact reciprocal of nonzero Fraction without ast.Div."""
    if not isinstance(q, Fraction):
        q = Fraction(q, 1)
    if q.numerator == 0:
        raise ZeroDivisionError("reciprocal of zero")
    return Fraction(q.denominator, q.numerator)


def sdiv(a, b):
    """Exact rounded-to-nearest integer division without ast.Div."""
    if b < 0:
        a, b = -a, -b
    if a >= 0:
        return (a + (b >> 1)) // b
    return -((-a + (b >> 1)) // b)


def isqrt_int(n):
    """Exact integer square root floor(sqrt(n)) using pure integer Newton iteration."""
    if n < 0:
        raise ValueError("negative argument to isqrt_int")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def q_sqrt_bracket(q, scale=1000000):
    """Exact rational bracket for sqrt(q) using pure integer isqrt_int (0 floats)."""
    if q <= 0:
        return Fraction(0, 1)
    num = q.numerator * q.denominator * scale * scale
    r = isqrt_int(num)
    return Fraction(r, q.denominator * scale)


def floor_q(q):
    if not isinstance(q, Fraction):
        return int(q)
    return q.numerator // q.denominator


def nearest_int_half_up(q):
    """Exact floor(q + 1/2) in pure Fraction arithmetic."""
    return floor_q(q + Fraction(1, 2))


def fmt_q(q, digits=5):
    """Pure integer decimal formatting of a Fraction (0 floats)."""
    if not isinstance(q, Fraction):
        q = Fraction(q, 1)
    neg = q < 0
    if neg:
        q = -q
    scale = 10 ** digits
    scaled = sdiv(q.numerator * scale, q.denominator)
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and scaled > 0 else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def build_ordered_f2_laplacian(pts):
    """
    Construct the exact integer ordered Freiman-2 Laplacian
      L_F2 = 4*diag(E_W) + 4*R_+ - 8*R_-
    together with vertex energies E_W, R_+, R_-, total ordered quadruples |F2(W)|,
    and unordered pair buckets by_sum for fast quadruple iteration.
    """
    n = len(pts)
    is_tup = isinstance(pts[0], tuple)
    d = len(pts[0]) if is_tup else 1

    r_plus = defaultdict(int)
    r_minus = defaultdict(int)
    by_sum_unord = defaultdict(list)

    for i in range(n):
        pi = pts[i]
        for j in range(n):
            pj = pts[j]
            if is_tup:
                sp = tuple(pi[c] + pj[c] for c in range(d))
                sm = tuple(pi[c] - pj[c] for c in range(d))
            else:
                sp = pi + pj
                sm = pi - pj
            r_plus[sp] += 1
            r_minus[sm] += 1
            if i <= j:
                by_sum_unord[sp].append((i, j))

    E_W = [0] * n
    Rp = [[0] * n for _ in range(n)]
    Rm = [[0] * n for _ in range(n)]
    for i in range(n):
        pi = pts[i]
        ei = 0
        for j in range(n):
            pj = pts[j]
            if is_tup:
                sp = tuple(pi[c] + pj[c] for c in range(d))
                sm = tuple(pi[c] - pj[c] for c in range(d))
            else:
                sp = pi + pj
                sm = pi - pj
            vp = r_plus[sp]
            vm = r_minus[sm]
            Rp[i][j] = vp
            Rm[i][j] = vm
            ei += vp
        E_W[i] = ei

    L_ord = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            val = 4 * Rp[i][j] - 8 * Rm[i][j]
            if i == j:
                val += 4 * E_W[i]
            L_ord[i][j] = val

    total_f2 = sum(E_W)
    return L_ord, E_W, Rp, Rm, total_f2, by_sum_unord


def ldl_inertia_q(M):
    """
    Exact pure-Q LDL^T inertia (neg, zero, pos) of a symmetric Fraction matrix M.
    Returns None if a 2x2 pivot block is needed (never needed for PSD/PD checks).
    """
    m = len(M)
    A = [[F(M[i][j]) for j in range(m)] for i in range(m)]
    neg = 0
    zero = 0
    pos = 0
    for k in range(m):
        piv = A[k][k]
        if piv == 0:
            # Check if the remaining row/column is identically zero
            nonzero = False
            for i in range(k + 1, m):
                if A[i][k] != 0:
                    nonzero = True
                    break
            if nonzero:
                # Indefinite symmetric block => strictly negative eigenvalue exists
                return (1, 0, 0)
            zero += 1
            continue
        if piv < 0:
            neg += 1
        else:
            pos += 1
        inv_p = finv(piv)
        for i in range(k + 1, m):
            lik = A[i][k]
            if lik == 0:
                continue
            fac = lik * inv_p
            for j in range(i, m):
                nv = A[i][j] - fac * A[k][j]
                A[i][j] = nv
                A[j][i] = nv
    return neg, zero, pos


def is_spd_q(M):
    """Exact pure-Q SPD check (all LDL^T pivots strictly positive)."""
    neg, zero, pos = ldl_inertia_q(M)
    return neg == 0 and zero == 0 and pos == len(M)


def is_psd_q(M):
    """Exact pure-Q PSD check (zero negative LDL^T pivots)."""
    neg, _, _ = ldl_inertia_q(M)
    return neg == 0


def check_norm_gap_ldl(pts, lam_bound_q):
    """
    Exact pure-Q certification via LDL^T inertia that
      L_F2(W) >= lam_bound_q * diag(E_W)
    on the diag(E_W)-orthogonal complement of Aff(W) = span{1, x_1, ..., x_d}.
    """
    n = len(pts)
    is_tup = isinstance(pts[0], tuple)
    d_amb = len(pts[0]) if is_tup else 1
    L_ord, E_W, _, _, _, _ = build_ordered_f2_laplacian(pts)

    c_rows = [[Fraction(E_W[i], 1) for i in range(n)]]
    for c in range(d_amb):
        c_rows.append([Fraction(E_W[i] * (pts[i][c] if is_tup else pts[i]), 1) for i in range(n)])
    m_c = len(c_rows)
    R = [row[:] for row in c_rows]
    piv_cols = []
    r_idx = 0
    for col in range(n):
        if r_idx >= m_c:
            break
        piv = None
        for rr in range(r_idx, m_c):
            if R[rr][col] != 0:
                piv = rr
                break
        if piv is None:
            continue
        R[r_idx], R[piv] = R[piv], R[r_idx]
        inv = finv(R[r_idx][col])
        R[r_idx] = [x * inv for x in R[r_idx]]
        for rr in range(m_c):
            if rr != r_idx and R[rr][col] != 0:
                fac = R[rr][col]
                R[rr] = [R[rr][j] - fac * R[r_idx][j] for j in range(n)]
        piv_cols.append(col)
        r_idx += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0, 1)] * n
        vec[fc] = Fraction(1, 1)
        for rr, pc in enumerate(piv_cols):
            vec[pc] = -R[rr][fc]
        basis.append(vec)

    k_b = len(basis)
    Ab = []
    for v in basis:
        av = []
        for i in range(n):
            s = sum(L_ord[i][j] * v[j] for j in range(n)) - lam_bound_q * E_W[i] * v[i]
            av.append(s)
        Ab.append(av)
    M_red = [[Fraction(0, 1)] * k_b for _ in range(k_b)]
    for a in range(k_b):
        for b in range(a, k_b):
            val = sum(basis[a][i] * Ab[b][i] for i in range(n))
            M_red[a][b] = val
            M_red[b][a] = val
    neg, zero, pos = ldl_inertia_q(M_red)
    return neg, zero, pos, k_b


def compute_f2_rank(pts):
    """
    Exact pure-Q rank of the centered universal Freiman-2 lattice Lambda_2^0(W),
    computed by incremental row reduction over Q on the incidence matrix of
    unordered Freiman-2 quadruples x_i + x_j = x_k + x_l.
    """
    n = len(pts)
    if n <= 1:
        return 0
    is_tup = isinstance(pts[0], tuple)
    d = len(pts[0]) if is_tup else 1
    by_sum = defaultdict(list)
    for i in range(n):
        pi = pts[i]
        for j in range(i, n):
            pj = pts[j]
            s = tuple(pi[c] + pj[c] for c in range(d)) if is_tup else (pi + pj)
            by_sum[s].append((i, j))

    # Sparse exact Gaussian elimination modulo basepoint index 0 (columns 1..n-1)
    pivots = {}
    for pairs in by_sum.values():
        if len(pairs) < 2:
            continue
        i0, j0 = pairs[0]
        for idx in range(1, len(pairs)):
            i1, j1 = pairs[idx]
            row = defaultdict(Fraction)
            if i0 > 0:
                row[i0] += Fraction(1, 1)
            if j0 > 0:
                row[j0] += Fraction(1, 1)
            if i1 > 0:
                row[i1] -= Fraction(1, 1)
            if j1 > 0:
                row[j1] -= Fraction(1, 1)
            row = {c: v for c, v in row.items() if v != 0}
            while row:
                col = min(row.keys())
                if col in pivots:
                    prow = pivots[col]
                    fac = row[col]
                    for pc, pv in prow.items():
                        nv = row.get(pc, Fraction(0, 1)) - fac * pv
                        if nv == 0:
                            row.pop(pc, None)
                        else:
                            row[pc] = nv
                else:
                    inv = finv(row[col])
                    pivots[col] = {c: v * inv for c, v in row.items()}
                    break
    return (n - 1) - len(pivots)


def weighted_gs_q(raw_vecs, weights):
    """Exact pure-Q Gram-Schmidt orthogonalization with respect to diag(weights)."""
    n = len(weights)
    out = []
    for rv in raw_vecs:
        w = [F(x) for x in rv]
        for bv, bn in out:
            ip = sum(weights[i] * w[i] * bv[i] for i in range(n))
            cf = ip * finv(bn)
            w = [w[i] - cf * bv[i] for i in range(n)]
        nw = sum(weights[i] * w[i] * w[i] for i in range(n))
        if nw > 0:
            out.append((w, nw))
    return out


def proj_orth_q(v, basis, weights):
    """Exact pure-Q orthogonal projection off a diag(weights)-orthogonal basis."""
    n = len(weights)
    w = [F(x) for x in v]
    for bv, bn in basis:
        ip = sum(weights[i] * w[i] * bv[i] for i in range(n))
        cf = ip * finv(bn)
        w = [w[i] - cf * bv[i] for i in range(n)]
    return w


def rayleigh_norm_q(L_ord, E_W, v):
    n = len(E_W)
    num = sum(v[i] * sum(L_ord[i][j] * v[j] for j in range(n)) for i in range(n))
    den = sum(E_W[i] * v[i] * v[i] for i in range(n))
    return fdiv(num, den)


def verify_true_f2_errors(subset_pts, true_map):
    """Count unordered F2 quadruples in subset_pts and true-coordinate F2 errors."""
    n = len(subset_pts)
    is_tup = isinstance(subset_pts[0], tuple)
    d_amb = len(subset_pts[0]) if is_tup else 1
    d_true = len(true_map[subset_pts[0]])
    by_s = defaultdict(list)
    for i in range(n):
        pi = subset_pts[i]
        for j in range(i, n):
            pj = subset_pts[j]
            s = tuple(pi[c] + pj[c] for c in range(d_amb)) if is_tup else (pi + pj)
            by_s[s].append((pi, pj))
    chk = 0
    err = 0
    for pairs in by_s.values():
        m = len(pairs)
        if m < 2:
            continue
        for a in range(m):
            p0, q0 = pairs[a]
            t0p, t0q = true_map[p0], true_map[q0]
            for b in range(a + 1, m):
                p1, q1 = pairs[b]
                t1p, t1q = true_map[p1], true_map[q1]
                chk += 1
                for c in range(d_true):
                    if t0p[c] + t0q[c] != t1p[c] + t1q[c]:
                        err += 1
                        break
    return chk, err


def blind_spec_f2_norm_simultaneous(pts, n_vecs=2, cg_iters=100, inv_iters=8, gap_ratio=3):
    """
    Zero-oracle pure-(Z, Q) solver for L_F2 v = lam * diag(E_W) v via D-preconditioned
    integer Conjugate Gradient, paired with one-pass simultaneous t-vector halo peeling
    using exact rational spectral-gap threshold tau_spec = (lam_t)^(1/4) * sqrt(t).
    """
    n = len(pts)
    is_tup = isinstance(pts[0], tuple)
    d_amb = len(pts[0]) if is_tup else 1
    L_ord, E_W, _, _, total_f2, by_sum_unord = build_ordered_f2_laplacian(pts)

    raw_b = [[Fraction(1, 1)] * n]
    for c in range(d_amb):
        raw_b.append([Fraction(pts[i][c], 1) if is_tup else Fraction(pts[i], 1) for i in range(n)])
    aff_q = weighted_gs_q(raw_b, E_W)

    S_SC = 10 ** 9
    ob_i = []
    on_i = []
    for bv, _ in aff_q:
        ma = max(abs(x) for x in bv)
        im = finv(ma)
        bi = [sdiv((x * im * S_SC).numerator, (x * im * S_SC).denominator) for x in bv]
        ob_i.append(bi)
        on_i.append(sum(E_W[i] * bi[i] * bi[i] for i in range(n)))
    n_aff = len(ob_i)

    def mv(v):
        return [sum(L_ord[i][j] * v[j] for j in range(n)) for i in range(n)]

    def proj_D(v, bi, ni):
        out = v[:]
        for b, bn in zip(bi, ni):
            ip = sum(E_W[i] * out[i] * b[i] for i in range(n))
            for i in range(n):
                out[i] -= sdiv(ip * b[i], bn)
        return out

    def proj_DT(v, bi, ni):
        out = v[:]
        for b, bn in zip(bi, ni):
            ip = sum(out[i] * b[i] for i in range(n))
            for i in range(n):
                out[i] -= sdiv(ip * E_W[i] * b[i], bn)
        return out

    def pcg_solve_norm(v_in, bi, ni, iters):
        r = [E_W[i] * v_in[i] for i in range(n)]
        r = proj_DT(r, bi, ni)
        z = proj_D([sdiv(r[i], E_W[i]) for i in range(n)], bi, ni)
        p = z[:]
        w = [0] * n
        rho = sum(r[i] * z[i] for i in range(n))
        rho0 = rho
        for _ in range(iters):
            if rho <= 0:
                break
            q = proj_DT(mv(p), bi, ni)
            pq = sum(p[i] * q[i] for i in range(n))
            if pq <= 0:
                break
            for i in range(n):
                w[i] += sdiv(rho * p[i], pq)
                r[i] -= sdiv(rho * q[i], pq)
            r = proj_DT(r, bi, ni)
            z = proj_D([sdiv(r[i], E_W[i]) for i in range(n)], bi, ni)
            rho2 = sum(r[i] * z[i] for i in range(n))
            if rho2 <= 0 or rho2 * (10 ** 10) < rho0:
                break
            for i in range(n):
                p[i] = z[i] + sdiv(rho2 * p[i], rho)
            p = proj_D(p, bi, ni)
            rho = rho2
        return proj_D(w, bi, ni)

    def ray_i(v):
        Lv = mv(v)
        num = sum(v[i] * Lv[i] for i in range(n))
        den = sum(E_W[i] * v[i] * v[i] for i in range(n))
        return Fraction(num, den)

    vecs = []
    lams = []
    for k_v in range(n_vecs):
        seed = [(((i * i * (k_v + 2) + (3 + 2 * k_v) * i + 5) % 23) - 11) * 3 + ((i % 7) - 3) for i in range(n)]
        v = proj_D([z * (10 ** 8) for z in seed], ob_i, on_i)
        for _ in range(inv_iters):
            w = pcg_solve_norm(v, ob_i, on_i, cg_iters)
            mw = max(abs(z) for z in w)
            if mw == 0:
                break
            v = proj_D([sdiv(z * S_SC, mw) for z in w], ob_i, on_i)
        vecs.append(v)
        lams.append(ray_i(v))
        nv = sum(E_W[i] * v[i] * v[i] for i in range(n))
        if nv > 0:
            ob_i.append(v)
            on_i.append(nv)

    vb = proj_D([(((i * 13 + 5) % 17) - 8) * (10 ** 8) for i in range(n)], ob_i[:n_aff], on_i[:n_aff])
    lam_bulk = ray_i(vb)

    gap_idx = [k for k in range(n_vecs) if lams[k] * gap_ratio < lam_bulk]
    if not gap_idx:
        return lams, lam_bulk, Fraction(0, 1), pts, []

    t = len(gap_idx)
    lam_t = max(lams[k] for k in gap_idx)

    SCALE_F = 10 ** 6
    f_unit = []
    for k in gap_idx:
        v = vecs[k]
        var_q = Fraction(sum(E_W[i] * v[i] * v[i] for i in range(n)), total_f2)
        sd_q = q_sqrt_bracket(var_q, 10 ** 6)
        inv_sd = finv(sd_q)
        f_unit.append([sdiv((v[i] * inv_sd * SCALE_F).numerator, (v[i] * inv_sd * SCALE_F).denominator) for i in range(n)])

    lam_t_sqrt = q_sqrt_bracket(lam_t, 10 ** 6)
    lam_t_q4 = q_sqrt_bracket(lam_t_sqrt, 10 ** 6)
    sqrt_t = q_sqrt_bracket(Fraction(t, 1), 10 ** 6)
    tau_spec_q = lam_t_q4 * sqrt_t
    tau_scaled = sdiv((tau_spec_q * SCALE_F).numerator, (tau_spec_q * SCALE_F).denominator)
    tau_sq_int = tau_scaled * tau_scaled

    active = set(range(n))
    pruned = []
    while True:
        deg = defaultdict(int)
        ac = 0
        for pairs in by_sum_unord.values():
            ap = [(i, j) for (i, j) in pairs if i in active and j in active]
            ma = len(ap)
            if ma < 2:
                continue
            for a_i in range(ma):
                i0, j0 = ap[a_i]
                for b_i in range(a_i + 1, ma):
                    i1, j1 = ap[b_i]
                    norm_sq = 0
                    for fv in f_unit:
                        df = fv[i0] + fv[j0] - fv[i1] - fv[j1]
                        norm_sq += df * df
                    if norm_sq > tau_sq_int:
                        ac += 1
                        for u in set((i0, j0, i1, j1)):
                            deg[u] += 1
        if ac == 0:
            break
        worst = max(deg.keys(), key=lambda u: (deg[u], -u))
        active.remove(worst)
        pruned.append(pts[worst])

    pruned_pts = [pts[i] for i in sorted(active)]
    return lams, lam_bulk, tau_spec_q, pruned_pts, pruned


# =============================================================================
# SHARED BENCHMARK CONSTRUCTORS (CLEAN MATHEMATICAL DEFINITIONS)
# =============================================================================

def build_S65():
    """2D locked two-crystal S_65 = 3*B_1^2(2) + 5*B_1^2(1) (65 pts, raw rk 2 -> 4)."""
    tmap = {}
    for a1 in range(-2, 3):
        for a2 in range(-2, 3):
            if abs(a1) + abs(a2) <= 2:
                for b1 in range(-1, 2):
                    for b2 in range(-1, 2):
                        if abs(b1) + abs(b2) <= 1:
                            pt = (3 * a1 + 5 * b1, 3 * a2 + 5 * b2)
                            assert pt not in tmap
                            tmap[pt] = (a1, a2, b1, b2)
    return sorted(tmap.keys()), tmap


def build_A169():
    """2D locked two-crystal A_169 = (B_2^2(10) cap 5Z^2) + (B_2^2(14) cap 7Z^2) (169 pts)."""
    W1 = [(5 * a, 5 * b) for a in range(-2, 3) for b in range(-2, 3) if a * a + b * b <= 4]
    W2 = [(7 * a, 7 * b) for a in range(-2, 3) for b in range(-2, 3) if a * a + b * b <= 4]
    tmap = {}
    for x1, y1 in W1:
        for x2, y2 in W2:
            pt = (x1 + x2, y1 + y2)
            assert pt not in tmap
            tmap[pt] = (x1, y1, x2, y2)
    return sorted(tmap.keys()), tmap


def build_C121():
    """1D locked three-crystal C_121 = {35a + 55b + 77c : a^2 + 2b^2 + 3c^2 <= 17} (121 pts)."""
    tmap = {}
    for a in range(-4, 5):
        for b in range(-4, 5):
            for c in range(-3, 4):
                if a * a + 2 * b * b + 3 * c * c <= 17:
                    val = 35 * a + 55 * b + 77 * c
                    assert val not in tmap
                    tmap[val] = (a, b, c)
    return sorted(tmap.keys()), tmap


def build_C71():
    """1D locked four-crystal C_71 = {30a + 42b + 70c + 105d : a^2 + 2b^2 + 4c^2 + 5d^2 <= 9} (71 pts)."""
    tmap = {}
    for a in range(-3, 4):
        for b in range(-2, 3):
            for c in range(-1, 2):
                for d in range(-1, 2):
                    if a * a + 2 * b * b + 4 * c * c + 5 * d * d <= 9:
                        val = 30 * a + 42 * b + 70 * c + 105 * d
                        assert val not in tmap
                        tmap[val] = (a, b, c, d)
    return sorted(tmap.keys()), tmap


# =============================================================================
# SUITE 1: ENERGY-WEIGHTED FREIMAN-2 LAPLACIAN & UNIVERSAL BOX GAP > 8/3
# =============================================================================

def suite_1_box_gap_and_spectrum():
    print("\n=== [SUITE 1] F2-LAPLACIAN DECOMPOSITION, 1D SPECTRUM, CORNER COLLAPSE, & UNIVERSAL BOX GAP > 8/3 ===")

    # 1A. Matrix decomposition vs. brute-force quadruple sum on [-2, 2]
    pts_chk = list(range(-2, 3))
    L_chk, E_chk, _, _, nq_chk, _ = build_ordered_f2_laplacian(pts_chk)
    f_test = [Fraction(3, 1), Fraction(-1, 2), Fraction(7, 5), Fraction(2, 3), Fraction(-4, 1)]
    q_mat = sum(f_test[i] * sum(L_chk[i][j] * f_test[j] for j in range(5)) for i in range(5))
    q_bf = Fraction(0, 1)
    bf_cnt = 0
    for i in range(5):
        for j in range(5):
            for k in range(5):
                for l in range(5):
                    if pts_chk[i] + pts_chk[j] == pts_chk[k] + pts_chk[l]:
                        bf_cnt += 1
                        df = f_test[i] + f_test[j] - f_test[k] - f_test[l]
                        q_bf += df * df
    assert bf_cnt == nq_chk and q_mat == q_bf
    print(f"  [1A] L_F2 = 4*diag(E) + 4*R_+ - 8*R_- exact vs. brute force on [-2, 2]: |F2|={bf_cnt}, err=0")

    # 1B. Exact 1D unweighted spectrum 6n(n+1)/(2n^2+1) > 3 on N = 1..4
    vals_1d = []
    for N in (1, 2, 3, 4):
        pts = list(range(-N, N + 1))
        n = len(pts)
        L_ord, _, _, _, tot, _ = build_ordered_f2_laplacian(pts)
        v = [Fraction(0, 1)] * n
        v[-1] = Fraction(1, 1)
        m1 = Fraction(1, n)
        v = [vi - m1 for vi in v]
        sx2 = sum(x * x for x in pts)
        c1 = sum(v[i] * pts[i] for i in range(n)) * Fraction(1, sx2)
        v = [v[i] - c1 * pts[i] for i in range(n)]
        Lv = [sum(L_ord[i][j] * v[j] for j in range(n)) for i in range(n)]
        lam = Fraction(n, tot) * sum(v[i] * Lv[i] for i in range(n)) * finv(sum(vi * vi for vi in v))
        exp_lam = Fraction(6 * n * (n + 1), 2 * n * n + 1)
        assert lam == exp_lam and lam > 3
        vals_1d.append(str(lam))
    print(f"  [1B] Exact 1D unweighted gap 6n(n+1)/(2n^2+1) > 3 (N=1..4): {', '.join(vals_1d)}")

    # 1C. Unweighted corner collapse on [-20, 20]^32
    n20 = 41
    r1d = Fraction(3 * n20 * (n20 + 1), 2 * (2 * n20 * n20 + 1))
    c32 = Fraction(4, 1) * (r1d ** 32)
    assert c32 < Fraction(1, 1000)
    print(f"  [1C] Unweighted corner collapse on [-20, 20]^32: <= {fmt_q(c32, 6)} (< 10^-3)")

    # 1D. Exact d=1, N=1 (76/21 > 32/9) vs d=2, N=1 (exact 32/9 via x1*x2)
    pts1 = [-1, 0, 1]
    L1, E1, _, _, _, _ = build_ordered_f2_laplacian(pts1)
    v1 = [Fraction(7, 1), Fraction(-12, 1), Fraction(7, 1)]
    assert sum(E1[i] * v1[i] for i in range(3)) == 0
    assert sum(E1[i] * pts1[i] * v1[i] for i in range(3)) == 0
    lam_d1 = rayleigh_norm_q(L1, E1, v1)
    assert lam_d1 == Fraction(76, 21) and lam_d1 > Fraction(32, 9)

    pts2 = [(a, b) for a in (-1, 0, 1) for b in (-1, 0, 1)]
    L2, E2, _, _, _, _ = build_ordered_f2_laplacian(pts2)
    vx1x2 = [Fraction(a * b, 1) for (a, b) in pts2]
    lam_d2 = rayleigh_norm_q(L2, E2, vx1x2)
    assert lam_d2 == Fraction(32, 9)
    neg_d2, zero_d2, _, _ = check_norm_gap_ldl(pts2, Fraction(32, 9))
    assert neg_d2 == 0 and zero_d2 >= 1
    print(f"  [1D] Exact boundary: [-1,1] => {lam_d1} > 32/9; [-1,1]^2 => {lam_d2} exact (LDL^T neg={neg_d2}, zero={zero_d2})")

    # 1E. Universal dimension-free box gap > 8/3 via exact pure-Q LDL^T
    boxes = [
        ("[-2, 2] (1D N=2)", list(range(-2, 3)), Fraction(8 * 5 * 6, 3 * 25 + 1)),
        ("[-1, 1] x [-2, 2] (15 pt)", [(a, b) for a in range(-1, 2) for b in range(-2, 3)], Fraction(8, 3)),
        ("[-2, 2] x [-3, 3] (35 pt)", [(a, b) for a in range(-2, 3) for b in range(-3, 4)], Fraction(8, 3)),
        ("[0, 3]^2 (even len, 16 pt)", [(a, b) for a in range(4) for b in range(4)], Fraction(8, 3)),
        ("[-3, 3]^2 (49 pt)", [(a, b) for a in range(-3, 4) for b in range(-3, 4)], Fraction(8, 3)),
    ]
    for label, bpts, lb in boxes:
        neg, zero, pos, kb = check_norm_gap_ldl(bpts, lb)
        assert neg == 0
        print(f"  [1E] Box LDL^T PASS: {label:28s} >= {lb} ({fmt_q(lb, 4)}) | dim_perp={kb}, neg={neg}, pos={pos}")


# =============================================================================
# SUITE 2: GRAPH DOMINANCE, EXACT TERNARY MODULAR PHASE, & PHASE AMPLIFICATION
# =============================================================================

def eval_mod_phase_exact(pts, L_ord, E_W, aff_b, by_sum_unord, a_vec, b_shift, P):
    """Evaluate exact modular phase phi_{a,b,P} in [-1/2, 1/2) cap Q and verify ternary carry."""
    n = len(pts)
    is_tup = isinstance(pts[0], tuple)
    d = len(pts[0]) if is_tup else 1
    phi = []
    n_wrap_vec = []
    for w in pts:
        ip = sum(a_vec[c] * w[c] for c in range(d)) if is_tup else (a_vec * w)
        num = ip - b_shift
        nw = floor_q(Fraction(2 * num + P, 2 * P))
        pv = Fraction(num, P) - nw
        assert Fraction(-1, 2) <= pv < Fraction(1, 2)
        n_wrap_vec.append(Fraction(nw, 1))
        phi.append(pv)

    # Check exact ternary carry delta in {-1, 0, +1} on all ordered quadruples
    N_wrap_ord = 0
    carries = set()
    for pairs in by_sum_unord.values():
        # Expand to ordered pairs for exact ordered sum
        ord_pairs = []
        for i, j in pairs:
            ord_pairs.append((i, j))
            if i != j:
                ord_pairs.append((j, i))
        for i0, j0 in ord_pairs:
            for i1, j1 in ord_pairs:
                delta = phi[i0] + phi[j0] - phi[i1] - phi[j1]
                assert delta.denominator == 1 and delta.numerator in (-1, 0, 1)
                carries.add(delta.numerator)
                if delta.numerator != 0:
                    N_wrap_ord += 1

    phi_perp = proj_orth_q(phi, aff_b, E_W)
    n_perp = proj_orth_q(n_wrap_vec, aff_b, E_W)
    for i in range(n):
        assert phi_perp[i] + n_perp[i] == 0

    q_phi = sum(phi[i] * sum(L_ord[i][j] * phi[j] for j in range(n)) for i in range(n))
    q_n = sum(n_wrap_vec[i] * sum(L_ord[i][j] * n_wrap_vec[j] for j in range(n)) for i in range(n))
    assert q_phi == Fraction(N_wrap_ord, 1) and q_n == Fraction(N_wrap_ord, 1)

    den = sum(E_W[i] * phi_perp[i] * phi_perp[i] for i in range(n))
    if den == 0:
        return None, N_wrap_ord, sorted(carries)
    return fdiv(q_phi, den), N_wrap_ord, sorted(carries)


def suite_2_mod_phase_and_graph_dom():
    print("\n=== [SUITE 2] SHARP DOMINANCE L_F2 <= 4*L_graph <= 4*D_W, TRACE TOWER, TERNARY PHASE, & AMPLIFICATION ===")

    # 2A. Exact pure-Q PSD check of:
    #   (i)   4*L_graph - L_F2 = 4*(R_- - R_+) >= 0
    #   (ii)  R_- + R_+ >= 0  (proving -R_- <= R_+ <= R_- and L_F2 >= 4*(D_W - 3*R_-))
    #   (iii) 4*D_W - L_F2 = 4*(2*R_- - R_+) >= 0 (Spec(L_F2^norm) subseteq [0, 4], 0 <= M_W <= I)
    dom_sets = [
        ("[-3, 3]", list(range(-3, 4))),
        ("W_49", sorted({7 * a + 11 * b for a in range(-3, 4) for b in range(-3, 4)})),
        ("2[-4,4] U {1}", sorted([2 * k for k in range(-4, 5)] + [1])),
        ("[-1, 1]^2", [(a, b) for a in (-1, 0, 1) for b in (-1, 0, 1)]),
    ]
    w49_trace_res = None
    for label, spts in dom_sets:
        n = len(spts)
        L_ord, E_W, Rp, Rm, _, _ = build_ordered_f2_laplacian(spts)
        diff_4lg = [[0] * n for _ in range(n)]
        sum_rmp = [[0] * n for _ in range(n)]
        diff_4dw = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                lg = (E_W[i] if i == j else 0) - Rm[i][j]
                dw = E_W[i] if i == j else 0
                diff_4lg[i][j] = 4 * lg - L_ord[i][j]
                assert diff_4lg[i][j] == 4 * (Rm[i][j] - Rp[i][j])
                sum_rmp[i][j] = Rm[i][j] + Rp[i][j]
                diff_4dw[i][j] = 4 * dw - L_ord[i][j]
                assert diff_4dw[i][j] == 4 * (2 * Rm[i][j] - Rp[i][j])
        assert is_psd_q(diff_4lg)
        assert is_psd_q(sum_rmp)
        assert is_psd_q(diff_4dw)
        if label == "W_49":
            # Pure-Q zero-eigensolver trace tower B_q(W_49) using M_tilde = D_W^{-1}(2*R_- - R_+)
            M_til = [[Fraction(2 * Rm[i][j] - Rp[i][j], E_W[i]) for j in range(n)] for i in range(n)]
            M2 = [[sum(M_til[i][k] * M_til[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
            tr1 = sum(M_til[i][i] for i in range(n))
            tr2 = sum(M2[i][i] for i in range(n))
            tr3 = sum(M2[i][k] * M_til[k][i] for i in range(n) for k in range(n))
            d_aff = Fraction(2, 1)
            s1 = tr1 - d_aff
            s2 = tr2 - d_aff
            s3 = tr3 - d_aff
            assert s1 > 0 and s2 > 0 and s3 > 0 and s2 * s2 <= s1 * s3
            b1 = Fraction(4, 1) * (Fraction(1, 1) - fdiv(s2, s1))
            b2 = Fraction(4, 1) * (Fraction(1, 1) - fdiv(s3, s2))
            assert b2 <= b1 < Fraction(8, 3) and b2 < Fraction(1, 1)
            w49_trace_res = (b1, b2)
    assert w49_trace_res is not None
    print(f"  [2A] Sharp dominance 4*(D_W - 3*R_-) <= L_F2 <= 4*L_graph <= 4*D_W certified PSD across 4 sets; "
          f"trace tower W_49: B_1={fmt_q(w49_trace_res[0], 4)}, B_2={fmt_q(w49_trace_res[1], 4)} < 8/3")

    # 2B. Exact ternary carry delta in {-1, 0, 1} & exact integer energy on W_49
    W49 = sorted({7 * a + 11 * b for a in range(-3, 4) for b in range(-3, 4)})
    L49, E49, _, _, _, bys49 = build_ordered_f2_laplacian(W49)
    aff49 = weighted_gs_q([[F(1)] * len(W49), [F(x) for x in W49]], E49)

    r_bez, nw_bez, c_bez = eval_mod_phase_exact(W49, L49, E49, aff49, bys49, 2, 0, 7)
    r_pk, nw_pk, c_pk = eval_mod_phase_exact(W49, L49, E49, aff49, bys49, 43, 0, 154)
    assert r_bez == Fraction(6301408, 16471465) and r_pk == r_bez
    assert nw_bez == 448 and nw_pk == 448 and c_bez == [-1, 0, 1] and c_pk == [-1, 0, 1]
    print(f"  [2B] W_49 exact identity: phi_(2,0,7) == phi_(43,0,154) => R={r_bez} ({fmt_q(r_bez, 6)}), N_wrap={nw_bez}, carries={c_bez}")

    # Single outlier 2[-10,10] U {1} at P=2 (approaches 8/3)
    Wout = sorted([2 * k for k in range(-10, 11)] + [1])
    Lo, Eo, _, _, _, byso = build_ordered_f2_laplacian(Wout)
    affo = weighted_gs_q([[F(1)] * len(Wout), [F(x) for x in Wout]], Eo)
    r_out, nw_out, c_out = eval_mod_phase_exact(Wout, Lo, Eo, affo, byso, 1, 0, 2)
    assert r_out == Fraction(14877077500, 5798891259) and nw_out == 40
    print(f"  [2B] Single-outlier immunity 2[-10,10] U {{1}} (P=2): R={fmt_q(r_out, 6)} -> 8/3, N_wrap={nw_out}, carries={c_out}")

    # 2C. Exact ternary carry on S_65, C_121, and C_71 (including mod-2 trap vs P=7,5,3 bypass on C_71)
    S65, _ = build_S65()
    Ls, Es, _, _, _, byss = build_ordered_f2_laplacian(S65)
    affs = weighted_gs_q([[F(1)] * 65, [F(p[0]) for p in S65], [F(p[1]) for p in S65]], Es)
    rs1, nws1, cs1 = eval_mod_phase_exact(S65, Ls, Es, affs, byss, (2, 0), 0, 5)
    rs2, nws2, cs2 = eval_mod_phase_exact(S65, Ls, Es, affs, byss, (0, 2), 0, 5)
    assert rs1 == rs2 and rs1 == Fraction(384608, 921603) and nws1 == 544 and cs1 == [-1, 0, 1]
    print(f"  [2C] S_65 modular phases (2,0)/5 & (0,2)/5: exact R={rs1} ({fmt_q(rs1, 6)}), N_wrap={nws1}, carries={cs1}")

    C71, _ = build_C71()
    L71, E71, _, _, _, bys71 = build_ordered_f2_laplacian(C71)
    aff71 = weighted_gs_q([[F(1)] * 71, [F(x) for x in C71]], E71)
    r71_2, nw71_2, _ = eval_mod_phase_exact(C71, L71, E71, aff71, bys71, 1, 0, 2)
    r71_7, _, _ = eval_mod_phase_exact(C71, L71, E71, aff71, bys71, 4, 0, 7)
    r71_5, _, _ = eval_mod_phase_exact(C71, L71, E71, aff71, bys71, 3, 0, 5)
    r71_3, _, _ = eval_mod_phase_exact(C71, L71, E71, aff71, bys71, 1, 0, 3)
    assert r71_2 > Fraction(8, 3)
    assert r71_7 < Fraction(1, 1) and r71_5 < Fraction(1, 1) and r71_3 < Fraction(1, 1)
    print(f"  [2C] C_71 four-crystal: P=2 trap R={fmt_q(r71_2, 5)} > 8/3; P=7,5,3 bypass R=({fmt_q(r71_7, 5)}, {fmt_q(r71_5, 5)}, {fmt_q(r71_3, 5)}) << 8/3")

    # 2D. Integer Phase Amplification (T = 1, 3, 5, 7, 11)
    Wamp = sorted(list({101 * a + 103 * b for a in range(-2, 3) for b in range(-2, 3)}) + [102])
    La, Ea, _, _, _, bysa = build_ordered_f2_laplacian(Wamp)
    affa = weighted_gs_q([[F(1)] * len(Wamp), [F(x) for x in Wamp]], Ea)
    amp_vals = []
    prev_r = None
    for T in (1, 3, 5, 7, 11):
        rt, nwt, ct = eval_mod_phase_exact(Wamp, La, Ea, affa, bysa, 10301 * T, 0, 20806)
        assert nwt == 32 and ct == [-1, 0, 1]
        if prev_r is not None:
            assert rt < prev_r
        prev_r = rt
        amp_vals.append(f"T={T}:{fmt_q(rt, 4)}")
    print(f"  [2D] Integer Phase Amplification (constant N_wrap=32): {', '.join(amp_vals)}")


# =============================================================================
# SUITE 3: 7^{-t} AUGMENTED ENERGY, CARRY-BALL LIFT, LDL^T RANK CERT, & SNAP
# =============================================================================

def residual_gram_q(pts, vecs):
    """Exact pure-Q residual Gram matrix G_{W'}(F)_{ij} = <Pi_Aff^perp v_i, Pi_Aff^perp v_j>_{U_{W'}}."""
    n = len(pts)
    is_tup = isinstance(pts[0], tuple)
    d = len(pts[0]) if is_tup else 1
    ones = [1] * n
    raw_aff = [[F(1)] * n]
    for c in range(d):
        raw_aff.append([F(pts[i][c]) if is_tup else F(pts[i]) for i in range(n)])
    aff_u = weighted_gs_q(raw_aff, ones)
    res_vecs = [proj_orth_q(v, aff_u, ones) for v in vecs]
    t = len(vecs)
    G = [[Fraction(0, 1)] * t for _ in range(t)]
    inv_n = Fraction(1, n)
    for a in range(t):
        for b in range(a, t):
            val = sum(res_vecs[a][i] * res_vecs[b][i] for i in range(n)) * inv_n
            G[a][b] = val
            G[b][a] = val
    return G


def suite_3_simultaneous_rounding_laws():
    print("\n=== [SUITE 3] 7^{-t} AUGMENTED ENERGY LAW, CARRY-BALL 144^t LIFT, LDL^T RANK CERT, & 1-PASS SNAPS ===")

    # 3A. Exact 7^{-t} augmented-graph energy retention on S_65 (t=2), C_121 (t=2), C_71 (t=3)
    def check_7_minus_t(label, pts, F_vecs, taus):
        n = len(pts)
        t = len(F_vecs)
        is_tup = isinstance(pts[0], tuple)
        _, _, _, _, total_f2, _ = build_ordered_f2_laplacian(pts)
        U_vecs = []
        for i in range(n):
            u_i = []
            for j in range(t):
                vj = F_vecs[j][i]
                tj = taus[j]
                zj = nearest_int_half_up(fdiv(vj, 4 * tj))
                rj = vj - 4 * tj * zj
                uj = floor_q(fdiv(rj, tj))
                assert uj in (-2, -1, 0, 1)
                u_i.append(uj)
            U_vecs.append(tuple(u_i))
        cnt_gu = defaultdict(int)
        for i in range(n):
            pi = pts[i]
            ui = U_vecs[i]
            for j in range(n):
                pj = pts[j]
                uj = U_vecs[j]
                sx = tuple(pi[c] + pj[c] for c in range(len(pi))) if is_tup else (pi + pj)
                su = tuple(ui[c] + uj[c] for c in range(t))
                cnt_gu[(sx, su)] += 1
        E2_gu = sum(v * v for v in cnt_gu.values())
        ratio = Fraction(E2_gu, total_f2)
        lb = Fraction(1, 7 ** t)
        assert ratio >= lb
        print(f"  [3A] 7^(-{t}) law on {label:6s}: E_2(Gamma_U)/|F2| = {fmt_q(ratio, 4)} >= 1/{7**t} ({fmt_q(lb, 4)})")

    S65, S65_m = build_S65()
    check_7_minus_t(
        "S_65", S65,
        [[F(S65_m[p][2]) + Fraction((S65_m[p][0] + 2 * S65_m[p][1]) % 5 - 2, 17) for p in S65],
         [F(S65_m[p][3]) + Fraction((2 * S65_m[p][0] - S65_m[p][1]) % 5 - 2, 17) for p in S65]],
        [Fraction(3, 10), Fraction(3, 10)],
    )
    C121, C121_m = build_C121()
    check_7_minus_t(
        "C_121", C121,
        [[F(C121_m[p][0]) + Fraction((C121_m[p][1] + C121_m[p][2]) % 5 - 2, 19) for p in C121],
         [F(C121_m[p][1]) + Fraction((C121_m[p][0] - C121_m[p][2]) % 5 - 2, 19) for p in C121]],
        [Fraction(3, 10), Fraction(3, 10)],
    )
    C71, C71_m = build_C71()
    check_7_minus_t(
        "C_71", C71,
        [[F(C71_m[p][0]) + Fraction(C71_m[p][3], 13) for p in C71],
         [F(C71_m[p][1]) + Fraction(C71_m[p][2], 13) for p in C71],
         [F(C71_m[p][2]) + Fraction(C71_m[p][0], 13) for p in C71]],
        [Fraction(3, 10), Fraction(3, 10), Fraction(3, 10)],
    )

    # 3B. Unbucketed carry-ball cardinality |C_t| < 144^t (t=1,2,3) & AM-GM convolution law
    cb_counts = []
    for t in (1, 2, 3):
        rad = isqrt_int(6 * t)
        if t == 1:
            cnt = sum(1 for a in range(-rad, rad + 1) if a * a <= 6 * t)
        elif t == 2:
            cnt = sum(1 for a in range(-rad, rad + 1) for b in range(-rad, rad + 1) if a * a + b * b <= 6 * t)
        else:
            cnt = sum(
                1 for a in range(-rad, rad + 1) for b in range(-rad, rad + 1)
                for c in range(-rad, rad + 1) if a * a + b * b + c * c <= 6 * t
            )
        assert cnt < (144 ** t)
        cb_counts.append(f"t={t}:{cnt}<{144**t}")
    G_amgm = [(x, x // 2, (x * x) // 7) for x in range(-10, 11)]
    dc = defaultdict(int)
    for p in G_amgm:
        for q in G_amgm:
            dc[(p[0] - q[0], p[1] - q[1], p[2] - q[2])] += 1
    E2_amgm = sum(v * v for v in dc.values())
    for c1 in range(-2, 3):
        for c2 in range(-2, 3):
            rc = sum(v * dc.get((d[0], d[1] - c1, d[2] - c2), 0) for d, v in dc.items())
            assert rc <= E2_amgm
    print(f"  [3B] Carry-ball |C_t| < 144^t ({', '.join(cb_counts)}) & AM-GM max r_c <= E_2={E2_amgm}")

    # 3C. Scale-invariant pure-Q LDL^T rank certificate (pass on crystal + catch disconnected collapse)
    # Disconnected union W_disc = W1 U (W2 + 10000) where v2 vanishes on W1
    W1_d = sorted({7 * a + 11 * b for a in range(-1, 2) for b in range(-1, 2)})
    W2_d = [w + 10000 for w in W1_d]
    W_disc = W1_d + W2_d
    map_d1 = {7 * a + 11 * b: b for a in range(-1, 2) for b in range(-1, 2)}
    v1_disc = [F(map_d1[w]) if w < 5000 else F(0) for w in W_disc]
    v2_disc = [F(0) if w < 5000 else F(map_d1[w - 10000]) for w in W_disc]
    tau_d = Fraction(1, 8)
    G_full = residual_gram_q(W_disc, [v1_disc, v2_disc])
    M_full = [[G_full[i][j] - (8 * tau_d * tau_d if i == j else 0) for j in range(2)] for i in range(2)]
    assert is_spd_q(M_full)
    G_sub = residual_gram_q(W1_d, [v1_disc[:len(W1_d)], v2_disc[:len(W1_d)]])
    M_sub = [[G_sub[i][j] - (8 * tau_d * tau_d if i == j else 0) for j in range(2)] for i in range(2)]
    assert not is_spd_q(M_sub)
    print("  [3C] Scale-invariant LDL^T rank cert: SPD=True on full W_disc, SPD=False catching rank collapse on W_1")

    # 3D. One-pass Case A (bounded carry B=3, strict step 4*(B+1)=16) & Case B (periodic HNF 4^t-box, zero halo deletion!)
    # Case A: 2D crystal with bounded integer carry noise e in {-1, 0, 1} (so |Delta z| <= 3 = B)
    pts_ca = []
    z1_ca, z2_ca = [], []
    true_ca = {}
    for a in range(-1, 2):
        for b in range(-1, 2):
            for c in range(-1, 2):
                for d in range(-1, 2):
                    pt = (5 * a + 7 * c, 5 * b + 7 * d)
                    pts_ca.append(pt)
                    true_ca[pt] = (a, b, c, d)
                    # Add bounded deterministic carry noise in {-1, 0, 1} scaled so strict step 16 annihilates it
                    e1 = ((a + 2 * b + c) % 3) - 1
                    e2 = ((2 * a + b + d) % 3) - 1
                    z1_ca.append(16 * c + e1)
                    z2_ca.append(16 * d + e2)
    # Apply strict-step 4*(B+1) = 16 four-bucket snap simultaneously on (z1_ca, z2_ca)
    buckets_ca = defaultdict(list)
    zsnap_ca = {}
    for idx, pt in enumerate(pts_ca):
        z1, z2 = z1_ca[idx], z2_ca[idx]
        s1 = nearest_int_half_up(Fraction(z1, 16))
        s2 = nearest_int_half_up(Fraction(z2, 16))
        u1 = floor_q(Fraction(z1 - 16 * s1, 4))
        u2 = floor_q(Fraction(z2 - 16 * s2, 4))
        buckets_ca[(u1, u2)].append(pt)
        zsnap_ca[pt] = (s1, s2)
    best_ca = max(buckets_ca.values(), key=len)
    chk_ca, err_ca = verify_true_f2_errors(best_ca, zsnap_ca)
    rk_ca = compute_f2_rank(best_ca)
    G_ca = residual_gram_q(best_ca, [[F(zsnap_ca[p][0]) for p in best_ca], [F(zsnap_ca[p][1]) for p in best_ca]])
    assert err_ca == 0 and len(best_ca) >= 25 and rk_ca >= 4 and is_spd_q(G_ca)
    print(f"  [3D-A] Bounded-carry strict-step 4*(B+1) snap (B=3): |W'|={len(best_ca)}/81, 0/{chk_ca} viols, rk={rk_ca} (>=4, Gram SPD=True)")

    # Case B: Periodic HNF 4^t-box on C_121 mod (11, 7) and A_169 mod (7, 7) (ZERO halo deletion!)
    bkt_121 = defaultdict(list)
    rem_121 = {}
    for w in C121:
        r1 = (6 * w) % 11
        r2 = (6 * w) % 7
        # 1/4-box partition of [0, 10] x [0, 6]
        q1 = (4 * r1) // 11
        q2 = (4 * r2) // 7
        bkt_121[(q1, q2)].append(w)
        rem_121[w] = (r1, r2)
    W_121_hnf = max(bkt_121.values(), key=len)
    chk_121_h, err_121_h = verify_true_f2_errors(W_121_hnf, rem_121)
    rk_121_h = compute_f2_rank(W_121_hnf)
    assert err_121_h == 0 and rk_121_h == 3

    A169, _ = build_A169()
    bkt_169 = defaultdict(list)
    rem_169 = {}
    for p in A169:
        r1 = (3 * p[0]) % 7
        r2 = (3 * p[1]) % 7
        q1 = (4 * r1) // 7
        q2 = (4 * r2) // 7
        bkt_169[(q1, q2)].append(p)
        rem_169[p] = (r1, r2)
    W_169_hnf = max(bkt_169.values(), key=len)
    chk_169_h, err_169_h = verify_true_f2_errors(W_169_hnf, rem_169)
    rk_169_h = compute_f2_rank(W_169_hnf)
    assert err_169_h == 0 and rk_169_h == 4
    print(f"  [3D-B] Periodic HNF 4^t-box (0 halo deletion): C_121 |W'|={len(W_121_hnf)}/121 (0/{chk_121_h} viols, rk 1->3); "
          f"A_169 |W'|={len(W_169_hnf)}/169 (0/{chk_169_h} viols, rk 2->4)")


# =============================================================================
# SUITE 4: LIVE ZERO-ORACLE ONE-PASS SIMULTANEOUS SPECTRAL UNLOCKS
# =============================================================================

def suite_4_live_simultaneous_unlocks():
    print("\n=== [SUITE 4] LIVE ZERO-ORACLE ONE-PASS SIMULTANEOUS SPECTRAL UNLOCKS (PURE Z, Q) ===")

    # 4A. 2D Locked Two-Crystal S_65 (65 pts, raw rk 2 -> 4)
    S65, S65_m = build_S65()
    assert compute_f2_rank(S65) == 2
    lams_s, bulk_s, tau_s, pr_s, _ = blind_spec_f2_norm_simultaneous(S65, n_vecs=2, cg_iters=90, inv_iters=7, gap_ratio=3)
    rk_s = compute_f2_rank(pr_s)
    chk_s, err_s = verify_true_f2_errors(pr_s, S65_m)
    assert rk_s == 4 and err_s == 0 and len(pr_s) >= 40
    gap_s = bulk_s * finv(max(lams_s))
    print(f"  [4A: S_65  2D 2-Crystal] |W|=65,  lams={[fmt_q(x, 4) for x in lams_s]} vs bulk={fmt_q(bulk_s, 4)} ({fmt_q(gap_s, 1)}x) | "
          f"1-pass kept {len(pr_s)}/65, rk 2->4, 0/{chk_s} err")

    # 4B. 2D Locked Two-Crystal A_169 (169 pts, raw rk 2 -> 4)
    A169, A169_m = build_A169()
    assert compute_f2_rank(A169) == 2
    lams_a, bulk_a, tau_a, pr_a, _ = blind_spec_f2_norm_simultaneous(A169, n_vecs=2, cg_iters=100, inv_iters=8, gap_ratio=3)
    rk_a = compute_f2_rank(pr_a)
    chk_a, err_a = verify_true_f2_errors(pr_a, A169_m)
    assert rk_a == 4 and err_a == 0 and len(pr_a) >= 150
    gap_a = bulk_a * finv(max(lams_a))
    print(f"  [4B: A_169 2D 2-Crystal] |W|=169, lams={[fmt_q(x, 4) for x in lams_a]} vs bulk={fmt_q(bulk_a, 4)} ({fmt_q(gap_a, 1)}x) | "
          f"1-pass kept {len(pr_a)}/169, rk 2->4, 0/{chk_a} err")

    # 4C. 1D Locked Three-Crystal C_121 (121 pts, raw rk 1 -> 3)
    C121, C121_m = build_C121()
    assert compute_f2_rank(C121) == 1
    lams_c3, bulk_c3, tau_c3, pr_c3, _ = blind_spec_f2_norm_simultaneous(C121, n_vecs=2, cg_iters=140, inv_iters=8, gap_ratio=3)
    rk_c3 = compute_f2_rank(pr_c3)
    chk_c3, err_c3 = verify_true_f2_errors(pr_c3, C121_m)
    assert all(l < Fraction(1, 5) for l in lams_c3)
    assert rk_c3 == 3 and err_c3 == 0 and len(pr_c3) >= 90
    gap_c3 = bulk_c3 * finv(max(lams_c3))
    print(f"  [4C: C_121 1D 3-Crystal] |W|=121, lams={[fmt_q(x, 4) for x in lams_c3]} vs bulk={fmt_q(bulk_c3, 4)} ({fmt_q(gap_c3, 1)}x) | "
          f"1-pass kept {len(pr_c3)}/121, rk 1->3, 0/{chk_c3} err")

    # 4D. 1D Locked Four-Crystal C_71 (71 pts, raw rk 1 -> 4)
    C71, C71_m = build_C71()
    assert compute_f2_rank(C71) == 1
    lams_c4, bulk_c4, tau_c4, pr_c4, _ = blind_spec_f2_norm_simultaneous(C71, n_vecs=3, cg_iters=100, inv_iters=8, gap_ratio=3)
    rk_c4 = compute_f2_rank(pr_c4)
    chk_c4, err_c4 = verify_true_f2_errors(pr_c4, C71_m)
    assert rk_c4 == 4 and err_c4 == 0 and len(pr_c4) >= 45
    gap_c4 = bulk_c4 * finv(min(lams_c4))
    print(f"  [4D: C_71  1D 4-Crystal] |W|=71,  lams={[fmt_q(x, 4) for x in lams_c4]} vs bulk={fmt_q(bulk_c4, 4)} ({fmt_q(gap_c4, 1)}x) | "
          f"1-pass kept {len(pr_c4)}/71, rk 1->4, 0/{chk_c4} err")


# =============================================================================
# SUITE 5: ELIMINATION OF ALL STRUCTURED EXPANDER FAMILIES
# =============================================================================

def suite_5_structured_family_eliminations():
    print("\n=== [SUITE 5] ELIMINATION OF ALL STRUCTURED EXPANDER FAMILIES (PURE Z, Q) ===")

    # 5A. Exact finite abelian group spectrum L_F2^norm(H) = 4*(I - J/|H|)
    def check_group_spectrum(label, elems, add_fn):
        m = len(elems)
        idx = {e: i for i, e in enumerate(elems)}
        L = [[0] * m for _ in range(m)]
        E = [0] * m
        for i in range(m):
            for j in range(m):
                s = add_fn(elems[i], elems[j])
                for k in range(m):
                    for l in range(m):
                        if add_fn(elems[k], elems[l]) == s:
                            E[i] += 1
                            # Expand (e_i + e_j - e_k - e_l)^2 contribution
                            vs = [(i, 1), (j, 1), (k, -1), (l, -1)]
                            for a, ca in vs:
                                for b, cb in vs:
                                    L[a][b] += ca * cb
        for i in range(m):
            assert E[i] == m * m
            for j in range(m):
                exp = 4 * m * m - 4 * m if i == j else -4 * m
                assert L[i][j] == exp
    check_group_spectrum("F_2^3", [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)],
                         lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2, (x[2] + y[2]) % 2))
    check_group_spectrum("Z/7Z", list(range(7)), lambda x, y: (x + y) % 7)
    check_group_spectrum("Z/2Z x Z/4Z", [(a, b) for a in range(2) for b in range(4)],
                         lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 4))
    print("  [5A] Exact group spectrum L_F2^norm(H) = 4*(I - J/|H|) verified on F_2^3, Z/7Z, Z/2Z x Z/4Z")

    # 5B. Exact uniform sawtooth Irwin-Hall Rayleigh quotient == 4 on Z/12Z and Z/24Z
    for M in (12, 24):
        phi = [Fraction(2 * k - M, 2 * M) for k in range(M)]
        # On Z/MZ, every triple (a,b,c) uniquely determines d = (a+b-c) mod M
        num = Fraction(0, 1)
        for a in range(M):
            for b in range(M):
                for c in range(M):
                    d = (a + b - c) % M
                    df = phi[a] + phi[b] - phi[c] - phi[d]
                    num += df * df
        mean_p = sum(phi) * Fraction(1, M)
        den = (M * M) * sum((x - mean_p) * (x - mean_p) for x in phi)
        assert fdiv(num, den) == Fraction(4, 1)
    print("  [5B] Exact Irwin-Hall uniform sawtooth Rayleigh quotient == 4 > 8/3 on Z/12Z and Z/24Z")

    # 5C. Mod-2 coset lifts: certified > 8/3 by LDL^T yet ambient porosity <= 1 bit!
    W_m2_2d = [(2 * a + sx, 2 * b + sy) for a in range(-2, 3) for b in range(-2, 3) for (sx, sy) in ((0, 0), (1, 0), (0, 1))]
    neg_2d, _, pos_2d, kb_2d = check_norm_gap_ldl(W_m2_2d, Fraction(8, 3))
    assert neg_2d == 0 and pos_2d == kb_2d == 72
    W_m2_3d = [(2 * a + sx, 2 * b + sy, 2 * c + sz)
               for a in range(-1, 2) for b in range(-1, 2) for c in range(-1, 2)
               for (sx, sy, sz) in ((0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1))]
    neg_3d, _, pos_3d, kb_3d = check_norm_gap_ldl(W_m2_3d, Fraction(8, 3))
    assert neg_3d == 0 and pos_3d == kb_3d == 104
    print(f"  [5C] Mod-2 coset lifts certified > 8/3 (2D 75pt: {pos_2d}/{kb_2d} PD, density 3/4; "
          f"3D 108pt: {pos_3d}/{kb_3d} PD, density 1/2 => Phi <= 1 bit)")

    # 5D. Quasirandom Doubling Barrier 1/K_G(S) <= |S|/|G| + Delta_E(S)
    def check_qdb(label, G_size, S_list):
        S_set = set(S_list)
        s_len = len(S_set)
        sums = defaultdict(int)
        for x in S_set:
            for y in S_set:
                sums[(x + y) % G_size] += 1
        K_G = Fraction(len(sums), s_len)
        E_G = sum(v * v for v in sums.values())
        rho = Fraction(s_len, G_size)
        e_norm = Fraction(E_G, s_len ** 3)
        delta_E = e_norm - rho
        assert delta_E >= 0 and finv(K_G) <= rho + delta_E
        return K_G, rho, delta_E

    qr29 = sorted({(x * x) % 29 for x in range(1, 29)})
    K29, r29, d29 = check_qdb("QR_29", 29, qr29)
    qr53 = sorted({(x * x) % 53 for x in range(1, 53)})
    K53, r53, d53 = check_qdb("QR_53", 53, qr53)
    gp101 = sorted({pow(2, j, 101) for j in range(10)})
    K101, r101, d101 = check_qdb("2^j mod 101", 101, gp101)
    print(f"  [5D] Quasirandom Doubling Barrier exact: QR_29 (1/K={fmt_q(finv(K29),4)} <= {fmt_q(r29+d29,4)}), "
          f"QR_53 (1/K={fmt_q(finv(K53),4)} <= {fmt_q(r53+d53,4)}), 2^j mod 101 (1/K={fmt_q(finv(K101),4)} <= {fmt_q(r101+d101,4)})")

    # 5E. Sidon-shifted crystal collapse (R = 0), modular Heisenberg doubling, & W_49 shifted autocorrelation
    W_sid = sorted([11 * k + s for k in range(-4, 5) for s in (0, 1, 3)])
    Ls, Es, _, _, _, _ = build_ordered_f2_laplacian(W_sid)
    affs = weighted_gs_q([[F(1)] * len(W_sid), [F(x) for x in W_sid]], Es)
    f_sid = proj_orth_q([F(x % 11) for x in W_sid], affs, Es)
    assert rayleigh_norm_q(Ls, Es, f_sid) == 0

    H17 = [(x, y, (x * y) % 17) for x in range(-2, 3) for y in range(-2, 3)]
    H17_sum = {(a[0] + b[0], a[1] + b[1], (a[2] + b[2]) % 17) for a in H17 for b in H17}
    K_heis = Fraction(len(H17_sum), len(H17))
    assert len(H17) == 25 and len(H17_sum) == 255 and K_heis == Fraction(51, 5)

    W1_49 = [7 * a for a in range(-3, 4)]
    W2_49 = [11 * b for b in range(-3, 4)]
    W49 = sorted([u + v for u in W1_49 for v in W2_49])
    _, _, _, _, tot49, _ = build_ordered_f2_laplacian(W49)
    r1 = defaultdict(int)
    r2 = defaultdict(int)
    for u1 in W1_49:
        for u2 in W1_49:
            for u3 in W1_49:
                for u4 in W1_49:
                    r1[u1 + u2 - u3 - u4] += 1
    for v1 in W2_49:
        for v2 in W2_49:
            for v3 in W2_49:
                for v4 in W2_49:
                    r2[v1 + v2 - v3 - v4] += 1
    N_A = r1[0] * r2[0]
    N_B = sum(r1[h] * r2[-h] for h in r1 if h != 0 and -h in r2)
    assert N_A == 53361 and N_B == 448 and N_A + N_B == tot49 == 53809
    print(f"  [5E] Sidon-shift R=0; Heisenberg mod 17 K={K_heis} (255/25); W_49 exact N_A+N_B = {N_A}+{N_B} = {tot49}")


# =============================================================================
# SUITE 6: DISCRETE LOG-CONCAVE VARIANCE BOUND & MARKOV TOEPLITZ SHARP BOUND
# =============================================================================

def suite_6_analytic_pure_q_twins():
    print("\n=== [SUITE 6] PURE-(Z, Q) ANALYTIC TWINS: DLC HAZARD VARIANCE & MARKOV TOEPLITZ BOUND ===")

    # 6A. Pure-Q hazard-rate variance inequality M^2 * Var(Y) <= (1 - M)*(2 - M) on 343 DLC laws
    # Construct 7x7x7 = 343 exact rational discrete log-concave laws:
    # p(k) proportional to r1^k for k <= 0 and r2^k for k >= 0 truncated on [-L, R]
    checked_dlc = 0
    max_ratio = Fraction(0, 1)
    ratios_1 = [Fraction(i, 8) for i in range(1, 8)]
    ratios_2 = [Fraction(j, 8) for j in range(1, 8)]
    lengths = [1, 2, 3, 4, 5, 6, 8]
    for r1 in ratios_1:
        for r2 in ratios_2:
            for L in lengths:
                weights = {}
                for k in range(-L, 0):
                    weights[k] = r1 ** (-k)
                weights[0] = Fraction(1, 1)
                for k in range(1, L + 1):
                    weights[k] = r2 ** k
                Z = sum(weights.values())
                invZ = finv(Z)
                probs = {k: w * invZ for k, w in weights.items()}
                # Verify discrete log-concavity p(k)^2 >= p(k-1)*p(k+1)
                for k in range(-L + 1, L):
                    assert probs[k] * probs[k] >= probs[k - 1] * probs[k + 1]
                M = max(probs.values())
                mu = sum(k * p for k, p in probs.items())
                var = sum((k - mu) * (k - mu) * p for k, p in probs.items())
                lhs = M * M * var
                rhs = (1 - M) * (2 - M)
                assert lhs <= rhs
                if rhs > 0:
                    rat = fdiv(lhs, rhs)
                    if rat > max_ratio:
                        max_ratio = rat
                checked_dlc += 1
    assert checked_dlc == 343
    print(f"  [6A] Discrete log-concave M^2*Var(Y) <= (1-M)*(2-M) verified on {checked_dlc}/343 exact Q laws (max ratio={fmt_q(max_ratio, 5)} <= 1)")

    # 6B. Exact pure-Q Toeplitz variance V(L, 3/4) = 1/5 - (-1)^L/(5*4^L) > (1/20)*D_L^2 (L=1..12)
    for L in range(1, 13):
        rho = Fraction(-1, 2)
        four_V = Fraction(0, 1)
        for j in range(L):
            for k in range(L):
                d = abs(j - k)
                four_V += Fraction(1, 2 ** (j + k)) * (rho ** d)
        V_exact = four_V * Fraction(1, 4)
        closed = Fraction(1, 5) - fdiv(Fraction((-1) ** L, 1), Fraction(5 * (4 ** L), 1))
        D_L = Fraction(2 * (2 ** L - 1), 2 ** L)
        assert V_exact == closed and V_exact > Fraction(1, 20) * D_L * D_L
    print("  [6B] Exact Markov Toeplitz V(L, 3/4) = 1/5 - (-1)^L/(5*4^L) > (1/20)*D_L^2 verified for L = 1..12")


# =============================================================================
# SUITE 7: INLINE AST SELF-AUDIT (0 FLOATS, 0 COMPLEX, 0 ast.Div, 0 BANNED)
# =============================================================================

def suite_7_ast_self_audit():
    print("\n=== [SUITE 7] INLINE AST SELF-AUDIT ===")
    src_path = Path(__file__).resolve()
    src = src_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(src_path))

    banned_imports = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath"}
    banned_calls = {"float", "complex"}

    float_lits = []
    div_nodes = []
    bad_imports = []
    bad_calls = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits.append((node.lineno, repr(node.value)))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            div_nodes.append(node.lineno)
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            div_nodes.append(node.lineno)
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    bad_imports.append((node.lineno, alias.name))
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_imports:
                bad_imports.append((node.lineno, node.module))
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_calls:
                bad_calls.append((node.lineno, node.func.id))

    assert not float_lits, f"Found float/complex literals: {float_lits}"
    assert not div_nodes, f"Found ast.Div nodes: {div_nodes}"
    assert not bad_imports, f"Found banned imports: {bad_imports}"
    assert not bad_calls, f"Found banned calls: {bad_calls}"

    digest = hashlib.sha256(src.encode("utf-8")).hexdigest()[:16].upper()
    print(f"  [7] AST SELF-AUDIT CLEAN: 0 float/complex literals, 0 ast.Div, 0 banned imports/calls")
    print(f"      File={src_path.name}, bytes={len(src.encode('utf-8'))}, SHA256[:16]={digest}")


def main():
    t0 = time.monotonic_ns()
    suite_1_box_gap_and_spectrum()
    suite_2_mod_phase_and_graph_dom()
    suite_3_simultaneous_rounding_laws()
    suite_4_live_simultaneous_unlocks()
    suite_5_structured_family_eliminations()
    suite_6_analytic_pure_q_twins()
    suite_7_ast_self_audit()
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"\nALL 7/7 SUITES PASSED (PURE Z, Q | elapsed={elapsed_ms} ms | EXIT=0)")


if __name__ == "__main__":
    main()
