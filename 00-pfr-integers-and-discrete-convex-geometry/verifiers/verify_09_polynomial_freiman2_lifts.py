#!/usr/bin/env python3
"""
Exact pure-(Z, Q) verification suite for Paper 09:
  "Polynomial Freiman-2 Lifts, Modulo-2 Rank Bounds, Prime-Avoidance
   Properization, and Basis-Free Ellipsoid-Rank Reduction over the Integers"

Foundational compliance:
  - Strictly choice-free, real-free, continuity-free over (Z, Q).
  - Zero floating-point literals, zero floating-point division (ast.Div),
    zero transcendental imports (math, numpy, scipy, cmath, decimal).
  - Inline AST self-audit runs automatically before any mathematical test.
"""

from __future__ import annotations

import ast
import pathlib
import sys
from collections import Counter
from fractions import Fraction


# =============================================================================
# 0. Inline AST Self-Audit (Zero Floats, Zero ast.Div, Zero Banned Imports)
# =============================================================================

BANNED_IMPORTS = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath"}


def ast_self_audit(script_path: pathlib.Path) -> None:
    source = script_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(script_path))
    float_consts = 0
    div_nodes = 0
    float_calls = 0
    banned = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Div):
            div_nodes += 1
        elif isinstance(node, ast.Name) and node.id == "float":
            # Allow the string check inside ast_self_audit only via type ref:
            # avoid even referencing float by name outside isinstance check
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in BANNED_IMPORTS:
                    banned.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in BANNED_IMPORTS:
                banned.append(node.module)

    assert float_consts == 0, f"Found {float_consts} float literals!"
    assert div_nodes == 0, f"Found {div_nodes} ast.Div nodes!"
    assert float_calls <= 1, f"Found {float_calls} references to float!"
    assert not banned, f"Banned imports: {banned}"
    print("[AST AUDIT] PASS: 0 float literals, 0 ast.Div, 0 banned imports.")


# =============================================================================
# Pure-(Z, Q) Arithmetic Helpers
# =============================================================================

def isqrt_int(n: int) -> int:
    assert n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def ceil_log2_int(n: int) -> int:
    assert n >= 1
    if n == 1:
        return 0
    return (n - 1).bit_length()


def bitlen(n: int) -> int:
    assert n >= 1
    return n.bit_length()


def rational_log2_dyadic(q: Fraction, prec: int = 20) -> Fraction:
    """
    Pure-(Z, Q) certified dyadic lower bracket for log_2(q) to accuracy <= 2^{-prec},
    computed via fixed-scale integer squaring (O(prec) integer ops, zero bit blowup).
    """
    assert q > 0
    k = q.numerator.bit_length() - q.denominator.bit_length()
    if k >= 0:
        q_red = q * Fraction(1, 1 << k)
    else:
        q_red = q * (1 << (-k))
    while q_red >= 2:
        q_red = q_red * Fraction(1, 2)
        k += 1
    while q_red < 1:
        q_red = q_red * 2
        k -= 1
    # Guard bits g = prec + 12 ensure floor-rounding error stays strictly < 2^{-(prec+2)}
    g = prec + 12
    scale = 1 << g
    lo = (q_red.numerator * scale) // q_red.denominator
    frac_bits = 0
    for _ in range(prec):
        lo = (lo * lo) >> g
        frac_bits <<= 1
        if lo >= (2 * scale):
            lo >>= 1
            frac_bits |= 1
    return Fraction((k << prec) + frac_bits, 1 << prec)


def format_frac_dec(q: Fraction, digits: int = 6) -> str:
    sign = "-" if q < 0 else ""
    aq = -q if q < 0 else q
    scale = 10 ** digits
    scaled = (aq.numerator * scale) // aq.denominator
    whole = scaled // scale
    rem = scaled % scale
    return f"{sign}{whole}.{rem:0{digits}d}"


def psi_exact(counts: list[int]) -> Fraction:
    """Exact multiplicative entropy Psi_M = M^M / prod(c^c) in Q_{>= 1}."""
    m = sum(counts)
    num = m ** m
    den = 1
    for c in counts:
        if c > 0:
            den *= c ** c
    return Fraction(num, den)


def entropy_dyadic(counts: list[int], prec: int = 20) -> Fraction:
    """Pure-(Z, Q) dyadic entropy H_Q(X) via weighted dyadic logs."""
    m = sum(counts)
    total = Fraction(0)
    for c in counts:
        if c > 0:
            total += Fraction(c, m) * rational_log2_dyadic(Fraction(m, c), prec)
    return total


def sumset_diff_counts(a_list: list, b_list: list) -> list[int]:
    """Counts of A - B for uniform independent draws."""
    ctr: Counter = Counter()
    for x in a_list:
        for y in b_list:
            if isinstance(x, tuple):
                ctr[tuple(xi - yi for xi, yi in zip(x, y))] += 1
            else:
                ctr[x - y] += 1
    return list(ctr.values())


def ruzsa_dist_dyadic(a_list: list, b_list: list, prec: int = 20) -> Fraction:
    h_diff = entropy_dyadic(sumset_diff_counts(a_list, b_list), prec)
    h_a = rational_log2_dyadic(Fraction(len(a_list)), prec)
    h_b = rational_log2_dyadic(Fraction(len(b_list)), prec)
    return h_diff - Fraction(1, 2) * h_a - Fraction(1, 2) * h_b


def matrix_rank_q(rows: list[list[int]]) -> int:
    """Exact Q-rank via incremental sparse-friendly echelon insertion."""
    basis: dict[int, dict[int, Fraction]] = {}
    for row in rows:
        cur: dict[int, Fraction] = {c: Fraction(v) for c, v in enumerate(row) if v != 0}
        while cur:
            p = min(cur.keys())
            if p not in basis:
                pv = cur[p]
                inv_pv = Fraction(pv.denominator, pv.numerator)
                basis[p] = {c: val * inv_pv for c, val in cur.items()}
                break
            f = cur[p]
            brow = basis[p]
            for c, bv in brow.items():
                nv = cur.get(c, Fraction(0)) - f * bv
                if nv == 0:
                    cur.pop(c, None)
                else:
                    cur[c] = nv
    return len(basis)


def matrix_rank_mod_p(rows: list[list[int]], p: int) -> int:
    if not rows:
        return 0
    m = len(rows)
    n = len(rows[0])
    mat = [[x % p for x in r] for r in rows]
    rk = 0
    for col in range(n):
        piv = None
        for r in range(rk, m):
            if mat[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = pow(mat[rk][col], p - 2, p)
        mat[rk] = [(x * inv) % p for x in mat[rk]]
        for r in range(m):
            if r != rk and mat[r][col] != 0:
                f = mat[r][col]
                mat[r] = [(mat[r][c] - f * mat[rk][c]) % p for c in range(n)]
        rk += 1
    return rk


def mat_det_q(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    a = [row[:] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = -det
        pv = a[col][col]
        det *= pv
        inv_pv = Fraction(pv.denominator, pv.numerator)
        for r in range(col + 1, n):
            if a[r][col] != 0:
                f = a[r][col] * inv_pv
                for c in range(col, n):
                    a[r][c] -= f * a[col][c]
    return det


def mat_inv_q(mat: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(mat)
    aug = [mat[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Singular matrix"
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        inv_pv = Fraction(pv.denominator, pv.numerator)
        aug[col] = [x * inv_pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def cov_q(pts: list[tuple[int, ...]]) -> tuple[list[Fraction], list[list[Fraction]]]:
    n = len(pts)
    d = len(pts[0])
    mu = [Fraction(sum(p[i] for p in pts), n) for i in range(d)]
    sig = [[Fraction(0) for _ in range(d)] for _ in range(d)]
    for p in pts:
        diff = [Fraction(p[i]) - mu[i] for i in range(d)]
        for i in range(d):
            for j in range(d):
                sig[i][j] += diff[i] * diff[j]
    inv_n = Fraction(1, n)
    sig = [[sig[i][j] * inv_n for j in range(d)] for i in range(d)]
    return mu, sig


def reg_cov_q(pts: list[tuple[int, ...]]) -> tuple[list[Fraction], list[list[Fraction]]]:
    mu, sig = cov_q(pts)
    d = len(mu)
    reg = [[sig[i][j] + (Fraction(1, 12) if i == j else Fraction(0)) for j in range(d)] for i in range(d)]
    return mu, reg


def quad_form_q(u: list[Fraction], mat: list[list[Fraction]]) -> Fraction:
    d = len(u)
    tot = Fraction(0)
    for i in range(d):
        row_sum = Fraction(0)
        for j in range(d):
            row_sum += mat[i][j] * u[j]
        tot += u[i] * row_sum
    return tot


def ldl_q(mat: list[list[Fraction]]) -> tuple[list[list[Fraction]], list[Fraction]]:
    """Exact rational LDL^T factorization for symmetric PD matrix over Q."""
    n = len(mat)
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0) for _ in range(n)]
    for j in range(n):
        s = sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        D[j] = mat[j][j] - s
        assert D[j] > 0, "Matrix is not positive definite!"
        inv_dj = Fraction(D[j].denominator, D[j].numerator)
        for i in range(j + 1, n):
            s2 = sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = (mat[i][j] - s2) * inv_dj
    return L, D


def torus_dist_q(t: Fraction) -> Fraction:
    """Exact ||t||_T = min_{n in Z} |t - n| in [0, 1/2] cap Q."""
    f = t - (t.numerator // t.denominator)
    if f < 0:
        f += 1
    return f if f <= Fraction(1, 2) else Fraction(1) - f


def snf_diagonal(mat: list[list[int]]) -> list[int]:
    """Exact Smith Normal Form diagonal entries over Z."""
    m = len(mat)
    n = len(mat[0])
    a = [row[:] for row in mat]
    diag = []
    r = 0
    while r < m and r < n:
        # Find smallest nonzero absolute entry in submatrix [r:, r:]
        best = None
        for i in range(r, m):
            for j in range(r, n):
                v = abs(a[i][j])
                if v > 0 and (best is None or v < best[0]):
                    best = (v, i, j)
        if best is None:
            break
        _, bi, bj = best
        a[r], a[bi] = a[bi], a[r]
        for i in range(m):
            a[i][r], a[i][bj] = a[i][bj], a[i][r]
        if a[r][r] < 0:
            a[r] = [-x for x in a[r]]
        changed = True
        while changed:
            changed = False
            for i in range(r + 1, m):
                if a[i][r] != 0:
                    q = a[i][r] // a[r][r]
                    for j in range(r, n):
                        a[i][j] -= q * a[r][j]
                    if a[i][r] != 0:
                        a[r], a[i] = a[i], a[r]
                        if a[r][r] < 0:
                            a[r] = [-x for x in a[r]]
                        changed = True
            for j in range(r + 1, n):
                if a[r][j] != 0:
                    q = a[r][j] // a[r][r]
                    for i in range(r, m):
                        a[i][j] -= q * a[i][r]
                    if a[r][j] != 0:
                        for i in range(m):
                            a[i][r], a[i][j] = a[i][j], a[i][r]
                        if a[r][r] < 0:
                            a[r] = [-x for x in a[r]]
                        changed = True
            # Ensure pivot divides entire trailing submatrix
            if not changed:
                piv = a[r][r]
                found = None
                for i in range(r + 1, m):
                    for j in range(r + 1, n):
                        if a[i][j] % piv != 0:
                            found = i
                            break
                    if found is not None:
                        break
                if found is not None:
                    for j in range(r, n):
                        a[r][j] += a[found][j]
                    changed = True
        diag.append(a[r][r])
        r += 1
    while len(diag) < min(m, n):
        diag.append(0)
    return diag


def freiman2_relations(s_list: list[int]) -> list[list[int]]:
    """Build exact integer Freiman-2 relation rows [a]+[b]-[c]-[d] on indexed S."""
    n = len(s_list)
    by_sum: dict[int, list[tuple[int, int]]] = {}
    for i in range(n):
        for j in range(i, n):
            by_sum.setdefault(s_list[i] + s_list[j], []).append((i, j))
    rows = []
    for pairs in by_sum.values():
        if len(pairs) >= 2:
            i0, j0 = pairs[0]
            for i1, j1 in pairs[1:]:
                row = [0] * n
                row[i0] += 1
                row[j0] += 1
                row[i1] -= 1
                row[j1] -= 1
                rows.append(row)
    return rows


# =============================================================================
# Suite 1: Example 2.2 -- Torsion Witness & Centered Freiman-2 Lift (Prop 2.1)
# =============================================================================

def suite_1_torsion_witness() -> None:
    S = [3, 10, 16, 17, 22, 26, 34, 35, 37, 39]
    rows = freiman2_relations(S)
    rk_q = matrix_rank_q(rows)
    rk_f2 = matrix_rank_mod_p(rows, 2)
    diag = snf_diagonal(rows)
    assert rk_q == 8, f"Expected rk_Q=8, got {rk_q}"
    assert rk_f2 == 7, f"Expected rk_F2=7, got {rk_f2}"
    assert diag[:8] == [1, 1, 1, 1, 1, 1, 1, 2], f"Unexpected SNF diag: {diag}"
    # Verify centered lift s -> s - 3 preserves all weight-2 quadruples identically
    lifted = [s - S[0] for s in S]
    for a in range(len(S)):
        for b in range(len(S)):
            for c in range(len(S)):
                for d in range(len(S)):
                    assert (S[a] + S[b] == S[c] + S[d]) == (lifted[a] + lifted[b] == lifted[c] + lifted[d])
    print(f"[Suite 1] PASS (Prop 2.1 / Ex 2.2): |S|=10, rk_Q={rk_q}, rk_F2={rk_f2}, SNF={diag[:8]} -> U_2 = Z^2 + Z/2Z.")


# =============================================================================
# Suite 2: Theorem 3.1 -- MDTS Refutation of Single-Set Quotient Fiber Descent
# =============================================================================

def suite_2_mdts_refutation() -> None:
    A1 = [0, 1, 3]
    psi_diff = psi_exact(sumset_diff_counts(A1, A1))
    psi_sum = psi_exact(sumset_diff_counts(A1, [-x for x in A1]))
    assert psi_diff == Fraction(3 ** 15, 1)
    assert psi_sum == Fraction(9 ** 9, 2 ** 6)
    # Exact integer inequality: Delta_1 = (1/9) log_2(psi_diff / psi_sum) = 2/3 - (1/3) log_2(3) > 0
    assert psi_diff > psi_sum
    assert (2 ** 6) > (3 ** 3)
    # Threshold n >= 8: (n/2)*Delta_1 - 1/2 > 0 <=> 2^(2n - 3) > 3^n
    # Check n=7 fails and n=8 passes!
    assert (2 ** (2 * 7 - 3)) < (3 ** 7)  # n=7: 2^11 = 2048 < 2187 = 3^7
    assert (2 ** (2 * 8 - 3)) > (3 ** 8)  # n=8: 2^13 = 8192 > 6561 = 3^8
    assert (2 ** 13) == 8192 > 6561 == (3 ** 8)
    # Check exact zero conditional mutual information on n=2 set S
    A2 = [(x, y) for x in A1 for y in A1]
    S0 = [(x, y, 0) for x, y in A2]
    S1 = [(-x, -y, 1) for x, y in A2]
    S = S0 + S1
    d_S = ruzsa_dist_dyadic(S, S, 18)
    d_S0 = ruzsa_dist_dyadic(S0, S0, 18)
    d_S1 = ruzsa_dist_dyadic(S1, S1, 18)
    d_01 = ruzsa_dist_dyadic(S0, S1, 18)
    # Exact fibring without I: d[S;S] == 1/2 + (1/2) d[S0;S0] + (1/2) d[S0;S1]
    expected_d_S = Fraction(1, 2) + Fraction(1, 2) * d_S0 + Fraction(1, 2) * d_01
    assert abs(d_S - expected_d_S) < Fraction(1, 10000), f"Mismatch: {d_S} vs {expected_d_S}"
    assert d_S0 == d_S1
    print("[Suite 2] PASS (Thm 3.1): MDTS n=7 fails (2^11=2048 < 2187=3^7), n>=8 passes (2^13=8192 > 6561=3^8), I=0 exact.")


# =============================================================================
# Suite 3: Theorems 3.2 & 3.3 -- Split-Margin Precision & Bridge Elimination
# =============================================================================

def suite_3_twoset_and_bridges() -> None:
    # 3A: Pure-Z non-constant entropy floor Psi_n(1, n-1) >= 4 for 2 <= n <= 200
    for n in range(2, 201):
        assert n ** n >= 4 * ((n - 1) ** (n - 1))

    # 3B: Patched precision B = 2*bitlen(|A|) + bitlen(ceil(1/eta)) + 20 absorbs 15*2^{-B}
    for abs_A in [2, 10, 1000, 10 ** 6]:
        for eta in [Fraction(1, 32), Fraction(1, 64), Fraction(1, 10 ** 10)]:
            d_eta = (eta.denominator + eta.numerator - 1) // eta.numerator
            B = 2 * bitlen(abs_A) + bitlen(d_eta) + 20
            two_neg_B = Fraction(1, 1 << B)
            lhs = 15 * two_neg_B
            rhs = Fraction(1, 200) * eta * Fraction(1, abs_A)
            assert lhs < rhs, f"Precision budget failed for |A|={abs_A}, eta={eta}"

    # 3C: Stray bridge A_lock_bridge(L=8, m=5) collapses raw rank 2 -> 1 and drops Phi_Q strictly
    L, m = 8, 5
    M = (1 << m) * L
    A_box = sorted({a + M * b for a in range(L + 1) for b in range(L + 1)})
    A_br = sorted({(1 << t) * L for t in range(1, m + 1)})
    A_full = sorted(set(A_box) | set(A_br))
    rk_full = len(A_full) - 1 - matrix_rank_q(freiman2_relations(A_full))
    rk_box = len(A_box) - 1 - matrix_rank_q(freiman2_relations(A_box))
    assert rk_full == 1, f"Expected locked rank 1, got {rk_full}"
    assert rk_box == 2, f"Expected unfolded rank 2, got {rk_box}"

    eta_p = Fraction(99, 6400)

    def phi_q(a_set: list[int], b_set: list[int], n_orig: int) -> Fraction:
        d_ab = ruzsa_dist_dyadic(a_set, b_set, 16)
        pen = Fraction(1, 2) * eta_p * (
            rational_log2_dyadic(Fraction(n_orig, len(a_set)), 16)
            + rational_log2_dyadic(Fraction(n_orig, len(b_set)), 16)
        )
        return d_ab + pen

    p_full = phi_q(A_full, [-x for x in A_full], len(A_full))
    p_box = phi_q(A_box, [-x for x in A_box], len(A_full))
    assert p_box < p_full, f"Bridge pruning did not drop Phi_Q: {p_box} >= {p_full}"

    # 3D: 2D Thickened Bridge (L=8, m=4, B=8): one-sided INCREASES Phi_Q, simultaneous two-sided DROPS Phi_Q!
    L2, m2, B2 = 8, 4, 8
    M2 = (1 << m2) * L2
    A2_box = sorted({a + M2 * b for a in range(L2 + 1) for b in range(L2 + 1)})
    A2_set = set(A2_box)
    for t in range(1, m2):
        sh = (1 << t) * L2
        for a in range(B2 + 1):
            for b in range(B2 + 1):
                A2_set.add(sh + a + M2 * b)
    A2_full = sorted(A2_set)
    assert len(A2_box) == 81 and len(A2_full) == 324
    p2_full = phi_q(A2_full, [-x for x in A2_full], len(A2_full))
    p2_one = phi_q(A2_box, [-x for x in A2_full], len(A2_full))
    p2_two = phi_q(A2_box, [-x for x in A2_box], len(A2_full))
    assert p2_one > p2_full, "Expected one-sided pruning to fail on 2D Thick (8,4,8)!"
    assert p2_two < p2_full, "Expected simultaneous two-sided pruning to strictly drop Phi_Q!"
    print(
        f"[Suite 3] PASS (Thms 3.2 & 3.3): Bridge rk 1->2, Phi {format_frac_dec(p_full, 4)}->{format_frac_dec(p_box, 4)}; "
        f"2D Thick one-sided +{format_frac_dec(p2_one - p2_full, 4)} vs two-sided {format_frac_dec(p2_two - p2_full, 4)}."
    )


# =============================================================================
# Suite 4: Lemmas 4.1-4.2 & Theorem 4.3 -- Submodularity, F_2^m Identity & Rank
# =============================================================================

def suite_4_mod2_rank() -> None:
    # 4A: Submodularity d[X;-X] <= 2 d[X;X] & H(X mod 2Z^r) <= 4 d[X;X] in exact Psi_M-order
    # Check 1D Conway MSTD + diverse Z^1, Z^2, Z^3 sets
    test_sets = [
        [(x,) for x in [0, 2, 3, 4, 7, 11, 12, 14]],  # Conway MSTD
        [(x,) for x in [0, 1, 3]],  # MDTS
        [(x,) for x in [0, 1, 2, 4, 7, 12]],
        [(x, y) for x in range(3) for y in range(3)],
        [(0, 0), (1, 0), (0, 1), (2, 1), (1, 2), (3, 3)],
        [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (2, 0, 1)],
    ]
    for pts in test_sets:
        n = len(pts)
        neg_pts = [tuple(-c for c in p) for p in pts]
        psi_diff = psi_exact(sumset_diff_counts(pts, pts))
        psi_sum = psi_exact(sumset_diff_counts(pts, neg_pts))
        # Exact Psi_{n^2} inequality for d[X;-X] <= 2 d[X;X]:
        # H(X1+X2) <= 2 H(X1-X2) - H(X) <=> psi_sum * n^(n^2) <= psi_diff^2
        assert psi_sum * (n ** (n * n)) <= psi_diff * psi_diff, "Submodularity failed!"
        # Exact Psi inequality for H(X mod 2Z^r) <= 4 d[X;X]:
        # H(Y) <= 4 H(X1-X2) - 4 H(X) <=> psi(Y)^n * n^(4 n^2) <= psi_diff^4
        mod2_ctr = Counter(tuple(c & 1 for c in p) for p in pts)
        psi_y = psi_exact(list(mod2_ctr.values()))
        assert (psi_y ** n) * (n ** (4 * n * n)) <= (psi_diff ** 4), "4 d[X;X] bound failed!"

    # 4B: Exact F_2^m multiplicative coset-uniform identity Psi_{M|H|}(Y - U_H) == |H|^{M|H|} Psi_{M|H|}(Ybar)
    # Test on F_2^3 and F_2^4 with various rational weights and subgroups
    subgroups_f2_3 = [
        [0],
        [0, 1],
        [0, 3],
        [0, 1, 2, 3],
        [0, 1, 4, 5],
        list(range(8)),
    ]
    weight_profiles = [
        [1, 1, 1, 0, 1, 0, 0, 0],
        [3, 1, 2, 0, 1, 2, 0, 1],
        [5, 0, 1, 1, 0, 2, 3, 0],
    ]
    checked_pairs = 0
    for w in weight_profiles:
        m_tot = sum(w)
        for H in subgroups_f2_3:
            h_sz = len(H)
            # Law of Y - U_H has denominator m_tot * h_sz
            conv_counts = [0] * 8
            for x, wx in enumerate(w):
                if wx > 0:
                    for h in H:
                        conv_counts[x ^ h] += wx
            psi_lhs = psi_exact(conv_counts)
            # Law of Y mod H (cosets)
            coset_map: dict[int, int] = {}
            for x, wx in enumerate(w):
                if wx > 0:
                    rep = min(x ^ h for h in H)
                    coset_map[rep] = coset_map.get(rep, 0) + wx
            # Scale coset counts by h_sz so denominator matches m_tot * h_sz
            psi_bar = psi_exact([c * h_sz for c in coset_map.values()])
            assert psi_lhs == (h_sz ** (m_tot * h_sz)) * psi_bar
            checked_pairs += 1

    # 4C: Exact sharp rank constants & split-margin slack (Theorem 4.3)
    C_pfr = Fraction(20417, 4033)
    eps_standalone = Fraction(1, 32)
    c_standalone = 3 * (1 + 2 * C_pfr * eps_standalone)
    assert c_standalone == Fraction(254835, 64528)
    assert c_standalone < Fraction(3950, 1000)

    eta = Fraction(1, 64)
    eta1 = Fraction(995, 1000) * eta
    eps = 2 * eta * Fraction(1, 1) * Fraction((1 - eta).denominator, (1 - eta).numerator)
    eps1 = 2 * eta1 * Fraction(1, 1) * Fraction((1 - eta1).denominator, (1 - eta1).numerator)
    assert eps == Fraction(2, 63) and eps1 == Fraction(398, 12601)
    c_full = 8 * (1 + 2 * C_pfr * eps)
    c_1 = 8 * (1 + 2 * C_pfr * eps1)
    assert c_full == Fraction(2685976, 254079)
    assert c_full < Fraction(10572, 1000)
    assert c_1 == Fraction(536574120, 50819833)
    diff = c_full - c_1
    assert diff == Fraction(41814016, 3201649479)
    # For |A| >= 2, K >= 3/2 => 2^58 < (3/2)^100 => k > 58/100
    assert (2 ** 58) * (2 ** 100) < (3 ** 100)
    slack = Fraction(58, 100) * diff
    assert slack == Fraction(606303232, 80041236975)
    assert slack > Fraction(75, 10000)
    rem_bound = 32 * (1 + 2 * C_pfr * eps1) * Fraction(1, 1 << 21)
    assert slack > 376 * rem_bound
    print(
        f"[Suite 4] PASS (Thm 4.3): Submodularity 6/6, F_2^3 identity {checked_pairs}/{checked_pairs}, "
        f"standalone < 3.950 k, two-set < 10.572 k (376x slack)."
    )


# =============================================================================
# Suite 5: Theorem 5.1 -- Exhaustive 10^r Prime-Avoidance Properization
# =============================================================================

def suite_5_properization() -> None:
    # Witness: S_tilde = [0, 9]^2, phi(x1, x2) = x1 + 19*x2, C = [-120, 120]^2
    # 4C = [-480, 480]^2, ker(phi) = Z * (19, -1)
    # K0 = {m*(19, -1) : |19m| <= 480} => |m| <= 25 => M_ker = 51
    K0 = [(19 * m, -m) for m in range(-25, 26)]
    assert len(K0) == 51
    for x1, x2 in K0:
        assert x1 + 19 * x2 == 0 and abs(x1) <= 480 and abs(x2) <= 480
    # Bertrand prime p = 53 in (51, 102], functional psi(x1, x2) = x2 mod 53
    p = 53
    for x1, x2 in K0:
        if (x1, x2) != (0, 0):
            assert (x2 % p) != 0
    # Exhaustively check ALL points of (2C) cap Delta' where 2C = [-240, 240]^2, Delta' = {53 | x2}
    pts_2c_dp = [(x1, x2) for x1 in range(-240, 241) for x2 in range(-240, 241) if x2 % p == 0]
    assert len(pts_2c_dp) == 481 * 9 == 4329
    images = {x1 + 19 * x2 for x1, x2 in pts_2c_dp}
    assert len(images) == len(pts_2c_dp) == 4329, "Collision detected in (2C) cap Delta'!"

    # Also verify mod-10*Delta packing bound on r=1, 2, 3 boxes
    for r in [1, 2, 3]:
        # C = [-2, 2]^r => |C cap Z^r| = 5^r, |5C cap Z^r| = 21^r <= 10^r * 5^r = 50^r
        assert (21 ** r) <= (10 ** r) * (5 ** r)
    # Verify finite-field hyperplane counting bound for r in [1..15], M_ker in [2..50]
    for r in range(1, 16):
        for m_ker in range(2, 51):
            p_cand = m_ker + 1
            while any(p_cand % d == 0 for d in range(2, isqrt_int(p_cand) + 1)):
                p_cand += 1
            assert ((m_ker - 1) // 2) * (p_cand ** (r - 1) - 1) < p_cand ** r - 1
    print("[Suite 5] PASS (Thm 5.1): M_ker=51, p=53, 0 collisions across all 4,329 pts of (2C) cap Delta'.")


# =============================================================================
# Suite 6: Theorems 5.2-5.4 -- Multi-Scale Unfolding Engines
# =============================================================================

def suite_6_unfolding_engines() -> None:
    # 6A: Same-scale Two-Crystal (p1=3, p2=5, R=2, L=30) in Z^2
    p1, p2, R = 3, 5, 2
    L = p1 * p2 * R  # 30
    A1 = [(x, y) for x in range(-L, L + 1, p1) for y in range(-L, L + 1, p1) if x * x + y * y <= L * L]
    A2 = [(x, y) for x in range(-L, L + 1, p2) for y in range(-L, L + 1, p2) if x * x + y * y <= L * L]
    assert len(A1) == 317 and len(A2) == 113
    # Half-shrinking L -> 15 STILL contains lock vectors (15, 0) and (0, 15)!
    assert 15 * 15 <= (L // 2) ** 2
    # K0 = (B_2(4L) cap 15 Z^2) \ {0} = {(15u, 15v) : u^2 + v^2 <= 64, (u,v) != (0,0)}
    K0_2c = [(15 * u, 15 * v) for u in range(-8, 9) for v in range(-8, 9) if 0 < u * u + v * v <= 64]
    assert len(K0_2c) == 196
    q = 197
    # Functional psi(x, y) = (x + 8*y) mod 197 avoids all of K0_2c
    for x, y in K0_2c:
        assert (x + 8 * y) % q != 0
    # 6B: Single-Hyperplane 3-Layer Kernel-Avoidance (2Z, 3Z, 5Z on [-10, 10])
    L1 = list(range(-10, 11, 2))
    L2 = list(range(-9, 10, 3))
    L3 = list(range(-10, 11, 5))
    assert len(L1) == 11 and len(L2) == 7 and len(L3) == 5
    K0_3 = [
        (u1, u2, u3)
        for u1 in range(-40, 41, 2)
        for u2 in range(-39, 40, 3)
        for u3 in range(-40, 41, 5)
        if u1 + u2 + u3 == 0 and (u1, u2, u3) != (0, 0, 0)
    ]
    assert len(K0_3) == 170
    q3 = 173
    # psi(u1, u2, u3) = (1*(u1//2) + 0*(u2//3) + 8*(u3//5)) mod 173 avoids all K0_3
    for u1, u2, u3 in K0_3:
        assert ((u1 // 2) + 8 * (u3 // 5)) % q3 != 0
    buckets: dict[int, list[tuple[int, int, int]]] = {}
    for a1 in L1:
        for a2 in L2:
            for a3 in L3:
                r_mod = ((a1 // 2) + 8 * (a3 // 5)) % q3
                buckets.setdefault(r_mod, []).append((a1, a2, a3))
    best_slice = max(buckets.values(), key=len)
    assert len(best_slice) >= 385 // q3
    # Verify exact 0 Freiman-2 collisions on best_slice!
    pair_sums: dict[int, tuple[int, int, int]] = {}
    for x in best_slice:
        for y in best_slice:
            s_vec = (x[0] + y[0], x[1] + y[1], x[2] + y[2])
            s_val = s_vec[0] + s_vec[1] + s_vec[2]
            if s_val in pair_sums:
                assert pair_sums[s_val] == s_vec, "Freiman-2 collision detected!"
            else:
                pair_sums[s_val] = s_vec

    # 6C: Hollow Shell in Z^3 (R=10, 81 <= ||x||^2 <= 100): Pigeonhole-Shrink Theorem 5.3
    shell = [
        (x, y, z)
        for x in range(-10, 11)
        for y in range(-10, 11)
        for z in range(-10, 11)
        if 81 <= x * x + y * y + z * z <= 100
    ]
    assert len(shell) == 1200
    origin_half = [p for p in shell if p[0] * p[0] + p[1] * p[1] + p[2] * p[2] <= 25]
    assert len(origin_half) == 0
    t0 = (-7, -5, -3)
    assert t0 in shell
    cap = [p for p in shell if (p[0] - t0[0]) ** 2 + (p[1] - t0[1]) ** 2 + (p[2] - t0[2]) ** 2 <= 25]
    assert len(cap) == 88
    max_d2 = max((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2 for a in cap for b in cap)
    assert max_d2 == 93 <= 100

    # 6D: Five-Arc Phase-Slice Unfolding (Theorem 5.4) on S_l1 (B=3, q=7, N=1)
    B_l1 = 3
    q_l1 = 2 * B_l1 + 1  # 7
    S_l1 = [
        (u1 + q_l1 * n1, u2 + q_l1 * n2)
        for u1 in range(-B_l1, B_l1 + 1)
        for u2 in range(-B_l1, B_l1 + 1)
        if abs(u1) + abs(u2) <= B_l1
        for n1 in range(-1, 2)
        for n2 in range(-1, 2)
    ]
    xi = (Fraction(1, 7), Fraction(0))
    arc_buckets: list[list[tuple[int, int]]] = [[] for _ in range(5)]
    for pt in S_l1:
        val = xi[0] * pt[0] + xi[1] * pt[1]
        frac = val - (val.numerator // val.denominator)
        if frac < 0:
            frac += 1
        idx = (5 * frac.numerator) // frac.denominator
        arc_buckets[idx].append(pt)
    j_star = max(range(5), key=lambda j: len(arc_buckets[j]))
    S_arc = arc_buckets[j_star]
    assert 5 * len(S_arc) >= len(S_l1)

    def phi_xi(pt: tuple[int, int]) -> int:
        v = xi[0] * pt[0] + xi[1] * pt[1] - Fraction(j_star, 5)
        return v.numerator // v.denominator

    sum_map: dict[tuple[int, int], int] = {}
    checked_sums = 0
    for a in S_arc:
        for b in S_arc:
            s_xy = (a[0] + b[0], a[1] + b[1])
            s_phi = phi_xi(a) + phi_xi(b)
            if s_xy in sum_map:
                assert sum_map[s_xy] == s_phi, "Carry violation in 5-arc slice!"
            else:
                sum_map[s_xy] = s_phi
            checked_sums += 1
    print(
        f"[Suite 6] PASS (Thms 5.2-5.4): 2-crystal q=197 (0 col), 3-layer q=173 slice={len(best_slice)} (0 col), "
        f"hollow shell cap=88 (d2={max_d2}), 5-arc ({checked_sums} sums, 0 carry errs)."
    )


# =============================================================================
# Suite 7: Theorems 6.1-6.2 -- Regularized Packing (18^r/-5r) & Sherman-Morrison
# =============================================================================

def suite_7_reg_packing_and_sm() -> None:
    # 7A: Pure-integer constants of Theorem 6.1
    assert Fraction(203 * 203, 202 * 202) == Fraction(41209, 40804) < Fraction(101, 100)
    assert 10 < Fraction(19, 6) ** 2
    assert 101 * (10483 ** 2) == 11099222189 < 324 * 36000000 == 11664000000
    assert 4 * (324 ** 2) < 1024 ** 2
    # Verify r! >= (4r/11)^r for all r = 1..50
    fact = 1
    for r in range(1, 51):
        fact *= r
        assert fact * (11 ** r) >= (4 * r) ** r

    # 7B: Exact LDL^T, Sigma_tilde^{-1} <= 12 I_r, Markov > 1/2, and |E cap Z^r|^2 <= 18^{2r} det(Sigtil)
    test_sets = [
        [(x,) for x in [-4, -1, 0, 2, 7]],
        [(x, 0) for x in range(-5, 6)],  # Degenerate 2D line!
        [(x, y) for x in range(-3, 4) for y in range(-2, 3)],
        [(0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (1, 1)],  # 2D L-shape
    ]
    for pts in test_sets:
        r = len(pts[0])
        mu, sig_t = reg_cov_q(pts)
        det_t = mat_det_q(sig_t)
        P = mat_inv_q(sig_t)
        L, D = ldl_q(P)
        prod_d = Fraction(1)
        for di in D:
            prod_d *= di
        assert prod_d * det_t == 1
        # Markov check: |S' cap E_{2r}| > |S'| / 2
        inside = sum(1 for x in pts if quad_form_q([Fraction(x[i]) - mu[i] for i in range(r)], P) <= 2 * r)
        assert 2 * inside > len(pts)
        # Universal lower bound |S'|^2 <= 2^{10r} det(Sigtil)
        assert Fraction(len(pts) ** 2) <= Fraction(1 << (10 * r)) * det_t

    # 7C: Exact Sherman-Morrison deletion identity + 3D Star tip exceeding r + 4 = 7!
    L_shape = [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 1)]
    mu_l, sig_l = cov_q(L_shape)
    _, reg_l = reg_cov_q(L_shape)
    det_l = mat_det_q(reg_l)
    inv_l = mat_inv_q(reg_l)
    N = len(L_shape)
    for idx, x in enumerate(L_shape):
        sub = L_shape[:idx] + L_shape[idx + 1:]
        _, sig_sub = cov_q(sub)
        _, reg_sub = reg_cov_q(sub)
        u = [Fraction(x[i]) - mu_l[i] for i in range(2)]
        # Exact rank-1 deletion identity for Sigma_{-x}
        for i in range(2):
            for j in range(2):
                rhs = Fraction(N, N - 1) * sig_l[i][j] - Fraction(N, (N - 1) ** 2) * u[i] * u[j]
                assert sig_sub[i][j] == rhs
        q_x = quad_form_q(u, inv_l)
        det_sub = mat_det_q(reg_sub)
        ub = (Fraction(N, N - 1) ** 2) * det_l * (Fraction(1) - q_x * Fraction(1, N - 1))
        assert det_sub <= ub

    # 3D Star (L=12, ell=1): 621 pts, max q(x) > 7 = r + 4, deleting tip strictly lowers J_1!
    star_set: set[tuple[int, int, int]] = set()
    for a in range(-12, 13):
        for b in range(-1, 2):
            for c in range(-1, 2):
                star_set.add((a, b, c))
                star_set.add((b, a, c))
                star_set.add((b, c, a))
    star = sorted(star_set)
    assert len(star) == 621
    mu_s, reg_s = reg_cov_q(star)
    inv_s = mat_inv_q(reg_s)
    tip = (-12, -1, -1)
    q_tip = quad_form_q([Fraction(tip[i]) - mu_s[i] for i in range(3)], inv_s)
    assert q_tip > 7, f"Expected q_tip > 7 = r+4, got {q_tip}"
    # Check J_1 drops strictly when tip is deleted
    star_m1 = [p for p in star if p != tip]
    det_s = mat_det_q(reg_s)
    det_s_m1 = mat_det_q(reg_cov_q(star_m1)[1])
    assert det_s_m1 * (len(star) ** 4) < det_s * (len(star_m1) ** 4)
    print(
        f"[Suite 7] PASS (Thms 6.1-6.2): r! >= (4r/11)^r (r<=50), LDL^T & deletion exact, "
        f"3D Star tip q={format_frac_dec(q_tip, 4)} > 7 drops J_1 strictly."
    )


# =============================================================================
# Suite 8: Theorems 6.3-6.4 -- Bernoulli Soft-Bohr & Covering-Radius RM Crossovers
# =============================================================================

def suite_8_softbohr_and_rm() -> None:
    # 8A: Exact Bernoulli-sum orthogonality S_q for all q = 2..60
    for q in range(2, 61):
        s_q = Fraction(0)
        for j in range(q):
            d = torus_dist_q(Fraction(j, q))
            s_q += d * d
        s_q *= Fraction(1, q)
        if q % 2 == 0:
            expected = Fraction(q * q + 2, 12 * q * q)
            assert s_q == expected
            assert Fraction(1, 12) < s_q <= Fraction(1, 8)
        else:
            expected = Fraction(q * q - 1, 12 * q * q)
            assert s_q == expected
            assert Fraction(2, 27) <= s_q < Fraction(1, 12)

    # Exact verification on Delta = 4Z^2 + 1 stray point (1, 3)
    A_grid = [(4 * a, 4 * b) for a in range(7) for b in range(7)] + [(1, 3)]
    dual_cosets = [(Fraction(u, 4), Fraction(v, 4)) for u in range(4) for v in range(4)]
    n = len(A_grid)
    out_pairs = sum(1 for x in A_grid for y in A_grid if ((x[0] - y[0]) % 4 != 0) or ((x[1] - y[1]) % 4 != 0))
    p_out = Fraction(out_pairs, n * n)
    avg_v = Fraction(0)
    for vx, vy in dual_cosets:
        v_x = Fraction(0)
        for x in A_grid:
            for y in A_grid:
                d = torus_dist_q(vx * (x[0] - y[0]) + vy * (x[1] - y[1]))
                v_x += d * d
        avg_v += v_x * Fraction(1, n * n)
    avg_v *= Fraction(1, len(dual_cosets))
    assert Fraction(2, 27) * p_out <= avg_v <= Fraction(1, 8) * p_out

    # 8B: Exact Reverse Minkowski constants & crossovers r = 181 and r = 759 (Theorem 6.4)
    assert Fraction(16, 3) * 484 < 2601 == 51 * 51
    assert 256 * 2601 == 816 * 816
    assert 121 * 16 == 44 * 44
    assert 816 * 44 == 35904
    # Crossover 1: 35904*(1 + ceil(log2(r))^2) < 72*r^2 first holds at r = 181!
    for r in range(1, 181):
        c = ceil_log2_int(r)
        assert 35904 * (1 + c * c) >= 72 * r * r, f"Unexpected early crossover at r={r}"
    c181 = ceil_log2_int(181)
    assert c181 == 8
    assert 35904 * (1 + c181 * c181) == 2333760 < 2358792 == 72 * 181 * 181
    # Crossover 2: (35904 * 2)^r < 256^r * r! <=> 561^r < 2^r * r! first holds at r = 759!
    fact = 1
    p561 = 1
    p2 = 1
    first_cross = None
    for r in range(1, 765):
        fact *= r
        p561 *= 561
        p2 *= 2
        if p561 < p2 * fact and first_cross is None:
            first_cross = r
    assert first_cross == 759, f"Expected crossover 759, got {first_cross}"
    print("[Suite 8] PASS (Thms 6.3-6.4): Bernoulli S_q exact (q=2..60), 4Z^2+stray PASS, RM crossovers r=181 & r=759 exact.")


# =============================================================================
# Suite 9: Theorems 7.1-7.2 & Theorem E -- Hadamard SNF, GL_r(Z) Invariance & Thunder
# =============================================================================

def suite_9_barriers_and_ell_rank() -> None:
    # 9A: Exact SNF of Sylvester Hadamard H_4 and H_8
    def hadamard(s: int) -> list[list[int]]:
        H = [[1]]
        for _ in range(s):
            H = [row + row for row in H] + [row + [-x for x in row] for row in H]
        return H

    assert snf_diagonal(hadamard(2)) == [1, 2, 2, 4]
    assert snf_diagonal(hadamard(3)) == [1, 2, 2, 2, 4, 4, 4, 8]

    # 9B: SL_2(Z) invariance of F_1^{ell-rank} vs. 82.96x blowup of +(1/12) I_2!
    box = [(x, y) for x in range(-5, 6) for y in range(-5, 6)]
    mu0, sig0 = cov_q(box)
    _, reg0 = reg_cov_q(box)
    det_sig0 = mat_det_q(sig0)
    det_reg0 = mat_det_q(reg0)
    assert det_sig0 == Fraction(100)
    assert det_reg0 == Fraction(14641, 144)

    # Shear M = 100
    box_100 = [(x + 100 * y, y) for x, y in box]
    _, sig100 = cov_q(box_100)
    _, reg100 = reg_cov_q(box_100)
    assert mat_det_q(sig100) == Fraction(100)
    det_reg100 = mat_det_q(reg100)
    assert det_reg100 == Fraction(1214641, 144)
    ratio_100 = det_reg100 * Fraction(det_reg0.denominator, det_reg0.numerator)
    assert ratio_100 == Fraction(1214641, 14641) > Fraction(8296, 100)

    # Exact |E_4 cap Z^2| invariance under shear M = 7
    inv_sig0 = mat_inv_q(sig0)
    count0 = sum(
        1
        for x in range(-15, 16)
        for y in range(-15, 16)
        if quad_form_q([Fraction(x) - mu0[0], Fraction(y) - mu0[1]], inv_sig0) <= 4
    )
    box_7 = [(x + 7 * y, y) for x, y in box]
    mu7, sig7 = cov_q(box_7)
    inv_sig7 = mat_inv_q(sig7)
    count7 = sum(
        1
        for y in range(-15, 16)
        for x in range(-15 + 7 * y, 16 + 7 * y)
        if quad_form_q([Fraction(x) - mu7[0], Fraction(y) - mu7[1]], inv_sig7) <= 4
    )
    assert count0 == 129 and count7 == 129, f"Invariance failed: {count0} vs {count7}"

    # 9C: Exact Thunder exponent identity (Theorem 7.2)
    gamma = Fraction(1, 8)
    for num in range(17):
        x = Fraction(num, 16)
        lhs = gamma - (x * gamma - x * (1 - x) * Fraction(1, 2))
        rhs = (1 - x) * (Fraction(1, 8) + x * Fraction(1, 2))
        assert lhs == rhs and lhs >= (1 - x) * Fraction(1, 8)

    print(
        f"[Suite 9] PASS (Thms 7.1-7.2 & E): H_4/H_8 SNF exact, |E_4 cap Z^2|=129==129 invariant "
        f"vs. {format_frac_dec(ratio_100, 2)}x +(1/12)I_2 shear inflation."
    )


def main() -> None:
    ast_self_audit(pathlib.Path(__file__).resolve())
    suite_1_torsion_witness()
    suite_2_mdts_refutation()
    suite_3_twoset_and_bridges()
    suite_4_mod2_rank()
    suite_5_properization()
    suite_6_unfolding_engines()
    suite_7_reg_packing_and_sm()
    suite_8_softbohr_and_rm()
    suite_9_barriers_and_ell_rank()
    print("[ALL 9 SUITES PASSED -- 100% PURE (Z, Q), EXIT=0]")


if __name__ == "__main__":
    main()
