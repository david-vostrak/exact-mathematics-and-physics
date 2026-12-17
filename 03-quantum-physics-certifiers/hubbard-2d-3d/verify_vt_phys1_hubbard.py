#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""
VT-PHYS-1 Independent Pure-Stdlib Zero-Float Cold Verifier (`verify_vt_phys1_hubbard.py`)

Strict Purity & Soundness Guarantees:
  1. Pure Python standard library ONLY (no numpy, scipy, clarabel, etc.).
  2. AST Self-Audit on every execution:
       - 0 float literals
       - 0 `float` / `complex` symbol references
       - 0 `/` (ast.Div) operators
       - 0 `**` (ast.Pow) operators
       - 0 third-party modules loaded in `sys.modules`
  3. Strict JSON loader (`parse_float` immediately rejects any JSON float).
  4. Refuses execution under `python -O` (`not __debug__` -> exit 2); zero bare `assert`s.
  5. Zero-Trust From-Scratch CAR Reconstruction:
       - Built-in exact K=2 (16-state Fock space, pure integer) CAR + SU(2) Doublet T2'_12 self-test.
       - Built-in Machin alternating-series proof of `e_0(U=0, n=1) = -16/pi^2 >= -162113894/10^8`.
       - Rebuilds all canonical 1-RDM and 2-RDM orbits (D_2, D_4, O_h) and raw CAR operator
         bases from scratch in pure integer arithmetic.
       - Trusts ZERO point-group theory, ZERO orthonormality, ZERO Schur's Lemma: treats
         each stored `V_int` as an arbitrary concrete integer operator linear combination
         O_k = sum_a V_int[a, k] B_a, proves Y_int > 0 via exact integer Bareiss LDL^T or
         Half-Delta SDD Cholesky (S_chol*S_chol*Y_int - L_int*L_int^T strictly diagonally dominant),
         computes exact integer dual contractions, verifies exact rational stationarity residual
         absorption (|x_v| <= 1) and exact Legendre duality e_LB = omega_LB + mu * n!
       - Verifies exact rational 2x3 Anderson lattice tiling sum rules on Z^2.
       - Verifies exact rational Mott double-occupancy concavity secants D_LB(U) <= D(U) <= D_UB(U),
         strictly binding every secant anchor to its independently verified 2D n=1 certificate
         (rejecting relabelled U, 3D-in-2D anchors, and doped n!=1 anchors) and binding every
         certificate `case_id` to `(model_kind, U, n_fill)`.
  6. Built-in 14-Vector Hostile Adversarial Mutation Suite (14/14 REJECTED).
"""
from __future__ import annotations

import ast
import copy
import hashlib
import itertools
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

if not __debug__:
    sys.stderr.write("REFUSED: verify_vt_phys1_hubbard.py must NOT be executed with -O/--optimize!\n")
    sys.exit(2)


class VerificationError(Exception):
    pass


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


# ==============================================================================
# 0. STRICT AST SELF-AUDIT (0 FLOATS, 0 `/`, 0 `**`, PURE STDLIB ONLY)
# ==============================================================================

ALLOWED_STDLIB = {
    "__future__", "ast", "collections", "copy", "fractions", "hashlib",
    "itertools", "json", "math", "pathlib", "sys", "time",
}


def ast_self_audit(script_path: Path) -> dict:
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    float_consts = 0
    bad_names = 0
    div_ops = 0
    pow_ops = 0
    bad_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            float_consts += 1
        elif isinstance(node, ast.Name) and node.id in ("float", "complex"):
            bad_names += 1
        elif isinstance(node, ast.Div):
            div_ops += 1
        elif isinstance(node, ast.Pow):
            pow_ops += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root not in ALLOWED_STDLIB:
                    bad_imports.append(root)
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root not in ALLOWED_STDLIB:
                    bad_imports.append(root)
    third_party_loaded = [
        m for m in ("numpy", "scipy", "clarabel", "cvxpy", "mpmath", "sympy", "torch")
        if m in sys.modules
    ]
    check(float_consts == 0, f"AST audit failed: float_consts={float_consts}")
    check(bad_names == 0, f"AST audit failed: bad_names={bad_names}")
    check(div_ops == 0, f"AST audit failed: div_ops={div_ops}")
    check(pow_ops == 0, f"AST audit failed: pow_ops={pow_ops}")
    check(len(bad_imports) == 0, f"AST audit failed: bad_imports={bad_imports}")
    check(len(third_party_loaded) == 0, f"Third-party module loaded: {third_party_loaded}")
    return {
        "float_consts": float_consts,
        "bad_names": bad_names,
        "div_ops": div_ops,
        "pow_ops": pow_ops,
        "bad_imports": bad_imports,
        "third_party_loaded": third_party_loaded,
    }


def strict_json_load(path: Path) -> object:
    def _reject_float(s: str):
        raise VerificationError(f"JSON float literal forbidden: {s}")
    def _reject_const(s: str):
        raise VerificationError(f"JSON non-finite constant forbidden: {s}")
    raw = path.read_text(encoding="utf-8")
    return json.loads(raw, parse_float=_reject_float, parse_constant=_reject_const)


def parse_frac(pair: object, label: str) -> Fraction:
    check(isinstance(pair, list) and len(pair) == 2, f"{label}: expected [num, den] pair")
    n, d = pair[0], pair[1]
    check(type(n) is int and type(d) is int and d > 0, f"{label}: invalid rational [{n}, {d}]")
    return Fraction(n, d)


def fmt_dec(f: Fraction, digits: int = 8, mode: str = "trunc") -> str:
    """Exact pure-integer outward-rounding decimal formatter (ZERO floats, ZERO `/` or `**`).
    mode='floor': exact lower bound (rounds toward -infinity, printed <= f).
    mode='ceil':  exact upper bound (rounds toward +infinity, printed >= f).
    mode='trunc': truncation toward zero (for exact non-bound display parameters).
    """
    scale = 1
    for _ in range(digits):
        scale *= 10
    if mode == "floor":
        scaled = (f.numerator * scale) // f.denominator
        check(
            Fraction(scaled, scale) <= f and f < Fraction(scaled + 1, scale),
            f"fmt_dec floor outward check failed for {f}",
        )
    elif mode == "ceil":
        scaled = -((-f.numerator * scale) // f.denominator)
        check(
            f <= Fraction(scaled, scale) and Fraction(scaled - 1, scale) < f,
            f"fmt_dec ceil outward check failed for {f}",
        )
    elif mode == "trunc":
        neg = f < 0
        af = -f if neg else f
        mag = (af.numerator * scale) // af.denominator
        scaled = -mag if neg else mag
    else:
        raise VerificationError(f"Invalid fmt_dec mode: {mode}")
    neg_out = scaled < 0
    mag_out = -scaled if neg_out else scaled
    whole, frac = divmod(mag_out, scale)
    sign = "-" if neg_out else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


# ==============================================================================
# 1. PURE-INTEGER CAR NORMAL-ORDERING ENGINE + BUILT-IN K=2 FOCK SELF-TEST
# ==============================================================================

_NO_CACHE: dict = {}


def normal_order_monomial(ops: list) -> dict:
    key0 = tuple((int(k), int(m)) for k, m in ops)
    hit = _NO_CACHE.get(key0)
    if hit is not None:
        return hit
    terms = {key0: 1}
    result = defaultdict(int)
    while terms:
        nxt = defaultdict(int)
        for seq, coef in terms.items():
            if coef == 0:
                continue
            inv_pos = -1
            n_seq = len(seq)
            for k in range(n_seq - 1):
                if seq[k][0] == 0 and seq[k + 1][0] == 1:
                    inv_pos = k
                    break
            if inv_pos >= 0:
                a = seq[inv_pos][1]
                b = seq[inv_pos + 1][1]
                s_swap = seq[:inv_pos] + (seq[inv_pos + 1], seq[inv_pos]) + seq[inv_pos + 2:]
                nxt[s_swap] -= coef
                if a == b:
                    s_con = seq[:inv_pos] + seq[inv_pos + 2:]
                    nxt[s_con] += coef
            else:
                n_cr = 0
                for x in seq:
                    if x[0] == 1:
                        n_cr += 1
                crs = list(seq[:n_cr])
                ans = list(seq[n_cr:])
                sgn = 1
                zero = False
                for arr in (crs, ans):
                    la = len(arr)
                    for i in range(la):
                        for j in range(i + 1, la):
                            if arr[i][1] == arr[j][1]:
                                zero = True
                                break
                            if arr[i][1] > arr[j][1]:
                                arr[i], arr[j] = arr[j], arr[i]
                                sgn = -sgn
                        if zero:
                            break
                    if zero:
                        break
                if not zero:
                    result[tuple(crs + ans)] += coef * sgn
        terms = {k: v for k, v in nxt.items() if v != 0}
    out_clean = {k: v for k, v in result.items() if v != 0}
    if len(_NO_CACHE) < 350000:
        _NO_CACHE[key0] = out_clean
    return out_clean


def dagger_word(word: list) -> list:
    return [(1 - kind, mode) for kind, mode in reversed(word)]


def word_bitmask(word: list) -> int:
    m = 0
    for _, mode in word:
        m |= (1 << mode)
    return m


def expand_monomial_pair_to_orbits(
    wa: list, wb: list, kind: str, M_sites: int, gvar_fn, dvar_fn
) -> dict:
    ad = dagger_word(wa)
    if kind == "prod":
        no = normal_order_monomial(ad + wb)
    else:
        t1 = normal_order_monomial(ad + wb)
        t2 = normal_order_monomial(wb + ad)
        no = defaultdict(int, t1)
        for k, v in t2.items():
            no[k] += v
    out = defaultdict(int)
    for mon, coef in no.items():
        if coef == 0:
            continue
        L = len(mon)
        if L == 0:
            out[-1] += coef
        elif L == 2:
            (k1, m1), (k2, m2) = mon
            check(k1 == 1 and k2 == 0, f"Malformed 1-body term: {mon}")
            s1, i1 = (0, m1) if m1 < M_sites else (1, m1 - M_sites)
            s2, i2 = (0, m2) if m2 < M_sites else (1, m2 - M_sites)
            if s1 == s2:
                out[gvar_fn(i1, i2)] += coef
        elif L == 4:
            (k1, m1), (k2, m2), (k3, m3), (k4, m4) = mon
            check(k1 == 1 and k2 == 1 and k3 == 0 and k4 == 0, f"Malformed 2-body term: {mon}")
            s1, i1 = (0, m1) if m1 < M_sites else (1, m1 - M_sites)
            s2, i2 = (0, m2) if m2 < M_sites else (1, m2 - M_sites)
            s3, i3 = (0, m3) if m3 < M_sites else (1, m3 - M_sites)
            s4, i4 = (0, m4) if m4 < M_sites else (1, m4 - M_sites)
            if s1 + s2 != s3 + s4:
                continue
            if s1 == s2:
                out[dvar_fn(i1, i2, i4, i3)] += coef
                out[dvar_fn(i1, i2, i3, i4)] -= coef
            else:
                out[dvar_fn(i1, i2, i3, i4)] -= coef
        else:
            raise VerificationError(f"Higher-body CAR term failed to cancel: {mon}")
    return {k: v for k, v in out.items() if v != 0}


def run_builtin_car_and_machin_self_tests() -> None:
    """
    1) Exact pure-integer K=2 (16-state Fock space) Jordan-Wigner test verifying:
         - all 16 CAR anticommutation pairs {c_a, c_b^dag} = delta_{ab} I
         - exact agreement of `expand_monomial_pair_to_orbits` with Fock matrix trace on
           T2'_12 SU(2) Doublet operators for an exact integer SU(2)-invariant Fock state!
    2) Exact rational Machin series proof that pi < 3141592654/10^9 and -16/pi^2 >= -162113894/10^8!
    """
    # Part 1: K=2 Fock test (16x16 pure integer matrices)
    K = 2
    M = 4
    dim_f = 16
    cdag = []
    c_op = []
    for m in range(M):
        mat = [[0] * dim_f for _ in range(dim_f)]
        bit = 1 << m
        mask_lo = bit - 1
        for st in range(dim_f):
            if not (st & bit):
                sgn = -1 if (bin(st & mask_lo).count("1") & 1) else 1
                mat[st | bit][st] = sgn
        cdag.append(mat)
        c_op.append([[mat[c][r] for c in range(dim_f)] for r in range(dim_f)])

    def mm(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(dim_f)) for j in range(dim_f)] for i in range(dim_f)]

    # Check CAR anticommutators {c_a, c_b^dag} == delta_{ab} I
    for a in range(M):
        for b in range(M):
            AB = mm(c_op[a], cdag[b])
            BA = mm(cdag[b], c_op[a])
            for i in range(dim_f):
                for j in range(dim_f):
                    exp = 1 if (a == b and i == j) else 0
                    check(AB[i][j] + BA[i][j] == exp, f"CAR self-test failed at ({a},{b},{i},{j})")

    # Build exact pure-integer SU(2)-invariant state rho = |psi><psi| / norm with singlet state
    # |psi> = 2*|0_u 1_d> - 2*|1_u 0_d> + |0_u 0_d> + |1_u 1_d>  (spin-singlet S=0 in N=2 sector!)
    # State bit encoding: bit 0 = 0_u, bit 1 = 1_u, bit 2 = 0_d, bit 3 = 1_d
    # c^dag_{0u} c^dag_{1d} |0> -> bit 0 + bit 3 = 9 (sign: +1 because bit3 applied first then bit0? Wait:
    # Let's construct |psi> explicitly by applying cdag matrices to |0>!)
    vac = [1] + [0] * 15
    def apply_mat(A, v):
        return [sum(A[i][j] * v[j] for j in range(dim_f)) for i in range(dim_f)]
    s01 = apply_mat(cdag[0], apply_mat(cdag[3], vac))
    s10 = apply_mat(cdag[1], apply_mat(cdag[2], vac))
    s00 = apply_mat(cdag[0], apply_mat(cdag[2], vac))
    s11 = apply_mat(cdag[1], apply_mat(cdag[3], vac))
    # Notice c^dag_{0u} c^dag_{1d} - c^dag_{0d} c^dag_{1u} = c^dag_{0u} c^dag_{1d} + c^dag_{1u} c^dag_{0d} is singlet!
    psi = [2 * (s01[i] + s10[i]) + s00[i] + s11[i] for i in range(dim_f)]
    norm_sq = sum(x * x for x in psi)
    check(norm_sq > 0, "Zero self-test state norm")

    def exp_fock(A):
        Av = apply_mat(A, psi)
        return Fraction(sum(psi[i] * Av[i] for i in range(dim_f)), norm_sq)

    g_fock = [[exp_fock(mm(cdag[i], c_op[j])) for j in range(K)] for i in range(K)]
    d_fock = [[[[exp_fock(mm(cdag[i], mm(cdag[K + j], mm(c_op[K + l], c_op[k]))))
                 for l in range(K)] for k in range(K)] for j in range(K)] for i in range(K)]
    # Check spin-flip invariance of |psi>
    for i in range(K):
        for j in range(K):
            check(g_fock[i][j] == exp_fock(mm(cdag[K + i], c_op[K + j])), "Self-test state not SU(2) invariant!")

    t2p_ops = build_su2_doublet_t2p_ops([0, 1], K)
    gvar_k2 = lambda i, j: i * K + j
    dvar_k2 = lambda i, j, k, l: K * K + ((i * K + j) * K + k) * K + l
    x_map = {-1: Fraction(1)}
    for i in range(K):
        for j in range(K):
            x_map[gvar_k2(i, j)] = g_fock[i][j]
            for k in range(K):
                for l in range(K):
                    x_map[dvar_k2(i, j, k, l)] = d_fock[i][j][k][l]

    def linop_mat(op):
        tot = [[0] * dim_f for _ in range(dim_f)]
        for coef, w in op:
            P = [[1 if r == c else 0 for c in range(dim_f)] for r in range(dim_f)]
            for kind_m, m in w:
                P = mm(P, cdag[m] if kind_m == 1 else c_op[m])
            for r in range(dim_f):
                for c in range(dim_f):
                    tot[r][c] += coef * P[r][c]
        return tot

    mats = [linop_mat(op) for op in t2p_ops]
    for i in range(len(t2p_ops)):
        Ai_d = [[mats[i][c][r] for c in range(dim_f)] for r in range(dim_f)]
        for j in range(i, len(t2p_ops)):
            M_ac = [[a + b for a, b in zip(r1, r2)] for r1, r2 in zip(mm(Ai_d, mats[j]), mm(mats[j], Ai_d))]
            val_f = exp_fock(M_ac)
            val_c = Fraction(0)
            for ca, wa in t2p_ops[i]:
                for cb, wb in t2p_ops[j]:
                    d = expand_monomial_pair_to_orbits(wa, wb, "anticomm", K, gvar_k2, dvar_k2)
                    for vid, cf in d.items():
                        val_c += Fraction(ca * cb * cf) * x_map[vid]
            check(val_f == val_c, f"K=2 T2'_12 CAR self-test mismatch at ({i},{j}): {val_f} != {val_c}")

    # Part 2: Exact Machin alternating series proof for pi > 3141592653/10^9 and -16/pi^2 >= -162113894/10^8!
    # pi/4 = 4*arctan(1/5) - arctan(1/239).
    # For alternating series arctan(1/q) = sum_{k>=0} (-1)^k / ((2k+1) * q^(2k+1)):
    #   even partial sum (ending at - term) < arctan(1/q) < odd partial sum (ending at + term)!
    def arctan_inv_bounds(q: int, n_pairs: int):
        # Returns (lo, hi) exact Fractions with lo < arctan(1/q) < hi
        s = Fraction(0)
        q2 = q * q
        q_pow = q
        for k in range(2 * n_pairs):
            term = Fraction(1, (2 * k + 1) * q_pow)
            if (k & 1) == 0:
                s += term
            else:
                s -= term
            q_pow *= q2
        lo = s
        hi = s + Fraction(1, (4 * n_pairs + 1) * q_pow)
        return lo, hi

    a5_lo, a5_hi = arctan_inv_bounds(5, 8)
    a239_lo, a239_hi = arctan_inv_bounds(239, 4)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    check(pi_lo < pi_hi, "Machin pi enclosure inverted")
    # Since pi > pi_lo > 0, -16 / pi^2 > -16 / pi_lo^2!
    free_2d_exact_lb = Fraction(-16, 1) * Fraction(pi_lo.denominator * pi_lo.denominator, pi_lo.numerator * pi_lo.numerator)
    m9_u0_lb = Fraction(-162113894, 100000000)
    check(free_2d_exact_lb >= m9_u0_lb, f"Machin free-2D bound check failed: {free_2d_exact_lb} < {m9_u0_lb}")


# ==============================================================================
# 2. EXACT INTEGER PSD VERIFIERS (BAREISS LDL^T + HALF-DELTA SDD CHOLESKY)
# ==============================================================================

def unpack_triu(dim: int, triu: list) -> list:
    expected = (dim * (dim + 1)) // 2
    check(isinstance(triu, list) and len(triu) == expected, f"Y_triu length mismatch: {len(triu)} != {expected}")
    M = [[0] * dim for _ in range(dim)]
    idx = 0
    for i in range(dim):
        for j in range(i, dim):
            v = triu[idx]
            check(type(v) is int, f"Non-int in Y_triu at {idx}")
            M[i][j] = v
            M[j][i] = v
            idx += 1
    return M


def unpack_tril(dim: int, tril: list) -> list:
    expected = (dim * (dim + 1)) // 2
    check(isinstance(tril, list) and len(tril) == expected, f"L_tril length mismatch: {len(tril)} != {expected}")
    L = [[0] * dim for _ in range(dim)]
    idx = 0
    for i in range(dim):
        for j in range(i + 1):
            v = tril[idx]
            check(type(v) is int, f"Non-int in L_tril at {idx}")
            L[i][j] = v
            idx += 1
    return L


def verify_bareiss_pd(Y_int: list, name: str) -> None:
    d = len(Y_int)
    A = [list(row) for row in Y_int]
    prev = 1
    for k in range(d):
        piv = A[k][k]
        check(piv > 0, f"{name}: Bareiss pivot <= 0 at k={k} ({piv})")
        row_k = A[k]
        for i in range(k + 1, d):
            aik = A[i][k]
            row_i = A[i]
            for j in range(i, d):
                num = piv * row_i[j] - aik * row_k[j]
                q, rem = divmod(num, prev)
                check(rem == 0, f"{name}: Bareiss divisibility invariant violated at k={k}, ({i},{j})")
                row_i[j] = q
                A[j][i] = q
        prev = piv


def verify_sdd_cholesky_pd(Y_int: list, L_int: list, S_chol: int, name: str) -> None:
    check(type(S_chol) is int and S_chol > 0, f"{name}: invalid S_chol={S_chol}")
    d = len(Y_int)
    S2 = S_chol * S_chol
    # Compute R = S2 * Y_int - L_int @ L_int^T and verify strict diagonal dominance R_ii > sum_{j!=i} |R_ij|!
    # Exploit lower-triangular structure of L_int: (L L^T)_{ij} = sum_{k=0}^{min(i,j)} L[i][k]*L[j][k]!
    off_sums = [0] * d
    diag_vals = [0] * d
    for i in range(d):
        Li = L_int[i]
        Yi = Y_int[i]
        # Diagonal i == i
        dot_ii = 0
        for k in range(i + 1):
            v = Li[k]
            dot_ii += v * v
        rii = S2 * Yi[i] - dot_ii
        check(rii > 0, f"{name}: SDD Cholesky diagonal <= 0 at row {i} ({rii})")
        diag_vals[i] = rii
        # Off-diagonal j > i (symmetric!)
        for j in range(i + 1, d):
            Lj = L_int[j]
            dot_ij = 0
            for k in range(i + 1):
                dot_ij += Li[k] * Lj[k]
            rij = S2 * Yi[j] - dot_ij
            arij = -rij if rij < 0 else rij
            off_sums[i] += arij
            off_sums[j] += arij
    for i in range(d):
        check(diag_vals[i] > off_sums[i], f"{name}: SDD Cholesky failed at row {i}: diag={diag_vals[i]} <= off={off_sums[i]}")


def verify_psd_block(blk: dict) -> tuple:
    name = blk["block_name"]
    dim = blk["dim"]
    check(type(dim) is int and dim > 0, f"{name}: invalid dim")
    Y_int = unpack_triu(dim, blk["Y_triu"])
    meth = blk["method"]
    if meth == "bareiss":
        verify_bareiss_pd(Y_int, name)
    elif meth == "sdd_cholesky":
        L_int = unpack_tril(dim, blk["L_tril"])
        verify_sdd_cholesky_pd(Y_int, L_int, blk["S_chol"], name)
    else:
        raise VerificationError(f"{name}: unknown PSD certification method {meth}")
    return name, dim, Y_int


# ==============================================================================
# 3. FROM-SCRATCH RAW CAR OPERATOR BUILDERS + FAST BITMASK-SKIP PROJECTION
# ==============================================================================

def build_su2_doublet_t2p_ops(sids: list, M_tot: int, coords_sub=None, max_sq_dist=None) -> list:
    K = len(sids)

    def ok_triple(p, q, r):
        if max_sq_dist is None or coords_sub is None:
            return True
        for a, b in ((p, q), (p, r), (q, r)):
            ca, cb = coords_sub[a], coords_sub[b]
            d2 = 0
            for t in range(len(ca)):
                diff = ca[t] - cb[t]
                d2 += diff * diff
            if d2 > max_sq_dist:
                return False
        return True

    ops = []
    for p in range(K):
        sp_p = sids[p]
        for q in range(p + 1, K):
            sp_q = sids[q]
            for r in range(K):
                if not ok_triple(p, q, r):
                    continue
                sp_r = sids[r]
                ops.append([
                    (1, [(1, M_tot + sp_r), (0, M_tot + sp_q), (0, sp_p)]),
                    (1, [(1, M_tot + sp_r), (0, M_tot + sp_p), (0, sp_q)]),
                ])
                ops.append([
                    (2, [(1, sp_r), (0, sp_q), (0, sp_p)]),
                    (1, [(1, M_tot + sp_r), (0, M_tot + sp_q), (0, sp_p)]),
                    (-1, [(1, M_tot + sp_r), (0, M_tot + sp_p), (0, sp_q)]),
                ])
    for p in range(K):
        sp_p = sids[p]
        for r in range(K):
            if not ok_triple(p, p, r):
                continue
            sp_r = sids[r]
            ops.append([(1, [(1, M_tot + sp_r), (0, M_tot + sp_p), (0, sp_p)])])
    for r in range(K):
        ops.append([(1, [(0, sids[r])])])
    return ops


def build_cluster_raw_families(
    cl_name: str, sids: list, M_tot: int,
    include_t1: bool = True, include_t2_32: bool = True, include_t2p_12: bool = False,
    t2p_coords=None, t2p_max_sq_dist=None
) -> dict:
    """Returns dict: fam_name -> (kind, ops_list)."""
    K = len(sids)
    sym_pairs = [(a, b) for a in range(K) for b in range(a, K)]
    aa_pairs = list(itertools.combinations(range(K), 2))
    ab_pairs = [(a, b) for a in range(K) for b in range(K)]

    fams = {
        f"{cl_name}_Dsym": ("prod", [
            [(1, [(0, M_tot + sids[a]), (0, sids[a])])] if a == b
            else [(1, [(0, M_tot + sids[b]), (0, sids[a])]), (1, [(0, M_tot + sids[a]), (0, sids[b])])]
            for a, b in sym_pairs
        ]),
        f"{cl_name}_Danti": ("prod", [[(1, [(0, sids[b]), (0, sids[a])])] for a, b in aa_pairs]),
        f"{cl_name}_Qsym": ("prod", [
            [(1, [(1, M_tot + sids[a]), (1, sids[a])])] if a == b
            else [(1, [(1, M_tot + sids[b]), (1, sids[a])]), (1, [(1, M_tot + sids[a]), (1, sids[b])])]
            for a, b in sym_pairs
        ]),
        f"{cl_name}_Qanti": ("prod", [[(1, [(1, sids[b]), (1, sids[a])])] for a, b in aa_pairs]),
        f"{cl_name}_Gch": ("prod", [[(1, [])]] + [
            [(1, [(1, sids[a]), (0, sids[b])]), (1, [(1, M_tot + sids[a]), (0, M_tot + sids[b])])]
            for a, b in ab_pairs
        ]),
        f"{cl_name}_Gud": ("prod", [[(1, [(1, sids[a]), (0, M_tot + sids[b])])] for a, b in ab_pairs]),
    }
    if include_t1 or include_t2_32:
        uud_tuples = [(a, b, c) for (a, b) in aa_pairs for c in range(K)]
        if include_t1:
            fams[f"{cl_name}_T1uud"] = ("anticomm", [[(1, [(0, M_tot + sids[c]), (0, sids[b]), (0, sids[a])])] for a, b, c in uud_tuples])
        if include_t2_32:
            fams[f"{cl_name}_T2_32"] = ("anticomm", [[(1, [(1, M_tot + sids[c]), (0, sids[b]), (0, sids[a])])] for a, b, c in uud_tuples])
    if include_t2p_12:
        fams[f"{cl_name}_T2p12d"] = ("anticomm", build_su2_doublet_t2p_ops(sids, M_tot, t2p_coords, t2p_max_sq_dist))
    return fams


def validate_v_int_cols(v_cols: object, raw_dim: int, bname: str) -> dict:
    """Validate concrete integer operator matrix V_int (ZERO symmetry/orthogonality trust!) -> row_map."""
    check(isinstance(v_cols, list) and len(v_cols) > 0, f"{bname}: empty V_int_cols")
    rmap = defaultdict(list)
    for c_idx, col in enumerate(v_cols):
        check(isinstance(col, list) and len(col) > 0, f"{bname}: empty V_int col {c_idx}")
        seen_r = set()
        for pair in col:
            check(isinstance(pair, list) and len(pair) == 2, f"{bname}: malformed V_int entry")
            r_idx, coef = pair[0], pair[1]
            check(type(r_idx) is int and 0 <= r_idx < raw_dim, f"{bname}: V_int row {r_idx} out of bounds [0,{raw_dim})")
            check(type(coef) is int and coef != 0, f"{bname}: invalid V_int coef {coef}")
            check(r_idx not in seen_r, f"{bname}: duplicate row {r_idx} in col {c_idx}")
            seen_r.add(r_idx)
            rmap[r_idx].append((c_idx, coef))
    return dict(rmap)


def compute_projected_g_for_family(
    kind: str, ops_list: list, v_blocks: list, M_sites: int, gvar_fn, dvar_fn
) -> dict:
    """
    Ultra-fast exact pure-integer computation of G_v = V_int^T @ F_raw[v] @ V_int
    for all active V_int blocks belonging to a single CAR operator family!
    Uses TWO exact pure-algebraic speedups:
      1. Unique-monomial expansion + bitmask disjoint-mode skip for `anticomm`
         (odd-length disjoint-mode words anticommute identically -> {w_a^dag, w_b} == 0!).
      2. Accumulates `V_int^T @ F_raw[v] @ V_int` directly from the sparse monomial pair map!
    """
    # Map each unique monomial word -> index, and express each V_int column directly in unique monomials!
    word_list = []
    word_to_id = {}
    op_as_words = []
    for op in ops_list:
        lst = []
        for coef, w in op:
            wt = tuple((int(k), int(m)) for k, m in w)
            wid = word_to_id.get(wt)
            if wid is None:
                wid = len(word_list)
                word_to_id[wt] = wid
                word_list.append(w)
            lst.append((coef, wid))
        op_as_words.append(lst)

    # Compose V_int (raw_op -> col) with op_as_words (raw_op -> word) to get W_rmap[wid] = [(blk_idx, col, int_coef), ...]
    n_words = len(word_list)
    # Build per-block word maps
    blk_word_maps = []
    active_words = set()
    for b_idx, (bname, v_cols, dim_b) in enumerate(v_blocks):
        rmap_op = validate_v_int_cols(v_cols, len(ops_list), bname)
        wmap = defaultdict(lambda: defaultdict(int))
        for r_op, col_list in rmap_op.items():
            for op_c, wid in op_as_words[r_op]:
                for c_idx, vc in col_list:
                    wmap[wid][c_idx] += op_c * vc
        clean_wmap = {}
        for wid, cdict in wmap.items():
            items = [(c, v) for c, v in cdict.items() if v != 0]
            if items:
                clean_wmap[wid] = items
                active_words.add(wid)
        blk_word_maps.append(clean_wmap)

    word_masks = [word_bitmask(w) for w in word_list]
    word_odd = [(len(w) & 1) == 1 for w in word_list]

    # Pre-index which blocks touch each word
    word_to_blks = defaultdict(list)
    for b_idx, wmap in enumerate(blk_word_maps):
        for wid, items in wmap.items():
            word_to_blks[wid].append((b_idx, items))

    g_by_blk = [defaultdict(lambda: defaultdict(int)) for _ in v_blocks]
    act_sorted = sorted(active_words)
    n_act = len(act_sorted)

    for ia in range(n_act):
        wa_id = act_sorted[ia]
        wa = word_list[wa_id]
        ma = word_masks[wa_id]
        oa = word_odd[wa_id]
        blks_a = word_to_blks[wa_id]
        blks_a_dict = dict(blks_a)
        for ib in range(ia, n_act):
            wb_id = act_sorted[ib]
            # Exact algebraic skip: for odd-length words with disjoint mode sets, {w_a^dag, w_b} == 0!
            if kind == "anticomm" and oa and word_odd[wb_id] and (ma & word_masks[wb_id]) == 0:
                continue
            # Also skip if wa_id and wb_id share NO common block!
            shared = []
            for b_idx, items_b in word_to_blks[wb_id]:
                items_a = blks_a_dict.get(b_idx)
                if items_a is not None:
                    shared.append((b_idx, items_a, items_b))
            if not shared:
                continue
            d_orb = expand_monomial_pair_to_orbits(wa, word_list[wb_id], kind, M_sites, gvar_fn, dvar_fn)
            if not d_orb:
                continue
            same_w = (wa_id == wb_id)
            for b_idx, items_a, items_b in shared:
                gb = g_by_blk[b_idx]
                if same_w:
                    for ca, va in items_a:
                        for cb, vb in items_b:
                            if ca <= cb:
                                vv = va * vb
                                for vid, coef in d_orb.items():
                                    gb[vid][(ca, cb)] += vv * coef
                else:
                    # Contribution of BOTH (wa, wb) and symmetric (wb, wa)!
                    for ca, va in items_a:
                        for cb, vb in items_b:
                            vv = va * vb
                            if ca < cb:
                                pair = (ca, cb)
                            elif cb < ca:
                                pair = (cb, ca)
                            else:
                                pair = (ca, ca)
                                vv = 2 * vv
                            for vid, coef in d_orb.items():
                                gb[vid][pair] += vv * coef

    out = {}
    for b_idx, (bname, _, _) in enumerate(v_blocks):
        clean_b = {}
        for vid, pdict in g_by_blk[b_idx].items():
            nz = {k: v for k, v in pdict.items() if v != 0}
            if nz:
                clean_b[vid] = nz
        out[bname] = clean_b
    return out


# ==============================================================================
# 4. MODEL GEOMETRY RECONSTRUCTORS (2x3, 3D CUBIC, 2D SQUARE)
# ==============================================================================

def build_model_context(meta: dict) -> dict:
    tag = meta["model_tag"]
    kind = meta["kind"]
    v_bases = meta["v_int_bases"]

    if kind == "cluster_2x3_anderson":
        coords = [(x, y) for x in range(3) for y in range(2)]
        K = 6
        c2i = {c: i for i, c in enumerate(coords)}
        # Verify stored coords match canonical 2x3 lattice
        check(meta["coords"] == [list(c) for c in coords], "2x3 coords mismatch!")
        # Verify EXACT rational Anderson lattice tiling sum rule on Z^2!
        edges_raw = meta["edges_exact"]
        horiz_sum = Fraction(0)
        vert_sum = Fraction(0)
        edges_frac = []
        for e in edges_raw:
            u, v, wn, wd = e
            check(type(u) is int and type(v) is int and 0 <= u < K and 0 <= v < K, "Invalid 2x3 edge endpoint")
            w = Fraction(wn, wd)
            check(w > 0, f"Non-positive Anderson bond weight: {w}")
            dx = abs(coords[u][0] - coords[v][0])
            dy = abs(coords[u][1] - coords[v][1])
            check(dx + dy == 1, f"Non-nearest-neighbor 2x3 edge: {coords[u]}-{coords[v]}")
            if dx == 1:
                horiz_sum += w
            else:
                vert_sum += w
            edges_frac.append((u, v, w))
        check(horiz_sum == Fraction(K, 1), f"2x3 horizontal bond sum rule VIOLATED: {horiz_sum} != {K}")
        check(vert_sum == Fraction(K, 1), f"2x3 vertical bond sum rule VIOLATED: {vert_sum} != {K}")

        # Build D_2 orbits on 2x3
        d2_perms = [
            [c2i[(2 - x if sx == -1 else x, 1 - y if sy == -1 else y)] for x, y in coords]
            for sx in (1, -1) for sy in (1, -1)
        ]
        canon_g = lambda i, j: min((p[a], p[b]) for a, b in ((i, j), (j, i)) for p in d2_perms)
        canon_d = lambda i, j, k, l: min((p[a], p[b], p[c], p[d]) for a, b, c, d in ((i, j, k, l), (j, i, l, k), (k, l, i, j), (l, k, j, i)) for p in d2_perms)
        g_keys = sorted({canon_g(i, j) for i in range(K) for j in range(K)})
        g_k2v = {k: i for i, k in enumerate(g_keys)}
        n_g = len(g_keys)
        d_keys = sorted({canon_d(i, j, k, l) for i in range(K) for j in range(K) for k in range(K) for l in range(K)})
        d_k2v = {k: n_g + i for i, k in enumerate(d_keys)}
        n_vars = n_g + len(d_keys)
        gvar = lambda i, j: g_k2v[canon_g(i, j)]
        dvar = lambda i, j, k, l: d_k2v[canon_d(i, j, k, l)]

        fams = build_cluster_raw_families("2x3", list(range(K)), K, True, True, True)
        g_mats = {}
        for fam_name, (fkind, ops_list) in fams.items():
            prefix = fam_name + "_"
            v_blks = [(bn, vc, len(vc)) for bn, vc in v_bases.items() if bn.startswith(prefix)]
            if v_blks:
                g_mats.update(compute_projected_g_for_family(fkind, ops_list, v_blks, K, gvar, dvar))

        def obj_and_n_fn(U_int: int):
            c_frac = defaultdict(Fraction)
            for u, v, w in edges_frac:
                c_frac[gvar(u, v)] += Fraction(-4, 6) * w
            for i in range(K):
                c_frac[dvar(i, i, i, i)] += Fraction(U_int, 6)
            n_eq = defaultdict(Fraction)
            for i in range(K):
                n_eq[gvar(i, i)] += Fraction(2, 6)
            return dict(c_frac), dict(n_eq)

        return {"kind": kind, "model_tag": tag, "n_vars": n_vars, "g_mats": g_mats, "obj_and_n_fn": obj_and_n_fn}

    if kind == "ti_3d_cubic":
        L_toep = meta["L_toep"]
        check(type(L_toep) is int and L_toep >= 2, "Invalid 3D L_toep")
        oh_elems = [(perm, signs) for perm in itertools.permutations((0, 1, 2)) for signs in itertools.product((-1, 1), repeat=3)]
        def apply_oh(v, g):
            perm, signs = g
            return (signs[0] * v[perm[0]], signs[1] * v[perm[1]], signs[2] * v[perm[2]])
        canon_1 = lambda r1, r2: tuple(sorted((abs(r1[0] - r2[0]), abs(r1[1] - r2[1]), abs(r1[2] - r2[2]))))
        def canon_2(r1, r2, r3, r4):
            best = None
            for a, b, c, d in ((r1, r2, r3, r4), (r2, r1, r4, r3), (r3, r4, r1, r2), (r4, r3, r2, r1)):
                v1 = (b[0] - a[0], b[1] - a[1], b[2] - a[2])
                v2 = (c[0] - a[0], c[1] - a[1], c[2] - a[2])
                v3 = (d[0] - a[0], d[1] - a[1], d[2] - a[2])
                for g in oh_elems:
                    cand = (apply_oh(v1, g), apply_oh(v2, g), apply_oh(v3, g))
                    if best is None or cand < best:
                        best = cand
            return best

        cube8 = [(x, y, z) for x in range(2) for y in range(2) for z in range(2)]
        star7 = [(0, 0, 0), (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
        patch_coords = list(cube8)
        for c in star7:
            if c not in patch_coords:
                patch_coords.append(c)
        toep_coords = [(x, y, z) for x in range(L_toep) for y in range(L_toep) for z in range(L_toep)]
        M_patch = len(patch_coords)
        c2i = {c: i for i, c in enumerate(patch_coords)}

        gam_keys = sorted({canon_1(a, b) for a in patch_coords for b in patch_coords} |
                          {canon_1(a, b) for a in toep_coords for b in toep_coords})
        gam_k2v = {k: i for i, k in enumerate(gam_keys)}
        n_gam = len(gam_keys)
        dud_set = set()
        for cl in (cube8, star7):
            for a in cl:
                for b in cl:
                    for c in cl:
                        for d in cl:
                            dud_set.add(canon_2(a, b, c, d))
        dud_keys = sorted(dud_set)
        dud_k2v = {k: n_gam + i for i, k in enumerate(dud_keys)}
        n_vars = n_gam + len(dud_keys)
        g_cache = [[gam_k2v[canon_1(patch_coords[i], patch_coords[j])] for j in range(M_patch)] for i in range(M_patch)]
        d_cache = {}
        def gvar(i, j):
            return g_cache[i][j]
        def dvar(i, j, k, l):
            key = (i, j, k, l)
            v = d_cache.get(key)
            if v is None:
                v = dud_k2v[canon_2(patch_coords[i], patch_coords[j], patch_coords[k], patch_coords[l])]
                d_cache[key] = v
            return v

        g_mats = {}
        # 3D Toep blocks directly from exact 1-RDM / 1-hole definitions
        Mt = len(toep_coords)
        g_toep_1p = defaultdict(list)
        for i in range(Mt):
            for j in range(Mt):
                g_toep_1p[gam_k2v[canon_1(toep_coords[i], toep_coords[j])]].append((i, j))
        for tag_t in ("1p", "1h"):
            prefix = f"3DToep{L_toep}_{tag_t}_"
            for bn, vc in v_bases.items():
                if not bn.startswith(prefix):
                    continue
                rmap = validate_v_int_cols(vc, Mt, bn)
                gb = {}
                if tag_t == "1h":
                    gid = defaultdict(int)
                    for r_idx, lst in rmap.items():
                        for ca, va in lst:
                            for cb, vb in lst:
                                if ca <= cb:
                                    gid[(ca, cb)] += va * vb
                    gb[-1] = {k: v for k, v in gid.items() if v != 0}
                sgn_t = 1 if tag_t == "1p" else -1
                for v, pairs in g_toep_1p.items():
                    gacc = defaultdict(int)
                    for ra, cb_r in pairs:
                        la = rmap.get(ra)
                        if la is None:
                            continue
                        lb = rmap.get(cb_r)
                        if lb is None:
                            continue
                        for ca, va in la:
                            for cb, vb in lb:
                                if ca <= cb:
                                    gacc[(ca, cb)] += sgn_t * va * vb
                    nz = {k: val for k, val in gacc.items() if val != 0}
                    if nz:
                        gb[v] = nz
                g_mats[bn] = gb

        fams = {}
        fams.update(build_cluster_raw_families("Cube8", [c2i[c] for c in cube8], M_patch, True, True, True))
        fams.update(build_cluster_raw_families("Star7", [c2i[c] for c in star7], M_patch, True, True, True))
        for fam_name, (fkind, ops_list) in fams.items():
            prefix = fam_name + "_"
            v_blks = [(bn, vc, len(vc)) for bn, vc in v_bases.items() if bn.startswith(prefix)]
            if v_blks:
                g_mats.update(compute_projected_g_for_family(fkind, ops_list, v_blks, M_patch, gvar, dvar))

        var_n = gam_k2v[(0, 0, 0)]
        var_hop = gam_k2v[(0, 0, 1)]
        var_dbl = dud_k2v[canon_2((0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))]
        return {
            "kind": kind,
            "model_tag": tag,
            "n_vars": n_vars,
            "g_mats": g_mats,
            "obj_and_n_fn": lambda U_int: ({var_hop: Fraction(-12, 1), var_dbl: Fraction(U_int, 1)}, {var_n: Fraction(2, 1)}),
        }

    if kind == "ti_2d_square":
        L_toep = meta["L_toep"]
        check(type(L_toep) is int and L_toep >= 3, "Invalid 2D L_toep")
        D4_FUNCS = [
            lambda x, y: (x, y), lambda x, y: (-y, x), lambda x, y: (-x, -y), lambda x, y: (y, -x),
            lambda x, y: (-x, y), lambda x, y: (x, -y), lambda x, y: (y, x), lambda x, y: (-y, -x),
        ]
        canon_1 = lambda r1, r2: tuple(sorted((abs(r1[0] - r2[0]), abs(r1[1] - r2[1]))))
        def canon_2(r1, r2, r3, r4):
            best = None
            for a, b, c, d in ((r1, r2, r3, r4), (r2, r1, r4, r3), (r3, r4, r1, r2), (r4, r3, r2, r1)):
                v1, v2, v3 = (b[0] - a[0], b[1] - a[1]), (c[0] - a[0], c[1] - a[1]), (d[0] - a[0], d[1] - a[1])
                for fn in D4_FUNCS:
                    cand = (fn(*v1), fn(*v2), fn(*v3))
                    if best is None or cand < best:
                        best = cand
            return best

        patch_coords = [(x, y) for x in range(3) for y in range(3)]
        toep_coords = [(x, y) for x in range(L_toep) for y in range(L_toep)]
        M_patch = 9
        c2i = {c: i for i, c in enumerate(patch_coords)}
        gam_keys = sorted({(dx, dy) for dx in range(L_toep) for dy in range(dx, L_toep)})
        gam_k2v = {k: i for i, k in enumerate(gam_keys)}
        n_gam = len(gam_keys)
        dud_keys = sorted({canon_2(a, b, c, d) for a in patch_coords for b in patch_coords for c in patch_coords for d in patch_coords})
        dud_k2v = {k: n_gam + i for i, k in enumerate(dud_keys)}
        n_vars = n_gam + len(dud_keys)
        g_cache = [[gam_k2v[canon_1(patch_coords[i], patch_coords[j])] for j in range(M_patch)] for i in range(M_patch)]
        d_cache = {}
        def gvar(i, j):
            return g_cache[i][j]
        def dvar(i, j, k, l):
            key = (i, j, k, l)
            v = d_cache.get(key)
            if v is None:
                v = dud_k2v[canon_2(patch_coords[i], patch_coords[j], patch_coords[k], patch_coords[l])]
                d_cache[key] = v
            return v

        g_mats = {}
        Mt = len(toep_coords)
        g_toep_1p = defaultdict(list)
        for i in range(Mt):
            for j in range(Mt):
                g_toep_1p[gam_k2v[canon_1(toep_coords[i], toep_coords[j])]].append((i, j))
        for tag_t in ("1p", "1h"):
            prefix = f"2DToep{L_toep}_{tag_t}_"
            for bn, vc in v_bases.items():
                if not bn.startswith(prefix):
                    continue
                rmap = validate_v_int_cols(vc, Mt, bn)
                gb = {}
                if tag_t == "1h":
                    gid = defaultdict(int)
                    for r_idx, lst in rmap.items():
                        for ca, va in lst:
                            for cb, vb in lst:
                                if ca <= cb:
                                    gid[(ca, cb)] += va * vb
                    gb[-1] = {k: v for k, v in gid.items() if v != 0}
                sgn_t = 1 if tag_t == "1p" else -1
                for v, pairs in g_toep_1p.items():
                    gacc = defaultdict(int)
                    for ra, cb_r in pairs:
                        la = rmap.get(ra)
                        if la is None:
                            continue
                        lb = rmap.get(cb_r)
                        if lb is None:
                            continue
                        for ca, va in la:
                            for cb, vb in lb:
                                if ca <= cb:
                                    gacc[(ca, cb)] += sgn_t * va * vb
                    nz = {k: val for k, val in gacc.items() if val != 0}
                    if nz:
                        gb[v] = nz
                g_mats[bn] = gb

        fams = {}
        fams.update(build_cluster_raw_families(
            "3x3", list(range(9)), M_patch, True, True, True,
            t2p_coords=patch_coords, t2p_max_sq_dist=2
        ))
        rect2x3 = [(x, y) for x in range(3) for y in range(2)]
        fams["2x3_T2p12d"] = ("anticomm", build_su2_doublet_t2p_ops([c2i[c] for c in rect2x3], M_patch))
        cross5 = [(1, 1), (0, 1), (2, 1), (1, 0), (1, 2)]
        fams["Cross5_T2p12d"] = ("anticomm", build_su2_doublet_t2p_ops([c2i[c] for c in cross5], M_patch))

        for fam_name, (fkind, ops_list) in fams.items():
            prefix = fam_name + "_"
            v_blks = [(bn, vc, len(vc)) for bn, vc in v_bases.items() if bn.startswith(prefix)]
            if v_blks:
                g_mats.update(compute_projected_g_for_family(fkind, ops_list, v_blks, M_patch, gvar, dvar))

        var_n = gam_k2v[(0, 0)]
        var_hop = gam_k2v[(0, 1)]
        var_dbl = dud_k2v[canon_2((0, 0), (0, 0), (0, 0), (0, 0))]
        return {
            "kind": kind,
            "model_tag": tag,
            "n_vars": n_vars,
            "g_mats": g_mats,
            "obj_and_n_fn": lambda U_int: ({var_hop: Fraction(-8, 1), var_dbl: Fraction(U_int, 1)}, {var_n: Fraction(2, 1)}),
        }

    raise VerificationError(f"Unknown model kind: {kind} ({tag})")


# ==============================================================================
# 5. CERTIFICATE & MOTT DOUBLE-OCCUPANCY VERIFICATION
# ==============================================================================

def expected_case_id(kind: str, U_int: int, n_fill: Fraction) -> str:
    n_tag = f"n{n_fill.numerator}" if n_fill.denominator == 1 else f"n{n_fill.numerator}_{n_fill.denominator}"
    if kind == "cluster_2x3_anderson":
        return f"2x3_U{U_int}_{n_tag}_DQGT1T2"
    if kind == "ti_3d_cubic":
        return f"3D_U{U_int}_{n_tag}"
    if kind == "ti_2d_square":
        return f"2D_U{U_int}_{n_tag}"
    raise VerificationError(f"Unknown model kind for case_id binding: {kind}")


def verify_single_cert(ce: dict, ctx: dict) -> dict:
    cid = ce["case_id"]
    check(isinstance(cid, str) and len(cid) > 0, f"Invalid case_id: {cid!r}")
    check(ce["model_tag"] == ctx["model_tag"], f"{cid}: model_tag mismatch {ce['model_tag']} != {ctx['model_tag']}")
    U_int = ce["U"]
    check(type(U_int) is int and U_int >= 0, f"{cid}: invalid U={U_int}")
    scale_D = ce["scale_D"]
    check(type(scale_D) is int and scale_D > 0, f"{cid}: invalid scale_D")
    n_fill = parse_frac(ce["n_fill"], f"{cid}:n_fill")
    n_rhs = parse_frac(ce["n_rhs_exact"], f"{cid}:n_rhs_exact")
    check(n_fill == n_rhs, f"{cid}: n_fill != n_rhs_exact")
    kind = ctx["kind"]
    exp_cid = expected_case_id(kind, U_int, n_fill)
    check(
        cid == exp_cid,
        f"{cid}: case_id unbound to (kind={kind}, U={U_int}, n={n_fill}); expected {exp_cid}",
    )
    mu_exact = parse_frac(ce["mu_exact"], f"{cid}:mu_exact")
    omega_claimed = parse_frac(ce["omega_lb_exact"], f"{cid}:omega_lb_exact")
    e_lb_claimed = parse_frac(ce["e_lb_exact"], f"{cid}:e_lb_exact")
    res_claimed = parse_frac(ce["res_l1_exact"], f"{cid}:res_l1_exact")

    c_frac, n_eq_frac = ctx["obj_and_n_fn"](U_int)
    g_mats = ctx["g_mats"]
    n_vars = ctx["n_vars"]

    const_acc = 0
    dual_acc = defaultdict(int)
    seen_names = set()
    for blk in ce["active_blocks"]:
        bname, dim, Y_int = verify_psd_block(blk)
        check(bname not in seen_names, f"{cid}: duplicate active block {bname}")
        seen_names.add(bname)
        check(bname in g_mats, f"{cid}: unknown block {bname} not in model V_int bases")
        g_blk = g_mats[bname]
        if -1 in g_blk:
            acc_c = 0
            for (i, j), gval in g_blk[-1].items():
                acc_c += (Y_int[i][i] * gval) if i == j else (2 * Y_int[i][j] * gval)
            const_acc += acc_c
        for vid, gdict in g_blk.items():
            if vid < 0:
                continue
            acc_v = 0
            for (i, j), gval in gdict.items():
                acc_v += (Y_int[i][i] * gval) if i == j else (2 * Y_int[i][j] * gval)
            if acc_v != 0:
                dual_acc[vid] += acc_v

    # Exact rational stationarity residual across ALL n_vars coordinates!
    res_l1 = Fraction(0)
    for vid in range(n_vars):
        rv = c_frac.get(vid, Fraction(0)) - mu_exact * n_eq_frac.get(vid, Fraction(0)) - Fraction(dual_acc.get(vid, 0), scale_D)
        res_l1 += -rv if rv < 0 else rv
    check(res_l1 == res_claimed, f"{cid}: res_l1 mismatch: computed {res_l1} != claimed {res_claimed}")

    omega_lb = -Fraction(const_acc, scale_D) - res_l1
    check(omega_lb == omega_claimed, f"{cid}: omega_lb mismatch: computed {omega_lb} != claimed {omega_claimed}")

    # Exact Legendre duality: e_inf(U, n) >= omega_lb(U, mu) + mu * n!
    e_lb = omega_lb + mu_exact * n_rhs
    check(e_lb == e_lb_claimed, f"{cid}: Legendre e_lb mismatch: computed {e_lb} != claimed {e_lb_claimed}")
    return {
        "case_id": cid,
        "model_tag": ce["model_tag"],
        "kind": kind,
        "U": U_int,
        "n_fill": n_fill,
        "e_lb": e_lb,
    }


def verify_docc_brackets(doc: dict, verified_certs: dict, p4_path: Path) -> None:
    p4_bytes = p4_path.read_bytes()
    p4_sha = hashlib.sha256(p4_bytes).hexdigest()
    check(p4_sha == doc["external_refs"]["p4_g4_hubbard_ub_sha256"], "P4-G4 Hubbard UB SHA-256 mismatch!")
    expected_p4_src = f"cert_p4_g4_hubbard.json:sha256={p4_sha}"
    p4_data = strict_json_load(p4_path)
    ub_by_u = {}
    for row in p4_data["repulsive_checkerboard_2d"]:
        if row["filling"] == [1, 1]:
            ub_by_u[int(row["U"])] = parse_frac(row["claimed_e_ub"], f"p4_g4_ub_U{row['U']}")

    u0_free_lb = parse_frac(doc["external_refs"]["free_2d_U0_n1_lb_exact"], "free_2d_U0_n1_lb")
    check(u0_free_lb == Fraction(-162113894, 100000000), "Unexpected U=0 free-2D LB constant")

    for br in doc["docc_brackets_2d"]:
        U0, U1, U2 = br["U0"], br["U1"], br["U2"]
        check(type(U0) is int and type(U1) is int and type(U2) is int, f"Non-int secant anchors: ({U1}, {U0}, {U2})")
        check(0 <= U1 < U0 < U2, f"Invalid secant anchors ({U1}, {U0}, {U2})")
        check(
            br.get("p4_g4_ub_source") == expected_p4_src,
            f"DOCC_U{U0}: p4_g4_ub_source mismatch: {br.get('p4_g4_ub_source')!r} != {expected_p4_src!r}",
        )
        check(U0 in ub_by_u, f"DOCC_U{U0}: missing U0={U0} in P4-G4 2D n=1 UB table")
        e_ub = parse_frac(br["e_ub_U0_exact"], f"DOCC_U{U0}:e_ub")
        e_ub_ver = ub_by_u[U0]
        check(e_ub == e_ub_ver, f"DOCC_U{U0}: e_ub mismatch vs P4-G4")
        e_lb1 = parse_frac(br["e_lb_U1_exact"], f"DOCC_U{U0}:e_lb1")
        e_lb2 = parse_frac(br["e_lb_U2_exact"], f"DOCC_U{U0}:e_lb2")

        if U1 == 0:
            check(
                br.get("U1_source") == "exact_free_2d_-16_over_pi2_m9_ref",
                f"DOCC_U{U0}: invalid U1=0 source {br.get('U1_source')!r}",
            )
            check(e_lb1 == u0_free_lb, f"DOCC_U{U0}: U1=0 LB mismatch")
            u1_ver = 0
            e_lb1_ver = u0_free_lb
        else:
            src1_id = br.get("U1_source")
            check(src1_id in verified_certs, f"DOCC_U{U0}: U1_source {src1_id!r} not in verified certs")
            src1 = verified_certs[src1_id]
            check(
                src1["kind"] == "ti_2d_square" and src1["model_tag"].startswith("2D_"),
                f"DOCC_U{U0}: U1_source {src1_id} is not a 2D square cert (kind={src1['kind']}, model={src1['model_tag']})",
            )
            check(
                src1["n_fill"] == Fraction(1, 1),
                f"DOCC_U{U0}: U1_source {src1_id} has filling n={src1['n_fill']} != 1",
            )
            check(
                src1["U"] == U1,
                f"DOCC_U{U0}: U1_source {src1_id} has verified U={src1['U']} != anchor U1={U1}",
            )
            check(e_lb1 == src1["e_lb"], f"DOCC_U{U0}: U1 LB mismatch vs verified cert {src1_id}")
            u1_ver = src1["U"]
            e_lb1_ver = src1["e_lb"]

        src2_id = br.get("U2_source")
        check(src2_id in verified_certs, f"DOCC_U{U0}: U2_source {src2_id!r} not in verified certs")
        src2 = verified_certs[src2_id]
        check(
            src2["kind"] == "ti_2d_square" and src2["model_tag"].startswith("2D_"),
            f"DOCC_U{U0}: U2_source {src2_id} is not a 2D square cert (kind={src2['kind']}, model={src2['model_tag']})",
        )
        check(
            src2["n_fill"] == Fraction(1, 1),
            f"DOCC_U{U0}: U2_source {src2_id} has filling n={src2['n_fill']} != 1",
        )
        check(
            src2["U"] == U2,
            f"DOCC_U{U0}: U2_source {src2_id} has verified U={src2['U']} != anchor U2={U2}",
        )
        check(e_lb2 == src2["e_lb"], f"DOCC_U{U0}: U2 LB mismatch vs verified cert {src2_id}")
        u2_ver = src2["U"]
        e_lb2_ver = src2["e_lb"]

        d_lo_claimed = parse_frac(br["D_lb_exact"], f"DOCC_U{U0}:D_lb")
        d_hi_claimed = parse_frac(br["D_ub_exact"], f"DOCC_U{U0}:D_ub")
        d_lo = (e_lb2_ver - e_ub_ver) * Fraction(1, u2_ver - U0)
        d_hi = (e_ub_ver - e_lb1_ver) * Fraction(1, U0 - u1_ver)
        check(d_lo == d_lo_claimed, f"DOCC_U{U0}: D_lb mismatch: {d_lo} != {d_lo_claimed}")
        check(d_hi == d_hi_claimed, f"DOCC_U{U0}: D_ub mismatch: {d_hi} != {d_hi_claimed}")
        check(Fraction(0) <= d_lo < d_hi <= Fraction(1, 4), f"DOCC_U{U0}: invalid bracket [{d_lo}, {d_hi}]")


# ==============================================================================
# 6. 14-VECTOR HOSTILE ADVERSARIAL MUTATION SUITE (14/14 MUST BE REJECTED!)
# ==============================================================================

def run_adversarial_mutations(doc: dict, contexts: dict, verified_certs: dict, p4_path: Path) -> int:
    certs_by_id = {c["case_id"]: c for c in doc["certificates"]}
    c_2x3 = certs_by_id["2x3_U8_n1_DQGT1T2"]
    c_2d = certs_by_id["2D_U12_n1"]
    c_3d = certs_by_id["3D_U12_n1"]

    def find_block_by_method(ce, meth):
        for idx, b in enumerate(ce["active_blocks"]):
            if b["method"] == meth:
                return idx
        raise VerificationError(f"No block with method {meth} in {ce['case_id']}")

    muts = []

    # M01: Inflated e_lb_exact on 2D_U12_n1
    def m01():
        c = copy.deepcopy(c_2d)
        f = parse_frac(c["e_lb_exact"], "m01") + Fraction(1, 1000000)
        c["e_lb_exact"] = [f.numerator, f.denominator]
        verify_single_cert(c, contexts[c["model_tag"]])
    muts.append(("M01_forged_e_lb_inflated", m01))

    # M02: Broken Legendre chemical potential mu_exact on 3D_U12_n1
    def m02():
        c = copy.deepcopy(c_3d)
        m = parse_frac(c["mu_exact"], "m02") + Fraction(1, 100)
        c["mu_exact"] = [m.numerator, m.denominator]
        verify_single_cert(c, contexts[c["model_tag"]])
    muts.append(("M02_broken_legendre_mu", m02))

    # M03: Negated diagonal entry on Bareiss block
    def m03():
        c = copy.deepcopy(c_2x3)
        bi = find_block_by_method(c, "bareiss")
        c["active_blocks"][bi]["Y_triu"][0] = -abs(c["active_blocks"][bi]["Y_triu"][0]) - 1
        verify_single_cert(c, contexts[c["model_tag"]])
    muts.append(("M03_negated_bareiss_diagonal", m03))

    # M04: SDD Cholesky diagonal decrement (breaks strict diagonal dominance)
    def m04():
        c = copy.deepcopy(c_2d)
        bi = find_block_by_method(c, "sdd_cholesky")
        c["active_blocks"][bi]["Y_triu"][0] -= 1000000
        verify_single_cert(c, contexts[c["model_tag"]])
    muts.append(("M04_sdd_cholesky_diagonal_decrement", m04))

    # M05: Corrupted Cholesky factor L_tril
    def m05():
        c = copy.deepcopy(c_3d)
        bi = find_block_by_method(c, "sdd_cholesky")
        c["active_blocks"][bi]["L_tril"][0] += 500000
        verify_single_cert(c, contexts[c["model_tag"]])
    muts.append(("M05_corrupted_L_factor", m05))

    # M06: Dropped active dual block while keeping e_lb_exact
    def m06():
        c = copy.deepcopy(c_2d)
        c["active_blocks"].pop()
        verify_single_cert(c, contexts[c["model_tag"]])
    muts.append(("M06_dropped_active_block", m06))

    # M07: Forged 2x3 Anderson lattice tiling sum rule (tampered horizontal bond weight)
    def m07():
        m = copy.deepcopy([x for x in doc["models"] if x["model_tag"] == "2x3_DQGT1T2"][0])
        m["edges_exact"][0][2] += 1
        build_model_context(m)
    muts.append(("M07_forged_2x3_tiling_sum_rule", m07))

    # M08: Relabelled Hubbard U (12 -> 13, with matching case_id to test stationarity directly)
    def m08():
        c = copy.deepcopy(c_2d)
        c["U"] = 13
        c["case_id"] = "2D_U13_n1"
        verify_single_cert(c, contexts[c["model_tag"]])
    muts.append(("M08_relabelled_U_hubbard", m08))

    # M09: Out-of-bounds V_int row index
    def m09():
        m = copy.deepcopy([x for x in doc["models"] if x["model_tag"] == "2x3_DQGT1T2"][0])
        first_k = next(iter(m["v_int_bases"]))
        m["v_int_bases"][first_k][0][0][0] = 999999
        build_model_context(m)
    muts.append(("M09_corrupted_V_int_row_oob", m09))

    # M10: Inflated Mott double-occupancy lower bound D_lb
    def m10():
        d_bad = copy.deepcopy(doc)
        f = parse_frac(d_bad["docc_brackets_2d"][0]["D_lb_exact"], "m10") + Fraction(1, 1000)
        d_bad["docc_brackets_2d"][0]["D_lb_exact"] = [f.numerator, f.denominator]
        verify_docc_brackets(d_bad, verified_certs, p4_path)
    muts.append(("M10_forged_docc_bracket_narrowed", m10))

    # M11: Relabelled DOCC anchor U2 (20 -> 16) while reusing 2D_U20_n1 LB and recomputing D_lb
    def m11():
        d_bad = copy.deepcopy(doc)
        br = d_bad["docc_brackets_2d"][1]
        br["U2"] = 16
        e_ub = parse_frac(br["e_ub_U0_exact"], "m11_ub")
        e_lb2 = parse_frac(br["e_lb_U2_exact"], "m11_lb2")
        d_lo = (e_lb2 - e_ub) * Fraction(1, 16 - br["U0"])
        br["D_lb_exact"] = [d_lo.numerator, d_lo.denominator]
        verify_docc_brackets(d_bad, verified_certs, p4_path)
    muts.append(("M11_docc_relabelled_U2", m11))

    # M12: 3D cubic certificate substituted as 2D square DOCC anchor (with recomputed D_ub)
    def m12():
        d_bad = copy.deepcopy(doc)
        br = d_bad["docc_brackets_2d"][2]
        br["U1_source"] = "3D_U8_n1"
        e_lb1_3d = verified_certs["3D_U8_n1"]["e_lb"]
        br["e_lb_U1_exact"] = [e_lb1_3d.numerator, e_lb1_3d.denominator]
        e_ub = parse_frac(br["e_ub_U0_exact"], "m12_ub")
        d_hi = (e_ub - e_lb1_3d) * Fraction(1, br["U0"] - br["U1"])
        br["D_ub_exact"] = [d_hi.numerator, d_hi.denominator]
        verify_docc_brackets(d_bad, verified_certs, p4_path)
    muts.append(("M12_docc_3d_in_2d", m12))

    # M13: Doped n=7/8 certificate substituted as n=1 DOCC anchor (with recomputed D_ub)
    def m13():
        d_bad = copy.deepcopy(doc)
        br = d_bad["docc_brackets_2d"][2]
        br["U1_source"] = "2D_U8_n7_8"
        e_lb1_doped = verified_certs["2D_U8_n7_8"]["e_lb"]
        br["e_lb_U1_exact"] = [e_lb1_doped.numerator, e_lb1_doped.denominator]
        e_ub = parse_frac(br["e_ub_U0_exact"], "m13_ub")
        d_hi = (e_ub - e_lb1_doped) * Fraction(1, br["U0"] - br["U1"])
        br["D_ub_exact"] = [d_hi.numerator, d_hi.denominator]
        verify_docc_brackets(d_bad, verified_certs, p4_path)
    muts.append(("M13_docc_doped_in_n1", m13))

    # M14: Unbound case_id relabelling (2D_U12_n1 -> 2D_U16_n1 while U=12, n=1)
    def m14():
        c = copy.deepcopy(c_2d)
        c["case_id"] = "2D_U16_n1"
        verify_single_cert(c, contexts[c["model_tag"]])
    muts.append(("M14_unbound_case_id", m14))

    rejected = 0
    for mname, fn in muts:
        try:
            fn()
            raise RuntimeError(f"ADVERSARIAL MUTATION {mname} WAS NOT REJECTED!!")
        except VerificationError as exc:
            rejected += 1
            print(f"  [MUTATION REJECTED {rejected:2d}/{len(muts)}] {mname}: {exc}", flush=True)
    return rejected


# ==============================================================================
# 7. MAIN ENTRYPOINT
# ==============================================================================

def main() -> None:
    t0 = time.perf_counter_ns()
    script_path = Path(__file__).resolve()
    audit = ast_self_audit(script_path)
    print(f"=== VT-PHYS-1 ZERO-FLOAT COLD VERIFIER ===", flush=True)
    print(f"  AST Self-Audit: PASS {audit}", flush=True)

    run_builtin_car_and_machin_self_tests()
    print(f"  Built-In Self-Tests (K=2 Fock CAR/T2' + Machin -16/pi^2): PASS ({(time.perf_counter_ns()-t0)//1000000} ms)", flush=True)

    cert_path = script_path.parent.joinpath("cert_vt_phys1_hubbard.json")
    p4_path = script_path.parent.joinpath("cert_p4_g4_hubbard.json")
    cert_bytes = cert_path.read_bytes()
    cert_sha = hashlib.sha256(cert_bytes).hexdigest()
    doc = strict_json_load(cert_path)
    check(doc["schema"] == "VT_PHYS1_HUBBARD_DQGT1T2_ZERO_FLOAT_V1", "Invalid schema")
    print(f"  Loaded {cert_path.name} ({len(cert_bytes):,} B, sha256={cert_sha})", flush=True)

    t_build = time.perf_counter_ns()
    contexts = {}
    for m in doc["models"]:
        tm = time.perf_counter_ns()
        tag = m["model_tag"]
        contexts[tag] = build_model_context(m)
        print(
            f"  Rebuilt model `{tag}` from scratch in {(time.perf_counter_ns()-tm)//1000000} ms "
            f"(n_vars={contexts[tag]['n_vars']}, V_int blocks={len(contexts[tag]['g_mats'])})",
            flush=True,
        )
    print(f"  All {len(contexts)} model CAR tables rebuilt in {(time.perf_counter_ns()-t_build)//1000000} ms", flush=True)

    t_certs = time.perf_counter_ns()
    verified_certs = {}
    total_psd_blocks = 0
    for ce in doc["certificates"]:
        cid = ce["case_id"]
        check(cid not in verified_certs, f"Duplicate case_id: {cid}")
        rec = verify_single_cert(ce, contexts[ce["model_tag"]])
        verified_certs[cid] = rec
        e_lb = rec["e_lb"]
        total_psd_blocks += len(ce["active_blocks"])
        mu = parse_frac(ce["mu_exact"], "mu")
        om = parse_frac(ce["omega_lb_exact"], "om")
        print(
            f"  [PASS] {cid:20s} | U={ce['U']:2d}, n={ce['n_fill'][0]}/{ce['n_fill'][1]} | "
            f"e_LB={fmt_dec(e_lb, 8, mode='floor')} (omega={fmt_dec(om, 6, mode='floor')}, mu={fmt_dec(mu, 4)}) | "
            f"blks={len(ce['active_blocks']):3d}",
            flush=True,
        )
    print(
        f"  All {len(verified_certs)}/{len(doc['certificates'])} certificates ({total_psd_blocks} PSD blocks) "
        f"VERIFIED in {(time.perf_counter_ns()-t_certs)//1000000} ms!",
        flush=True,
    )

    verify_docc_brackets(doc, verified_certs, p4_path)
    for br in doc["docc_brackets_2d"]:
        dl = parse_frac(br["D_lb_exact"], "dl")
        dh = parse_frac(br["D_ub_exact"], "dh")
        print(
            f"  [PASS DOCC] 2D U={br['U0']:2d}, n=1: D({br['U0']}) in [{fmt_dec(dl, 6, mode='floor')}, {fmt_dec(dh, 6, mode='ceil')}] "
            f"(anchors U1={br['U1']}, U2={br['U2']})",
            flush=True,
        )

    t_mut = time.perf_counter_ns()
    n_rej = run_adversarial_mutations(doc, contexts, verified_certs, p4_path)
    check(n_rej == 14, f"Expected 14/14 mutations rejected, got {n_rej}")
    print(f"  Adversarial Mutation Suite: {n_rej}/14 REJECTED in {(time.perf_counter_ns()-t_mut)//1000000} ms!", flush=True)

    total_ms = (time.perf_counter_ns() - t0) // 1000000
    print(f"\n=== ALL CHECKS PASSED COLD IN {total_ms} ms (0 FLOATS, 0 `/`, 0 `**`) ===", flush=True)


if __name__ == "__main__":
    main()
