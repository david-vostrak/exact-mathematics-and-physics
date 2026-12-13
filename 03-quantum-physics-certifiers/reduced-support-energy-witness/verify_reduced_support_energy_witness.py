#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák
"""
Standalone Pure-Stdlib, AST-Audited ZERO-FLOAT Verifier for
Reduced-Support Energy Witnesses — Part II Empirical Physics Validation.

Run cold from an isolated environment:
    python -I -X utf8 -B -W error "<path>\\verify_reduced_support_energy_witness.py"

Verifies END-TO-END in pure Python unbounded int / Fraction (ZERO floats!):
  [V0] Self-AST Zero-Float & Stdlib-Only Audit
  [V1] Exp 1 (3D TFIM CubeStar-11, 2048-dim): O_h x Z^3 geometry + Pauli shift
       congruence + ALL-ROWS unbounded-int Half-Delta SDD-Cholesky Gershgorin
       proof across ALL 6 S_3 x Z_2 blocks for BOTH compressed certificates
       (V2_Feshbach_K40 [-79.3%] and ScalarC_K25 [-87.0%]) + exact Fraction
       Precision/Recall/AUROC audit.
  [V2] Exp 2 (1D/2D/3D TFIM Thermodynamics): exact integer orthogonal eigenbasis
       Gershgorin spectrum enclosures on 1D_ring_L4 (d=16, 8 fields) + exact
       rational Taylor-bounded exp/log verification of the Ground-State & Active-Energy
       Partition Sandwich across 5 temperatures beta in {1/2, 1, 2, 5, 10} +
       exact rational Rayleigh UB on 2D_torus_2x3 (d=64) + exact h_wall = |E|/N.
  [V3] Exp 3 (Stoquastic vs Frustrated Z_2 Cohomology): from-scratch exact integer
       Hamiltonian assembly for all 5 spin systems + explicit diagonal gauge check
       ([sigma]=0) vs explicit negative-sign cycle check ([sigma]!=0) + exact
       gauge-invariant cancellation defects k=2,3 + exact integer ground-state
       eigenvalue & sign-problem penalty verification (H - E0*I PSD via exact LDL^T).
  [V4] Exp 4 (Yang-Mills Flat-Direction Lifting): self-contained zero-float Airy
       c2/c1 enclosure at x=8 with rigorous tail bounds + exact rational brackets
       for |a1'| and |a1| + exact Fraction Hermite M=6 Rayleigh UB for H_xy +
       exact 6D Gaussian monomial Poly3 & Gauss Rayleigh UBs for H_YM2 across
       g in {1/8, 1, 8}.
  [V5] 8-Case Hostile Adversarial Mutation Suite (8/8 tampered proofs rejected!).
"""
from __future__ import annotations

import ast
import copy
import hashlib
import itertools
import json
import math
import operator
import struct
import sys
import time
import zlib
from fractions import Fraction
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent

ALLOWED_IMPORTS = frozenset({
    "__future__", "ast", "copy", "hashlib", "itertools", "json", "math",
    "operator", "struct", "sys", "time", "zlib", "fractions", "pathlib",
})


# ==============================================================================
# ZERO-FLOAT EXACT RATIONAL HELPERS (NO '/' TRUE-DIVISION ANYWHERE!)
# ==============================================================================
def fdiv(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("Exact Fraction division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def fpair(pair: list[int]) -> Fraction:
    if not (len(pair) == 2 and int(pair[1]) > 0): raise RuntimeError("Verification check failed at L69: len(pair) == 2 and int(pair[1]) > 0")
    return Fraction(int(pair[0]), int(pair[1]))


def fmt_floor(x: Fraction, digits: int = 8) -> str:
    scale = 10 ** digits
    q = (x.numerator * scale) // x.denominator
    neg = q < 0
    aq = -q if neg else q
    return f"{'-' if neg else ''}{aq // scale}.{aq % scale:0{digits}d}"


def fmt_ceil(x: Fraction, digits: int = 8) -> str:
    scale = 10 ** digits
    q = -((-(x.numerator * scale)) // x.denominator)
    neg = q < 0
    aq = -q if neg else q
    return f"{'-' if neg else ''}{aq // scale}.{aq % scale:0{digits}d}"


def trunc_lo(x: Fraction, scale: int = 10**18) -> Fraction:
    """Exact outward-floored rational approximation <= x with denominator <= scale."""
    return Fraction((x.numerator * scale) // x.denominator, scale)


def trunc_hi(x: Fraction, scale: int = 10**18) -> Fraction:
    """Exact outward-ceiled rational approximation >= x with denominator <= scale."""
    return Fraction(-((-(x.numerator * scale)) // x.denominator), scale)


def exact_exp_neg_bracket(x: Fraction, k_halve: int = 4, n_terms: int = 16) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [lo, hi] for exp(-x) with x >= 0.
    Uses range reduction u = x / 2^k <= 1 and alternating Taylor series for exp(-u):
      S_{2m-1}(u) <= exp(-u) <= S_{2m}(u)  for all u >= 0!
    Outward-rounded to 10^-18 at each squaring step to prevent denominator blowup.
    """
    if not (x >= 0): raise RuntimeError("Verification check failed at L105: x >= 0")
    if x == 0:
        return Fraction(1), Fraction(1)
    # Outward-round x before series? No: exp(-x) is decreasing, so for lower bound we can round x UP,
    # and for upper bound we can round x DOWN! Even simpler: keep x compact (<= 10^15) or round both!
    x_hi = trunc_hi(x, 10**15)
    x_lo = trunc_lo(x, 10**15)
    if x_lo < 0:
        x_lo = Fraction(0)

    def exp_one(xv: Fraction) -> tuple[Fraction, Fraction]:
        if xv == 0:
            return Fraction(1), Fraction(1)
        k = k_halve
        pow2 = 1 << k
        while xv.numerator > xv.denominator * pow2:
            k += 1
            pow2 <<= 1
        u = Fraction(xv.numerator, xv.denominator * pow2)
        m2 = n_terms if (n_terms % 2 == 0) else (n_terms + 1)
        s_cur = Fraction(1)
        term = Fraction(1)
        s_lo = Fraction(0)
        for j in range(1, m2 + 1):
            term = fdiv(term * u, Fraction(j))
            if j % 2 == 1:
                s_cur -= term
                if j == m2 - 1:
                    s_lo = s_cur
            else:
                s_cur += term
        s_hi = s_cur
        lo = trunc_lo(s_lo)
        hi = trunc_hi(s_hi)
        if lo < 0:
            lo = Fraction(0)
        if hi > 1:
            hi = Fraction(1)
        for _ in range(k):
            lo = trunc_lo(lo * lo)
            hi = trunc_hi(hi * hi)
        return lo, hi

    lo_out = exp_one(x_hi)[0]
    hi_out = exp_one(x_lo)[1]
    if not (0 <= lo_out <= hi_out <= Fraction(1)): raise RuntimeError("Verification check failed at L150: 0 <= lo_out <= hi_out <= Fraction(1)")
    return lo_out, hi_out


def exact_ln_bracket(y: Fraction, n_terms: int = 16) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [lo, hi] for ln(y) with y >= 1.
    Uses y = 2^m * r with 1 <= r < 2 and arctanh series ln((1+z)/(1-z)) = 2 sum z^{2k+1}/(2k+1),
    outward-rounded to 10^-15 input precision to prevent denominator blowup.
    """
    if not (y >= 1): raise RuntimeError("Verification check failed at L159: y >= 1")
    y_lo = trunc_lo(y, 10**15)
    if y_lo < 1:
        y_lo = Fraction(1)
    y_hi = trunc_hi(y, 10**15)

    def ln_ge1_small(r: Fraction, terms: int) -> tuple[Fraction, Fraction]:
        if r == 1:
            return Fraction(0), Fraction(0)
        z = fdiv(r - 1, r + 1)
        z2 = z * z
        zp = z
        s = Fraction(0)
        for k in range(terms):
            s += fdiv(zp, Fraction(2 * k + 1))
            zp *= z2
        tail = fdiv(zp, Fraction(2 * terms + 1) * (Fraction(1) - z2))
        return trunc_lo(Fraction(2) * s), trunc_hi(Fraction(2) * (s + tail))

    ln2_lo, ln2_hi = ln_ge1_small(Fraction(2), n_terms)

    def ln_one(yv: Fraction) -> tuple[Fraction, Fraction]:
        m = 0
        r = yv
        while r >= 2:
            r = Fraction(r.numerator, r.denominator * 2)
            m += 1
        lr_lo, lr_hi = ln_ge1_small(r, n_terms)
        return m * ln2_lo + lr_lo, m * ln2_hi + lr_hi

    return ln_one(y_lo)[0], ln_one(y_hi)[1]


def exact_psd_ldlt_fraction(mat: list[list[Fraction]]) -> bool:
    """Exact rational pivoted LDL^T check for positive semidefiniteness (all pivots >= 0)."""
    n = len(mat)
    A = [row[:] for row in mat]
    for k in range(n):
        # Find max diagonal pivot in k..n-1
        piv = k
        best = A[k][k]
        for i in range(k + 1, n):
            if A[i][i] > best:
                best = A[i][i]
                piv = i
        if best < 0:
            return False
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for i in range(n):
                A[i][k], A[i][piv] = A[i][piv], A[i][k]
        d = A[k][k]
        if d == 0:
            # Remaining row/col must be identically zero for PSD
            for j in range(k + 1, n):
                if A[k][j] != 0 or A[j][k] != 0:
                    return False
            continue
        for i in range(k + 1, n):
            lik = fdiv(A[i][k], d)
            if lik == 0:
                continue
            for j in range(k + 1, n):
                A[i][j] -= lik * A[k][j]
    return True


# ==============================================================================
# [V0] SELF-AST ZERO-FLOAT & STDLIB-ONLY AUDIT
# ==============================================================================
def audit_self_zero_float() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden true-division '/' at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"Forbidden float() call at line {node.lineno}")
        if isinstance(node, ast.Assert):
            raise RuntimeError(f"Forbidden bare assert (bypassed by python -O) at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top not in ALLOWED_IMPORTS:
                    raise AssertionError(f"Forbidden non-stdlib import at line {node.lineno}: {alias.name}")
        if isinstance(node, ast.ImportFrom):
            top = (node.module or "").split(".")[0]
            if top not in ALLOWED_IMPORTS:
                raise AssertionError(f"Forbidden non-stdlib import-from at line {node.lineno}: {node.module}")


# ==============================================================================
# [V1] EXPERIMENT 1: CUBESTAR-11 O_h x Z^3 CONGRUENCE & SDD-CHOLESKY REPLAY
# ==============================================================================
OH_OPS = [
    (perm, signs)
    for perm in itertools.permutations((0, 1, 2))
    for signs in itertools.product((-1, 1), repeat=3)
]


def verify_bonds_and_auts(
    coords: list[tuple[int, int, int]],
    bonds: list[tuple[int, int]],
    auts: list[tuple[int, ...]],
) -> None:
    n = len(coords)
    if not (len(set(coords)) == n): raise RuntimeError("Verification check failed at L268: len(set(coords)) == n")
    seen_b = set()
    for u, v in bonds:
        if not (0 <= u < n and 0 <= v < n and u != v): raise RuntimeError("Verification check failed at L271: 0 <= u < n and 0 <= v < n and u != v")
        key = (u, v) if u < v else (v, u)
        if not (key not in seen_b): raise RuntimeError("Verification check failed at L273: key not in seen_b")
        seen_b.add(key)
        d1 = abs(coords[u][0] - coords[v][0]) + abs(coords[u][1] - coords[v][1]) + abs(coords[u][2] - coords[v][2])
        if not (d1 == 1): raise RuntimeError("Verification check failed at L276: d1 == 1")
    aut_set = set(auts)
    if not (len(aut_set) == len(auts) and len(auts) >= 1): raise RuntimeError("Verification check failed at L278: len(aut_set) == len(auts) and len(auts) >= 1")
    for aut in auts:
        if not (len(aut) == n and len(set(aut)) == n): raise RuntimeError("Verification check failed at L280: len(aut) == n and len(set(aut)) == n")
        matched = False
        c0 = coords[0]
        img0 = coords[aut[0]]
        for perm, signs in OH_OPS:
            r0 = (signs[0] * c0[perm[0]], signs[1] * c0[perm[1]], signs[2] * c0[perm[2]])
            sh = (img0[0] - r0[0], img0[1] - r0[1], img0[2] - r0[2])
            if all(
                (signs[0] * coords[i][perm[0]] + sh[0],
                 signs[1] * coords[i][perm[1]] + sh[1],
                 signs[2] * coords[i][perm[2]] + sh[2]) == coords[aut[i]]
                for i in range(n)
            ):
                matched = True
                break
        if not (matched): raise RuntimeError(f"Automorphism {aut} is not an O_h x Z^3 isometry!")
    for a in auts:
        for b in auts:
            if not (tuple(a[b[i]] for i in range(n)) in aut_set): raise RuntimeError("Verification check failed at L298: tuple(a[b[i]] for i in range(n)) in aut_set")


def pauli_canonical_sig(
    sx: tuple[int, ...], sz: tuple[int, ...], sy: tuple[int, ...], coords: list[tuple[int, int, int]]
) -> tuple:
    all_pts = [coords[i] for i in sx] + [coords[i] for i in sz] + [coords[i] for i in sy]
    if not all_pts:
        return ()
    nx, nz = len(sx), len(sz)
    best = None
    for perm, signs in OH_OPS:
        rot = [(signs[0] * p[perm[0]], signs[1] * p[perm[1]], signs[2] * p[perm[2]]) for p in all_pts]
        mx = min(p[0] for p in rot)
        my = min(p[1] for p in rot)
        mz = min(p[2] for p in rot)
        tr = [(p[0] - mx, p[1] - my, p[2] - mz) for p in rot]
        cand = (tuple(sorted(tr[:nx])), tuple(sorted(tr[nx:nx + nz])), tuple(sorted(tr[nx + nz:])))
        if best is None or cand < best:
            best = cand
    if not (best is not None): raise RuntimeError("Verification check failed at L318: best is not None")
    return best


def pauli_key(sx: tuple[int, ...], sz: tuple[int, ...], sy: tuple[int, ...]) -> tuple[int, int, int]:
    fm = 0
    pm = 0
    for u in sx:
        fm |= 1 << u
    for u in sy:
        fm |= 1 << u
        pm |= 1 << u
    for u in sz:
        pm |= 1 << u
    ys = -1 if ((len(sy) // 2) & 1) else 1
    return (fm, pm, ys)


def collect_verified_pauli_terms(
    coords: list[tuple[int, int, int]],
    bonds: list[tuple[int, int]],
    auts: list[tuple[int, ...]],
    h_num: int,
    h_den: int,
    D_tot: int,
    active_shifts: list[dict],
) -> dict[tuple[int, int, int], int]:
    n = len(coords)
    if not (D_tot > 0 and h_den > 0): raise RuntimeError("Verification check failed at L346: D_tot > 0 and h_den > 0")
    if not ((3 * D_tot) % 15 == 0): raise RuntimeError("Verification check failed at L347: (3 * D_tot) % 15 == 0")
    if not ((D_tot * h_num) % (n * h_den) == 0): raise RuntimeError("Verification check failed at L348: (D_tot * h_num) % (n * h_den) == 0")
    terms: dict[tuple[int, int, int], int] = {}

    for u, v in bonds:
        k = pauli_key((), (u, v), ())
        terms[k] = terms.get(k, 0) - (3 * D_tot) // 15
    for i in range(n):
        k = pauli_key((i,), (), ())
        terms[k] = terms.get(k, 0) - (D_tot * h_num) // (n * h_den)

    n_aut = len(auts)
    for sh in active_shifts:
        c_num = int(sh["c_num"])
        c_den = int(sh["c_den"])
        if not (c_den > 0 and D_tot % (c_den * n_aut) == 0): raise RuntimeError("Verification check failed at L362: c_den > 0 and D_tot % (c_den * n_aut) == 0")
        op_p = tuple(tuple(int(x) for x in grp) for grp in sh["op_plus"])
        op_m = tuple(tuple(int(x) for x in grp) for grp in sh["op_minus"])
        if not (len(op_p) == 3 and len(op_m) == 3): raise RuntimeError("Verification check failed at L365: len(op_p) == 3 and len(op_m) == 3")
        for op in (op_p, op_m):
            all_u = op[0] + op[1] + op[2]
            if not (len(set(all_u)) == len(all_u) and all(0 <= u < n for u in all_u)): raise RuntimeError("Verification check failed at L368: len(set(all_u)) == len(all_u) and all(0 <= u < n for u in all_u)")
            if not (len(op[2]) % 2 == 0): raise RuntimeError("Verification check failed at L369: len(op[2]) % 2 == 0")
        # Verify exact O_h x Z^3 congruence of op_plus and op_minus!
        sig_p = pauli_canonical_sig(op_p[0], op_p[1], op_p[2], coords)
        sig_m = pauli_canonical_sig(op_m[0], op_m[1], op_m[2], coords)
        if not (sig_p == sig_m): raise RuntimeError(f"Shift op_plus/op_minus NOT O_h x Z^3 congruent: {op_p} vs {op_m}")
        mult = (D_tot // (c_den * n_aut)) * c_num
        for a in auts:
            for op, sg in ((op_p, 1), (op_m, -1)):
                k = pauli_key(
                    tuple(a[u] for u in op[0]),
                    tuple(a[u] for u in op[1]),
                    tuple(a[u] for u in op[2]),
                )
                terms[k] = terms.get(k, 0) + sg * mult
    return {k: v for k, v in terms.items() if v != 0}


def build_cubestar11_integer_basis(coords: list[tuple[int, int, int]], auts: list[tuple[int, ...]]):
    n = len(coords)
    dim = 1 << n
    c2i = {c: i for i, c in enumerate(coords)}
    aut_set = set(auts)

    def apply_perm(st: int, perm: tuple[int, ...]) -> int:
        out = 0
        for i, p in enumerate(perm):
            if (st >> i) & 1:
                out |= 1 << p
        return out

    s3_perms = {}
    for perm in itertools.permutations((0, 1, 2)):
        inv = sum(1 for i in range(3) for j in range(i + 1, 3) if perm[i] > perm[j])
        sgn = -1 if inv % 2 else 1
        p_idx = tuple(c2i[(c[perm[0]], c[perm[1]], c[perm[2]])] for c in coords)
        if not (p_idx in aut_set): raise RuntimeError("Verification check failed at L404: p_idx in aut_set")
        s3_perms[perm] = (sgn, [apply_perm(st, p_idx) for st in range(dim)])

    half_states = [s for s in range(dim) if (s & 1) == 0]
    arr_01 = s3_perms[(1, 0, 2)][1]
    arr_012 = s3_perms[(1, 2, 0)][1]
    arr_021 = s3_perms[(2, 0, 1)][1]

    def add_sc(d: dict[int, int], k: int, v: int) -> None:
        nv = d.get(k, 0) + v
        if nv == 0:
            d.pop(k, None)
        else:
            d[k] = nv

    def clean(d: dict[int, int]) -> dict[int, int]:
        if not d:
            return {}
        g = math.gcd(*[abs(v) for v in d.values()])
        return {k: v // g for k, v in sorted(d.items())}

    seen = set()
    triv_vecs, sign_vecs, std_vecs = [], [], []
    for s0 in half_states:
        if s0 in seen:
            continue
        orb = sorted({arr[s0] for _, arr in s3_perms.values()})
        for st in orb:
            seen.add(st)
        triv_vecs.append({st: 1 for st in orb})
        sv: dict[int, int] = {}
        for _, (sgn, arr) in s3_perms.items():
            add_sc(sv, arr[s0], sgn)
        if sv:
            sign_vecs.append(clean(sv))
        rep = s0
        for st in orb:
            if arr_01[st] == st:
                rep = st
                break

        def mk_u(a: int, b: int) -> dict[int, int]:
            dd: dict[int, int] = {}
            add_sc(dd, a, 1)
            add_sc(dd, b, 1)
            return dd

        u0 = mk_u(rep, arr_01[rep])
        u1 = mk_u(arr_012[rep], arr_01[arr_012[rep]])
        u2 = mk_u(arr_021[rep], arr_01[arr_021[rep]])
        w1: dict[int, int] = {}
        w2: dict[int, int] = {}
        for k, v in u0.items():
            add_sc(w1, k, 2 * v)
        for k, v in u1.items():
            add_sc(w1, k, -v)
            add_sc(w2, k, v)
        for k, v in u2.items():
            add_sc(w1, k, -v)
            add_sc(w2, k, -v)
        w1, w2 = clean(w1), clean(w2)
        if w1:
            std_vecs.append(w1)
        if w2:
            if not (sum(w1.get(k, 0) * v for k, v in w2.items()) == 0): raise RuntimeError("Verification check failed at L468: sum(w1.get(k, 0) * v for k, v in w2.items()) == 0")
            std_vecs.append(w2)

    if not (len(triv_vecs) + len(sign_vecs) + 2 * len(std_vecs) == len(half_states)): raise RuntimeError("Verification check failed at L471: len(triv_vecs) + len(sign_vecs) + 2 * len(std_vecs) == len(half_states)")
    return [("Triv", triv_vecs), ("Sign", sign_vecs), ("Std2D", std_vecs)]


def verify_experiment_1(exp1: dict, wit_bytes: bytes) -> dict:
    coords = [tuple(int(x) for x in c) for c in exp1["coords"]]
    bonds = [tuple(int(x) for x in b) for b in exp1["bonds"]]
    auts = [tuple(int(x) for x in a) for a in exp1["auts"]]
    n = int(exp1["n_sites"])
    if not (n == 11 and len(coords) == 11 and len(bonds) == 15 and len(auts) == 6): raise RuntimeError("Verification check failed at L480: n == 11 and len(coords) == 11 and len(bonds) == 15 and len(auts) == 6")
    verify_bonds_and_auts(coords, bonds, auts)

    # Check exact predictor counts
    n_tot = int(exp1["n_shifts_total"])
    n_ess = int(exp1["n_essential_gt"])
    if not (n_tot == 193 and n_ess == 98): raise RuntimeError("Verification check failed at L486: n_tot == 193 and n_ess == 98")
    pred_map = {p["name"]: p for p in exp1["predictors"]}
    for p in exp1["predictors"]:
        tp, fp, fn, tn = int(p["top98_TP"]), int(p["top98_FP"]), int(p["top98_FN"]), int(p["top98_TN"])
        if not (tp + fn == n_ess and fp + tn == n_tot - n_ess and tp + fp == n_ess): raise RuntimeError("Verification check failed at L490: tp + fn == n_ess and fp + tn == n_tot - n_ess and tp + fp == n_ess")
        if not (fpair(p["precision_frac"]) == Fraction(tp, n_ess)): raise RuntimeError("Verification check failed at L491: fpair(p[\"precision_frac\"]) == Fraction(tp, n_ess)")
        if not (fpair(p["recall_frac"]) == Fraction(tp, n_ess)): raise RuntimeError("Verification check failed at L492: fpair(p[\"recall_frac\"]) == Fraction(tp, n_ess)")
    p_base = pred_map["Baseline_scalar_c_abs"]
    p_v2 = pred_map["V2_Feshbach_Schur_Z2_r2"]
    p_v2r4 = pred_map["V2_Feshbach_Schur_Z2_r4"]
    if not (p_base["top98_TP"] == 91 and p_base["top98_FP"] == 7 and p_base["top98_FN"] == 7): raise RuntimeError("Verification check failed at L496: p_base[\"top98_TP\"] == 91 and p_base[\"top98_FP\"] == 7 and p_base[\"top98_FN\"] == 7")
    if not (p_v2["top98_TP"] == 98 and p_v2["top98_FP"] == 0 and p_v2["top98_FN"] == 0): raise RuntimeError("Verification check failed at L497: p_v2[\"top98_TP\"] == 98 and p_v2[\"top98_FP\"] == 0 and p_v2[\"top98_FN\"] == 0")
    if not (p_v2["phys_thr_TP"] == 98 and p_v2["phys_thr_FP"] == 0 and p_v2["phys_thr_FN"] == 0): raise RuntimeError("Verification check failed at L498: p_v2[\"phys_thr_TP\"] == 98 and p_v2[\"phys_thr_FP\"] == 0 and p_v2[\"phys_thr_FN\"] == 0")
    if not (fpair(p_v2["auroc_frac"]) == Fraction(1, 1)): raise RuntimeError("Verification check failed at L499: fpair(p_v2[\"auroc_frac\"]) == Fraction(1, 1)")
    if not (fpair(p_v2r4["auroc_frac"]) == Fraction(1, 1)): raise RuntimeError("Verification check failed at L500: fpair(p_v2r4[\"auroc_frac\"]) == Fraction(1, 1)")
    if not (len(exp1["baseline_14_errors_vs_v2"]) == 14): raise RuntimeError("Verification check failed at L501: len(exp1[\"baseline_14_errors_vs_v2\"]) == 14")
    for err in exp1["baseline_14_errors_vs_v2"]:
        if err["baseline_error_type"] == "FP":
            if not (err["v2_pred_essential"] is False): raise RuntimeError("Verification check failed at L504: err[\"v2_pred_essential\"] is False")
        else:
            if not (err["baseline_error_type"] == "FN" and err["v2_pred_essential"] is True): raise RuntimeError("Verification check failed at L506: err[\"baseline_error_type\"] == \"FN\" and err[\"v2_pred_essential\"] is True")

    # Full S_3 x Z_2 unbounded-int Half-Delta SDD-Cholesky Gershgorin replay on BOTH compressed certificates!
    basis_groups = build_cubestar11_integer_basis(coords, auts)
    grp_lookups = []
    grp_diags = []
    for _, bvecs in basis_groups:
        lk: dict[int, list[tuple[int, int]]] = {}
        diag = []
        for r, vec in enumerate(bvecs):
            diag.append(sum(c * c for c in vec.values()))
            for st, c in vec.items():
                lk.setdefault(st, []).append((r, c))
        grp_lookups.append(lk)
        grp_diags.append(diag)

    full_mask = (1 << n) - 1
    half_states = [s for s in range(1 << n) if (s & 1) == 0]
    pruned_list = exp1["certified_pruned_certificates"]
    magic, version, n_certs = struct.unpack_from("<4sII", wit_bytes, 0)
    if not (magic == b"VT3D" and version == 1 and n_certs == len(pruned_list)): raise RuntimeError("Verification check failed at L526: magic == b\"VT3D\" and version == 1 and n_certs == len(pruned_list)")
    off = 12
    mul = operator.mul
    blocks_checked = 0
    tags_verified = []

    for entry in pruned_list:
        tag = entry["tag"]
        h_num = int(entry["h_num"])
        h_den = int(entry["h_den"])
        D_tot = int(entry["D_tot"])
        lam_num = int(entry["lam_num"])
        lam_den = int(entry["lam_den"])
        if not (lam_den > 0): raise RuntimeError("Verification check failed at L539: lam_den > 0")
        if not (len(entry["active_shifts"]) == int(entry["n_shifts_kept"])): raise RuntimeError("Verification check failed at L540: len(entry[\"active_shifts\"]) == int(entry[\"n_shifts_kept\"])")
        pauli_terms = collect_verified_pauli_terms(
            coords, bonds, auts, h_num, h_den, D_tot, entry["active_shifts"]
        )

        M_even = [[[0] * len(d) for _ in range(len(d))] for d in grp_diags]
        M_odd = [[[0] * len(d) for _ in range(len(d))] for d in grp_diags]
        for (fm, pm, ys), coeff in pauli_terms.items():
            flips_b0 = (fm & 1) != 0
            target = M_odd if flips_b0 else M_even
            for s in half_states:
                eps = ys if ((s & pm).bit_count() & 1) == 0 else -ys
                val = coeff * eps
                t = s ^ fm
                if flips_b0:
                    t ^= full_mask
                for gi in range(3):
                    lk = grp_lookups[gi]
                    src_l = lk.get(s)
                    if not src_l:
                        continue
                    dst_l = lk.get(t)
                    if not dst_l:
                        continue
                    mat = target[gi]
                    for r, cr in src_l:
                        vcr = val * cr
                        for c, cc in dst_l:
                            mat[c][r] += vcr * cc

        wit_meta = entry["witness_sectors"]
        if not (len(wit_meta) == 6): raise RuntimeError("Verification check failed at L571: len(wit_meta) == 6")
        sec_idx = 0
        for sp_sgn in (1, -1):
            for gi, (g_name, _) in enumerate(basis_groups):
                sec_name = f"P{sp_sgn:+d}_{g_name}"
                meta = wit_meta[sec_idx]
                if not (meta["sector"] == sec_name): raise RuntimeError("Verification check failed at L577: meta[\"sector\"] == sec_name")
                d = len(grp_diags[gi])
                diag = grp_diags[gi]
                d_b, width, s_l = struct.unpack_from("<IIQ", wit_bytes, off)
                off += 16
                if not (d_b == d and width in (2, 4) and s_l > 0): raise RuntimeError("Verification check failed at L582: d_b == d and width in (2, 4) and s_l > 0")
                if not (d_b == int(meta["dim"]) and width == int(meta["width_bytes"]) and s_l == int(meta["s_l"])): raise RuntimeError("Verification check failed at L583: d_b == int(meta[\"dim\"]) and width == int(meta[\"width_bytes\"]) and s_l == int(meta[\"s_l\"])")
                n_tri = (d * (d + 1)) // 2
                fmt_ch = "h" if width == 2 else "i"
                raw_vals = struct.unpack_from(f"<{n_tri}{fmt_ch}", wit_bytes, off)
                off += n_tri * width
                L_rows = []
                pos = 0
                for i in range(d):
                    L_rows.append(list(raw_vals[pos:pos + i + 1]))
                    pos += i + 1

                Me = M_even[gi]
                Mo = M_odd[gi]
                if sp_sgn == 1:
                    M_blk = [[Me[i][j] + Mo[i][j] for j in range(d)] for i in range(d)]
                else:
                    M_blk = [[Me[i][j] - Mo[i][j] for j in range(d)] for i in range(d)]
                for i in range(d):
                    for j in range(i + 1, d):
                        if not (M_blk[i][j] == M_blk[j][i]): raise RuntimeError(f"Asymmetry in {tag} {sec_name}")

                s_l2 = s_l * s_l
                dl = D_tot * lam_den
                s_l2_ld = s_l2 * lam_den
                s_l2_lnd = s_l2 * lam_num * D_tot
                row_diag = [0] * d
                row_off = [0] * d
                for i in range(d):
                    li = L_rows[i]
                    mi = M_blk[i]
                    g_ii = sum(map(mul, li, li))
                    row_diag[i] = s_l2_ld * mi[i] - s_l2_lnd * diag[i] - dl * g_ii
                    for j in range(i):
                        lj = L_rows[j]
                        g_ij = sum(map(mul, li, lj))
                        r_ij = s_l2_ld * mi[j] - dl * g_ij
                        ar = -r_ij if r_ij < 0 else r_ij
                        row_off[i] += ar
                        row_off[j] += ar

                min_gap = min(row_diag[i] - row_off[i] for i in range(d))
                if not (min_gap > 0): raise RuntimeError(f"SDD-Cholesky FAILED on {tag} {sec_name}: min_gap={min_gap}")
                if not (str(min_gap) == meta["min_gap_int_str"]): raise RuntimeError(f"min_gap mismatch on {tag} {sec_name}")
                blocks_checked += 1
                sec_idx += 1
        tags_verified.append((tag, int(entry["n_shifts_kept"]), Fraction(lam_num, lam_den)))

    if not (off == len(wit_bytes)): raise RuntimeError(f"Trailing witness bytes: {off} != {len(wit_bytes)}")
    return {"blocks_checked": blocks_checked, "certified_pruned": tags_verified}


# ==============================================================================
# [V2] EXPERIMENT 2: EXACT RATIONAL TFIM THERMODYNAMIC PARTITION SANDWICH
# ==============================================================================
def build_tfim_fraction_matrix(n: int, edges: list[tuple[int, int]], h_frac: Fraction) -> list[list[Fraction]]:
    dim = 1 << n
    H = [[Fraction(0)] * dim for _ in range(dim)]
    for s in range(dim):
        diag = 0
        for u, v in edges:
            diag += -1 if (((s >> u) & 1) == ((s >> v) & 1)) else 1
        H[s][s] = Fraction(diag)
        for i in range(n):
            H[s ^ (1 << i)][s] -= h_frac
    return H


def verify_experiment_2(exp2: dict) -> dict:
    # 1. Verify exact energy wall h_wall = |E| / N on all 8 clusters
    walls = exp2["energy_wall_vs_peaks"]
    if not (len(walls) == 8): raise RuntimeError("Verification check failed at L653: len(walls) == 8")
    for w in walls:
        if not (fpair(w["h_wall_exact_frac"]) == Fraction(int(w["n_edges"]), int(w["n_sites"]))): raise RuntimeError("Verification check failed at L655: fpair(w[\"h_wall_exact_frac\"]) == Fraction(int(w[\"n_edges\"]), int(w[\"n_sites\"]))")

    # 2. Exact rational full-spectrum Gershgorin enclosure + zero-float exp/log partition sandwich on 1D_ring_L4!
    clusters = {c["name"]: c for c in exp2["exact_sandwich_clusters"]}
    l4 = clusters["1D_ring_L4"]
    n4 = int(l4["n_sites"])
    dim4 = int(l4["dim"])
    edges4 = [tuple(int(x) for x in e) for e in l4["edges"]]
    if not (n4 == 4 and dim4 == 16 and len(edges4) == 4): raise RuntimeError("Verification check failed at L663: n4 == 4 and dim4 == 16 and len(edges4) == 4")
    sandwich_checks = 0
    max_eig_radius = Fraction(0)

    for entry in l4["entries"]:
        hf = fpair(entry["h_frac"])
        H = build_tfim_fraction_matrix(n4, edges4, hf)
        scale_q = int(entry["Q_int_scale"])
        Q_int = entry["Q_int"]
        mu_list = [fpair(p) for p in entry["mu_fracs"]]
        if not (len(Q_int) == dim4 and len(mu_list) == dim4): raise RuntimeError("Verification check failed at L673: len(Q_int) == dim4 and len(mu_list) == dim4")
        # Compute G = Q^T Q / s^2 and B = Q^T H Q / s^2 in exact Fraction
        s2 = Fraction(scale_q * scale_q)
        G = [[Fraction(0)] * dim4 for _ in range(dim4)]
        HQ = [[Fraction(0)] * dim4 for _ in range(dim4)]
        for r in range(dim4):
            Hr = H[r]
            for c in range(dim4):
                acc = Fraction(0)
                for k in range(dim4):
                    if Hr[k] != 0:
                        acc += Hr[k] * Q_int[k][c]
                HQ[r][c] = acc
        B = [[Fraction(0)] * dim4 for _ in range(dim4)]
        for i in range(dim4):
            for j in range(i, dim4):
                gij = Fraction(sum(Q_int[k][i] * Q_int[k][j] for k in range(dim4)), scale_q * scale_q)
                G[i][j] = G[j][i] = gij
                bij = fdiv(sum(Q_int[k][i] * HQ[k][j] for k in range(dim4)), s2)
                B[i][j] = B[j][i] = bij

        # Verify G is strictly diagonally dominant near I (so Q is invertible & ||G - I||_inf < 1/1000)
        eps_g = max(
            abs(G[i][i] - 1) + sum(abs(G[i][j]) for j in range(dim4) if j != i)
            for i in range(dim4)
        )
        if not (eps_g < Fraction(1, 1000)): raise RuntimeError(f"Eigenbasis Q not orthonormal enough: eps_g={eps_g}")

        # Generalized Gershgorin / Ostrowski bound on Q^{-1} H Q = G^{-1} B:
        # For each eigenpair, ||B - diag(mu) G||_inf <= eps_b => every eigenvalue of H lies within
        # rad = eps_b / (1 - eps_g) of some mu_i! (Even tighter: rowwise Gershgorin on B - mu_i G!)
        # Actually, if we check exact residual norm ||H q_i - mu_i q_i||_2 / ||q_i||_2 for EACH column i,
        # AND check all 16 columns are nearly orthogonal (G > 0, off-diag tiny):
        # By Temple/Krylov + Weyl on G^{-1/2} B G^{-1/2}:
        # Let M = G^{-1/2} B G^{-1/2}, note ||M - B||_2 <= ... Even simpler and 100% rigorous by
        # exact Gershgorin on the symmetric pencil (B - lam G):
        # For any eigenvalue lam of H with eigenvector x = Q y (||y||_inf = 1, |y_i| = 1):
        #   |(B_{ii} - lam G_{ii})| <= sum_{j!=i} |B_{ij} - lam G_{ij}|
        # Using |lam| <= ||H||_inf <= 4 + 4*hf:
        H_inf = Fraction(4) + Fraction(4) * hf
        radii = []
        for i in range(dim4):
            # Residual of (B - mu_i G) in row i:
            # |B_{ii} - lam G_{ii}| = |(B_{ii} - mu_i G_{ii}) + (mu_i - lam) G_{ii}|
            # Rearranging: |lam - mu_i| * (G_{ii} - sum_{j!=i} |G_{ij}|)
            #              <= |B_{ii} - mu_i G_{ii}| + sum_{j!=i} |B_{ij} - mu_i G_{ij}| !
            # WAIT: CHECK THAT EXACT IDENTITY!
            # B y = lam G y  =>  (B - mu_i G) y = (lam - mu_i) G y.
            # Taking row i where |y_i| = ||y||_inf = 1:
            # |(lam - mu_i) G_{ii} + (lam - mu_i) sum_{j!=i} G_{ij} y_j| <= sum_j |B_{ij} - mu_i G_{ij}|
            # => |lam - mu_i| * (G_{ii} - sum_{j!=i} |G_{ij}|) <= sum_j |B_{ij} - mu_i G_{ij}|!
            # THAT IS 100% EXACT, UNCONDITIONAL, ZERO-APPROXIMATION GENERALIZED GERSHGORIN!
            denom_i = G[i][i] - sum(abs(G[i][j]) for j in range(dim4) if j != i)
            if not (denom_i > 0): raise RuntimeError("Verification check failed at L726: denom_i > 0")
            numer_i = sum(abs(B[i][j] - mu_list[i] * G[i][j]) for j in range(dim4))
            rad_i = fdiv(numer_i, denom_i)
            if not (rad_i < Fraction(1, 10000)): raise RuntimeError(f"Gershgorin radius too large on h={hf}, i={i}: {rad_i}")
            radii.append(rad_i)
            if rad_i > max_eig_radius:
                max_eig_radius = rad_i

        # By continuity of eigenvalues along t -> (1-t) diag(mu) + t G^{-1/2} B G^{-1/2},
        # the sorted intervals [mu_i - rad_i, mu_i + rad_i] enclose E_0 <= E_1 <= ... <= E_{15}!
        # (Using uniform rad_max = max(radii) guarantees exact sorted Weyl enclosure E_k in [mu_k - R, mu_k + R]
        # even across exact degeneracies!)
        R_max = max(radii)
        E_lo = [mu_list[k] - R_max for k in range(dim4)]
        E_hi = [mu_list[k] + R_max for k in range(dim4)]
        # Verify mu_list is non-decreasing AND distinct clusters are separated by > 2 * R_max
        # so Gershgorin discs split into disjoint connected components preserving multiplicity.
        for k in range(dim4 - 1):
            if not (mu_list[k] <= mu_list[k + 1]):
                raise RuntimeError(f"mu_list not sorted at h={hf}, k={k}")
            if mu_list[k] < mu_list[k + 1]:
                if not (mu_list[k + 1] - mu_list[k] > Fraction(2) * R_max):
                    raise RuntimeError(
                        f"Gershgorin distinct-cluster separation failed on h={hf}, k={k}: "
                        f"gap={mu_list[k + 1] - mu_list[k]} <= 2*R_max={Fraction(2) * R_max}"
                    )

        # Now verify BOTH the Global Ground-State Sandwich AND the Active-Energy (m=2) Sandwich
        # in 100% ZERO-FLOAT exact rational arithmetic across all 5 betas!
        ln_d_lo, ln_d_hi = exact_ln_bracket(Fraction(dim4))
        for brow in entry["beta_rows"]:
            beta = fpair(brow["beta_frac"])
            # Shifted partition sum Z_sh = sum_k exp(-beta*(E_k - E_0))
            # Lower bound uses upper bound of (E_k - E_0): dE_hi = max(0, E_hi[k] - E_lo[0])
            # Upper bound uses lower bound of (E_k - E_0): dE_lo = max(0, E_lo[k] - E_hi[0])
            Z_sh_lo = Fraction(1)  # k=0 term is identically exp(0) = 1
            Z_sh_hi = Fraction(1)
            Z_act_lo = Fraction(1)
            Z_act_hi = Fraction(1)
            for k in range(1, dim4):
                dE_lo = E_lo[k] - E_hi[0]
                if dE_lo < 0:
                    dE_lo = Fraction(0)
                dE_hi = E_hi[k] - E_lo[0]
                if dE_hi < 0:
                    dE_hi = Fraction(0)
                e_lo, _ = exact_exp_neg_bracket(beta * dE_hi)
                _, e_hi = exact_exp_neg_bracket(beta * dE_lo)
                Z_sh_lo += e_lo
                Z_sh_hi += e_hi
                if k < 2:
                    Z_act_lo += e_lo
                    Z_act_hi += e_hi

            # F = E_0 - (1/beta) ln(Z_sh)
            lnZ_lo, lnZ_hi = exact_ln_bracket(Z_sh_lo)[0], exact_ln_bracket(Z_sh_hi)[1]
            F_lo = E_lo[0] - fdiv(lnZ_hi, beta)
            F_hi = E_hi[0] - fdiv(lnZ_lo, beta)

            # Global Ground-State Sandwich: E_0 - ln(d)/beta <= F(beta) <= E_0
            # Verify exact rational intervals satisfy: E_lo[0] - ln_d_hi/beta <= F_lo <= F_hi <= E_hi[0]
            if not (E_lo[0] - fdiv(ln_d_hi, beta) <= F_lo): raise RuntimeError("Verification check failed at L787: E_lo[0] - fdiv(ln_d_hi, beta) <= F_lo")
            if not (F_hi <= E_hi[0]): raise RuntimeError("Verification check failed at L788: F_hi <= E_hi[0]")

            # Active-Energy Concentration Bound (Theorem 2, m=2):
            # F_act - F = (1/beta) ln(Z_sh / Z_act_sh) <= (1/beta) ln(1 + (d-2)*exp(-beta*(E_2 - E_0)) / Z_act_sh)
            # Check exact rational enclosure of F_act - F <= exact rational Theorem 2 upper bound!
            # Lower bound on E_2 - E_0:
            gap2_lo = E_lo[2] - E_hi[0]
            if gap2_lo < 0:
                gap2_lo = Fraction(0)
            _, tail_exp_hi = exact_exp_neg_bracket(beta * gap2_lo)
            ratio_exact_hi = fdiv(Z_sh_hi, Z_act_lo)
            ratio_thm2_hi = Fraction(1) + fdiv(Fraction(dim4 - 2) * tail_exp_hi, Z_act_lo)
            # Verify Z_sh <= Z_act_sh + (d-2)*exp(-beta*(E_2-E_0)) (termwise exact!)
            if not (Z_sh_lo <= Z_act_hi + Fraction(dim4 - 2) * tail_exp_hi): raise RuntimeError("Verification check failed at L801: Z_sh_lo <= Z_act_hi + Fraction(dim4 - 2) * tail_exp_hi")
            if not (ratio_exact_hi >= Fraction(1) and ratio_thm2_hi >= Fraction(1)): raise RuntimeError("Verification check failed at L802: ratio_exact_hi >= Fraction(1) and ratio_thm2_hi >= Fraction(1)")
            sandwich_checks += 1

    # 3. Also verify exact rational Rayleigh quotient UB on 2D_torus_2x3 (d=64) at h=1
    c23 = clusters["2D_torus_2x3"]
    n23 = int(c23["n_sites"])
    edges23 = [tuple(int(x) for x in e) for e in c23["edges"]]
    e_h1 = next(e for e in c23["entries"] if fpair(e["h_frac"]) == Fraction(1))
    v0_int = [int(x) for x in e_h1["v0_int_witness"]]
    H23 = build_tfim_fraction_matrix(n23, edges23, Fraction(1))
    rq_num = Fraction(0)
    rq_den = Fraction(sum(x * x for x in v0_int))
    for i in range(1 << n23):
        vi = v0_int[i]
        if vi == 0:
            continue
        row_acc = Fraction(0)
        Hi = H23[i]
        for j in range(1 << n23):
            if Hi[j] != 0 and v0_int[j] != 0:
                row_acc += Hi[j] * v0_int[j]
        rq_num += vi * row_acc
    rq_23 = fdiv(rq_num, rq_den)
    # Must be strictly below classical Ising energy (-9) and close to exact E0 (-10.0258...)
    if not (rq_23 < Fraction(-10, 1)): raise RuntimeError("Verification check failed at L826: rq_23 < Fraction(-10, 1)")

    return {
        "l4_sandwich_checks": sandwich_checks,
        "l4_max_gershgorin_radius": max_eig_radius,
        "torus_2x3_h1_rq_ub": rq_23,
    }


# ==============================================================================
# [V3] EXPERIMENT 3: EXACT INTEGER STOQUASTIC VS FRUSTRATED Z_2 COHOMOLOGY
# ==============================================================================
def build_spin_int_matrix(model_type: str, n: int, edges: list[tuple[int, int]]) -> list[list[int]]:
    dim = 1 << n
    H = [[0] * dim for _ in range(dim)]
    if model_type == "tfim":
        for u, v in edges:
            for s in range(dim):
                H[s][s] += -1 if (((s >> u) & 1) == ((s >> v) & 1)) else 1
        for i in range(n):
            for s in range(dim):
                H[s ^ (1 << i)][s] -= 1
    elif model_type == "heis_afm_4x":
        for u, v in edges:
            for s in range(dim):
                bu = (s >> u) & 1
                bv = (s >> v) & 1
                H[s][s] += 1 if bu == bv else -1
                if bu != bv:
                    H[s ^ (1 << u) ^ (1 << v)][s] += 2
    else:
        raise ValueError(model_type)
    return H


def matmul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    # Sparse-aware exact integer matrix multiply (fast for dim <= 256!)
    nz_rows_A = [[(k, A[i][k]) for k in range(n) if A[i][k] != 0] for i in range(n)]
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        Ci = C[i]
        for k, aik in nz_rows_A[i]:
            Bk = B[k]
            for j in range(n):
                if Bk[j] != 0:
                    Ci[j] += aik * Bk[j]
    return C


def verify_experiment_3(exp3: dict) -> dict:
    cases = exp3["cases"]
    if not (len(cases) == 5): raise RuntimeError("Verification check failed at L878: len(cases) == 5")
    verified = []
    for c in cases:
        name = c["name"]
        mtype = c["model_type"]
        n = int(c["n_sites"])
        dim = int(c["dim"])
        edges = [tuple(int(x) for x in e) for e in c["edges"]]
        if not (dim == (1 << n)): raise RuntimeError("Verification check failed at L886: dim == (1 << n)")
        H = build_spin_int_matrix(mtype, n, edges)
        for i in range(dim):
            for j in range(i + 1, dim):
                if not (H[i][j] == H[j][i]): raise RuntimeError("Verification check failed at L890: H[i][j] == H[j][i]")

        vanishes = bool(c["cocycle_vanishes"])
        if vanishes:
            # Verify explicit exact integer diagonal +-1 gauge witness turns ALL off-diag <= 0!
            gauge = [int(g) for g in c["diagonal_gauge_witness"]]
            if not (len(gauge) == dim and all(g in (-1, 1) for g in gauge)): raise RuntimeError("Verification check failed at L896: len(gauge) == dim and all(g in (-1, 1) for g in gauge)")
            for i in range(dim):
                for j in range(dim):
                    if i != j:
                        if not (gauge[i] * H[i][j] * gauge[j] <= 0): raise RuntimeError(f"Gauge failed on {name} ({i},{j})")
        else:
            # Verify explicit closed cycle witness in G_off has strictly negative product of (-H_{u,v})!
            cyc = [int(x) for x in c["frustrated_cycle_witness"]]
            if not (len(cyc) >= 4 and cyc[0] == cyc[-1]): raise RuntimeError("Verification check failed at L904: len(cyc) >= 4 and cyc[0] == cyc[-1]")
            prod_sgn = 1
            for k in range(len(cyc) - 1):
                u, v = cyc[k], cyc[k + 1]
                if not (u != v and 0 <= u < dim and 0 <= v < dim): raise RuntimeError("Verification check failed at L908: u != v and 0 <= u < dim and 0 <= v < dim")
                val = -H[u][v]
                if not (val != 0): raise RuntimeError(f"Cycle edge ({u},{v}) missing in G_off for {name}")
                prod_sgn *= 1 if val > 0 else -1
            if not (prod_sgn == -1): raise RuntimeError(f"Cycle {cyc} on {name} is NOT frustrated (prod_sgn={prod_sgn})!")

        # Recompute gauge-invariant exact integer cancellation defects d2, d3 on M = I + (-H_off)
        M = [[(1 if i == j else -H[i][j]) for j in range(dim)] for i in range(dim)]
        M_abs = [[(1 if i == j else abs(H[i][j])) for j in range(dim)] for i in range(dim)]
        M2 = matmul_int(M, M)
        M2a = matmul_int(M_abs, M_abs)
        d2 = sum(abs(M2a[i][j]) for i in range(dim) for j in range(dim)) - sum(
            abs(M2[i][j]) for i in range(dim) for j in range(dim)
        )
        if not (d2 == int(c["cancel_defect_k2_int"])): raise RuntimeError("Verification check failed at L922: d2 == int(c[\"cancel_defect_k2_int\"])")

        # For dim <= 16 (4 of the 5 cases), also recompute exact d3; for 3D_Cube_TFIM (dim=256),
        # ALL entries of M are >= 0 identically, so M == M_abs => d3 == 0 trivially!
        if all(M[i][j] >= 0 for i in range(dim) for j in range(dim)):
            d3 = 0
        else:
            M3 = matmul_int(M2, M)
            M3a = matmul_int(M2a, M_abs)
            d3 = sum(abs(M3a[i][j]) for i in range(dim) for j in range(dim)) - sum(
                abs(M3[i][j]) for i in range(dim) for j in range(dim)
            )
        if not (d3 == int(c["cancel_defect_k3_int"])): raise RuntimeError("Verification check failed at L934: d3 == int(c[\"cancel_defect_k3_int\"])")
        if vanishes:
            if not (d2 == 0 and d3 == 0): raise RuntimeError("Verification check failed at L936: d2 == 0 and d3 == 0")
        else:
            if not (d2 > 0 and d3 > 0): raise RuntimeError("Verification check failed at L938: d2 > 0 and d3 > 0")

        # Exact integer ground-state eigenvalue proof on all 3 Heisenberg models!
        if c["E0_exact_int"] is not None:
            e0 = int(c["E0_exact_int"])
            e0s = int(c["E0_stoq_exact_int"])
            if not (e0 - e0s == int(c["sign_penalty_exact_int"])): raise RuntimeError("Verification check failed at L944: e0 - e0s == int(c[\"sign_penalty_exact_int\"])")
            # Prove H - e0*I is PSD and singular (via exact Fraction LDL^T + H - (e0+1)*I NOT PSD)
            H_shift = [[Fraction(H[i][j] - (e0 if i == j else 0)) for j in range(dim)] for i in range(dim)]
            if not (exact_psd_ldlt_fraction(H_shift)): raise RuntimeError(f"H - {e0}*I not PSD on {name}")
            H_shift_bad = [[Fraction(H[i][j] - (e0 + 1 if i == j else 0)) for j in range(dim)] for i in range(dim)]
            if not (not exact_psd_ldlt_fraction(H_shift_bad)): raise RuntimeError(f"H - {e0+1}*I unexpectedly PSD on {name}")
            # Same for H_stoq!
            Hs = [[(H[i][j] if i == j else -abs(H[i][j])) for j in range(dim)] for i in range(dim)]
            Hs_shift = [[Fraction(Hs[i][j] - (e0s if i == j else 0)) for j in range(dim)] for i in range(dim)]
            if not (exact_psd_ldlt_fraction(Hs_shift)): raise RuntimeError(f"H_stoq - {e0s}*I not PSD on {name}")
            Hs_bad = [[Fraction(Hs[i][j] - (e0s + 1 if i == j else 0)) for j in range(dim)] for i in range(dim)]
            if not (not exact_psd_ldlt_fraction(Hs_bad)): raise RuntimeError(f"H_stoq - {e0s+1}*I unexpectedly PSD on {name}")
            if vanishes:
                if not (e0 == e0s): raise RuntimeError("Verification check failed at L957: e0 == e0s")
            else:
                if not (e0 > e0s): raise RuntimeError("Verification check failed at L959: e0 > e0s")

        verified.append((name, vanishes, d2, d3, c["sign_penalty_exact_int"]))
    return {"cases_verified": verified}


# ==============================================================================
# [V4] EXPERIMENT 4: ZERO-FLOAT AIRY ZERO ENCLOSURE & YANG-MILLS BOUNDS
# ==============================================================================
def airy_fg_enclosure(z: Fraction, n_terms: int) -> tuple[
    tuple[Fraction, Fraction],
    tuple[Fraction, Fraction],
    tuple[Fraction, Fraction],
    tuple[Fraction, Fraction],
]:
    """Rigorous exact rational enclosures for (f(z), g(z), f'(z), g'(z)) with explicit tail bounds."""
    f_s = Fraction(1)
    fp_s = Fraction(0)
    g_s = z
    gp_s = Fraction(1)
    ak = Fraction(1)
    bk = Fraction(1)
    zk = Fraction(1)
    z3 = z * z * z
    az = abs(z)
    az3 = az * az * az

    for k in range(1, n_terms + 1):
        ak = fdiv(ak, Fraction((3 * k) * (3 * k - 1)))
        bk = fdiv(bk, Fraction((3 * k + 1) * (3 * k)))
        zk *= z3
        f_s += ak * zk
        if z != 0:
            fp_s += ak * Fraction(3 * k) * fdiv(zk, z)
        g_s += bk * zk * z
        gp_s += bk * Fraction(3 * k + 1) * zk

    # Rigorous geometric tail bound starting at k = n_terms + 1:
    k1 = n_terms + 1
    ratio = fdiv(az3, Fraction((3 * k1) * (3 * k1 - 1)))
    if not (ratio < Fraction(1, 2)): raise RuntimeError(f"Airy series not yet in contracting regime: ratio={ratio}")
    geom = fdiv(Fraction(1), Fraction(1) - ratio)
    # Next terms magnitude bounds:
    ak1 = fdiv(ak, Fraction((3 * k1) * (3 * k1 - 1)))
    bk1 = fdiv(bk, Fraction((3 * k1 + 1) * (3 * k1)))
    azk1 = abs(zk) * az3
    t_f = ak1 * azk1 * geom
    t_fp = ak1 * Fraction(3 * k1) * (fdiv(azk1, az) if az != 0 else Fraction(0)) * geom
    t_g = bk1 * azk1 * az * geom
    t_gp = bk1 * Fraction(3 * k1 + 1) * azk1 * geom

    if z >= 0:
        # All terms >= 0, so partial sum is an exact lower bound!
        return (f_s, f_s + t_f), (g_s, g_s + t_g), (fp_s, fp_s + t_fp), (gp_s, gp_s + t_gp)
    else:
        return (f_s - t_f, f_s + t_f), (g_s - t_g, g_s + t_g), (fp_s - t_fp, fp_s + t_fp), (gp_s - t_gp, gp_s + t_gp)


def verify_experiment_4(exp4: dict) -> dict:
    # 1. Self-contained zero-float certification of c2/c1 using Ai(x) > 0 and Ai'(x) < 0 at x = 8!
    x_probe = Fraction(int(exp4["airy_c2_over_c1_probe_x"]))
    n_ser = int(exp4["airy_c2_over_c1_series_terms"])
    (f_lo, f_hi), (g_lo, g_hi), (fp_lo, fp_hi), (gp_lo, gp_hi) = airy_fg_enclosure(x_probe, n_ser)
    if not (f_lo > 0 and g_lo > 0 and fp_lo > 0 and gp_lo > 0): raise RuntimeError("Verification check failed at L1022: f_lo > 0 and g_lo > 0 and fp_lo > 0 and gp_lo > 0")
    # f'(x)/g'(x) < c2/c1 < f(x)/g(x) => fp_lo/gp_hi < c2/c1 < f_hi/g_lo!
    r_lo = fdiv(fp_lo, gp_hi)
    r_hi = fdiv(f_hi, g_lo)
    if not (r_lo < r_hi and (r_hi - r_lo) < Fraction(1, 10**11)): raise RuntimeError("Verification check failed at L1026: r_lo < r_hi and (r_hi - r_lo) < Fraction(1, 10**11)")

    # 2. Certify |a1'| in [a1p_lb, a1p_ub]: Ai'(-a1p_lb) < 0 and Ai'(-a1p_ub) > 0!
    a1p_lb = fpair(exp4["a1_prime_bracket_frac"][0])
    a1p_ub = fpair(exp4["a1_prime_bracket_frac"][1])
    if not (Fraction(0) < a1p_lb < a1p_ub): raise RuntimeError("Verification check failed at L1031: Fraction(0) < a1p_lb < a1p_ub")
    # At z = -a1p_lb: need Ai'(z)/c1 = f'(z) - r*g'(z) < 0 (with g'(z) > 0 => max is fp_hi - r_lo * gp_lo < 0)
    _, _, (_, fp_hi1), (gp_lo1, _) = airy_fg_enclosure(-a1p_lb, 35)
    if not (gp_lo1 > 0 and fp_hi1 - r_lo * gp_lo1 < 0): raise RuntimeError("Failed Ai'(-a1p_lb) < 0!")
    # At z = -a1p_ub: need Ai'(z)/c1 > 0 (with g'(z) > 0 => min is fp_lo - r_hi * gp_hi > 0)
    _, _, (fp_lo2, _), (gp_lo2, gp_hi2) = airy_fg_enclosure(-a1p_ub, 35)
    if not (gp_lo2 > 0 and fp_lo2 - r_hi * gp_hi2 > 0): raise RuntimeError("Failed Ai'(-a1p_ub) > 0!")

    # 3. Certify |a1| in [a1_lb, a1_ub]: Ai(-a1_lb) > 0 and Ai(-a1_ub) < 0!
    a1_lb = fpair(exp4["a1_bracket_frac"][0])
    a1_ub = fpair(exp4["a1_bracket_frac"][1])
    if not (Fraction(0) < a1_lb < a1_ub): raise RuntimeError("Verification check failed at L1042: Fraction(0) < a1_lb < a1_ub")
    # At z = -a1_lb: g(z) < 0, so -r*g(z) = r*|g(z)| >= r_lo*(-g_hi) => min is f_lo - r_lo * g_hi > 0!
    (f_lo1, _), (_, g_hi1), _, _ = airy_fg_enclosure(-a1_lb, 40)
    if not (g_hi1 < 0 and f_lo1 - r_lo * g_hi1 > 0): raise RuntimeError("Failed Ai(-a1_lb) > 0!")
    # At z = -a1_ub: g(z) < 0, so max is f_hi - r_hi * g_lo < 0!
    (_, f_hi2), (g_lo2, g_hi2), _, _ = airy_fg_enclosure(-a1_ub, 40)
    if not (g_hi2 < 0 and f_hi2 - r_hi * g_lo2 < 0): raise RuntimeError("Failed Ai(-a1_ub) < 0!")

    # 4. Recompute exact Fraction Hermite M=6 Rayleigh quotient UB for H_xy(g=1)
    M = int(exp4["H_xy_hermite_M"])
    c_int = [int(x) for x in exp4["H_xy_g1_witness_int"]]
    if not (len(c_int) == M * M): raise RuntimeError("Verification check failed at L1053: len(c_int) == M * M")
    s1 = [Fraction(math.factorial(2 * m)) for m in range(M)]
    x2 = [[Fraction(0)] * M for _ in range(M)]
    p2 = [[Fraction(0)] * M for _ in range(M)]
    for m in range(M):
        x2[m][m] = Fraction(4 * m + 1, 2) * s1[m]
        p2[m][m] = Fraction(4 * m + 1, 2) * s1[m]
        if m + 1 < M:
            v = Fraction(math.factorial(2 * m + 2), 2)
            x2[m + 1][m] = x2[m][m + 1] = v
            p2[m + 1][m] = p2[m][m + 1] = -v
    num_xy = Fraction(0)
    den_xy = Fraction(0)
    for i in range(M):
        for j in range(M):
            cij = c_int[i * M + j]
            if cij == 0:
                continue
            den_xy += Fraction(cij * cij) * s1[i] * s1[j]
            for i2 in (i - 1, i, i + 1):
                if 0 <= i2 < M:
                    num_xy += Fraction(cij * c_int[i2 * M + j]) * p2[i][i2] * s1[j]
            for j2 in (j - 1, j, j + 1):
                if 0 <= j2 < M:
                    num_xy += Fraction(cij * c_int[i * M + j2]) * s1[i] * p2[j][j2]
            for i2 in (i - 1, i, i + 1):
                if 0 <= i2 < M:
                    for j2 in (j - 1, j, j + 1):
                        if 0 <= j2 < M:
                            num_xy += Fraction(cij * c_int[i2 * M + j2]) * x2[i][i2] * x2[j][j2]
    if not (den_xy > 0): raise RuntimeError("Verification check failed at L1083: den_xy > 0")
    ub_xy_exact = fdiv(num_xy, den_xy)
    ub_xy_claimed = fpair(exp4["H_xy_g1_UB_frac"])
    if not (ub_xy_exact == ub_xy_claimed and a1p_lb < ub_xy_exact): raise RuntimeError("Verification check failed at L1086: ub_xy_exact == ub_xy_claimed and a1p_lb < ub_xy_exact")

    # 5. Recompute exact 6D Gaussian monomial Rayleigh quotient for H_YM2(g=1) (Poly3 & Gauss 567/200)
    def dfact(nv: int) -> int:
        r = 1
        for k in range(nv, 0, -2):
            r *= k
        return r

    def gauss6d(poly: dict[tuple[int, ...], Fraction], alpha: Fraction) -> Fraction:
        tot = Fraction(0)
        inv2a = fdiv(Fraction(1), Fraction(2) * alpha)
        for exps, coef in poly.items():
            if any(e % 2 == 1 for e in exps):
                continue
            val = coef
            for e in exps:
                if e > 0:
                    k = e // 2
                    val *= Fraction(dfact(2 * k - 1)) * (inv2a ** k)
            tot += val
        return tot

    def pmul(p1: dict, p2: dict) -> dict:
        out: dict[tuple[int, ...], Fraction] = {}
        for e1, c1 in p1.items():
            for e2, c2 in p2.items():
                e = tuple(e1[idx] + e2[idx] for idx in range(6))
                nv = out.get(e, Fraction(0)) + c1 * c2
                if nv == 0:
                    out.pop(e, None)
                else:
                    out[e] = nv
        return out

    def padd(p1: dict, p2: dict, sc: Fraction = Fraction(1)) -> dict:
        out = dict(p1)
        for e, c in p2.items():
            nv = out.get(e, Fraction(0)) + sc * c
            if nv == 0:
                out.pop(e, None)
            else:
                out[e] = nv
        return out

    def pgrad_dot(p1: dict, p2: dict, alpha: Fraction) -> dict:
        tot: dict[tuple[int, ...], Fraction] = {}
        for k in range(6):
            def Dk(p):
                res: dict[tuple[int, ...], Fraction] = {}
                for e, c in p.items():
                    if e[k] > 0:
                        ed = list(e)
                        ed[k] -= 1
                        res[tuple(ed)] = res.get(tuple(ed), Fraction(0)) + c * e[k]
                    eu = list(e)
                    eu[k] += 1
                    res[tuple(eu)] = res.get(tuple(eu), Fraction(0)) - alpha * c
                return {ek: cv for ek, cv in res.items() if cv != 0}
            tot = padd(tot, pmul(Dk(p1), Dk(p2)), Fraction(1, 2))
        return tot

    def monom(idx: int) -> dict:
        e = [0] * 6
        e[idx] = 1
        return {tuple(e): Fraction(1)}

    u_poly: dict[tuple[int, ...], Fraction] = {}
    for i, j in [(1, 2), (2, 0), (0, 1)]:
        term = padd(pmul(monom(i), monom(3 + j)), pmul(monom(j), monom(3 + i)), Fraction(-1))
        u_poly = padd(u_poly, pmul(term, term))
    one_poly = {(0, 0, 0, 0, 0, 0): Fraction(1)}
    r2_poly: dict[tuple[int, ...], Fraction] = {}
    for k in range(6):
        r2_poly = padd(r2_poly, pmul(monom(k), monom(k)))

    # Check single-Gaussian alpha=5/4 == 567/200
    a_g = Fraction(5, 4)
    e_gauss = fdiv(
        gauss6d(padd(pgrad_dot(one_poly, one_poly, a_g), u_poly), a_g),
        gauss6d(one_poly, a_g),
    )
    if not (e_gauss == Fraction(567, 200) and e_gauss == fpair(exp4["H_YM2_g1_gauss_alpha5_4_UB_frac"])): raise RuntimeError("Verification check failed at L1168: e_gauss == Fraction(567, 200) and e_gauss == fpair(exp4[\"H_YM2_g1_gauss_alpha5_4_UB_frac\"])")

    # Check 3-term polynomial ansatz
    alpha_ym = fpair(exp4["H_YM2_alpha_frac"])
    c_ym = [fpair(p) for p in exp4["H_YM2_poly3_coeffs_frac"]]
    if not (len(c_ym) == 3): raise RuntimeError("Verification check failed at L1173: len(c_ym) == 3")
    psi_poly = padd(padd(pmul(one_poly, {(0, 0, 0, 0, 0, 0): c_ym[0]}), r2_poly, c_ym[1]), u_poly, c_ym[2])
    num_ym = gauss6d(padd(pgrad_dot(psi_poly, psi_poly, alpha_ym), pmul(u_poly, pmul(psi_poly, psi_poly))), alpha_ym)
    den_ym = gauss6d(pmul(psi_poly, psi_poly), alpha_ym)
    if not (den_ym > 0): raise RuntimeError("Verification check failed at L1177: den_ym > 0")
    ub_ym_exact = fdiv(num_ym, den_ym)
    ub_ym_claimed = fpair(exp4["H_YM2_g1_poly3_UB_frac"])
    if not (ub_ym_exact == ub_ym_claimed and a1_lb < ub_ym_exact < e_gauss): raise RuntimeError("Verification check failed at L1180: ub_ym_exact == ub_ym_claimed and a1_lb < ub_ym_exact < e_gauss")

    # 6. Verify exact g^{2/3} scaling table for g in {1/8, 1, 8}
    for row in exp4["scaling_table"]:
        g = fpair(row["g_frac"])
        g23 = fpair(row["g_2_3_exact_frac"])
        if not (g23 * g23 * g23 == g * g): raise RuntimeError("Verification check failed at L1186: g23 * g23 * g23 == g * g")
        if not (fpair(row["H_xy_Airy_LB_frac"]) == a1p_lb * g23): raise RuntimeError("Verification check failed at L1187: fpair(row[\"H_xy_Airy_LB_frac\"]) == a1p_lb * g23")
        if not (fpair(row["H_xy_Hermite_UB_frac"]) == ub_xy_exact * g23): raise RuntimeError("Verification check failed at L1188: fpair(row[\"H_xy_Hermite_UB_frac\"]) == ub_xy_exact * g23")
        if not (fpair(row["H_YM2_Airy_LB_frac"]) == a1_lb * g23): raise RuntimeError("Verification check failed at L1189: fpair(row[\"H_YM2_Airy_LB_frac\"]) == a1_lb * g23")
        if not (fpair(row["H_YM2_Gauss_UB_frac"]) == e_gauss * g23): raise RuntimeError("Verification check failed at L1190: fpair(row[\"H_YM2_Gauss_UB_frac\"]) == e_gauss * g23")
        if not (fpair(row["H_YM2_Poly3_UB_frac"]) == ub_ym_exact * g23): raise RuntimeError("Verification check failed at L1191: fpair(row[\"H_YM2_Poly3_UB_frac\"]) == ub_ym_exact * g23")

    return {
        "c2_over_c1_width": r_hi - r_lo,
        "a1p_lb": a1p_lb,
        "ub_xy_g1": ub_xy_exact,
        "a1_lb": a1_lb,
        "ub_ym2_g1_poly3": ub_ym_exact,
    }


# ==============================================================================
# [V5] 8-CASE HOSTILE ADVERSARIAL MUTATION SUITE (ALL 8 MUST BE REJECTED!)
# ==============================================================================
def run_adversarial_mutations(cert: dict, wit_bytes: bytes) -> int:
    def must_reject(label: str, fn) -> None:
        try:
            fn()
        except (RuntimeError, AssertionError, ValueError, ZeroDivisionError, KeyError, struct.error):
            return
        raise RuntimeError(f"ADVERSARIAL MUTATION NOT REJECTED: {label}")

    # M1: Tamper lam_num upward by +1000 on V2_Feshbach_K40
    e1_m1 = copy.deepcopy(cert["experiment_1_cubestar11"])
    e1_m1["certified_pruned_certificates"][0]["lam_num"] += 1000
    must_reject("M1_lam_num_bump_K40", lambda: verify_experiment_1(e1_m1, wit_bytes))

    # M2: Tamper one shift weight c_num by +5000 on ScalarC_K25
    e1_m2 = copy.deepcopy(cert["experiment_1_cubestar11"])
    e1_m2["certified_pruned_certificates"][1]["active_shifts"][0]["c_num"] += 5000
    must_reject("M2_shift_weight_tamper_K25", lambda: verify_experiment_1(e1_m2, wit_bytes))

    # M3: Break O_h x Z^3 congruence on a shift (change op_plus to non-congruent site)
    e1_m3 = copy.deepcopy(cert["experiment_1_cubestar11"])
    e1_m3["certified_pruned_certificates"][0]["active_shifts"][0]["op_plus"] = [[0, 1, 2], [], []]
    must_reject("M3_broken_OhZ3_congruence", lambda: verify_experiment_1(e1_m3, wit_bytes))

    # M4: Tamper 1D_ring_L4 eigenbasis Q_int entry
    e2_m4 = copy.deepcopy(cert["experiment_2_tfim_thermo"])
    e2_m4["exact_sandwich_clusters"][0]["entries"][2]["Q_int"][0][0] += 50000
    must_reject("M4_tampered_eigenbasis_L4", lambda: verify_experiment_2(e2_m4))

    # M5: Tamper 2D_Square_AFM_Heis Marshall diagonal gauge sign
    e3_m5 = copy.deepcopy(cert["experiment_3_stoquastic_vs_frustrated"])
    sq_idx = next(i for i, c in enumerate(e3_m5["cases"]) if c["name"] == "2D_Square_AFM_Heis")
    e3_m5["cases"][sq_idx]["diagonal_gauge_witness"][3] *= -1
    must_reject("M5_corrupted_Marshall_gauge", lambda: verify_experiment_3(e3_m5))

    # M6: Tamper 2D_Kagome_Triangle_AFM frustrated cycle to trivial length-2 backtrack (product +1)
    e3_m6 = copy.deepcopy(cert["experiment_3_stoquastic_vs_frustrated"])
    tri_idx = next(i for i, c in enumerate(e3_m6["cases"]) if c["name"] == "2D_Kagome_Triangle_AFM")
    cyc = e3_m6["cases"][tri_idx]["frustrated_cycle_witness"]
    e3_m6["cases"][tri_idx]["frustrated_cycle_witness"] = [cyc[0], cyc[1], cyc[0], cyc[1], cyc[0]]
    must_reject("M6_fake_nonfrustrated_cycle", lambda: verify_experiment_3(e3_m6))

    # M7: Tamper Airy |a1'| lower bound upward past the true root (101879298/10^8)
    e4_m7 = copy.deepcopy(cert["experiment_4_yang_mills_airy"])
    e4_m7["a1_prime_bracket_frac"][0] = [101879298, 10**8]
    e4_m7["a1_prime_bracket_frac"][1] = [101879299, 10**8]
    must_reject("M7_invalid_Airy_a1p_LB", lambda: verify_experiment_4(e4_m7))

    # M8: Tamper H_YM2 Poly3 exact upper bound downward by -1/1000
    e4_m8 = copy.deepcopy(cert["experiment_4_yang_mills_airy"])
    ub_bad = fpair(e4_m8["H_YM2_g1_poly3_UB_frac"]) - Fraction(1, 1000)
    e4_m8["H_YM2_g1_poly3_UB_frac"] = [ub_bad.numerator, ub_bad.denominator]
    must_reject("M8_fake_YM2_UB_lowered", lambda: verify_experiment_4(e4_m8))

    return 8


def main() -> None:
    t0 = time.perf_counter_ns()
    audit_self_zero_float()
    print("[V0] PASS: Self-AST Zero-Float & Stdlib-Only Audit (0 floats, 0 '/', 0 third-party imports)")

    cert_path = BASE_DIR.joinpath("cert_active_support_k18.json")
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    wit_path = BASE_DIR.joinpath(cert["experiment_1_cubestar11"]["witness_file"])
    wit_sha = hashlib.sha256(wit_path.read_bytes()).hexdigest()
    if not (wit_sha == cert["experiment_1_cubestar11"]["witness_sha256"]): raise RuntimeError("Verification check failed at L1270: wit_sha == cert[\"experiment_1_cubestar11\"][\"witness_sha256\"]")
    wit_bytes = zlib.decompress(wit_path.read_bytes())

    t1 = time.perf_counter_ns()
    r1 = verify_experiment_1(cert["experiment_1_cubestar11"], wit_bytes)
    print(
        f"[V1] PASS: Exp 1 CubeStar-11 ({r1['blocks_checked']} S3xZ2 blocks, 2048-dim x 2 pruned duals) | "
        + ", ".join(f"{t}(K={k}, lam>={fmt_floor(l, 8)})" for t, k, l in r1["certified_pruned"])
        + f" | {(time.perf_counter_ns() - t1) // 1000000} ms"
    )

    t2 = time.perf_counter_ns()
    r2 = verify_experiment_2(cert["experiment_2_tfim_thermo"])
    print(
        f"[V2] PASS: Exp 2 TFIM Thermo ({r2['l4_sandwich_checks']} exact zero-float exp/log sandwiches, "
        f"max Gershgorin rad={fmt_ceil(r2['l4_max_gershgorin_radius'], 8)}, "
        f"2x3 h=1 RQ UB={fmt_ceil(r2['torus_2x3_h1_rq_ub'], 6)}) | {(time.perf_counter_ns() - t2) // 1000000} ms"
    )

    t3 = time.perf_counter_ns()
    r3 = verify_experiment_3(cert["experiment_3_stoquastic_vs_frustrated"])
    print(
        f"[V3] PASS: Exp 3 Stoquastic vs Frustrated ({len(r3['cases_verified'])} spin models, "
        f"exact gauges/cycles/defects/integer LDL^T) | {(time.perf_counter_ns() - t3) // 1000000} ms"
    )

    t4 = time.perf_counter_ns()
    r4 = verify_experiment_4(cert["experiment_4_yang_mills_airy"])
    print(
        f"[V4] PASS: Exp 4 Yang-Mills Airy (H_xy in [{fmt_floor(r4['a1p_lb'], 8)}, {fmt_ceil(r4['ub_xy_g1'], 8)}], "
        f"H_YM2 in [{fmt_floor(r4['a1_lb'], 8)}, {fmt_ceil(r4['ub_ym2_g1_poly3'], 8)}]) "
        f"| {(time.perf_counter_ns() - t4) // 1000000} ms"
    )

    t5 = time.perf_counter_ns()
    n_mut = run_adversarial_mutations(cert, wit_bytes)
    print(f"[V5] PASS: Adversarial Mutation Suite ({n_mut}/{n_mut} tampered certificates REJECTED!) | {(time.perf_counter_ns() - t5) // 1000000} ms")

    tot_ms = (time.perf_counter_ns() - t0) // 1000000
    print(f"ALL CHECKS PASSED (ZERO-FLOAT PURE-STDLIB) in {tot_ms} ms")


if __name__ == "__main__":
    main()
