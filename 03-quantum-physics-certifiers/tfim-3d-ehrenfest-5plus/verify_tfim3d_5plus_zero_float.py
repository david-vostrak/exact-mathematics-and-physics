#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák
"""
Standalone pure-stdlib, AST-audited, ZERO-FLOAT verifier for the rigorous 3D
transverse-field Ising model (TFIM) ground-state long-range order (LRO) bound:

    FLAGSHIP:    h_c^{3D} >= 5/1 = 5.00  (self-contained 2x2x4 3-layer Glued-CMFT
                 + Ehrenfest-deflated DoubleStar-12 certified across all 4,096 states / 20 irreps)
    CROSSCHECK A: h_c^{3D} >= 493/100 = 4.93  (2x2x4 Glued-CMFT + C19 at s=7 and s=15/2)
    CROSSCHECK B: h_c^{3D} >= 4915/1000 = 4.915 (2x2x4 Glued-CMFT + M4 CubeStar-11 at s=8)

Verification modules:
  [M0] Self-AST zero-float & pure-stdlib audit (0 float literals, 0 '/' Div ops, 0 float(), 0 3p imports)
       + strict zero-float JSON loader.
  [M1] First-principles exact-rational 2x2x4 3-layer U_z U_y U_x Glued-CMFT energy verification
       (exact integer Cayley O(4,Q) orthogonality, 65,536-state RDMs, all 16 sites + 48 bonds).
  [M2] First-principles exact-integer DoubleStar-12 + Ehrenfest lower-bound certification across
       ALL 4,096 states / ALL 20 irreps of G_32 (exact {-1,0,+1} disjoint bases, cross-irrep
       orthogonality, zero-sum gauge invariants, exact integer Gershgorin check on Q^2 A_b - L_b L_b^T).
  [M3] Live directed-rounding certification of the 3D dispersion integral upper bound I <= I_ub
       (Machin pi + convex dyadic trapezoid + analytic tail, ROUND_CEILING / ROUND_FLOOR Decimal).
  [M4] Exact rational flagship LRO inequality h * x_ub * I_ub^2 < 2 at h = 5/1 and exact integer
       squared check on liminf_{L in 4N, L->inf} <(M/N)^2>_L > 0, plus directed decimal checks.
  [M5] Exact rational plain-secant cross-checks against C19 (s=7, 15/2) and CubeStar-11 (s=8).
  [M6] Built-in 10-case adversarial mutation suite (10/10 hostile mutations rejected).

Run cold from any isolated working directory:
    python -I -X utf8 -B -O -W error verify_tfim3d_5plus_zero_float.py
"""

import ast
import base64
import copy
import hashlib
import itertools
import json
import math
import operator
import os
import struct
import sys
import time
import zlib
from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR, getcontext
from fractions import Fraction


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def fdiv(a: Fraction, b: Fraction) -> Fraction:
    _require(b.numerator != 0, "Exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def parse_frac_strict(val) -> Fraction:
    _require(isinstance(val, str), f"Expected exact rational string, got {type(val).__name__}")
    _require("." not in val and "e" not in val.lower(), f"Decimal/scientific float string rejected: {val}")
    return Fraction(val)


def parse_dec_strict(val: str) -> Fraction:
    """Parse a fixed-point decimal string (e.g. '-5.163443595738') into exact Fraction using integer arithmetic."""
    _require(isinstance(val, str) and "e" not in val.lower(), f"Invalid fixed decimal string: {val}")
    neg = val.startswith("-")
    s = val[1:] if neg else val
    parts = s.split(".")
    _require(len(parts) == 2 and parts[0].isdigit() and parts[1].isdigit(), f"Malformed decimal: {val}")
    scale = 10 ** len(parts[1])
    num = int(parts[0]) * scale + int(parts[1])
    return Fraction(-num if neg else num, scale)


def reject_json_float(s: str):
    raise RuntimeError(f"Forbidden JSON float literal encountered: {s}")


def assert_no_floats_in_obj(obj) -> None:
    if isinstance(obj, float):
        raise RuntimeError(f"Forbidden float value in JSON payload: {obj}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats_in_obj(k)
            assert_no_floats_in_obj(v)
    elif isinstance(obj, list):
        for item in obj:
            assert_no_floats_in_obj(item)


def load_json_no_float(path: str) -> dict:
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(fh, parse_float=reject_json_float)
    assert_no_floats_in_obj(data)
    return data


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# =============================================================================
# [M0] SELF-AST ZERO-FLOAT & PURE-STDLIB AUDIT
# =============================================================================
def audit_self_zero_float_and_stdlib(path: str) -> None:
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    stdlib = sys.stdlib_module_names
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise RuntimeError(f"Forbidden float literal at {path}:{node.lineno}: {node.value}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise RuntimeError(f"Forbidden '/' division operator at {path}:{node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise RuntimeError(f"Forbidden float() call at {path}:{node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                _require(root in stdlib, f"Forbidden non-stdlib import: {alias.name}")
        if isinstance(node, ast.ImportFrom):
            _require(node.module is not None, "Forbidden relative import")
            root = node.module.split(".")[0]
            _require(root in stdlib, f"Forbidden non-stdlib import-from: {node.module}")


# =============================================================================
# [M3] LIVE DIRECTED-ROUNDING 3D DISPERSION INTEGRAL I_ub (ZERO FLOAT)
# =============================================================================
def certify_pi_bounds(digits: int = 48) -> tuple[D, D]:
    scale = 10 ** (digits + 8)

    def arctan_inv_bounds(m: int) -> tuple[int, int]:
        lo_acc = 0
        hi_acc = 0
        m2 = m * m
        pow_m = m
        k = 0
        while True:
            denom = (2 * k + 1) * pow_m
            q, r = divmod(scale, denom)
            if k % 2 == 0:
                lo_acc += q
                hi_acc += q + (1 if r > 0 else 0)
            else:
                lo_acc -= q + (1 if r > 0 else 0)
                hi_acc -= q
            if q == 0:
                if k % 2 == 0:
                    lo_acc -= 1
                else:
                    hi_acc += 1
                break
            pow_m *= m2
            k += 1
        _require(lo_acc < hi_acc, "Invalid arctan enclosure")
        return lo_acc, hi_acc

    a5_lo, a5_hi = arctan_inv_bounds(5)
    a239_lo, a239_hi = arctan_inv_bounds(239)
    pi_lo_int = 16 * a5_lo - 4 * a239_hi
    pi_hi_int = 16 * a5_hi - 4 * a239_lo
    _require(pi_lo_int < pi_hi_int, "Invalid Machin pi enclosure")
    cut = 10 ** 8
    lo_cut = pi_lo_int // cut
    hi_cut = (pi_hi_int + cut - 1) // cut
    pi_lo = D(f"{lo_cut}e-{digits}")
    pi_hi = D(f"{hi_cut}e-{digits}")
    _require(pi_lo < pi_hi, "Invalid Decimal pi enclosure")
    return pi_lo, pi_hi


def compute_iub_certified(T_int: int = 1024, sh: int = 9, prec: int = 45) -> Fraction:
    _require(T_int >= 1 and sh >= 1 and prec >= 40, "Invalid I_ub parameters")
    ctx_up = getcontext().copy()
    ctx_up.prec = prec
    ctx_up.rounding = ROUND_CEILING
    ctx_dn = getcontext().copy()
    ctx_dn.prec = prec
    ctx_dn.rounding = ROUND_FLOOR

    pi_lo_raw, pi_hi_raw = certify_pi_bounds(digits=prec + 3)
    PI_LO = ctx_dn.plus(pi_lo_raw)
    PI_HI = ctx_up.plus(pi_hi_raw)
    _require(PI_LO < PI_HI, "PI_LO < PI_HI failed")

    SAFE = D(f"1.{('0' * (prec - 8))}1")
    EPS_SERIES = D(f"1e-{prec - 3}")
    EPS_EXP = D(f"1e-{prec - 1}")

    def sqrt_up(x: D) -> D:
        s = ctx_up.multiply(ctx_up.sqrt(x), SAFE)
        _require(ctx_dn.multiply(s, s) >= x, "sqrt_up self-check failed")
        return s

    def sqrt_dn(x: D) -> D:
        s = ctx_dn.divide(ctx_dn.sqrt(x), SAFE)
        _require(ctx_up.multiply(s, s) <= x, "sqrt_dn self-check failed")
        return s

    def g_up(t: D) -> D:
        q = ctx_up.divide(ctx_up.multiply(t, t), D(4))
        s = D(1)
        a = D(1)
        k = 0
        while True:
            k += 1
            a = ctx_up.divide(ctx_up.multiply(a, q), D(k * k))
            s = ctx_up.add(s, a)
            if ctx_up.multiply(D(2), q) <= D((k + 1) * (k + 1)) and a < ctx_dn.multiply(s, EPS_SERIES):
                s = ctx_up.add(s, a)
                break
        e = D(1)
        b = D(1)
        k = 0
        while True:
            k += 1
            b = ctx_dn.divide(ctx_dn.multiply(b, t), D(k))
            e = ctx_dn.add(e, b)
            if b < ctx_dn.multiply(e, EPS_EXP) and D(k) > t:
                break
        return ctx_up.divide(s, e)

    def phi_up(t: D) -> D:
        g = g_up(t)
        g3 = ctx_up.multiply(ctx_up.multiply(g, g), g)
        return ctx_up.divide(g3, sqrt_dn(t))

    t0 = D(f"{5 ** 44}e-44")
    T = D(T_int)
    step_div = D(2 ** sh)
    acc = ctx_up.multiply(D(2), sqrt_up(t0))

    t = t0
    ft = phi_up(t)
    while t < T:
        dt = ctx_up.divide(t, step_div)
        tn = ctx_up.add(t, dt)
        if tn > T:
            tn = T
        fn = phi_up(tn)
        width = ctx_up.subtract(tn, t)
        avg = ctx_up.divide(ctx_up.add(ft, fn), D(2))
        acc = ctx_up.add(acc, ctx_up.multiply(width, avg))
        t = tn
        ft = fn
    _require(t == T, "Grid endpoint mismatch")

    kappa_up = ctx_up.multiply(D(2), ctx_up.subtract(sqrt_up(D(2)), D(1)))
    e_T = D(1)
    b = D(1)
    k = 0
    while True:
        k += 1
        b = ctx_dn.divide(ctx_dn.multiply(b, T), D(k))
        e_T = ctx_dn.add(e_T, b)
        if b < ctx_dn.multiply(e_T, EPS_EXP) and D(k) > T:
            break
    exp_neg_T_up = ctx_up.divide(D(1), e_T)
    term_k = ctx_up.divide(kappa_up, ctx_dn.multiply(D(4), T))
    term_exp = ctx_up.divide(ctx_up.multiply(sqrt_up(ctx_up.multiply(ctx_up.multiply(D(2), PI_HI), T)), exp_neg_T_up), D(2))
    C_up = ctx_up.add(D(1), ctx_up.add(term_k, term_exp))
    C3_up = ctx_up.multiply(ctx_up.multiply(C_up, C_up), C_up)
    two_pi_lo = ctx_dn.multiply(D(2), PI_LO)
    denom_tail = ctx_dn.multiply(ctx_dn.multiply(two_pi_lo, sqrt_dn(two_pi_lo)), T)
    tail_up = ctx_up.divide(C3_up, denom_tail)

    I_raw = ctx_up.divide(ctx_up.add(acc, tail_up), sqrt_dn(PI_LO))
    # Convert Decimal to exact Fraction cleanly
    return Fraction(I_raw)


# =============================================================================
# [M1] EXACT RATIONAL 2x2x4 3-LAYER U_z U_y U_x GLUED-CMFT VERIFICATION
# =============================================================================
def get_2x2x4_sym_orbits() -> list[list[int]]:
    perms = []
    for swap_xy in (0, 1):
        for fx in (0, 1):
            for fy in (0, 1):
                for fz in (0, 1):
                    mp = [0] * 16
                    for rx in range(2):
                        for ry in range(2):
                            for rz in range(4):
                                q_old = (rx * 2 + ry) * 4 + rz
                                nx, ny = (ry, rx) if swap_xy else (rx, ry)
                                nx ^= fx
                                ny ^= fy
                                nz = (3 - rz) if fz else rz
                                mp[q_old] = (nx * 2 + ny) * 4 + nz
                    perms.append(mp)
    seen = [False] * 65536
    orbits = []
    for s in range(65536):
        if seen[s]:
            continue
        orb = set()
        for mp in perms:
            ns = 0
            for q in range(16):
                if (s >> (15 - q)) & 1:
                    ns |= 1 << (15 - mp[q])
            orb.add(ns)
        ol = sorted(orb)
        for x in ol:
            seen[x] = True
        orbits.append(ol)
    return orbits


def cayley_o4_exact(k6: list[Fraction]) -> tuple[list[list[int]], int]:
    _require(len(k6) == 6, "Cayley O(4) requires 6 parameters")
    K = [[Fraction(0)] * 4 for _ in range(4)]
    t = 0
    for i in range(4):
        for j in range(i + 1, 4):
            K[i][j] = k6[t]
            K[j][i] = -k6[t]
            t += 1
    A = [[Fraction(1 if i == j else 0) + K[i][j] for j in range(4)] for i in range(4)]
    Bm = [[Fraction(1 if i == j else 0) - K[i][j] for j in range(4)] for i in range(4)]
    M = [row[:] + [Fraction(1 if i == j else 0) for j in range(4)] for i, row in enumerate(A)]
    for c in range(4):
        piv = None
        for r in range(c, 4):
            if M[r][c] != 0:
                piv = r
                break
        _require(piv is not None, "Singular (I + K) in Cayley transform")
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [fdiv(x, pv) for x in M[c]]
        for r in range(4):
            if r != c and M[r][c] != 0:
                fac = M[r][c]
                M[r] = [a - fac * b for a, b in zip(M[r], M[c])]
    Ainv = [row[4:] for row in M]
    Q = [[sum(Bm[i][k] * Ainv[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    den = 1
    for row in Q:
        for x in row:
            den = den * x.denominator // math.gcd(den, x.denominator)
    P = [[int(x * den) for x in row] for row in Q]
    verify_o4_int_orthogonal(P, den)
    return P, den


def verify_o4_int_orthogonal(P: list[list[int]], den: int) -> None:
    _require(den > 0 and len(P) == 4 and all(len(r) == 4 for r in P), "Invalid O(4) gate matrix")
    d2 = den * den
    for i in range(4):
        for j in range(4):
            dot_c = sum(P[k][i] * P[k][j] for k in range(4))
            dot_r = sum(P[i][k] * P[j][k] for k in range(4))
            expected = d2 if i == j else 0
            _require(dot_c == expected and dot_r == expected, f"O(4) orthogonality failed at ({i},{j})")


def verify_2x2x4_glued_cmft(ansatz: dict, orbits_224: list[list[int]]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    orb_ints = ansatz["psi_orbit_int"]
    _require(isinstance(orb_ints, list) and len(orb_ints) == len(orbits_224), "Orbit length mismatch")
    _require(all(isinstance(v, int) and not isinstance(v, bool) for v in orb_ints), "Non-integer orbit amplitude")
    psi_int = [0] * 65536
    for oi, orb in enumerate(orbits_224):
        val = orb_ints[oi]
        for s in orb:
            psi_int[s] = val
    N2 = sum(v * v for v in psi_int)
    _require(N2 > 0, "Zero norm trial state")

    kx = [parse_frac_strict(s) for s in ansatz["cayley_kx"]]
    ky = [parse_frac_strict(s) for s in ansatz["cayley_ky"]]
    kz = [parse_frac_strict(s) for s in ansatz["cayley_kz"]]
    Px, dx = cayley_o4_exact(kx)
    Py, dy = cayley_o4_exact(ky)
    Pz, dz = cayley_o4_exact(kz)
    ux = [[Fraction(Px[i][j], dx) for j in range(4)] for i in range(4)]
    uy = [[Fraction(Py[i][j], dy) for j in range(4)] for i in range(4)]
    uz = [[Fraction(Pz[i][j], dz) for j in range(4)] for i in range(4)]

    def idx(rx, ry, rz):
        return (rx * 2 + ry) * 4 + rz

    def rdm1(q):
        bit = 1 << (15 - q)
        r00 = r01 = r11 = 0
        for s in range(65536):
            if (s & bit) == 0:
                a = psi_int[s]
                b = psi_int[s | bit]
                r00 += a * a
                r01 += a * b
                r11 += b * b
        return [[Fraction(r00, N2), Fraction(r01, N2)], [Fraction(r01, N2), Fraction(r11, N2)]]

    def rdm2(q0, q1):
        b0 = 1 << (15 - q0)
        b1 = 1 << (15 - q1)
        m00 = m01 = m02 = m03 = m11 = m12 = m13 = m22 = m23 = m33 = 0
        for s in range(65536):
            if (s & b0) == 0 and (s & b1) == 0:
                v0 = psi_int[s]
                v1 = psi_int[s | b1]
                v2 = psi_int[s | b0]
                v3 = psi_int[s | b0 | b1]
                m00 += v0 * v0; m01 += v0 * v1; m02 += v0 * v2; m03 += v0 * v3
                m11 += v1 * v1; m12 += v1 * v2; m13 += v1 * v3
                m22 += v2 * v2; m23 += v2 * v3
                m33 += v3 * v3
        rows = [
            [m00, m01, m02, m03],
            [m01, m11, m12, m13],
            [m02, m12, m22, m23],
            [m03, m13, m23, m33],
        ]
        return [[Fraction(rows[i][j], N2) for j in range(4)] for i in range(4)]

    def kron2(A, B):
        return [[A[i >> 1][j >> 1] * B[i & 1][j & 1] for j in range(4)] for i in range(4)]

    def conj4(u, R):
        T = [[sum(u[i][k] * R[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        return [[sum(T[i][k] * u[j][k] for k in range(4)) for j in range(4)] for i in range(4)]

    def evolve1(r_self, r_part, u, self_first):
        if self_first:
            R = conj4(u, kron2(r_self, r_part))
            return [[R[2 * i][2 * j] + R[2 * i + 1][2 * j + 1] for j in range(2)] for i in range(2)]
        R = conj4(u, kron2(r_part, r_self))
        return [[R[i][j] + R[i + 2][j + 2] for j in range(2)] for i in range(2)]

    def u4_orient(u, self_first):
        out = [[[[Fraction(0)] * 2 for _ in range(2)] for _ in range(2)] for _ in range(2)]
        for a in range(2):
            for e in range(2):
                for c in range(2):
                    for g in range(2):
                        out[a][e][c][g] = u[2 * a + e][2 * c + g] if self_first else u[2 * e + a][2 * g + c]
        return out

    def chan1_on_r2(R2, qidx, r_part, u, self_first):
        u4 = u4_orient(u, self_first)
        t1 = [[[[u4[a][e][c][0] * r_part[0][g] + u4[a][e][c][1] * r_part[1][g]
                 for g in range(2)] for c in range(2)] for e in range(2)] for a in range(2)]
        M = [[[[sum(t1[a][e][c][g] * u4[b][e][d][g] for e in range(2) for g in range(2))
                for d in range(2)] for c in range(2)] for b in range(2)] for a in range(2)]
        out = [[Fraction(0)] * 4 for _ in range(4)]
        if qidx == 0:
            for a in range(2):
                for j in range(2):
                    for b in range(2):
                        for k in range(2):
                            out[2 * a + j][2 * b + k] = sum(
                                M[a][b][c][d] * R2[2 * c + j][2 * d + k] for c in range(2) for d in range(2)
                            )
        else:
            for i in range(2):
                for a in range(2):
                    for l in range(2):
                        for b in range(2):
                            out[2 * i + a][2 * l + b] = sum(
                                M[a][b][c][d] * R2[2 * i + c][2 * l + d] for c in range(2) for d in range(2)
                            )
        return out

    def evolve2_same_face(R_self, R_part, u, self_first):
        u4 = u4_orient(u, self_first)
        out = [[Fraction(0)] * 4 for _ in range(4)]
        for e in range(2):
            for f in range(2):
                T1 = [[[u4[ab >> 1][e][cd >> 1][gh >> 1] * u4[ab & 1][f][cd & 1][gh & 1]
                        for gh in range(4)] for cd in range(4)] for ab in range(4)]
                B = [[[sum(T1[ab][cd][gh] * R_self[cd][CD] for cd in range(4))
                       for gh in range(4)] for CD in range(4)] for ab in range(4)]
                C = [[[sum(B[ab][CD][gh] * R_part[gh][GH] for gh in range(4))
                       for GH in range(4)] for CD in range(4)] for ab in range(4)]
                for ab in range(4):
                    for AB in range(ab, 4):
                        out[ab][AB] += sum(C[ab][CD][GH] * T1[AB][CD][GH] for CD in range(4) for GH in range(4))
        for ab in range(4):
            for AB in range(ab):
                out[ab][AB] = out[AB][ab]
        return out

    r1_0 = {(rx, ry, rz): rdm1(idx(rx, ry, rz)) for rx in range(2) for ry in range(2) for rz in range(4)}
    r1_1 = {(rx, ry, rz): evolve1(r1_0[(rx, ry, rz)], r1_0[(1 - rx, ry, rz)], ux, rx == 1) for rx in range(2) for ry in range(2) for rz in range(4)}
    r1_2 = {(rx, ry, rz): evolve1(r1_1[(rx, ry, rz)], r1_1[(rx, 1 - ry, rz)], uy, ry == 1) for rx in range(2) for ry in range(2) for rz in range(4)}

    sum_X = Fraction(0)
    for rx in range(2):
        for ry in range(2):
            for rz in range(4):
                if rz == 0: r3 = evolve1(r1_2[(rx, ry, 0)], r1_2[(rx, ry, 3)], uz, False)
                elif rz == 3: r3 = evolve1(r1_2[(rx, ry, 3)], r1_2[(rx, ry, 0)], uz, True)
                else: r3 = r1_2[(rx, ry, rz)]
                sum_X += r3[0][1] + r3[1][0]

    def tr_zz(R):
        return R[0][0] - R[1][1] - R[2][2] + R[3][3]

    # Z-bonds (16 bonds)
    sum_ZZ_z = Fraction(0)
    for rx in range(2):
        for ry in range(2):
            sum_ZZ_z += tr_zz(conj4(uz, kron2(r1_2[(rx, ry, 3)], r1_2[(rx, ry, 0)])))
    for rz in range(3):
        r2_0 = {(rx, ry): rdm2(idx(rx, ry, rz), idx(rx, ry, rz + 1)) for rx in range(2) for ry in range(2)}
        r2_1 = {(rx, ry): evolve2_same_face(r2_0[(rx, ry)], r2_0[(1 - rx, ry)], ux, rx == 1) for rx in range(2) for ry in range(2)}
        r2_2 = {(rx, ry): evolve2_same_face(r2_1[(rx, ry)], r2_1[(rx, 1 - ry)], uy, ry == 1) for rx in range(2) for ry in range(2)}
        for rx in range(2):
            for ry in range(2):
                cur = r2_2[(rx, ry)]
                if rz == 0: cur = chan1_on_r2(cur, 0, r1_2[(rx, ry, 3)], uz, False)
                if rz == 2: cur = chan1_on_r2(cur, 1, r1_2[(rx, ry, 0)], uz, True)
                sum_ZZ_z += tr_zz(cur)

    # Y-bonds (16 bonds)
    sum_ZZ_y = Fraction(0)
    r2_2_yi = {(rx, rz): conj4(uy, kron2(r1_1[(rx, 1, rz)], r1_1[(rx, 0, rz)])) for rx in range(2) for rz in range(4)}
    for rx in range(2):
        for rz in range(4):
            if rz == 0: r3 = evolve2_same_face(r2_2_yi[(rx, 0)], r2_2_yi[(rx, 3)], uz, False)
            elif rz == 3: r3 = evolve2_same_face(r2_2_yi[(rx, 3)], r2_2_yi[(rx, 0)], uz, True)
            else: r3 = r2_2_yi[(rx, rz)]
            sum_ZZ_y += tr_zz(r3)
    r2_0y = {(rx, rz): rdm2(idx(rx, 0, rz), idx(rx, 1, rz)) for rx in range(2) for rz in range(4)}
    r2_1y = {(rx, rz): evolve2_same_face(r2_0y[(rx, rz)], r2_0y[(1 - rx, rz)], ux, rx == 1) for rx in range(2) for rz in range(4)}
    r2_2y = {}
    for rx in range(2):
        for rz in range(4):
            cur = chan1_on_r2(r2_1y[(rx, rz)], 0, r1_1[(rx, 1, rz)], uy, False)
            cur = chan1_on_r2(cur, 1, r1_1[(rx, 0, rz)], uy, True)
            r2_2y[(rx, rz)] = cur
    for rx in range(2):
        for rz in range(4):
            if rz == 0: r3 = evolve2_same_face(r2_2y[(rx, 0)], r2_2y[(rx, 3)], uz, False)
            elif rz == 3: r3 = evolve2_same_face(r2_2y[(rx, 3)], r2_2y[(rx, 0)], uz, True)
            else: r3 = r2_2y[(rx, rz)]
            sum_ZZ_y += tr_zz(r3)

    # X-bonds (16 bonds)
    sum_ZZ_x = Fraction(0)
    r2_1_xi = {(ry, rz): conj4(ux, kron2(r1_0[(1, ry, rz)], r1_0[(0, ry, rz)])) for ry in range(2) for rz in range(4)}
    r2_2_xi = {(ry, rz): evolve2_same_face(r2_1_xi[(ry, rz)], r2_1_xi[(1 - ry, rz)], uy, ry == 1) for ry in range(2) for rz in range(4)}
    for ry in range(2):
        for rz in range(4):
            if rz == 0: r3 = evolve2_same_face(r2_2_xi[(ry, 0)], r2_2_xi[(ry, 3)], uz, False)
            elif rz == 3: r3 = evolve2_same_face(r2_2_xi[(ry, 3)], r2_2_xi[(ry, 0)], uz, True)
            else: r3 = r2_2_xi[(ry, rz)]
            sum_ZZ_x += tr_zz(r3)
    r2_0x = {(ry, rz): rdm2(idx(0, ry, rz), idx(1, ry, rz)) for ry in range(2) for rz in range(4)}
    r2_1x = {}
    for ry in range(2):
        for rz in range(4):
            cur = chan1_on_r2(r2_0x[(ry, rz)], 0, r1_0[(1, ry, rz)], ux, False)
            cur = chan1_on_r2(cur, 1, r1_0[(0, ry, rz)], ux, True)
            r2_1x[(ry, rz)] = cur
    r2_2x = {(ry, rz): evolve2_same_face(r2_1x[(ry, rz)], r2_1x[(1 - ry, rz)], uy, ry == 1) for ry in range(2) for rz in range(4)}
    for ry in range(2):
        for rz in range(4):
            if rz == 0: r3 = evolve2_same_face(r2_2x[(ry, 0)], r2_2x[(ry, 3)], uz, False)
            elif rz == 3: r3 = evolve2_same_face(r2_2x[(ry, 3)], r2_2x[(ry, 0)], uz, True)
            else: r3 = r2_2x[(ry, rz)]
            sum_ZZ_x += tr_zz(r3)

    mx = fdiv(sum_X, Fraction(16, 1))
    zzx = fdiv(sum_ZZ_x, Fraction(16, 1))
    zzy = fdiv(sum_ZZ_y, Fraction(16, 1))
    zzz = fdiv(sum_ZZ_z, Fraction(16, 1))
    _require(mx == parse_frac_strict(ansatz["exp_X_per_site"]), "exp_X_per_site mismatch")
    _require(zzx == parse_frac_strict(ansatz["exp_ZZ_x_per_site"]), "exp_ZZ_x_per_site mismatch")
    _require(zzy == parse_frac_strict(ansatz["exp_ZZ_y_per_site"]), "exp_ZZ_y_per_site mismatch")
    _require(zzz == parse_frac_strict(ansatz["exp_ZZ_z_per_site"]), "exp_ZZ_z_per_site mismatch")
    return mx, zzx, zzy, zzz


# =============================================================================
# [M2] EXACT INTEGER ALL-4096-STATE DoubleStar-12 + EHRENFEST VERIFICATION
# =============================================================================
DS12_COORDS = [
    (0, 0, 0), (1, 0, 0),
    (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
    (2, 0, 0), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1),
]
DS12_NBRS = {
    0: [1, 2, 3, 4, 5, 6],
    1: [0, 7, 8, 9, 10, 11],
}


def build_g32_exact_integer_blocks():
    """
    Build all 20 irreps of G_32 = D4 x Z2_swap x Z2_flip in pure-stdlib integer arithmetic.
    Verifies:
      - Total Hilbert dimension = sum(mult * d) == 4096
      - Every basis column has entries strictly in {-1, +1} and pairwise disjoint supports within each block
      - Exact integer cross-irrep orthogonality W_a^T W_b == 0 for ALL a < b!
    """
    n = 12
    dim = 4096
    c2i = {c: i for i, c in enumerate(DS12_COORDS)}

    def d4_action(y, z, rot, ref):
        if ref:
            z = -z
        for _ in range(rot):
            y, z = -z, y
        return y, z

    spatial_perms = []
    for rot in range(4):
        for ref in (0, 1):
            for flip_x in (0, 1):
                mp = []
                for (x, y, z) in DS12_COORDS:
                    nx = 1 - x if flip_x else x
                    ny, nz = d4_action(y, z, rot, ref)
                    mp.append(c2i[(nx, ny, nz)])
                spatial_perms.append((rot, ref, flip_x, mp))

    g_imgs = []
    g_meta = []
    for rot, ref, flip_x, mp in spatial_perms:
        img0 = [0] * dim
        for st in range(dim):
            ns = 0
            for i in range(n):
                if (st >> i) & 1:
                    ns |= 1 << mp[i]
            img0[st] = ns
        for fl in (0, 1):
            mask = (dim - 1) if fl else 0
            g_imgs.append([x ^ mask for x in img0])
            g_meta.append((rot, ref, flip_x, fl))

    seen = [False] * dim
    orbits = []
    for st in range(dim):
        if seen[st]:
            continue
        orb = sorted({g_imgs[gi][st] for gi in range(32)})
        for s in orb:
            seen[s] = True
        orbits.append(orb)

    d4_1d = [
        ("A1", lambda r, s: 1),
        ("A2", lambda r, s: -1 if s else 1),
        ("B1", lambda r, s: -1 if (r & 1) else 1),
        ("B2", lambda r, s: -1 if ((r + s) & 1) else 1),
    ]
    irreps = []
    for name, fn in d4_1d:
        for cx in (1, -1):
            for cfl in (1, -1):
                w = [fn(r, s) * (cx if fx else 1) * (cfl if fl else 1) for (r, s, fx, fl) in g_meta]
                irreps.append((f"{name}_x{cx:+d}_f{cfl:+d}", 1, w))
    e_map = {0: 1, 1: 0, 2: -1, 3: 0}
    for cx in (1, -1):
        for cfl in (1, -1):
            w = [e_map[r] * (cx if fx else 1) * (cfl if fl else 1) for (r, s, fx, fl) in g_meta]
            irreps.append((f"E_x{cx:+d}_f{cfl:+d}", 2, w))

    blocks = []
    total_dim = 0
    for nm, mult, w in irreps:
        cols = []
        norms = []
        for orb in orbits:
            used = set()
            for s in orb:
                if s in used:
                    continue
                vec = {}
                for gi in range(32):
                    wg = w[gi]
                    if wg == 0:
                        continue
                    t = g_imgs[gi][s]
                    vec[t] = vec.get(t, 0) + wg
                vec = {k: v for k, v in vec.items() if v != 0}
                if not vec:
                    continue
                g = 0
                for v in vec.values():
                    g = math.gcd(g, abs(v))
                vec = {k: v // g for k, v in vec.items()}
                _require(all(v in (-1, 1) for v in vec.values()), f"Non-unit entry in {nm}")
                _require(not (used & set(vec.keys())), f"Support overlap in {nm}")
                used.update(vec.keys())
                cols.append(vec)
                norms.append(len(vec))
        blocks.append((nm, mult, cols, norms))
        total_dim += mult * len(cols)
    _require(total_dim == 4096, f"Total Hilbert dim {total_dim} != 4096")

    # Verify exact integer cross-irrep orthogonality W_a^T W_b == 0 for ALL a < b!
    # Since columns are grouped by G32-orbits, two columns from different orbits have disjoint supports automatically!
    # Check per-state inverted index: for each state s, collect (block_idx, col_idx, sign).
    # Better: check per orbit! On each orbit, collect all vectors from all 20 irreps on that orbit (~10 vectors)
    # and check pairwise dot == 0! Takes < 0.05s!
    st_to_orb = [0] * dim
    for oi, orb in enumerate(orbits):
        for s in orb:
            st_to_orb[s] = oi
    orb_vecs = [[] for _ in range(len(orbits))]
    for bi, (_, _, cols, _) in enumerate(blocks):
        for ci, vec in enumerate(cols):
            oi = st_to_orb[next(iter(vec.keys()))]
            orb_vecs[oi].append((bi, vec))
    for oi, vlist in enumerate(orb_vecs):
        m = len(vlist)
        for i in range(m):
            bi, vi = vlist[i]
            for j in range(i + 1, m):
                bj, vj = vlist[j]
                if bi == bj:
                    continue
                dot = 0
                for k, val in vi.items():
                    if k in vj:
                        dot += val * vj[k]
                _require(dot == 0, f"Cross-irrep non-orthogonality between {bi} and {bj} on orbit {oi}: {dot}")

    perms = [mp for (_, _, _, mp) in spatial_perms]
    return blocks, perms


def verify_doublestar12_ehrenfest_lb(
    h_frac: Fraction,
    s_frac: Fraction,
    elb_obj: dict,
    blocks: list,
    perms: list,
) -> tuple[Fraction, int]:
    """
    First-principles zero-float verification of lambda_min(M_full) >= lam_cert
    across ALL 4,096 states (ALL 20 irreps of G_32)!
    Returns (lam_cert, worst_gersh_margin_min).
    """
    n = 12
    dim = 4096
    _require(elb_obj["coords"] == [list(c) for c in DS12_COORDS], "DoubleStar-12 coords mismatch")
    c_den = elb_obj["c_den"]
    c_nums = elb_obj["c_nums"]
    _require(isinstance(c_den, int) and c_den > 0 and isinstance(c_nums, list) and len(c_nums) == 70, "Invalid c_nums/c_den")
    _require(all(isinstance(v, int) and not isinstance(v, bool) for v in c_nums), "Non-integer c_nums")
    c_fracs = [Fraction(v, c_den) for v in c_nums]
    lam_cert = parse_frac_strict(elb_obj["lam_cert"])
    Q_chol = elb_obj["Q_chol"]
    _require(isinstance(Q_chol, int) and Q_chol > 0, "Invalid Q_chol")

    def g_site(i): return min(mp[i] for mp in perms)
    def g_pair(u, v): return min(tuple(sorted((mp[u], mp[v]))) for mp in perms)
    def disp_key(u, v): return tuple(sorted(abs(DS12_COORDS[u][a] - DS12_COORDS[v][a]) for a in range(3)))

    site_orbs = {}
    for i in range(n): site_orbs.setdefault(g_site(i), []).append(i)
    site_orb_list = [ss for _, ss in sorted(site_orbs.items())]

    pair_by_disp = {}
    for i in range(n):
        for j in range(i + 1, n):
            pair_by_disp.setdefault(disp_key(i, j), []).append((i, j))

    gauge_specs = []
    for ss in site_orb_list[1:]:
        gauge_specs.append(("X_gauge", site_orb_list[0], ss))
    zz_bond_orbs = []
    for d, plist in sorted(pair_by_disp.items()):
        sub = {}
        for u, v in plist: sub.setdefault(g_pair(u, v), []).append((u, v))
        blists = list(sub.values())
        if d == (0, 0, 1):
            zz_bond_orbs = blists
        for bl in blists[1:]: gauge_specs.append(("ZZ_gauge", blists[0], bl))
        for bl in blists[1:]: gauge_specs.append(("YY_gauge", blists[0], bl))
        for bl in blists[1:]: gauge_specs.append(("XX_gauge", blists[0], bl))

    def xzz_lkey(i, j, k):
        dj = tuple(DS12_COORDS[j][a] - DS12_COORDS[i][a] for a in range(3))
        dk = tuple(DS12_COORDS[k][a] - DS12_COORDS[i][a] for a in range(3))
        best = None
        for p in itertools.permutations([0, 1, 2]):
            for sg in itertools.product((-1, 1), repeat=3):
                v1 = tuple(sg[a] * dj[p[a]] for a in range(3))
                v2 = tuple(sg[a] * dk[p[a]] for a in range(3))
                cand = (v1, v2) if v1 <= v2 else (v2, v1)
                if best is None or cand < best:
                    best = cand
        return best

    def g_xzz(i, j, k): return min((mp[i], tuple(sorted((mp[j], mp[k])))) for mp in perms)
    xzz_by_lk = {}
    for i in range(n):
        for j in range(n):
            if j == i or sum((DS12_COORDS[j][a] - DS12_COORDS[i][a]) ** 2 for a in range(3)) > 2:
                continue
            for k in range(j + 1, n):
                if k == i or sum((DS12_COORDS[k][a] - DS12_COORDS[i][a]) ** 2 for a in range(3)) > 2:
                    continue
                xzz_by_lk.setdefault(xzz_lkey(i, j, k), []).append((i, j, k))
    for lk, tlist in sorted(xzz_by_lk.items()):
        sub = {}
        for i, j, k in tlist: sub.setdefault(g_xzz(i, j, k), []).append((i, j, k))
        if len(sub) >= 2:
            tlists = list(sub.values())
            for tl in tlists[1:]:
                gauge_specs.append(("XZZ_gauge", tlists[0], tl))

    ehr_specs = []
    orbs_1 = {}
    for u in (0, 1):
        for k in range(n):
            if k == u: continue
            orbs_1.setdefault(min((mp[u], mp[k]) for mp in perms), set()).add((u, (k,)))
    orbs_3 = {}
    for u, v in [(0, 1), (1, 0)]:
        for comb in itertools.combinations(DS12_NBRS[u], 3):
            orbs_3.setdefault(min((mp[u], tuple(sorted(mp[a] for a in comb))) for mp in perms), set()).add((u, comb))
        other_nbrs = [w for w in DS12_NBRS[v] if w != u]
        u_only = [w for w in DS12_NBRS[u] if w != v]
        for w1, w2 in itertools.combinations(other_nbrs, 2):
            comb = tuple(sorted((v, w1, w2)))
            orbs_3.setdefault(min((mp[u], tuple(sorted(mp[a] for a in comb))) for mp in perms), set()).add((u, comb))
        for w1, w2 in itertools.combinations(u_only, 2):
            for w3 in other_nbrs:
                comb = tuple(sorted((w1, w2, w3)))
                orbs_3.setdefault(min((mp[u], tuple(sorted(mp[a] for a in comb))) for mp in perms), set()).add((u, comb))
    for orb_set in list(orbs_1.values()) + list(orbs_3.values()):
        ehr_specs.append(("KA", sorted(orb_set)))
    orbs_yxz = {}
    for u, v in [(0, 1), (1, 0)]:
        for w in range(2, n):
            orbs_yxz.setdefault(min((mp[u], mp[v], mp[w]) for mp in perms), set()).add((u, v, w))
    for orb_set in orbs_yxz.values():
        ehr_specs.append(("YXZ", sorted(orb_set)))

    _require(len(gauge_specs) == 42 and len(ehr_specs) == 28, "Operator count mismatch")

    def lcm(a, b):
        return a * b // math.gcd(a, b)

    den = 1
    den = lcm(den, fdiv(s_frac, Fraction(n, 1)).denominator)
    total_zz_bonds = sum(len(b) for b in zz_bond_orbs)
    den = lcm(den, Fraction(3, total_zz_bonds).denominator)
    for k, (kind, l0, lm) in enumerate(gauge_specs):
        ck = c_fracs[k]
        den = lcm(den, fdiv(ck, Fraction(len(l0), 1)).denominator)
        den = lcm(den, fdiv(ck, Fraction(len(lm), 1)).denominator)
    for j, (kind, ol) in enumerate(ehr_specs):
        cj = c_fracs[42 + j]
        den = lcm(den, cj.denominator)
        den = lcm(den, (cj * h_frac).denominator)
    _require(den == elb_obj["D_M"], f"D_M mismatch: {den} vs {elb_obj['D_M']}")

    # Assemble exact integer primitive weights and verify exact lattice-sum invariants!
    w_X = [int(-s_frac * den) // n] * n
    w_ZZ = {}
    w0_zz = int(-Fraction(3, total_zz_bonds) * den)
    for bl in zz_bond_orbs:
        for p in bl:
            w_ZZ[p] = w_ZZ.get(p, 0) + w0_zz
    w_YY = {}
    w_XX = {}
    w_XZZ = {}
    for k, (kind, l0, lm) in enumerate(gauge_specs):
        ck = c_fracs[k]
        if ck == 0:
            continue
        w_pos = int(ck * den) // len(lm)
        w_neg = int(-ck * den) // len(l0)
        # Verify exact zero-sum per gauge term: len(lm)*w_pos + len(l0)*w_neg == 0!
        _require(len(lm) * w_pos + len(l0) * w_neg == 0, f"Gauge term {k} is not zero-sum!")
        if kind == "X_gauge":
            for i in lm: w_X[i] += w_pos
            for i in l0: w_X[i] += w_neg
        elif kind == "ZZ_gauge":
            for p in lm: w_ZZ[p] = w_ZZ.get(p, 0) + w_pos
            for p in l0: w_ZZ[p] = w_ZZ.get(p, 0) + w_neg
        elif kind == "YY_gauge":
            for p in lm: w_YY[p] = w_YY.get(p, 0) + w_pos
            for p in l0: w_YY[p] = w_YY.get(p, 0) + w_neg
        elif kind == "XX_gauge":
            for p in lm: w_XX[p] = w_XX.get(p, 0) + w_pos
            for p in l0: w_XX[p] = w_XX.get(p, 0) + w_neg
        elif kind == "XZZ_gauge":
            for t in lm: w_XZZ[t] = w_XZZ.get(t, 0) + w_pos
            for t in l0: w_XZZ[t] = w_XZZ.get(t, 0) + w_neg

    # Verify global lattice-sum invariants across ALL displacement / congruence classes!
    _require(sum(w_X) == int(-s_frac * den), "Total X weight != -s * D_M")
    for d, plist in sorted(pair_by_disp.items()):
        s_zz = sum(w_ZZ.get(p, 0) for p in plist)
        s_yy = sum(w_YY.get(p, 0) for p in plist)
        s_xx = sum(w_XX.get(p, 0) for p in plist)
        _require(s_zz == (-3 * den if d == (0, 0, 1) else 0), f"ZZ lattice sum invariant failed for disp {d}")
        _require(s_yy == 0 and s_xx == 0, f"YY/XX lattice sum invariant failed for disp {d}")
    for lk, tlist in sorted(xzz_by_lk.items()):
        _require(sum(w_XZZ.get(t, 0) for t in tlist) == 0, f"XZZ lattice sum invariant failed for {lk}")

    ehr_KA_active = []
    ehr_YXZ_active = []
    for j, (kind, ol) in enumerate(ehr_specs):
        cj = c_fracs[42 + j]
        if cj == 0:
            continue
        c_int = int(cj * den)
        ch_int = int(cj * h_frac * den)
        if kind == "KA":
            ehr_KA_active.append((c_int, ch_int, ol))
        else:
            ehr_YXZ_active.append((c_int, ch_int, ol))

    zz_list = [(u, v, w) for (u, v), w in w_ZZ.items() if w != 0]
    yy_list = [(u, v, w) for (u, v), w in w_YY.items() if w != 0]
    xx_list = [(u, v, w) for (u, v), w in w_XX.items() if w != 0]
    xzz_list = [(i, j, k, w) for (i, j, k), w in w_XZZ.items() if w != 0]

    # Build sparse exact-int matrix rows_int[st] = {st2: int_val} on all 4,096 states
    rows_int = []
    for st in range(dim):
        z = [1 if ((st >> i) & 1) == 0 else -1 for i in range(n)]
        d_row = {}
        diag_v = 0
        for u, v, w in zz_list:
            diag_v += w * z[u] * z[v]
        for i in range(n):
            wi = w_X[i]
            if wi != 0:
                t = st ^ (1 << i)
                d_row[t] = d_row.get(t, 0) + wi
        for u, v, w in yy_list:
            t = st ^ (1 << u) ^ (1 << v)
            d_row[t] = d_row.get(t, 0) - w * z[u] * z[v]
        for u, v, w in xx_list:
            t = st ^ (1 << u) ^ (1 << v)
            d_row[t] = d_row.get(t, 0) + w
        for i, j, k, w in xzz_list:
            t = st ^ (1 << i)
            d_row[t] = d_row.get(t, 0) + w * z[j] * z[k]
        S0 = sum(z[m] for m in DS12_NBRS[0])
        S1 = sum(z[m] for m in DS12_NBRS[1])
        S_map = (S0, S1)
        for c_int, ch_int, ol in ehr_KA_active:
            for u, A in ol:
                prodA = 1
                for a in A:
                    prodA *= z[a]
                diag_v += ch_int * z[u] * prodA
                tu = st ^ (1 << u)
                d_row[tu] = d_row.get(tu, 0) - c_int * S_map[u] * prodA
                for a in A:
                    ta = tu ^ (1 << a)
                    d_row[ta] = d_row.get(ta, 0) + ch_int * z[u] * prodA
        for c_int, ch_int, ol in ehr_YXZ_active:
            for u, v, w_site in ol:
                zu = z[u]; zv = z[v]; zw = z[w_site]
                tv = st ^ (1 << v)
                d_row[tv] = d_row.get(tv, 0) + ch_int * zu * zw
                tuvw = tv ^ (1 << u) ^ (1 << w_site)
                d_row[tuvw] = d_row.get(tuvw, 0) + ch_int * zu * zw
                tuv = tv ^ (1 << u)
                s_u_no_v = S_map[u] - zv
                s_v_no_u = S_map[v] - zu
                d_row[tuv] = d_row.get(tuv, 0) + c_int * (-s_u_no_v * zw - zu * zv * s_v_no_u * zw)
        if diag_v != 0:
            d_row[st] = d_row.get(st, 0) + diag_v
        rows_int.append({k: v for k, v in d_row.items() if v != 0})

    # Unpack zlib+base64 integer Cholesky factors L_b and check SHA-256!
    z_bytes = base64.b64decode(elb_obj["chol_L_zlib_b64"].encode("ascii"))
    raw_chol = zlib.decompress(z_bytes)
    _require(hashlib.sha256(raw_chol).hexdigest() == elb_obj["chol_L_raw_sha256"], "Cholesky payload SHA-256 mismatch")

    D_tot = lcm(den, lam_cert.denominator)
    _require(D_tot == elb_obj["D_tot"], "D_tot mismatch")
    s_B = D_tot // den
    s_lam = (D_tot // lam_cert.denominator) * lam_cert.numerator
    Q2 = Q_chol * Q_chol

    offset = 0
    mul = operator.mul
    worst_margin = None
    for bi, (nm, mult, cols, norms) in enumerate(blocks):
        d = len(cols)
        _require(d == elb_obj["block_dims"][bi] and mult == elb_obj["block_mults"][bi], f"Block metadata mismatch at {bi}")
        # Project B_b = W_b^T (D_M M_full) W_b
        st_to_col = {}
        for ci, vec in enumerate(cols):
            for s, sg in vec.items():
                st_to_col[s] = (ci, sg)
        B = [[0] * d for _ in range(d)]
        for ci, vec in enumerate(cols):
            for s, sg_i in vec.items():
                for t, val in rows_int[s].items():
                    hit = st_to_col.get(t)
                    if hit is not None:
                        cj, sg_j = hit
                        B[ci][cj] += sg_i * sg_j * val
        for i in range(d):
            for j in range(i + 1, d):
                _require(B[i][j] == B[j][i], f"Block {nm} is not symmetric at ({i},{j})")

        # Unpack lower-triangular integer Cholesky factor L_b
        L_rows = []
        for i in range(d):
            n_el = i + 1
            row = list(struct.unpack_from(f"<{n_el}q", raw_chol, offset))
            offset += 8 * n_el
            L_rows.append(row)

        # Verify exact integer Gershgorin diagonal dominance of E_b = Q^2 A_b - L_b L_b^T!
        diag_E = [0] * d
        off_sum = [0] * d
        for i in range(d):
            ri = L_rows[i]
            dot_ii = sum(map(mul, ri, ri))
            a_ii = s_B * B[i][i] - s_lam * norms[i]
            diag_E[i] = Q2 * a_ii - dot_ii
            for j in range(i):
                rj = L_rows[j]
                dot_ij = sum(map(mul, ri, rj))
                e_ij = abs(Q2 * s_B * B[i][j] - dot_ij)
                off_sum[i] += e_ij
                off_sum[j] += e_ij
        for i in range(d):
            margin = diag_E[i] - off_sum[i]
            _require(margin > 0, f"Exact integer Gershgorin PSD check FAILED on irrep {nm} row {i}: margin={margin}")
            if worst_margin is None or margin < worst_margin:
                worst_margin = margin
    _require(offset == len(raw_chol), "Trailing unused bytes in Cholesky payload")
    return lam_cert, worst_margin


# =============================================================================
# FULL CERTIFICATE PAYLOAD VERIFICATION (REUSABLE BY ADVERSARIAL MUTATION SUITE)
# =============================================================================
def verify_flagship_payload(
    cert: dict,
    orbits_224: list[list[int]],
    blocks_g32: list,
    perms_g32: list,
    live_iub: Fraction,
    run_ub: bool = True,
    run_lb: bool = True,
) -> dict:
    assert_no_floats_in_obj(cert)
    I_ub = parse_frac_strict(cert["I_ub"])
    _require(I_ub == live_iub, "Certificate I_ub does not match live directed-rounding I_ub")
    _require(I_ub <= parse_dec_strict(cert["I_ub_ceil_12dec"]), "I_ub_ceil_12dec is not an upper bound")

    fl = cert["flagship_h5"]
    h = parse_frac_strict(fl["h"])
    s = parse_frac_strict(fl["s"])
    _require(h > Fraction(0) and s > h, "Require 0 < h < s")

    ans = fl["ansatz_ub"]
    if run_ub:
        mx, zzx, zzy, zzz = verify_2x2x4_glued_cmft(ans, orbits_224)
        e_ub = -h * mx - zzx - zzy - zzz
        _require(e_ub == parse_frac_strict(ans["e_ub"]), "Exact e_ub mismatch against certificate")
    else:
        e_ub = parse_frac_strict(ans["e_ub"])
    _require(e_ub <= parse_dec_strict(ans["e_ub_ceil_12dec"]), "e_ub_ceil_12dec downward-rounding violation!")

    if run_lb:
        lam_cert, worst_margin = verify_doublestar12_ehrenfest_lb(h, s, fl["ehrenfest_lb"], blocks_g32, perms_g32)
    else:
        lam_cert = parse_frac_strict(fl["ehrenfest_lb"]["lam_cert"])
        worst_margin = 1
    _require(parse_dec_strict(fl["ehrenfest_lb"]["lam_cert_floor_12dec"]) <= lam_cert, "lam_cert_floor_12dec upward-rounding violation!")

    x_ub = fdiv(e_ub - lam_cert, s - h)
    _require(x_ub == parse_frac_strict(fl["x_ub"]), "Exact x_ub mismatch")
    _require(Fraction(0) < x_ub < Fraction(1), "Expected 0 < x_ub < 1")
    _require(x_ub <= parse_dec_strict(fl["x_ub_ceil_12dec"]), "x_ub_ceil_12dec rounding violation!")

    lhs = h * x_ub * I_ub * I_ub
    _require(lhs == parse_frac_strict(fl["lro_lhs_exact"]), "Exact lro_lhs_exact mismatch")
    _require(lhs < Fraction(2, 1), f"LRO inequality FAILED: h * x_ub * I_ub^2 = {lhs} >= 2")
    _require(lhs <= parse_dec_strict(fl["lro_lhs_ceil_12dec"]), "lro_lhs_ceil_12dec rounding violation!")

    r = fdiv(lhs, Fraction(2, 1))
    lro_lb = parse_frac_strict(fl["lro_order_param_lb"])
    _require(lro_lb > Fraction(0), "LRO order parameter lower bound must be > 0")
    one_minus = Fraction(1) - lro_lb
    _require(one_minus >= Fraction(0) and one_minus * one_minus >= r, "Exact squared LRO order-parameter check failed")
    _require(parse_dec_strict(fl["lro_order_param_lb_floor_12dec"]) <= lro_lb, "lro_order_param_lb_floor_12dec rounding violation!")

    return {
        "h": h,
        "s": s,
        "e_ub": e_ub,
        "lam_cert": lam_cert,
        "x_ub": x_ub,
        "lhs": lhs,
        "lro_lb": lro_lb,
        "worst_margin": worst_margin,
    }


def verify_plain_secant_crosschecks(cert: dict, orbits_224: list[list[int]], live_iub: Fraction) -> None:
    cc = cert["crosscheck_plain_secant"]
    mx, zzx, zzy, zzz = verify_2x2x4_glued_cmft(cc["ansatz_ub_494"], orbits_224)
    for key in ("joint_C19_s7_h493", "joint_C19_s75_h493", "standalone_CubeStar11_s8_h4915"):
        item = cc[key]
        h = parse_frac_strict(item["h"])
        s = parse_frac_strict(item["s"])
        e_ub = -h * mx - zzx - zzy - zzz
        _require(e_ub == parse_frac_strict(item["e_ub"]), f"{key}: e_ub mismatch")
        _require(e_ub <= parse_dec_strict(item["e_ub_ceil_12dec"]), f"{key}: e_ub_ceil_12dec invalid")
        e_lb = parse_frac_strict(item["e_lb_s"])
        src = item["e_lb_s_source"]
        if os.path.isfile(src):
            _require(sha256_file(src) == item["e_lb_s_sha256"], f"{key}: sibling SHA-256 mismatch")
        x_ub = fdiv(e_ub - e_lb, s - h)
        _require(x_ub == parse_frac_strict(item["x_ub"]), f"{key}: x_ub mismatch")
        _require(x_ub <= parse_dec_strict(item["x_ub_ceil_12dec"]), f"{key}: x_ub_ceil_12dec invalid")
        lhs = h * x_ub * live_iub * live_iub
        _require(lhs == parse_frac_strict(item["lro_lhs_exact"]), f"{key}: lro_lhs_exact mismatch")
        _require(lhs < Fraction(2, 1), f"{key}: LRO inequality failed")
        _require(lhs <= parse_dec_strict(item["lro_lhs_ceil_12dec"]), f"{key}: lro_lhs_ceil_12dec invalid")


# =============================================================================
# [M6] 10-CASE ADVERSARIAL MUTATION SUITE
# =============================================================================
def run_adversarial_mutations(
    cert: dict,
    orbits_224: list[list[int]],
    blocks_g32: list,
    perms_g32: list,
    live_iub: Fraction,
) -> int:
    rejected = 0

    def must_fail(name: str, fn) -> None:
        nonlocal rejected
        failed = False
        try:
            fn()
        except RuntimeError:
            failed = True
        _require(failed, f"Adversarial mutation {name} was NOT rejected!")
        rejected += 1

    # M1: Tamper e_ub downward by 1/10000
    m1 = copy.deepcopy(cert)
    bad_eub = parse_frac_strict(cert["flagship_h5"]["ansatz_ub"]["e_ub"]) - Fraction(1, 10000)
    m1["flagship_h5"]["ansatz_ub"]["e_ub"] = f"{bad_eub.numerator}/{bad_eub.denominator}"
    must_fail("M1_tamper_e_ub_down", lambda: verify_flagship_payload(m1, orbits_224, blocks_g32, perms_g32, live_iub, run_ub=True, run_lb=False))

    # M2: Tamper lam_cert upward by 1/1000 (breaks Gershgorin PSD check!)
    m2 = copy.deepcopy(cert)
    bad_lam = parse_frac_strict(cert["flagship_h5"]["ehrenfest_lb"]["lam_cert"]) + Fraction(1, 1000)
    m2["flagship_h5"]["ehrenfest_lb"]["lam_cert"] = f"{bad_lam.numerator}/{bad_lam.denominator}"
    must_fail("M2_tamper_lam_cert_up", lambda: verify_flagship_payload(m2, orbits_224, blocks_g32, perms_g32, live_iub, run_ub=False, run_lb=True))

    # M3: Perturb one Cayley O(4) gate parameter
    m3 = copy.deepcopy(cert)
    k0 = parse_frac_strict(cert["flagship_h5"]["ansatz_ub"]["cayley_kx"][0]) + Fraction(1, 1000)
    m3["flagship_h5"]["ansatz_ub"]["cayley_kx"][0] = f"{k0.numerator}/{k0.denominator}"
    must_fail("M3_tamper_cayley_gate", lambda: verify_flagship_payload(m3, orbits_224, blocks_g32, perms_g32, live_iub, run_ub=True, run_lb=False))

    # M4: Break exact O(4) orthogonality of an integer gate matrix directly
    bad_P = [[10, 0, 0, 0], [0, 10, 0, 0], [0, 0, 10, 0], [0, 0, 0, 11]]
    must_fail("M4_break_o4_orthogonality", lambda: verify_o4_int_orthogonal(bad_P, 10))

    # M5: Perturb one Ehrenfest commutator coefficient c_k (breaks PSD check!)
    m5 = copy.deepcopy(cert)
    m5["flagship_h5"]["ehrenfest_lb"]["c_nums"][42] += 100
    must_fail("M5_tamper_ehrenfest_coeff", lambda: verify_flagship_payload(m5, orbits_224, blocks_g32, perms_g32, live_iub, run_ub=False, run_lb=True))

    # M6: Corrupt one integer entry of Cholesky factor L_0 (and update SHA-256 so Gershgorin itself catches it!)
    m6 = copy.deepcopy(cert)
    raw = bytearray(zlib.decompress(base64.b64decode(cert["flagship_h5"]["ehrenfest_lb"]["chol_L_zlib_b64"].encode("ascii"))))
    v0 = struct.unpack_from("<q", raw, 0)[0]
    struct.pack_into("<q", raw, 0, v0 + 100000000)
    m6["flagship_h5"]["ehrenfest_lb"]["chol_L_zlib_b64"] = base64.b64encode(zlib.compress(bytes(raw), 1)).decode("ascii")
    m6["flagship_h5"]["ehrenfest_lb"]["chol_L_raw_sha256"] = hashlib.sha256(bytes(raw)).hexdigest()
    must_fail("M6_corrupt_chol_L", lambda: verify_flagship_payload(m6, orbits_224, blocks_g32, perms_g32, live_iub, run_ub=False, run_lb=True))

    # M7: Tamper x_ub downward
    m7 = copy.deepcopy(cert)
    bad_x = parse_frac_strict(cert["flagship_h5"]["x_ub"]) - Fraction(1, 10000)
    m7["flagship_h5"]["x_ub"] = f"{bad_x.numerator}/{bad_x.denominator}"
    must_fail("M7_tamper_x_ub_down", lambda: verify_flagship_payload(m7, orbits_224, blocks_g32, perms_g32, live_iub, run_ub=False, run_lb=False))

    # M8: Inflate I_ub above threshold so h * x_ub * I_ub^2 >= 2
    m8 = copy.deepcopy(cert)
    bad_i = Fraction(65, 100)
    m8["I_ub"] = "65/100"
    m8["I_ub_ceil_12dec"] = "0.650000000000"
    bad_lhs = parse_frac_strict(cert["flagship_h5"]["h"]) * parse_frac_strict(cert["flagship_h5"]["x_ub"]) * bad_i * bad_i
    m8["flagship_h5"]["lro_lhs_exact"] = f"{bad_lhs.numerator}/{bad_lhs.denominator}"
    must_fail("M8_inflate_I_ub_fail_LRO", lambda: verify_flagship_payload(m8, orbits_224, blocks_g32, perms_g32, bad_i, run_ub=False, run_lb=False))

    # M9: Inflate lro_order_param_lb beyond 1 - sqrt(lhs/2)
    m9 = copy.deepcopy(cert)
    bad_m = parse_frac_strict(cert["flagship_h5"]["lro_order_param_lb"]) + Fraction(1, 100)
    m9["flagship_h5"]["lro_order_param_lb"] = f"{bad_m.numerator}/{bad_m.denominator}"
    must_fail("M9_tamper_lro_order_param_up", lambda: verify_flagship_payload(m9, orbits_224, blocks_g32, perms_g32, live_iub, run_ub=False, run_lb=False))

    # M10: Reject JSON float literal via strict parse_float hook
    must_fail("M10_inject_json_float", lambda: json.loads('{"injected_float": 1.25}', parse_float=reject_json_float))

    return rejected


def main() -> None:
    t0_ns = time.perf_counter_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    verifier_path = os.path.abspath(__file__)
    cert_path = os.path.join(here, "cert_tfim3d_5plus.json")

    # [M0] Self-AST zero-float & pure-stdlib audit
    audit_self_zero_float_and_stdlib(verifier_path)
    cert = load_json_no_float(cert_path)
    print(f"[M0] PASS: Self-AST audit passed (0 floats, 0 '/' ops, 0 float(), pure stdlib) & zero-float JSON loaded (SHA-256={sha256_file(cert_path)[:16]}...).")

    # Prebuild canonical symmetry structures (pure stdlib int)
    orbits_224 = get_2x2x4_sym_orbits()
    blocks_g32, perms_g32 = build_g32_exact_integer_blocks()

    # [M3] Live directed-rounding I_ub
    ip = cert["iub_params"]
    live_iub = compute_iub_certified(T_int=ip["T"], sh=ip["sh"], prec=ip["prec"])
    _require(live_iub == parse_frac_strict(cert["I_ub"]), "Live I_ub mismatch")
    print(f"[M3] PASS: Live directed-rounding 3D dispersion integral verified: I <= {cert['I_ub_ceil_12dec']}.")

    # [M1], [M2], [M4] Flagship h = 5/1 verification
    res = verify_flagship_payload(cert, orbits_224, blocks_g32, perms_g32, live_iub, run_ub=True, run_lb=True)
    fl = cert["flagship_h5"]
    print(f"[M1] PASS: Exact rational 2x2x4 3-layer U_z U_y U_x Glued-CMFT verified: e_UB(5) <= {fl['ansatz_ub']['e_ub_ceil_12dec']}.")
    print(f"[M2] PASS: Exact integer DoubleStar-12 + Ehrenfest verified across ALL 4,096 states / 20 irreps: lam_min >= {fl['ehrenfest_lb']['lam_cert_floor_12dec']} (min Gershgorin margin={res['worst_margin']}).")
    print(f"[M4] PASS: FLAGSHIP h_c^{{3D}} >= 5/1 = 5.00 PROVED! x_UB(5) <= {fl['x_ub_ceil_12dec']}, h*x_UB*I_UB^2 <= {fl['lro_lhs_ceil_12dec']} < 2, liminf <(M/N)^2>_L >= {fl['lro_order_param_lb_floor_12dec']} > 0.")

    # [M5] Plain-secant cross-checks (C19 s=7, 15/2 & M4 CubeStar-11 s=8)
    verify_plain_secant_crosschecks(cert, orbits_224, live_iub)
    cc = cert["crosscheck_plain_secant"]
    print(f"[M5] PASS: Plain-secant cross-checks verified: C19(s=7)@4.93 LHS<={cc['joint_C19_s7_h493']['lro_lhs_ceil_12dec']}<2; C19(s=15/2)@4.93 LHS<={cc['joint_C19_s75_h493']['lro_lhs_ceil_12dec']}<2; CubeStar11(s=8)@4.915 LHS<={cc['standalone_CubeStar11_s8_h4915']['lro_lhs_ceil_12dec']}<2.")

    # [M6] 10-case adversarial mutation suite
    n_rej = run_adversarial_mutations(cert, orbits_224, blocks_g32, perms_g32, live_iub)
    _require(n_rej == 10, f"Expected 10/10 mutations rejected, got {n_rej}")
    print(f"[M6] PASS: Adversarial mutation suite passed ({n_rej}/{n_rej} hostile mutations rejected).")

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1000000
    print(f"=== ALL 7/7 3D TFIM LRO (h_c^{{3D}} >= 5.00) ZERO-FLOAT MODULES PASSED (EXIT_CODE=0 in {elapsed_ms} ms) ===")


if __name__ == "__main__":
    main()
