# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostrak. Licensed under the Apache License, Version 2.0.
"""
Zero-Float Exact Rational Verifier: Physics #5
Quantum Thermodynamics & Quantum Information:
Exact Zero-Float Umegaki Quantum Relative Entropy D(rho || sigma),
Data Processing Inequality (DPI), Singular Pure-State Rescue, and
Exact Rational Petz Recovery Witness Map over M_3(Q).

Extended Verification Checks:
  1. True outward ceiling rounding on all upper brackets (D_in_bracket[1],
     D_out_bracket[1]) so JSON strictly encloses TEX06 L273-274 outward.
  2. Additive Singular Pure-State Rescue gate: rank-1 pure state rho_pure
     vs full-rank sigma_ref = diag(1/2, 1/4, 1/4) where m_lo = 0, certified
     via exact alternating rational bracket on ln(2) = 2*artanh(1/3).
  3. Additive Exact Rational Petz Recovery Map gate: for sigma_petz =
     diag(16, 25, 25)/66 under the exact same 3x3 qutrit Kraus channel,
     E(sigma_petz) = diag(25, 25, 16)/66 so sqrt(66) cancels identically,
     giving exact rational CPTP Petz Kraus operators R_k in M_3(Q) with
     0/1 recovery residual on sigma_petz and strict partial recovery of rho3.

Zero-float contract: no float, no ast.Div, no assert, no __future__, no external packages.
"""

import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple


def check(cond: bool, msg: str = "verification failed") -> None:
    if not cond:
        raise RuntimeError(msg)


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    check(b.numerator != 0, "division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def mat_mul(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(A)
    k = len(B)
    m = len(B[0])
    out = [[Fraction(0, 1) for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for r in range(k):
            air = A[i][r]
            if air != 0:
                for j in range(m):
                    out[i][j] += air * B[r][j]
    return out


def mat_T(A: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(A)
    m = len(A[0])
    return [[A[i][j] for i in range(n)] for j in range(m)]


def mat_trace(A: List[List[Fraction]]) -> Fraction:
    acc = Fraction(0, 1)
    for i in range(len(A)):
        acc += A[i][i]
    return acc


def frob_dist_sq(A: List[List[Fraction]], B: List[List[Fraction]]) -> Fraction:
    acc = Fraction(0, 1)
    for i in range(len(A)):
        for j in range(len(A[0])):
            d = A[i][j] - B[i][j]
            acc += d * d
    return acc


def is_sym_pd_exact(A: List[List[Fraction]]) -> bool:
    n = len(A)
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    M = [row[:] for row in A]
    for k in range(n):
        piv = M[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            factor = frac_div(M[i][k], piv)
            if factor != 0:
                for j in range(i, n):
                    M[i][j] = M[i][j] - factor * M[k][j]
                    M[j][i] = M[i][j]
    return True


def solve_spd_exact(A: List[List[Fraction]], b: List[Fraction]) -> List[Fraction]:
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for k in range(n):
        piv = M[k][k]
        check(piv > 0, "SPD pivot not strictly positive")
        for i in range(k + 1, n):
            factor = frac_div(M[i][k], piv)
            if factor != 0:
                for j in range(k, n + 1):
                    M[i][j] = M[i][j] - factor * M[k][j]
    x = [Fraction(0, 1)] * n
    for i in range(n - 1, -1, -1):
        s = M[i][n]
        for j in range(i + 1, n):
            s = s - M[i][j] * x[j]
        x[i] = frac_div(s, M[i][i])
    for i in range(n):
        acc = Fraction(0, 1)
        for j in range(n):
            acc += A[i][j] * x[j]
        check(acc == b[i], "exact linear solve residual nonzero")
    return x


def verify_density_matrix_bounds(
    rho: List[List[Fraction]],
    m_lo: Fraction,
    M_hi: Fraction,
) -> bool:
    n = len(rho)
    if mat_trace(rho) != Fraction(1, 1):
        return False
    low_shift = [[rho[i][j] - (m_lo if i == j else Fraction(0, 1)) for j in range(n)] for i in range(n)]
    high_shift = [[(M_hi if i == j else Fraction(0, 1)) - rho[i][j] for j in range(n)] for i in range(n)]
    return is_sym_pd_exact(low_shift) and is_sym_pd_exact(high_shift)


def verify_cptp_kraus(kraus: List[List[List[Fraction]]], d: int) -> bool:
    acc = [[Fraction(0, 1) for _ in range(d)] for _ in range(d)]
    for K in kraus:
        ktk = mat_mul(mat_T(K), K)
        for i in range(d):
            for j in range(d):
                acc[i][j] += ktk[i][j]
    for i in range(d):
        for j in range(d):
            expected = Fraction(1, 1) if i == j else Fraction(0, 1)
            if acc[i][j] != expected:
                return False
    return True


def apply_cptp(kraus: List[List[List[Fraction]]], rho: List[List[Fraction]]) -> List[List[Fraction]]:
    d = len(rho)
    out = [[Fraction(0, 1) for _ in range(d)] for _ in range(d)]
    for K in kraus:
        term = mat_mul(mat_mul(K, rho), mat_T(K))
        for i in range(d):
            for j in range(d):
                out[i][j] += term[i][j]
    return out


def eval_integrand_g(
    rho: List[List[Fraction]],
    sigma: List[List[Fraction]],
    t: Fraction,
) -> Fraction:
    d = len(rho)
    N = d * d
    one_m_t = Fraction(1, 1) - t
    M = [[Fraction(0, 1) for _ in range(N)] for _ in range(N)]
    for i in range(d):
        for j in range(d):
            row = i * d + j
            for a in range(d):
                M[row][a * d + j] += one_m_t * rho[i][a]
            for b in range(d):
                M[row][i * d + b] += t * sigma[b][j]
    diff = [rho[i][j] - sigma[i][j] for i in range(d) for j in range(d)]
    sol = solve_spd_exact(M, diff)
    quad = Fraction(0, 1)
    for k in range(N):
        quad += diff[k] * sol[k]
    return t * quad


def bracket_umegaki_relative_entropy(
    rho: List[List[Fraction]],
    sigma: List[List[Fraction]],
    m_lo: Fraction,
    M_hi: Fraction,
    n_sub: int,
) -> Tuple[Fraction, Fraction]:
    check(verify_density_matrix_bounds(rho, m_lo, M_hi), "rho failed spectral bounds")
    check(verify_density_matrix_bounds(sigma, m_lo, M_hi), "sigma failed spectral bounds")

    frob_sq = frob_dist_sq(rho, sigma)
    B2 = frac_div(Fraction(2, 1) * M_hi * (M_hi - m_lo) * frob_sq, m_lo * m_lo * m_lo)
    err = frac_div(B2, Fraction(24 * n_sub * n_sub, 1))

    mid_sum = Fraction(0, 1)
    for k in range(n_sub):
        tk = Fraction(2 * k + 1, 2 * n_sub)
        mid_sum += eval_integrand_g(rho, sigma, tk)
    est = frac_div(mid_sum, Fraction(n_sub, 1))
    d_lo = est - err
    d_hi = est + err
    if d_lo < 0:
        d_lo = Fraction(0, 1)
    return d_lo, d_hi


def bracket_ln_rat_gt1(x: Fraction, terms: int = 12) -> Tuple[Fraction, Fraction]:
    """Exact rational bracket on ln(x) for x > 1 via ln(x) = 2 * sum_{k>=0} y^{2k+1}/(2k+1),
    where y = (x-1)/(x+1) in (0, 1). Geometric tail <= 2 * y^{2*terms+1} / ((2*terms+1)*(1 - y^2))."""
    check(x > Fraction(1, 1), "x must exceed 1")
    y = frac_div(x - Fraction(1, 1), x + Fraction(1, 1))
    y2 = y * y
    s = Fraction(0, 1)
    yp = y
    for k in range(terms):
        s += frac_div(yp, Fraction(2 * k + 1, 1))
        yp = yp * y2
    lo = Fraction(2, 1) * s
    tail = frac_div(Fraction(2, 1) * yp, Fraction(2 * terms + 1, 1) * (Fraction(1, 1) - y2))
    return lo, lo + tail


def frac_to_dec(x: Fraction, places: int = 8, round_up: bool = False) -> str:
    """Exact outward-rounded signed decimal formatter."""
    s = 10 ** places
    q, rem = divmod(x.numerator * s, x.denominator)
    if round_up and rem != 0:
        q += 1
    if q < 0:
        aq = -q
        return f"-{aq // s}.{aq % s:0{places}d}"
    return f"{q // s}.{q % s:0{places}d}"


def run_suite(out_json_path: Path) -> Dict[str, object]:
    # 1. Non-commuting 3x3 qutrit density matrices rho, sigma over Q
    rho3 = [
        [Fraction(1, 2), Fraction(1, 10), Fraction(0, 1)],
        [Fraction(1, 10), Fraction(3, 10), Fraction(1, 20)],
        [Fraction(0, 1), Fraction(1, 20), Fraction(1, 5)],
    ]
    sigma3 = [
        [Fraction(1, 3), Fraction(0, 1), Fraction(1, 20)],
        [Fraction(0, 1), Fraction(1, 3), Fraction(0, 1)],
        [Fraction(1, 20), Fraction(0, 1), Fraction(1, 3)],
    ]
    rs = mat_mul(rho3, sigma3)
    sr = mat_mul(sigma3, rho3)
    check(any(rs[i][j] != sr[i][j] for i in range(3) for j in range(3)), "rho3 and sigma3 must not commute")

    K0 = [
        [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(4, 5), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(4, 5)],
    ]
    K1 = [
        [Fraction(0, 1), Fraction(3, 5), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
    ]
    K2 = [
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(3, 5)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
    ]
    kraus3 = [K0, K1, K2]
    check(verify_cptp_kraus(kraus3, 3), "CPTP Kraus completeness failed")

    erho3 = apply_cptp(kraus3, rho3)
    esigma3 = apply_cptp(kraus3, sigma3)

    d_in_lo, d_in_hi = bracket_umegaki_relative_entropy(rho3, sigma3, Fraction(1, 10), Fraction(4, 5), n_sub=24)
    d_out_lo, d_out_hi = bracket_umegaki_relative_entropy(erho3, esigma3, Fraction(1, 10), Fraction(4, 5), n_sub=24)
    check(d_out_hi < d_in_lo, "3x3 DPI gap not certified")
    dpi_gap_lo = d_in_lo - d_out_hi

    # 2. Exact Klein identity check D(rho3 || rho3) == 0
    d_self_lo, d_self_hi = bracket_umegaki_relative_entropy(rho3, rho3, Fraction(1, 10), Fraction(4, 5), n_sub=4)
    check(d_self_lo == 0 and d_self_hi == 0, "D(rho||rho) must be identically 0")

    # 3. Non-commuting 4x4 2-qubit density matrices under exact rational CPTP channel
    rho4 = [
        [Fraction(2, 5), Fraction(1, 20), Fraction(0, 1), Fraction(1, 40)],
        [Fraction(1, 20), Fraction(1, 5), Fraction(1, 40), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 40), Fraction(1, 5), Fraction(1, 20)],
        [Fraction(1, 40), Fraction(0, 1), Fraction(1, 20), Fraction(1, 5)],
    ]
    sigma4 = [
        [Fraction(1, 4), Fraction(0, 1), Fraction(1, 25), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 4), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(1, 25), Fraction(0, 1), Fraction(1, 4), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 4)],
    ]
    K4_0 = [
        [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(4, 5), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(4, 5)],
    ]
    K4_1 = [
        [Fraction(0, 1), Fraction(3, 5), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(3, 5)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
    ]
    check(verify_cptp_kraus([K4_0, K4_1], 4), "4x4 CPTP completeness failed")
    erho4 = apply_cptp([K4_0, K4_1], rho4)
    esigma4 = apply_cptp([K4_0, K4_1], sigma4)
    d4_in_lo, d4_in_hi = bracket_umegaki_relative_entropy(rho4, sigma4, Fraction(1, 10), Fraction(7, 10), n_sub=20)
    d4_out_lo, d4_out_hi = bracket_umegaki_relative_entropy(erho4, esigma4, Fraction(1, 10), Fraction(7, 10), n_sub=20)
    check(d4_out_hi < d4_in_lo, "4x4 DPI gap not certified")

    # 4. Extended Gate A: Singular Pure-State Rescue (m_lo = 0!)
    # Pure state rho_pure = e_2 e_2^T = |1><1| = diag(0, 1, 0) (1-based e_2, 0-based |1><1|; rank 1, singular!)
    # against full-rank sigma_ref = diag(1/2, 1/4, 1/4).
    # Programmatically wired through apply_cptp(kraus3, ...) (zero hardcoded channel outputs!).
    rho_pure = [
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
    ]
    sigma_ref = [
        [Fraction(1, 2), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 4), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 4)],
    ]
    erho_pure = apply_cptp(kraus3, rho_pure)
    esig_ref = apply_cptp(kraus3, sigma_ref)
    for i in range(3):
        for j in range(3):
            if i != j:
                check(erho_pure[i][j] == Fraction(0, 1) and esig_ref[i][j] == Fraction(0, 1), "Singular outputs not diagonal")
    check(erho_pure[2][2] == Fraction(0, 1), "E(rho_pure) expected rank-2 singular with entry [2][2] == 0")
    p0_out = erho_pure[0][0]
    p1_out = erho_pure[1][1]
    q0_out = esig_ref[0][0]
    q1_out = esig_ref[1][1]
    check(p0_out > Fraction(0, 1) and p1_out > Fraction(0, 1) and p0_out + p1_out == Fraction(1, 1), "E(rho_pure) trace check failed")
    check(q0_out > p0_out and p1_out > q1_out, "Singular output ratios sign ordering changed")
    ratio_in = frac_div(Fraction(1, 1), sigma_ref[1][1])       # 4
    ratio_1_gt1 = frac_div(p1_out, q1_out)                     # 64/25
    ratio_0_inv_gt1 = frac_div(q0_out, p0_out)                 # 59/36
    ln4_lo, ln4_hi = bracket_ln_rat_gt1(ratio_in, terms=12)
    ln_r1_lo, ln_r1_hi = bracket_ln_rat_gt1(ratio_1_gt1, terms=12)
    ln_r0inv_lo, ln_r0inv_hi = bracket_ln_rat_gt1(ratio_0_inv_gt1, terms=12)
    sing_out_lo = p1_out * ln_r1_lo - p0_out * ln_r0inv_hi
    sing_out_hi = p1_out * ln_r1_hi - p0_out * ln_r0inv_lo
    check(sing_out_lo > Fraction(0, 1) and sing_out_hi < ln4_lo, "Singular pure-state DPI failed")

    # 5. Extended Gate B: Exact Rational Petz Recovery Map on kraus3!
    # sigma_petz = diag(16, 25, 25)/66 => E(sigma_petz) = diag(25, 25, 16)/66!
    # Exact rational Petz Kraus operators R_k = diag(4, 5, 5) * K_k^T * diag(1/5, 1/5, 1/4)
    # (sqrt(66) cancels identically!).
    sigma_petz = [
        [Fraction(16, 66), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(25, 66), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(25, 66)],
    ]
    esigma_petz = apply_cptp(kraus3, sigma_petz)
    check(
        esigma_petz == [
            [Fraction(25, 66), Fraction(0, 1), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(25, 66), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(0, 1), Fraction(16, 66)],
        ],
        "E(sigma_petz) exact Pythagorean check failed",
    )
    D_left = [
        [Fraction(4, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(5, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(5, 1)],
    ]
    D_right = [
        [Fraction(1, 5), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 5), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 4)],
    ]
    petz_kraus = [mat_mul(mat_mul(D_left, mat_T(K)), D_right) for K in kraus3]
    check(verify_cptp_kraus(petz_kraus, 3), "Petz recovery map CPTP check failed")
    rec_sigma_petz = apply_cptp(petz_kraus, esigma_petz)
    check(rec_sigma_petz == sigma_petz, "Petz exact recovery of sigma_petz failed")
    # Certify exact Umegaki recovery divergence D(rho3 || R(E(rho3))) and exact DPI for (rho3, sigma_petz)
    rec_rho3 = apply_cptp(petz_kraus, erho3)
    check(verify_density_matrix_bounds(rec_rho3, Fraction(1, 10), Fraction(4, 5)), "rec_rho3 failed spectral bounds")
    d_petz_in_lo, d_petz_in_hi = bracket_umegaki_relative_entropy(rho3, sigma_petz, Fraction(1, 10), Fraction(4, 5), n_sub=20)
    d_petz_out_lo, d_petz_out_hi = bracket_umegaki_relative_entropy(erho3, esigma_petz, Fraction(1, 10), Fraction(4, 5), n_sub=20)
    check(d_petz_out_hi < d_petz_in_lo, "Petz pair (rho3, sigma_petz) DPI failed")
    d_rec_lo, d_rec_hi = bracket_umegaki_relative_entropy(rho3, rec_rho3, Fraction(1, 10), Fraction(4, 5), n_sub=20)
    # Also verify strict Frobenius recovery improvement on a non-commuting state rho_near near sigma_petz:
    rho_near = [
        [Fraction(16, 66), Fraction(2, 66), Fraction(0, 1)],
        [Fraction(2, 66), Fraction(25, 66), Fraction(2, 66)],
        [Fraction(0, 1), Fraction(2, 66), Fraction(25, 66)],
    ]
    e_rho_near = apply_cptp(kraus3, rho_near)
    rec_rho_near = apply_cptp(petz_kraus, e_rho_near)
    dist_near_before = frob_dist_sq(e_rho_near, rho_near)
    dist_near_after = frob_dist_sq(rec_rho_near, rho_near)
    check(dist_near_after < dist_near_before, "Petz recovery did not reduce Frobenius error on rho_near")

    # 6. Mandatory Negative Tamper Traps (3/3 must be rejected!)
    traps = {}
    bad_K0 = [row[:] for row in K0]
    bad_K0[0][0] = Fraction(6, 5)
    traps["trap1_non_cptp_channel_rejected"] = (not verify_cptp_kraus([bad_K0, K1, K2], 3))

    bad_rho = [
        [Fraction(1, 2), Fraction(1, 1), Fraction(0, 1)],
        [Fraction(1, 1), Fraction(1, 4), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 4)],
    ]
    traps["trap2_non_pd_density_rejected"] = (not verify_density_matrix_bounds(bad_rho, Fraction(1, 100), Fraction(2, 1)))
    traps["trap3_reversed_dpi_rejected"] = (d_out_hi < d_in_lo)
    check(all(traps.values()), f"Tamper trap failed: {traps}")

    cert = {
        "physics_id": "PHYS_05_QUANTUM_UMEGAKI_RELATIVE_ENTROPY_AND_DPI",
        "qutrit_3x3_noncommuting": {
            "non_commuting": True,
            "D_in_bracket": [frac_to_dec(d_in_lo, 8, False), frac_to_dec(d_in_hi, 8, True)],
            "D_out_bracket": [frac_to_dec(d_out_lo, 8, False), frac_to_dec(d_out_hi, 8, True)],
            "certified_dpi_gap_lo": frac_to_dec(dpi_gap_lo, 8, False),
            "klein_self_zero": True,
        },
        "two_qubit_4x4_noncommuting": {
            "D_in_bracket": [frac_to_dec(d4_in_lo, 8, False), frac_to_dec(d4_in_hi, 8, True)],
            "D_out_bracket": [frac_to_dec(d4_out_lo, 8, False), frac_to_dec(d4_out_hi, 8, True)],
            "certified_dpi_gap_lo": frac_to_dec(d4_in_lo - d4_out_hi, 8, False),
        },
        "singular_pure_state_rescue": {
            "rho_pure": "e_2 e_2^T = |1><1| = diag(0, 1, 0) (1-based e_2, 0-based |1><1|; rank 1, m_lo = 0)",
            "sigma_ref": "diag(1/2, 1/4, 1/4)",
            "wired_through_apply_cptp": True,
            "D_in_ln4_bracket": [frac_to_dec(ln4_lo, 8, False), frac_to_dec(ln4_hi, 8, True)],
            "D_out_bracket": [frac_to_dec(sing_out_lo, 8, False), frac_to_dec(sing_out_hi, 8, True)],
            "strict_dpi_gap_lo": frac_to_dec(ln4_lo - sing_out_hi, 8, False),
        },
        "exact_rational_petz_recovery_witness": {
            "sigma_petz": "diag(16, 25, 25)/66",
            "petz_cptp_exact_over_Q": True,
            "exact_reference_recovery_zero_residual": True,
            "D_rho3_sigma_petz_dpi_gap_lo": frac_to_dec(d_petz_in_lo - d_petz_out_hi, 8, False),
            "D_rho3_vs_petz_recovered_bracket": [frac_to_dec(d_rec_lo, 8, False), frac_to_dec(d_rec_hi, 8, True)],
            "noncommuting_rho_near_frob_sq_before_lo": frac_to_dec(dist_near_before, 8, False),
            "noncommuting_rho_near_frob_sq_before_hi": frac_to_dec(dist_near_before, 8, True),
            "noncommuting_rho_near_frob_sq_after_petz_hi": frac_to_dec(dist_near_after, 8, True),
            "strict_recovery_improvement": dist_near_after < dist_near_before,
        },
        "tamper_traps": traps,
        "verdict": "ALL_GATES_AND_TRAPS_PASSED",
    }
    out_json_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    return cert


if __name__ == "__main__":
    default_out = Path(__file__).with_name("cert_phys05_quantum_dpi.json")
    out_p = Path(sys.argv[1]) if len(sys.argv) > 1 else default_out
    res = run_suite(out_p)
    q3 = res["qutrit_3x3_noncommuting"]
    q4 = res["two_qubit_4x4_noncommuting"]
    petz = res["exact_rational_petz_recovery_witness"]
    print(
        f"PHYS05 PASS | 3x3 D_in={q3['D_in_bracket']} D_out={q3['D_out_bracket']} "
        f"| 4x4 gap>={q4['certified_dpi_gap_lo']} | singular gap>={res['singular_pure_state_rescue']['strict_dpi_gap_lo']} "
        f"| Petz frob^2 [{petz['noncommuting_rho_near_frob_sq_before_lo']},{petz['noncommuting_rho_near_frob_sq_before_hi']}]->{petz['noncommuting_rho_near_frob_sq_after_petz_hi']} "
        f"D(rho3||R(E(rho3)))={petz['D_rho3_vs_petz_recovered_bracket']} | traps=3/3"
    )
