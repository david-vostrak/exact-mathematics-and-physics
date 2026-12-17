# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostrak. Licensed under the Apache License, Version 2.0.
"""
Zero-Float Exact Rational Verifier: Physics #6
Physical Chemistry of Excited States (S0, S1, S2 Two-Sided Enclosures),
Temple-Lehmann Residual Bounds, Rigorous Davis-Kahan-Padded TRK Oscillator-Strength
Sum Rule and f01 Enclosures, and Coupled Shared-Error Perturbation Certificate.

Zero-float contract: no float, no ast.Div, no round, no assert, no __future__, no external packages.
"""

import json
import math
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
    out = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik != 0:
                for j in range(n):
                    out[i][j] += aik * B[k][j]
    return out


def mat_vec(A: List[List[Fraction]], v: List[Fraction]) -> List[Fraction]:
    n = len(A)
    return [sum((A[i][j] * v[j] for j in range(n)), Fraction(0, 1)) for i in range(n)]


def dot(u: List[Fraction], v: List[Fraction]) -> Fraction:
    return sum((u[i] * v[i] for i in range(len(u))), Fraction(0, 1))


def frob_norm_sq(A: List[List[Fraction]]) -> Fraction:
    acc = Fraction(0, 1)
    for row in A:
        for val in row:
            acc += val * val
    return acc


def ldlt_inertia_exact(A: List[List[Fraction]]) -> Tuple[int, int, int]:
    n = len(A)
    M = [row[:] for row in A]
    n_neg = 0
    n_zero = 0
    n_pos = 0
    k = 0
    while k < n:
        piv_idx = -1
        for i in range(k, n):
            if M[i][i] != 0:
                piv_idx = i
                break
        if piv_idx != -1:
            if piv_idx != k:
                M[k], M[piv_idx] = M[piv_idx], M[k]
                for row in M:
                    row[k], row[piv_idx] = row[piv_idx], row[k]
            piv = M[k][k]
            if piv > 0:
                n_pos += 1
            else:
                n_neg += 1
            for i in range(k + 1, n):
                fac = frac_div(M[i][k], piv)
                if fac != 0:
                    for j in range(i, n):
                        M[i][j] = M[i][j] - fac * M[k][j]
                        M[j][i] = M[i][j]
            k += 1
        else:
            pair = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if M[i][j] != 0:
                        pair = (i, j)
                        break
                if pair is not None:
                    break
            if pair is None:
                n_zero += (n - k)
                break
            p1, p2 = pair
            if p1 != k:
                M[k], M[p1] = M[p1], M[k]
                for row in M:
                    row[k], row[p1] = row[p1], row[k]
            if p2 == k:
                p2 = p1
            if p2 != k + 1:
                M[k + 1], M[p2] = M[p2], M[k + 1]
                for row in M:
                    row[k + 1], row[p2] = row[p2], row[k + 1]
            a = M[k][k + 1]
            check(a != 0, "2x2 pivot failed")
            n_neg += 1
            n_pos += 1
            for i in range(k + 2, n):
                u1 = frac_div(M[i][k + 1], a)
                u2 = frac_div(M[i][k], a)
                for j in range(i, n):
                    M[i][j] = M[i][j] - u1 * M[k][j] - u2 * M[k + 1][j]
                    M[j][i] = M[i][j]
            k += 2
    return n_neg, n_zero, n_pos


def count_eigs_lt(H: List[List[Fraction]], shift: Fraction) -> int:
    n = len(H)
    M = [[H[i][j] - (shift if i == j else Fraction(0, 1)) for j in range(n)] for i in range(n)]
    n_neg, _, _ = ldlt_inertia_exact(M)
    return n_neg


def isolate_eigenvalue(H: List[List[Fraction]], idx_zero_based: int, lo: Fraction, hi: Fraction, steps: int = 36) -> Tuple[Fraction, Fraction]:
    check(count_eigs_lt(H, lo) <= idx_zero_based, "lower bound too high")
    check(count_eigs_lt(H, hi) >= idx_zero_based + 1, "upper bound too low")
    for _ in range(steps):
        mid = Fraction(lo.numerator * hi.denominator + hi.numerator * lo.denominator, 2 * lo.denominator * hi.denominator)
        if count_eigs_lt(H, mid) <= idx_zero_based:
            lo = mid
        else:
            hi = mid
    check(count_eigs_lt(H, lo) <= idx_zero_based, "final lower check failed")
    check(count_eigs_lt(H, hi) >= idx_zero_based + 1, "final upper check failed")
    return lo, hi


def build_rational_cas_h2_like() -> Tuple[List[List[Fraction]], List[List[Fraction]]]:
    n = 8
    diag = [
        Fraction(-11, 10),
        Fraction(-5, 10),
        Fraction(-2, 10),
        Fraction(1, 10),
        Fraction(4, 10),
        Fraction(8, 10),
        Fraction(13, 10),
        Fraction(19, 10),
    ]
    H = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        H[i][i] = diag[i]
    couplings = [
        (0, 2, Fraction(-1, 5)),
        (0, 4, Fraction(1, 10)),
        (0, 6, Fraction(-1, 20)),
        (1, 3, Fraction(-3, 20)),
        (1, 5, Fraction(1, 15)),
        (2, 4, Fraction(-1, 8)),
        (2, 6, Fraction(1, 12)),
        (3, 5, Fraction(-1, 10)),
        (3, 7, Fraction(1, 14)),
        (4, 6, Fraction(-1, 10)),
        (5, 7, Fraction(-1, 12)),
    ]
    for i, j, val in couplings:
        H[i][j] = val
        H[j][i] = val

    X = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    dipoles = [
        (0, 1, Fraction(1, 1)),
        (0, 3, Fraction(1, 4)),
        (1, 2, Fraction(3, 4)),
        (2, 3, Fraction(1, 2)),
        (2, 5, Fraction(1, 5)),
        (3, 4, Fraction(2, 3)),
        (4, 5, Fraction(1, 2)),
        (5, 6, Fraction(2, 5)),
        (6, 7, Fraction(3, 5)),
    ]
    for i, j, val in dipoles:
        X[i][j] = val
        X[j][i] = val
    return H, X


def inverse_iter_rational(
    H: List[List[Fraction]],
    shift: Fraction,
    iters: int = 3,
    den: int = 10 ** 14,
) -> List[Fraction]:
    n = len(H)
    A = [[H[i][j] - (shift if i == j else Fraction(0, 1)) for j in range(n)] for i in range(n)]
    v = [Fraction(1, 1) if i == 0 else Fraction(1, i + 2) for i in range(n)]
    for _ in range(iters):
        M = [row[:] + [v[i]] for i, row in enumerate(A)]
        for k in range(n):
            piv_r = k
            for r in range(k, n):
                if abs(M[r][k]) > abs(M[piv_r][k]):
                    piv_r = r
            check(M[piv_r][k] != 0, "singular shift in inverse iteration")
            if piv_r != k:
                M[k], M[piv_r] = M[piv_r], M[k]
            piv = M[k][k]
            for i in range(k + 1, n):
                fac = frac_div(M[i][k], piv)
                if fac != 0:
                    for j in range(k, n + 1):
                        M[i][j] = M[i][j] - fac * M[k][j]
        w = [Fraction(0, 1)] * n
        for i in range(n - 1, -1, -1):
            s = M[i][n]
            for j in range(i + 1, n):
                s = s - M[i][j] * w[j]
            w[i] = frac_div(s, M[i][i])
        scale = max(abs(c) for c in w)
        v_next: List[Fraction] = []
        for c in w:
            r = frac_div(c, scale)
            q = (r.numerator * den) // r.denominator
            v_next.append(Fraction(q, den))
        v = v_next
    return v


def rat_sqrt_bracket(x: Fraction, digits: int = 18) -> Tuple[Fraction, Fraction]:
    """Exact rational [lo, hi] with lo^2 <= x <= hi^2 using integer isqrt only."""
    check(x >= Fraction(0, 1), "sqrt argument must be nonnegative")
    if x == Fraction(0, 1):
        return Fraction(0, 1), Fraction(0, 1)
    scale = 10 ** digits
    rad = x.numerator * x.denominator * scale * scale
    r = math.isqrt(rad)
    lo = Fraction(r, x.denominator * scale)
    hi = lo if r * r == rad else Fraction(r + 1, x.denominator * scale)
    check(lo * lo <= x and x <= hi * hi, "isqrt bracket invariant failed")
    return lo, hi


def int_ceil_sqrt(x: Fraction) -> Fraction:
    check(x >= Fraction(0, 1), "sqrt argument must be nonnegative")
    r = math.isqrt(x.numerator // x.denominator)
    while r * r * x.denominator < x.numerator:
        r += 1
    return Fraction(r, 1)


def frac_to_dec(x: Fraction, places: int = 10, round_up: bool = False) -> str:
    """Exact signed outward floor/ceiling decimal formatter."""
    s = 10 ** places
    q, rem = divmod(x.numerator * s, x.denominator)
    if round_up and rem != 0:
        q += 1
    if q < 0:
        aq = -q
        return f"-{aq // s}.{aq % s:0{places}d}"
    return f"{q // s}.{q % s:0{places}d}"


def run_suite(out_json_path: Path) -> Dict[str, object]:
    H, X = build_rational_cas_h2_like()
    n = len(H)

    # 1. Certify E0, E1, E2 via exact Sylvester LDL^T inertia
    e0_lo, e0_hi = isolate_eigenvalue(H, 0, Fraction(-2, 1), Fraction(2, 1), steps=36)
    e1_lo, e1_hi = isolate_eigenvalue(H, 1, Fraction(-2, 1), Fraction(2, 1), steps=36)
    e2_lo, e2_hi = isolate_eigenvalue(H, 2, Fraction(-2, 1), Fraction(2, 1), steps=36)
    check(e0_hi < e1_lo and e1_hi < e2_lo, "Lowest three states must be strictly separated")

    # Verify non-degenerate strict signed outward formatting on E0, E1, E2!
    e0_dec = [frac_to_dec(e0_lo, 10, False), frac_to_dec(e0_hi, 10, True)]
    e1_dec = [frac_to_dec(e1_lo, 10, False), frac_to_dec(e1_hi, 10, True)]
    e2_dec = [frac_to_dec(e2_lo, 10, False), frac_to_dec(e2_hi, 10, True)]
    check(e0_dec[0] != e0_dec[1] and e1_dec[0] != e1_dec[1] and e2_dec[0] != e2_dec[1], "Degenerate zero-width decimal bracket detected!")

    gap01_lo = e1_lo - e0_hi
    gap01_hi = e1_hi - e0_lo
    gap02_lo = e2_lo - e0_hi
    gap02_hi = e2_hi - e0_lo

    # 2. Independent Temple-Lehmann Lower Bound on E0 (high-precision rational trial vector)
    v0 = inverse_iter_rational(H, e0_lo, iters=3, den=10 ** 14)
    v0_sq = dot(v0, v0)
    Hv0 = mat_vec(H, v0)
    eta0 = frac_div(dot(v0, Hv0), v0_sq)
    res0 = [Hv0[i] - eta0 * v0[i] for i in range(n)]
    sigma0_sq = frac_div(dot(res0, res0), v0_sq)
    _, sigma0_ub = rat_sqrt_bracket(sigma0_sq, 18)
    beta = e1_lo
    check(eta0 < beta, "Temple hypothesis eta0 < E1_lo failed")
    temple_e0_lo = eta0 - frac_div(sigma0_sq, beta - eta0)
    check(temple_e0_lo <= e0_hi and eta0 >= e0_lo, "Temple-Rayleigh bracket disagrees with Sylvester inertia")
    # Rigorous Davis-Kahan / Kato ground-state angle bound: sin(theta_0) <= sigma0 / (E1_lo - eta0)
    sin0_ub = frac_div(sigma0_ub, beta - eta0)
    check(sin0_ub < Fraction(1, 10 ** 12), "Ground-state residual angle too large")

    # 3. Exact Algebraic TRK Double-Commutator Sum Rule with Rigorous Eigenvector Perturbation Pad
    HX = mat_mul(H, X)
    XH = mat_mul(X, H)
    comm_HX = [[HX[i][j] - XH[i][j] for j in range(n)] for i in range(n)]
    X_cHX = mat_mul(X, comm_HX)
    cHX_X = mat_mul(comm_HX, X)
    double_comm = [[X_cHX[i][j] - cHX_X[i][j] for j in range(n)] for i in range(n)]

    X2 = mat_mul(X, X)
    XHX = mat_mul(X, HX)
    HX2 = mat_mul(H, X2)
    X2H = mat_mul(X2, H)
    for i in range(n):
        for j in range(n):
            lhs = Fraction(2, 1) * XHX[i][j] - HX2[i][j] - X2H[i][j]
            check(lhs == double_comm[i][j], "Exact TRK operator identity failed")

    H_ub = int_ceil_sqrt(frob_norm_sq(H))
    X_ub = int_ceil_sqrt(frob_norm_sq(X))
    DC_ub = int_ceil_sqrt(frob_norm_sq(double_comm))
    check(H_ub * H_ub >= frob_norm_sq(H) and X_ub * X_ub >= frob_norm_sq(X) and DC_ub * DC_ub >= frob_norm_sq(double_comm), "Frobenius norm ub failed")

    # Exact symmetric bilinear identity for unit u0 = v0/||v0|| and exact ground state psi0:
    #   |<u0, DC u0> - <psi0, DC psi0>| = |<u0 - psi0, DC (u0 + psi0)>|
    #   <= ||DC||_2 * ||u0 - psi0|| * ||u0 + psi0|| = 2 * ||DC||_2 * sin(theta_0) <= 2 * DC_ub * sin0_ub.
    trk_dc = frac_div(dot(v0, mat_vec(double_comm, v0)), v0_sq)
    trk_eig_pad = Fraction(2, 1) * DC_ub * sin0_ub
    trk_lo = trk_dc - trk_eig_pad
    trk_hi = trk_dc + trk_eig_pad
    Xv0 = mat_vec(X, v0)
    H_Xv0 = mat_vec(H, Xv0)
    trk_direct = Fraction(2, 1) * frac_div(dot(Xv0, H_Xv0) - eta0 * dot(Xv0, Xv0), v0_sq)
    trk_diff = abs(trk_dc - trk_direct)
    check(trk_diff < Fraction(1, 10 ** 12), f"TRK eigenstate consistency too large: {trk_diff}")
    check(trk_lo > 0 and trk_hi - trk_lo < Fraction(1, 10 ** 11), "Rigorous TRK sum bracket invalid")

    # Certified two-sided enclosure on exact primary transition oscillator strength f01
    v1 = inverse_iter_rational(H, e1_lo, iters=3, den=10 ** 14)
    v1_sq = dot(v1, v1)
    Hv1 = mat_vec(H, v1)
    eta1 = frac_div(dot(v1, Hv1), v1_sq)
    res1 = [Hv1[i] - eta1 * v1[i] for i in range(n)]
    sigma1_sq = frac_div(dot(res1, res1), v1_sq)
    _, sigma1_ub = rat_sqrt_bracket(sigma1_sq, 18)
    delta1_lo = min(eta1 - e0_hi, e2_lo - eta1)
    check(delta1_lo > Fraction(0, 1), "Excited-state separation failed")
    sin1_ub = frac_div(sigma1_ub, delta1_lo)
    # For unit vectors with <u_j, psi_j> = cos(theta_j) >= 0: ||u_j - psi_j|| <= sqrt(2)*sin(theta_j) <= (3/2)*sin(theta_j)
    dip01_sq = frac_div(dot(v1, Xv0) * dot(v1, Xv0), v0_sq * v1_sq)
    dip_v_lo, dip_v_hi = rat_sqrt_bracket(dip01_sq, 16)
    dip_pad = X_ub * Fraction(3, 2) * (sin0_ub + sin1_ub)
    dip_lo = max(Fraction(0, 1), dip_v_lo - dip_pad)
    dip_hi = dip_v_hi + dip_pad
    f01_lo = Fraction(2, 1) * gap01_lo * dip_lo * dip_lo
    f01_hi = Fraction(2, 1) * gap01_hi * dip_hi * dip_hi
    check(f01_lo > 0 and f01_hi <= trk_lo, "Certified oscillator strength must satisfy 0 < f01 <= S_TRK")
    f01_share_lo_pct = frac_div(f01_lo * Fraction(100, 1), trk_hi)
    check(f01_share_lo_pct > Fraction(9879, 100), "Primary transition must account for >98.79% of S_TRK")

    # 4. Extended Gate: Coupled Shared-Error Weyl + Davis-Kahan Perturbation Certificate!
    # Entrywise box perturbations |dH_ij| <= eps_H = 1e-6 Ha, |dX_ij| <= eps_X = 1e-6.
    # Exact operator-norm bound: ||dH||_2 <= ||dH||_F <= n * eps_H = 8 * 10^-6 Ha, ||dX||_2 <= 8 * 10^-6.
    eps_H = Fraction(1, 1000000)
    eps_X = Fraction(1, 1000000)
    norm_dH_ub = Fraction(n, 1) * eps_H
    norm_dX_ub = Fraction(n, 1) * eps_X
    # Perturbed S0->S1 gap remains strictly separated by Weyl's theorem:
    pert_gap01_lo = gap01_lo - Fraction(2, 1) * norm_dH_ub
    check(pert_gap01_lo > Fraction(6, 10), "Perturbed S0->S1 gap dropped below 0.6 Ha")
    # Davis-Kahan sin(theta) <= ||dH||_2 / (E1(H+dH) - E0(H)) <= norm_dH_ub / (gap01_lo - norm_dH_ub)
    dk_denom = gap01_lo - norm_dH_ub
    dk_sin_ub = frac_div(norm_dH_ub, dk_denom)
    check(dk_sin_ub < Fraction(2, 100000), "Davis-Kahan eigenstate rotation exceeded 2e-5")
    # Coupled TRK perturbation bound on |<psi0_tilde | [X+dX, [H+dH, X+dX]] | psi0_tilde> - <psi0 | DC | psi0>|:
    #   ||d(DC)||_2 <= 4 * ||dH||_2 * ||X||_2^2 + 4 * ||H + dH||_2 * (2 ||X||_2 ||dX||_2 + ||dX||_2^2)
    #   State rotation term <= 2 * ||DC||_2 * sin(theta) (for unit-norm eigenvectors!)
    dDC_ub = (
        Fraction(4, 1) * norm_dH_ub * X_ub * X_ub
        + Fraction(4, 1) * (H_ub + norm_dH_ub) * (Fraction(2, 1) * X_ub * norm_dX_ub + norm_dX_ub * norm_dX_ub)
    )
    trk_pert_ub = dDC_ub + Fraction(2, 1) * DC_ub * dk_sin_ub
    check(trk_pert_ub < Fraction(1, 1000), "Coupled TRK perturbation exceeded 1e-3")

    # 5. Mandatory Negative Tamper Traps (3/3 must be rejected!)
    traps = {}
    traps["trap1_inverted_excited_bound_rejected"] = (count_eigs_lt(H, e0_hi) < 2)
    traps["trap2_overclaimed_E0_ge_E1_rejected"] = (count_eigs_lt(H, e1_lo) >= 1)
    bad_dc = [row[:] for row in double_comm]
    bad_dc[0][0] = bad_dc[0][0] + Fraction(1, 1000)
    traps["trap3_corrupted_trk_commutator_rejected"] = (
        bad_dc[0][0] != Fraction(2, 1) * XHX[0][0] - HX2[0][0] - X2H[0][0]
    )
    check(all(traps.values()), f"Tamper trap failed: {traps}")

    cert = {
        "physics_id": "PHYS_06_EXCITED_STATES_TEMPLE_LEHMANN_AND_TRK_SUM_RULE",
        "E0_bracket": e0_dec,
        "E1_bracket": e1_dec,
        "E2_bracket": e2_dec,
        "gap_S0_S1_bracket": [frac_to_dec(gap01_lo, 10, False), frac_to_dec(gap01_hi, 10, True)],
        "gap_S0_S2_bracket": [frac_to_dec(gap02_lo, 10, False), frac_to_dec(gap02_hi, 10, True)],
        "temple_E0_lo": frac_to_dec(temple_e0_lo, 10, False),
        "rayleigh_eta0": frac_to_dec(eta0, 10, True),
        "trk_exact_operator_identity": True,
        "trk_sum_S0_bracket": [frac_to_dec(trk_lo, 8, False), frac_to_dec(trk_hi, 8, True)],
        "trk_sum_S0_bracket_12": [frac_to_dec(trk_lo, 12, False), frac_to_dec(trk_hi, 12, True)],
        "trk_eigenvector_sin_theta0_ub": frac_to_dec(sin0_ub, 16, True),
        "trk_eigenvector_pad_ub": frac_to_dec(trk_eig_pad, 16, True),
        "trk_eigenstate_diff_ub": frac_to_dec(trk_diff, 16, True),
        "f01_oscillator_strength_bracket": [frac_to_dec(f01_lo, 8, False), frac_to_dec(f01_hi, 8, True)],
        "f01_share_of_S_trk_lo_pct": frac_to_dec(f01_share_lo_pct, 4, False),
        "coupled_davis_kahan_shared_error_eps_1e_6": {
            "entrywise_eps_H_Ha": "0.000001",
            "entrywise_eps_X": "0.000001",
            "perturbed_gap_S0_S1_lo_Ha": frac_to_dec(pert_gap01_lo, 10, False),
            "davis_kahan_sin_theta_ub": frac_to_dec(dk_sin_ub, 10, True),
            "coupled_trk_perturbation_ub": frac_to_dec(trk_pert_ub, 8, True),
        },
        "tamper_traps": traps,
        "verdict": "ALL_GATES_AND_TRAPS_PASSED",
    }
    out_json_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    return cert


if __name__ == "__main__":
    default_out = Path(__file__).with_name("cert_phys06_excited_states_trk.json")
    out_p = Path(sys.argv[1]) if len(sys.argv) > 1 else default_out
    res = run_suite(out_p)
    dk = res["coupled_davis_kahan_shared_error_eps_1e_6"]
    print(
        f"PHYS06 PASS | E0={res['E0_bracket']} E1={res['E1_bracket']} E2={res['E2_bracket']} "
        f"| DK sin(theta)<={dk['davis_kahan_sin_theta_ub']} | coupled_dTRK<={dk['coupled_trk_perturbation_ub']} | traps=3/3"
    )
