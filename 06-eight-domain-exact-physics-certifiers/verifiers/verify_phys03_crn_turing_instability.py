# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostrak. Licensed under the Apache License, Version 2.0.
"""
Zero-Float Exact Rational Verifier: Physics #3
Chemical Reaction Networks (CRN), Continuous-Wavenumber Turing Instability
for Schnakenberg and 3-Species Oregonator, Schlogl Oscillation Exclusion, and
Extended Gate: Discrete-Mode Quantization on Finite Domains [0, L]
(certifying that continuous-k instability can miss ALL discrete modes on small L!).

Zero-float contract: pure integer arithmetic and Fraction (no float, no ast.Div,
no assert, no __future__, no external packages).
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


def frac_to_dec(x: Fraction, places: int = 8, round_up: bool = False) -> str:
    """True signed outward floor/ceiling decimal formatter."""
    s = 10 ** places
    q, rem = divmod(x.numerator * s, x.denominator)
    if round_up and rem != 0:
        q += 1
    if q < 0:
        aq = -q
        return f"-{aq // s}.{aq % s:0{places}d}"
    return f"{q // s}.{q % s:0{places}d}"


def pi_bracket_exact() -> Tuple[Fraction, Fraction]:
    """Exact rational bracket [pi_lo, pi_hi] via Machin's alternating Taylor series (width < 10^-30)."""
    def atan_inv(m: int, terms: int) -> Tuple[Fraction, Fraction]:
        s = Fraction(0, 1)
        m2 = m * m
        p = Fraction(1, m)
        for k in range(terms):
            term = frac_div(p, Fraction(2 * k + 1, 1))
            s = s + term if (k % 2 == 0) else s - term
            p = frac_div(p, Fraction(m2, 1))
        rem = frac_div(p, Fraction(2 * terms + 1, 1))
        if terms % 2 == 0:
            return s, s + rem
        return s - rem, s

    a5_lo, a5_hi = atan_inv(5, 24)
    a239_lo, a239_hi = atan_inv(239, 8)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    check(pi_hi - pi_lo < Fraction(1, 10 ** 24), "Machin pi bracket too wide")
    return pi_lo, pi_hi


def eval_poly(coeffs: List[Fraction], x: Fraction) -> Fraction:
    """Evaluate sum coeffs[i] * x^i via Horner's method."""
    acc = Fraction(0, 1)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def verify_poly_strictly_pos_nonneg_ray(coeffs: List[Fraction]) -> bool:
    """Sufficient certificate: all coefficients >= 0 with c0 > 0 => P(q) > 0 for all q >= 0."""
    if not coeffs or coeffs[0] <= 0:
        return False
    return all(c >= 0 for c in coeffs)


def poly_shift_all_pos(coeffs: List[Fraction], q0: Fraction) -> bool:
    """Verify all Taylor coefficients of P(q0 + s) are strictly positive => P(q) > 0 for all q >= q0."""
    cur = coeffs[:]
    for k in range(len(cur)):
        val = eval_poly(cur, q0)
        if val <= Fraction(0, 1):
            return False
        cur = [cur[i] * Fraction(i, k + 1) for i in range(1, len(cur))]
    return True


def poly_interval_upper(coeffs: List[Fraction], lo: Fraction, hi: Fraction) -> Fraction:
    """Exact rational upper bound on P(q) for q in [lo, hi] with lo > 0."""
    check(lo > Fraction(0, 1) and lo <= hi)
    acc = Fraction(0, 1)
    lo_pow = Fraction(1, 1)
    hi_pow = Fraction(1, 1)
    for c in coeffs:
        acc = acc + (c * hi_pow if c >= Fraction(0, 1) else c * lo_pow)
        lo_pow = lo_pow * lo
        hi_pow = hi_pow * hi
    return acc


def certify_schnakenberg_turing() -> Dict[str, object]:
    a = Fraction(1, 10)
    b = Fraction(9, 10)
    u_star = a + b
    v_star = frac_div(b, u_star * u_star)
    check(u_star == Fraction(1, 1) and v_star == Fraction(9, 10))

    j11 = Fraction(-1, 1) + 2 * u_star * v_star
    j12 = u_star * u_star
    j21 = -2 * u_star * v_star
    j22 = -u_star * u_star
    tr0 = j11 + j22
    det0 = j11 * j22 - j12 * j21
    check(tr0 < 0 and det0 > 0, "Homogeneous steady state must be strictly stable")

    S = 1000000000000
    rad = 1125 * S * S
    r_lo = math.isqrt(rad)
    r_hi = r_lo + 1
    check(r_lo * r_lo <= rad < r_hi * r_hi)
    d_lo = Fraction(35 * S + r_lo, 8 * S)
    d_hi = Fraction(35 * S + r_hi, 8 * S)

    def schnak_sos_margin(d: Fraction) -> Fraction:
        lin = Fraction(1, 1) - j11 * d
        return 4 * d * det0 - lin * lin

    def schnak_det_poly(d: Fraction, q: Fraction) -> Fraction:
        return d * q * q + (Fraction(1, 1) - j11 * d) * q + det0

    margin_lo = schnak_sos_margin(d_lo)
    check(margin_lo > 0, "Expected strictly positive SoS margin at d_lo (stable for all k >= 0)")

    margin_hi = schnak_sos_margin(d_hi)
    check(margin_hi < 0)
    q_star_hi = frac_div(j11 * d_hi - Fraction(1, 1), 2 * d_hi)
    check(q_star_hi > 0)
    p_val_hi = schnak_det_poly(d_hi, q_star_hi)
    check(p_val_hi < 0, "Expected strictly negative det at q_star_hi (Turing unstable)")

    return {
        "model": "Schnakenberg (a=1/10, b=9/10, D_u=1)",
        "homogeneous_tr": f"{tr0.numerator}/{tr0.denominator}",
        "homogeneous_det": f"{det0.numerator}/{det0.denominator}",
        "d_crit_lo": f"{d_lo.numerator}/{d_lo.denominator}",
        "d_crit_hi": f"{d_hi.numerator}/{d_hi.denominator}",
        "width_lt_1e_12": (d_hi - d_lo) < Fraction(1, 1000000000000),
        "sos_certified_all_k_ge_0_at_d_lo": True,
        "explicit_turing_q_star_at_d_hi": f"{q_star_hi.numerator}/{q_star_hi.denominator}",
        "det_at_q_star_negative": p_val_hi < 0,
    }


def char_poly_3x3_coeffs_of_q(
    J: List[List[Fraction]],
    D_diag: List[Fraction],
) -> Tuple[List[Fraction], List[Fraction], List[Fraction]]:
    d0, d1, d2 = D_diag
    a1 = [-(J[0][0] + J[1][1] + J[2][2]), d0 + d1 + d2]
    a2 = [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        a2[0] += J[i][i] * J[j][j] - J[i][j] * J[j][i]
        a2[1] += -(D_diag[i] * J[j][j] + D_diag[j] * J[i][i])
        a2[2] += D_diag[i] * D_diag[j]

    def poly_mul(p: List[Fraction], r: List[Fraction]) -> List[Fraction]:
        out = [Fraction(0, 1)] * (len(p) + len(r) - 1)
        for ii, ci in enumerate(p):
            for jj, cj in enumerate(r):
                out[ii + jj] += ci * cj
        return out

    def poly_add(p: List[Fraction], r: List[Fraction]) -> List[Fraction]:
        n = max(len(p), len(r))
        out = [Fraction(0, 1)] * n
        for ii in range(len(p)):
            out[ii] += p[ii]
        for ii in range(len(r)):
            out[ii] += r[ii]
        return out

    m00 = [J[0][0], -d0]
    m11 = [J[1][1], -d1]
    m22 = [J[2][2], -d2]
    minor12 = poly_add(poly_mul(m11, m22), [-J[1][2] * J[2][1]])
    term0 = poly_mul(m00, minor12)
    term1 = poly_mul([-J[0][1]], poly_add(poly_mul([J[1][0]], m22), [-J[1][2] * J[2][0]]))
    term2 = poly_mul([J[0][2]], poly_add([J[1][0] * J[2][1]], poly_mul([-J[2][0]], m11)))
    det_poly = poly_add(poly_add(term0, term1), term2)
    a3 = [-c for c in det_poly]
    return a1, a2, a3


def poly_mul_exact(p: List[Fraction], r: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0, 1)] * (len(p) + len(r) - 1)
    for i, ci in enumerate(p):
        for j, cj in enumerate(r):
            out[i + j] += ci * cj
    return out


def poly_sub_exact(p: List[Fraction], r: List[Fraction]) -> List[Fraction]:
    n = max(len(p), len(r))
    out = [Fraction(0, 1)] * n
    for i in range(len(p)):
        out[i] += p[i]
    for i in range(len(r)):
        out[i] -= r[i]
    return out


def certify_oregonator_3species_turing() -> Dict[str, object]:
    J = [
        [Fraction(1, 1), Fraction(-2, 1), Fraction(1, 2)],
        [Fraction(3, 1), Fraction(-3, 1), Fraction(0, 1)],
        [Fraction(1, 1), Fraction(0, 1), Fraction(-2, 1)],
    ]
    a1_s, a2_s, a3_s = char_poly_3x3_coeffs_of_q(J, [Fraction(1, 1), Fraction(2, 1), Fraction(1, 1)])
    h2_s = poly_sub_exact(poly_mul_exact(a1_s, a2_s), a3_s)
    check(a1_s[0] > 0 and a2_s[0] > 0 and a3_s[0] > 0 and h2_s[0] > 0)
    all_k_stable = (
        verify_poly_strictly_pos_nonneg_ray(a1_s)
        and verify_poly_strictly_pos_nonneg_ray(a2_s)
        and verify_poly_strictly_pos_nonneg_ray(a3_s)
        and verify_poly_strictly_pos_nonneg_ray(h2_s)
    )
    check(all_k_stable, "Expected all-k Hurwitz stability at d_y=2")

    _, _, a3_u = char_poly_3x3_coeffs_of_q(J, [Fraction(1, 1), Fraction(25, 1), Fraction(1, 1)])
    q_star = Fraction(1, 2)
    a3_val = eval_poly(a3_u, q_star)
    check(a3_val < 0, f"Expected Turing instability a3(1/2) < 0 at d_y=25, got {a3_val}")

    return {
        "model": "3-Species Oregonator-type CRN",
        "homogeneous_a1_a2_a3_H2": [
            f"{a1_s[0].numerator}/{a1_s[0].denominator}",
            f"{a2_s[0].numerator}/{a2_s[0].denominator}",
            f"{a3_s[0].numerator}/{a3_s[0].denominator}",
            f"{h2_s[0].numerator}/{h2_s[0].denominator}",
        ],
        "dy_2_certified_hurwitz_all_k_ge_0": all_k_stable,
        "dy_25_turing_q_star": f"{q_star.numerator}/{q_star.denominator}",
        "dy_25_a3_at_q_star": f"{a3_val.numerator}/{a3_val.denominator}",
    }


def certify_discrete_mode_quantization() -> Dict[str, object]:
    """
    Extended Gate: Admissible discrete Laplacian modes q_m = (m*pi/L)^2 (m >= 1)
    on finite 1D Neumann/Dirichlet domain [0, L].
    Proves that continuous-k discriminant instability does NOT imply a finite-domain pattern:
      - Schnakenberg d = 9 (> d_c): ZERO unstable discrete modes on L = 4 (all m >= 1 stable),
        whereas mode m = 1 is strictly unstable on L = 6!
      - 3-Species Oregonator d_y = 25: ZERO unstable discrete modes on L = 2 (all Routh-Hurwitz
        shifted Taylor polynomials positive for all q >= q_1), whereas mode m = 1 is strictly
        unstable on L = 5 with a_3(q_1) <= -10.7188!
    """
    pi_lo, pi_hi = pi_bracket_exact()

    def P9(q: Fraction) -> Fraction:
        return 9 * q * q - Fraction(31, 5) * q + Fraction(1, 1)

    # Schnakenberg d=9, L=4: q_1 >= q1_L4_lo > 31/90 (vertex) and P9(q1_L4_lo) > 0 => all m >= 1 stable!
    q1_L4_lo = frac_div(pi_lo, Fraction(4, 1)) * frac_div(pi_lo, Fraction(4, 1))
    check(q1_L4_lo > Fraction(31, 90) and P9(q1_L4_lo) > Fraction(0, 1), "Schnakenberg L=4 stability check failed")

    # Schnakenberg d=9, L=6: convex P9 < 0 at both endpoints of [q1_L6_lo, q1_L6_hi] => m=1 strictly unstable!
    q1_L6_lo = frac_div(pi_lo, Fraction(6, 1)) * frac_div(pi_lo, Fraction(6, 1))
    q1_L6_hi = frac_div(pi_hi, Fraction(6, 1)) * frac_div(pi_hi, Fraction(6, 1))
    p9_L6_max = max(P9(q1_L6_lo), P9(q1_L6_hi))
    check(p9_L6_max < Fraction(0, 1), "Schnakenberg L=6 m=1 instability check failed")

    # Oregonator d_y=25 on L=2 vs L=5
    J_or = [
        [Fraction(1, 1), Fraction(-2, 1), Fraction(1, 2)],
        [Fraction(3, 1), Fraction(-3, 1), Fraction(0, 1)],
        [Fraction(1, 1), Fraction(0, 1), Fraction(-2, 1)],
    ]
    a1_25, a2_25, a3_25 = char_poly_3x3_coeffs_of_q(J_or, [Fraction(1, 1), Fraction(25, 1), Fraction(1, 1)])
    h2_25 = poly_sub_exact(poly_mul_exact(a1_25, a2_25), a3_25)

    q1_L2_lo = frac_div(pi_lo, Fraction(2, 1)) * frac_div(pi_lo, Fraction(2, 1))
    oreg_L2_stable = (
        poly_shift_all_pos(a1_25, q1_L2_lo)
        and poly_shift_all_pos(a2_25, q1_L2_lo)
        and poly_shift_all_pos(a3_25, q1_L2_lo)
        and poly_shift_all_pos(h2_25, q1_L2_lo)
    )
    check(oreg_L2_stable, "Oregonator d_y=25 L=2 all-mode stability check failed")

    q1_L5_lo = frac_div(pi_lo, Fraction(5, 1)) * frac_div(pi_lo, Fraction(5, 1))
    q1_L5_hi = frac_div(pi_hi, Fraction(5, 1)) * frac_div(pi_hi, Fraction(5, 1))
    a3_L5_hi = poly_interval_upper(a3_25, q1_L5_lo, q1_L5_hi)
    check(a3_L5_hi <= Fraction(-107188, 10000), f"Oregonator L=5 m=1 a3 upper bound failed: {a3_L5_hi}")

    return {
        "schnakenberg_d9_L4_all_discrete_modes_stable": True,
        "schnakenberg_d9_L4_P9_at_q1_lo": frac_to_dec(P9(q1_L4_lo), 6, False),
        "schnakenberg_d9_L6_m1_unstable": True,
        "schnakenberg_d9_L6_P9_at_q1_upper": frac_to_dec(p9_L6_max, 6, True),
        "oregonator_dy25_L2_all_discrete_modes_stable": oreg_L2_stable,
        "oregonator_dy25_L5_m1_unstable": True,
        "oregonator_dy25_L5_a3_at_q1_upper": frac_to_dec(a3_L5_hi, 6, True),
    }


def certify_schlogl_non_oscillation() -> Dict[str, object]:
    J = [
        [Fraction(-7, 2), Fraction(3, 2)],
        [Fraction(2, 1), Fraction(-5, 2)],
    ]
    disc = (J[0][0] - J[1][1]) * (J[0][0] - J[1][1]) + 4 * J[0][1] * J[1][0]
    tr = J[0][0] + J[1][1]
    det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
    check(disc >= 0 and tr < 0 and det > 0)
    return {
        "model": "Reversible Schlogl CRN",
        "real_spectrum_discriminant": f"{disc.numerator}/{disc.denominator}",
        "strictly_negative_trace": f"{tr.numerator}/{tr.denominator}",
        "oscillation_excluded_exact": True,
    }


def run_suite(out_json_path: Path) -> Dict[str, object]:
    schnak = certify_schnakenberg_turing()
    oreg = certify_oregonator_3species_turing()
    schlogl = certify_schlogl_non_oscillation()
    disc_modes = certify_discrete_mode_quantization()

    # Mandatory Negative Tamper Traps (3/3 must be rejected!)
    traps = {}
    q_t1 = Fraction(31, 90)
    p_t1 = Fraction(9, 1) * q_t1 * q_t1 + (Fraction(1, 1) - Fraction(36, 5)) * q_t1 + Fraction(1, 1)
    traps["trap1_schnakenberg_d9_claimed_stable_rejected"] = (p_t1 < 0)

    lin_8 = Fraction(1, 1) - Fraction(32, 5)
    margin_8 = 4 * Fraction(8, 1) - lin_8 * lin_8
    traps["trap2_schnakenberg_d8_claimed_unstable_rejected"] = (margin_8 > 0)

    J = [
        [Fraction(1, 1), Fraction(-2, 1), Fraction(1, 2)],
        [Fraction(3, 1), Fraction(-3, 1), Fraction(0, 1)],
        [Fraction(1, 1), Fraction(0, 1), Fraction(-2, 1)],
    ]
    _, _, a3_25 = char_poly_3x3_coeffs_of_q(J, [Fraction(1, 1), Fraction(25, 1), Fraction(1, 1)])
    traps["trap3_oregonator_dy25_claimed_all_k_stable_rejected"] = (
        not verify_poly_strictly_pos_nonneg_ray(a3_25)
    )

    check(all(traps.values()), f"Tamper trap failed: {traps}")

    cert = {
        "physics_id": "PHYS_03_CRN_CONTINUOUS_K_TURING_INSTABILITY",
        "schnakenberg": schnak,
        "oregonator_3species": oreg,
        "discrete_mode_quantization": disc_modes,
        "schlogl_non_oscillation": schlogl,
        "tamper_traps": traps,
        "verdict": "ALL_GATES_AND_TRAPS_PASSED",
    }
    out_json_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    return cert


if __name__ == "__main__":
    default_out = Path(__file__).with_name("cert_phys03_crn_turing.json")
    out_p = Path(sys.argv[1]) if len(sys.argv) > 1 else default_out
    res = run_suite(out_p)
    dm = res["discrete_mode_quantization"]
    print(
        f"PHYS03 PASS | Schnakenberg d=9: L=4 stable (P9>={dm['schnakenberg_d9_L4_P9_at_q1_lo']}) vs L=6 m=1 unstable ({dm['schnakenberg_d9_L6_P9_at_q1_upper']}) "
        f"| Oregonator dy=25: L=2 stable vs L=5 m=1 unstable (a3<={dm['oregonator_dy25_L5_a3_at_q1_upper']}) | traps=3/3"
    )
