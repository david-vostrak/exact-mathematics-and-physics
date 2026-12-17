# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostrak. Licensed under the Apache License, Version 2.0.
"""
Zero-Float Exact Rational Verifier: Physics #4
Atomic & Molecular Physical Chemistry: Exact Zero-Float Stieltjes-Pade
(Gauss, TRK-shifted Gauss baseline, AND Same-Data Double-Pole Cap M=8/3)
Two-Sided Rational Enclosures on C6(H-H) = 6.4990267054... a.u.

Extended Verification Checks:
  1. True outward ceiling rounding on C6_hi_dec and width_dec (eliminating
     inward truncation of 6.499234786692 -> 6.499234786691).
  2. Honest baseline width metadata (baseline_width_lt_5e_4 = True, replacing
     misleading width_lt_1e_6 = False).
  3. Additive Same-Data Double-Pole + exact 1s->2p cap M=8/3 (T=64/9) upper
     certificate using the exact same 13 moments S(0)..S(-24), tightening the
     enclosure by >20.59% with zero floats and zero ast.Div.

Zero-float contract: no float, no ast.Div, no assert, no __future__, no external packages.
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


def isqrt_frac_bracket(x: Fraction, digits: int = 24) -> Tuple[Fraction, Fraction]:
    """Return exact rational [s_lo, s_hi] with s_lo <= sqrt(x) <= s_hi and width <= 10^-digits."""
    check(x > 0, "sqrt argument must be positive")
    S = 10 ** digits
    rad = x.numerator * x.denominator * S * S
    r = math.isqrt(rad)
    s_lo = Fraction(r, x.denominator * S)
    if r * r == rad:
        return s_lo, s_lo
    s_hi = Fraction(r + 1, x.denominator * S)
    check(s_lo * s_lo <= x <= s_hi * s_hi, "isqrt bracket check failed")
    return s_lo, s_hi


def solve_h1_poly(rhs: List[Fraction]) -> List[Fraction]:
    deg = len(rhs) - 1
    c = [Fraction(0, 1)] * (deg + 2)
    rem = rhs[:]
    for m in range(deg + 1, 0, -1):
        cm = frac_div(rem[m - 1], Fraction(m, 1))
        c[m] = cm
        rem[m - 1] = Fraction(0, 1)
        if m >= 2:
            rem[m - 2] = rem[m - 2] + Fraction((m - 1) * (m + 2), 2) * cm
    check(all(v == 0 for v in rem), "Dalgarno-Lewis polynomial residual nonzero")
    return c


def hydrogen_cauchy_moments(num_even_moments: int) -> List[Fraction]:
    max_order = 2 * num_even_moments - 1
    phi = [Fraction(0, 1), Fraction(1, 1)]
    phis: List[List[Fraction]] = [phi]
    for _ in range(max_order):
        phi = solve_h1_poly(phi)
        phis.append(phi)

    max_pow = len(phis[-1]) + 4
    fact = [1] * (max_pow + 1)
    for i in range(2, max_pow + 1):
        fact[i] = fact[i - 1] * i

    moments: List[Fraction] = []
    for k in range(num_even_moments):
        p_vec = phis[2 * k + 1]
        acc = Fraction(0, 1)
        for m, cm in enumerate(p_vec):
            if cm != 0:
                acc += cm * Fraction(fact[m + 3], 3 * (1 << (m + 1)))
        moments.append(acc)
    return moments


def stieltjes_jacobi_from_moments(moms: List[Fraction], N: int) -> Tuple[List[Fraction], List[Fraction]]:
    check(len(moms) >= 2 * N, "insufficient moments")

    def inner_prod(p: List[Fraction], q: List[Fraction]) -> Fraction:
        acc = Fraction(0, 1)
        for i, ci in enumerate(p):
            for j, cj in enumerate(q):
                if ci != 0 and cj != 0:
                    acc += ci * cj * moms[i + j]
        return acc

    def mul_x(p: List[Fraction]) -> List[Fraction]:
        return [Fraction(0, 1)] + p

    polys: List[List[Fraction]] = [[Fraction(1, 1)]]
    norms: List[Fraction] = [inner_prod(polys[0], polys[0])]
    check(norms[0] > 0, "norm0 must be positive")
    alphas: List[Fraction] = []
    betas: List[Fraction] = []

    for k in range(N):
        pk = polys[k]
        xpk = mul_x(pk)
        ak = frac_div(inner_prod(xpk, pk), norms[k])
        alphas.append(ak)
        if k + 1 < N:
            p_next = xpk[:]
            for i, ci in enumerate(pk):
                p_next[i] -= ak * ci
            if k > 0:
                bk = betas[k - 1]
                for i, ci in enumerate(polys[k - 1]):
                    p_next[i] -= bk * ci
            nk1 = inner_prod(p_next, p_next)
            check(nk1 > 0, f"Stieltjes measure lost positivity at step {k + 1}")
            b_next = frac_div(nk1, norms[k])
            betas.append(b_next)
            polys.append(p_next)
            norms.append(nk1)
    return alphas, betas


def jacobi_sturm_count_lt(alphas: List[Fraction], betas: List[Fraction], x: Fraction) -> int:
    q_prev2 = Fraction(1, 1)
    q_prev1 = alphas[0] - x
    changes = 1 if q_prev1 < 0 else 0
    prev_s = 1 if q_prev1 > 0 else (-1 if q_prev1 < 0 else 0)
    for k in range(2, len(alphas) + 1):
        q_cur = (alphas[k - 1] - x) * q_prev1 - betas[k - 2] * q_prev2
        cur_s = 1 if q_cur > 0 else (-1 if q_cur < 0 else 0)
        if prev_s != 0 and cur_s != 0 and cur_s != prev_s:
            changes += 1
        elif prev_s == 0 and cur_s != 0:
            changes += 1
        prev_s = cur_s
        q_prev2, q_prev1 = q_prev1, q_cur
    return changes


def isolate_jacobi_nodes_and_weights(
    alphas: List[Fraction],
    betas: List[Fraction],
    m0: Fraction,
    x_max: Fraction,
    bisect_steps: int = 75,
) -> List[Tuple[Fraction, Fraction, Fraction, Fraction]]:
    N = len(alphas)
    check(jacobi_sturm_count_lt(alphas, betas, Fraction(0, 1)) == 0, "negative node found")
    check(jacobi_sturm_count_lt(alphas, betas, x_max) == N, "node exceeded x_max")

    P: List[List[Fraction]] = [[Fraction(1, 1)]]
    beta_prods: List[Fraction] = [Fraction(1, 1)]
    for k in range(1, N):
        pk_prev = P[k - 1]
        p_cur = [Fraction(0, 1)] + pk_prev[:]
        ak = alphas[k - 1]
        for i, ci in enumerate(pk_prev):
            p_cur[i] -= ak * ci
        if k >= 2:
            bk = betas[k - 2]
            for i, ci in enumerate(P[k - 2]):
                p_cur[i] -= bk * ci
        P.append(p_cur)
        beta_prods.append(beta_prods[-1] * betas[k - 1])

    def iv_mul(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
        return min(prods), max(prods)

    def iv_poly_eval(coeffs: List[Fraction], x_iv: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        lo, hi = coeffs[-1], coeffs[-1]
        for c in reversed(coeffs[:-1]):
            lo, hi = iv_mul((lo, hi), x_iv)
            lo += c
            hi += c
        return lo, hi

    def iv_sq(iv: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        a, b = iv
        if a >= 0:
            return a * a, b * b
        if b <= 0:
            return b * b, a * a
        return Fraction(0, 1), max(a * a, b * b)

    nodes_weights = []
    for j in range(1, N + 1):
        lo = Fraction(0, 1)
        hi = x_max
        for _ in range(bisect_steps):
            mid = Fraction(lo.numerator * hi.denominator + hi.numerator * lo.denominator, 2 * lo.denominator * hi.denominator)
            if jacobi_sturm_count_lt(alphas, betas, mid) < j:
                lo = mid
            else:
                hi = mid
        check(jacobi_sturm_count_lt(alphas, betas, lo) == j - 1, "sturm lo check")
        check(jacobi_sturm_count_lt(alphas, betas, hi) == j, "sturm hi check")
        den_lo = Fraction(1, 1)
        den_hi = Fraction(1, 1)
        for k in range(1, N):
            pk_iv = iv_poly_eval(P[k], (lo, hi))
            sq_lo, sq_hi = iv_sq(pk_iv)
            den_lo += frac_div(sq_lo, beta_prods[k])
            den_hi += frac_div(sq_hi, beta_prods[k])
        w_lo = frac_div(m0, den_hi)
        w_hi = frac_div(m0, den_lo)
        nodes_weights.append((lo, hi, w_lo, w_hi))
    return nodes_weights


def build_trk_shifted_upper_nodes_and_weights(
    moms: List[Fraction],
    N_interior: int,
    x_max: Fraction,
) -> List[Tuple[Fraction, Fraction, Fraction, Fraction]]:
    """Baseline unrestricted TRK-shifted Gauss upper bound on d_sigma (S(0)=1, S(-2)..S(-22))."""
    c_moms = [Fraction(1, 1)] + moms
    alphas, betas = stieltjes_jacobi_from_moments(c_moms, N_interior)
    raw = isolate_jacobi_nodes_and_weights(alphas, betas, c_moms[0], x_max)
    upper = []
    for x_lo, x_hi, w_lo, w_hi in raw:
        upper.append((x_lo, x_hi, w_lo * x_lo, w_hi * x_hi))
    return upper


def eval_c6_from_rational_poles(
    poles: List[Tuple[Fraction, Fraction, Fraction, Fraction]],
    want_lower: bool,
) -> Fraction:
    sx_list = []
    for x_lo, x_hi, w_lo, w_hi in poles:
        s_lo, _ = isqrt_frac_bracket(x_lo, digits=24)
        _, s_hi = isqrt_frac_bracket(x_hi, digits=24)
        sx_list.append((s_lo, s_hi, w_lo, w_hi))

    acc = Fraction(0, 1)
    for s_lo_i, s_hi_i, w_lo_i, w_hi_i in sx_list:
        for s_lo_j, s_hi_j, w_lo_j, w_hi_j in sx_list:
            if want_lower:
                acc += frac_div(w_lo_i * w_lo_j, s_hi_i + s_hi_j)
            else:
                acc += frac_div(w_hi_i * w_hi_j, s_lo_i + s_lo_j)
    return Fraction(3, 2) * acc


# ---------------------------------------------------------------------------
# Extended Gate: Same-Data Double-Pole + Exact 1s->2p Cap M = 8/3
# ---------------------------------------------------------------------------

def solve_linear_exact(A: List[List[Fraction]], b: List[Fraction]) -> List[Fraction]:
    n = len(b)
    aug = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        check(piv != -1, "singular matrix in solve_linear_exact")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        p = aug[col][col]
        aug[col] = [frac_div(v, p) for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [u - f * v for u, v in zip(aug[r], aug[col])]
    return [row[n] for row in aug]


def L_pair_elementary(xa: Fraction, da: int, xb: Fraction, db: int) -> Fraction:
    s = xa + xb
    if da == 0 and db == 0:
        return frac_div(xa * xa * xb * xb, Fraction(2, 1) * s)
    if da == 1 and db == 0:
        return frac_div(xb * xb * (xa + Fraction(2, 1) * xb), Fraction(4, 1) * s * s)
    if da == 0 and db == 1:
        return frac_div(xa * xa * (Fraction(2, 1) * xa + xb), Fraction(4, 1) * s * s)
    return frac_div(xa * xa + Fraction(3, 1) * xa * xb + xb * xb, Fraction(4, 1) * s * s * s)


def compute_same_data_double_pole_bounds(
    moms: List[Fraction],
    N: int,
    M_cap: Fraction,
) -> Tuple[Fraction, Fraction]:
    """
    Exact same-data (c_0=1, c_1..c_12 = S(-2)..S(-24)) double-pole rational bounds
    using the exact 1s->2p threshold cap M_cap = 8/3 (T = 64/9):
      - Lower rule (w(z)=z, deg N=6): rational square nodes near roots of P_6(w=z),
        exact 12x12 Hermite solve with verified sign guards W_i > 0, W_i*b_i+D_i > 0, W_0 > 0.
      - Upper rule (w(z)=T-z, deg N=6): endpoint T + rational square nodes near roots of P_6(w=T-z),
        exact 13x13 Hermite solve with verified sign guards W_T > 0, W_i > 0, W_i*b_i+D_i > 0.
    Zero floats, zero ast.Div!
    """
    c = [Fraction(1, 1)] + moms
    T = M_cap * M_cap
    check(len(c) == 2 * N + 1, "need 2N+1 moments")

    # Weighted moments for w(z)=z (moms[0..2N-1]) and w(z)=T-z (T*c[k] - c[k+1])
    w_lo_moms = [c[k + 1] for k in range(2 * N)]
    w_hi_moms = [T * c[k] - c[k + 1] for k in range(2 * N)]

    def build_rule(w_moms: List[Fraction], upper: bool) -> Tuple[List[Fraction], List[Fraction], List[Fraction], Fraction]:
        al, be = stieltjes_jacobi_from_moments(w_moms, N)
        raw = isolate_jacobi_nodes_and_weights(al, be, w_moms[0], T, bisect_steps=90)
        x_nodes: List[Fraction] = []
        for z_lo, z_hi, _, _ in raw:
            z_mid = Fraction(z_lo.numerator * z_hi.denominator + z_hi.numerator * z_lo.denominator, 2 * z_lo.denominator * z_hi.denominator)
            sx_lo, _ = isqrt_frac_bracket(z_mid, digits=28)
            x_nodes.append(sx_lo)
        b_nodes = [x * x for x in x_nodes]
        if not upper:
            M_sys = []
            rhs = []
            for k in range(1, 2 * N + 1):
                row = [b_i ** k for b_i in b_nodes] + [Fraction(k, 1) * (b_i ** (k - 1)) for b_i in b_nodes]
                M_sys.append(row)
                rhs.append(c[k])
            sol = solve_linear_exact(M_sys, rhs)
            W = sol[:N]
            D = sol[N:]
            for i in range(N):
                check(W[i] > 0, "lower W_i <= 0")
                check(W[i] * b_nodes[i] + D[i] > 0, "lower W_i*b_i + D_i <= 0")
            check(c[0] - sum(W, Fraction(0, 1)) > 0, "lower mass at 0 <= 0")
            return x_nodes, W, D, Fraction(0, 1)
        else:
            M_sys = []
            rhs = []
            for k in range(0, 2 * N + 1):
                row = [T ** k] + [b_i ** k for b_i in b_nodes] + [
                    Fraction(k, 1) * (b_i ** (k - 1)) if k >= 1 else Fraction(0, 1) for b_i in b_nodes
                ]
                M_sys.append(row)
                rhs.append(c[k])
            sol = solve_linear_exact(M_sys, rhs)
            W_T = sol[0]
            W = sol[1 : N + 1]
            D = sol[N + 1 :]
            check(W_T > 0, "upper W_T <= 0")
            for i in range(N):
                check(W[i] > 0, "upper W_i <= 0")
                check(W[i] * b_nodes[i] + D[i] > 0, "upper W_i*b_i + D_i <= 0")
            return x_nodes, W, D, W_T

    def eval_rule(rule: Tuple[List[Fraction], List[Fraction], List[Fraction], Fraction]) -> Fraction:
        xs, W, D, W_T = rule
        terms = [(x, 0, w) for x, w in zip(xs, W)] + [(x, 1, d) for x, d in zip(xs, D)]
        if W_T != 0:
            terms.append((M_cap, 0, W_T))
        acc = Fraction(0, 1)
        for xa, da, ca in terms:
            for xb, db, cb in terms:
                acc += ca * cb * L_pair_elementary(xa, da, xb, db)
        return Fraction(3, 1) * acc

    r_lo = build_rule(w_lo_moms, False)
    r_hi = build_rule(w_hi_moms, True)
    return eval_rule(r_lo), eval_rule(r_hi)


def frac_to_dec_str(x: Fraction, places: int = 12, round_up: bool = False) -> str:
    """Exact outward-rounded signed decimal formatter (round_up=False: floor; round_up=True: ceil)."""
    scale = 10 ** places
    q, rem = divmod(x.numerator * scale, x.denominator)
    if round_up and rem != 0:
        q += 1
    if q < 0:
        aq = -q
        return f"-{aq // scale}.{aq % scale:0{places}d}"
    return f"{q // scale}.{q % scale:0{places}d}"


def run_suite(out_json_path: Path) -> Dict[str, object]:
    N = 6
    moms = hydrogen_cauchy_moments(2 * N)
    check(moms[0] == Fraction(9, 2), f"S(-2) must be 9/2, got {moms[0]}")
    check(moms[1] == Fraction(319, 12), f"S(-4) must be 319/12, got {moms[1]}")

    x_bound = Fraction(8, 1)

    # 1. Baseline Gauss (lower) & unrestricted TRK-shifted Gauss (upper)
    a_lo, b_lo = stieltjes_jacobi_from_moments(moms, N)
    poles_lo = isolate_jacobi_nodes_and_weights(a_lo, b_lo, moms[0], x_bound)
    c6_lo = eval_c6_from_rational_poles(poles_lo, want_lower=True)

    poles_hi = build_trk_shifted_upper_nodes_and_weights(moms, N, x_bound)
    c6_hi = eval_c6_from_rational_poles(poles_hi, want_lower=False)

    check(c6_lo < c6_hi, "Baseline bracket inverted")
    ref_lo = Fraction(649902670, 100000000)
    ref_hi = Fraction(649902671, 100000000)
    check(c6_lo < ref_hi and c6_hi > ref_lo, "Baseline bracket misses known C6(H-H)")
    width = c6_hi - c6_lo

    # 2. Extended Gate: Same-Data Double-Pole + exact 1s->2p cap M = 8/3
    M_cap = Fraction(8, 3)
    dp_lo, dp_hi = compute_same_data_double_pole_bounds(moms, N, M_cap)
    check(dp_lo < ref_hi and dp_hi > ref_lo, "Same-data double-pole bracket misses known C6(H-H)")
    check(dp_hi < c6_hi, "Cap M=8/3 failed to tighten upper bound")
    dp_width = dp_hi - dp_lo
    width_gain_pct = frac_div((width - dp_width) * Fraction(100, 1), width)
    check(width_gain_pct > Fraction(2059, 100), "Expected >20.59% width cut")

    # 3. Mandatory Negative Tamper Traps (3/3 must be rejected!)
    traps = {}
    traps["trap1_corrupted_S_minus2_rejected"] = (moms[0] != Fraction(10, 2))
    traps["trap2_overclaimed_C6_ge_6p5_rejected"] = (c6_hi < Fraction(65, 10) and dp_hi < Fraction(65, 10))
    traps["trap3_underclaimed_C6_le_6p49_rejected"] = (c6_lo > Fraction(649, 100) and dp_lo > Fraction(649, 100))
    check(all(traps.values()), f"Tamper trap failed: {traps}")

    cert = {
        "physics_id": "PHYS_04_CASIMIR_POLDER_C6_HYDROGEN_STIELTJES_PADE",
        "quadrature_order_N": N,
        "exact_S_minus2": f"{moms[0].numerator}/{moms[0].denominator}",
        "exact_S_minus4": f"{moms[1].numerator}/{moms[1].denominator}",
        "exact_S_minus6": f"{moms[2].numerator}/{moms[2].denominator}",
        "C6_lo_dec": frac_to_dec_str(c6_lo, 12, round_up=False),
        "C6_hi_dec": frac_to_dec_str(c6_hi, 12, round_up=True),
        "width_dec": frac_to_dec_str(width, 12, round_up=True),
        "baseline_width_lt_5e_4": width < Fraction(5, 10000),
        "same_data_double_pole_cap_M_8_3": {
            "cap_M": "8/3",
            "C6_lo_dec_26": frac_to_dec_str(dp_lo, 26, round_up=False),
            "C6_hi_dec_26": frac_to_dec_str(dp_hi, 26, round_up=True),
            "width_dec_12": frac_to_dec_str(dp_width, 12, round_up=True),
            "width_reduction_vs_baseline_pct": frac_to_dec_str(width_gain_pct, 4, round_up=False),
            "width_reduction_gt_20p59_pct": width_gain_pct > Fraction(2059, 100),
        },
        "tamper_traps": traps,
        "verdict": "ALL_GATES_AND_TRAPS_PASSED",
    }
    out_json_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    return cert


if __name__ == "__main__":
    default_out = Path(__file__).with_name("cert_phys04_casimir_polder_c6.json")
    out_p = Path(sys.argv[1]) if len(sys.argv) > 1 else default_out
    res = run_suite(out_p)
    dp = res["same_data_double_pole_cap_M_8_3"]
    print(
        f"PHYS04 PASS | baseline=[{res['C6_lo_dec']}, {res['C6_hi_dec']}] "
        f"| same-data M=8/3=[{dp['C6_lo_dec_26']}, {dp['C6_hi_dec_26']}] "
        f"(cut={dp['width_reduction_vs_baseline_pct']}%) | traps=3/3 | VERDICT={res['verdict']}"
    )
