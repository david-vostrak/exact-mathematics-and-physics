#!/usr/bin/env python3
"""
Standalone exact rational verification of the five displayed rational inequalities
used in:
  "Nonlinear Entropy Prices and Proper Ellipsoidal Covers of Integer Sets
   with Small Doubling"

All arithmetic uses Python's exact arbitrary-precision fractions.Fraction
(standard library only, zero floating-point rounding in assertions).
"""

from fractions import Fraction


def exp_bounds_deg40(x: Fraction) -> tuple[Fraction, Fraction]:
    """Return exact rational (lower, upper) bounds for exp(x) on 0 < x < 10.

    Since x < 10, the Taylor remainder after degree 40 satisfies
      sum_{j>=41} x^j / j! <= (x^41 / 41!) * sum_{m>=0} (x / 42)^m
                           <= (x^41 / 41!) * 1 / (1 - 10/42)
                           <  2 * x^41 / 41!.
    """
    assert Fraction(0) < x < Fraction(10)
    term = Fraction(1)
    partial = Fraction(1)
    for j in range(1, 41):
        term = term * x / j
        partial += term
    upper = partial + 2 * term * x / 41
    return partial, upper


def verify_ln2_lower_bound() -> Fraction:
    """Certificate 1: ln(2) > 0.69314 via 6 terms of 2 * arctanh(1/3)."""
    s = Fraction(0)
    for j in range(6):
        s += Fraction(2, (2 * j + 1) * (3 ** (2 * j + 1)))
    target = Fraction(69314, 100000)
    assert s > target, f"Expected {float(s)} > {float(target)}"
    return s


def verify_price_constant() -> tuple[Fraction, Fraction]:
    """Certificate 2: C_* < 1.58645 at t_0 = 187/1000 via 9600-point midpoint sum."""
    t0 = Fraction(187, 1000)
    h0 = Fraction(1, 1000)
    ln2_lb = Fraction(69314, 100000)
    c_target = Fraction(158645, 100000)

    lo_t0, hi_t0 = exp_bounds_deg40(t0)
    c_upper = (hi_t0 - 1) / (ln2_lb * t0)
    assert c_upper < c_target, f"C_upper = {float(c_upper)} not < {float(c_target)}"

    # Midpoint lower bound on integral_{t0}^{t0 + 9.6} du / (u * (exp(u) - 1)).
    # The integrand sum_{j>=1} exp(-j*u)/u is strictly convex on (0, infty),
    # so midpoint quadrature underestimates the integral on every subinterval.
    denom = 10**10
    total_scaled = 0
    for i in range(9600):
        xi = t0 + (i + Fraction(1, 2)) * h0
        _, hi_xi = exp_bounds_deg40(xi)
        # Exact floor of denom * h0 / (xi * (hi_xi - 1))
        val = denom * h0 / (xi * (hi_xi - 1))
        total_scaled += val.numerator // val.denominator

    int_lb = Fraction(total_scaled, denom)
    p0_upper = Fraction(1) / (lo_t0 - 1) - int_lb
    assert p0_upper < Fraction(1), f"P0_upper = {float(p0_upper)} not < 1"
    return c_upper, p0_upper


def verify_resampling_recurrence() -> Fraction:
    """Inequality (9.8): exact rational bound in Lemma (Posterior Resampling) < 0.9712."""
    eta0 = Fraction(1, 10**5)
    lam0 = Fraction(1, 2) + eta0
    alpha0 = Fraction(1) - lam0
    delta0 = Fraction(281, 10000)
    ell1 = 2 * lam0
    rho0 = Fraction(1) - alpha0 * alpha0
    c1 = (Fraction(1) + alpha0) * delta0 / 2

    p6 = (
        ell1 * ell1
        + (1 + ell1) * delta0
        + c1 * (ell1 * (1 + rho0) + rho0) / (rho0 * rho0)
    ) / (Fraction(1) + Fraction(1) / rho0 + ell1 / (rho0 * rho0))
    b0 = c1 / (Fraction(1) - rho0)
    rhs_coeff = 7 * b0 + (p6 - b0) * (rho0 * rho0 * (1 - rho0**7)) / (1 - rho0)

    target = Fraction(9712, 10000)
    assert rhs_coeff < target, f"rhs_coeff = {float(rhs_coeff)} not < {float(target)}"
    return rhs_coeff


def verify_elementary_hand_bound() -> tuple[Fraction, Fraction]:
    """Remark 8.3: hand-verifiable elementary single-midpoint proof of C_* < 2."""
    # e^{1/2} > 1 + 1/2 + 1/8 + 1/48 = 79/48
    e_half_lb = Fraction(1) + Fraction(1, 2) + Fraction(1, 8) + Fraction(1, 48)
    assert e_half_lb == Fraction(79, 48)
    # e^{1/2} < 79/48 + (1/2)^4 / (24 * (1 - 1/10)) < 79/48 + 1/288 < 33/20
    tail_half = Fraction(1, 16) / (Fraction(24) * Fraction(9, 10))
    assert tail_half < Fraction(1, 288)
    e_half_ub = e_half_lb + Fraction(1, 288)
    assert e_half_ub == Fraction(475, 288) < Fraction(33, 20)

    # e^{3/4} < 1 + 3/4 + 9/32 + 9/128 + (3/4)^4 / (24 * (1 - 3/20)) < 271/128 < 53/25
    tail_34 = Fraction(81, 256) / (Fraction(24) * Fraction(17, 20))
    assert tail_34 < Fraction(1, 64)
    e_34_ub = (
        Fraction(1)
        + Fraction(3, 4)
        + Fraction(9, 32)
        + Fraction(9, 128)
        + Fraction(1, 64)
    )
    assert e_34_ub == Fraction(271, 128) < Fraction(53, 25)

    # Single midpoint on [1/2, 1] at u = 3/4: (1/2) * phi_0(3/4) > 2 / (3 * (53/25 - 1)) = 25/42
    mid_lb = Fraction(1, 2) / (Fraction(3, 4) * (Fraction(53, 25) - 1))
    assert mid_lb == Fraction(25, 42)
    p0_half_ub = Fraction(1) / (e_half_lb - 1) - mid_lb
    assert p0_half_ub == Fraction(1241, 1302) < Fraction(1)

    c_hand_ub = 2 * (Fraction(33, 20) - 1) / Fraction(69, 100)
    assert c_hand_ub == Fraction(130, 69) < Fraction(2)
    return p0_half_ub, c_hand_ub


def verify_final_exponent() -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Certificate 4: tightened rank bounds (< 6.02, < 5.842) and final exponent < 1.542."""
    ln2_lb = Fraction(69314, 100000)
    # 4.16 / (1 - 2.08/1500) = (104/25) * (9375/9362) = 19500/4681
    rank_coeff_gen = Fraction(19500, 4681) / ln2_lb
    assert rank_coeff_gen < Fraction(602, 100), (
        f"19500/(4681*0.69314) = {float(rank_coeff_gen)} not < 6.02"
    )

    q = Fraction(1) - Fraction(281, 10000)
    assert q == Fraction(9719, 10000)
    rank_coeff_resamp = q * rank_coeff_gen
    assert rank_coeff_resamp < Fraction(5842, 1000), (
        f"q*19500/(4681*0.69314) = {float(rank_coeff_resamp)} not < 5.842"
    )

    c_target = Fraction(158645, 100000)
    pre_inj = q * c_target
    final_exp = pre_inj + Fraction(5842, 10**9)
    assert final_exp == Fraction(1541876597, 10**9)
    assert final_exp < Fraction(1542, 1000), (
        f"final_exp = {float(final_exp)} not < 1.542"
    )
    return rank_coeff_gen, rank_coeff_resamp, pre_inj, final_exp


def main() -> None:
    ln2_6 = verify_ln2_lower_bound()
    print(f"[PASS] Check 1 / eq (8.2) (ln 2): 6-term sum = {ln2_6} "
          f"~= {float(ln2_6):.10f} > 0.69314")

    c_upper, p0_upper = verify_price_constant()
    print(f"[PASS] Check 2 / eq (8.3) (ODE C_upper): {float(c_upper):.10f} < 1.58645")
    print(f"[PASS] Check 3 / eq (8.4) (ODE P0_upper): {float(p0_upper):.10f} < 1")

    p0_half_ub, c_hand_ub = verify_elementary_hand_bound()
    print(f"[PASS] Remark 8.3 hand bound: P0(1/2) < {p0_half_ub} ({float(p0_half_ub):.6f}) < 1, "
          f"C_* < {c_hand_ub} ({float(c_hand_ub):.6f}) < 2")

    rhs_coeff = verify_resampling_recurrence()
    print(f"[PASS] Check 4 / eq (9.8) (resampling): rhs_coeff ~= {float(rhs_coeff):.10f} < 0.9712")

    rank_gen, rank_resamp, pre_inj, final_exp = verify_final_exponent()
    print(f"[PASS] Check 5 / eq (10.2) (rank & final exponent): "
          f"general rank coeff ~= {float(rank_gen):.6f} < 6.02, "
          f"rescaled rank coeff ~= {float(rank_resamp):.6f} < 5.842, "
          f"q*C_target = {pre_inj} ({float(pre_inj):.9f}), "
          f"q*C_target + 5.842/10^6 = {final_exp} ({float(final_exp):.9f}) < 1.542")
    print("ALL DISPLAYED RATIONAL INEQUALITIES AND HAND BOUNDS VERIFIED EXACTLY.")


if __name__ == "__main__":
    main()
