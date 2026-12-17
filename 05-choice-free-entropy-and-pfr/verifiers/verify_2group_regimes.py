# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Exact rational-interval verification of the 2-group regime margins in Lemma 5.2 and Theorem 5.4 (zero floats).

Checks with base F_2-PFR constant c = 11/2, kappa = 7213/10000, x0 = 18/25, delta0 = 27/200000:
  - kappa < 1 / (2 ln 2);
  - eps = c * delta0 = 297/400000 and delta_TV <= 2343/100000 via squared comparison;
  - P_err = 8*delta_TV + 4*eps + 4*delta_TV^2 <= 192607/1000000;
  - phi1(x0), phi1(1 - delta_TV), phi2(x0), phi2(1 - delta_TV) all strictly exceed delta0;
  - Regime A (200297/54 < 3710), Regime B (10143/26 <= 390.1154, separated 5000/13),
    Regime C (<= 13.0138), and central-extension small-sigma slope (<= 25.02) and global slope (25.02 + 3704*m).
"""
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from rational_entropy_lib import audit_zero_float_ast, check, dec_ceil, dec_floor, ln2_iv


def main():
    sz, dig = audit_zero_float_ast(os.path.abspath(__file__))
    print("AST zero-float PASS", sz, dig[:12])

    c = F(11, 2)
    kappa = F(7213, 10000)
    x0 = F(18, 25)
    delta0 = F(27, 200000)

    # 1. kappa < 1 / (2 ln 2)
    _, ln2_hi = ln2_iv()
    check(2 * kappa * ln2_hi < 1, "kappa < 1/(2 ln 2)")

    # 2. eps and delta_TV upper bound (pure rational squared comparison)
    eps = c * delta0
    check(eps == F(297, 400000), "eps exact")
    check(2 * eps < F(2, 1000), "H(A) <= 2 c delta0 < 0.002")
    delta_tv = F(2343, 100000)
    rhs_sq = (delta_tv - eps) * (delta_tv - eps)
    check(c * delta0 < 2 * kappa * rhs_sq, "delta_TV <= 0.023430")

    # 3. P_err and phi1 / phi2 endpoint minima
    p_err = 8 * delta_tv + 4 * eps + 4 * delta_tv * delta_tv
    check(p_err <= F(192607, 1000000), "P_err <= 0.192607")

    def phi1(x):
        y = x + delta_tv if x + delta_tv < 1 else F(1)
        return kappa * x - F(1, 4) * y * y - F(3, 16) - p_err

    def phi2(x):
        y = x + delta_tv if x + delta_tv < 1 else F(1)
        return kappa * x - F(1, 2) * y * y - p_err

    p1_x0 = phi1(x0)
    p1_end = phi1(1 - delta_tv)
    p2_x0 = phi2(x0)
    p2_end = phi2(1 - delta_tv)
    check(p1_x0 >= F(1057, 1000000) and p1_x0 > delta0, "phi1(x0) >= 0.001057 > delta0")
    check(p1_end >= F(74293, 1000000) and p1_end > delta0, "phi1(1-delta) >= 0.074293 > delta0")
    check(p2_x0 >= F(50385, 1000000) and p2_x0 > delta0, "phi2(x0) >= 0.050385 > delta0")
    check(p2_end >= F(11793, 1000000) and p2_end > delta0, "phi2(1-delta) >= 0.011793 > delta0")

    # 4. Theorem 5.4(i)-(ii) regime slopes
    reg_a = c + F(1, 2) / delta0
    reg_b = c + F(1, 2) / (kappa - x0)
    reg_b_sep = F(1, 2) / (kappa - x0)
    reg_c = (c + 2) / (1 - c * delta0) + c / ((1 - c * delta0) ** 2)
    x_lam = 1 - 2 * (1 + 2 * c) * delta0
    small_ext = reg_c + 12
    global_m_coeff = F(1, 2) / delta0

    check(reg_a == F(200297, 54) and reg_a <= F(37092038, 10000) and reg_a < 3710, "Regime A")
    check(reg_b == F(10143, 26) and reg_b <= F(3901154, 10000), "Regime B")
    check(reg_b_sep == F(5000, 13) and reg_b_sep <= F(3846154, 10000), "Regime B separated")
    check(reg_c <= F(130138, 10000), "Regime C")
    check(x_lam == F(24919, 25000) and x_lam > x0, "x_lambda > x0")
    check(small_ext <= F(2502, 100), "central extension small-sigma <= 25.02")
    check(global_m_coeff == F(100000, 27) and global_m_coeff < 3704, "global m-slope < 3704")

    print("phi1(x0) >=", dec_floor(p1_x0, 7), "phi1(1-d) >=", dec_floor(p1_end, 7))
    print("phi2(x0) >=", dec_floor(p2_x0, 7), "phi2(1-d) >=", dec_floor(p2_end, 7))
    print("RegA <=", dec_ceil(reg_a, 5), "RegB <=", dec_ceil(reg_b, 5), "RegC <=", dec_ceil(reg_c, 5), "SmallExt <=", dec_ceil(small_ext, 5))
    print("ALL 2-GROUP REGIME MARGINS PASS | EXIT 0")


if __name__ == "__main__":
    main()
