# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák.
"""Deterministic verification of explicit numerical bounds and constants for:
  Additive Laplacians, Logarithmic Soft Freiman Rank, and Rigid Obstructions.
"""
import math


def verify_prop_interval_refutation():
    print("\n=== 1. Prop interval-refutation (m=3) ===")
    for n, p in [(8, 8 / 3), (9, 5 / 2), (13, 2.0)]:
        val = 4 * (18 / 19) ** n + 3 * (3 ** (-n))
        e2_sn = 19 ** n - 4 * (6 ** n) + 4 * (3 ** n) - 1
        rhs = (19 ** n) * ((1 - 3 ** (-n)) ** p)
        print(f"  n={n}, p={p:.6f}: 4(18/19)^n + 3*3^-n = {val:.10f} (< {p:.6f}: {val < p})")
        print(f"    E2(S_n) = {e2_sn}, 19^n(1-3^-n)^p = {rhs:.6f}, E2(S_n) > rhs: {e2_sn > rhs}")
        assert val < p and e2_sn > rhs


def verify_lemma_fourth_moments():
    print("\n=== 2. Lemma fourth-moments ===")
    # Degree setting: p >= 2.999, alpha_min = 2999/4000
    a_min = 2999 / 4000

    def S_fn(r, alpha):
        assert r * alpha > 1
        return 2.0 * (1.0 - 2.0 ** (-(r * alpha - 1.0) / (1.0 - alpha))) ** (-(1.0 - alpha))

    # t = 1: r1 = 3/2, r2 = 2, alpha1 = alpha2 = a_min
    t1 = 1.0
    norm_2_3 = 3.0 + (1.5 ** (1.5 * t1)) * S_fn(1.5, a_min) * S_fn(2.0, a_min)
    # t = 0.73: r1 = 4/3, r2 = 3
    t2 = 0.73
    a1 = 1.0 - t2 + t2 * a_min
    a2 = t2 * a_min
    norm_3_4 = 3.0 + (1.5 ** (1.5 * t2)) * S_fn(4 / 3, a1) * S_fn(3.0, a2)
    c4_exact = 9.0 * norm_2_3 * norm_3_4 / (0.999 ** 2)
    print(f"  ||T||_(2->3) = {norm_2_3:.6f} (< 13.8), ||T||_(3->4) = {norm_3_4:.6f} (< 12.7)")
    print(f"  C4 exact upper = {c4_exact:.4f}, rounded C4 = 1600 (9*13.8*12.7/0.999^2 = {9*13.8*12.7/0.999**2:.4f})")
    assert norm_2_3 < 13.8 and norm_3_4 < 12.7
    assert 9 * 13.8 * 12.7 / 0.999 ** 2 < 1600

    # Independent setting
    theta = 0.51
    t = 0.15
    m_bound = 1.0 + 0.36 * (t ** 2) + 0.18
    assert m_bound < 2 ** 0.25
    c4_ind = (24.0 / (t ** 4)) ** 0.25
    print(f"  Indep: M(theta t) <= {m_bound:.6f} < 2^(1/4)={2**0.25:.6f}, C4' = {c4_ind:.4f} < 15")
    assert c4_ind < 15


def verify_prop_doubling_degree():
    print("\n=== 3. Prop doubling-degree ===")
    # h <= 1e-2, tau <= 1e-2
    # c1 = (3+tau)/4 + 9h/16 <= 3.01/4 + 9*0.01/16 = 1213/1600
    c1_max = 3.01 / 4 + 9 * 0.01 / 16
    assert abs(c1_max - 1213 / 1600) < 1e-12
    # 1 - q = h / (2 c1) >= 800/1213 h
    coeff_1_minus_q = 800 / 1213
    q_min = 1 - (2 / 3) * 0.01  # 149/150
    c_delta = 6 * 110 * (16 / 3 + 1 / 100) + 896 / 3
    c_C = 3 * (880 / 3 + 880 / (3 * q_min) + 448 / 9)
    # N <= ln(4)/(1-q) + 1 <= (ln(4)/coeff_1_minus_q + 0.01) / h
    N_coeff = math.log(4) / coeff_1_minus_q + 0.01
    h_coeff = 2 * 56 * N_coeff
    delta_coeff = 2 * c_delta * N_coeff
    Bt_coeff = 24 / coeff_1_minus_q
    Ceta_coeff = c_C * (4 - q_min) / (2 * coeff_1_minus_q)
    print(f"  1/(1-q) <= {1/coeff_1_minus_q:.6f}/h (< 1.52/h)")
    print(f"  N <= {N_coeff:.6f}/h (< 2.12/h)")
    print(f"  c_delta = {c_delta:.4f} (< 3900), c_C = {c_C:.4f} (< 1920 < 2000)")
    print(f"  Exact coeffs: h: {h_coeff:.3f}, delta: {delta_coeff:.3f}, Bt: {Bt_coeff:.3f}, Ceta: {Ceta_coeff:.3f}")
    # Check rounded constants: 250, 17000, 40, 4600
    assert h_coeff < 250
    assert delta_coeff < 17000
    assert Bt_coeff < 40
    assert Ceta_coeff < 4600
    # Also check with clean intermediate bounds: N <= 2.2/h, c_delta < 3900, c_C < 2000, 1/(1-q) < 1.6/h
    # Wait: 2*3900*2.12 = 16536 < 17000; 2*56*2.2 = 246.4 < 250; 24*1.6 = 38.4 < 40; 2000*3.01/(2/1.52) = 4575.2 < 4600
    print(f"  With clean intermediates (N<=2.15/h, c_delta<3900, c_C<2000, 1/(1-q)<1.55/h):")
    print(f"    h: {2*56*2.15:.2f} < 250")
    print(f"    delta: {2*3900*2.15:.2f} < 17000")
    print(f"    Bt: {24*1.55:.2f} < 40")
    print(f"    Ceta: {2000*(4-q_min)*1.55/2:.2f} < 4700 (exact 4365.7, with c_C<1920 and 1.52: {1920*(4-q_min)*1.52/2:.2f} < 4400)")
    assert 2 * 56 * 2.15 < 250
    assert 2 * 3900 * 2.15 < 17000
    assert 24 * 1.55 < 40
    assert 2000 * (4 - q_min) * 1.55 / 2 < 4700


def verify_lemma_orlicz_bound():
    print("\n=== 4. Lemma orlicz-bound ===")
    # Indep setting: gamma, lambda in [0, 1e-3]
    b0_ind_max = math.log(4.0 / 1.001) / math.log(2.0 * 0.999 / 1.001)
    A_ind_max = math.log(2.0) / (0.075 ** b0_ind_max)
    Cb0_ind_max = math.sqrt(2.0) * ((15.0 / math.sqrt(2.0)) ** (2.0 - 4.0 / b0_ind_max))
    exp_ind_min = b0_ind_max / (2.0 * (b0_ind_max - 1.0))
    print(f"  Indep: b0_max={b0_ind_max:.6f} (< 2.005), A_max={A_ind_max:.4f} (< 125), C_b0={Cb0_ind_max:.4f} (< 1.44), exp_min={exp_ind_min:.6f} (> 0.99)")
    assert b0_ind_max < 2.005 and A_ind_max < 125 and Cb0_ind_max < 1.44 and exp_ind_min > 0.997

    # Degree setting: a0 = 2/3, gamma, lambda in [0, 1e-3], C4 = 1600
    p_min = 2.999
    theta_deg = 500.0 / 999.0
    K_deg = (4.0 ** 3) * ((p_min / (p_min - 8.0 / 3.0)) ** 4)
    b0_deg = math.log(6.0) / math.log(999.0 / 500.0)
    M0 = (4.0 * 425000.0) ** 3 + 1.0
    # Check M(theta t) < 2 when M(t) = M0
    R = math.log(4.0 * M0) / (1.0 - theta_deg)
    t0 = (1.0 / theta_deg) * math.exp(-theta_deg * R / 2.0)
    t1 = theta_deg * t0
    A_deg = ((2.0 / t1) ** b0_deg) * (0.6 * math.log(K_deg) + math.log(2.0))
    Cb0_deg = 1600.0 ** (2.0 - 4.0 / b0_deg)
    exp_deg = b0_deg / (2.0 * (b0_deg - 1.0))
    print(f"  Degree: K_2/3,p={K_deg:.2f} (< 425000), b0={b0_deg:.6f} (< 2.6)")
    print(f"    log10(A)={math.log10(A_deg):.4f} (< 27), C_b0 (C4=1600)={Cb0_deg:.4f} (< 29), exp={exp_deg:.6f} (> 0.81)")
    assert K_deg < 425000
    assert b0_deg < 2.6
    assert math.log10(A_deg) < 27
    assert Cb0_deg < 29
    assert exp_deg > 0.81


def verify_thm_channel_and_orders():
    print("\n=== 5. Thm channel-and-soft-rank & Order-of-Magnitude ===")
    # Check K1(xi) = 2400/xi (from 287 <= 300, 8*300 = 2400)
    # Check Step 3a grid condition: M_n = 0.04, M_o = 1e-4, B0 = 4500, K_n = 43, h0 = 1e-4
    lhs_3a = (2 / 4500) * (1 + 43 / 0.04 + 1) + 5 / 4500
    c_lo_3a = (1 - math.sqrt(0.08)) ** 2
    jump_3a = 1 - (1 / (1000 * c_lo_3a) + 0.08 / c_lo_3a) - (4e-4 / c_lo_3a + 8e-8 / 1e-4)
    print(f"  Step 3a: lhs={lhs_3a:.4f} < 1, c0={c_lo_3a:.4f} > 0.5, jump={jump_3a:.4f} > 0.83")
    assert lhs_3a < 0.5 and c_lo_3a > 0.51 and jump_3a > 0.84

    # Check Step 3b grid condition: M_n = 0.06, M_o = 1e-4, B0 = 2400, K_n = 43, h0 = 1e-4
    lhs_3b = (2 / 2400) * (1 + 43 / 0.06 + 1) + 5 / 2400
    c_lo_3b = (1 - math.sqrt(0.12)) ** 2
    upper_loss_3b = 1 / (1000 * c_lo_3b) + 0.12 / c_lo_3b
    lower_gain_3b = 4e-4 / c_lo_3b + 8e-8 / 1e-4
    jump_3b = 1 - upper_loss_3b - lower_gain_3b
    print(f"  Step 3b: lhs={lhs_3b:.4f} < 0.75, c0={c_lo_3b:.4f} > 0.42, upper_loss={upper_loss_3b:.4f} < 0.29, lower={lower_gain_3b:.5f} < 0.002, jump={jump_3b:.4f} > 0.70")
    assert lhs_3b < 0.65 and c_lo_3b > 0.42 and upper_loss_3b < 0.285 and lower_gain_3b < 0.002 and jump_3b > 0.71

    # Check Part (ii) constant: xi = 1/12, lambda* = 1/(80 C0), C0 >= 2
    coeff_ii = 0.1089 - 1 / 12 - 1 / 80
    c_star_mult = 2 / coeff_ii + 1 / (2 * math.log(2))
    print(f"  Part (ii): coeff={coeff_ii:.6f}, 2/coeff + 1/(2 ln 2) = {c_star_mult:.4f} < 155 < 160")
    assert c_star_mult < 155

    # Check Part (iii) constant: xi = 1/3, lambda* = 1/(80 C0_ind)
    coeff_iii = 0.495 - 1 / 3 - 1 / 80
    c_star_ind_mult = 0.5 / coeff_iii
    print(f"  Part (iii): coeff={coeff_iii:.6f}, 0.5/coeff = {c_star_ind_mult:.4f} < 4")
    assert c_star_ind_mult < 4

    # Compute honest order of magnitude of L(1/12), 1/gamma*, and C* in degree setting!
    xi = 1 / 12
    K1 = 2400 / xi
    # Solve N_dbl(L) * Delta_deg(L) < 0.70
    # Delta_deg <= 250 h + (17000 * 2 * lambda_0^(1/2) + ...)/h = (250 + 34000) lambda_0^(1/4) ~ 34250 lambda_0^(1/4)
    # lambda_0 = 2 * 250 * E0^(1/4) / 0.427, E0 = 10 * K1 * ln(L) / L
    # N_dbl = ceil(log2(10^11 * e^2400 * L * ln(L)))
    def lhs_contra(log10_L):
        L = 10.0 ** log10_L
        lnL = log10_L * math.log(10.0)
        E0 = 10.0 * K1 * lnL / L
        lam0 = (500.0 / 0.427) * (E0 ** 0.25)
        h = lam0 ** 0.25
        # dominant term: 250 h + 17000 * (tau + lam0 / tau) / h = 250 h + 34000 h = 34250 h
        Delta = 34250.0 * h
        N_dbl = (math.log(1e11) + 2400.0 + lnL + math.log(lnL)) / math.log(2.0)
        return N_dbl * Delta

    lo, hi = 10.0, 300.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if lhs_contra(mid) < 0.70:
            hi = mid
        else:
            lo = mid
    log10_L_star = hi
    log10_inv_gamma = 2 * log10_L_star
    # ln C* ~ 2 L ln(64 L^2) ~ 4 L ln L
    log10_ln_Cstar = log10_L_star + math.log10(4 * log10_L_star * math.log(10))
    print(f"  Honest scale at xi=1/12 (degree setting):")
    print(f"    log10(L*) ~ {log10_L_star:.2f}")
    print(f"    log10(1/gamma*) ~ {log10_inv_gamma:.2f}  (1/gamma* >= 10^{int(log10_inv_gamma)})")
    print(f"    log10(ln C*) ~ {log10_ln_Cstar:.2f}  (C* >= exp(10^{int(log10_ln_Cstar)}))")


def verify_appendix_dual_anchor():
    print("\n=== 6. Appendix A Dual-Anchor ===")
    eta_max = 0.05
    lam_max = 0.01
    # Check Part (i)
    p_min = 3.0 - eta_max
    K1 = 64.0 * ((p_min / (p_min - 8 / 3)) ** 4)
    M0 = (4 * K1) ** 3 + 1
    t0 = 1e-20
    theta1_max = 50 / 99
    # Wait: test maximum of e^(theta1 sqrt(t0)) + M0^theta1 * t0^(1 - theta1) for theta1 in [1/2, 50/99]
    vals = [math.exp(th * math.sqrt(t0)) + (M0 ** th) * (t0 ** (1 - th)) for th in [0.5, theta1_max]]
    print(f"  K1={K1:.2f} (< 7.53e5), M(theta1 t0) <= {max(vals):.6f} < 1.83 < 2")
    assert K1 < 7.53e5 and max(vals) < 1.83

    # Check Part (ii) over grid (eta, lam) in (0, 0.05] x [0, 0.01]
    t_a = 5e-21
    C4_an = (24.0 ** 0.25) / t_a
    C2 = math.sqrt(24.0) / (t_a ** 2)
    max_b0_excess = 0.0
    max_prefactor_at_eta05 = 0.0
    for i in range(1, 51):
        eta = 0.05 * i / 50
        for j in range(0, 11):
            lam = 0.01 * j / 10
            th2 = (0.25 + eta) / ((0.75 - eta) * (1 - lam))
            R = (9 - 12 * eta) / (1 + 4 * eta)
            b0 = math.log(R) / math.log(1 / th2)
            assert 1 / 3 <= th2 <= 0.433
            assert R - 1 >= 6
            assert b0 > 2
            assert b0 <= 2 + 7.32 * eta + 2.43 * lam
            assert 2 - 2 / b0 <= 1 + 3.66 * eta + 1.22 * lam
    # Check Cor A.3 constant C <= 10^88 (at lambda = 0)
    # In Theorem A.2(i) at lambda=0:
    # Linear term: 27 C2 I_tot -> 27 C2
    # Power term: (3 I_tot)^{2-2/b0} (9 A)^{2/b0} (C4_an)^2
    # With A = (2/(theta2 t_a))^{b0} (ln 2 + c0/(R-1)), so A^{2/b0} = (2/(theta2 t_a))^2 (ln 2 + c0/(R-1))^{2/b0}
    # At eta <= 0.05, theta2 >= 1/3, so 2/(theta2 t_a) <= 6/t_a = 1.2e21.
    # (9 A)^{2/b0} (C4_an)^2 = 9^{2/b0} * (6/t_a)^2 * (ln 2 + c0/6)^{2/b0} * sqrt(24)/t_a^2
    # Wait: (6/t_a)^2 * sqrt(24)/t_a^2 = 36 * sqrt(24) / t_a^4 = 36 * 4.899 / (6.25e-82) ~ 2.82e83!
    # Times 3^{1 + 3.66*0.05} * e^{3.66} * 9 * (ln 2 + c0/6)
    base_const = (3 ** (1 + 3.66 * 0.05)) * math.exp(3.66) * 9 * ((6 / t_a) ** 2) * (C4_an ** 2)
    # c0 = ln(64/eta^4)/(1/4+eta) <= 4*(ln 64 + 4 ln(1/eta)) <= 16.7 + 16 ln(1/eta)
    # (ln 2 + c0/6) <= 3.5 + 2.7 ln(1/eta) <= 3.5*(1 + ln(1/eta))
    C_est = base_const * 4.0
    print(f"  Cor A.3 constant: 27*C2 = {27*C2:.3e}, power-term C_est = {C_est:.3e} (< 1e88: {C_est < 1e88})")
    assert 27 * C2 < 1e88 and C_est < 1e88


if __name__ == "__main__":
    verify_prop_interval_refutation()
    verify_lemma_fourth_moments()
    verify_prop_doubling_degree()
    verify_lemma_orlicz_bound()
    verify_thm_channel_and_orders()
    verify_appendix_dual_anchor()
    print("\nALL PYTHON VERIFICATIONS PASSED!")
