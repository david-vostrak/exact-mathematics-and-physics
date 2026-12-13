/-
  G3_U1Tight_M4_InitOnly.lean
  SPDX-License-Identifier: Apache-2.0

  Standalone Init-only Lean 4.34.1 formalization (no Mathlib, no Classical.choice,
  no Real, no sorry, no native_decide) of the exact rational arithmetic core of:
    1. Lemma U1-Flat-Tight (tau <= 1/8, lam = 1/4, u_max = 1/2, gamma = 1/2)
    2. Theorem U1-Tight (CERT-1: sigma_0 = 2^-11 = 1/2048, C_U1 = 2, 512x boost)
    3. Theorem M4, Theorem M4-Gen, and Theorem M4-Sym transfer constants
       (1024 * I + 2 * C + 1 and 1024 * I + 4 * C + 4).

  Pinned toolchain: leanprover/lean4:v4.34.1 (Init-only).
-/
import Init

namespace G3U1TightM4InitOnly

/-! ## Section 1: Lemma U1-Flat-Tight Exact Rational Constants (tau = 1/8, lam = 1/4) -/

/-- Check u_max = 3 * tau / (1 - lam) = 1/2 at tau = 1/8, lam = 1/4:
    cleared denominators: (3 * 1) * 4 * 2 = 8 * 3 * 1. -/
theorem u1flat_umax_eq_half : 3 * 1 * 4 * 2 = 8 * 3 * 1 := by decide

/-- Quadratic branch of Lemma U1-Flat-Tight:
    (3/4) * (16/9) * (9 * (1/8)^2) = 12/64 = 3/16 = (1/2) * (3/8).
    Cleared denominators: 12 * 16 = 3 * 64 and 3 * 16 = 3 * 16. -/
theorem u1flat_quad_branch_exact : 12 * 16 = 3 * 64 ∧ 3 * 8 * 2 = 16 * 3 := by decide

/-- Spiky log branch of Lemma U1-Flat-Tight:
    tau = 1/8 <= (1/2) * (1/2) = 1/4 (in fact 1/8 = (1/4) * (1/2)),
    and 4 * s_1 <= 4 * tau = 1/2 < 1. -/
theorem u1flat_log_branch_strict : 1 * 4 < 8 * 1 ∧ 4 * 1 * 2 = 8 * 1 := by decide

/-! ## Section 2: Theorem U1-Tight (CERT-1: sigma_0 = 1/2048, d_0 = 1/9, eps = 1/18) -/

/-- Pinsker + Markov condition R0 with rational bound ln 2 < 7/10:
    (7/10) * (1/2048) * 18^2 = 567/5120 < 1/9 (567 * 9 = 5103 < 5120). -/
theorem u1tight_markov_r0 : 7 * (18 * 18) * 9 < 10 * 2048 := by decide

/-- Subgroup closure R1: d_0 = 1/9 < 1/4 and 2 * (1 - 1/9) - 1/2 - 1 = 5/18 > 0. -/
theorem u1tight_closure_r1 : 1 * 4 < 9 * 1 ∧ 2 * 8 * 2 > 9 * 3 := by decide

/-- Stabilizer R2 (2 * eps = 1/9 < 1/4) and Lagrange normality R3 (2*d_0 + 4*eps = 4/9 < 1/2). -/
theorem u1tight_lagrange_r2_r3 : 2 * 4 < 18 * 1 ∧ (2 * 2 + 4 * 1) * 2 < 18 * 1 := by decide

/-- Exact TV transfer R4: tau_in = 2 * eps / q_0 = (1/9) / (8/9) = 1/8. -/
theorem u1tight_tau_in_r4 : 2 * 9 * 8 = 18 * 8 * 1 := by decide

/-- Inside-coset balance R5 for C_U1 = 2:
    (1 - gamma) * q_0 - d_0 = (1/2)*(8/9) - 1/9 = 1/3 >= 1/4,
    and outside-coset balance R7: q_0 = 8/9 >= 1/4. -/
theorem u1tight_balance_r5_r7 : (1 * 8 - 2 * 1) * 4 ≥ 2 * 9 * 1 ∧ 8 * 4 ≥ 9 * 1 := by decide

/-- Analytic concavity numerator check for F''(delta) < 0 on (0, 1/9]:
    5 / (4 * (1 - d)) < 16 / (9 * (1 - (16/9)*d)) follows from 5 * 9 < 16 * 4
    and (1 - (16/9)*d) <= (1 - d) for all d >= 0. -/
theorem u1tight_concavity_coeff : 5 * 9 < 16 * 4 ∧ 9 < 16 := by decide

/-- Exact 512x threshold sharpening from baseline (2^-20 -> 2^19 in Cor M3)
    to tightened threshold (2^-11 -> 2^10 = 1024 in Thm M4): 2^19 = 512 * 2^10 and 2^11 = 2048. -/
theorem u1tight_512x_boost : 2 ^ 19 = 512 * 2 ^ 10 ∧ 2 ^ 11 = 2048 ∧ 2 ^ 10 = 1024 := by decide

/-! ## Section 3: Theorem M4, M4-Gen, and M4-Sym Constant Transfer Inequalities -/

/-- Case-split dominance for Theorem M4 / M4-Gen:
    if sigma > 1/2048 (cleared: 1 < 2048 * sigma), then (1/2) * I <= 1024 * I * sigma;
    equivalently in cleared integers: for any I, s_num, s_den with s_den < 2048 * s_num,
    I * s_den <= 2048 * I * s_num (i.e. (1/2) * I <= 1024 * I * (s_num / s_den)). -/
theorem m4_large_sigma_case (I s_num s_den : Nat) (h : s_den < 2048 * s_num) :
    I * s_den ≤ I * (2048 * s_num) :=
  Nat.mul_le_mul_left I (Nat.le_of_lt h)

/-- Cleared-denominator large-sigma combination for Theorem M4-Sym:
    Given s_den < 2048 * s_num (i.e. sigma > 2^-11), we have
    I * s_den + (8 * C + 8) * s_num <= (2048 * I + 8 * C + 8) * s_num
    (which dividing by 2 * s_den is (1/2) * I + (4 * C + 4) * sigma <= (1024 * I + 4 * C + 4) * sigma). -/
theorem m4sym_combined_cleared (I C s_num s_den : Nat) (h : s_den < 2048 * s_num) :
    I * s_den + (8 * C + 8) * s_num ≤ (2048 * I + 8 * C + 8) * s_num := by
  have h1 : I * s_den ≤ I * (2048 * s_num) := Nat.mul_le_mul_left I (Nat.le_of_lt h)
  have h2 : I * (2048 * s_num) = (2048 * I) * s_num := by
    rw [← Nat.mul_assoc, Nat.mul_comm I 2048]
  rw [h2] at h1
  have h3 : (2048 * I) * s_num + (8 * C + 8) * s_num = (2048 * I + (8 * C + 8)) * s_num :=
    (Nat.add_mul (2048 * I) (8 * C + 8) s_num).symm
  have h4 : 2048 * I + (8 * C + 8) = 2048 * I + 8 * C + 8 := by omega
  rw [h4] at h3
  rw [← h3]
  exact Nat.add_le_add_right h1 ((8 * C + 8) * s_num)

/-- Comparison between Theorem M4 (1024 * I + 2 * C + 1) and Theorem M4-Sym
    (1024 * I + 4 * C + 4): for all I, C : Nat, one-sided M4-Gen is strictly tighter
    than symmetric-only M4-Sym, and whenever I >= 1 or C >= 1 both exceed 2 (Theorem U1-Tight). -/
theorem m4_vs_m4sym_order (I C : Nat) (h : 1 ≤ I ∨ 1 ≤ C) :
    2 ≤ 1024 * I + 2 * C + 1 ∧ 1024 * I + 2 * C + 1 < 1024 * I + 4 * C + 4 := by
  rcases h with h | h <;> exact ⟨by omega, by omega⟩


#print axioms u1flat_umax_eq_half
#print axioms u1flat_quad_branch_exact
#print axioms u1flat_log_branch_strict
#print axioms u1tight_markov_r0
#print axioms u1tight_closure_r1
#print axioms u1tight_lagrange_r2_r3
#print axioms u1tight_tau_in_r4
#print axioms u1tight_balance_r5_r7
#print axioms u1tight_concavity_coeff
#print axioms u1tight_512x_boost
#print axioms m4_large_sigma_case
#print axioms m4sym_combined_cleared
#print axioms m4_vs_m4sym_order

end G3U1TightM4InitOnly
