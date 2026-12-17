-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
/-!
# Module 2 (`TheoremDAccountingW10.lean`):
# Exact Pure-`Nat` / Cleared-Denominator Accounting Core of `Theorem D`
# (Accounting bound: `C = 1/c_* + 1/(γ κ) + (1 + C_1)/κ < 1627/100`)

100% pure `Init`-only Lean 4.34.1:
- ZERO Mathlib, ZERO external dependencies
- ZERO `Classical.choice`, ZERO `sorry`, ZERO `native_decide`, ZERO `omega`
- Certified 103-bit pure-`Nat` bracket `2^103 < 3^65` (`38/65 < log_2(3/2) = κ`), well under
  Lean's `256` exponentiation threshold (ZERO warnings!)
-/

namespace TheoremDAccountingW10

/-!
================================================================================
SECTION 1: 103-Bit Pure-`Nat` Certification of `κ = log_2(3/2) > 38/65` (`[]`)
================================================================================
-/

/-- **103-Bit Pure-`Nat` Lower Bound on `κ = log_2(3/2)` (`kappa_log2_3_over_2_lower_cert`, PURE `[]`!):**
`2^103 < 3^65 ⟺ 2^38 < (3/2)^65 ⟺ 38/65 < log_2(3/2) = κ` (`38/65 = 0.584615... < 0.584962...`). -/
theorem kappa_log2_3_over_2_lower_cert :
    (2 : Nat) ^ 103 < (3 : Nat) ^ 65 := by
  decide

/-- **Companion Upper Bound on `κ = log_2(3/2)` (`kappa_log2_3_over_2_upper_cert`, PURE `[]`!):**
`3^100 < 2^159 ⟺ (3/2)^100 < 2^59 ⟺ κ = log_2(3/2) < 59/100`. -/
theorem kappa_log2_3_over_2_upper_cert :
    (3 : Nat) ^ 100 < (2 : Nat) ^ 159 := by
  decide

/-!
================================================================================
SECTION 2: Exact Parametric Cleared-Denominator Formula for `Theorem D`'s `C`
================================================================================
-/

/-- Cleared-denominator numerator of `C = 1/c_* + 1/(γ κ) + (1 + C_1)/κ`
    for positive rationals `c_* = csN/csD`, `γ = gN/gD`, `C_1 = c1N/c1D`, `κ = kN/kD`. -/
def theoremDCNum (csN csD gN gD c1N c1D kN kD : Nat) : Nat :=
  csD * gN * c1D * kN + csN * gD * c1D * kD + csN * gN * (c1D + c1N) * kD

/-- Cleared-denominator denominator of `C = 1/c_* + 1/(γ κ) + (1 + C_1)/κ`. -/
def theoremDCDen (csN gN c1D kN : Nat) : Nat :=
  csN * gN * c1D * kN

/-- **Exact Monotonicity of `C` in `κ` (`theorem_D_monotone_in_kappa`):**
Replacing the true irrational `κ = log_2(3/2)` by ANY positive rational lower bound
`kN1 / kD1 ≤ kN2 / kD2` (`kN1 * kD2 ≤ kN2 * kD1`) can ONLY INCREASE `C`:
  `C(kN2 / kD2) ≤ C(kN1 / kD1)` (cleared-denominator cross-multiplication)!
Hence certifying `C(38/65) < 1627/100` rigorously proves `C(log_2(3/2)) < 1627/100`! -/
theorem theorem_D_monotone_in_kappa
    (csN csD gN gD c1N c1D kN1 kD1 kN2 kD2 : Nat)
    (hk : kN1 * kD2 ≤ kN2 * kD1) :
    theoremDCNum csN csD gN gD c1N c1D kN2 kD2 * theoremDCDen csN gN c1D kN1 ≤
      theoremDCNum csN csD gN gD c1N c1D kN1 kD1 * theoremDCDen csN gN c1D kN2 := by
  dsimp only [theoremDCNum, theoremDCDen]
  let P := csN * gN * c1D
  let A := csD * gN * c1D
  let B := csN * gD * c1D + csN * gN * (c1D + c1N)
  have hLHS :
      (A * kN2 + csN * gD * c1D * kD2 + csN * gN * (c1D + c1N) * kD2) * (P * kN1) =
      A * P * (kN2 * kN1) + B * P * (kN1 * kD2) := by
    dsimp only [B]
    rw [Nat.add_assoc (A * kN2), ← Nat.add_mul (csN * gD * c1D), Nat.add_mul]
    have h1 : A * kN2 * (P * kN1) = A * P * (kN2 * kN1) := by
      rw [Nat.mul_assoc A, ← Nat.mul_assoc kN2 P, Nat.mul_comm kN2 P,
          Nat.mul_assoc P kN2 kN1, ← Nat.mul_assoc A P]
    have h2 : (csN * gD * c1D + csN * gN * (c1D + c1N)) * kD2 * (P * kN1) =
        (csN * gD * c1D + csN * gN * (c1D + c1N)) * P * (kN1 * kD2) := by
      let Q := csN * gD * c1D + csN * gN * (c1D + c1N)
      change Q * kD2 * (P * kN1) = Q * P * (kN1 * kD2)
      rw [Nat.mul_assoc Q, ← Nat.mul_assoc kD2 P, Nat.mul_comm kD2 P,
          Nat.mul_assoc P kD2 kN1, Nat.mul_comm kD2 kN1, ← Nat.mul_assoc Q P]
    rw [h1, h2]
  have hRHS :
      (A * kN1 + csN * gD * c1D * kD1 + csN * gN * (c1D + c1N) * kD1) * (P * kN2) =
      A * P * (kN2 * kN1) + B * P * (kN2 * kD1) := by
    dsimp only [B]
    rw [Nat.add_assoc (A * kN1), ← Nat.add_mul (csN * gD * c1D), Nat.add_mul]
    have h1 : A * kN1 * (P * kN2) = A * P * (kN2 * kN1) := by
      rw [Nat.mul_assoc A, ← Nat.mul_assoc kN1 P, Nat.mul_comm kN1 P,
          Nat.mul_assoc P kN1 kN2, Nat.mul_comm kN1 kN2, ← Nat.mul_assoc A P]
    have h2 : (csN * gD * c1D + csN * gN * (c1D + c1N)) * kD1 * (P * kN2) =
        (csN * gD * c1D + csN * gN * (c1D + c1N)) * P * (kN2 * kD1) := by
      let Q := csN * gD * c1D + csN * gN * (c1D + c1N)
      change Q * kD1 * (P * kN2) = Q * P * (kN2 * kD1)
      rw [Nat.mul_assoc Q, ← Nat.mul_assoc kD1 P, Nat.mul_comm kD1 P,
          Nat.mul_assoc P kD1 kN2, Nat.mul_comm kD1 kN2, ← Nat.mul_assoc Q P]
    rw [h1, h2]
  change (A * kN2 + csN * gD * c1D * kD2 + csN * gN * (c1D + c1N) * kD2) * (P * kN1) ≤
    (A * kN1 + csN * gD * c1D * kD1 + csN * gN * (c1D + c1N) * kD1) * (P * kN2)
  rw [hLHS, hRHS]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (B * P) hk) (A * P * (kN2 * kN1))

/-!
================================================================================
SECTION 3: Worked `Theorem D` Constant Certification (`C = 309/19 < 1627/100`, PURE `[]`!)
================================================================================
-/

/-- Verification that `c_* = min(c_K, γ, 1/(1 + 2 C_1)) = 1/6` for `c_K = 1/6, γ = 1/4, C_1 = 1`
    (PURE `[]` via `decide`!). -/
theorem theorem_D_cstar_min_cert :
    -- 1/6 ≤ 1/6, 1/6 ≤ 1/4, 1/6 ≤ 1/(1 + 2*1) = 1/3:
    (1 * 6 ≤ 1 * 6) ∧ (1 * 4 ≤ 1 * 6) ∧ (1 * (1 + 2 * 1) ≤ 1 * 6) := by
  decide

/-- **Exact Worked Rational Value (`theorem_D_worked_exact_309_over_19`, PURE `[]` via `decide`!):**
At `c_* = 1/6, γ = 1/4, C_1 = 1, κ_lo = 38/65`:
  `C(38/65) = 6 + 4*(65/38) + 2*(65/38) = 6 + 195/19 = 309/19`! -/
theorem theorem_D_worked_exact_309_over_19 :
    theoremDCNum 1 6 1 4 1 1 38 65 * 19 = 309 * theoremDCDen 1 1 1 38 := by
  decide

/-- **Strict Worked Upper Bound (`theorem_D_worked_lt_1627_over_100`, PURE `[]` via `decide`!):**
At `c_K = 1/6, γ = 1/4, C_1 = 1, κ_lo = 38/65 < log_2(3/2)`:
  **`C(38/65) = 309/19 = 16.26315... < 1627/100 = 16.27`**! -/
theorem theorem_D_worked_lt_1627_over_100 :
    theoremDCNum 1 6 1 4 1 1 38 65 * 100 < 1627 * theoremDCDen 1 1 1 38 := by
  decide

/-- **Complete End-to-End `Theorem D` Worked Constant Bundle (`theorem_D_complete_certified_bound`, PURE `[]`!):**
Simultaneously certifies:
1. `c_* = min(1/6, 1/4, 1/3) = 1/6`,
2. `2^103 < 3^65` (`38/65 < log_2(3/2) = κ`),
3. `C(38/65) = 309/19 < 1627/100` (whence `C(log_2(3/2)) < 1627/100` by `theorem_D_monotone_in_kappa`!). -/
theorem theorem_D_complete_certified_bound :
    (1 * 4 ≤ 1 * 6) ∧ (1 * (1 + 2 * 1) ≤ 1 * 6) ∧
    ((2 : Nat) ^ 103 < (3 : Nat) ^ 65) ∧
    (theoremDCNum 1 6 1 4 1 1 38 65 * 19 = 309 * theoremDCDen 1 1 1 38) ∧
    (theoremDCNum 1 6 1 4 1 1 38 65 * 100 < 1627 * theoremDCDen 1 1 1 38) := by
  decide

/-!
================================================================================
SECTION 4: Exact Cleared-Integer Descent Potential Telescoping (`[]`)
================================================================================
-/

/-- Finite prefix sum of `Nat` move costs `∑_{i = 0}^{m - 1} d i`. -/
def sumNatPrefix (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNatPrefix d n + d n

/-- **Exact Descent Potential Telescoping (`theorem_D_descent_potential_budget`, PURE `[]`!):**
If a descent sequence has potentials `Φ 0 ≥ Φ 1 ≥ ... ≥ Φ m` and per-move density costs `d i`
satisfying `cNum * d i ≤ cDen * (Φ i - Φ (i + 1))` for all `i < m`, then:
  **`cNum * (∑_{i < m} d i) ≤ cDen * (Φ 0 - Φ m)`** and **`cNum * (∑_{i < m} d i) ≤ cDen * Φ 0`**! -/
theorem theorem_D_descent_potential_budget
    (cNum cDen : Nat) (phi d : Nat → Nat) (m : Nat)
    (hmono : ∀ i, i < m → phi (i + 1) ≤ phi i)
    (hstep : ∀ i, i < m → cNum * d i ≤ cDen * (phi i - phi (i + 1))) :
    cNum * sumNatPrefix d m ≤ cDen * (phi 0 - phi m) := by
  induction m with
  | zero =>
    change cNum * 0 ≤ cDen * (phi 0 - phi 0)
    rw [Nat.mul_zero]
    exact Nat.zero_le _
  | succ k ih =>
    have hm_prev : ∀ i, i < k → phi (i + 1) ≤ phi i :=
      fun i hi => hmono i (Nat.lt_trans hi (Nat.lt_succ_self k))
    have hs_prev : ∀ i, i < k → cNum * d i ≤ cDen * (phi i - phi (i + 1)) :=
      fun i hi => hstep i (Nat.lt_trans hi (Nat.lt_succ_self k))
    have hprev := ih hm_prev hs_prev
    have hcur := hstep k (Nat.lt_succ_self k)
    have hle_k0 : phi k ≤ phi 0 := by
      have aux : ∀ n : Nat, (∀ i, i < n → phi (i + 1) ≤ phi i) → phi n ≤ phi 0 := by
        intro n
        induction n with
        | zero => intro _; exact Nat.le_refl (phi 0)
        | succ j ihj =>
          intro hm
          have h1 := ihj (fun i hi => hm i (Nat.lt_trans hi (Nat.lt_succ_self j)))
          have h2 := hm j (Nat.lt_succ_self j)
          exact Nat.le_trans h2 h1
      exact aux k hm_prev
    have hle_kk1 : phi (k + 1) ≤ phi k := hmono k (Nat.lt_succ_self k)
    have htel : (phi 0 - phi k) + (phi k - phi (k + 1)) = phi 0 - phi (k + 1) := by
      have h1 : (phi 0 - phi k) + (phi k - phi (k + 1)) + phi (k + 1) = phi 0 := by
        rw [Nat.add_assoc, Nat.sub_add_cancel hle_kk1, Nat.sub_add_cancel hle_k0]
      have h2 : (phi 0 - phi (k + 1)) + phi (k + 1) = phi 0 :=
        Nat.sub_add_cancel (Nat.le_trans hle_kk1 hle_k0)
      exact Nat.add_right_cancel (h1.trans h2.symm)
    change cNum * (sumNatPrefix d k + d k) ≤ cDen * (phi 0 - phi (k + 1))
    rw [Nat.mul_add, ← htel, Nat.mul_add]
    exact Nat.add_le_add hprev hcur

theorem theorem_D_descent_total_budget_le_phi0
    (cNum cDen : Nat) (phi d : Nat → Nat) (m : Nat)
    (hmono : ∀ i, i < m → phi (i + 1) ≤ phi i)
    (hstep : ∀ i, i < m → cNum * d i ≤ cDen * (phi i - phi (i + 1))) :
    cNum * sumNatPrefix d m ≤ cDen * phi 0 :=
  Nat.le_trans (theorem_D_descent_potential_budget cNum cDen phi d m hmono hstep)
    (Nat.mul_le_mul_left cDen (Nat.sub_le (phi 0) (phi m)))

end TheoremDAccountingW10
