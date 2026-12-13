/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  DiscreteProb/Divergence.lean
  Pillar 4: Universal Pearson χ²-Divergence, Total Variation, and Le Cam / Triangular
  Discrimination Information Theory over choice-free Q.
  Proves Data Processing Inequalities (χ², TV, Le Cam), Sharp Polynomial Pinsker
  (TV² ≤ (1/4) χ²), Le Cam two-sided sandwich, Joint Convexity, Exact Chain Rule,
  and Exact Product Tensorization for ALL finite Markov kernels and distributions.
-/
import DiscreteProb.Concentration

namespace DiscreteProb
open Q ProbSpace

/-- Absolute continuity P ≪ R on Fin n: wherever R(x) = 0, also P(x) = 0. -/
def AbsCont {n : Nat} (P R : ProbSpace n) : Prop :=
  ∀ x : Fin n, R.w x = 0 → P.w x = 0

/-- Pearson χ²-divergence: χ²(P ‖ R) = ∑_x (P(x) - R(x))^2 / R(x). -/
def chi2 {n : Nat} (P R : ProbSpace n) : Q :=
  finSum (fun x => (P.w x - R.w x) ^ 2 / R.w x)

/-- Total Variation distance: TV(P, R) = (1/2) ∑_x |P(x) - R(x)|. -/
def tv {n : Nat} (P R : ProbSpace n) : Q :=
  finSum (fun x => Q.abs (P.w x - R.w x)) / 2

/-- Le Cam / Triangular Discrimination divergence:
    Δ(P, R) = ∑_x (P(x) - R(x))^2 / (P(x) + R(x)). -/
def leCam {n : Nat} (P R : ProbSpace n) : Q :=
  finSum (fun x => (P.w x - R.w x) ^ 2 / (P.w x + R.w x))

/-- Column-stochastic Markov kernel K : Fin n → ProbSpace m (matrix K(y, x)). -/
structure MarkovKernel (m n : Nat) where
  K : Fin m → Fin n → Q
  K_nonneg : ∀ y x, (0 : Q) ≤ K y x
  K_col_sum : ∀ x, finSum (fun y => K y x) = 1

namespace MarkovKernel

/-- The x-th column of K as a ProbSpace m. -/
def col {m n : Nat} (M : MarkovKernel m n) (x : Fin n) : ProbSpace m where
  w := fun y => M.K y x
  w_nonneg := fun y => M.K_nonneg y x
  w_sum := M.K_col_sum x

/-- Pushforward distribution (M P)(y) = ∑_x K(y, x) P(x). -/
def pushforward {m n : Nat} (M : MarkovKernel m n) (P : ProbSpace n) : ProbSpace m where
  w := fun y => finSum (fun x => M.K y x * P.w x)
  w_nonneg := fun y => finSum_nonneg (fun x => mul_nonneg (M.K_nonneg y x) (P.w_nonneg x))
  w_sum := by
    rw [finSum_comm]
    have hstep : finSum (fun x => finSum (fun y => M.K y x * P.w x)) =
        finSum (fun x => P.w x) := by
      apply finSum_congr; intro x
      rw [finSum_mul_right, M.K_col_sum x, one_mul]
    rw [hstep, P.w_sum]

theorem pushforward_absCont {m n : Nat} (M : MarkovKernel m n) {P R : ProbSpace n}
    (hPR : AbsCont P R) : AbsCont (M.pushforward P) (M.pushforward R) := by
  intro y hRy
  change finSum (fun x => M.K y x * R.w x) = 0 at hRy
  change finSum (fun x => M.K y x * P.w x) = 0
  have hnn : ∀ x, 0 ≤ M.K y x * R.w x := fun x => mul_nonneg (M.K_nonneg y x) (R.w_nonneg x)
  have hall := (finSum_eq_zero_iff_of_nonneg hnn).mp hRy
  have hzero : ∀ x, M.K y x * P.w x = 0 := by
    intro x
    rcases mul_eq_zero.mp (hall x) with hK | hR
    · rw [hK, zero_mul]
    · rw [hPR x hR, mul_zero]
  rw [finSum_congr hzero, finSum_zero]

end MarkovKernel

/-! ### Basic Properties of χ², TV, and Le Cam Divergence -/

theorem chi2_nonneg {n : Nat} (P R : ProbSpace n) : 0 ≤ chi2 P R :=
  finSum_nonneg (fun x => div_nonneg (sq_nonneg _) (R.w_nonneg x))

theorem chi2_self {n : Nat} (P : ProbSpace n) : chi2 P P = 0 := by
  unfold chi2
  have h : ∀ x, (P.w x - P.w x) ^ 2 / P.w x = 0 := by
    intro x; rw [sub_self, zero_pow (n := 2) (by decide), zero_div]
  rw [finSum_congr h, finSum_zero]

theorem chi2_eq_zero_iff {n : Nat} {P R : ProbSpace n} (hPR : AbsCont P R) :
    chi2 P R = 0 ↔ ∀ x, P.w x = R.w x := by
  unfold chi2
  have hnn : ∀ x, 0 ≤ (P.w x - R.w x) ^ 2 / R.w x :=
    fun x => div_nonneg (sq_nonneg _) (R.w_nonneg x)
  rw [finSum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro hall x
    by_cases hR : R.w x = 0
    · rw [hPR x hR, hR]
    · have h0 := hall x
      have hsq : (P.w x - R.w x) ^ 2 = 0 := by
        have := congrArg (fun t => t * R.w x) h0
        rw [div_mul_cancel₀ _ hR, zero_mul] at this
        exact this
      have hdiff := sq_eq_zero_iff.mp hsq
      have := congrArg (fun t => t + R.w x) hdiff
      rwa [sub_add_cancel, zero_add] at this
  · intro heq x
    rw [heq x, sub_self, zero_pow (n := 2) (by decide), zero_div]

/-- Exact χ² identity under P ≪ R: 1 + χ²(P ‖ R) = ∑_x P(x)^2 / R(x). -/
theorem one_add_chi2_eq_sum_sq_div {n : Nat} {P R : ProbSpace n} (hPR : AbsCont P R) :
    1 + chi2 P R = finSum (fun x => (P.w x) ^ 2 / R.w x) := by
  unfold chi2
  have hpt : ∀ x, (P.w x - R.w x) ^ 2 / R.w x = (P.w x) ^ 2 / R.w x - 2 * P.w x + R.w x := by
    intro x
    by_cases hR : R.w x = 0
    · rw [hR, hPR x hR, sub_self, zero_pow (n := 2) (by decide), zero_div, mul_zero, sub_zero, add_zero]
    · rw [sub_sq, add_div, sub_div]
      have t2 : 2 * P.w x * R.w x / R.w x = 2 * P.w x := mul_div_cancel_right₀ _ hR
      have t3 : (R.w x) ^ 2 / R.w x = R.w x := by rw [pow_two, mul_div_cancel_right₀ _ hR]
      rw [t2, t3]
  rw [finSum_congr hpt, finSum_add, finSum_sub, finSum_mul_left, P.w_sum, R.w_sum, mul_one]
  let S := finSum (fun x => (P.w x) ^ 2 / R.w x)
  change 1 + (S - 2 + 1) = S
  rw [two_eq_one_add_one, sub_eq_add_neg, neg_add,
      add_comm (1 : Q) (S + (-1 + -1) + 1),
      add_assoc (S + (-1 + -1)), add_assoc S (-1 + -1), add_assoc (-1 : Q) (-1 : Q),
      ← add_assoc (-1 : Q) (1 : Q) (1 : Q), neg_add_cancel, zero_add, neg_add_cancel, add_zero]

theorem chi2_eq_sum_sq_div_sub_one {n : Nat} {P R : ProbSpace n} (hPR : AbsCont P R) :
    chi2 P R = finSum (fun x => (P.w x) ^ 2 / R.w x) - 1 := by
  have h := one_add_chi2_eq_sum_sq_div hPR
  have := congrArg (fun t => t - 1) h
  rw [add_comm 1 (chi2 P R), add_sub_cancel] at this
  exact this

theorem tv_nonneg {n : Nat} (P R : ProbSpace n) : 0 ≤ tv P R :=
  div_nonneg (finSum_nonneg (fun _ => abs_nonneg _)) (le_of_lt two_pos)

theorem tv_symm {n : Nat} (P R : ProbSpace n) : tv P R = tv R P := by
  unfold tv
  congr 1
  apply finSum_congr; intro x; exact abs_sub_comm _ _

theorem tv_self {n : Nat} (P : ProbSpace n) : tv P P = 0 := by
  unfold tv
  have h : ∀ x, Q.abs (P.w x - P.w x) = 0 := fun x => by rw [sub_self, abs_zero]
  rw [finSum_congr h, finSum_zero, zero_div]

theorem tv_le_one {n : Nat} (P R : ProbSpace n) : tv P R ≤ 1 := by
  unfold tv
  rw [div_le_iff₀ two_pos, one_mul]
  have hsum : finSum (fun x => Q.abs (P.w x - R.w x)) ≤ finSum (fun x => P.w x + R.w x) := by
    apply finSum_le_finSum; intro x
    calc
      Q.abs (P.w x - R.w x) = Q.abs (P.w x + -R.w x) := rfl
      _ ≤ Q.abs (P.w x) + Q.abs (-R.w x) := abs_add_le _ _
      _ = P.w x + R.w x := by rw [abs_neg, abs_of_nonneg (P.w_nonneg x), abs_of_nonneg (R.w_nonneg x)]
  refine le_trans hsum ?_
  rw [finSum_add, P.w_sum, R.w_sum, ← two_eq_one_add_one]
  exact le_refl 2

theorem tv_triangle {n : Nat} (P S R : ProbSpace n) : tv P R ≤ tv P S + tv S R := by
  unfold tv
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt two_pos)
  rw [← finSum_add]
  apply finSum_le_finSum; intro x
  have hsplit : P.w x - R.w x = (P.w x - S.w x) + (S.w x - R.w x) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc (P.w x),
        ← add_assoc (-S.w x) (S.w x), neg_add_cancel, zero_add]
  rw [hsplit]
  exact abs_add_le _ _

theorem leCam_nonneg {n : Nat} (P R : ProbSpace n) : 0 ≤ leCam P R :=
  finSum_nonneg (fun x => div_nonneg (sq_nonneg _) (add_nonneg (P.w_nonneg x) (R.w_nonneg x)))

theorem leCam_symm {n : Nat} (P R : ProbSpace n) : leCam P R = leCam R P := by
  unfold leCam
  apply finSum_congr; intro x
  rw [add_comm (P.w x) (R.w x), ← neg_sub (R.w x) (P.w x), sq_neg]

theorem leCam_le_chi2 {n : Nat} {P R : ProbSpace n} (hPR : AbsCont P R) :
    leCam P R ≤ chi2 P R := by
  unfold leCam chi2
  apply finSum_le_finSum; intro x
  rcases eq_or_lt_of_le (R.w_nonneg x) with hR0 | hRpos
  · rw [← hR0, hPR x hR0.symm, sub_self, zero_pow (n := 2) (by decide), zero_div, zero_div]
    exact le_refl 0
  · exact div_le_div_of_nonneg_left (sq_nonneg _) hRpos (le_add_of_nonneg_left (P.w_nonneg x))

/-- Le Cam upper bound in terms of TV: Δ(P, R) ≤ 2 * TV(P, R). -/
theorem leCam_le_two_tv {n : Nat} (P R : ProbSpace n) : leCam P R ≤ 2 * tv P R := by
  unfold leCam tv
  rw [mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero]
  apply finSum_le_finSum; intro x
  have hsum_nn : 0 ≤ P.w x + R.w x := add_nonneg (P.w_nonneg x) (R.w_nonneg x)
  rcases eq_or_lt_of_le hsum_nn with h0 | hpos
  · rw [← h0, div_zero]; exact abs_nonneg _
  · rw [div_le_iff₀ hpos, ← abs_sq (P.w x - R.w x), pow_two]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      Q.abs (P.w x - R.w x) = Q.abs (P.w x + -R.w x) := rfl
      _ ≤ Q.abs (P.w x) + Q.abs (-R.w x) := abs_add_le _ _
      _ = P.w x + R.w x := by rw [abs_neg, abs_of_nonneg (P.w_nonneg x), abs_of_nonneg (R.w_nonneg x)]

/-- Le Cam lower bound (rational Hellinger-Pinsker): TV(P, R)^2 ≤ (1/2) Δ(P, R). -/
theorem tv_sq_le_half_leCam {n : Nat} (P R : ProbSpace n) :
    (tv P R) ^ 2 ≤ leCam P R / 2 := by
  unfold tv leCam
  have h4 : (4 : Q) = 2 ^ 2 := by rw [pow_two]; exact ofNat_mul 2 2
  rw [div_pow, ← h4]
  -- Apply Titu's lemma to a_x = |P(x) - R(x)| and b_x = P(x) + R(x)
  have hb : ∀ x, 0 ≤ P.w x + R.w x := fun x => add_nonneg (P.w_nonneg x) (R.w_nonneg x)
  have habs : ∀ x, P.w x + R.w x = 0 → Q.abs (P.w x - R.w x) = 0 := by
    intro x h0
    have hP0 : P.w x = 0 := le_antisymm (by have := le_add_of_nonneg_right (x := P.w x) (R.w_nonneg x); rwa [h0] at this) (P.w_nonneg x)
    have hR0 : R.w x = 0 := by rw [hP0, zero_add] at h0; exact h0
    rw [hP0, hR0, sub_self, abs_zero]
  have htitu := finSum_titu (fun x => Q.abs (P.w x - R.w x)) (fun x => P.w x + R.w x) hb habs
  have hden : finSum (fun x => P.w x + R.w x) = 2 := by
    rw [finSum_add, P.w_sum, R.w_sum, ← two_eq_one_add_one]
  have hnum : finSum (fun x => (Q.abs (P.w x - R.w x)) ^ 2 / (P.w x + R.w x)) =
      finSum (fun x => (P.w x - R.w x) ^ 2 / (P.w x + R.w x)) := by
    apply finSum_congr; intro x; rw [abs_sq]
  rw [hden, hnum] at htitu
  have hdiv2 := div_le_div_of_nonneg_right htitu (le_of_lt two_pos)
  rw [div_div] at hdiv2
  have h22 : (2 : Q) * 2 = 4 := (ofNat_mul 2 2).symm
  rwa [h22] at hdiv2

/-! ### PILLAR 4 MAIN THEOREMS -/

/-- THEOREM 4a (Universal χ²-Divergence Data Processing Inequality):
    For EVERY Markov kernel M : MarkovKernel m n and EVERY P, R with P ≪ R,
    χ²(M P ‖ M R) ≤ χ²(P ‖ R). -/
theorem chi2_data_processing {m n : Nat} (M : MarkovKernel m n) {P R : ProbSpace n}
    (hPR : AbsCont P R) :
    chi2 (M.pushforward P) (M.pushforward R) ≤ chi2 P R := by
  unfold chi2 MarkovKernel.pushforward
  dsimp only
  -- Step 1: pointwise Titu's Lemma for each output y ∈ Fin m
  have hy_bound : ∀ y : Fin m,
      (finSum (fun x => M.K y x * P.w x) - finSum (fun x => M.K y x * R.w x)) ^ 2 /
        finSum (fun x => M.K y x * R.w x) ≤
      finSum (fun x => M.K y x * ((P.w x - R.w x) ^ 2 / R.w x)) := by
    intro y
    have hsub : finSum (fun x => M.K y x * P.w x) - finSum (fun x => M.K y x * R.w x) =
        finSum (fun x => M.K y x * (P.w x - R.w x)) := by
      rw [← finSum_sub]
      apply finSum_congr; intro x; exact (mul_sub _ _ _).symm
    rw [hsub]
    have hb : ∀ x, 0 ≤ M.K y x * R.w x := fun x => mul_nonneg (M.K_nonneg y x) (R.w_nonneg x)
    have habs : ∀ x, M.K y x * R.w x = 0 → M.K y x * (P.w x - R.w x) = 0 := by
      intro x h0
      rcases mul_eq_zero.mp h0 with hK | hR
      · rw [hK, zero_mul]
      · rw [hR, hPR x hR, sub_self, mul_zero]
    refine le_trans (finSum_titu (fun x => M.K y x * (P.w x - R.w x)) (fun x => M.K y x * R.w x) hb habs) ?_
    apply finSum_le_finSum; intro x
    by_cases hK : M.K y x = 0
    · rw [hK, zero_mul, zero_pow (n := 2) (by decide), zero_div, zero_mul]; exact le_refl 0
    · rw [mul_pow, pow_two (M.K y x), mul_assoc (M.K y x) (M.K y x),
          ← div_mul_div_comm (M.K y x) (M.K y x) (M.K y x * (P.w x - R.w x) ^ 2) (R.w x),
          div_self hK, one_mul, mul_div_assoc]
      exact le_refl _
  -- Step 2: sum over y, swap sums by Fubini, and use column stochasticity ∑_y K(y, x) = 1
  calc
    finSum (fun y =>
        (finSum (fun x => M.K y x * P.w x) - finSum (fun x => M.K y x * R.w x)) ^ 2 /
          finSum (fun x => M.K y x * R.w x))
        ≤ finSum (fun y => finSum (fun x => M.K y x * ((P.w x - R.w x) ^ 2 / R.w x))) :=
          finSum_le_finSum hy_bound
    _ = finSum (fun x => finSum (fun y => M.K y x * ((P.w x - R.w x) ^ 2 / R.w x))) :=
          finSum_comm _
    _ = finSum (fun x => (P.w x - R.w x) ^ 2 / R.w x) := by
          apply finSum_congr; intro x
          rw [finSum_mul_right, M.K_col_sum x, one_mul]

/-- Data Processing Inequality for Total Variation distance: TV(M P, M R) ≤ TV(P, R). -/
theorem tv_data_processing {m n : Nat} (M : MarkovKernel m n) (P R : ProbSpace n) :
    tv (M.pushforward P) (M.pushforward R) ≤ tv P R := by
  unfold tv MarkovKernel.pushforward
  dsimp only
  apply div_le_div_of_nonneg_right _ (le_of_lt two_pos)
  calc
    finSum (fun y => Q.abs (finSum (fun x => M.K y x * P.w x) - finSum (fun x => M.K y x * R.w x)))
        ≤ finSum (fun y => finSum (fun x => M.K y x * Q.abs (P.w x - R.w x))) := by
            apply finSum_le_finSum; intro y
            have hsub : finSum (fun x => M.K y x * P.w x) - finSum (fun x => M.K y x * R.w x) =
                finSum (fun x => M.K y x * (P.w x - R.w x)) := by
              rw [← finSum_sub]; apply finSum_congr; intro x; exact (mul_sub _ _ _).symm
            rw [hsub]
            refine le_trans (abs_finSum_le _) ?_
            apply finSum_le_finSum; intro x
            rw [abs_mul, abs_of_nonneg (M.K_nonneg y x)]
            exact le_refl _
    _ = finSum (fun x => finSum (fun y => M.K y x * Q.abs (P.w x - R.w x))) := finSum_comm _
    _ = finSum (fun x => Q.abs (P.w x - R.w x)) := by
          apply finSum_congr; intro x
          rw [finSum_mul_right, M.K_col_sum x, one_mul]

/-- Data Processing Inequality for Le Cam / Triangular Discrimination: Δ(M P, M R) ≤ Δ(P, R). -/
theorem leCam_data_processing {m n : Nat} (M : MarkovKernel m n) (P R : ProbSpace n) :
    leCam (M.pushforward P) (M.pushforward R) ≤ leCam P R := by
  unfold leCam MarkovKernel.pushforward
  dsimp only
  have hy_bound : ∀ y : Fin m,
      (finSum (fun x => M.K y x * P.w x) - finSum (fun x => M.K y x * R.w x)) ^ 2 /
        (finSum (fun x => M.K y x * P.w x) + finSum (fun x => M.K y x * R.w x)) ≤
      finSum (fun x => M.K y x * ((P.w x - R.w x) ^ 2 / (P.w x + R.w x))) := by
    intro y
    have hsub : finSum (fun x => M.K y x * P.w x) - finSum (fun x => M.K y x * R.w x) =
        finSum (fun x => M.K y x * (P.w x - R.w x)) := by
      rw [← finSum_sub]; apply finSum_congr; intro x; exact (mul_sub _ _ _).symm
    have hadd : finSum (fun x => M.K y x * P.w x) + finSum (fun x => M.K y x * R.w x) =
        finSum (fun x => M.K y x * (P.w x + R.w x)) := by
      rw [← finSum_add]; apply finSum_congr; intro x; exact (left_distrib _ _ _).symm
    rw [hsub, hadd]
    have hb : ∀ x, 0 ≤ M.K y x * (P.w x + R.w x) :=
      fun x => mul_nonneg (M.K_nonneg y x) (add_nonneg (P.w_nonneg x) (R.w_nonneg x))
    have habs : ∀ x, M.K y x * (P.w x + R.w x) = 0 → M.K y x * (P.w x - R.w x) = 0 := by
      intro x h0
      rcases mul_eq_zero.mp h0 with hK | hPR0
      · rw [hK, zero_mul]
      · have hP0 : P.w x = 0 := le_antisymm (by have := le_add_of_nonneg_right (x := P.w x) (R.w_nonneg x); rwa [hPR0] at this) (P.w_nonneg x)
        have hR0 : R.w x = 0 := by rw [hP0, zero_add] at hPR0; exact hPR0
        rw [hP0, hR0, sub_self, mul_zero]
    refine le_trans (finSum_titu _ _ hb habs) ?_
    apply finSum_le_finSum; intro x
    by_cases hK : M.K y x = 0
    · rw [hK, zero_mul, zero_pow (n := 2) (by decide), zero_div, zero_mul]; exact le_refl 0
    · rw [mul_pow, pow_two (M.K y x), mul_assoc (M.K y x) (M.K y x),
          ← div_mul_div_comm (M.K y x) (M.K y x) (M.K y x * (P.w x - R.w x) ^ 2) (P.w x + R.w x),
          div_self hK, one_mul, mul_div_assoc]
      exact le_refl _
  calc
    finSum (fun y =>
        (finSum (fun x => M.K y x * P.w x) - finSum (fun x => M.K y x * R.w x)) ^ 2 /
          (finSum (fun x => M.K y x * P.w x) + finSum (fun x => M.K y x * R.w x)))
        ≤ finSum (fun y => finSum (fun x => M.K y x * ((P.w x - R.w x) ^ 2 / (P.w x + R.w x)))) :=
          finSum_le_finSum hy_bound
    _ = finSum (fun x => finSum (fun y => M.K y x * ((P.w x - R.w x) ^ 2 / (P.w x + R.w x)))) :=
          finSum_comm _
    _ = finSum (fun x => (P.w x - R.w x) ^ 2 / (P.w x + R.w x)) := by
          apply finSum_congr; intro x
          rw [finSum_mul_right, M.K_col_sum x, one_mul]

/-- THEOREM 4b (Sharp Polynomial Pinsker Inequality):
    For ALL distributions P, R on Fin n with P ≪ R,
    TV(P, R)^2 ≤ (1 / 4) * χ²(P ‖ R). -/
theorem tv_sq_le_quarter_chi2 {n : Nat} {P R : ProbSpace n} (hPR : AbsCont P R) :
    (tv P R) ^ 2 ≤ chi2 P R / 4 := by
  unfold tv chi2
  have h4 : (4 : Q) = 2 ^ 2 := by rw [pow_two]; exact ofNat_mul 2 2
  rw [div_pow, ← h4]
  apply div_le_div_of_nonneg_right _ (ofNat_nonneg 4)
  have htitu := finSum_titu (fun x => Q.abs (P.w x - R.w x)) R.w R.w_nonneg
    (fun x hR => by rw [hR, hPR x hR, sub_self, abs_zero])
  rw [R.w_sum, div_one] at htitu
  have heq : finSum (fun x => (Q.abs (P.w x - R.w x)) ^ 2 / R.w x) =
      finSum (fun x => (P.w x - R.w x) ^ 2 / R.w x) := by
    apply finSum_congr; intro x; rw [abs_sq]
  rwa [heq] at htitu

/-- Convex combination of two distributions with weight λ ∈ [0, 1]. -/
def mixDist {n : Nat} (P₁ P₂ : ProbSpace n) {lam : Q} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ProbSpace n where
  w := fun x => lam * P₁.w x + (1 - lam) * P₂.w x
  w_nonneg := fun x =>
    add_nonneg (mul_nonneg h0 (P₁.w_nonneg x)) (mul_nonneg (sub_nonneg.mpr h1) (P₂.w_nonneg x))
  w_sum := by
    rw [finSum_add, finSum_mul_left, finSum_mul_left, P₁.w_sum, P₂.w_sum, mul_one, mul_one,
        add_comm, sub_add_cancel]

/-- Joint convexity of χ²-divergence:
    χ²(λ P₁ + (1-λ) P₂ ‖ λ R₁ + (1-λ) R₂) ≤ λ χ²(P₁ ‖ R₁) + (1-λ) χ²(P₂ ‖ R₂). -/
theorem chi2_joint_convex {n : Nat} {P₁ P₂ R₁ R₂ : ProbSpace n}
    (h1 : AbsCont P₁ R₁) (h2 : AbsCont P₂ R₂)
    {lam : Q} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    chi2 (mixDist P₁ P₂ hlam0 hlam1) (mixDist R₁ R₂ hlam0 hlam1) ≤
      lam * chi2 P₁ R₁ + (1 - lam) * chi2 P₂ R₂ := by
  unfold chi2 mixDist
  dsimp only
  rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
  apply finSum_le_finSum; intro x
  -- Apply 2-term Titu's Lemma to a = (λ(P₁-R₁), (1-λ)(P₂-R₂)), b = (λ R₁, (1-λ) R₂)
  let a : Fin 2 → Q := fun i => if i.val = 0 then lam * (P₁.w x - R₁.w x) else (1 - lam) * (P₂.w x - R₂.w x)
  let b : Fin 2 → Q := fun i => if i.val = 0 then lam * R₁.w x else (1 - lam) * R₂.w x
  have hb : ∀ i, 0 ≤ b i := fun i => by
    dsimp [b]
    by_cases hi : i.val = 0
    · simp only [hi, ite_true]; exact mul_nonneg hlam0 (R₁.w_nonneg x)
    · simp only [hi, ite_false]; exact mul_nonneg (sub_nonneg.mpr hlam1) (R₂.w_nonneg x)
  have habs : ∀ i, b i = 0 → a i = 0 := fun i hbi => by
    dsimp [a, b] at hbi ⊢
    by_cases hi : i.val = 0
    · simp only [hi, ite_true] at hbi ⊢
      rcases mul_eq_zero.mp hbi with hl | hr
      · rw [hl, zero_mul]
      · rw [hr, h1 x hr, sub_self, mul_zero]
    · simp only [hi, ite_false] at hbi ⊢
      rcases mul_eq_zero.mp hbi with hl | hr
      · rw [hl, zero_mul]
      · rw [hr, h2 x hr, sub_self, mul_zero]
  have htitu := finSum_titu a b hb habs
  have hsumA : finSum a = lam * P₁.w x + (1 - lam) * P₂.w x - (lam * R₁.w x + (1 - lam) * R₂.w x) := by
    rw [finSum_succ, finSum_succ, finSum_zero_len, add_zero]
    change lam * (P₁.w x - R₁.w x) + (1 - lam) * (P₂.w x - R₂.w x) =
           lam * P₁.w x + (1 - lam) * P₂.w x - (lam * R₁.w x + (1 - lam) * R₂.w x)
    let c := 1 - lam
    change lam * (P₁.w x - R₁.w x) + c * (P₂.w x - R₂.w x) =
           lam * P₁.w x + c * P₂.w x - (lam * R₁.w x + c * R₂.w x)
    rw [mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [add_assoc (lam * P₁.w x), ← add_assoc (-(lam * R₁.w x)),
        add_comm (-(lam * R₁.w x)) (c * P₂.w x), add_assoc (c * P₂.w x),
        ← add_assoc (lam * P₁.w x)]
  have hsumB : finSum b = lam * R₁.w x + (1 - lam) * R₂.w x := by
    rw [finSum_succ, finSum_succ, finSum_zero_len, add_zero]
    rfl
  have hsumRHS : finSum (fun i => (a i) ^ 2 / b i) =
      lam * ((P₁.w x - R₁.w x) ^ 2 / R₁.w x) + (1 - lam) * ((P₂.w x - R₂.w x) ^ 2 / R₂.w x) := by
    rw [finSum_succ, finSum_succ, finSum_zero_len, add_zero]
    change (lam * (P₁.w x - R₁.w x)) ^ 2 / (lam * R₁.w x) +
           ((1 - lam) * (P₂.w x - R₂.w x)) ^ 2 / ((1 - lam) * R₂.w x) = _
    have hsimp : ∀ c u v : Q, (c * u) ^ 2 / (c * v) = c * (u ^ 2 / v) := by
      intro c u v
      by_cases hc : c = 0
      · rw [hc, zero_mul, zero_pow (n := 2) (by decide), zero_div, zero_mul]
      · rw [mul_pow, pow_two c, mul_assoc c c, ← div_mul_div_comm c c (c * u ^ 2) v,
            div_self hc, one_mul, mul_div_assoc]
    rw [hsimp, hsimp]
  rwa [hsumA, hsumB, hsumRHS] at htitu

/-! ### Joint Distributions, Exact χ² Chain Rule, and Exact Product Tensorization -/

/-- Row coordinate of idx : Fin (m * n). -/
def finDiv {m n : Nat} (idx : Fin (m * n)) : Fin m :=
  ⟨idx.val / n, nat_div_lt_of_lt_mul (Nat.mul_comm m n ▸ idx.isLt)⟩

/-- Column coordinate of idx : Fin (m * n). -/
def finMod {m n : Nat} (idx : Fin (m * n)) : Fin n :=
  ⟨idx.val % n, by
    have hn : 0 < n := by
      cases n with
      | zero => rw [Nat.mul_zero] at idx; exact Fin.elim0 idx
      | succ k => exact Nat.succ_pos k
    exact Nat.mod_lt idx.val hn⟩

theorem finSum_prod_coords {m n : Nat} (g : Fin m → Fin n → Q) :
    finSum (fun idx : Fin (m * n) => g (finDiv idx) (finMod idx)) =
      finSum (fun i : Fin m => finSum (fun j : Fin n => g i j)) := by
  rw [finSum_prod]
  apply finSum_congr; intro i
  apply finSum_congr; intro j
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have h1 : finDiv (m := m) (n := n) ⟨i.val * n + j.val, by
      have hi : i.val + 1 ≤ m := i.isLt
      have h1 : i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      have h2 : i.val * n + n = (i.val + 1) * n := by rw [Nat.succ_mul]
      have h3 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
      exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩ = i := Fin.ext hdiv
  have h2 : finMod (m := m) (n := n) ⟨i.val * n + j.val, by
      have hi : i.val + 1 ≤ m := i.isLt
      have h1 : i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      have h2 : i.val * n + n = (i.val + 1) * n := by rw [Nat.succ_mul]
      have h3 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
      exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩ = j := Fin.ext hmod
  rw [h1, h2]

/-- Joint distribution P_{X,Y}(x, y) = P_X(x) * K(y | x) on Fin (m * n). -/
def jointDist {m n : Nat} (P : ProbSpace m) (M : MarkovKernel n m) : ProbSpace (m * n) where
  w := fun idx => P.w (finDiv idx) * M.K (finMod idx) (finDiv idx)
  w_nonneg := fun idx => mul_nonneg (P.w_nonneg _) (M.K_nonneg _ _)
  w_sum := by
    rw [finSum_prod_coords (fun x y => P.w x * M.K y x)]
    have hinner : ∀ x : Fin m, finSum (fun y : Fin n => P.w x * M.K y x) = P.w x := by
      intro x; rw [finSum_mul_left, M.K_col_sum x, mul_one]
    rw [finSum_congr hinner, P.w_sum]

/-- Independent product distribution P₁ ⊗ P₂ on Fin (m * n). -/
def prodDist {m n : Nat} (P₁ : ProbSpace m) (P₂ : ProbSpace n) : ProbSpace (m * n) :=
  jointDist P₁
    { K := fun y _ => P₂.w y
      K_nonneg := fun y _ => P₂.w_nonneg y
      K_col_sum := fun _ => P₂.w_sum }

theorem jointDist_absCont {m n : Nat} {P R : ProbSpace m} {K L : MarkovKernel n m}
    (hPR : AbsCont P R) (hKL : ∀ x, AbsCont (K.col x) (L.col x)) :
    AbsCont (jointDist P K) (jointDist R L) := by
  intro idx h0
  change R.w (finDiv idx) * L.K (finMod idx) (finDiv idx) = 0 at h0
  change P.w (finDiv idx) * K.K (finMod idx) (finDiv idx) = 0
  rcases mul_eq_zero.mp h0 with hR | hL
  · rw [hPR _ hR, zero_mul]
  · have hK0 : K.K (finMod idx) (finDiv idx) = 0 := hKL (finDiv idx) (finMod idx) hL
    rw [hK0, mul_zero]

/-- THEOREM 4c (Exact χ²-Divergence Chain Rule):
    1 + χ²(P_X · K ‖ R_X · L) = ∑_x (P_X(x)^2 / R_X(x)) * (1 + χ²(K(·|x) ‖ L(·|x))). -/
theorem chi2_chain_rule {m n : Nat} {P R : ProbSpace m} {K L : MarkovKernel n m}
    (hPR : AbsCont P R) (hKL : ∀ x, AbsCont (K.col x) (L.col x)) :
    1 + chi2 (jointDist P K) (jointDist R L) =
      finSum (fun x : Fin m => ((P.w x) ^ 2 / R.w x) * (1 + chi2 (K.col x) (L.col x))) := by
  rw [one_add_chi2_eq_sum_sq_div (jointDist_absCont hPR hKL)]
  unfold jointDist
  dsimp only
  rw [finSum_prod_coords (fun x y => (P.w x * K.K y x) ^ 2 / (R.w x * L.K y x))]
  apply finSum_congr; intro x
  rw [one_add_chi2_eq_sum_sq_div (hKL x)]
  unfold MarkovKernel.col
  dsimp only
  rw [← finSum_mul_left]
  apply finSum_congr; intro y
  rw [mul_pow, div_mul_div_comm]

/-- THEOREM 4d (Exact χ²-Divergence Product Tensorization):
    1 + χ²(P₁ ⊗ P₂ ‖ R₁ ⊗ R₂) = (1 + χ²(P₁ ‖ R₁)) * (1 + χ²(P₂ ‖ R₂)). -/
theorem chi2_tensorization_product {m n : Nat} {P₁ R₁ : ProbSpace m} {P₂ R₂ : ProbSpace n}
    (h1 : AbsCont P₁ R₁) (h2 : AbsCont P₂ R₂) :
    1 + chi2 (prodDist P₁ P₂) (prodDist R₁ R₂) =
      (1 + chi2 P₁ R₁) * (1 + chi2 P₂ R₂) := by
  let K : MarkovKernel n m :=
    { K := fun y _ => P₂.w y, K_nonneg := fun y _ => P₂.w_nonneg y, K_col_sum := fun _ => P₂.w_sum }
  let L : MarkovKernel n m :=
    { K := fun y _ => R₂.w y, K_nonneg := fun y _ => R₂.w_nonneg y, K_col_sum := fun _ => R₂.w_sum }
  have hKL : ∀ x : Fin m, AbsCont (K.col x) (L.col x) := fun _ => h2
  change 1 + chi2 (jointDist P₁ K) (jointDist R₁ L) = (1 + chi2 P₁ R₁) * (1 + chi2 P₂ R₂)
  rw [chi2_chain_rule h1 hKL]
  have hcol : ∀ x : Fin m, chi2 (K.col x) (L.col x) = chi2 P₂ R₂ := fun _ => rfl
  rw [finSum_congr (fun x => by rw [hcol x])]
  rw [finSum_mul_right, ← one_add_chi2_eq_sum_sq_div h1]

end DiscreteProb
