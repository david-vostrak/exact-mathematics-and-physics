/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  DiscreteProb/Concentration.lean
  Pillar 1: Universal Finite-Space Concentration Toolkit over choice-free Q.
  Includes Markov, Chebyshev, sharp one-sided Cantelli (+ explicit sharpness witness),
  Paley-Zygmund, Second-Moment Method, Popoviciu variance bound,
  and Littlewood's L1-L2-L4 moment inequality.
-/
import DiscreteProb.Q

namespace DiscreteProb
open Q

/-- A finite weighted probability space on Fin n over exact rationals Q. -/
structure ProbSpace (n : Nat) where
  w : Fin n → Q
  w_nonneg : ∀ i, (0 : Q) ≤ w i
  w_sum : finSum w = 1

namespace ProbSpace

/-- Expectation E_P[X]. -/
def E {n : Nat} (P : ProbSpace n) (X : Fin n → Q) : Q :=
  finSum (fun i => P.w i * X i)

/-- Probability of a decidable event A on Fin n. -/
def prob {n : Nat} (P : ProbSpace n) (A : Fin n → Prop) [DecidablePred A] : Q :=
  finSum (fun i => if A i then P.w i else 0)

/-- Variance Var_P(X) = E_P[(X - E_P[X])^2]. -/
def Var {n : Nat} (P : ProbSpace n) (X : Fin n → Q) : Q :=
  E P (fun i => (X i - E P X) ^ 2)

/-- Covariance Cov_P(X, Y). -/
def Cov {n : Nat} (P : ProbSpace n) (X Y : Fin n → Q) : Q :=
  E P (fun i => (X i - E P X) * (Y i - E P Y))

/-! ### Expectation and Probability Properties -/

theorem E_congr {n : Nat} (P : ProbSpace n) {X Y : Fin n → Q} (h : ∀ i, X i = Y i) :
    E P X = E P Y := by
  unfold E
  apply finSum_congr; intro i; rw [h i]

theorem E_const {n : Nat} (P : ProbSpace n) (c : Q) : E P (fun _ => c) = c := by
  unfold E
  rw [finSum_mul_right, P.w_sum, one_mul]

theorem E_zero {n : Nat} (P : ProbSpace n) : E P (fun _ => (0 : Q)) = 0 := E_const P 0

theorem E_add {n : Nat} (P : ProbSpace n) (X Y : Fin n → Q) :
    E P (fun i => X i + Y i) = E P X + E P Y := by
  unfold E
  rw [← finSum_add]
  apply finSum_congr; intro i; exact left_distrib _ _ _

theorem E_neg {n : Nat} (P : ProbSpace n) (X : Fin n → Q) :
    E P (fun i => -X i) = -E P X := by
  unfold E
  rw [← finSum_neg]
  apply finSum_congr; intro i; exact mul_neg _ _

theorem E_sub {n : Nat} (P : ProbSpace n) (X Y : Fin n → Q) :
    E P (fun i => X i - Y i) = E P X - E P Y := by
  simp only [sub_eq_add_neg, E_add, E_neg]

theorem E_mul_left {n : Nat} (P : ProbSpace n) (c : Q) (X : Fin n → Q) :
    E P (fun i => c * X i) = c * E P X := by
  unfold E
  rw [← finSum_mul_left]
  apply finSum_congr; intro i
  rw [← mul_assoc, mul_comm (P.w i) c, mul_assoc]

theorem E_mul_right {n : Nat} (P : ProbSpace n) (X : Fin n → Q) (c : Q) :
    E P (fun i => X i * c) = E P X * c := by
  rw [mul_comm, ← E_mul_left]
  apply E_congr; intro i; exact mul_comm _ _

theorem E_nonneg {n : Nat} (P : ProbSpace n) {X : Fin n → Q} (hX : ∀ i, 0 ≤ X i) :
    0 ≤ E P X := by
  unfold E
  apply finSum_nonneg; intro i
  exact mul_nonneg (P.w_nonneg i) (hX i)

theorem E_mono {n : Nat} (P : ProbSpace n) {X Y : Fin n → Q} (h : ∀ i, X i ≤ Y i) :
    E P X ≤ E P Y := by
  unfold E
  apply finSum_le_finSum; intro i
  exact mul_le_mul_of_nonneg_left (h i) (P.w_nonneg i)

theorem abs_E_le_E_abs {n : Nat} (P : ProbSpace n) (X : Fin n → Q) :
    Q.abs (E P X) ≤ E P (fun i => Q.abs (X i)) := by
  unfold E
  refine le_trans (abs_finSum_le _) ?_
  apply finSum_le_finSum; intro i
  rw [abs_mul, abs_of_nonneg (P.w_nonneg i)]
  exact le_refl _

theorem prob_eq_E_indicator {n : Nat} (P : ProbSpace n) (A : Fin n → Prop) [DecidablePred A] :
    prob P A = E P (fun i => if A i then (1 : Q) else 0) := by
  unfold prob E
  apply finSum_congr; intro i
  by_cases h : A i
  · simp [h, mul_one]
  · simp [h, mul_zero]

theorem prob_nonneg {n : Nat} (P : ProbSpace n) (A : Fin n → Prop) [DecidablePred A] :
    0 ≤ prob P A := by
  unfold prob
  apply finSum_nonneg; intro i
  by_cases h : A i
  · simp [h, P.w_nonneg i]
  · simp [h, le_refl]

theorem prob_le_one {n : Nat} (P : ProbSpace n) (A : Fin n → Prop) [DecidablePred A] :
    prob P A ≤ 1 := by
  rw [← P.w_sum]
  unfold prob
  apply finSum_le_finSum; intro i
  by_cases h : A i
  · simp [h, le_refl]
  · simp [h, P.w_nonneg i]

theorem prob_mono {n : Nat} (P : ProbSpace n) {A B : Fin n → Prop}
    [DecidablePred A] [DecidablePred B] (h : ∀ i, A i → B i) :
    prob P A ≤ prob P B := by
  unfold prob
  apply finSum_le_finSum; intro i
  by_cases ha : A i
  · simp [ha, h i ha, le_refl]
  · by_cases hb : B i
    · simp [ha, hb, P.w_nonneg i]
    · simp [ha, hb, le_refl]

theorem prob_compl {n : Nat} (P : ProbSpace n) (A : Fin n → Prop) [DecidablePred A] :
    prob P (fun i => ¬ A i) = 1 - prob P A := by
  have hsum : prob P A + prob P (fun i => ¬ A i) = 1 := by
    unfold prob
    rw [← finSum_add, ← P.w_sum]
    apply finSum_congr; intro i
    by_cases h : A i
    · simp [h, add_zero]
    · simp [h, zero_add]
  have := congrArg (fun t => t - prob P A) hsum
  rw [add_comm, add_sub_cancel] at this
  exact this

theorem prob_union_bound {n : Nat} (P : ProbSpace n) (A B : Fin n → Prop)
    [DecidablePred A] [DecidablePred B] :
    prob P (fun i => A i ∨ B i) ≤ prob P A + prob P B := by
  unfold prob
  rw [← finSum_add]
  apply finSum_le_finSum; intro i
  by_cases ha : A i <;> by_cases hb : B i
  · simp [ha, hb, le_add_of_nonneg_right (P.w_nonneg i)]
  · simp [ha, hb, add_zero, le_refl]
  · simp [ha, hb, zero_add, le_refl]
  · simp [ha, hb, add_zero, le_refl]

/-! ### Variance, Covariance, Cauchy-Schwarz, Jensen, Popoviciu, Littlewood L4 -/

theorem Var_nonneg {n : Nat} (P : ProbSpace n) (X : Fin n → Q) : 0 ≤ Var P X := by
  unfold Var
  exact E_nonneg P (fun i => sq_nonneg _)

theorem Var_eq_E_sq_sub_sq_E {n : Nat} (P : ProbSpace n) (X : Fin n → Q) :
    Var P X = E P (fun i => (X i) ^ 2) - (E P X) ^ 2 := by
  unfold Var
  let μ := E P X
  have hexp : ∀ i, (X i - μ) ^ 2 = (X i) ^ 2 - 2 * μ * X i + μ ^ 2 := by
    intro i
    rw [sub_sq, mul_assoc (2 : Q) (X i) μ, mul_comm (X i) μ, ← mul_assoc]
  rw [E_congr P hexp, E_add, E_sub, E_mul_left, E_const]
  change E P (fun i => (X i) ^ 2) - 2 * μ * μ + μ ^ 2 = E P (fun i => (X i) ^ 2) - μ ^ 2
  rw [mul_assoc 2 μ μ, ← pow_two μ, two_eq_one_add_one, right_distrib, one_mul]
  rw [sub_eq_add_neg, neg_add, add_assoc, add_assoc, neg_add_cancel, add_zero, ← sub_eq_add_neg]

theorem Var_const {n : Nat} (P : ProbSpace n) (c : Q) : Var P (fun _ => c) = 0 := by
  rw [Var_eq_E_sq_sub_sq_E, E_const, E_const, sub_self]

theorem Var_add_const {n : Nat} (P : ProbSpace n) (X : Fin n → Q) (c : Q) :
    Var P (fun i => X i + c) = Var P X := by
  unfold Var
  rw [E_add, E_const]
  apply E_congr; intro i
  have h : X i + c - (E P X + c) = X i - E P X := by
    rw [sub_eq_add_neg, neg_add, add_assoc (X i) c, ← add_assoc c (-E P X),
        add_comm c (-E P X), add_assoc (-E P X) c, add_neg_cancel, add_zero, ← sub_eq_add_neg]
  rw [h]

theorem Var_scale {n : Nat} (P : ProbSpace n) (c : Q) (X : Fin n → Q) :
    Var P (fun i => c * X i) = c ^ 2 * Var P X := by
  unfold Var
  dsimp only
  rw [E_mul_left P c X, ← E_mul_left P (c ^ 2)]
  apply E_congr; intro i
  rw [← mul_sub, mul_pow]

theorem Var_shift_identity {n : Nat} (P : ProbSpace n) (X : Fin n → Q) (c : Q) :
    E P (fun i => (X i - c) ^ 2) = Var P X + (E P X - c) ^ 2 := by
  let μ := E P X
  have hpt : ∀ i, (X i - c) ^ 2 = (X i - μ) ^ 2 + 2 * (μ - c) * (X i - μ) + (μ - c) ^ 2 := by
    intro i
    have hsplit : X i - c = (X i - μ) + (μ - c) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc (X i),
          ← add_assoc (-μ) μ, neg_add_cancel, zero_add]
    rw [hsplit, add_sq, mul_assoc (2 : Q) (X i - μ) (μ - c),
        mul_comm (X i - μ) (μ - c), ← mul_assoc]
  rw [E_congr P hpt, E_add, E_add, E_mul_left, E_sub, E_const, sub_self, mul_zero, add_zero, E_const]
  rfl

theorem Var_le_E_sq_sub_const {n : Nat} (P : ProbSpace n) (X : Fin n → Q) (c : Q) :
    Var P X ≤ E P (fun i => (X i - c) ^ 2) := by
  rw [Var_shift_identity P X c]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Exact resampling variance identity: 2 * Var(X) = E_{X, X'}[(X - X')^2]. -/
theorem two_mul_Var_eq_double_E_diff_sq {n : Nat} (P : ProbSpace n) (X : Fin n → Q) :
    2 * Var P X = E P (fun i => E P (fun j => (X i - X j) ^ 2)) := by
  have hexp : ∀ i j, (X i - X j) ^ 2 = (X i) ^ 2 - 2 * X i * X j + (X j) ^ 2 := fun i j => sub_sq _ _
  have hinner : ∀ i, E P (fun j => (X i - X j) ^ 2) =
      (X i) ^ 2 - 2 * X i * E P X + E P (fun j => (X j) ^ 2) := by
    intro i
    rw [E_congr P (hexp i), E_add, E_sub, E_const, E_mul_left]
  rw [E_congr P hinner, E_add, E_sub, E_const]
  have hmid : E P (fun i => 2 * X i * E P X) = 2 * (E P X) ^ 2 := by
    rw [E_mul_right, E_mul_left, mul_assoc, ← pow_two]
  rw [hmid, Var_eq_E_sq_sub_sq_E, mul_sub]
  let A := E P (fun i => (X i) ^ 2)
  let B := (E P X) ^ 2
  change 2 * A - 2 * B = A - 2 * B + A
  rw [two_eq_one_add_one, right_distrib (1 : Q) 1 A, one_mul,
      sub_eq_add_neg, sub_eq_add_neg, add_assoc A A,
      add_comm A (-((1 + 1) * B)), ← add_assoc]
  rw [add_comm (-((1 + 1) * B)) A]

/-- Cauchy-Schwarz for expectation: E[X * Y]^2 ≤ E[X^2] * E[Y^2]. -/
theorem cauchy_schwarz_E {n : Nat} (P : ProbSpace n) (X Y : Fin n → Q) :
    (E P (fun i => X i * Y i)) ^ 2 ≤ E P (fun i => (X i) ^ 2) * E P (fun i => (Y i) ^ 2) := by
  unfold E
  have h := finSum_weighted_cauchy_schwarz P.w X Y P.w_nonneg
  have hL : finSum (fun i => P.w i * X i * Y i) = finSum (fun i => P.w i * (X i * Y i)) := by
    apply finSum_congr; intro i; exact mul_assoc _ _ _
  rwa [hL] at h

/-- Jensen's inequality for squares: E[X]^2 ≤ E[X^2]. -/
theorem jensen_sq {n : Nat} (P : ProbSpace n) (X : Fin n → Q) :
    (E P X) ^ 2 ≤ E P (fun i => (X i) ^ 2) := by
  have h := Var_nonneg P X
  rw [Var_eq_E_sq_sub_sq_E] at h
  exact sub_nonneg.mp h

/-- Popoviciu's inequality: if a ≤ X ≤ b pointwise, then Var(X) ≤ (b - a)^2 / 4. -/
theorem popoviciu_ineq {n : Nat} (P : ProbSpace n) (X : Fin n → Q) {a b : Q}
    (hlo : ∀ i, a ≤ X i) (hhi : ∀ i, X i ≤ b) :
    Var P X ≤ (b - a) ^ 2 / 4 := by
  let m := (a + b) / 2
  have hle : Var P X ≤ E P (fun i => (X i - m) ^ 2) := Var_le_E_sq_sub_const P X m
  have hpt : ∀ i, (X i - m) ^ 2 ≤ (b - a) ^ 2 / 4 := by
    intro i
    have h4 : (4 : Q) = 2 ^ 2 := by
      rw [pow_two]; exact ofNat_mul 2 2
    rw [h4, ← div_pow]
    have hab : 0 ≤ (b - a) / 2 := div_nonneg (sub_nonneg.mpr (le_trans (hlo i) (hhi i))) (le_of_lt two_pos)
    rw [← abs_sq (X i - m), sq_le_sq_of_nonneg (abs_nonneg _) hab]
    rw [abs_le]
    have h1 : m - (b - a) / 2 = a := by
      change (a + b) / 2 - (b - a) / 2 = a
      rw [← sub_div]
      have hnum : a + b - (b - a) = 2 * a := by
        rw [sub_eq_add_neg, neg_sub, sub_eq_add_neg, add_assoc a b, ← add_assoc b a,
            add_comm b a, add_assoc a b, add_neg_cancel, add_zero,
            two_eq_one_add_one, right_distrib, one_mul]
      rw [hnum, mul_div_cancel_left₀ a two_ne_zero]
    have h2 : m + (b - a) / 2 = b := by
      change (a + b) / 2 + (b - a) / 2 = b
      rw [← add_div]
      have hnum : a + b + (b - a) = 2 * b := by
        rw [sub_eq_add_neg, add_comm a b, add_assoc b a, ← add_assoc a b,
            add_comm a b, add_assoc b a, add_neg_cancel, add_zero,
            two_eq_one_add_one, right_distrib, one_mul]
      rw [hnum, mul_div_cancel_left₀ b two_ne_zero]
    constructor
    · have hlo' : a - m ≤ X i - m := sub_le_sub_right (hlo i) m
      have ha : a - m = -((b - a) / 2) := by
        have := congrArg (fun z => z - m) h1
        rw [sub_eq_add_neg, sub_eq_add_neg, add_comm m, add_assoc, add_neg_cancel, add_zero] at this
        exact this.symm
      rwa [ha] at hlo'
    · have hhi' : X i - m ≤ b - m := sub_le_sub_right (hhi i) m
      have hb : b - m = (b - a) / 2 := by
        have := congrArg (fun z => z - m) h2
        rw [add_comm m, add_sub_cancel] at this
        exact this.symm
      rwa [hb] at hhi'
  refine le_trans hle ?_
  calc
    E P (fun i => (X i - m) ^ 2) ≤ E P (fun _ => (b - a) ^ 2 / 4) := E_mono P hpt
    _ = (b - a) ^ 2 / 4 := E_const P _

/-- Littlewood's L1-L2-L4 moment inequality (root-free over Q):
    E[X^2]^3 ≤ E[|X|]^2 * E[X^4]. -/
theorem holder_l1_l2_l4 {n : Nat} (P : ProbSpace n) (X : Fin n → Q) :
    (E P (fun i => (X i) ^ 2)) ^ 3 ≤
      (E P (fun i => Q.abs (X i))) ^ 2 * E P (fun i => (X i) ^ 4) := by
  let e1 := E P (fun i => Q.abs (X i))
  let e2 := E P (fun i => (X i) ^ 2)
  let e3 := E P (fun i => Q.abs (X i) * (X i) ^ 2)
  let e4 := E P (fun i => (X i) ^ 4)
  -- Step 1: weighted Cauchy-Schwarz with weight w_i = P.w i * |X i|, a_i = 1, b_i = |X i|
  -- gives e2^2 ≤ e1 * e3
  have step1 : e2 ^ 2 ≤ e1 * e3 := by
    have hw : ∀ i, 0 ≤ P.w i * Q.abs (X i) := fun i => mul_nonneg (P.w_nonneg i) (abs_nonneg _)
    have hcs := finSum_weighted_cauchy_schwarz
      (fun i => P.w i * Q.abs (X i)) (fun _ => (1 : Q)) (fun i => Q.abs (X i)) hw
    have hL : finSum (fun i => P.w i * Q.abs (X i) * 1 * Q.abs (X i)) = e2 := by
      unfold e2 E
      apply finSum_congr; intro i
      rw [mul_one, mul_assoc, ← pow_two, abs_sq]
    have hR1 : finSum (fun i => P.w i * Q.abs (X i) * (1 : Q) ^ 2) = e1 := by
      unfold e1 E
      apply finSum_congr; intro i
      rw [one_pow, mul_one]
    have hR2 : finSum (fun i => P.w i * Q.abs (X i) * (Q.abs (X i)) ^ 2) = e3 := by
      unfold e3 E
      apply finSum_congr; intro i
      rw [abs_sq, mul_assoc]
    rwa [hL, hR1, hR2] at hcs
  -- Step 2: Cauchy-Schwarz on |X| and X^2 gives e3^2 ≤ e2 * e4
  have step2 : e3 ^ 2 ≤ e2 * e4 := by
    have hcs := cauchy_schwarz_E P (fun i => Q.abs (X i)) (fun i => (X i) ^ 2)
    have hR1 : E P (fun i => (Q.abs (X i)) ^ 2) = e2 := E_congr P (fun i => abs_sq (X i))
    have hR2 : E P (fun i => ((X i) ^ 2) ^ 2) = e4 :=
      E_congr P (fun i => by rw [← pow_mul])
    rwa [hR1, hR2] at hcs
  -- Step 3: combine e2^4 ≤ e1^2 * e3^2 ≤ e1^2 * e2 * e4, then cancel e2
  have he2_nn : 0 ≤ e2 := E_nonneg P (fun i => sq_nonneg _)
  have he1_nn : 0 ≤ e1 := E_nonneg P (fun i => abs_nonneg _)
  have he4_nn : 0 ≤ e4 := E_nonneg P (fun i => by
    have : (X i) ^ 4 = ((X i) ^ 2) ^ 2 := by rw [← pow_mul]
    rw [this]; exact sq_nonneg _)
  change e2 ^ 3 ≤ e1 ^ 2 * e4
  rcases eq_or_lt_of_le he2_nn with he2_zero | he2_pos
  · rw [← he2_zero, zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) he4_nn
  · have h4 : e2 ^ 4 ≤ e1 ^ 2 * e2 * e4 := by
      have hsq : (e2 ^ 2) ^ 2 ≤ (e1 * e3) ^ 2 := pow_le_pow_left (sq_nonneg _) step1 2
      have h22 : (e2 ^ 2) ^ 2 = e2 ^ 4 := by rw [← pow_mul]
      rw [h22, mul_pow] at hsq
      refine le_trans hsq ?_
      have hmul := mul_le_mul_of_nonneg_left step2 (sq_nonneg e1)
      rwa [← mul_assoc] at hmul
    have h3 : e2 ^ 3 * e2 ≤ (e1 ^ 2 * e4) * e2 := by
      have hL : e2 ^ 3 * e2 = e2 ^ 4 := rfl
      have hR : (e1 ^ 2 * e4) * e2 = e1 ^ 2 * e2 * e4 := by
        rw [mul_assoc, mul_comm e4 e2, ← mul_assoc]
      rwa [hL, hR]
    exact le_of_mul_le_mul_right h3 he2_pos

/-! ### PILLAR 1: Universal Finite-Space Concentration Inequalities -/

/-- THEOREM 1a (Markov's Inequality — multiplicative form):
    for X ≥ 0 and t ≥ 0, t * Pr[X ≥ t] ≤ E[X]. -/
theorem markov_ineq_mul {n : Nat} (P : ProbSpace n) (X : Fin n → Q)
    (hX : ∀ i, 0 ≤ X i) {t : Q} (_ht : 0 ≤ t) :
    t * prob P (fun i => t ≤ X i) ≤ E P X := by
  rw [prob_eq_E_indicator, ← E_mul_left]
  apply E_mono
  intro i
  by_cases h : t ≤ X i
  · simp [h, mul_one]
  · simp [h, mul_zero, hX i]

/-- THEOREM 1a (Markov's Inequality):
    for X ≥ 0 and t > 0, Pr[X ≥ t] ≤ E[X] / t. -/
theorem markov_ineq {n : Nat} (P : ProbSpace n) (X : Fin n → Q)
    (hX : ∀ i, 0 ≤ X i) {t : Q} (ht : 0 < t) :
    prob P (fun i => t ≤ X i) ≤ E P X / t := by
  rw [le_div_iff₀ ht, mul_comm]
  exact markov_ineq_mul P X hX (le_of_lt ht)

/-- THEOREM 1b (Chebyshev's Inequality):
    for any X and t > 0, Pr[|X - E[X]| ≥ t] ≤ Var(X) / t^2. -/
theorem chebyshev_ineq {n : Nat} (P : ProbSpace n) (X : Fin n → Q)
    {t : Q} (ht : 0 < t) :
    prob P (fun i => t ≤ Q.abs (X i - E P X)) ≤ Var P X / t ^ 2 := by
  have heq : prob P (fun i => t ≤ Q.abs (X i - E P X)) =
      prob P (fun i => t ^ 2 ≤ (X i - E P X) ^ 2) := by
    unfold prob
    apply finSum_congr; intro i
    have hiff : t ≤ Q.abs (X i - E P X) ↔ t ^ 2 ≤ (X i - E P X) ^ 2 := by
      rw [← abs_sq (X i - E P X), sq_le_sq_of_nonneg (le_of_lt ht) (abs_nonneg _)]
    by_cases h : t ≤ Q.abs (X i - E P X)
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  rw [heq]
  exact markov_ineq P (fun i => (X i - E P X) ^ 2) (fun i => sq_nonneg _) (pow_pos ht 2)

/-- THEOREM 1c (Cantelli's Sharp One-Sided Inequality):
    for any X and t > 0, Pr[X - E[X] ≥ t] ≤ Var(X) / (Var(X) + t^2). -/
theorem cantelli_one_sided_ineq {n : Nat} (P : ProbSpace n) (X : Fin n → Q)
    {t : Q} (ht : 0 < t) :
    prob P (fun i => t ≤ X i - E P X) ≤ Var P X / (Var P X + t ^ 2) := by
  let Y : Fin n → Q := fun i => X i - E P X
  let v := Var P X
  have hv_nn : 0 ≤ v := Var_nonneg P X
  have ht2_pos : 0 < t ^ 2 := pow_pos ht 2
  have hden_pos : 0 < v + t ^ 2 := add_pos_of_nonneg_of_pos hv_nn ht2_pos
  have hEY : E P Y = 0 := by
    change E P (fun i => X i - E P X) = 0
    rw [E_sub, E_const, sub_self]
  have hEY2 : E P (fun i => (Y i) ^ 2) = v := rfl
  let u := v / t
  have hu_nn : 0 ≤ u := div_nonneg hv_nn (le_of_lt ht)
  have htu_pos : 0 < t + u := add_pos_of_pos_of_nonneg ht hu_nn
  -- Pointwise: (t + u)^2 * 1_{Y_i ≥ t} ≤ (Y_i + u)^2
  have hpt : ∀ i, (t + u) ^ 2 * (if t ≤ Y i then (1 : Q) else 0) ≤ (Y i + u) ^ 2 := by
    intro i
    by_cases h : t ≤ Y i
    · simp only [h, ite_true, mul_one]
      exact pow_le_pow_left (le_of_lt htu_pos) (add_le_add_right h u) 2
    · simp only [h, ite_false, mul_zero]
      exact sq_nonneg _
  have hexp : (t + u) ^ 2 * prob P (fun i => t ≤ Y i) ≤ v + u ^ 2 := by
    calc
      (t + u) ^ 2 * prob P (fun i => t ≤ Y i)
          = E P (fun i => (t + u) ^ 2 * (if t ≤ Y i then (1 : Q) else 0)) := by
              rw [prob_eq_E_indicator, E_mul_left]
      _ ≤ E P (fun i => (Y i + u) ^ 2) := E_mono P hpt
      _ = E P (fun i => (Y i) ^ 2 + 2 * Y i * u + u ^ 2) := E_congr P (fun i => add_sq _ _)
      _ = E P (fun i => (Y i) ^ 2) + 2 * E P Y * u + u ^ 2 := by
            rw [E_add, E_add, E_mul_right, E_mul_left, E_const]
      _ = v + u ^ 2 := by rw [hEY, hEY2, mul_zero, zero_mul, add_zero]
  -- Algebraic simplification: t + u = (v + t^2)/t, v + u^2 = v * (v + t^2) / t^2
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have htu_eq : t + u = (v + t ^ 2) / t := by
    change t + v / t = (v + t ^ 2) / t
    rw [add_div, pow_two, mul_div_cancel_right₀ t ht_ne, add_comm]
  have hvu_eq : v + u ^ 2 = v * (v + t ^ 2) / t ^ 2 := by
    change v + (v / t) ^ 2 = v * (v + t ^ 2) / t ^ 2
    rw [div_pow, left_distrib, add_div, mul_div_cancel_right₀ v (ne_of_gt ht2_pos),
        pow_two v, add_comm]
  rw [htu_eq, hvu_eq, div_pow] at hexp
  have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt ht2_pos)
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt ht2_pos),
      div_mul_cancel₀ _ (ne_of_gt ht2_pos)] at hmul
  rw [pow_two, mul_assoc] at hmul
  have hfinal : (v + t ^ 2) * prob P (fun i => t ≤ Y i) ≤ v := by
    have hmul' : (v + t ^ 2) * ((v + t ^ 2) * prob P (fun i => t ≤ Y i)) ≤ (v + t ^ 2) * v := by
      rwa [mul_comm v (v + t ^ 2)] at hmul
    exact le_of_mul_le_mul_left hmul' hden_pos
  rw [le_div_iff₀ hden_pos, mul_comm]
  exact hfinal

/-- Sharpness witness for Cantelli's inequality: for every v ≥ 0 and t > 0,
    there is an explicit 2-point ProbSpace achieving exact equality. -/
theorem cantelli_sharpness {v t : Q} (hv : 0 ≤ v) (ht : 0 < t) :
    ∃ (P : ProbSpace 2) (X : Fin 2 → Q),
      E P X = 0 ∧ Var P X = v ∧
      prob P (fun i => t ≤ X i - E P X) = v / (v + t ^ 2) := by
  have ht2_pos : 0 < t ^ 2 := pow_pos ht 2
  have hden_pos : 0 < v + t ^ 2 := add_pos_of_nonneg_of_pos hv ht2_pos
  have hden_ne : v + t ^ 2 ≠ 0 := ne_of_gt hden_pos
  have ht_ne : t ≠ 0 := ne_of_gt ht
  let p := v / (v + t ^ 2)
  let q := t ^ 2 / (v + t ^ 2)
  let P : ProbSpace 2 :=
    { w := fun i => if i.val = 0 then p else q
      w_nonneg := fun i => by
        by_cases h : i.val = 0
        · simp [h, p, div_nonneg hv (le_of_lt hden_pos)]
        · simp [h, q, div_nonneg (le_of_lt ht2_pos) (le_of_lt hden_pos)]
      w_sum := by
        rw [finSum_succ, finSum_succ, finSum_zero_len, add_zero]
        change p + q = 1
        dsimp [p, q]
        rw [← add_div, div_self hden_ne] }
  let X : Fin 2 → Q := fun i => if i.val = 0 then t else -(v / t)
  have hEX : E P X = 0 := by
    unfold E
    rw [finSum_succ, finSum_succ, finSum_zero_len, add_zero]
    change p * t + q * -(v / t) = 0
    dsimp [p, q]
    have hterm2 : t ^ 2 / (v + t ^ 2) * (v / t) = v * t / (v + t ^ 2) := by
      rw [div_mul_div_comm, mul_comm (v + t ^ 2) t, pow_two t, mul_assoc t t v,
          ← div_mul_div_comm t t (t * v) (v + t * t), div_self ht_ne, one_mul, mul_comm t v]
    rw [mul_neg, hterm2, div_mul_eq_mul_div, add_neg_cancel]
  have hVar : Var P X = v := by
    rw [Var_eq_E_sq_sub_sq_E, hEX, zero_pow (by decide), sub_zero]
    unfold E
    rw [finSum_succ, finSum_succ, finSum_zero_len, add_zero]
    change p * t ^ 2 + q * (-(v / t)) ^ 2 = v
    dsimp [p, q]
    have hterm2 : t ^ 2 / (v + t ^ 2) * (-(v / t)) ^ 2 = v ^ 2 / (v + t ^ 2) := by
      rw [sq_neg, div_pow, div_mul_div_comm, mul_comm (v + t ^ 2) (t ^ 2),
          ← div_mul_div_comm (t ^ 2) (t ^ 2) (v ^ 2) (v + t ^ 2),
          div_self (ne_of_gt ht2_pos), one_mul]
    rw [hterm2, div_mul_eq_mul_div, ← add_div, pow_two v,
        mul_comm v (t ^ 2), ← right_distrib (t ^ 2) v v, add_comm (t ^ 2) v,
        mul_div_cancel_left₀ v hden_ne]
  have hProb : prob P (fun i => t ≤ X i - E P X) = p := by
    unfold prob
    rw [finSum_succ, finSum_succ, finSum_zero_len, add_zero, hEX]
    have h0 : t ≤ X 0 - 0 := by
      change t ≤ t - 0
      rw [sub_zero]; exact le_refl t
    have h1 : ¬ (t ≤ X (Fin.succ 0) - 0) := by
      change ¬ (t ≤ -(v / t) - 0)
      rw [sub_zero]
      have hneg : -(v / t) ≤ 0 := neg_nonpos.mpr (div_nonneg hv (le_of_lt ht))
      exact (lt_of_le_of_lt hneg ht).2
    simp only [h0, h1, ite_true, ite_false, add_zero]
    rfl
  exact ⟨P, X, hEX, hVar, hProb⟩

/-- THEOREM 1d (Paley-Zygmund Inequality — multiplicative form, strict threshold):
    for X ≥ 0 and 0 ≤ θ ≤ 1, ((1 - θ) * E[X])^2 ≤ E[X^2] * Pr[X > θ * E[X]]. -/
theorem paley_zygmund_ineq_mul {n : Nat} (P : ProbSpace n) (X : Fin n → Q)
    (hX : ∀ i, 0 ≤ X i) {θ : Q} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((1 - θ) * E P X) ^ 2 ≤ E P (fun i => (X i) ^ 2) * prob P (fun i => θ * E P X < X i) := by
  let μ := E P X
  have hμ_nn : 0 ≤ μ := E_nonneg P hX
  let I : Fin n → Q := fun i => if θ * μ < X i then (1 : Q) else 0
  let J : Fin n → Q := fun i => if θ * μ < X i then (0 : Q) else 1
  have hsplit : E P X = E P (fun i => X i * I i) + E P (fun i => X i * J i) := by
    rw [← E_add]
    apply E_congr; intro i
    dsimp [I, J]
    by_cases h : θ * μ < X i
    · simp [h, mul_one, mul_zero, add_zero]
    · simp [h, mul_one, mul_zero, zero_add]
  have hsmall : E P (fun i => X i * J i) ≤ θ * μ := by
    calc
      E P (fun i => X i * J i) ≤ E P (fun _ => θ * μ) := by
        apply E_mono; intro i
        dsimp [J]
        by_cases h : θ * μ < X i
        · simp only [h, ite_true, mul_zero]
          exact mul_nonneg hθ0 hμ_nn
        · simp only [h, ite_false, mul_one]
          exact not_lt.mp h
      _ = θ * μ := E_const P _
  have hbig : (1 - θ) * μ ≤ E P (fun i => X i * I i) := by
    have h1 : μ - θ * μ ≤ E P (fun i => X i * I i) := by
      have h2 := add_le_add_left hsmall (E P (fun i => X i * I i))
      rw [← hsplit] at h2
      have h3 := sub_le_sub_right h2 (θ * μ)
      rwa [add_sub_cancel] at h3
    rwa [sub_mul, one_mul]
  have h1θ_nn : 0 ≤ (1 - θ) * μ := mul_nonneg (sub_nonneg.mpr hθ1) hμ_nn
  have hsq : ((1 - θ) * μ) ^ 2 ≤ (E P (fun i => X i * I i)) ^ 2 :=
    pow_le_pow_left h1θ_nn hbig 2
  have hcs := cauchy_schwarz_E P X I
  have hI2 : E P (fun i => (I i) ^ 2) = prob P (fun i => θ * μ < X i) := by
    rw [prob_eq_E_indicator]
    apply E_congr; intro i
    dsimp [I]
    by_cases h : θ * μ < X i
    · simp [h, one_pow]
    · simp only [h, ite_false]
      exact zero_pow (n := 2) (by decide)
  rw [hI2] at hcs
  exact le_trans hsq hcs

/-- THEOREM 1d (Paley-Zygmund Inequality — rational ratio form):
    for X ≥ 0, 0 ≤ θ ≤ 1, and E[X^2] > 0,
    (1 - θ)^2 * E[X]^2 / E[X^2] ≤ Pr[X > θ * E[X]]. -/
theorem paley_zygmund_ineq {n : Nat} (P : ProbSpace n) (X : Fin n → Q)
    (hX : ∀ i, 0 ≤ X i) {θ : Q} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hE2 : 0 < E P (fun i => (X i) ^ 2)) :
    (1 - θ) ^ 2 * (E P X) ^ 2 / E P (fun i => (X i) ^ 2) ≤
      prob P (fun i => θ * E P X < X i) := by
  rw [div_le_iff₀ hE2, ← mul_pow, mul_comm (prob P _) _]
  exact paley_zygmund_ineq_mul P X hX hθ0 hθ1

/-- Paley-Zygmund Inequality (non-strict threshold ≥ θ * E[X]). -/
theorem paley_zygmund_ineq_ge {n : Nat} (P : ProbSpace n) (X : Fin n → Q)
    (hX : ∀ i, 0 ≤ X i) {θ : Q} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hE2 : 0 < E P (fun i => (X i) ^ 2)) :
    (1 - θ) ^ 2 * (E P X) ^ 2 / E P (fun i => (X i) ^ 2) ≤
      prob P (fun i => θ * E P X ≤ X i) :=
  le_trans (paley_zygmund_ineq P X hX hθ0 hθ1 hE2)
    (prob_mono P (fun _ h => le_of_lt h))

/-- THEOREM 1e (Second-Moment Method):
    for X ≥ 0 with E[X^2] > 0, E[X]^2 / E[X^2] ≤ Pr[X > 0]. -/
theorem second_moment_pos_prob {n : Nat} (P : ProbSpace n) (X : Fin n → Q)
    (hX : ∀ i, 0 ≤ X i) (hE2 : 0 < E P (fun i => (X i) ^ 2)) :
    (E P X) ^ 2 / E P (fun i => (X i) ^ 2) ≤ prob P (fun i => 0 < X i) := by
  have h := paley_zygmund_ineq P X hX (le_refl 0) zero_le_one hE2
  rw [sub_zero, one_pow, one_mul] at h
  have heq : prob P (fun i => (0 : Q) * E P X < X i) = prob P (fun i => 0 < X i) := by
    unfold prob
    apply finSum_congr; intro i
    rw [zero_mul]
  rwa [heq] at h

/-- Second-Moment Method for general signed X: E[|X|]^2 / E[X^2] ≤ Pr[X ≠ 0]. -/
theorem second_moment_ne_zero_prob {n : Nat} (P : ProbSpace n) (X : Fin n → Q)
    (hE2 : 0 < E P (fun i => (X i) ^ 2)) :
    (E P (fun i => Q.abs (X i))) ^ 2 / E P (fun i => (X i) ^ 2) ≤
      prob P (fun i => X i ≠ 0) := by
  have hE2' : 0 < E P (fun i => (Q.abs (X i)) ^ 2) := by
    rwa [E_congr P (fun i => abs_sq (X i))]
  have h := second_moment_pos_prob P (fun i => Q.abs (X i)) (fun i => abs_nonneg _) hE2'
  rw [E_congr P (fun i => abs_sq (X i))] at h
  refine le_trans h (prob_mono P (fun i hpos hzero => ?_))
  rw [hzero, abs_zero] at hpos
  exact lt_irrefl 0 hpos

end ProbSpace
end DiscreteProb
