/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  DiscreteProb/EfronStein.lean
  Pillar 3: Universal Exact Discrete Efron-Stein Variance Inequality over choice-free Q.
  Holds for ALL finite product probability spaces Ω_1 × ... × Ω_n of arbitrary dimensions
  and arbitrary distributions, plus resampling form, sharp bounded-differences bound,
  and Hypercube Poincare inequality.
-/
import DiscreteProb.Concentration

namespace DiscreteProb
open Q ProbSpace

/-- A single finite factor space (Ω_i, P_i) with cardinality card and distribution dist. -/
structure Factor where
  card : Nat
  dist : ProbSpace card

/-- Dependent product sample space Ω_1 × ... × Ω_n. -/
def ProdPoint : List Factor → Type
  | [] => Unit
  | F :: rest => Fin F.card × ProdPoint rest

/-- Product expectation E_{X_1,...,X_n}[f(X)] by iterated expectation. -/
def prodE : (Ps : List Factor) → (ProdPoint Ps → Q) → Q
  | [], f => f ()
  | F :: rest, f => E F.dist (fun a => prodE rest (fun y => f (a, y)))

/-- Product variance Var(f) = E[(f(X) - E[f(X)])^2]. -/
def prodVar (Ps : List Factor) (f : ProdPoint Ps → Q) : Q :=
  prodE Ps (fun x => (f x - prodE Ps f) ^ 2)

/-- Conditional variance Var_i(f)(x) holding all coordinates except i fixed. -/
def coordCondVar : (Ps : List Factor) → Fin Ps.length → (ProdPoint Ps → Q) → ProdPoint Ps → Q
  | [], i, _, _ => Fin.elim0 i
  | F :: rest, i, f, (a, y) =>
      Fin.cases
        (Var F.dist (fun a' => f (a', y)))
        (fun j => coordCondVar rest j (fun y' => f (a, y')) y)
        i

/-- Resampled squared difference E_{X_i'}[(f(X) - f(X^{(i)}))^2] at coordinate i. -/
def coordResampledSqDiff : (Ps : List Factor) → Fin Ps.length → (ProdPoint Ps → Q) → ProdPoint Ps → Q
  | [], i, _, _ => Fin.elim0 i
  | F :: rest, i, f, (a, y) =>
      Fin.cases
        (E F.dist (fun a' => (f (a, y) - f (a', y)) ^ 2))
        (fun j => coordResampledSqDiff rest j (fun y' => f (a, y')) y)
        i

/-! ### Basic Properties of Product Expectation and Fubini's Theorem -/

theorem prodE_nil (f : ProdPoint [] → Q) : prodE [] f = f () := rfl

theorem prodE_cons (F : Factor) (rest : List Factor) (f : ProdPoint (F :: rest) → Q) :
    prodE (F :: rest) f = E F.dist (fun a => prodE rest (fun y => f (a, y))) := rfl

theorem prodE_congr : (Ps : List Factor) → {f g : ProdPoint Ps → Q} → (∀ x, f x = g x) →
    prodE Ps f = prodE Ps g
  | [], _, _, h => h ()
  | F :: rest, _, _, h => by
      rw [prodE_cons, prodE_cons]
      apply E_congr; intro a
      exact prodE_congr rest (fun y => h (a, y))

theorem prodE_const : (Ps : List Factor) → (c : Q) → prodE Ps (fun _ => c) = c
  | [], _ => rfl
  | F :: rest, c => by
      rw [prodE_cons]
      have h : ∀ _a : Fin F.card, prodE rest (fun _ => c) = c := fun _ => prodE_const rest c
      rw [E_congr F.dist h, E_const]

theorem prodE_add : (Ps : List Factor) → (f g : ProdPoint Ps → Q) →
    prodE Ps (fun x => f x + g x) = prodE Ps f + prodE Ps g
  | [], _, _ => rfl
  | F :: rest, f, g => by
      rw [prodE_cons, prodE_cons, prodE_cons, ← E_add]
      apply E_congr; intro a
      exact prodE_add rest (fun y => f (a, y)) (fun y => g (a, y))

theorem prodE_neg : (Ps : List Factor) → (f : ProdPoint Ps → Q) →
    prodE Ps (fun x => -f x) = -prodE Ps f
  | [], _ => rfl
  | F :: rest, f => by
      rw [prodE_cons, prodE_cons, ← E_neg]
      apply E_congr; intro a
      exact prodE_neg rest (fun y => f (a, y))

theorem prodE_sub (Ps : List Factor) (f g : ProdPoint Ps → Q) :
    prodE Ps (fun x => f x - g x) = prodE Ps f - prodE Ps g := by
  simp only [sub_eq_add_neg, prodE_add, prodE_neg]

theorem prodE_mul_left : (Ps : List Factor) → (c : Q) → (f : ProdPoint Ps → Q) →
    prodE Ps (fun x => c * f x) = c * prodE Ps f
  | [], _, _ => rfl
  | F :: rest, c, f => by
      rw [prodE_cons, prodE_cons, ← E_mul_left]
      apply E_congr; intro a
      exact prodE_mul_left rest c (fun y => f (a, y))

theorem prodE_nonneg : (Ps : List Factor) → {f : ProdPoint Ps → Q} → (∀ x, 0 ≤ f x) →
    0 ≤ prodE Ps f
  | [], _, h => h ()
  | F :: rest, _, h => by
      rw [prodE_cons]
      apply E_nonneg; intro a
      exact prodE_nonneg rest (fun y => h (a, y))

theorem prodE_mono : (Ps : List Factor) → {f g : ProdPoint Ps → Q} → (∀ x, f x ≤ g x) →
    prodE Ps f ≤ prodE Ps g
  | [], _, _, h => h ()
  | F :: rest, _, _, h => by
      rw [prodE_cons, prodE_cons]
      apply E_mono; intro a
      exact prodE_mono rest (fun y => h (a, y))

/-- Fubini's Theorem between a single factor expectation E P and product expectation prodE Ps. -/
theorem E_prodE_comm {d : Nat} (P : ProbSpace d) :
    (Ps : List Factor) → (g : Fin d → ProdPoint Ps → Q) →
      E P (fun a => prodE Ps (fun y => g a y)) = prodE Ps (fun y => E P (fun a => g a y))
  | [], _ => rfl
  | F :: rest, g => by
      rw [prodE_cons]
      have h1 : E P (fun a => prodE (F :: rest) (fun y => g a y)) =
          E F.dist (fun b => E P (fun a => prodE rest (fun y => g a (b, y)))) := by
        unfold E
        change finSum (fun a => P.w a * finSum (fun b => F.dist.w b * prodE rest (fun y => g a (b, y)))) =
               finSum (fun b => F.dist.w b * finSum (fun a => P.w a * prodE rest (fun y => g a (b, y))))
        have hstep : finSum (fun a => P.w a * finSum (fun b => F.dist.w b * prodE rest (fun y => g a (b, y)))) =
            finSum (fun a => finSum (fun b => P.w a * (F.dist.w b * prodE rest (fun y => g a (b, y))))) := by
          apply finSum_congr; intro a; rw [finSum_mul_left]
        rw [hstep, finSum_comm]
        apply finSum_congr; intro b
        rw [← finSum_mul_left]
        apply finSum_congr; intro a
        rw [← mul_assoc, mul_comm (P.w a) (F.dist.w b), mul_assoc]
      rw [h1]
      apply E_congr; intro b
      exact E_prodE_comm P rest (fun a y => g a (b, y))

/-- Product Jensen's inequality for squares: (prodE Ps f)^2 ≤ prodE Ps (f^2). -/
theorem prodE_jensen_sq (Ps : List Factor) (f : ProdPoint Ps → Q) :
    (prodE Ps f) ^ 2 ≤ prodE Ps (fun x => (f x) ^ 2) := by
  have hnn : 0 ≤ prodVar Ps f := prodE_nonneg Ps (fun x => sq_nonneg _)
  let μ := prodE Ps f
  have hexp : prodVar Ps f = prodE Ps (fun x => (f x) ^ 2) - μ ^ 2 := by
    unfold prodVar
    have hpt : ∀ x, (f x - μ) ^ 2 = (f x) ^ 2 - 2 * μ * f x + μ ^ 2 := by
      intro x
      rw [sub_sq, mul_assoc (2 : Q) (f x) μ, mul_comm (f x) μ, ← mul_assoc]
    rw [prodE_congr Ps hpt, prodE_add, prodE_sub, prodE_mul_left, prodE_const]
    change prodE Ps (fun x => (f x) ^ 2) - 2 * μ * μ + μ ^ 2 =
           prodE Ps (fun x => (f x) ^ 2) - μ ^ 2
    rw [mul_assoc 2 μ μ, ← pow_two μ, two_eq_one_add_one, right_distrib, one_mul,
        sub_eq_add_neg, neg_add, add_assoc, add_assoc, neg_add_cancel, add_zero, ← sub_eq_add_neg]
  rw [hexp] at hnn
  exact sub_nonneg.mp hnn

/-! ### Core Lemmas: Law of Total Variance & Convexity of Variance -/

/-- Exact Law of Total Variance on F :: rest:
    Var_{A,Y}(f(A,Y)) = E_A[Var_Y(f(A,Y))] + Var_A(E_Y[f(A,Y)]). -/
theorem law_of_total_variance (F : Factor) (rest : List Factor) (f : ProdPoint (F :: rest) → Q) :
    prodVar (F :: rest) f =
      E F.dist (fun a => prodVar rest (fun y => f (a, y))) +
      Var F.dist (fun a => prodE rest (fun y => f (a, y))) := by
  let g : Fin F.card → Q := fun a => prodE rest (fun y => f (a, y))
  let μ : Q := E F.dist g
  have hmean : prodE (F :: rest) f = μ := rfl
  unfold prodVar
  rw [hmean, prodE_cons]
  have hinner : ∀ a : Fin F.card,
      prodE rest (fun y => (f (a, y) - μ) ^ 2) =
      prodVar rest (fun y => f (a, y)) + (g a - μ) ^ 2 := by
    intro a
    have hpt : ∀ y, (f (a, y) - μ) ^ 2 =
        (f (a, y) - g a) ^ 2 + 2 * (g a - μ) * (f (a, y) - g a) + (g a - μ) ^ 2 := by
      intro y
      have hsplit : f (a, y) - μ = (f (a, y) - g a) + (g a - μ) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc (f (a, y)),
            ← add_assoc (-g a) (g a), neg_add_cancel, zero_add]
      rw [hsplit, add_sq, mul_assoc (2 : Q) (f (a, y) - g a) (g a - μ),
          mul_comm (f (a, y) - g a) (g a - μ), ← mul_assoc]
    rw [prodE_congr rest hpt, prodE_add, prodE_add, prodE_mul_left, prodE_sub, prodE_const]
    have hzero : prodE rest (fun y => f (a, y)) - g a = 0 := sub_self (g a)
    rw [hzero, mul_zero, add_zero, prodE_const]
    rfl
  rw [E_congr F.dist hinner, E_add]
  rfl

/-- Convexity / Sub-additivity of Variance (Jensen for Variance):
    Var_A(E_Y[f(A,Y)]) ≤ E_Y[Var_A(f(A,Y))]. -/
theorem Var_prodE_le_prodE_Var (F : Factor) (rest : List Factor) (f : ProdPoint (F :: rest) → Q) :
    Var F.dist (fun a => prodE rest (fun y => f (a, y))) ≤
      prodE rest (fun y => Var F.dist (fun a => f (a, y))) := by
  -- Multiply both sides by 2 and use 2 * Var(Z) = E_{Z,Z'}[(Z - Z')^2]
  apply le_of_mul_le_mul_left _ two_pos
  rw [two_mul_Var_eq_double_E_diff_sq F.dist (fun a => prodE rest (fun y => f (a, y)))]
  have hRHS : 2 * prodE rest (fun y => Var F.dist (fun a => f (a, y))) =
      E F.dist (fun a => E F.dist (fun a' => prodE rest (fun y => (f (a, y) - f (a', y)) ^ 2))) := by
    rw [← prodE_mul_left]
    rw [prodE_congr rest (fun y => two_mul_Var_eq_double_E_diff_sq F.dist (fun a => f (a, y)))]
    rw [← E_prodE_comm F.dist rest (fun a y => E F.dist (fun a' => (f (a, y) - f (a', y)) ^ 2))]
    apply E_congr; intro a
    rw [← E_prodE_comm F.dist rest (fun a' y => (f (a, y) - f (a', y)) ^ 2)]
  rw [hRHS]
  apply E_mono; intro a
  apply E_mono; intro a'
  rw [← prodE_sub]
  exact prodE_jensen_sq rest (fun y => f (a, y) - f (a', y))

/-! ### PILLAR 3 MAIN THEOREMS: Universal Exact Discrete Efron-Stein Inequality -/

/-- THEOREM 3a (Universal Exact Discrete Efron-Stein Variance Inequality):
    For ALL finite product probability spaces Ps = (Ω_1, P_1) × ... × (Ω_n, P_n)
    and ALL functions f : Ω_1 × ... × Ω_n → Q,
    Var(f) ≤ ∑_{i=0}^{n-1} E[ Var_i(f) ]. -/
theorem efron_stein_all_n :
    (Ps : List Factor) → (f : ProdPoint Ps → Q) →
      prodVar Ps f ≤ finSum (fun i : Fin Ps.length => prodE Ps (coordCondVar Ps i f))
  | [], f => by
      unfold prodVar
      rw [prodE_nil, prodE_nil, sub_self, zero_pow (n := 2) (by decide), finSum_zero_len]
      exact le_refl 0
  | F :: rest, f => by
      rw [law_of_total_variance F rest f]
      change E F.dist (fun a => prodVar rest (fun y => f (a, y))) +
             Var F.dist (fun a => prodE rest (fun y => f (a, y))) ≤
             finSum (fun i : Fin (rest.length + 1) => prodE (F :: rest) (coordCondVar (F :: rest) i f))
      rw [finSum_succ]
      -- First term on RHS (i = 0) equals E_Y[Var_A(f(A,Y))]
      have h0 : prodE (F :: rest) (coordCondVar (F :: rest) 0 f) =
          prodE rest (fun y => Var F.dist (fun a => f (a, y))) := by
        rw [prodE_cons]
        have hconst : ∀ a : Fin F.card,
            prodE rest (fun y => coordCondVar (F :: rest) 0 f (a, y)) =
            prodE rest (fun y => Var F.dist (fun a' => f (a', y))) := by
          intro a; rfl
        rw [E_congr F.dist hconst, E_const]
      -- Tail sum on RHS equals E_A[ ∑_j E_Y[Var_j(f(A,Y))] ]
      have htail : finSum (fun j : Fin rest.length => prodE (F :: rest) (coordCondVar (F :: rest) j.succ f)) =
          E F.dist (fun a => finSum (fun j : Fin rest.length => prodE rest (coordCondVar rest j (fun y => f (a, y))))) := by
        have hstep : ∀ j : Fin rest.length,
            prodE (F :: rest) (coordCondVar (F :: rest) j.succ f) =
            E F.dist (fun a => prodE rest (coordCondVar rest j (fun y => f (a, y)))) := fun _ => rfl
        rw [finSum_congr hstep]
        -- Commute finSum over j with E F.dist over a
        unfold E
        rw [finSum_comm]
        apply finSum_congr; intro a
        rw [finSum_mul_left]
      rw [h0, htail, add_comm]
      apply add_le_add
      · exact Var_prodE_le_prodE_Var F rest f
      · apply E_mono; intro a
        exact efron_stein_all_n rest (fun y => f (a, y))

/-- Exact coordinate-wise resampling identity:
    E[Var_i(f)] = (1 / 2) * E_{X, X^{(i)}}[(f(X) - f(X^{(i)}))^2]. -/
theorem efron_stein_coord_resampling_eq :
    (Ps : List Factor) → (i : Fin Ps.length) → (f : ProdPoint Ps → Q) →
      prodE Ps (coordCondVar Ps i f) =
        ((1 : Q) / 2) * prodE Ps (coordResampledSqDiff Ps i f)
  | [], i, _ => Fin.elim0 i
  | F :: rest, i, f => by
      refine Fin.cases ?_ ?_ i
      · -- Coordinate 0
        have hL : prodE (F :: rest) (coordCondVar (F :: rest) 0 f) =
            prodE rest (fun y => Var F.dist (fun a => f (a, y))) := by
          rw [prodE_cons]
          have hconst : ∀ a : Fin F.card,
              prodE rest (fun y => coordCondVar (F :: rest) 0 f (a, y)) =
              prodE rest (fun y => Var F.dist (fun a' => f (a', y))) := fun _ => rfl
          rw [E_congr F.dist hconst, E_const]
        have hR : prodE (F :: rest) (coordResampledSqDiff (F :: rest) 0 f) =
            prodE rest (fun y => E F.dist (fun a => E F.dist (fun a' => (f (a, y) - f (a', y)) ^ 2))) := by
          rw [prodE_cons]
          exact E_prodE_comm F.dist rest (fun a y => E F.dist (fun a' => (f (a, y) - f (a', y)) ^ 2))
        rw [hL, hR, ← prodE_mul_left]
        apply prodE_congr; intro y
        rw [← two_mul_Var_eq_double_E_diff_sq F.dist (fun a => f (a, y))]
        rw [div_mul_eq_mul_div, one_mul, mul_div_cancel_left₀ _ two_ne_zero]
      · -- Coordinate j.succ
        intro j
        change E F.dist (fun a => prodE rest (coordCondVar rest j (fun y => f (a, y)))) =
               ((1 : Q) / 2) * E F.dist (fun a => prodE rest (coordResampledSqDiff rest j (fun y => f (a, y))))
        rw [← E_mul_left]
        apply E_congr; intro a
        exact efron_stein_coord_resampling_eq rest j (fun y => f (a, y))

/-- THEOREM 3b (Resampling Form of Efron-Stein Inequality):
    Var(f) ≤ (1 / 2) * ∑_{i=0}^{n-1} E[(f(X) - f(X^{(i)}))^2]. -/
theorem efron_stein_resampling (Ps : List Factor) (f : ProdPoint Ps → Q) :
    prodVar Ps f ≤
      ((1 : Q) / 2) * finSum (fun i : Fin Ps.length => prodE Ps (coordResampledSqDiff Ps i f)) := by
  refine le_trans (efron_stein_all_n Ps f) ?_
  rw [← finSum_mul_left]
  apply finSum_le_finSum; intro i
  rw [efron_stein_coord_resampling_eq Ps i f]
  exact le_refl _

/-- Coordinate-i bounded-difference predicate on ProdPoint Ps. -/
def CoordBoundedDiff : (Ps : List Factor) → Fin Ps.length → (ProdPoint Ps → Q) → Q → Prop
  | [], i, _, _ => Fin.elim0 i
  | F :: rest, i, f, c =>
      Fin.cases
        (∀ (y : ProdPoint rest) (a a' : Fin F.card), Q.abs (f (a, y) - f (a', y)) ≤ c)
        (fun j => ∀ (a : Fin F.card), CoordBoundedDiff rest j (fun y => f (a, y)) c)
        i

theorem coordResampledSqDiff_le_sq :
    (Ps : List Factor) → (i : Fin Ps.length) → (f : ProdPoint Ps → Q) → (c : Q) →
      CoordBoundedDiff Ps i f c →
      ∀ x : ProdPoint Ps, coordResampledSqDiff Ps i f x ≤ c ^ 2
  | [], i, _, _, _, _ => Fin.elim0 i
  | F :: rest, i, f, c, hbd, (a, y) => by
      refine Fin.cases ?_ ?_ i hbd
      · intro h0
        change E F.dist (fun a' => (f (a, y) - f (a', y)) ^ 2) ≤ c ^ 2
        calc
          E F.dist (fun a' => (f (a, y) - f (a', y)) ^ 2)
              ≤ E F.dist (fun _ => c ^ 2) := by
                  apply E_mono; intro a'
                  rw [← abs_sq (f (a, y) - f (a', y))]
                  exact pow_le_pow_left (abs_nonneg _) (h0 y a a') 2
          _ = c ^ 2 := E_const F.dist _
      · intro j hj
        exact coordResampledSqDiff_le_sq rest j (fun y' => f (a, y')) c (hj a) y

/-- THEOREM 3c (Bounded-Differences Variance Bound from Efron-Stein):
    if |f(x) - f(x')| ≤ c_i whenever x, x' differ only in coordinate i,
    then Var(f) ≤ (1 / 2) * ∑_i c_i^2. -/
theorem efron_stein_bounded_diff (Ps : List Factor) (f : ProdPoint Ps → Q)
    (c : Fin Ps.length → Q) (hbd : ∀ i, CoordBoundedDiff Ps i f (c i)) :
    prodVar Ps f ≤ ((1 : Q) / 2) * finSum (fun i => (c i) ^ 2) := by
  refine le_trans (efron_stein_resampling Ps f) ?_
  apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (le_of_lt two_pos))
  apply finSum_le_finSum; intro i
  calc
    prodE Ps (coordResampledSqDiff Ps i f)
        ≤ prodE Ps (fun _ => (c i) ^ 2) :=
            prodE_mono Ps (coordResampledSqDiff_le_sq Ps i f (c i) (hbd i))
    _ = (c i) ^ 2 := prodE_const Ps _

/-- Uniform Bernoulli factor (Fin 2 with weights 1/2, 1/2). -/
def bernoulliHalf : Factor where
  card := 2
  dist :=
    { w := fun _ => (1 : Q) / 2
      w_nonneg := fun _ => div_nonneg zero_le_one (le_of_lt two_pos)
      w_sum := by
        rw [finSum_succ, finSum_succ, finSum_zero_len, add_zero, ← add_div,
            ← two_eq_one_add_one, div_self two_ne_zero] }

/-- Variance of any function on a uniform Bernoulli(1/2) bit equals (g 0 - g 1)^2 / 4. -/
theorem Var_bernoulliHalf (g : Fin 2 → Q) :
    Var bernoulliHalf.dist g = (g 0 - g (Fin.succ 0)) ^ 2 / 4 := by
  have h2v := two_mul_Var_eq_double_E_diff_sq bernoulliHalf.dist g
  have hdouble :
      E bernoulliHalf.dist (fun i => E bernoulliHalf.dist (fun j => (g i - g j) ^ 2)) =
      (g 0 - g (Fin.succ 0)) ^ 2 / 2 := by
    have hE2 : ∀ h : Fin bernoulliHalf.card → Q,
        E bernoulliHalf.dist h = (1 / 2) * h (0 : Fin 2) + (1 / 2) * h (Fin.succ (0 : Fin 1)) := by
      intro h
      unfold E bernoulliHalf
      dsimp only
      rw [finSum_succ, finSum_succ, finSum_zero_len, add_zero]
    rw [hE2 (fun i => E bernoulliHalf.dist (fun j => (g i - g j) ^ 2)), hE2, hE2]
    rw [sub_self, sub_self, zero_pow (n := 2) (by decide), mul_zero, zero_add, add_zero]
    have hsym : (g (Fin.succ 0) - g 0) ^ 2 = (g 0 - g (Fin.succ 0)) ^ 2 := by
      rw [← neg_sub (g 0) (g (Fin.succ 0)), sq_neg]
    rw [hsym]
    let d := (g 0 - g (Fin.succ 0)) ^ 2
    change (1 / 2) * ((1 / 2) * d) + (1 / 2) * ((1 / 2) * d) = d / 2
    have hhalf : (1 : Q) / 2 + 1 / 2 = 1 := by
      rw [← add_div, ← two_eq_one_add_one, div_self two_ne_zero]
    rw [← right_distrib, hhalf, one_mul, div_mul_eq_mul_div, one_mul]
  rw [hdouble] at h2v
  have h4 : (4 : Q) = 2 * 2 := ofNat_mul 2 2
  calc
    Var bernoulliHalf.dist g = (2 * Var bernoulliHalf.dist g) / 2 :=
      (mul_div_cancel_left₀ _ two_ne_zero).symm
    _ = ((g 0 - g (Fin.succ 0)) ^ 2 / 2) / 2 := by rw [h2v]
    _ = (g 0 - g (Fin.succ 0)) ^ 2 / 4 := by rw [div_div, ← h4]

/-- n-dimensional uniform Boolean hypercube factor list. -/
def hypercubeFactors : Nat → List Factor
  | 0 => []
  | n + 1 => bernoulliHalf :: hypercubeFactors n

theorem hypercubeFactors_length (n : Nat) : (hypercubeFactors n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [hypercubeFactors, ih]

/-- Coordinate bit-flip squared gradient (f(x) - f(x^{⊕ i}))^2 on the n-cube. -/
def hypercubeSqGrad : (n : Nat) → Fin n → (ProdPoint (hypercubeFactors n) → Q) →
    ProdPoint (hypercubeFactors n) → Q
  | 0, i, _, _ => Fin.elim0 i
  | n + 1, i, f, (a, y) =>
      Fin.cases
        ((f ((0 : Fin 2), y) - f (Fin.succ (0 : Fin 1), y)) ^ 2)
        (fun j => hypercubeSqGrad n j (fun y' => f (a, y')) y)
        i

theorem coordCondVar_hypercube (n : Nat) (i : Fin (hypercubeFactors n).length)
    (f : ProdPoint (hypercubeFactors n) → Q) (x : ProdPoint (hypercubeFactors n)) :
    coordCondVar (hypercubeFactors n) i f x =
      hypercubeSqGrad n (Fin.cast (hypercubeFactors_length n) i) f x / 4 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      rcases x with ⟨a, y⟩
      refine Fin.cases ?_ ?_ i
      · change Var bernoulliHalf.dist (fun a' => f (a', y)) =
               (f ((0 : Fin 2), y) - f (Fin.succ (0 : Fin 1), y)) ^ 2 / 4
        exact Var_bernoulliHalf (fun a' => f (a', y))
      · intro j
        exact ih j (fun y' => f (a, y')) y

/-- THEOREM 3d (Discrete Hypercube Poincare Inequality as corollary of Efron-Stein):
    For ALL n : Nat and ALL f : {0,1}^n → Q,
    Var(f) ≤ (1 / 4) * ∑_{i=0}^{n-1} E[(f(X) - f(X^{⊕ i}))^2]. -/
theorem hypercube_poincare (n : Nat) (f : ProdPoint (hypercubeFactors n) → Q) :
    prodVar (hypercubeFactors n) f ≤
      ((1 : Q) / 4) * finSum (fun i : Fin n =>
        prodE (hypercubeFactors n) (hypercubeSqGrad n i f)) := by
  have hes := efron_stein_all_n (hypercubeFactors n) f
  refine le_trans hes ?_
  have hlen : (hypercubeFactors n).length = n := hypercubeFactors_length n
  rw [← finSum_cast hlen (fun i : Fin n => prodE (hypercubeFactors n) (hypercubeSqGrad n i f))]
  rw [← finSum_mul_left]
  apply finSum_le_finSum; intro i
  rw [prodE_congr (hypercubeFactors n) (coordCondVar_hypercube n i f)]
  have hdiv : prodE (hypercubeFactors n) (fun x => hypercubeSqGrad n (Fin.cast hlen i) f x / 4) =
      ((1 : Q) / 4) * prodE (hypercubeFactors n) (hypercubeSqGrad n (Fin.cast hlen i) f) := by
    rw [← prodE_mul_left]
    apply prodE_congr; intro x
    rw [div_mul_eq_mul_div, one_mul]
  rw [hdiv]
  exact le_refl _

end DiscreteProb
