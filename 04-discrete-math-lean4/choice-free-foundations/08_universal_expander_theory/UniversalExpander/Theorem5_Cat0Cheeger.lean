-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import UniversalExpander.Rat
import UniversalExpander.Graph
import UniversalExpander.Theorem1_Mixing
import UniversalExpander.Theorem2_Cheeger

/-!
# Theorem 5: Nonlinear `CAT(0)` Cheeger–Poincaré Isoperimetric Bound & Strict Reverse Separation

100% choice-free `Init`-only Lean 4 formalization over exact rationals `Q` (ZERO real numbers,
ZERO floats, ZERO `Classical.choice`, ZERO Mathlib).

Main results:
1. `Cat0Space`: Choice-free Berg–Nikolaev (2008) 4-point `CAT(0)` axiomatization over `Q`
   using squared distances `d2 : X → X → Q` and exact rational quadratic forms (ZERO square roots).
2. `instCat0SpaceQ`: The rational line `Q` (`d2 x y = (x - y)²`) is a `Cat0Space`.
3. `cat0_poincare_cheeger_sharp` & `cat0_poincare_cheeger_bound`:
   For EVERY `d`-regular graph `G` with `HasCat0Poincare G γ` and EVERY cut `S` (`2|S| ≤ n`):
   `d · |S|(n - |S|) ≤ γ · n · e(S, S^c)` and `d · |S| ≤ 2 · γ · e(S, S^c)`
   (equivalently `h(G) ≥ d / (2 γ_CAT(0)(G))`).
4. `cheeger_implies_linear_poincare` & `spectral_gap_implies_linear_poincare`:
   Constructive converse for the LINEAR `ℓ₂` Poincaré constant (via Theorem 2B sweep-cut!):
   `h(G) ≥ h > 0 ⟹ γ_ℓ₂(G) ≤ 2 d² / h²` and `λ₂ < d ⟹ γ_ℓ₂(G) ≤ d / (d - λ₂)`.
5. `gromov_flag_cone_lower_bound`:
   Unconditional Gromov all-right flag cone (`d2 ∈ {0, 2, 4}`) proving `γ_CAT(0)(G) ≥ (2n - d - 2)/n`
   for ALL `d`-regular graphs `G`.
6. `girth6_cone_cat0_lower_bound`:
   Unconditional exact integer cone (`d2 ∈ {0, 1, 3, 4}`) for ALL `d`-regular graphs of girth `≥ 6`,
   proving `γ_CAT(0)(G) ≥ (4n - d² - 2d - 4) / n` (exact match to `PG(2,8)` `481/146` and LPS `X^{5,7}` `323/84`).
7. `cat0_ramanujan_strict_separation`:
   Unconditional strict separation showing that for EVERY `d`-regular graph of girth `≥ 6` with
   `λ₂ ≤ d/2` and `n ≥ d² + 2d + 4`, simultaneously `γ_ℓ₂(G) ≤ 2` and `h(G) ≥ d/4`, YET
   `γ_CAT(0)(G) ≥ 3` (hence `¬ HasCat0Poincare G 2` and `γ_CAT(0) > γ_ℓ₂` strictly!).
8. `cat0_ball_exclusion_lower_bound`:
   Universal Moore-bound lower bound `C · (n - mooreBound d t) ≤ γ_CAT(0)(G) · n` for ANY 1-Lipschitz
   `CAT(0)` embedding separating vertices at distance `> t`, establishing the asymptotic
   `Ω(g²) = Ω((log n)²)` divergence of `γ_CAT(0)(G)` on high-girth Ramanujan expanders while
   `h(G) = Θ(d)` and `γ_ℓ₂(G) = O(1)` remain bounded.
-/

namespace UniversalExpander

/-! ### Helper: Constructive Positive Rational Reciprocal & Discriminant Positivity -/

/-- Constructive reciprocal of a strictly positive rational `x > 0`. -/
def invPos (x : Q) (hx : (0 : Q) <q x) : Q :=
  ⟨x.denI, x.num.toNat, by
    rw [Q.pos_iff] at hx
    omega⟩

theorem invPos_pos {x : Q} (hx : (0 : Q) <q x) : (0 : Q) <q invPos x hx := by
  rw [Q.pos_iff]; exact x.denI_pos

theorem mul_invPos {x : Q} (hx : (0 : Q) <q x) : x * invPos x hx ≈ 1 := by
  have hnum : (0 : Int) < x.num := (Q.pos_iff x).1 hx
  have hcast : ((x.num.toNat : Nat) : Int) = x.num := by omega
  unfold Q.eq invPos
  simp only [Q.mul_num, Q.mul_denI, Q.one_num, Q.one_denI, Int.mul_one, Int.one_mul]
  change x.num * x.denI = x.denI * ((x.num.toNat : Nat) : Int)
  rw [hcast, Int.mul_comm]

theorem invPos_mul {x : Q} (hx : (0 : Q) <q x) : invPos x hx * x ≈ 1 :=
  Q.eq_trans (Q.mul_comm _ _) (mul_invPos hx)

/-- Exact zero-sqrt discriminant lemma over `Q`:
If `0 ≤ A`, `0 ≤ C`, and `B² ≤ 4 A C`, then for ALL `p q : Q`:
`0 ≤ q² A + p² C + p q B`. -/
theorem quad_form_nonneg_of_disc_le {A B C : Int}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hdisc : B * B ≤ 4 * A * C) (p q : Q) :
    (0 : Q) ≤q (q * q) * Q.ofInt A + (p * p) * Q.ofInt C + (p * q) * Q.ofInt B := by
  by_cases hA0 : A = 0
  · subst hA0
    have hB0 : B = 0 := by
      by_cases h : B = 0
      · exact h
      · have := Q.int_sq_pos_of_ne_zero h; omega
    subst hB0
    have hEq : (q * q) * Q.ofInt 0 + (p * p) * Q.ofInt C + (p * q) * Q.ofInt 0 ≈ (p * p) * Q.ofInt C := by
      have z1 : (q * q) * Q.ofInt 0 ≈ 0 := Q.mul_zero (q * q)
      have z2 : (p * q) * Q.ofInt 0 ≈ 0 := Q.mul_zero (p * q)
      calc (q * q) * Q.ofInt 0 + (p * p) * Q.ofInt C + (p * q) * Q.ofInt 0
          ≈ (0 + (p * p) * Q.ofInt C) + 0 := Q.add_congr (Q.add_congr z1 (Q.eq_refl _)) z2
        _ ≈ (p * p) * Q.ofInt C + 0 := Q.add_congr (Q.zero_add _) (Q.eq_refl _)
        _ ≈ (p * p) * Q.ofInt C := Q.add_zero _
    have hnn : (0 : Q) ≤q (p * p) * Q.ofInt C :=
      Q.mul_nonneg (Q.sq_nonneg p) (by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; exact hC)
    exact Q.le_congr (Q.eq_refl 0) (Q.eq_symm hEq) hnn
  · have hA_pos : 0 < A := by omega
    have h4A_pos : (0 : Q) <q Q.ofInt (4 * A) := by
      rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
    -- Multiply by `4 A > 0`:
    -- `4 A * (q² A + p² C + p q B) = (2 A q + B p)² + (4 A C - B²) p² ≥ 0`!
    let lhs := (q * q) * Q.ofInt A + (p * p) * Q.ofInt C + (p * q) * Q.ofInt B
    let sqTerm := (Q.ofInt (2 * A) * q + Q.ofInt B * p) * (Q.ofInt (2 * A) * q + Q.ofInt B * p)
    let remTerm := Q.ofInt (4 * A * C - B * B) * (p * p)
    have hid : Q.ofInt (4 * A) * lhs ≈ sqTerm + remTerm := by
      -- Prove via clean rational ring algebra (ZERO exponent counting)!
      let cA := Q.ofInt A; let cB := Q.ofInt B; let cC := Q.ofInt C
      let c2A := Q.ofInt (2 * A); let c4A := Q.ofInt (4 * A)
      have h4A_A : c4A * cA ≈ c2A * c2A := by
        unfold Q.eq c4A cA c2A; simp only [Q.mul_num, Q.mul_denI, Q.ofInt_num, Q.ofInt_denI, Int.mul_one]
        have : (2 * A) * (2 * A) = (2 * 2) * (A * A) := by ac_rfl
        have : (4 * A) * A = (2 * 2) * (A * A) := by ac_rfl
        omega
      have h4A_B : c4A * cB ≈ (Q.ofInt 2) * (c2A * cB) := by
        unfold Q.eq c4A cB c2A; simp only [Q.mul_num, Q.mul_denI, Q.ofInt_num, Q.ofInt_denI, Int.mul_one]
        have : 2 * (2 * A * B) = (2 * 2) * (A * B) := by ac_rfl
        have : 4 * A * B = (2 * 2) * (A * B) := by ac_rfl
        omega
      have h4A_C : c4A * cC ≈ cB * cB + Q.ofInt (4 * A * C - B * B) := by
        unfold Q.eq c4A cB cC; simp only [Q.mul_num, Q.mul_denI, Q.add_num, Q.add_denI, Q.ofInt_num, Q.ofInt_denI, Int.mul_one]
        omega
      have ht1 : c4A * ((q * q) * cA) ≈ (c2A * q) * (c2A * q) := by
        calc c4A * ((q * q) * cA)
            ≈ (c4A * cA) * (q * q) :=
              Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)) (Q.eq_symm (Q.mul_assoc _ _ _))
          _ ≈ (c2A * c2A) * (q * q) := Q.mul_congr h4A_A (Q.eq_refl _)
          _ ≈ (c2A * q) * (c2A * q) :=
              Q.eq_trans (Q.mul_assoc c2A c2A (q * q))
                (Q.eq_trans (Q.mul_congr (Q.eq_refl c2A)
                  (Q.eq_trans (Q.eq_symm (Q.mul_assoc c2A q q))
                    (Q.eq_trans (Q.mul_congr (Q.mul_comm c2A q) (Q.eq_refl q)) (Q.mul_assoc q c2A q))))
                  (Q.eq_symm (Q.mul_assoc c2A q (c2A * q))))
      have ht2 : c4A * ((p * p) * cC) ≈ (cB * p) * (cB * p) + remTerm := by
        have hbp : (cB * cB) * (p * p) ≈ (cB * p) * (cB * p) :=
          Q.eq_trans (Q.mul_assoc cB cB (p * p))
            (Q.eq_trans (Q.mul_congr (Q.eq_refl cB)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc cB p p))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm cB p) (Q.eq_refl p)) (Q.mul_assoc p cB p))))
              (Q.eq_symm (Q.mul_assoc cB p (cB * p))))
        calc c4A * ((p * p) * cC)
            ≈ (c4A * cC) * (p * p) :=
              Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)) (Q.eq_symm (Q.mul_assoc _ _ _))
          _ ≈ (cB * cB + Q.ofInt (4 * A * C - B * B)) * (p * p) := Q.mul_congr h4A_C (Q.eq_refl _)
          _ ≈ (cB * cB) * (p * p) + Q.ofInt (4 * A * C - B * B) * (p * p) := Q.right_distrib _ _ _
          _ ≈ (cB * p) * (cB * p) + remTerm := Q.add_congr hbp (Q.eq_refl _)
      have ht3 : c4A * ((p * q) * cB) ≈ (Q.ofInt 2) * ((c2A * q) * (cB * p)) := by
        have hqp : (c2A * cB) * (q * p) ≈ (c2A * q) * (cB * p) :=
          Q.eq_trans (Q.mul_assoc c2A cB (q * p))
            (Q.eq_trans (Q.mul_congr (Q.eq_refl c2A)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc cB q p))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm cB q) (Q.eq_refl p)) (Q.mul_assoc q cB p))))
              (Q.eq_symm (Q.mul_assoc c2A q (cB * p))))
        calc c4A * ((p * q) * cB)
            ≈ (c4A * cB) * (q * p) :=
              Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_comm _ _) (Q.mul_congr (Q.eq_refl _) (Q.mul_comm p q))))
                (Q.eq_symm (Q.mul_assoc _ _ _))
          _ ≈ ((Q.ofInt 2) * (c2A * cB)) * (q * p) := Q.mul_congr h4A_B (Q.eq_refl _)
          _ ≈ (Q.ofInt 2) * ((c2A * cB) * (q * p)) := Q.mul_assoc _ _ _
          _ ≈ (Q.ofInt 2) * ((c2A * q) * (cB * p)) := Q.mul_congr (Q.eq_refl _) hqp
      have hsq_exp : sqTerm ≈ ((c2A * q) * (c2A * q) + (cB * p) * (cB * p)) + (Q.ofInt 2) * ((c2A * q) * (cB * p)) := by
        dsimp only [sqTerm]
        calc (c2A * q + cB * p) * (c2A * q + cB * p)
            ≈ (c2A * q) * (c2A * q + cB * p) + (cB * p) * (c2A * q + cB * p) := Q.right_distrib _ _ _
          _ ≈ ((c2A * q) * (c2A * q) + (c2A * q) * (cB * p)) +
              ((cB * p) * (c2A * q) + (cB * p) * (cB * p)) :=
              Q.add_congr (Q.left_distrib _ _ _) (Q.left_distrib _ _ _)
          _ ≈ ((c2A * q) * (c2A * q) + (cB * p) * (cB * p)) +
              ((c2A * q) * (cB * p) + (cB * p) * (c2A * q)) :=
              Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)) (Q.add_add_add_comm _ _ _ _)
          _ ≈ ((c2A * q) * (c2A * q) + (cB * p) * (cB * p)) + (Q.ofInt 2) * ((c2A * q) * (cB * p)) :=
              Q.add_congr (Q.eq_refl _)
                (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.mul_comm _ _)) (Q.eq_symm (Q.two_mul _)))
      have hdist : c4A * lhs ≈ (c4A * ((q * q) * cA) + c4A * ((p * p) * cC)) + c4A * ((p * q) * cB) :=
        Q.eq_trans (Q.left_distrib c4A _ _) (Q.add_congr (Q.left_distrib c4A _ _) (Q.eq_refl _))
      calc c4A * lhs
          ≈ (c4A * ((q * q) * cA) + c4A * ((p * p) * cC)) + c4A * ((p * q) * cB) := hdist
        _ ≈ ((c2A * q) * (c2A * q) + ((cB * p) * (cB * p) + remTerm)) + (Q.ofInt 2) * ((c2A * q) * (cB * p)) :=
            Q.add_congr (Q.add_congr ht1 ht2) ht3
        _ ≈ (((c2A * q) * (c2A * q) + (cB * p) * (cB * p)) + remTerm) + (Q.ofInt 2) * ((c2A * q) * (cB * p)) :=
            Q.add_congr (Q.eq_symm (Q.add_assoc _ _ _)) (Q.eq_refl _)
        _ ≈ ((c2A * q) * (c2A * q) + (cB * p) * (cB * p)) + (remTerm + (Q.ofInt 2) * ((c2A * q) * (cB * p))) :=
            Q.add_assoc _ _ _
        _ ≈ ((c2A * q) * (c2A * q) + (cB * p) * (cB * p)) + ((Q.ofInt 2) * ((c2A * q) * (cB * p)) + remTerm) :=
            Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)
        _ ≈ (((c2A * q) * (c2A * q) + (cB * p) * (cB * p)) + (Q.ofInt 2) * ((c2A * q) * (cB * p))) + remTerm :=
            Q.eq_symm (Q.add_assoc _ _ _)
        _ ≈ sqTerm + remTerm := Q.add_congr (Q.eq_symm hsq_exp) (Q.eq_refl _)
    have hnn_rhs : (0 : Q) ≤q sqTerm + remTerm :=
      Q.add_nonneg (Q.sq_nonneg _)
        (Q.mul_nonneg (by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; omega) (Q.sq_nonneg p))
    have hnn_mul : Q.ofInt (4 * A) * 0 ≤q Q.ofInt (4 * A) * lhs :=
      Q.le_congr (Q.eq_symm (Q.mul_zero _)) (Q.eq_symm hid) hnn_rhs
    exact Q.le_of_mul_le_mul_left hnn_mul h4A_pos

/-! ### Choice-Free Berg–Nikolaev `CAT(0)` Spaces Over `Q` -/

/-- Exact rational Berg–Nikolaev (2008) 4-point `CAT(0)` metric space (ZERO reals, ZERO square roots).
The quadratic form axiom `∀ p q : Q, 0 ≤ q² d2(a,d) + p² d2(b,c) + p q (d2(a,b) + d2(c,d) - d2(a,c) - d2(b,d))`
is algebraically equivalent to `|d²(a,b) + d²(c,d) - d²(a,c) - d²(b,d)| ≤ 2 d(a,d) d(b,c)`. -/
class Cat0Space (X : Type) where
  d2 : X → X → Q
  d2_self : ∀ x : X, d2 x x ≈ 0
  d2_symm : ∀ x y : X, d2 x y ≈ d2 y x
  d2_nonneg : ∀ x y : X, (0 : Q) ≤q d2 x y
  bn_four_point : ∀ (a b c d : X) (p q : Q),
    (0 : Q) ≤q (q * q) * d2 a d + (p * p) * d2 b c +
      (p * q) * (d2 a b + d2 c d - d2 a c - d2 b d)

/-- The exact rational line `Q` with squared Euclidean distance `(x - y)²` is a `Cat0Space`. -/
instance instCat0SpaceQ : Cat0Space Q where
  d2 x y := (x - y) * (x - y)
  d2_self x := Q.eq_trans (Q.mul_congr (Q.sub_self x) (Q.sub_self x)) (Q.mul_zero 0)
  d2_symm x y := by
    have hneg : x - y ≈ -(y - x) := by
      unfold Q.eq; simp only [Q.sub_num, Q.sub_denI, Q.neg_num, Q.neg_denI, Int.neg_mul]
      have h1 : x.num * y.denI + -(y.num * x.denI) = -(y.num * x.denI + -(x.num * y.denI)) := by omega
      have h2 : y.denI * x.denI = x.denI * y.denI := Int.mul_comm _ _
      rw [h1, h2]; exact Int.neg_mul _ _
    exact Q.eq_trans (Q.mul_congr hneg hneg)
      (Q.eq_trans (Q.neg_mul _ _) (Q.eq_trans (Q.neg_congr (Q.mul_neg _ _)) (Q.neg_neg _)))
  d2_nonneg x y := Q.sq_nonneg (x - y)
  bn_four_point a b c d p q := by
    -- Exact identity: `q² (a-d)² + p² (b-c)² + p q ((a-b)² + (c-d)² - (a-c)² - (b-d)²) ≈ (q(a-d) - p(b-c))² ≥ 0`!
    have hcross : (a - b) * (a - b) + (c - d) * (c - d) - (a - c) * (a - c) - (b - d) * (b - d) ≈
        (Q.ofInt (-2)) * ((a - d) * (b - c)) := by
      -- Expand every `(x - y)² ≈ x² - 2 x y + y²` directly via exact rational identity:
      -- `(a-b)² - (a-c)² = (c-b)(2a - b - c)` and `(c-d)² - (b-d)² = (c-b)(c + b - 2d)`,
      -- sum = `(c-b)(2a - 2d) = -2(a-d)(b-c)`!
      have hdiff_sq : ∀ x y : Q, x * x - y * y ≈ (x - y) * (x + y) := fun x y => by
        calc x * x - y * y
            ≈ x * x + (x * y - x * y) - y * y :=
              Q.sub_congr (Q.eq_symm (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.sub_self (x * y))) (Q.add_zero _))) (Q.eq_refl _)
          _ ≈ (x * x + x * y) + ((- (x * y)) + (- (y * y))) := by
              calc ((x * x) + (x * y + (-(x * y)))) + (-(y * y))
                  ≈ ((x * x + x * y) + (-(x * y))) + (-(y * y)) := Q.add_congr (Q.eq_symm (Q.add_assoc _ _ _)) (Q.eq_refl _)
                _ ≈ (x * x + x * y) + ((-(x * y)) + (-(y * y))) := Q.add_assoc _ _ _
          _ ≈ x * (x + y) + (-(y * (x + y))) :=
              Q.add_congr (Q.eq_symm (Q.left_distrib x x y))
                (Q.eq_trans (Q.eq_symm (Q.neg_add _ _))
                  (Q.neg_congr (Q.eq_trans (Q.add_congr (Q.mul_comm x y) (Q.eq_refl _)) (Q.eq_symm (Q.left_distrib y x y)))))
          _ ≈ (x - y) * (x + y) := Q.eq_symm (Q.right_distrib_sub x y (x + y))
      have s1 : (a - b) * (a - b) - (a - c) * (a - c) ≈ (c - b) * ((a - b) + (a - c)) := by
        have hd : (a - b) - (a - c) ≈ c - b := by
          calc (a + (-b)) + (-(a + (-c)))
              ≈ (a + (-b)) + ((-a) + (-(-c))) := Q.add_congr (Q.eq_refl _) (Q.neg_add _ _)
            _ ≈ (a + (-a)) + ((-b) + (-(-c))) := Q.add_add_add_comm _ _ _ _
            _ ≈ 0 + ((-b) + c) := Q.add_congr (Q.add_neg a) (Q.add_congr (Q.eq_refl _) (Q.neg_neg c))
            _ ≈ (-b) + c := Q.zero_add _
            _ ≈ c - b := Q.add_comm (-b) c
        exact Q.eq_trans (hdiff_sq (a - b) (a - c)) (Q.mul_congr hd (Q.eq_refl _))
      have s2 : (c - d) * (c - d) - (b - d) * (b - d) ≈ (c - b) * ((c - d) + (b - d)) := by
        have hd : (c - d) - (b - d) ≈ c - b := by
          calc (c + (-d)) + (-(b + (-d)))
              ≈ (c + (-d)) + ((-b) + (-(-d))) := Q.add_congr (Q.eq_refl _) (Q.neg_add _ _)
            _ ≈ (c + (-b)) + ((-d) + (-(-d))) := Q.add_add_add_comm _ _ _ _
            _ ≈ (c - b) + 0 := Q.add_congr (Q.eq_refl _) (Q.add_neg (-d))
            _ ≈ c - b := Q.add_zero _
        exact Q.eq_trans (hdiff_sq (c - d) (b - d)) (Q.mul_congr hd (Q.eq_refl _))
      have hrearr : ((a - b) * (a - b) + (c - d) * (c - d)) - (a - c) * (a - c) - (b - d) * (b - d) ≈
          ((a - b) * (a - b) - (a - c) * (a - c)) + ((c - d) * (c - d) - (b - d) * (b - d)) := by
        calc (((a - b) * (a - b) + (c - d) * (c - d)) + (-((a - c) * (a - c)))) + (-((b - d) * (b - d)))
            ≈ ((a - b) * (a - b) + (c - d) * (c - d)) + ((-((a - c) * (a - c))) + (-((b - d) * (b - d)))) :=
              Q.add_assoc _ _ _
          _ ≈ ((a - b) * (a - b) + (-((a - c) * (a - c)))) + ((c - d) * (c - d) + (-((b - d) * (b - d)))) :=
              Q.add_add_add_comm _ _ _ _
      have hsum_mid : ((a - b) + (a - c)) + ((c - d) + (b - d)) ≈ (Q.ofInt 2) * (a - d) := by
        have h1 : (a - b) + (b - d) ≈ a - d := by
          calc (a + (-b)) + (b + (-d))
              ≈ (a + (-b)) + ((-d) + b) := Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)
            _ ≈ (a + (-d)) + ((-b) + b) := Q.add_add_add_comm _ _ _ _
            _ ≈ (a - d) + 0 := Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q.add_comm _ _) (Q.add_neg b))
            _ ≈ a - d := Q.add_zero _
        have h2 : (a - c) + (c - d) ≈ a - d := by
          calc (a + (-c)) + (c + (-d))
              ≈ (a + (-c)) + ((-d) + c) := Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)
            _ ≈ (a + (-d)) + ((-c) + c) := Q.add_add_add_comm _ _ _ _
            _ ≈ (a - d) + 0 := Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q.add_comm _ _) (Q.add_neg c))
            _ ≈ a - d := Q.add_zero _
        calc ((a - b) + (a - c)) + ((c - d) + (b - d))
            ≈ ((a - b) + (a - c)) + ((b - d) + (c - d)) := Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)
          _ ≈ ((a - b) + (b - d)) + ((a - c) + (c - d)) := Q.add_add_add_comm _ _ _ _
          _ ≈ (a - d) + (a - d) := Q.add_congr h1 h2
          _ ≈ (Q.ofInt 2) * (a - d) := Q.eq_symm (Q.two_mul (a - d))
      have hneg_cb : c - b ≈ -(b - c) := by
        unfold Q.eq; simp only [Q.sub_num, Q.sub_denI, Q.neg_num, Q.neg_denI, Int.neg_mul]
        have h1 : c.num * b.denI + -(b.num * c.denI) = -(b.num * c.denI + -(c.num * b.denI)) := by omega
        have h2 : b.denI * c.denI = c.denI * b.denI := Int.mul_comm _ _
        rw [h1, h2]; exact Int.neg_mul _ _
      calc ((a - b) * (a - b) + (c - d) * (c - d)) - (a - c) * (a - c) - (b - d) * (b - d)
          ≈ ((a - b) * (a - b) - (a - c) * (a - c)) + ((c - d) * (c - d) - (b - d) * (b - d)) := hrearr
        _ ≈ (c - b) * ((a - b) + (a - c)) + (c - b) * ((c - d) + (b - d)) := Q.add_congr s1 s2
        _ ≈ (c - b) * (((a - b) + (a - c)) + ((c - d) + (b - d))) := Q.eq_symm (Q.left_distrib _ _ _)
        _ ≈ (-(b - c)) * ((Q.ofInt 2) * (a - d)) := Q.mul_congr hneg_cb hsum_mid
        _ ≈ -((b - c) * ((Q.ofInt 2) * (a - d))) := Q.neg_mul _ _
        _ ≈ -((Q.ofInt 2) * ((a - d) * (b - c))) :=
            Q.neg_congr (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _))
                (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)))))
        _ ≈ (Q.ofInt (-2)) * ((a - d) * (b - c)) := by
            have hn2 : -(Q.ofInt 2) ≈ Q.ofInt (-2) := by rfl
            exact Q.eq_trans (Q.eq_symm (Q.neg_mul (Q.ofInt 2) _)) (Q.mul_congr hn2 (Q.eq_refl _))
    let u := q * (a - d)
    let v := p * (b - c)
    have hsq : (q * q) * ((a - d) * (a - d)) + (p * p) * ((b - c) * (b - c)) +
        (p * q) * ((a - b) * (a - b) + (c - d) * (c - d) - (a - c) * (a - c) - (b - d) * (b - d)) ≈
        (u - v) * (u - v) := by
      have hu2 : (q * q) * ((a - d) * (a - d)) ≈ u * u :=
        Q.eq_trans (Q.mul_assoc q q _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl q)
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc q (a - d) (a - d)))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm q (a - d)) (Q.eq_refl _)) (Q.mul_assoc (a - d) q (a - d)))))
            (Q.eq_symm (Q.mul_assoc q (a - d) _)))
      have hv2 : (p * p) * ((b - c) * (b - c)) ≈ v * v :=
        Q.eq_trans (Q.mul_assoc p p _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl p)
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc p (b - c) (b - c)))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm p (b - c)) (Q.eq_refl _)) (Q.mul_assoc (b - c) p (b - c)))))
            (Q.eq_symm (Q.mul_assoc p (b - c) _)))
      have hmid : (p * q) * ((a - b) * (a - b) + (c - d) * (c - d) - (a - c) * (a - c) - (b - d) * (b - d)) ≈
          -((Q.ofInt 2) * (u * v)) := by
        have huv : (p * q) * ((a - d) * (b - c)) ≈ u * v := by
          calc (p * q) * ((a - d) * (b - c))
              ≈ (q * p) * ((a - d) * (b - c)) := Q.mul_congr (Q.mul_comm p q) (Q.eq_refl _)
            _ ≈ q * (p * ((a - d) * (b - c))) := Q.mul_assoc _ _ _
            _ ≈ q * ((a - d) * (p * (b - c))) :=
                Q.mul_congr (Q.eq_refl q) (Q.eq_trans (Q.eq_symm (Q.mul_assoc p (a - d) (b - c)))
                  (Q.eq_trans (Q.mul_congr (Q.mul_comm p (a - d)) (Q.eq_refl _)) (Q.mul_assoc (a - d) p (b - c))))
            _ ≈ (q * (a - d)) * (p * (b - c)) := Q.eq_symm (Q.mul_assoc _ _ _)
        have hn2 : Q.ofInt (-2) ≈ -(Q.ofInt 2) := by rfl
        calc (p * q) * ((a - b) * (a - b) + (c - d) * (c - d) - (a - c) * (a - c) - (b - d) * (b - d))
            ≈ (p * q) * ((Q.ofInt (-2)) * ((a - d) * (b - c))) := Q.mul_congr (Q.eq_refl _) hcross
          _ ≈ (Q.ofInt (-2)) * ((p * q) * ((a - d) * (b - c))) :=
              Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))
          _ ≈ (-(Q.ofInt 2)) * (u * v) := Q.mul_congr hn2 huv
          _ ≈ -((Q.ofInt 2) * (u * v)) := Q.neg_mul _ _
      exact Q.eq_trans (Q.add_congr (Q.add_congr hu2 hv2) hmid) (Q.eq_symm (Q.sq_sub u v))
    exact Q.le_congr (Q.eq_refl 0) (Q.eq_symm hsq) (Q.sq_nonneg (u - v))

namespace RegGraph

variable {n d : Nat}

/-! ### Nonlinear `CAT(0)` and Linear `ℓ₂` Poincaré Inequalities -/

/-- Nonlinear `CAT(0)` Poincaré inequality with constant `γ`:
for EVERY `Cat0Space X` and EVERY map `f : Fin n → X`:
`d · Σ_{u,v} d²(f u, f v) ≤ γ · n · Σ_{u~v} d²(f u, f v)`. -/
def HasCat0Poincare (G : RegGraph n d) (γ : Q) : Prop :=
  ∀ (X : Type) [Cat0Space X] (f : Fin n → X),
    Q.ofNat d * sumFinQ n (fun u => sumFinQ n (fun v => Cat0Space.d2 (f u) (f v))) ≤q
    (γ * Q.ofNat n) * sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then Cat0Space.d2 (f u) (f v) else 0))

/-- Linear `ℓ₂` Poincaré inequality with constant `γ` (the `X = Q` specialization of `HasCat0Poincare`). -/
def HasLinearPoincare (G : RegGraph n d) (γ : Q) : Prop :=
  ∀ f : Fin n → Q,
    Q.ofNat d * sumFinQ n (fun u => sumFinQ n (fun v => (f u - f v) * (f u - f v))) ≤q
    (γ * Q.ofNat n) * dirichletSumQ G f

/-- Every `CAT(0)` Poincaré bound immediately implies the same linear `ℓ₂` Poincaré bound. -/
theorem hasCat0Poincare_implies_linear (G : RegGraph n d) {γ : Q}
    (h : HasCat0Poincare G γ) : HasLinearPoincare G γ := fun f =>
  h Q f

/-! ### Theorem 5A: Forward `CAT(0)` Cheeger–Poincaré Isoperimetric Bound -/

private theorem q_le_of_int_le {a b : Int} (h : a ≤ b) : Q.ofInt a ≤q Q.ofInt b := by
  unfold Q.le; simp only [Q.ofInt_num, Q.ofInt_denI, Int.mul_one]; exact h

private theorem q_nonneg_ofNat (k : Nat) : (0 : Q) ≤q Q.ofNat k := by
  rw [Q.nonneg_iff]; simp only [Q.ofNat_num]; omega

private theorem cardQ_eq_ofInt (S : Fin n → Bool) : cardQ S ≈ Q.ofInt (cardInt S) :=
  Q.eq_refl _

private theorem sumFinQ_indQ_eq_cardQ (S : Fin n → Bool) : sumFinQ n (indQ S) ≈ cardQ S := by
  unfold cardQ cardInt
  have h1 : sumFinQ n (indQ S) ≈ sumFinQ n (fun i => Q.ofInt (indInt S i)) :=
    SumFinQ.congr (fun i => by unfold indQ indInt; cases S i <;> exact Q.eq_refl _)
  exact Q.eq_trans h1 (Q.eq_symm (SumFinQ.ofInt_sum _))

private theorem cardQ_nonneg (S : Fin n → Bool) : (0 : Q) ≤q cardQ S :=
  Q.le_congr (Q.eq_refl 0) (Q.eq_symm (cardQ_eq_ofInt S))
    (by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; exact cardInt_nonneg S)

/-- Exact pairwise variance identity for an indicator `1_S`:
`Σ_{u,v} (1_S(u) - 1_S(v))² = 2 |S| (n - |S|)`. -/
private theorem pairwise_sq_ind (S : Fin n → Bool) :
    sumFinQ n (fun u => sumFinQ n (fun v => (indQ S u - indQ S v) * (indQ S u - indQ S v))) ≈
    (Q.ofInt 2) * (cardQ S * (Q.ofNat n - cardQ S)) := by
  have hpt : ∀ u v : Fin n,
      (indQ S u - indQ S v) * (indQ S u - indQ S v) ≈
      indQ S u * (1 - indQ S v) + (1 - indQ S u) * indQ S v := fun u v => by
    unfold indQ
    cases S u <;> cases S v <;> decide
  have h1 := SumFinQ.congr (fun u => SumFinQ.congr (fun v => hpt u v))
  have h2 := Q.eq_trans (SumFinQ.congr (fun u => SumFinQ.add (fun v => indQ S u * (1 - indQ S v))
    (fun v => (1 - indQ S u) * indQ S v))) (SumFinQ.add _ _)
  have hcomp : sumFinQ n (fun v => (1 : Q) - indQ S v) ≈ Q.ofNat n - cardQ S :=
    Q.eq_trans (SumFinQ.sub (fun _ => (1 : Q)) (indQ S))
      (Q.sub_congr (Q.eq_trans (SumFinQ.const n 1) (Q.mul_one _)) (sumFinQ_indQ_eq_cardQ S))
  have ht1 : sumFinQ n (fun u => sumFinQ n (fun v => indQ S u * (1 - indQ S v))) ≈
      cardQ S * (Q.ofNat n - cardQ S) :=
    Q.eq_trans (SumFinQ.congr (fun u => Q.eq_trans (SumFinQ.mul_left (indQ S u) _)
        (Q.mul_congr (Q.eq_refl _) hcomp)))
      (Q.eq_trans (SumFinQ.mul_right (indQ S) (Q.ofNat n - cardQ S))
        (Q.mul_congr (sumFinQ_indQ_eq_cardQ S) (Q.eq_refl _)))
  have ht2 : sumFinQ n (fun u => sumFinQ n (fun v => (1 - indQ S u) * indQ S v)) ≈
      cardQ S * (Q.ofNat n - cardQ S) :=
    Q.eq_trans (SumFinQ.congr (fun u => Q.eq_trans (SumFinQ.mul_left (1 - indQ S u) (indQ S))
        (Q.mul_congr (Q.eq_refl _) (sumFinQ_indQ_eq_cardQ S))))
      (Q.eq_trans (SumFinQ.mul_right _ (cardQ S))
        (Q.eq_trans (Q.mul_congr hcomp (Q.eq_refl _)) (Q.mul_comm _ _)))
  exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans (Q.add_congr ht1 ht2) (Q.eq_symm (Q.two_mul _))))

/-- **THEOREM 5A (Sharp `CAT(0)` Cheeger–Poincaré Bound):**
For EVERY `d`-regular graph `G` with `HasCat0Poincare G γ` and EVERY subset `S ⊆ V`:
`d · |S| · (n - |S|) ≤ γ · n · e(S, S^c)`. -/
theorem cat0_poincare_cheeger_sharp (G : RegGraph n d) {γ : Q}
    (hcat : HasCat0Poincare G γ) (S : Fin n → Bool) :
    Q.ofNat d * (cardQ S * (Q.ofNat n - cardQ S)) ≤q (γ * Q.ofNat n) * cutEdgesQ G S := by
  have h1 := hcat Q (indQ S)
  have hl : Q.ofNat d * sumFinQ n (fun u => sumFinQ n (fun v => (indQ S u - indQ S v) * (indQ S u - indQ S v))) ≈
      (Q.ofInt 2) * (Q.ofNat d * (cardQ S * (Q.ofNat n - cardQ S))) :=
    Q.eq_trans (Q.mul_congr (Q.eq_refl _) (pairwise_sq_ind S))
      (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _)))
  have hr : (γ * Q.ofNat n) * dirichletSumQ G (indQ S) ≈
      (Q.ofInt 2) * ((γ * Q.ofNat n) * cutEdgesQ G S) :=
    Q.eq_trans (Q.mul_congr (Q.eq_refl _) (dirichletSumQ_ind G S))
      (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _)))
  have h2pos : (0 : Q) <q Q.ofInt 2 := by rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
  exact Q.le_of_mul_le_mul_left (Q.le_congr hl hr h1) h2pos

/-- **THEOREM 5A (`CAT(0)` Cheeger–Poincaré Isoperimetric Bound):**
For EVERY `d`-regular graph `G` (`n > 0`) with `HasCat0Poincare G γ` and EVERY cut `S` with `2 |S| ≤ n`:
`d · |S| ≤ 2 · γ · e(S, S^c)` (equivalently `h(G) ≥ d / (2 γ_CAT(0)(G))`). -/
theorem cat0_poincare_cheeger_bound (G : RegGraph n d) (hn : 0 < n) {γ : Q}
    (hcat : HasCat0Poincare G γ) (S : Fin n → Bool) (hS : 2 * cardInt S ≤ (n : Int)) :
    Q.ofNat d * cardQ S ≤q ((Q.ofInt 2) * γ) * cutEdgesQ G S := by
  have hsharp := cat0_poincare_cheeger_sharp G hcat S
  have h2_le : Q.ofNat n ≤q (Q.ofInt 2) * (Q.ofNat n - cardQ S) := by
    have hcard : cardQ S ≈ Q.ofInt (cardInt S) := cardQ_eq_ofInt S
    have hsub : (Q.ofInt 2) * (Q.ofNat n - cardQ S) ≈ Q.ofInt (2 * ((n : Int) - cardInt S)) :=
      Q.eq_trans (Q.mul_congr (Q.eq_refl _)
        (Q.eq_trans (Q.sub_congr (Q.eq_refl _) hcard) (Q.eq_symm (Q.ofInt_sub _ _))))
        (Q.eq_symm (Q.ofInt_mul _ _))
    exact Q.le_congr (Q.eq_refl _) (Q.eq_symm hsub) (by
      unfold Q.le; simp only [Q.ofNat_num, Q.ofNat_denI, Q.ofInt_num, Q.ofInt_denI, Int.mul_one]; omega)
  have hdS_nn : (0 : Q) ≤q Q.ofNat d * cardQ S :=
    Q.mul_nonneg (q_nonneg_ofNat d) (cardQ_nonneg S)
  have hmul := Q.mul_le_mul_of_nonneg_left h2_le hdS_nn
  have hl_eq : (Q.ofNat d * cardQ S) * Q.ofNat n ≈ Q.ofNat n * (Q.ofNat d * cardQ S) := Q.mul_comm _ _
  have hm_eq : (Q.ofNat d * cardQ S) * ((Q.ofInt 2) * (Q.ofNat n - cardQ S)) ≈
      (Q.ofInt 2) * (Q.ofNat d * (cardQ S * (Q.ofNat n - cardQ S))) := by
    calc (Q.ofNat d * cardQ S) * ((Q.ofInt 2) * (Q.ofNat n - cardQ S))
        ≈ (Q.ofInt 2) * ((Q.ofNat d * cardQ S) * (Q.ofNat n - cardQ S)) :=
          Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))
      _ ≈ (Q.ofInt 2) * (Q.ofNat d * (cardQ S * (Q.ofNat n - cardQ S))) :=
          Q.mul_congr (Q.eq_refl _) (Q.mul_assoc _ _ _)
  have hr_le := Q.mul_le_mul_of_nonneg_left hsharp (by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; omega : (0 : Q) ≤q Q.ofInt 2)
  have hr_eq : (Q.ofInt 2) * ((γ * Q.ofNat n) * cutEdgesQ G S) ≈
      Q.ofNat n * (((Q.ofInt 2) * γ) * cutEdgesQ G S) := by
    calc (Q.ofInt 2) * ((γ * Q.ofNat n) * cutEdgesQ G S)
        ≈ ((Q.ofInt 2) * (γ * Q.ofNat n)) * cutEdgesQ G S := Q.eq_symm (Q.mul_assoc _ _ _)
      _ ≈ (((Q.ofInt 2) * γ) * Q.ofNat n) * cutEdgesQ G S := Q.mul_congr (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.eq_refl _)
      _ ≈ (Q.ofNat n * ((Q.ofInt 2) * γ)) * cutEdgesQ G S := Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)
      _ ≈ Q.ofNat n * (((Q.ofInt 2) * γ) * cutEdgesQ G S) := Q.mul_assoc _ _ _
  have hchain := Q.le_trans (Q.le_congr hl_eq hm_eq hmul) (Q.le_congr (Q.eq_refl _) hr_eq hr_le)
  have hn_pos : (0 : Q) <q Q.ofNat n := by rw [Q.pos_iff]; simp only [Q.ofNat_num]; omega
  exact Q.le_of_mul_le_mul_left hchain hn_pos

/-! ### Theorem 5B: Linear `ℓ₂` Poincaré–Cheeger Converse (Why Linear `ℓ₂` DOES Bound `γ_ℓ₂` by `h(G)`) -/

/-- Exact pairwise variance identity for a zero-mean vector `f`:
`Σ_{u,v} (f u - f v)² = 2 n ‖f‖²`. -/
private theorem pairwise_sq_zeroMean {f : Fin n → Q} (hf : ZeroMean f) :
    sumFinQ n (fun u => sumFinQ n (fun v => (f u - f v) * (f u - f v))) ≈
    ((Q.ofInt 2) * Q.ofNat n) * normSqQ f := by
  have h1 : sumFinQ n (fun u => sumFinQ n (fun v => (f u - f v) * (f u - f v))) ≈
      sumFinQ n (fun u => sumFinQ n (fun v => (f u * f u + f v * f v) - (Q.ofInt 2) * (f u * f v))) :=
    SumFinQ.congr (fun u => SumFinQ.congr (fun v => Q.sq_sub (f u) (f v)))
  have h2 := Q.eq_trans (SumFinQ.congr (fun u =>
      Q.eq_trans (SumFinQ.sub (fun v => f u * f u + f v * f v) (fun v => (Q.ofInt 2) * (f u * f v)))
        (Q.sub_congr (SumFinQ.add (fun _ => f u * f u) (fun v => f v * f v))
                     (Q.eq_trans (SumFinQ.mul_left (Q.ofInt 2) _)
                       (Q.mul_congr (Q.eq_refl _) (SumFinQ.mul_left (f u) f))))))
    (SumFinQ.sub _ _)
  have s1 : sumFinQ n (fun u => sumFinQ n (fun _ => f u * f u) + normSqQ f) ≈
      Q.ofNat n * normSqQ f + Q.ofNat n * normSqQ f :=
    Q.eq_trans (SumFinQ.add _ _)
      (Q.add_congr
        (Q.eq_trans (SumFinQ.congr (fun u => SumFinQ.const n (f u * f u))) (SumFinQ.mul_left (Q.ofNat n) _))
        (SumFinQ.const n (normSqQ f)))
  have s2 : sumFinQ n (fun u => (Q.ofInt 2) * (f u * sumFinQ n f)) ≈ 0 :=
    Q.eq_trans (SumFinQ.congr (fun u =>
      Q.eq_trans (Q.mul_congr (Q.eq_refl _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _) hf) (Q.mul_zero _))) (Q.mul_zero _)))
      (SumFinQ.zero n)
  exact Q.eq_trans h1 (Q.eq_trans h2
    (Q.eq_trans (Q.sub_congr s1 s2)
      (Q.eq_trans (Q.sub_zero _)
        (Q.eq_trans (Q.eq_symm (Q.two_mul _)) (Q.eq_symm (Q.mul_assoc _ _ _))))))

/-- Shifting any vector `f : Fin n → Q` by its mean preserves all pairwise differences and yields `ZeroMean`. -/
private theorem shift_to_zeroMean (G : RegGraph n d) (hn : 0 < n) (f : Fin n → Q) :
    ∃ f0 : Fin n → Q, ZeroMean f0 ∧
      (∀ u v, f0 u - f0 v ≈ f u - f v) ∧
      sumFinQ n (fun u => sumFinQ n (fun v => (f u - f v) * (f u - f v))) ≈ ((Q.ofInt 2) * Q.ofNat n) * normSqQ f0 ∧
      dirichletSumQ G f ≈ dirichletSumQ G f0 := by
  have hn_pos : (0 : Q) <q Q.ofNat n := by rw [Q.pos_iff]; simp only [Q.ofNat_num]; omega
  let mean : Q := invPos (Q.ofNat n) hn_pos * sumFinQ n f
  let f0 : Fin n → Q := fun v => f v - mean
  have hzm : ZeroMean f0 := by
    unfold ZeroMean
    have h1 := SumFinQ.sub f (fun _ => mean)
    have h2 : sumFinQ n (fun _ => mean) ≈ sumFinQ n f :=
      Q.eq_trans (SumFinQ.const n mean)
        (Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.ofNat n) (invPos (Q.ofNat n) hn_pos) _))
          (Q.eq_trans (Q.mul_congr (mul_invPos hn_pos) (Q.eq_refl _)) (Q.one_mul _)))
    exact Q.eq_trans h1 (Q.eq_trans (Q.sub_congr (Q.eq_refl _) h2) (Q.sub_self _))
  have hdiff : ∀ u v, f0 u - f0 v ≈ f u - f v := fun u v => by
    dsimp only [f0]
    calc (f u + (-mean)) + (-(f v + (-mean)))
        ≈ (f u + (-mean)) + ((-(f v)) + (-(-mean))) := Q.add_congr (Q.eq_refl _) (Q.neg_add _ _)
      _ ≈ (f u + (-(f v))) + ((-mean) + (-(-mean))) := Q.add_add_add_comm _ _ _ _
      _ ≈ (f u - f v) + 0 := Q.add_congr (Q.eq_refl _) (Q.add_neg (-mean))
      _ ≈ f u - f v := Q.add_zero _
  have hpair : sumFinQ n (fun u => sumFinQ n (fun v => (f u - f v) * (f u - f v))) ≈
      ((Q.ofInt 2) * Q.ofNat n) * normSqQ f0 :=
    Q.eq_trans (SumFinQ.congr (fun u => SumFinQ.congr (fun v =>
      Q.mul_congr (Q.eq_symm (hdiff u v)) (Q.eq_symm (hdiff u v))))) (pairwise_sq_zeroMean hzm)
  have hdir : dirichletSumQ G f ≈ dirichletSumQ G f0 :=
    SumFinQ.congr (fun u => SumFinQ.congr (fun v => by
      cases G.adj u v
      · exact Q.eq_refl 0
      · exact Q.mul_congr (Q.eq_symm (hdiff u v)) (Q.eq_symm (hdiff u v))))
  exact ⟨f0, hzm, hdiff, hpair, hdir⟩

/-- **THEOREM 5B-1 (Spectral Gap → Linear `ℓ₂` Poincaré Constant):**
If `G` has `HasUpperSpectralBound G lam2` with `lam2 < d` (`n > 0`), then
`HasLinearPoincare G (d / (d - lam2))`! -/
theorem spectral_gap_implies_linear_poincare (G : RegGraph n d) (hn : 0 < n) {lam2 : Q}
    (hup : HasUpperSpectralBound G lam2) (hgap : lam2 <q Q.ofNat d) :
    let gap_pos : (0 : Q) <q Q.ofNat d - lam2 := by
      rw [Q.pos_iff]
      unfold Q.lt at hgap
      simp only [Q.sub_num, Q.ofNat_num, Q.ofNat_denI, Int.mul_one] at hgap ⊢
      omega
    HasLinearPoincare G (Q.ofNat d * invPos (Q.ofNat d - lam2) gap_pos) := by
  intro gap_pos f
  obtain ⟨f0, hzm, _, hpair, hdir⟩ := shift_to_zeroMean G hn f
  -- From `⟨f0, A f0⟩ ≤ lam2 ‖f0‖²` and `dirichletSumQ G f0 = 2 (d ‖f0‖² - ⟨f0, A f0⟩)`:
  -- `2 (d - lam2) ‖f0‖² ≤ dirichletSumQ G f0`!
  have hbound := hup f0 hzm
  have h1 : (Q.ofNat d - lam2) * normSqQ f0 ≤q Q.ofNat d * normSqQ f0 - quadFormQ G f0 f0 :=
    Q.le_congr (Q.eq_symm (Q.right_distrib_sub (Q.ofNat d) lam2 (normSqQ f0))) (Q.eq_refl _)
      (Q.add_le_add_left (Q.neg_le_neg hbound) (Q.ofNat d * normSqQ f0))
  have h2nn : (0 : Q) ≤q Q.ofInt 2 := by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; omega
  have h2 := Q.le_congr (Q.eq_refl _) (Q.eq_symm (dirichletSumQ_eq G f0))
    (Q.mul_le_mul_of_nonneg_left h1 h2nn)
  -- Multiply by `d * n * invPos(d - lam2) ≥ 0`:
  have hfac_nn : (0 : Q) ≤q (Q.ofNat d * invPos (Q.ofNat d - lam2) gap_pos) * Q.ofNat n :=
    Q.mul_nonneg (Q.mul_nonneg (q_nonneg_ofNat d) (Q.le_of_lt (invPos_pos gap_pos))) (q_nonneg_ofNat n)
  have h3 := Q.mul_le_mul_of_nonneg_left h2 hfac_nn
  have hl : ((Q.ofNat d * invPos (Q.ofNat d - lam2) gap_pos) * Q.ofNat n) *
      ((Q.ofInt 2) * ((Q.ofNat d - lam2) * normSqQ f0)) ≈
      Q.ofNat d * sumFinQ n (fun u => sumFinQ n (fun v => (f u - f v) * (f u - f v))) := by
    have hcancel : invPos (Q.ofNat d - lam2) gap_pos * (Q.ofNat d - lam2) ≈ 1 := invPos_mul gap_pos
    calc ((Q.ofNat d * invPos (Q.ofNat d - lam2) gap_pos) * Q.ofNat n) *
            ((Q.ofInt 2) * ((Q.ofNat d - lam2) * normSqQ f0))
        ≈ (Q.ofNat d * (Q.ofNat n * (Q.ofInt 2))) *
            ((invPos (Q.ofNat d - lam2) gap_pos * (Q.ofNat d - lam2)) * normSqQ f0) := by
          have p1 : (Q.ofNat d * invPos (Q.ofNat d - lam2) gap_pos) * Q.ofNat n ≈
              (Q.ofNat d * Q.ofNat n) * invPos (Q.ofNat d - lam2) gap_pos :=
            Q.eq_trans (Q.mul_assoc _ _ _)
              (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)) (Q.eq_symm (Q.mul_assoc _ _ _)))
          calc ((Q.ofNat d * invPos (Q.ofNat d - lam2) gap_pos) * Q.ofNat n) *
                  ((Q.ofInt 2) * ((Q.ofNat d - lam2) * normSqQ f0))
              ≈ ((Q.ofNat d * Q.ofNat n) * invPos (Q.ofNat d - lam2) gap_pos) *
                  ((Q.ofInt 2) * ((Q.ofNat d - lam2) * normSqQ f0)) := Q.mul_congr p1 (Q.eq_refl _)
            _ ≈ (Q.ofNat d * Q.ofNat n) * (invPos (Q.ofNat d - lam2) gap_pos *
                  ((Q.ofInt 2) * ((Q.ofNat d - lam2) * normSqQ f0))) := Q.mul_assoc _ _ _
            _ ≈ (Q.ofNat d * Q.ofNat n) * ((Q.ofInt 2) * (invPos (Q.ofNat d - lam2) gap_pos *
                  ((Q.ofNat d - lam2) * normSqQ f0))) :=
                Q.mul_congr (Q.eq_refl _) (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
                  (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _)))
            _ ≈ ((Q.ofNat d * Q.ofNat n) * Q.ofInt 2) *
                  ((invPos (Q.ofNat d - lam2) gap_pos * (Q.ofNat d - lam2)) * normSqQ f0) :=
                Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
                  (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc _ _ _)))
            _ ≈ (Q.ofNat d * (Q.ofNat n * Q.ofInt 2)) *
                  ((invPos (Q.ofNat d - lam2) gap_pos * (Q.ofNat d - lam2)) * normSqQ f0) :=
                Q.mul_congr (Q.mul_assoc _ _ _) (Q.eq_refl _)
      _ ≈ (Q.ofNat d * ((Q.ofInt 2) * Q.ofNat n)) * ((1 : Q) * normSqQ f0) :=
          Q.mul_congr (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)) (Q.mul_congr hcancel (Q.eq_refl _))
      _ ≈ Q.ofNat d * (((Q.ofInt 2) * Q.ofNat n) * normSqQ f0) :=
          Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.one_mul _)) (Q.mul_assoc _ _ _)
      _ ≈ Q.ofNat d * sumFinQ n (fun u => sumFinQ n (fun v => (f u - f v) * (f u - f v))) :=
          Q.mul_congr (Q.eq_refl _) (Q.eq_symm hpair)
  have hr : ((Q.ofNat d * invPos (Q.ofNat d - lam2) gap_pos) * Q.ofNat n) * dirichletSumQ G f0 ≈
      ((Q.ofNat d * invPos (Q.ofNat d - lam2) gap_pos) * Q.ofNat n) * dirichletSumQ G f :=
    Q.mul_congr (Q.eq_refl _) (Q.eq_symm hdir)
  exact Q.le_congr hl hr h3

/-- **THEOREM 5B-2 (Cheeger Expansion → Linear `ℓ₂` Poincaré Upper Bound via Theorem 2B):**
For EVERY `d`-regular graph `G` (`n > 0`) with Cheeger expansion `h(G) ≥ h > 0`:
`HasLinearPoincare G (2 d² / h²)`!
(Proves constructively via Theorem 2B sweep-cut that Cheeger expansion ALWAYS upper-bounds `γ_ℓ₂(G)`!) -/
theorem cheeger_implies_linear_poincare (G : RegGraph n d) (hn : 0 < n) {h : Q}
    (hh_pos : (0 : Q) <q h)
    (hcheeg : ∀ S : Fin n → Bool, 0 < cardInt S → 2 * cardInt S ≤ (n : Int) → h * cardQ S ≤q cutEdgesQ G S) :
    HasLinearPoincare G (((Q.ofInt 2) * (Q.ofNat d * Q.ofNat d)) * invPos (h * h) (Q.mul_pos hh_pos hh_pos)) := by
  intro f
  obtain ⟨f0, hzm, _, hpair, hdir⟩ := shift_to_zeroMean G hn f
  let γlin := ((Q.ofInt 2) * (Q.ofNat d * Q.ofNat d)) * invPos (h * h) (Q.mul_pos hh_pos hh_pos)
  cases Q.lt_or_le 0 (normSqQ f0) with
  | inl hf0_pos => -- Construct the exact rational Rayleigh quotient `lam2 = ⟨f0, A f0⟩ / ‖f0‖²`!
    let lam2 : Q := quadFormQ G f0 f0 * invPos (normSqQ f0) hf0_pos
    have hray : lam2 * normSqQ f0 ≤q quadFormQ G f0 f0 :=
      Q.le_of_eq (Q.eq_trans (Q.mul_assoc _ _ _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (invPos_mul hf0_pos)) (Q.mul_one _)))
    -- Invoke Theorem 2B (`cheeger_sweep_upper_bound`)!
    obtain ⟨S, hS_pos, hS_half, hsw⟩ := cheeger_sweep_upper_bound G hn f0 hzm hf0_pos hray
    -- From `h * |S| ≤ cutEdgesQ G S`, squaring gives `h² |S|² ≤ cutEdgesQ G S² ≤ 2 d (d - lam2) |S|²`!
    have hcut_lb := hcheeg S hS_pos hS_half
    have hS_posQ : (0 : Q) <q cardQ S := by
      have hcard : cardQ S ≈ Q.ofInt (cardInt S) := cardQ_eq_ofInt S
      exact Q.lt_of_lt_of_le (by rw [Q.pos_iff]; simp only [Q.ofInt_num]; exact hS_pos) (Q.le_of_eq (Q.eq_symm hcard))
    have hsq_lb : (h * h) * (cardQ S * cardQ S) ≤q cutEdgesQ G S * cutEdgesQ G S := by
      have h1 := Q.sq_le_sq_of_nonneg (Q.mul_nonneg (Q.le_of_lt hh_pos) (Q.le_of_lt hS_posQ)) hcut_lb
      have hl : (h * cardQ S) * (h * cardQ S) ≈ (h * h) * (cardQ S * cardQ S) :=
        Q.eq_trans (Q.mul_assoc h (cardQ S) _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl h)
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc (cardQ S) h (cardQ S)))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm (cardQ S) h) (Q.eq_refl _)) (Q.mul_assoc h (cardQ S) (cardQ S)))))
            (Q.eq_symm (Q.mul_assoc h h _)))
      exact Q.le_congr hl (Q.eq_refl _) h1
    have hcancel_S := Q.le_of_mul_le_mul_right (Q.le_trans hsq_lb hsw) (Q.mul_pos hS_posQ hS_posQ)
    -- Now `h² ≤ 2 d (d - lam2)`. Multiply by `‖f0‖² > 0`!
    have hmul_n := Q.mul_le_mul_of_nonneg_right hcancel_S (Q.le_of_lt hf0_pos)
    have hgap_norm : (Q.ofNat d - lam2) * normSqQ f0 ≈ Q.ofNat d * normSqQ f0 - quadFormQ G f0 f0 :=
      Q.eq_trans (Q.right_distrib_sub (Q.ofNat d) lam2 (normSqQ f0))
        (Q.sub_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_assoc _ _ _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (invPos_mul hf0_pos)) (Q.mul_one _))))
    have hr_dir : ((Q.ofInt 2) * (Q.ofNat d * (Q.ofNat d - lam2))) * normSqQ f0 ≈
        Q.ofNat d * dirichletSumQ G f0 := by
      calc ((Q.ofInt 2) * (Q.ofNat d * (Q.ofNat d - lam2))) * normSqQ f0
          ≈ Q.ofNat d * ((Q.ofInt 2) * ((Q.ofNat d - lam2) * normSqQ f0)) := by
            calc ((Q.ofInt 2) * (Q.ofNat d * (Q.ofNat d - lam2))) * normSqQ f0
                ≈ (Q.ofNat d * ((Q.ofInt 2) * (Q.ofNat d - lam2))) * normSqQ f0 :=
                  Q.mul_congr (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
                    (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))) (Q.eq_refl _)
              _ ≈ Q.ofNat d * (((Q.ofInt 2) * (Q.ofNat d - lam2)) * normSqQ f0) := Q.mul_assoc _ _ _
              _ ≈ Q.ofNat d * ((Q.ofInt 2) * ((Q.ofNat d - lam2) * normSqQ f0)) :=
                  Q.mul_congr (Q.eq_refl _) (Q.mul_assoc _ _ _)
        _ ≈ Q.ofNat d * ((Q.ofInt 2) * (Q.ofNat d * normSqQ f0 - quadFormQ G f0 f0)) :=
            Q.mul_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) hgap_norm)
        _ ≈ Q.ofNat d * dirichletSumQ G f0 := Q.mul_congr (Q.eq_refl _) (Q.eq_symm (dirichletSumQ_eq G f0))
    have hcore : (h * h) * normSqQ f0 ≤q Q.ofNat d * dirichletSumQ G f0 :=
      Q.le_congr (Q.eq_refl _) hr_dir hmul_n
    -- Multiply by `2 * d * n * invPos(h²) ≥ 0`!
    have hfac_nn : (0 : Q) ≤q ((Q.ofInt 2) * (Q.ofNat d * Q.ofNat n)) * invPos (h * h) (Q.mul_pos hh_pos hh_pos) :=
      Q.mul_nonneg (Q.mul_nonneg (by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; omega)
        (Q.mul_nonneg (q_nonneg_ofNat d) (q_nonneg_ofNat n))) (Q.le_of_lt (invPos_pos _))
    have hfin := Q.mul_le_mul_of_nonneg_left hcore hfac_nn
    have hl_fin : (((Q.ofInt 2) * (Q.ofNat d * Q.ofNat n)) * invPos (h * h) (Q.mul_pos hh_pos hh_pos)) *
        ((h * h) * normSqQ f0) ≈
        Q.ofNat d * sumFinQ n (fun u => sumFinQ n (fun v => (f u - f v) * (f u - f v))) := by
      calc (((Q.ofInt 2) * (Q.ofNat d * Q.ofNat n)) * invPos (h * h) (Q.mul_pos hh_pos hh_pos)) *
              ((h * h) * normSqQ f0)
          ≈ ((Q.ofInt 2) * (Q.ofNat d * Q.ofNat n)) *
              ((invPos (h * h) (Q.mul_pos hh_pos hh_pos) * (h * h)) * normSqQ f0) :=
            Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc _ _ _)))
        _ ≈ ((Q.ofInt 2) * (Q.ofNat d * Q.ofNat n)) * ((1 : Q) * normSqQ f0) :=
            Q.mul_congr (Q.eq_refl _) (Q.mul_congr (invPos_mul _) (Q.eq_refl _))
        _ ≈ (Q.ofNat d * ((Q.ofInt 2) * Q.ofNat n)) * normSqQ f0 :=
            Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.one_mul _))
              (Q.mul_congr (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))) (Q.eq_refl _))
        _ ≈ Q.ofNat d * (((Q.ofInt 2) * Q.ofNat n) * normSqQ f0) := Q.mul_assoc _ _ _
        _ ≈ Q.ofNat d * sumFinQ n (fun u => sumFinQ n (fun v => (f u - f v) * (f u - f v))) :=
            Q.mul_congr (Q.eq_refl _) (Q.eq_symm hpair)
    have hr_fin : (((Q.ofInt 2) * (Q.ofNat d * Q.ofNat n)) * invPos (h * h) (Q.mul_pos hh_pos hh_pos)) *
        (Q.ofNat d * dirichletSumQ G f0) ≈ (γlin * Q.ofNat n) * dirichletSumQ G f := by
      dsimp only [γlin]
      -- Both sides are `2 * d * d * inv(h²) * n * dirichletSumQ G f`!
      have hcomm1 : ((Q.ofInt 2) * (Q.ofNat d * Q.ofNat n)) * invPos (h * h) (Q.mul_pos hh_pos hh_pos) * Q.ofNat d ≈
          (((Q.ofInt 2) * (Q.ofNat d * Q.ofNat d)) * invPos (h * h) (Q.mul_pos hh_pos hh_pos)) * Q.ofNat n := by
        let i2 := invPos (h * h) (Q.mul_pos hh_pos hh_pos)
        let td := Q.ofNat d
        let tn := Q.ofNat n
        let t2 := Q.ofInt 2
        calc ((t2 * (td * tn)) * i2) * td
            ≈ (t2 * (td * tn)) * (i2 * td) := Q.mul_assoc _ _ _
          _ ≈ (t2 * (td * tn)) * (td * i2) := Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)
          _ ≈ ((t2 * (td * tn)) * td) * i2 := Q.eq_symm (Q.mul_assoc _ _ _)
          _ ≈ ((t2 * (td * td)) * tn) * i2 := Q.mul_congr (by
              calc (t2 * (td * tn)) * td
                  ≈ t2 * ((td * tn) * td) := Q.mul_assoc _ _ _
                _ ≈ t2 * (td * (tn * td)) := Q.mul_congr (Q.eq_refl _) (Q.mul_assoc _ _ _)
                _ ≈ t2 * (td * (td * tn)) := Q.mul_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _))
                _ ≈ t2 * ((td * td) * tn) := Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc _ _ _))
                _ ≈ (t2 * (td * td)) * tn := Q.eq_symm (Q.mul_assoc _ _ _)) (Q.eq_refl _)
          _ ≈ (t2 * (td * td)) * (tn * i2) := Q.mul_assoc _ _ _
          _ ≈ (t2 * (td * td)) * (i2 * tn) := Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)
          _ ≈ ((t2 * (td * td)) * i2) * tn := Q.eq_symm (Q.mul_assoc _ _ _)
      exact Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.mul_congr hcomm1 (Q.eq_symm hdir))
    exact Q.le_congr hl_fin hr_fin hfin
  | inr hf0_le =>
    -- `‖f0‖² = 0`, so LHS is `0` and RHS is `≥ 0`!
    have hf0_zero : normSqQ f0 ≈ 0 := Q.le_antisymm hf0_le (normSqQ_nonneg f0)
    have hl0 : Q.ofNat d * sumFinQ n (fun u => sumFinQ n (fun v => (f u - f v) * (f u - f v))) ≈ 0 :=
      Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_trans hpair
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _) hf0_zero) (Q.mul_zero _)))) (Q.mul_zero _)
    have hr_nn : (0 : Q) ≤q (γlin * Q.ofNat n) * dirichletSumQ G f :=
      Q.mul_nonneg (Q.mul_nonneg
        (Q.mul_nonneg (Q.mul_nonneg (by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; omega)
          (Q.mul_nonneg (q_nonneg_ofNat d) (q_nonneg_ofNat d))) (Q.le_of_lt (invPos_pos _)))
        (q_nonneg_ofNat n)) (dirichletSumQ_nonneg G f)
    exact Q.le_congr (Q.eq_symm hl0) (Q.eq_refl _) hr_nn

/-! ### Theorem 5C: Unconditional Gromov All-Right Flag Cone (`d² ∈ {0, 2, 4}`) -/

/-- Wrapper type carrying the Gromov all-right flag cone `CAT(0)` metric on `G`. -/
structure FlagConeV (G : RegGraph n d) where
  v : Fin n

/-- Squared distance on the Gromov all-right flag cone over `G`: `0` (equal), `2` (adjacent), `4` (non-adjacent). -/
def flagConeD2Int (G : RegGraph n d) (u v : Fin n) : Int :=
  if u = v then 0 else if G.adj u v then 2 else 4

private theorem flagConeD2Int_symm (G : RegGraph n d) (u v : Fin n) :
    flagConeD2Int G u v = flagConeD2Int G v u := by
  unfold flagConeD2Int
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := fun h => huv h.symm
    simp only [huv, hvu, ite_false, G.symm u v]

private theorem flagCone_disc_le (G : RegGraph n d) (a b c d' : Fin n) :
    let A := flagConeD2Int G a d'
    let C := flagConeD2Int G b c
    let B := flagConeD2Int G a b + flagConeD2Int G c d' - flagConeD2Int G a c - flagConeD2Int G b d'
    0 ≤ A ∧ 0 ≤ C ∧ B * B ≤ 4 * A * C := by
  intro A C B
  have hbound : ∀ x y, flagConeD2Int G x y = 0 ∨ flagConeD2Int G x y = 2 ∨ flagConeD2Int G x y = 4 := fun x y => by
    unfold flagConeD2Int; split; left; rfl; split; right; left; rfl; right; right; rfl
  have hzero : ∀ x y, flagConeD2Int G x y = 0 ↔ x = y := fun x y => by
    unfold flagConeD2Int
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ite_false]; split <;> simp
  have hA_nn : 0 ≤ A := by rcases hbound a d' with h | h | h <;> simp only [A, h] <;> omega
  have hC_nn : 0 ≤ C := by rcases hbound b c with h | h | h <;> simp only [C, h] <;> omega
  refine ⟨hA_nn, hC_nn, ?_⟩
  by_cases had : a = d'
  · subst had
    have hB0 : B = 0 := by
      dsimp only [B]; rw [flagConeD2Int_symm G c a, flagConeD2Int_symm G b a]; omega
    rw [hB0]; simp only [Int.zero_mul]; exact Int.mul_nonneg (by omega) hC_nn
  · by_cases hbc : b = c
    · subst hbc
      have hB0 : B = 0 := by dsimp only [B]; omega
      rw [hB0]; simp only [Int.zero_mul]; exact Int.mul_nonneg (by omega) hC_nn
    · -- Now `a ≠ d'` and `b ≠ c`, so `A ∈ {2, 4}` and `C ∈ {2, 4}`!
      have hA2 : A = 2 ∨ A = 4 := by
        rcases hbound a d' with h | h | h
        · exact False.elim (had ((hzero a d').1 h))
        · exact Or.inl h
        · exact Or.inr h
      have hC2 : C = 2 ∨ C = 4 := by
        rcases hbound b c with h | h | h
        · exact False.elim (hbc ((hzero b c).1 h))
        · exact Or.inl h
        · exact Or.inr h
      -- Case split on whether any of the 4 terms in `B` is `0` (i.e. vertex equality)!
      by_cases hab : a = b
      · subst hab
        have h1 : flagConeD2Int G a a = 0 := (hzero a a).2 rfl
        by_cases hcd : c = d'
        · subst hcd
          have h2 : flagConeD2Int G c c = 0 := (hzero c c).2 rfl
          dsimp only [A, C, B] at hA2 ⊢
          rw [h1, h2]
          rcases hA2 with hA | hA <;> rw [hA] <;> omega
        · have hcd_nz : flagConeD2Int G c d' = 2 ∨ flagConeD2Int G c d' = 4 := by
            rcases hbound c d' with h | h | h; exact False.elim (hcd ((hzero c d').1 h)); exact Or.inl h; exact Or.inr h
          dsimp only [A, C, B] at hA2 hC2 ⊢
          rw [h1]
          rcases hcd_nz with hcdv | hcdv <;>
          rcases hA2 with hA | hA <;> rcases hC2 with hC | hC <;>
          rw [hcdv, hA, hC] <;> omega
      · by_cases hcd : c = d'
        · subst hcd
          have h1 : flagConeD2Int G c c = 0 := (hzero c c).2 rfl
          have hab_nz : flagConeD2Int G a b = 2 ∨ flagConeD2Int G a b = 4 := by
            rcases hbound a b with h | h | h; exact False.elim (hab ((hzero a b).1 h)); exact Or.inl h; exact Or.inr h
          dsimp only [A, C, B] at hA2 hC2 ⊢
          rw [h1]
          rcases hab_nz with habv | habv <;>
          rcases hA2 with hA | hA <;> rcases hC2 with hC | hC <;>
          rw [habv, hA, hC] <;> omega
        · by_cases hac : a = c
          · subst hac
            have h1 : flagConeD2Int G a a = 0 := (hzero a a).2 rfl
            by_cases hbd : b = d'
            · subst hbd
              have h2 : flagConeD2Int G b b = 0 := (hzero b b).2 rfl
              dsimp only [A, C, B] at hA2 ⊢
              rw [h1, h2, flagConeD2Int_symm G b a]
              rcases hA2 with hA | hA <;> rw [hA] <;> omega
            · have hbd_nz : flagConeD2Int G b d' = 2 ∨ flagConeD2Int G b d' = 4 := by
                rcases hbound b d' with h | h | h; exact False.elim (hbd ((hzero b d').1 h)); exact Or.inl h; exact Or.inr h
              dsimp only [A, C, B] at hA2 hC2 ⊢
              rw [h1]
              rw [flagConeD2Int_symm G b a] at hC2 ⊢
              rcases hbd_nz with hbdv | hbdv <;>
              rcases hA2 with hA | hA <;> rcases hC2 with hC | hC <;>
              rw [hbdv, hA, hC] <;> omega
          · by_cases hbd : b = d'
            · subst hbd
              have h1 : flagConeD2Int G b b = 0 := (hzero b b).2 rfl
              have hac_nz : flagConeD2Int G a c = 2 ∨ flagConeD2Int G a c = 4 := by
                rcases hbound a c with h | h | h; exact False.elim (hac ((hzero a c).1 h)); exact Or.inl h; exact Or.inr h
              dsimp only [A, C, B] at hA2 hC2 ⊢
              rw [h1, flagConeD2Int_symm G c b]
              rcases hac_nz with hacv | hacv <;>
              rcases hA2 with hA | hA <;> rcases hC2 with hC | hC <;>
              rw [hacv, hA, hC] <;> omega
            · -- All 4 pairwise distances in `B` are in `{2, 4}`, so `|B| ≤ 4`, while `4 A C ≥ 16`!
              have h1 : flagConeD2Int G a b = 2 ∨ flagConeD2Int G a b = 4 := by
                rcases hbound a b with h | h | h; exact False.elim (hab ((hzero a b).1 h)); exact Or.inl h; exact Or.inr h
              have h2 : flagConeD2Int G c d' = 2 ∨ flagConeD2Int G c d' = 4 := by
                rcases hbound c d' with h | h | h; exact False.elim (hcd ((hzero c d').1 h)); exact Or.inl h; exact Or.inr h
              have h3 : flagConeD2Int G a c = 2 ∨ flagConeD2Int G a c = 4 := by
                rcases hbound a c with h | h | h; exact False.elim (hac ((hzero a c).1 h)); exact Or.inl h; exact Or.inr h
              have h4 : flagConeD2Int G b d' = 2 ∨ flagConeD2Int G b d' = 4 := by
                rcases hbound b d' with h | h | h; exact False.elim (hbd ((hzero b d').1 h)); exact Or.inl h; exact Or.inr h
              dsimp only [A, C, B] at hA2 hC2 ⊢
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
              rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
              rcases hA2 with hA | hA <;> rcases hC2 with hC | hC <;>
              rw [h1, h2, h3, h4, hA, hC] <;> omega

/-- Unconditional `Cat0Space` instance for the Gromov all-right flag cone over ANY `d`-regular graph `G`! -/
instance gromovFlagCat0Space (G : RegGraph n d) : Cat0Space (FlagConeV G) where
  d2 x y := Q.ofInt (flagConeD2Int G x.v y.v)
  d2_self x := by unfold flagConeD2Int; simp; exact Q.eq_refl 0
  d2_symm x y := by rw [flagConeD2Int_symm]; exact Q.eq_refl _
  d2_nonneg x y := by
    rw [Q.nonneg_iff]; simp only [Q.ofInt_num]
    unfold flagConeD2Int; split; omega; split <;> omega
  bn_four_point a b c d' p q := by
    obtain ⟨hA, hC, hdisc⟩ := flagCone_disc_le G a.v b.v c.v d'.v
    have hq := quad_form_nonneg_of_disc_le hA hC hdisc p q
    have hB : Q.ofInt (flagConeD2Int G a.v b.v) + Q.ofInt (flagConeD2Int G c.v d'.v) -
        Q.ofInt (flagConeD2Int G a.v c.v) - Q.ofInt (flagConeD2Int G b.v d'.v) ≈
        Q.ofInt (flagConeD2Int G a.v b.v + flagConeD2Int G c.v d'.v -
                 flagConeD2Int G a.v c.v - flagConeD2Int G b.v d'.v) :=
      Q.eq_trans (Q.sub_congr (Q.eq_trans (Q.sub_congr (Q.eq_symm (Q.ofInt_add _ _)) (Q.eq_refl _))
        (Q.eq_symm (Q.ofInt_sub _ _))) (Q.eq_refl _)) (Q.eq_symm (Q.ofInt_sub _ _))
    exact Q.le_congr (Q.eq_refl 0)
      (Q.add_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) (Q.eq_symm hB))) hq

/-- **THEOREM 5C-1 (Unconditional Gromov All-Right Flag Cone Lower Bound):**
For EVERY `d`-regular graph `G` (`n > 0`, `d ≥ 1`) and EVERY `γ` with `HasCat0Poincare G γ`:
`2 n - d - 2 ≤ γ · n` (equivalently `γ_CAT(0)(G) ≥ (2 n - d - 2) / n`)! -/
theorem gromov_flag_cone_lower_bound (G : RegGraph n d) (hn : 0 < n) (hd : 1 ≤ d) {γ : Q}
    (hcat : HasCat0Poincare G γ) :
    Q.ofInt (2 * (n : Int) - (d : Int) - 2) ≤q γ * Q.ofNat n := by
  have h1 := hcat (FlagConeV G) (fun u => ⟨u⟩)
  -- Exact pairwise sum: for each `u`, `Σ_v flagConeD2Int G u v = 4n - 4 - 2d = 2(2n - d - 2)`!
  have hpair_u : ∀ u : Fin n, sumFinInt n (fun v => flagConeD2Int G u v) = 4 * (n : Int) - 2 * (d : Int) - 4 := by
    intro u
    have hsplit : sumFinInt n (fun v => flagConeD2Int G u v) =
        sumFinInt n (fun v => (4 : Int) - (if u = v then 4 else 0) - (if G.adj u v then 2 else 0)) := by
      apply SumFinInt.ext; intro v
      unfold flagConeD2Int
      by_cases huv : u = v
      · subst huv; simp [G.loopless]
      · simp only [huv, ite_false]; cases G.adj u v <;> simp
    rw [hsplit, SumFinInt.sub, SumFinInt.sub, SumFinInt.const]
    have hs1 : sumFinInt n (fun v => if u = v then (4 : Int) else 0) = 4 := by
      have heq : sumFinInt n (fun v => if u = v then (4 : Int) else 0) =
          sumFinInt n (fun v => if v = u then (4 : Int) else 0) :=
        SumFinInt.ext (fun v => by by_cases h : v = u; subst h; simp; have h' : u ≠ v := fun e => h e.symm; simp [h, h'])
      rw [heq, SumFinInt.single u 4]
    have hs2 : sumFinInt n (fun v => if G.adj u v then (2 : Int) else 0) = 2 * (d : Int) := by
      have heq : sumFinInt n (fun v => if G.adj u v then (2 : Int) else 0) =
          sumFinInt n (fun v => 2 * (if G.adj u v then (1 : Int) else 0)) :=
        SumFinInt.ext (fun v => by cases G.adj u v <;> simp)
      rw [heq, SumFinInt.mul_left, G.regular u]
    rw [hs1, hs2]; omega
  have hpair_Q : sumFinQ n (fun u => sumFinQ n (fun v => Q.ofInt (flagConeD2Int G u v))) ≈
      Q.ofInt ((n : Int) * (4 * (n : Int) - 2 * (d : Int) - 4)) := by
    have p1 := SumFinQ.congr (fun u => Q.eq_trans (Q.eq_symm (SumFinQ.ofInt_sum _))
      (by rw [hpair_u u]; exact Q.eq_refl _))
    exact Q.eq_trans p1 (Q.eq_trans (SumFinQ.const n _) (Q.eq_symm (Q.ofInt_mul _ _)))
  -- Exact edge sum: on every edge `u ~ v`, `flagConeD2Int G u v = 2`, so `Σ_{u~v} d² = 2 n d`!
  have hedge_Q : sumFinQ n (fun u => sumFinQ n (fun v =>
      if G.adj u v then Q.ofInt (flagConeD2Int G u v) else 0)) ≈
      Q.ofInt (2 * ((n : Int) * (d : Int))) := by
    have p1 : sumFinQ n (fun u => sumFinQ n (fun v =>
        if G.adj u v then Q.ofInt (flagConeD2Int G u v) else 0)) ≈
        sumFinQ n (fun u => sumFinQ n (fun v => Q.ofInt (if G.adj u v then 2 else 0))) :=
      SumFinQ.congr (fun u => SumFinQ.congr (fun v => by
        cases huv : G.adj u v
        · exact Q.eq_refl 0
        · have hne : u ≠ v := fun h => by subst h; rw [G.loopless] at huv; cases huv
          unfold flagConeD2Int; simp [hne, huv]; exact Q.eq_refl _))
    have p2 : sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then (2 : Int) else 0)) =
        2 * ((n : Int) * (d : Int)) := by
      have hu : ∀ u, sumFinInt n (fun v => if G.adj u v then (2 : Int) else 0) = 2 * (d : Int) := fun u => by
        have heq : sumFinInt n (fun v => if G.adj u v then (2 : Int) else 0) =
            sumFinInt n (fun v => 2 * (if G.adj u v then (1 : Int) else 0)) :=
          SumFinInt.ext (fun v => by cases G.adj u v <;> simp)
        rw [heq, SumFinInt.mul_left, G.regular u]
      rw [SumFinInt.ext hu, SumFinInt.const]; ac_rfl
    exact Q.eq_trans p1 (Q.eq_trans (SumFinQ.congr (fun u => Q.eq_symm (SumFinQ.ofInt_sum _)))
      (Q.eq_trans (Q.eq_symm (SumFinQ.ofInt_sum _)) (by rw [p2]; exact Q.eq_refl _)))
  -- Cancel `2 n d > 0`!
  have hl_eq : Q.ofNat d * sumFinQ n (fun u => sumFinQ n (fun v => Q.ofInt (flagConeD2Int G u v))) ≈
      Q.ofInt (2 * ((n : Int) * (d : Int))) * Q.ofInt (2 * (n : Int) - (d : Int) - 2) := by
    have hmul : (d : Int) * ((n : Int) * (4 * (n : Int) - 2 * (d : Int) - 4)) =
        (2 * ((n : Int) * (d : Int))) * (2 * (n : Int) - (d : Int) - 2) := by
      have : 4 * (n : Int) - 2 * (d : Int) - 4 = 2 * (2 * (n : Int) - (d : Int) - 2) := by omega
      rw [this]; ac_rfl
    exact Q.eq_trans (Q.mul_congr (Q.eq_refl _) hpair_Q)
      (Q.eq_trans (Q.eq_symm (Q.ofInt_mul _ _)) (by rw [hmul]; exact Q.ofInt_mul _ _))
  have hr_eq : (γ * Q.ofNat n) * sumFinQ n (fun u => sumFinQ n (fun v =>
      if G.adj u v then Q.ofInt (flagConeD2Int G u v) else 0)) ≈
      Q.ofInt (2 * ((n : Int) * (d : Int))) * (γ * Q.ofNat n) :=
    Q.eq_trans (Q.mul_congr (Q.eq_refl _) hedge_Q) (Q.mul_comm _ _)
  have h2nd_pos : (0 : Q) <q Q.ofInt (2 * ((n : Int) * (d : Int))) := by
    rw [Q.pos_iff]; simp only [Q.ofInt_num]; exact Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
  exact Q.le_of_mul_le_mul_left (Q.le_congr hl_eq hr_eq h1) h2nd_pos

/-! ### Theorem 5C-2: Unconditional Girth-`≥ 6` Integer Cone (`d² ∈ {0, 1, 3, 4}`) -/

/-- Exact girth-`≥ 6` predicate: no 3-cycles, no 4-cycles, no 5-cycles. -/
structure HasGirthAtLeast6 (G : RegGraph n d) : Prop where
  no_triangle : ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj w u = false
  no_four_cycle : ∀ a b c d' : Fin n,
    a ≠ c → b ≠ d' → G.adj a b = true → G.adj b c = true → G.adj c d' = true → G.adj d' a = false
  no_five_cycle : ∀ a b c d' e : Fin n,
    a ≠ c → b ≠ d' → c ≠ e → d' ≠ a → e ≠ b →
    G.adj a b = true → G.adj b c = true → G.adj c d' = true → G.adj d' e = true → G.adj e a = false

/-- Wrapper type carrying the exact integer `CAT(0)` cone metric (`d² ∈ {0, 1, 3, 4}`) on a girth-`≥ 6` graph `G`. -/
structure Girth6ConeV (G : RegGraph n d) where
  v : Fin n

/-- Truncated graph distance in `{0, 1, 2, 3}` (where `3` means `dist ≥ 3`). -/
def truncDist (G : RegGraph n d) (u v : Fin n) : Nat :=
  if u = v then 0
  else if G.adj u v then 1
  else if existsFin n (fun w => G.adj u w && G.adj w v) then 2
  else 3

/-- Squared Euclidean cone distance at angle `π/3` (`2 - 2 cos(k π/3)`): `0, 1, 3, 4`! -/
def girth6D2Int (G : RegGraph n d) (u v : Fin n) : Int :=
  if truncDist G u v = 0 then 0
  else if truncDist G u v = 1 then 1
  else if truncDist G u v = 2 then 3
  else 4

private theorem truncDist_symm (G : RegGraph n d) (u v : Fin n) :
    truncDist G u v = truncDist G v u := by
  unfold truncDist
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := fun h => huv h.symm
    simp only [huv, hvu, ite_false, G.symm u v]
    have hex : existsFin n (fun w => G.adj u w && G.adj w v) =
        existsFin n (fun w => G.adj v w && G.adj w u) := by
      cases h1 : existsFin n (fun w => G.adj u w && G.adj w v)
      · symm; rw [existsFin_eq_false]; intro w
        have hf := existsFin_eq_false.1 h1 w
        rw [G.symm v w, G.symm w u, Bool.and_comm]; exact hf
      · symm; rw [existsFin_eq_true]
        obtain ⟨w, hw⟩ := existsFin_eq_true.1 h1
        exact ⟨w, by rw [G.symm v w, G.symm w u, Bool.and_comm]; exact hw⟩
    rw [hex]

private theorem girth6D2Int_symm (G : RegGraph n d) (u v : Fin n) :
    girth6D2Int G u v = girth6D2Int G v u := by
  unfold girth6D2Int; rw [truncDist_symm]

private theorem truncDist_eq_zero {G : RegGraph n d} {u v : Fin n} :
    truncDist G u v = 0 ↔ u = v := by
  unfold truncDist
  by_cases h : u = v
  · simp [h]
  · simp only [h, ite_false]; split; simp; split <;> simp

private theorem truncDist_eq_one {G : RegGraph n d} {u v : Fin n} :
    truncDist G u v = 1 ↔ G.adj u v = true := by
  unfold truncDist
  by_cases h : u = v
  · subst h; simp [G.loopless]
  · simp only [h, ite_false]
    cases hadj : G.adj u v
    · simp; split <;> omega
    · simp

private theorem truncDist_eq_two {G : RegGraph n d} {u v : Fin n} :
    truncDist G u v = 2 ↔ u ≠ v ∧ G.adj u v = false ∧ ∃ w, G.adj u w = true ∧ G.adj w v = true := by
  unfold truncDist
  by_cases h : u = v
  · subst h; simp
  · simp only [h, ite_false]
    cases hadj : G.adj u v
    · simp only [Bool.false_eq_true, ite_false, ne_eq, h, not_false_eq_true, true_and]
      cases hex : existsFin n (fun w => G.adj u w && G.adj w v)
      · simp only [Bool.false_eq_true, ite_false]
        constructor
        · intro heq; omega
        · rintro ⟨w, hw1, hw2⟩
          have hfw := existsFin_eq_false.1 hex w; simp [hw1, hw2] at hfw
      · simp only [ite_true, true_iff]
        obtain ⟨w, hw⟩ := existsFin_eq_true.1 hex
        simp only [Bool.and_eq_true] at hw; exact ⟨w, hw.1, hw.2⟩
    · simp

private theorem truncDist_le_three (G : RegGraph n d) (u v : Fin n) :
    truncDist G u v = 0 ∨ truncDist G u v = 1 ∨ truncDist G u v = 2 ∨ truncDist G u v = 3 := by
  unfold truncDist; split; left; rfl; split; right; left; rfl; split; right; right; left; rfl; right; right; right; rfl

/-- In any girth-`≥ 6` graph, two edges `x ~ y` and `y ~ z` force `truncDist x z ∈ {0, 2}` (no 3-cycle, triangle inequality!). -/
private theorem girth6_adj_adj_dist {G : RegGraph n d} (hg : HasGirthAtLeast6 G) {x y z : Fin n}
    (hxy : truncDist G x y = 1) (hyz : truncDist G y z = 1) :
    truncDist G x z = 0 ∨ truncDist G x z = 2 := by
  have e1 := truncDist_eq_one.1 hxy
  have e2 := truncDist_eq_one.1 hyz
  by_cases hxz : x = z
  · exact Or.inl (truncDist_eq_zero.2 hxz)
  · right
    apply truncDist_eq_two.2
    refine ⟨hxz, ?_, y, e1, e2⟩
    have hnt := hg.no_triangle x y z e1 e2
    rwa [G.symm z x] at hnt

/-- Exact Berg–Nikolaev discriminant bound `B² ≤ 4 A C` for EVERY 4-tuple `(a, b, c, d')` in ANY girth-`≥ 6` graph! -/
private theorem girth6_disc_le (G : RegGraph n d) (hg : HasGirthAtLeast6 G) (a b c d' : Fin n) :
    let A := girth6D2Int G a d'
    let C := girth6D2Int G b c
    let B := girth6D2Int G a b + girth6D2Int G c d' - girth6D2Int G a c - girth6D2Int G b d'
    0 ≤ A ∧ 0 ≤ C ∧ B * B ≤ 4 * A * C := by
  intro A C B
  have hval : ∀ x y, 0 ≤ girth6D2Int G x y := fun x y => by
    unfold girth6D2Int
    rcases truncDist_le_three G x y with h | h | h | h <;> simp [h]
  refine ⟨hval a d', hval b c, ?_⟩
  -- Eliminate equal-vertex cases cleanly first!
  by_cases had : a = d'
  · subst had; dsimp only [B]; rw [girth6D2Int_symm G c a, girth6D2Int_symm G b a]
    have : 0 ≤ 4 * A * C := Int.mul_nonneg (Int.mul_nonneg (by omega) (hval a a)) (hval b c)
    omega
  by_cases hbc : b = c
  · subst hbc; dsimp only [B]
    have : 0 ≤ 4 * A * C := Int.mul_nonneg (Int.mul_nonneg (by omega) (hval a d')) (hval b b)
    omega
  -- Helper: forbidden 4-cycle and 5-cycle configurations!
  have hno4 : ∀ u v w z : Fin n,
      truncDist G u v = 1 → truncDist G v w = 1 → truncDist G w z = 1 → truncDist G z u = 1 →
      u ≠ w → v ≠ z → False := fun u v w z h1 h2 h3 h4 huw hvz => by
    have hf := hg.no_four_cycle u v w z huw hvz (truncDist_eq_one.1 h1) (truncDist_eq_one.1 h2) (truncDist_eq_one.1 h3)
    rw [truncDist_eq_one.1 h4] at hf; cases hf
  have hno5 : ∀ u v w z : Fin n,
      truncDist G u v = 1 → truncDist G v w = 2 → truncDist G w z = 1 → truncDist G z u = 1 →
      truncDist G u w = 2 → truncDist G v z = 2 → False := fun u v w z h1 h2 h3 h4 huw hvz => by
    obtain ⟨hvw_ne, _, m, hvm, hmw⟩ := truncDist_eq_two.1 h2
    obtain ⟨huw_ne, huw_nadj, _⟩ := truncDist_eq_two.1 huw
    obtain ⟨hvz_ne, hvz_nadj, _⟩ := truncDist_eq_two.1 hvz
    have hum_ne : u ≠ m := fun h => by subst h; rw [hmw] at huw_nadj; cases huw_nadj
    have hmz_ne : m ≠ z := fun h => by subst h; rw [hvm] at hvz_nadj; cases hvz_nadj
    have h5 := hg.no_five_cycle u v m w z hum_ne hvw_ne hmz_ne huw_ne.symm hvz_ne.symm
      (truncDist_eq_one.1 h1) hvm hmw (truncDist_eq_one.1 h3)
    rw [truncDist_eq_one.1 h4] at h5; cases h5
  -- Now split on equalities among the other 4 pairs `(a,b), (c,d'), (a,c), (b,d')`!
  -- Note: if `a = b`, then `d2(a,b)=0, d2(a,c)=d2(b,c)=C, d2(b,d')=d2(a,d')=A`, so `B = d2(c,d') - A - C`!
  -- By triangle inequality on `(a,c,d')` we check `B² ≤ 4 A C` directly on the 3 values `A, C, d2(c,d') ∈ {1, 3, 4}`!
  have htri_check : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      (girth6D2Int G x z - girth6D2Int G x y - girth6D2Int G y z) *
      (girth6D2Int G x z - girth6D2Int G x y - girth6D2Int G y z) ≤
      4 * girth6D2Int G x y * girth6D2Int G y z := by
    intro x y z hxy hyz hxz
    have d1 : truncDist G x y = 1 ∨ truncDist G x y = 2 ∨ truncDist G x y = 3 := by
      rcases truncDist_le_three G x y with h | h | h | h
      · exact False.elim (hxy (truncDist_eq_zero.1 h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have d2 : truncDist G y z = 1 ∨ truncDist G y z = 2 ∨ truncDist G y z = 3 := by
      rcases truncDist_le_three G y z with h | h | h | h
      · exact False.elim (hyz (truncDist_eq_zero.1 h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have d3 : truncDist G x z = 1 ∨ truncDist G x z = 2 ∨ truncDist G x z = 3 := by
      rcases truncDist_le_three G x z with h | h | h | h
      · exact False.elim (hxz (truncDist_eq_zero.1 h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases d1 with h1 | h1 | h1 <;> rcases d2 with h2 | h2 | h2 <;> rcases d3 with h3 | h3 | h3
    · exfalso; rcases girth6_adj_adj_dist hg h1 h2 with h0 | h2' <;> omega
    · unfold girth6D2Int; simp [h1, h2, h3]
    · exfalso; rcases girth6_adj_adj_dist hg h1 h2 with h0 | h2' <;> omega
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · exfalso
      have h1' : truncDist G y x = 1 := by rw [truncDist_symm]; exact h1
      rcases girth6_adj_adj_dist hg h1' h3 with h0 | h2' <;> omega
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · exfalso
      have h2' : truncDist G z y = 1 := by rw [truncDist_symm]; exact h2
      rcases girth6_adj_adj_dist hg h3 h2' with h0 | h2'' <;> omega
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
    · unfold girth6D2Int; simp [h1, h2, h3]
  have hdiag : ∀ x : Fin n, girth6D2Int G x x = 0 := fun x => by
    unfold girth6D2Int; simp [truncDist_eq_zero.2 rfl]
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d'
    · subst hcd; dsimp only [A, C, B]
      rw [hdiag a, hdiag c]
      let x := girth6D2Int G a c
      have hsq : (0 + 0 - x - x) * (0 + 0 - x - x) = 4 * x * x := by
        have h1 : 0 + 0 - x - x = -(2 * x) := by omega
        rw [h1, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        have h2 : (2 * x) * (2 * x) = (2 * 2) * x * x := by ac_rfl
        have h3 : 4 * x * x = (2 * 2) * x * x := by ac_rfl
        omega
      exact Int.le_of_eq hsq
    · have ht := htri_check d' a c (fun h => had h.symm) hbc (fun h => hcd h.symm)
      dsimp only [A, C, B]
      rw [hdiag a]
      rw [girth6D2Int_symm G d' a, girth6D2Int_symm G d' c] at ht
      have hB : 0 + girth6D2Int G c d' - girth6D2Int G a c - girth6D2Int G a d' =
          girth6D2Int G c d' - girth6D2Int G a d' - girth6D2Int G a c := by omega
      rw [hB]; exact ht
  by_cases hcd : c = d'
  · subst hcd
    have ht := htri_check a c b had (fun h => hbc h.symm) hab
    dsimp only [A, C, B]
    rw [hdiag c]
    rw [girth6D2Int_symm G c b] at ht
    have hB : girth6D2Int G a b + 0 - girth6D2Int G a c - girth6D2Int G b c =
        girth6D2Int G a b - girth6D2Int G a c - girth6D2Int G b c := by omega
    rw [hB]; exact ht
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d'
    · subst hbd; dsimp only [A, C, B]
      rw [hdiag a, hdiag b, girth6D2Int_symm G b a]
      let x := girth6D2Int G a b
      have hsq : (x + x - 0 - 0) * (x + x - 0 - 0) = 4 * x * x := by
        have h1 : x + x - 0 - 0 = 2 * x := by omega
        rw [h1]
        have h2 : (2 * x) * (2 * x) = (2 * 2) * x * x := by ac_rfl
        have h3 : 4 * x * x = (2 * 2) * x * x := by ac_rfl
        omega
      exact Int.le_of_eq hsq
    · have ht := htri_check d' a b (fun h => had h.symm) hab (fun h => hbd h.symm)
      dsimp only [A, C, B]
      rw [hdiag a, girth6D2Int_symm G b a]
      rw [girth6D2Int_symm G d' a, girth6D2Int_symm G d' b] at ht
      have hneg : (girth6D2Int G a b + girth6D2Int G a d' - 0 - girth6D2Int G b d') =
          -(girth6D2Int G b d' - girth6D2Int G a d' - girth6D2Int G a b) := by omega
      rw [hneg, Int.neg_mul, Int.mul_neg, Int.neg_neg]; exact ht
  by_cases hbd : b = d'
  · subst hbd
    have ht := htri_check a b c hab hbc hac
    dsimp only [A, C, B]
    rw [hdiag b, girth6D2Int_symm G c b]
    have hneg : (girth6D2Int G a b + girth6D2Int G b c - girth6D2Int G a c - 0) =
        -(girth6D2Int G a c - girth6D2Int G a b - girth6D2Int G b c) := by omega
    rw [hneg, Int.neg_mul, Int.mul_neg, Int.neg_neg]; exact ht
  -- NOW ALL 4 VERTICES `a, b, c, d'` ARE PAIRWISE DISTINCT!
  -- So all 6 truncated distances lie in `{1, 2, 3}` (and `d2 ∈ {1, 3, 4}`).
  have hnz : ∀ x y, x ≠ y → truncDist G x y = 1 ∨ truncDist G x y = 2 ∨ truncDist G x y = 3 := fun x y hxy => by
    rcases truncDist_le_three G x y with h | h | h | h
    · exact False.elim (hxy (truncDist_eq_zero.1 h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  -- Notice: `4 A C ≥ 4 * 1 * 1 = 4`, and for `A, C ∈ {1, 3, 4}`:
  -- - if `A ≥ 3` and `C ≥ 3`, then `4 A C ≥ 36` while `|B| ≤ (4+4)-(1+1) = 6`, so `B² ≤ 36 ≤ 4 A C` ALWAYS!
  -- - so we ONLY need to inspect the cases where `min(A, C) = 1` (i.e. `truncDist a d' = 1` or `truncDist b c = 1`)!
  have h_both_ge3 : 3 ≤ A → 3 ≤ C → B * B ≤ 4 * A * C := by
    intro hA3 hC3
    have h1 : 1 ≤ girth6D2Int G a b ∧ girth6D2Int G a b ≤ 4 := by
      unfold girth6D2Int; rcases hnz a b hab with h | h | h <;> simp [h]
    have h2 : 1 ≤ girth6D2Int G c d' ∧ girth6D2Int G c d' ≤ 4 := by
      unfold girth6D2Int; rcases hnz c d' hcd with h | h | h <;> simp [h]
    have h3 : 1 ≤ girth6D2Int G a c ∧ girth6D2Int G a c ≤ 4 := by
      unfold girth6D2Int; rcases hnz a c hac with h | h | h <;> simp [h]
    have h4 : 1 ≤ girth6D2Int G b d' ∧ girth6D2Int G b d' ≤ 4 := by
      unfold girth6D2Int; rcases hnz b d' hbd with h | h | h <;> simp [h]
    have hB_abs : -6 ≤ B ∧ B ≤ 6 := ⟨by dsimp only [B]; omega, by dsimp only [B]; omega⟩
    have hB2 : B * B ≤ 36 := by
      have : (6 - B) * (6 + B) = 36 - B * B := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm B 6]; omega
      have hnn : 0 ≤ (6 - B) * (6 + B) := Int.mul_nonneg (by omega) (by omega)
      omega
    have h4AC : 36 ≤ 4 * A * C := by
      have h1 : 9 ≤ A * C := Int.le_trans (by omega : (9 : Int) ≤ 3 * 3)
        (Int.le_trans (Int.mul_le_mul_of_nonneg_right hA3 (by omega)) (Int.mul_le_mul_of_nonneg_left hC3 (by omega)))
      rw [Int.mul_assoc]; omega
    omega
  -- Case split on `A = 1` vs `C = 1` vs `3 ≤ A ∧ 3 ≤ C`!
  have hcase_ad1 : truncDist G a d' = 1 → B * B ≤ 4 * A * C := by
    intro had1
    -- For ANY `x` (`b` or `c`), since `a ~ d'`, we cannot have `(truncDist a x, truncDist x d') ∈ {(1,1), (1,3), (3,1)}`!
    have hpair_ad : ∀ x : Fin n, x ≠ a → x ≠ d' →
        (truncDist G a x = 1 ∧ truncDist G x d' = 2) ∨
        (truncDist G a x = 2 ∧ truncDist G x d' = 1) ∨
        (truncDist G a x = 2 ∧ truncDist G x d' = 2) ∨
        (truncDist G a x = 2 ∧ truncDist G x d' = 3) ∨
        (truncDist G a x = 3 ∧ truncDist G x d' = 2) ∨
        (truncDist G a x = 3 ∧ truncDist G x d' = 3) := by
      intro x hxa hxd
      rcases hnz a x (fun h => hxa h.symm) with h1 | h1 | h1 <;>
      rcases hnz x d' hxd with h2 | h2 | h2
      · exfalso; rcases girth6_adj_adj_dist hg h1 h2 with h0 | h2' <;> omega
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        have h1' : truncDist G x a = 1 := by rw [truncDist_symm]; exact h1
        rcases girth6_adj_adj_dist hg h1' had1 with h0 | h2' <;> omega
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exfalso
        have h2' : truncDist G d' x = 1 := by rw [truncDist_symm]; exact h2
        rcases girth6_adj_adj_dist hg had1 h2' with h0 | h2'' <;> omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
    have hb_pair := hpair_ad b (fun h => hab h.symm) hbd
    have hc_pair := hpair_ad c (fun h => hac h.symm) hcd
    -- Check `B = (d2(a,b) - d2(b,d')) - (d2(a,c) - d2(c,d'))`!
    -- For each `x ∈ {b, c}`, `Δ(x) = d2(a,x) - d2(x,d') ∈ {-2, -1, 0, 1, 2}`:
    --   `(1,2) → -2`, `(2,1) → +2`, `(2,2) → 0`, `(2,3) → -1`, `(3,2) → +1`, `(3,3) → 0`!
    -- So `B = Δ(b) - Δ(c) ∈ [-4, 4]`!
    -- Notice: if `|B| ≤ 2`, then `B² ≤ 4 ≤ 4 * 1 * C` ALWAYS!
    -- If `|B| = 3`, then `C >= 3` because `b ~ c` precludes `{Δ(b), Δ(c)} = {-2, +1}` or `{+2, -1}`
    -- by the triangle inequality (`ab = 1` and `bc = 1` imply `ac <= 2`).
    -- If `|B| = 4`, that needs `{Δ(b), Δ(c)} = {-2, +2}`, i.e.:
    --   - `ab=1, bd=2, ac=2, cd=1`: if `bc=1` → 4-cycle `a-b-c-d'-a`! if `bc=2` → 5-cycle `a-b-m-c-d'-a`! if `bc=3` → `C=4, 4AC=16=B²`!
    --   - `ab=2, bd=1, ac=1, cd=2`: symmetric (swap `b ↔ c`)!
    rcases hnz b c hbc with hbc1 | hbc2 | hbc3
    · -- `bc = 1`: `C = 1`, `4 A C = 4`, so we need `|B| ≤ 2`!
      have hbc1' : truncDist G c b = 1 := by rw [truncDist_symm]; exact hbc1
      have had1' : truncDist G d' a = 1 := by rw [truncDist_symm]; exact had1
      rcases hb_pair with ⟨hab1, hbd2⟩ | ⟨hab2, hbd1⟩ | ⟨hab2, hbd2⟩ | ⟨hab2, hbd3⟩ | ⟨hab3, hbd2⟩ | ⟨hab3, hbd3⟩ <;>
      rcases hc_pair with ⟨hac1, hcd2⟩ | ⟨hac2, hcd1⟩ | ⟨hac2, hcd2⟩ | ⟨hac2, hcd3⟩ | ⟨hac3, hcd2⟩ | ⟨hac3, hcd3⟩
      all_goals
        try (dsimp only [A, C, B]; unfold girth6D2Int; simp [*])
      · -- `ab=1, bd=2, ac=2, cd=1, bc=1, ad=1`: 4-cycle `a-b-c-d'-a`!
        exact False.elim (hno4 a b c d' hab1 hbc1 hcd1 had1' hac hbd)
      · -- `ab=1, bd=2, ac=3, cd=2, bc=1`: `ab=1, bc=1 ⟹ ac ∈ {0, 2}`!
        exfalso; rcases girth6_adj_adj_dist hg hab1 hbc1 with h | h <;> omega
      · -- `ab=2, bd=1, ac=1, cd=2, bc=1, ad=1`: 4-cycle `a-c-b-d'-a`!
        exact False.elim (hno4 a c b d' hac1 hbc1' hbd1 had1' hab hcd)
      · -- `ab=2, bd=1, ac=2, cd=3, bc=1`: `cb=1, bd=1 ⟹ cd ∈ {0, 2}`!
        exfalso; rcases girth6_adj_adj_dist hg hbc1' hbd1 with h | h <;> omega
      · -- `ab=2, bd=3, ac=2, cd=1, bc=1`: `bc=1, cd=1 ⟹ bd ∈ {0, 2}`!
        exfalso; rcases girth6_adj_adj_dist hg hbc1 hcd1 with h | h <;> omega
      · -- `ab=3, bd=2, ac=1, cd=2, bc=1`: `ac=1, cb=1 ⟹ ab ∈ {0, 2}`!
        exfalso; rcases girth6_adj_adj_dist hg hac1 hbc1' with h | h <;> omega
    · -- `bc = 2`: `C = 3`, `4 A C = 12`, so we only need `|B| ≤ 3` (only `|B| = 4` fails, which is a 5-cycle!)
      have had1' : truncDist G d' a = 1 := by rw [truncDist_symm]; exact had1
      have hbc2' : truncDist G c b = 2 := by rw [truncDist_symm]; exact hbc2
      rcases hb_pair with ⟨hab1, hbd2⟩ | ⟨hab2, hbd1⟩ | ⟨hab2, hbd2⟩ | ⟨hab2, hbd3⟩ | ⟨hab3, hbd2⟩ | ⟨hab3, hbd3⟩ <;>
      rcases hc_pair with ⟨hac1, hcd2⟩ | ⟨hac2, hcd1⟩ | ⟨hac2, hcd2⟩ | ⟨hac2, hcd3⟩ | ⟨hac3, hcd2⟩ | ⟨hac3, hcd3⟩
      all_goals
        try (dsimp only [A, C, B]; unfold girth6D2Int; simp [*])
      · -- `ab=1, bd=2, ac=2, cd=1, bc=2, ad=1`: 5-cycle `a-b-m-c-d'-a`!
        exact False.elim (hno5 a b c d' hab1 hbc2 hcd1 had1' hac2 hbd2)
      · -- `ab=2, bd=1, ac=1, cd=2, bc=2, ad=1`: 5-cycle `a-c-m-b-d'-a`!
        exact False.elim (hno5 a c b d' hac1 hbc2' hbd1 had1' hab2 hcd2)
    · -- `bc = 3`: `C = 4`, `4 A C = 16`, and `|B| ≤ 4`, so `B² ≤ 16 = 4 A C` ALWAYS!
      rcases hb_pair with ⟨hab1, hbd2⟩ | ⟨hab2, hbd1⟩ | ⟨hab2, hbd2⟩ | ⟨hab2, hbd3⟩ | ⟨hab3, hbd2⟩ | ⟨hab3, hbd3⟩ <;>
      rcases hc_pair with ⟨hac1, hcd2⟩ | ⟨hac2, hcd1⟩ | ⟨hac2, hcd2⟩ | ⟨hac2, hcd3⟩ | ⟨hac3, hcd2⟩ | ⟨hac3, hcd3⟩ <;>
      (dsimp only [A, C, B]; unfold girth6D2Int; simp [*])
  -- Symmetric case `truncDist b c = 1`!
  have hcase_bc1 : truncDist G b c = 1 → B * B ≤ 4 * A * C := by
    intro hbc1
    -- Swap `(a, d') ↔ (b, c)`: `A' = C, C' = A`, and `B' = d2(b,a)+d2(d',c)-d2(b,d')-d2(a,c) = B`!
    -- Reuse the exact same symmetric structure directly:
    have hpair_bc : ∀ x : Fin n, x ≠ b → x ≠ c →
        (truncDist G b x = 1 ∧ truncDist G x c = 2) ∨
        (truncDist G b x = 2 ∧ truncDist G x c = 1) ∨
        (truncDist G b x = 2 ∧ truncDist G x c = 2) ∨
        (truncDist G b x = 2 ∧ truncDist G x c = 3) ∨
        (truncDist G b x = 3 ∧ truncDist G x c = 2) ∨
        (truncDist G b x = 3 ∧ truncDist G x c = 3) := by
      intro x hxb hxc
      rcases hnz b x (fun h => hxb h.symm) with h1 | h1 | h1 <;>
      rcases hnz x c hxc with h2 | h2 | h2
      · exfalso; rcases girth6_adj_adj_dist hg h1 h2 with h0 | h2' <;> omega
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        have h1' : truncDist G x b = 1 := by rw [truncDist_symm]; exact h1
        rcases girth6_adj_adj_dist hg h1' hbc1 with h0 | h2' <;> omega
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exfalso
        have h2' : truncDist G c x = 1 := by rw [truncDist_symm]; exact h2
        rcases girth6_adj_adj_dist hg hbc1 h2' with h0 | h2'' <;> omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
    have ha_pair := hpair_bc a hab hac
    have hd_pair := hpair_bc d' (fun h => hbd h.symm) (fun h => hcd h.symm)
    rcases hnz a d' had with had1 | had2 | had3
    · exact hcase_ad1 had1
    · -- `ad = 2`: `A = 3`, `4 A C = 12`, only `|B| = 4` fails → 5-cycle!
      have hbc1' : truncDist G c b = 1 := by rw [truncDist_symm]; exact hbc1
      have had2' : truncDist G d' a = 2 := by rw [truncDist_symm]; exact had2
      rcases ha_pair with ⟨hba1, hac2⟩ | ⟨hba2, hac1⟩ | ⟨hba2, hac2⟩ | ⟨hba2, hac3⟩ | ⟨hba3, hac2⟩ | ⟨hba3, hac3⟩ <;>
      rcases hd_pair with ⟨hbd1, hdc2⟩ | ⟨hbd2, hdc1⟩ | ⟨hbd2, hdc2⟩ | ⟨hbd2, hdc3⟩ | ⟨hbd3, hdc2⟩ | ⟨hbd3, hdc3⟩
      all_goals
        try (dsimp only [A, C, B]; rw [girth6D2Int_symm G a b, girth6D2Int_symm G c d']; unfold girth6D2Int; simp [*])
      · -- `ba=1, ac=2, bd=2, dc=1, ad=2, bc=1`: 5-cycle `b-a-m-d'-c-b`!
        have hab2_sym : truncDist G b d' = 2 := hbd2
        have hca2 : truncDist G a c = 2 := hac2
        exact False.elim (hno5 b a d' c hba1 had2 hdc1 hbc1' hab2_sym hca2)
      · -- `ba=2, ac=1, bd=1, dc=2, ad=2, bc=1`: 5-cycle `c-a-m-d'-b-c`!
        have hca1 : truncDist G c a = 1 := by rw [truncDist_symm]; exact hac1
        have hdb1 : truncDist G d' b = 1 := by rw [truncDist_symm]; exact hbd1
        have hcd2 : truncDist G c d' = 2 := by rw [truncDist_symm]; exact hdc2
        have hab2 : truncDist G a b = 2 := by rw [truncDist_symm]; exact hba2
        exact False.elim (hno5 c a d' b hca1 had2 hdb1 hbc1 hcd2 hab2)
    · -- `ad = 3`: `A = 4`, `4 A C = 16`, and `|B| ≤ 4` ALWAYS!
      rcases ha_pair with ⟨hba1, hac2⟩ | ⟨hba2, hac1⟩ | ⟨hba2, hac2⟩ | ⟨hba2, hac3⟩ | ⟨hba3, hac2⟩ | ⟨hba3, hac3⟩ <;>
      rcases hd_pair with ⟨hbd1, hdc2⟩ | ⟨hbd2, hdc1⟩ | ⟨hbd2, hdc2⟩ | ⟨hbd2, hdc3⟩ | ⟨hbd3, hdc2⟩ | ⟨hbd3, hdc3⟩ <;>
      (dsimp only [A, C, B]; rw [girth6D2Int_symm G a b, girth6D2Int_symm G c d']; unfold girth6D2Int; simp [*])
  rcases hnz a d' had with had1 | had2 | had3
  · exact hcase_ad1 had1
  · rcases hnz b c hbc with hbc1 | hbc2 | hbc3
    · exact hcase_bc1 hbc1
    · exact h_both_ge3 (by dsimp only [A]; unfold girth6D2Int; simp [had2])
                       (by dsimp only [C]; unfold girth6D2Int; simp [hbc2])
    · exact h_both_ge3 (by dsimp only [A]; unfold girth6D2Int; simp [had2])
                       (by dsimp only [C]; unfold girth6D2Int; simp [hbc3])
  · rcases hnz b c hbc with hbc1 | hbc2 | hbc3
    · exact hcase_bc1 hbc1
    · exact h_both_ge3 (by dsimp only [A]; unfold girth6D2Int; simp [had3])
                       (by dsimp only [C]; unfold girth6D2Int; simp [hbc2])
    · exact h_both_ge3 (by dsimp only [A]; unfold girth6D2Int; simp [had3])
                       (by dsimp only [C]; unfold girth6D2Int; simp [hbc3])

/-- Unconditional `Cat0Space` instance for the exact integer `CAT(0)` cone (`d² ∈ {0, 1, 3, 4}`)
on EVERY `d`-regular graph of girth `≥ 6`! -/
@[instance_reducible] def girth6ConeCat0Space (G : RegGraph n d) (hg : HasGirthAtLeast6 G) : Cat0Space (Girth6ConeV G) where
  d2 x y := Q.ofInt (girth6D2Int G x.v y.v)
  d2_self x := by unfold girth6D2Int; simp [truncDist_eq_zero.2 rfl]; exact Q.eq_refl 0
  d2_symm x y := by rw [girth6D2Int_symm]; exact Q.eq_refl _
  d2_nonneg x y := by
    rw [Q.nonneg_iff]; simp only [Q.ofInt_num]
    unfold girth6D2Int
    rcases truncDist_le_three G x.v y.v with h | h | h | h <;> simp [h]
  bn_four_point a b c d' p q := by
    obtain ⟨hA, hC, hdisc⟩ := girth6_disc_le G hg a.v b.v c.v d'.v
    have hq := quad_form_nonneg_of_disc_le hA hC hdisc p q
    have hB : Q.ofInt (girth6D2Int G a.v b.v) + Q.ofInt (girth6D2Int G c.v d'.v) -
        Q.ofInt (girth6D2Int G a.v c.v) - Q.ofInt (girth6D2Int G b.v d'.v) ≈
        Q.ofInt (girth6D2Int G a.v b.v + girth6D2Int G c.v d'.v -
                 girth6D2Int G a.v c.v - girth6D2Int G b.v d'.v) :=
      Q.eq_trans (Q.sub_congr (Q.eq_trans (Q.sub_congr (Q.eq_symm (Q.ofInt_add _ _)) (Q.eq_refl _))
        (Q.eq_symm (Q.ofInt_sub _ _))) (Q.eq_refl _)) (Q.eq_symm (Q.ofInt_sub _ _))
    exact Q.le_congr (Q.eq_refl 0)
      (Q.add_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) (Q.eq_symm hB))) hq

/-- **THEOREM 5C-2 (Exact Girth-`≥ 6` `CAT(0)` Cone Lower Bound):**
For EVERY `d`-regular graph `G` (`n > 0`, `d ≥ 1`) of girth `≥ 6` and EVERY `γ` with `HasCat0Poincare G γ`:
`4 n - d² - 2 d - 4 ≤ γ · n`
(equivalently `γ_CAT(0)(G) ≥ (4 n - d² - 2 d - 4) / n` — reproducing exact `PG(2,8)` `481/146` and LPS `X^{5,7}` `323/84`!). -/
theorem girth6_cone_cat0_lower_bound (G : RegGraph n d) (hn : 0 < n) (hd : 1 ≤ d)
    (hg : HasGirthAtLeast6 G) {γ : Q} (hcat : HasCat0Poincare G γ) :
    Q.ofInt (4 * (n : Int) - (d : Int) * (d : Int) - 2 * (d : Int) - 4) ≤q γ * Q.ofNat n := by
  letI : Cat0Space (Girth6ConeV G) := girth6ConeCat0Space G hg
  have h1 := hcat (Girth6ConeV G) (fun u => ⟨u⟩)
  -- For each `u`, `girth6D2Int G u v = 4 - 4·1_{v=u} - 3·1_{u~v} - 1·1_{dist=2}`!
  -- And `|dist=2| = |Shell {u} 2| ≤ d(d - 1)` by `shell_singleton_card_le`!
  have hpair_u : ∀ u : Fin n,
      4 * (n : Int) - (d : Int) * (d : Int) - 2 * (d : Int) - 4 ≤
      sumFinInt n (fun v => girth6D2Int G u v) := by
    intro u
    have hsplit : sumFinInt n (fun v => girth6D2Int G u v) =
        sumFinInt n (fun v => (4 : Int) - (if u = v then 4 else 0) - (if G.adj u v then 3 else 0) -
          (if Shell G (fun z => decide (z = u)) 2 v then 1 else 0)) := by
      apply SumFinInt.ext; intro v
      -- Show `Shell {u} 2 v = true ↔ truncDist G u v = 2`!
      have hsh2 : Shell G (fun z => decide (z = u)) 2 v = true ↔ truncDist G u v = 2 := by
        rw [truncDist_eq_two]
        simp only [Shell, Ball, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
                   decide_eq_false_iff_not, existsFin_eq_false, Bool.or_eq_true, existsFin_eq_true]
        constructor
        · rintro ⟨h2, hne_v, hnot1⟩
          have hvu : u ≠ v := fun h => hne_v h.symm
          have hnadj : G.adj u v = false := by
            have hfu := hnot1 u; simp at hfu; exact hfu
          refine ⟨hvu, hnadj, ?_⟩
          rcases h2 with (hv | hex1) | ⟨w, hw1, hwv⟩
          · exact False.elim (hne_v (by simpa using hv))
          · obtain ⟨z, hz1, hz2⟩ := hex1
            have hfz := hnot1 z; simp [hz1, hz2] at hfz
          · rcases hw1 with hwu | ⟨z, hz⟩
            · have hwu' : w = u := by simpa using hwu
              subst hwu'; rw [hwv] at hnadj; cases hnadj
            · simp only [decide_eq_true_eq] at hz
              obtain ⟨hz1, hz2⟩ := hz
              subst hz1; exact ⟨w, hz2, hwv⟩
        · rintro ⟨huv, hnadj, w, huw, hwv⟩
          refine ⟨Or.inr ⟨w, Or.inr ⟨u, by simp [huw]⟩, hwv⟩, fun h => huv h.symm, fun z => ?_⟩
          by_cases hzu : z = u
          · subst hzu; simp [hnadj]
          · simp [hzu]
      unfold girth6D2Int
      by_cases huv : u = v
      · subst huv
        have hs2f : Shell G (fun z => decide (z = u)) 2 u = false := by
          cases h : Shell G (fun z => decide (z = u)) 2 u; rfl
          have ht := hsh2.1 h; rw [truncDist_eq_zero.2 rfl] at ht; omega
        rw [truncDist_eq_zero.2 rfl]; simp [G.loopless, hs2f]
      · cases hadj : G.adj u v
        · cases hs2 : Shell G (fun z => decide (z = u)) 2 v
          · have htd : truncDist G u v = 3 := by
              rcases truncDist_le_three G u v with h | h | h | h
              · exact False.elim (huv (truncDist_eq_zero.1 h))
              · have := truncDist_eq_one.1 h; rw [hadj] at this; cases this
              · have := hsh2.2 h; rw [hs2] at this; cases this
              · exact h
            rw [htd]; simp [huv]
          · have htd := hsh2.1 hs2
            rw [htd]; simp [huv]
        · have hs2f : Shell G (fun z => decide (z = u)) 2 v = false := by
            cases h : Shell G (fun z => decide (z = u)) 2 v; rfl
            have ht := hsh2.1 h; rw [truncDist_eq_one.2 hadj] at ht; omega
          rw [truncDist_eq_one.2 hadj]; simp [huv, hs2f]
    rw [hsplit, SumFinInt.sub, SumFinInt.sub, SumFinInt.sub, SumFinInt.const]
    have hs0 : sumFinInt n (fun v => if u = v then (4 : Int) else 0) = 4 := by
      have heq : sumFinInt n (fun v => if u = v then (4 : Int) else 0) =
          sumFinInt n (fun v => if v = u then (4 : Int) else 0) :=
        SumFinInt.ext (fun v => by by_cases h : v = u; subst h; simp; have h' : u ≠ v := fun e => h e.symm; simp [h, h'])
      rw [heq, SumFinInt.single u 4]
    have hs1 : sumFinInt n (fun v => if G.adj u v then (3 : Int) else 0) = 3 * (d : Int) := by
      have heq : sumFinInt n (fun v => if G.adj u v then (3 : Int) else 0) =
          sumFinInt n (fun v => 3 * (if G.adj u v then (1 : Int) else 0)) :=
        SumFinInt.ext (fun v => by cases G.adj u v <;> simp)
      rw [heq, SumFinInt.mul_left, G.regular u]
    have hs2_le : sumFinInt n (fun v => if Shell G (fun z => decide (z = u)) 2 v then (1 : Int) else 0) ≤
        (d : Int) * ((d : Int) - 1) := by
      have hcard := shell_singleton_card_le G u hd 1
      have hpow : ((d * (d - 1) ^ 1 : Nat) : Int) = (d : Int) * ((d : Int) - 1) := by
        simp only [Nat.pow_one, Int.natCast_mul]
        have : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
        rw [this]
      rw [hpow] at hcard
      exact hcard
    have hdd : (d : Int) * ((d : Int) - 1) = (d : Int) * (d : Int) - (d : Int) := by
      rw [Int.mul_sub, Int.mul_one]
    rw [hs0, hs1]; omega
  -- Sum over `u`:
  have hpair_lb : Q.ofInt ((n : Int) * (4 * (n : Int) - (d : Int) * (d : Int) - 2 * (d : Int) - 4)) ≤q
      sumFinQ n (fun u => sumFinQ n (fun v => Q.ofInt (girth6D2Int G u v))) := by
    have hInt : (n : Int) * (4 * (n : Int) - (d : Int) * (d : Int) - 2 * (d : Int) - 4) ≤
        sumFinInt n (fun u => sumFinInt n (fun v => girth6D2Int G u v)) := by
      have hle := SumFinInt.le hpair_u
      rwa [SumFinInt.const] at hle
    have hQ := q_le_of_int_le hInt
    have hsumQ : sumFinQ n (fun u => sumFinQ n (fun v => Q.ofInt (girth6D2Int G u v))) ≈
        Q.ofInt (sumFinInt n (fun u => sumFinInt n (fun v => girth6D2Int G u v))) :=
      Q.eq_trans (SumFinQ.congr (fun u => Q.eq_symm (SumFinQ.ofInt_sum _))) (Q.eq_symm (SumFinQ.ofInt_sum _))
    exact Q.le_congr (Q.eq_refl _) (Q.eq_symm hsumQ) hQ
  -- Exact edge sum: on every edge `u ~ v`, `girth6D2Int G u v = 1`, so `Σ_{u~v} d² = n d`!
  have hedge_Q : sumFinQ n (fun u => sumFinQ n (fun v =>
      if G.adj u v then Q.ofInt (girth6D2Int G u v) else 0)) ≈ Q.ofInt ((n : Int) * (d : Int)) := by
    have p1 : sumFinQ n (fun u => sumFinQ n (fun v =>
        if G.adj u v then Q.ofInt (girth6D2Int G u v) else 0)) ≈
        sumFinQ n (fun u => sumFinQ n (fun v => Q.ofInt (if G.adj u v then 1 else 0))) :=
      SumFinQ.congr (fun u => SumFinQ.congr (fun v => by
        cases huv : G.adj u v
        · exact Q.eq_refl 0
        · unfold girth6D2Int; simp [truncDist_eq_one.2 huv]; exact Q.eq_refl _))
    have p2 : sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then (1 : Int) else 0)) =
        (n : Int) * (d : Int) := by
      rw [SumFinInt.ext (fun u => G.regular u), SumFinInt.const]
    exact Q.eq_trans p1 (Q.eq_trans (SumFinQ.congr (fun u => Q.eq_symm (SumFinQ.ofInt_sum _)))
      (Q.eq_trans (Q.eq_symm (SumFinQ.ofInt_sum _)) (by rw [p2]; exact Q.eq_refl _)))
  -- Combine and cancel `n * d > 0`!
  have hchain := Q.le_trans (Q.mul_le_mul_of_nonneg_left hpair_lb (q_nonneg_ofNat d)) h1
  have hl_eq : Q.ofNat d * Q.ofInt ((n : Int) * (4 * (n : Int) - (d : Int) * (d : Int) - 2 * (d : Int) - 4)) ≈
      Q.ofInt ((n : Int) * (d : Int)) * Q.ofInt (4 * (n : Int) - (d : Int) * (d : Int) - 2 * (d : Int) - 4) := by
    have hmul : (d : Int) * ((n : Int) * (4 * (n : Int) - (d : Int) * (d : Int) - 2 * (d : Int) - 4)) =
        ((n : Int) * (d : Int)) * (4 * (n : Int) - (d : Int) * (d : Int) - 2 * (d : Int) - 4) := by ac_rfl
    exact Q.eq_trans (Q.eq_symm (Q.ofInt_mul _ _)) (by rw [hmul]; exact Q.ofInt_mul _ _)
  have hr_eq : (γ * Q.ofNat n) * sumFinQ n (fun u => sumFinQ n (fun v =>
      if G.adj u v then Q.ofInt (girth6D2Int G u v) else 0)) ≈
      Q.ofInt ((n : Int) * (d : Int)) * (γ * Q.ofNat n) :=
    Q.eq_trans (Q.mul_congr (Q.eq_refl _) hedge_Q) (Q.mul_comm _ _)
  have hnd_pos : (0 : Q) <q Q.ofInt ((n : Int) * (d : Int)) := by
    rw [Q.pos_iff]; simp only [Q.ofInt_num]; exact Int.mul_pos (by omega) (by omega)
  exact Q.le_of_mul_le_mul_left (Q.le_congr hl_eq hr_eq hchain) hnd_pos

/-! ### Theorem 5D: Unconditional Strict Separation Between `CAT(0)` and Linear `ℓ₂` / Cheeger -/

/-- **THEOREM 5D (Unconditional Strict Separation `γ_CAT(0) > γ_ℓ₂` on High-Girth Expanders):**
For EVERY `d`-regular graph `G` (`d ≥ 1`) of girth `≥ 6` with spectral bound `2 λ₂ ≤ d` and `n ≥ d² + 2d + 4`:
1. `HasLinearPoincare G 2` (linear `ℓ₂` Poincaré constant `γ_ℓ₂(G) ≤ 2`),
2. `∀ S, 2 |S| ≤ n → d · |S| ≤ 4 · e(S, S^c)` (Cheeger expansion `h(G) ≥ d / 4`),
3. **YET** for EVERY `γ` with `HasCat0Poincare G γ`, `3 ≤ γ` (and in particular `¬ HasCat0Poincare G 2`)! -/
theorem cat0_ramanujan_strict_separation (G : RegGraph n d) (hd : 1 ≤ d)
    (hg : HasGirthAtLeast6 G) {lam2 : Q} (hup : HasUpperSpectralBound G lam2)
    (hspec : (Q.ofInt 2) * lam2 ≤q Q.ofNat d)
    (hn_large : (d : Int) * (d : Int) + 2 * (d : Int) + 4 ≤ (n : Int)) :
    HasLinearPoincare G 2 ∧
    (∀ S : Fin n → Bool, 2 * cardInt S ≤ (n : Int) → Q.ofNat d * cardQ S ≤q (Q.ofInt 4) * cutEdgesQ G S) ∧
    (∀ γ : Q, HasCat0Poincare G γ → (3 : Q) ≤q γ) ∧
    ¬ HasCat0Poincare G 2 := by
  have hn : 0 < n := by
    have : 0 ≤ (d : Int) * (d : Int) := Int.mul_nonneg (by omega) (by omega)
    omega
  -- 1. Linear Poincaré constant `γ_ℓ₂ ≤ 2`:
  have hlin : HasLinearPoincare G 2 := by
    -- Since `2 lam2 ≤ d`, `d ≤ 2 (d - lam2)`, so `d / (d - lam2) ≤ 2`!
    have h2pos : (0 : Q) <q Q.ofInt 2 := by rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
    have hgap_ge : Q.ofNat d ≤q (Q.ofInt 2) * (Q.ofNat d - lam2) := by
      have h1 : (Q.ofInt 2) * (Q.ofNat d - lam2) ≈ (Q.ofInt 2) * Q.ofNat d - (Q.ofInt 2) * lam2 :=
        Q.left_distrib_sub _ _ _
      have h2 : Q.ofNat d ≈ (Q.ofInt 2) * Q.ofNat d - Q.ofNat d :=
        Q.eq_trans (Q.eq_symm (Q.add_zero _))
          (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.add_neg (Q.ofNat d))))
            (Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _))
              (Q.sub_congr (Q.eq_symm (Q.two_mul _)) (Q.eq_refl _))))
      exact Q.le_congr (Q.eq_symm h2) (Q.eq_symm h1)
        (Q.add_le_add_left (Q.neg_le_neg hspec) ((Q.ofInt 2) * Q.ofNat d))
    have hgap_pos : (0 : Q) <q Q.ofNat d - lam2 := by
      have hd_pos : (0 : Q) <q Q.ofNat d := by rw [Q.pos_iff]; simp only [Q.ofNat_num]; omega
      have hlt : (Q.ofInt 2) * 0 <q (Q.ofInt 2) * (Q.ofNat d - lam2) :=
        Q.lt_of_le_of_lt (Q.le_of_eq (Q.mul_zero _)) (Q.lt_of_lt_of_le hd_pos hgap_ge)
      cases Q.lt_or_le 0 (Q.ofNat d - lam2) with
      | inl h => exact h
      | inr hle =>
        have hbad := Q.mul_le_mul_of_nonneg_left hle (Q.le_of_lt h2pos)
        exact False.elim (Q.not_lt_of_le hbad hlt)
    have hlam_lt : lam2 <q Q.ofNat d := by
      -- Direct integer check on `0 < d - lam2`:
      rw [Q.pos_iff] at hgap_pos
      unfold Q.lt
      simp only [Q.sub_num, Q.ofNat_num, Q.ofNat_denI, Int.mul_one] at hgap_pos ⊢
      omega
    have hlin_exact := spectral_gap_implies_linear_poincare G hn hup hlam_lt
    -- Bound `d * invPos(d - lam2) ≤ 2`!
    have hγ_le : Q.ofNat d * invPos (Q.ofNat d - lam2) (by
        rw [Q.pos_iff]
        unfold Q.lt at hlam_lt
        simp only [Q.sub_num, Q.ofNat_num, Q.ofNat_denI, Int.mul_one] at hlam_lt ⊢
        omega) ≤q 2 := by
      have hm := Q.mul_le_mul_of_nonneg_right hgap_ge (Q.le_of_lt (invPos_pos hgap_pos))
      have hr : ((Q.ofInt 2) * (Q.ofNat d - lam2)) * invPos (Q.ofNat d - lam2) hgap_pos ≈ 2 :=
        Q.eq_trans (Q.mul_assoc _ _ _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (mul_invPos hgap_pos)) (Q.mul_one _))
      exact Q.le_congr (Q.eq_refl _) hr hm
    intro f
    have hf := hlin_exact f
    have hmul_le := Q.mul_le_mul_of_nonneg_right
      (Q.mul_le_mul_of_nonneg_right hγ_le (q_nonneg_ofNat n)) (dirichletSumQ_nonneg G f)
    exact Q.le_trans hf hmul_le
  -- 2. Cheeger expansion `h(G) ≥ d / 4`:
  have hcheeg : ∀ S : Fin n → Bool, 2 * cardInt S ≤ (n : Int) →
      Q.ofNat d * cardQ S ≤q (Q.ofInt 4) * cutEdgesQ G S := by
    intro S hS
    have hlow := cheeger_lower_bound G hn hup S hS
    -- `d * |S| ≤ 2 (d - lam2) * |S| ≤ 4 e(S, S^c)`!
    have hgap_ge : Q.ofNat d ≤q (Q.ofInt 2) * (Q.ofNat d - lam2) := by
      have h1 : (Q.ofInt 2) * (Q.ofNat d - lam2) ≈ (Q.ofInt 2) * Q.ofNat d - (Q.ofInt 2) * lam2 :=
        Q.left_distrib_sub _ _ _
      have h2 : Q.ofNat d ≈ (Q.ofInt 2) * Q.ofNat d - Q.ofNat d :=
        Q.eq_trans (Q.eq_symm (Q.add_zero _))
          (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.add_neg (Q.ofNat d))))
            (Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _))
              (Q.sub_congr (Q.eq_symm (Q.two_mul _)) (Q.eq_refl _))))
      exact Q.le_congr (Q.eq_symm h2) (Q.eq_symm h1)
        (Q.add_le_add_left (Q.neg_le_neg hspec) ((Q.ofInt 2) * Q.ofNat d))
    have hm1 := Q.mul_le_mul_of_nonneg_right hgap_ge (cardQ_nonneg S)
    have hm2 := Q.mul_le_mul_of_nonneg_left hlow (by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; omega : (0 : Q) ≤q Q.ofInt 2)
    have h4 : (Q.ofInt 2) * ((Q.ofInt 2) * cutEdgesQ G S) ≈ (Q.ofInt 4) * cutEdgesQ G S :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.mul_congr (Q.eq_symm (Q.ofInt_mul 2 2)) (Q.eq_refl _))
    exact Q.le_trans (Q.le_congr (Q.eq_refl _) (Q.mul_assoc _ _ _) hm1) (Q.le_congr (Q.eq_refl _) h4 hm2)
  -- 3. `CAT(0)` lower bound `γ ≥ 3` from `girth6_cone_cat0_lower_bound`!
  have hcat_ge3 : ∀ γ : Q, HasCat0Poincare G γ → (3 : Q) ≤q γ := by
    intro γ hcat
    have hlb := girth6_cone_cat0_lower_bound G hn hd hg hcat
    have h3n_le : (3 : Q) * Q.ofNat n ≤q Q.ofInt (4 * (n : Int) - (d : Int) * (d : Int) - 2 * (d : Int) - 4) := by
      change Q.ofNat 3 * Q.ofNat n ≤q _
      unfold Q.le
      simp only [Q.mul_num, Q.mul_denI, Q.ofNat_num, Q.ofNat_denI, Q.ofInt_num, Q.ofInt_denI, Int.mul_one]
      omega
    have hn_pos : (0 : Q) <q Q.ofNat n := by rw [Q.pos_iff]; simp only [Q.ofNat_num]; omega
    exact Q.le_of_mul_le_mul_right (Q.le_trans h3n_le hlb) hn_pos
  have hnot2 : ¬ HasCat0Poincare G 2 := fun h2 => by
    have h32 := hcat_ge3 2 h2
    change Q.ofNat 3 ≤q Q.ofNat 2 at h32
    unfold Q.le at h32; simp only [Q.ofNat_num, Q.ofNat_denI, Int.mul_one] at h32; omega
  exact ⟨hlin, hcheeg, hcat_ge3, hnot2⟩

/-! ### Theorem 5E: Universal Moore-Bound Ball-Exclusion `CAT(0)` Lower Bound (Asymptotic `Ω(g²)` Divergence) -/

/-- **THEOREM 5E (Universal Moore-Bound Ball-Exclusion `CAT(0)` Lower Bound):**
For EVERY `d`-regular graph `G` (`n > 0`, `d ≥ 1`), EVERY radius `t : Nat`, EVERY threshold `C ≥ 0`,
and EVERY `Cat0Space X` + map `f : Fin n → X` that is:
1. 1-Lipschitz on edges (`∀ u v, G.adj u v = true → d2 (f u) (f v) ≤ 1`), and
2. `C`-separated outside distance `t` (`∀ u v, Ball G {u} t v = false → C ≤ d2 (f u) (f v)`),
for EVERY `γ` with `HasCat0Poincare G γ`:
`C · (n - mooreBound d t) ≤ γ · n`!
(In particular, on any high-girth Ramanujan family with girth `g = Θ(log n)` and `CAT(0)` cone/building
metric of radius `t = Θ(g)` and separation `C = Θ(g²)` with `mooreBound d t ≤ n / 2`, this proves
`γ_CAT(0)(G) ≥ C / 2 = Ω(g²) = Ω((log n)²)`, whereas `h(G) = Θ(d)` and `γ_ℓ₂(G) = O(1)` remain bounded!) -/
theorem cat0_ball_exclusion_lower_bound (G : RegGraph n d) (hn : 0 < n) (hd : 1 ≤ d)
    (t : Nat) {C : Q} (hC_nn : (0 : Q) ≤q C)
    (X : Type) [Cat0Space X] (f : Fin n → X)
    (hlip : ∀ u v : Fin n, G.adj u v = true → Cat0Space.d2 (f u) (f v) ≤q 1)
    (hsep : ∀ u v : Fin n, Ball G (fun z => decide (z = u)) t v = false → C ≤q Cat0Space.d2 (f u) (f v))
    {γ : Q} (hcat : HasCat0Poincare G γ) :
    C * Q.ofInt ((n : Int) - (mooreBound d t : Int)) ≤q γ * Q.ofNat n := by
  have h1 := hcat X f
  -- 1. Lower bound `Σ_v d2(f u, f v) ≥ C * (n - mooreBound d t)` for every `u`!
  have hpair_u : ∀ u : Fin n,
      C * Q.ofInt ((n : Int) - (mooreBound d t : Int)) ≤q
      sumFinQ n (fun v => Cat0Space.d2 (f u) (f v)) := by
    intro u
    let B := Ball G (fun z => decide (z = u)) t
    have hpt : sumFinQ n (fun v => if B v then (0 : Q) else C) ≤q
        sumFinQ n (fun v => Cat0Space.d2 (f u) (f v)) :=
      SumFinQ.le (fun v => by
        cases hbv : B v
        · exact hsep u v hbv
        · exact Cat0Space.d2_nonneg (f u) (f v))
    have hcnt : sumFinQ n (fun v => if B v then (0 : Q) else C) ≈
        C * (Q.ofNat n - cardQ B) := by
      have p1 : sumFinQ n (fun v => if B v then (0 : Q) else C) ≈
          sumFinQ n (fun v => C * (1 - indQ B v)) :=
        SumFinQ.congr (fun v => by
          unfold indQ; cases B v
          · exact Q.eq_symm (Q.eq_trans (Q.mul_congr (Q.eq_refl C) (Q.sub_zero 1)) (Q.mul_one C))
          · exact Q.eq_symm (Q.eq_trans (Q.mul_congr (Q.eq_refl C) (Q.sub_self 1)) (Q.mul_zero C)))
      have p2 : sumFinQ n (fun v => (1 : Q) - indQ B v) ≈ Q.ofNat n - cardQ B :=
        Q.eq_trans (SumFinQ.sub (fun _ => (1 : Q)) (indQ B))
          (Q.sub_congr (Q.eq_trans (SumFinQ.const n 1) (Q.mul_one _)) (sumFinQ_indQ_eq_cardQ B))
      exact Q.eq_trans p1 (Q.eq_trans (SumFinQ.mul_left C _) (Q.mul_congr (Q.eq_refl C) p2))
    have hmoore : Q.ofInt ((n : Int) - (mooreBound d t : Int)) ≤q Q.ofNat n - cardQ B := by
      have hm := ball_singleton_card_le_moore G u hd t
      have hcard : cardQ B ≈ Q.ofInt (cardInt B) := cardQ_eq_ofInt B
      have hsub : Q.ofNat n - cardQ B ≈ Q.ofInt ((n : Int) - cardInt B) :=
        Q.eq_trans (Q.sub_congr (Q.eq_refl _) hcard) (Q.eq_symm (Q.ofInt_sub _ _))
      exact Q.le_congr (Q.eq_refl _) (Q.eq_symm hsub) (q_le_of_int_le (by dsimp only [B]; omega))
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hmoore hC_nn)
      (Q.le_congr hcnt (Q.eq_refl _) hpt)
  have hpair_tot : Q.ofNat n * (C * Q.ofInt ((n : Int) - (mooreBound d t : Int))) ≤q
      sumFinQ n (fun u => sumFinQ n (fun v => Cat0Space.d2 (f u) (f v))) :=
    Q.le_congr (SumFinQ.const n _) (Q.eq_refl _) (SumFinQ.le hpair_u)
  -- 2. Upper bound `Σ_{u~v} d2(f u, f v) ≤ n * d`!
  have hedge_ub : sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then Cat0Space.d2 (f u) (f v) else 0)) ≤q
      Q.ofInt ((n : Int) * (d : Int)) := by
    have hpt : sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then Cat0Space.d2 (f u) (f v) else 0)) ≤q
        sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then (1 : Q) else 0)) :=
      SumFinQ.le (fun u => SumFinQ.le (fun v => by
        cases huv : G.adj u v
        · exact Q.le_refl 0
        · exact hlip u v huv))
    have hsum1 : sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then (1 : Q) else 0)) ≈
        Q.ofInt ((n : Int) * (d : Int)) :=
      Q.eq_trans (SumFinQ.congr (fun u => regularQ G u))
        (Q.eq_trans (SumFinQ.const n (Q.ofNat d)) (Q.eq_symm (Q.ofInt_mul _ _)))
    exact Q.le_congr (Q.eq_refl _) hsum1 hpt
  -- 3. Combine with `0 <= γ * n`, established by testing the singleton indicator `1_{v0}` in `cat0_poincare_cheeger_sharp`.
  have hγ_nn : (0 : Q) ≤q γ * Q.ofNat n := by
    -- Pick vertex `v0 = ⟨0, hn⟩`; then `1_S` for `S = {v0}` has `|S| = 1`, `n - |S| = n - 1 ≥ d ≥ 1`, `cutEdgesQ = d`!
    let v0 : Fin n := ⟨0, hn⟩
    let S0 : Fin n → Bool := fun x => decide (x = v0)
    have hsh := cat0_poincare_cheeger_sharp G hcat S0
    have hcut_pos : (0 : Q) <q cutEdgesQ G S0 := by
      -- `cutEdgesInt G {v0} = d`!
      have hce : cutEdgesInt G S0 = (d : Int) := by
        unfold cutEdgesInt edgeCountInt compl
        have h1 : sumFinInt n (fun u => sumFinInt n (fun v =>
            if S0 u && !S0 v && G.adj u v then (1 : Int) else 0)) =
            sumFinInt n (fun u => if u = v0 then (d : Int) else 0) := by
          apply SumFinInt.ext; intro u
          by_cases hu : u = v0
          · subst hu
            simp only [ite_true]
            rw [← G.regular v0]
            apply SumFinInt.ext; intro v
            by_cases hv : v = v0
            · subst hv; simp [G.loopless]
            · simp [S0, hv]
          · simp only [S0, hu, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
            exact SumFinInt.zero n
        rw [h1, SumFinInt.single v0 (d : Int)]
      unfold cutEdgesQ
      rw [hce]
      rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
    have hl_nn : (0 : Q) ≤q Q.ofNat d * (cardQ S0 * (Q.ofNat n - cardQ S0)) := by
      have hc1 : cardQ S0 ≈ 1 := by
        have h1 : cardInt S0 = 1 := by
          unfold cardInt indInt
          have heq : sumFinInt n (fun x => if S0 x then (1 : Int) else 0) =
              sumFinInt n (fun x => if x = v0 then (1 : Int) else 0) :=
            SumFinInt.ext (fun x => by dsimp only [S0]; by_cases h : x = v0 <;> simp [h])
          rw [heq, SumFinInt.single v0 1]
        exact Q.eq_trans (cardQ_eq_ofInt S0) (by rw [h1]; exact Q.eq_refl 1)
      have hsub_nn : (0 : Q) ≤q Q.ofNat n - cardQ S0 :=
        Q.le_congr (Q.eq_refl 0) (Q.sub_congr (Q.eq_refl _) (Q.eq_symm hc1))
          (by unfold Q.le; simp only [Q.zero_num, Q.zero_denI, Q.sub_num, Q.sub_denI, Q.ofNat_num,
                Q.ofNat_denI, Q.one_num, Q.one_denI, Int.mul_one]; omega)
      exact Q.mul_nonneg (q_nonneg_ofNat d) (Q.mul_nonneg (cardQ_nonneg S0) hsub_nn)
    have hprod_nn := Q.le_trans hl_nn hsh
    exact Q.le_of_mul_le_mul_right (Q.le_congr (Q.eq_symm (Q.zero_mul _)) (Q.eq_refl _) hprod_nn) hcut_pos
  have hchain := Q.le_trans (Q.mul_le_mul_of_nonneg_left hpair_tot (q_nonneg_ofNat d))
    (Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left hedge_ub hγ_nn))
  have hl_eq : Q.ofNat d * (Q.ofNat n * (C * Q.ofInt ((n : Int) - (mooreBound d t : Int)))) ≈
      Q.ofInt ((n : Int) * (d : Int)) * (C * Q.ofInt ((n : Int) - (mooreBound d t : Int))) := by
    have hnd : Q.ofNat d * Q.ofNat n ≈ Q.ofInt ((n : Int) * (d : Int)) :=
      Q.eq_trans (Q.mul_comm _ _) (Q.eq_symm (Q.ofInt_mul _ _))
    exact Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.mul_congr hnd (Q.eq_refl _))
  have hr_eq : (γ * Q.ofNat n) * Q.ofInt ((n : Int) * (d : Int)) ≈
      Q.ofInt ((n : Int) * (d : Int)) * (γ * Q.ofNat n) := Q.mul_comm _ _
  have hnd_pos : (0 : Q) <q Q.ofInt ((n : Int) * (d : Int)) := by
    rw [Q.pos_iff]; simp only [Q.ofInt_num]; exact Int.mul_pos (by omega) (by omega)
  exact Q.le_of_mul_le_mul_left (Q.le_congr hl_eq hr_eq hchain) hnd_pos

end RegGraph
end UniversalExpander
