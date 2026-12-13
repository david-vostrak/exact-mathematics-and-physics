/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicDiscrete.Farkas
---------------------
Pillars 11 & 14 — Finite-Support Rational Farkas Weak Duality, Infeasibility
Refutation, and Linear Programming Strong-Duality Certificates (zero Hahn–Banach,
zero Separation Theorem, zero Choice!).
All proofs compile with literal empty axiom set `[]`.
-/

import AtomicRat
import AtomicMatrix

namespace AtomicDiscrete

open AtomicRat
open AtomicMatrix

/-- Exact Farkas Equality Duality:
    if `A^T y = c` on `n`, then for EVERY `x`, `y^T (A x) = c^T x`. -/
theorem farkas_duality_eq {m n : Nat} {A : Mat} {y c : Vec}
    (hdual : VecEq n (matVecRect n m (transpose A) y) c) (x : Vec) :
    Q.Eq (dot m y (matVecRect m n A x)) (dot n c x) :=
  Q.eq_trans (dot_matVecRect_eq_dot_transpose m n A y x)
    (dot_congr hdual (fun _ _ => Q.eq_refl _))

/-- Finite-Support Rational Farkas Weak Duality (Pillars 11, 14):
    if `A^T y ≤ c` on `n`, then for EVERY `x ≥ 0` on `n`, `y^T (A x) ≤ c^T x`. -/
theorem farkas_weak_duality {m n : Nat} {A : Mat} {y c : Vec}
    (hdual : ∀ j, j < n → Q.Le (matVecRect n m (transpose A) y j) (c j))
    {x : Vec} (hx : IsNonnegVec n x) :
    Q.Le (dot m y (matVecRect m n A x)) (dot n c x) :=
  Q.le_congr (Q.eq_symm (dot_matVecRect_eq_dot_transpose m n A y x)) (Q.eq_refl _)
    (dot_le_of_nonneg_right hx hdual)

/-- Constructive Rational Farkas Infeasibility Certificate:
    if `y ≥ 0` on `m`, `A^T y ≥ 0` on `n`, and `y^T b < 0`, then NO nonnegative
    vector `x ≥ 0` can satisfy `A x ≤ b` (pure constructive refutation, zero Choice). -/
theorem farkas_infeasibility_cert {m n : Nat} {A : Mat} {b y : Vec}
    (hy : IsNonnegVec m y)
    (hATy : ∀ j, j < n → Q.Le Q.zero (matVecRect n m (transpose A) y j))
    (hyb : Q.Lt (dot m y b) Q.zero) :
    ∀ x : Vec, IsNonnegVec n x → (∀ i, i < m → Q.Le (matVecRect m n A x i) (b i)) → False := by
  intro x hx hAx
  have h1 : Q.Le Q.zero (dot n (matVecRect n m (transpose A) y) x) :=
    dot_nonneg_of_nonneg hATy hx
  have h2 : Q.Le (dot m y (matVecRect m n A x)) (dot m y b) :=
    dot_le_of_nonneg_left hy hAx
  have h3 : Q.Le Q.zero (dot m y b) :=
    Q.le_trans (Q.le_congr (Q.eq_refl Q.zero) (Q.eq_symm (dot_matVecRect_eq_dot_transpose m n A y x)) h1) h2
  exact Q.not_lt_of_ge h3 hyb

/-- Constructive LP Strong-Duality Optimality Certificate (Primal-Dual Witness):
    if primal `x ≥ 0` satisfies `A x ≥ b`, dual `y ≥ 0` satisfies `A^T y ≤ c`, and
    zero duality gap `c^T x = b^T y` holds, then `x` is globally primal-optimal and
    `y` is globally dual-optimal over all rational feasible solutions. -/
theorem lp_strong_duality_cert {m n : Nat} {A : Mat} {b c x y : Vec}
    (hx : IsNonnegVec n x)
    (hAx : ∀ i, i < m → Q.Le (b i) (matVecRect m n A x i))
    (hy : IsNonnegVec m y)
    (hATy : ∀ j, j < n → Q.Le (matVecRect n m (transpose A) y j) (c j))
    (hgap : Q.Eq (dot n c x) (dot m b y)) :
    (∀ x' : Vec, IsNonnegVec n x' → (∀ i, i < m → Q.Le (b i) (matVecRect m n A x' i)) →
      Q.Le (dot n c x) (dot n c x')) ∧
    (∀ y' : Vec, IsNonnegVec m y' → (∀ j, j < n → Q.Le (matVecRect n m (transpose A) y' j) (c j)) →
      Q.Le (dot m b y') (dot m b y)) := by
  constructor
  · intro x' hx' hAx'
    have hweak : Q.Le (dot m y b) (dot n c x') :=
      Q.le_trans (dot_le_of_nonneg_left hy hAx') (farkas_weak_duality hATy hx')
    exact Q.le_congr (Q.eq_trans (dot_comm m y b) (Q.eq_symm hgap)) (Q.eq_refl _) hweak
  · intro y' hy' hATy'
    have hweak : Q.Le (dot m y' b) (dot n c x) :=
      Q.le_trans (dot_le_of_nonneg_left hy' hAx) (farkas_weak_duality hATy' hx)
    exact Q.le_congr (dot_comm m y' b) hgap hweak

end AtomicDiscrete
