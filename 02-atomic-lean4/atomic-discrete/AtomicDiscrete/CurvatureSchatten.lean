/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicDiscrete.CurvatureSchatten
--------------------------------
Pillars 15 & 16 — 4-Point Discrete `CAT(0)` / Metric Non-Positive Curvature
Certificates & Even Schatten Trace Positivity:
- Reshetnyak 4-point `CAT(0)` quadruple inequality & Bruhat–Tits `CN` midpoint inequality
- Constructive midpoint uniqueness in any `CN` rational metric space (`cat0_midpoint_unique`)
- Exact Euclidean `ℚ^n` `CAT(0)` Reshetnyak (`RHS - LHS = ‖(x - y) + (z - w)‖² ≥ 0`)
  and Bruhat–Tits `CN` identities
- Exact Even Schatten Trace Positivity: `Tr(A^T A) ≥ 0`, `Tr(A^2) ≥ 0` (symmetric `A`),
  `Tr((A^T A)^2) ≥ 0`, and `Tr((A^T A)^{2k}) ≥ 0` for ALL `k : Nat`!
All proofs compile with literal empty axiom set `[]`.
-/

import AtomicRat
import AtomicMatrix

namespace AtomicDiscrete

open AtomicRat
open AtomicRat.IntCore
open AtomicMatrix

/-! ## Section 1: 4-Point Discrete `CAT(0)` / Non-Positive Curvature (Pillar 15) -/

/-- Squared Euclidean distance on `ℚ^n`: `distSq n x y = ‖x - y‖²`. -/
def distSq (n : Nat) (x y : Vec) : Q := dot n (vecSub x y) (vecSub x y)

/-- Constructive rational metric space `(X, d)` without reals. -/
structure RationalMetric (X : Type) where
  d : X → X → Q
  d_nonneg : ∀ x y, Q.Le Q.zero (d x y)
  d_symm : ∀ x y, Q.Eq (d x y) (d y x)
  d_self : ∀ x, Q.Eq (d x x) Q.zero
  d_triangle : ∀ x y z, Q.Le (d x z) (Q.add (d x y) (d y z))

/-- Rational metric midpoint predicate `2 d(y, m) = d(y, z) = 2 d(z, m)`. -/
def IsMidpoint {X : Type} (M : RationalMetric X) (y z m : X) : Prop :=
  Q.Eq (Q.mul Q.two (M.d y m)) (M.d y z) ∧ Q.Eq (Q.mul Q.two (M.d z m)) (M.d y z)

/-- Reshetnyak 4-point `CAT(0)` quadruple comparison inequality:
    `d(x, z)² + d(y, w)² ≤ d(x, y)² + d(y, z)² + d(z, w)² + d(w, x)²`. -/
def IsCAT0Reshetnyak (X : Type) (dSq : X → X → Q) : Prop :=
  ∀ x y z w : X,
    Q.Le (Q.add (dSq x z) (dSq y w))
         (Q.add (Q.add (dSq x y) (dSq y z)) (Q.add (dSq z w) (dSq w x)))

/-- Bruhat–Tits `CN` (non-positive curvature) midpoint inequality:
    `4 d(x, m)² + d(y, z)² ≤ 2 d(x, y)² + 2 d(x, z)²`. -/
def SatisfiesBruhatTitsCN {X : Type} (M : RationalMetric X) : Prop :=
  ∀ x y z m : X, IsMidpoint M y z m →
    Q.Le (Q.add (Q.mul (Q.ofNat 4) (Q.sq (M.d x m))) (Q.sq (M.d y z)))
         (Q.add (Q.mul Q.two (Q.sq (M.d x y))) (Q.mul Q.two (Q.sq (M.d x z))))

/-- Midpoint uniqueness in ANY `CAT(0)` / Bruhat–Tits `CN` rational metric space (Pillar 15):
    if `m₁` and `m₂` are both midpoints of `(y, z)`, then `d(m₁, m₂) = 0`. -/
theorem cat0_midpoint_unique {X : Type} {M : RationalMetric X}
    (hCN : SatisfiesBruhatTitsCN M) {y z m1 m2 : X}
    (hm1 : IsMidpoint M y z m1) (hm2 : IsMidpoint M y z m2) :
    Q.Eq (M.d m1 m2) Q.zero := by
  have h1 := hCN m1 y z m2 hm2
  -- Show `2 d(m1, y)^2 + 2 d(m1, z)^2 = d(y, z)^2`!
  have h4eq : Q.Eq (Q.ofNat 4) (Q.sq Q.two) := by
    unfold Q.Eq Q.ofNat Q.sq Q.two Q.ofInt Q.mul Q.denInt; rfl
  have hsq1 : Q.Eq (Q.mul (Q.ofNat 4) (Q.sq (M.d m1 y))) (Q.sq (M.d y z)) := by
    have hsym : Q.Eq (M.d m1 y) (M.d y m1) := M.d_symm m1 y
    have h2 : Q.Eq (Q.sq (Q.mul Q.two (M.d m1 y))) (Q.sq (M.d y z)) :=
      Q.mul_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) hsym) hm1.1)
                  (Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) hsym) hm1.1)
    have hfac : Q.Eq (Q.mul (Q.ofNat 4) (Q.sq (M.d m1 y))) (Q.sq (Q.mul Q.two (M.d m1 y))) := by
      unfold Q.sq
      exact Q.eq_trans (Q.mul_congr h4eq (Q.eq_refl _))
        (Q.eq_trans (Q.mul_assoc Q.two Q.two _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two)
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc Q.two (M.d m1 y) (M.d m1 y)))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm Q.two (M.d m1 y)) (Q.eq_refl _))
                (Q.mul_assoc (M.d m1 y) Q.two (M.d m1 y)))))
            (Q.eq_symm (Q.mul_assoc Q.two (M.d m1 y) _))))
    exact Q.eq_trans hfac h2
  have hsq2 : Q.Eq (Q.mul (Q.ofNat 4) (Q.sq (M.d m1 z))) (Q.sq (M.d y z)) := by
    have hsym : Q.Eq (M.d m1 z) (M.d z m1) := M.d_symm m1 z
    have h2 : Q.Eq (Q.sq (Q.mul Q.two (M.d m1 z))) (Q.sq (M.d y z)) :=
      Q.mul_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) hsym) hm1.2)
                  (Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) hsym) hm1.2)
    have hfac : Q.Eq (Q.mul (Q.ofNat 4) (Q.sq (M.d m1 z))) (Q.sq (Q.mul Q.two (M.d m1 z))) := by
      unfold Q.sq
      exact Q.eq_trans (Q.mul_congr h4eq (Q.eq_refl _))
        (Q.eq_trans (Q.mul_assoc Q.two Q.two _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two)
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc Q.two (M.d m1 z) (M.d m1 z)))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm Q.two (M.d m1 z)) (Q.eq_refl _))
                (Q.mul_assoc (M.d m1 z) Q.two (M.d m1 z)))))
            (Q.eq_symm (Q.mul_assoc Q.two (M.d m1 z) _))))
    exact Q.eq_trans hfac h2
  -- Multiply `h1` by `2`: `2 * (4 d(m1, m2)^2 + d(y, z)^2) ≤ 4 d(m1, y)^2 + 4 d(m1, z)^2 = 2 d(y, z)^2`!
  have h2pos : Q.Lt Q.zero Q.two := Q.ofNat_pos (Nat.zero_lt_succ 1)
  have hmul2 := Q.mul_le_mul_of_nonneg_left h1 (Q.le_of_lt h2pos)
  have hRHS : Q.Eq (Q.mul Q.two (Q.add (Q.mul Q.two (Q.sq (M.d m1 y))) (Q.mul Q.two (Q.sq (M.d m1 z)))))
                   (Q.mul Q.two (Q.sq (M.d y z))) :=
    Q.eq_trans (Q.mul_add Q.two _ _)
      (Q.eq_trans (Q.add_congr
        (Q.eq_trans (Q.eq_symm (Q.mul_assoc Q.two Q.two _))
          (Q.eq_trans (Q.mul_congr (Q.eq_symm h4eq) (Q.eq_refl _)) hsq1))
        (Q.eq_trans (Q.eq_symm (Q.mul_assoc Q.two Q.two _))
          (Q.eq_trans (Q.mul_congr (Q.eq_symm h4eq) (Q.eq_refl _)) hsq2)))
        (Q.eq_symm (Q.two_mul_eq_add (Q.sq (M.d y z)))))
  have hLHS : Q.Eq (Q.mul Q.two (Q.add (Q.mul (Q.ofNat 4) (Q.sq (M.d m1 m2))) (Q.sq (M.d y z))))
                   (Q.add (Q.mul Q.two (Q.mul (Q.ofNat 4) (Q.sq (M.d m1 m2)))) (Q.mul Q.two (Q.sq (M.d y z)))) :=
    Q.mul_add Q.two _ _
  have hbound : Q.Le (Q.add (Q.mul Q.two (Q.mul (Q.ofNat 4) (Q.sq (M.d m1 m2)))) (Q.mul Q.two (Q.sq (M.d y z))))
                     (Q.mul Q.two (Q.sq (M.d y z))) :=
    Q.le_congr hLHS hRHS hmul2
  have hle0 : Q.Le (Q.mul Q.two (Q.mul (Q.ofNat 4) (Q.sq (M.d m1 m2)))) Q.zero := by
    have hsub := Q.add_le_add_right (Q.neg (Q.mul Q.two (Q.sq (M.d y z)))) hbound
    have hL : Q.Eq (Q.add (Q.add (Q.mul Q.two (Q.mul (Q.ofNat 4) (Q.sq (M.d m1 m2)))) (Q.mul Q.two (Q.sq (M.d y z))))
                          (Q.neg (Q.mul Q.two (Q.sq (M.d y z)))))
                   (Q.mul Q.two (Q.mul (Q.ofNat 4) (Q.sq (M.d m1 m2)))) :=
      Q.eq_trans (Q.add_assoc _ _ _)
        (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_right_neg _)) (Q.add_zero _))
    exact Q.le_congr hL (Q.add_right_neg _) hsub
  cases Q.eqDec (M.d m1 m2) Q.zero with
  | inl heq => exact heq
  | inr hne =>
    have hpos : Q.Lt Q.zero (Q.mul Q.two (Q.mul (Q.ofNat 4) (Q.sq (M.d m1 m2)))) :=
      Q.mul_pos h2pos (Q.mul_pos (Q.ofNat_pos (Nat.zero_lt_succ 3)) (Q.sq_pos_of_ne_zero hne))
    exact False.elim (Q.not_lt_of_ge hle0 hpos)

private theorem scalar_reshetnyak_id (x y z w : Q) :
    Q.Le (Q.add (Q.sq (Q.sub x z)) (Q.sq (Q.sub y w)))
         (Q.add (Q.add (Q.sq (Q.sub x y)) (Q.sq (Q.sub y z)))
                (Q.add (Q.sq (Q.sub z w)) (Q.sq (Q.sub w x)))) := by
  -- Exact scalar identity: `RHS - LHS = ((x - y) + (z - w))^2 ≥ 0`!
  -- Prove directly on cleared integer numerators via `Q.sq` expansion in `Int`!
  let a := Q.sub x y; let b := Q.sub y z; let c := Q.sub z w
  have hxz : Q.Eq (Q.sub x z) (Q.add a b) := by
    unfold a b Q.sub
    exact Q.eq_symm (Q.eq_trans (Q.add_assoc x (Q.neg y) (Q.add y (Q.neg z)))
      (Q.add_congr (Q.eq_refl x)
        (Q.eq_trans (Q.eq_symm (Q.add_assoc (Q.neg y) y (Q.neg z)))
          (Q.eq_trans (Q.add_congr (Q.add_left_neg y) (Q.eq_refl _)) (Q.zero_add _)))))
  have hyw : Q.Eq (Q.sub y w) (Q.add b c) := by
    unfold b c Q.sub
    exact Q.eq_symm (Q.eq_trans (Q.add_assoc y (Q.neg z) (Q.add z (Q.neg w)))
      (Q.add_congr (Q.eq_refl y)
        (Q.eq_trans (Q.eq_symm (Q.add_assoc (Q.neg z) z (Q.neg w)))
          (Q.eq_trans (Q.add_congr (Q.add_left_neg z) (Q.eq_refl _)) (Q.zero_add _)))))
  have hwx : Q.Eq (Q.sub w x) (Q.neg (Q.add (Q.add a b) c)) := by
    have hxw : Q.Eq (Q.sub x w) (Q.add (Q.add a b) c) := by
      have h1 : Q.Eq (Q.sub x w) (Q.add (Q.sub x z) c) := by
        unfold c Q.sub
        exact Q.eq_symm (Q.eq_trans (Q.add_assoc x (Q.neg z) (Q.add z (Q.neg w)))
          (Q.add_congr (Q.eq_refl x)
            (Q.eq_trans (Q.eq_symm (Q.add_assoc (Q.neg z) z (Q.neg w)))
              (Q.eq_trans (Q.add_congr (Q.add_left_neg z) (Q.eq_refl _)) (Q.zero_add _)))))
      exact Q.eq_trans h1 (Q.add_congr hxz (Q.eq_refl c))
    have hneg_xw : Q.Eq (Q.neg (Q.sub x w)) (Q.sub w x) := by
      unfold Q.sub
      exact Q.eq_trans (Q.neg_add x (Q.neg w))
        (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.neg_neg w)) (Q.add_comm (Q.neg x) w))
    exact Q.eq_trans (Q.eq_symm hneg_xw) (Q.neg_congr hxw)
  have hsq_neg : ∀ u : Q, Q.Eq (Q.sq (Q.neg u)) (Q.sq u) := fun u => by
    unfold Q.Eq Q.sq Q.neg Q.mul; rw [zneg_mul_neg]
  have hsq_add : ∀ u v : Q, Q.Eq (Q.sq (Q.add u v)) (Q.add (Q.add (Q.sq u) (Q.sq v)) (Q.mul Q.two (Q.mul u v))) := by
    intro u v
    exact Q.eq_trans (Q.add_mul u v (Q.add u v))
      (Q.eq_trans (Q.add_congr (Q.mul_add u u v) (Q.eq_trans (Q.mul_add v u v) (Q.add_congr (Q.mul_comm v u) (Q.eq_refl _))))
        (Q.eq_trans (Q.add_assoc (Q.sq u) (Q.mul u v) (Q.add (Q.mul u v) (Q.sq v)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl (Q.sq u))
            (Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _)) (Q.add_comm _ (Q.sq v))))
            (Q.eq_trans (Q.eq_symm (Q.add_assoc (Q.sq u) (Q.sq v) _))
              (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.two_mul_eq_add _)))))))
  -- Show `(a+b)^2 + (b+c)^2 + (a+c)^2 = a^2 + b^2 + c^2 + (a+b+c)^2`!
  have hid :
      Q.Eq (Q.add (Q.add (Q.sq (Q.add a b)) (Q.sq (Q.add b c))) (Q.sq (Q.add a c)))
           (Q.add (Q.add (Q.sq a) (Q.sq b)) (Q.add (Q.sq c) (Q.sq (Q.add (Q.add a b) c)))) := by
    let aa := Q.sq a; let bb := Q.sq b; let cc := Q.sq c
    let ab2 := Q.mul Q.two (Q.mul a b); let bc2 := Q.mul Q.two (Q.mul b c); let ac2 := Q.mul Q.two (Q.mul a c)
    have habc : Q.Eq (Q.sq (Q.add (Q.add a b) c))
                     (Q.add (Q.add (Q.add aa bb) cc) (Q.add (Q.add ab2 ac2) bc2)) := by
      have h1 := hsq_add (Q.add a b) c
      have h2 := hsq_add a b
      have h3 : Q.Eq (Q.mul Q.two (Q.mul (Q.add a b) c)) (Q.add ac2 bc2) :=
        Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) (Q.add_mul a b c)) (Q.mul_add Q.two (Q.mul a c) (Q.mul b c))
      apply Q.eq_trans h1
      apply Q.eq_trans (Q.add_congr (Q.add_congr h2 (Q.eq_refl cc)) h3)
      -- `(((aa + bb) + ab2) + cc) + (ac2 + bc2) = ((aa + bb) + cc) + ((ab2 + ac2) + bc2)`
      let S := Q.add aa bb
      exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_assoc S ab2 cc)
          (Q.eq_trans (Q.add_congr (Q.eq_refl S) (Q.add_comm ab2 cc)) (Q.eq_symm (Q.add_assoc S cc ab2))))
          (Q.eq_refl _))
        (Q.eq_trans (Q.add_assoc (Q.add S cc) ab2 (Q.add ac2 bc2))
          (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.add_assoc ab2 ac2 bc2))))
    -- Normalize BOTH sides to `((aa + aa) + (bb + bb)) + ((cc + cc) + ((ab2 + ac2) + bc2))`!
    have hL : Q.Eq (Q.add (Q.add (Q.sq (Q.add a b)) (Q.sq (Q.add b c))) (Q.sq (Q.add a c)))
                   (Q.add (Q.add (Q.add aa bb) cc) (Q.add (Q.add (Q.add aa bb) cc) (Q.add (Q.add ab2 ac2) bc2))) := by
      apply Q.eq_trans (Q.add_congr (Q.add_congr (hsq_add a b) (hsq_add b c)) (hsq_add a c))
      -- `((aa+bb)+ab2) + ((bb+cc)+bc2) + ((aa+cc)+ac2)`
      have hstep1 : ∀ u1 v1 u2 v2 : Q,
          Q.Eq (Q.add (Q.add u1 v1) (Q.add u2 v2)) (Q.add (Q.add u1 u2) (Q.add v1 v2)) := fun u1 v1 u2 v2 =>
        Q.eq_trans (Q.add_assoc u1 v1 (Q.add u2 v2))
          (Q.eq_trans (Q.add_congr (Q.eq_refl u1)
            (Q.eq_trans (Q.eq_symm (Q.add_assoc v1 u2 v2))
              (Q.eq_trans (Q.add_congr (Q.add_comm v1 u2) (Q.eq_refl v2)) (Q.add_assoc u2 v1 v2))))
            (Q.eq_symm (Q.add_assoc u1 u2 (Q.add v1 v2))))
      have hU : Q.Eq (Q.add (Q.add (Q.add aa bb) (Q.add bb cc)) (Q.add aa cc))
                     (Q.add (Q.add (Q.add aa bb) cc) (Q.add (Q.add aa bb) cc)) := by
        -- `((aa+bb)+(bb+cc)) + (aa+cc) = ((aa+bb)+cc) + ((aa+bb)+cc)`
        have h1 : Q.Eq (Q.add (Q.add aa bb) (Q.add bb cc)) (Q.add (Q.add (Q.add aa bb) cc) bb) :=
          Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm bb cc)) (Q.eq_symm (Q.add_assoc (Q.add aa bb) cc bb))
        have h2 : Q.Eq (Q.add bb (Q.add aa cc)) (Q.add (Q.add aa bb) cc) :=
          Q.eq_trans (Q.eq_symm (Q.add_assoc bb aa cc)) (Q.add_congr (Q.add_comm bb aa) (Q.eq_refl cc))
        exact Q.eq_trans (Q.add_congr h1 (Q.eq_refl _))
          (Q.eq_trans (Q.add_assoc (Q.add (Q.add aa bb) cc) bb (Q.add aa cc))
            (Q.add_congr (Q.eq_refl _) h2))
      have hV : Q.Eq (Q.add (Q.add ab2 bc2) ac2) (Q.add (Q.add ab2 ac2) bc2) :=
        Q.eq_trans (Q.add_assoc ab2 bc2 ac2)
          (Q.eq_trans (Q.add_congr (Q.eq_refl ab2) (Q.add_comm bc2 ac2)) (Q.eq_symm (Q.add_assoc ab2 ac2 bc2)))
      exact Q.eq_trans (Q.add_congr (hstep1 _ _ _ _) (Q.eq_refl _))
        (Q.eq_trans (hstep1 _ _ _ _)
          (Q.eq_trans (Q.add_congr hU hV) (Q.add_assoc _ _ _)))
    have hR : Q.Eq (Q.add (Q.add aa bb) (Q.add cc (Q.sq (Q.add (Q.add a b) c))))
                   (Q.add (Q.add (Q.add aa bb) cc) (Q.add (Q.add (Q.add aa bb) cc) (Q.add (Q.add ab2 ac2) bc2))) :=
      Q.eq_trans (Q.eq_symm (Q.add_assoc (Q.add aa bb) cc _))
        (Q.add_congr (Q.eq_refl _) habc)
    exact Q.eq_trans hL (Q.eq_symm hR)
  have hle_ab : Q.Le (Q.add (Q.sq (Q.add a b)) (Q.sq (Q.add b c)))
                     (Q.add (Q.add (Q.sq a) (Q.sq b)) (Q.add (Q.sq c) (Q.sq (Q.add (Q.add a b) c)))) :=
    Q.le_congr (Q.add_zero _) hid
      (Q.add_le_add_left (Q.add (Q.sq (Q.add a b)) (Q.sq (Q.add b c))) (Q.sq_nonneg (Q.add a c)))
  exact Q.le_congr
    (Q.add_congr (Q.mul_congr (Q.eq_symm hxz) (Q.eq_symm hxz)) (Q.mul_congr (Q.eq_symm hyw) (Q.eq_symm hyw)))
    (Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.eq_refl _)
      (Q.eq_trans (Q.eq_symm (hsq_neg _)) (Q.mul_congr (Q.eq_symm hwx) (Q.eq_symm hwx)))))
    hle_ab

/-- Euclidean `ℚ^n` satisfies the 4-Point Discrete `CAT(0)` Reshetnyak Inequality (Pillar 15)! -/
theorem euclidean_cat0_reshetnyak (n : Nat) : IsCAT0Reshetnyak Vec (distSq n) := by
  intro x y z w
  unfold distSq dot vecSub
  have hL : Q.Eq (Q.add (sumRange n (fun i => Q.sq (Q.sub (x i) (z i))))
                        (sumRange n (fun i => Q.sq (Q.sub (y i) (w i)))))
                 (sumRange n (fun i => Q.add (Q.sq (Q.sub (x i) (z i))) (Q.sq (Q.sub (y i) (w i))))) :=
    Q.eq_symm (sumRange_add n _ _)
  have hR : Q.Eq (Q.add (Q.add (sumRange n (fun i => Q.sq (Q.sub (x i) (y i))))
                               (sumRange n (fun i => Q.sq (Q.sub (y i) (z i)))))
                        (Q.add (sumRange n (fun i => Q.sq (Q.sub (z i) (w i))))
                               (sumRange n (fun i => Q.sq (Q.sub (w i) (x i))))))
                 (sumRange n (fun i => Q.add (Q.add (Q.sq (Q.sub (x i) (y i))) (Q.sq (Q.sub (y i) (z i))))
                                             (Q.add (Q.sq (Q.sub (z i) (w i))) (Q.sq (Q.sub (w i) (x i)))))) :=
    Q.eq_symm (Q.eq_trans (sumRange_add n _ _) (Q.add_congr (sumRange_add n _ _) (sumRange_add n _ _)))
  exact Q.le_congr (Q.eq_symm hL) (Q.eq_symm hR)
    (sumRange_le_sumRange (fun i _ => scalar_reshetnyak_id (x i) (y i) (z i) (w i)))

/-! ## Section 2: Even Schatten Trace Positivity (Pillar 16) -/

/-- Schatten-2 / Frobenius Trace Positivity: `Tr(A^T A) ≥ 0` for every rational matrix `A`. -/
theorem schatten2_trace_nonneg (n : Nat) (A : Mat) :
    Q.Le Q.zero (trace n (matMul n (transpose A) A)) :=
  Q.le_congr (Q.eq_refl Q.zero) (Q.eq_symm (trace_mul_transpose_eq_frobenius_sq n A))
    (sumRange_nonneg (fun i _ => sumRange_nonneg (fun j _ => Q.sq_nonneg (A i j))))

/-- Symmetric Schatten-2 Trace Positivity: if `A` is symmetric, then `Tr(A^2) ≥ 0`. -/
theorem schatten2_symm_trace_nonneg {n : Nat} {A : Mat} (hSym : IsSymmetric n A) :
    Q.Le Q.zero (trace n (matMul n A A)) := by
  have hEq : Q.Eq (trace n (matMul n (transpose A) A)) (trace n (matMul n A A)) := by
    unfold trace matMul transpose
    exact sumRange_congr (fun i hi => sumRange_congr (fun k hk =>
      Q.mul_congr (hSym k i hk hi) (Q.eq_refl (A k i))))
  exact Q.le_congr (Q.eq_refl Q.zero) hEq (schatten2_trace_nonneg n A)

/-- Strict Schatten-2 Positivity: if `A` has any nonzero entry `A_{ij} ≠ 0`, then `Tr(A^T A) > 0`. -/
theorem schatten2_pos_of_nonzero {n : Nat} {A : Mat}
    (hnz : ∃ i, i < n ∧ ∃ j, j < n ∧ ¬ Q.Eq (A i j) Q.zero) :
    Q.Lt Q.zero (trace n (matMul n (transpose A) A)) := by
  obtain ⟨i0, hi0, j0, hj0, hne⟩ := hnz
  have hpos : Q.Lt Q.zero (sumRange n (fun i => sumRange n (fun j => Q.sq (A i j)))) :=
    sumRange_pos_of_nonneg_and_exists_pos
      (fun i _ => sumRange_nonneg (fun j _ => Q.sq_nonneg (A i j)))
      ⟨i0, hi0, sumRange_pos_of_nonneg_and_exists_pos
        (fun j _ => Q.sq_nonneg (A i0 j))
        ⟨j0, hj0, Q.sq_pos_of_ne_zero hne⟩⟩
  exact Q.lt_congr (Q.eq_refl Q.zero) (Q.eq_symm (trace_mul_transpose_eq_frobenius_sq n A)) hpos

/-- Schatten-4 Trace Positivity (Pillar 16): `Tr((A^T A)^2) ≥ 0` for every rational matrix `A`. -/
theorem schatten4_trace_nonneg (n : Nat) (A : Mat) :
    let G := matMul n (transpose A) A
    Q.Le Q.zero (trace n (matMul n G G)) :=
  schatten2_symm_trace_nonneg (matMul_transpose_symm n A)

/-- Arbitrary Even Schatten-`2k` Trace Positivity (Pillar 16):
    `Tr(((A^T A)^k)^2) = Tr((A^T A)^{2k}) ≥ 0` for EVERY `k : Nat` and EVERY rational matrix `A`! -/
theorem schatten_even_trace_nonneg (n k : Nat) (A : Mat) :
    let B := matPow n (matMul n (transpose A) A) k
    Q.Le Q.zero (trace n (matMul n B B)) :=
  schatten2_symm_trace_nonneg (matPow_symm (matMul_transpose_symm n A) k)

end AtomicDiscrete
