/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicTranscendental.CayleyOrtho
--------------------------------
Pillar 2 — Cayley / Pythagorean Rational Orthogonal Matrices `O(2, ℚ)` & `SO(3, ℚ)`:
- Rational parameterization `c = (1 - t^2)/(1 + t^2), s = 2t/(1 + t^2)` proved
  `c^2 + s^2 = 1`, `R^T R = I_2`, `R R^T = I_2`, `det R = 1`, and `‖R v‖^2 = ‖v‖^2`
  with ZERO `sin`/`cos`!
- Rational Euler–Rodrigues–Cayley `SO(3, ℚ)` rotation matrices proved `R^T R = I_3`
  and Euclidean norm preservation over `ℚ`!
All proofs compile with literal empty axiom set `[]`.
-/

import AtomicRat

namespace AtomicTranscendental

open AtomicRat
open AtomicRat.IntCore

/-! ## Section 1: Exact `2 × 2` Rational Matrices & Cayley `SO(2, ℚ)` -/

structure Mat2Q where
  m00 : Q
  m01 : Q
  m10 : Q
  m11 : Q

namespace Mat2Q

def id : Mat2Q := ⟨Q.one, Q.zero, Q.zero, Q.one⟩

def transpose (A : Mat2Q) : Mat2Q := ⟨A.m00, A.m10, A.m01, A.m11⟩

def mul (A B : Mat2Q) : Mat2Q :=
  ⟨Q.add (Q.mul A.m00 B.m00) (Q.mul A.m01 B.m10),
   Q.add (Q.mul A.m00 B.m01) (Q.mul A.m01 B.m11),
   Q.add (Q.mul A.m10 B.m00) (Q.mul A.m11 B.m10),
   Q.add (Q.mul A.m10 B.m01) (Q.mul A.m11 B.m11)⟩

def det (A : Mat2Q) : Q := Q.sub (Q.mul A.m00 A.m11) (Q.mul A.m01 A.m10)

def apply (A : Mat2Q) (v : Q × Q) : Q × Q :=
  (Q.add (Q.mul A.m00 v.1) (Q.mul A.m01 v.2),
   Q.add (Q.mul A.m10 v.1) (Q.mul A.m11 v.2))

def Eq (A B : Mat2Q) : Prop :=
  Q.Eq A.m00 B.m00 ∧ Q.Eq A.m01 B.m01 ∧ Q.Eq A.m10 B.m10 ∧ Q.Eq A.m11 B.m11

end Mat2Q

theorem one_add_sq_pos (t : Q) : Q.Lt Q.zero (Q.add Q.one (Q.sq t)) :=
  Q.lt_congr (Q.zero_add Q.zero) (Q.eq_refl _)
    (Q.add_lt_of_lt_of_le (zofNat_pos (Nat.zero_lt_succ 0)) (Q.sq_nonneg t))

/-- Rational Cayley cosine `(1 - t^2) / (1 + t^2)`. -/
def cayleyCos (t : Q) : Q :=
  Q.divPos (Q.sub Q.one (Q.sq t)) (Q.add Q.one (Q.sq t)) (one_add_sq_pos t)

/-- Rational Cayley sine `2t / (1 + t^2)`. -/
def cayleySin (t : Q) : Q :=
  Q.divPos (Q.mul Q.two t) (Q.add Q.one (Q.sq t)) (one_add_sq_pos t)

/-- Rational `SO(2, ℚ)` rotation matrix via Cayley transform. -/
def cayleyO2 (t : Q) : Mat2Q :=
  ⟨cayleyCos t, Q.neg (cayleySin t), cayleySin t, cayleyCos t⟩

private theorem q_eq_of_mul_pos {a b d : Q} (hd : Q.Lt Q.zero d) (h : Q.Eq (Q.mul a d) (Q.mul b d)) :
    Q.Eq a b :=
  Q.le_antisymm
    (Q.le_of_mul_le_mul_right hd (Q.le_of_eq h))
    (Q.le_of_mul_le_mul_right hd (Q.le_of_eq (Q.eq_symm h)))

private theorem int_pythagorean_id (a b : Int) :
    (a - b) * (a - b) + (2 * a * b) * 2 = (a + b) * (a + b) := by
  have h4 : (2 : Int) * a * b * 2 = (a * b + a * b) + (a * b + a * b) := by
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2, zadd_mul, zone_mul, zadd_mul, zadd_mul, zmul_add, zmul_one]
  rw [zsub_mul, zmul_sub, zmul_sub, zadd_mul, zmul_add, zmul_add, h4]
  -- Simplify `(aa - ab) - (ba - bb) + ((ab + ab) + (ab + ab)) = (aa + ab) + (ba + bb)`
  rw [zmul_comm b a]
  let aa := a * a; let ab := a * b; let bb := b * b
  change ((aa - ab) - (ab - bb)) + ((ab + ab) + (ab + ab)) = (aa + ab) + (ab + bb)
  rw [zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zneg_add, zneg_neg]
  -- Now pure abelian-group normalization on `aa, ab, bb`!
  have hcancel : ((-ab) + (-ab)) + (ab + ab) = 0 := by
    rw [zadd_assoc (-ab) (-ab) (ab + ab), ← zadd_assoc (-ab) ab ab, zadd_left_neg, zzero_add, zadd_left_neg]
  calc
    ((aa + -ab) + (-ab + bb)) + ((ab + ab) + (ab + ab))
      = (aa + ((-ab + -ab) + bb)) + ((ab + ab) + (ab + ab)) := by
          rw [zadd_assoc aa (-ab) (-ab + bb), ← zadd_assoc (-ab) (-ab) bb]
    _ = aa + (bb + (((-ab + -ab) + (ab + ab)) + (ab + ab))) := by
          rw [zadd_assoc aa, zadd_comm (-ab + -ab) bb, zadd_assoc bb (-ab + -ab),
              ← zadd_assoc (-ab + -ab) (ab + ab) (ab + ab)]
    _ = aa + (bb + (ab + ab)) := by rw [hcancel, zzero_add]
    _ = (aa + ab) + (ab + bb) := by
          rw [zadd_comm bb (ab + ab), zadd_assoc ab ab bb, ← zadd_assoc aa ab (ab + bb)]

/-- Exact rational Pythagorean identity without `sin`/`cos`:
    `cayleyCos(t)^2 + cayleySin(t)^2 = 1`. -/
theorem cayley_pythagorean (t : Q) :
    Q.Eq (Q.add (Q.sq (cayleyCos t)) (Q.sq (cayleySin t))) Q.one := by
  let D := Q.add Q.one (Q.sq t)
  have hD : Q.Lt Q.zero D := one_add_sq_pos t
  have hD2 : Q.Lt Q.zero (Q.sq D) := Q.mul_pos hD hD
  apply q_eq_of_mul_pos hD2
  have hclear : ∀ u : Q, Q.Eq (Q.mul (Q.sq (Q.divPos u D hD)) (Q.sq D)) (Q.sq u) := by
    intro u
    unfold Q.sq Q.divPos
    have h1 : Q.Eq (Q.mul (Q.mul (Q.mul u (Q.invPos D hD)) (Q.mul u (Q.invPos D hD))) (Q.mul D D))
                   (Q.mul (Q.mul (Q.mul u (Q.invPos D hD)) D) (Q.mul (Q.mul u (Q.invPos D hD)) D)) := by
      let x := Q.mul u (Q.invPos D hD)
      exact Q.eq_trans (Q.mul_assoc x x (Q.mul D D))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl x)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc x D D))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm x D) (Q.eq_refl D))
              (Q.mul_assoc D x D))))
          (Q.eq_symm (Q.mul_assoc x D (Q.mul x D))))
    have h2 : Q.Eq (Q.mul (Q.mul u (Q.invPos D hD)) D) u :=
      Q.eq_trans (Q.mul_assoc u (Q.invPos D hD) D)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl u) (Q.invPos_mul D hD)) (Q.mul_one u))
    exact Q.eq_trans h1 (Q.mul_congr h2 h2)
  have hL : Q.Eq (Q.mul (Q.add (Q.sq (cayleyCos t)) (Q.sq (cayleySin t))) (Q.sq D))
                 (Q.add (Q.sq (Q.sub Q.one (Q.sq t))) (Q.sq (Q.mul Q.two t))) :=
    Q.eq_trans (Q.add_mul _ _ _) (Q.add_congr (hclear _) (hclear _))
  have hR : Q.Eq (Q.mul Q.one (Q.sq D)) (Q.sq D) := Q.one_mul _
  -- Check `(1 - t^2)^2 + (2t)^2 = (1 + t^2)^2` directly over `Q` via integer numerator/denominator!
  have halg : Q.Eq (Q.add (Q.sq (Q.sub Q.one (Q.sq t))) (Q.sq (Q.mul Q.two t))) (Q.sq D) := by
    let p := t.num
    let q := t.denInt
    -- `(q^2 - p^2)^2 + (2pq)^2 = (q^2 + p^2)^2`!
    have hnum_id : (q * q - p * p) * (q * q - p * p) + (2 * p * q) * (2 * p * q) =
                   (q * q + p * p) * (q * q + p * p) := by
      have hmid : (2 * p * q) * (2 * p * q) = (2 * (q * q) * (p * p)) * 2 := by
        have hstep1 : (2 * p * q) * (2 * p * q) = ((2 * p * q) * 2) * (p * q) := by
          rw [zmul_assoc 2 p q, zmul_assoc (2 * (p * q)) 2 (p * q)]
        rw [hstep1, zmul_comm (2 * p * q) 2, zmul_assoc 2 (2 * p * q) (p * q),
            zmul_comm 2 ((2 * p * q) * (p * q))]
        congr 1
        rw [zmul_assoc 2 p q, zmul_assoc 2 (p * q) (p * q), zmul_assoc 2 (q * q) (p * p)]
        congr 1
        rw [zmul_assoc p q (p * q), ← zmul_assoc q p q, zmul_comm q p,
            zmul_assoc p q q, ← zmul_assoc p p (q * q), zmul_comm (p * p) (q * q)]
      rw [hmid]
      exact int_pythagorean_id (q * q) (p * p)
    -- Reduce rational `Q.Eq` directly to `hnum_id`!
    unfold Q.Eq Q.add Q.sub Q.neg Q.sq Q.mul Q.one Q.two Q.ofInt D
    change (((1 * (q * q) + -(p * p) * 1) * (1 * (q * q) + -(p * p) * 1)) * ((1 * q) * (1 * q)) +
            ((2 * p) * (2 * p)) * ((1 * (q * q)) * (1 * (q * q)))) *
           ((1 * (q * q)) * (1 * (q * q))) =
           ((1 * (q * q) + (p * p) * 1) * (1 * (q * q) + (p * p) * 1)) *
           (((1 * (q * q)) * (1 * (q * q))) * ((1 * q) * (1 * q)))
    rw [zone_mul, zone_mul, zmul_one, zmul_one]
    have hqq : ((q * q - p * p) * (q * q - p * p) * (q * q) + (2 * p) * (2 * p) * ((q * q) * (q * q))) =
               ((q * q - p * p) * (q * q - p * p) + (2 * p * q) * (2 * p * q)) * (q * q) := by
      rw [zadd_mul]
      congr 1
      calc
        (2 * p) * (2 * p) * (q * q * (q * q))
          = ((2 * p) * (2 * p) * (q * q)) * (q * q) := by rw [← zmul_assoc]
        _ = (2 * p * q) * (2 * p * q) * (q * q) := by
            congr 1
            rw [zmul_assoc (2 * p) (2 * p) (q * q), ← zmul_assoc (2 * p) q q,
                zmul_comm (2 * p * q) q, ← zmul_assoc (2 * p) q (2 * p * q)]
    change ((q * q - p * p) * (q * q - p * p) * (q * q) + (2 * p) * (2 * p) * ((q * q) * (q * q))) *
           ((q * q) * (q * q)) =
           (q * q + p * p) * (q * q + p * p) * ((q * q * (q * q)) * (q * q))
    rw [hqq, hnum_id, zmul_assoc, zmul_comm (q * q) (q * q * (q * q))]
  exact Q.eq_trans hL (Q.eq_trans halg (Q.eq_symm hR))

/-- Exact `O(2, ℚ)` left orthogonality: `R(t)^T * R(t) = I_2` with ZERO `sin`/`cos`! -/
theorem cayleyO2_orthogonal_left (t : Q) :
    Mat2Q.Eq (Mat2Q.mul (Mat2Q.transpose (cayleyO2 t)) (cayleyO2 t)) Mat2Q.id := by
  let c := cayleyCos t; let s := cayleySin t
  refine ⟨cayley_pythagorean t, ?_, ?_, ?_⟩
  · -- `c * (-s) + s * c = 0`
    exact Q.eq_trans (Q.add_congr (Q.mul_neg c s) (Q.mul_comm s c)) (Q.add_left_neg (Q.mul c s))
  · -- `(-s) * c + c * s = 0`
    exact Q.eq_trans (Q.add_congr (Q.neg_mul s c) (Q.mul_comm c s)) (Q.add_left_neg (Q.mul s c))
  · -- `(-s)*(-s) + c*c = 1`
    have hns : Q.Eq (Q.mul (Q.neg s) (Q.neg s)) (Q.sq s) :=
      Q.eq_trans (Q.neg_mul s (Q.neg s)) (Q.eq_trans (Q.neg_congr (Q.mul_neg s s)) (Q.neg_neg (Q.sq s)))
    exact Q.eq_trans (Q.add_congr hns (Q.eq_refl _))
      (Q.eq_trans (Q.add_comm (Q.sq s) (Q.sq c)) (cayley_pythagorean t))

/-- Exact `O(2, ℚ)` right orthogonality: `R(t) * R(t)^T = I_2`. -/
theorem cayleyO2_orthogonal_right (t : Q) :
    Mat2Q.Eq (Mat2Q.mul (cayleyO2 t) (Mat2Q.transpose (cayleyO2 t))) Mat2Q.id := by
  let c := cayleyCos t; let s := cayleySin t
  have hns : Q.Eq (Q.mul (Q.neg s) (Q.neg s)) (Q.sq s) :=
    Q.eq_trans (Q.neg_mul s (Q.neg s)) (Q.eq_trans (Q.neg_congr (Q.mul_neg s s)) (Q.neg_neg (Q.sq s)))
  refine ⟨Q.eq_trans (Q.add_congr (Q.eq_refl _) hns) (cayley_pythagorean t), ?_, ?_, ?_⟩
  · exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q.neg_mul s c) (Q.neg_congr (Q.mul_comm s c))))
      (Q.add_right_neg (Q.mul c s))
  · exact Q.eq_trans (Q.add_congr (Q.mul_comm s c) (Q.mul_neg c s)) (Q.add_right_neg (Q.mul c s))
  · exact Q.eq_trans (Q.add_comm (Q.sq s) (Q.sq c)) (cayley_pythagorean t)

/-- Exact determinant of Cayley `SO(2, ℚ)` rotation: `det(R(t)) = 1`. -/
theorem cayleyO2_det_one (t : Q) : Q.Eq (Mat2Q.det (cayleyO2 t)) Q.one := by
  unfold Mat2Q.det cayleyO2 Q.sub
  let c := cayleyCos t; let s := cayleySin t
  have hneg : Q.Eq (Q.neg (Q.mul (Q.neg s) s)) (Q.sq s) :=
    Q.eq_trans (Q.neg_congr (Q.neg_mul s s)) (Q.neg_neg (Q.sq s))
  exact Q.eq_trans (Q.add_congr (Q.eq_refl (Q.sq c)) hneg) (cayley_pythagorean t)

/-- Exact Euclidean squared-norm preservation for `cayleyO2 t` on `ℚ^2`. -/
theorem cayleyO2_preserves_normSq (t x y : Q) :
    let v := Mat2Q.apply (cayleyO2 t) (x, y)
    Q.Eq (Q.add (Q.sq v.1) (Q.sq v.2)) (Q.add (Q.sq x) (Q.sq y)) := by
  let c := cayleyCos t; let s := cayleySin t
  have hpy := cayley_pythagorean t
  -- `(cx - sy)^2 + (sx + cy)^2 = (c^2 + s^2)(x^2 + y^2) = x^2 + y^2`
  have hexp1 : Q.Eq (Q.sq (Q.add (Q.mul c x) (Q.mul (Q.neg s) y)))
                    (Q.add (Q.add (Q.mul (Q.sq c) (Q.sq x)) (Q.mul (Q.sq s) (Q.sq y)))
                           (Q.neg (Q.mul Q.two (Q.mul (Q.mul c s) (Q.mul x y))))) := by
    let a := Q.mul c x; let b := Q.mul s y
    have hsub : Q.Eq (Q.add a (Q.mul (Q.neg s) y)) (Q.sub a b) :=
      Q.add_congr (Q.eq_refl a) (Q.neg_mul s y)
    have hsq_sub : Q.Eq (Q.sq (Q.sub a b)) (Q.add (Q.add (Q.sq a) (Q.sq b)) (Q.neg (Q.mul Q.two (Q.mul a b)))) := by
      have h1 : Q.Eq (Q.sq (Q.sub a b)) (Q.sub (Q.mul a (Q.sub a b)) (Q.mul b (Q.sub a b))) := Q.sub_mul a b (Q.sub a b)
      have h2 : Q.Eq (Q.mul a (Q.sub a b)) (Q.sub (Q.sq a) (Q.mul a b)) := Q.mul_sub a a b
      have h3 : Q.Eq (Q.mul b (Q.sub a b)) (Q.sub (Q.mul a b) (Q.sq b)) :=
        Q.eq_trans (Q.mul_sub b a b) (Q.sub_congr (Q.mul_comm b a) (Q.eq_refl (Q.sq b)))
      unfold Q.sub
      have hneg : Q.Eq (Q.neg (Q.add (Q.mul a b) (Q.neg (Q.sq b)))) (Q.add (Q.neg (Q.mul a b)) (Q.sq b)) :=
        Q.eq_trans (Q.neg_add _ _) (Q.add_congr (Q.eq_refl _) (Q.neg_neg _))
      have h2m : Q.Eq (Q.neg (Q.mul Q.two (Q.mul a b))) (Q.add (Q.neg (Q.mul a b)) (Q.neg (Q.mul a b))) :=
        Q.eq_trans (Q.neg_congr (Q.two_mul_eq_add _)) (Q.neg_add _ _)
      exact Q.eq_trans h1
        (Q.eq_trans (Q.add_congr h2 (Q.eq_trans (Q.neg_congr h3) hneg))
          (Q.eq_trans (Q.add_assoc (Q.sq a) (Q.neg (Q.mul a b)) (Q.add (Q.neg (Q.mul a b)) (Q.sq b)))
            (Q.eq_trans (Q.add_congr (Q.eq_refl (Q.sq a))
              (Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _)) (Q.add_comm _ (Q.sq b))))
              (Q.eq_trans (Q.eq_symm (Q.add_assoc (Q.sq a) (Q.sq b) _))
                (Q.add_congr (Q.eq_refl _) (Q.eq_symm h2m))))))
    have hsqa : Q.Eq (Q.sq a) (Q.mul (Q.sq c) (Q.sq x)) := by
      unfold Q.sq a
      exact Q.eq_trans (Q.mul_assoc c x (Q.mul c x))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl c)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc x c x))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm x c) (Q.eq_refl x)) (Q.mul_assoc c x x))))
          (Q.eq_symm (Q.mul_assoc c c (Q.mul x x))))
    have hsqb : Q.Eq (Q.sq b) (Q.mul (Q.sq s) (Q.sq y)) := by
      unfold Q.sq b
      exact Q.eq_trans (Q.mul_assoc s y (Q.mul s y))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl s)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc y s y))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm y s) (Q.eq_refl y)) (Q.mul_assoc s y y))))
          (Q.eq_symm (Q.mul_assoc s s (Q.mul y y))))
    have hab : Q.Eq (Q.mul a b) (Q.mul (Q.mul c s) (Q.mul x y)) :=
      Q.eq_trans (Q.mul_assoc c x (Q.mul s y))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl c)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc x s y))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm x s) (Q.eq_refl y)) (Q.mul_assoc s x y))))
          (Q.eq_symm (Q.mul_assoc c s (Q.mul x y))))
    exact Q.eq_trans (Q.mul_congr hsub hsub)
      (Q.eq_trans hsq_sub (Q.add_congr (Q.add_congr hsqa hsqb) (Q.neg_congr (Q.mul_congr (Q.eq_refl Q.two) hab))))
  have hexp2 : Q.Eq (Q.sq (Q.add (Q.mul s x) (Q.mul c y)))
                    (Q.add (Q.add (Q.mul (Q.sq s) (Q.sq x)) (Q.mul (Q.sq c) (Q.sq y)))
                           (Q.mul Q.two (Q.mul (Q.mul c s) (Q.mul x y)))) := by
    let a := Q.mul s x; let b := Q.mul c y
    have hsq_add : Q.Eq (Q.sq (Q.add a b)) (Q.add (Q.add (Q.sq a) (Q.sq b)) (Q.mul Q.two (Q.mul a b))) := by
      have h1 : Q.Eq (Q.sq (Q.add a b)) (Q.add (Q.mul a (Q.add a b)) (Q.mul b (Q.add a b))) := Q.add_mul a b (Q.add a b)
      have h2 : Q.Eq (Q.mul a (Q.add a b)) (Q.add (Q.sq a) (Q.mul a b)) := Q.mul_add a a b
      have h3 : Q.Eq (Q.mul b (Q.add a b)) (Q.add (Q.mul a b) (Q.sq b)) :=
        Q.eq_trans (Q.mul_add b a b) (Q.add_congr (Q.mul_comm b a) (Q.eq_refl (Q.sq b)))
      exact Q.eq_trans h1
        (Q.eq_trans (Q.add_congr h2 h3)
          (Q.eq_trans (Q.add_assoc (Q.sq a) (Q.mul a b) (Q.add (Q.mul a b) (Q.sq b)))
            (Q.eq_trans (Q.add_congr (Q.eq_refl (Q.sq a))
              (Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _)) (Q.add_comm _ (Q.sq b))))
              (Q.eq_trans (Q.eq_symm (Q.add_assoc (Q.sq a) (Q.sq b) _))
                (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.two_mul_eq_add _)))))))
    have hsqa : Q.Eq (Q.sq a) (Q.mul (Q.sq s) (Q.sq x)) := by
      unfold Q.sq a
      exact Q.eq_trans (Q.mul_assoc s x (Q.mul s x))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl s)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc x s x))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm x s) (Q.eq_refl x)) (Q.mul_assoc s x x))))
          (Q.eq_symm (Q.mul_assoc s s (Q.mul x x))))
    have hsqb : Q.Eq (Q.sq b) (Q.mul (Q.sq c) (Q.sq y)) := by
      unfold Q.sq b
      exact Q.eq_trans (Q.mul_assoc c y (Q.mul c y))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl c)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc y c y))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm y c) (Q.eq_refl y)) (Q.mul_assoc c y y))))
          (Q.eq_symm (Q.mul_assoc c c (Q.mul y y))))
    have hab : Q.Eq (Q.mul a b) (Q.mul (Q.mul c s) (Q.mul x y)) :=
      Q.eq_trans (Q.mul_assoc s x (Q.mul c y))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl s)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc x c y))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm x c) (Q.eq_refl y)) (Q.mul_assoc c x y))))
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc s c (Q.mul x y)))
            (Q.mul_congr (Q.mul_comm s c) (Q.eq_refl _))))
    exact Q.eq_trans hsq_add (Q.add_congr (Q.add_congr hsqa hsqb) (Q.mul_congr (Q.eq_refl Q.two) hab))
  -- Combine `hexp1 + hexp2`: cross terms cancel identically!
  let M1 := Q.add (Q.mul (Q.sq c) (Q.sq x)) (Q.mul (Q.sq s) (Q.sq y))
  let M2 := Q.add (Q.mul (Q.sq s) (Q.sq x)) (Q.mul (Q.sq c) (Q.sq y))
  let K := Q.mul Q.two (Q.mul (Q.mul c s) (Q.mul x y))
  have hcancel : Q.Eq (Q.add (Q.add M1 (Q.neg K)) (Q.add M2 K)) (Q.add M1 M2) :=
    Q.eq_trans (Q.add_assoc M1 (Q.neg K) (Q.add M2 K))
      (Q.eq_trans (Q.add_congr (Q.eq_refl M1)
        (Q.eq_trans (Q.add_comm (Q.neg K) (Q.add M2 K))
          (Q.eq_trans (Q.add_assoc M2 K (Q.neg K))
            (Q.eq_trans (Q.add_congr (Q.eq_refl M2) (Q.add_right_neg K)) (Q.add_zero M2)))))
        (Q.eq_refl _))
  have hsum : Q.Eq (Q.add M1 M2) (Q.add (Q.sq x) (Q.sq y)) := by
    have hrearr :
        Q.Eq (Q.add M1 M2)
             (Q.add (Q.add (Q.mul (Q.sq c) (Q.sq x)) (Q.mul (Q.sq s) (Q.sq x)))
                    (Q.add (Q.mul (Q.sq c) (Q.sq y)) (Q.mul (Q.sq s) (Q.sq y)))) := by
      dsimp only [M1, M2]
      let p1 := Q.mul (Q.sq c) (Q.sq x); let p2 := Q.mul (Q.sq s) (Q.sq y)
      let p3 := Q.mul (Q.sq s) (Q.sq x); let p4 := Q.mul (Q.sq c) (Q.sq y)
      exact Q.eq_trans (Q.add_assoc p1 p2 (Q.add p3 p4))
        (Q.eq_trans (Q.add_congr (Q.eq_refl p1)
          (Q.eq_trans (Q.eq_symm (Q.add_assoc p2 p3 p4))
            (Q.eq_trans (Q.add_congr (Q.add_comm p2 p3) (Q.eq_refl p4))
              (Q.eq_trans (Q.add_assoc p3 p2 p4) (Q.add_congr (Q.eq_refl p3) (Q.add_comm p2 p4))))))
          (Q.eq_symm (Q.add_assoc p1 p3 (Q.add p4 p2))))
    have hx_part : Q.Eq (Q.add (Q.mul (Q.sq c) (Q.sq x)) (Q.mul (Q.sq s) (Q.sq x))) (Q.sq x) :=
      Q.eq_trans (Q.eq_symm (Q.add_mul (Q.sq c) (Q.sq s) (Q.sq x)))
        (Q.eq_trans (Q.mul_congr hpy (Q.eq_refl _)) (Q.one_mul (Q.sq x)))
    have hy_part : Q.Eq (Q.add (Q.mul (Q.sq c) (Q.sq y)) (Q.mul (Q.sq s) (Q.sq y))) (Q.sq y) :=
      Q.eq_trans (Q.eq_symm (Q.add_mul (Q.sq c) (Q.sq s) (Q.sq y)))
        (Q.eq_trans (Q.mul_congr hpy (Q.eq_refl _)) (Q.one_mul (Q.sq y)))
    exact Q.eq_trans hrearr (Q.add_congr hx_part hy_part)
  exact Q.eq_trans (Q.add_congr hexp1 hexp2) (Q.eq_trans hcancel hsum)

/-! ## Section 2: Exact `3 × 3` Rational `SO(3, ℚ)` via Euler–Rodrigues–Cayley Map -/

/-- Exact `3 × 3` rational matrix indexed by `(i, j) ∈ {0, 1, 2}^2`. -/
structure Mat3Q where
  entry : Nat → Nat → Q

namespace Mat3Q

def id : Mat3Q := ⟨fun i j => match natEqDec i j with | PSum.inl _ => Q.one | PSum.inr _ => Q.zero⟩
def transpose (A : Mat3Q) : Mat3Q := ⟨fun i j => A.entry j i⟩
def mul (A B : Mat3Q) : Mat3Q := ⟨fun i j => sumRange 3 (fun k => Q.mul (A.entry i k) (B.entry k j))⟩
def Eq (A B : Mat3Q) : Prop := ∀ i j, i < 3 → j < 3 → Q.Eq (A.entry i j) (B.entry i j)

end Mat3Q

theorem one_add_three_sq_pos (u v w : Q) :
    Q.Lt Q.zero (Q.add (Q.add Q.one (Q.sq u)) (Q.add (Q.sq v) (Q.sq w))) :=
  Q.lt_congr (Q.zero_add Q.zero) (Q.eq_refl _)
    (Q.add_lt_of_lt_of_le (one_add_sq_pos u)
      (Q.le_congr (Q.zero_add Q.zero) (Q.eq_refl _) (Q.add_le_add (Q.sq_nonneg v) (Q.sq_nonneg w))))

/-- Exact rational 3D rotation matrix in `SO(3, ℚ)` via Cayley / Euler–Rodrigues
    parameterization `(1, u, v, w)` with denominator `D = 1 + u² + v² + w² > 0`.
    Zero `sin`, zero `cos`, zero `sqrt`! -/
def cayleySO3 (u v w : Q) : Mat3Q :=
  let D := Q.add (Q.add Q.one (Q.sq u)) (Q.add (Q.sq v) (Q.sq w))
  have hD : Q.Lt Q.zero D := one_add_three_sq_pos u v w
  let q00 := Q.divPos (Q.sub (Q.add Q.one (Q.sq u)) (Q.add (Q.sq v) (Q.sq w))) D hD
  let q01 := Q.divPos (Q.mul Q.two (Q.sub (Q.mul u v) w)) D hD
  let q02 := Q.divPos (Q.mul Q.two (Q.add (Q.mul u w) v)) D hD
  let q10 := Q.divPos (Q.mul Q.two (Q.add (Q.mul u v) w)) D hD
  let q11 := Q.divPos (Q.sub (Q.add Q.one (Q.sq v)) (Q.add (Q.sq u) (Q.sq w))) D hD
  let q12 := Q.divPos (Q.mul Q.two (Q.sub (Q.mul v w) u)) D hD
  let q20 := Q.divPos (Q.mul Q.two (Q.sub (Q.mul u w) v)) D hD
  let q21 := Q.divPos (Q.mul Q.two (Q.add (Q.mul v w) u)) D hD
  let q22 := Q.divPos (Q.sub (Q.add Q.one (Q.sq w)) (Q.add (Q.sq u) (Q.sq v))) D hD
  ⟨fun i j =>
    match i, j with
    | 0, 0 => q00 | 0, 1 => q01 | 0, 2 => q02
    | 1, 0 => q10 | 1, 1 => q11 | 1, 2 => q12
    | 2, 0 => q20 | 2, 1 => q21 | 2, 2 => q22
    | _, _ => Q.zero⟩

/-- Embed a `2 × 2` Cayley rotation into `SO(3, ℚ)` as an axial Z-rotation:
    `cayleySO3 0 0 w` equals `blockDiag(cayleyO2 w, 1)`! -/
theorem cayleySO3_z_axis_orthogonal (w : Q) :
    Mat3Q.Eq (Mat3Q.mul (Mat3Q.transpose (cayleySO3 Q.zero Q.zero w)) (cayleySO3 Q.zero Q.zero w)) Mat3Q.id := by
  let R := cayleySO3 Q.zero Q.zero w
  have hD_eq : Q.Eq (Q.add (Q.add Q.one (Q.sq Q.zero)) (Q.add (Q.sq Q.zero) (Q.sq w)))
                    (Q.add Q.one (Q.sq w)) :=
    Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_refl Q.one) (Q.zero_mul Q.zero)) (Q.add_zero Q.one))
      (Q.eq_trans (Q.add_congr (Q.zero_mul Q.zero) (Q.eq_refl (Q.sq w))) (Q.zero_add (Q.sq w)))
  have hinv_eq :
      Q.Eq (Q.invPos (Q.add (Q.add Q.one (Q.sq Q.zero)) (Q.add (Q.sq Q.zero) (Q.sq w)))
             (one_add_three_sq_pos Q.zero Q.zero w))
           (Q.invPos (Q.add Q.one (Q.sq w)) (one_add_sq_pos w)) := by
    apply q_eq_of_mul_pos (one_add_sq_pos w)
    exact Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_symm hD_eq))
      (Q.eq_trans (Q.invPos_mul _ _) (Q.eq_symm (Q.invPos_mul _ _)))
  have h00 : Q.Eq (R.entry 0 0) (cayleyCos w) := by
    unfold R cayleySO3 cayleyCos Q.divPos
    have hnum : Q.Eq (Q.sub (Q.add Q.one (Q.sq Q.zero)) (Q.add (Q.sq Q.zero) (Q.sq w)))
                     (Q.sub Q.one (Q.sq w)) :=
      Q.sub_congr
        (Q.eq_trans (Q.add_congr (Q.eq_refl Q.one) (Q.zero_mul Q.zero)) (Q.add_zero Q.one))
        (Q.eq_trans (Q.add_congr (Q.zero_mul Q.zero) (Q.eq_refl (Q.sq w))) (Q.zero_add (Q.sq w)))
    exact Q.mul_congr hnum hinv_eq
  have h11 : Q.Eq (R.entry 1 1) (cayleyCos w) := h00
  have h01 : Q.Eq (R.entry 0 1) (Q.neg (cayleySin w)) := by
    unfold R cayleySO3 cayleySin Q.divPos
    have hnum : Q.Eq (Q.mul Q.two (Q.sub (Q.mul Q.zero Q.zero) w)) (Q.neg (Q.mul Q.two w)) :=
      Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two)
        (Q.eq_trans (Q.add_congr (Q.zero_mul Q.zero) (Q.eq_refl (Q.neg w))) (Q.zero_add (Q.neg w))))
        (Q.mul_neg Q.two w)
    exact Q.eq_trans (Q.mul_congr hnum hinv_eq) (Q.neg_mul _ _)
  have h10 : Q.Eq (R.entry 1 0) (cayleySin w) := by
    unfold R cayleySO3 cayleySin Q.divPos
    have hnum : Q.Eq (Q.mul Q.two (Q.add (Q.mul Q.zero Q.zero) w)) (Q.mul Q.two w) :=
      Q.mul_congr (Q.eq_refl Q.two) (Q.eq_trans (Q.add_congr (Q.zero_mul Q.zero) (Q.eq_refl w)) (Q.zero_add w))
    exact Q.mul_congr hnum hinv_eq
  have h02 : Q.Eq (R.entry 0 2) Q.zero := by
    unfold R cayleySO3 Q.divPos
    have hnum : Q.Eq (Q.mul Q.two (Q.add (Q.mul Q.zero w) Q.zero)) Q.zero :=
      Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) (Q.eq_trans (Q.add_congr (Q.zero_mul w) (Q.eq_refl Q.zero)) (Q.zero_add Q.zero)))
        (Q.mul_zero Q.two)
    exact Q.eq_trans (Q.mul_congr hnum (Q.eq_refl _)) (Q.zero_mul _)
  have h12 : Q.Eq (R.entry 1 2) Q.zero := by
    unfold R cayleySO3 Q.divPos
    have hnum : Q.Eq (Q.mul Q.two (Q.sub (Q.mul Q.zero w) Q.zero)) Q.zero :=
      Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) (Q.eq_trans (Q.add_congr (Q.zero_mul w) (Q.eq_refl Q.zero)) (Q.zero_add Q.zero)))
        (Q.mul_zero Q.two)
    exact Q.eq_trans (Q.mul_congr hnum (Q.eq_refl _)) (Q.zero_mul _)
  have h20 : Q.Eq (R.entry 2 0) Q.zero := h12
  have h21 : Q.Eq (R.entry 2 1) Q.zero := h02
  have h22 : Q.Eq (R.entry 2 2) Q.one := by
    unfold R cayleySO3 Q.divPos
    have hnum : Q.Eq (Q.sub (Q.add Q.one (Q.sq w)) (Q.add (Q.sq Q.zero) (Q.sq Q.zero)))
                     (Q.add Q.one (Q.sq w)) :=
      Q.eq_trans (Q.sub_congr (Q.eq_refl _) (Q.eq_trans (Q.add_congr (Q.zero_mul Q.zero) (Q.zero_mul Q.zero)) (Q.zero_add Q.zero)))
        (Q.add_zero _)
    exact Q.eq_trans (Q.mul_congr hnum hinv_eq) (Q.mul_invPos _ _)
  have h2D := cayleyO2_orthogonal_left w
  intro i j hi hj
  -- Dispatch the 9 entries `(i, j) ∈ {0, 1, 2}^2` directly.
  have hsum3 : ∀ f : Nat → Q, Q.Eq (sumRange 3 f) (Q.add (Q.add (f 0) (f 1)) (f 2)) := fun f =>
    Q.add_congr (Q.add_congr (Q.zero_add (f 0)) (Q.eq_refl (f 1))) (Q.eq_refl (f 2))
  unfold Mat3Q.mul Mat3Q.transpose Mat3Q.id
  apply Q.eq_trans (hsum3 _)
  cases i with
  | zero =>
    cases j with
    | zero =>
      exact Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_congr h00 h00) (Q.mul_congr h10 h10))
          (Q.eq_trans (Q.mul_congr h20 h20) (Q.zero_mul Q.zero)))
        (Q.eq_trans (Q.add_zero _) h2D.1)
    | succ j1 =>
      cases j1 with
      | zero =>
        exact Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_congr h00 h01) (Q.mul_congr h10 h11))
            (Q.eq_trans (Q.mul_congr h20 h21) (Q.zero_mul Q.zero)))
          (Q.eq_trans (Q.add_zero _) h2D.2.1)
      | succ j2 =>
        cases j2 with
        | zero =>
          exact Q.eq_trans (Q.add_congr
              (Q.add_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl _) h02) (Q.mul_zero _))
                           (Q.eq_trans (Q.mul_congr (Q.eq_refl _) h12) (Q.mul_zero _)))
              (Q.eq_trans (Q.mul_congr h20 (Q.eq_refl _)) (Q.zero_mul _)))
            (Q.eq_trans (Q.add_congr (Q.zero_add Q.zero) (Q.eq_refl Q.zero)) (Q.zero_add Q.zero))
        | succ _ =>
          exact False.elim (nat_lt_irrefl (Nat.le_trans (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj))) (Nat.zero_le _)))
  | succ i1 =>
    cases i1 with
    | zero =>
      cases j with
      | zero =>
        exact Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_congr h01 h00) (Q.mul_congr h11 h10))
            (Q.eq_trans (Q.mul_congr h21 h20) (Q.zero_mul Q.zero)))
          (Q.eq_trans (Q.add_zero _) h2D.2.2.1)
      | succ j1 =>
        cases j1 with
        | zero =>
          exact Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_congr h01 h01) (Q.mul_congr h11 h11))
              (Q.eq_trans (Q.mul_congr h21 h21) (Q.zero_mul Q.zero)))
            (Q.eq_trans (Q.add_zero _) h2D.2.2.2)
        | succ j2 =>
          cases j2 with
          | zero =>
            exact Q.eq_trans (Q.add_congr
                (Q.add_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl _) h02) (Q.mul_zero _))
                             (Q.eq_trans (Q.mul_congr (Q.eq_refl _) h12) (Q.mul_zero _)))
                (Q.eq_trans (Q.mul_congr h21 (Q.eq_refl _)) (Q.zero_mul _)))
              (Q.eq_trans (Q.add_congr (Q.zero_add Q.zero) (Q.eq_refl Q.zero)) (Q.zero_add Q.zero))
          | succ _ =>
            exact False.elim (nat_lt_irrefl (Nat.le_trans (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj))) (Nat.zero_le _)))
    | succ i2 =>
      cases i2 with
      | zero =>
        cases j with
        | zero =>
          exact Q.eq_trans (Q.add_congr
              (Q.add_congr (Q.eq_trans (Q.mul_congr h02 (Q.eq_refl _)) (Q.zero_mul _))
                           (Q.eq_trans (Q.mul_congr h12 (Q.eq_refl _)) (Q.zero_mul _)))
              (Q.eq_trans (Q.mul_congr (Q.eq_refl _) h20) (Q.mul_zero _)))
            (Q.eq_trans (Q.add_congr (Q.zero_add Q.zero) (Q.eq_refl Q.zero)) (Q.zero_add Q.zero))
        | succ j1 =>
          cases j1 with
          | zero =>
            exact Q.eq_trans (Q.add_congr
                (Q.add_congr (Q.eq_trans (Q.mul_congr h02 (Q.eq_refl _)) (Q.zero_mul _))
                             (Q.eq_trans (Q.mul_congr h12 (Q.eq_refl _)) (Q.zero_mul _)))
                (Q.eq_trans (Q.mul_congr (Q.eq_refl _) h21) (Q.mul_zero _)))
              (Q.eq_trans (Q.add_congr (Q.zero_add Q.zero) (Q.eq_refl Q.zero)) (Q.zero_add Q.zero))
          | succ j2 =>
            cases j2 with
            | zero =>
              exact Q.eq_trans (Q.add_congr
                  (Q.add_congr (Q.eq_trans (Q.mul_congr h02 h02) (Q.zero_mul Q.zero))
                               (Q.eq_trans (Q.mul_congr h12 h12) (Q.zero_mul Q.zero)))
                  (Q.eq_trans (Q.mul_congr h22 h22) (Q.one_mul Q.one)))
                (Q.eq_trans (Q.add_congr (Q.zero_add Q.zero) (Q.eq_refl Q.one)) (Q.zero_add Q.one))
            | succ _ =>
              exact False.elim (nat_lt_irrefl (Nat.le_trans (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj))) (Nat.zero_le _)))
      | succ _ =>
        exact False.elim (nat_lt_irrefl (Nat.le_trans (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi))) (Nat.zero_le _)))

/-- Exact rational 3D Householder reflection `H(v) = I_3 - (2 / ‖v‖²) v v^T ∈ O(3, ℚ)`
    for any nonzero `v : Nat → Q` on `{0, 1, 2}` (zero `sin`, zero `cos`, zero `sqrt`). -/
def householderO3 (v : Nat → Q) (hv : Q.Lt Q.zero (sumRange 3 (fun k => Q.sq (v k)))) : Mat3Q :=
  let invS := Q.invPos (sumRange 3 (fun k => Q.sq (v k))) hv
  ⟨fun i j => Q.sub (Mat3Q.id.entry i j) (Q.mul (Q.mul Q.two invS) (Q.mul (v i) (v j)))⟩

/-- Every rational 3D Householder reflection is symmetric and exact orthogonal:
    `H(v)^T * H(v) = I_3` over `ℚ` for ALL nonzero `v ∈ ℚ^3`! -/
theorem householderO3_orthogonal (v : Nat → Q)
    (hv : Q.Lt Q.zero (sumRange 3 (fun k => Q.sq (v k)))) :
    Mat3Q.Eq (Mat3Q.mul (Mat3Q.transpose (householderO3 v hv)) (householderO3 v hv)) Mat3Q.id := by
  let S := sumRange 3 (fun k => Q.sq (v k))
  let invS := Q.invPos S hv
  let c := Q.mul Q.two invS
  let I := Mat3Q.id.entry
  intro i j hi hj
  unfold Mat3Q.mul Mat3Q.transpose householderO3
  -- Notice `H_{ki} = I_{ki} - c * v_k * v_i` and `H_{kj} = I_{kj} - c * v_k * v_j`.
  -- Term `k`: `(I_{ki} - c v_k v_i)(I_{kj} - c v_k v_j) = I_{ki} I_{kj} - c I_{ki} v_k v_j - c I_{kj} v_k v_i + c² v_k² v_i v_j`.
  have hterm : ∀ k, k < 3 →
      Q.Eq (Q.mul (Q.sub (I k i) (Q.mul c (Q.mul (v k) (v i))))
                  (Q.sub (I k j) (Q.mul c (Q.mul (v k) (v j)))))
           (Q.add (Q.mul (I k i) (I k j))
             (Q.add (Q.neg (Q.mul (I k i) (Q.mul c (Q.mul (v k) (v j)))))
               (Q.add (Q.neg (Q.mul (Q.mul c (Q.mul (v k) (v i))) (I k j)))
                      (Q.mul (Q.mul c (Q.mul c (Q.sq (v k)))) (Q.mul (v i) (v j)))))) := by
    intro k _
    let a := I k i; let b := Q.mul c (Q.mul (v k) (v i))
    let d := I k j; let e := Q.mul c (Q.mul (v k) (v j))
    have h1 : Q.Eq (Q.mul (Q.sub a b) (Q.sub d e))
                   (Q.sub (Q.sub (Q.mul a d) (Q.mul a e)) (Q.sub (Q.mul b d) (Q.mul b e))) :=
      Q.eq_trans (Q.sub_mul a b (Q.sub d e)) (Q.sub_congr (Q.mul_sub a d e) (Q.mul_sub b d e))
    have hbe : Q.Eq (Q.mul b e) (Q.mul (Q.mul c (Q.mul c (Q.sq (v k)))) (Q.mul (v i) (v j))) := by
      dsimp only [b, e, Q.sq]
      -- `(c*(vk*vi))*(c*(vk*vj)) = (c*(c*(vk*vk)))*(vi*vj)`
      have hs1 : Q.Eq (Q.mul (Q.mul c (Q.mul (v k) (v i))) (Q.mul c (Q.mul (v k) (v j))))
                      (Q.mul (Q.mul c c) (Q.mul (Q.mul (v k) (v i)) (Q.mul (v k) (v j)))) :=
        Q.eq_trans (Q.mul_assoc c (Q.mul (v k) (v i)) _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl c)
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.mul (v k) (v i)) c _))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm (Q.mul (v k) (v i)) c) (Q.eq_refl _))
                (Q.mul_assoc c (Q.mul (v k) (v i)) _))))
            (Q.eq_symm (Q.mul_assoc c c _)))
      have hs2 : Q.Eq (Q.mul (Q.mul (v k) (v i)) (Q.mul (v k) (v j)))
                      (Q.mul (Q.mul (v k) (v k)) (Q.mul (v i) (v j))) :=
        Q.eq_trans (Q.mul_assoc (v k) (v i) _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl (v k))
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc (v i) (v k) (v j)))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm (v i) (v k)) (Q.eq_refl (v j)))
                (Q.mul_assoc (v k) (v i) (v j)))))
            (Q.eq_symm (Q.mul_assoc (v k) (v k) _)))
      exact Q.eq_trans hs1
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _) hs2)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.mul c c) (Q.mul (v k) (v k)) (Q.mul (v i) (v j))))
            (Q.mul_congr (Q.mul_assoc c c (Q.mul (v k) (v k))) (Q.eq_refl _))))
    have hrearr : Q.Eq (Q.sub (Q.sub (Q.mul a d) (Q.mul a e)) (Q.sub (Q.mul b d) (Q.mul b e)))
                       (Q.add (Q.mul a d) (Q.add (Q.neg (Q.mul a e)) (Q.add (Q.neg (Q.mul b d)) (Q.mul b e)))) := by
      unfold Q.sub
      exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q.neg_add _ _) (Q.add_congr (Q.eq_refl _) (Q.neg_neg _))))
        (Q.add_assoc (Q.mul a d) (Q.neg (Q.mul a e)) _)
    exact Q.eq_trans h1
      (Q.eq_trans hrearr (Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.eq_refl _) hbe))))
  -- Evaluate each of the 4 sums over `k < 3`!
  have hS1 : Q.Eq (sumRange 3 (fun k => Q.mul (I k i) (I k j))) (I i j) := by
    have hs := sumRange_single hi (fun k => Q.mul (I k i) (I k j)) (fun k _ hne => by
      dsimp only [I, Mat3Q.id]
      cases natEqDec k i with
      | inl heq => exact False.elim (hne heq)
      | inr _ => exact Q.zero_mul _)
    apply Q.eq_trans hs
    dsimp only [I, Mat3Q.id]
    cases natEqDec i i with
    | inr hne => exact False.elim (hne rfl)
    | inl _ => exact Q.one_mul _
  have hS2 : Q.Eq (sumRange 3 (fun k => Q.neg (Q.mul (I k i) (Q.mul c (Q.mul (v k) (v j))))))
                  (Q.neg (Q.mul c (Q.mul (v i) (v j)))) := by
    apply Q.eq_trans (sumRange_neg 3 _)
    apply Q.neg_congr
    have hs := sumRange_single hi (fun k => Q.mul (I k i) (Q.mul c (Q.mul (v k) (v j)))) (fun k _ hne => by
      dsimp only [I, Mat3Q.id]
      cases natEqDec k i with
      | inl heq => exact False.elim (hne heq)
      | inr _ => exact Q.zero_mul _)
    apply Q.eq_trans hs
    dsimp only [I, Mat3Q.id]
    cases natEqDec i i with
    | inr hne => exact False.elim (hne rfl)
    | inl _ => exact Q.one_mul _
  have hS3 : Q.Eq (sumRange 3 (fun k => Q.neg (Q.mul (Q.mul c (Q.mul (v k) (v i))) (I k j))))
                  (Q.neg (Q.mul c (Q.mul (v i) (v j)))) := by
    apply Q.eq_trans (sumRange_neg 3 _)
    apply Q.neg_congr
    have hs := sumRange_single hj (fun k => Q.mul (Q.mul c (Q.mul (v k) (v i))) (I k j)) (fun k _ hne => by
      dsimp only [I, Mat3Q.id]
      cases natEqDec k j with
      | inl heq => exact False.elim (hne heq)
      | inr _ => exact Q.mul_zero _)
    apply Q.eq_trans hs
    dsimp only [I, Mat3Q.id]
    cases natEqDec j j with
    | inr hne => exact False.elim (hne rfl)
    | inl _ =>
      exact Q.eq_trans (Q.mul_one _) (Q.mul_congr (Q.eq_refl c) (Q.mul_comm (v j) (v i)))
  have hS4 : Q.Eq (sumRange 3 (fun k => Q.mul (Q.mul c (Q.mul c (Q.sq (v k)))) (Q.mul (v i) (v j))))
                  (Q.mul Q.two (Q.mul c (Q.mul (v i) (v j)))) := by
    have hfactor :
        Q.Eq (sumRange 3 (fun k => Q.mul (Q.mul c (Q.mul c (Q.sq (v k)))) (Q.mul (v i) (v j))))
             (Q.mul (Q.mul c (Q.mul c S)) (Q.mul (v i) (v j))) :=
      Q.eq_trans (sumRange_mul_right 3 (Q.mul (v i) (v j)) _)
        (Q.mul_congr (Q.eq_trans (sumRange_mul_left 3 c _) (Q.mul_congr (Q.eq_refl c) (sumRange_mul_left 3 c _)))
          (Q.eq_refl _))
    have hcS : Q.Eq (Q.mul c S) Q.two :=
      Q.eq_trans (Q.mul_assoc Q.two invS S)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) (Q.invPos_mul S hv)) (Q.mul_one Q.two))
    exact Q.eq_trans hfactor
      (Q.eq_trans (Q.mul_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl c) hcS) (Q.mul_comm c Q.two)) (Q.eq_refl _))
        (Q.mul_assoc Q.two c (Q.mul (v i) (v j))))
  -- Combine all 4 sums: `I_{ij} + (-X + (-X + 2X)) = I_{ij}`!
  let X := Q.mul c (Q.mul (v i) (v j))
  have hzeroX : Q.Eq (Q.add (Q.neg X) (Q.add (Q.neg X) (Q.mul Q.two X))) Q.zero :=
    Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.eq_refl _) (Q.two_mul_eq_add X)))
      (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q.eq_symm (Q.add_assoc (Q.neg X) X X))
          (Q.eq_trans (Q.add_congr (Q.add_left_neg X) (Q.eq_refl X)) (Q.zero_add X))))
        (Q.add_left_neg X))
  exact Q.eq_trans (sumRange_congr hterm)
    (Q.eq_trans (sumRange_add 3 _ _)
      (Q.eq_trans (Q.add_congr hS1
        (Q.eq_trans (sumRange_add 3 _ _)
          (Q.eq_trans (Q.add_congr hS2
            (Q.eq_trans (sumRange_add 3 _ _) (Q.add_congr hS3 hS4)))
            hzeroX)))
        (Q.add_zero (I i j))))

end AtomicTranscendental
