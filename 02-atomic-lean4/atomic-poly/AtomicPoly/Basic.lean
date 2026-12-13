/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicPoly.Basic
----------------
Exact univariate rational polynomials (`Poly := List Q`, little-endian coefficients),
exact Horner evaluation, and ring homomorphisms built strictly on `AtomicRat`
(zero Mathlib, literal empty axiom set `[]`).
-/

import AtomicRat

namespace AtomicPoly

open AtomicRat

/-- Univariate rational polynomial as little-endian coefficient list `[a₀, a₁, …, a_d]`. -/
abbrev Poly := List Q

/-- Exact Horner evaluation `eval [a₀, a₁, …] x = a₀ + x * eval [a₁, …] x`. -/
def eval : Poly → Q → Q
  | [], _ => Q.zero
  | c :: cs, x => Q.add c (Q.mul x (eval cs x))

def zero : Poly := []
def const (c : Q) : Poly := [c]
def varX : Poly := [Q.zero, Q.one]

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => Q.add a b :: add ps qs

def neg : Poly → Poly
  | [] => []
  | a :: ps => Q.neg a :: neg ps

def sub (p q : Poly) : Poly := add p (neg q)

def scale (c : Q) : Poly → Poly
  | [] => []
  | a :: ps => Q.mul c a :: scale c ps

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: ps, q => add (scale a q) (Q.zero :: mul ps q)

def sq (p : Poly) : Poly := mul p p

def pow (p : Poly) : Nat → Poly
  | 0 => const Q.one
  | k + 1 => mul (pow p k) p

/-- Pointwise rational equality of two polynomials. -/
def PointwiseEq (p q : Poly) : Prop := ∀ x : Q, Q.Eq (eval p x) (eval q x)

/-! ### Exact Horner Evaluation Homomorphisms (100% Literal `[]`) -/

theorem eval_zero (x : Q) : Q.Eq (eval zero x) Q.zero := Q.eq_refl Q.zero

theorem eval_const (c x : Q) : Q.Eq (eval (const c) x) c :=
  Q.eq_trans (Q.add_congr (Q.eq_refl c) (Q.mul_zero x)) (Q.add_zero c)

theorem eval_varX (x : Q) : Q.Eq (eval varX x) x :=
  Q.eq_trans (Q.zero_add _)
    (Q.eq_trans (Q.mul_congr (Q.eq_refl x) (eval_const Q.one x)) (Q.mul_one x))

theorem eval_congr (p : Poly) {x y : Q} (h : Q.Eq x y) : Q.Eq (eval p x) (eval p y) := by
  induction p with
  | nil => exact Q.eq_refl Q.zero
  | cons c cs ih =>
    exact Q.add_congr (Q.eq_refl c) (Q.mul_congr h ih)

theorem eval_add (p q : Poly) (x : Q) : Q.Eq (eval (add p q) x) (Q.add (eval p x) (eval q x)) := by
  induction p generalizing q with
  | nil => exact Q.eq_symm (Q.zero_add (eval q x))
  | cons a ps ih =>
    cases q with
    | nil => exact Q.eq_symm (Q.add_zero (eval (a :: ps) x))
    | cons b qs =>
      change Q.Eq (Q.add (Q.add a b) (Q.mul x (eval (add ps qs) x)))
                  (Q.add (Q.add a (Q.mul x (eval ps x))) (Q.add b (Q.mul x (eval qs x))))
      have h1 : Q.Eq (Q.mul x (eval (add ps qs) x))
                     (Q.add (Q.mul x (eval ps x)) (Q.mul x (eval qs x))) :=
        Q.eq_trans (Q.mul_congr (Q.eq_refl x) (ih qs)) (Q.mul_add x (eval ps x) (eval qs x))
      apply Q.eq_trans (Q.add_congr (Q.eq_refl (Q.add a b)) h1)
      let u := Q.mul x (eval ps x); let v := Q.mul x (eval qs x)
      exact Q.eq_trans (Q.add_assoc a b (Q.add u v))
        (Q.eq_trans (Q.add_congr (Q.eq_refl a)
          (Q.eq_trans (Q.eq_symm (Q.add_assoc b u v))
            (Q.eq_trans (Q.add_congr (Q.add_comm b u) (Q.eq_refl v))
              (Q.add_assoc u b v))))
          (Q.eq_symm (Q.add_assoc a u (Q.add b v))))

theorem eval_neg (p : Poly) (x : Q) : Q.Eq (eval (neg p) x) (Q.neg (eval p x)) := by
  induction p with
  | nil => exact Q.eq_refl Q.zero
  | cons a ps ih =>
    exact Q.eq_trans
      (Q.add_congr (Q.eq_refl (Q.neg a)) (Q.eq_trans (Q.mul_congr (Q.eq_refl x) ih) (Q.mul_neg x (eval ps x))))
      (Q.eq_symm (Q.neg_add a (Q.mul x (eval ps x))))

theorem eval_sub (p q : Poly) (x : Q) : Q.Eq (eval (sub p q) x) (Q.sub (eval p x) (eval q x)) :=
  Q.eq_trans (eval_add p (neg q) x) (Q.add_congr (Q.eq_refl _) (eval_neg q x))

theorem eval_scale (c : Q) (p : Poly) (x : Q) : Q.Eq (eval (scale c p) x) (Q.mul c (eval p x)) := by
  induction p with
  | nil => exact Q.eq_symm (Q.mul_zero c)
  | cons a ps ih =>
    have h1 : Q.Eq (Q.mul x (eval (scale c ps) x)) (Q.mul c (Q.mul x (eval ps x))) :=
      Q.eq_trans (Q.mul_congr (Q.eq_refl x) ih)
        (Q.eq_trans (Q.eq_symm (Q.mul_assoc x c (eval ps x)))
          (Q.eq_trans (Q.mul_congr (Q.mul_comm x c) (Q.eq_refl (eval ps x)))
            (Q.mul_assoc c x (eval ps x))))
    exact Q.eq_trans (Q.add_congr (Q.eq_refl (Q.mul c a)) h1) (Q.eq_symm (Q.mul_add c a _))

theorem eval_mul (p q : Poly) (x : Q) : Q.Eq (eval (mul p q) x) (Q.mul (eval p x) (eval q x)) := by
  induction p with
  | nil => exact Q.eq_symm (Q.zero_mul (eval q x))
  | cons a ps ih =>
    change Q.Eq (eval (add (scale a q) (Q.zero :: mul ps q)) x)
                (Q.mul (Q.add a (Q.mul x (eval ps x))) (eval q x))
    have hshift : Q.Eq (eval (Q.zero :: mul ps q) x) (Q.mul (Q.mul x (eval ps x)) (eval q x)) :=
      Q.eq_trans (Q.zero_add (Q.mul x (eval (mul ps q) x)))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl x) ih) (Q.eq_symm (Q.mul_assoc x (eval ps x) (eval q x))))
    exact Q.eq_trans (eval_add (scale a q) (Q.zero :: mul ps q) x)
      (Q.eq_trans (Q.add_congr (eval_scale a q x) hshift) (Q.eq_symm (Q.add_mul a _ _)))

theorem eval_sq (p : Poly) (x : Q) : Q.Eq (eval (sq p) x) (Q.sq (eval p x)) :=
  eval_mul p p x

theorem eval_pow (p : Poly) (k : Nat) (x : Q) : Q.Eq (eval (pow p k) x) (Q.pow (eval p x) k) := by
  induction k with
  | zero => exact eval_const Q.one x
  | succ m ih => exact Q.eq_trans (eval_mul (pow p m) p x) (Q.mul_congr ih (Q.eq_refl _))

end AtomicPoly
