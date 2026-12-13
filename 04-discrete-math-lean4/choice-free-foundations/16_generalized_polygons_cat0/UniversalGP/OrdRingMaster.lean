-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
-- Copyright 2026 David Vostřák
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
--
-- Constructive Linearly Ordered Commutative Rings, Generic Quadratic Extension Functor
-- (producing Z, Z[sqrt(2)], Z[sqrt(3)], and Z[sqrt(2), sqrt(2+sqrt(2))]), and the
-- Universal Discrete Maximum Principle for Generalized Polygons of ANY order (m >= 3).
-- Zero Mathlib, Zero Real, Zero Classical.choice, Zero sorry, Zero native_decide.

import UniversalGP.RatCat0Core

set_option linter.unusedSimpArgs false

namespace UniversalGP.OrdRingMaster

open UniversalGP.RatCat0Core

/-! ## Section 1: Constructive Linearly Ordered Commutative Integral Domain -/

structure OrdRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  ofInt : Int → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ x y, ofInt (x + y) = add (ofInt x) (ofInt y)
  ofInt_mul : ∀ x y, ofInt (x * y) = mul (ofInt x) (ofInt y)
  nonneg : carrier → Prop
  decNonneg : ∀ x, Decidable (nonneg x)
  nonneg_zero : nonneg zero
  nonneg_one : nonneg one
  one_ne_zero : one ≠ zero
  nonneg_add : ∀ {x y}, nonneg x → nonneg y → nonneg (add x y)
  nonneg_mul : ∀ {x y}, nonneg x → nonneg y → nonneg (mul x y)
  nonneg_total : ∀ x, nonneg x ∨ nonneg (neg x)
  nonneg_antisymm : ∀ {x}, nonneg x → nonneg (neg x) → x = zero
  mul_eq_zero : ∀ {x y}, mul x y = zero → x = zero ∨ y = zero

namespace OrdRing

variable (R : OrdRing)

def sub (a b : R.carrier) : R.carrier := R.add a (R.neg b)
def le (a b : R.carrier) : Prop := R.nonneg (R.sub b a)
def lt (a b : R.carrier) : Prop := R.le a b ∧ a ≠ b

instance instDecLe (a b : R.carrier) : Decidable (R.le a b) := R.decNonneg (R.sub b a)

theorem add_zero (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem neg_add (a : R.carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

theorem mul_one (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem right_distrib (a b c : R.carrier) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem add_left_cancel {a b c : R.carrier} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at h1
  exact h1

theorem neg_unique {a b : R.carrier} (h : R.add a b = R.zero) : b = R.neg a := by
  apply R.add_left_cancel (a := a)
  rw [h, R.add_neg]

theorem neg_zero : R.neg R.zero = R.zero :=
  (R.neg_unique (R.zero_add R.zero)).symm

theorem neg_neg (a : R.carrier) : R.neg (R.neg a) = a :=
  (R.neg_unique (R.neg_add a)).symm

theorem neg_add_rev (a b : R.carrier) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm; apply R.neg_unique
  calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by
          rw [R.add_assoc a b, ← R.add_assoc b (R.neg a), R.add_comm b (R.neg a),
              R.add_assoc (R.neg a) b, ← R.add_assoc a (R.neg a)]
    _ = R.add R.zero R.zero := by rw [R.add_neg, R.add_neg]
    _ = R.zero := R.zero_add R.zero

theorem mul_zero (a : R.carrier) : R.mul a R.zero = R.zero := by
  apply R.add_left_cancel (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, R.add_zero]

theorem zero_mul (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, R.mul_zero]

instance instAddAssoc : Std.Associative R.add := ⟨R.add_assoc⟩
instance instAddComm : Std.Commutative R.add := ⟨R.add_comm⟩
instance instMulAssoc : Std.Associative R.mul := ⟨R.mul_assoc⟩
instance instMulComm : Std.Commutative R.mul := ⟨R.mul_comm⟩

theorem mul_neg (a b : R.carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.neg_unique
  rw [← R.left_distrib, R.add_neg, R.mul_zero]

theorem neg_mul (a b : R.carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

theorem neg_mul_neg (a b : R.carrier) : R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [R.neg_mul, R.mul_neg, R.neg_neg]

theorem mul_sub (a b c : R.carrier) : R.mul a (R.sub b c) = R.sub (R.mul a b) (R.mul a c) := by
  unfold sub; rw [R.left_distrib, R.mul_neg]

theorem sub_mul (a b c : R.carrier) : R.mul (R.sub a b) c = R.sub (R.mul a c) (R.mul b c) := by
  unfold sub; rw [R.right_distrib, R.neg_mul]

theorem sub_self (a : R.carrier) : R.sub a a = R.zero := R.add_neg a

theorem sub_zero (a : R.carrier) : R.sub a R.zero = a := by
  unfold sub; rw [R.neg_zero, R.add_zero]

theorem neg_sub (a b : R.carrier) : R.neg (R.sub a b) = R.sub b a := by
  unfold sub; rw [R.neg_add_rev, R.neg_neg, R.add_comm]

theorem sub_add_sub (a b c : R.carrier) : R.add (R.sub a b) (R.sub b c) = R.sub a c := by
  unfold sub
  rw [R.add_assoc a (R.neg b), ← R.add_assoc (R.neg b) b, R.neg_add, R.zero_add]

theorem sub_eq_zero {a b : R.carrier} (h : R.sub a b = R.zero) : a = b := by
  have h1 := congrArg (fun z => R.add z b) h
  unfold sub at h1
  rw [R.add_assoc, R.neg_add, R.add_zero, R.zero_add] at h1
  exact h1

theorem le_iff_nonneg_sub (a b : R.carrier) : R.le a b ↔ R.nonneg (R.sub b a) := Iff.rfl

theorem zero_le_iff (a : R.carrier) : R.le R.zero a ↔ R.nonneg a := by
  unfold le; rw [R.sub_zero]

theorem le_zero_iff (a : R.carrier) : R.le a R.zero ↔ R.nonneg (R.neg a) := by
  unfold le sub; rw [R.zero_add]

theorem le_refl (a : R.carrier) : R.le a a := by
  unfold le; rw [R.sub_self]; exact R.nonneg_zero

theorem le_trans {a b c : R.carrier} (h1 : R.le a b) (h2 : R.le b c) : R.le a c := by
  unfold le at h1 h2 ⊢
  have hsum := R.nonneg_add h2 h1
  rw [R.sub_add_sub] at hsum
  exact hsum

theorem le_total (a b : R.carrier) : R.le a b ∨ R.le b a := by
  unfold le
  rcases R.nonneg_total (R.sub b a) with h | h
  · exact Or.inl h
  · rw [R.neg_sub] at h; exact Or.inr h

theorem le_antisymm {a b : R.carrier} (h1 : R.le a b) (h2 : R.le b a) : a = b := by
  unfold le at h1 h2
  rw [← R.neg_sub b a] at h2
  exact (R.sub_eq_zero (R.nonneg_antisymm h1 h2)).symm

theorem add_le_add {a b c d : R.carrier} (h1 : R.le a b) (h2 : R.le c d) :
    R.le (R.add a c) (R.add b d) := by
  unfold le at h1 h2 ⊢
  have hsum := R.nonneg_add h1 h2
  have heq : R.sub (R.add b d) (R.add a c) = R.add (R.sub b a) (R.sub d c) := by
    unfold sub; rw [R.neg_add_rev]
    rw [R.add_assoc b d, ← R.add_assoc d (R.neg a), R.add_comm d (R.neg a),
        R.add_assoc (R.neg a) d, ← R.add_assoc b (R.neg a)]
  rw [heq]; exact hsum

theorem mul_le_mul_of_nonneg_left {k a b : R.carrier} (hk : R.nonneg k) (h : R.le a b) :
    R.le (R.mul k a) (R.mul k b) := by
  unfold le at h ⊢
  rw [← R.mul_sub]
  exact R.nonneg_mul hk h

theorem mul_le_mul_of_nonneg_right {k a b : R.carrier} (hk : R.nonneg k) (h : R.le a b) :
    R.le (R.mul a k) (R.mul b k) := by
  rw [R.mul_comm a k, R.mul_comm b k]
  exact R.mul_le_mul_of_nonneg_left hk h

theorem sq_nonneg (a : R.carrier) : R.nonneg (R.mul a a) := by
  rcases R.nonneg_total a with h | h
  · exact R.nonneg_mul h h
  · have hm := R.nonneg_mul h h
    rw [R.neg_mul_neg] at hm; exact hm

theorem le_of_mul_pos_left {k a b : R.carrier} (hk : R.lt R.zero k) (h : R.le (R.mul k a) (R.mul k b)) :
    R.le a b := by
  rcases R.le_total a b with hab | hba
  · exact hab
  · have hsub : R.nonneg (R.sub a b) := hba
    have hmul_pos : R.nonneg (R.mul k (R.sub a b)) :=
      R.nonneg_mul ((R.zero_le_iff k).mp hk.1) hsub
    rw [R.mul_sub] at hmul_pos
    have heq : R.mul k a = R.mul k b := R.le_antisymm h hmul_pos
    have h0 : R.mul k (R.sub a b) = R.zero := by
      rw [R.mul_sub, heq, R.sub_self]
    rcases R.mul_eq_zero h0 with hk0 | hab0
    · exact False.elim (hk.2 hk0.symm)
    · rw [R.sub_eq_zero hab0]; exact R.le_refl b

theorem le_of_mul_pos_right {k a b : R.carrier} (hk : R.lt R.zero k) (h : R.le (R.mul a k) (R.mul b k)) :
    R.le a b := by
  rw [R.mul_comm a k, R.mul_comm b k] at h
  exact R.le_of_mul_pos_left hk h

theorem le_of_sq_le_sq_nonneg {a b : R.carrier} (hb : R.nonneg b)
    (h : R.le (R.mul a a) (R.mul b b)) : R.le a b := by
  rcases R.le_total a b with hab | hba
  · exact hab
  · have hdiff : R.nonneg (R.sub a b) := hba
    have ha : R.nonneg a := (R.zero_le_iff a).mp (R.le_trans ((R.zero_le_iff b).mpr hb) hba)
    have hsum : R.nonneg (R.add a b) := R.nonneg_add ha hb
    have hprod : R.nonneg (R.mul (R.sub a b) (R.add a b)) := R.nonneg_mul hdiff hsum
    have hid : R.mul (R.sub a b) (R.add a b) = R.sub (R.mul a a) (R.mul b b) := by
      rw [R.sub_mul, R.left_distrib, R.left_distrib, R.mul_comm b a]
      unfold sub
      rw [R.neg_add_rev, R.add_assoc (R.mul a a), ← R.add_assoc (R.mul a b),
          R.add_neg, R.zero_add]
    rw [hid] at hprod
    have hsq_eq : R.mul a a = R.mul b b := R.le_antisymm h hprod
    have h0 : R.mul (R.sub a b) (R.add a b) = R.zero := by rw [hid, hsq_eq, R.sub_self]
    rcases R.mul_eq_zero h0 with hd0 | hs0
    · rw [R.sub_eq_zero hd0]; exact R.le_refl b
    · have hb0 : b = R.zero := by
        apply R.nonneg_antisymm hb
        have hnb : R.neg b = a := by
          symm; apply R.neg_unique; rw [R.add_comm]; exact hs0
        rw [hnb]; exact ha
      have ha0 : a = R.zero := by rw [hb0, R.add_zero] at hs0; exact hs0
      rw [ha0, hb0]; exact R.le_refl R.zero

theorem ofInt_nonneg : ∀ {z : Int}, 0 ≤ z → R.nonneg (R.ofInt z) := by
  intro z hz
  have hcast : z = (z.toNat : Int) := by omega
  rw [hcast]
  induction z.toNat with
  | zero => rw [show ((0 : Nat) : Int) = 0 from rfl, R.ofInt_zero]; exact R.nonneg_zero
  | succ k ih =>
    have hs : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hs, R.ofInt_add, R.ofInt_one]
    exact R.nonneg_add ih R.nonneg_one

theorem ofInt_le {x y : Int} (h : x ≤ y) : R.le (R.ofInt x) (R.ofInt y) := by
  have hd : 0 ≤ y - x := by omega
  have hnn := R.ofInt_nonneg hd
  have heq : R.sub (R.ofInt y) (R.ofInt x) = R.ofInt (y - x) := by
    apply R.add_left_cancel (a := R.ofInt x)
    unfold sub
    rw [R.add_comm (R.ofInt y) (R.neg (R.ofInt x)), ← R.add_assoc, R.add_neg, R.zero_add,
        ← R.ofInt_add]
    congr 1; omega
  unfold le; rw [heq]; exact hnn

end OrdRing

/-! ## Section 2: `IntOrdRing` and Generic Quadratic Extension Functor `QuadExt` -/

abbrev IntOrdRing : OrdRing where
  carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  ofInt := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun _ _ => rfl
  ofInt_mul := fun _ _ => rfl
  nonneg := fun x => 0 ≤ x
  decNonneg := fun x => Int.decLe 0 x
  nonneg_zero := Int.le_refl 0
  nonneg_one := by decide
  one_ne_zero := by decide
  nonneg_add := fun hx hy => by omega
  nonneg_mul := fun hx hy => Int.mul_nonneg hx hy
  nonneg_total := fun x => by
    rcases Int.le_total 0 x with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  nonneg_antisymm := fun hx hnx => by omega
  mul_eq_zero := fun h => Int.mul_eq_zero.mp h

/-- Quadratic extension `R[sqrt(D)]` as pairs `(a, b)` representing `a + b*sqrt(D)`. -/
structure QPair (α : Type) where
  re : α
  im : α
  deriving DecidableEq

section QuadExtBuild

variable (R : OrdRing) (D : R.carrier)

def qeAdd (x y : QPair R.carrier) : QPair R.carrier :=
  ⟨R.add x.re y.re, R.add x.im y.im⟩

def qeNeg (x : QPair R.carrier) : QPair R.carrier :=
  ⟨R.neg x.re, R.neg x.im⟩

def qeMul (x y : QPair R.carrier) : QPair R.carrier :=
  ⟨R.add (R.mul x.re y.re) (R.mul D (R.mul x.im y.im)),
   R.add (R.mul x.re y.im) (R.mul x.im y.re)⟩

def qeZero : QPair R.carrier := ⟨R.zero, R.zero⟩
def qeOne : QPair R.carrier := ⟨R.one, R.zero⟩
def qeOfInt (z : Int) : QPair R.carrier := ⟨R.ofInt z, R.zero⟩

def qeNonneg (x : QPair R.carrier) : Prop :=
  (R.nonneg x.re ∧ R.nonneg x.im) ∨
  (R.nonneg x.re ∧ R.nonneg (R.neg x.im) ∧ R.le (R.mul D (R.mul x.im x.im)) (R.mul x.re x.re)) ∨
  (R.nonneg (R.neg x.re) ∧ R.nonneg x.im ∧ R.le (R.mul x.re x.re) (R.mul D (R.mul x.im x.im)))

def qeDecNonneg (x : QPair R.carrier) : Decidable (qeNonneg R D x) := by
  unfold qeNonneg
  haveI := R.decNonneg x.re
  haveI := R.decNonneg x.im
  haveI := R.decNonneg (R.neg x.re)
  haveI := R.decNonneg (R.neg x.im)
  haveI := R.instDecLe (R.mul D (R.mul x.im x.im)) (R.mul x.re x.re)
  haveI := R.instDecLe (R.mul x.re x.re) (R.mul D (R.mul x.im x.im))
  infer_instance

theorem qe_norm_mul (a b c d : R.carrier) :
    R.sub (R.mul (R.add (R.mul a c) (R.mul D (R.mul b d))) (R.add (R.mul a c) (R.mul D (R.mul b d))))
          (R.mul D (R.mul (R.add (R.mul a d) (R.mul b c)) (R.add (R.mul a d) (R.mul b c)))) =
    R.mul (R.sub (R.mul a a) (R.mul D (R.mul b b))) (R.sub (R.mul c c) (R.mul D (R.mul d d))) := by
  -- Expand both sides in terms of 4 monomials: a^2 c^2, D^2 b^2 d^2, D a^2 d^2, D b^2 c^2, plus cross term 2*D*a*b*c*d
  let p := R.mul a c
  let q := R.mul D (R.mul b d)
  let r := R.mul a d
  let s := R.mul b c
  have h1 : R.mul (R.add p q) (R.add p q) =
      R.add (R.add (R.mul p p) (R.mul q q)) (R.add (R.mul p q) (R.mul p q)) := by
    rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_comm q p]
    rw [R.add_assoc (R.mul p p), ← R.add_assoc (R.mul p q) (R.mul p q),
        R.add_comm (R.add (R.mul p q) (R.mul p q)) (R.mul q q), ← R.add_assoc (R.mul p p)]
  have h2 : R.mul D (R.mul (R.add r s) (R.add r s)) =
      R.add (R.add (R.mul D (R.mul r r)) (R.mul D (R.mul s s)))
            (R.add (R.mul D (R.mul r s)) (R.mul D (R.mul r s))) := by
    rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_comm s r]
    rw [R.add_assoc (R.mul r r), ← R.add_assoc (R.mul r s) (R.mul r s),
        R.add_comm (R.add (R.mul r s) (R.mul r s)) (R.mul s s), ← R.add_assoc (R.mul r r)]
    rw [R.left_distrib, R.left_distrib, R.left_distrib]
  have hcross : R.mul p q = R.mul D (R.mul r s) := by
    dsimp only [p, q, r, s]; ac_rfl
  have hL : R.sub (R.mul (R.add p q) (R.add p q)) (R.mul D (R.mul (R.add r s) (R.add r s))) =
      R.sub (R.add (R.mul p p) (R.mul q q)) (R.add (R.mul D (R.mul r r)) (R.mul D (R.mul s s))) := by
    rw [h1, h2, hcross]
    unfold OrdRing.sub
    rw [R.neg_add_rev]
    let X := R.add (R.mul p p) (R.mul q q)
    let Y := R.add (R.mul D (R.mul r r)) (R.mul D (R.mul s s))
    let Z := R.add (R.mul D (R.mul r s)) (R.mul D (R.mul r s))
    have hre : R.add (R.add X Z) (R.add (R.neg Y) (R.neg Z)) = R.add (R.add X (R.neg Y)) (R.add Z (R.neg Z)) := by ac_rfl
    rw [hre, R.add_neg, R.add_zero]
  rw [hL]
  have hR : R.mul (R.sub (R.mul a a) (R.mul D (R.mul b b))) (R.sub (R.mul c c) (R.mul D (R.mul d d))) =
      R.sub (R.add (R.mul (R.mul a a) (R.mul c c)) (R.mul (R.mul D (R.mul b b)) (R.mul D (R.mul d d))))
            (R.add (R.mul (R.mul a a) (R.mul D (R.mul d d))) (R.mul (R.mul D (R.mul b b)) (R.mul c c))) := by
    rw [R.sub_mul, R.mul_sub, R.mul_sub]
    unfold OrdRing.sub
    rw [R.neg_add_rev, R.neg_add_rev, R.neg_neg]
    ac_rfl
  rw [hR]
  have m1 : R.mul p p = R.mul (R.mul a a) (R.mul c c) := by dsimp only [p]; ac_rfl
  have m2 : R.mul q q = R.mul (R.mul D (R.mul b b)) (R.mul D (R.mul d d)) := by dsimp only [q]; ac_rfl
  have m3 : R.mul D (R.mul r r) = R.mul (R.mul a a) (R.mul D (R.mul d d)) := by dsimp only [r]; ac_rfl
  have m4 : R.mul D (R.mul s s) = R.mul (R.mul D (R.mul b b)) (R.mul c c) := by dsimp only [s]; ac_rfl
  rw [m1, m2, m3, m4]

theorem qe_add_mixed_bound (_hD_pos : R.lt R.zero D)
    {u v w z : R.carrier} (hu : R.nonneg u) (hv : R.nonneg v) (_hw : R.nonneg w) (hz : R.nonneg z)
    (h1 : R.le (R.mul D (R.mul v v)) (R.mul u u))
    (h2 : R.le (R.mul w w) (R.mul D (R.mul z z)))
    (huw : R.le w u) (hzv : R.le z v) :
    R.le (R.mul D (R.mul (R.sub v z) (R.sub v z))) (R.mul (R.sub u w) (R.sub u w)) := by
  match R.decNonneg (R.neg v) with
  | isTrue hnv =>
    have hv0 : v = R.zero := R.nonneg_antisymm hv hnv
    have hz0 : z = R.zero := R.le_antisymm (by rw [hv0] at hzv; exact hzv) ((R.zero_le_iff z).mpr hz)
    rw [hv0, hz0, R.sub_self, R.mul_zero, R.mul_zero]
    exact (R.zero_le_iff _).mpr (R.sq_nonneg _)
  | isFalse hnv =>
    have hv0 : v ≠ R.zero := fun h => hnv (by rw [h, R.neg_zero]; exact R.nonneg_zero)
    have hv_pos : R.lt R.zero v := ⟨(R.zero_le_iff v).mpr hv, fun h => hv0 h.symm⟩
    have hv2_pos : R.lt R.zero (R.mul v v) :=
      ⟨(R.zero_le_iff _).mpr (R.nonneg_mul hv hv), fun h => by
        rcases R.mul_eq_zero h.symm with h0 | h0 <;> exact hv0 h0⟩
    -- Prove v*w ≤ u*z via squares: (v*w)^2 ≤ (u*z)^2!
    have hvw_le_uz : R.le (R.mul v w) (R.mul u z) := by
      apply R.le_of_sq_le_sq_nonneg (R.nonneg_mul hu hz)
      have hsq1 : R.mul (R.mul v w) (R.mul v w) = R.mul (R.mul v v) (R.mul w w) := by
        rw [R.mul_assoc v w, ← R.mul_assoc w v w, R.mul_comm w v, R.mul_assoc v w w, ← R.mul_assoc v v]
      have hsq2 : R.mul (R.mul u z) (R.mul u z) = R.mul (R.mul u u) (R.mul z z) := by
        rw [R.mul_assoc u z, ← R.mul_assoc z u z, R.mul_comm z u, R.mul_assoc u z z, ← R.mul_assoc u u]
      rw [hsq1, hsq2]
      apply R.le_trans (b := R.mul (R.mul v v) (R.mul D (R.mul z z)))
      · exact R.mul_le_mul_of_nonneg_left (R.sq_nonneg v) h2
      · have hre : R.mul (R.mul v v) (R.mul D (R.mul z z)) = R.mul (R.mul D (R.mul v v)) (R.mul z z) := by
          rw [← R.mul_assoc, R.mul_comm (R.mul v v) D]
        rw [hre]
        exact R.mul_le_mul_of_nonneg_right (R.sq_nonneg z) h1
    -- Hence u*(v - z) ≤ v*(u - w)!
    have huvz : R.le (R.mul u (R.sub v z)) (R.mul v (R.sub u w)) := by
      rw [R.mul_sub, R.mul_sub]
      unfold OrdRing.le
      have heq : R.sub (R.sub (R.mul v u) (R.mul v w)) (R.sub (R.mul u v) (R.mul u z)) =
          R.sub (R.mul u z) (R.mul v w) := by
        unfold OrdRing.sub
        rw [R.neg_add_rev, R.neg_neg, R.mul_comm v u]
        have hre : R.add (R.add (R.mul u v) (R.neg (R.mul v w))) (R.add (R.neg (R.mul u v)) (R.mul u z)) =
            R.add (R.add (R.mul u v) (R.neg (R.mul u v))) (R.add (R.mul u z) (R.neg (R.mul v w))) := by ac_rfl
        rw [hre, R.add_neg, R.zero_add]
      rw [heq]; exact hvw_le_uz
    -- Square both sides: u^2*(v - z)^2 ≤ v^2*(u - w)^2!
    have huvz_nn : R.nonneg (R.mul u (R.sub v z)) := R.nonneg_mul hu hzv
    have hv_uw_nn : R.nonneg (R.mul v (R.sub u w)) := R.nonneg_mul hv huw
    have hsq_uv : R.le (R.mul (R.mul u (R.sub v z)) (R.mul u (R.sub v z)))
                       (R.mul (R.mul v (R.sub u w)) (R.mul v (R.sub u w))) :=
      R.le_trans (R.mul_le_mul_of_nonneg_left huvz_nn huvz)
                 (R.mul_le_mul_of_nonneg_right hv_uw_nn huvz)
    have hL : R.mul (R.mul u (R.sub v z)) (R.mul u (R.sub v z)) =
        R.mul (R.mul u u) (R.mul (R.sub v z) (R.sub v z)) := by
      rw [R.mul_assoc u, ← R.mul_assoc (R.sub v z) u, R.mul_comm (R.sub v z) u,
          R.mul_assoc u (R.sub v z), ← R.mul_assoc u u]
    have hR : R.mul (R.mul v (R.sub u w)) (R.mul v (R.sub u w)) =
        R.mul (R.mul v v) (R.mul (R.sub u w) (R.sub u w)) := by
      rw [R.mul_assoc v, ← R.mul_assoc (R.sub u w) v, R.mul_comm (R.sub u w) v,
          R.mul_assoc v (R.sub u w), ← R.mul_assoc v v]
    rw [hL, hR] at hsq_uv
    have hchain : R.le (R.mul (R.mul v v) (R.mul D (R.mul (R.sub v z) (R.sub v z))))
                       (R.mul (R.mul v v) (R.mul (R.sub u w) (R.sub u w))) := by
      have hre : R.mul (R.mul v v) (R.mul D (R.mul (R.sub v z) (R.sub v z))) =
          R.mul (R.mul D (R.mul v v)) (R.mul (R.sub v z) (R.sub v z)) := by
        rw [← R.mul_assoc, R.mul_comm (R.mul v v) D]
      rw [hre]
      exact R.le_trans (R.mul_le_mul_of_nonneg_right (R.sq_nonneg _) h1) hsq_uv
    exact R.le_of_mul_pos_left hv2_pos hchain

theorem qe_add_mixed_bound2 (hD_pos : R.lt R.zero D)
    {u v w z : R.carrier} (hu : R.nonneg u) (hv : R.nonneg v) (hw : R.nonneg w) (hz : R.nonneg z)
    (h1 : R.le (R.mul D (R.mul v v)) (R.mul u u))
    (h2 : R.le (R.mul w w) (R.mul D (R.mul z z)))
    (hwu : R.le u w) (hvz : R.le v z) :
    R.le (R.mul (R.sub w u) (R.sub w u)) (R.mul D (R.mul (R.sub z v) (R.sub z v))) := by
  match R.decNonneg (R.neg z) with
  | isTrue hnz =>
    have hz0 : z = R.zero := R.nonneg_antisymm hz hnz
    have hv0 : v = R.zero := R.le_antisymm (by rw [hz0] at hvz; exact hvz) ((R.zero_le_iff v).mpr hv)
    have hw2 : R.le (R.mul w w) R.zero := by rw [hz0, R.mul_zero, R.mul_zero] at h2; exact h2
    have hw0 : w = R.zero := by
      have h0 : R.mul w w = R.zero := R.le_antisymm hw2 ((R.zero_le_iff _).mpr (R.sq_nonneg w))
      rcases R.mul_eq_zero h0 with h | h <;> exact h
    have hu0 : u = R.zero := R.le_antisymm (by rw [hw0] at hwu; exact hwu) ((R.zero_le_iff u).mpr hu)
    rw [hw0, hu0, R.sub_self, R.mul_zero]
    exact (R.zero_le_iff _).mpr (R.nonneg_mul ((R.zero_le_iff D).mp hD_pos.1) (R.sq_nonneg _))
  | isFalse hnz =>
    have hz0 : z ≠ R.zero := fun h => hnz (by rw [h, R.neg_zero]; exact R.nonneg_zero)
    have hz2_pos : R.lt R.zero (R.mul z z) :=
      ⟨(R.zero_le_iff _).mpr (R.nonneg_mul hz hz), fun h => by
        rcases R.mul_eq_zero h.symm with h0 | h0 <;> exact hz0 h0⟩
    have hvw_le_uz : R.le (R.mul v w) (R.mul u z) := by
      apply R.le_of_sq_le_sq_nonneg (R.nonneg_mul hu hz)
      have hsq1 : R.mul (R.mul v w) (R.mul v w) = R.mul (R.mul v v) (R.mul w w) := by
        rw [R.mul_assoc v w, ← R.mul_assoc w v w, R.mul_comm w v, R.mul_assoc v w w, ← R.mul_assoc v v]
      have hsq2 : R.mul (R.mul u z) (R.mul u z) = R.mul (R.mul u u) (R.mul z z) := by
        rw [R.mul_assoc u z, ← R.mul_assoc z u z, R.mul_comm z u, R.mul_assoc u z z, ← R.mul_assoc u u]
      rw [hsq1, hsq2]
      apply R.le_trans (b := R.mul (R.mul v v) (R.mul D (R.mul z z)))
      · exact R.mul_le_mul_of_nonneg_left (R.sq_nonneg v) h2
      · have hre : R.mul (R.mul v v) (R.mul D (R.mul z z)) = R.mul (R.mul D (R.mul v v)) (R.mul z z) := by
          rw [← R.mul_assoc, R.mul_comm (R.mul v v) D]
        rw [hre]
        exact R.mul_le_mul_of_nonneg_right (R.sq_nonneg z) h1
    -- Hence z*(w - u) ≤ w*(z - v)!
    have hzwu : R.le (R.mul z (R.sub w u)) (R.mul w (R.sub z v)) := by
      rw [R.mul_sub, R.mul_sub]
      unfold OrdRing.le
      have heq : R.sub (R.sub (R.mul w z) (R.mul w v)) (R.sub (R.mul z w) (R.mul z u)) =
          R.sub (R.mul u z) (R.mul v w) := by
        unfold OrdRing.sub
        rw [R.neg_add_rev, R.neg_neg, R.mul_comm z w, R.mul_comm z u, R.mul_comm w v]
        have hre : R.add (R.add (R.mul w z) (R.neg (R.mul v w))) (R.add (R.neg (R.mul w z)) (R.mul u z)) =
            R.add (R.add (R.mul w z) (R.neg (R.mul w z))) (R.add (R.mul u z) (R.neg (R.mul v w))) := by ac_rfl
        rw [hre, R.add_neg, R.zero_add]
      rw [heq]; exact hvw_le_uz
    have hsq_zw : R.le (R.mul (R.mul z (R.sub w u)) (R.mul z (R.sub w u)))
                       (R.mul (R.mul w (R.sub z v)) (R.mul w (R.sub z v))) :=
      R.le_trans (R.mul_le_mul_of_nonneg_left (R.nonneg_mul hz hwu) hzwu)
                 (R.mul_le_mul_of_nonneg_right (R.nonneg_mul hw hvz) hzwu)
    have hL : R.mul (R.mul z (R.sub w u)) (R.mul z (R.sub w u)) =
        R.mul (R.mul z z) (R.mul (R.sub w u) (R.sub w u)) := by
      rw [R.mul_assoc z, ← R.mul_assoc (R.sub w u) z, R.mul_comm (R.sub w u) z,
          R.mul_assoc z (R.sub w u), ← R.mul_assoc z z]
    have hR : R.mul (R.mul w (R.sub z v)) (R.mul w (R.sub z v)) =
        R.mul (R.mul w w) (R.mul (R.sub z v) (R.sub z v)) := by
      rw [R.mul_assoc w, ← R.mul_assoc (R.sub z v) w, R.mul_comm (R.sub z v) w,
          R.mul_assoc w (R.sub z v), ← R.mul_assoc w w]
    rw [hL, hR] at hsq_zw
    have hchain : R.le (R.mul (R.mul z z) (R.mul (R.sub w u) (R.sub w u)))
                       (R.mul (R.mul z z) (R.mul D (R.mul (R.sub z v) (R.sub z v)))) := by
      have hre : R.mul (R.mul z z) (R.mul D (R.mul (R.sub z v) (R.sub z v))) =
          R.mul (R.mul D (R.mul z z)) (R.mul (R.sub z v) (R.sub z v)) := by
        rw [← R.mul_assoc, R.mul_comm (R.mul z z) D]
      rw [hre]
      exact R.le_trans hsq_zw (R.mul_le_mul_of_nonneg_right (R.sq_nonneg _) h2)
    exact R.le_of_mul_pos_left hz2_pos hchain

/-- Helper: if `x, y ≥ 0` and `x + y = 0` in `OrdRing`, then `x = 0 ∧ y = 0`. -/
theorem ordRing_add_eq_zero {x y : R.carrier} (hx : R.nonneg x) (hy : R.nonneg y)
    (h : R.add x y = R.zero) : x = R.zero ∧ y = R.zero := by
  have hnx : R.neg x = y := (R.neg_unique h).symm
  have hx0 : x = R.zero := R.nonneg_antisymm hx (by rw [hnx]; exact hy)
  have hy0 : y = R.zero := by rw [hx0, R.zero_add] at h; exact h
  exact ⟨hx0, hy0⟩

/-- Helper: `D * b^2 ≤ a^2` and `D * d^2 ≤ c^2` with `a, c ≥ 0` and `b, d ≤ 0` implies
    `D * (b + d)^2 ≤ (a + c)^2`. -/
theorem qe_add_same_sign_1 (hD_pos : R.lt R.zero D)
    {a b c d : R.carrier} (ha : R.nonneg a) (_hb : R.nonneg b) (hc : R.nonneg c) (_hd : R.nonneg d)
    (h1 : R.le (R.mul D (R.mul b b)) (R.mul a a))
    (h2 : R.le (R.mul D (R.mul d d)) (R.mul c c)) :
    R.le (R.mul D (R.mul (R.add b d) (R.add b d))) (R.mul (R.add a c) (R.add a c)) := by
  -- Need D*b*d ≤ a*c, which follows from (D*b*d)^2 = (D*b^2)*(D*d^2) ≤ a^2*c^2 = (a*c)^2!
  have hDnn : R.nonneg D := (R.zero_le_iff D).mp hD_pos.1
  have hcross : R.le (R.mul D (R.mul b d)) (R.mul a c) := by
    apply R.le_of_sq_le_sq_nonneg (R.nonneg_mul ha hc)
    have hL : R.mul (R.mul D (R.mul b d)) (R.mul D (R.mul b d)) =
        R.mul (R.mul D (R.mul b b)) (R.mul D (R.mul d d)) := by ac_rfl
    have hR : R.mul (R.mul a c) (R.mul a c) = R.mul (R.mul a a) (R.mul c c) := by
      rw [R.mul_assoc a c, ← R.mul_assoc c a c, R.mul_comm c a, R.mul_assoc a c c, ← R.mul_assoc a a]
    rw [hL, hR]
    exact R.le_trans (R.mul_le_mul_of_nonneg_left (R.nonneg_mul hDnn (R.sq_nonneg b)) h2)
                     (R.mul_le_mul_of_nonneg_right (R.sq_nonneg c) h1)
  have h12 := R.add_le_add h1 h2
  have hcc := R.add_le_add hcross hcross
  have htot := R.add_le_add h12 hcc
  have eL : R.mul D (R.mul (R.add b d) (R.add b d)) =
      R.add (R.add (R.mul D (R.mul b b)) (R.mul D (R.mul d d)))
            (R.add (R.mul D (R.mul b d)) (R.mul D (R.mul b d))) := by
    rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_comm d b]
    rw [R.add_assoc (R.mul b b), ← R.add_assoc (R.mul b d) (R.mul b d),
        R.add_comm (R.add (R.mul b d) (R.mul b d)) (R.mul d d), ← R.add_assoc (R.mul b b)]
    rw [R.left_distrib, R.left_distrib, R.left_distrib]
  have eR : R.mul (R.add a c) (R.add a c) =
      R.add (R.add (R.mul a a) (R.mul c c)) (R.add (R.mul a c) (R.mul a c)) := by
    rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_comm c a]
    rw [R.add_assoc (R.mul a a), ← R.add_assoc (R.mul a c) (R.mul a c),
        R.add_comm (R.add (R.mul a c) (R.mul a c)) (R.mul c c), ← R.add_assoc (R.mul a a)]
  rw [eL, eR]; exact htot

theorem qe_add_same_sign_2 (hD_pos : R.lt R.zero D)
    {a b c d : R.carrier} (_ha : R.nonneg a) (hb : R.nonneg b) (_hc : R.nonneg c) (hd : R.nonneg d)
    (h1 : R.le (R.mul a a) (R.mul D (R.mul b b)))
    (h2 : R.le (R.mul c c) (R.mul D (R.mul d d))) :
    R.le (R.mul (R.add a c) (R.add a c)) (R.mul D (R.mul (R.add b d) (R.add b d))) := by
  have hDnn : R.nonneg D := (R.zero_le_iff D).mp hD_pos.1
  have hcross : R.le (R.mul a c) (R.mul D (R.mul b d)) := by
    apply R.le_of_sq_le_sq_nonneg (R.nonneg_mul hDnn (R.nonneg_mul hb hd))
    have hL : R.mul (R.mul a c) (R.mul a c) = R.mul (R.mul a a) (R.mul c c) := by
      rw [R.mul_assoc a c, ← R.mul_assoc c a c, R.mul_comm c a, R.mul_assoc a c c, ← R.mul_assoc a a]
    have hR : R.mul (R.mul D (R.mul b d)) (R.mul D (R.mul b d)) =
        R.mul (R.mul D (R.mul b b)) (R.mul D (R.mul d d)) := by ac_rfl
    rw [hL, hR]
    exact R.le_trans (R.mul_le_mul_of_nonneg_left (R.sq_nonneg a) h2)
                     (R.mul_le_mul_of_nonneg_right (R.nonneg_mul hDnn (R.sq_nonneg d)) h1)
  have h12 := R.add_le_add h1 h2
  have hcc := R.add_le_add hcross hcross
  have htot := R.add_le_add h12 hcc
  have eR : R.mul D (R.mul (R.add b d) (R.add b d)) =
      R.add (R.add (R.mul D (R.mul b b)) (R.mul D (R.mul d d)))
            (R.add (R.mul D (R.mul b d)) (R.mul D (R.mul b d))) := by
    rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_comm d b]
    rw [R.add_assoc (R.mul b b), ← R.add_assoc (R.mul b d) (R.mul b d),
        R.add_comm (R.add (R.mul b d) (R.mul b d)) (R.mul d d), ← R.add_assoc (R.mul b b)]
    rw [R.left_distrib, R.left_distrib, R.left_distrib]
  have eL : R.mul (R.add a c) (R.add a c) =
      R.add (R.add (R.mul a a) (R.mul c c)) (R.add (R.mul a c) (R.mul a c)) := by
    rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_comm c a]
    rw [R.add_assoc (R.mul a a), ← R.add_assoc (R.mul a c) (R.mul a c),
        R.add_comm (R.add (R.mul a c) (R.mul a c)) (R.mul c c), ← R.add_assoc (R.mul a a)]
  rw [eL, eR]; exact htot

theorem qe_nonneg_add (hD_pos : R.lt R.zero D)
    {x y : QPair R.carrier} (hx : qeNonneg R D x) (hy : qeNonneg R D y) :
    qeNonneg R D (qeAdd R x y) := by
  have hDnn : R.nonneg D := (R.zero_le_iff D).mp hD_pos.1
  -- Auxiliary helper for (+,+) + (+,-) or (+,+) + (-,+):
  have hpp_pm : ∀ (a b c d : R.carrier),
      R.nonneg a → R.nonneg b → R.nonneg c → R.nonneg (R.neg d) →
      R.le (R.mul D (R.mul d d)) (R.mul c c) →
      qeNonneg R D ⟨R.add a c, R.add b d⟩ := by
    intro a b c d ha hb hc hnd hle
    have hac : R.nonneg (R.add a c) := R.nonneg_add ha hc
    rcases R.nonneg_total (R.add b d) with hbd | hnbd
    · exact Or.inl ⟨hac, hbd⟩
    · right; left; refine ⟨hac, hnbd, ?_⟩
      -- 0 ≤ -(b+d) ≤ -d and 0 ≤ c ≤ a + c
      have h1 : R.le (R.neg (R.add b d)) (R.neg d) := by
        unfold OrdRing.le OrdRing.sub
        rw [R.neg_add_rev, R.neg_add_rev, R.neg_neg, R.neg_neg,
            R.add_comm (R.neg d) (R.add b d), R.add_assoc b d, R.add_neg, R.add_zero]
        exact hb
      have hsq1 : R.le (R.mul (R.add b d) (R.add b d)) (R.mul d d) := by
        rw [← R.neg_mul_neg (R.add b d), ← R.neg_mul_neg d]
        exact R.le_trans (R.mul_le_mul_of_nonneg_left hnbd h1) (R.mul_le_mul_of_nonneg_right hnd h1)
      have h2 : R.le c (R.add a c) := by
        unfold OrdRing.le OrdRing.sub
        rw [R.add_assoc a c, R.add_neg, R.add_zero]; exact ha
      have hsq2 : R.le (R.mul c c) (R.mul (R.add a c) (R.add a c)) :=
        R.le_trans (R.mul_le_mul_of_nonneg_left hc h2) (R.mul_le_mul_of_nonneg_right hac h2)
      exact R.le_trans (R.mul_le_mul_of_nonneg_left hDnn hsq1) (R.le_trans hle hsq2)
  have hpp_mp : ∀ (a b c d : R.carrier),
      R.nonneg a → R.nonneg b → R.nonneg (R.neg c) → R.nonneg d →
      R.le (R.mul c c) (R.mul D (R.mul d d)) →
      qeNonneg R D ⟨R.add a c, R.add b d⟩ := by
    intro a b c d ha hb hnc hd hle
    have hbd : R.nonneg (R.add b d) := R.nonneg_add hb hd
    rcases R.nonneg_total (R.add a c) with hac | hnac
    · exact Or.inl ⟨hac, hbd⟩
    · right; right; refine ⟨hnac, hbd, ?_⟩
      have h1 : R.le (R.neg (R.add a c)) (R.neg c) := by
        unfold OrdRing.le OrdRing.sub
        rw [R.neg_add_rev, R.neg_add_rev, R.neg_neg, R.neg_neg,
            R.add_comm (R.neg c) (R.add a c), R.add_assoc a c, R.add_neg, R.add_zero]
        exact ha
      have hsq1 : R.le (R.mul (R.add a c) (R.add a c)) (R.mul c c) := by
        rw [← R.neg_mul_neg (R.add a c), ← R.neg_mul_neg c]
        exact R.le_trans (R.mul_le_mul_of_nonneg_left hnac h1) (R.mul_le_mul_of_nonneg_right hnc h1)
      have h2 : R.le d (R.add b d) := by
        unfold OrdRing.le OrdRing.sub
        rw [R.add_assoc b d, R.add_neg, R.add_zero]; exact hb
      have hsq2 : R.le (R.mul d d) (R.mul (R.add b d) (R.add b d)) :=
        R.le_trans (R.mul_le_mul_of_nonneg_left hd h2) (R.mul_le_mul_of_nonneg_right hbd h2)
      exact R.le_trans hsq1 (R.le_trans hle (R.mul_le_mul_of_nonneg_left hDnn hsq2))
  have hpm_mp : ∀ (a b c d : R.carrier),
      R.nonneg a → R.nonneg (R.neg b) → R.le (R.mul D (R.mul b b)) (R.mul a a) →
      R.nonneg (R.neg c) → R.nonneg d → R.le (R.mul c c) (R.mul D (R.mul d d)) →
      qeNonneg R D ⟨R.add a c, R.add b d⟩ := by
    intro a b c d ha hnb h1 hnc hd h2
    let u := a; let v := R.neg b; let w := R.neg c; let z := d
    have h1' : R.le (R.mul D (R.mul v v)) (R.mul u u) := by
      dsimp only [u, v]; rw [R.neg_mul_neg]; exact h1
    have h2' : R.le (R.mul w w) (R.mul D (R.mul z z)) := by
      dsimp only [w, z]; rw [R.neg_mul_neg]; exact h2
    have hac_eq : R.add a c = R.sub u w := by dsimp only [u, w]; unfold OrdRing.sub; rw [R.neg_neg]
    have hbd_eq : R.add b d = R.sub z v := by dsimp only [v, z]; unfold OrdRing.sub; rw [R.neg_neg, R.add_comm]
    rcases R.le_total w u with hwu | huw
    · rcases R.le_total v z with hvz | hzv
      · exact Or.inl ⟨by rw [hac_eq]; exact hwu, by rw [hbd_eq]; exact hvz⟩
      · right; left
        have hnbd : R.nonneg (R.neg (R.add b d)) := by rw [hbd_eq, R.neg_sub]; exact hzv
        have hsq : R.le (R.mul D (R.mul (R.add b d) (R.add b d))) (R.mul (R.add a c) (R.add a c)) := by
          rw [hac_eq, hbd_eq, ← R.neg_mul_neg (R.sub z v), R.neg_sub]
          exact qe_add_mixed_bound R D hD_pos ha hnb hnc hd h1' h2' hwu hzv
        exact ⟨by rw [hac_eq]; exact hwu, hnbd, hsq⟩
    · rcases R.le_total v z with hvz | hzv
      · right; right
        have hnac : R.nonneg (R.neg (R.add a c)) := by rw [hac_eq, R.neg_sub]; exact huw
        have hsq : R.le (R.mul (R.add a c) (R.add a c)) (R.mul D (R.mul (R.add b d) (R.add b d))) := by
          rw [hac_eq, hbd_eq, ← R.neg_mul_neg (R.sub u w), R.neg_sub]
          exact qe_add_mixed_bound2 R D hD_pos ha hnb hnc hd h1' h2' huw hvz
        exact ⟨hnac, by rw [hbd_eq]; exact hvz, hsq⟩
      · -- u ≤ w and z ≤ v, so u^2 ≤ w^2 ≤ D*z^2 ≤ D*v^2 ≤ u^2 => u = w and z = v!
        have huw_sq : R.le (R.mul u u) (R.mul w w) :=
          R.le_trans (R.mul_le_mul_of_nonneg_left ha huw) (R.mul_le_mul_of_nonneg_right hnc huw)
        have hzv_sq : R.le (R.mul z z) (R.mul v v) :=
          R.le_trans (R.mul_le_mul_of_nonneg_left hd hzv) (R.mul_le_mul_of_nonneg_right hnb hzv)
        have hcycle := R.le_trans (R.le_trans huw_sq h2') (R.le_trans (R.mul_le_mul_of_nonneg_left hDnn hzv_sq) h1')
        have huw_eq_sq : R.mul u u = R.mul w w :=
          R.le_antisymm huw_sq (R.le_trans h2' (R.le_trans (R.mul_le_mul_of_nonneg_left hDnn hzv_sq) h1'))
        have hu_eq_w : u = w := R.le_antisymm huw (R.le_of_sq_le_sq_nonneg ha (by rw [huw_eq_sq]; exact R.le_refl _))
        have hD_eq : R.mul D (R.mul z z) = R.mul D (R.mul v v) :=
          R.le_antisymm (R.mul_le_mul_of_nonneg_left hDnn hzv_sq) (R.le_trans h1' (R.le_trans huw_sq h2'))
        have hz_eq_v : z = v := R.le_antisymm hzv
          (R.le_of_sq_le_sq_nonneg hd (R.le_of_mul_pos_left hD_pos (by rw [hD_eq]; exact R.le_refl _)))
        rw [hac_eq, hbd_eq, hu_eq_w, hz_eq_v, R.sub_self, R.sub_self]
        exact Or.inl ⟨R.nonneg_zero, R.nonneg_zero⟩
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩ <;>
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2, hy3⟩ | ⟨hy1, hy2, hy3⟩
  · exact Or.inl ⟨R.nonneg_add hx1 hy1, R.nonneg_add hx2 hy2⟩
  · exact hpp_pm x.re x.im y.re y.im hx1 hx2 hy1 hy2 hy3
  · exact hpp_mp x.re x.im y.re y.im hx1 hx2 hy1 hy2 hy3
  · unfold qeAdd; rw [R.add_comm x.re y.re, R.add_comm x.im y.im]
    exact hpp_pm y.re y.im x.re x.im hy1 hy2 hx1 hx2 hx3
  · right; left
    refine ⟨R.nonneg_add hx1 hy1, by dsimp only [qeAdd]; rw [R.neg_add_rev]; exact R.nonneg_add hx2 hy2, ?_⟩
    dsimp only [qeAdd]
    rw [← R.neg_mul_neg (R.add x.im y.im), R.neg_add_rev]
    have hx3' : R.le (R.mul D (R.mul (R.neg x.im) (R.neg x.im))) (R.mul x.re x.re) := by rw [R.neg_mul_neg]; exact hx3
    have hy3' : R.le (R.mul D (R.mul (R.neg y.im) (R.neg y.im))) (R.mul y.re y.re) := by rw [R.neg_mul_neg]; exact hy3
    exact qe_add_same_sign_1 R D hD_pos hx1 hx2 hy1 hy2 hx3' hy3'
  · exact hpm_mp x.re x.im y.re y.im hx1 hx2 hx3 hy1 hy2 hy3
  · unfold qeAdd; rw [R.add_comm x.re y.re, R.add_comm x.im y.im]
    exact hpp_mp y.re y.im x.re x.im hy1 hy2 hx1 hx2 hx3
  · unfold qeAdd; rw [R.add_comm x.re y.re, R.add_comm x.im y.im]
    exact hpm_mp y.re y.im x.re x.im hy1 hy2 hy3 hx1 hx2 hx3
  · right; right
    refine ⟨by dsimp only [qeAdd]; rw [R.neg_add_rev]; exact R.nonneg_add hx1 hy1, R.nonneg_add hx2 hy2, ?_⟩
    dsimp only [qeAdd]
    rw [← R.neg_mul_neg (R.add x.re y.re), R.neg_add_rev]
    have hx3' : R.le (R.mul (R.neg x.re) (R.neg x.re)) (R.mul D (R.mul x.im x.im)) := by rw [R.neg_mul_neg]; exact hx3
    have hy3' : R.le (R.mul (R.neg y.re) (R.neg y.re)) (R.mul D (R.mul y.im y.im)) := by rw [R.neg_mul_neg]; exact hy3
    exact qe_add_same_sign_2 R D hD_pos hx1 hx2 hy1 hy2 hx3' hy3'

theorem qe_nonneg_mul (hD_pos : R.lt R.zero D)
    (hD_nonsq : ∀ u v : R.carrier, R.mul u u = R.mul D (R.mul v v) → u = R.zero ∧ v = R.zero)
    {x y : QPair R.carrier} (hx : qeNonneg R D x) (hy : qeNonneg R D y) :
    qeNonneg R D (qeMul R D x y) := by
  have hDnn : R.nonneg D := (R.zero_le_iff D).mp hD_pos.1
  have hsq_pos : ∀ {z : R.carrier}, R.nonneg z → z ≠ R.zero → R.lt R.zero (R.mul z z) := by
    intro z hz hne
    refine ⟨(R.zero_le_iff _).mpr (R.nonneg_mul hz hz), fun h => ?_⟩
    rcases R.mul_eq_zero h.symm with h0 | h0 <;> exact hne h0
  have hsq_le : ∀ {p q : R.carrier}, R.nonneg p → R.nonneg q → R.le p q → R.le (R.mul p p) (R.mul q q) := by
    intro p q hp hq hpq
    exact R.le_trans (R.mul_le_mul_of_nonneg_left hp hpq) (R.mul_le_mul_of_nonneg_right hq hpq)
  have hre4 : ∀ p q : R.carrier, R.mul (R.mul p q) (R.mul p q) = R.mul (R.mul p p) (R.mul q q) := by
    intro p q
    rw [R.mul_assoc p q, ← R.mul_assoc q p q, R.mul_comm q p, R.mul_assoc p q q, ← R.mul_assoc p p]
  -- Helper 1: (+,-) * (+,+)
  have hpm_pp : ∀ (a b c d : R.carrier),
      R.nonneg a → R.nonneg (R.neg b) → R.le (R.mul D (R.mul b b)) (R.mul a a) →
      R.nonneg c → R.nonneg d →
      qeNonneg R D ⟨R.add (R.mul a c) (R.mul D (R.mul b d)), R.add (R.mul a d) (R.mul b c)⟩ := by
    intro a b c d ha hnb hle hc hd
    let v := R.neg b
    have hle' : R.le (R.mul D (R.mul v v)) (R.mul a a) := by dsimp only [v]; rw [R.neg_mul_neg]; exact hle
    match R.decNonneg (R.neg a) with
    | isTrue hna =>
      have ha0 : a = R.zero := R.nonneg_antisymm ha hna
      have hv0 : v = R.zero := by
        rw [ha0, R.mul_zero] at hle'
        have h0 : R.mul D (R.mul v v) = R.zero :=
          R.le_antisymm hle' ((R.zero_le_iff _).mpr (R.nonneg_mul hDnn (R.sq_nonneg v)))
        rcases R.mul_eq_zero h0 with hD0 | hv20
        · exact False.elim (hD_pos.2 hD0.symm)
        · rcases R.mul_eq_zero hv20 with h | h <;> exact h
      have hb0 : b = R.zero := by dsimp only [v] at hv0; rw [← R.neg_neg b, hv0, R.neg_zero]
      rw [ha0, hb0, R.zero_mul, R.zero_mul, R.mul_zero, R.zero_add]
      exact Or.inl ⟨R.nonneg_zero, R.nonneg_zero⟩
    | isFalse hna =>
      have ha0 : a ≠ R.zero := fun h => hna (by rw [h, R.neg_zero]; exact R.nonneg_zero)
      have ha2_pos := hsq_pos ha ha0
      let X := R.add (R.mul a c) (R.mul D (R.mul b d))
      let Y := R.add (R.mul a d) (R.mul b c)
      have hnorm : R.sub (R.mul X X) (R.mul D (R.mul Y Y)) =
          R.mul (R.sub (R.mul a a) (R.mul D (R.mul b b))) (R.sub (R.mul c c) (R.mul D (R.mul d d))) :=
        qe_norm_mul R D a b c d
      have hYneg_imp : R.nonneg (R.neg Y) → R.le (R.mul D (R.mul d d)) (R.mul c c) := by
        intro hnY
        have had_vc : R.le (R.mul a d) (R.mul v c) := by
          unfold OrdRing.le OrdRing.sub
          have heq : R.add (R.mul v c) (R.neg (R.mul a d)) = R.neg Y := by
            dsimp only [Y, v]; rw [R.neg_add_rev, R.neg_mul, R.add_comm]
          rw [heq]; exact hnY
        have hsq := hsq_le (R.nonneg_mul ha hd) (R.nonneg_mul hnb hc) had_vc
        rw [hre4 a d, hre4 v c] at hsq
        have hstep1 := R.mul_le_mul_of_nonneg_left hDnn hsq
        have hstep2 := R.mul_le_mul_of_nonneg_right (R.sq_nonneg c) hle'
        have hmid : R.mul D (R.mul (R.mul v v) (R.mul c c)) = R.mul (R.mul D (R.mul v v)) (R.mul c c) := by ac_rfl
        have hL : R.mul D (R.mul (R.mul a a) (R.mul d d)) = R.mul (R.mul a a) (R.mul D (R.mul d d)) := by ac_rfl
        have hR : R.mul (R.mul a a) (R.mul c c) = R.mul (R.mul a a) (R.mul c c) := rfl
        rw [hL, hmid] at hstep1
        exact R.le_of_mul_pos_left ha2_pos (R.le_trans hstep1 hstep2)
      have hXneg_imp : R.nonneg (R.neg X) → R.le (R.mul c c) (R.mul D (R.mul d d)) := by
        intro hnX
        have hac_Dvd : R.le (R.mul a c) (R.mul D (R.mul v d)) := by
          unfold OrdRing.le OrdRing.sub
          have heq : R.add (R.mul D (R.mul v d)) (R.neg (R.mul a c)) = R.neg X := by
            dsimp only [X, v]; rw [R.neg_add_rev, R.neg_mul, R.mul_neg, R.add_comm]
          rw [heq]; exact hnX
        have hsq := hsq_le (R.nonneg_mul ha hc) (R.nonneg_mul hDnn (R.nonneg_mul hnb hd)) hac_Dvd
        rw [hre4 a c, hre4 D (R.mul v d), hre4 v d] at hsq
        have hR : R.mul (R.mul D D) (R.mul (R.mul v v) (R.mul d d)) =
            R.mul (R.mul D (R.mul v v)) (R.mul D (R.mul d d)) := by ac_rfl
        rw [hR] at hsq
        have hstep := R.le_trans hsq
          (R.mul_le_mul_of_nonneg_right (R.nonneg_mul hDnn (R.sq_nonneg d)) hle')
        exact R.le_of_mul_pos_left ha2_pos hstep
      rcases R.nonneg_total X with hX | hnX
      · rcases R.nonneg_total Y with hY | hnY
        · exact Or.inl ⟨hX, hY⟩
        · right; left; refine ⟨hX, hnY, ?_⟩
          unfold OrdRing.le; rw [hnorm]
          exact R.nonneg_mul hle (hYneg_imp hnY)
      · rcases R.nonneg_total Y with hY | hnY
        · right; right; refine ⟨hnX, hY, ?_⟩
          unfold OrdRing.le
          have hns : R.sub (R.mul D (R.mul Y Y)) (R.mul X X) =
              R.mul (R.sub (R.mul a a) (R.mul D (R.mul b b))) (R.sub (R.mul D (R.mul d d)) (R.mul c c)) := by
            rw [← R.neg_sub (R.mul X X), hnorm, ← R.mul_neg, R.neg_sub]
          rw [hns]
          exact R.nonneg_mul hle (hXneg_imp hnX)
        · have heq_cd : R.mul c c = R.mul D (R.mul d d) :=
            R.le_antisymm (hXneg_imp hnX) (hYneg_imp hnY)
          rcases hD_nonsq c d heq_cd with ⟨hc0, hd0⟩
          have hX0 : X = R.zero := by dsimp only [X]; rw [hc0, hd0, R.mul_zero, R.mul_zero, R.mul_zero, R.zero_add]
          have hY0 : Y = R.zero := by dsimp only [Y]; rw [hc0, hd0, R.mul_zero, R.mul_zero, R.zero_add]
          exact Or.inl ⟨by change R.nonneg X; rw [hX0]; exact R.nonneg_zero,
                        by change R.nonneg Y; rw [hY0]; exact R.nonneg_zero⟩
  -- Helper 2: (-,+) * (+,+)
  have hmp_pp : ∀ (a b c d : R.carrier),
      R.nonneg (R.neg a) → R.nonneg b → R.le (R.mul a a) (R.mul D (R.mul b b)) →
      R.nonneg c → R.nonneg d →
      qeNonneg R D ⟨R.add (R.mul a c) (R.mul D (R.mul b d)), R.add (R.mul a d) (R.mul b c)⟩ := by
    intro a b c d hna hb hle hc hd
    let u := R.neg a
    have hle' : R.le (R.mul u u) (R.mul D (R.mul b b)) := by dsimp only [u]; rw [R.neg_mul_neg]; exact hle
    match R.decNonneg (R.neg b) with
    | isTrue hnb =>
      have hb0 : b = R.zero := R.nonneg_antisymm hb hnb
      have hu0 : u = R.zero := by
        rw [hb0, R.mul_zero, R.mul_zero] at hle'
        have h0 : R.mul u u = R.zero := R.le_antisymm hle' ((R.zero_le_iff _).mpr (R.sq_nonneg u))
        rcases R.mul_eq_zero h0 with h | h <;> exact h
      have ha0 : a = R.zero := by dsimp only [u] at hu0; rw [← R.neg_neg a, hu0, R.neg_zero]
      rw [ha0, hb0, R.zero_mul, R.zero_mul, R.mul_zero, R.zero_add]
      exact Or.inl ⟨R.nonneg_zero, R.nonneg_zero⟩
    | isFalse hnb =>
      have hb0 : b ≠ R.zero := fun h => hnb (by rw [h, R.neg_zero]; exact R.nonneg_zero)
      have hb2_pos := hsq_pos hb hb0
      have hDb2_pos : R.lt R.zero (R.mul D (R.mul b b)) :=
        ⟨(R.zero_le_iff _).mpr (R.nonneg_mul hDnn (R.sq_nonneg b)), fun h => by
          rcases R.mul_eq_zero h.symm with hD0 | hb20
          · exact hD_pos.2 hD0.symm
          · exact hb2_pos.2 hb20.symm⟩
      let X := R.add (R.mul a c) (R.mul D (R.mul b d))
      let Y := R.add (R.mul a d) (R.mul b c)
      have hnorm : R.sub (R.mul X X) (R.mul D (R.mul Y Y)) =
          R.mul (R.sub (R.mul a a) (R.mul D (R.mul b b))) (R.sub (R.mul c c) (R.mul D (R.mul d d))) :=
        qe_norm_mul R D a b c d
      have hXneg_imp : R.nonneg (R.neg X) → R.le (R.mul D (R.mul d d)) (R.mul c c) := by
        intro hnX
        have hDbd_uc : R.le (R.mul D (R.mul b d)) (R.mul u c) := by
          unfold OrdRing.le OrdRing.sub
          have heq : R.add (R.mul u c) (R.neg (R.mul D (R.mul b d))) = R.neg X := by
            dsimp only [X, u]; rw [R.neg_add_rev, R.neg_mul]
          rw [heq]; exact hnX
        have hsq := hsq_le (R.nonneg_mul hDnn (R.nonneg_mul hb hd)) (R.nonneg_mul hna hc) hDbd_uc
        rw [hre4 D (R.mul b d), hre4 b d, hre4 u c] at hsq
        have hL : R.mul (R.mul D D) (R.mul (R.mul b b) (R.mul d d)) =
            R.mul (R.mul D (R.mul b b)) (R.mul D (R.mul d d)) := by ac_rfl
        rw [hL] at hsq
        have hstep := R.le_trans hsq (R.mul_le_mul_of_nonneg_right (R.sq_nonneg c) hle')
        exact R.le_of_mul_pos_left hDb2_pos hstep
      have hYneg_imp : R.nonneg (R.neg Y) → R.le (R.mul c c) (R.mul D (R.mul d d)) := by
        intro hnY
        have hbc_ud : R.le (R.mul b c) (R.mul u d) := by
          unfold OrdRing.le OrdRing.sub
          have heq : R.add (R.mul u d) (R.neg (R.mul b c)) = R.neg Y := by
            dsimp only [Y, u]; rw [R.neg_add_rev, R.neg_mul]
          rw [heq]; exact hnY
        have hsq := hsq_le (R.nonneg_mul hb hc) (R.nonneg_mul hna hd) hbc_ud
        rw [hre4 b c, hre4 u d] at hsq
        have hstep := R.le_trans hsq (R.mul_le_mul_of_nonneg_right (R.sq_nonneg d) hle')
        have hR : R.mul (R.mul D (R.mul b b)) (R.mul d d) = R.mul (R.mul b b) (R.mul D (R.mul d d)) := by ac_rfl
        rw [hR] at hstep
        exact R.le_of_mul_pos_left hb2_pos hstep
      rcases R.nonneg_total X with hX | hnX
      · rcases R.nonneg_total Y with hY | hnY
        · exact Or.inl ⟨hX, hY⟩
        · right; left; refine ⟨hX, hnY, ?_⟩
          unfold OrdRing.le; rw [hnorm]
          have hnn : R.mul (R.sub (R.mul a a) (R.mul D (R.mul b b))) (R.sub (R.mul c c) (R.mul D (R.mul d d))) =
              R.mul (R.sub (R.mul D (R.mul b b)) (R.mul a a)) (R.sub (R.mul D (R.mul d d)) (R.mul c c)) := by
            rw [← R.neg_sub (R.mul D (R.mul b b)), ← R.neg_sub (R.mul D (R.mul d d)), R.neg_mul_neg]
          rw [hnn]
          exact R.nonneg_mul hle (hYneg_imp hnY)
      · rcases R.nonneg_total Y with hY | hnY
        · right; right; refine ⟨hnX, hY, ?_⟩
          unfold OrdRing.le
          have hns : R.sub (R.mul D (R.mul Y Y)) (R.mul X X) =
              R.mul (R.sub (R.mul D (R.mul b b)) (R.mul a a)) (R.sub (R.mul c c) (R.mul D (R.mul d d))) := by
            rw [← R.neg_sub (R.mul X X), hnorm, ← R.neg_mul, R.neg_sub]
          rw [hns]
          exact R.nonneg_mul hle (hXneg_imp hnX)
        · have heq_cd : R.mul c c = R.mul D (R.mul d d) :=
            R.le_antisymm (hYneg_imp hnY) (hXneg_imp hnX)
          rcases hD_nonsq c d heq_cd with ⟨hc0, hd0⟩
          have hX0 : X = R.zero := by dsimp only [X]; rw [hc0, hd0, R.mul_zero, R.mul_zero, R.mul_zero, R.zero_add]
          have hY0 : Y = R.zero := by dsimp only [Y]; rw [hc0, hd0, R.mul_zero, R.mul_zero, R.zero_add]
          exact Or.inl ⟨by change R.nonneg X; rw [hX0]; exact R.nonneg_zero,
                        by change R.nonneg Y; rw [hY0]; exact R.nonneg_zero⟩
  have hmul_comm : qeMul R D x y = qeMul R D y x := by
    unfold qeMul; congr 1
    · rw [R.mul_comm x.re y.re, R.mul_comm x.im y.im]
    · rw [R.mul_comm x.re y.im, R.mul_comm x.im y.re, R.add_comm]
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩ <;>
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2, hy3⟩ | ⟨hy1, hy2, hy3⟩
  · exact Or.inl ⟨R.nonneg_add (R.nonneg_mul hx1 hy1) (R.nonneg_mul hDnn (R.nonneg_mul hx2 hy2)),
                  R.nonneg_add (R.nonneg_mul hx1 hy2) (R.nonneg_mul hx2 hy1)⟩
  · rw [hmul_comm]; exact hpm_pp y.re y.im x.re x.im hy1 hy2 hy3 hx1 hx2
  · rw [hmul_comm]; exact hmp_pp y.re y.im x.re x.im hy1 hy2 hy3 hx1 hx2
  · exact hpm_pp x.re x.im y.re y.im hx1 hx2 hx3 hy1 hy2
  · -- (+,-) * (+,-): X = a*c + D*(-b)*(-d) ≥ 0, norm = (a^2 - D*b^2)*(c^2 - D*d^2) ≥ 0!
    have hX : R.nonneg (R.add (R.mul x.re y.re) (R.mul D (R.mul x.im y.im))) := by
      rw [← R.neg_mul_neg x.im y.im]
      exact R.nonneg_add (R.nonneg_mul hx1 hy1) (R.nonneg_mul hDnn (R.nonneg_mul hx2 hy2))
    rcases R.nonneg_total (R.add (R.mul x.re y.im) (R.mul x.im y.re)) with hY | hnY
    · exact Or.inl ⟨hX, hY⟩
    · right; left; refine ⟨hX, hnY, ?_⟩
      unfold OrdRing.le; dsimp only [qeMul]; rw [qe_norm_mul]
      exact R.nonneg_mul hx3 hy3
  · -- (+,-) * (-,+): Y = a*d + (-b)*(-c) ≥ 0, norm = (a^2 - D*b^2)*(c^2 - D*d^2) ≤ 0!
    have hY : R.nonneg (R.add (R.mul x.re y.im) (R.mul x.im y.re)) := by
      rw [← R.neg_mul_neg x.im y.re]
      exact R.nonneg_add (R.nonneg_mul hx1 hy2) (R.nonneg_mul hx2 hy1)
    rcases R.nonneg_total (R.add (R.mul x.re y.re) (R.mul D (R.mul x.im y.im))) with hX | hnX
    · exact Or.inl ⟨hX, hY⟩
    · right; right; refine ⟨hnX, hY, ?_⟩
      unfold OrdRing.le; dsimp only [qeMul]
      have hns : R.sub (R.mul D (R.mul (R.add (R.mul x.re y.im) (R.mul x.im y.re))
                        (R.add (R.mul x.re y.im) (R.mul x.im y.re))))
                       (R.mul (R.add (R.mul x.re y.re) (R.mul D (R.mul x.im y.im)))
                        (R.add (R.mul x.re y.re) (R.mul D (R.mul x.im y.im)))) =
          R.mul (R.sub (R.mul x.re x.re) (R.mul D (R.mul x.im x.im)))
                (R.sub (R.mul D (R.mul y.im y.im)) (R.mul y.re y.re)) := by
        rw [← R.neg_sub (R.mul (R.add (R.mul x.re y.re) _) _), qe_norm_mul, ← R.mul_neg, R.neg_sub]
      rw [hns]
      exact R.nonneg_mul hx3 hy3
  · exact hmp_pp x.re x.im y.re y.im hx1 hx2 hx3 hy1 hy2
  · -- (-,+) * (+,-): by comm, (+,-) * (-,+)!
    rw [hmul_comm]
    have hY : R.nonneg (R.add (R.mul y.re x.im) (R.mul y.im x.re)) := by
      rw [← R.neg_mul_neg y.im x.re]
      exact R.nonneg_add (R.nonneg_mul hy1 hx2) (R.nonneg_mul hy2 hx1)
    rcases R.nonneg_total (R.add (R.mul y.re x.re) (R.mul D (R.mul y.im x.im))) with hX | hnX
    · exact Or.inl ⟨hX, hY⟩
    · right; right; refine ⟨hnX, hY, ?_⟩
      unfold OrdRing.le; dsimp only [qeMul]
      have hns : R.sub (R.mul D (R.mul (R.add (R.mul y.re x.im) (R.mul y.im x.re))
                        (R.add (R.mul y.re x.im) (R.mul y.im x.re))))
                       (R.mul (R.add (R.mul y.re x.re) (R.mul D (R.mul y.im x.im)))
                        (R.add (R.mul y.re x.re) (R.mul D (R.mul y.im x.im)))) =
          R.mul (R.sub (R.mul y.re y.re) (R.mul D (R.mul y.im y.im)))
                (R.sub (R.mul D (R.mul x.im x.im)) (R.mul x.re x.re)) := by
        rw [← R.neg_sub (R.mul (R.add (R.mul y.re x.re) _) _), qe_norm_mul, ← R.mul_neg, R.neg_sub]
      rw [hns]
      exact R.nonneg_mul hy3 hx3
  · -- (-,+) * (-,+): X = (-a)*(-c) + D*b*d ≥ 0, norm = (D*b^2 - a^2)*(D*d^2 - c^2) ≥ 0!
    have hX : R.nonneg (R.add (R.mul x.re y.re) (R.mul D (R.mul x.im y.im))) := by
      rw [← R.neg_mul_neg x.re y.re]
      exact R.nonneg_add (R.nonneg_mul hx1 hy1) (R.nonneg_mul hDnn (R.nonneg_mul hx2 hy2))
    rcases R.nonneg_total (R.add (R.mul x.re y.im) (R.mul x.im y.re)) with hY | hnY
    · exact Or.inl ⟨hX, hY⟩
    · right; left; refine ⟨hX, hnY, ?_⟩
      unfold OrdRing.le; dsimp only [qeMul]; rw [qe_norm_mul]
      have hnn : R.mul (R.sub (R.mul x.re x.re) (R.mul D (R.mul x.im x.im)))
                       (R.sub (R.mul y.re y.re) (R.mul D (R.mul y.im y.im))) =
          R.mul (R.sub (R.mul D (R.mul x.im x.im)) (R.mul x.re x.re))
                (R.sub (R.mul D (R.mul y.im y.im)) (R.mul y.re y.re)) := by
        rw [← R.neg_sub (R.mul D (R.mul x.im x.im)), ← R.neg_sub (R.mul D (R.mul y.im y.im)), R.neg_mul_neg]
      rw [hnn]
      exact R.nonneg_mul hx3 hy3

abbrev QuadExt (hD_pos : R.lt R.zero D)
    (hD_nonsq : ∀ u v : R.carrier, R.mul u u = R.mul D (R.mul v v) → u = R.zero ∧ v = R.zero) :
    OrdRing where
  carrier := QPair R.carrier
  zero := qeZero R
  one := qeOne R
  add := qeAdd R
  neg := qeNeg R
  mul := qeMul R D
  ofInt := qeOfInt R
  add_assoc := fun a b c => by unfold qeAdd; simp only [R.add_assoc]
  add_comm := fun a b => by unfold qeAdd; simp only [R.add_comm]
  zero_add := fun a => by unfold qeAdd qeZero; simp only [R.zero_add]
  add_neg := fun a => by unfold qeAdd qeNeg qeZero; simp only [R.add_neg]
  mul_assoc := fun a b c => by
    unfold qeMul; congr 1
    · simp only [R.left_distrib, R.right_distrib]
      ac_rfl
    · simp only [R.left_distrib, R.right_distrib]
      ac_rfl
  mul_comm := fun a b => by
    unfold qeMul; congr 1
    · rw [R.mul_comm a.re b.re, R.mul_comm a.im b.im]
    · rw [R.mul_comm a.re b.im, R.mul_comm a.im b.re, R.add_comm]
  one_mul := fun a => by
    unfold qeMul qeOne
    rw [R.one_mul, R.zero_mul, R.mul_zero, R.add_zero, R.one_mul, R.zero_mul, R.add_zero]
  left_distrib := fun a b c => by
    unfold qeMul qeAdd; congr 1
    · rw [R.left_distrib, R.left_distrib, R.left_distrib]
      rw [R.add_assoc (R.mul a.re b.re), ← R.add_assoc (R.mul a.re c.re),
          R.add_comm (R.mul a.re c.re) (R.mul D (R.mul a.im b.im)),
          R.add_assoc (R.mul D (R.mul a.im b.im)), ← R.add_assoc (R.mul a.re b.re)]
    · rw [R.left_distrib, R.left_distrib]
      rw [R.add_assoc (R.mul a.re b.im), ← R.add_assoc (R.mul a.re c.im),
          R.add_comm (R.mul a.re c.im) (R.mul a.im b.re),
          R.add_assoc (R.mul a.im b.re), ← R.add_assoc (R.mul a.re b.im)]
  ofInt_zero := by unfold qeOfInt qeZero; rw [R.ofInt_zero]
  ofInt_one := by unfold qeOfInt qeOne; rw [R.ofInt_one]
  ofInt_add := fun x y => by unfold qeOfInt qeAdd; rw [R.ofInt_add, R.zero_add]
  ofInt_mul := fun x y => by
    unfold qeOfInt qeMul; rw [R.ofInt_mul, R.zero_mul, R.mul_zero, R.add_zero, R.mul_zero, R.zero_mul, R.zero_add]
  nonneg := qeNonneg R D
  decNonneg := qeDecNonneg R D
  nonneg_zero := Or.inl ⟨R.nonneg_zero, R.nonneg_zero⟩
  nonneg_one := Or.inl ⟨R.nonneg_one, R.nonneg_zero⟩
  one_ne_zero := fun h => by
    have hre := congrArg QPair.re h
    exact R.one_ne_zero hre
  nonneg_add := qe_nonneg_add R D hD_pos
  nonneg_mul := qe_nonneg_mul R D hD_pos hD_nonsq
  nonneg_total := fun x => by
    unfold qeNonneg qeNeg; dsimp only
    rcases R.nonneg_total x.re with hr | hnr <;> rcases R.nonneg_total x.im with hi | hni
    · exact Or.inl (Or.inl ⟨hr, hi⟩)
    · rcases R.le_total (R.mul D (R.mul x.im x.im)) (R.mul x.re x.re) with h | h
      · exact Or.inl (Or.inr (Or.inl ⟨hr, hni, h⟩))
      · right; right; right
        exact ⟨by rw [R.neg_neg]; exact hr, hni, by rw [R.neg_mul_neg, R.neg_mul_neg]; exact h⟩
    · rcases R.le_total (R.mul x.re x.re) (R.mul D (R.mul x.im x.im)) with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨hnr, hi, h⟩))
      · right; right; left
        exact ⟨hnr, by rw [R.neg_neg]; exact hi, by rw [R.neg_mul_neg, R.neg_mul_neg]; exact h⟩
    · exact Or.inr (Or.inl ⟨hnr, hni⟩)
  nonneg_antisymm := fun {x} hx hnx => by
    have hre_im : ∀ {a b : R.carrier},
        R.nonneg a → R.nonneg (R.neg a) → R.nonneg b → R.nonneg (R.neg b) →
        a = R.zero ∧ b = R.zero := fun ha hna hb hnb => ⟨R.nonneg_antisymm ha hna, R.nonneg_antisymm hb hnb⟩
    have hzero_pair : x.re = R.zero ∧ x.im = R.zero := by
      unfold qeNonneg at hx hnx; unfold qeNeg at hnx; dsimp only at hx hnx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rcases hnx with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
      · exact hre_im h1 g1 h2 g2
      · rw [R.neg_neg] at g2
        have ha0 := R.nonneg_antisymm h1 g1
        rw [ha0, R.neg_zero, R.mul_zero, R.neg_mul_neg] at g3
        have hb0 : x.im = R.zero := by
          have h0 : R.mul D (R.mul x.im x.im) = R.zero :=
            R.le_antisymm g3 ((R.zero_le_iff _).mpr (R.nonneg_mul ((R.zero_le_iff D).mp hD_pos.1) (R.sq_nonneg x.im)))
          rcases R.mul_eq_zero h0 with hD0 | hi2
          · exact False.elim (hD_pos.2 hD0.symm)
          · rcases R.mul_eq_zero hi2 with h | h <;> exact h
        exact ⟨ha0, hb0⟩
      · rw [R.neg_neg] at g1
        have hb0 := R.nonneg_antisymm h2 g2
        rw [hb0, R.neg_zero, R.mul_zero, R.mul_zero, R.neg_mul_neg] at g3
        have ha0 : x.re = R.zero := by
          have h0 : R.mul x.re x.re = R.zero := R.le_antisymm g3 ((R.zero_le_iff _).mpr (R.sq_nonneg x.re))
          rcases R.mul_eq_zero h0 with h | h <;> exact h
        exact ⟨ha0, hb0⟩
      · have ha0 := R.nonneg_antisymm h1 g1
        rw [ha0, R.mul_zero] at h3
        have hb0 : x.im = R.zero := by
          have h0 : R.mul D (R.mul x.im x.im) = R.zero :=
            R.le_antisymm h3 ((R.zero_le_iff _).mpr (R.nonneg_mul ((R.zero_le_iff D).mp hD_pos.1) (R.sq_nonneg x.im)))
          rcases R.mul_eq_zero h0 with hD0 | hi2
          · exact False.elim (hD_pos.2 hD0.symm)
          · rcases R.mul_eq_zero hi2 with h | h <;> exact h
        exact ⟨ha0, hb0⟩
      · rw [R.neg_neg] at g2
        exact hre_im h1 g1 g2 h2
      · rw [R.neg_mul_neg, R.neg_mul_neg] at g3
        exact hD_nonsq x.re x.im (R.le_antisymm g3 h3)
      · have hb0 := R.nonneg_antisymm h2 g2
        rw [hb0, R.mul_zero, R.mul_zero] at h3
        have ha0 : x.re = R.zero := by
          have h0 : R.mul x.re x.re = R.zero := R.le_antisymm h3 ((R.zero_le_iff _).mpr (R.sq_nonneg x.re))
          rcases R.mul_eq_zero h0 with h | h <;> exact h
        exact ⟨ha0, hb0⟩
      · rw [R.neg_mul_neg, R.neg_mul_neg] at g3
        exact hD_nonsq x.re x.im (R.le_antisymm h3 g3)
      · rw [R.neg_neg] at g1
        exact hre_im g1 h1 h2 g2
    cases x; dsimp only at hzero_pair; unfold qeZero; rw [hzero_pair.1, hzero_pair.2]
  mul_eq_zero := fun {x y} h => by
    have hre : R.add (R.mul x.re y.re) (R.mul D (R.mul x.im y.im)) = R.zero := congrArg QPair.re h
    have him : R.add (R.mul x.re y.im) (R.mul x.im y.re) = R.zero := congrArg QPair.im h
    have hnorm := qe_norm_mul R D x.re x.im y.re y.im
    rw [hre, him, R.mul_zero, R.mul_zero, R.sub_self] at hnorm
    rcases R.mul_eq_zero hnorm.symm with hx0 | hy0
    · left
      have heq := R.sub_eq_zero hx0
      rcases hD_nonsq x.re x.im heq with ⟨h1, h2⟩
      cases x; unfold qeZero; dsimp only at h1 h2; rw [h1, h2]
    · right
      have heq := R.sub_eq_zero hy0
      rcases hD_nonsq y.re y.im heq with ⟨h1, h2⟩
      cases y; unfold qeZero; dsimp only at h1 h2; rw [h1, h2]

end QuadExtBuild

/-! ## Section 3: Concrete Choice-Free Ordered Rings `ZSqrt2`, `ZSqrt3`, and `ZOct` -/

theorem int_two_nonsq (u v : Int) (h : u * u = 2 * (v * v)) : u = 0 ∧ v = 0 := by
  have hsq2 : ∀ a : Nat, (a * a) % 2 = 0 → a % 2 = 0 := by
    intro a hm
    rw [Nat.mul_mod] at hm
    have : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases this with h0 | h1
    · exact h0
    · rw [h1] at hm; exact absurd hm (by decide)
  have hnat : ∀ (n : Nat) (a b : Nat), a + b ≤ n → a * a = 2 * (b * b) → a = 0 ∧ b = 0 := by
    intro n
    induction n with
    | zero => intro a b hle _; exact ⟨by omega, by omega⟩
    | succ k ih =>
      intro a b hle heq
      by_cases hab : a = 0 ∧ b = 0
      · exact hab
      · have ha_even : a % 2 = 0 := hsq2 a (by rw [heq]; omega)
        let a' := a / 2
        have ha_eq : a = 2 * a' := by omega
        have h4 : 2 * (2 * (a' * a')) = 2 * (b * b) := by
          have : 2 * (2 * (a' * a')) = (2 * a') * (2 * a') := by ac_rfl
          rw [this, ← ha_eq]; exact heq
        have hb_eq : b * b = 2 * (a' * a') := by omega
        have hb_even : b % 2 = 0 := hsq2 b (by rw [hb_eq]; omega)
        let b' := b / 2
        have hb_eq2 : b = 2 * b' := by omega
        have h4b : 2 * (2 * (b' * b')) = 2 * (a' * a') := by
          have : 2 * (2 * (b' * b')) = (2 * b') * (2 * b') := by ac_rfl
          rw [this, ← hb_eq2]; exact hb_eq
        have hstep : a' * a' = 2 * (b' * b') := by omega
        have hle' : a' + b' ≤ k := by omega
        rcases ih a' b' hle' hstep with ⟨ha'0, hb'0⟩
        exact ⟨by omega, by omega⟩
  have hnat_eq : u.natAbs * u.natAbs = 2 * (v.natAbs * v.natAbs) := by
    have h1 : ((u.natAbs * u.natAbs : Nat) : Int) = u * u := Int.natAbs_mul_self
    have h2 : ((v.natAbs * v.natAbs : Nat) : Int) = v * v := Int.natAbs_mul_self
    omega
  rcases hnat (u.natAbs + v.natAbs) u.natAbs v.natAbs (Nat.le_refl _) hnat_eq with ⟨h1, h2⟩
  exact ⟨Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2⟩

theorem int_three_nonsq (u v : Int) (h : u * u = 3 * (v * v)) : u = 0 ∧ v = 0 := by
  have hsq3 : ∀ a : Nat, (a * a) % 3 = 0 → a % 3 = 0 := by
    intro a hm
    rw [Nat.mul_mod] at hm
    have : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases this with h0 | h1 | h2
    · exact h0
    · rw [h1] at hm; exact absurd hm (by decide)
    · rw [h2] at hm; exact absurd hm (by decide)
  have hnat : ∀ (n : Nat) (a b : Nat), a + b ≤ n → a * a = 3 * (b * b) → a = 0 ∧ b = 0 := by
    intro n
    induction n with
    | zero => intro a b hle _; exact ⟨by omega, by omega⟩
    | succ k ih =>
      intro a b hle heq
      by_cases hab : a = 0 ∧ b = 0
      · exact hab
      · have ha_div3 : a % 3 = 0 := hsq3 a (by rw [heq]; omega)
        let a' := a / 3
        have ha_eq : a = 3 * a' := by omega
        have h9 : 3 * (3 * (a' * a')) = 3 * (b * b) := by
          have : 3 * (3 * (a' * a')) = (3 * a') * (3 * a') := by ac_rfl
          rw [this, ← ha_eq]; exact heq
        have hb_eq : b * b = 3 * (a' * a') := by omega
        have hb_div3 : b % 3 = 0 := hsq3 b (by rw [hb_eq]; omega)
        let b' := b / 3
        have hb_eq2 : b = 3 * b' := by omega
        have h9b : 3 * (3 * (b' * b')) = 3 * (a' * a') := by
          have : 3 * (3 * (b' * b')) = (3 * b') * (3 * b') := by ac_rfl
          rw [this, ← hb_eq2]; exact hb_eq
        have hstep : a' * a' = 3 * (b' * b') := by omega
        have hle' : a' + b' ≤ k := by omega
        rcases ih a' b' hle' hstep with ⟨ha'0, hb'0⟩
        exact ⟨by omega, by omega⟩
  have hnat_eq : u.natAbs * u.natAbs = 3 * (v.natAbs * v.natAbs) := by
    have h1 : ((u.natAbs * u.natAbs : Nat) : Int) = u * u := Int.natAbs_mul_self
    have h2 : ((v.natAbs * v.natAbs : Nat) : Int) = v * v := Int.natAbs_mul_self
    omega
  rcases hnat (u.natAbs + v.natAbs) u.natAbs v.natAbs (Nat.le_refl _) hnat_eq with ⟨h1, h2⟩
  exact ⟨Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2⟩

abbrev ZSqrt2 : OrdRing :=
  QuadExt IntOrdRing (2 : Int) ⟨by decide, by decide⟩ int_two_nonsq

abbrev ZSqrt3 : OrdRing :=
  QuadExt IntOrdRing (3 : Int) ⟨by decide, by decide⟩ int_three_nonsq

def z2_two_plus_sqrt2 : ZSqrt2.carrier := ⟨(2 : Int), (1 : Int)⟩

theorem z2_two_plus_sqrt2_pos : ZSqrt2.lt ZSqrt2.zero z2_two_plus_sqrt2 := by
  refine ⟨?_, ?_⟩
  · exact Or.inl ⟨by decide, by decide⟩
  · intro h; have hre : (0 : Int) = 2 := congrArg QPair.re h; exact absurd hre (by decide)

theorem z2_two_plus_sqrt2_nonsq (u v : ZSqrt2.carrier)
    (h : ZSqrt2.mul u u = ZSqrt2.mul z2_two_plus_sqrt2 (ZSqrt2.mul v v)) :
    u = ZSqrt2.zero ∧ v = ZSqrt2.zero := by
  let nu : Int := u.re * u.re - 2 * (u.im * u.im)
  let nv : Int := v.re * v.re - 2 * (v.im * v.im)
  have hnorm_u := qe_norm_mul IntOrdRing (2 : Int) u.re u.im u.re u.im
  have hnorm_v := qe_norm_mul IntOrdRing (2 : Int) v.re v.im v.re v.im
  have hnorm_2v := qe_norm_mul IntOrdRing (2 : Int) (2 : Int) (1 : Int) (ZSqrt2.mul v v).re (ZSqrt2.mul v v).im
  have hL : (ZSqrt2.mul u u).re * (ZSqrt2.mul u u).re - 2 * ((ZSqrt2.mul u u).im * (ZSqrt2.mul u u).im) = nu * nu :=
    hnorm_u
  have hR : (ZSqrt2.mul z2_two_plus_sqrt2 (ZSqrt2.mul v v)).re *
            (ZSqrt2.mul z2_two_plus_sqrt2 (ZSqrt2.mul v v)).re -
            2 * ((ZSqrt2.mul z2_two_plus_sqrt2 (ZSqrt2.mul v v)).im *
                 (ZSqrt2.mul z2_two_plus_sqrt2 (ZSqrt2.mul v v)).im) =
            2 * (nv * nv) := by
    have hstep1 : (ZSqrt2.mul z2_two_plus_sqrt2 (ZSqrt2.mul v v)).re *
            (ZSqrt2.mul z2_two_plus_sqrt2 (ZSqrt2.mul v v)).re -
            2 * ((ZSqrt2.mul z2_two_plus_sqrt2 (ZSqrt2.mul v v)).im *
                 (ZSqrt2.mul z2_two_plus_sqrt2 (ZSqrt2.mul v v)).im) =
            2 * ((ZSqrt2.mul v v).re * (ZSqrt2.mul v v).re - 2 * ((ZSqrt2.mul v v).im * (ZSqrt2.mul v v).im)) :=
      hnorm_2v
    have hstep2 : (ZSqrt2.mul v v).re * (ZSqrt2.mul v v).re - 2 * ((ZSqrt2.mul v v).im * (ZSqrt2.mul v v).im) =
            nv * nv := hnorm_v
    rw [hstep1, hstep2]
  rw [h] at hL
  have hnu_nv : nu * nu = 2 * (nv * nv) := by rw [← hL, hR]
  rcases int_two_nonsq nu nv hnu_nv with ⟨hnu0, hnv0⟩
  have hu0 : u.re = 0 ∧ u.im = 0 := int_two_nonsq u.re u.im (by dsimp only [nu] at hnu0; omega)
  have hv0 : v.re = 0 ∧ v.im = 0 := int_two_nonsq v.re v.im (by dsimp only [nv] at hnv0; omega)
  cases u; cases v; dsimp only at hu0 hv0
  exact ⟨by change QPair.mk _ _ = QPair.mk (0 : Int) (0 : Int); rw [hu0.1, hu0.2],
         by change QPair.mk _ _ = QPair.mk (0 : Int) (0 : Int); rw [hv0.1, hv0.2]⟩

/-- Constructive degree-4 ordered ring `Z[sqrt(2), sqrt(2 + sqrt(2))]`! -/
abbrev ZOct : OrdRing :=
  QuadExt ZSqrt2 z2_two_plus_sqrt2 z2_two_plus_sqrt2_pos z2_two_plus_sqrt2_nonsq

/-! ## Section 4: UNIVERSAL DISCRETE MAXIMUM PRINCIPLE MASTER THEOREM -/

/-- Constructive choice-free existence of an index `d* : Fin m` maximizing the ratio `Z d / c d`
    (tested purely by cross-multiplication `Z d * c d* ≤ Z d* * c d`, zero division!). -/
theorem ordRing_argmax_ratio (R : OrdRing) (m : Nat) (hm : 0 < m)
    (c Z : Fin m → R.carrier) (hc_pos : ∀ i, R.lt R.zero (c i)) :
    ∃ dstar : Fin m, ∀ i : Fin m, R.le (R.mul (Z i) (c dstar)) (R.mul (Z dstar) (c i)) := by
  have haux : ∀ (k : Nat) (hk : k < m),
      ∃ dstar : Fin m, ∀ (j : Nat) (hj : j ≤ k),
        R.le (R.mul (Z ⟨j, Nat.lt_of_le_of_lt hj hk⟩) (c dstar))
             (R.mul (Z dstar) (c ⟨j, Nat.lt_of_le_of_lt hj hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨⟨0, hk⟩, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact R.le_refl _
    | succ k' ih =>
      intro hk
      have hk' : k' < m := Nat.lt_of_succ_lt hk
      rcases ih hk' with ⟨d0, hd0⟩
      let nxt : Fin m := ⟨k' + 1, hk⟩
      have hcd0 : R.lt R.zero (c d0) := hc_pos d0
      have hcnxt : R.lt R.zero (c nxt) := hc_pos nxt
      have hcd0_nn : R.nonneg (c d0) := (R.zero_le_iff _).mp hcd0.1
      have hcnxt_nn : R.nonneg (c nxt) := (R.zero_le_iff _).mp hcnxt.1
      rcases R.le_total (R.mul (Z nxt) (c d0)) (R.mul (Z d0) (c nxt)) with hle | hge
      · refine ⟨d0, fun j hj => ?_⟩
        by_cases hjk : j ≤ k'
        · exact hd0 j hjk
        · have hjeq : j = k' + 1 := by omega
          subst hjeq; exact hle
      · refine ⟨nxt, fun j hj => ?_⟩
        by_cases hjk : j ≤ k'
        · -- Transitivity of cross-multiplied ratio via `c d0 > 0`:
          -- Z j * c d0 ≤ Z d0 * c j and Z d0 * c nxt ≤ Z nxt * c d0
          -- Multiply first by c nxt ≥ 0, second by c j ≥ 0:
          have h1 := R.mul_le_mul_of_nonneg_right hcnxt_nn (hd0 j hjk)
          have hcj_nn : R.nonneg (c ⟨j, Nat.lt_of_le_of_lt hj hk⟩) :=
            (R.zero_le_iff _).mp (hc_pos _).1
          have h2 := R.mul_le_mul_of_nonneg_right hcj_nn hge
          have hmid1 : R.mul (R.mul (Z ⟨j, Nat.lt_of_le_of_lt hj hk⟩) (c d0)) (c nxt) =
              R.mul (c d0) (R.mul (Z ⟨j, Nat.lt_of_le_of_lt hj hk⟩) (c nxt)) := by ac_rfl
          have hmid2 : R.mul (R.mul (Z d0) (c ⟨j, Nat.lt_of_le_of_lt hj hk⟩)) (c nxt) =
              R.mul (R.mul (Z d0) (c nxt)) (c ⟨j, Nat.lt_of_le_of_lt hj hk⟩) := by ac_rfl
          have hmid3 : R.mul (R.mul (Z nxt) (c d0)) (c ⟨j, Nat.lt_of_le_of_lt hj hk⟩) =
              R.mul (c d0) (R.mul (Z nxt) (c ⟨j, Nat.lt_of_le_of_lt hj hk⟩)) := by ac_rfl
          rw [hmid1, hmid2] at h1
          rw [hmid3] at h2
          exact R.le_of_mul_pos_left hcd0 (R.le_trans h1 h2)
        · have hjeq : j = k' + 1 := by omega
          subst hjeq; exact R.le_refl _
  rcases haux (m - 1) (by omega) with ⟨dstar, hdstar⟩
  exact ⟨dstar, fun i => hdstar i.val (by omega)⟩

/--
UNIVERSAL DISCRETE MAXIMUM PRINCIPLE FOR ALL GENERALIZED POLYGONS (m ≥ 3)
OVER ANY CONSTRUCTIVE ORDERED RING `R`:
If `c : Fin m → R` satisfies:
  1. `c 0 = 1` and `1 < c i` for all `i > 0`,
  2. `c r * c (r + 2) = (c (r + 1) - 1)^2` for all `r + 2 < m`,
  3. `c (m - 1) = c (m - 2) + 1`,
and `Z : Fin m → R` is nonnegative and satisfies:
  - `(Z (r + 1) - Z 0)_+^2 ≤ Z r * Z (r + 2)` for all `r + 2 < m`,
  - `Z (m - 1) ≤ Z (m - 2) + Z 0`,
then for EVERY distance layer `d : Fin m`:
  `Z d ≤ c d * Z 0`.
-/
theorem ordRing_generalized_polygon_layer_bounds (R : OrdRing) (m : Nat) (hm : 3 ≤ m)
    (c Z : Fin m → R.carrier)
    (hc0 : c ⟨0, by omega⟩ = R.one)
    (hc_gt1 : ∀ i : Fin m, 0 < i.val → R.lt R.one (c i))
    (hc_rec : ∀ (r : Nat) (hr : r + 2 < m),
      R.mul (c ⟨r, by omega⟩) (c ⟨r + 2, hr⟩) =
      R.mul (R.sub (c ⟨r + 1, by omega⟩) R.one) (R.sub (c ⟨r + 1, by omega⟩) R.one))
    (hc_top : c ⟨m - 1, by omega⟩ = R.add (c ⟨m - 2, by omega⟩) R.one)
    (hZ_nn : ∀ i : Fin m, R.nonneg (Z i))
    (hZ_mid : ∀ (r : Nat) (hr : r + 2 < m),
      R.le (Z ⟨r + 1, by omega⟩) (Z ⟨0, by omega⟩) ∨
      R.le (R.mul (R.sub (Z ⟨r + 1, by omega⟩) (Z ⟨0, by omega⟩))
                  (R.sub (Z ⟨r + 1, by omega⟩) (Z ⟨0, by omega⟩)))
           (R.mul (Z ⟨r, by omega⟩) (Z ⟨r + 2, hr⟩)))
    (hZ_top : R.le (Z ⟨m - 1, by omega⟩) (R.add (Z ⟨m - 2, by omega⟩) (Z ⟨0, by omega⟩))) :
    ∀ d : Fin m, R.le (Z d) (R.mul (c d) (Z ⟨0, by omega⟩)) := by
  have h0_lt_1 : R.lt R.zero R.one := ⟨(R.zero_le_iff R.one).mpr R.nonneg_one, fun h => R.one_ne_zero h.symm⟩
  have hc_pos : ∀ i : Fin m, R.lt R.zero (c i) := by
    intro i
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0, hc0]; exact h0_lt_1
    · have hgt := hc_gt1 i (by omega)
      refine ⟨R.le_trans h0_lt_1.1 hgt.1, fun h0 => ?_⟩
      rw [← h0] at hgt
      have h10 : R.one = R.zero := R.le_antisymm hgt.1 h0_lt_1.1
      exact R.one_ne_zero h10
  rcases ordRing_argmax_ratio R m (by omega) c Z hc_pos with ⟨dstar, hdstar⟩
  have hstar_bound : R.le (Z dstar) (R.mul (c dstar) (Z ⟨0, by omega⟩)) := by
    by_cases h0 : dstar.val = 0
    · have heq : dstar = ⟨0, by omega⟩ := Fin.ext h0
      rw [heq, hc0, R.one_mul]; exact R.le_refl _
    · by_cases htop : dstar.val = m - 1
      · have heq : dstar = ⟨m - 1, by omega⟩ := Fin.ext htop
        rw [heq]
        let cm := c ⟨m - 1, by omega⟩
        let cm1 := c ⟨m - 2, by omega⟩
        let Zm := Z ⟨m - 1, by omega⟩
        let Zm1 := Z ⟨m - 2, by omega⟩
        let Z0 := Z ⟨0, by omega⟩
        have hcm_nn : R.nonneg cm := (R.zero_le_iff _).mp (hc_pos _).1
        -- Multiply hZ_top by cm ≥ 0:
        have h1 : R.le (R.mul cm Zm) (R.add (R.mul cm Zm1) (R.mul cm Z0)) := by
          have h := R.mul_le_mul_of_nonneg_left hcm_nn hZ_top
          rw [R.left_distrib] at h; exact h
        -- From dstar maximality at m - 2: Zm1 * cm ≤ Zm * cm1!
        have hmax : R.le (R.mul Zm1 cm) (R.mul Zm cm1) := by
          dsimp only [cm, cm1, Zm, Zm1]; rw [← heq]; exact hdstar ⟨m - 2, by omega⟩
        have hmax' : R.le (R.mul cm Zm1) (R.mul cm1 Zm) := by
          rw [R.mul_comm cm Zm1, R.mul_comm cm1 Zm]; exact hmax
        have h2 : R.le (R.mul cm Zm) (R.add (R.mul cm1 Zm) (R.mul cm Z0)) :=
          R.le_trans h1 (R.add_le_add hmax' (R.le_refl _))
        -- Substitute cm = cm1 + 1: (cm1 + 1)*Zm = cm1*Zm + Zm!
        have hcm_split : R.mul cm Zm = R.add (R.mul cm1 Zm) Zm := by
          dsimp only [cm, cm1]; rw [hc_top, R.right_distrib, R.one_mul]
        rw [hcm_split] at h2
        unfold OrdRing.le at h2 ⊢
        have hcancel : R.sub (R.add (R.mul cm1 Zm) (R.mul cm Z0)) (R.add (R.mul cm1 Zm) Zm) =
            R.sub (R.mul cm Z0) Zm := by
          unfold OrdRing.sub; rw [R.neg_add_rev]
          have hre : R.add (R.add (R.mul cm1 Zm) (R.mul cm Z0)) (R.add (R.neg (R.mul cm1 Zm)) (R.neg Zm)) =
              R.add (R.add (R.mul cm1 Zm) (R.neg (R.mul cm1 Zm))) (R.add (R.mul cm Z0) (R.neg Zm)) := by ac_rfl
          rw [hre, R.add_neg, R.zero_add]
        rw [hcancel] at h2
        exact h2
      · -- Interior index: 1 ≤ dstar.val ≤ m - 2, let r = dstar.val - 1!
        let r := dstar.val - 1
        have hr : r + 2 < m := by omega
        have hd_eq : dstar = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
        rw [hd_eq]
        rcases hZ_mid r hr with hle0 | hsq
        · have hgt1 : R.le R.one (c ⟨r + 1, by omega⟩) := (hc_gt1 ⟨r + 1, by omega⟩ (by dsimp only; omega)).1
          have hmul := R.mul_le_mul_of_nonneg_right (hZ_nn ⟨0, by omega⟩) hgt1
          rw [R.one_mul] at hmul
          exact R.le_trans hle0 hmul
        · let cr := c ⟨r, by omega⟩
          let cr1 := c ⟨r + 1, by omega⟩
          let cr2 := c ⟨r + 2, hr⟩
          let Zr := Z ⟨r, by omega⟩
          let Zr1 := Z ⟨r + 1, by omega⟩
          let Zr2 := Z ⟨r + 2, hr⟩
          let Z0 := Z ⟨0, by omega⟩
          have hcr1_nn : R.nonneg cr1 := (R.zero_le_iff _).mp (hc_pos _).1
          have hcr1_sub1_nn : R.nonneg (R.sub cr1 R.one) := (hc_gt1 ⟨r + 1, by omega⟩ (by dsimp only; omega)).1
          have hmax_r : R.le (R.mul cr1 Zr) (R.mul cr Zr1) := by
            have hm : R.le (R.mul Zr cr1) (R.mul Zr1 cr) := by
              dsimp only [cr, cr1, Zr, Zr1]; rw [← hd_eq]; exact hdstar ⟨r, by omega⟩
            rw [R.mul_comm cr1 Zr, R.mul_comm cr Zr1]; exact hm
          have hmax_r2 : R.le (R.mul cr1 Zr2) (R.mul cr2 Zr1) := by
            have hm : R.le (R.mul Zr2 cr1) (R.mul Zr1 cr2) := by
              dsimp only [cr1, cr2, Zr1, Zr2]; rw [← hd_eq]; exact hdstar ⟨r + 2, hr⟩
            rw [R.mul_comm cr1 Zr2, R.mul_comm cr2 Zr1]; exact hm
          have hprod_le : R.le (R.mul (R.mul cr1 Zr) (R.mul cr1 Zr2))
                               (R.mul (R.mul cr Zr1) (R.mul cr2 Zr1)) :=
            R.le_trans
              (R.mul_le_mul_of_nonneg_right (R.nonneg_mul hcr1_nn (hZ_nn ⟨r + 2, hr⟩)) hmax_r)
              (R.mul_le_mul_of_nonneg_left (R.nonneg_mul ((R.zero_le_iff _).mp (hc_pos _).1) (hZ_nn ⟨r + 1, by omega⟩)) hmax_r2)
          have hLHS_sq : R.mul (R.mul cr1 (R.sub Zr1 Z0)) (R.mul cr1 (R.sub Zr1 Z0)) =
              R.mul (R.mul cr1 cr1) (R.mul (R.sub Zr1 Z0) (R.sub Zr1 Z0)) := by ac_rfl
          have hMID_eq : R.mul (R.mul cr1 cr1) (R.mul Zr Zr2) =
              R.mul (R.mul cr1 Zr) (R.mul cr1 Zr2) := by ac_rfl
          have hRHS_sq : R.mul (R.mul cr Zr1) (R.mul cr2 Zr1) =
              R.mul (R.mul (R.sub cr1 R.one) Zr1) (R.mul (R.sub cr1 R.one) Zr1) := by
            have h1 : R.mul (R.mul cr Zr1) (R.mul cr2 Zr1) = R.mul (R.mul cr cr2) (R.mul Zr1 Zr1) := by ac_rfl
            have h2 : R.mul (R.mul (R.sub cr1 R.one) Zr1) (R.mul (R.sub cr1 R.one) Zr1) =
                R.mul (R.mul (R.sub cr1 R.one) (R.sub cr1 R.one)) (R.mul Zr1 Zr1) := by ac_rfl
            rw [h1, h2, hc_rec r hr]
          have hsq_chain :
              R.le (R.mul (R.mul cr1 (R.sub Zr1 Z0)) (R.mul cr1 (R.sub Zr1 Z0)))
                   (R.mul (R.mul (R.sub cr1 R.one) Zr1) (R.mul (R.sub cr1 R.one) Zr1)) := by
            rw [hLHS_sq, ← hRHS_sq]
            exact R.le_trans (R.mul_le_mul_of_nonneg_left (R.sq_nonneg cr1) hsq) (by rw [hMID_eq]; exact hprod_le)
          have hlin := R.le_of_sq_le_sq_nonneg (R.nonneg_mul hcr1_sub1_nn (hZ_nn ⟨r + 1, by omega⟩)) hsq_chain
          rw [R.mul_sub, R.sub_mul, R.one_mul] at hlin
          unfold OrdRing.le at hlin ⊢
          have hsimp : R.sub (R.sub (R.mul cr1 Zr1) Zr1) (R.sub (R.mul cr1 Zr1) (R.mul cr1 Z0)) =
              R.sub (R.mul cr1 Z0) Zr1 := by
            unfold OrdRing.sub; rw [R.neg_add_rev, R.neg_neg]
            have hre : R.add (R.add (R.mul cr1 Zr1) (R.neg Zr1)) (R.add (R.neg (R.mul cr1 Zr1)) (R.mul cr1 Z0)) =
                R.add (R.add (R.mul cr1 Zr1) (R.neg (R.mul cr1 Zr1))) (R.add (R.mul cr1 Z0) (R.neg Zr1)) := by ac_rfl
            rw [hre, R.add_neg, R.zero_add]
          rw [hsimp] at hlin
          exact hlin
  intro d
  have h1 := hdstar d
  have h2 := R.mul_le_mul_of_nonneg_right ((R.zero_le_iff _).mp (hc_pos d).1) hstar_bound
  have hre1 : R.mul (Z d) (c dstar) = R.mul (c dstar) (Z d) := R.mul_comm _ _
  have hre2 : R.mul (R.mul (c dstar) (Z ⟨0, by omega⟩)) (c d) =
      R.mul (c dstar) (R.mul (c d) (Z ⟨0, by omega⟩)) := by
    rw [R.mul_assoc, R.mul_comm (Z _) (c d)]
  rw [hre1] at h1
  rw [hre2] at h2
  exact R.le_of_mul_pos_left (hc_pos dstar) (R.le_trans h1 h2)

/-! ## Section 5: Verified Cone Ratio Tables `c_d` for m = 3, 4, 6, 8 -/

def c3_table : Fin 3 → IntOrdRing.carrier
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 4

def c4_table : Fin 4 → ZSqrt2.carrier
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨2, 1⟩
  | ⟨2, _⟩ => ⟨3, 2⟩
  | ⟨3, _⟩ => ⟨4, 2⟩

def c6_table : Fin 6 → ZSqrt3.carrier
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨2, 1⟩
  | ⟨2, _⟩ => ⟨4, 2⟩
  | ⟨3, _⟩ => ⟨6, 3⟩
  | ⟨4, _⟩ => ⟨7, 4⟩
  | ⟨5, _⟩ => ⟨8, 4⟩

def mkOct (a b c d : Int) : ZOct.carrier := ⟨⟨a, b⟩, ⟨c, d⟩⟩

def c8_table : Fin 8 → ZOct.carrier
  | ⟨0, _⟩ => mkOct 1 0 0 0
  | ⟨1, _⟩ => mkOct 2 0 1 0
  | ⟨2, _⟩ => mkOct 3 1 2 0
  | ⟨3, _⟩ => mkOct 4 2 2 1
  | ⟨4, _⟩ => mkOct 5 3 2 2
  | ⟨5, _⟩ => mkOct 6 4 3 2
  | ⟨6, _⟩ => mkOct 7 4 4 2
  | ⟨7, _⟩ => mkOct 8 4 4 2

theorem c3_layer_bounds (Z : Fin 3 → Int)
    (hZ_nn : ∀ i, 0 ≤ Z i)
    (hZ_mid : Z ⟨1, by decide⟩ ≤ Z ⟨0, by decide⟩ ∨
      (Z ⟨1, by decide⟩ - Z ⟨0, by decide⟩) * (Z ⟨1, by decide⟩ - Z ⟨0, by decide⟩) ≤
        Z ⟨0, by decide⟩ * Z ⟨2, by decide⟩)
    (hZ_top : Z ⟨2, by decide⟩ ≤ Z ⟨1, by decide⟩ + Z ⟨0, by decide⟩) :
    ∀ d : Fin 3, Z d ≤ c3_table d * Z ⟨0, by decide⟩ := by
  have hall := ordRing_generalized_polygon_layer_bounds IntOrdRing 3 (by decide) c3_table Z
    rfl
    (fun i hi => by
      rcases i with ⟨v, hv⟩; dsimp only at hi
      match v with
      | 0 => exfalso; omega
      | 1 => dsimp only [c3_table]; exact ⟨by decide, by decide⟩
      | 2 => dsimp only [c3_table]; exact ⟨by decide, by decide⟩
      | _ + 3 => exfalso; omega)
    (fun r hr => by match r with | 0 => rfl | _ + 1 => exfalso; omega)
    rfl
    hZ_nn
    (fun r hr => by
      match r with
      | 0 =>
        rcases hZ_mid with h | h
        · left; change 0 ≤ Z ⟨0, by decide⟩ + -(Z ⟨1, by decide⟩); omega
        · right
          change 0 ≤ Z ⟨0, by decide⟩ * Z ⟨2, by decide⟩ +
            -((Z ⟨1, by decide⟩ + -(Z ⟨0, by decide⟩)) * (Z ⟨1, by decide⟩ + -(Z ⟨0, by decide⟩)))
          have hs : Z ⟨1, by decide⟩ + -(Z ⟨0, by decide⟩) = Z ⟨1, by decide⟩ - Z ⟨0, by decide⟩ := by omega
          rw [hs]; omega
      | _ + 1 => exfalso; omega)
    (by change 0 ≤ (Z ⟨1, by decide⟩ + Z ⟨0, by decide⟩) + -(Z ⟨2, by decide⟩); omega)
  intro d
  have hd := hall d
  unfold OrdRing.le OrdRing.sub at hd; dsimp only at hd; omega

theorem c4_layer_bounds (Z : Fin 4 → ZSqrt2.carrier)
    (hZ_nn : ∀ i, ZSqrt2.nonneg (Z i))
    (hZ_mid : ∀ (r : Nat) (hr : r + 2 < 4),
      ZSqrt2.le (Z ⟨r + 1, by omega⟩) (Z ⟨0, by decide⟩) ∨
      ZSqrt2.le (ZSqrt2.mul (ZSqrt2.sub (Z ⟨r + 1, by omega⟩) (Z ⟨0, by decide⟩))
                            (ZSqrt2.sub (Z ⟨r + 1, by omega⟩) (Z ⟨0, by decide⟩)))
                (ZSqrt2.mul (Z ⟨r, by omega⟩) (Z ⟨r + 2, hr⟩)))
    (hZ_top : ZSqrt2.le (Z ⟨3, by decide⟩) (ZSqrt2.add (Z ⟨2, by decide⟩) (Z ⟨0, by decide⟩))) :
    ∀ d : Fin 4, ZSqrt2.le (Z d) (ZSqrt2.mul (c4_table d) (Z ⟨0, by decide⟩)) := by
  apply ordRing_generalized_polygon_layer_bounds ZSqrt2 4 (by decide) c4_table Z
  · rfl
  · intro i hi
    rcases i with ⟨v, hv⟩
    dsimp only at hi
    match v with
    | 0 => exfalso; omega
    | 1 => dsimp only [c4_table]; exact ⟨Or.inl ⟨by decide, by decide⟩, by decide⟩
    | 2 => dsimp only [c4_table]; exact ⟨Or.inl ⟨by decide, by decide⟩, by decide⟩
    | 3 => dsimp only [c4_table]; exact ⟨Or.inl ⟨by decide, by decide⟩, by decide⟩
    | _ + 4 => exfalso; omega
  · intro r hr; match r with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => exfalso; omega
  · rfl
  · exact hZ_nn
  · exact hZ_mid
  · exact hZ_top

theorem c6_layer_bounds (Z : Fin 6 → ZSqrt3.carrier)
    (hZ_nn : ∀ i, ZSqrt3.nonneg (Z i))
    (hZ_mid : ∀ (r : Nat) (hr : r + 2 < 6),
      ZSqrt3.le (Z ⟨r + 1, by omega⟩) (Z ⟨0, by decide⟩) ∨
      ZSqrt3.le (ZSqrt3.mul (ZSqrt3.sub (Z ⟨r + 1, by omega⟩) (Z ⟨0, by decide⟩))
                            (ZSqrt3.sub (Z ⟨r + 1, by omega⟩) (Z ⟨0, by decide⟩)))
                (ZSqrt3.mul (Z ⟨r, by omega⟩) (Z ⟨r + 2, hr⟩)))
    (hZ_top : ZSqrt3.le (Z ⟨5, by decide⟩) (ZSqrt3.add (Z ⟨4, by decide⟩) (Z ⟨0, by decide⟩))) :
    ∀ d : Fin 6, ZSqrt3.le (Z d) (ZSqrt3.mul (c6_table d) (Z ⟨0, by decide⟩)) := by
  apply ordRing_generalized_polygon_layer_bounds ZSqrt3 6 (by decide) c6_table Z
  · rfl
  · intro i hi
    rcases i with ⟨v, hv⟩
    dsimp only at hi
    match v with
    | 0 => exfalso; omega
    | 1 => dsimp only [c6_table]; exact ⟨Or.inl ⟨by decide, by decide⟩, by decide⟩
    | 2 => dsimp only [c6_table]; exact ⟨Or.inl ⟨by decide, by decide⟩, by decide⟩
    | 3 => dsimp only [c6_table]; exact ⟨Or.inl ⟨by decide, by decide⟩, by decide⟩
    | 4 => dsimp only [c6_table]; exact ⟨Or.inl ⟨by decide, by decide⟩, by decide⟩
    | 5 => dsimp only [c6_table]; exact ⟨Or.inl ⟨by decide, by decide⟩, by decide⟩
    | _ + 6 => exfalso; omega
  · intro r hr; match r with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => exfalso; omega
  · rfl
  · exact hZ_nn
  · exact hZ_mid
  · exact hZ_top

theorem c8_layer_bounds (Z : Fin 8 → ZOct.carrier)
    (hZ_nn : ∀ i, ZOct.nonneg (Z i))
    (hZ_mid : ∀ (r : Nat) (hr : r + 2 < 8),
      ZOct.le (Z ⟨r + 1, by omega⟩) (Z ⟨0, by decide⟩) ∨
      ZOct.le (ZOct.mul (ZOct.sub (Z ⟨r + 1, by omega⟩) (Z ⟨0, by decide⟩))
                        (ZOct.sub (Z ⟨r + 1, by omega⟩) (Z ⟨0, by decide⟩)))
              (ZOct.mul (Z ⟨r, by omega⟩) (Z ⟨r + 2, hr⟩)))
    (hZ_top : ZOct.le (Z ⟨7, by decide⟩) (ZOct.add (Z ⟨6, by decide⟩) (Z ⟨0, by decide⟩))) :
    ∀ d : Fin 8, ZOct.le (Z d) (ZOct.mul (c8_table d) (Z ⟨0, by decide⟩)) := by
  apply ordRing_generalized_polygon_layer_bounds ZOct 8 (by decide) c8_table Z
  · rfl
  · intro i hi
    rcases i with ⟨v, hv⟩
    dsimp only at hi
    match v with
    | 0 => exfalso; omega
    | 1 => dsimp only [c8_table, mkOct]; exact ⟨Or.inl ⟨Or.inl ⟨by decide, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩, by decide⟩
    | 2 => dsimp only [c8_table, mkOct]; exact ⟨Or.inl ⟨Or.inl ⟨by decide, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩, by decide⟩
    | 3 => dsimp only [c8_table, mkOct]; exact ⟨Or.inl ⟨Or.inl ⟨by decide, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩, by decide⟩
    | 4 => dsimp only [c8_table, mkOct]; exact ⟨Or.inl ⟨Or.inl ⟨by decide, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩, by decide⟩
    | 5 => dsimp only [c8_table, mkOct]; exact ⟨Or.inl ⟨Or.inl ⟨by decide, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩, by decide⟩
    | 6 => dsimp only [c8_table, mkOct]; exact ⟨Or.inl ⟨Or.inl ⟨by decide, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩, by decide⟩
    | 7 => dsimp only [c8_table, mkOct]; exact ⟨Or.inl ⟨Or.inl ⟨by decide, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩, by decide⟩
    | _ + 8 => exfalso; omega
  · intro r hr; match r with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | _ + 6 => exfalso; omega
  · rfl
  · exact hZ_nn
  · exact hZ_mid
  · exact hZ_top

end UniversalGP.OrdRingMaster

