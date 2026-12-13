-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-!
# Constructive Discrete Fields (`Init`-only, Choice-Free)

Defines `DiscreteField F`, a constructive field with decidable equality,
derives all basic ring/field identities without `Classical.choice`, and
provides concrete instances for `F2` and `F3`.
-/

namespace Spectrum

/-- A constructive field with decidable equality (100% choice-free, `Init`-only). -/
class DiscreteField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  decEq : DecidableEq F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero

instance instDecidableEqOfDiscreteField {F : Type} [DiscreteField F] : DecidableEq F :=
  DiscreteField.decEq

namespace DiscreteField

variable {F : Type} [DiscreteField F]

def sub (a b : F) : F := add a (neg b)

theorem add_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : F) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem inv_mul_cancel {a : F} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem add_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  calc
    b = add zero b := (zero_add b).symm
    _ = add (add (neg a) a) b := by rw [add_left_neg]
    _ = add (neg a) (add a b) := add_assoc (neg a) a b
    _ = add (neg a) (add a c) := by rw [h]
    _ = add (add (neg a) a) c := (add_assoc (neg a) a c).symm
    _ = add zero c := by rw [add_left_neg]
    _ = c := zero_add c

theorem add_right_cancel {a b c : F} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : F) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : F} (h : add a b = zero) : neg a = b := by
  have h2 : add a (neg a) = add a b := by rw [add_right_neg, h]
  exact add_left_cancel h2

theorem mul_neg (a b : F) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : F) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem right_sub_distrib (a b c : F) :
    mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem mul_ne_zero {a b : F} (ha : a ≠ zero) (hb : b ≠ zero) :
    mul a b ≠ zero := by
  intro hab
  have h1 : b = zero := by
    calc
      b = mul one b := (one_mul b).symm
      _ = mul (mul (inv a) a) b := by rw [inv_mul_cancel ha]
      _ = mul (inv a) (mul a b) := mul_assoc (inv a) a b
      _ = mul (inv a) zero := by rw [hab]
      _ = zero := mul_zero (inv a)
  exact hb h1

theorem inv_ne_zero {a : F} (ha : a ≠ zero) : inv a ≠ zero := by
  intro hinv
  have h1 : (one : F) = zero := by
    calc
      (one : F) = mul a (inv a) := (mul_inv_cancel a ha).symm
      _ = mul a zero := by rw [hinv]
      _ = zero := mul_zero a
  exact (one_ne_zero (F := F)) h1

end DiscreteField

/-- Constructive 2-element field `F_2`. -/
inductive F2 : Type where
  | z0 : F2
  | z1 : F2
  deriving DecidableEq, Repr

namespace F2

def add : F2 → F2 → F2
  | z0, x => x
  | z1, z0 => z1
  | z1, z1 => z0

def neg (x : F2) : F2 := x

def mul : F2 → F2 → F2
  | z0, _ => z0
  | z1, x => x

def inv (x : F2) : F2 := x

instance : DiscreteField F2 where
  zero := z0
  one := z1
  add := add
  neg := neg
  mul := mul
  inv := inv
  decEq := inferInstance
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_left_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_inv_cancel a ha := by
    cases a with
    | z0 => exact False.elim (ha rfl)
    | z1 => rfl
  one_ne_zero := by intro h; cases h

end F2

/-- Constructive 3-element field `F_3`. -/
inductive F3 : Type where
  | z0 : F3
  | z1 : F3
  | z2 : F3
  deriving DecidableEq, Repr

namespace F3

def add : F3 → F3 → F3
  | z0, x => x
  | x, z0 => x
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z1 => z0
  | z2, z2 => z1

def neg : F3 → F3
  | z0 => z0
  | z1 => z2
  | z2 => z1

def mul : F3 → F3 → F3
  | z0, _ => z0
  | _, z0 => z0
  | z1, x => x
  | x, z1 => x
  | z2, z2 => z1

def inv (x : F3) : F3 := x

instance : DiscreteField F3 where
  zero := z0
  one := z1
  add := add
  neg := neg
  mul := mul
  inv := inv
  decEq := inferInstance
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_left_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_inv_cancel a ha := by
    cases a with
    | z0 => exact False.elim (ha rfl)
    | z1 => rfl
    | z2 => rfl
  one_ne_zero := by intro h; cases h

end F3

end Spectrum
