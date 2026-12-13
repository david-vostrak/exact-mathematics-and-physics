-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
namespace SliceRank

/-- Constructive finite field F_3 = {0, 1, 2}, Init-only and choice-free. -/
inductive F3 : Type
  | z0 : F3
  | z1 : F3
  | z2 : F3
  deriving DecidableEq, Repr, BEq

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

def sub (a b : F3) : F3 := add a (neg b)

def mul : F3 → F3 → F3
  | z0, _ => z0
  | _, z0 => z0
  | z1, x => x
  | x, z1 => x
  | z2, z2 => z1

def pow : F3 → Nat → F3
  | _, 0 => z1
  | a, k + 1 => mul a (pow a k)

instance : Add F3 := ⟨add⟩
instance : Neg F3 := ⟨neg⟩
instance : Sub F3 := ⟨sub⟩
instance : Mul F3 := ⟨mul⟩
instance : OfNat F3 0 := ⟨z0⟩
instance : OfNat F3 1 := ⟨z1⟩
instance : OfNat F3 2 := ⟨z2⟩

theorem add_comm (a b : F3) : a + b = b + a := by cases a <;> cases b <;> rfl
theorem add_assoc (a b c : F3) : a + b + c = a + (b + c) := by cases a <;> cases b <;> cases c <;> rfl
theorem zero_add (a : F3) : F3.z0 + a = a := by cases a <;> rfl
theorem add_zero (a : F3) : a + F3.z0 = a := by cases a <;> rfl
theorem add_left_neg (a : F3) : -a + a = F3.z0 := by cases a <;> rfl
theorem add_right_neg (a : F3) : a + -a = F3.z0 := by cases a <;> rfl
theorem sub_eq_add_neg (a b : F3) : a - b = a + -b := rfl
theorem neg_neg (a : F3) : -(-a) = a := by cases a <;> rfl
theorem neg_add (a b : F3) : -(a + b) = -a + -b := by cases a <;> cases b <;> rfl
theorem add_three_self (a : F3) : a + a + a = F3.z0 := by cases a <;> rfl

theorem mul_comm (a b : F3) : a * b = b * a := by cases a <;> cases b <;> rfl
theorem mul_assoc (a b c : F3) : a * b * c = a * (b * c) := by cases a <;> cases b <;> cases c <;> rfl
theorem one_mul (a : F3) : F3.z1 * a = a := by cases a <;> rfl
theorem mul_one (a : F3) : a * F3.z1 = a := by cases a <;> rfl
theorem zero_mul (a : F3) : F3.z0 * a = F3.z0 := by cases a <;> rfl
theorem mul_zero (a : F3) : a * F3.z0 = F3.z0 := by cases a <;> rfl
theorem left_distrib (a b c : F3) : a * (b + c) = a * b + a * c := by cases a <;> cases b <;> cases c <;> rfl
theorem right_distrib (a b c : F3) : (a + b) * c = a * c + b * c := by cases a <;> cases b <;> cases c <;> rfl
theorem neg_mul (a b : F3) : (-a) * b = -(a * b) := by cases a <;> cases b <;> rfl
theorem mul_neg (a b : F3) : a * (-b) = -(a * b) := by cases a <;> cases b <;> rfl
theorem left_sub_distrib (a b c : F3) : a * (b - c) = a * b - a * c := by cases a <;> cases b <;> cases c <;> rfl
theorem right_sub_distrib (a b c : F3) : (a - b) * c = a * c - b * c := by cases a <;> cases b <;> cases c <;> rfl

theorem mul_self_eq_one {a : F3} (h : a ≠ F3.z0) : a * a = F3.z1 := by
  cases a with
  | z0 => exact False.elim (h rfl)
  | z1 => rfl
  | z2 => rfl

theorem mul_ne_zero {a b : F3} (ha : a ≠ F3.z0) (hb : b ≠ F3.z0) : a * b ≠ F3.z0 := by
  cases a with
  | z0 => exact False.elim (ha rfl)
  | z1 =>
    cases b with
    | z0 => exact False.elim (hb rfl)
    | z1 => intro h; cases h
    | z2 => intro h; cases h
  | z2 =>
    cases b with
    | z0 => exact False.elim (hb rfl)
    | z1 => intro h; cases h
    | z2 => intro h; cases h

theorem one_sub_sq_zero : F3.z1 - F3.z0 * F3.z0 = F3.z1 := rfl

theorem one_sub_sq_ne_zero {a : F3} (h : a ≠ F3.z0) : F3.z1 - a * a = F3.z0 := by
  cases a with
  | z0 => exact False.elim (h rfl)
  | z1 => rfl
  | z2 => rfl

/-- Exact polynomial identity in F_3: 1 - (x + y + z)^2 = 1 + 2x^2 + 2y^2 + 2z^2 + xy + xz + yz. -/
def singleCoeff : Nat → Nat → Nat → F3
  | 0, 0, 0 => z1
  | 2, 0, 0 => z2
  | 0, 2, 0 => z2
  | 0, 0, 2 => z2
  | 1, 1, 0 => z1
  | 1, 0, 1 => z1
  | 0, 1, 1 => z1
  | _, _, _ => z0

theorem one_sub_sum_sq_expand (x y z : F3) :
    F3.z1 - (x + y + z) * (x + y + z) =
      z1 * pow x 0 * pow y 0 * pow z 0 +
      z2 * pow x 2 * pow y 0 * pow z 0 +
      z2 * pow x 0 * pow y 2 * pow z 0 +
      z2 * pow x 0 * pow y 0 * pow z 2 +
      z1 * pow x 1 * pow y 1 * pow z 0 +
      z1 * pow x 1 * pow y 0 * pow z 1 +
      z1 * pow x 0 * pow y 1 * pow z 1 := by
  cases x <;> cases y <;> cases z <;> rfl

end F3
end SliceRank
