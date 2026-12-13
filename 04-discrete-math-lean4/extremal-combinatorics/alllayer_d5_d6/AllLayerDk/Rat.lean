-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Exact Cleared-Denominator Rational Arithmetic and Binomial Helpers

Choice-free (`Init`-only, zero Mathlib) exact rational numbers represented as
pairs `(num : Int, den : Nat)` with `0 < den`, together with ordered-field
lemmas, finite sums (`sumQ`), the discrete variance / Jensen inequality,
exact binomial / factorial identities, binomial tail bounds, and the explicit
rational constants for the general all-layer D_5-free and D_6-free upper bounds.
-/

namespace AllLayerDk

/-- Exact unnormalized rational number `num / den` with `0 < den`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

/-- Embed an integer as a rational. -/
def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩

/-- Embed a natural number as a rational. -/
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩

/-- Construct `n / d` given a proof `0 < d`. -/
def mk' (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩

/-- Construct `n / d` from a natural denominator (defaults to `0` if `d = 0`). -/
def frac (n : Int) (d : Nat) : Q :=
  if h : 0 < d then ⟨n, d, h⟩ else ⟨0, 1, Nat.zero_lt_one⟩

instance {n : Nat} : OfNat Q n where
  ofNat := Q.ofNat n

/-- Rational addition. -/
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

/-- Rational negation. -/
def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

/-- Rational subtraction. -/
def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

/-- Rational multiplication. -/
def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Division by a strictly positive rational. -/
def divPos (a b : Q) (hb : 0 < b.num) : Q :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat,
    Nat.mul_pos a.den_pos (by omega)⟩

/-- Division by a positive natural number. -/
def divNat (a : Q) (d : Nat) (hd : 0 < d) : Q :=
  ⟨a.num, a.den * d, Nat.mul_pos a.den_pos hd⟩

/-- Natural power of a rational. -/
def pow (a : Q) : Nat → Q
  | 0 => 1
  | k + 1 => mul a (pow a k)

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : HPow Q Nat Q := ⟨Q.pow⟩

/-- Semantic rational equality (cleared denominators). -/
def eq (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Semantic rational `≤`. -/
def le (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Semantic rational `<`. -/
def lt (a b : Q) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

infix:50 " ≈ " => Q.eq
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

instance decidableEqQ (a b : Q) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance decidableLeQ (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance decidableLtQ (a b : Q) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

/-- Minimum of two rationals. -/
def min (a b : Q) : Q :=
  if a ≤ b then a else b

/-- Maximum of two rationals. -/
def max (a b : Q) : Q :=
  if a ≤ b then b else a

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by
  have h := a.den_pos; omega

theorem den_nonneg_int (a : Q) : (0 : Int) ≤ (a.den : Int) := by
  have h := a.den_pos; omega

theorem int_eq_of_mul_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h0 : (x - y) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h0 with hxy | hc0
  · omega
  · omega

theorem int_le_of_mul_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · exfalso
    have hp : 0 < (x - y) * c := Int.mul_pos (by omega) hc
    rw [Int.sub_mul] at hp; omega

theorem int_lt_of_mul_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · exfalso
    have hp : 0 ≤ (x - y) * c := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hp; omega

theorem int_mul_lt_mul_of_pos_right {a b c : Int} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  have hp : 0 < (b - a) * c := Int.mul_pos (by omega) hc
  rw [Int.sub_mul] at hp; omega

-- Basic equivalence and order properties

theorem eq_refl (a : Q) : a ≈ a := rfl

theorem eq_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eq_trans {a b c : Q} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold Q.eq at *
  apply int_eq_of_mul_pos (den_pos_int b)
  calc
    a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _

theorem le_of_eq {a b : Q} (h : a ≈ b) : a ≤ b := by
  show a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  rw [h]; exact Int.le_refl _

theorem eq_of_le_of_le {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a ≈ b :=
  Int.le_antisymm h1 h2

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  show a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  apply int_le_of_mul_pos (den_pos_int b)
  have h1 := Int.mul_le_mul_of_nonneg_right hab (den_nonneg_int c)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (den_nonneg_int a)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [e1, ← e3]; exact Int.le_trans h1 (by rw [e2]; exact h2)

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  show a.num * (c.den : Int) < c.num * (a.den : Int)
  apply int_lt_of_mul_pos (den_pos_int b)
  have h1 := Int.mul_le_mul_of_nonneg_right hab (den_nonneg_int c)
  have h2 := int_mul_lt_mul_of_pos_right hbc (den_pos_int a)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [e1, ← e3]; exact Int.lt_of_le_of_lt h1 (by rw [e2]; exact h2)

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  show a.num * (c.den : Int) < c.num * (a.den : Int)
  apply int_lt_of_mul_pos (den_pos_int b)
  have h1 := int_mul_lt_mul_of_pos_right hab (den_pos_int c)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (den_nonneg_int a)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [e1, ← e3]; exact Int.lt_of_lt_of_le h1 (by rw [e2]; exact h2)

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∨
         b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

theorem not_le_iff_lt {a b : Q} : ¬(a ≤ b) ↔ b < a :=
  Int.not_le

theorem le_congr {a a' b b' : Q} (ha : a ≈ a') (hb : b ≈ b') (h : a ≤ b) : a' ≤ b' :=
  le_trans (le_of_eq (eq_symm ha)) (le_trans h (le_of_eq hb))

theorem nonneg_iff (a : Q) : (0 : Q) ≤ a ↔ 0 ≤ a.num := by
  change (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) ↔ 0 ≤ a.num
  simp only [Int.zero_mul, Int.mul_one]

theorem pos_iff (a : Q) : (0 : Q) < a ↔ 0 < a.num := by
  change (0 : Int) * (a.den : Int) < a.num * (1 : Int) ↔ 0 < a.num
  simp only [Int.zero_mul, Int.mul_one]

theorem nonpos_iff (a : Q) : a ≤ (0 : Q) ↔ a.num ≤ 0 := by
  change a.num * (1 : Int) ≤ (0 : Int) * (a.den : Int) ↔ a.num ≤ 0
  simp only [Int.zero_mul, Int.mul_one]

theorem neg_iff (a : Q) : a < (0 : Q) ↔ a.num < 0 := by
  change a.num * (1 : Int) < (0 : Int) * (a.den : Int) ↔ a.num < 0
  simp only [Int.zero_mul, Int.mul_one]

-- Ring laws for `Q.eq`

theorem add_comm (a b : Q) : a + b ≈ b + a := by
  show (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
       (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (b.den : Int) (a.den : Int)]

theorem add_assoc (a b c : Q) : (a + b) + c ≈ a + (b + c) := by
  show ((a.num * b.den + b.num * a.den) * c.den + c.num * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) + (b.num * c.den + c.num * b.den) * a.den) *
         (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * ↑b.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
            a.num * (↑b.den * ↑c.den) * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
  have e2 : b.num * ↑a.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
            b.num * ↑c.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
  have e3 : c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) =
            c.num * ↑b.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
  rw [e1, e2, e3, Int.add_assoc]

theorem add_zero (a : Q) : a + 0 ≈ a := by
  show (a.num * (1 : Int) + 0 * (a.den : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp

theorem zero_add (a : Q) : 0 + a ≈ a := eq_trans (add_comm 0 a) (add_zero a)

theorem mul_comm (a b : Q) : a * b ≈ b * a := by
  show (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
       (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]; ac_rfl

theorem mul_assoc (a b c : Q) : (a * b) * c ≈ a * (b * c) := by
  show (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul]; ac_rfl

theorem mul_one (a : Q) : a * 1 ≈ a := by
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp

theorem one_mul (a : Q) : 1 * a ≈ a := eq_trans (mul_comm 1 a) (mul_one a)

theorem mul_zero (a : Q) : a * 0 ≈ 0 := by
  show (a.num * 0) * (1 : Int) = 0 * ((a.den * 1 : Nat) : Int)
  simp

theorem zero_mul (a : Q) : 0 * a ≈ 0 := eq_trans (mul_comm 0 a) (mul_zero a)

theorem mul_add (a b c : Q) : a * (b + c) ≈ a * b + a * c := by
  show (a.num * (b.num * c.den + c.num * b.den)) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
        (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
       ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> ac_rfl

theorem add_mul (a b c : Q) : (a + b) * c ≈ a * c + b * c :=
  eq_trans (mul_comm (a + b) c) (eq_trans (mul_add c a b) (by
    show (c.num * a.num * ((c.den * b.den : Nat) : Int) + c.num * b.num * ((c.den * a.den : Nat) : Int)) *
           (((a.den * c.den) * (b.den * c.den) : Nat) : Int) =
         (a.num * c.num * ((b.den * c.den : Nat) : Int) + b.num * c.num * ((a.den * c.den : Nat) : Int)) *
           (((c.den * a.den) * (c.den * b.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.add_mul]
    congr 1 <;> ac_rfl))

theorem mul_sub (a b c : Q) : a * (b - c) ≈ a * b - a * c := by
  show (a.num * (b.num * c.den - c.num * b.den)) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       ((a.num * b.num) * ((a.den * c.den : Nat) : Int) -
        (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
       ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_sub, Int.sub_mul]
  congr 1 <;> ac_rfl

theorem sub_mul (a b c : Q) : (a - b) * c ≈ a * c - b * c := by
  show ((a.num * b.den - b.num * a.den) * c.num) * (((a.den * c.den) * (b.den * c.den) : Nat) : Int) =
       ((a.num * c.num) * ((b.den * c.den : Nat) : Int) -
        (b.num * c.num) * ((a.den * c.den : Nat) : Int)) *
       (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.sub_mul]
  congr 1 <;> ac_rfl

theorem add_congr {a a' b b' : Q} (ha : a ≈ a') (hb : b ≈ b') : a + b ≈ a' + b' := by
  show (a.num * b.den + b.num * a.den) * ((a'.den * b'.den : Nat) : Int) =
       (a'.num * b'.den + b'.num * a'.den) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * ↑b.den * (↑a'.den * ↑b'.den) = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) := by ac_rfl
  have e2 : b.num * ↑a.den * (↑a'.den * ↑b'.den) = (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by ac_rfl
  rw [e1, e2, ha, hb]
  congr 1 <;> ac_rfl

theorem sub_congr {a a' b b' : Q} (ha : a ≈ a') (hb : b ≈ b') : a - b ≈ a' - b' := by
  show (a.num * b.den - b.num * a.den) * ((a'.den * b'.den : Nat) : Int) =
       (a'.num * b'.den - b'.num * a'.den) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.sub_mul]
  have e1 : a.num * ↑b.den * (↑a'.den * ↑b'.den) = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) := by ac_rfl
  have e2 : b.num * ↑a.den * (↑a'.den * ↑b'.den) = (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by ac_rfl
  rw [e1, e2, ha, hb]
  congr 1 <;> ac_rfl

theorem mul_congr {a a' b b' : Q} (ha : a ≈ a') (hb : b ≈ b') : a * b ≈ a' * b' := by
  show (a.num * b.num) * ((a'.den * b'.den : Nat) : Int) =
       (a'.num * b'.num) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have e1 : a.num * b.num * (↑a'.den * ↑b'.den) = (a.num * ↑a'.den) * (b.num * ↑b'.den) := by ac_rfl
  rw [e1, ha, hb]; ac_rfl

theorem neg_congr {a a' : Q} (ha : a ≈ a') : -a ≈ -a' := by
  show (-a.num) * (a'.den : Int) = (-a'.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem pow_congr {a a' : Q} (ha : a ≈ a') (k : Nat) : a ^ k ≈ a' ^ k := by
  induction k with
  | zero => exact eq_refl 1
  | succ k ih => exact mul_congr ha ih

theorem sub_eq_add_neg (a b : Q) : a - b ≈ a + (-b) := by
  show (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((a.den * b.den : Nat) : Int) =
       (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]

theorem sub_self (a : Q) : a - a ≈ 0 := by
  show (a.num * (a.den : Int) - a.num * (a.den : Int)) * (1 : Int) = 0 * ((a.den * a.den : Nat) : Int)
  simp [Int.sub_self]

theorem add_sub_cancel (a b : Q) : (a + b) - b ≈ a := by
  show ((a.num * b.den + b.num * a.den) * b.den - b.num * ((a.den * b.den : Nat) : Int)) * a.den =
       a.num * (((a.den * b.den) * b.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : b.num * (a.den : Int) * (b.den : Int) = b.num * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [h1, Int.add_sub_cancel]; ac_rfl

theorem sub_add_cancel (a b : Q) : (a - b) + b ≈ a := by
  show ((a.num * b.den - b.num * a.den) * b.den + b.num * ((a.den * b.den : Nat) : Int)) * a.den =
       a.num * (((a.den * b.den) * b.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.sub_mul]
  have h1 : b.num * (a.den : Int) * (b.den : Int) = b.num * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [h1, Int.sub_add_cancel]; ac_rfl

theorem sub_zero (a : Q) : a - 0 ≈ a := by
  show (a.num * 1 - 0 * a.den) * a.den = a.num * ((a.den * 1 : Nat) : Int)
  simp

theorem neg_mul (a b : Q) : (-a) * b ≈ -(a * b) := by
  show ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem mul_neg (a b : Q) : a * (-b) ≈ -(a * b) := by
  show (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

-- Order + arithmetic compatibility

theorem sub_nonneg_iff (a b : Q) : (0 : Q) ≤ a - b ↔ b ≤ a := by
  rw [nonneg_iff]
  change 0 ≤ a.num * (b.den : Int) - b.num * (a.den : Int) ↔
         b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  constructor <;> intro h <;> omega

theorem sub_pos_iff (a b : Q) : (0 : Q) < a - b ↔ b < a := by
  rw [pos_iff]
  change 0 < a.num * (b.den : Int) - b.num * (a.den : Int) ↔
         b.num * (a.den : Int) < a.num * (b.den : Int)
  constructor <;> intro h <;> omega

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  show (a.num * c.den + c.num * a.den) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * d.den + d.num * b.den) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have p1 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (den_nonneg_int c) (den_nonneg_int d))
  have p2 := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (den_nonneg_int a) (den_nonneg_int b))
  have e1 : a.num * ↑c.den * (↑b.den * ↑d.den) = a.num * ↑b.den * (↑c.den * ↑d.den) := by ac_rfl
  have e2 : b.num * ↑d.den * (↑a.den * ↑c.den) = b.num * ↑a.den * (↑c.den * ↑d.den) := by ac_rfl
  have e3 : c.num * ↑a.den * (↑b.den * ↑d.den) = c.num * ↑d.den * (↑a.den * ↑b.den) := by ac_rfl
  have e4 : d.num * ↑b.den * (↑a.den * ↑c.den) = d.num * ↑c.den * (↑a.den * ↑b.den) := by ac_rfl
  rw [e1, e2, e3, e4]
  exact Int.add_le_add p1 p2

theorem add_le_add_left {a b : Q} (c : Q) (h : a ≤ b) : c + a ≤ c + b :=
  add_le_add (le_refl c) h

theorem add_le_add_right {a b : Q} (c : Q) (h : a ≤ b) : a + c ≤ b + c :=
  add_le_add h (le_refl c)

theorem sub_le_sub {a b c d : Q} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  show (a.num * c.den - c.num * a.den) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * d.den - d.num * b.den) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.sub_mul]
  have p1 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (den_nonneg_int c) (den_nonneg_int d))
  have p2 := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (den_nonneg_int a) (den_nonneg_int b))
  have e1 : a.num * ↑c.den * (↑b.den * ↑d.den) = a.num * ↑b.den * (↑c.den * ↑d.den) := by ac_rfl
  have e2 : b.num * ↑d.den * (↑a.den * ↑c.den) = b.num * ↑a.den * (↑c.den * ↑d.den) := by ac_rfl
  have e3 : c.num * ↑a.den * (↑b.den * ↑d.den) = c.num * ↑d.den * (↑a.den * ↑b.den) := by ac_rfl
  have e4 : d.num * ↑b.den * (↑a.den * ↑c.den) = d.num * ↑c.den * (↑a.den * ↑b.den) := by ac_rfl
  rw [e1, e2, e3, e4]; omega

theorem mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  rw [nonneg_iff] at *
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b := by
  rw [pos_iff] at *
  exact Int.mul_pos ha hb

theorem pow_nonneg {a : Q} (ha : (0 : Q) ≤ a) (k : Nat) : (0 : Q) ≤ a ^ k := by
  induction k with
  | zero => exact (nonneg_iff 1).mpr (by decide)
  | succ k ih => exact mul_nonneg ha ih

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hc : (0 : Q) ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  rw [nonneg_iff] at hc
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have h := Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hc (den_nonneg_int c))
  have e1 : c.num * a.num * (↑c.den * ↑b.den) = (c.num * ↑c.den) * (a.num * ↑b.den) := by ac_rfl
  have e2 : c.num * b.num * (↑c.den * ↑a.den) = (c.num * ↑c.den) * (b.num * ↑a.den) := by ac_rfl
  rw [e1, e2]; exact h

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hc : (0 : Q) ≤ c) (hab : a ≤ b) : a * c ≤ b * c :=
  le_congr (mul_comm c a) (mul_comm c b) (mul_le_mul_of_nonneg_left hc hab)

theorem mul_le_mul_of_nonpos_left {a b c : Q} (hc : c ≤ (0 : Q)) (hab : a ≤ b) : c * b ≤ c * a := by
  rw [nonpos_iff] at hc
  have hnc : (0 : Q) ≤ -c := by rw [nonneg_iff]; change 0 ≤ -c.num; omega
  have h1 : (-c) * a ≤ (-c) * b := mul_le_mul_of_nonneg_left hnc hab
  have h2 : -(c * a) ≤ -(c * b) := le_congr (neg_mul c a) (neg_mul c b) h1
  change (-(c * a).num) * ((c * b).den : Int) ≤ (-(c * b).num) * ((c * a).den : Int) at h2
  rw [Int.neg_mul, Int.neg_mul] at h2
  change (c * b).num * ((c * a).den : Int) ≤ (c * a).num * ((c * b).den : Int)
  omega

theorem le_of_mul_pos_left {a b c : Q} (hc : (0 : Q) < c) (h : c * a ≤ c * b) : a ≤ b := by
  rw [pos_iff] at hc
  show a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  apply int_le_of_mul_pos (Int.mul_pos hc (den_pos_int c))
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
         (c.num * b.num) * ((c.den * a.den : Nat) : Int) at h
  simp only [Int.natCast_mul] at h
  have e1 : a.num * ↑b.den * (c.num * ↑c.den) = c.num * a.num * (↑c.den * ↑b.den) := by ac_rfl
  have e2 : b.num * ↑a.den * (c.num * ↑c.den) = c.num * b.num * (↑c.den * ↑a.den) := by ac_rfl
  rw [e1, e2]; exact h

theorem sq_nonneg (a : Q) : (0 : Q) ≤ a * a := by
  rw [nonneg_iff]
  change 0 ≤ a.num * a.num
  by_cases h : 0 ≤ a.num
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a.num := by omega
    have hsq := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hsq
    exact hsq

theorem min_le_left (a b : Q) : Q.min a b ≤ a := by
  unfold Q.min
  split
  · exact le_refl a
  · rename_i h; exact le_of_lt (not_le_iff_lt.mp h)

theorem min_le_right (a b : Q) : Q.min a b ≤ b := by
  unfold Q.min
  split
  · assumption
  · exact le_refl b

theorem le_min {a b c : Q} (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ Q.min a b := by
  unfold Q.min
  split
  · exact h1
  · exact h2

theorem divPos_mul_cancel (a b : Q) (hb : 0 < b.num) : (divPos a b hb) * b ≈ a := by
  show (a.num * (b.den : Int) * b.num) * (a.den : Int) =
       a.num * ((a.den * b.num.toNat * b.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have htn : ((b.num.toNat : Nat) : Int) = b.num := by omega
  rw [htn]; ac_rfl

theorem mul_divPos_cancel (a b : Q) (hb : 0 < b.num) : b * (divPos a b hb) ≈ a :=
  eq_trans (mul_comm b _) (divPos_mul_cancel a b hb)

theorem divNat_mul_cancel (a : Q) (d : Nat) (hd : 0 < d) : (divNat a d hd) * ofNat d ≈ a := by
  show (a.num * (d : Int)) * (a.den : Int) = a.num * (((a.den * d) * 1 : Nat) : Int)
  simp only [Int.natCast_mul, Nat.mul_one]; ac_rfl

theorem ofNat_mul_divNat_cancel (a : Q) (d : Nat) (hd : 0 < d) : ofNat d * (divNat a d hd) ≈ a :=
  eq_trans (mul_comm _ _) (divNat_mul_cancel a d hd)

theorem divNat_eq_mul_inv (a : Q) (d : Nat) (hd : 0 < d) : divNat a d hd ≈ a * mk' 1 d hd := by
  show a.num * ((a.den * d : Nat) : Int) = (a.num * 1) * ((a.den * d : Nat) : Int)
  simp

theorem divNat_add (a b : Q) (d : Nat) (hd : 0 < d) :
    divNat (a + b) d hd ≈ divNat a d hd + divNat b d hd := by
  have h1 := divNat_eq_mul_inv (a + b) d hd
  have h2 := mul_congr (eq_refl (a + b)) (eq_refl (mk' 1 d hd))
  have h3 := add_mul a b (mk' 1 d hd)
  have h4 := add_congr (eq_symm (divNat_eq_mul_inv a d hd)) (eq_symm (divNat_eq_mul_inv b d hd))
  exact eq_trans h1 (eq_trans h3 h4)

theorem divNat_le_divNat {a b : Q} (d : Nat) (hd : 0 < d) (h : a ≤ b) :
    divNat a d hd ≤ divNat b d hd := by
  have hi : (0 : Q) ≤ mk' 1 d hd := (nonneg_iff _).mpr (by change (0 : Int) ≤ 1; omega)
  exact le_congr (eq_symm (divNat_eq_mul_inv a d hd)) (eq_symm (divNat_eq_mul_inv b d hd))
    (mul_le_mul_of_nonneg_right hi h)

theorem ofNat_add (m n : Nat) : ofNat (m + n) ≈ ofNat m + ofNat n := by
  show ((m + n : Nat) : Int) * 1 = ((m : Int) * 1 + (n : Int) * 1) * 1
  simp [Int.natCast_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) ≈ ofNat m * ofNat n := by
  show ((m * n : Nat) : Int) * 1 = ((m : Int) * (n : Int)) * 1
  simp [Int.natCast_mul]

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  show (m : Int) * 1 ≤ (n : Int) * 1; omega

theorem ofNat_nonneg (m : Nat) : (0 : Q) ≤ ofNat m := by
  rw [nonneg_iff]; change (0 : Int) ≤ (m : Int); omega

theorem ofNat_pos {m : Nat} (hm : 0 < m) : (0 : Q) < ofNat m := by
  rw [pos_iff]; change (0 : Int) < (m : Int); omega

theorem ofInt_add (a b : Int) : ofInt (a + b) ≈ ofInt a + ofInt b := by
  show (a + b) * 1 = (a * 1 + b * 1) * 1; omega

theorem ofInt_sub (a b : Int) : ofInt (a - b) ≈ ofInt a - ofInt b := by
  show (a - b) * 1 = (a * 1 - b * 1) * 1; omega

theorem ofInt_mul (a b : Int) : ofInt (a * b) ≈ ofInt a * ofInt b := by
  show (a * b) * 1 = (a * b) * 1; rfl

theorem ofInt_le_ofInt {a b : Int} (h : a ≤ b) : ofInt a ≤ ofInt b := by
  show a * 1 ≤ b * 1; omega

theorem mk'_eq_ofNat_div (n d : Nat) (hd : 0 < d) :
    mk' (n : Int) d hd ≈ divNat (ofNat n) d hd := by
  show (n : Int) * ((1 * d : Nat) : Int) = (n : Int) * (d : Int)
  simp

theorem mk'_le_mk'_of_den_le {n d1 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2) (h : d1 ≤ d2) :
    mk' (n : Int) d2 hd2 ≤ mk' (n : Int) d1 hd1 := by
  show (n : Int) * (d1 : Int) ≤ (n : Int) * (d2 : Int)
  exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

theorem add_le_of_le_sub {a b c : Q} (h : a ≤ b - c) : a + c ≤ b :=
  le_congr (eq_refl (a + c)) (sub_add_cancel b c) (add_le_add_right c h)

theorem le_sub_of_add_le {a b c : Q} (h : a + c ≤ b) : a ≤ b - c :=
  le_congr (add_sub_cancel a c) (eq_refl (b - c)) (sub_le_sub h (le_refl c))

theorem sub_le_iff_le_add {a b c : Q} : a - b ≤ c ↔ a ≤ c + b :=
  ⟨fun h => le_congr (sub_add_cancel a b) (eq_refl (c + b)) (add_le_add_right b h),
   fun h => le_congr (eq_refl (a - b)) (add_sub_cancel c b) (sub_le_sub h (le_refl b))⟩

theorem le_add_iff_sub_le {a b c : Q} : a ≤ b + c ↔ a - c ≤ b :=
  sub_le_iff_le_add.symm

end Q

/-! ## Finite Rational Sums `sumQ` -/

/-- Exact rational sum of `f` over a finite list `xs`. -/
def sumQ {α : Type} (xs : List α) (f : α → Q) : Q :=
  xs.foldr (fun x acc => f x + acc) 0

theorem sumQ_nil {α : Type} (f : α → Q) : sumQ ([] : List α) f = 0 := rfl

theorem sumQ_cons {α : Type} (x : α) (xs : List α) (f : α → Q) :
    sumQ (x :: xs) f = f x + sumQ xs f := rfl

theorem sumQ_append {α : Type} (xs ys : List α) (f : α → Q) :
    sumQ (xs ++ ys) f ≈ sumQ xs f + sumQ ys f := by
  induction xs with
  | nil => exact Q.eq_symm (Q.zero_add _)
  | cons x xs ih =>
    simp only [List.cons_append, sumQ_cons]
    exact Q.eq_trans (Q.add_congr (Q.eq_refl _) ih) (Q.eq_symm (Q.add_assoc _ _ _))

theorem sumQ_congr {α : Type} {xs : List α} {f g : α → Q}
    (h : ∀ x, x ∈ xs → f x ≈ g x) : sumQ xs f ≈ sumQ xs g := by
  induction xs with
  | nil => exact Q.eq_refl 0
  | cons x xs ih =>
    simp only [sumQ_cons]
    exact Q.add_congr (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumQ_le_sumQ {α : Type} {xs : List α} {f g : α → Q}
    (h : ∀ x, x ∈ xs → f x ≤ g x) : sumQ xs f ≤ sumQ xs g := by
  induction xs with
  | nil => exact Q.le_refl 0
  | cons x xs ih =>
    simp only [sumQ_cons]
    exact Q.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumQ_nonneg {α : Type} {xs : List α} {f : α → Q}
    (h : ∀ x, x ∈ xs → (0 : Q) ≤ f x) : (0 : Q) ≤ sumQ xs f := by
  induction xs with
  | nil => exact Q.le_refl 0
  | cons x xs ih =>
    simp only [sumQ_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    exact Q.le_congr (Q.add_zero 0) (Q.eq_refl _) (Q.add_le_add h1 h2)

theorem sumQ_add {α : Type} (xs : List α) (f g : α → Q) :
    sumQ xs (fun x => f x + g x) ≈ sumQ xs f + sumQ xs g := by
  induction xs with
  | nil => exact Q.eq_symm (Q.add_zero 0)
  | cons x xs ih =>
    simp only [sumQ_cons]
    have h1 := Q.add_congr (Q.eq_refl (f x + g x)) ih
    have h2 : (f x + g x) + (sumQ xs f + sumQ xs g) ≈
              (f x + sumQ xs f) + (g x + sumQ xs g) := by
      have s1 := Q.add_assoc (f x) (g x) (sumQ xs f + sumQ xs g)
      have s2 := Q.add_congr (Q.eq_refl (f x)) (Q.eq_symm (Q.add_assoc (g x) (sumQ xs f) (sumQ xs g)))
      have s3 := Q.add_congr (Q.eq_refl (f x)) (Q.add_congr (Q.add_comm (g x) (sumQ xs f)) (Q.eq_refl (sumQ xs g)))
      have s4 := Q.add_congr (Q.eq_refl (f x)) (Q.add_assoc (sumQ xs f) (g x) (sumQ xs g))
      have s5 := Q.eq_symm (Q.add_assoc (f x) (sumQ xs f) (g x + sumQ xs g))
      exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (Q.eq_trans s4 s5)))
    exact Q.eq_trans h1 h2

theorem sumQ_sub {α : Type} (xs : List α) (f g : α → Q) :
    sumQ xs (fun x => f x - g x) ≈ sumQ xs f - sumQ xs g := by
  have h1 : sumQ xs (fun x => f x - g x) + sumQ xs g ≈ sumQ xs f := by
    have ha := Q.eq_symm (sumQ_add xs (fun x => f x - g x) g)
    have hc := sumQ_congr (xs := xs) (f := fun x => (f x - g x) + g x) (g := f)
      (fun x _ => Q.sub_add_cancel (f x) (g x))
    exact Q.eq_trans ha hc
  exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (sumQ xs g)))
    (Q.sub_congr h1 (Q.eq_refl _))

theorem sumQ_mul_left {α : Type} (xs : List α) (c : Q) (f : α → Q) :
    sumQ xs (fun x => c * f x) ≈ c * sumQ xs f := by
  induction xs with
  | nil => exact Q.eq_symm (Q.mul_zero c)
  | cons x xs ih =>
    simp only [sumQ_cons]
    exact Q.eq_trans (Q.add_congr (Q.eq_refl _) ih) (Q.eq_symm (Q.mul_add c _ _))

theorem sumQ_mul_right {α : Type} (xs : List α) (f : α → Q) (c : Q) :
    sumQ xs (fun x => f x * c) ≈ sumQ xs f * c := by
  have h1 := sumQ_congr (xs := xs) (f := fun x => f x * c) (g := fun x => c * f x)
    (fun x _ => Q.mul_comm (f x) c)
  exact Q.eq_trans h1 (Q.eq_trans (sumQ_mul_left xs c f) (Q.mul_comm c _))

theorem sumQ_const {α : Type} (xs : List α) (c : Q) :
    sumQ xs (fun _ => c) ≈ Q.ofNat xs.length * c := by
  induction xs with
  | nil => exact Q.eq_symm (Q.zero_mul c)
  | cons x xs ih =>
    simp only [sumQ_cons, List.length_cons]
    have h1 := Q.add_congr (Q.eq_symm (Q.one_mul c)) ih
    have h2 := Q.eq_symm (Q.add_mul (1 : Q) (Q.ofNat xs.length) c)
    have h3 : (1 : Q) + Q.ofNat xs.length ≈ Q.ofNat (xs.length + 1) := by
      exact Q.eq_trans (Q.add_comm 1 _) (Q.eq_symm (Q.ofNat_add xs.length 1))
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.mul_congr h3 (Q.eq_refl c)))

theorem sumQ_zero {α : Type} (xs : List α) : sumQ xs (fun _ => (0 : Q)) ≈ 0 :=
  Q.eq_trans (sumQ_const xs 0) (Q.mul_zero _)

theorem sumQ_map {α β : Type} (xs : List α) (g : α → β) (f : β → Q) :
    sumQ (xs.map g) f = sumQ xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumQ_cons, ih]

theorem sumQ_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Q) :
    sumQ (xs.flatMap g) f ≈ sumQ xs (fun x => sumQ (g x) f) := by
  induction xs with
  | nil => exact Q.eq_refl 0
  | cons x xs ih =>
    simp only [List.flatMap_cons, sumQ_cons]
    exact Q.eq_trans (sumQ_append (g x) (xs.flatMap g) f)
      (Q.add_congr (Q.eq_refl _) ih)

theorem sumQ_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Q) :
    sumQ xs (fun x => sumQ ys (fun y => f x y)) ≈
    sumQ ys (fun y => sumQ xs (fun x => f x y)) := by
  induction xs with
  | nil => exact Q.eq_symm (sumQ_zero ys)
  | cons x xs ih =>
    simp only [sumQ_cons]
    exact Q.eq_trans (Q.add_congr (Q.eq_refl _) ih)
      (Q.eq_symm (sumQ_add ys (fun y => f x y) (fun y => sumQ xs (fun x' => f x' y))))

theorem sumQ_filter_add {α : Type} (xs : List α) (p : α → Bool) (f : α → Q) :
    sumQ (xs.filter p) f + sumQ (xs.filter (fun x => !p x)) f ≈ sumQ xs f := by
  induction xs with
  | nil => exact Q.add_zero 0
  | cons x xs ih =>
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false, sumQ_cons]
      have h1 := Q.eq_symm (Q.add_assoc (sumQ (xs.filter p) f) (f x) (sumQ (xs.filter (fun y => !p y)) f))
      have h2 := Q.add_congr (Q.add_comm (sumQ (xs.filter p) f) (f x))
        (Q.eq_refl (sumQ (xs.filter (fun y => !p y)) f))
      have h3 := Q.add_assoc (f x) (sumQ (xs.filter p) f) (sumQ (xs.filter (fun y => !p y)) f)
      exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans h3 (Q.add_congr (Q.eq_refl _) ih)))
    · simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true, sumQ_cons]
      exact Q.eq_trans (Q.add_assoc (f x) _ _) (Q.add_congr (Q.eq_refl _) ih)

theorem sumQ_filter_eq_if {α : Type} (xs : List α) (p : α → Bool) (f : α → Q) :
    sumQ (xs.filter p) f ≈ sumQ xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => exact Q.eq_refl 0
  | cons x xs ih =>
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, sumQ_cons]
      exact Q.eq_trans ih (Q.eq_symm (Q.zero_add _))
    · simp only [List.filter_cons, hpx, ↓reduceIte, sumQ_cons]
      exact Q.add_congr (Q.eq_refl _) ih

theorem sumQ_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Q) :
    sumQ xs f ≈ sumQ ys f := by
  induction h with
  | nil => exact Q.eq_refl 0
  | cons x _ ih =>
    simp only [sumQ_cons]
    exact Q.add_congr (Q.eq_refl _) ih
  | swap x y l =>
    simp only [sumQ_cons]
    exact Q.eq_trans (Q.eq_symm (Q.add_assoc (f y) (f x) (sumQ l f)))
      (Q.eq_trans (Q.add_congr (Q.add_comm (f y) (f x)) (Q.eq_refl _))
        (Q.add_assoc (f x) (f y) (sumQ l f)))
  | trans _ _ ih1 ih2 => exact Q.eq_trans ih1 ih2

/-! ## Choice-Free Finite List Helpers -/

theorem filter_eq_nil_of_false {α : Type} {xs : List α} {p : α → Bool}
    (h : ∀ x, x ∈ xs → p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, h x (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem filter_eq_nil_iff' {α : Type} {xs : List α} {p : α → Bool} :
    xs.filter p = [] ↔ ∀ x, x ∈ xs → ¬(p x = true) := by
  constructor
  · intro h x hx hp
    have hm : x ∈ xs.filter p := List.mem_filter.mpr ⟨hx, hp⟩
    rw [h] at hm; exact List.not_mem_nil hm
  · intro h
    apply filter_eq_nil_of_false
    intro x hx
    cases hpx : p x with
    | false => rfl
    | true => exact absurd hpx (h x hx)

theorem mem_erase_of_ne' {α : Type} [DecidableEq α] {a b : α} {xs : List α} (hne : a ≠ b) :
    a ∈ xs.erase b ↔ a ∈ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hxb : x = b
    · subst hxb
      simp only [List.erase_cons_head, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun h1 => absurd h1 hne) id⟩
    · have hbeq : (x == b) = false := beq_false_of_ne hxb
      rw [List.erase_cons_tail (by rw [hbeq]; decide)]
      simp only [List.mem_cons, ih]

theorem length_erase_of_mem' {α : Type} [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    (xs.erase a).length = xs.length - 1 := by
  induction xs with
  | nil => exact absurd h List.not_mem_nil
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head]
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      rw [List.erase_cons_tail (by rw [hbeq]; decide)]
      have hxs : a ∈ xs := (List.mem_cons.mp h).elim (fun h1 => absurd h1.symm hxa) id
      have hpos : 0 < xs.length := List.length_pos_of_mem hxs
      have hih := ih hxs
      simp only [List.length_cons] at hih ⊢
      omega

theorem perm_cons_erase' {α : Type} [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    xs.Perm (a :: xs.erase a) := by
  induction xs with
  | nil => exact absurd h List.not_mem_nil
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; rw [List.erase_cons_head]
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      rw [List.erase_cons_tail (by rw [hbeq]; decide)]
      have hxs : a ∈ xs := (List.mem_cons.mp h).elim (fun h1 => absurd h1.symm hxa) id
      exact (List.Perm.cons x (ih hxs)).trans (List.Perm.swap a x (xs.erase a))

theorem nodup_not_mem_erase' {α : Type} [DecidableEq α] {a : α} {xs : List α} (hnd : xs.Nodup) :
    a ∉ xs.erase a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hxs⟩
    by_cases hxa : x = a
    · subst hxa; rw [List.erase_cons_head]; exact hnot
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      rw [List.erase_cons_tail (by rw [hbeq]; decide)]
      intro hm
      rcases List.mem_cons.mp hm with heq | hm2
      · exact hxa heq.symm
      · exact ih hxs hm2

theorem perm_of_nodup_mem_iff {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons y _ => exact absurd ((h y).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | cons x xs ih =>
    rcases List.nodup_cons.mp hx with ⟨hxnot, hxs⟩
    have hxys : x ∈ ys := (h x).mp (List.mem_cons_self ..)
    have hperm_y : ys.Perm (x :: ys.erase x) := perm_cons_erase' hxys
    have hy' : (ys.erase x).Nodup := hy.erase x
    have hmem' : ∀ a, a ∈ xs ↔ a ∈ ys.erase x := by
      intro a
      by_cases hax : a = x
      · subst hax
        exact ⟨fun ha => absurd ha hxnot, fun ha => absurd ha (nodup_not_mem_erase' hy)⟩
      · rw [mem_erase_of_ne' hax]
        constructor
        · intro ha; exact (h a).mp (List.mem_cons_of_mem x ha)
        · intro ha
          rcases List.mem_cons.mp ((h a).mpr ha) with heq | hxs_a
          · exact absurd heq hax
          · exact hxs_a
    exact (List.Perm.cons x (ih hxs hy' hmem')).trans hperm_y.symm

theorem perm_ext_iff_of_nodup' {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) : xs.Perm ys ↔ ∀ a, a ∈ xs ↔ a ∈ ys :=
  ⟨fun h _ => h.mem_iff, perm_of_nodup_mem_iff hx hy⟩

theorem nodup_range' (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb heq; subst heq
    have hlt := List.mem_range.mp ha
    have heq2 := List.mem_singleton.mp hb
    omega

theorem sumQ_bij {α β : Type} [DecidableEq β] {xs : List α} {ys : List β}
    (hxd : xs.Nodup) (hyd : ys.Nodup)
    (e : α → β) (inv : β → α)
    (hmem : ∀ x, x ∈ xs → e x ∈ ys)
    (hinv_mem : ∀ y, y ∈ ys → inv y ∈ xs)
    (hleft : ∀ x, x ∈ xs → inv (e x) = x)
    (hright : ∀ y, y ∈ ys → e (inv y) = y)
    (f : α → Q) (g : β → Q)
    (hfg : ∀ x, x ∈ xs → f x ≈ g (e x)) :
    sumQ xs f ≈ sumQ ys g := by
  have hnodup_map : (xs.map e).Nodup := by
    clear hmem hinv_mem hright hfg hyd
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      rcases List.nodup_cons.mp hxd with ⟨hxnot, hxs⟩
      refine List.nodup_cons.mpr ⟨?_, ih hxs (fun z hz => hleft z (List.mem_cons_of_mem x hz))⟩
      intro hmem_map
      rcases List.mem_map.mp hmem_map with ⟨z, hz, heq⟩
      have hinv := congrArg inv heq
      rw [hleft z (List.mem_cons_of_mem x hz), hleft x (List.mem_cons_self ..)] at hinv
      exact hxnot (hinv ▸ hz)
  have hperm : (xs.map e).Perm ys := by
    apply perm_of_nodup_mem_iff hnodup_map hyd
    intro y
    constructor
    · intro hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hmem x hx
    · intro hy
      exact List.mem_map.mpr ⟨inv y, hinv_mem y hy, hright y hy⟩
  have h1 : sumQ xs f ≈ sumQ (xs.map e) g := by
    rw [sumQ_map]
    exact sumQ_congr hfg
  exact Q.eq_trans h1 (sumQ_perm hperm g)

/-- Every nonempty list has an element with `f x ≤ (sumQ xs f) / |xs|`. -/
theorem exists_mem_le_avg {α : Type} (xs : List α) (hne : xs ≠ []) (f : α → Q) :
    ∃ x, x ∈ xs ∧ Q.ofNat xs.length * f x ≤ sumQ xs f := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, List.mem_cons_self .., ?_⟩
      simp only [List.length_cons, List.length_nil, sumQ_cons, sumQ_nil]
      exact Q.le_of_eq (Q.eq_trans (Q.one_mul (f x)) (Q.eq_symm (Q.add_zero (f x))))
    | cons y ys =>
      have hne' : y :: ys ≠ [] := by intro hc; cases hc
      rcases ih hne' with ⟨z, hz, hle⟩
      rcases Q.le_total (f x) (f z) with hxz | hzx
      · refine ⟨x, List.mem_cons_self .., ?_⟩
        simp only [List.length_cons, sumQ_cons]
        have hm := Q.mul_le_mul_of_nonneg_left (Q.ofNat_nonneg (y :: ys).length) hxz
        have hsum := Q.add_le_add (Q.le_refl (f x)) (Q.le_trans hm hle)
        have hlhs : Q.ofNat ((y :: ys).length + 1) * f x ≈ f x + Q.ofNat (y :: ys).length * f x :=
          Q.eq_trans (Q.mul_congr (Q.eq_trans (Q.ofNat_add _ 1) (Q.add_comm _ 1)) (Q.eq_refl _))
            (Q.eq_trans (Q.add_mul 1 _ _) (Q.add_congr (Q.one_mul _) (Q.eq_refl _)))
        exact Q.le_congr (Q.eq_symm hlhs) (Q.eq_refl _) hsum
      · refine ⟨z, List.mem_cons_of_mem x hz, ?_⟩
        simp only [List.length_cons, sumQ_cons]
        have hsum := Q.add_le_add hzx hle
        have hlhs : Q.ofNat ((y :: ys).length + 1) * f z ≈ f z + Q.ofNat (y :: ys).length * f z :=
          Q.eq_trans (Q.mul_congr (Q.eq_trans (Q.ofNat_add _ 1) (Q.add_comm _ 1)) (Q.eq_refl _))
            (Q.eq_trans (Q.add_mul 1 _ _) (Q.add_congr (Q.one_mul _) (Q.eq_refl _)))
        exact Q.le_congr (Q.eq_symm hlhs) (Q.eq_refl _) hsum

/-- Discrete Cauchy-Schwarz / Jensen inequality for `t ↦ t(1 - t)`:
    `m * ∑_{x ∈ xs} h(x)(1 - h(x)) ≤ (∑ h(x)) * (m - ∑ h(x))`, where `m = xs.length`. -/
theorem cauchy_schwarz_variance {α : Type} (xs : List α) (h : α → Q) :
    let m := Q.ofNat xs.length
    let S := sumQ xs h
    m * sumQ xs (fun x => h x * (1 - h x)) ≤ S * (m - S) := by
  intro m S
  -- Prove m * ∑ (h x)^2 ≥ S^2 via ∑_x (m * h x - S)^2 ≥ 0
  have hsq : (0 : Q) ≤ sumQ xs (fun x => (m * h x - S) * (m * h x - S)) :=
    sumQ_nonneg (fun x _ => Q.sq_nonneg _)
  -- Expand (m * h x - S)^2 = m * m * (h x * h x) - (2 * m * S) * h x + S * S
  have hexp : ∀ x, (m * h x - S) * (m * h x - S) ≈
      (m * m) * (h x * h x) - ((2 : Q) * m * S) * h x + S * S := by
    intro x
    let u := m * h x
    have h1 : (u - S) * (u - S) ≈ (u * u - u * S) - (S * u - S * S) := by
      have s1 := Q.sub_mul u S (u - S)
      have s2 := Q.mul_sub u u S
      have s3 := Q.mul_sub S u S
      exact Q.eq_trans s1 (Q.sub_congr s2 s3)
    have h2 : (u * u - u * S) - (S * u - S * S) ≈ u * u - (2 : Q) * (u * S) + S * S := by
      have hsub : ∀ p q r : Q, (p - q) - (q - r) ≈ (p - (2 : Q) * q) + r := by
        intro p q r
        show (((p.num * q.den - q.num * p.den) * ((q.den * r.den : Nat) : Int) -
               (q.num * r.den - r.num * q.den) * ((p.den * q.den : Nat) : Int)) *
               (((p.den * (1 * q.den)) * r.den : Nat) : Int)) =
             (((p.num * ((1 * q.den : Nat) : Int) - (2 * q.num) * p.den) * r.den +
               r.num * ((p.den * (1 * q.den) : Nat) : Int)) *
               (((p.den * q.den) * (q.den * r.den) : Nat) : Int))
        simp only [Nat.one_mul, Int.natCast_mul, Int.sub_mul, Int.add_mul]
        have t1 : p.num * ↑q.den * (↑q.den * ↑r.den) * (↑p.den * ↑q.den * ↑r.den) =
                  p.num * ↑q.den * ↑r.den * (↑p.den * ↑q.den * (↑q.den * ↑r.den)) := by ac_rfl
        have t2 : q.num * ↑p.den * (↑q.den * ↑r.den) * (↑p.den * ↑q.den * ↑r.den) =
                  q.num * ↑p.den * ↑r.den * (↑p.den * ↑q.den * (↑q.den * ↑r.den)) := by ac_rfl
        have t3 : q.num * ↑r.den * (↑p.den * ↑q.den) * (↑p.den * ↑q.den * ↑r.den) =
                  q.num * ↑p.den * ↑r.den * (↑p.den * ↑q.den * (↑q.den * ↑r.den)) := by ac_rfl
        have t4 : r.num * ↑q.den * (↑p.den * ↑q.den) * (↑p.den * ↑q.den * ↑r.den) =
                  r.num * (↑p.den * ↑q.den) * (↑p.den * ↑q.den * (↑q.den * ↑r.den)) := by ac_rfl
        have t5 : 2 * q.num * ↑p.den * ↑r.den * (↑p.den * ↑q.den * (↑q.den * ↑r.den)) =
                  2 * (q.num * ↑p.den * ↑r.den * (↑p.den * ↑q.den * (↑q.den * ↑r.den))) := by ac_rfl
        rw [t1, t2, t3, t4, t5]; omega
      have hsu : S * u ≈ u * S := Q.mul_comm S u
      exact Q.eq_trans (Q.sub_congr (Q.eq_refl _) (Q.sub_congr hsu (Q.eq_refl _)))
        (hsub (u * u) (u * S) (S * S))
    have h3 : u * u ≈ (m * m) * (h x * h x) := by
      have a1 := Q.mul_assoc m (h x) (m * h x)
      have a2 := Q.mul_congr (Q.eq_refl m) (Q.eq_symm (Q.mul_assoc (h x) m (h x)))
      have a3 := Q.mul_congr (Q.eq_refl m) (Q.mul_congr (Q.mul_comm (h x) m) (Q.eq_refl (h x)))
      have a4 := Q.mul_congr (Q.eq_refl m) (Q.mul_assoc m (h x) (h x))
      have a5 := Q.eq_symm (Q.mul_assoc m m (h x * h x))
      exact Q.eq_trans a1 (Q.eq_trans a2 (Q.eq_trans a3 (Q.eq_trans a4 a5)))
    have h4 : (2 : Q) * (u * S) ≈ ((2 : Q) * m * S) * h x := by
      have b1 := Q.mul_congr (Q.eq_refl (2 : Q)) (Q.mul_assoc m (h x) S)
      have b2 := Q.mul_congr (Q.eq_refl (2 : Q)) (Q.mul_congr (Q.eq_refl m) (Q.mul_comm (h x) S))
      have b3 := Q.mul_congr (Q.eq_refl (2 : Q)) (Q.eq_symm (Q.mul_assoc m S (h x)))
      have b4 := Q.eq_symm (Q.mul_assoc (2 : Q) (m * S) (h x))
      have b5 := Q.mul_congr (Q.eq_symm (Q.mul_assoc (2 : Q) m S)) (Q.eq_refl (h x))
      exact Q.eq_trans b1 (Q.eq_trans b2 (Q.eq_trans b3 (Q.eq_trans b4 b5)))
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.add_congr (Q.sub_congr h3 h4) (Q.eq_refl (S * S))))
  -- Sum hexp over xs:
  have hsum_eq : sumQ xs (fun x => (m * h x - S) * (m * h x - S)) ≈
      m * (m * sumQ xs (fun x => h x * h x) - S * S) := by
    have s1 := sumQ_congr (xs := xs) (fun x _ => hexp x)
    have s2 := sumQ_add xs (fun x => (m * m) * (h x * h x) - ((2 : Q) * m * S) * h x) (fun _ => S * S)
    have s3 := sumQ_sub xs (fun x => (m * m) * (h x * h x)) (fun x => ((2 : Q) * m * S) * h x)
    have s4 := sumQ_mul_left xs (m * m) (fun x => h x * h x)
    have s5 := sumQ_mul_left xs ((2 : Q) * m * S) h
    have s6 := sumQ_const xs (S * S)
    have s7 : (m * m) * sumQ xs (fun x => h x * h x) - ((2 : Q) * m * S) * S + m * (S * S) ≈
              m * (m * sumQ xs (fun x => h x * h x) - S * S) := by
      let Q2 := sumQ xs (fun x => h x * h x)
      have ha : (m * m) * Q2 ≈ m * (m * Q2) := Q.mul_assoc m m Q2
      have hb : ((2 : Q) * m * S) * S ≈ (2 : Q) * (m * (S * S)) :=
        Q.eq_trans (Q.mul_assoc ((2 : Q) * m) S S)
          (Q.eq_trans (Q.mul_assoc (2 : Q) m (S * S)) (Q.eq_refl _))
      have hc : ∀ p q : Q, (p - (2 : Q) * q) + q ≈ p - q := by
        intro p q
        show ((p.num * ((1 * q.den : Nat) : Int) - (2 * q.num) * p.den) * q.den +
              q.num * ((p.den * (1 * q.den) : Nat) : Int)) * ((p.den * q.den : Nat) : Int) =
             (p.num * q.den - q.num * p.den) * (((p.den * (1 * q.den)) * q.den : Nat) : Int)
        simp only [Nat.one_mul, Int.natCast_mul, Int.sub_mul, Int.add_mul]
        have t1 : p.num * ↑q.den * ↑q.den * (↑p.den * ↑q.den) =
                  p.num * ↑q.den * (↑p.den * ↑q.den * ↑q.den) := by ac_rfl
        have t2 : 2 * q.num * ↑p.den * ↑q.den * (↑p.den * ↑q.den) =
                  2 * (q.num * ↑p.den * (↑p.den * ↑q.den * ↑q.den)) := by ac_rfl
        have t3 : q.num * (↑p.den * ↑q.den) * (↑p.den * ↑q.den) =
                  q.num * ↑p.den * (↑p.den * ↑q.den * ↑q.den) := by ac_rfl
        rw [t1, t2, t3]; omega
      exact Q.eq_trans (Q.add_congr (Q.sub_congr ha hb) (Q.eq_refl (m * (S * S))))
        (Q.eq_trans (hc (m * (m * Q2)) (m * (S * S))) (Q.eq_symm (Q.mul_sub m (m * Q2) (S * S))))
    exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans
      (Q.add_congr (Q.eq_trans s3 (Q.sub_congr s4 s5)) s6) s7))
  have h0_le : (0 : Q) ≤ m * (m * sumQ xs (fun x => h x * h x) - S * S) :=
    Q.le_congr (Q.eq_refl 0) hsum_eq hsq
  cases hxs : xs with
  | nil =>
    have hm0 : m = 0 := by simp [m, hxs]; rfl
    have hS0 : S = 0 := by simp [S, hxs]; rfl
    have hsum0 : sumQ ([] : List α) (fun x => h x * (1 - h x)) = 0 := rfl
    rw [hm0, hS0, hsum0]; exact Q.le_refl _
  | cons y ys =>
    have hm_pos : (0 : Q) < m := by
      have : 0 < (y :: ys).length := Nat.succ_pos _
      rw [← hxs] at this
      exact Q.ofNat_pos this
    have hdiff_nonneg : (0 : Q) ≤ m * sumQ xs (fun x => h x * h x) - S * S :=
      Q.le_of_mul_pos_left hm_pos (Q.le_congr (Q.eq_symm (Q.mul_zero m)) (Q.eq_refl _) h0_le)
    have hS2_le : S * S ≤ m * sumQ xs (fun x => h x * h x) :=
      (Q.sub_nonneg_iff _ _).mp hdiff_nonneg
    have hlhs : m * sumQ xs (fun x => h x * (1 - h x)) ≈
        m * S - m * sumQ xs (fun x => h x * h x) := by
      have e1 : sumQ xs (fun x => h x * (1 - h x)) ≈ S - sumQ xs (fun x => h x * h x) := by
        have c1 := sumQ_congr (xs := xs) (f := fun x => h x * (1 - h x)) (g := fun x => h x - h x * h x)
          (fun x _ => Q.eq_trans (Q.mul_sub (h x) 1 (h x)) (Q.sub_congr (Q.mul_one _) (Q.eq_refl _)))
        exact Q.eq_trans c1 (sumQ_sub xs h (fun x => h x * h x))
      exact Q.eq_trans (Q.mul_congr (Q.eq_refl m) e1) (Q.mul_sub m S _)
    have hrhs : S * (m - S) ≈ m * S - S * S :=
      Q.eq_trans (Q.mul_sub S m S) (Q.sub_congr (Q.mul_comm S m) (Q.eq_refl _))
    rw [← hxs]
    exact Q.le_congr (Q.eq_symm hlhs) (Q.eq_symm hrhs)
      (Q.sub_le_sub (Q.le_refl (m * S)) hS2_le)

/-! ## Factorial, Binomial Coefficients, and Tail Bounds -/

/-- Exact factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_eq_mul_pred {m : Nat} (hm : 1 ≤ m) : fact m = m * fact (m - 1) := by
  cases m with
  | zero => omega
  | succ m' => rfl

/-- Exact binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    rw [hk]; exact Nat.zero_lt_one
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_lt_one
    | succ k =>
      simp only [choose]
      have h1 := ih (k := k) (by omega)
      omega

theorem choose_mul_fact {n k : Nat} (h : k ≤ n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    rw [hk]; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp only [choose_zero, fact, Nat.sub_zero, Nat.one_mul]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        rw [choose_self, Nat.sub_self]
        simp only [fact, Nat.one_mul, Nat.mul_one]
      · have hkle : k ≤ n := by omega
        have hk1le : k + 1 ≤ n := by omega
        have ih1 := ih hkle
        have ih2 := ih hk1le
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub]
        simp only [choose, Nat.add_mul]
        -- Term 1: choose n k * (fact (k+1) * fact (n-k)) = (k+1) * (choose n k * (fact k * fact (n-k))) = (k+1) * fact n
        have t1 : choose n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          have e : choose n k * (fact (k + 1) * fact (n - k)) =
                   (k + 1) * (choose n k * (fact k * fact (n - k))) := by
            simp only [fact]; ac_rfl
          rw [e, ih1]
        -- Term 2: choose n (k+1) * (fact (k+1) * fact (n-k)) = (n-k) * fact n
        have t2 : choose n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          have hf : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            have h1 := fact_eq_mul_pred (m := n - k) (by omega)
            have h2 : n - k - 1 = n - (k + 1) := by omega
            rw [h2] at h1; exact h1
          have e : choose n (k + 1) * (fact (k + 1) * fact (n - k)) =
                   (n - k) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
            rw [hf]; ac_rfl
          rw [e, ih2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_fact h
  have h2 := choose_mul_fact (n := n) (k := n - k) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at h2
  have hden : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  have heq : choose n (n - k) * (fact k * fact (n - k)) = choose n k * (fact k * fact (n - k)) := by
    rw [Nat.mul_comm (fact k) (fact (n - k)), h2, ← h1]
    ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hden heq

theorem choose_step {n k : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * choose n k = n * choose (n - 1) (k - 1) := by
  have h1 := choose_mul_fact hkn
  have h2 := choose_mul_fact (n := n - 1) (k := k - 1) (by omega)
  have hsub : n - 1 - (k - 1) = n - k := by omega
  rw [hsub] at h2
  have hfk : fact k = k * fact (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => rfl
  have hfn : fact n = n * fact (n - 1) := by
    cases n with
    | zero => omega
    | succ n' => rfl
  have hden : 0 < fact (k - 1) * fact (n - k) := Nat.mul_pos (fact_pos _) (fact_pos _)
  apply Nat.eq_of_mul_eq_mul_right hden
  calc
    k * choose n k * (fact (k - 1) * fact (n - k))
        = choose n k * ((k * fact (k - 1)) * fact (n - k)) := by ac_rfl
    _ = choose n k * (fact k * fact (n - k)) := by rw [← hfk]
    _ = fact n := h1
    _ = n * fact (n - 1) := hfn
    _ = n * (choose (n - 1) (k - 1) * (fact (k - 1) * fact (n - k))) := by rw [← h2]
    _ = n * choose (n - 1) (k - 1) * (fact (k - 1) * fact (n - k)) := by ac_rfl

theorem choose_step_ratio {n k : Nat} (hk : k + 1 ≤ n) :
    (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
  have h1 := choose_mul_fact hk
  have h2 := choose_mul_fact (n := n) (k := k) (by omega)
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hfn : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
    have ha := fact_eq_mul_pred (m := n - k) (by omega)
    have hb : n - k - 1 = n - (k + 1) := by omega
    rw [hb] at ha; exact ha
  have hden : 0 < fact k * fact (n - (k + 1)) := Nat.mul_pos (fact_pos _) (fact_pos _)
  apply Nat.eq_of_mul_eq_mul_right hden
  calc
    (k + 1) * choose n (k + 1) * (fact k * fact (n - (k + 1)))
        = choose n (k + 1) * (((k + 1) * fact k) * fact (n - (k + 1))) := by ac_rfl
    _ = choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1))) := rfl
    _ = fact n := h1
    _ = choose n k * (fact k * fact (n - k)) := h2.symm
    _ = choose n k * (fact k * ((n - k) * fact (n - (k + 1)))) := by rw [hfn]
    _ = (n - k) * choose n k * (fact k * fact (n - (k + 1))) := by ac_rfl

theorem choose_mono_left {n k : Nat} (h : 2 * k + 1 ≤ n) :
    choose n k ≤ choose n (k + 1) := by
  have hr := choose_step_ratio (n := n) (k := k) (by omega)
  have hle : (k + 1) * choose n k ≤ (n - k) * choose n k :=
    Nat.mul_le_mul_right (choose n k) (by omega)
  rw [← hr] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos k)

theorem choose_le_of_le_mid {n k m : Nat} (hkm : k ≤ m) (hm : m ≤ n / 2) :
    choose n k ≤ choose n m := by
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    rw [hk]; exact Nat.le_refl _
  | succ m ih =>
    by_cases h : k = m + 1
    · rw [h]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (choose_mono_left (by omega))

theorem choose_le_mid (n k : Nat) : choose n k ≤ choose n (n / 2) := by
  by_cases hkn : k ≤ n
  · by_cases hmid : k ≤ n / 2
    · exact choose_le_of_le_mid hmid (Nat.le_refl _)
    · rw [← choose_symm hkn]
      exact choose_le_of_le_mid (by omega) (Nat.le_refl _)
  · rw [choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Sum of `choose n k` for `k = 0, ..., m - 1`. -/
def sumChoose (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumChoose n m + choose n m

theorem sumChoose_succ (n m : Nat) : sumChoose n (m + 1) = sumChoose n m + choose n m := rfl

theorem sumChoose_full (n : Nat) : sumChoose n (n + 1) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Prove ∑_{k=0}^{m} choose (n+1) k = choose n m + 2 * sumChoose n m (for m ≤ n+1)
    have hrec : ∀ m, sumChoose (n + 1) (m + 1) = 2 * sumChoose n m + choose n m := by
      intro m
      induction m with
      | zero => simp [sumChoose, choose_zero]
      | succ m ihm =>
        rw [sumChoose_succ, ihm, sumChoose_succ]
        simp only [choose]
        omega
    rw [hrec (n + 1), choose_eq_zero_of_lt (Nat.lt_succ_self n), ih]
    rw [Nat.pow_succ]
    omega

theorem choose_double_le_succ {n k : Nat} (h : 3 * (k + 1) ≤ n + 1) :
    2 * choose n k ≤ choose n (k + 1) := by
  have hr := choose_step_ratio (n := n) (k := k) (by omega)
  have hle : 2 * (k + 1) * choose n k ≤ (n - k) * choose n k :=
    Nat.mul_le_mul_right (choose n k) (by omega)
  rw [← hr] at hle
  have hle' : (k + 1) * (2 * choose n k) ≤ (k + 1) * choose n (k + 1) := by
    calc (k + 1) * (2 * choose n k) = 2 * (k + 1) * choose n k := by ac_rfl
      _ ≤ (k + 1) * choose n (k + 1) := hle
  exact Nat.le_of_mul_le_mul_left hle' (Nat.succ_pos k)

theorem sumChoose_le_two_mul_last {n m : Nat} (hm : 1 ≤ m) (h3 : 3 * m ≤ n + 1) :
    sumChoose n m ≤ 2 * choose n (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [sumChoose, choose_zero]
    | succ m =>
      rw [sumChoose_succ]
      have hih := ih (by omega) (by omega)
      have hstep := choose_double_le_succ (n := n) (k := m) (by omega)
      simp only [Nat.add_sub_cancel] at hih ⊢
      omega

theorem choose_pow_two_step {n k r : Nat} (h3 : 3 * (k + r) ≤ n + 1) :
    2 ^ r * choose n k ≤ choose n (k + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (by omega)
    have h2 := choose_double_le_succ (n := n) (k := k + r) (by omega)
    have h3' : k + (r + 1) = (k + r) + 1 := by omega
    rw [h3', Nat.pow_succ]
    calc 2 ^ r * 2 * choose n k = 2 * (2 ^ r * choose n k) := by ac_rfl
      _ ≤ 2 * choose n (k + r) := Nat.mul_le_mul_left 2 h1
      _ ≤ choose n (k + r + 1) := h2

theorem two_pow_ge_succ (r : Nat) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ]; omega

/-- Exact binomial tail bound for `n ≥ 12`:
    `2 * n * sumChoose n (n / 4) ≤ 24 * choose n (n / 2)`. -/
theorem binomial_tail_bound {n : Nat} (hn : 12 ≤ n) :
    2 * n * sumChoose n (n / 4) ≤ 24 * choose n (n / 2) := by
  let np := n / 4
  have hnp1 : 1 ≤ np := by omega
  have hsum : sumChoose n np ≤ 2 * choose n (np - 1) :=
    sumChoose_le_two_mul_last hnp1 (by omega)
  let r := n / 12 + 1
  have h3r : 3 * (np - 1 + r) ≤ n + 1 := by omega
  have hpow := choose_pow_two_step (n := n) (k := np - 1) (r := r) h3r
  have hmid : choose n (np - 1 + r) ≤ choose n (n / 2) :=
    choose_le_mid n (np - 1 + r)
  have h2r : 2 ^ r = 2 * 2 ^ (n / 12) := by
    show 2 ^ (n / 12 + 1) = 2 * 2 ^ (n / 12)
    rw [Nat.pow_succ, Nat.mul_comm]
  have hge : n / 12 + 1 ≤ 2 ^ (n / 12) := two_pow_ge_succ (n / 12)
  have hnlt : n ≤ 12 * (n / 12 + 1) := by omega
  have hchain : 2 * (n / 12 + 1) * choose n (np - 1) ≤ choose n (n / 2) := by
    calc 2 * (n / 12 + 1) * choose n (np - 1)
        ≤ 2 * 2 ^ (n / 12) * choose n (np - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hge)
      _ = 2 ^ r * choose n (np - 1) := by rw [h2r]
      _ ≤ choose n (np - 1 + r) := hpow
      _ ≤ choose n (n / 2) := hmid
  calc
    2 * n * sumChoose n np
        ≤ 2 * (12 * (n / 12 + 1)) * (2 * choose n (np - 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnlt) hsum
    _ = 24 * (2 * (n / 12 + 1) * choose n (np - 1)) := by
          have h24 : 2 * 12 = 24 := rfl
          calc 2 * (12 * (n / 12 + 1)) * (2 * choose n (np - 1))
              = (2 * 12) * (2 * (n / 12 + 1) * choose n (np - 1)) := by ac_rfl
            _ = 24 * (2 * (n / 12 + 1) * choose n (np - 1)) := by rw [h24]
    _ ≤ 24 * choose n (n / 2) := Nat.mul_le_mul_left 24 hchain


/-- Small-
 bound for 1 ≤ n ≤ 15 (D_5):
    4 * n * 2 ^ n ≤ (13 * n + 112) * choose n (n / 2). -/
theorem small_n_d5_bound {n : Nat} (hn1 : 1 ≤ n) (hn15 : n ≤ 15) :
    4 * n * 2 ^ n ≤ (13 * n + 112) * choose n (n / 2) := by
  have hcheck : ∀ k, k < 16 → 1 ≤ k → 4 * k * 2 ^ k ≤ (13 * k + 112) * choose k (k / 2) := by
    decide
  exact hcheck n (by omega) hn1

/-- Small-
 bound for 1 ≤ n ≤ 15 (D_6):
    32 * n * 2 ^ n ≤ (113 * n + 768) * choose n (n / 2). -/
theorem small_n_d6_bound {n : Nat} (hn1 : 1 ≤ n) (hn15 : n ≤ 15) :
    32 * n * 2 ^ n ≤ (113 * n + 768) * choose n (n / 2) := by
  have hcheck : ∀ k, k < 16 → 1 ≤ k → 32 * k * 2 ^ k ≤ (113 * k + 768) * choose k (k / 2) := by
    decide
  exact hcheck n (by omega) hn1

/-! ## Exact Rational Constants for the All-Layer D_5-Free and D_6-Free Theorems -/

/-- Exact asymptotic Lubell constant for Lambda_5-free families: 9 / 4 = 2.25. -/
def cLam5Q : Q := Q.mk' 9 4 (by decide)

/-- New all-layer D_5-free upper bound constant: 13 / 4 = 3.25. -/
def cD5Q : Q := Q.mk' 13 4 (by decide)

/-- Standing Griggs-Li-Lu (2012) upper bound constant for D_5: 10 / 3. -/
def cGll5Q : Q := Q.mk' 10 3 (by decide)

/-- Exact SOS upper bound constant for Lambda_6-free families: 81 / 32 = 2.53125. -/
def cLam6Q : Q := Q.mk' 81 32 (by decide)

/-- New all-layer D_6-free upper bound constant: 113 / 32 = 3.53125. -/
def cD6Q : Q := Q.mk' 113 32 (by decide)

/-- Standing Griggs-Li-Lu (2012) upper bound constant for D_6: 11 / 3. -/
def cGll6Q : Q := Q.mk' 11 3 (by decide)

theorem cD5Q_eq : cD5Q ≈ (1 : Q) + cLam5Q := by decide

theorem cD6Q_eq : cD6Q ≈ (1 : Q) + cLam6Q := by decide

/-- Exact comparison proving 13 / 4 < 10 / 3 (gap 1 / 12). -/
theorem cD5_beats_gll : cD5Q < cGll5Q := by decide

/-- Exact comparison proving 113 / 32 < 11 / 3 (gap 13 / 96). -/
theorem cD6_beats_gll : cD6Q < cGll6Q := by decide

/-- Exact rational improvement gap for D_5: 10 / 3 - 13 / 4 = 1 / 12. -/
theorem cD5_gap_gll : cGll5Q - cD5Q ≈ Q.mk' 1 12 (by decide) := by decide

/-- Exact rational improvement gap for D_6: 11 / 3 - 113 / 32 = 13 / 96. -/
theorem cD6_gap_gll : cGll6Q - cD6Q ≈ Q.mk' 13 96 (by decide) := by decide

end AllLayerDk
