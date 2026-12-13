-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-!
# Choice-Free Exact Rational Arithmetic (`Q`)

A completely self-contained, `Init`-only, choice-free implementation of exact rational
numbers `Q`, list sums and products, constructive positive-sum witness extraction,
combinatorial binomial identities, and exact rational upper bounds on `(1 + 1/d)^d`
for all `d : Nat`.

Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/

namespace LovaszLocalLemma

/-- Exact rational numbers represented as pairs `(num, den)` with `0 < den`.
Equality is taken modulo cross-multiplication (`Q.eqv`). -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

namespace Q

/-- The rational number `0`. -/
def zero : Q := ⟨0, 1, Nat.zero_lt_one⟩

/-- The rational number `1`. -/
def one : Q := ⟨1, 1, Nat.zero_lt_one⟩

/-- Embed a natural number into `Q`. -/
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩

/-- Embed an integer into `Q`. -/
def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩

/-- Construct a rational number `p / q` given `0 < q`. -/
def mkRat (p : Int) (q : Nat) (hq : 0 < q) : Q := ⟨p, q, hq⟩

/-- Construct a unit fraction `1 / q` given `0 < q`. -/
def unitFrac (q : Nat) (hq : 0 < q) : Q := ⟨1, q, hq⟩

/-- Denominator coerced to `Int` is strictly positive. -/
theorem den_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have h := a.den_pos; omega

/-- Denominator coerced to `Int` is nonnegative. -/
theorem den_int_nonneg (a : Q) : (0 : Int) ≤ (a.den : Int) :=
  Int.natCast_nonneg a.den

/-- Rational addition. -/
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

/-- Rational negation. -/
def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

/-- Rational subtraction. -/
def sub (a b : Q) : Q := add a (neg b)

/-- Rational multiplication. -/
def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Rational inverse (returning `0` on `0`). -/
def inv (a : Q) : Q :=
  if h : 0 < a.num then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    zero

/-- Rational division. -/
def div (a b : Q) : Q := mul a (inv b)

/-- Natural-number power of a rational number. -/
def pow (a : Q) : Nat → Q
  | 0 => one
  | n + 1 => mul a (pow a n)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : HPow Q Nat Q := ⟨pow⟩

/-- Semantic rational equality via cross-multiplication. -/
def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Semantic rational order `≤` via cross-multiplication. -/
def le (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Semantic rational strict order `<` via cross-multiplication. -/
def lt (a b : Q) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

infix:50 " ≈ " => Q.eqv

instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

instance decEqv (a b : Q) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance decLe (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance decLt (a b : Q) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

/-! ### Helper integer order lemmas -/

private theorem int_mul_le_mul_of_nonneg_right {x y z : Int} (h : x ≤ y) (hz : 0 ≤ z) :
    x * z ≤ y * z :=
  Int.mul_le_mul_of_nonneg_right h hz

private theorem int_mul_le_mul_of_nonneg_left {x y z : Int} (h : x ≤ y) (hz : 0 ≤ z) :
    z * x ≤ z * y :=
  Int.mul_le_mul_of_nonneg_left h hz

private theorem int_mul_lt_mul_of_pos_right {x y z : Int} (h : x < y) (hz : 0 < z) :
    x * z < y * z :=
  Int.mul_lt_mul_of_pos_right h hz

private theorem int_le_of_mul_pos_right {x y z : Int} (hz : 0 < z) (h : x * z ≤ y * z) :
    x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hyx : y < x := by omega
    have hlt : y * z < x * z := int_mul_lt_mul_of_pos_right hyx hz
    omega

private theorem int_lt_of_mul_pos_right {x y z : Int} (hz : 0 < z) (h : x * z < y * z) :
    x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hyx : y ≤ x := by omega
    have hle : y * z ≤ x * z := int_mul_le_mul_of_nonneg_right hyx (by omega)
    omega

private theorem int_eq_of_mul_pos_right {x y z : Int} (hz : 0 < z) (h : x * z = y * z) :
    x = y := by
  have h1 : x ≤ y := int_le_of_mul_pos_right hz (by omega)
  have h2 : y ≤ x := int_le_of_mul_pos_right hz (by omega)
  omega

private theorem int_mul_pos {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  have h := int_mul_lt_mul_of_pos_right hx hy
  simpa using h

private theorem int_mul_nonneg {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  have h := int_mul_le_mul_of_nonneg_right hx hy
  simpa using h

/-! ### Equivalence and Order Axioms -/

theorem eqv_refl (a : Q) : a ≈ a := rfl

theorem eqv_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eqv_trans {a b c : Q} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold eqv at *
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  apply int_eq_of_mul_pos_right hb
  calc
    a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _

theorem le_of_eqv {a b : Q} (h : a ≈ b) : a ≤ b := by
  show a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  exact Int.le_of_eq h

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := by
  show a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  exact Int.le_of_lt h

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  show a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  apply int_le_of_mul_pos_right hb
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    int_mul_le_mul_of_nonneg_right hab (den_int_nonneg c)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    int_mul_le_mul_of_nonneg_right hbc (den_int_nonneg a)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  omega

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  show a.num * (c.den : Int) < c.num * (a.den : Int)
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  apply int_lt_of_mul_pos_right hb
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    int_mul_lt_mul_of_pos_right hab (den_int_pos c)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    int_mul_le_mul_of_nonneg_right hbc (den_int_nonneg a)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  omega

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  show a.num * (c.den : Int) < c.num * (a.den : Int)
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  apply int_lt_of_mul_pos_right hb
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    int_mul_le_mul_of_nonneg_right hab (den_int_nonneg c)
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    int_mul_lt_mul_of_pos_right hbc (den_int_pos a)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  omega

theorem lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a ≈ b := by
  unfold eqv; show a.num * (b.den : Int) = b.num * (a.den : Int)
  have ha : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := h1
  have hb : b.num * (a.den : Int) ≤ a.num * (b.den : Int) := h2
  omega

theorem le_of_eqv_left {a b c : Q} (hab : a ≈ b) (hbc : b ≤ c) : a ≤ c :=
  le_trans (le_of_eqv hab) hbc

theorem le_of_eqv_right {a b c : Q} (hab : a ≤ b) (hbc : b ≈ c) : a ≤ c :=
  le_trans hab (le_of_eqv hbc)

theorem lt_of_eqv_left {a b c : Q} (hab : a ≈ b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt (le_of_eqv hab) hbc

theorem lt_of_eqv_right {a b c : Q} (hab : a < b) (hbc : b ≈ c) : a < c :=
  lt_of_lt_of_le hab (le_of_eqv hbc)

/-! ### Sign characterizations -/

theorem zero_le_iff {a : Q} : zero ≤ a ↔ 0 ≤ a.num := by
  change (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) ↔ 0 ≤ a.num
  simp

theorem zero_lt_iff {a : Q} : zero < a ↔ 0 < a.num := by
  change (0 : Int) * (a.den : Int) < a.num * (1 : Int) ↔ 0 < a.num
  simp

theorem zero_lt_one : zero < one := by
  rw [zero_lt_iff]; decide

theorem zero_le_one : zero ≤ one := le_of_lt zero_lt_one

theorem ofNat_nonneg (n : Nat) : zero ≤ ofNat n := by
  rw [zero_le_iff]; exact Int.natCast_nonneg n

theorem ofNat_pos {n : Nat} (hn : 0 < n) : zero < ofNat n := by
  rw [zero_lt_iff]; show (0 : Int) < (n : Int); omega

theorem mkRat_nonneg {p : Int} {q : Nat} (hq : 0 < q) (hp : 0 ≤ p) :
    zero ≤ mkRat p q hq := by
  rw [zero_le_iff]; exact hp

theorem mkRat_pos {p : Int} {q : Nat} (hq : 0 < q) (hp : 0 < p) :
    zero < mkRat p q hq := by
  rw [zero_lt_iff]; exact hp

/-! ### Ring & Ordered-Field Properties (Modulo `≈`) -/

private theorem cast_mul_nat (m n : Nat) : ((m * n : Nat) : Int) = (m : Int) * (n : Int) :=
  Int.natCast_mul m n

theorem add_comm (a b : Q) : a + b ≈ b + a := by
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
         (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Nat.mul_comm b.den a.den, Int.add_comm]

theorem add_assoc (a b c : Q) : (a + b) + c ≈ a + (b + c) := by
  change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
          c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) +
          (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
          (((a.den * b.den) * c.den : Nat) : Int)
  rw [Nat.mul_assoc a.den b.den c.den]
  congr 1
  rw [cast_mul_nat, cast_mul_nat, Int.add_mul, Int.add_mul, Int.add_assoc]
  congr 1
  · ac_rfl
  · congr 1
    · ac_rfl
    · ac_rfl

theorem zero_add (a : Q) : zero + a ≈ a := by
  change ((0 : Int) * (a.den : Int) + a.num * (1 : Int)) * (a.den : Int) =
         a.num * ((1 * a.den : Nat) : Int)
  simp

theorem add_zero (a : Q) : a + zero ≈ a :=
  eqv_trans (add_comm a zero) (zero_add a)

theorem add_neg_self (a : Q) : a + (-a) ≈ zero := by
  change (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * (1 : Int) =
         (0 : Int) * ((a.den * a.den : Nat) : Int)
  rw [← Int.add_mul, Int.add_right_neg]
  simp

theorem sub_self (a : Q) : a - a ≈ zero := add_neg_self a

theorem add_sub_cancel (a b : Q) : (a + b) - b ≈ a := by
  change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (b.den : Int) +
          (-b.num) * ((a.den * b.den : Nat) : Int)) * (a.den : Int) =
         a.num * (((a.den * b.den) * b.den : Nat) : Int)
  rw [cast_mul_nat, cast_mul_nat, cast_mul_nat, Int.add_mul, Int.add_mul, Int.add_mul, Int.neg_mul]
  have h1 : b.num * (a.den : Int) * (b.den : Int) * (a.den : Int) +
            -(b.num * ((a.den : Int) * (b.den : Int))) * (a.den : Int) = 0 := by
    rw [Int.neg_mul, Int.mul_assoc b.num (a.den : Int) (b.den : Int), Int.add_right_neg]
  rw [Int.add_assoc, h1, Int.add_zero]
  ac_rfl

theorem sub_add_cancel (a b : Q) : (a - b) + b ≈ a := by
  change ((a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * (b.den : Int) +
          b.num * ((a.den * b.den : Nat) : Int)) * (a.den : Int) =
         a.num * (((a.den * b.den) * b.den : Nat) : Int)
  rw [cast_mul_nat, cast_mul_nat, cast_mul_nat, Int.add_mul, Int.add_mul, Int.add_mul, Int.neg_mul]
  have h1 : -(b.num * (a.den : Int)) * (b.den : Int) * (a.den : Int) +
            b.num * ((a.den : Int) * (b.den : Int)) * (a.den : Int) = 0 := by
    rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc b.num (a.den : Int) (b.den : Int), Int.add_left_neg]
  rw [Int.add_assoc, h1, Int.add_zero]
  ac_rfl

theorem mul_comm (a b : Q) : a * b ≈ b * a := by
  change (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem mul_assoc (a b c : Q) : (a * b) * c ≈ a * (b * c) := by
  change ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Nat.mul_assoc a.den b.den c.den, Int.mul_assoc a.num b.num c.num]

theorem one_mul (a : Q) : one * a ≈ a := by
  change ((1 : Int) * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
  simp

theorem mul_one (a : Q) : a * one ≈ a :=
  eqv_trans (mul_comm a one) (one_mul a)

theorem zero_mul (a : Q) : zero * a ≈ zero := by
  change ((0 : Int) * a.num) * (1 : Int) = (0 : Int) * ((1 * a.den : Nat) : Int)
  simp

theorem mul_zero (a : Q) : a * zero ≈ zero :=
  eqv_trans (mul_comm a zero) (zero_mul a)

theorem left_distrib (a b c : Q) : a * (b + c) ≈ a * b + a * c := by
  change (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
          (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
          (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
          ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [cast_mul_nat]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1
  · ac_rfl
  · ac_rfl

theorem right_distrib (a b c : Q) : (a + b) * c ≈ a * c + b * c := by
  have h1 : (a + b) * c ≈ c * (a + b) := mul_comm _ _
  have h2 : c * (a + b) ≈ c * a + c * b := left_distrib c a b
  have h3 : c * a + c * b ≈ a * c + b * c := by
    have hca : c * a ≈ a * c := mul_comm c a
    have hcb : c * b ≈ b * c := mul_comm c b
    change ((c.num * a.num) * ((c.den * b.den : Nat) : Int) +
            (c.num * b.num) * ((c.den * a.den : Nat) : Int)) *
            (((a.den * c.den) * (b.den * c.den) : Nat) : Int) =
           ((a.num * c.num) * ((b.den * c.den : Nat) : Int) +
            (b.num * c.num) * ((a.den * c.den : Nat) : Int)) *
            (((c.den * a.den) * (c.den * b.den) : Nat) : Int)
    simp only [cast_mul_nat]
    rw [Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  exact eqv_trans (eqv_trans h1 h2) h3

theorem mul_sub_left (a b c : Q) : a * (b - c) ≈ a * b - a * c := by
  change (a.num * (b.num * (c.den : Int) + (-c.num) * (b.den : Int))) *
          (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
          (-(a.num * c.num)) * ((a.den * b.den : Nat) : Int)) *
          ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [cast_mul_nat]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1
  · ac_rfl
  · simp only [Int.neg_mul, Int.mul_neg]
    congr 1
    ac_rfl

theorem sub_mul_right (a b c : Q) : (a - b) * c ≈ a * c - b * c := by
  have h1 : (a - b) * c ≈ c * (a - b) := mul_comm _ _
  have h2 : c * (a - b) ≈ c * a - c * b := mul_sub_left c a b
  have h3 : c * a - c * b ≈ a * c - b * c := by
    change ((c.num * a.num) * ((c.den * b.den : Nat) : Int) +
            (-(c.num * b.num)) * ((c.den * a.den : Nat) : Int)) *
            (((a.den * c.den) * (b.den * c.den) : Nat) : Int) =
           ((a.num * c.num) * ((b.den * c.den : Nat) : Int) +
            (-(b.num * c.num)) * ((a.den * c.den : Nat) : Int)) *
            (((c.den * a.den) * (c.den * b.den) : Nat) : Int)
    simp only [cast_mul_nat]
    rw [Int.add_mul, Int.add_mul]
    congr 1
    · ac_rfl
    · rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]
      congr 1
      ac_rfl
  exact eqv_trans (eqv_trans h1 h2) h3

/-! ### Order Compatibility with Addition, Subtraction, Multiplication -/

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  simp only [cast_mul_nat]
  rw [Int.add_mul, Int.add_mul]
  have h1' : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
             b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    int_mul_le_mul_of_nonneg_right h1 (int_mul_nonneg (den_int_nonneg c) (den_int_nonneg d))
  have h2' : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
             d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    int_mul_le_mul_of_nonneg_right h2 (int_mul_nonneg (den_int_nonneg a) (den_int_nonneg b))
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e3 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  omega

theorem add_eqv_add {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : a + c ≈ b + d :=
  le_antisymm (add_le_add (le_of_eqv h1) (le_of_eqv h2))
              (add_le_add (le_of_eqv (eqv_symm h1)) (le_of_eqv (eqv_symm h2)))

theorem add_nonneg {a b : Q} (ha : zero ≤ a) (hb : zero ≤ b) : zero ≤ a + b :=
  le_of_eqv_left (eqv_symm (zero_add zero)) (add_le_add ha hb)

theorem add_pos_of_pos_of_nonneg {a b : Q} (ha : zero < a) (hb : zero ≤ b) : zero < a + b := by
  rw [zero_lt_iff] at ha ⊢
  rw [zero_le_iff] at hb
  change 0 < a.num * (b.den : Int) + b.num * (a.den : Int)
  have h1 : 0 < a.num * (b.den : Int) := int_mul_pos ha (den_int_pos b)
  have h2 : 0 ≤ b.num * (a.den : Int) := int_mul_nonneg hb (den_int_nonneg a)
  omega

theorem add_pos_of_nonneg_of_pos {a b : Q} (ha : zero ≤ a) (hb : zero < b) : zero < a + b :=
  lt_of_eqv_right (add_pos_of_pos_of_nonneg hb ha) (add_comm b a)

theorem sub_nonneg_of_le {a b : Q} (h : a ≤ b) : zero ≤ b - a := by
  rw [zero_le_iff]
  change 0 ≤ b.num * (a.den : Int) + (-a.num) * (b.den : Int)
  have h' : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := h
  rw [Int.neg_mul]
  omega

theorem sub_pos_of_lt {a b : Q} (h : a < b) : zero < b - a := by
  rw [zero_lt_iff]
  change 0 < b.num * (a.den : Int) + (-a.num) * (b.den : Int)
  have h' : a.num * (b.den : Int) < b.num * (a.den : Int) := h
  rw [Int.neg_mul]
  omega

theorem le_of_sub_nonneg {a b : Q} (h : zero ≤ b - a) : a ≤ b := by
  rw [zero_le_iff] at h
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  have h' : 0 ≤ b.num * (a.den : Int) + (-a.num) * (b.den : Int) := h
  rw [Int.neg_mul] at h'
  omega

theorem sub_le_sub {a b c d : Q} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  have hneg : -c ≤ -d := by
    show (-c.num) * (d.den : Int) ≤ (-d.num) * (c.den : Int)
    have h2' : d.num * (c.den : Int) ≤ c.num * (d.den : Int) := h2
    rw [Int.neg_mul, Int.neg_mul]
    omega
  exact add_le_add h1 hneg

theorem le_sub_of_add_le {a b c : Q} (h : a + b ≤ c) : a ≤ c - b := by
  have h1 : (a + b) - b ≤ c - b := sub_le_sub h (le_refl b)
  exact le_of_eqv_left (eqv_symm (add_sub_cancel a b)) h1

theorem sub_le_of_le_add {a b c : Q} (h : a ≤ b + c) : a - c ≤ b := by
  have h1 : a - c ≤ (b + c) - c := sub_le_sub h (le_refl c)
  exact le_of_eqv_right h1 (add_sub_cancel b c)

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : b ≤ c) (ha : zero ≤ a) :
    a * b ≤ a * c := by
  show (a.num * b.num) * ((a.den * c.den : Nat) : Int) ≤
       (a.num * c.num) * ((a.den * b.den : Nat) : Int)
  rw [zero_le_iff] at ha
  simp only [cast_mul_nat]
  have h' : b.num * (c.den : Int) * (a.num * (a.den : Int)) ≤
            c.num * (b.den : Int) * (a.num * (a.den : Int)) :=
    int_mul_le_mul_of_nonneg_right h (int_mul_nonneg ha (den_int_nonneg a))
  have e1 : a.num * b.num * ((a.den : Int) * (c.den : Int)) =
            b.num * (c.den : Int) * (a.num * (a.den : Int)) := by ac_rfl
  have e2 : a.num * c.num * ((a.den : Int) * (b.den : Int)) =
            c.num * (b.den : Int) * (a.num * (a.den : Int)) := by ac_rfl
  omega

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : zero ≤ c) :
    a * c ≤ b * c :=
  le_of_eqv_left (mul_comm a c) (le_of_eqv_right (mul_le_mul_of_nonneg_left h hc) (mul_comm c b))

theorem mul_le_mul {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) (hc : zero ≤ c) (hb : zero ≤ b) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

theorem mul_eqv_mul {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : a * c ≈ b * d := by
  unfold eqv at *
  change (a.num * c.num) * ((b.den * d.den : Nat) : Int) =
         (b.num * d.num) * ((a.den * c.den : Nat) : Int)
  simp only [cast_mul_nat]
  calc
    (a.num * c.num) * ((b.den : Int) * (d.den : Int))
      = (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by ac_rfl
    _ = (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by rw [h1, h2]
    _ = (b.num * d.num) * ((a.den : Int) * (c.den : Int)) := by ac_rfl

theorem mul_nonneg {a b : Q} (ha : zero ≤ a) (hb : zero ≤ b) : zero ≤ a * b := by
  rw [zero_le_iff] at ha hb ⊢
  exact int_mul_nonneg ha hb

theorem mul_pos {a b : Q} (ha : zero < a) (hb : zero < b) : zero < a * b := by
  rw [zero_lt_iff] at ha hb ⊢
  exact int_mul_pos ha hb

theorem mul_le_one {a b : Q} (_ha0 : zero ≤ a) (ha1 : a ≤ one) (hb0 : zero ≤ b) (hb1 : b ≤ one) :
    a * b ≤ one :=
  le_of_eqv_right (mul_le_mul ha1 hb1 hb0 zero_le_one) (one_mul one)

theorem le_mul_of_le_one_right {a b : Q} (ha : zero ≤ a) (hb : b ≤ one) :
    a * b ≤ a :=
  le_of_eqv_right (mul_le_mul_of_nonneg_left hb ha) (mul_one a)

theorem pow_nonneg {a : Q} (ha : zero ≤ a) : ∀ n : Nat, zero ≤ a ^ n
  | 0 => zero_le_one
  | n + 1 => mul_nonneg ha (pow_nonneg ha n)

theorem pow_pos {a : Q} (ha : zero < a) : ∀ n : Nat, zero < a ^ n
  | 0 => zero_lt_one
  | n + 1 => mul_pos ha (pow_pos ha n)

theorem pow_le_one {a : Q} (ha0 : zero ≤ a) (ha1 : a ≤ one) : ∀ n : Nat, a ^ n ≤ one
  | 0 => le_refl one
  | n + 1 => mul_le_one ha0 ha1 (pow_nonneg ha0 n) (pow_le_one ha0 ha1 n)

theorem pow_antitone {a : Q} (ha0 : zero ≤ a) (ha1 : a ≤ one) {m n : Nat} (h : m ≤ n) :
    a ^ n ≤ a ^ m := by
  induction h with
  | refl => exact le_refl _
  | @step k _ ih =>
    have hstep : a ^ (k + 1) ≤ a ^ k := by
      show a * a ^ k ≤ a ^ k
      exact le_of_eqv_right (mul_le_mul_of_nonneg_right ha1 (pow_nonneg ha0 k)) (one_mul _)
    exact le_trans hstep ih

theorem pow_add (a : Q) (m n : Nat) : a ^ (m + n) ≈ a ^ m * a ^ n := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    exact eqv_symm (one_mul (a ^ n))
  | succ m ih =>
    rw [Nat.succ_add]
    show a * a ^ (m + n) ≈ (a * a ^ m) * a ^ n
    exact eqv_trans (mul_eqv_mul (eqv_refl a) ih) (eqv_symm (mul_assoc a (a ^ m) (a ^ n)))

theorem pow_mkRat (p : Int) (q : Nat) (hq : 0 < q) (n : Nat) :
    (mkRat p q hq) ^ n ≈ mkRat (p ^ n) (q ^ n) (Nat.pow_pos hq) := by
  induction n with
  | zero =>
    show (1 : Int) * ((q ^ 0 : Nat) : Int) = (p ^ 0) * (1 : Int)
    simp
  | succ n ih =>
    have hqpow : 0 < q ^ n := Nat.pow_pos hq
    have hqpow1 : 0 < q ^ (n + 1) := Nat.pow_pos hq
    have h1 : mkRat p q hq * (mkRat p q hq) ^ n ≈ mkRat p q hq * mkRat (p ^ n) (q ^ n) hqpow :=
      mul_eqv_mul (eqv_refl _) ih
    have h2 : mkRat p q hq * mkRat (p ^ n) (q ^ n) hqpow ≈ mkRat (p ^ (n + 1)) (q ^ (n + 1)) hqpow1 := by
      change (p * p ^ n) * ((q ^ (n + 1) : Nat) : Int) =
             (p ^ (n + 1)) * ((q * q ^ n : Nat) : Int)
      rw [Int.pow_succ, Int.mul_comm (p ^ n) p, Nat.pow_succ, Nat.mul_comm (q ^ n) q]
    exact eqv_trans h1 h2

/-! ### Division Lemmas (Positive Denominators) -/

theorem mul_inv_cancel_of_pos {a : Q} (ha : zero < a) : a * inv a ≈ one := by
  have hnum : 0 < a.num := zero_lt_iff.mp ha
  unfold inv
  simp only [hnum, ↓reduceDIte]
  change (a.num * (a.den : Int)) * (1 : Int) = (1 : Int) * ((a.den * a.num.toNat : Nat) : Int)
  rw [cast_mul_nat, Int.ofNat_toNat]
  have hmax : max a.num 0 = a.num := by omega
  rw [hmax, Int.mul_one, Int.one_mul, Int.mul_comm]

theorem div_mul_cancel_of_pos {a b : Q} (hb : zero < b) : (a / b) * b ≈ a := by
  show (a * inv b) * b ≈ a
  have h1 : (a * inv b) * b ≈ a * (inv b * b) := mul_assoc a (inv b) b
  have h2 : inv b * b ≈ one := eqv_trans (mul_comm (inv b) b) (mul_inv_cancel_of_pos hb)
  have h3 : a * (inv b * b) ≈ a * one := mul_eqv_mul (eqv_refl a) h2
  exact eqv_trans (eqv_trans h1 h3) (mul_one a)

theorem inv_pos {a : Q} (ha : zero < a) : zero < inv a := by
  have hnum : 0 < a.num := zero_lt_iff.mp ha
  unfold inv
  simp only [hnum, ↓reduceDIte]
  rw [zero_lt_iff]
  exact den_int_pos a

theorem div_pos {a b : Q} (ha : zero < a) (hb : zero < b) : zero < a / b :=
  mul_pos ha (inv_pos hb)

theorem div_le_iff_of_pos {a b c : Q} (hb : zero < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 : (a / b) * b ≤ c * b := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    exact le_of_eqv_left (eqv_symm (div_mul_cancel_of_pos hb)) h1
  · intro h
    have hinv : zero ≤ inv b := le_of_lt (inv_pos hb)
    have h1 : a * inv b ≤ (c * b) * inv b := mul_le_mul_of_nonneg_right h hinv
    have h2 : (c * b) * inv b ≈ c :=
      eqv_trans (mul_assoc c b (inv b))
        (eqv_trans (mul_eqv_mul (eqv_refl c) (mul_inv_cancel_of_pos hb)) (mul_one c))
    exact le_of_eqv_right h1 h2

theorem le_div_iff_of_pos {a b c : Q} (hc : zero < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 : a * c ≤ (b / c) * c := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    exact le_of_eqv_right h1 (div_mul_cancel_of_pos hc)
  · intro h
    have hinv : zero ≤ inv c := le_of_lt (inv_pos hc)
    have h1 : (a * c) * inv c ≤ b * inv c := mul_le_mul_of_nonneg_right h hinv
    have h2 : (a * c) * inv c ≈ a :=
      eqv_trans (mul_assoc a c (inv c))
        (eqv_trans (mul_eqv_mul (eqv_refl a) (mul_inv_cancel_of_pos hc)) (mul_one a))
    exact le_of_eqv_left (eqv_symm h2) h1

/-! ### List Sums (`qsum`) and Constructive Positive-Sum Witness Extraction -/

/-- Exact rational sum of `f` over a list `l`. -/
def qsum {α : Type u} (l : List α) (f : α → Q) : Q :=
  match l with
  | [] => zero
  | a :: t => f a + qsum t f

theorem qsum_nil {α : Type u} (f : α → Q) : qsum ([] : List α) f = zero := rfl

theorem qsum_cons {α : Type u} (a : α) (t : List α) (f : α → Q) :
    qsum (a :: t) f = f a + qsum t f := rfl

theorem qsum_append {α : Type u} (l1 l2 : List α) (f : α → Q) :
    qsum (l1 ++ l2) f ≈ qsum l1 f + qsum l2 f := by
  induction l1 with
  | nil => exact eqv_symm (zero_add _)
  | cons a t ih =>
    show f a + qsum (t ++ l2) f ≈ (f a + qsum t f) + qsum l2 f
    exact eqv_trans (add_eqv_add (eqv_refl _) ih) (eqv_symm (add_assoc _ _ _))

theorem qsum_nonneg {α : Type u} {l : List α} {f : α → Q}
    (hf : ∀ x ∈ l, zero ≤ f x) : zero ≤ qsum l f := by
  induction l with
  | nil => exact le_refl zero
  | cons a t ih =>
    exact add_nonneg (hf a (List.Mem.head _)) (ih (fun x hx => hf x (List.Mem.tail _ hx)))

theorem qsum_le_qsum {α : Type u} {l : List α} {f g : α → Q}
    (h : ∀ x ∈ l, f x ≤ g x) : qsum l f ≤ qsum l g := by
  induction l with
  | nil => exact le_refl zero
  | cons a t ih =>
    exact add_le_add (h a (List.Mem.head _)) (ih (fun x hx => h x (List.Mem.tail _ hx)))

theorem qsum_congr {α : Type u} {l : List α} {f g : α → Q}
    (h : ∀ x ∈ l, f x ≈ g x) : qsum l f ≈ qsum l g :=
  le_antisymm (qsum_le_qsum (fun x hx => le_of_eqv (h x hx)))
              (qsum_le_qsum (fun x hx => le_of_eqv (eqv_symm (h x hx))))

theorem qsum_filter_add_not {α : Type u} (l : List α) (p : α → Bool) (f : α → Q) :
    qsum (l.filter p) f + qsum (l.filter (fun x => !p x)) f ≈ qsum l f := by
  induction l with
  | nil => exact zero_add zero
  | cons a t ih =>
    cases hpa : p a with
    | true =>
      simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      show (f a + qsum (t.filter p) f) + qsum (t.filter (fun x => !p x)) f ≈ f a + qsum t f
      exact eqv_trans (add_assoc _ _ _) (add_eqv_add (eqv_refl _) ih)
    | false =>
      simp only [List.filter_cons, hpa, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      show qsum (t.filter p) f + (f a + qsum (t.filter (fun x => !p x)) f) ≈ f a + qsum t f
      have h1 : qsum (t.filter p) f + (f a + qsum (t.filter (fun x => !p x)) f) ≈
                f a + (qsum (t.filter p) f + qsum (t.filter (fun x => !p x)) f) := by
        have s1 := eqv_symm (add_assoc (qsum (t.filter p) f) (f a) (qsum (t.filter (fun x => !p x)) f))
        have s2 := add_eqv_add (add_comm (qsum (t.filter p) f) (f a))
                               (eqv_refl (qsum (t.filter (fun x => !p x)) f))
        have s3 := add_assoc (f a) (qsum (t.filter p) f) (qsum (t.filter (fun x => !p x)) f)
        exact eqv_trans (eqv_trans s1 s2) s3
      exact eqv_trans h1 (add_eqv_add (eqv_refl _) ih)

theorem qsum_filter_le {α : Type u} (l : List α) (p : α → Bool) (f : α → Q)
    (hf : ∀ x ∈ l, zero ≤ f x) : qsum (l.filter p) f ≤ qsum l f := by
  have hnot : zero ≤ qsum (l.filter (fun x => !p x)) f :=
    qsum_nonneg (fun x hx => hf x (List.mem_filter.mp hx).1)
  have hadd : qsum (l.filter p) f + zero ≤ qsum (l.filter p) f + qsum (l.filter (fun x => !p x)) f :=
    add_le_add (le_refl _) hnot
  exact le_of_eqv_left (eqv_symm (add_zero _)) (le_of_eqv_right hadd (qsum_filter_add_not l p f))

theorem qsum_filter_mono {α : Type u} (l : List α) (p q : α → Bool) (f : α → Q)
    (hf : ∀ x ∈ l, zero ≤ f x)
    (hpq : ∀ x ∈ l, p x = true → q x = true) :
    qsum (l.filter p) f ≤ qsum (l.filter q) f := by
  induction l with
  | nil => exact le_refl zero
  | cons a t ih =>
    have ih' := ih (fun x hx => hf x (List.Mem.tail _ hx))
                   (fun x hx => hpq x (List.Mem.tail _ hx))
    cases hpa : p a with
    | true =>
      have hqa : q a = true := hpq a (List.Mem.head _) hpa
      simp only [List.filter_cons, hpa, hqa, ↓reduceIte]
      exact add_le_add (le_refl _) ih'
    | false =>
      cases hqa : q a with
      | true =>
        simp only [List.filter_cons, hpa, hqa, Bool.false_eq_true, ↓reduceIte]
        have hfa : zero ≤ f a := hf a (List.Mem.head _)
        exact le_of_eqv_left (eqv_symm (zero_add _)) (add_le_add hfa ih')
      | false =>
        simp only [List.filter_cons, hpa, hqa, Bool.false_eq_true, ↓reduceIte]
        exact ih'

theorem qsum_filter_congr {α : Type u} (l : List α) (p q : α → Bool) (f : α → Q)
    (hpq : ∀ x ∈ l, p x = q x) :
    qsum (l.filter p) f = qsum (l.filter q) f := by
  have hflt : l.filter p = l.filter q := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : p a = q a := hpq a (List.Mem.head _)
      simp only [List.filter_cons, ha]
      rw [ih (fun x hx => hpq x (List.Mem.tail _ hx))]
  rw [hflt]

theorem qsum_const {α : Type u} (l : List α) (c : Q) :
    qsum l (fun _ => c) ≈ ofNat l.length * c := by
  induction l with
  | nil => exact eqv_symm (zero_mul c)
  | cons a t ih =>
    show c + qsum t (fun _ => c) ≈ ofNat (t.length + 1) * c
    have h1 : c + qsum t (fun _ => c) ≈ one * c + ofNat t.length * c :=
      add_eqv_add (eqv_symm (one_mul c)) ih
    have h2 : one * c + ofNat t.length * c ≈ (one + ofNat t.length) * c :=
      eqv_symm (right_distrib one (ofNat t.length) c)
    have h3 : one + ofNat t.length ≈ ofNat (t.length + 1) := by
      change ((1 : Int) * 1 + (t.length : Int) * 1) * 1 = ((t.length + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
      omega
    exact eqv_trans (eqv_trans h1 h2) (mul_eqv_mul h3 (eqv_refl c))

theorem qsum_mul_left {α : Type u} (l : List α) (c : Q) (f : α → Q) :
    qsum l (fun x => c * f x) ≈ c * qsum l f := by
  induction l with
  | nil => exact eqv_symm (mul_zero c)
  | cons a t ih =>
    show c * f a + qsum t (fun x => c * f x) ≈ c * (f a + qsum t f)
    exact eqv_trans (add_eqv_add (eqv_refl _) ih) (eqv_symm (left_distrib c (f a) (qsum t f)))

/-- **Constructive Positive-Sum Witness Extractor (Zero `Classical.choice`):**
If a finite rational sum over `l` is strictly positive, returns an explicit element
`a ∈ l` with `0 < f a`. -/
def qsum_find_pos {α : Type u} (l : List α) (f : α → Q)
    (hpos : zero < qsum l f) : { a : α // a ∈ l ∧ zero < f a } :=
  match l with
  | [] =>
    absurd (zero_lt_iff.mp hpos) (by show ¬ ((0 : Int) < 0); omega)
  | a :: t =>
    if ha : zero < f a then
      ⟨a, List.Mem.head _, ha⟩
    else
      have hrest : zero < qsum t f := by
        have hfa : f a ≤ zero := by
          show (f a).num * (1 : Int) ≤ (0 : Int) * ((f a).den : Int)
          have hna : ¬ ((0 : Int) < (f a).num) := fun h => ha (zero_lt_iff.mpr h)
          omega
        have hsum : f a + qsum t f ≤ zero + qsum t f := add_le_add hfa (le_refl _)
        have hlt : zero < zero + qsum t f := lt_of_lt_of_le hpos hsum
        exact lt_of_eqv_right hlt (zero_add _)
      let ⟨b, hbt, hfb⟩ := qsum_find_pos t f hrest
      ⟨b, List.Mem.tail _ hbt, hfb⟩

theorem qsum_pos_exists_mem {α : Type u} {l : List α} {f : α → Q}
    (hpos : zero < qsum l f) : ∃ a ∈ l, zero < f a :=
  let ⟨a, ha, hfa⟩ := qsum_find_pos l f hpos
  ⟨a, ha, hfa⟩

/-! ### List Products (`qprod`) -/

/-- Exact rational product of `f` over a list `l`. -/
def qprod {α : Type u} (l : List α) (f : α → Q) : Q :=
  match l with
  | [] => one
  | a :: t => f a * qprod t f

theorem qprod_nil {α : Type u} (f : α → Q) : qprod ([] : List α) f = one := rfl

theorem qprod_cons {α : Type u} (a : α) (t : List α) (f : α → Q) :
    qprod (a :: t) f = f a * qprod t f := rfl

theorem qprod_append {α : Type u} (l1 l2 : List α) (f : α → Q) :
    qprod (l1 ++ l2) f ≈ qprod l1 f * qprod l2 f := by
  induction l1 with
  | nil => exact eqv_symm (one_mul _)
  | cons a t ih =>
    show f a * qprod (t ++ l2) f ≈ (f a * qprod t f) * qprod l2 f
    exact eqv_trans (mul_eqv_mul (eqv_refl _) ih) (eqv_symm (mul_assoc _ _ _))

theorem qprod_nonneg {α : Type u} {l : List α} {f : α → Q}
    (hf : ∀ x ∈ l, zero ≤ f x) : zero ≤ qprod l f := by
  induction l with
  | nil => exact zero_le_one
  | cons a t ih =>
    exact mul_nonneg (hf a (List.Mem.head _)) (ih (fun x hx => hf x (List.Mem.tail _ hx)))

theorem qprod_pos {α : Type u} {l : List α} {f : α → Q}
    (hf : ∀ x ∈ l, zero < f x) : zero < qprod l f := by
  induction l with
  | nil => exact zero_lt_one
  | cons a t ih =>
    exact mul_pos (hf a (List.Mem.head _)) (ih (fun x hx => hf x (List.Mem.tail _ hx)))

theorem qprod_le_one {α : Type u} {l : List α} {f : α → Q}
    (h0 : ∀ x ∈ l, zero ≤ f x) (h1 : ∀ x ∈ l, f x ≤ one) : qprod l f ≤ one := by
  induction l with
  | nil => exact le_refl one
  | cons a t ih =>
    exact mul_le_one (h0 a (List.Mem.head _)) (h1 a (List.Mem.head _))
      (qprod_nonneg (fun x hx => h0 x (List.Mem.tail _ hx)))
      (ih (fun x hx => h0 x (List.Mem.tail _ hx)) (fun x hx => h1 x (List.Mem.tail _ hx)))

theorem qprod_const {α : Type u} (l : List α) (c : Q) :
    qprod l (fun _ => c) ≈ c ^ l.length := by
  induction l with
  | nil => exact eqv_refl one
  | cons a t ih =>
    show c * qprod t (fun _ => c) ≈ c * c ^ t.length
    exact mul_eqv_mul (eqv_refl c) ih

theorem qprod_le_qprod {α : Type u} {l : List α} {f g : α → Q}
    (hf : ∀ x ∈ l, zero ≤ f x) (hfg : ∀ x ∈ l, f x ≤ g x) :
    qprod l f ≤ qprod l g := by
  induction l with
  | nil => exact le_refl one
  | cons a t ih =>
    have hga : zero ≤ g a := le_trans (hf a (List.Mem.head _)) (hfg a (List.Mem.head _))
    exact mul_le_mul (hfg a (List.Mem.head _))
      (ih (fun x hx => hf x (List.Mem.tail _ hx)) (fun x hx => hfg x (List.Mem.tail _ hx)))
      (qprod_nonneg (fun x hx => hf x (List.Mem.tail _ hx))) hga

theorem qprod_erase {α : Type u} [DecidableEq α] {l : List α} {a : α} (ha : a ∈ l) (f : α → Q) :
    qprod l f ≈ f a * qprod (l.erase a) f := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    by_cases hba : b = a
    · subst hba
      simp [List.erase_cons_head]
      exact eqv_refl _
    · have hne : (b == a) = false := beq_false_of_ne hba
      simp only [List.erase_cons, hne]
      have hat : a ∈ t := by
        cases ha with
        | head => exact absurd rfl hba
        | tail _ hm => exact hm
      have iht := ih hat
      show f b * qprod t f ≈ f a * (f b * qprod (t.erase a) f)
      have s1 : f b * qprod t f ≈ f b * (f a * qprod (t.erase a) f) :=
        mul_eqv_mul (eqv_refl _) iht
      have s2 : f b * (f a * qprod (t.erase a) f) ≈ (f b * f a) * qprod (t.erase a) f :=
        eqv_symm (mul_assoc _ _ _)
      have s3 : (f b * f a) * qprod (t.erase a) f ≈ (f a * f b) * qprod (t.erase a) f :=
        mul_eqv_mul (mul_comm _ _) (eqv_refl _)
      have s4 : (f a * f b) * qprod (t.erase a) f ≈ f a * (f b * qprod (t.erase a) f) :=
        mul_assoc _ _ _
      exact eqv_trans (eqv_trans (eqv_trans s1 s2) s3) s4

private theorem mem_erase_of_ne_cf {α : Type u} [DecidableEq α] {a x : α} {l : List α}
    (hne : x ≠ a) (hx : x ∈ l) : x ∈ l.erase a := by
  induction l with
  | nil => cases hx
  | cons b t ih =>
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head]
      cases hx with
      | head => exact absurd rfl hne
      | tail _ hxt => exact hxt
    · have hbeq : (b == a) = false := beq_false_of_ne hba
      simp only [List.erase_cons, hbeq]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hxt => exact List.Mem.tail _ (ih hxt)

/-- If `l1` is a duplicate-free subset of `l2` and all factors on `l2` lie in `[0, 1]`,
then the product over `l2` is at most the product over `l1`. -/
theorem qprod_subset_ge {α : Type u} [DecidableEq α] {l1 l2 : List α}
    (hnd1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2)
    (f : α → Q) (h0 : ∀ x ∈ l2, zero ≤ f x) (h1 : ∀ x ∈ l2, f x ≤ one) :
    qprod l2 f ≤ qprod l1 f := by
  induction l1 generalizing l2 with
  | nil => exact qprod_le_one h0 h1
  | cons a t ih =>
    have ⟨hanot, hndt⟩ := List.nodup_cons.mp hnd1
    have ha2 : a ∈ l2 := hsub a (List.Mem.head _)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hanot (h ▸ hx)
      exact mem_erase_of_ne_cf hxa (hsub x (List.Mem.tail _ hx))
    have h0' : ∀ x ∈ l2.erase a, zero ≤ f x := fun x hx => h0 x (List.mem_of_mem_erase hx)
    have h1' : ∀ x ∈ l2.erase a, f x ≤ one := fun x hx => h1 x (List.mem_of_mem_erase hx)
    have hrec : qprod (l2.erase a) f ≤ qprod t f := ih hndt hsub' h0' h1'
    have hmul : f a * qprod (l2.erase a) f ≤ f a * qprod t f :=
      mul_le_mul_of_nonneg_left hrec (h0 a ha2)
    exact le_of_eqv_left (qprod_erase ha2 f) hmul

/-! ### Exact Combinatorial & Rational Upper Bounds on `(1 + 1/d)^d` for ALL `d : Nat` -/

/-- Factorial function. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Binomial coefficient `choose n k` via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Descending factorial `n * (n - 1) * ... * (n - k + 1)`. -/
def descFact (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (n - k) * descFact n k

theorem descFact_zero_left : ∀ k, descFact 0 (k + 1) = 0 := by
  intro k; simp [descFact]

theorem descFact_le_pow (n k : Nat) : descFact n k ≤ n ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [descFact, Nat.pow_succ, Nat.mul_comm (n ^ k) n]
    exact Nat.mul_le_mul (Nat.sub_le n k) ih

theorem descFact_succ_left (n k : Nat) :
    descFact (n + 1) (k + 1) = (n + 1) * descFact n k := by
  induction k with
  | zero => simp [descFact]
  | succ k ih =>
    rw [descFact, ih, descFact]
    have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
    rw [hsub]
    ac_rfl

theorem choose_mul_fact_eq_descFact (n k : Nat) :
    choose n k * fact k = descFact n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [choose, descFact]
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact, descFact]
    | succ k =>
      rw [choose, Nat.add_mul]
      have h1 : choose n k * fact (k + 1) = (k + 1) * descFact n k := by
        rw [fact, ← Nat.mul_assoc, Nat.mul_comm (choose n k) (k + 1), Nat.mul_assoc, ih k]
      have h2 : choose n (k + 1) * fact (k + 1) = descFact n (k + 1) := ih (k + 1)
      rw [h1, h2, descFact]
      have hstep : (k + 1) * descFact n k + (n - k) * descFact n k =
                   ((k + 1) + (n - k)) * descFact n k := (Nat.add_mul _ _ _).symm
      rw [hstep]
      by_cases hkn : k ≤ n
      · have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum, descFact_succ_left]
      · have hzero : descFact n k = 0 := by
          have hkgt : n < k := by omega
          clear h1 h2 hstep hkn ih
          induction k with
          | zero => omega
          | succ m ihm =>
            rw [descFact]
            by_cases hnm : n < m
            · rw [ihm hnm, Nat.mul_zero]
            · have hnm_eq : n = m := by omega
              subst hnm_eq
              simp
        have hzero2 : descFact (n + 1) (k + 1) = 0 := by
          rw [descFact_succ_left, hzero, Nat.mul_zero]
        rw [hzero, Nat.mul_zero, hzero2]

theorem choose_mul_fact_le_pow (n k : Nat) :
    choose n k * fact k ≤ n ^ k := by
  rw [choose_mul_fact_eq_descFact]
  exact descFact_le_pow n k

/-- Natural-number summation `∑_{i=0}^{n-1} f i`. -/
def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

theorem natSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem natSum_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    natSum n f * c = natSum n (fun i => f i * c) := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [natSum, Nat.add_mul, ih]

theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]; omega

theorem natSum_succ_shift (n : Nat) (f : Nat → Nat) :
    natSum (n + 1) f = f 0 + natSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum] at ih ⊢
    rw [ih]
    omega

/-- Binomial theorem in `Nat`: `(a + 1)^n = ∑_{k=0}^{n} choose n k * a^(n - k)`. -/
theorem add_one_pow_eq_natSum (a n : Nat) :
    (a + 1) ^ n = natSum (n + 1) (fun k => choose n k * a ^ (n - k)) := by
  induction n with
  | zero => simp [natSum, choose]
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
    rw [natSum_mul_right]
    have hleft : natSum (n + 1) (fun k => choose n k * a ^ (n - k) * a) =
        a ^ (n + 1) + natSum n (fun k => choose n (k + 1) * a ^ (n - k)) := by
      rw [natSum_succ_shift]
      congr 1
      · simp [choose, Nat.pow_succ]
      · apply natSum_congr
        intro i hi
        have hpow : a ^ (n - (i + 1)) * a = a ^ (n - i) := by
          have : n - i = (n - (i + 1)) + 1 := by omega
          rw [this, Nat.pow_succ]
        rw [Nat.mul_assoc, hpow]
    have hright : natSum (n + 1) (fun k => choose n k * a ^ (n - k)) =
        natSum n (fun k => choose n k * a ^ (n - k)) + 1 := by
      simp only [natSum, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      have hnn : choose n n = 1 := by
        clear hleft ih
        induction n with
        | zero => rfl
        | succ m ihm =>
          rw [choose, ihm]
          have hgt : ∀ r s, r < s → choose r s = 0 := by
            intro r
            induction r with
            | zero => intro s hs; cases s with | zero => omega | succ _ => rfl
            | succ r ihr =>
              intro s hs
              cases s with
              | zero => omega
              | succ s =>
                rw [choose, ihr s (by omega), ihr (s + 1) (by omega)]
          rw [hgt m (m + 1) (Nat.lt_succ_self m)]
      rw [hnn]
    have hrhs : natSum (n + 2) (fun k => choose (n + 1) k * a ^ (n + 1 - k)) =
        a ^ (n + 1) + natSum n (fun k => (choose n k + choose n (k + 1)) * a ^ (n - k)) + 1 := by
      rw [natSum_succ_shift]
      have h0 : choose (n + 1) 0 * a ^ (n + 1 - 0) = a ^ (n + 1) := by
        simp [choose]
      rw [h0]
      have hlast : natSum (n + 1) (fun i => choose (n + 1) (i + 1) * a ^ (n + 1 - (i + 1))) =
          natSum n (fun i => (choose n i + choose n (i + 1)) * a ^ (n - i)) + 1 := by
        simp only [natSum]
        have hch : choose (n + 1) (n + 1) = 1 := by
          clear hleft hright ih
          induction n + 1 with
          | zero => rfl
          | succ m ihm =>
            rw [choose, ihm]
            have hgt : ∀ r s, r < s → choose r s = 0 := by
              intro r
              induction r with
              | zero => intro s hs; cases s with | zero => omega | succ _ => rfl
              | succ r ihr =>
                intro s hs
                cases s with
                | zero => omega
                | succ s =>
                  rw [choose, ihr s (by omega), ihr (s + 1) (by omega)]
            rw [hgt m (m + 1) (Nat.lt_succ_self m)]
        rw [hch, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
        congr 1
        apply natSum_congr
        intro i hi
        rw [choose, Nat.succ_sub_succ]
      rw [hlast]
      omega
    rw [hrhs, hleft, hright]
    have hsplit : natSum n (fun k => (choose n k + choose n (k + 1)) * a ^ (n - k)) =
        natSum n (fun k => choose n k * a ^ (n - k)) +
        natSum n (fun k => choose n (k + 1) * a ^ (n - k)) := by
      rw [← natSum_add]
      apply natSum_congr
      intro i _
      exact Nat.add_mul _ _ _
    rw [hsplit]
    omega

/-- Rational sum `∑_{i=0}^{n-1} f i`. -/
def qNatSum : Nat → (Nat → Q) → Q
  | 0, _ => zero
  | n + 1, f => qNatSum n f + f n

theorem qNatSum_le {n : Nat} {f g : Nat → Q} (h : ∀ i < n, f i ≤ g i) :
    qNatSum n f ≤ qNatSum n g := by
  induction n with
  | zero => exact le_refl zero
  | succ n ih =>
    exact add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem qNatSum_ofNat (n : Nat) (f : Nat → Nat) :
    qNatSum n (fun i => ofNat (f i)) ≈ ofNat (natSum n f) := by
  induction n with
  | zero => exact eqv_refl zero
  | succ n ih =>
    show qNatSum n (fun i => ofNat (f i)) + ofNat (f n) ≈ ofNat (natSum n f + f n)
    have h1 := add_eqv_add ih (eqv_refl (ofNat (f n)))
    have h2 : ofNat (natSum n f) + ofNat (f n) ≈ ofNat (natSum n f + f n) := by
      change (((natSum n f : Int) * 1 + (f n : Int) * 1) * 1) =
             ((natSum n f + f n : Nat) : Int) * ((1 * 1 : Nat) : Int)
      omega
    exact eqv_trans h1 h2

theorem qNatSum_mul_right (n : Nat) (f : Nat → Q) (c : Q) :
    qNatSum n (fun i => f i * c) ≈ qNatSum n f * c := by
  induction n with
  | zero => exact eqv_symm (zero_mul c)
  | succ n ih =>
    show qNatSum n (fun i => f i * c) + f n * c ≈ (qNatSum n f + f n) * c
    exact eqv_trans (add_eqv_add ih (eqv_refl _)) (eqv_symm (right_distrib _ _ c))

theorem qNatSum_split (m k : Nat) (f : Nat → Q) :
    qNatSum (m + k) f ≈ qNatSum m f + qNatSum k (fun j => f (m + j)) := by
  induction k with
  | zero => exact eqv_symm (add_zero _)
  | succ k ih =>
    rw [Nat.add_succ]
    show qNatSum (m + k) f + f (m + k) ≈ qNatSum m f + (qNatSum k (fun j => f (m + j)) + f (m + k))
    exact eqv_trans (add_eqv_add ih (eqv_refl _)) (add_assoc _ _ _)

/-- Partial sum of `1 / k!` for `0 ≤ k < n`. -/
def sumInvFact (n : Nat) : Q :=
  qNatSum n (fun k => unitFrac (fact k) (fact_pos k))

/-- Key binomial bound: for every `d ≥ 1`, `((d + 1) / d)^d ≤ ∑_{k=0}^{d} 1 / k!`. -/
theorem one_add_inv_pow_le_sumInvFact (d : Nat) (hd : 0 < d) :
    (mkRat ((d + 1 : Nat) : Int) d hd) ^ d ≤ sumInvFact (d + 1) := by
  have hd_pow_pos : 0 < d ^ d := Nat.pow_pos hd
  have hpow : (mkRat ((d + 1 : Nat) : Int) d hd) ^ d ≈
      mkRat (((d + 1) ^ d : Nat) : Int) (d ^ d) hd_pow_pos := by
    have h1 := pow_mkRat ((d + 1 : Nat) : Int) d hd d
    have heq : (((d + 1 : Nat) : Int) ^ d) = (((d + 1) ^ d : Nat) : Int) :=
      (Int.natCast_pow (d + 1) d).symm
    rw [heq] at h1
    exact h1
  apply le_of_eqv_left hpow
  -- Multiply both sides by d^d > 0: equivalent to (d+1)^d ≤ sumInvFact (d+1) * d^d
  have hdd_pos : zero < ofNat (d ^ d) := ofNat_pos hd_pow_pos
  have hdiv_eq : mkRat (((d + 1) ^ d : Nat) : Int) (d ^ d) hd_pow_pos ≈
      ofNat ((d + 1) ^ d) / ofNat (d ^ d) := by
    show mkRat (((d + 1) ^ d : Nat) : Int) (d ^ d) hd_pow_pos ≈
         mul (ofNat ((d + 1) ^ d)) (inv (ofNat (d ^ d)))
    unfold inv
    have hpos : (0 : Int) < ((d ^ d : Nat) : Int) := by omega
    simp only [ofNat, hpos, ↓reduceDIte]
    change (((d + 1) ^ d : Nat) : Int) * ((1 * (((d ^ d : Nat) : Int).toNat) : Nat) : Int) =
           ((((d + 1) ^ d : Nat) : Int) * 1) * ((d ^ d : Nat) : Int)
    rw [Nat.one_mul, Int.mul_one, Int.ofNat_toNat]
    have hmax : max ((d ^ d : Nat) : Int) 0 = ((d ^ d : Nat) : Int) := by omega
    rw [hmax]
  apply le_of_eqv_left hdiv_eq
  rw [div_le_iff_of_pos hdd_pos]
  -- Now prove ofNat ((d + 1)^d) ≤ sumInvFact (d + 1) * ofNat (d^d)
  rw [add_one_pow_eq_natSum d d]
  apply le_of_eqv_left (eqv_symm (qNatSum_ofNat (d + 1) (fun k => choose d k * d ^ (d - k))))
  apply le_of_eqv_right _ (qNatSum_mul_right (d + 1) (fun k => unitFrac (fact k) (fact_pos k)) (ofNat (d ^ d)))
  apply qNatSum_le
  intro k hk
  show ofNat (choose d k * d ^ (d - k)) ≤ unitFrac (fact k) (fact_pos k) * ofNat (d ^ d)
  change ((choose d k * d ^ (d - k) : Nat) : Int) * ((fact k * 1 : Nat) : Int) ≤
         ((1 : Int) * (d ^ d : Nat)) * (1 : Int)
  have hle_nat : choose d k * d ^ (d - k) * fact k ≤ d ^ d := by
    have hcf : choose d k * fact k ≤ d ^ k := choose_mul_fact_le_pow d k
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp hk
    calc
      choose d k * d ^ (d - k) * fact k
        = (choose d k * fact k) * d ^ (d - k) := by ac_rfl
      _ ≤ d ^ k * d ^ (d - k) := Nat.mul_le_mul_right _ hcf
      _ = d ^ (k + (d - k)) := (Nat.pow_add d k (d - k)).symm
      _ = d ^ d := by rw [Nat.add_sub_cancel' hk_le]
  have hle_int : ((choose d k * d ^ (d - k) * fact k : Nat) : Int) ≤ ((d ^ d : Nat) : Int) :=
    Int.ofNat_le.mpr hle_nat
  rw [Nat.mul_one, Int.one_mul, Int.mul_one, ← cast_mul_nat]
  exact hle_int

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

private theorem lt_add_of_pos_right {a b : Q} (hb : zero < b) : a < a + b := by
  show a.num * ((a.den * b.den : Nat) : Int) <
       (a.num * (b.den : Int) + b.num * (a.den : Int)) * (a.den : Int)
  rw [cast_mul_nat, Int.add_mul]
  have hba : 0 < b.num * (a.den : Int) * (a.den : Int) :=
    int_mul_pos (int_mul_pos (zero_lt_iff.mp hb) (den_int_pos a)) (den_int_pos a)
  have heq : a.num * ((a.den : Int) * (b.den : Int)) = a.num * (b.den : Int) * (a.den : Int) := by ac_rfl
  omega

/-- Exact identity for geometric partial sum: `∑_{j=0}^{m-1} 1/2^j + 2/2^m ≈ 2`. -/
theorem geom_half_sum_add_rem (m : Nat) :
    qNatSum m (fun j => unitFrac (2 ^ j) (pow2_pos j)) + mkRat 2 (2 ^ m) (pow2_pos m) ≈ ofNat 2 := by
  induction m with
  | zero =>
    show zero + mkRat 2 1 (pow2_pos 0) ≈ ofNat 2
    exact zero_add (ofNat 2)
  | succ m ih =>
    show (qNatSum m (fun j => unitFrac (2 ^ j) (pow2_pos j)) + unitFrac (2 ^ m) (pow2_pos m)) +
         mkRat 2 (2 ^ (m + 1)) (pow2_pos (m + 1)) ≈ ofNat 2
    have hrem : unitFrac (2 ^ m) (pow2_pos m) + mkRat 2 (2 ^ (m + 1)) (pow2_pos (m + 1)) ≈
        mkRat 2 (2 ^ m) (pow2_pos m) := by
      change ((1 : Int) * ((2 ^ (m + 1) : Nat) : Int) + (2 : Int) * ((2 ^ m : Nat) : Int)) *
              ((2 ^ m : Nat) : Int) =
             (2 : Int) * (((2 ^ m * 2 ^ (m + 1) : Nat) : Int))
      rw [cast_mul_nat, Nat.pow_succ]
      have h2m : ((2 ^ m * 2 : Nat) : Int) = ((2 ^ m : Nat) : Int) * 2 := by
        rw [cast_mul_nat]; rfl
      rw [h2m]
      have hl : (1 : Int) * (((2 ^ m : Nat) : Int) * 2) + 2 * ((2 ^ m : Nat) : Int) =
                (2 : Int) * (((2 ^ m : Nat) : Int) * 2) := by omega
      rw [hl]
      ac_rfl
    have h1 := add_assoc (qNatSum m (fun j => unitFrac (2 ^ j) (pow2_pos j)))
                         (unitFrac (2 ^ m) (pow2_pos m))
                         (mkRat 2 (2 ^ (m + 1)) (pow2_pos (m + 1)))
    have h2 := add_eqv_add (eqv_refl (qNatSum m (fun j => unitFrac (2 ^ j) (pow2_pos j)))) hrem
    exact eqv_trans (eqv_trans h1 h2) ih

/-- Geometric sum strict upper bound: `∑_{j=0}^{m-1} 1 / 2^j < 2`. -/
theorem geom_half_sum_lt_two (m : Nat) :
    qNatSum m (fun j => unitFrac (2 ^ j) (pow2_pos j)) < ofNat 2 := by
  have hpos : zero < mkRat 2 (2 ^ m) (pow2_pos m) := mkRat_pos (pow2_pos m) (by decide)
  exact lt_of_eqv_right (lt_add_of_pos_right hpos) (geom_half_sum_add_rem m)

/-- Exact rational upper bound for Euler's number: `e_hi = 2718281829 / 10^9`. -/
def eHi : Q := mkRat 2718281829 1000000000 (by decide)

private theorem fact_ge_fact_mul_pow2 (m j : Nat) (hm : 1 ≤ m) :
    fact m * 2 ^ j ≤ fact (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ]
    show fact m * 2 ^ (j + 1) ≤ (m + j + 1) * fact (m + j)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (fact m * 2 ^ j) 2]
    have h2 : 2 ≤ m + j + 1 := by omega
    exact Nat.mul_le_mul h2 ih

/-- For ALL `n : Nat`, `∑_{k=0}^{n-1} 1/k! < 2718281829 / 10^9`. -/
theorem sumInvFact_lt_eHi (n : Nat) : sumInvFact n < eHi := by
  by_cases h13 : n ≤ 13
  · have hmono : sumInvFact n ≤ sumInvFact 13 := by
      have hdiff : n + (13 - n) = 13 := Nat.add_sub_cancel' h13
      rw [← hdiff]
      unfold sumInvFact
      have hsp := qNatSum_split n (13 - n) (fun k => unitFrac (fact k) (fact_pos k))
      have hnn : zero ≤ qNatSum (13 - n) (fun j => unitFrac (fact (n + j)) (fact_pos (n + j))) := by
        clear h13 hdiff hsp
        induction (13 - n) with
        | zero => exact le_refl zero
        | succ k ih =>
          exact add_nonneg ih (mkRat_nonneg (fact_pos _) (by decide))
      have hle : qNatSum n (fun k => unitFrac (fact k) (fact_pos k)) + zero ≤
                 qNatSum n (fun k => unitFrac (fact k) (fact_pos k)) +
                 qNatSum (13 - n) (fun j => unitFrac (fact (n + j)) (fact_pos (n + j))) :=
        add_le_add (le_refl _) hnn
      exact le_of_eqv_left (eqv_symm (add_zero _)) (le_of_eqv_right hle (eqv_symm hsp))
    have h13_lt : sumInvFact 13 < eHi := by decide
    exact lt_of_le_of_lt hmono h13_lt
  · have hge : 13 ≤ n := by omega
    have hdiff : 13 + (n - 13) = n := Nat.add_sub_cancel' hge
    rw [← hdiff]
    unfold sumInvFact
    have hsp := qNatSum_split 13 (n - 13) (fun k => unitFrac (fact k) (fact_pos k))
    have htail_le :
        qNatSum (n - 13) (fun j => unitFrac (fact (13 + j)) (fact_pos (13 + j))) ≤
        qNatSum (n - 13) (fun j => unitFrac (2 ^ j) (pow2_pos j) * unitFrac (fact 13) (fact_pos 13)) := by
      apply qNatSum_le
      intro j _
      show unitFrac (fact (13 + j)) (fact_pos (13 + j)) ≤
           unitFrac (2 ^ j) (pow2_pos j) * unitFrac (fact 13) (fact_pos 13)
      change (1 : Int) * ((2 ^ j * fact 13 : Nat) : Int) ≤ (1 * 1 : Int) * ((fact (13 + j) : Nat) : Int)
      simp only [Int.one_mul]
      have hfg := fact_ge_fact_mul_pow2 13 j (by omega)
      rw [Nat.mul_comm (2 ^ j) (fact 13)]
      exact Int.ofNat_le.mpr hfg
    have htail_mul := qNatSum_mul_right (n - 13) (fun j => unitFrac (2 ^ j) (pow2_pos j))
        (unitFrac (fact 13) (fact_pos 13))
    have htail_le2 :
        qNatSum (n - 13) (fun j => unitFrac (fact (13 + j)) (fact_pos (13 + j))) ≤
        qNatSum (n - 13) (fun j => unitFrac (2 ^ j) (pow2_pos j)) * unitFrac (fact 13) (fact_pos 13) :=
      le_of_eqv_right htail_le htail_mul
    have hgeom : qNatSum (n - 13) (fun j => unitFrac (2 ^ j) (pow2_pos j)) ≤ ofNat 2 :=
      le_of_lt (geom_half_sum_lt_two (n - 13))
    have htail_bound :
        qNatSum (n - 13) (fun j => unitFrac (fact (13 + j)) (fact_pos (13 + j))) ≤
        ofNat 2 * unitFrac (fact 13) (fact_pos 13) :=
      le_trans htail_le2 (mul_le_mul_of_nonneg_right hgeom (mkRat_nonneg (fact_pos 13) (by decide)))
    have htot_le :
        qNatSum (13 + (n - 13)) (fun k => unitFrac (fact k) (fact_pos k)) ≤
        sumInvFact 13 + ofNat 2 * unitFrac (fact 13) (fact_pos 13) :=
      le_of_eqv_left hsp (add_le_add (le_refl _) htail_bound)
    have hnum_lt : sumInvFact 13 + ofNat 2 * unitFrac (fact 13) (fact_pos 13) < eHi := by
      decide
    exact lt_of_le_of_lt htot_le hnum_lt

/-- **Universal Rational Euler-$e$ Bound (ALL `d ≥ 1`):**
`((d + 1) / d)^d < 2718281829 / 10^9`. -/
theorem one_add_inv_pow_lt_eHi (d : Nat) (hd : 0 < d) :
    (mkRat ((d + 1 : Nat) : Int) d hd) ^ d < eHi :=
  lt_of_le_of_lt (one_add_inv_pow_le_sumInvFact d hd) (sumInvFact_lt_eHi (d + 1))

/-- **Pure Natural-Number Euler-$e$ Bound (ALL `d ≥ 1`):**
`10^9 * (d + 1)^d < 2718281829 * d^d`. -/
theorem nat_lll_e_bound (d : Nat) (hd : 0 < d) :
    1000000000 * (d + 1) ^ d < 2718281829 * d ^ d := by
  have hq := one_add_inv_pow_lt_eHi d hd
  have hd_pow_pos : 0 < d ^ d := Nat.pow_pos hd
  have hpow : (mkRat ((d + 1 : Nat) : Int) d hd) ^ d ≈
      mkRat (((d + 1) ^ d : Nat) : Int) (d ^ d) hd_pow_pos := by
    have h1 := pow_mkRat ((d + 1 : Nat) : Int) d hd d
    have heq : (((d + 1 : Nat) : Int) ^ d) = (((d + 1) ^ d : Nat) : Int) :=
      (Int.natCast_pow (d + 1) d).symm
    rw [heq] at h1
    exact h1
  have hq2 : mkRat (((d + 1) ^ d : Nat) : Int) (d ^ d) hd_pow_pos < eHi :=
    lt_of_eqv_left (eqv_symm hpow) hq
  have hint : (((d + 1) ^ d : Nat) : Int) * (1000000000 : Int) <
              (2718281829 : Int) * ((d ^ d : Nat) : Int) := hq2
  have hnat : (d + 1) ^ d * 1000000000 < 2718281829 * d ^ d := by omega
  rw [Nat.mul_comm]
  exact hnat

/-- **Pure Natural-Number Classic $4d$ LLL Bound (ALL `d ≥ 1`):**
`(d + 1)^(d + 1) ≤ 4 * d * d^d`. -/
theorem nat_lll_quarter_bound (d : Nat) (hd : 0 < d) :
    (d + 1) ^ (d + 1) ≤ 4 * d * d ^ d := by
  match d with
  | 0 => omega
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    have he := nat_lll_e_bound (k + 3) (by omega)
    have hlt3 : (k + 3 + 1) ^ (k + 3) < 3 * (k + 3) ^ (k + 3) := by
      have h1 : 1000000000 * (k + 3 + 1) ^ (k + 3) < 3000000000 * (k + 3) ^ (k + 3) := by
        have h2 : 2718281829 * (k + 3) ^ (k + 3) ≤ 3000000000 * (k + 3) ^ (k + 3) :=
          Nat.mul_le_mul_right _ (by decide)
        omega
      omega
    have hle3 : (k + 3 + 1) ^ (k + 3) ≤ 3 * (k + 3) ^ (k + 3) := Nat.le_of_lt hlt3
    rw [Nat.pow_succ, Nat.mul_comm ((k + 3 + 1) ^ (k + 3)) (k + 3 + 1)]
    have hmul : (k + 3 + 1) * (k + 3 + 1) ^ (k + 3) ≤ (k + 3 + 1) * (3 * (k + 3) ^ (k + 3)) :=
      Nat.mul_le_mul_left _ hle3
    have hcoef : (k + 3 + 1) * 3 ≤ 4 * (k + 3) := by omega
    have hmul2 : (k + 3 + 1) * (3 * (k + 3) ^ (k + 3)) ≤ (4 * (k + 3)) * (k + 3) ^ (k + 3) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hcoef
    exact Nat.le_trans hmul hmul2

end Q
end LovaszLocalLemma
