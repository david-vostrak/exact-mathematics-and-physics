-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-!
# Exact Choice-Free Rational Arithmetic and Finite Sums (`Init`-only)

Constructive rational numbers `Q` without `Quotient`, `Classical.choice`, or Mathlib.
All equality and order relations are decidable integer cross-multiplication predicates.
-/

namespace UniversalExpander

/-- Exact unnormalized rational number `num / den` with `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace Q

/-- Denominator cast to `Int`. -/
@[inline] def denI (q : Q) : Int := (q.den : Int)

theorem denI_pos (q : Q) : 0 < q.denI := by
  unfold denI
  have h := q.den_pos
  omega

theorem denI_nonneg (q : Q) : 0 ≤ q.denI := by
  have := q.denI_pos
  omega

theorem denI_ne_zero (q : Q) : q.denI ≠ 0 := by
  have := q.denI_pos
  omega

/-- Embedding of `Int` into `Q`. -/
@[inline] def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩

/-- Embedding of `Nat` into `Q`. -/
@[inline] def ofNat (n : Nat) : Q := ofInt (n : Int)

/-- Construct a rational from numerator and positive natural denominator. -/
@[inline] def mkPos (a : Int) (b : Nat) (hb : 0 < b) : Q := ⟨a, b, hb⟩

/-- Zero and one. -/
@[inline] def zero : Q := ofInt 0
@[inline] def one : Q := ofInt 1

/-- Semantic equality on `Q`: `a.num * b.den = b.num * a.den`. -/
def eq (a b : Q) : Prop := a.num * b.denI = b.num * a.denI

/-- Semantic order on `Q`: `a.num * b.den ≤ b.num * a.den`. -/
def le (a b : Q) : Prop := a.num * b.denI ≤ b.num * a.denI

/-- Strict semantic order on `Q`: `a.num * b.den < b.num * a.den`. -/
def lt (a b : Q) : Prop := a.num * b.denI < b.num * a.denI

infix:50 " ≈ " => Q.eq
infix:50 " ≤q " => Q.le
infix:50 " <q " => Q.lt

instance instDecidableEqRel (a b : Q) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * b.denI = b.num * a.denI))

instance instDecidableLeRel (a b : Q) : Decidable (a ≤q b) :=
  inferInstanceAs (Decidable (a.num * b.denI ≤ b.num * a.denI))

instance instDecidableLtRel (a b : Q) : Decidable (a <q b) :=
  inferInstanceAs (Decidable (a.num * b.denI < b.num * a.denI))

/-- Addition on `Q`. -/
def add (a b : Q) : Q :=
  ⟨a.num * b.denI + b.num * a.denI, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Negation on `Q`. -/
def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

/-- Subtraction on `Q`. -/
def sub (a b : Q) : Q := add a (neg b)

/-- Multiplication on `Q`. -/
def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Square on `Q`. -/
def sq (a : Q) : Q := mul a a

/-- Absolute value on `Q`. -/
def abs (a : Q) : Q := if 0 ≤ a.num then a else neg a

/-- Maximum of two rationals. -/
def max (a b : Q) : Q := if a ≤q b then b else a

/-- Minimum of two rationals. -/
def min (a b : Q) : Q := if a ≤q b then a else b

instance : Zero Q := ⟨zero⟩
instance : One Q := ⟨one⟩
instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : OfNat Q n := ⟨ofNat n⟩

/-! ### Clean Field-Accessor Lemmas (Preventing `Int.add` Unfolding) -/

@[simp] theorem zero_num : (0 : Q).num = 0 := rfl
@[simp] theorem zero_denI : (0 : Q).denI = 1 := rfl
@[simp] theorem one_num : (1 : Q).num = 1 := rfl
@[simp] theorem one_denI : (1 : Q).denI = 1 := rfl
@[simp] theorem ofInt_num (z : Int) : (ofInt z).num = z := rfl
@[simp] theorem ofInt_denI (z : Int) : (ofInt z).denI = 1 := rfl
@[simp] theorem ofNat_num (n : Nat) : (ofNat n).num = (n : Int) := rfl
@[simp] theorem ofNat_denI (n : Nat) : (ofNat n).denI = 1 := rfl
@[simp] theorem add_num (a b : Q) : (a + b).num = a.num * b.denI + b.num * a.denI := rfl
@[simp] theorem add_denI (a b : Q) : (a + b).denI = a.denI * b.denI := Int.natCast_mul _ _
@[simp] theorem neg_num (a : Q) : (-a).num = -a.num := rfl
@[simp] theorem neg_denI (a : Q) : (-a).denI = a.denI := rfl
@[simp] theorem sub_num (a b : Q) : (a - b).num = a.num * b.denI + (-b.num) * a.denI := rfl
@[simp] theorem sub_denI (a b : Q) : (a - b).denI = a.denI * b.denI := Int.natCast_mul _ _
@[simp] theorem mul_num (a b : Q) : (a * b).num = a.num * b.num := rfl
@[simp] theorem mul_denI (a b : Q) : (a * b).denI = a.denI * b.denI := Int.natCast_mul _ _

/-! ### Helper Integer Multiplication-Order Lemmas -/

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right h hc

theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := Int.mul_le_mul_of_nonneg_left h hc

theorem int_mul_lt_mul_of_pos_right {a b c : Int} (h : a < b) (hc : 0 < c) :
    a * c < b * c := Int.mul_lt_mul_of_pos_right h hc

theorem int_mul_lt_mul_of_pos_left {a b c : Int} (h : a < b) (hc : 0 < c) :
    c * a < c * b := Int.mul_lt_mul_of_pos_left h hc

theorem int_le_of_mul_le_mul_right {a b c : Int} (h : a * c ≤ b * c) (hc : 0 < c) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hlt hc
    omega

theorem int_le_of_mul_le_mul_left {a b c : Int} (h : c * a ≤ c * b) (hc : 0 < c) :
    a ≤ b := by
  rw [Int.mul_comm c a, Int.mul_comm c b] at h
  exact int_le_of_mul_le_mul_right h hc

theorem int_lt_of_mul_lt_mul_right {a b c : Int} (h : a * c < b * c) (hc : 0 < c) :
    a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have hmul : b * c ≤ a * c := Int.mul_le_mul_of_nonneg_right hle (by omega)
    omega

theorem int_eq_of_mul_eq_mul_right {a b c : Int} (h : a * c = b * c) (hc : c ≠ 0) :
    a = b := Int.eq_of_mul_eq_mul_right hc h

theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb

theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : (-a) * (-a) = a * a := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h3]
    exact Int.mul_nonneg h2 h2

theorem int_sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : 0 < a * a := by
  by_cases h : 0 < a
  · exact Int.mul_pos h h
  · have h2 : 0 < -a := by omega
    have h3 : (-a) * (-a) = a * a := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h3]
    exact Int.mul_pos h2 h2

/-! ### Equivalence and Order Axioms on `Q` -/

theorem eq_refl (a : Q) : a ≈ a := rfl

theorem eq_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eq_trans {a b c : Q} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold eq at *
  have h1 : (a.num * c.denI) * b.denI = (c.num * a.denI) * b.denI := by
    calc (a.num * c.denI) * b.denI
        = (a.num * b.denI) * c.denI := by ac_rfl
      _ = (b.num * a.denI) * c.denI := by rw [hab]
      _ = (b.num * c.denI) * a.denI := by ac_rfl
      _ = (c.num * b.denI) * a.denI := by rw [hbc]
      _ = (c.num * a.denI) * b.denI := by ac_rfl
  exact int_eq_of_mul_eq_mul_right h1 b.denI_ne_zero

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _

theorem le_of_eq {a b : Q} (h : a ≈ b) : a ≤q b := by
  unfold eq at h; unfold le; omega

theorem le_antisymm {a b : Q} (h1 : a ≤q b) (h2 : b ≤q a) : a ≈ b := by
  unfold le at h1 h2; unfold eq; omega

theorem le_trans {a b c : Q} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold le at *
  have h1 : (a.num * c.denI) * b.denI ≤ (c.num * a.denI) * b.denI := by
    calc (a.num * c.denI) * b.denI
        = (a.num * b.denI) * c.denI := by ac_rfl
      _ ≤ (b.num * a.denI) * c.denI := int_mul_le_mul_of_nonneg_right hab c.denI_nonneg
      _ = (b.num * c.denI) * a.denI := by ac_rfl
      _ ≤ (c.num * b.denI) * a.denI := int_mul_le_mul_of_nonneg_right hbc a.denI_nonneg
      _ = (c.num * a.denI) * b.denI := by ac_rfl
  exact int_le_of_mul_le_mul_right h1 b.denI_pos

theorem le_total (a b : Q) : a ≤q b ∨ b ≤q a := by
  unfold le; omega

theorem le_of_lt {a b : Q} (h : a <q b) : a ≤q b := by
  unfold lt at h; unfold le; omega

theorem lt_or_le (a b : Q) : a <q b ∨ b ≤q a := by
  unfold lt le; omega

theorem not_lt_of_le {a b : Q} (h : a ≤q b) : ¬ (b <q a) := by
  unfold lt le at *; omega

theorem lt_of_lt_of_le {a b c : Q} (hab : a <q b) (hbc : b ≤q c) : a <q c := by
  unfold lt le at *
  have h1 : (a.num * c.denI) * b.denI < (c.num * a.denI) * b.denI := by
    calc (a.num * c.denI) * b.denI
        = (a.num * b.denI) * c.denI := by ac_rfl
      _ < (b.num * a.denI) * c.denI := int_mul_lt_mul_of_pos_right hab c.denI_pos
      _ = (b.num * c.denI) * a.denI := by ac_rfl
      _ ≤ (c.num * b.denI) * a.denI := int_mul_le_mul_of_nonneg_right hbc a.denI_nonneg
      _ = (c.num * a.denI) * b.denI := by ac_rfl
  exact int_lt_of_mul_lt_mul_right h1 b.denI_pos

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤q b) (hbc : b <q c) : a <q c := by
  unfold lt le at *
  have h1 : (a.num * c.denI) * b.denI < (c.num * a.denI) * b.denI := by
    calc (a.num * c.denI) * b.denI
        = (a.num * b.denI) * c.denI := by ac_rfl
      _ ≤ (b.num * a.denI) * c.denI := int_mul_le_mul_of_nonneg_right hab c.denI_nonneg
      _ = (b.num * c.denI) * a.denI := by ac_rfl
      _ < (c.num * b.denI) * a.denI := int_mul_lt_mul_of_pos_right hbc a.denI_pos
      _ = (c.num * a.denI) * b.denI := by ac_rfl
  exact int_lt_of_mul_lt_mul_right h1 b.denI_pos

theorem le_congr {a a' b b' : Q} (ha : a ≈ a') (hb : b ≈ b') (h : a ≤q b) : a' ≤q b' :=
  le_trans (le_of_eq (eq_symm ha)) (le_trans h (le_of_eq hb))

theorem lt_congr {a a' b b' : Q} (ha : a ≈ a') (hb : b ≈ b') (h : a <q b) : a' <q b' :=
  lt_of_le_of_lt (le_of_eq (eq_symm ha)) (lt_of_lt_of_le h (le_of_eq hb))

instance : Trans Q.eq Q.eq Q.eq := ⟨Q.eq_trans⟩
instance : Trans Q.le Q.le Q.le := ⟨Q.le_trans⟩
instance : Trans Q.eq Q.le Q.le := ⟨fun h1 h2 => Q.le_trans (Q.le_of_eq h1) h2⟩
instance : Trans Q.le Q.eq Q.le := ⟨fun h1 h2 => Q.le_trans h1 (Q.le_of_eq h2)⟩
instance : Trans Q.lt Q.le Q.lt := ⟨Q.lt_of_lt_of_le⟩
instance : Trans Q.le Q.lt Q.lt := ⟨Q.lt_of_le_of_lt⟩
instance : Trans Q.eq Q.lt Q.lt := ⟨fun h1 h2 => Q.lt_of_le_of_lt (Q.le_of_eq h1) h2⟩
instance : Trans Q.lt Q.eq Q.lt := ⟨fun h1 h2 => Q.lt_of_lt_of_le h1 (Q.le_of_eq h2)⟩

theorem nonneg_iff (a : Q) : (0 : Q) ≤q a ↔ 0 ≤ a.num := by
  unfold le; simp only [zero_num, zero_denI, Int.zero_mul, Int.mul_one]

theorem pos_iff (a : Q) : (0 : Q) <q a ↔ 0 < a.num := by
  unfold lt; simp only [zero_num, zero_denI, Int.zero_mul, Int.mul_one]

theorem eq_zero_iff (a : Q) : a ≈ (0 : Q) ↔ a.num = 0 := by
  unfold eq; simp only [zero_num, zero_denI, Int.zero_mul, Int.mul_one]

/-! ### Ring Identities (up to `≈`) -/

theorem add_comm (a b : Q) : a + b ≈ b + a := by
  unfold eq; simp only [add_num, add_denI]
  rw [Int.add_comm, Int.mul_comm b.denI a.denI]

theorem add_assoc (a b c : Q) : (a + b) + c ≈ a + (b + c) := by
  unfold eq; simp only [add_num, add_denI]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have e1 : a.num * b.denI * c.denI * (a.denI * (b.denI * c.denI)) =
            a.num * (b.denI * c.denI) * (a.denI * b.denI * c.denI) := by ac_rfl
  have e2 : b.num * a.denI * c.denI * (a.denI * (b.denI * c.denI)) =
            b.num * c.denI * a.denI * (a.denI * b.denI * c.denI) := by ac_rfl
  have e3 : c.num * (a.denI * b.denI) * (a.denI * (b.denI * c.denI)) =
            c.num * b.denI * a.denI * (a.denI * b.denI * c.denI) := by ac_rfl
  rw [e1, e2, e3, Int.add_assoc]

theorem add_zero (a : Q) : a + 0 ≈ a := by
  unfold eq; simp only [add_num, add_denI, zero_num, zero_denI, Int.mul_one, Int.zero_mul, Int.add_zero]

theorem zero_add (a : Q) : 0 + a ≈ a := eq_trans (add_comm 0 a) (add_zero a)

theorem add_neg (a : Q) : a + (-a) ≈ 0 := by
  unfold eq; simp only [add_num, add_denI, neg_num, neg_denI, zero_num, zero_denI, Int.neg_mul]
  omega

theorem neg_add_self (a : Q) : (-a) + a ≈ 0 := eq_trans (add_comm (-a) a) (add_neg a)

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem sub_self (a : Q) : a - a ≈ 0 := add_neg a

theorem neg_neg (a : Q) : -(-a) ≈ a := by
  unfold eq; simp only [neg_num, neg_denI, Int.neg_neg]

theorem add_congr {a a' b b' : Q} (ha : a ≈ a') (hb : b ≈ b') : a + b ≈ a' + b' := by
  unfold eq at *; simp only [add_num, add_denI]
  rw [Int.add_mul, Int.add_mul]
  have t1 : a.num * b.denI * (a'.denI * b'.denI) = (a.num * a'.denI) * (b.denI * b'.denI) := by ac_rfl
  have t2 : b.num * a.denI * (a'.denI * b'.denI) = (b.num * b'.denI) * (a.denI * a'.denI) := by ac_rfl
  have t3 : a'.num * b'.denI * (a.denI * b.denI) = (a'.num * a.denI) * (b.denI * b'.denI) := by ac_rfl
  have t4 : b'.num * a'.denI * (a.denI * b.denI) = (b'.num * b.denI) * (a.denI * a'.denI) := by ac_rfl
  rw [t1, t2, t3, t4, ha, hb]

theorem neg_congr {a a' : Q} (ha : a ≈ a') : -a ≈ -a' := by
  unfold eq at *; simp only [neg_num, neg_denI, Int.neg_mul, ha]

theorem sub_congr {a a' b b' : Q} (ha : a ≈ a') (hb : b ≈ b') : a - b ≈ a' - b' :=
  add_congr ha (neg_congr hb)

theorem mul_comm (a b : Q) : a * b ≈ b * a := by
  unfold eq; simp only [mul_num, mul_denI]; ac_rfl

theorem mul_assoc (a b c : Q) : (a * b) * c ≈ a * (b * c) := by
  unfold eq; simp only [mul_num, mul_denI]; ac_rfl

theorem mul_one (a : Q) : a * 1 ≈ a := by
  unfold eq; simp only [mul_num, mul_denI, one_num, one_denI, Int.mul_one]

theorem one_mul (a : Q) : 1 * a ≈ a := eq_trans (mul_comm 1 a) (mul_one a)

theorem mul_zero (a : Q) : a * 0 ≈ 0 := by
  unfold eq; simp only [mul_num, mul_denI, zero_num, zero_denI, Int.mul_zero, Int.zero_mul]

theorem zero_mul (a : Q) : 0 * a ≈ 0 := eq_trans (mul_comm 0 a) (mul_zero a)

theorem mul_congr {a a' b b' : Q} (ha : a ≈ a') (hb : b ≈ b') : a * b ≈ a' * b' := by
  unfold eq at *; simp only [mul_num, mul_denI]
  calc (a.num * b.num) * (a'.denI * b'.denI)
      = (a.num * a'.denI) * (b.num * b'.denI) := by ac_rfl
    _ = (a'.num * a.denI) * (b'.num * b.denI) := by rw [ha, hb]
    _ = (a'.num * b'.num) * (a.denI * b.denI) := by ac_rfl

theorem left_distrib (a b c : Q) : a * (b + c) ≈ a * b + a * c := by
  unfold eq; simp only [mul_num, mul_denI, add_num, add_denI]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem right_distrib (a b c : Q) : (a + b) * c ≈ a * c + b * c :=
  eq_trans (mul_comm (a + b) c)
    (eq_trans (left_distrib c a b) (add_congr (mul_comm c a) (mul_comm c b)))

theorem neg_mul (a b : Q) : (-a) * b ≈ -(a * b) := by
  unfold eq; simp only [mul_num, mul_denI, neg_num, neg_denI, Int.neg_mul]

theorem mul_neg (a b : Q) : a * (-b) ≈ -(a * b) :=
  eq_trans (mul_comm a (-b)) (eq_trans (neg_mul b a) (neg_congr (mul_comm b a)))

theorem left_distrib_sub (a b c : Q) : a * (b - c) ≈ a * b - a * c :=
  eq_trans (left_distrib a b (-c)) (add_congr (eq_refl _) (mul_neg a c))

theorem right_distrib_sub (a b c : Q) : (a - b) * c ≈ a * c - b * c :=
  eq_trans (right_distrib a (-b) c) (add_congr (eq_refl _) (neg_mul b c))

theorem neg_add (a b : Q) : -(a + b) ≈ (-a) + (-b) := by
  unfold eq; simp only [neg_num, neg_denI, add_num, add_denI, Int.neg_add, Int.neg_mul]

theorem neg_sub (a b : Q) : -(a - b) ≈ b - a :=
  eq_trans (neg_add a (-b)) (eq_trans (add_congr (eq_refl _) (neg_neg b)) (add_comm (-a) b))

theorem sub_zero (a : Q) : a - 0 ≈ a := by
  unfold eq; simp only [sub_num, sub_denI, zero_num, zero_denI, Int.mul_one, Int.neg_zero, Int.zero_mul, Int.add_zero]

theorem zero_sub (a : Q) : 0 - a ≈ -a := zero_add (-a)

theorem add_sub_cancel (a b : Q) : (a + b) - b ≈ a :=
  eq_trans (add_assoc a b (-b)) (eq_trans (add_congr (eq_refl a) (add_neg b)) (add_zero a))

theorem sub_add_cancel (a b : Q) : (a - b) + b ≈ a :=
  eq_trans (add_assoc a (-b) b) (eq_trans (add_congr (eq_refl a) (neg_add_self b)) (add_zero a))

theorem add_left_comm (a b c : Q) : a + (b + c) ≈ b + (a + c) :=
  eq_trans (eq_symm (add_assoc a b c)) (eq_trans (add_congr (add_comm a b) (eq_refl c)) (add_assoc b a c))

theorem add_add_add_comm (a b c d : Q) : (a + b) + (c + d) ≈ (a + c) + (b + d) :=
  eq_trans (add_assoc a b (c + d))
    (eq_trans (add_congr (eq_refl a) (add_left_comm b c d)) (eq_symm (add_assoc a c (b + d))))

theorem sub_add_sub_cancel (a b c : Q) : (a - b) + (b - c) ≈ a - c :=
  eq_trans (add_assoc a (-b) (b + (-c)))
    (eq_trans (add_congr (eq_refl a) (eq_trans (eq_symm (add_assoc (-b) b (-c)))
      (eq_trans (add_congr (neg_add_self b) (eq_refl (-c))) (zero_add (-c))))) (eq_refl _))

theorem two_mul (a : Q) : (ofInt 2) * a ≈ a + a := by
  unfold eq; simp only [mul_num, mul_denI, add_num, add_denI, ofInt_num, ofInt_denI, Int.one_mul]
  rw [Int.add_mul]
  have e1 : 2 * a.num * (a.denI * a.denI) = (a.num * a.denI) * a.denI + (a.num * a.denI) * a.denI := by
    have : 2 * a.num = a.num + a.num := by omega
    rw [this, Int.add_mul]
    congr 1 <;> ac_rfl
  exact e1

theorem diff_sq (a b : Q) : (a - b) * (a + b) ≈ a * a - b * b := by
  have h1 : (a - b) * (a + b) ≈ (a * a + a * b) + (-(b * a) + -(b * b)) :=
    eq_trans (right_distrib_sub a b (a + b))
      (eq_trans (sub_congr (left_distrib a a b) (left_distrib b a b))
        (add_congr (eq_refl _) (neg_add (b * a) (b * b))))
  have h2 : (a * a + a * b) + (-(b * a) + -(b * b)) ≈ (a * a + -(b * b)) + (a * b + -(b * a)) :=
    eq_trans (add_assoc (a * a) (a * b) (-(b * a) + -(b * b)))
      (eq_trans (add_congr (eq_refl _)
        (eq_trans (eq_symm (add_assoc (a * b) (-(b * a)) (-(b * b))))
          (add_comm (a * b + -(b * a)) (-(b * b)))))
        (eq_symm (add_assoc (a * a) (-(b * b)) (a * b + -(b * a)))))
  have h3 : a * b + -(b * a) ≈ 0 :=
    eq_trans (add_congr (eq_refl _) (neg_congr (mul_comm b a))) (add_neg (a * b))
  exact eq_trans h1 (eq_trans h2 (eq_trans (add_congr (eq_refl _) h3) (add_zero _)))

theorem sq_sub (a b : Q) : (a - b) * (a - b) ≈ (a * a + b * b) - (ofInt 2) * (a * b) := by
  have h1 : (a - b) * (a - b) ≈ (a * a + -(a * b)) + (-(b * a) + b * b) :=
    eq_trans (right_distrib_sub a b (a - b))
      (eq_trans (sub_congr (left_distrib_sub a a b) (left_distrib_sub b a b))
        (add_congr (eq_refl _)
          (eq_trans (neg_add (b * a) (-(b * b))) (add_congr (eq_refl _) (neg_neg (b * b))))))
  have h2 : (a * a + -(a * b)) + (-(b * a) + b * b) ≈ (a * a + b * b) + (-(a * b) + -(b * a)) :=
    eq_trans (add_add_add_comm (a * a) (-(a * b)) (-(b * a)) (b * b))
      (eq_trans (add_congr (eq_refl _) (add_comm (-(a * b)) (b * b)))
        (eq_trans (add_add_add_comm (a * a) (-(b * a)) (b * b) (-(a * b)))
          (add_congr (eq_refl _) (add_comm (-(b * a)) (-(a * b))))))
  have h3 : -(a * b) + -(b * a) ≈ -((ofInt 2) * (a * b)) :=
    eq_trans (add_congr (eq_refl _) (neg_congr (mul_comm b a)))
      (eq_trans (eq_symm (neg_add (a * b) (a * b))) (neg_congr (eq_symm (two_mul (a * b)))))
  exact eq_trans h1 (eq_trans h2 (add_congr (eq_refl _) h3))

theorem sq_add (a b : Q) : (a + b) * (a + b) ≈ (a * a + b * b) + (ofInt 2) * (a * b) := by
  have h1 : (a + b) * (a + b) ≈ (a * a + a * b) + (b * a + b * b) :=
    eq_trans (right_distrib a b (a + b)) (add_congr (left_distrib a a b) (left_distrib b a b))
  have h2 : (a * a + a * b) + (b * a + b * b) ≈ (a * a + b * b) + (a * b + b * a) :=
    eq_trans (add_add_add_comm (a * a) (a * b) (b * a) (b * b))
      (eq_trans (add_congr (eq_refl _) (add_comm (a * b) (b * b)))
        (eq_trans (add_add_add_comm (a * a) (b * a) (b * b) (a * b))
          (add_congr (eq_refl _) (add_comm (b * a) (a * b)))))
  have h3 : a * b + b * a ≈ (ofInt 2) * (a * b) :=
    eq_trans (add_congr (eq_refl _) (mul_comm b a)) (eq_symm (two_mul (a * b)))
  exact eq_trans h1 (eq_trans h2 (add_congr (eq_refl _) h3))

/-! ### Order Compatibility with Arithmetic -/

theorem sub_nonneg_iff (a b : Q) : (0 : Q) ≤q (b - a) ↔ a ≤q b := by
  unfold le; simp only [zero_num, zero_denI, sub_num, sub_denI, Int.zero_mul, Int.mul_one, Int.neg_mul]
  constructor <;> intro h <;> omega

theorem sub_nonneg_of_le {a b : Q} (h : a ≤q b) : (0 : Q) ≤q (b - a) :=
  (sub_nonneg_iff a b).2 h

theorem le_of_sub_nonneg {a b : Q} (h : (0 : Q) ≤q (b - a)) : a ≤q b :=
  (sub_nonneg_iff a b).1 h

theorem add_le_add {a b c d : Q} (h1 : a ≤q b) (h2 : c ≤q d) : a + c ≤q b + d := by
  unfold le at *; simp only [add_num, add_denI]
  have ha : (a.num * b.denI) * (c.denI * d.denI) ≤ (b.num * a.denI) * (c.denI * d.denI) :=
    int_mul_le_mul_of_nonneg_right h1 (int_mul_nonneg c.denI_nonneg d.denI_nonneg)
  have hc : (c.num * d.denI) * (a.denI * b.denI) ≤ (d.num * c.denI) * (a.denI * b.denI) :=
    int_mul_le_mul_of_nonneg_right h2 (int_mul_nonneg a.denI_nonneg b.denI_nonneg)
  rw [Int.add_mul, Int.add_mul]
  have e1 : a.num * c.denI * (b.denI * d.denI) = (a.num * b.denI) * (c.denI * d.denI) := by ac_rfl
  have e2 : c.num * a.denI * (b.denI * d.denI) = (c.num * d.denI) * (a.denI * b.denI) := by ac_rfl
  have e3 : b.num * d.denI * (a.denI * c.denI) = (b.num * a.denI) * (c.denI * d.denI) := by ac_rfl
  have e4 : d.num * b.denI * (a.denI * c.denI) = (d.num * c.denI) * (a.denI * b.denI) := by ac_rfl
  rw [e1, e2, e3, e4]; omega

theorem add_le_add_left {a b : Q} (h : a ≤q b) (c : Q) : c + a ≤q c + b :=
  add_le_add (le_refl c) h

theorem add_le_add_right {a b : Q} (h : a ≤q b) (c : Q) : a + c ≤q b + c :=
  add_le_add h (le_refl c)

theorem neg_le_neg {a b : Q} (h : a ≤q b) : -b ≤q -a := by
  unfold le at *; simp only [neg_num, neg_denI, Int.neg_mul]; omega

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤q b) (hc : (0 : Q) ≤q c) :
    c * a ≤q c * b := by
  have hc' : 0 ≤ c.num := (nonneg_iff c).1 hc
  unfold le at *; simp only [mul_num, mul_denI]
  have h1 : (a.num * b.denI) * (c.num * c.denI) ≤ (b.num * a.denI) * (c.num * c.denI) :=
    int_mul_le_mul_of_nonneg_right h (int_mul_nonneg hc' c.denI_nonneg)
  have e1 : (c.num * a.num) * (c.denI * b.denI) = (a.num * b.denI) * (c.num * c.denI) := by ac_rfl
  have e2 : (c.num * b.num) * (c.denI * a.denI) = (b.num * a.denI) * (c.num * c.denI) := by ac_rfl
  rw [e1, e2]; exact h1

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤q b) (hc : (0 : Q) ≤q c) :
    a * c ≤q b * c :=
  le_congr (mul_comm c a) (mul_comm c b) (mul_le_mul_of_nonneg_left h hc)

theorem mul_nonneg {a b : Q} (ha : (0 : Q) ≤q a) (hb : (0 : Q) ≤q b) : (0 : Q) ≤q a * b := by
  rw [nonneg_iff] at *; exact int_mul_nonneg ha hb

theorem mul_pos {a b : Q} (ha : (0 : Q) <q a) (hb : (0 : Q) <q b) : (0 : Q) <q a * b := by
  rw [pos_iff] at *; exact int_mul_pos ha hb

theorem add_nonneg {a b : Q} (ha : (0 : Q) ≤q a) (hb : (0 : Q) ≤q b) : (0 : Q) ≤q a + b :=
  le_congr (add_zero 0) (eq_refl _) (add_le_add ha hb)

theorem sq_nonneg (a : Q) : (0 : Q) ≤q a * a := by
  rw [nonneg_iff]; exact int_sq_nonneg a.num

theorem sq_pos_of_pos {a : Q} (ha : (0 : Q) <q a) : (0 : Q) <q a * a :=
  mul_pos ha ha

theorem le_of_mul_le_mul_left {a b c : Q} (h : c * a ≤q c * b) (hc : (0 : Q) <q c) :
    a ≤q b := by
  have hc' : 0 < c.num := (pos_iff c).1 hc
  unfold le at *; simp only [mul_num, mul_denI] at h
  have e1 : (c.num * a.num) * (c.denI * b.denI) = (a.num * b.denI) * (c.num * c.denI) := by ac_rfl
  have e2 : (c.num * b.num) * (c.denI * a.denI) = (b.num * a.denI) * (c.num * c.denI) := by ac_rfl
  rw [e1, e2] at h
  exact int_le_of_mul_le_mul_right h (int_mul_pos hc' c.denI_pos)

theorem le_of_mul_le_mul_right {a b c : Q} (h : a * c ≤q b * c) (hc : (0 : Q) <q c) :
    a ≤q b :=
  le_of_mul_le_mul_left (le_congr (mul_comm a c) (mul_comm b c) h) hc

theorem sq_le_sq_of_nonneg {a b : Q} (ha : (0 : Q) ≤q a) (h : a ≤q b) :
    a * a ≤q b * b :=
  le_trans (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_right h (le_trans ha h))

theorem sq_add_le_two_mul_sq_add_sq (a b : Q) :
    (a + b) * (a + b) ≤q (ofInt 2) * (a * a + b * b) := by
  have hsum : (a + b) * (a + b) + (a - b) * (a - b) ≈ (ofInt 2) * (a * a + b * b) := by
    have h1 := add_congr (sq_add a b) (sq_sub a b)
    have h2 : ((a * a + b * b) + (ofInt 2) * (a * b)) + ((a * a + b * b) - (ofInt 2) * (a * b))
        ≈ (a * a + b * b) + (a * a + b * b) := by
      have s1 := add_add_add_comm (a * a + b * b) ((ofInt 2) * (a * b)) (a * a + b * b) (-((ofInt 2) * (a * b)))
      exact eq_trans s1 (eq_trans (add_congr (eq_refl _) (add_neg _)) (add_zero _))
    exact eq_trans h1 (eq_trans h2 (eq_symm (two_mul (a * a + b * b))))
  have hle : (a + b) * (a + b) + 0 ≤q (a + b) * (a + b) + (a - b) * (a - b) :=
    add_le_add_left (sq_nonneg (a - b)) _
  exact le_congr (add_zero _) hsum hle

theorem ofInt_add (a b : Int) : ofInt (a + b) ≈ ofInt a + ofInt b := by
  unfold eq; simp only [add_num, add_denI, ofInt_num, ofInt_denI, Int.mul_one]

theorem ofInt_mul (a b : Int) : ofInt (a * b) ≈ ofInt a * ofInt b := by
  unfold eq; simp only [mul_num, mul_denI, ofInt_num, ofInt_denI, Int.mul_one]

theorem ofInt_sub (a b : Int) : ofInt (a - b) ≈ ofInt a - ofInt b := by
  unfold eq; simp only [sub_num, sub_denI, ofInt_num, ofInt_denI, Int.mul_one]; omega

theorem ofInt_neg (a : Int) : ofInt (-a) ≈ -(ofInt a) := by
  unfold eq; simp only [neg_num, neg_denI, ofInt_num, ofInt_denI]

theorem ofInt_le {a b : Int} : ofInt a ≤q ofInt b ↔ a ≤ b := by
  unfold le; simp only [ofInt_num, ofInt_denI, Int.mul_one]

theorem ofInt_lt {a b : Int} : ofInt a <q ofInt b ↔ a < b := by
  unfold lt; simp only [ofInt_num, ofInt_denI, Int.mul_one]

theorem ofInt_eq {a b : Int} : ofInt a ≈ ofInt b ↔ a = b := by
  unfold eq; simp only [ofInt_num, ofInt_denI, Int.mul_one]

theorem abs_nonneg (a : Q) : (0 : Q) ≤q a.abs := by
  unfold abs
  split
  · rename_i h; exact (nonneg_iff a).2 h
  · rename_i h; rw [nonneg_iff]; change 0 ≤ -a.num; omega

theorem abs_sq (a : Q) : a.abs * a.abs ≈ a * a := by
  unfold abs
  split
  · exact eq_refl _
  · exact eq_trans (neg_mul a (-a)) (eq_trans (neg_congr (mul_neg a a)) (neg_neg (a * a)))

theorem le_abs_self (a : Q) : a ≤q a.abs := by
  unfold abs
  split
  · exact le_refl a
  · rename_i h
    unfold le; change a.num * a.denI ≤ (-a.num) * a.denI
    exact int_mul_le_mul_of_nonneg_right (by omega) a.denI_nonneg

theorem neg_le_abs_self (a : Q) : -a ≤q a.abs := by
  unfold abs
  split
  · rename_i h
    unfold le; change (-a.num) * a.denI ≤ a.num * a.denI
    exact int_mul_le_mul_of_nonneg_right (by omega) a.denI_nonneg
  · exact le_refl (-a)

theorem abs_eq_self_of_nonneg {a : Q} (h : (0 : Q) ≤q a) : a.abs ≈ a := by
  have h' : 0 ≤ a.num := (nonneg_iff a).1 h
  unfold abs; simp only [h', ite_true]; exact eq_refl a

theorem abs_eq_neg_of_nonpos {a : Q} (h : a ≤q (0 : Q)) : a.abs ≈ -a := by
  have h' : a.num ≤ 0 := by
    unfold le at h; simp only [zero_num, zero_denI, Int.mul_one, Int.zero_mul] at h; omega
  unfold abs
  by_cases h0 : 0 ≤ a.num
  · have hzero : a.num = 0 := by omega
    simp only [h0, ite_true]; unfold eq; simp only [neg_num, neg_denI, hzero, Int.zero_mul, Int.neg_zero]
  · simp only [h0, ite_false]; exact eq_refl (-a)

theorem max_le_left (a b : Q) : a ≤q Q.max a b := by
  unfold Q.max
  by_cases h : a ≤q b
  · simp only [h, ite_true]
  · simp only [h, ite_false]; exact le_refl a

theorem max_le_right (a b : Q) : b ≤q Q.max a b := by
  unfold Q.max
  by_cases h : a ≤q b
  · simp only [h, ite_true]; exact le_refl b
  · simp only [h, ite_false]
    cases le_total a b with
    | inl h1 => exact False.elim (h h1)
    | inr h2 => exact h2

theorem max_eq_left {a b : Q} (h : b ≤q a) : Q.max a b ≈ a := by
  unfold Q.max
  by_cases h2 : a ≤q b
  · simp only [h2, ite_true]; exact le_antisymm h h2
  · simp only [h2, ite_false]; exact eq_refl a

theorem max_eq_right {a b : Q} (h : a ≤q b) : Q.max a b ≈ b := by
  unfold Q.max; simp only [h, ite_true]; exact eq_refl b

theorem add_le_of_le_sub {a b c : Q} (h : a ≤q c - b) : a + b ≤q c :=
  le_congr (eq_refl _) (sub_add_cancel c b) (add_le_add_right h b)

theorem le_sub_of_add_le {a b c : Q} (h : a + b ≤q c) : a ≤q c - b :=
  le_congr (add_sub_cancel a b) (eq_refl _) (add_le_add_right h (-b))

end Q

/-! ### Constructive Finite Sums over `Fin n` -/

/-- Exact finite sum over `Fin n` in `Int`. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f (Fin.last n)

/-- Exact finite sum over `Fin n` in `Q`. -/
def sumFinQ : (n : Nat) → (Fin n → Q) → Q
  | 0, _ => 0
  | n + 1, f => sumFinQ n (fun i => f i.castSucc) + f (Fin.last n)

namespace SumFinInt

theorem ext {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFinInt, ih (fun i => h i.castSucc), h (Fin.last m)]

theorem zero (n : Nat) : sumFinInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumFinInt, ih]

theorem add {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFinInt, ih]; omega

theorem neg {n : Nat} (f : Fin n → Int) :
    sumFinInt n (fun i => -f i) = -sumFinInt n f := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFinInt, ih]; omega

theorem sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun i => f i - g i) = sumFinInt n f - sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFinInt, ih]; omega

theorem mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ m ih => simp only [sumFinInt, ih, Int.mul_add]

theorem mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFinInt n (fun i => f i * c) = sumFinInt n f * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ m ih => simp only [sumFinInt, ih, Int.add_mul]

theorem const (n : Nat) (c : Int) :
    sumFinInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ m ih =>
    simp only [sumFinInt, ih]
    have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

theorem nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumFinInt]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

theorem le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFinInt n f ≤ sumFinInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumFinInt]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

theorem comm {n m : Nat} (f : Fin n → Fin m → Int) :
    sumFinInt n (fun i => sumFinInt m (fun j => f i j)) =
    sumFinInt m (fun j => sumFinInt n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumFinInt]; symm; exact zero m
  | succ k ih => simp only [sumFinInt, ih (fun i j => f i.castSucc j), ← add]

theorem single {n : Nat} (k : Fin n) (c : Int) :
    sumFinInt n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFinInt]
    have hne_last : ∀ i : Fin m, i.castSucc ≠ Fin.last m := fun i h => by
      have hv := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at hv; omega
    cases k using Fin.lastCases with
    | last =>
      have hz : sumFinInt m (fun i : Fin m => if i.castSucc = Fin.last m then c else 0) = 0 := by
        have h1 : sumFinInt m (fun i : Fin m => if i.castSucc = Fin.last m then c else 0) =
            sumFinInt m (fun _ => (0 : Int)) := ext (fun i => by simp [hne_last i])
        rw [h1, zero]
      simp [hz]
    | cast j =>
      have hne : Fin.last m ≠ j.castSucc := (hne_last j).symm
      have hsub : sumFinInt m (fun i : Fin m => if i.castSucc = j.castSucc then c else 0) = c := by
        have heq : sumFinInt m (fun i : Fin m => if i.castSucc = j.castSucc then c else 0) =
            sumFinInt m (fun i : Fin m => if i = j then c else 0) :=
          ext (fun i => by
            have hiff : i.castSucc = j.castSucc ↔ i = j := by
              constructor
              · intro h; exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)
              · intro h; rw [h]
            by_cases hij : i = j
            · simp [hij]
            · have h2 : i.castSucc ≠ j.castSucc := fun h => hij (hiff.1 h)
              simp [hij, h2])
        rw [heq]; exact ih j
      simp [hne, hsub]

/-- Lagrange's identity in exact integers. -/
theorem lagrange_identity {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun i => sumFinInt n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
    2 * (sumFinInt n (fun i => f i * f i) * sumFinInt n (fun j => g j * g j)) -
    2 * (sumFinInt n (fun i => f i * g i) * sumFinInt n (fun j => f j * g j)) := by
  have hexp : ∀ i j,
      (f i * g j - f j * g i) * (f i * g j - f j * g i) =
      (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) - 2 * ((f i * g i) * (f j * g j)) := by
    intro i j
    let a := f i; let b := g j; let c := f j; let d := g i
    change (a * b - c * d) * (a * b - c * d) = (a * a) * (b * b) + (c * c) * (d * d) - 2 * ((a * d) * (c * b))
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : a * b * (a * b) = (a * a) * (b * b) := by ac_rfl
    have t2 : c * d * (c * d) = (c * c) * (d * d) := by ac_rfl
    have t3 : a * b * (c * d) = (a * d) * (c * b) := by ac_rfl
    have t4 : c * d * (a * b) = (a * d) * (c * b) := by ac_rfl
    rw [t1, t2, t3, t4]; omega
  have h1 : sumFinInt n (fun i => sumFinInt n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
      sumFinInt n (fun i => sumFinInt n (fun j => (f i * f i) * (g j * g j))) +
      sumFinInt n (fun i => sumFinInt n (fun j => (f j * f j) * (g i * g i))) -
      sumFinInt n (fun i => sumFinInt n (fun j => 2 * ((f i * g i) * (f j * g j)))) := by
    calc sumFinInt n (fun i => sumFinInt n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i)))
        = sumFinInt n (fun i => sumFinInt n (fun j =>
            ((f i * f i) * (g j * g j) + (f j * f j) * (g i * g i)) - 2 * ((f i * g i) * (f j * g j)))) := by
            apply ext; intro i; apply ext; intro j; exact hexp i j
      _ = sumFinInt n (fun i =>
            (sumFinInt n (fun j => (f i * f i) * (g j * g j)) +
             sumFinInt n (fun j => (f j * f j) * (g i * g i))) -
             sumFinInt n (fun j => 2 * ((f i * g i) * (f j * g j)))) := by
            apply ext; intro i; rw [sub, add]
      _ = _ := by rw [sub, add]
  rw [h1]
  have s1 : sumFinInt n (fun i => sumFinInt n (fun j => (f i * f i) * (g j * g j))) =
      sumFinInt n (fun i => f i * f i) * sumFinInt n (fun j => g j * g j) := by
    rw [ext (fun i => mul_left (f i * f i) (fun j => g j * g j)), mul_right]
  have s2 : sumFinInt n (fun i => sumFinInt n (fun j => (f j * f j) * (g i * g i))) =
      sumFinInt n (fun i => f i * f i) * sumFinInt n (fun j => g j * g j) := by
    rw [comm, ext (fun j => mul_left (f j * f j) (fun i => g i * g i)), mul_right]
  have s3 : sumFinInt n (fun i => sumFinInt n (fun j => 2 * ((f i * g i) * (f j * g j)))) =
      2 * (sumFinInt n (fun i => f i * g i) * sumFinInt n (fun j => f j * g j)) := by
    rw [ext (fun i => mul_left 2 (fun j => (f i * g i) * (f j * g j))), mul_left]
    rw [ext (fun i => mul_left (f i * g i) (fun j => f j * g j)), mul_right]
  rw [s1, s2, s3]; omega

/-- Discrete Cauchy–Schwarz inequality in exact `Int`. -/
theorem cauchy_schwarz {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun i => f i * g i) * sumFinInt n (fun i => f i * g i) ≤
    sumFinInt n (fun i => f i * f i) * sumFinInt n (fun i => g i * g i) := by
  have hnn : 0 ≤ sumFinInt n (fun i => sumFinInt n (fun j =>
      (f i * g j - f j * g i) * (f i * g j - f j * g i))) :=
    nonneg (fun i => nonneg (fun j => Q.int_sq_nonneg _))
  rw [lagrange_identity f g] at hnn; omega

end SumFinInt

namespace SumFinQ

theorem congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i ≈ g i) :
    sumFinQ n f ≈ sumFinQ n g := by
  induction n with
  | zero => exact Q.eq_refl 0
  | succ m ih => simp only [sumFinQ]; exact Q.add_congr (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem zero (n : Nat) : sumFinQ n (fun _ => (0 : Q)) ≈ 0 := by
  induction n with
  | zero => exact Q.eq_refl 0
  | succ m ih => simp only [sumFinQ]; exact Q.eq_trans (Q.add_congr ih (Q.eq_refl 0)) (Q.add_zero 0)

theorem add {n : Nat} (f g : Fin n → Q) :
    sumFinQ n (fun i => f i + g i) ≈ sumFinQ n f + sumFinQ n g := by
  induction n with
  | zero => exact Q.eq_symm (Q.add_zero 0)
  | succ m ih =>
    simp only [sumFinQ]
    exact Q.eq_trans (Q.add_congr (ih (fun i => f i.castSucc) (fun i => g i.castSucc)) (Q.eq_refl _))
      (Q.add_add_add_comm _ _ _ _)

theorem neg {n : Nat} (f : Fin n → Q) :
    sumFinQ n (fun i => -f i) ≈ -sumFinQ n f := by
  induction n with
  | zero =>
    unfold Q.eq; simp only [sumFinQ, Q.neg_num, Q.neg_denI, Q.zero_num, Q.zero_denI, Int.neg_zero]
  | succ m ih =>
    simp only [sumFinQ]
    exact Q.eq_trans (Q.add_congr (ih (fun i => f i.castSucc)) (Q.eq_refl _)) (Q.eq_symm (Q.neg_add _ _))

theorem sub {n : Nat} (f g : Fin n → Q) :
    sumFinQ n (fun i => f i - g i) ≈ sumFinQ n f - sumFinQ n g :=
  Q.eq_trans (add f (fun i => -g i)) (Q.add_congr (Q.eq_refl _) (neg g))

theorem mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    sumFinQ n (fun i => c * f i) ≈ c * sumFinQ n f := by
  induction n with
  | zero => exact Q.eq_symm (Q.mul_zero c)
  | succ m ih =>
    simp only [sumFinQ]
    exact Q.eq_trans (Q.add_congr (ih (fun i => f i.castSucc)) (Q.eq_refl _)) (Q.eq_symm (Q.left_distrib _ _ _))

theorem mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    sumFinQ n (fun i => f i * c) ≈ sumFinQ n f * c :=
  Q.eq_trans (congr (fun i => Q.mul_comm (f i) c)) (Q.eq_trans (mul_left c f) (Q.mul_comm c _))

theorem const (n : Nat) (c : Q) :
    sumFinQ n (fun _ => c) ≈ Q.ofNat n * c := by
  induction n with
  | zero => exact Q.eq_symm (Q.zero_mul c)
  | succ m ih =>
    simp only [sumFinQ]
    have h1 : Q.ofNat (m + 1) ≈ Q.ofNat m + 1 := by
      unfold Q.eq; simp only [Q.ofNat_num, Q.ofNat_denI, Q.add_num, Q.add_denI, Q.one_num, Q.one_denI]; omega
    exact Q.eq_trans (Q.add_congr ih (Q.eq_symm (Q.one_mul c)))
      (Q.eq_trans (Q.eq_symm (Q.right_distrib (Q.ofNat m) 1 c)) (Q.mul_congr (Q.eq_symm h1) (Q.eq_refl c)))

theorem nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, (0 : Q) ≤q f i) :
    (0 : Q) ≤q sumFinQ n f := by
  induction n with
  | zero => exact Q.le_refl 0
  | succ m ih => simp only [sumFinQ]; exact Q.add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem le {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i ≤q g i) :
    sumFinQ n f ≤q sumFinQ n g := by
  induction n with
  | zero => exact Q.le_refl 0
  | succ m ih => simp only [sumFinQ]; exact Q.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem comm {n m : Nat} (f : Fin n → Fin m → Q) :
    sumFinQ n (fun i => sumFinQ m (fun j => f i j)) ≈
    sumFinQ m (fun j => sumFinQ n (fun i => f i j)) := by
  induction n with
  | zero => exact Q.eq_symm (zero m)
  | succ k ih =>
    simp only [sumFinQ]
    exact Q.eq_trans (Q.add_congr (ih (fun i j => f i.castSucc j)) (Q.eq_refl _)) (Q.eq_symm (add _ _))

theorem ofInt_sum {n : Nat} (f : Fin n → Int) :
    Q.ofInt (sumFinInt n f) ≈ sumFinQ n (fun i => Q.ofInt (f i)) := by
  induction n with
  | zero => exact Q.eq_refl 0
  | succ m ih =>
    simp only [sumFinInt, sumFinQ]
    exact Q.eq_trans (Q.ofInt_add _ _) (Q.add_congr (ih (fun i => f i.castSucc)) (Q.eq_refl _))

theorem single {n : Nat} (k : Fin n) (c : Q) :
    sumFinQ n (fun i => if i = k then c else 0) ≈ c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFinQ]
    have hne_last : ∀ i : Fin m, i.castSucc ≠ Fin.last m := fun i h => by
      have hv := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at hv; omega
    cases k using Fin.lastCases with
    | last =>
      have hz : sumFinQ m (fun i : Fin m => if i.castSucc = Fin.last m then c else 0) ≈ 0 :=
        Q.eq_trans (congr (fun i => by simp only [hne_last i, ite_false]; exact Q.eq_refl 0)) (zero m)
      simp only [ite_true]
      exact Q.eq_trans (Q.add_congr hz (Q.eq_refl c)) (Q.zero_add c)
    | cast j =>
      have hne : Fin.last m ≠ j.castSucc := (hne_last j).symm
      have hsub : sumFinQ m (fun i : Fin m => if i.castSucc = j.castSucc then c else 0) ≈ c := by
        have hstep : sumFinQ m (fun i : Fin m => if i.castSucc = j.castSucc then c else 0) ≈
            sumFinQ m (fun i : Fin m => if i = j then c else 0) :=
          congr (fun i => by
            have hiff : i.castSucc = j.castSucc ↔ i = j := by
              constructor
              · intro h; exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)
              · intro h; rw [h]
            by_cases hij : i = j
            · simp only [hij, ite_true]; exact Q.eq_refl _
            · have h2 : i.castSucc ≠ j.castSucc := fun h => hij (hiff.1 h)
              simp only [hij, h2, ite_false]; exact Q.eq_refl _)
        exact Q.eq_trans hstep (ih j)
      simp only [hne, ite_false]
      exact Q.eq_trans (Q.add_congr hsub (Q.eq_refl 0)) (Q.add_zero c)

/-- If a sum of non-negative rationals is zero, every term is zero. -/
theorem eq_zero_of_sum_eq_zero {n : Nat} {f : Fin n → Q}
    (hnn : ∀ i, (0 : Q) ≤q f i) (hsum : sumFinQ n f ≈ 0) :
    ∀ i, f i ≈ 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    simp only [sumFinQ] at hsum
    have hs1 : (0 : Q) ≤q sumFinQ m (fun i => f i.castSucc) := nonneg (fun i => hnn i.castSucc)
    have hs2 : (0 : Q) ≤q f (Fin.last m) := hnn (Fin.last m)
    have hle1 : sumFinQ m (fun i => f i.castSucc) ≤q 0 := by
      have h1 : sumFinQ m (fun i => f i.castSucc) + 0 ≤q sumFinQ m (fun i => f i.castSucc) + f (Fin.last m) :=
        Q.add_le_add_left hs2 _
      exact Q.le_congr (Q.add_zero _) hsum h1
    have hle2 : f (Fin.last m) ≤q 0 := by
      have h1 : 0 + f (Fin.last m) ≤q sumFinQ m (fun i => f i.castSucc) + f (Fin.last m) :=
        Q.add_le_add_right hs1 _
      exact Q.le_congr (Q.zero_add _) hsum h1
    have hz1 : sumFinQ m (fun i => f i.castSucc) ≈ 0 := Q.le_antisymm hle1 hs1
    have hz2 : f (Fin.last m) ≈ 0 := Q.le_antisymm hle2 hs2
    intro i
    cases i using Fin.lastCases with
    | last => exact hz2
    | cast j => exact ih (fun k => hnn k.castSucc) hz1 j

/-- If every term is non-negative and some term is strictly positive, the sum is strictly positive. -/
theorem pos_of_exists_pos {n : Nat} {f : Fin n → Q}
    (hnn : ∀ i, (0 : Q) ≤q f i) (k : Fin n) (hk : (0 : Q) <q f k) :
    (0 : Q) <q sumFinQ n f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFinQ]
    cases k using Fin.lastCases with
    | last =>
      have hs1 : (0 : Q) ≤q sumFinQ m (fun i => f i.castSucc) := nonneg (fun i => hnn i.castSucc)
      have h1 : (0 : Q) + f (Fin.last m) ≤q sumFinQ m (fun i => f i.castSucc) + f (Fin.last m) :=
        Q.add_le_add_right hs1 _
      exact Q.lt_of_lt_of_le hk (Q.le_congr (Q.zero_add _) (Q.eq_refl _) h1)
    | cast j =>
      have hpos : (0 : Q) <q sumFinQ m (fun i => f i.castSucc) :=
        ih (fun i => hnn i.castSucc) j hk
      have hs2 : (0 : Q) ≤q f (Fin.last m) := hnn (Fin.last m)
      have h1 : sumFinQ m (fun i => f i.castSucc) + 0 ≤q sumFinQ m (fun i => f i.castSucc) + f (Fin.last m) :=
        Q.add_le_add_left hs2 _
      exact Q.lt_of_lt_of_le hpos (Q.le_congr (Q.add_zero _) (Q.eq_refl _) h1)

/-- Lagrange's identity in exact `Q`. -/
theorem lagrange_identity {n : Nat} (f g : Fin n → Q) :
    sumFinQ n (fun i => sumFinQ n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) ≈
    (Q.ofInt 2) * (sumFinQ n (fun i => f i * f i) * sumFinQ n (fun j => g j * g j)) -
    (Q.ofInt 2) * (sumFinQ n (fun i => f i * g i) * sumFinQ n (fun j => f j * g j)) := by
  have hexp : ∀ i j,
      (f i * g j - f j * g i) * (f i * g j - f j * g i) ≈
      ((f i * f i) * (g j * g j) + (f j * f j) * (g i * g i)) -
      (Q.ofInt 2) * ((f i * g i) * (f j * g j)) := by
    intro i j
    have hsq := Q.sq_sub (f i * g j) (f j * g i)
    have t1 : (f i * g j) * (f i * g j) ≈ (f i * f i) * (g j * g j) :=
      Q.eq_trans (Q.mul_assoc (f i) (g j) (f i * g j))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc (g j) (f i) (g j)))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm (g j) (f i)) (Q.eq_refl _)) (Q.mul_assoc (f i) (g j) (g j)))))
          (Q.eq_symm (Q.mul_assoc (f i) (f i) (g j * g j))))
    have t2 : (f j * g i) * (f j * g i) ≈ (f j * f j) * (g i * g i) :=
      Q.eq_trans (Q.mul_assoc (f j) (g i) (f j * g i))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc (g i) (f j) (g i)))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm (g i) (f j)) (Q.eq_refl _)) (Q.mul_assoc (f j) (g i) (g i)))))
          (Q.eq_symm (Q.mul_assoc (f j) (f j) (g i * g i))))
    have t3 : (f i * g j) * (f j * g i) ≈ (f i * g i) * (f j * g j) :=
      Q.eq_trans (Q.mul_assoc (f i) (g j) (f j * g i))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _)
          (Q.eq_trans (Q.mul_comm (g j) (f j * g i))
            (Q.eq_trans (Q.mul_assoc (f j) (g i) (g j))
              (Q.mul_congr (Q.eq_refl _) (Q.mul_comm (g i) (g j))))))
          (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc (f j) (g j) (g i))))
            (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm (f j * g j) (g i)))
              (Q.eq_symm (Q.mul_assoc (f i) (g i) (f j * g j))))))
    exact Q.eq_trans hsq (Q.sub_congr (Q.add_congr t1 t2) (Q.mul_congr (Q.eq_refl _) t3))
  have h1 : sumFinQ n (fun i => sumFinQ n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) ≈
      (sumFinQ n (fun i => sumFinQ n (fun j => (f i * f i) * (g j * g j))) +
       sumFinQ n (fun i => sumFinQ n (fun j => (f j * f j) * (g i * g i)))) -
       sumFinQ n (fun i => sumFinQ n (fun j => (Q.ofInt 2) * ((f i * g i) * (f j * g j)))) := by
    have step1 := congr (fun i => congr (fun j => hexp i j))
    have step2 := congr (fun i =>
      Q.eq_trans (sub (fun j => (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i))
                      (fun j => (Q.ofInt 2) * ((f i * g i) * (f j * g j))))
        (Q.sub_congr (add (fun j => (f i * f i) * (g j * g j)) (fun j => (f j * f j) * (g i * g i)))
                     (Q.eq_refl _)))
    have step3 : sumFinQ n (fun i =>
        ((sumFinQ n fun j => f i * f i * (g j * g j)) + sumFinQ n fun j => f j * f j * (g i * g i)) -
        sumFinQ n fun j => Q.ofInt 2 * (f i * g i * (f j * g j))) ≈
        (sumFinQ n (fun i => sumFinQ n (fun j => (f i * f i) * (g j * g j))) +
         sumFinQ n (fun i => sumFinQ n (fun j => (f j * f j) * (g i * g i)))) -
         sumFinQ n (fun i => sumFinQ n (fun j => (Q.ofInt 2) * ((f i * g i) * (f j * g j)))) :=
      Q.eq_trans (sub _ _) (Q.sub_congr (add _ _) (Q.eq_refl _))
    exact Q.eq_trans step1 (Q.eq_trans step2 step3)
  have s1 : sumFinQ n (fun i => sumFinQ n (fun j => (f i * f i) * (g j * g j))) ≈
      sumFinQ n (fun i => f i * f i) * sumFinQ n (fun j => g j * g j) :=
    Q.eq_trans (congr (fun i => mul_left (f i * f i) (fun j => g j * g j))) (mul_right _ _)
  have s2 : sumFinQ n (fun i => sumFinQ n (fun j => (f j * f j) * (g i * g i))) ≈
      sumFinQ n (fun i => f i * f i) * sumFinQ n (fun j => g j * g j) :=
    Q.eq_trans (comm _) (Q.eq_trans (congr (fun j => mul_left (f j * f j) (fun i => g i * g i))) (mul_right _ _))
  have s3 : sumFinQ n (fun i => sumFinQ n (fun j => (Q.ofInt 2) * ((f i * g i) * (f j * g j)))) ≈
      (Q.ofInt 2) * (sumFinQ n (fun i => f i * g i) * sumFinQ n (fun j => f j * g j)) :=
    Q.eq_trans (congr (fun i => mul_left (Q.ofInt 2) (fun j => (f i * g i) * (f j * g j))))
      (Q.eq_trans (mul_left (Q.ofInt 2) _)
        (Q.mul_congr (Q.eq_refl _) (Q.eq_trans (congr (fun i => mul_left (f i * g i) (fun j => f j * g j))) (mul_right _ _))))
  exact Q.eq_trans h1
    (Q.sub_congr (Q.eq_trans (Q.add_congr s1 s2) (Q.eq_symm (Q.two_mul _))) s3)

/-- Discrete Cauchy–Schwarz inequality in exact `Q`. -/
theorem cauchy_schwarz {n : Nat} (f g : Fin n → Q) :
    sumFinQ n (fun i => f i * g i) * sumFinQ n (fun i => f i * g i) ≤q
    sumFinQ n (fun i => f i * f i) * sumFinQ n (fun i => g i * g i) := by
  have hnn : (0 : Q) ≤q sumFinQ n (fun i => sumFinQ n (fun j =>
      (f i * g j - f j * g i) * (f i * g j - f j * g i))) :=
    nonneg (fun i => nonneg (fun j => Q.sq_nonneg _))
  have hle2 : (Q.ofInt 2) * (sumFinQ n (fun i => f i * g i) * sumFinQ n (fun i => f i * g i)) ≤q
              (Q.ofInt 2) * (sumFinQ n (fun i => f i * f i) * sumFinQ n (fun i => g i * g i)) :=
    Q.le_of_sub_nonneg (Q.le_congr (Q.eq_refl 0) (lagrange_identity f g) hnn)
  have h2pos : (0 : Q) <q Q.ofInt 2 := by rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
  exact Q.le_of_mul_le_mul_left hle2 h2pos

/-- Double-sum discrete Cauchy–Schwarz inequality over `Fin n × Fin m` in exact `Q`. -/
theorem cauchy_schwarz2 {n m : Nat} (f g : Fin n → Fin m → Q) :
    sumFinQ n (fun i => sumFinQ m (fun j => f i j * g i j)) *
    sumFinQ n (fun i => sumFinQ m (fun j => f i j * g i j)) ≤q
    sumFinQ n (fun i => sumFinQ m (fun j => f i j * f i j)) *
    sumFinQ n (fun i => sumFinQ m (fun j => g i j * g i j)) := by
  have hnn : (0 : Q) ≤q
      sumFinQ n (fun i => sumFinQ m (fun j =>
        sumFinQ n (fun i' => sumFinQ m (fun j' =>
          (f i j * g i' j' - f i' j' * g i j) * (f i j * g i' j' - f i' j' * g i j))))) :=
    nonneg (fun _ => nonneg (fun _ => nonneg (fun _ => nonneg (fun _ => Q.sq_nonneg _))))
  have hexp : ∀ i j i' j',
      (f i j * g i' j' - f i' j' * g i j) * (f i j * g i' j' - f i' j' * g i j) ≈
      ((f i j * f i j) * (g i' j' * g i' j') + (f i' j' * f i' j') * (g i j * g i j)) -
      (Q.ofInt 2) * ((f i j * g i j) * (f i' j' * g i' j')) := by
    intro i j i' j'
    have hsq := Q.sq_sub (f i j * g i' j') (f i' j' * g i j)
    have t1 : (f i j * g i' j') * (f i j * g i' j') ≈ (f i j * f i j) * (g i' j' * g i' j') :=
      Q.eq_trans (Q.mul_assoc _ _ _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))))
          (Q.eq_symm (Q.mul_assoc _ _ _)))
    have t2 : (f i' j' * g i j) * (f i' j' * g i j) ≈ (f i' j' * f i' j') * (g i j * g i j) :=
      Q.eq_trans (Q.mul_assoc _ _ _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))))
          (Q.eq_symm (Q.mul_assoc _ _ _)))
    have t3 : (f i j * g i' j') * (f i' j' * g i j) ≈ (f i j * g i j) * (f i' j' * g i' j') :=
      Q.eq_trans (Q.mul_assoc _ _ _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _)
          (Q.eq_trans (Q.mul_comm _ _)
            (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)))))
          (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc _ _ _)))
            (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)) (Q.eq_symm (Q.mul_assoc _ _ _)))))
    exact Q.eq_trans hsq (Q.sub_congr (Q.add_congr t1 t2) (Q.mul_congr (Q.eq_refl _) t3))
  have factor2 : ∀ (p q : Fin n → Fin m → Q),
      sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' => p i j * q i' j')))) ≈
      sumFinQ n (fun i => sumFinQ m (fun j => p i j)) * sumFinQ n (fun i' => sumFinQ m (fun j' => q i' j')) := by
    intro p q
    let S := sumFinQ n (fun i' => sumFinQ m (fun j' => q i' j'))
    have h1 : sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' => p i j * q i' j')))) ≈
        sumFinQ n (fun i => sumFinQ m (fun j => p i j * S)) :=
      congr (fun i => congr (fun j =>
        Q.eq_trans (congr (fun i' => mul_left (p i j) (fun j' => q i' j'))) (mul_left (p i j) _)))
    have h2 : sumFinQ n (fun i => sumFinQ m (fun j => p i j * S)) ≈
        sumFinQ n (fun i => sumFinQ m (fun j => p i j)) * S :=
      Q.eq_trans (congr (fun i => mul_right (fun j => p i j) S)) (mul_right _ S)
    exact Q.eq_trans h1 h2
  have factor2_swap : ∀ (p q : Fin n → Fin m → Q),
      sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' => p i' j' * q i j)))) ≈
      sumFinQ n (fun i' => sumFinQ m (fun j' => p i' j')) * sumFinQ n (fun i => sumFinQ m (fun j => q i j)) := by
    intro p q
    let P := sumFinQ n (fun i' => sumFinQ m (fun j' => p i' j'))
    have h1 : sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' => p i' j' * q i j)))) ≈
        sumFinQ n (fun i => sumFinQ m (fun j => P * q i j)) :=
      congr (fun i => congr (fun j =>
        Q.eq_trans (congr (fun i' => mul_right (fun j' => p i' j') (q i j))) (mul_right _ (q i j))))
    have h2 : sumFinQ n (fun i => sumFinQ m (fun j => P * q i j)) ≈
        P * sumFinQ n (fun i => sumFinQ m (fun j => q i j)) :=
      Q.eq_trans (congr (fun i => mul_left P (fun j => q i j))) (mul_left P _)
    exact Q.eq_trans h1 h2
  have split3 : ∀ (u v w : Fin n → Fin m → Fin n → Fin m → Q),
      sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' =>
        (u i j i' j' + v i j i' j') - w i j i' j')))) ≈
      (sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' => u i j i' j')))) +
       sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' => v i j i' j'))))) -
      sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' => w i j i' j')))) := by
    intro u v w
    let U3 := fun i j i' => sumFinQ m (fun j' => u i j i' j')
    let V3 := fun i j i' => sumFinQ m (fun j' => v i j i' j')
    let W3 := fun i j i' => sumFinQ m (fun j' => w i j i' j')
    let U2 := fun i j => sumFinQ n (fun i' => U3 i j i')
    let V2 := fun i j => sumFinQ n (fun i' => V3 i j i')
    let W2 := fun i j => sumFinQ n (fun i' => W3 i j i')
    let U1 := fun i => sumFinQ m (fun j => U2 i j)
    let V1 := fun i => sumFinQ m (fun j => V2 i j)
    let W1 := fun i => sumFinQ m (fun j => W2 i j)
    have s1 : sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' =>
        (u i j i' j' + v i j i' j') - w i j i' j')))) ≈
        sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => (U3 i j i' + V3 i j i') - W3 i j i'))) :=
      congr (fun i => congr (fun j => congr (fun i' =>
        Q.eq_trans (sub (fun j' => u i j i' j' + v i j i' j') (fun j' => w i j i' j'))
          (Q.sub_congr (add (fun j' => u i j i' j') (fun j' => v i j i' j')) (Q.eq_refl _)))))
    have s2 : sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => (U3 i j i' + V3 i j i') - W3 i j i'))) ≈
        sumFinQ n (fun i => sumFinQ m (fun j => (U2 i j + V2 i j) - W2 i j)) :=
      congr (fun i => congr (fun j =>
        Q.eq_trans (sub (fun i' => U3 i j i' + V3 i j i') (fun i' => W3 i j i'))
          (Q.sub_congr (add (fun i' => U3 i j i') (fun i' => V3 i j i')) (Q.eq_refl _))))
    have s3 : sumFinQ n (fun i => sumFinQ m (fun j => (U2 i j + V2 i j) - W2 i j)) ≈
        sumFinQ n (fun i => (U1 i + V1 i) - W1 i) :=
      congr (fun i =>
        Q.eq_trans (sub (fun j => U2 i j + V2 i j) (fun j => W2 i j))
          (Q.sub_congr (add (fun j => U2 i j) (fun j => V2 i j)) (Q.eq_refl _)))
    have s4 : sumFinQ n (fun i => (U1 i + V1 i) - W1 i) ≈
        (sumFinQ n U1 + sumFinQ n V1) - sumFinQ n W1 :=
      Q.eq_trans (sub (fun i => U1 i + V1 i) W1) (Q.sub_congr (add U1 V1) (Q.eq_refl _))
    exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 s4))
  have hlag :
      sumFinQ n (fun i => sumFinQ m (fun j =>
        sumFinQ n (fun i' => sumFinQ m (fun j' =>
          (f i j * g i' j' - f i' j' * g i j) * (f i j * g i' j' - f i' j' * g i j))))) ≈
      (Q.ofInt 2) * (sumFinQ n (fun i => sumFinQ m (fun j => f i j * f i j)) *
                     sumFinQ n (fun i => sumFinQ m (fun j => g i j * g i j))) -
      (Q.ofInt 2) * (sumFinQ n (fun i => sumFinQ m (fun j => f i j * g i j)) *
                     sumFinQ n (fun i => sumFinQ m (fun j => f i j * g i j))) := by
    have s1 := congr (fun i => congr (fun j => congr (fun i' => congr (fun j' => hexp i j i' j'))))
    have hall := Q.eq_trans s1 (split3
      (fun i j i' j' => (f i j * f i j) * (g i' j' * g i' j'))
      (fun i j i' j' => (f i' j' * f i' j') * (g i j * g i j))
      (fun i j i' j' => (Q.ofInt 2) * ((f i j * g i j) * (f i' j' * g i' j'))))
    have f1 := factor2 (fun i j => f i j * f i j) (fun i' j' => g i' j' * g i' j')
    have f2 := factor2_swap (fun i' j' => f i' j' * f i' j') (fun i j => g i j * g i j)
    have f3 : sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' =>
        (Q.ofInt 2) * ((f i j * g i j) * (f i' j' * g i' j')))))) ≈
        (Q.ofInt 2) * (sumFinQ n (fun i => sumFinQ m (fun j => f i j * g i j)) *
                       sumFinQ n (fun i' => sumFinQ m (fun j' => f i' j' * g i' j'))) := by
      let t := fun i j i' j' => (f i j * g i j) * (f i' j' * g i' j')
      have m1 : sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' => (Q.ofInt 2) * t i j i' j')))) ≈
          sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => (Q.ofInt 2) * sumFinQ m (fun j' => t i j i' j')))) :=
        congr (fun i => congr (fun j => congr (fun i' => mul_left (Q.ofInt 2) (fun j' => t i j i' j'))))
      have m2 : sumFinQ n (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => (Q.ofInt 2) * sumFinQ m (fun j' => t i j i' j')))) ≈
          sumFinQ n (fun i => sumFinQ m (fun j => (Q.ofInt 2) * sumFinQ n (fun i' => sumFinQ m (fun j' => t i j i' j')))) :=
        congr (fun i => congr (fun j => mul_left (Q.ofInt 2) (fun i' => sumFinQ m (fun j' => t i j i' j'))))
      have m3 : sumFinQ n (fun i => sumFinQ m (fun j => (Q.ofInt 2) * sumFinQ n (fun i' => sumFinQ m (fun j' => t i j i' j')))) ≈
          sumFinQ n (fun i => (Q.ofInt 2) * sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' => t i j i' j')))) :=
        congr (fun i => mul_left (Q.ofInt 2) (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' => t i j i' j'))))
      have m4 := mul_left (Q.ofInt 2) (fun i => sumFinQ m (fun j => sumFinQ n (fun i' => sumFinQ m (fun j' => t i j i' j'))))
      exact Q.eq_trans m1 (Q.eq_trans m2 (Q.eq_trans m3 (Q.eq_trans m4
        (Q.mul_congr (Q.eq_refl _) (factor2 (fun i j => f i j * g i j) (fun i' j' => f i' j' * g i' j'))))))
    exact Q.eq_trans hall (Q.sub_congr (Q.eq_trans (Q.add_congr f1 f2) (Q.eq_symm (Q.two_mul _))) f3)
  have hle2 := Q.le_of_sub_nonneg (Q.le_congr (Q.eq_refl 0) hlag hnn)
  have h2pos : (0 : Q) <q Q.ofInt 2 := by rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
  exact Q.le_of_mul_le_mul_left hle2 h2pos

end SumFinQ
end UniversalExpander
