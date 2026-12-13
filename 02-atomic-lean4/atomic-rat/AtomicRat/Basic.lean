/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicRat.Basic
---------------
Exact constructive rational arithmetic `Q` (without `Quotient`, without `propext`,
without `Classical.choice`, zero Mathlib), complete ordered-field laws up to
rational equivalence `Q.Eq`, and finite rational summations `sumRange`.
-/

import AtomicRat.IntCore

namespace AtomicRat

open IntCore

/-- Constructive exact rational number `num / den` with strictly positive denominator. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def denInt (q : Q) : Int := Int.ofNat q.den

theorem denInt_pos (q : Q) : (0 : Int) < q.denInt := zofNat_pos q.den_pos

theorem denInt_nonneg (q : Q) : (0 : Int) ≤ q.denInt := zofNat_nonneg q.den

def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_succ 0⟩
def ofNat (n : Nat) : Q := ofInt (Int.ofNat n)
def zero : Q := ofInt 0
def one : Q := ofInt 1
def two : Q := ofInt 2

/-- Rational equivalence: `a.num * b.den = b.num * a.den`. -/
def Eq (a b : Q) : Prop := a.num * b.denInt = b.num * a.denInt

/-- Rational non-strict order: `a.num * b.den ≤ b.num * a.den`. -/
def Le (a b : Q) : Prop := a.num * b.denInt ≤ b.num * a.denInt

/-- Rational strict order: `a.num * b.den < b.num * a.den`. -/
def Lt (a b : Q) : Prop := a.num * b.denInt < b.num * a.denInt

def add (a b : Q) : Q :=
  ⟨a.num * b.denInt + b.num * a.denInt, a.den * b.den, nat_mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, nat_mul_pos a.den_pos b.den_pos⟩

def abs (a : Q) : Q := ⟨zabs a.num, a.den, a.den_pos⟩

def sq (a : Q) : Q := mul a a

def pow (a : Q) : Nat → Q
  | 0 => one
  | k + 1 => mul (pow a k) a

/-- Constructive reciprocal of a strictly positive rational. -/
def invPos (a : Q) (ha : Lt zero a) : Q :=
  ⟨a.denInt,
   match a.num with
   | Int.ofNat n => n
   | Int.negSucc _ => 0,
   by
     have hpos : (0 : Int) < a.num := by
       change (0 : Int) * a.denInt < a.num * (1 : Int) at ha
       rw [zzero_mul, zmul_one] at ha
       exact ha
     cases hnum : a.num with
     | ofNat n =>
       rw [hnum] at hpos
       cases n with
       | zero => exact False.elim (zlt_irrefl 0 hpos)
       | succ k => exact Nat.zero_lt_succ k
     | negSucc k =>
       rw [hnum] at hpos
       have hle : Int.negSucc k ≤ (0 : Int) := by
         apply zle_intro (n := k + 1)
         rw [zzero_sub]; rfl
       exact False.elim (znot_lt_of_ge hle hpos)⟩

def divPos (a b : Q) (hb : Lt zero b) : Q := mul a (invPos b hb)

/-- Constructive reciprocal of any nonzero rational (`¬ Eq a zero`). -/
def invNeZero (a : Q) (ha : ¬ Eq a zero) : Q :=
  match zltOrGe 0 a.num with
  | PSum.inl hpos =>
    invPos a (by
      change (0 : Int) * a.denInt < a.num * (1 : Int)
      rw [zzero_mul, zmul_one]; exact hpos)
  | PSum.inr hle =>
    neg (invPos (neg a) (by
      change (0 : Int) * a.denInt < (-a.num) * (1 : Int)
      rw [zzero_mul, zmul_one]
      cases zltOrGe a.num 0 with
      | inl hlt =>
        have h1 := zneg_lt_neg hlt; rw [zneg_zero] at h1; exact h1
      | inr hge =>
        have hz : a.num = 0 := zle_antisymm hle hge
        exact False.elim (ha (by
          change a.num * (1 : Int) = (0 : Int) * a.denInt
          rw [hz, zzero_mul, zzero_mul]))))

def divNeZero (a b : Q) (hb : ¬ Eq b zero) : Q := mul a (invNeZero b hb)

/-! ### Equivalence, Order, and Helper Lemmas -/

theorem eq_refl (a : Q) : Eq a a := rfl
theorem eq_symm {a b : Q} (h : Eq a b) : Eq b a := _root_.Eq.symm h

theorem eq_trans {a b c : Q} (h1 : Eq a b) (h2 : Eq b c) : Eq a c := by
  apply zeq_of_mul_eq_mul_right (denInt_pos b)
  calc
    a.num * c.denInt * b.denInt
      = a.num * b.denInt * c.denInt := by rw [zmul_assoc, zmul_comm c.denInt b.denInt, ← zmul_assoc]
    _ = b.num * a.denInt * c.denInt := congrArg (· * c.denInt) h1
    _ = b.num * c.denInt * a.denInt := by rw [zmul_assoc, zmul_comm a.denInt c.denInt, ← zmul_assoc]
    _ = c.num * b.denInt * a.denInt := congrArg (· * a.denInt) h2
    _ = c.num * a.denInt * b.denInt := by rw [zmul_assoc, zmul_comm b.denInt a.denInt, ← zmul_assoc]

theorem eq_zero_iff_num_zero {a : Q} : Eq a zero ↔ a.num = 0 := by
  constructor
  · intro h
    change a.num * (1 : Int) = (0 : Int) * a.denInt at h
    rw [zmul_one, zzero_mul] at h
    exact h
  · intro h
    change a.num * (1 : Int) = (0 : Int) * a.denInt
    rw [h, zzero_mul, zzero_mul]

theorem zero_le_iff {a : Q} : Le zero a ↔ (0 : Int) ≤ a.num := by
  constructor
  · intro h
    change (0 : Int) * a.denInt ≤ a.num * (1 : Int) at h
    rw [zzero_mul, zmul_one] at h; exact h
  · intro h
    change (0 : Int) * a.denInt ≤ a.num * (1 : Int)
    rw [zzero_mul, zmul_one]; exact h

theorem zero_lt_iff {a : Q} : Lt zero a ↔ (0 : Int) < a.num := by
  constructor
  · intro h
    change (0 : Int) * a.denInt < a.num * (1 : Int) at h
    rw [zzero_mul, zmul_one] at h; exact h
  · intro h
    change (0 : Int) * a.denInt < a.num * (1 : Int)
    rw [zzero_mul, zmul_one]; exact h

theorem le_refl (a : Q) : Le a a := zle_refl _

theorem le_of_eq {a b : Q} (h : Eq a b) : Le a b := by
  unfold Le; rw [h]; exact zle_refl _

theorem le_trans {a b c : Q} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  apply zle_of_mul_le_mul_right (denInt_pos b)
  have s1 : a.num * c.denInt * b.denInt ≤ b.num * a.denInt * c.denInt := by
    rw [zmul_assoc, zmul_comm c.denInt b.denInt, ← zmul_assoc]
    exact zmul_le_mul_of_nonneg_right h1 (denInt_nonneg c)
  have s2 : b.num * a.denInt * c.denInt ≤ c.num * a.denInt * b.denInt := by
    rw [zmul_assoc, zmul_comm a.denInt c.denInt, ← zmul_assoc]
    have h2' := zmul_le_mul_of_nonneg_right h2 (denInt_nonneg a)
    rw [zmul_assoc c.num b.denInt a.denInt, zmul_comm b.denInt a.denInt, ← zmul_assoc] at h2'
    exact h2'
  exact zle_trans s1 s2

theorem le_antisymm {a b : Q} (h1 : Le a b) (h2 : Le b a) : Eq a b :=
  zle_antisymm h1 h2

theorem le_of_lt {a b : Q} (h : Lt a b) : Le a b := zle_of_lt h

theorem lt_irrefl (a : Q) : ¬ Lt a a := zlt_irrefl _

theorem not_lt_of_ge {a b : Q} (h : Le b a) : ¬ Lt a b := znot_lt_of_ge h

theorem lt_of_le_of_lt {a b c : Q} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  apply zlt_of_mul_lt_mul_right (denInt_pos b)
  have s1 : a.num * c.denInt * b.denInt ≤ b.num * a.denInt * c.denInt := by
    rw [zmul_assoc, zmul_comm c.denInt b.denInt, ← zmul_assoc]
    exact zmul_le_mul_of_nonneg_right h1 (denInt_nonneg c)
  have s2 : b.num * a.denInt * c.denInt < c.num * a.denInt * b.denInt := by
    rw [zmul_assoc, zmul_comm a.denInt c.denInt, ← zmul_assoc]
    have h2' := zmul_lt_mul_of_pos_right h2 (denInt_pos a)
    rw [zmul_assoc c.num b.denInt a.denInt, zmul_comm b.denInt a.denInt, ← zmul_assoc] at h2'
    exact h2'
  exact zlt_of_le_of_lt s1 s2

theorem lt_of_lt_of_le {a b c : Q} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  apply zlt_of_mul_lt_mul_right (denInt_pos b)
  have s1 : a.num * c.denInt * b.denInt < b.num * a.denInt * c.denInt := by
    rw [zmul_assoc, zmul_comm c.denInt b.denInt, ← zmul_assoc]
    exact zmul_lt_mul_of_pos_right h1 (denInt_pos c)
  have s2 : b.num * a.denInt * c.denInt ≤ c.num * a.denInt * b.denInt := by
    rw [zmul_assoc, zmul_comm a.denInt c.denInt, ← zmul_assoc]
    have h2' := zmul_le_mul_of_nonneg_right h2 (denInt_nonneg a)
    rw [zmul_assoc c.num b.denInt a.denInt, zmul_comm b.denInt a.denInt, ← zmul_assoc] at h2'
    exact h2'
  exact zlt_of_lt_of_le s1 s2

theorem lt_trans {a b c : Q} (h1 : Lt a b) (h2 : Lt b c) : Lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

def ltOrGe (a b : Q) : PSum (Lt a b) (Le b a) := zltOrGe (a.num * b.denInt) (b.num * a.denInt)

def eqDec (a b : Q) : PSum (Eq a b) (¬ Eq a b) := zeqDec (a.num * b.denInt) (b.num * a.denInt)

theorem le_congr {a b c d : Q} (hab : Eq a b) (hcd : Eq c d) (h : Le a c) : Le b d :=
  le_trans (le_of_eq (eq_symm hab)) (le_trans h (le_of_eq hcd))

theorem lt_congr {a b c d : Q} (hab : Eq a b) (hcd : Eq c d) (h : Lt a c) : Lt b d :=
  lt_of_lt_of_le (lt_of_le_of_lt (le_of_eq (eq_symm hab)) h) (le_of_eq hcd)

/-! ### Ring Operations & Congruence -/

theorem add_denInt (a b : Q) : (add a b).denInt = a.denInt * b.denInt := rfl
theorem mul_denInt (a b : Q) : (mul a b).denInt = a.denInt * b.denInt := rfl

theorem add_comm (a b : Q) : Eq (add a b) (add b a) := by
  change (a.num * b.denInt + b.num * a.denInt) * (b.denInt * a.denInt) =
         (b.num * a.denInt + a.num * b.denInt) * (a.denInt * b.denInt)
  rw [zadd_comm (a.num * b.denInt) (b.num * a.denInt), zmul_comm a.denInt b.denInt]

theorem add_assoc (a b c : Q) : Eq (add (add a b) c) (add a (add b c)) := by
  unfold Eq add
  change ((a.num * b.denInt + b.num * a.denInt) * c.denInt + c.num * (a.denInt * b.denInt)) *
         (a.denInt * (b.denInt * c.denInt)) =
         (a.num * (b.denInt * c.denInt) + (b.num * c.denInt + c.num * b.denInt) * a.denInt) *
         ((a.denInt * b.denInt) * c.denInt)
  rw [zmul_assoc a.denInt b.denInt c.denInt]
  congr 1
  rw [zadd_mul, zadd_mul, zmul_assoc a.num b.denInt c.denInt,
      zmul_assoc b.num a.denInt c.denInt, zmul_comm a.denInt c.denInt, ← zmul_assoc b.num c.denInt a.denInt,
      zmul_comm a.denInt b.denInt, ← zmul_assoc c.num b.denInt a.denInt,
      zadd_assoc]

theorem zero_add (a : Q) : Eq (add zero a) a := by
  unfold Eq add zero ofInt
  change ((0 : Int) * a.denInt + a.num * (1 : Int)) * a.denInt = a.num * ((1 : Int) * a.denInt)
  rw [zzero_mul, zzero_add, zmul_one, zone_mul]

theorem add_zero (a : Q) : Eq (add a zero) a :=
  eq_trans (add_comm a zero) (zero_add a)

theorem neg_neg (a : Q) : Eq (neg (neg a)) a := by
  unfold Eq neg; rw [zneg_neg]

theorem add_right_neg (a : Q) : Eq (add a (neg a)) zero := by
  unfold Eq add neg zero ofInt
  change (a.num * a.denInt + (-a.num) * a.denInt) * (1 : Int) = (0 : Int) * (a.denInt * a.denInt)
  rw [zneg_mul, zadd_right_neg, zzero_mul, zzero_mul]

theorem add_left_neg (a : Q) : Eq (add (neg a) a) zero :=
  eq_trans (add_comm (neg a) a) (add_right_neg a)

theorem sub_self (a : Q) : Eq (sub a a) zero := add_right_neg a

theorem add_congr {a b c d : Q} (h1 : Eq a b) (h2 : Eq c d) : Eq (add a c) (add b d) := by
  unfold Eq add
  change (a.num * c.denInt + c.num * a.denInt) * (b.denInt * d.denInt) =
         (b.num * d.denInt + d.num * b.denInt) * (a.denInt * c.denInt)
  rw [zadd_mul, zadd_mul]
  have t1 : (a.num * c.denInt) * (b.denInt * d.denInt) = (b.num * d.denInt) * (a.denInt * c.denInt) := by
    calc
      (a.num * c.denInt) * (b.denInt * d.denInt)
        = (a.num * b.denInt) * (c.denInt * d.denInt) := by
            rw [zmul_assoc, ← zmul_assoc c.denInt b.denInt d.denInt, zmul_comm c.denInt b.denInt,
                zmul_assoc b.denInt c.denInt d.denInt, ← zmul_assoc]
      _ = (b.num * a.denInt) * (c.denInt * d.denInt) := congrArg (· * (c.denInt * d.denInt)) h1
      _ = (b.num * d.denInt) * (a.denInt * c.denInt) := by
            rw [zmul_assoc, zmul_comm c.denInt d.denInt, ← zmul_assoc a.denInt d.denInt c.denInt,
                zmul_comm a.denInt d.denInt, zmul_assoc d.denInt a.denInt c.denInt, ← zmul_assoc]
  have t2 : (c.num * a.denInt) * (b.denInt * d.denInt) = (d.num * b.denInt) * (a.denInt * c.denInt) := by
    calc
      (c.num * a.denInt) * (b.denInt * d.denInt)
        = (c.num * d.denInt) * (a.denInt * b.denInt) := by
            rw [zmul_assoc, zmul_comm b.denInt d.denInt, ← zmul_assoc a.denInt d.denInt b.denInt,
                zmul_comm a.denInt d.denInt, zmul_assoc d.denInt a.denInt b.denInt, ← zmul_assoc]
      _ = (d.num * c.denInt) * (a.denInt * b.denInt) := congrArg (· * (a.denInt * b.denInt)) h2
      _ = (d.num * b.denInt) * (a.denInt * c.denInt) := by
            rw [zmul_assoc, zmul_comm a.denInt b.denInt, ← zmul_assoc c.denInt b.denInt a.denInt,
                zmul_comm c.denInt b.denInt, zmul_assoc b.denInt c.denInt a.denInt,
                zmul_comm c.denInt a.denInt, ← zmul_assoc]
  rw [t1, t2]

theorem neg_congr {a b : Q} (h : Eq a b) : Eq (neg a) (neg b) := by
  change (-a.num) * b.denInt = (-b.num) * a.denInt
  rw [zneg_mul, zneg_mul, h]

theorem sub_congr {a b c d : Q} (h1 : Eq a b) (h2 : Eq c d) : Eq (sub a c) (sub b d) :=
  add_congr h1 (neg_congr h2)

theorem neg_add (a b : Q) : Eq (neg (add a b)) (add (neg a) (neg b)) := by
  unfold Eq neg add
  change (-(a.num * b.denInt + b.num * a.denInt)) * (a.denInt * b.denInt) =
         ((-a.num) * b.denInt + (-b.num) * a.denInt) * (a.denInt * b.denInt)
  rw [zneg_add, zneg_mul, zneg_mul]

theorem mul_comm (a b : Q) : Eq (mul a b) (mul b a) := by
  change (a.num * b.num) * (b.denInt * a.denInt) = (b.num * a.num) * (a.denInt * b.denInt)
  rw [zmul_comm a.num b.num, zmul_comm a.denInt b.denInt]

theorem mul_assoc (a b c : Q) : Eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold Eq mul
  change ((a.num * b.num) * c.num) * (a.denInt * (b.denInt * c.denInt)) =
         (a.num * (b.num * c.num)) * ((a.denInt * b.denInt) * c.denInt)
  rw [zmul_assoc a.num b.num c.num, zmul_assoc a.denInt b.denInt c.denInt]

theorem one_mul (a : Q) : Eq (mul one a) a := by
  unfold Eq mul one ofInt
  change ((1 : Int) * a.num) * a.denInt = a.num * ((1 : Int) * a.denInt)
  rw [zone_mul, zone_mul]

theorem mul_one (a : Q) : Eq (mul a one) a :=
  eq_trans (mul_comm a one) (one_mul a)

theorem zero_mul (a : Q) : Eq (mul zero a) zero := by
  unfold Eq mul zero ofInt
  change ((0 : Int) * a.num) * (1 : Int) = (0 : Int) * ((1 : Int) * a.denInt)
  rw [zzero_mul, zzero_mul, zzero_mul]

theorem mul_zero (a : Q) : Eq (mul a zero) zero :=
  eq_trans (mul_comm a zero) (zero_mul a)

theorem mul_congr {a b c d : Q} (h1 : Eq a b) (h2 : Eq c d) : Eq (mul a c) (mul b d) := by
  unfold Eq mul
  change (a.num * c.num) * (b.denInt * d.denInt) = (b.num * d.num) * (a.denInt * c.denInt)
  calc
    (a.num * c.num) * (b.denInt * d.denInt)
      = (a.num * b.denInt) * (c.num * d.denInt) := by
          rw [zmul_assoc, ← zmul_assoc c.num b.denInt d.denInt, zmul_comm c.num b.denInt,
              zmul_assoc b.denInt c.num d.denInt, ← zmul_assoc]
    _ = (b.num * a.denInt) * (d.num * c.denInt) := by rw [h1, h2]
    _ = (b.num * d.num) * (a.denInt * c.denInt) := by
          rw [zmul_assoc, ← zmul_assoc a.denInt d.num c.denInt, zmul_comm a.denInt d.num,
              zmul_assoc d.num a.denInt c.denInt, ← zmul_assoc]

theorem mul_add (a b c : Q) : Eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold Eq mul add
  change (a.num * (b.num * c.denInt + c.num * b.denInt)) * ((a.denInt * b.denInt) * (a.denInt * c.denInt)) =
         ((a.num * b.num) * (a.denInt * c.denInt) + (a.num * c.num) * (a.denInt * b.denInt)) *
         (a.denInt * (b.denInt * c.denInt))
  rw [zmul_add, zadd_mul, zadd_mul]
  congr 1
  · calc
      (a.num * (b.num * c.denInt)) * ((a.denInt * b.denInt) * (a.denInt * c.denInt))
        = (a.num * b.num) * (c.denInt * ((a.denInt * b.denInt) * (a.denInt * c.denInt))) := by
            rw [← zmul_assoc a.num b.num c.denInt, zmul_assoc]
      _ = (a.num * b.num) * ((a.denInt * c.denInt) * (a.denInt * (b.denInt * c.denInt))) := by
            congr 1
            rw [zmul_comm c.denInt ((a.denInt * b.denInt) * (a.denInt * c.denInt)),
                zmul_assoc (a.denInt * b.denInt) (a.denInt * c.denInt) c.denInt,
                zmul_comm (a.denInt * b.denInt),
                zmul_assoc (a.denInt * c.denInt) c.denInt (a.denInt * b.denInt),
                zmul_comm c.denInt (a.denInt * b.denInt),
                zmul_assoc a.denInt b.denInt c.denInt]
      _ = ((a.num * b.num) * (a.denInt * c.denInt)) * (a.denInt * (b.denInt * c.denInt)) := by
            rw [← zmul_assoc]
  · calc
      (a.num * (c.num * b.denInt)) * ((a.denInt * b.denInt) * (a.denInt * c.denInt))
        = (a.num * c.num) * (b.denInt * ((a.denInt * b.denInt) * (a.denInt * c.denInt))) := by
            rw [← zmul_assoc a.num c.num b.denInt, zmul_assoc]
      _ = (a.num * c.num) * ((a.denInt * b.denInt) * (a.denInt * (b.denInt * c.denInt))) := by
            congr 1
            rw [← zmul_assoc b.denInt (a.denInt * b.denInt) (a.denInt * c.denInt),
                zmul_comm b.denInt (a.denInt * b.denInt),
                zmul_assoc (a.denInt * b.denInt) b.denInt (a.denInt * c.denInt),
                ← zmul_assoc b.denInt a.denInt c.denInt, zmul_comm b.denInt a.denInt,
                zmul_assoc a.denInt b.denInt c.denInt]
      _ = ((a.num * c.num) * (a.denInt * b.denInt)) * (a.denInt * (b.denInt * c.denInt)) := by
            rw [← zmul_assoc]

theorem add_mul (a b c : Q) : Eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (mul_add c a b) (add_congr (mul_comm c a) (mul_comm c b)))

theorem neg_mul (a b : Q) : Eq (mul (neg a) b) (neg (mul a b)) := by
  unfold Eq mul neg; rw [zneg_mul]

theorem mul_neg (a b : Q) : Eq (mul a (neg b)) (neg (mul a b)) :=
  eq_trans (mul_comm a (neg b)) (eq_trans (neg_mul b a) (neg_congr (mul_comm b a)))

theorem mul_sub (a b c : Q) : Eq (mul a (sub b c)) (sub (mul a b) (mul a c)) :=
  eq_trans (mul_add a b (neg c)) (add_congr (eq_refl _) (mul_neg a c))

theorem sub_mul (a b c : Q) : Eq (mul (sub a b) c) (sub (mul a c) (mul b c)) :=
  eq_trans (add_mul a (neg b) c) (add_congr (eq_refl _) (neg_mul b c))

theorem ofInt_add (a b : Int) : Eq (ofInt (a + b)) (add (ofInt a) (ofInt b)) := by
  change (a + b) * ((1 : Int) * (1 : Int)) = (a * (1 : Int) + b * (1 : Int)) * (1 : Int)
  rw [zmul_one, zmul_one, zmul_one, zmul_one, zmul_one]

theorem ofInt_mul (a b : Int) : Eq (ofInt (a * b)) (mul (ofInt a) (ofInt b)) := by
  unfold Eq ofInt mul denInt
  change (a * b) * ((1 : Int) * (1 : Int)) = (a * b) * (1 : Int)
  rw [zmul_one, zmul_one]

theorem ofNat_pos {n : Nat} (h : 0 < n) : Lt zero (ofNat n) :=
  zero_lt_iff.mpr (zofNat_pos h)

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Le (ofNat m) (ofNat n) := by
  change Int.ofNat m * (1 : Int) ≤ Int.ofNat n * (1 : Int)
  rw [zmul_one, zmul_one]
  exact zofNat_le_ofNat h

/-! ### Ordered-Field Laws, Inversion, Squares, Abs, and Powers -/

theorem add_le_add_right {a b : Q} (c : Q) (h : Le a b) : Le (add a c) (add b c) := by
  unfold Le add
  change (a.num * c.denInt + c.num * a.denInt) * (b.denInt * c.denInt) ≤
         (b.num * c.denInt + c.num * b.denInt) * (a.denInt * c.denInt)
  rw [zadd_mul, zadd_mul]
  have h1 : (a.num * c.denInt) * (b.denInt * c.denInt) ≤ (b.num * c.denInt) * (a.denInt * c.denInt) := by
    have hs := zmul_le_mul_of_nonneg_right h (zmul_nonneg (denInt_nonneg c) (denInt_nonneg c))
    have hL : (a.num * b.denInt) * (c.denInt * c.denInt) = (a.num * c.denInt) * (b.denInt * c.denInt) := by
      rw [zmul_assoc, ← zmul_assoc b.denInt c.denInt c.denInt, zmul_comm b.denInt c.denInt,
          zmul_assoc c.denInt b.denInt c.denInt, ← zmul_assoc, zmul_comm c.denInt b.denInt]
    have hR : (b.num * a.denInt) * (c.denInt * c.denInt) = (b.num * c.denInt) * (a.denInt * c.denInt) := by
      rw [zmul_assoc, ← zmul_assoc a.denInt c.denInt c.denInt, zmul_comm a.denInt c.denInt,
          zmul_assoc c.denInt a.denInt c.denInt, ← zmul_assoc, zmul_comm c.denInt a.denInt]
    rw [hL, hR] at hs; exact hs
  have h2 : (c.num * a.denInt) * (b.denInt * c.denInt) = (c.num * b.denInt) * (a.denInt * c.denInt) := by
    rw [zmul_assoc, ← zmul_assoc a.denInt b.denInt c.denInt, zmul_comm a.denInt b.denInt,
        zmul_assoc b.denInt a.denInt c.denInt, ← zmul_assoc]
  rw [h2]
  exact zadd_le_add_right _ h1

theorem add_le_add_left {a b : Q} (c : Q) (h : Le a b) : Le (add c a) (add c b) :=
  le_congr (add_comm a c) (add_comm b c) (add_le_add_right c h)

theorem add_le_add {a b c d : Q} (h1 : Le a b) (h2 : Le c d) : Le (add a c) (add b d) :=
  le_trans (add_le_add_right c h1) (add_le_add_left b h2)

theorem add_lt_add_right {a b : Q} (c : Q) (h : Lt a b) : Lt (add a c) (add b c) := by
  unfold Lt add
  change (a.num * c.denInt + c.num * a.denInt) * (b.denInt * c.denInt) <
         (b.num * c.denInt + c.num * b.denInt) * (a.denInt * c.denInt)
  rw [zadd_mul, zadd_mul]
  have h1 : (a.num * c.denInt) * (b.denInt * c.denInt) < (b.num * c.denInt) * (a.denInt * c.denInt) := by
    have hs := zmul_lt_mul_of_pos_right h (zmul_pos (denInt_pos c) (denInt_pos c))
    have hL : (a.num * b.denInt) * (c.denInt * c.denInt) = (a.num * c.denInt) * (b.denInt * c.denInt) := by
      rw [zmul_assoc, ← zmul_assoc b.denInt c.denInt c.denInt, zmul_comm b.denInt c.denInt,
          zmul_assoc c.denInt b.denInt c.denInt, ← zmul_assoc, zmul_comm c.denInt b.denInt]
    have hR : (b.num * a.denInt) * (c.denInt * c.denInt) = (b.num * c.denInt) * (a.denInt * c.denInt) := by
      rw [zmul_assoc, ← zmul_assoc a.denInt c.denInt c.denInt, zmul_comm a.denInt c.denInt,
          zmul_assoc c.denInt a.denInt c.denInt, ← zmul_assoc, zmul_comm c.denInt a.denInt]
    rw [hL, hR] at hs; exact hs
  have h2 : (c.num * a.denInt) * (b.denInt * c.denInt) = (c.num * b.denInt) * (a.denInt * c.denInt) := by
    rw [zmul_assoc, ← zmul_assoc a.denInt b.denInt c.denInt, zmul_comm a.denInt b.denInt,
        zmul_assoc b.denInt a.denInt c.denInt, ← zmul_assoc]
  rw [h2]
  exact zadd_lt_add_right _ h1

theorem add_lt_add_left {a b : Q} (c : Q) (h : Lt a b) : Lt (add c a) (add c b) :=
  lt_congr (add_comm a c) (add_comm b c) (add_lt_add_right c h)

theorem add_lt_of_le_of_lt {a b c d : Q} (h1 : Le a b) (h2 : Lt c d) : Lt (add a c) (add b d) :=
  lt_of_le_of_lt (add_le_add_right c h1) (add_lt_add_left b h2)

theorem add_lt_of_lt_of_le {a b c d : Q} (h1 : Lt a b) (h2 : Le c d) : Lt (add a c) (add b d) :=
  lt_of_lt_of_le (add_lt_add_right c h1) (add_le_add_left b h2)

theorem neg_le_neg {a b : Q} (h : Le a b) : Le (neg b) (neg a) := by
  unfold Le neg
  rw [zneg_mul, zneg_mul]
  exact zneg_le_neg h

theorem sub_nonneg_of_le {a b : Q} (h : Le a b) : Le zero (sub b a) :=
  le_congr (add_right_neg a) (eq_refl _) (add_le_add_right (neg a) h)

theorem le_of_sub_nonneg {a b : Q} (h : Le zero (sub b a)) : Le a b := by
  have h1 := add_le_add_right a h
  have hL : Eq (add zero a) a := zero_add a
  have hR : Eq (add (sub b a) a) b :=
    eq_trans (add_assoc b (neg a) a)
      (eq_trans (add_congr (eq_refl b) (add_left_neg a)) (add_zero b))
  exact le_congr hL hR h1

theorem sub_pos_of_lt {a b : Q} (h : Lt a b) : Lt zero (sub b a) :=
  lt_congr (add_right_neg a) (eq_refl _) (add_lt_add_right (neg a) h)

theorem lt_of_sub_pos {a b : Q} (h : Lt zero (sub b a)) : Lt a b := by
  have h1 := add_lt_add_right a h
  have hL : Eq (add zero a) a := zero_add a
  have hR : Eq (add (sub b a) a) b :=
    eq_trans (add_assoc b (neg a) a)
      (eq_trans (add_congr (eq_refl b) (add_left_neg a)) (add_zero b))
  exact lt_congr hL hR h1

theorem mul_nonneg {a b : Q} (ha : Le zero a) (hb : Le zero b) : Le zero (mul a b) :=
  zero_le_iff.mpr (zmul_nonneg (zero_le_iff.mp ha) (zero_le_iff.mp hb))

theorem mul_pos {a b : Q} (ha : Lt zero a) (hb : Lt zero b) : Lt zero (mul a b) :=
  zero_lt_iff.mpr (zmul_pos (zero_lt_iff.mp ha) (zero_lt_iff.mp hb))

theorem mul_le_mul_of_nonneg_left {c a b : Q} (h : Le a b) (hc : Le zero c) :
    Le (mul c a) (mul c b) := by
  apply le_of_sub_nonneg
  exact le_congr (eq_refl zero) (mul_sub c b a) (mul_nonneg hc (sub_nonneg_of_le h))

theorem mul_le_mul_of_nonneg_right {c a b : Q} (h : Le a b) (hc : Le zero c) :
    Le (mul a c) (mul b c) :=
  le_congr (mul_comm c a) (mul_comm c b) (mul_le_mul_of_nonneg_left h hc)

theorem mul_lt_mul_of_pos_left {c a b : Q} (h : Lt a b) (hc : Lt zero c) :
    Lt (mul c a) (mul c b) := by
  apply lt_of_sub_pos
  exact lt_congr (eq_refl zero) (mul_sub c b a) (mul_pos hc (sub_pos_of_lt h))

theorem mul_lt_mul_of_pos_right {c a b : Q} (h : Lt a b) (hc : Lt zero c) :
    Lt (mul a c) (mul b c) :=
  lt_congr (mul_comm c a) (mul_comm c b) (mul_lt_mul_of_pos_left h hc)

theorem le_of_mul_le_mul_right {a b c : Q} (hc : Lt zero c) (h : Le (mul a c) (mul b c)) : Le a b := by
  cases ltOrGe b a with
  | inr hle => exact hle
  | inl hlt => exact False.elim (not_lt_of_ge h (mul_lt_mul_of_pos_right hlt hc))

theorem lt_of_mul_lt_mul_right {a b c : Q} (hc : Lt zero c) (h : Lt (mul a c) (mul b c)) : Lt a b := by
  cases ltOrGe a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (not_lt_of_ge (mul_le_mul_of_nonneg_right hge (le_of_lt hc)) h)

theorem mul_invPos (a : Q) (ha : Lt zero a) : Eq (mul a (invPos a ha)) one := by
  have hpos : (0 : Int) < a.num := zero_lt_iff.mp ha
  change (a.num * a.denInt) * (1 : Int) =
         (1 : Int) * (a.denInt * Int.ofNat (match a.num with | Int.ofNat n => n | Int.negSucc _ => 0))
  rw [zmul_one, zone_mul]
  cases hnum : a.num with
  | ofNat n =>
    exact zmul_comm (Int.ofNat n) a.denInt
  | negSucc k =>
    rw [hnum] at hpos
    have hle : Int.negSucc k ≤ (0 : Int) := zle_intro (n := k + 1) (by rw [zzero_sub]; rfl)
    exact False.elim (znot_lt_of_ge hle hpos)

theorem invPos_mul (a : Q) (ha : Lt zero a) : Eq (mul (invPos a ha) a) one :=
  eq_trans (mul_comm (invPos a ha) a) (mul_invPos a ha)

theorem invPos_pos (a : Q) (ha : Lt zero a) : Lt zero (invPos a ha) :=
  zero_lt_iff.mpr (denInt_pos a)

theorem invPos_le_invPos {a b : Q} (ha : Lt zero a) (hb : Lt zero b) (h : Le a b) :
    Le (invPos b hb) (invPos a ha) := by
  apply le_of_mul_le_mul_right ha
  apply le_of_mul_le_mul_right hb
  have hL : Eq (mul (mul (invPos b hb) a) b) a :=
    eq_trans (mul_assoc (invPos b hb) a b)
      (eq_trans (mul_congr (eq_refl _) (mul_comm a b))
        (eq_trans (eq_symm (mul_assoc (invPos b hb) b a))
          (eq_trans (mul_congr (invPos_mul b hb) (eq_refl a)) (one_mul a))))
  have hR : Eq (mul (mul (invPos a ha) a) b) b :=
    eq_trans (mul_congr (invPos_mul a ha) (eq_refl b)) (one_mul b)
  exact le_congr (eq_symm hL) (eq_symm hR) h

theorem mul_invNeZero (a : Q) (ha : ¬ Eq a zero) : Eq (mul a (invNeZero a ha)) one := by
  unfold invNeZero
  cases hcmp : zltOrGe 0 a.num with
  | inl hpos => exact mul_invPos a _
  | inr hle =>
    have hnegPos : Lt zero (neg a) := by
      change (0 : Int) * a.denInt < (-a.num) * (1 : Int)
      rw [zzero_mul, zmul_one]
      cases zltOrGe a.num 0 with
      | inl hlt =>
        have h1 := zneg_lt_neg hlt; rw [zneg_zero] at h1; exact h1
      | inr hge =>
        have hz : a.num = 0 := zle_antisymm hle hge
        exact False.elim (ha (eq_zero_iff_num_zero.mpr hz))
    change Eq (mul a (neg (invPos (neg a) _))) one
    have h1 : Eq (mul a (neg (invPos (neg a) hnegPos))) (neg (mul a (invPos (neg a) hnegPos))) :=
      mul_neg a (invPos (neg a) hnegPos)
    have h2 : Eq (mul (neg a) (invPos (neg a) hnegPos)) one := mul_invPos (neg a) hnegPos
    have h3 : Eq (neg (mul a (invPos (neg a) hnegPos))) one :=
      eq_trans (eq_symm (neg_mul a (invPos (neg a) hnegPos))) h2
    exact eq_trans h1 h3

theorem invNeZero_mul (a : Q) (ha : ¬ Eq a zero) : Eq (mul (invNeZero a ha) a) one :=
  eq_trans (mul_comm _ a) (mul_invNeZero a ha)

theorem sq_nonneg (a : Q) : Le zero (sq a) :=
  zero_le_iff.mpr (zsq_nonneg a.num)

theorem sq_pos_of_ne_zero {a : Q} (ha : ¬ Eq a zero) : Lt zero (sq a) :=
  zero_lt_iff.mpr (zsq_pos_of_ne_zero (fun hz => ha (eq_zero_iff_num_zero.mpr hz)))

theorem mul_eq_zero {a b : Q} (h : Eq (mul a b) zero) : Eq a zero ∨ Eq b zero := by
  have hz : a.num * b.num = 0 := eq_zero_iff_num_zero.mp h
  cases zmul_eq_zero hz with
  | inl h1 => exact Or.inl (eq_zero_iff_num_zero.mpr h1)
  | inr h2 => exact Or.inr (eq_zero_iff_num_zero.mpr h2)

theorem abs_nonneg (a : Q) : Le zero (abs a) :=
  zero_le_iff.mpr (zabs_nonneg a.num)

theorem le_abs (a : Q) : Le a (abs a) :=
  zmul_le_mul_of_nonneg_right (zle_zabs a.num) (denInt_nonneg a)

theorem neg_abs_le (a : Q) : Le (neg (abs a)) a :=
  zmul_le_mul_of_nonneg_right (zneg_zabs_le a.num) (denInt_nonneg a)

theorem abs_neg (a : Q) : Eq (abs (neg a)) (abs a) := by
  unfold Eq abs neg; rw [zabs_neg]

theorem abs_mul (a b : Q) : Eq (abs (mul a b)) (mul (abs a) (abs b)) := by
  unfold Eq abs mul; rw [zabs_mul]

theorem abs_add_le (a b : Q) : Le (abs (add a b)) (add (abs a) (abs b)) := by
  unfold Le abs add
  have h1 := zabs_add_le (a.num * b.denInt) (b.num * a.denInt)
  rw [zabs_mul, zabs_mul, zabs_of_nonneg (denInt_nonneg b), zabs_of_nonneg (denInt_nonneg a)] at h1
  exact zmul_le_mul_of_nonneg_right h1 (zmul_nonneg (denInt_nonneg a) (denInt_nonneg b))

theorem abs_congr {a b : Q} (h : Eq a b) : Eq (abs a) (abs b) := by
  unfold Eq abs
  have h1 : zabs (a.num * b.denInt) = zabs (b.num * a.denInt) := congrArg zabs h
  rw [zabs_mul, zabs_mul, zabs_of_nonneg (denInt_nonneg b), zabs_of_nonneg (denInt_nonneg a)] at h1
  exact h1

theorem pow_nonneg {a : Q} (ha : Le zero a) (k : Nat) : Le zero (pow a k) := by
  induction k with
  | zero => exact zle_of_lt (zofNat_pos (Nat.zero_lt_succ 0))
  | succ m ih => exact mul_nonneg ih ha

theorem pow_pos {a : Q} (ha : Lt zero a) (k : Nat) : Lt zero (pow a k) := by
  induction k with
  | zero => exact zofNat_pos (Nat.zero_lt_succ 0)
  | succ m ih => exact mul_pos ih ha

theorem pow_le_pow {a b : Q} (ha : Le zero a) (hab : Le a b) (k : Nat) : Le (pow a k) (pow b k) := by
  induction k with
  | zero => exact le_refl one
  | succ m ih =>
    have hb : Le zero b := le_trans ha hab
    exact le_trans (mul_le_mul_of_nonneg_right ih ha) (mul_le_mul_of_nonneg_left hab (pow_nonneg hb m))

theorem pow_le_one {a : Q} (ha : Le zero a) (h1 : Le a one) (k : Nat) : Le (pow a k) one := by
  induction k with
  | zero => exact le_refl one
  | succ m ih =>
    exact le_trans (mul_le_mul_of_nonneg_right ih ha) (le_trans (le_of_eq (one_mul a)) h1)

theorem pow_congr {a b : Q} (h : Eq a b) (k : Nat) : Eq (pow a k) (pow b k) := by
  induction k with
  | zero => exact eq_refl one
  | succ m ih => exact mul_congr ih h

theorem two_mul_eq_add (a : Q) : Eq (mul two a) (add a a) := by
  unfold Eq mul two ofInt add
  change ((2 : Int) * a.num) * (a.denInt * a.denInt) =
         (a.num * a.denInt + a.num * a.denInt) * ((1 : Int) * a.denInt)
  have h2 : (2 : Int) = (1 : Int) + (1 : Int) := rfl
  rw [h2, zadd_mul, zone_mul, zone_mul, zadd_mul, zadd_mul, zmul_assoc]

/-- Exact algebraic AM-GM / Cauchy helper: `2 a b ≤ a^2 + b^2`. -/
theorem two_mul_le_sq_add_sq (a b : Q) : Le (mul two (mul a b)) (add (sq a) (sq b)) := by
  have hsq : Le zero (sq (sub a b)) := sq_nonneg (sub a b)
  have hexp : Eq (sq (sub a b)) (sub (add (sq a) (sq b)) (mul two (mul a b))) := by
    have h1 : Eq (sq (sub a b)) (sub (mul a (sub a b)) (mul b (sub a b))) := sub_mul a b (sub a b)
    have h2 : Eq (mul a (sub a b)) (sub (sq a) (mul a b)) := mul_sub a a b
    have h3 : Eq (mul b (sub a b)) (sub (mul a b) (sq b)) :=
      eq_trans (mul_sub b a b) (sub_congr (mul_comm b a) (eq_refl (sq b)))
    have h4 : Eq (sub (sub (sq a) (mul a b)) (sub (mul a b) (sq b)))
                 (sub (add (sq a) (sq b)) (mul two (mul a b))) := by
      unfold sub
      have hneg : Eq (neg (add (mul a b) (neg (sq b)))) (add (neg (mul a b)) (sq b)) :=
        eq_trans (neg_add (mul a b) (neg (sq b))) (add_congr (eq_refl _) (neg_neg (sq b)))
      have h2m : Eq (neg (mul two (mul a b))) (add (neg (mul a b)) (neg (mul a b))) :=
        eq_trans (neg_congr (two_mul_eq_add (mul a b))) (neg_add (mul a b) (mul a b))
      apply eq_trans (add_congr (eq_refl _) hneg)
      apply eq_trans _ (add_congr (eq_refl _) (eq_symm h2m))
      exact eq_trans (add_assoc _ _ _)
        (eq_trans (add_congr (eq_refl (sq a))
          (eq_trans (eq_symm (add_assoc _ _ _))
            (add_comm (add (neg (mul a b)) (neg (mul a b))) (sq b))))
          (eq_symm (add_assoc (sq a) (sq b) (add (neg (mul a b)) (neg (mul a b))))))
    exact eq_trans h1 (eq_trans (sub_congr h2 h3) h4)
  exact le_of_sub_nonneg (le_congr (eq_refl zero) hexp hsq)

/-- Exact signed bound: `-(a^2 + b^2) ≤ 2 a b`. -/
theorem neg_sq_add_sq_le_two_mul (a b : Q) : Le (neg (add (sq a) (sq b))) (mul two (mul a b)) := by
  have h := two_mul_le_sq_add_sq (neg a) b
  have hsq : Eq (sq (neg a)) (sq a) := by
    unfold Eq sq neg mul; rw [zneg_mul_neg]
  have hL : Eq (mul two (mul (neg a) b)) (neg (mul two (mul a b))) :=
    eq_trans (mul_congr (eq_refl two) (neg_mul a b)) (mul_neg two (mul a b))
  have h1 : Le (neg (mul two (mul a b))) (add (sq a) (sq b)) :=
    le_congr hL (add_congr hsq (eq_refl (sq b))) h
  exact le_congr (eq_refl _) (neg_neg _) (neg_le_neg h1)

end Q

/-! ## Constructive Finite Rational Sums (`sumRange`) -/

/-- Exact finite sum `∑_{i=0}^{n-1} f i` over `Q`. -/
def sumRange : Nat → (Nat → Q) → Q
  | 0, _ => Q.zero
  | n + 1, f => Q.add (sumRange n f) (f n)

theorem sumRange_zero (f : Nat → Q) : sumRange 0 f = Q.zero := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Q) :
    sumRange (n + 1) f = Q.add (sumRange n f) (f n) := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Q} (h : ∀ i, i < n → Q.Eq (f i) (g i)) :
    Q.Eq (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => exact Q.eq_refl Q.zero
  | succ k ih =>
    exact Q.add_congr
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h k (Nat.lt_succ_self k))

theorem sumRange_add (n : Nat) (f g : Nat → Q) :
    Q.Eq (sumRange n (fun i => Q.add (f i) (g i))) (Q.add (sumRange n f) (sumRange n g)) := by
  induction n with
  | zero => exact Q.eq_symm (Q.zero_add Q.zero)
  | succ k ih =>
    change Q.Eq (Q.add (sumRange k (fun i => Q.add (f i) (g i))) (Q.add (f k) (g k)))
                (Q.add (Q.add (sumRange k f) (f k)) (Q.add (sumRange k g) (g k)))
    apply Q.eq_trans (Q.add_congr ih (Q.eq_refl _))
    -- `(A + B) + (c + d) = (A + c) + (B + d)`
    let A := sumRange k f; let B := sumRange k g; let c := f k; let d := g k
    exact Q.eq_trans (Q.add_assoc A B (Q.add c d))
      (Q.eq_trans (Q.add_congr (Q.eq_refl A)
        (Q.eq_trans (Q.eq_symm (Q.add_assoc B c d))
          (Q.eq_trans (Q.add_congr (Q.add_comm B c) (Q.eq_refl d))
            (Q.add_assoc c B d))))
        (Q.eq_symm (Q.add_assoc A c (Q.add B d))))

theorem sumRange_neg (n : Nat) (f : Nat → Q) :
    Q.Eq (sumRange n (fun i => Q.neg (f i))) (Q.neg (sumRange n f)) := by
  induction n with
  | zero => exact Q.eq_refl Q.zero
  | succ k ih =>
    exact Q.eq_trans (Q.add_congr ih (Q.eq_refl _)) (Q.eq_symm (Q.neg_add _ _))

theorem sumRange_sub (n : Nat) (f g : Nat → Q) :
    Q.Eq (sumRange n (fun i => Q.sub (f i) (g i))) (Q.sub (sumRange n f) (sumRange n g)) :=
  Q.eq_trans (sumRange_add n f (fun i => Q.neg (g i)))
    (Q.add_congr (Q.eq_refl _) (sumRange_neg n g))

theorem sumRange_mul_left (n : Nat) (c : Q) (f : Nat → Q) :
    Q.Eq (sumRange n (fun i => Q.mul c (f i))) (Q.mul c (sumRange n f)) := by
  induction n with
  | zero => exact Q.eq_symm (Q.mul_zero c)
  | succ k ih =>
    exact Q.eq_trans (Q.add_congr ih (Q.eq_refl _)) (Q.eq_symm (Q.mul_add c _ _))

theorem sumRange_mul_right (n : Nat) (c : Q) (f : Nat → Q) :
    Q.Eq (sumRange n (fun i => Q.mul (f i) c)) (Q.mul (sumRange n f) c) :=
  Q.eq_trans (sumRange_congr (fun i _ => Q.mul_comm (f i) c))
    (Q.eq_trans (sumRange_mul_left n c f) (Q.mul_comm c (sumRange n f)))

theorem sumRange_zero_terms {n : Nat} {f : Nat → Q} (h : ∀ i, i < n → Q.Eq (f i) Q.zero) :
    Q.Eq (sumRange n f) Q.zero := by
  induction n with
  | zero => exact Q.eq_refl Q.zero
  | succ k ih =>
    exact Q.eq_trans
      (Q.add_congr (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k)))
      (Q.zero_add Q.zero)

theorem sumRange_le_sumRange {n : Nat} {f g : Nat → Q} (h : ∀ i, i < n → Q.Le (f i) (g i)) :
    Q.Le (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => exact Q.le_refl Q.zero
  | succ k ih =>
    exact Q.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumRange_nonneg {n : Nat} {f : Nat → Q} (h : ∀ i, i < n → Q.Le Q.zero (f i)) :
    Q.Le Q.zero (sumRange n f) := by
  induction n with
  | zero => exact Q.le_refl Q.zero
  | succ k ih =>
    exact Q.le_congr (Q.zero_add Q.zero) (Q.eq_refl _)
      (Q.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k)))

theorem sumRange_pos_of_nonneg_and_exists_pos {n : Nat} {f : Nat → Q}
    (hnn : ∀ i, i < n → Q.Le Q.zero (f i))
    (hpos : ∃ k, k < n ∧ Q.Lt Q.zero (f k)) :
    Q.Lt Q.zero (sumRange n f) := by
  induction n with
  | zero =>
    obtain ⟨k, hk, _⟩ := hpos
    exact nomatch hk
  | succ m ih =>
    obtain ⟨k, hk, hfk⟩ := hpos
    cases natEqDec k m with
    | inl hkm =>
      rw [hkm] at hfk
      have hprev := sumRange_nonneg (n := m) (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
      exact Q.lt_congr (Q.zero_add Q.zero) (Q.eq_refl _) (Q.add_lt_of_le_of_lt hprev hfk)
    | inr hne =>
      have hklt : k < m := by
        cases natLtOrGe k m with
        | inl hlt => exact hlt
        | inr hge =>
          have hle : k ≤ m := Nat.le_of_succ_le_succ hk
          exact False.elim (hne (nat_le_antisymm hle hge))
      have hprev := ih (fun i hi => hnn i (Nat.lt_succ_of_lt hi)) ⟨k, hklt, hfk⟩
      exact Q.lt_congr (Q.zero_add Q.zero) (Q.eq_refl _)
        (Q.add_lt_of_lt_of_le hprev (hnn m (Nat.lt_succ_self m)))

/-- Finite Fubini theorem: double-sum order exchange. -/
theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Q) :
    Q.Eq (sumRange m (fun i => sumRange n (fun j => f i j)))
         (sumRange n (fun j => sumRange m (fun i => f i j))) := by
  induction m with
  | zero => exact Q.eq_symm (sumRange_zero_terms (fun _ _ => Q.eq_refl Q.zero))
  | succ k ih =>
    change Q.Eq (Q.add (sumRange k (fun i => sumRange n (fun j => f i j))) (sumRange n (fun j => f k j)))
                (sumRange n (fun j => Q.add (sumRange k (fun i => f i j)) (f k j)))
    exact Q.eq_trans (Q.add_congr ih (Q.eq_refl _)) (Q.eq_symm (sumRange_add n _ _))

/-- Exact evaluation of a Kronecker-delta sum. -/
theorem sumRange_single {n k : Nat} (hk : k < n) (f : Nat → Q)
    (hz : ∀ i, i < n → i ≠ k → Q.Eq (f i) Q.zero) :
    Q.Eq (sumRange n f) (f k) := by
  induction n with
  | zero => exact nomatch hk
  | succ m ih =>
    cases natEqDec k m with
    | inl hkm =>
      rw [hkm]
      have hprev : Q.Eq (sumRange m f) Q.zero :=
        sumRange_zero_terms (fun i hi =>
          hz i (Nat.lt_succ_of_lt hi) (fun heq => by
            rw [hkm] at heq; rw [heq] at hi; exact nat_lt_irrefl hi))
      exact Q.eq_trans (Q.add_congr hprev (Q.eq_refl _)) (Q.zero_add (f m))
    | inr hne =>
      have hklt : k < m := by
        cases natLtOrGe k m with
        | inl hlt => exact hlt
        | inr hge => exact False.elim (hne (nat_le_antisymm (Nat.le_of_succ_le_succ hk) hge))
      have hprev := ih hklt (fun i hi hneq => hz i (Nat.lt_succ_of_lt hi) hneq)
      have hlast : Q.Eq (f m) Q.zero := hz m (Nat.lt_succ_self m) (fun h => hne (_root_.Eq.symm h))
      exact Q.eq_trans (Q.add_congr hprev hlast) (Q.add_zero (f k))

/-- Exact sum of a constant rational value `c` repeated `n` times. -/
theorem sumRange_const (n : Nat) (c : Q) :
    Q.Eq (sumRange n (fun _ => c)) (Q.mul (Q.ofNat n) c) := by
  induction n with
  | zero => exact Q.eq_symm (Q.zero_mul c)
  | succ k ih =>
    have h1 : Q.Eq (Q.ofNat (k + 1)) (Q.add (Q.ofNat k) Q.one) := Q.ofInt_add (Int.ofNat k) 1
    exact Q.eq_trans (Q.add_congr ih (Q.eq_symm (Q.one_mul c)))
      (Q.eq_trans (Q.eq_symm (Q.add_mul (Q.ofNat k) Q.one c))
        (Q.mul_congr (Q.eq_symm h1) (Q.eq_refl c)))

/-- Exact telescoping sum: `∑_{k=0}^{n-1} (g (k+1) - g k) = g n - g 0`. -/
theorem sumRange_telescope (n : Nat) (g : Nat → Q) :
    Q.Eq (sumRange n (fun k => Q.sub (g (k + 1)) (g k))) (Q.sub (g n) (g 0)) := by
  induction n with
  | zero => exact Q.eq_symm (Q.sub_self (g 0))
  | succ m ih =>
    change Q.Eq (Q.add (sumRange m (fun k => Q.sub (g (k + 1)) (g k))) (Q.sub (g (m + 1)) (g m)))
                (Q.sub (g (m + 1)) (g 0))
    apply Q.eq_trans (Q.add_congr ih (Q.eq_refl _))
    -- `(g m + -g 0) + (g (m+1) + -g m) = g (m+1) + -g 0`
    unfold Q.sub
    exact Q.eq_trans (Q.add_congr (Q.add_comm _ _) (Q.add_comm _ _))
      (Q.eq_trans (Q.add_assoc (Q.neg (g 0)) (g m) (Q.add (Q.neg (g m)) (g (m + 1))))
        (Q.eq_trans (Q.add_congr (Q.eq_refl _)
          (Q.eq_trans (Q.eq_symm (Q.add_assoc (g m) (Q.neg (g m)) (g (m + 1))))
            (Q.eq_trans (Q.add_congr (Q.add_right_neg (g m)) (Q.eq_refl _))
              (Q.zero_add (g (m + 1))))))
          (Q.add_comm (Q.neg (g 0)) (g (m + 1)))))

/-- Triangle inequality for finite rational sums. -/
theorem sumRange_abs_le (n : Nat) (f : Nat → Q) :
    Q.Le (Q.abs (sumRange n f)) (sumRange n (fun i => Q.abs (f i))) := by
  induction n with
  | zero => exact Q.le_refl Q.zero
  | succ k ih =>
    exact Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add ih (Q.le_refl _))

end AtomicRat
