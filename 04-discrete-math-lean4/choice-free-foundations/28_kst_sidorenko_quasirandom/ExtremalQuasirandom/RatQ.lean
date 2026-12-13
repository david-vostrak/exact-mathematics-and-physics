/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

  ExtremalQuasirandom/RatQ.lean
  Choice-free, Init-only exact rational arithmetic `Q`, finite sums `sumFinQ`,
  exact pure-rational AM-GM (`am_gm_prod_one_Q`), weighted AM-GM, and
  the pure-`Nat` entropy-free inequality `S^S ≤ H^S * ∏ w^w`.
-/

import ExtremalQuasirandom.Basic

namespace ExtremalQuasirandom

/-! ### 1. Exact Choice-Free Rationals `Q` (Zero Quotient, Zero Classical.choice) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def zero : Q := ofInt 0
def one : Q := ofInt 1

def mkPos (z : Int) (d : Nat) (hd : 0 < d) : Q := ⟨z, d, hd⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q :=
  add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : Q) : Q :=
  if h : 0 < a.num then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    zero

def div (a b : Q) : Q := mul a (inv b)

def pow (a : Q) : Nat → Q
  | 0 => one
  | k + 1 => mul (pow a k) a

def abs (a : Q) : Q :=
  if 0 ≤ a.num then a else neg a

def Eq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def Le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def Lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def leBool (a b : Q) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def ltBool (a b : Q) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by
  have h := a.den_pos; omega

theorem eq_refl (a : Q) : Eq a a := rfl
theorem eq_symm {a b : Q} (h : Eq a b) : Eq b a := h.symm

theorem eq_trans {a b c : Q} (hab : Eq a b) (hbc : Eq b c) : Eq a c := by
  unfold Eq at *
  have hb : (0 : Int) < (b.den : Int) := b.den_pos_int
  have h1 : a.num * (c.den : Int) * (b.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
  have h2 : c.num * (a.den : Int) * (b.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
    calc c.num * (a.den : Int) * (b.den : Int)
        = (c.num * (b.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [← hbc]
      _ = b.num * (a.den : Int) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (a.den : Int), ← Int.mul_assoc]
  have h3 : (a.num * (c.den : Int) - c.num * (a.den : Int)) * (b.den : Int) = 0 := by
    rw [Int.sub_mul, h1, h2, Int.sub_self]
  cases Int.mul_eq_zero.mp h3 with
  | inl hz => omega
  | inr hbz => omega

theorem le_refl (a : Q) : Le a a := Int.le_refl _

theorem le_of_eq {a b : Q} (h : Eq a b) : Le a b := by
  unfold Eq Le at *; omega

theorem le_of_lt {a b : Q} (h : Lt a b) : Le a b := by
  unfold Lt Le at *; omega

theorem le_trans {a b c : Q} (hab : Le a b) (hbc : Le b c) : Le a c := by
  unfold Le at *
  have ha : (0 : Int) < (a.den : Int) := a.den_pos_int
  have hb : (0 : Int) < (b.den : Int) := b.den_pos_int
  have hc : (0 : Int) < (c.den : Int) := c.den_pos_int
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h4 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.le_trans h1 (h3 ▸ h2)
  have h5 : 0 ≤ (c.num * (a.den : Int) - a.num * (c.den : Int)) * (b.den : Int) := by
    rw [Int.sub_mul]; omega
  cases Int.le_total (a.num * (c.den : Int)) (c.num * (a.den : Int)) with
  | inl hok => exact hok
  | inr hbad =>
    by_cases heq : c.num * (a.den : Int) = a.num * (c.den : Int)
    · omega
    · have hlt : c.num * (a.den : Int) < a.num * (c.den : Int) := by omega
      have hpos : 0 < (a.num * (c.den : Int) - c.num * (a.den : Int)) * (b.den : Int) :=
        Int.mul_pos (by omega) hb
      have hneg' : -((a.num * (c.den : Int) - c.num * (a.den : Int)) * (b.den : Int)) =
                   (c.num * (a.den : Int) - a.num * (c.den : Int)) * (b.den : Int) := by
        rw [← Int.neg_mul]; congr 1; omega
      omega

theorem lt_of_le_of_lt {a b c : Q} (hab : Le a b) (hbc : Lt b c) : Lt a c := by
  unfold Le Lt at *
  have ha : (0 : Int) < (a.den : Int) := a.den_pos_int
  have hb : (0 : Int) < (b.den : Int) := b.den_pos_int
  have hc : (0 : Int) < (c.den : Int) := c.den_pos_int
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) := by
    have hp : 0 < (c.num * (b.den : Int) - b.num * (c.den : Int)) * (a.den : Int) :=
      Int.mul_pos (by omega) ha
    rw [Int.sub_mul] at hp; omega
  have h3 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h4 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.lt_of_le_of_lt h1 (h3 ▸ h2)
  by_cases hok : a.num * (c.den : Int) < c.num * (a.den : Int)
  · exact hok
  · have hbad : c.num * (a.den : Int) ≤ a.num * (c.den : Int) := by omega
    have hge : c.num * (a.den : Int) * (b.den : Int) ≤ a.num * (c.den : Int) * (b.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hbad (Int.le_of_lt hb)
    omega

theorem lt_of_lt_of_le {a b c : Q} (hab : Lt a b) (hbc : Le b c) : Lt a c := by
  unfold Le Lt at *
  have ha : (0 : Int) < (a.den : Int) := a.den_pos_int
  have hb : (0 : Int) < (b.den : Int) := b.den_pos_int
  have hc : (0 : Int) < (c.den : Int) := c.den_pos_int
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) := by
    have hp : 0 < (b.num * (a.den : Int) - a.num * (b.den : Int)) * (c.den : Int) :=
      Int.mul_pos (by omega) hc
    rw [Int.sub_mul] at hp; omega
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h4 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.lt_of_lt_of_le h1 (h3 ▸ h2)
  by_cases hok : a.num * (c.den : Int) < c.num * (a.den : Int)
  · exact hok
  · have hbad : c.num * (a.den : Int) ≤ a.num * (c.den : Int) := by omega
    have hge : c.num * (a.den : Int) * (b.den : Int) ≤ a.num * (c.den : Int) * (b.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hbad (Int.le_of_lt hb)
    omega

theorem lt_iff_pos_sub {a : Q} : Lt zero a ↔ 0 < a.num := by
  unfold Lt zero ofInt; simp

theorem le_iff_nonneg {a : Q} : Le zero a ↔ 0 ≤ a.num := by
  unfold Le zero ofInt; simp

theorem add_comm (a b : Q) : Eq (add a b) (add b a) := by
  unfold Eq add; simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (a.den : Int) (b.den : Int)]

theorem add_assoc (a b c : Q) : Eq (add (add a b) c) (add a (add b c)) := by
  unfold Eq add; simp only [Int.natCast_mul]
  have h1 : ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
              c.num * ((a.den : Int) * (b.den : Int))) =
             a.num * ((b.den : Int) * (c.den : Int)) +
             (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) := by
    rw [Int.add_mul, Int.add_mul]
    simp only [Int.mul_assoc]
    have t1 : b.num * ((a.den : Int) * (c.den : Int)) = b.num * ((c.den : Int) * (a.den : Int)) := by
      rw [Int.mul_comm (a.den : Int) (c.den : Int)]
    have t2 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * ((b.den : Int) * (a.den : Int)) := by
      rw [Int.mul_comm (a.den : Int) (b.den : Int)]
    rw [t1, t2]; omega
  rw [h1, Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]

theorem zero_add (a : Q) : Eq (add zero a) a := by
  unfold Eq add zero ofInt; simp

theorem add_zero (a : Q) : Eq (add a zero) a := by
  unfold Eq add zero ofInt; simp

theorem mul_comm (a b : Q) : Eq (mul a b) (mul b a) := by
  unfold Eq mul; simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem mul_assoc (a b c : Q) : Eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold Eq mul; simp only [Int.natCast_mul]
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]

theorem one_mul (a : Q) : Eq (mul one a) a := by
  unfold Eq mul one ofInt; simp

theorem mul_one (a : Q) : Eq (mul a one) a := by
  unfold Eq mul one ofInt; simp

theorem mul_add (a b c : Q) : Eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold Eq mul add; simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have t1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc]
    congr 1; congr 1
    -- c.den * (a.den * (b.den * (a.den * c.den))) = a.den * (c.den * (a.den * (b.den * c.den)))
    rw [Int.mul_left_comm (c.den : Int) (a.den : Int)]
    congr 1
    rw [Int.mul_left_comm (c.den : Int) (b.den : Int)]
    rw [Int.mul_left_comm (b.den : Int) (c.den : Int)]
    rw [Int.mul_left_comm (b.den : Int) (a.den : Int)]
  have t2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc]
    congr 1; congr 1
    -- b.den * (a.den * (b.den * (a.den * c.den))) = a.den * (b.den * (a.den * (b.den * c.den)))
    rw [Int.mul_left_comm (b.den : Int) (a.den : Int)]
    congr 1; congr 1
    rw [Int.mul_left_comm (b.den : Int) (a.den : Int)]
  rw [t1, t2]

theorem add_congr {a a' b b' : Q} (ha : Eq a a') (hb : Eq b b') : Eq (add a b) (add a' b') := by
  unfold Eq add at *; simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_left_comm (b.den : Int) (a'.den : Int) (b'.den : Int)]
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm (b.den : Int) (b'.den : Int)]
            rw [Int.mul_left_comm (a.den : Int) (b'.den : Int) (b.den : Int)]
  have t2 : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm (a'.den : Int) (b'.den : Int)]
            rw [Int.mul_left_comm (a.den : Int) (b'.den : Int) (a'.den : Int)]
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm (a.den : Int) (a'.den : Int)]
            rw [Int.mul_left_comm (b.den : Int) (a'.den : Int) (a.den : Int)]
            rw [Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [t1, t2]

theorem mul_congr {a a' b b' : Q} (ha : Eq a a') (hb : Eq b b') : Eq (mul a b) (mul a' b') := by
  unfold Eq mul at *; simp only [Int.natCast_mul]
  calc a.num * b.num * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_left_comm b.num (a'.den : Int) (b'.den : Int)]
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_left_comm (a.den : Int) b'.num (b.den : Int)]

theorem neg_congr {a b : Q} (h : Eq a b) : Eq (neg a) (neg b) := by
  unfold Eq neg at *
  rw [Int.neg_mul, Int.neg_mul, h]

theorem sub_congr {a a' b b' : Q} (ha : Eq a a') (hb : Eq b b') : Eq (sub a b) (sub a' b') :=
  add_congr ha (neg_congr hb)

theorem pow_congr {a b : Q} (h : Eq a b) (k : Nat) : Eq (pow a k) (pow b k) := by
  induction k with
  | zero => exact eq_refl _
  | succ k ih => exact mul_congr ih h

theorem add_le_add {a b c d : Q} (hab : Le a b) (hcd : Le c d) : Le (add a c) (add b d) := by
  unfold Le add at *; simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hcd_pos : 0 ≤ (c.den : Int) * (d.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt c.den_pos_int) (Int.le_of_lt d.den_pos_int)
    have hmul := Int.mul_le_mul_of_nonneg_right hab hcd_pos
    have hl : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) =
              a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm (b.den : Int) (c.den : Int) (d.den : Int)]
    have hr : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) =
              b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_comm (c.den : Int) (d.den : Int)]
      rw [Int.mul_left_comm (a.den : Int) (d.den : Int) (c.den : Int)]
    rw [hl, hr] at hmul; exact hmul
  have t2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hab_pos : 0 ≤ (a.den : Int) * (b.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt a.den_pos_int) (Int.le_of_lt b.den_pos_int)
    have hmul := Int.mul_le_mul_of_nonneg_right hcd hab_pos
    have hl : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) =
              c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (d.den : Int) (a.den : Int)]
      rw [Int.mul_comm (d.den : Int) (b.den : Int)]
    have hr : d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
              d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_comm (a.den : Int) (b.den : Int)]
      rw [Int.mul_left_comm (c.den : Int) (b.den : Int) (a.den : Int)]
      rw [Int.mul_comm (c.den : Int) (a.den : Int)]
    rw [hl, hr] at hmul; exact hmul
  exact Int.add_le_add t1 t2

theorem mul_pos_of_pos {a b : Q} (ha : Lt zero a) (hb : Lt zero b) : Lt zero (mul a b) := by
  rw [lt_iff_pos_sub] at *
  exact Int.mul_pos ha hb

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hc : Le zero c) (hab : Le a b) :
    Le (mul c a) (mul c b) := by
  rw [le_iff_nonneg] at hc
  unfold Le mul at *; simp only [Int.natCast_mul]
  have h1 : (c.num * (c.den : Int)) * (a.num * (b.den : Int)) ≤
            (c.num * (c.den : Int)) * (b.num * (a.den : Int)) :=
    Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hc (Int.le_of_lt c.den_pos_int))
  have hl : (c.num * (c.den : Int)) * (a.num * (b.den : Int)) =
            c.num * a.num * ((c.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm (c.den : Int) a.num (b.den : Int)]
  have hr : (c.num * (c.den : Int)) * (b.num * (a.den : Int)) =
            c.num * b.num * ((c.den : Int) * (a.den : Int)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm (c.den : Int) b.num (a.den : Int)]
  rw [hl, hr] at h1; exact h1

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hc : Le zero c) (hab : Le a b) :
    Le (mul a c) (mul b c) :=
  le_trans (le_of_eq (mul_comm a c)) (le_trans (mul_le_mul_of_nonneg_left hc hab) (le_of_eq (mul_comm c b)))

theorem mul_lt_mul_of_pos_left {a b c : Q} (hc : Lt zero c) (hab : Lt a b) :
    Lt (mul c a) (mul c b) := by
  rw [lt_iff_pos_sub] at hc
  unfold Lt mul at *; simp only [Int.natCast_mul]
  have hpos : 0 < c.num * (c.den : Int) := Int.mul_pos hc c.den_pos_int
  have hdiff : 0 < (c.num * (c.den : Int)) * (b.num * (a.den : Int) - a.num * (b.den : Int)) :=
    Int.mul_pos hpos (by omega)
  rw [Int.mul_sub] at hdiff
  have hl : (c.num * (c.den : Int)) * (a.num * (b.den : Int)) =
            c.num * a.num * ((c.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm (c.den : Int) a.num (b.den : Int)]
  have hr : (c.num * (c.den : Int)) * (b.num * (a.den : Int)) =
            c.num * b.num * ((c.den : Int) * (a.den : Int)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm (c.den : Int) b.num (a.den : Int)]
  rw [hl, hr] at hdiff; omega

theorem ofNat_add (m n : Nat) : Eq (add (ofNat m) (ofNat n)) (ofNat (m + n)) := by
  unfold Eq add ofNat; simp [Int.natCast_add]

theorem ofNat_mul (m n : Nat) : Eq (mul (ofNat m) (ofNat n)) (ofNat (m * n)) := by
  unfold Eq mul ofNat; simp [Int.natCast_mul]

theorem ofNat_pow (m k : Nat) : Eq (pow (ofNat m) k) (ofNat (m ^ k)) := by
  induction k with
  | zero => exact eq_refl _
  | succ k ih =>
    simp only [pow, Nat.pow_succ]
    exact eq_trans (mul_congr ih (eq_refl _)) (ofNat_mul _ _)

theorem mul_four_swap (a b c d : Q) :
    Eq (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)) := by
  refine eq_trans (mul_assoc a b (mul c d)) ?_
  refine eq_trans (mul_congr (eq_refl a) (eq_symm (mul_assoc b c d))) ?_
  refine eq_trans (mul_congr (eq_refl a) (mul_congr (mul_comm b c) (eq_refl d))) ?_
  refine eq_trans (mul_congr (eq_refl a) (mul_assoc c b d)) ?_
  exact eq_symm (mul_assoc a c (mul b d))

theorem mul_inv_cancel_of_pos {a : Q} (ha : Lt zero a) : Eq (mul a (inv a)) one := by
  rw [lt_iff_pos_sub] at ha
  unfold inv
  rw [dite_eq_left_of_eq_true (eq_true ha)]
  unfold Eq mul one ofInt
  simp only [Int.natCast_mul]
  have hto : (a.num.toNat : Int) = a.num := by omega
  rw [hto]
  simp only [Int.natCast_one, Int.mul_one, Int.one_mul]
  exact Int.mul_comm _ _

theorem inv_pos_of_pos {a : Q} (ha : Lt zero a) : Lt zero (inv a) := by
  rw [lt_iff_pos_sub] at ha
  unfold inv
  rw [dite_eq_left_of_eq_true (eq_true ha)]
  rw [lt_iff_pos_sub]
  exact a.den_pos_int

theorem pow_pos_of_pos {a : Q} (ha : Lt zero a) (k : Nat) : Lt zero (pow a k) := by
  induction k with
  | zero => show (0 : Int) * 1 < 1 * 1; decide
  | succ k ih => exact mul_pos_of_pos ih ha

theorem pow_mul_distrib (a b : Q) (k : Nat) : Eq (pow (mul a b) k) (mul (pow a k) (pow b k)) := by
  induction k with
  | zero => show (1 : Int) * (1 * 1) = (1 * 1) * 1; decide
  | succ k ih =>
    simp only [pow]
    exact eq_trans (mul_congr ih (eq_refl (mul a b))) (mul_four_swap (pow a k) (pow b k) a b)

theorem pow_add_exp (a : Q) (m n : Nat) : Eq (pow a (m + n)) (mul (pow a m) (pow a n)) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, pow]
    exact eq_symm (mul_one _)
  | succ n ih =>
    have h : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
    rw [h, pow, pow]
    exact eq_trans (mul_congr ih (eq_refl a)) (mul_assoc _ _ _)

/-- Key 1-line pure-rational AM-GM reduction lemma:
    if `a < 1 < b`, then `1 + a * b ≤ a + b`. -/
theorem one_add_mul_le_add_of_lt_one_lt {a b : Q} (ha : Lt a one) (hb : Lt one b) :
    Le (add one (mul a b)) (add a b) := by
  unfold Lt Le add mul one ofInt at *
  simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul] at *
  have h1 : 0 ≤ ((a.den : Int) - a.num) * (b.num - (b.den : Int)) :=
    Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h1
  apply Int.mul_le_mul_of_nonneg_right _ (Int.mul_nonneg (Int.le_of_lt a.den_pos_int) (Int.le_of_lt b.den_pos_int))
  rw [Int.mul_comm b.num (a.den : Int)]
  rw [Int.mul_comm a.num (b.den : Int)] at h1 ⊢
  omega

/-! ### 2. List Sums, List Products, and Universal Pure-Rational AM-GM -/

def sumListQ : List Q → Q
  | [] => zero
  | x :: xs => add x (sumListQ xs)

def prodListQ : List Q → Q
  | [] => one
  | x :: xs => mul x (prodListQ xs)

theorem sumListQ_append (xs ys : List Q) :
    Eq (sumListQ (xs ++ ys)) (add (sumListQ xs) (sumListQ ys)) := by
  induction xs with
  | nil => exact eq_symm (zero_add _)
  | cons x xs ih =>
    simp only [List.cons_append, sumListQ]
    exact eq_trans (add_congr (eq_refl x) ih) (eq_symm (add_assoc x _ _))

theorem prodListQ_append (xs ys : List Q) :
    Eq (prodListQ (xs ++ ys)) (mul (prodListQ xs) (prodListQ ys)) := by
  induction xs with
  | nil => exact eq_symm (one_mul _)
  | cons x xs ih =>
    simp only [List.cons_append, prodListQ]
    exact eq_trans (mul_congr (eq_refl x) ih) (eq_symm (mul_assoc x _ _))

theorem prodListQ_pos {xs : List Q} (h : ∀ x ∈ xs, Lt zero x) : Lt zero (prodListQ xs) := by
  induction xs with
  | nil => unfold prodListQ Lt zero one ofInt; decide
  | cons x xs ih =>
    simp only [prodListQ]
    exact mul_pos_of_pos (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem sumListQ_ge_len_of_all_ge_one {xs : List Q} (h : ∀ x ∈ xs, Le one x) :
    Le (ofNat xs.length) (sumListQ xs) := by
  induction xs with
  | nil => exact le_refl zero
  | cons x xs ih =>
    simp only [List.length_cons, sumListQ]
    have h1 := h x (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    have h3 : Eq (ofNat (xs.length + 1)) (add one (ofNat xs.length)) := by
      have : xs.length + 1 = 1 + xs.length := Nat.add_comm _ _
      rw [this]
      exact eq_symm (ofNat_add 1 xs.length)
    exact le_trans (le_of_eq h3) (add_le_add h1 h2)

theorem prodListQ_le_one_of_all_le_one {xs : List Q}
    (hpos : ∀ x ∈ xs, Lt zero x) (hle : ∀ x ∈ xs, Le x one) :
    Le (prodListQ xs) one := by
  induction xs with
  | nil => exact le_refl one
  | cons x xs ih =>
    simp only [prodListQ]
    have hxpos : Le zero x := le_of_lt (hpos x (List.Mem.head _))
    have hxle : Le x one := hle x (List.Mem.head _)
    have hxsle : Le (prodListQ xs) one :=
      ih (fun y hy => hpos y (List.Mem.tail _ hy)) (fun y hy => hle y (List.Mem.tail _ hy))
    have h1 : Le (mul x (prodListQ xs)) (mul x one) := mul_le_mul_of_nonneg_left hxpos hxsle
    exact le_trans h1 (le_trans (le_of_eq (mul_one x)) hxle)

/-- Constructively split out an element satisfying a decidable Boolean predicate `p`. -/
def extractFirst (p : Q → Bool) : List Q → Option (Q × List Q)
  | [] => none
  | x :: xs =>
    if p x then some (x, xs)
    else match extractFirst p xs with
      | none => none
      | some (y, rest) => some (y, x :: rest)

theorem extractFirst_none {p : Q → Bool} {xs : List Q} (h : extractFirst p xs = none) :
    ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons x xs ih =>
    simp only [extractFirst] at h
    cases hpx : p x with
    | true => simp [hpx] at h
    | false =>
      simp [hpx] at h
      cases hrec : extractFirst p xs with
      | none =>
        intro y hy
        cases hy with
        | head => exact hpx
        | tail _ hyt => exact ih hrec y hyt
      | some yr =>
        rw [hrec] at h; cases h

theorem extractFirst_some {p : Q → Bool} {xs : List Q} {y : Q} {rest : List Q}
    (h : extractFirst p xs = some (y, rest)) :
    p y = true ∧
    xs.length = rest.length + 1 ∧
    (∀ z ∈ rest, z ∈ xs) ∧
    (y ∈ xs) ∧
    Eq (sumListQ xs) (add y (sumListQ rest)) ∧
    Eq (prodListQ xs) (mul y (prodListQ rest)) := by
  induction xs generalizing y rest with
  | nil => simp [extractFirst] at h
  | cons x xs ih =>
    simp only [extractFirst] at h
    cases hpx : p x with
    | true =>
      simp [hpx] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hpx, rfl, fun z hz => List.Mem.tail _ hz, List.Mem.head _, eq_refl _, eq_refl _⟩
    | false =>
      simp [hpx] at h
      cases hrec : extractFirst p xs with
      | none => rw [hrec] at h; cases h
      | some yr =>
        rcases yr with ⟨y', rest'⟩
        rw [hrec] at h
        injection h with hpair
        injection hpair with hy hrest
        subst hy; subst hrest
        rcases ih hrec with ⟨hpy, hlen, hsub, hymem, hsum, hprod⟩
        refine ⟨hpy, ?_, ?_, List.Mem.tail _ hymem, ?_, ?_⟩
        · simp [hlen]
        · intro z hz
          cases hz with
          | head => exact List.Mem.head _
          | tail _ hzt => exact List.Mem.tail _ (hsub z hzt)
        · simp only [sumListQ]
          refine eq_trans (add_congr (eq_refl x) hsum) ?_
          refine eq_trans (eq_symm (add_assoc x y' (sumListQ rest'))) ?_
          exact eq_trans (add_congr (add_comm x y') (eq_refl _)) (add_assoc y' x (sumListQ rest'))
        · simp only [prodListQ]
          refine eq_trans (mul_congr (eq_refl x) hprod) ?_
          refine eq_trans (eq_symm (mul_assoc x y' (prodListQ rest'))) ?_
          exact eq_trans (mul_congr (mul_comm x y') (eq_refl _)) (mul_assoc y' x (prodListQ rest'))

/-- Universal Pure-Rational AM-GM Inequality (`am_gm_prod_one_Q`, zero reals, zero roots, zero choice):
    If `xs : List Q` has all positive entries and `∏ xs = 1`, then `xs.length ≤ ∑ xs`. -/
theorem am_gm_prod_one_Q :
    ∀ k : Nat, ∀ xs : List Q, xs.length = k →
      (∀ x ∈ xs, Lt zero x) → Eq (prodListQ xs) one → Le (ofNat xs.length) (sumListQ xs) := by
  intro k
  induction k with
  | zero =>
    intro xs hlen _ _
    cases xs with
    | nil => exact le_refl zero
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro xs hlen hpos hprod
    cases hextA : extractFirst (fun x => ltBool x one) xs with
    | none =>
      have hall : ∀ x ∈ xs, Le one x := by
        intro x hx
        have hf := extractFirst_none hextA x hx
        unfold ltBool at hf
        unfold Le
        have hnot : ¬ (x.num * (one.den : Int) < one.num * (x.den : Int)) := by
          intro hc; rw [decide_eq_true hc] at hf; cases hf
        omega
      exact sumListQ_ge_len_of_all_ge_one hall
    | some pA =>
      rcases pA with ⟨a, rest1⟩
      rcases extractFirst_some hextA with ⟨haBool, hlen1, hsub1, hamem, hsum1, hprod1⟩
      have haLt : Lt a one := by
        unfold ltBool at haBool; unfold Lt
        exact of_decide_eq_true haBool
      have haPos : Lt zero a := hpos a hamem
      cases hextB : extractFirst (fun x => ltBool one x) rest1 with
      | none =>
        exfalso
        have hall1 : ∀ x ∈ rest1, Le x one := by
          intro x hx
          have hf := extractFirst_none hextB x hx
          unfold ltBool at hf; unfold Le
          have hnot : ¬ (one.num * (x.den : Int) < x.num * (one.den : Int)) := by
            intro hc; rw [decide_eq_true hc] at hf; cases hf
          omega
        have hprodRest : Le (prodListQ rest1) one :=
          prodListQ_le_one_of_all_le_one (fun z hz => hpos z (hsub1 z hz)) hall1
        have hprodLt : Lt (mul a (prodListQ rest1)) one := by
          have h1 : Le (mul a (prodListQ rest1)) (mul a one) :=
            mul_le_mul_of_nonneg_left (le_of_lt haPos) hprodRest
          exact lt_of_le_of_lt (le_trans h1 (le_of_eq (mul_one a))) haLt
        have hlt1 : Lt one one :=
          lt_of_le_of_lt (le_of_eq (eq_trans (eq_symm hprod) hprod1)) hprodLt
        unfold Lt at hlt1; omega
      | some pB =>
        rcases pB with ⟨b, rest2⟩
        rcases extractFirst_some hextB with ⟨hbBool, hlen2, hsub2, hbmem, hsum2, hprod2⟩
        have hbLt : Lt one b := by
          unfold ltBool at hbBool; unfold Lt
          exact of_decide_eq_true hbBool
        have hbPos : Lt zero b := hpos b (hsub1 b hbmem)
        let xsNew : List Q := mul a b :: rest2
        have hlenNew : xsNew.length = k := by
          show rest2.length + 1 = k; omega
        have hposNew : ∀ x ∈ xsNew, Lt zero x := by
          intro x hx
          simp only [xsNew, List.mem_cons] at hx
          cases hx with
          | inl heq => rw [heq]; exact mul_pos_of_pos haPos hbPos
          | inr hxt => exact hpos x (hsub1 x (hsub2 x hxt))
        have hprodNew : Eq (prodListQ xsNew) one := by
          show Eq (mul (mul a b) (prodListQ rest2)) one
          have h1 : Eq (prodListQ xs) (mul (mul a b) (prodListQ rest2)) :=
            eq_trans hprod1 (eq_trans (mul_congr (eq_refl a) hprod2) (eq_symm (mul_assoc a b _)))
          exact eq_trans (eq_symm h1) hprod
        have hih := ih xsNew hlenNew hposNew hprodNew
        -- hih : Le (ofNat (rest2.length + 1)) (add (mul a b) (sumListQ rest2))
        have hstep1 : Le (ofNat xs.length) (add one (ofNat xsNew.length)) := by
          have hlenEq : xs.length = 1 + xsNew.length := by
            show xs.length = 1 + (rest2.length + 1); omega
          rw [hlenEq]
          exact le_of_eq (eq_symm (ofNat_add 1 xsNew.length))
        have hstep2 : Le (add one (ofNat xsNew.length)) (add one (sumListQ xsNew)) :=
          add_le_add (le_refl one) hih
        have hstep3 : Eq (add one (sumListQ xsNew)) (add (add one (mul a b)) (sumListQ rest2)) :=
          eq_symm (add_assoc one (mul a b) (sumListQ rest2))
        have hstep4 : Le (add (add one (mul a b)) (sumListQ rest2)) (add (add a b) (sumListQ rest2)) :=
          add_le_add (one_add_mul_le_add_of_lt_one_lt haLt hbLt) (le_refl _)
        have hstep5 : Eq (add (add a b) (sumListQ rest2)) (sumListQ xs) := by
          refine eq_trans (add_assoc a b (sumListQ rest2)) ?_
          exact eq_symm (eq_trans hsum1 (add_congr (eq_refl a) hsum2))
        exact le_trans hstep1 (le_trans hstep2 (le_trans (le_of_eq hstep3)
          (le_trans hstep4 (le_of_eq hstep5))))

/-! ### 3. Pure-`Nat` Entropy-Free Inequality `S^S ≤ H^S * ∏ w^w` -/

def prodSelfPow : List Nat → Nat
  | [] => 1
  | w :: ws => w ^ w * prodSelfPow ws

theorem prodSelfPow_pos {ws : List Nat} (h : ∀ w ∈ ws, 0 < w) : 0 < prodSelfPow ws := by
  induction ws with
  | nil => exact Nat.zero_lt_one
  | cons w ws ih =>
    simp only [prodSelfPow]
    have hw : 0 < w := h w (List.Mem.head _)
    have hpow : 0 < w ^ w := Nat.pow_pos hw
    exact Nat.mul_pos hpow (ih (fun x hx => h x (List.Mem.tail _ hx)))

def repeatQ (x : Q) : Nat → List Q
  | 0 => []
  | k + 1 => x :: repeatQ x k

theorem repeatQ_length (x : Q) (k : Nat) : (repeatQ x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatQ, ih]

theorem repeatQ_mem {x y : Q} {k : Nat} (h : y ∈ repeatQ x k) : y = x := by
  induction k with
  | zero => cases h
  | succ k ih =>
    cases h with
    | head => rfl
    | tail _ ht => exact ih ht

theorem sumListQ_repeatQ (x : Q) (k : Nat) : Eq (sumListQ (repeatQ x k)) (mul (ofNat k) x) := by
  induction k with
  | zero => unfold repeatQ sumListQ Eq mul zero ofNat ofInt; simp
  | succ k ih =>
    simp only [repeatQ, sumListQ]
    refine eq_trans (add_congr (eq_refl x) ih) ?_
    have hk : k + 1 = 1 + k := Nat.add_comm k 1
    rw [hk]
    have h1 : Eq (add x (mul (ofNat k) x)) (add (mul one x) (mul (ofNat k) x)) :=
      add_congr (eq_symm (one_mul x)) (eq_refl _)
    have h2 : Eq (add (mul one x) (mul (ofNat k) x)) (mul (add one (ofNat k)) x) := by
      refine eq_trans (add_congr (mul_comm one x) (mul_comm (ofNat k) x)) ?_
      exact eq_trans (eq_symm (mul_add x one (ofNat k))) (mul_comm x (add one (ofNat k)))
    exact eq_trans h1 (eq_trans h2 (mul_congr (ofNat_add 1 k) (eq_refl x)))

theorem prodListQ_repeatQ (x : Q) (k : Nat) : Eq (prodListQ (repeatQ x k)) (pow x k) := by
  induction k with
  | zero => exact eq_refl one
  | succ k ih =>
    simp only [repeatQ, prodListQ, pow]
    exact eq_trans (mul_congr (eq_refl x) ih) (mul_comm x (pow x k))

/-- Build the expanded AM-GM list for weighted items `(w, c / w)`. -/
def expandWeightedInv (c : Q) : List Nat → List Q
  | [] => []
  | w :: ws => repeatQ (mul c (inv (ofNat w))) w ++ expandWeightedInv c ws

theorem expandWeightedInv_length (c : Q) (ws : List Nat) :
    (expandWeightedInv c ws).length = ws.sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [expandWeightedInv, List.length_append, repeatQ_length, ih, List.sum_cons]

theorem ofNat_pos {w : Nat} (hw : 0 < w) : Lt zero (ofNat w) := by
  rw [lt_iff_pos_sub]; show (0 : Int) < (w : Int); omega

theorem pow_one_eq_one (k : Nat) : Eq (pow one k) one := by
  induction k with
  | zero => exact eq_refl one
  | succ k ih => exact eq_trans (mul_congr ih (eq_refl one)) (mul_one one)

theorem expandWeightedInv_pos {c : Q} (hc : Lt zero c) {ws : List Nat} (hws : ∀ w ∈ ws, 0 < w) :
    ∀ x ∈ expandWeightedInv c ws, Lt zero x := by
  induction ws with
  | nil => intro _ hx; cases hx
  | cons w ws ih =>
    intro x hx
    simp only [expandWeightedInv, List.mem_append] at hx
    cases hx with
    | inl h1 =>
      rw [repeatQ_mem h1]
      exact mul_pos_of_pos hc (inv_pos_of_pos (ofNat_pos (hws w (List.Mem.head _))))
    | inr h2 =>
      exact ih (fun y hy => hws y (List.Mem.tail _ hy)) x h2

theorem sumListQ_expandWeightedInv (c : Q) {ws : List Nat} (hws : ∀ w ∈ ws, 0 < w) :
    Eq (sumListQ (expandWeightedInv c ws)) (mul (ofNat ws.length) c) := by
  induction ws with
  | nil => unfold expandWeightedInv sumListQ Eq mul zero ofNat ofInt; simp
  | cons w ws ih =>
    simp only [expandWeightedInv, List.length_cons]
    have h1 := sumListQ_append (repeatQ (mul c (inv (ofNat w))) w) (expandWeightedInv c ws)
    have hw : Lt zero (ofNat w) := ofNat_pos (hws w (List.Mem.head _))
    have hrep : Eq (sumListQ (repeatQ (mul c (inv (ofNat w))) w)) c := by
      refine eq_trans (sumListQ_repeatQ _ w) ?_
      refine eq_trans (eq_symm (mul_assoc (ofNat w) c (inv (ofNat w)))) ?_
      refine eq_trans (mul_congr (mul_comm (ofNat w) c) (eq_refl _)) ?_
      refine eq_trans (mul_assoc c (ofNat w) (inv (ofNat w))) ?_
      exact eq_trans (mul_congr (eq_refl c) (mul_inv_cancel_of_pos hw)) (mul_one c)
    have htail := ih (fun y hy => hws y (List.Mem.tail _ hy))
    refine eq_trans h1 (eq_trans (add_congr hrep htail) ?_)
    have hadd : ws.length + 1 = 1 + ws.length := Nat.add_comm _ _
    rw [hadd]
    have h2 : Eq (add c (mul (ofNat ws.length) c)) (mul (add one (ofNat ws.length)) c) := by
      refine eq_trans (add_congr (eq_symm (mul_one c)) (mul_comm (ofNat ws.length) c)) ?_
      exact eq_trans (eq_symm (mul_add c one (ofNat ws.length))) (mul_comm c _)
    exact eq_trans h2 (mul_congr (ofNat_add 1 ws.length) (eq_refl c))

theorem prodListQ_expandWeightedInv (c : Q) {ws : List Nat} (hws : ∀ w ∈ ws, 0 < w) :
    Eq (mul (prodListQ (expandWeightedInv c ws)) (ofNat (prodSelfPow ws))) (pow c ws.sum) := by
  induction ws with
  | nil => show (1 * 1 : Int) * 1 = 1 * (1 * 1); decide
  | cons w ws ih =>
    simp only [expandWeightedInv, prodSelfPow, List.sum_cons]
    have h1 := prodListQ_append (repeatQ (mul c (inv (ofNat w))) w) (expandWeightedInv c ws)
    have hrep := prodListQ_repeatQ (mul c (inv (ofNat w))) w
    have hpow := pow_mul_distrib c (inv (ofNat w)) w
    have hw : Lt zero (ofNat w) := ofNat_pos (hws w (List.Mem.head _))
    have hinvw : Eq (mul (pow (inv (ofNat w)) w) (ofNat (w ^ w))) one := by
      refine eq_trans (mul_congr (eq_refl _) (eq_symm (ofNat_pow w w))) ?_
      refine eq_trans (eq_symm (pow_mul_distrib (inv (ofNat w)) (ofNat w) w)) ?_
      have hcan : Eq (mul (inv (ofNat w)) (ofNat w)) one :=
        eq_trans (mul_comm _ _) (mul_inv_cancel_of_pos hw)
      exact eq_trans (pow_congr hcan w) (pow_one_eq_one w)
    have hhead : Eq (mul (prodListQ (repeatQ (mul c (inv (ofNat w))) w)) (ofNat (w ^ w))) (pow c w) := by
      refine eq_trans (mul_congr (eq_trans hrep hpow) (eq_refl _)) ?_
      refine eq_trans (mul_assoc (pow c w) (pow (inv (ofNat w)) w) (ofNat (w ^ w))) ?_
      exact eq_trans (mul_congr (eq_refl _) hinvw) (mul_one _)
    have htail := ih (fun y hy => hws y (List.Mem.tail _ hy))
    refine eq_trans (mul_congr h1 (eq_symm (ofNat_mul (w ^ w) (prodSelfPow ws)))) ?_
    refine eq_trans (mul_four_swap _ _ _ _) ?_
    exact eq_trans (mul_congr hhead htail) (eq_symm (pow_add_exp c w ws.sum))

/-- Pure-`Nat` Entropy-Free Master Inequality (`prod_self_pow_mul_len_pow_ge_sum_pow`):
    For EVERY list `ws : List Nat` of positive integers with sum `S = ws.sum` and length `H = ws.length`,
    `S ^ S ≤ H ^ S * ∏_{w ∈ ws} w^w`.
    (Zero logs, zero reals, zero `Classical.choice`!) -/
theorem prod_self_pow_mul_len_pow_ge_sum_pow (ws : List Nat) (hws : ∀ w ∈ ws, 0 < w) :
    ws.sum ^ ws.sum ≤ ws.length ^ ws.sum * prodSelfPow ws := by
  cases ws with
  | nil => simp [prodSelfPow]
  | cons w0 ws0 =>
    have hSpos : 0 < (w0 :: ws0).sum := by
      have hw0 := hws w0 (List.Mem.head _)
      simp only [List.sum_cons]; omega
    have hHpos : 0 < (w0 :: ws0).length := Nat.succ_pos _
    have hPpos : 0 < prodSelfPow (w0 :: ws0) := prodSelfPow_pos hws
    -- Proof by contradiction without S-th roots: if `H^S * P < S^S`, expand `ws` into
    -- `L = expandWeightedInv (S / H) ws` (length `S`, sum `S`, product `S^S / (H^S * P) > 1`)
    -- and scale its first entry by `(H^S * P) / S^S < 1`, yielding product `1` and sum `< S`,
    -- contradicting `am_gm_prod_one_Q`.
    cases Nat.le_total ((w0 :: ws0).sum ^ (w0 :: ws0).sum) ((w0 :: ws0).length ^ (w0 :: ws0).sum * prodSelfPow (w0 :: ws0)) with
    | inl hok => exact hok
    | inr hbad =>
      cases Nat.eq_or_lt_of_le hbad with
      | inl heq => exact heq ▸ Nat.le_refl _
      | inr hlt =>
        exfalso
        let ws' := w0 :: ws0
        let S := ws'.sum
        let H := ws'.length
        let P := prodSelfPow ws'
        let c : Q := ⟨(S : Int), H, hHpos⟩
        have hcPos : Lt zero c := by unfold Lt zero ofInt c; simp; omega
        let L := expandWeightedInv c ws'
        have hLlen : L.length = S := expandWeightedInv_length c ws'
        have hLpos : ∀ x ∈ L, Lt zero x := expandWeightedInv_pos hcPos hws
        have hLsum : Eq (sumListQ L) (ofNat S) := by
          have h1 := sumListQ_expandWeightedInv c hws
          refine eq_trans h1 ?_
          show ((H : Int) * (S : Int)) * 1 = (S : Int) * (1 * (H : Int))
          simp [Int.mul_comm]
        have hLprod : Eq (mul (prodListQ L) (ofNat P)) (pow c S) :=
          prodListQ_expandWeightedInv c hws
        cases hL : L with
        | nil =>
          have hS0 : S = 0 := by rw [← hLlen, hL]; rfl
          exact absurd hS0 (Nat.ne_of_gt hSpos)
        | cons x0 xs =>
          let r : Q := ⟨((H ^ S * P : Nat) : Int), S ^ S, Nat.pow_pos hSpos⟩
          have hrPos : Lt zero r := by
            rw [lt_iff_pos_sub]
            have hp : 0 < H ^ S * P := Nat.mul_pos (Nat.pow_pos hHpos) hPpos
            exact Int.ofNat_lt.mpr hp
          have hrLtOne : Lt r one := by
            show ((H ^ S * P : Nat) : Int) * 1 < 1 * ((S ^ S : Nat) : Int)
            simp only [Int.mul_one, Int.one_mul]
            exact Int.ofNat_lt.mpr hlt
          have hx0Pos : Lt zero x0 := hLpos x0 (hL ▸ List.Mem.head _)
          let L2 : List Q := mul x0 r :: xs
          have hL2len : L2.length = S := by
            have : (x0 :: xs).length = S := hL ▸ hLlen
            simpa [L2] using this
          have hL2pos : ∀ x ∈ L2, Lt zero x := by
            intro x hx
            simp only [L2, List.mem_cons] at hx
            cases hx with
            | inl heq => rw [heq]; exact mul_pos_of_pos hx0Pos hrPos
            | inr hxt => exact hLpos x (hL ▸ List.Mem.tail _ hxt)
          have hL2prod : Eq (prodListQ L2) one := by
            have hcPow : Eq (pow c S) ⟨((S ^ S : Nat) : Int), H ^ S, Nat.pow_pos hHpos⟩ := by
              have hpowc : ∀ k, Eq (pow c k) ⟨((S ^ k : Nat) : Int), H ^ k, Nat.pow_pos hHpos⟩ := by
                intro k
                induction k with
                | zero => show (1 : Int) * 1 = 1 * 1; rfl
                | succ k ihk =>
                  show ((pow c k).num * (S : Int)) * ((H ^ (k + 1) : Nat) : Int) =
                       ((S ^ (k + 1) : Nat) : Int) * (((pow c k).den * H : Nat) : Int)
                  have ihk' : (pow c k).num * ((H ^ k : Nat) : Int) = ((S ^ k : Nat) : Int) * ((pow c k).den : Int) := ihk
                  simp only [Nat.pow_succ, Int.natCast_mul]
                  calc (pow c k).num * (S : Int) * ((H ^ k : Nat) * (H : Int))
                      = ((pow c k).num * (H ^ k : Nat)) * ((S : Int) * (H : Int)) := by
                          simp only [Int.mul_assoc]
                          rw [Int.mul_left_comm (S : Int) (H ^ k : Nat) (H : Int)]
                    _ = ((S ^ k : Nat) * ((pow c k).den : Int)) * ((S : Int) * (H : Int)) := by rw [ihk']
                    _ = ((S ^ k : Nat) * (S : Int)) * (((pow c k).den : Int) * (H : Int)) := by
                          simp only [Int.mul_assoc]
                          rw [Int.mul_left_comm ((pow c k).den : Int) (S : Int) (H : Int)]
              exact hpowc S
            have hPL : Eq (mul (prodListQ L) r) one := by
              have hmulP : Eq (mul (prodListQ L) (ofNat P)) ⟨((S ^ S : Nat) : Int), H ^ S, Nat.pow_pos hHpos⟩ :=
                eq_trans hLprod hcPow
              have hmulP' : ((prodListQ L).num * (P : Int)) * ((H ^ S : Nat) : Int) =
                            ((S ^ S : Nat) : Int) * (((prodListQ L).den * 1 : Nat) : Int) := hmulP
              simp only [Nat.mul_one] at hmulP'
              show ((prodListQ L).num * ((H ^ S * P : Nat) : Int)) * 1 =
                   1 * (((prodListQ L).den * (S ^ S) : Nat) : Int)
              simp only [Int.natCast_mul, Int.mul_one, Int.one_mul]
              calc (prodListQ L).num * ((H ^ S : Nat) * (P : Int))
                  = ((prodListQ L).num * (P : Int)) * (H ^ S : Nat) := by
                      simp only [Int.mul_assoc]; rw [Int.mul_comm (H ^ S : Nat) (P : Int)]
                _ = (S ^ S : Nat) * ((prodListQ L).den : Int) := hmulP'
                _ = ((prodListQ L).den : Int) * (S ^ S : Nat) := Int.mul_comm _ _
            have hL2eq : Eq (prodListQ L2) (mul (prodListQ L) r) := by
              rw [hL]
              simp only [L2, prodListQ]
              refine eq_trans (mul_assoc x0 r (prodListQ xs)) ?_
              refine eq_trans (mul_congr (eq_refl x0) (mul_comm r (prodListQ xs))) ?_
              exact eq_symm (mul_assoc x0 (prodListQ xs) r)
            exact eq_trans hL2eq hPL
          have hamgm := am_gm_prod_one_Q S L2 hL2len hL2pos hL2prod
          have hx0rLt : Lt (mul x0 r) x0 := by
            have h1 := mul_lt_mul_of_pos_left hx0Pos hrLtOne
            exact lt_of_lt_of_le h1 (le_of_eq (mul_one x0))
          have hsumLt : Lt (sumListQ L2) (sumListQ L) := by
            rw [hL]
            simp only [L2, sumListQ]
            have hx0rLt' : (mul x0 r).num * (x0.den : Int) < x0.num * ((mul x0 r).den : Int) := hx0rLt
            show ((mul x0 r).num * ((sumListQ xs).den : Int) + (sumListQ xs).num * ((mul x0 r).den : Int)) *
                   ((x0.den * (sumListQ xs).den : Nat) : Int) <
                 (x0.num * ((sumListQ xs).den : Int) + (sumListQ xs).num * (x0.den : Int)) *
                   (((mul x0 r).den * (sumListQ xs).den : Nat) : Int)
            simp only [Int.natCast_mul]
            rw [Int.add_mul, Int.add_mul]
            have hposxs : 0 < ((sumListQ xs).den : Int) * ((sumListQ xs).den : Int) :=
              Int.mul_pos (sumListQ xs).den_pos_int (sumListQ xs).den_pos_int
            have h1 : (mul x0 r).num * ((sumListQ xs).den : Int) * ((x0.den : Int) * ((sumListQ xs).den : Int)) <
                      x0.num * ((sumListQ xs).den : Int) * (((mul x0 r).den : Int) * ((sumListQ xs).den : Int)) := by
              have hp : 0 < (x0.num * ((mul x0 r).den : Int) - (mul x0 r).num * (x0.den : Int)) *
                            (((sumListQ xs).den : Int) * ((sumListQ xs).den : Int)) :=
                Int.mul_pos (by omega) hposxs
              rw [Int.sub_mul] at hp
              have hl : (mul x0 r).num * (x0.den : Int) * (((sumListQ xs).den : Int) * ((sumListQ xs).den : Int)) =
                        (mul x0 r).num * ((sumListQ xs).den : Int) * ((x0.den : Int) * ((sumListQ xs).den : Int)) := by
                simp only [Int.mul_assoc]
                rw [Int.mul_left_comm (x0.den : Int) ((sumListQ xs).den : Int) ((sumListQ xs).den : Int)]
              have hr : x0.num * ((mul x0 r).den : Int) * (((sumListQ xs).den : Int) * ((sumListQ xs).den : Int)) =
                        x0.num * ((sumListQ xs).den : Int) * (((mul x0 r).den : Int) * ((sumListQ xs).den : Int)) := by
                simp only [Int.mul_assoc]
                rw [Int.mul_left_comm ((mul x0 r).den : Int) ((sumListQ xs).den : Int) ((sumListQ xs).den : Int)]
              rw [hl, hr] at hp; omega
            have h2 : (sumListQ xs).num * ((mul x0 r).den : Int) * ((x0.den : Int) * ((sumListQ xs).den : Int)) =
                      (sumListQ xs).num * (x0.den : Int) * (((mul x0 r).den : Int) * ((sumListQ xs).den : Int)) := by
              simp only [Int.mul_assoc]
              rw [Int.mul_left_comm ((mul x0 r).den : Int) (x0.den : Int) ((sumListQ xs).den : Int)]
            omega
          have hcontr : Lt (ofNat S) (ofNat S) :=
            lt_of_le_of_lt (hL2len ▸ hamgm) (lt_of_lt_of_le hsumLt (le_of_eq hLsum))
          unfold Lt at hcontr; omega

/-! ### 4. Finite Sums over `Fin n` in `Q` -/

def sumFinQ : (n : Nat) → (Fin n → Q) → Q
  | 0, _ => zero
  | n + 1, f => add (sumFinQ n (fun i => f i.castSucc)) (f (Fin.last n))

theorem sumFinQ_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, Eq (f i) (g i)) :
    Eq (sumFinQ n f) (sumFinQ n g) := by
  induction n with
  | zero => exact eq_refl zero
  | succ n ih =>
    simp only [sumFinQ]
    exact add_congr (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFinQ_add (n : Nat) (f g : Fin n → Q) :
    Eq (sumFinQ n (fun i => add (f i) (g i))) (add (sumFinQ n f) (sumFinQ n g)) := by
  induction n with
  | zero => exact eq_symm (add_zero zero)
  | succ n ih =>
    simp only [sumFinQ]
    refine eq_trans (add_congr (ih (fun i => f i.castSucc) (fun i => g i.castSucc)) (eq_refl _)) ?_
    have h4 : ∀ a b c d : Q, Eq (add (add a b) (add c d)) (add (add a c) (add b d)) := by
      intro a b c d
      refine eq_trans (add_assoc a b (add c d)) ?_
      refine eq_trans (add_congr (eq_refl a) (eq_symm (add_assoc b c d))) ?_
      refine eq_trans (add_congr (eq_refl a) (add_congr (add_comm b c) (eq_refl d))) ?_
      refine eq_trans (add_congr (eq_refl a) (add_assoc c b d)) ?_
      exact eq_symm (add_assoc a c (add b d))
    exact h4 _ _ _ _

theorem sumFinQ_le {n : Nat} {f g : Fin n → Q} (h : ∀ i, Le (f i) (g i)) :
    Le (sumFinQ n f) (sumFinQ n g) := by
  induction n with
  | zero => exact le_refl zero
  | succ n ih =>
    simp only [sumFinQ]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFinQ_ofInt (n : Nat) (f : Fin n → Int) :
    Eq (sumFinQ n (fun i => ofInt (f i))) (ofInt (sumFinInt n f)) := by
  induction n with
  | zero => exact eq_refl zero
  | succ n ih =>
    simp only [sumFinQ, sumFinInt]
    refine eq_trans (add_congr (ih (fun i => f i.castSucc)) (eq_refl _)) ?_
    unfold Eq add ofInt; simp

theorem sumFinQ_ofNat (n : Nat) (f : Fin n → Nat) :
    Eq (sumFinQ n (fun i => ofNat (f i))) (ofNat (sumFinNat n f)) := by
  induction n with
  | zero => exact eq_refl zero
  | succ n ih =>
    simp only [sumFinQ, sumFinNat]
    exact eq_trans (add_congr (ih (fun i => f i.castSucc)) (eq_refl _)) (ofNat_add _ _)

theorem sumFinQ_mul_left (n : Nat) (c : Q) (f : Fin n → Q) :
    Eq (sumFinQ n (fun i => mul c (f i))) (mul c (sumFinQ n f)) := by
  induction n with
  | zero => unfold sumFinQ Eq mul zero ofInt; simp
  | succ n ih =>
    simp only [sumFinQ]
    exact eq_trans (add_congr (ih (fun i => f i.castSucc)) (eq_refl _)) (eq_symm (mul_add c _ _))

theorem sumFinQ_const (n : Nat) (c : Q) :
    Eq (sumFinQ n (fun _ => c)) (mul (ofNat n) c) := by
  induction n with
  | zero => unfold sumFinQ Eq mul zero ofNat ofInt; simp
  | succ n ih =>
    simp only [sumFinQ]
    refine eq_trans (add_congr ih (eq_symm (one_mul c))) ?_
    have h : Eq (add (mul (ofNat n) c) (mul one c)) (mul (add (ofNat n) one) c) := by
      refine eq_trans (add_congr (mul_comm _ _) (mul_comm _ _)) ?_
      exact eq_trans (eq_symm (mul_add c (ofNat n) one)) (mul_comm c _)
    exact eq_trans h (mul_congr (ofNat_add n 1) (eq_refl c))

end Q
end ExtremalQuasirandom
