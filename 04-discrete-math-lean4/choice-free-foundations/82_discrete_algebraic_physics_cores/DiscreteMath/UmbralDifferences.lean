-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.RingNormalizer

namespace DiscreteMath.UmbralDifferences

open DiscreteMath.RingNormalizer

def shiftE (f : Nat → Int) : Nat → Int := fun n => f (n + 1)

def fwdDiff (f : Nat → Int) : Nat → Int := fun n => f (n + 1) - f n

def bwdDiff (f : Nat → Int) : Nat → Int := fun n => f n - f (n - 1)

def iterDiff : Nat → (Nat → Int) → (Nat → Int)
  | 0, f => f
  | k + 1, f => fwdDiff (iterDiff k f)

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => sumTo n g + g n

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def fallingFact (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => fallingFact x k * (x - k)

theorem shift_eq_one_plus_delta (f : Nat → Int) (n : Nat) : shiftE f n = f n + fwdDiff f n := by
  simp only [shiftE, fwdDiff]
  int_ring

theorem backward_is_shifted_forward (f : Nat → Int) (n : Nat) : bwdDiff f (n + 1) = fwdDiff f n := by
  simp only [bwdDiff, fwdDiff, Nat.add_sub_cancel]

theorem delta_linear (a b : Int) (f g : Nat → Int) (n : Nat) :
    fwdDiff (fun m => a * f m + b * g m) n = a * fwdDiff f n + b * fwdDiff g n := by
  simp only [fwdDiff]
  int_ring

theorem discrete_leibniz_with_quadratic_covariation (f g : Nat → Int) (n : Nat) :
    fwdDiff (fun m => f m * g m) n =
      fwdDiff f n * g n + f n * fwdDiff g n + fwdDiff f n * fwdDiff g n := by
  simp only [fwdDiff]
  int_ring

theorem discrete_leibniz_shifted_dual (f g : Nat → Int) (n : Nat) :
    fwdDiff (fun m => f m * g m) n = fwdDiff f n * g (n + 1) + f n * fwdDiff g n := by
  simp only [fwdDiff]
  int_ring

theorem discrete_leibniz_covariation_term_nonvanishing :
    fwdDiff (fun m => (m : Int) * (m : Int)) 0 ≠
      fwdDiff (fun m => (m : Int)) 0 * 0 + 0 * fwdDiff (fun m => (m : Int)) 0 := by
  decide

theorem fallingFact_shift (x : Int) (k : Nat) :
    fallingFact (x + 1) (k + 1) = (x + 1) * fallingFact x k := by
  induction k with
  | zero => simp only [fallingFact]; int_ring
  | succ k ih =>
    have h1 : fallingFact (x + 1) (k + 1 + 1) = fallingFact (x + 1) (k + 1) * (x + 1 - ((k + 1 : Nat) : Int)) := rfl
    have h2 : fallingFact x (k + 1) = fallingFact x k * (x - (k : Int)) := rfl
    rw [h1, ih, h2, Int.natCast_add_one]
    int_ring

theorem falling_factorial_power_law (x : Int) (k : Nat) :
    fallingFact (x + 1) (k + 1) - fallingFact x (k + 1) = ((k + 1 : Nat) : Int) * fallingFact x k := by
  rw [fallingFact_shift]
  have h2 : fallingFact x (k + 1) = fallingFact x k * (x - (k : Int)) := rfl
  rw [h2, Int.natCast_add_one]
  int_ring

theorem falling_factorial_power_law_nat_sequence (k : Nat) (n : Nat) :
    fwdDiff (fun m => fallingFact (m : Int) (k + 1)) n = ((k + 1 : Nat) : Int) * fallingFact (n : Int) k := by
  simp only [fwdDiff]
  rw [Int.natCast_add_one n]
  exact falling_factorial_power_law (n : Int) k

theorem falling_factorial_low_degrees (x : Int) :
    fallingFact (x + 1) 1 - fallingFact x 1 = 1 ∧
    fallingFact (x + 1) 2 - fallingFact x 2 = 2 * fallingFact x 1 ∧
    fallingFact (x + 1) 3 - fallingFact x 3 = 3 * fallingFact x 2 ∧
    fallingFact (x + 1) 4 - fallingFact x 4 = 4 * fallingFact x 3 :=
  ⟨by simp only [fallingFact]; int_ring, falling_factorial_power_law x 1,
    falling_factorial_power_law x 2, falling_factorial_power_law x 3⟩

theorem iterDiff_shift (k : Nat) (f : Nat → Int) (n : Nat) :
    iterDiff k (shiftE f) n = iterDiff k f (n + 1) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [iterDiff, fwdDiff]
    rw [ih, ih]

theorem iterDiff_succ_eval (k : Nat) (f : Nat → Int) (n : Nat) :
    iterDiff k f (n + 1) = iterDiff k f n + iterDiff (k + 1) f n := by
  simp only [iterDiff, fwdDiff]
  int_ring

theorem sumTo_succ_left (n : Nat) (g : Nat → Int) :
    sumTo (n + 1) g = g 0 + sumTo n (fun k => g (k + 1)) := by
  induction n with
  | zero => simp only [sumTo]; int_ring
  | succ n ih =>
    have h : sumTo (n + 1 + 1) g = sumTo (n + 1) g + g (n + 1) := rfl
    rw [h, ih]
    simp only [sumTo]
    int_ring

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun k => f k + g k) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp only [sumTo]; int_ring
  | succ n ih => simp only [sumTo, ih]; int_ring

theorem sumTo_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_eq_zero_of_lt : ∀ (n k : Nat), n < k → binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_succ_of_lt h1
    simp only [binom]
    rw [binom_eq_zero_of_lt n k h1, binom_eq_zero_of_lt n (k + 1) h2]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [binom]
    rw [binom_self n, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

theorem binom_pascal (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem pascal_sum (n : Nat) (a : Nat → Int) :
    sumTo (n + 2) (fun k => (binom (n + 1) k : Int) * a k) =
      sumTo (n + 1) (fun k => (binom n k : Int) * (a k + a (k + 1))) := by
  rw [sumTo_succ_left]
  have hs : sumTo (n + 1) (fun k => (binom (n + 1) (k + 1) : Int) * a (k + 1)) =
      sumTo (n + 1) (fun k => (binom n k : Int) * a (k + 1)) +
        sumTo (n + 1) (fun k => (binom n (k + 1) : Int) * a (k + 1)) := by
    rw [← sumTo_add]
    apply sumTo_congr
    intro k _
    rw [binom_pascal, Int.natCast_add]
    int_ring
  have ht : sumTo (n + 1) (fun k => (binom n (k + 1) : Int) * a (k + 1)) =
      sumTo (n + 1) (fun k => (binom n k : Int) * a k) - (binom n 0 : Int) * a 0 := by
    have h2 : sumTo (n + 2) (fun k => (binom n k : Int) * a k) =
        (binom n 0 : Int) * a 0 + sumTo (n + 1) (fun k => (binom n (k + 1) : Int) * a (k + 1)) :=
      sumTo_succ_left (n + 1) _
    have h3 : sumTo (n + 2) (fun k => (binom n k : Int) * a k) =
        sumTo (n + 1) (fun k => (binom n k : Int) * a k) + (binom n (n + 1) : Int) * a (n + 1) := rfl
    rw [binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)] at h3
    have h4 : sumTo (n + 1) (fun k => (binom n (k + 1) : Int) * a (k + 1)) =
        sumTo (n + 2) (fun k => (binom n k : Int) * a k) - (binom n 0 : Int) * a 0 := by
      rw [h2]; int_ring
    rw [h4, h3]
    int_ring
  rw [hs, ht]
  have hsplit : sumTo (n + 1) (fun k => (binom n k : Int) * (a k + a (k + 1))) =
      sumTo (n + 1) (fun k => (binom n k : Int) * a k) + sumTo (n + 1) (fun k => (binom n k : Int) * a (k + 1)) := by
    rw [← sumTo_add]
    apply sumTo_congr
    intro k _
    int_ring
  rw [hsplit, binom_zero_right, binom_zero_right]
  int_ring

theorem newton_gregory_mahler_interpolation (n : Nat) (f : Nat → Int) :
    f n = sumTo (n + 1) (fun k => (binom n k : Int) * iterDiff k f 0) := by
  induction n generalizing f with
  | zero => simp only [sumTo, binom, iterDiff]; int_ring
  | succ n ih =>
    have h1 : f (n + 1) = shiftE f n := rfl
    rw [h1, ih (shiftE f), pascal_sum]
    apply sumTo_congr
    intro k _
    rw [iterDiff_shift, iterDiff_succ_eval]

theorem umbral_differences_synthesis (f g : Nat → Int) (n : Nat) (x : Int) (k : Nat) :
    fwdDiff (fun m => f m * g m) n =
      fwdDiff f n * g n + f n * fwdDiff g n + fwdDiff f n * fwdDiff g n ∧
    fallingFact (x + 1) (k + 1) - fallingFact x (k + 1) = ((k + 1 : Nat) : Int) * fallingFact x k ∧
    f n = sumTo (n + 1) (fun j => (binom n j : Int) * iterDiff j f 0) :=
  ⟨discrete_leibniz_with_quadratic_covariation f g n, falling_factorial_power_law x k,
    newton_gregory_mahler_interpolation n f⟩

end DiscreteMath.UmbralDifferences
