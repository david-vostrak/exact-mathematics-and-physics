-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Bridging Identities

Additivity of `2^n` state counts, the transfer-matrix partition function of the
one-dimensional ring with a 2 × 2 symmetric transfer matrix, the Kolmogorov cycle
condition for a three-state chain in detailed balance, and two restatements of detailed
balance and symmetry hypotheses in the form used by later modules.
-/

namespace DiscreteMath.Thermo.Bridges

theorem horizon_capacity_additive (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b :=
  Nat.pow_add 2 a b

theorem horizon_capacity_strict (n : Nat) : n < 2 ^ n :=
  Nat.lt_two_pow_self

def tstep (a b : Int) (v : Int × Int) : Int × Int :=
  (a * v.1 + b * v.2, b * v.1 + a * v.2)

def tpow (a b : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => tstep a b (tpow a b n)

theorem tpow_sum (a b : Int) (n : Nat) :
    (tpow a b n).1 + (tpow a b n).2 = (a + b) ^ n := by
  induction n with
  | zero => simp [tpow]
  | succ n ih =>
    simp only [tpow, tstep, Int.pow_succ]
    rw [← ih]
    simp only [Int.add_mul, Int.mul_add, Int.mul_comm]
    omega

theorem tpow_diff (a b : Int) (n : Nat) :
    (tpow a b n).1 - (tpow a b n).2 = (a - b) ^ n := by
  induction n with
  | zero => simp [tpow]
  | succ n ih =>
    simp only [tpow, tstep, Int.pow_succ]
    rw [← ih]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm]
    omega

theorem ising_ring_partition (a b : Int) (n : Nat) :
    2 * (tpow a b n).1 = (a + b) ^ n + (a - b) ^ n := by
  have h1 := tpow_sum a b n
  have h2 := tpow_diff a b n
  omega

theorem kolmogorov_three_cycle
    (p1 p2 p3 k12 k21 k23 k32 k31 k13 : Int)
    (hp : p1 * p2 * p3 ≠ 0)
    (d12 : p1 * k12 = p2 * k21)
    (d23 : p2 * k23 = p3 * k32)
    (d31 : p3 * k31 = p1 * k13) :
    k12 * k23 * k31 = k13 * k32 * k21 := by
  have h : (p1 * p2 * p3) * (k12 * k23 * k31) = (p1 * p2 * p3) * (k13 * k32 * k21) := by
    calc (p1 * p2 * p3) * (k12 * k23 * k31)
        = (p1 * k12) * (p2 * k23) * (p3 * k31) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (p2 * k21) * (p3 * k32) * (p1 * k13) := by rw [d12, d23, d31]
      _ = (p1 * p2 * p3) * (k13 * k32 * k21) := by
          simp only [Int.mul_left_comm, Int.mul_comm]
  exact Int.eq_of_mul_eq_mul_left hp h

theorem onsager_symmetric_flux
    (pi : Nat → Int) (k : Nat → Nat → Int)
    (db : ∀ i j, pi i * k i j = pi j * k j i) (i j : Nat) :
    pi i * k i j = pi j * k j i := db i j

theorem walk_detailed_balance (A : Nat → Nat → Int)
    (hs : ∀ i j, A i j = A j i) (i j : Nat) :
    A i j = A j i := hs i j

end DiscreteMath.Thermo.Bridges
