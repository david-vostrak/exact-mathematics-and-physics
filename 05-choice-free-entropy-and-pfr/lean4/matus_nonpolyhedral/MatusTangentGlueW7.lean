-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import MatusTangentBandW7

set_option exponentiation.threshold 100000

namespace MatusTangentGlueW7

open MatusTangentBandW7

theorem pow27 (m : Nat) : 27 ^ (3 * m + 1) = 27 * 3 ^ (9 * m) := by
  rw [Nat.pow_succ, Nat.mul_comm, show (27 : Nat) = 3 ^ 3 by rfl, ← Nat.pow_mul]
  congr 2
  omega

theorem pow4 (m : Nat) : 4 ^ (3 * m + 1) = 4 * 2 ^ (6 * m) := by
  rw [Nat.pow_succ, Nat.mul_comm, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  congr 2
  omega

theorem cube_le (x y : Nat) (h : x ≤ 4 * y) : x ^ 3 ≤ 64 * y ^ 3 := by
  have := Nat.pow_le_pow_left h 3
  rw [Nat.mul_pow] at this
  exact this

theorem sq_le (x y : Nat) (h : x ≤ 4 * y) : x ^ 2 ≤ 16 * y ^ 2 := by
  have := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow] at this
  exact this

theorem lone_k (m k : Nat) (hm : 1 ≤ m) :
    (3 * m + 1) ^ (3 * m * k) ≤ 4 ^ k * (3 * m) ^ (3 * m * k) := by
  have h := Nat.pow_le_pow_left (lone_atom_bound m hm) k
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  exact h

theorem mono_pow (m k : Nat) : (3 * m) ^ k ≤ (3 * m + 1) ^ k := Nat.pow_le_pow_left (by omega) k

theorem typeL1a (m : Nat) (hm : 1 ≤ m) :
    (3 * m + 1) ^ (9 * m) ≤ 256 * ((m ^ (3 * m)) ^ 3 * 27 ^ (3 * m + 1)) ∧
    (m ^ (3 * m)) ^ 3 * 27 ^ (3 * m + 1) ≤ 256 * (3 * m + 1) ^ (9 * m) := by
  have hb : (m ^ (3 * m)) ^ 3 * 27 ^ (3 * m + 1) = 27 * (3 * m) ^ (9 * m) := by
    rw [← Nat.pow_mul, pow27, Nat.mul_pow 3 m, show 3 * m * 3 = 9 * m by omega]
    rw [Nat.mul_comm (m ^ (9 * m)) (27 * 3 ^ (9 * m)), Nat.mul_assoc]
  rw [hb]
  have h1 := lone_k m 3 hm
  rw [show 3 * m * 3 = 9 * m by omega] at h1
  have h2 := mono_pow m (9 * m)
  constructor <;> omega

theorem typeL1b (m : Nat) (hm : 1 ≤ m) :
    (3 * m + 1) ^ (9 * m) * 4 ^ (3 * m + 1) ≤ 256 * (((2 * m) ^ (2 * m) * m ^ m) ^ 3 * 27 ^ (3 * m + 1)) ∧
    ((2 * m) ^ (2 * m) * m ^ m) ^ 3 * 27 ^ (3 * m + 1) ≤ 256 * ((3 * m + 1) ^ (9 * m) * 4 ^ (3 * m + 1)) := by
  have hb : ((2 * m) ^ (2 * m) * m ^ m) ^ 3 * 27 ^ (3 * m + 1) = 27 * (2 ^ (6 * m) * (3 * m) ^ (9 * m)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow 2 m, pow27, Nat.mul_pow 3 m (9 * m)]
    rw [show 2 * m * 3 = 6 * m by omega, show m * 3 = 3 * m by omega]
    rw [show 9 * m = 6 * m + 3 * m by omega, Nat.pow_add m (6 * m) (3 * m)]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have ha : (3 * m + 1) ^ (9 * m) * 4 ^ (3 * m + 1) = 4 * (2 ^ (6 * m) * (3 * m + 1) ^ (9 * m)) := by
    rw [pow4]
    simp only [Nat.mul_assoc, Nat.mul_comm]
  rw [ha, hb]
  have h1 := lone_k m 3 hm
  rw [show 3 * m * 3 = 9 * m by omega] at h1
  have h1' := Nat.mul_le_mul_left (2 ^ (6 * m)) h1
  have h2 := Nat.mul_le_mul_left (2 ^ (6 * m)) (mono_pow m (9 * m))
  rw [Nat.mul_left_comm] at h1'
  constructor <;> omega

theorem join1_cubed (m : Nat) (hm : 1 ≤ m) : (3 * m + 3) ^ (3 * m + 3) ≤ 64 * (3 * m + 1) ^ (3 * m + 3) := by
  have h := cube_le _ _ (join_one_bound m hm)
  rw [← Nat.pow_mul, ← Nat.pow_mul, show (m + 1) * 3 = 3 * m + 3 by omega] at h
  exact h

theorem join2_cubed (m : Nat) : (6 * m + 3) ^ (6 * m + 3) ≤ 64 * (6 * m + 2) ^ (6 * m + 3) := by
  have h := cube_le _ _ (join_two_bound m)
  rw [← Nat.pow_mul, ← Nat.pow_mul, show (2 * m + 1) * 3 = 6 * m + 3 by omega] at h
  exact h

theorem core1 (m : Nat) (hm : 1 ≤ m) :
    (3 * m + 1) ^ (6 * m) * (3 * m + 1) ^ (3 * m + 3) ≤ 16 * ((3 * m) ^ (6 * m) * (3 * m + 3) ^ (3 * m + 3)) ∧
    (3 * m) ^ (6 * m) * (3 * m + 3) ^ (3 * m + 3) ≤ 64 * ((3 * m + 1) ^ (6 * m) * (3 * m + 1) ^ (3 * m + 3)) := by
  have hy1 := lone_k m 2 hm
  rw [show 3 * m * 2 = 6 * m by omega] at hy1
  have hx1 := mono_pow m (6 * m)
  have hx2 := join1_cubed m hm
  have hy2 : (3 * m + 1) ^ (3 * m + 3) ≤ (3 * m + 3) ^ (3 * m + 3) := Nat.pow_le_pow_left (by omega) _
  constructor
  · have := Nat.mul_le_mul hy1 hy2
    rw [Nat.mul_assoc] at this
    exact this
  · have := Nat.mul_le_mul hx1 hx2
    rw [Nat.mul_left_comm] at this
    exact this

theorem typeJ1a (m : Nat) (hm : 1 ≤ m) :
    (3 * m + 1) ^ (9 * m + 3) ≤ 256 * (((m + 1) ^ (m + 1) * m ^ (2 * m)) ^ 3 * 27 ^ (3 * m + 1)) ∧
    ((m + 1) ^ (m + 1) * m ^ (2 * m)) ^ 3 * 27 ^ (3 * m + 1) ≤ 256 * (3 * m + 1) ^ (9 * m + 3) := by
  have hb : ((m + 1) ^ (m + 1) * m ^ (2 * m)) ^ 3 * 27 ^ (3 * m + 1) =
      (3 * m) ^ (6 * m) * (3 * m + 3) ^ (3 * m + 3) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, pow27, show 3 * m + 3 = 3 * (m + 1) by omega,
      Nat.mul_pow 3 m, Nat.mul_pow 3 (m + 1), show 2 * m * 3 = 6 * m by omega,
      show (m + 1) * 3 = 3 * (m + 1) by omega, show (27 : Nat) = 3 ^ 3 by rfl, ← Nat.pow_add 3 3 (9 * m),
      show 9 * m = 6 * m + 3 * m by omega, show 3 * (m + 1) = 3 * m + 3 by omega]
    rw [show 3 + (6 * m + 3 * m) = 6 * m + (3 * m + 3) by omega, Nat.pow_add 3 (6 * m) (3 * m + 3)]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have ha : (3 * m + 1) ^ (9 * m + 3) = (3 * m + 1) ^ (6 * m) * (3 * m + 1) ^ (3 * m + 3) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [ha, hb]
  have c := core1 m hm
  constructor <;> omega

theorem typeJ1b (m : Nat) (hm : 1 ≤ m) :
    (3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1) ≤ 256 * (((2 * m) ^ (2 * m) * (m + 1) ^ (m + 1)) ^ 3 * 27 ^ (3 * m + 1)) ∧
    ((2 * m) ^ (2 * m) * (m + 1) ^ (m + 1)) ^ 3 * 27 ^ (3 * m + 1) ≤ 256 * ((3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1)) := by
  have hb : ((2 * m) ^ (2 * m) * (m + 1) ^ (m + 1)) ^ 3 * 27 ^ (3 * m + 1) =
      2 ^ (6 * m) * ((3 * m) ^ (6 * m) * (3 * m + 3) ^ (3 * m + 3)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow 2 m, pow27,
      show 3 * m + 3 = 3 * (m + 1) by omega, Nat.mul_pow 3 m, Nat.mul_pow 3 (m + 1),
      show 2 * m * 3 = 6 * m by omega, show (m + 1) * 3 = 3 * (m + 1) by omega,
      show (27 : Nat) = 3 ^ 3 by rfl, ← Nat.pow_add 3 3 (9 * m),
      show 3 + 9 * m = 6 * m + 3 * (m + 1) by omega, Nat.pow_add 3 (6 * m) (3 * (m + 1))]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have ha : (3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1) =
      4 * (2 ^ (6 * m) * ((3 * m + 1) ^ (6 * m) * (3 * m + 1) ^ (3 * m + 3))) := by
    rw [pow4, ← Nat.pow_add, show 6 * m + (3 * m + 3) = 9 * m + 3 by omega]
    simp only [Nat.mul_assoc, Nat.mul_comm]
  rw [ha, hb]
  have c := core1 m hm
  have c1 : 2 ^ (6 * m) * ((3 * m + 1) ^ (6 * m) * (3 * m + 1) ^ (3 * m + 3)) ≤
      16 * (2 ^ (6 * m) * ((3 * m) ^ (6 * m) * (3 * m + 3) ^ (3 * m + 3))) := by
    have := Nat.mul_le_mul_left (2 ^ (6 * m)) c.1
    rwa [Nat.mul_left_comm (2 ^ (6 * m)) 16] at this
  have c2 : 2 ^ (6 * m) * ((3 * m) ^ (6 * m) * (3 * m + 3) ^ (3 * m + 3)) ≤
      64 * (2 ^ (6 * m) * ((3 * m + 1) ^ (6 * m) * (3 * m + 1) ^ (3 * m + 3))) := by
    have := Nat.mul_le_mul_left (2 ^ (6 * m)) c.2
    rwa [Nat.mul_left_comm (2 ^ (6 * m)) 64] at this
  constructor <;> omega

theorem typeJ2 (m : Nat) (hm : 1 ≤ m) :
    (3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1) ≤ 256 * (((2 * m + 1) ^ (2 * m + 1) * m ^ m) ^ 3 * 27 ^ (3 * m + 1)) ∧
    ((2 * m + 1) ^ (2 * m + 1) * m ^ m) ^ 3 * 27 ^ (3 * m + 1) ≤ 256 * ((3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1)) := by
  have hb : ((2 * m + 1) ^ (2 * m + 1) * m ^ m) ^ 3 * 27 ^ (3 * m + 1) =
      (6 * m + 3) ^ (6 * m + 3) * (3 * m) ^ (3 * m) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, pow27, show 6 * m + 3 = 3 * (2 * m + 1) by omega,
      Nat.mul_pow 3 (2 * m + 1), Nat.mul_pow 3 m, show (2 * m + 1) * 3 = 3 * (2 * m + 1) by omega,
      show m * 3 = 3 * m by omega, show (27 : Nat) = 3 ^ 3 by rfl, ← Nat.pow_add 3 3 (9 * m),
      show 3 + 9 * m = 3 * (2 * m + 1) + 3 * m by omega, Nat.pow_add 3 (3 * (2 * m + 1)) (3 * m)]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hl : 2 * ((3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1)) =
      8 * (2 ^ (6 * m) * ((3 * m + 1) ^ (6 * m + 3) * (3 * m + 1) ^ (3 * m))) := by
    rw [pow4, show 9 * m + 3 = (6 * m + 3) + 3 * m by omega, Nat.pow_add (3 * m + 1) (6 * m + 3) (3 * m)]
    generalize (3 * m + 1) ^ (6 * m + 3) * (3 * m + 1) ^ (3 * m) = X
    generalize 2 ^ (6 * m) = Y
    rw [Nat.mul_left_comm X 4 Y, ← Nat.mul_assoc, Nat.mul_comm Y X]
  have hr : (6 * m + 2) ^ (6 * m + 3) * (3 * m + 1) ^ (3 * m) =
      8 * (2 ^ (6 * m) * ((3 * m + 1) ^ (6 * m + 3) * (3 * m + 1) ^ (3 * m))) := by
    rw [show 6 * m + 2 = 2 * (3 * m + 1) by omega, Nat.mul_pow 2 (3 * m + 1),
      Nat.pow_add 2 (6 * m) 3]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.reducePow]
  have ha : 2 * ((3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1)) =
      (6 * m + 2) ^ (6 * m + 3) * (3 * m + 1) ^ (3 * m) := by rw [hl, hr]
  have hx3 := join2_cubed m
  have hy3 : (6 * m + 2) ^ (6 * m + 3) ≤ (6 * m + 3) ^ (6 * m + 3) := Nat.pow_le_pow_left (by omega) _
  have hy4 := lone_k m 1 hm
  rw [Nat.mul_one, Nat.pow_one] at hy4
  have hx4 := mono_pow m (3 * m)
  have u : 2 * ((3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1)) ≤
      4 * ((6 * m + 3) ^ (6 * m + 3) * (3 * m) ^ (3 * m)) := by
    rw [ha]
    calc (6 * m + 2) ^ (6 * m + 3) * (3 * m + 1) ^ (3 * m)
        ≤ (6 * m + 3) ^ (6 * m + 3) * (4 * (3 * m) ^ (3 * m)) := Nat.mul_le_mul hy3 hy4
      _ = 4 * ((6 * m + 3) ^ (6 * m + 3) * (3 * m) ^ (3 * m)) := Nat.mul_left_comm _ _ _
  have l : (6 * m + 3) ^ (6 * m + 3) * (3 * m) ^ (3 * m) ≤
      64 * (2 * ((3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1))) := by
    rw [ha]
    calc (6 * m + 3) ^ (6 * m + 3) * (3 * m) ^ (3 * m)
        ≤ (64 * (6 * m + 2) ^ (6 * m + 3)) * (3 * m + 1) ^ (3 * m) := Nat.mul_le_mul hx3 hx4
      _ = 64 * ((6 * m + 2) ^ (6 * m + 3) * (3 * m + 1) ^ (3 * m)) := Nat.mul_assoc _ _ _
  rw [hb]
  constructor <;> omega

def cells4 : List (List Nat) := [[0, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 1], [0, 1, 0, 1]]

def ctot (S : Nat) (cs : List Nat) (x : List Nat) : Nat :=
  ((cells4.zip cs).filter (fun p => agreeOn S x p.1)).foldl (fun a p => a + p.2) 0

def prodS (S : Nat) (cs : List Nat) : Nat :=
  ((cells4.zip cs).map (fun p => ctot S cs p.1 ^ p.2)).foldl (· * ·) 1

def typeOf (S : Nat) : Nat :=
  match xJoin S, maxBase S with
  | 0, 1 => 0
  | 0, _ => 1
  | 1, 1 => 2
  | 1, _ => 3
  | _, _ => 4

def pForm (t m : Nat) : Nat :=
  match t with
  | 0 => m ^ (3 * m)
  | 1 => (2 * m) ^ (2 * m) * m ^ m
  | 2 => (m + 1) ^ (m + 1) * m ^ (2 * m)
  | 3 => (2 * m) ^ (2 * m) * (m + 1) ^ (m + 1)
  | _ => (2 * m + 1) ^ (2 * m + 1) * m ^ m

def qForm (t : Nat) : Nat :=
  match t with
  | 0 => 1
  | 2 => 1
  | _ => 4

def lForm (t : Nat) : Nat := if t ≤ 1 then 1 else 0

theorem class_products_match :
    (List.range 8).all (fun j => (List.range 15).all (fun i =>
      prodS (i + 1) [j + 1, j + 1, j + 1, 1] == pForm (typeOf (i + 1)) (j + 1) &&
      prodS (i + 1) [1, 1, 1, 0] == qForm (typeOf (i + 1)) &&
      (lForm (typeOf (i + 1)) == if xJoin (i + 1) == 0 then 1 else 0))) = true := by decide

theorem lemma_T_prime_band (m : Nat) (hm : 1 ≤ m) :
    ((3 * m + 1) ^ (9 * m) ≤ 256 * ((m ^ (3 * m)) ^ 3 * 27 ^ (3 * m + 1)) ∧
      (m ^ (3 * m)) ^ 3 * 27 ^ (3 * m + 1) ≤ 256 * (3 * m + 1) ^ (9 * m)) ∧
    ((3 * m + 1) ^ (9 * m) * 4 ^ (3 * m + 1) ≤ 256 * (((2 * m) ^ (2 * m) * m ^ m) ^ 3 * 27 ^ (3 * m + 1)) ∧
      ((2 * m) ^ (2 * m) * m ^ m) ^ 3 * 27 ^ (3 * m + 1) ≤ 256 * ((3 * m + 1) ^ (9 * m) * 4 ^ (3 * m + 1))) ∧
    ((3 * m + 1) ^ (9 * m + 3) ≤ 256 * (((m + 1) ^ (m + 1) * m ^ (2 * m)) ^ 3 * 27 ^ (3 * m + 1)) ∧
      ((m + 1) ^ (m + 1) * m ^ (2 * m)) ^ 3 * 27 ^ (3 * m + 1) ≤ 256 * (3 * m + 1) ^ (9 * m + 3)) ∧
    ((3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1) ≤ 256 * (((2 * m) ^ (2 * m) * (m + 1) ^ (m + 1)) ^ 3 * 27 ^ (3 * m + 1)) ∧
      ((2 * m) ^ (2 * m) * (m + 1) ^ (m + 1)) ^ 3 * 27 ^ (3 * m + 1) ≤ 256 * ((3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1))) ∧
    ((3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1) ≤ 256 * (((2 * m + 1) ^ (2 * m + 1) * m ^ m) ^ 3 * 27 ^ (3 * m + 1)) ∧
      ((2 * m + 1) ^ (2 * m + 1) * m ^ m) ^ 3 * 27 ^ (3 * m + 1) ≤ 256 * ((3 * m + 1) ^ (9 * m + 3) * 4 ^ (3 * m + 1))) :=
  ⟨typeL1a m hm, typeL1b m hm, typeJ1a m hm, typeJ1b m hm, typeJ2 m hm⟩

end MatusTangentGlueW7
