-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.

namespace MatusTangentBandW7

def cells : List (List Nat) := [[0, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 1]]

def xcell : List Nat := [0, 1, 0, 1]

def agreeOn (S : Nat) (x y : List Nat) : Bool :=
  (List.range 4).all (fun i => (S >>> i) % 2 == 0 || x.getD i 0 == y.getD i 0)

def classSize (S : Nat) (y : List Nat) : Nat := (cells.filter (fun z => agreeOn S y z)).length

def xJoin (S : Nat) : Nat := classSize S xcell

def maxBase (S : Nat) : Nat := (cells.map (fun y => classSize S y)).foldl max 0

def typeTable : List (Nat × Nat × Nat) :=
  [(1, 2, 2), (2, 1, 2), (3, 0, 2), (4, 2, 2), (5, 1, 1), (6, 1, 1), (7, 0, 1),
   (8, 1, 2), (9, 1, 1), (10, 0, 1), (11, 0, 1), (12, 0, 2), (13, 0, 1), (14, 0, 1), (15, 0, 1)]

theorem type_table_correct :
    typeTable.all (fun t => xJoin t.1 == t.2.1 && maxBase t.1 == t.2.2) = true := by decide

theorem type_table_complete : typeTable.map (fun t => t.1) = (List.range 15).map (fun j => j + 1) := by decide

theorem base_never_three : (List.range 15).all (fun j => maxBase (j + 1) ≤ 2) = true := by decide

theorem ppos (b n : Nat) (h : 0 < b) : 0 < b ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih h

theorem weier : ∀ (n k : Nat), k ≤ 2 * n → (2 * n + 1) ^ k * (2 * n - k) ≤ (2 * n) ^ (k + 1)
  | n, 0, _ => by simp
  | n, k + 1, h => by
    have ih := weier n k (by omega)
    have hstep : (2 * n + 1) * (2 * n - (k + 1)) ≤ 2 * n * (2 * n - k) := by
      have e : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
      rw [e, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left (by omega) _
    calc (2 * n + 1) ^ (k + 1) * (2 * n - (k + 1))
        = (2 * n + 1) ^ k * ((2 * n + 1) * (2 * n - (k + 1))) := by
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 * n + 1) (2 * n - (k + 1))]
      _ ≤ (2 * n + 1) ^ k * (2 * n * (2 * n - k)) := Nat.mul_le_mul_left _ hstep
      _ = 2 * n * ((2 * n + 1) ^ k * (2 * n - k)) := by rw [Nat.mul_left_comm]
      _ ≤ 2 * n * (2 * n) ^ (k + 1) := Nat.mul_le_mul_left _ ih
      _ = (2 * n) ^ (k + 1 + 1) := by rw [Nat.pow_succ (2 * n) (k + 1), Nat.mul_comm]

theorem half_bound (n : Nat) (hn : 1 ≤ n) : (2 * n + 1) ^ n ≤ 2 * (2 * n) ^ n := by
  have w := weier n n (by omega)
  have e : 2 * n - n = n := by omega
  rw [e, Nat.pow_succ] at w
  have w2 : n * (2 * n + 1) ^ n ≤ n * (2 * (2 * n) ^ n) := by
    calc n * (2 * n + 1) ^ n = (2 * n + 1) ^ n * n := Nat.mul_comm _ _
      _ ≤ (2 * n) ^ n * (2 * n) := w
      _ = n * (2 * (2 * n) ^ n) := by
        rw [Nat.mul_comm ((2 * n) ^ n) (2 * n), Nat.mul_assoc, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_left w2 (by omega)

theorem four_bound (n : Nat) (hn : 1 ≤ n) : (n + 1) ^ n ≤ 4 * n ^ n := by
  have h1 : (n + 1) * (4 * n) ≤ (2 * n + 1) * (2 * n + 1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm,
      Nat.reduceMul]
    omega
  have h2 : ((n + 1) * (4 * n)) ^ n ≤ ((2 * n + 1) * (2 * n + 1)) ^ n := Nat.pow_le_pow_left h1 n
  rw [Nat.mul_pow (n + 1) (4 * n) n, Nat.mul_pow (2 * n + 1) (2 * n + 1) n] at h2
  have hb := half_bound n hn
  have h3 : (2 * n + 1) ^ n * (2 * n + 1) ^ n ≤ (2 * (2 * n) ^ n) * (2 * (2 * n) ^ n) :=
    Nat.mul_le_mul hb hb
  have h4 : (2 * (2 * n) ^ n) * (2 * (2 * n) ^ n) = (4 * n ^ n) * (4 * n) ^ n := by
    rw [Nat.mul_pow 2 n n, Nat.mul_pow 4 n n]
    rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_pow 2 2 n]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have h5 : (n + 1) ^ n * (4 * n) ^ n ≤ (4 * n ^ n) * (4 * n) ^ n := by
    calc (n + 1) ^ n * (4 * n) ^ n ≤ (2 * n + 1) ^ n * (2 * n + 1) ^ n := h2
      _ ≤ (2 * (2 * n) ^ n) * (2 * (2 * n) ^ n) := h3
      _ = (4 * n ^ n) * (4 * n) ^ n := h4
  exact Nat.le_of_mul_le_mul_right h5 (ppos (4 * n) n (by omega))

theorem prefix_bound (n k : Nat) (hn : 1 ≤ n) (hk : k ≤ n) : (n + 1) ^ k ≤ 4 * n ^ k := by
  have hf := four_bound n hn
  have split : n = k + (n - k) := by omega
  have h1 : (n + 1) ^ k * n ^ (n - k) ≤ (n + 1) ^ k * (n + 1) ^ (n - k) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h2 : (n + 1) ^ k * (n + 1) ^ (n - k) = (n + 1) ^ n := by
    rw [← Nat.pow_add, ← split]
  have h3 : 4 * n ^ n = (4 * n ^ k) * n ^ (n - k) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, ← split]
  have h4 : (n + 1) ^ k * n ^ (n - k) ≤ (4 * n ^ k) * n ^ (n - k) := by
    calc (n + 1) ^ k * n ^ (n - k) ≤ (n + 1) ^ n := h2 ▸ h1
      _ ≤ 4 * n ^ n := hf
      _ = (4 * n ^ k) * n ^ (n - k) := h3
  exact Nat.le_of_mul_le_mul_right h4 (ppos _ _ (by omega))

theorem lone_atom_bound (m : Nat) (hm : 1 ≤ m) : (3 * m + 1) ^ (3 * m) ≤ 4 * (3 * m) ^ (3 * m) :=
  four_bound (3 * m) (by omega)

theorem join_two_bound (m : Nat) : (6 * m + 3) ^ (2 * m + 1) ≤ 4 * (6 * m + 2) ^ (2 * m + 1) :=
  prefix_bound (6 * m + 2) (2 * m + 1) (by omega) (by omega)

theorem join_one_bound (m : Nat) (hm : 1 ≤ m) : (3 * m + 3) ^ (m + 1) ≤ 4 * (3 * m + 1) ^ (m + 1) := by
  have hp := prefix_bound (3 * m + 1) (2 * m + 2) (by omega) (by omega)
  have hsq : (3 * m + 3) * (3 * m + 1) ≤ (3 * m + 2) * (3 * m + 2) := by
    simp only [Nat.mul_add, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm]
    omega
  have h1 : ((3 * m + 3) * (3 * m + 1)) ^ (m + 1) ≤ ((3 * m + 2) * (3 * m + 2)) ^ (m + 1) :=
    Nat.pow_le_pow_left hsq _
  rw [Nat.mul_pow, Nat.mul_pow] at h1
  have e2 : (3 * m + 2) ^ (m + 1) * (3 * m + 2) ^ (m + 1) = (3 * m + 1 + 1) ^ (2 * m + 2) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have e3 : 4 * (3 * m + 1) ^ (2 * m + 2) = (4 * (3 * m + 1) ^ (m + 1)) * (3 * m + 1) ^ (m + 1) := by
    rw [Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    omega
  have h2 : (3 * m + 3) ^ (m + 1) * (3 * m + 1) ^ (m + 1) ≤ (4 * (3 * m + 1) ^ (m + 1)) * (3 * m + 1) ^ (m + 1) := by
    calc (3 * m + 3) ^ (m + 1) * (3 * m + 1) ^ (m + 1)
        ≤ (3 * m + 2) ^ (m + 1) * (3 * m + 2) ^ (m + 1) := h1
      _ = (3 * m + 1 + 1) ^ (2 * m + 2) := e2
      _ ≤ 4 * (3 * m + 1) ^ (2 * m + 2) := hp
      _ = (4 * (3 * m + 1) ^ (m + 1)) * (3 * m + 1) ^ (m + 1) := e3
  exact Nat.le_of_mul_le_mul_right h2 (ppos _ _ (by omega))

end MatusTangentBandW7
