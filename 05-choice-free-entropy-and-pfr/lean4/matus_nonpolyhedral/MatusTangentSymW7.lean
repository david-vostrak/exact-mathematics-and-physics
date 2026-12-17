-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import MatusTangentGlueW7

set_option linter.unusedSimpArgs false

namespace MatusTangentSymW7

open MatusTangentBandW7 MatusTangentGlueW7

def agreeB (S i j : Nat) : Bool := agreeOn S (cells4.getD i []) (cells4.getD j [])

def ctotSym (S i : Nat) (m : Nat) : Nat :=
  (if agreeB S i 0 then m else 0) + (if agreeB S i 1 then m else 0) + (if agreeB S i 2 then m else 0) +
  (if agreeB S i 3 then 1 else 0)

theorem ctot_eq (S : Nat) (m : Nat) (i : Nat) (hi : i < 4) :
    ctot S [m, m, m, 1] (cells4.getD i []) = ctotSym S i m := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with h | h | h | h <;> subst h <;>
    simp [ctot, ctotSym, agreeB, cells4, List.filter, List.zip, List.zipWith] <;>
    split <;> split <;> split <;> split <;> simp_all <;> omega

theorem prodS_expand (S m : Nat) :
    prodS S [m, m, m, 1] =
      ctotSym S 0 m ^ m * ctotSym S 1 m ^ m * ctotSym S 2 m ^ m * ctotSym S 3 m ^ 1 := by
  have e0 := ctot_eq S m 0 (by decide)
  have e1 := ctot_eq S m 1 (by decide)
  have e2 := ctot_eq S m 2 (by decide)
  have e3 := ctot_eq S m 3 (by decide)
  simp only [cells4, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at e0 e1 e2 e3
  simp only [prodS, cells4, List.zip, List.zipWith, List.map, List.foldl, Nat.one_mul]
  rw [e0, e1, e2, e3]

def pSplit (t m : Nat) : Nat :=
  match t with
  | 0 => m ^ m * m ^ m * m ^ m
  | 1 => (2 * m) ^ m * (2 * m) ^ m * m ^ m
  | 2 => (m + 1) ^ m * (m + 1) * m ^ m * m ^ m
  | 3 => (2 * m) ^ m * (2 * m) ^ m * (m + 1) ^ m * (m + 1)
  | _ => (2 * m + 1) ^ m * (2 * m + 1) ^ m * (2 * m + 1) * m ^ m

theorem split0 (m : Nat) : pForm 0 m = pSplit 0 m := by
  show m ^ (3 * m) = m ^ m * m ^ m * m ^ m
  rw [← Nat.pow_add, ← Nat.pow_add]
  congr 1
  omega

theorem split1 (m : Nat) : pForm 1 m = pSplit 1 m := by
  show (2 * m) ^ (2 * m) * m ^ m = (2 * m) ^ m * (2 * m) ^ m * m ^ m
  rw [← Nat.pow_add (2 * m) m m, ← Nat.two_mul m]

theorem split2 (m : Nat) : pForm 2 m = pSplit 2 m := by
  show (m + 1) ^ (m + 1) * m ^ (2 * m) = (m + 1) ^ m * (m + 1) * m ^ m * m ^ m
  rw [Nat.pow_succ, Nat.mul_assoc ((m + 1) ^ m * (m + 1)) (m ^ m) (m ^ m), ← Nat.pow_add m m m, ← Nat.two_mul m]

theorem split3 (m : Nat) : pForm 3 m = pSplit 3 m := by
  show (2 * m) ^ (2 * m) * (m + 1) ^ (m + 1) = (2 * m) ^ m * (2 * m) ^ m * (m + 1) ^ m * (m + 1)
  rw [← Nat.pow_add (2 * m) m m, ← Nat.two_mul m, Nat.pow_succ, Nat.mul_assoc ((2 * m) ^ (2 * m))]

theorem split4 (m : Nat) : pForm 4 m = pSplit 4 m := by
  show (2 * m + 1) ^ (2 * m + 1) * m ^ m = (2 * m + 1) ^ m * (2 * m + 1) ^ m * (2 * m + 1) * m ^ m
  rw [Nat.pow_succ, ← Nat.pow_add (2 * m + 1) m m, ← Nat.two_mul m]

theorem prodS_sym_1 (m : Nat) : prodS 1 [m, m, m, 1] = pForm (typeOf 1) m := by
  rw [show typeOf 1 = 4 by decide, split4, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_2 (m : Nat) : prodS 2 [m, m, m, 1] = pForm (typeOf 2) m := by
  rw [show typeOf 2 = 3 by decide, split3, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_3 (m : Nat) : prodS 3 [m, m, m, 1] = pForm (typeOf 3) m := by
  rw [show typeOf 3 = 1 by decide, split1, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_4 (m : Nat) : prodS 4 [m, m, m, 1] = pForm (typeOf 4) m := by
  rw [show typeOf 4 = 4 by decide, split4, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_5 (m : Nat) : prodS 5 [m, m, m, 1] = pForm (typeOf 5) m := by
  rw [show typeOf 5 = 2 by decide, split2, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_6 (m : Nat) : prodS 6 [m, m, m, 1] = pForm (typeOf 6) m := by
  rw [show typeOf 6 = 2 by decide, split2, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_7 (m : Nat) : prodS 7 [m, m, m, 1] = pForm (typeOf 7) m := by
  rw [show typeOf 7 = 0 by decide, split0, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_8 (m : Nat) : prodS 8 [m, m, m, 1] = pForm (typeOf 8) m := by
  rw [show typeOf 8 = 3 by decide, split3, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_9 (m : Nat) : prodS 9 [m, m, m, 1] = pForm (typeOf 9) m := by
  rw [show typeOf 9 = 2 by decide, split2, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_10 (m : Nat) : prodS 10 [m, m, m, 1] = pForm (typeOf 10) m := by
  rw [show typeOf 10 = 0 by decide, split0, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_11 (m : Nat) : prodS 11 [m, m, m, 1] = pForm (typeOf 11) m := by
  rw [show typeOf 11 = 0 by decide, split0, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_12 (m : Nat) : prodS 12 [m, m, m, 1] = pForm (typeOf 12) m := by
  rw [show typeOf 12 = 1 by decide, split1, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_13 (m : Nat) : prodS 13 [m, m, m, 1] = pForm (typeOf 13) m := by
  rw [show typeOf 13 = 0 by decide, split0, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_14 (m : Nat) : prodS 14 [m, m, m, 1] = pForm (typeOf 14) m := by
  rw [show typeOf 14 = 0 by decide, split0, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prodS_sym_15 (m : Nat) : prodS 15 [m, m, m, 1] = pForm (typeOf 15) m := by
  rw [show typeOf 15 = 0 by decide, split0, prodS_expand]
  simp (config := { decide := true }) [ctotSym, pSplit, ← Nat.two_mul]
  try simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

def bandUp (S m : Nat) : Prop :=
  (3 * m + 1) ^ (3 * (3 * m + 1) - 3 * lForm (typeOf S)) * prodS S [1, 1, 1, 0] ^ (3 * m + 1) ≤
    256 * (prodS S [m, m, m, 1] ^ 3 * 27 ^ (3 * m + 1))

def bandLo (S m : Nat) : Prop :=
  prodS S [m, m, m, 1] ^ 3 * 27 ^ (3 * m + 1) ≤
    256 * ((3 * m + 1) ^ (3 * (3 * m + 1) - 3 * lForm (typeOf S)) * prodS S [1, 1, 1, 0] ^ (3 * m + 1))

theorem band_1 (m : Nat) (hm : 1 ≤ m) : bandUp 1 m ∧ bandLo 1 m := by
  unfold bandUp bandLo
  rw [prodS_sym_1, show prodS 1 [1, 1, 1, 0] = 4 by decide, show typeOf 1 = 4 by decide,
    show lForm 4 = 0 by decide, show 3 * (3 * m + 1) - 3 * 0 = 9 * m + 3 by omega, show pForm 4 m = (2 * m + 1) ^ (2 * m + 1) * m ^ m from rfl]
  exact typeJ2 m hm

theorem band_2 (m : Nat) (hm : 1 ≤ m) : bandUp 2 m ∧ bandLo 2 m := by
  unfold bandUp bandLo
  rw [prodS_sym_2, show prodS 2 [1, 1, 1, 0] = 4 by decide, show typeOf 2 = 3 by decide,
    show lForm 3 = 0 by decide, show 3 * (3 * m + 1) - 3 * 0 = 9 * m + 3 by omega, show pForm 3 m = (2 * m) ^ (2 * m) * (m + 1) ^ (m + 1) from rfl]
  exact typeJ1b m hm

theorem band_3 (m : Nat) (hm : 1 ≤ m) : bandUp 3 m ∧ bandLo 3 m := by
  unfold bandUp bandLo
  rw [prodS_sym_3, show prodS 3 [1, 1, 1, 0] = 4 by decide, show typeOf 3 = 1 by decide,
    show lForm 1 = 1 by decide, show 3 * (3 * m + 1) - 3 * 1 = 9 * m by omega, show pForm 1 m = (2 * m) ^ (2 * m) * m ^ m from rfl]
  exact typeL1b m hm

theorem band_4 (m : Nat) (hm : 1 ≤ m) : bandUp 4 m ∧ bandLo 4 m := by
  unfold bandUp bandLo
  rw [prodS_sym_4, show prodS 4 [1, 1, 1, 0] = 4 by decide, show typeOf 4 = 4 by decide,
    show lForm 4 = 0 by decide, show 3 * (3 * m + 1) - 3 * 0 = 9 * m + 3 by omega, show pForm 4 m = (2 * m + 1) ^ (2 * m + 1) * m ^ m from rfl]
  exact typeJ2 m hm

theorem band_5 (m : Nat) (hm : 1 ≤ m) : bandUp 5 m ∧ bandLo 5 m := by
  unfold bandUp bandLo
  rw [prodS_sym_5, show prodS 5 [1, 1, 1, 0] = 1 by decide, show typeOf 5 = 2 by decide,
    show lForm 2 = 0 by decide, show 3 * (3 * m + 1) - 3 * 0 = 9 * m + 3 by omega, Nat.one_pow, Nat.mul_one, show pForm 2 m = (m + 1) ^ (m + 1) * m ^ (2 * m) from rfl]
  exact typeJ1a m hm

theorem band_6 (m : Nat) (hm : 1 ≤ m) : bandUp 6 m ∧ bandLo 6 m := by
  unfold bandUp bandLo
  rw [prodS_sym_6, show prodS 6 [1, 1, 1, 0] = 1 by decide, show typeOf 6 = 2 by decide,
    show lForm 2 = 0 by decide, show 3 * (3 * m + 1) - 3 * 0 = 9 * m + 3 by omega, Nat.one_pow, Nat.mul_one, show pForm 2 m = (m + 1) ^ (m + 1) * m ^ (2 * m) from rfl]
  exact typeJ1a m hm

theorem band_7 (m : Nat) (hm : 1 ≤ m) : bandUp 7 m ∧ bandLo 7 m := by
  unfold bandUp bandLo
  rw [prodS_sym_7, show prodS 7 [1, 1, 1, 0] = 1 by decide, show typeOf 7 = 0 by decide,
    show lForm 0 = 1 by decide, show 3 * (3 * m + 1) - 3 * 1 = 9 * m by omega, Nat.one_pow, Nat.mul_one, show pForm 0 m = m ^ (3 * m) from rfl]
  exact typeL1a m hm

theorem band_8 (m : Nat) (hm : 1 ≤ m) : bandUp 8 m ∧ bandLo 8 m := by
  unfold bandUp bandLo
  rw [prodS_sym_8, show prodS 8 [1, 1, 1, 0] = 4 by decide, show typeOf 8 = 3 by decide,
    show lForm 3 = 0 by decide, show 3 * (3 * m + 1) - 3 * 0 = 9 * m + 3 by omega, show pForm 3 m = (2 * m) ^ (2 * m) * (m + 1) ^ (m + 1) from rfl]
  exact typeJ1b m hm

theorem band_9 (m : Nat) (hm : 1 ≤ m) : bandUp 9 m ∧ bandLo 9 m := by
  unfold bandUp bandLo
  rw [prodS_sym_9, show prodS 9 [1, 1, 1, 0] = 1 by decide, show typeOf 9 = 2 by decide,
    show lForm 2 = 0 by decide, show 3 * (3 * m + 1) - 3 * 0 = 9 * m + 3 by omega, Nat.one_pow, Nat.mul_one, show pForm 2 m = (m + 1) ^ (m + 1) * m ^ (2 * m) from rfl]
  exact typeJ1a m hm

theorem band_10 (m : Nat) (hm : 1 ≤ m) : bandUp 10 m ∧ bandLo 10 m := by
  unfold bandUp bandLo
  rw [prodS_sym_10, show prodS 10 [1, 1, 1, 0] = 1 by decide, show typeOf 10 = 0 by decide,
    show lForm 0 = 1 by decide, show 3 * (3 * m + 1) - 3 * 1 = 9 * m by omega, Nat.one_pow, Nat.mul_one, show pForm 0 m = m ^ (3 * m) from rfl]
  exact typeL1a m hm

theorem band_11 (m : Nat) (hm : 1 ≤ m) : bandUp 11 m ∧ bandLo 11 m := by
  unfold bandUp bandLo
  rw [prodS_sym_11, show prodS 11 [1, 1, 1, 0] = 1 by decide, show typeOf 11 = 0 by decide,
    show lForm 0 = 1 by decide, show 3 * (3 * m + 1) - 3 * 1 = 9 * m by omega, Nat.one_pow, Nat.mul_one, show pForm 0 m = m ^ (3 * m) from rfl]
  exact typeL1a m hm

theorem band_12 (m : Nat) (hm : 1 ≤ m) : bandUp 12 m ∧ bandLo 12 m := by
  unfold bandUp bandLo
  rw [prodS_sym_12, show prodS 12 [1, 1, 1, 0] = 4 by decide, show typeOf 12 = 1 by decide,
    show lForm 1 = 1 by decide, show 3 * (3 * m + 1) - 3 * 1 = 9 * m by omega, show pForm 1 m = (2 * m) ^ (2 * m) * m ^ m from rfl]
  exact typeL1b m hm

theorem band_13 (m : Nat) (hm : 1 ≤ m) : bandUp 13 m ∧ bandLo 13 m := by
  unfold bandUp bandLo
  rw [prodS_sym_13, show prodS 13 [1, 1, 1, 0] = 1 by decide, show typeOf 13 = 0 by decide,
    show lForm 0 = 1 by decide, show 3 * (3 * m + 1) - 3 * 1 = 9 * m by omega, Nat.one_pow, Nat.mul_one, show pForm 0 m = m ^ (3 * m) from rfl]
  exact typeL1a m hm

theorem band_14 (m : Nat) (hm : 1 ≤ m) : bandUp 14 m ∧ bandLo 14 m := by
  unfold bandUp bandLo
  rw [prodS_sym_14, show prodS 14 [1, 1, 1, 0] = 1 by decide, show typeOf 14 = 0 by decide,
    show lForm 0 = 1 by decide, show 3 * (3 * m + 1) - 3 * 1 = 9 * m by omega, Nat.one_pow, Nat.mul_one, show pForm 0 m = m ^ (3 * m) from rfl]
  exact typeL1a m hm

theorem band_15 (m : Nat) (hm : 1 ≤ m) : bandUp 15 m ∧ bandLo 15 m := by
  unfold bandUp bandLo
  rw [prodS_sym_15, show prodS 15 [1, 1, 1, 0] = 1 by decide, show typeOf 15 = 0 by decide,
    show lForm 0 = 1 by decide, show 3 * (3 * m + 1) - 3 * 1 = 9 * m by omega, Nat.one_pow, Nat.mul_one, show pForm 0 m = m ^ (3 * m) from rfl]
  exact typeL1a m hm

theorem lemma_T_prime_all_masks (m : Nat) (hm : 1 ≤ m) (S : Nat) (h1 : 1 ≤ S) (h2 : S ≤ 15) :
    bandUp S m ∧ bandLo S m := by
  have h : S = 1 ∨ S = 2 ∨ S = 3 ∨ S = 4 ∨ S = 5 ∨ S = 6 ∨ S = 7 ∨ S = 8 ∨ S = 9 ∨ S = 10 ∨
      S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact band_1 m hm
  · exact band_2 m hm
  · exact band_3 m hm
  · exact band_4 m hm
  · exact band_5 m hm
  · exact band_6 m hm
  · exact band_7 m hm
  · exact band_8 m hm
  · exact band_9 m hm
  · exact band_10 m hm
  · exact band_11 m hm
  · exact band_12 m hm
  · exact band_13 m hm
  · exact band_14 m hm
  · exact band_15 m hm

end MatusTangentSymW7
