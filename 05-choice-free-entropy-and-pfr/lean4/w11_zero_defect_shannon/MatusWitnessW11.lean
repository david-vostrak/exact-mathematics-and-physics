-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import ShannonCompilerW11
import MatusFamilyW11

namespace MatusWitnessW11

open FarkasTransferW10 ShannonCompilerW11 MatusFamilyW11

def elems4 : List ElemRow :=
  [.submod 1 2, .submod 5 6, .submod 9 10, .submod 13 14, .submod 1 4, .submod 3 6, .submod 9 12, .submod 11 14,
   .submod 1 8, .submod 3 10, .submod 5 12, .submod 7 14, .submod 2 4, .submod 3 5, .submod 10 12, .submod 11 13,
   .submod 2 8, .submod 3 9, .submod 6 12, .submod 7 13, .submod 4 8, .submod 5 9, .submod 6 10, .submod 7 11,
   .mono 14 1, .mono 13 2, .mono 11 4, .mono 7 8]

def vP (m : Nat) : Int := [0, 2, 2, 3, 2, 3, 3, 4, 2, 3, 4, 4, 3, 4, 4, 4].getD m 0
def vQ (m : Nat) : Int := [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1].getD m 0
def vG (m : Nat) : Int := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1].getD m 0

def comb (a b c : Int) (m : Nat) : Int := a * vP m + b * vQ m + c * vG m

def wLine (n : Nat) : Nat → Int := comb 1 (n : Int) 0

def wIrr (n : Nat) : Nat → Int := comb (2 * (n : Int) + 1) ((n : Int) * (n : Int) - 1) 2

theorem evalRow_comb (r : LinRow) (a b c : Int) :
    evalRow r (comb a b c) = a * evalRow r vP + b * evalRow r vQ + c * evalRow r vG := by
  induction r with
  | nil => show (0 : Int) = a * 0 + b * 0 + c * 0; simp only [Int.mul_zero, Int.add_zero]
  | cons t rest ih =>
    show t.coeff * (a * vP t.idx + b * vQ t.idx + c * vG t.idx) + evalRow rest (comb a b c) =
      a * (t.coeff * vP t.idx + evalRow rest vP) + b * (t.coeff * vQ t.idx + evalRow rest vQ) +
        c * (t.coeff * vG t.idx + evalRow rest vG)
    rw [ih]
    simp only [Int.mul_add]
    rw [Int.mul_left_comm t.coeff a, Int.mul_left_comm t.coeff b, Int.mul_left_comm t.coeff c]
    omega

theorem shannon_parts : (∀ e, e ∈ elems4 → evalRow e.row vP ≤ 0) ∧ (∀ e, e ∈ elems4 → evalRow e.row vQ ≤ 0) ∧
    (∀ e, e ∈ elems4 → evalRow e.row vG ≤ 0) := by decide

theorem comb_polymatroid (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∀ e, e ∈ elems4 → evalRow e.row (comb a b c) ≤ 0 := by
  intro e he
  rw [evalRow_comb]
  have h1 := Int.mul_nonpos_of_nonneg_of_nonpos ha (shannon_parts.1 e he)
  have h2 := Int.mul_nonpos_of_nonneg_of_nonpos hb (shannon_parts.2.1 e he)
  have h3 := Int.mul_nonpos_of_nonneg_of_nonpos hc (shannon_parts.2.2 e he)
  omega

theorem comb_zero (a b c : Int) : comb a b c 0 = 0 := by
  show a * 0 + b * 0 + c * 0 = 0
  simp only [Int.mul_zero, Int.add_zero]

theorem part_values : evalRow nING vP = 1 ∧ evalRow nING vQ = 0 ∧ evalRow nING vG = 0 ∧
    evalRow nIBC vP = 0 ∧ evalRow nIBC vQ = -1 ∧ evalRow nIBC vG = 0 ∧
    evalRow nX vP = 0 ∧ evalRow nX vQ = 0 ∧ evalRow nX vG = -1 := by decide

theorem two_tri (s : Nat) : 2 * (tri s : Int) = (s : Int) * (s : Int) + (s : Int) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    show 2 * ((tri k + (k + 1) : Nat) : Int) = ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) + ((k + 1 : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_one, Int.mul_add, ih]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega

theorem famV_comb (s : Nat) (a b c : Int) :
    2 * famV s (comb a b c) = 2 * ((s : Int) * a) - 2 * b - c * ((s : Int) * (s : Int) + (s : Int)) := by
  unfold famV
  rw [evalRow_comb, evalRow_comb, evalRow_comb]
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := part_values
  rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, ← two_tri s]
  generalize (s : Int) = S
  generalize (tri s : Int) = T
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_neg, Int.mul_add]
  rw [Int.mul_comm c (2 * T), Int.mul_assoc 2 T c]
  omega

theorem famV_wLine (n s : Nat) : famV s (wLine n) = (s : Int) - (n : Int) := by
  have h := famV_comb s 1 (n : Int) 0
  have e : famV s (wLine n) = famV s (comb 1 (n : Int) 0) := rfl
  rw [e]
  simp only [Int.zero_mul, Int.sub_zero, Int.mul_one] at h
  omega

theorem sq_ge_one (d : Int) (h : d ≠ 0) : 1 ≤ d * d := by
  rcases Int.lt_or_lt_of_ne h with hd | hd
  · have h1 : 1 ≤ -d := by omega
    have h2 : 1 * (-d) ≤ (-d) * (-d) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
    rw [Int.neg_mul_neg] at h2
    omega
  · have h1 : 1 ≤ d := by omega
    have h2 : 1 * d ≤ d * d := Int.mul_le_mul_of_nonneg_right h1 (by omega)
    omega

theorem famV_wIrr (n s : Nat) :
    famV s (wIrr n) = 1 - ((s : Int) - (n : Int)) * ((s : Int) - (n : Int)) := by
  have h := famV_comb s (2 * (n : Int) + 1) ((n : Int) * (n : Int) - 1) 2
  have e : famV s (wIrr n) = famV s (comb (2 * (n : Int) + 1) ((n : Int) * (n : Int) - 1) 2) := rfl
  rw [e]
  generalize famV s (comb (2 * (n : Int) + 1) ((n : Int) * (n : Int) - 1) 2) = F at h ⊢
  generalize (s : Int) = S at h ⊢
  generalize (n : Int) = N at h ⊢
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one] at h ⊢
  rw [Int.mul_left_comm S 2 N] at h
  rw [Int.mul_comm N S]
  omega

theorem line_polymatroid (n : Nat) : (∀ e, e ∈ elems4 → evalRow e.row (wLine n) ≤ 0) ∧ wLine n 0 = 0 :=
  ⟨comb_polymatroid 1 (n : Int) 0 (by omega) (by omega) (by omega), comb_zero _ _ _⟩

theorem irr_polymatroid (n : Nat) (hn : 1 ≤ n) :
    (∀ e, e ∈ elems4 → evalRow e.row (wIrr n) ≤ 0) ∧ wIrr n 0 = 0 := by
  have h1 : (1 : Int) ≤ (n : Int) := by omega
  have h2 : 1 * (n : Int) ≤ (n : Int) * (n : Int) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  exact ⟨comb_polymatroid _ _ _ (by omega) (by omega) (by omega), comb_zero _ _ _⟩

theorem no_finite_subfamily (n : Nat) :
    (∀ s, s ≤ n → famV s (wLine n) ≤ 0) ∧ 0 < famV (n + 1) (wLine n) := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [famV_wLine]; omega
  · rw [famV_wLine]; omega

theorem member_irredundant (n : Nat) :
    (∀ s, s ≠ n → famV s (wIrr n) ≤ 0) ∧ famV n (wIrr n) = 1 := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [famV_wIrr]
    have hd : (s : Int) - (n : Int) ≠ 0 := by omega
    have := sq_ge_one _ hd
    omega
  · rw [famV_wIrr, Int.sub_self, Int.mul_zero, Int.sub_zero]

def IsPoly (v : Nat → Int) : Prop := (∀ e, e ∈ elems4 → evalRow e.row v ≤ 0) ∧ v 0 = 0

theorem finite_subfamilies_do_not_suffice (n : Nat) :
    ∃ v : Nat → Int, IsPoly v ∧ (∀ s, s ≤ n → famV s v ≤ 0) ∧ 0 < famV (n + 1) v :=
  ⟨wLine n, line_polymatroid n, no_finite_subfamily n⟩

theorem each_member_irredundant (n : Nat) (hn : 1 ≤ n) :
    ∃ v : Nat → Int, IsPoly v ∧ (∀ s, s ≠ n → famV s v ≤ 0) ∧ 0 < famV n v := by
  refine ⟨wIrr n, irr_polymatroid n hn, (member_irredundant n).1, ?_⟩
  rw [(member_irredundant n).2]
  decide

end MatusWitnessW11
