-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import ShannonCompilerW11
import MatusFamilyW11
import MatusWitnessW11
import FamilyCompilerW11
import SecondFamilyW11
import MatusRelabelW11
import CrossIndependenceW11

namespace SecondRelabelW11

open FarkasTransferW10 ShannonCompilerW11 MatusFamilyW11 MatusWitnessW11 FamilyCompilerW11 SecondFamilyW11
open MatusRelabelW11 CrossIndependenceW11

def vB (m : Nat) : Int := [0, 6, 5, 8, 5, 8, 7, 10, 5, 8, 8, 10, 10, 10, 10, 10].getD m 0

def hS (n : Nat) (m : Nat) : Int := vB m + (2 * (n : Int)) * wQ m

theorem evalRow_hS (r : LinRow) (n : Nat) :
    evalRow r (hS n) = evalRow r vB + (2 * (n : Int)) * evalRow r wQ := by
  induction r with
  | nil => show (0 : Int) = 0 + (2 * (n : Int)) * 0; rw [Int.mul_zero]; rfl
  | cons t rest ih =>
    show t.coeff * (vB t.idx + (2 * (n : Int)) * wQ t.idx) + evalRow rest (hS n) =
      (t.coeff * vB t.idx + evalRow rest vB) + (2 * (n : Int)) * (t.coeff * wQ t.idx + evalRow rest wQ)
    rw [ih, Int.mul_add, Int.mul_add, Int.mul_left_comm t.coeff (2 * (n : Int))]
    omega

def cls2 (x0 x1 y0 y1 z0 z1 : Int) : Bool :=
  (decide (x0 ≤ 0) && decide (x1 ≤ 0) && decide (y0 ≤ 0) && decide (y1 ≤ 0) && decide (z0 ≤ 0) && decide (z1 ≤ 0)) ||
  (decide (x0 = 2) && decide (x1 = 0) && decide (y0 ≤ 0) && decide (y1 ≤ -1) && decide (z0 ≤ 0) && decide (z1 ≤ 0)) ||
  (decide (x0 = 2) && decide (x1 = 0) && decide (y0 ≤ -1) && decide (y1 ≤ 0) && decide (z0 ≤ -1) && decide (z1 ≤ 0))

theorem classes2_ok : ∀ σ, σ ∈ perms4 →
    cls2 (evalRow (relRow σ nING2) vB) (evalRow (relRow σ nING2) wQ) (evalRow (relRow σ nIBC) vB)
      (evalRow (relRow σ nIBC) wQ) (evalRow (relRow σ nX) vB) (evalRow (relRow σ nX) wQ) = true := by decide

theorem two_le_tri_succ (t : Nat) : 2 * t ≤ tri t + 1 := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    show 2 * (k + 1) ≤ tri k + (k + 1) + 1
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; show 2 ≤ 0 + 1 + 1; exact Nat.le_refl 2
    · omega

theorem member2_from_class (x0 x1 y0 y1 z0 z1 : Int) (t n : Nat) (ht : t ≤ n)
    (hc : cls2 x0 x1 y0 y1 z0 z1 = true) :
    (t : Int) * (x0 + (2 * (n : Int)) * x1) + (y0 + (2 * (n : Int)) * y1) +
      (tri t : Int) * (z0 + (2 * (n : Int)) * z1) ≤ 0 := by
  have hT : 2 * (t : Int) ≤ (tri t : Int) + 1 := by
    have := Int.ofNat_le.mpr (two_le_tri_succ t)
    rw [Int.natCast_mul, Int.natCast_add] at this
    exact this
  have h0t : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
  have h0n : (0 : Int) ≤ 2 * (n : Int) := by omega
  have h0T : (0 : Int) ≤ (tri t : Int) := Int.natCast_nonneg _
  unfold cls2 at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with (⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ | ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩) |
      ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩
  · have e1 : (2 * (n : Int)) * x1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a2
    have e2 : (2 * (n : Int)) * y1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a4
    have e3 : (2 * (n : Int)) * z1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a6
    have f1 : (t : Int) * (x0 + (2 * (n : Int)) * x1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0t (by omega)
    have f3 : (tri t : Int) * (z0 + (2 * (n : Int)) * z1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0T (by omega)
    omega
  · subst a1; subst a2
    have e2 : (2 * (n : Int)) * y1 ≤ (2 * (n : Int)) * (-1) := Int.mul_le_mul_of_nonneg_left a4 h0n
    have e3 : (2 * (n : Int)) * z1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a6
    have f3 : (tri t : Int) * (z0 + (2 * (n : Int)) * z1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0T (by omega)
    rw [Int.mul_neg, Int.mul_one] at e2
    rw [Int.mul_zero, Int.add_zero]
    have g : (t : Int) * 2 = 2 * (t : Int) := Int.mul_comm _ _
    omega
  · subst a1; subst a2
    have e2 : (2 * (n : Int)) * y1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a4
    have e3 : (2 * (n : Int)) * z1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a6
    have f3 : (tri t : Int) * (z0 + (2 * (n : Int)) * z1) ≤ (tri t : Int) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) h0T
    rw [Int.mul_neg, Int.mul_one] at f3
    rw [Int.mul_zero, Int.add_zero]
    have g : (t : Int) * 2 = 2 * (t : Int) := Int.mul_comm _ _
    omega

theorem vB_facts : (∀ e, e ∈ elems4 → evalRow e.row vB ≤ 0) ∧ vB 0 = 0 ∧
    evalRow nING2 vB = 2 ∧ evalRow nING2 wQ = 0 ∧ evalRow nIBC vB = 0 ∧ evalRow nIBC wQ = -1 ∧
    evalRow nX vB = 0 ∧ evalRow nX wQ = 0 := by decide

theorem hS_poly (n : Nat) : IsPoly (hS n) := by
  refine ⟨fun e he => ?_, ?_⟩
  · rw [evalRow_hS]
    have h1 := vB_facts.1 e he
    have h2 := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ 2 * (n : Int) by omega) (shannon_parts2.2.1 e he)
    omega
  · show vB 0 + (2 * (n : Int)) * wQ 0 = 0
    rw [vB_facts.2.1]
    show 0 + (2 * (n : Int)) * 0 = 0
    rw [Int.mul_zero]
    rfl

theorem second_all_relabellings_do_not_suffice (n : Nat) :
    ∃ v : Nat → Int, IsPoly v ∧ (∀ σ, σ ∈ perms4 → ∀ t, t ≤ n → famGR σ t v ≤ 0) ∧
      0 < famG nING2 nIBC nX (n + 1) v := by
  refine ⟨hS n, hS_poly n, fun σ hσ t ht => ?_, ?_⟩
  · unfold famGR
    rw [evalRow_hS, evalRow_hS, evalRow_hS]
    exact member2_from_class _ _ _ _ _ _ t n ht (classes2_ok σ hσ)
  · unfold famG
    rw [evalRow_hS, evalRow_hS, evalRow_hS]
    obtain ⟨_, _, b1, b2, b3, b4, b5, b6⟩ := vB_facts
    rw [b1, b2, b3, b4, b5, b6]
    simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_neg, Int.mul_one]
    omega

end SecondRelabelW11
