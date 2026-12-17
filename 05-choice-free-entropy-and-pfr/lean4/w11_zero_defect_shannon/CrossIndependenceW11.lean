-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import ShannonCompilerW11
import MatusFamilyW11
import MatusWitnessW11
import FamilyCompilerW11
import SecondFamilyW11
import MatusRelabelW11

namespace CrossIndependenceW11

open FarkasTransferW10 ShannonCompilerW11 MatusFamilyW11 MatusWitnessW11 FamilyCompilerW11 SecondFamilyW11
open MatusRelabelW11

def famGR (σ : List Nat) (s : Nat) (v : Nat → Int) : Int :=
  (s : Int) * evalRow (relRow σ nING2) v + evalRow (relRow σ nIBC) v + (tri s : Int) * evalRow (relRow σ nX) v

def cls0 (x y z : Int) : Bool :=
  (decide (x ≤ 0) && decide (y ≤ 0) && decide (z ≤ 0)) || (decide (x = 1) && decide (y ≤ 0) && decide (z ≤ -1))

theorem member_all_t (x y z : Int) (t : Nat) (hc : cls0 x y z = true) :
    (t : Int) * x + y + (tri t : Int) * z ≤ 0 := by
  have hT : (t : Int) ≤ (tri t : Int) := Int.ofNat_le.mpr (le_tri t)
  have h0t : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
  have h0T : (0 : Int) ≤ (tri t : Int) := Int.natCast_nonneg _
  unfold cls0 at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩
  · have f1 : (t : Int) * x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0t a1
    have f3 : (tri t : Int) * z ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0T a3
    omega
  · subst a1
    have f3 : (tri t : Int) * z ≤ (tri t : Int) * (-1) := Int.mul_le_mul_of_nonneg_left a3 h0T
    rw [Int.mul_neg, Int.mul_one] at f3
    rw [Int.mul_one]
    omega

def hG2 (m : Nat) : Int := [0, 4, 4, 5, 3, 5, 5, 6, 3, 5, 5, 6, 6, 6, 6, 6].getD m 0
def hE2 (m : Nat) : Int := [0, 4, 3, 5, 2, 5, 4, 6, 3, 5, 6, 6, 4, 6, 6, 6].getD m 0

theorem hG2_facts : (∀ e, e ∈ elems4 → evalRow e.row hG2 ≤ 0) ∧ hG2 0 = 0 ∧ (∀ σ, σ ∈ perms4 →
    cls0 (evalRow (relRow σ nING) hG2) (evalRow (relRow σ nIBC) hG2) (evalRow (relRow σ nX) hG2) = true) ∧
    evalRow nING2 hG2 = 1 ∧ evalRow nIBC hG2 = -1 ∧ evalRow nX hG2 = 0 := by decide

theorem hE2_facts : (∀ e, e ∈ elems4 → evalRow e.row hE2 ≤ 0) ∧ hE2 0 = 0 ∧ (∀ σ, σ ∈ perms4 →
    cls0 (evalRow (relRow σ nING2) hE2) (evalRow (relRow σ nIBC) hE2) (evalRow (relRow σ nX) hE2) = true) ∧
    evalRow nING hE2 = 1 ∧ evalRow nIBC hE2 = -1 ∧ evalRow nX hE2 = 0 := by decide

theorem second_family_not_implied_by_first_family (s : Nat) (hs : 2 ≤ s) :
    ∃ v : Nat → Int, IsPoly v ∧ (∀ σ, σ ∈ perms4 → ∀ t, famR σ t v ≤ 0) ∧ 0 < famG nING2 nIBC nX s v := by
  refine ⟨hG2, ⟨hG2_facts.1, hG2_facts.2.1⟩, fun σ hσ t => member_all_t _ _ _ t (hG2_facts.2.2.1 σ hσ), ?_⟩
  obtain ⟨_, _, _, b1, b2, b3⟩ := hG2_facts
  unfold famG
  rw [b1, b2, b3, Int.mul_zero, Int.add_zero, Int.mul_one]
  omega

theorem first_family_not_implied_by_second_family (s : Nat) (hs : 2 ≤ s) :
    ∃ v : Nat → Int, IsPoly v ∧ (∀ σ, σ ∈ perms4 → ∀ t, famGR σ t v ≤ 0) ∧ 0 < famV s v := by
  refine ⟨hE2, ⟨hE2_facts.1, hE2_facts.2.1⟩, fun σ hσ t => member_all_t _ _ _ t (hE2_facts.2.2.1 σ hσ), ?_⟩
  obtain ⟨_, _, _, b1, b2, b3⟩ := hE2_facts
  unfold famV
  rw [b1, b2, b3, Int.mul_zero, Int.add_zero, Int.mul_one]
  omega

end CrossIndependenceW11
