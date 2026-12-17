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
import SecondIrredundantW11
import NonPolyhedralW11

namespace SecondNonPolyhedralW11

open FarkasTransferW10 ShannonCompilerW11 MatusFamilyW11 MatusWitnessW11 FamilyCompilerW11 SecondFamilyW11
open MatusRelabelW11 CrossIndependenceW11 SecondIrredundantW11 NonPolyhedralW11

def InFamG (v : Nat → Int) : Prop := IsPoly v ∧ ∀ s, famG nING2 nIBC nX s v ≤ 0

def InFamGAll (v : Nat → Int) : Prop := IsPoly v ∧ ∀ σ, σ ∈ perms4 → ∀ t, famGR σ t v ≤ 0

theorem famG_vadd (s : Nat) (v w : Nat → Int) :
    famG nING2 nIBC nX s (vadd v w) = famG nING2 nIBC nX s v + famG nING2 nIBC nX s w := by
  unfold famG
  rw [evalRow_vadd, evalRow_vadd, evalRow_vadd]
  simp only [Int.mul_add]
  omega

theorem famGR_vadd (σ : List Nat) (s : Nat) (v w : Nat → Int) : famGR σ s (vadd v w) = famGR σ s v + famGR σ s w := by
  unfold famGR
  rw [evalRow_vadd, evalRow_vadd, evalRow_vadd]
  simp only [Int.mul_add]
  omega

theorem pairG_value (n m t : Nat) (hnm : n + 2 ≤ m) :
    famG nING2 nIBC nX t (vadd (hJ n) (hJ m)) ≤ 0 := by
  rw [famG_vadd, famG_hJ, famG_hJ]
  have := sq_sum_ge_two ((t : Int) - (n : Int)) ((t : Int) - (m : Int)) (Or.inl (by omega))
  omega

theorem pairG_in_family (n m : Nat) (hn : 1 ≤ n) (hnm : n + 2 ≤ m) : InFamG (vadd (hJ n) (hJ m)) :=
  ⟨isPoly_vadd _ _ (hJ_poly n hn) (hJ_poly m (by omega)), fun t => pairG_value n m t hnm⟩

theorem pairG_in_family_all (n m : Nat) (hn : 1 ≤ n) (hnm : n + 2 ≤ m) : InFamGAll (vadd (hJ n) (hJ m)) := by
  refine ⟨isPoly_vadd _ _ (hJ_poly n hn) (hJ_poly m (by omega)), fun σ hσ t => ?_⟩
  by_cases h1 : σ = [1, 2, 4, 8]
  · rw [h1, identity_relabelling2]
    exact pairG_value n m t hnm
  · by_cases h2 : σ = [2, 1, 4, 8]
    · rw [h2, swap_is_same_member]
      exact pairG_value n m t hnm
    · rw [famGR_vadd]
      have a := member2_off_base σ hσ h1 h2 n hn t
      have b := member2_off_base σ hσ h1 h2 m (by omega) t
      omega

theorem hJ_outside (n : Nat) : 0 < famG nING2 nIBC nX n (hJ n) := by
  rw [famG_hJ, Int.sub_self, Int.mul_zero, Int.sub_zero]
  decide

theorem second_family_not_finitely_axiomatised :
    ¬ ∃ rows : List LinRow, ∀ v : Nat → Int, InFamG v ↔ (IsPoly v ∧ ∀ r, r ∈ rows → evalRow r v ≤ 0) := by
  intro ⟨rows, hrows⟩
  have hbad : ∀ i, ∃ r, r ∈ rows ∧ 0 < evalRow r (hJ (2 * i + 1)) := by
    intro i
    apply exists_bad
    intro hall
    have hin := (hrows (hJ (2 * i + 1))).mpr ⟨hJ_poly (2 * i + 1) (by omega), hall⟩
    have h1 := hin.2 (2 * i + 1)
    have h2 := hJ_outside (2 * i + 1)
    omega
  let f : Nat → Nat := fun i => firstBad (hJ (2 * i + 1)) rows
  have hf : ∀ i, i ≤ rows.length → f i < rows.length := fun i _ => (firstBad_spec _ rows (hbad i)).1
  obtain ⟨i, j, hij, _, hfe⟩ := pigeonhole rows.length f hf
  have hi := (firstBad_spec _ rows (hbad i)).2
  have hj := (firstBad_spec _ rows (hbad j)).2
  have hlen := (firstBad_spec _ rows (hbad i)).1
  have hfe' : firstBad (hJ (2 * i + 1)) rows = firstBad (hJ (2 * j + 1)) rows := hfe
  rw [← hfe'] at hj
  generalize hr : rows.getD (firstBad (hJ (2 * i + 1)) rows) [] = r at hi hj
  have hrmem : r ∈ rows := by rw [← hr]; exact getD_mem rows _ hlen
  have hpair := pairG_in_family (2 * i + 1) (2 * j + 1) (by omega) (by omega)
  have hall := ((hrows _).mp hpair).2 r hrmem
  rw [evalRow_vadd] at hall
  omega

theorem second_symmetric_family_not_finitely_axiomatised :
    ¬ ∃ rows : List LinRow, ∀ v : Nat → Int, InFamGAll v ↔ (IsPoly v ∧ ∀ r, r ∈ rows → evalRow r v ≤ 0) := by
  intro ⟨rows, hrows⟩
  have hbad : ∀ i, ∃ r, r ∈ rows ∧ 0 < evalRow r (hJ (2 * i + 1)) := by
    intro i
    apply exists_bad
    intro hall
    have hin := (hrows (hJ (2 * i + 1))).mpr ⟨hJ_poly (2 * i + 1) (by omega), hall⟩
    have h1 := hin.2 [1, 2, 4, 8] (by decide) (2 * i + 1)
    rw [identity_relabelling2] at h1
    have h2 := hJ_outside (2 * i + 1)
    omega
  let f : Nat → Nat := fun i => firstBad (hJ (2 * i + 1)) rows
  have hf : ∀ i, i ≤ rows.length → f i < rows.length := fun i _ => (firstBad_spec _ rows (hbad i)).1
  obtain ⟨i, j, hij, _, hfe⟩ := pigeonhole rows.length f hf
  have hi := (firstBad_spec _ rows (hbad i)).2
  have hj := (firstBad_spec _ rows (hbad j)).2
  have hlen := (firstBad_spec _ rows (hbad i)).1
  have hfe' : firstBad (hJ (2 * i + 1)) rows = firstBad (hJ (2 * j + 1)) rows := hfe
  rw [← hfe'] at hj
  generalize hr : rows.getD (firstBad (hJ (2 * i + 1)) rows) [] = r at hi hj
  have hrmem : r ∈ rows := by rw [← hr]; exact getD_mem rows _ hlen
  have hpair := pairG_in_family_all (2 * i + 1) (2 * j + 1) (by omega) (by omega)
  have hall := ((hrows _).mp hpair).2 r hrmem
  rw [evalRow_vadd] at hall
  omega

end SecondNonPolyhedralW11
