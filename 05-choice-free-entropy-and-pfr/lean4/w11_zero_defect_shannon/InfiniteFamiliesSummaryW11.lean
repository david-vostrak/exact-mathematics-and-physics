-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import ShannonCompilerW11
import ZhangYeungConcreteW11
import MatusFamilyW11
import MatusWitnessW11
import MatusRelabelW11
import MatusIrredundantW11
import FamilyCompilerW11
import SecondFamilyW11
import SecondIrredundantW11
import CrossIndependenceW11
import NonPolyhedralW11
import SecondNonPolyhedralW11

namespace InfiniteFamiliesSummaryW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 ShannonCompilerW11 ZhangYeungConcreteW11
open MatusFamilyW11 MatusWitnessW11 MatusRelabelW11 MatusIrredundantW11 FamilyCompilerW11 SecondFamilyW11
open SecondIrredundantW11 CrossIndependenceW11 NonPolyhedralW11 SecondNonPolyhedralW11

theorem first_family_summary :
    (∀ s : Nat, ∀ {α : Type} (L : Law α) (b c a d : α → Nat),
      LimNonpos (fun M => famV s (entVec L (Yv b c a d) 4 M)) L.pts.length) ∧
    (∀ n : Nat, 2 ≤ n → ∃ v : Nat → Int, IsPoly v ∧
      (∀ σ, σ ∈ perms4 → ∀ t, (σ ≠ [1, 2, 4, 8] ∨ t ≠ n) → famR σ t v ≤ 0) ∧ 0 < famV n v) ∧
    (¬ ∃ rows : List LinRow, ∀ v : Nat → Int, InFamAll v ↔ (IsPoly v ∧ ∀ r, r ∈ rows → evalRow r v ≤ 0)) :=
  ⟨fun s _ L b c a d => matus_family s L b c a d, each_member_irredundant_all_relabellings,
    symmetric_family_not_finitely_axiomatised⟩

theorem second_family_summary :
    (∀ s : Nat, ∀ {α : Type} (L : Law α) (b c a d : α → Nat),
      LimNonpos (fun M => famG nING2 nIBC nX s (entVec L (Yv b c a d) 4 M)) L.pts.length) ∧
    (∀ n : Nat, 1 ≤ n → ∃ v : Nat → Int, IsPoly v ∧
      (∀ σ, σ ∈ perms4 → ∀ t, ((σ ≠ [1, 2, 4, 8] ∧ σ ≠ [2, 1, 4, 8]) ∨ t ≠ n) → famGR σ t v ≤ 0) ∧
      0 < famG nING2 nIBC nX n v) ∧
    (¬ ∃ rows : List LinRow, ∀ v : Nat → Int, InFamGAll v ↔ (IsPoly v ∧ ∀ r, r ∈ rows → evalRow r v ≤ 0)) :=
  ⟨fun s _ L b c a d => second_family s L b c a d, second_member_irredundant_all_relabellings,
    second_symmetric_family_not_finitely_axiomatised⟩

theorem families_independent (s : Nat) (hs : 2 ≤ s) :
    (∃ v : Nat → Int, IsPoly v ∧ (∀ σ, σ ∈ perms4 → ∀ t, famR σ t v ≤ 0) ∧ 0 < famG nING2 nIBC nX s v) ∧
    (∃ v : Nat → Int, IsPoly v ∧ (∀ σ, σ ∈ perms4 → ∀ t, famGR σ t v ≤ 0) ∧ 0 < famV s v) :=
  ⟨second_family_not_implied_by_first_family s hs, first_family_not_implied_by_second_family s hs⟩

end InfiniteFamiliesSummaryW11
