-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import ShannonCompilerW11
import MatusFamilyW11
import FamilyCompilerW11
import SecondFamilyW11

namespace StepLemmaTightW11

open FarkasTransferW10 ShannonCompilerW11 MatusFamilyW11 FamilyCompilerW11 SecondFamilyW11

def vS (m : Nat) : Int :=
  [0, 1, 2, 3, 1, 2, 2, 3, 1, 2, 3, 3, 2, 3, 3, 3, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3].getD m 0

def smulRow (c : Int) (r : LinRow) : LinRow := r.map (fun t => ⟨t.idx, c * t.coeff⟩)

theorem evalRow_smulRow (c : Int) (r : LinRow) (v : Nat → Int) : evalRow (smulRow c r) v = c * evalRow r v := by
  induction r with
  | nil => show (0 : Int) = c * 0; rw [Int.mul_zero]
  | cons t rest ih =>
    show c * t.coeff * v t.idx + evalRow (smulRow c rest) v = c * (t.coeff * v t.idx + evalRow rest v)
    rw [ih, Int.mul_add, Int.mul_assoc]

def l1Row (p q : Nat) : LinRow :=
  smulRow (q : Int) nING ++ smulRow (q : Int) (negRow (liftRow nING)) ++ smulRow (p : Int) (liftRow nX)

def smallRow (e : ElemRow) : Bool :=
  match e with
  | .submod A B => decide (A < 32) && decide (B < 32)
  | .mono A B => decide (A < 32) && decide (B < 32)
  | .nonneg A => decide (A < 32)

theorem submod_all : ∀ A, A < 32 → ∀ B, B < 32 → evalRow (ElemRow.submod A B).row vS ≤ 0 := by decide

theorem mono_all : ∀ A, A < 32 → ∀ B, B < 32 → evalRow (ElemRow.mono A B).row vS ≤ 0 := by decide

theorem nonneg_all : ∀ A, A < 32 → evalRow (ElemRow.nonneg A).row vS ≤ 0 := by decide

theorem small_rows_nonpos (e : ElemRow) (he : smallRow e = true) : evalRow e.row vS ≤ 0 := by
  cases e with
  | submod A B =>
    simp only [smallRow, Bool.and_eq_true, decide_eq_true_eq] at he
    exact submod_all A he.1 B he.2
  | mono A B =>
    simp only [smallRow, Bool.and_eq_true, decide_eq_true_eq] at he
    exact mono_all A he.1 B he.2
  | nonneg A =>
    simp only [smallRow, decide_eq_true_eq] at he
    exact nonneg_all A he

theorem copy_rows_nonpos : ∀ i, i < 9 → evalRow (cpRowList.getD i []) vS ≤ 0 := by decide

theorem copy_rows_nonpos_all (i : Nat) : evalRow (cpRowList.getD i []) vS ≤ 0 := by
  rcases Nat.lt_or_ge i 9 with h | h
  · exact copy_rows_nonpos i h
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 9 := ⟨i - 9, by omega⟩
    exact Int.le_refl 0

theorem point_values : evalRow nING vS = 0 ∧ evalRow (liftRow nING) vS = -1 ∧ evalRow (liftRow nX) vS = -1 := by
  decide

theorem l1Row_value (p q : Nat) : evalRow (l1Row p q) vS = (q : Int) - (p : Int) := by
  unfold l1Row
  rw [evalRow_append, evalRow_append, evalRow_smulRow, evalRow_smulRow, evalRow_smulRow, evalRow_negRow]
  obtain ⟨a, b, c⟩ := point_values
  rw [a, b, c]
  omega

theorem step_lemma_coefficient_one_is_optimal (p q : Nat) (hpq : p < q) (e : List (Nat × ElemRow))
    (c : List (Nat × Nat)) (he : ∀ x, x ∈ e → smallRow x.2 = true) :
    ¬ (verifySlackedFarkas (l1Row p q) (stepRows e c) [] = true) := by
  intro h
  have hb := farkas_transfer_general (l1Row p q) (stepRows e c) [] vS 0 h
    (fun r hr => by
      rw [Int.mul_zero]
      rcases List.mem_append.mp hr with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
        exact small_rows_nonpos x.2 (he x hx)
      · rcases List.mem_map.mp h2 with ⟨x, _, rfl⟩
        exact copy_rows_nonpos_all x.2)
    (fun r hr => by cases hr)
  rw [Int.mul_zero, l1Row_value] at hb
  omega

theorem step_lemma_coefficient_one_certified :
    verifySlackedFarkas (l1Row 1 1) (stepRows q1Elems q1Copy) [] = true := by decide

def vSG (m : Nat) : Int :=
  [0, 1, 2, 3, 1, 2, 3, 3, 1, 2, 2, 3, 2, 3, 3, 3, 1, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3].getD m 0

def l1RowG (p q : Nat) : LinRow :=
  smulRow (q : Int) nING2 ++ smulRow (q : Int) (negRow (liftRow nING2)) ++ smulRow (p : Int) (liftRow nX)

theorem submod_all_G : ∀ A, A < 32 → ∀ B, B < 32 → evalRow (ElemRow.submod A B).row vSG ≤ 0 := by decide

theorem mono_all_G : ∀ A, A < 32 → ∀ B, B < 32 → evalRow (ElemRow.mono A B).row vSG ≤ 0 := by decide

theorem nonneg_all_G : ∀ A, A < 32 → evalRow (ElemRow.nonneg A).row vSG ≤ 0 := by decide

theorem small_rows_nonpos_G (e : ElemRow) (he : smallRow e = true) : evalRow e.row vSG ≤ 0 := by
  cases e with
  | submod A B =>
    simp only [smallRow, Bool.and_eq_true, decide_eq_true_eq] at he
    exact submod_all_G A he.1 B he.2
  | mono A B =>
    simp only [smallRow, Bool.and_eq_true, decide_eq_true_eq] at he
    exact mono_all_G A he.1 B he.2
  | nonneg A =>
    simp only [smallRow, decide_eq_true_eq] at he
    exact nonneg_all_G A he

theorem copy_rows_nonpos_G : ∀ i, i < 9 → evalRow (cpRowList.getD i []) vSG ≤ 0 := by decide

theorem copy_rows_nonpos_all_G (i : Nat) : evalRow (cpRowList.getD i []) vSG ≤ 0 := by
  rcases Nat.lt_or_ge i 9 with h | h
  · exact copy_rows_nonpos_G i h
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 9 := ⟨i - 9, by omega⟩
    exact Int.le_refl 0

theorem point_values_G : evalRow nING2 vSG = -1 ∧ evalRow (liftRow nING2) vSG = -2 ∧ evalRow (liftRow nX) vSG = -1 := by
  decide

theorem l1RowG_value (p q : Nat) : evalRow (l1RowG p q) vSG = (q : Int) - (p : Int) := by
  unfold l1RowG
  rw [evalRow_append, evalRow_append, evalRow_smulRow, evalRow_smulRow, evalRow_smulRow, evalRow_negRow]
  obtain ⟨a, b, c⟩ := point_values_G
  rw [a, b, c]
  omega

theorem second_step_lemma_coefficient_one_is_optimal (p q : Nat) (hpq : p < q) (e : List (Nat × ElemRow))
    (c : List (Nat × Nat)) (he : ∀ x, x ∈ e → smallRow x.2 = true) :
    ¬ (verifySlackedFarkas (l1RowG p q) (stepRows e c) [] = true) := by
  intro h
  have hb := farkas_transfer_general (l1RowG p q) (stepRows e c) [] vSG 0 h
    (fun r hr => by
      rw [Int.mul_zero]
      rcases List.mem_append.mp hr with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
        exact small_rows_nonpos_G x.2 (he x hx)
      · rcases List.mem_map.mp h2 with ⟨x, _, rfl⟩
        exact copy_rows_nonpos_all_G x.2)
    (fun r hr => by cases hr)
  rw [Int.mul_zero, l1RowG_value] at hb
  omega

theorem second_step_lemma_coefficient_one_certified :
    verifySlackedFarkas (l1RowG 1 1) (stepRows gq1Elems gq1Copy) [] = true := by decide

end StepLemmaTightW11
