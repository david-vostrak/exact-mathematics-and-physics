-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  CombinatorialDuality.HallMarriage
  Choice-free universal proof of Hall's Marriage Theorem (both sufficiency and
  necessity) as a direct constructive corollary of Konig-Egervary, plus the
  doubly stochastic positive-support permutation extractor.
-/

import CombinatorialDuality.KonigEgervary

namespace CombinatorialDuality

/-- Neighborhood `N(S)` of a subset `S` of left vertices `Fin n`. -/
def neighbors {n m : Nat} (adj : Fin n → Fin m → Bool) (S : Fin n → Bool) : Fin m → Bool :=
  fun j => (finExists n (fun i => S i && adj i j)).isSome

theorem mem_neighbors_iff {n m : Nat} {adj : Fin n → Fin m → Bool}
    {S : Fin n → Bool} {j : Fin m} :
    neighbors adj S j = true ↔ ∃ i : Fin n, S i = true ∧ adj i j = true := by
  unfold neighbors
  rw [finExists_isSome_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (Bool.and_eq_true _ _).mp hi⟩
  · rintro ⟨i, hS, hadj⟩
    exact ⟨i, by simp [hS, hadj]⟩

/-- Hall's marriage condition: every subset `S` of `Fin n` satisfies `|S| ≤ |N(S)|`. -/
def HallCondition (n m : Nat) (adj : Fin n → Fin m → Bool) : Prop :=
  ∀ S : Fin n → Bool, card S ≤ card (neighbors adj S)

/-- Constructive left-saturating matching extractor under Hall's condition. -/
def hallMatchingWitness {n m : Nat} {adj : Fin n → Fin m → Bool}
    (hHall : HallCondition n m adj) :
    { M : Matching n m adj // M.size = n } :=
  let w := konigMinMaxWitness n m adj
  let M := w.1.1
  let C := w.1.2
  have hSizeEq : M.size = C.size := w.2
  have hGe : n ≤ M.size := by
    let S : Fin n → Bool := fun i => !C.coverL i
    have hNS_sub : ∀ j : Fin m, neighbors adj S j = true → C.coverR j = true := by
      intro j hj
      rcases mem_neighbors_iff.mp hj with ⟨i, hSi, hadj⟩
      have hLi : C.coverL i = false := by
        cases h : C.coverL i <;> simp [S, h] at hSi ⊢
      rcases C.covers i j hadj with hL | hR
      · rw [hLi] at hL; contradiction
      · exact hR
    have hCardNS : card (neighbors adj S) ≤ card C.coverR := card_mono hNS_sub
    have hHallS : card S ≤ card (neighbors adj S) := hHall S
    have hCompl : card C.coverL + card S = n := card_compl C.coverL
    have hCsize : C.size = card C.coverL + card C.coverR := rfl
    omega
  ⟨M, Nat.le_antisymm M.size_le_left hGe⟩

/-- Constructive injective transversal `f : Fin n → Fin m` under Hall's condition. -/
def hallInjectiveWitness {n m : Nat} {adj : Fin n → Fin m → Bool}
    (hHall : HallCondition n m adj) :
    { f : Fin n → Fin m // (∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) ∧ (∀ i, adj i (f i) = true) } :=
  let Mw := hallMatchingWitness hHall
  let M := Mw.1
  have hAllSome : ∀ i : Fin n, (M.matchL i).isSome = true :=
    card_eq_n_iff.mp Mw.2
  let f : Fin n → Fin m := fun i =>
    match h : M.matchL i with
    | some j => j
    | none => False.elim (by have hs := hAllSome i; rw [h] at hs; contradiction)
  have hf_match : ∀ i : Fin n, M.matchL i = some (f i) := by
    intro i
    dsimp only [f]
    split
    · next j h => exact h
    · next h =>
      exfalso
      have hs := hAllSome i
      rw [h] at hs
      contradiction
  ⟨f,
    ⟨fun i₁ i₂ heq => by
       have h1 := M.consistentLR i₁ (f i₁) (hf_match i₁)
       have h2 := M.consistentLR i₂ (f i₂) (hf_match i₂)
       rw [heq] at h1
       rw [h1] at h2
       exact Option.some.inj h2,
     fun i => M.valid i (f i) (hf_match i)⟩⟩

/-- **THEOREM 2 — Universal Hall's Marriage Theorem (Sufficiency, all `n, m : Nat`).**
    If `|S| ≤ |N(S)|` for every subset `S ⊆ Fin n`, then there exists an injective
    function `f : Fin n → Fin m` with `adj i (f i) = true` for all `i : Fin n`. -/
theorem hall_marriage_theorem_all_n (n m : Nat) (adj : Fin n → Fin m → Bool)
    (hHall : HallCondition n m adj) :
    ∃ f : Fin n → Fin m,
      (∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) ∧ (∀ i, adj i (f i) = true) := by
  let w := hallInjectiveWitness hHall
  exact ⟨w.1, w.2.1, w.2.2⟩

/-- Necessity of Hall's marriage condition. -/
theorem hall_marriage_necessary (n m : Nat) (adj : Fin n → Fin m → Bool)
    (f : Fin n → Fin m)
    (hinj : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂)
    (hadj : ∀ i, adj i (f i) = true) :
    HallCondition n m adj := by
  intro S
  apply card_le_of_injOn (g := f)
  · intro i hSi
    exact mem_neighbors_iff.mpr ⟨i, hSi, hadj i⟩
  · intro i₁ i₂ _ _ heq
    exact hinj i₁ i₂ heq

/-- Complete universal iff characterization of Hall's Marriage Theorem. -/
theorem hall_marriage_iff_all_n (n m : Nat) (adj : Fin n → Fin m → Bool) :
    HallCondition n m adj ↔
      ∃ f : Fin n → Fin m,
        (∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) ∧ (∀ i, adj i (f i) = true) :=
  ⟨hall_marriage_theorem_all_n n m adj,
   fun ⟨f, hinj, hadj⟩ => hall_marriage_necessary n m adj f hinj hadj⟩

/-- Double-counting lemma: the positive-entry support of any non-negative integer
    matrix with constant positive row and column sums `S > 0` satisfies Hall's condition. -/
theorem doubly_stochastic_support_hall {n : Nat} (M : Fin n → Fin n → Nat) (S : Nat)
    (hSpos : 0 < S)
    (hRow : ∀ i, finSum n (fun j => M i j) = S)
    (hCol : ∀ j, finSum n (fun i => M i j) = S) :
    HallCondition n n (fun i j => decide (0 < M i j)) := by
  intro A
  let adj : Fin n → Fin n → Bool := fun i j => decide (0 < M i j)
  let B : Fin n → Bool := neighbors adj A
  -- Sum over `i ∈ A` of full row sums equals `card A * S`.
  have hLeft : card A * S = finSum n (fun i => if A i then finSum n (fun j => M i j) else 0) := by
    unfold card
    rw [← finSum_mul_right]
    apply finSum_congr
    intro i
    cases hAi : A i
    · simp
    · simp [hRow i]
  -- Every positive entry in row `i ∈ A` lies in column `j ∈ B`.
  have hRowRestrict :
      finSum n (fun i => if A i then finSum n (fun j => M i j) else 0) =
      finSum n (fun i => finSum n (fun j => if A i && B j then M i j else 0)) := by
    apply finSum_congr
    intro i
    cases hAi : A i
    · simp [finSum_zero]
    · simp only [↓reduceIte, Bool.true_and]
      apply finSum_congr
      intro j
      cases hBj : B j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hM : M i j with
        | zero => rfl
        | succ v =>
          exfalso
          have hmem : B j = true := mem_neighbors_iff.mpr ⟨i, hAi, by simp [adj, hM]⟩
          rw [hBj] at hmem; contradiction
      · simp
  -- Bounding by summing over ALL rows `i : Fin n` for columns `j ∈ B`.
  have hBound :
      finSum n (fun i => finSum n (fun j => if A i && B j then M i j else 0)) ≤
      finSum n (fun j => if B j then finSum n (fun i => M i j) else 0) := by
    rw [finSum_swap]
    apply finSum_mono
    intro j
    cases hBj : B j
    · simp [finSum_zero]
    · simp only [Bool.and_true, ↓reduceIte]
      apply finSum_mono
      intro i
      cases A i <;> simp
  -- Right-hand side equals `card B * S`.
  have hRight : finSum n (fun j => if B j then finSum n (fun i => M i j) else 0) = card B * S := by
    unfold card
    rw [← finSum_mul_right]
    apply finSum_congr
    intro j
    cases hBj : B j
    · simp
    · simp [hCol j]
  have hMul : card A * S ≤ card B * S := by
    calc card A * S
        = finSum n (fun i => if A i then finSum n (fun j => M i j) else 0) := hLeft
      _ = finSum n (fun i => finSum n (fun j => if A i && B j then M i j else 0)) := hRowRestrict
      _ ≤ finSum n (fun j => if B j then finSum n (fun i => M i j) else 0) := hBound
      _ = card B * S := hRight
  exact Nat.le_of_mul_le_mul_right hMul hSpos

/-- Constructive permutation inside the positive support of any scaled integer doubly
    stochastic matrix with common sum `S > 0`. -/
def doublyStochasticSupportPerm {n : Nat} (M : Fin n → Fin n → Nat) (S : Nat)
    (hSpos : 0 < S)
    (hRow : ∀ i, finSum n (fun j => M i j) = S)
    (hCol : ∀ j, finSum n (fun i => M i j) = S) :
    { π : Perm n // ∀ i, 0 < M i (π.fn i) } :=
  let hHall := doubly_stochastic_support_hall M S hSpos hRow hCol
  let w := hallInjectiveWitness hHall
  let π := permOfInj w.1 w.2.1
  ⟨π, fun i => of_decide_eq_true (w.2.2 i)⟩

end CombinatorialDuality
