/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
SPDX-License-Identifier: Apache-2.0
-/

import UniversalMatroid.Core

/-!
# Pillar 3: Universal Matroid Duality (Choice-Free, Init-Only)

For EVERY finite matroid `M` on `Fin n`:
- Defines computable dual independence `dualIndep M I := ∃ B ∈ ℬ(M), B ⊆ E \ I`.
- Constructs `dualMatroid M : FinMatroid n` (`dual_matroid_valid`).
- Proves the exact **Dual Rank Formula** (`dual_rank_formula`):
  `rk (dualMatroid M) A = card A + rk M (compl A) - rk M univ`.
- Proves basis complementation (`dual_basis_iff`) and **Involution** (`dual_dual_eq`):
  `dualMatroid (dualMatroid M) = M`.
- Proves **Circuit–Cocircuit Orthogonality** (`circuit_cocircuit_not_card_one`):
  for every circuit `C` and cocircuit `D` of `M`, `card (inter C D) ≠ 1`.

Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/

namespace UniversalMatroid

open FinSubset

/-! ## 1. Dual Independence and Dual Rank Function -/

/-- Computable dual independence predicate: `I ∈ ℐ(M*) ↔ ∃ B ∈ ℬ(M), B ⊆ E \ I`. -/
def dualIndep {n : Nat} (M : FinMatroid n) (I : FinSubset n) : Bool :=
  (allSubsets n).any (fun B => isBasisBool M.toHereditaryFamily B && subsetBool B (compl I))

theorem dualIndep_eq_true_iff {n : Nat} (M : FinMatroid n) (I : FinSubset n) :
    dualIndep M I = true ↔
      ∃ B : FinSubset n, IsBasis M.toHereditaryFamily B ∧ Subset B (compl I) := by
  unfold dualIndep
  rw [List.any_eq_true]
  constructor
  · rintro ⟨B, _, hB⟩
    rw [Bool.and_eq_true] at hB
    exact ⟨B, (isBasisBool_eq_true_iff M.toHereditaryFamily B).mp hB.1,
      (subsetBool_eq_true_iff B (compl I)).mp hB.2⟩
  · rintro ⟨B, hB, hsub⟩
    refine ⟨B, mem_allSubsets B, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(isBasisBool_eq_true_iff M.toHereditaryFamily B).mpr hB,
      (subsetBool_eq_true_iff B (compl I)).mpr hsub⟩

/-- Candidate dual rank function `r*(A) = |A| + r(E \ A) - r(E)`. -/
def dualRankFn {n : Nat} (M : FinMatroid n) (A : FinSubset n) : Nat :=
  card A + rk M (compl A) - rk M univ

theorem rk_univ_le_card_add_rk_compl {n : Nat} (M : FinMatroid n) (A : FinSubset n) :
    rk M univ ≤ card A + rk M (compl A) := by
  have h1 : rk M (union A (compl A)) ≤ rk M A + rk M (compl A) := rk_union_le M A (compl A)
  rw [union_compl_self] at h1
  have h2 : rk M A ≤ card A := rk_le_card M A
  omega

theorem dualRankFn_le_card {n : Nat} (M : FinMatroid n) (A : FinSubset n) :
    dualRankFn M A ≤ card A := by
  unfold dualRankFn
  have hle : rk M (compl A) ≤ rk M univ := rk_mono M (subset_univ (compl A))
  omega

theorem dualRankFn_mono {n : Nat} (M : FinMatroid n) {A B : FinSubset n} (hAB : Subset A B) :
    dualRankFn M A ≤ dualRankFn M B := by
  unfold dualRankFn
  have hcsub : Subset (compl B) (compl A) := compl_subset_compl_iff.mpr hAB
  have hunion : union (compl B) (sdiff B A) = compl A := by
    ext x
    simp only [mem_union, mem_compl, mem_sdiff]
    cases hxA : A.mem x <;> cases hxB : B.mem x
    · rfl
    · rfl
    · have := hAB x hxA; rw [hxB] at this; exact absurd this (by decide)
    · rfl
  have hrk : rk M (compl A) ≤ rk M (compl B) + card (sdiff B A) := by
    rw [← hunion]
    exact rk_union_le_add_card M (compl B) (sdiff B A)
  have hsd : card (sdiff B A) + card A = card B := card_sdiff_of_subset hAB
  have hgeA := rk_univ_le_card_add_rk_compl M A
  have hgeB := rk_univ_le_card_add_rk_compl M B
  omega

theorem dualRankFn_submodular {n : Nat} (M : FinMatroid n) (A B : FinSubset n) :
    dualRankFn M (union A B) + dualRankFn M (inter A B) ≤ dualRankFn M A + dualRankFn M B := by
  unfold dualRankFn
  have hcard := card_union_add_card_inter A B
  have hsm := matroid_rank_submodular M (compl A) (compl B)
  rw [← compl_inter A B, ← compl_union A B] at hsm
  have hge_cup := rk_univ_le_card_add_rk_compl M (union A B)
  have hge_int := rk_univ_le_card_add_rk_compl M (inter A B)
  have hgeA := rk_univ_le_card_add_rk_compl M A
  have hgeB := rk_univ_le_card_add_rk_compl M B
  omega

theorem rk_compl_eq_rk_univ_iff_dualIndep {n : Nat} (M : FinMatroid n) (I : FinSubset n) :
    rk M (compl I) = rk M univ ↔ dualIndep M I = true := by
  rw [dualIndep_eq_true_iff]
  constructor
  · intro hrk
    obtain ⟨B, hBsub, hBind, hBcard⟩ := exists_indep_card_eq_rk M (compl I)
    obtain ⟨B₀, hB₀⟩ := exists_basis M.toHereditaryFamily
    have hB₀_card : rk M univ = card B₀ :=
      rk_eq_card_of_maxIndepIn M ((isBasis_iff_isMaxIndepIn_univ M.toHereditaryFamily B₀).mp hB₀)
    have hB_basis : IsBasis M.toHereditaryFamily B :=
      isBasis_of_indep_of_card_eq M hB₀ hBind (by omega)
    exact ⟨B, hB_basis, hBsub⟩
  · rintro ⟨B, hB, hBsub⟩
    have hB_card : rk M univ = card B :=
      rk_eq_card_of_maxIndepIn M ((isBasis_iff_isMaxIndepIn_univ M.toHereditaryFamily B).mp hB)
    have hge : card B ≤ rk M (compl I) := card_le_rk_of_indep M hBsub hB.1
    have hle : rk M (compl I) ≤ rk M univ := rk_mono M (subset_univ (compl I))
    omega

theorem dualIndep_eq_decide_dualRankFn {n : Nat} (M : FinMatroid n) (I : FinSubset n) :
    dualIndep M I = decide (dualRankFn M I = card I) := by
  have hiff : dualRankFn M I = card I ↔ dualIndep M I = true := by
    rw [← rk_compl_eq_rk_univ_iff_dualIndep M I]
    unfold dualRankFn
    have hle : rk M (compl I) ≤ rk M univ := rk_mono M (subset_univ (compl I))
    have hge := rk_univ_le_card_add_rk_compl M I
    constructor
    · intro h; omega
    · intro h; omega
  cases h : dualIndep M I with
  | true => exact (decide_eq_true_eq.mpr (hiff.mpr h)).symm
  | false =>
    symm
    rw [decide_eq_false_iff_not]
    intro heq
    have ht := hiff.mp heq
    rw [h] at ht; exact absurd ht (by decide)

/-! ## 2. Dual Matroid Construction, Dual Rank Formula, and Involution -/

/-- **Theorem 3A (Dual Matroid Construction `M*`):**
For every finite matroid `M` on `Fin n`, `dualIndep M` defines a valid finite matroid `M*`. -/
def dualMatroid {n : Nat} (M : FinMatroid n) : FinMatroid n :=
  let M_rk := matroidOfRank (dualRankFn M)
    (dualRankFn_le_card M)
    (fun _ _ h => dualRankFn_mono M h)
    (dualRankFn_submodular M)
  { indep := dualIndep M
    indep_empty := by
      rw [dualIndep_eq_decide_dualRankFn M empty]
      exact M_rk.indep_empty
    indep_hereditary := by
      intro I J hJ hIJ
      rw [dualIndep_eq_decide_dualRankFn M I]
      rw [dualIndep_eq_decide_dualRankFn M J] at hJ
      exact M_rk.indep_hereditary I J hJ hIJ
    indep_augment := by
      intro I J hI hJ hlt
      rw [dualIndep_eq_decide_dualRankFn M I] at hI
      rw [dualIndep_eq_decide_dualRankFn M J] at hJ
      obtain ⟨e, heJ, heI, hins⟩ := M_rk.indep_augment I J hI hJ hlt
      exact ⟨e, heJ, heI, by rw [dualIndep_eq_decide_dualRankFn M]; exact hins⟩ }

theorem dual_matroid_valid {n : Nat} (M : FinMatroid n) :
    (dualMatroid M).indep = dualIndep M := rfl

/-- **Theorem 3B (Exact Dual Rank Formula):**
For every finite matroid `M` on `Fin n` and every subset `A ⊆ Fin n`,
`rk (dualMatroid M) A = card A + rk M (compl A) - rk M univ`. -/
theorem dual_rank_formula {n : Nat} (M : FinMatroid n) (A : FinSubset n) :
    rk (dualMatroid M) A = card A + rk M (compl A) - rk M univ := by
  let M_rk := matroidOfRank (dualRankFn M)
    (dualRankFn_le_card M)
    (fun _ _ h => dualRankFn_mono M h)
    (dualRankFn_submodular M)
  have heq : dualMatroid M = M_rk := by
    ext I
    exact dualIndep_eq_decide_dualRankFn M I
  rw [heq]
  exact rk_matroidOfRank (dualRankFn M) (dualRankFn_le_card M)
    (fun _ _ h => dualRankFn_mono M h) (dualRankFn_submodular M) A

theorem dual_rk_univ {n : Nat} (M : FinMatroid n) :
    rk (dualMatroid M) univ + rk M univ = n := by
  rw [dual_rank_formula M univ, compl_univ, rk_empty M, card_univ, Nat.add_zero]
  have hle : rk M univ ≤ n := by have := rk_le_card M univ; rw [card_univ] at this; exact this
  omega

/-- Bases of `M*` are precisely the complements of bases of `M`. -/
theorem dual_basis_iff {n : Nat} (M : FinMatroid n) (B : FinSubset n) :
    IsBasis (dualMatroid M).toHereditaryFamily B ↔
      IsBasis M.toHereditaryFamily (compl B) := by
  have hcard_compl := card_compl B
  have hrk_dual := dual_rk_univ M
  constructor
  · intro hB
    have hB_ind : dualIndep M B = true := hB.1
    obtain ⟨B', hB', hB'sub⟩ := (dualIndep_eq_true_iff M B).mp hB_ind
    have hB_card : card B = rk (dualMatroid M) univ :=
      (rk_eq_card_of_maxIndepIn (dualMatroid M)
        ((isBasis_iff_isMaxIndepIn_univ (dualMatroid M).toHereditaryFamily B).mp hB)).symm
    have hB'_card : card B' = rk M univ :=
      (rk_eq_card_of_maxIndepIn M
        ((isBasis_iff_isMaxIndepIn_univ M.toHereditaryFamily B').mp hB')).symm
    have heq : B' = compl B := eq_of_subset_of_card_le hB'sub (by omega)
    rw [← heq]; exact hB'
  · intro hcB
    have hB_ind : (dualMatroid M).indep B = true :=
      (dualIndep_eq_true_iff M B).mpr ⟨compl B, hcB, subset_refl (compl B)⟩
    have hcB_card : card (compl B) = rk M univ :=
      (rk_eq_card_of_maxIndepIn M
        ((isBasis_iff_isMaxIndepIn_univ M.toHereditaryFamily (compl B)).mp hcB)).symm
    obtain ⟨B₀, hB₀⟩ := exists_basis (dualMatroid M).toHereditaryFamily
    have hB₀_card : card B₀ = rk (dualMatroid M) univ :=
      (rk_eq_card_of_maxIndepIn (dualMatroid M)
        ((isBasis_iff_isMaxIndepIn_univ (dualMatroid M).toHereditaryFamily B₀).mp hB₀)).symm
    exact isBasis_of_indep_of_card_eq (dualMatroid M) hB₀ hB_ind (by omega)

/-- **Theorem 3C (Matroid Duality Involution):**
For every finite matroid `M` on `Fin n`, `(M*)* = M`. -/
theorem dual_dual_eq {n : Nat} (M : FinMatroid n) :
    dualMatroid (dualMatroid M) = M := by
  ext I
  cases hM : M.indep I with
  | true =>
    obtain ⟨B, hIB, hB⟩ := exists_basis_superset M.toHereditaryFamily I hM
    have hcB : IsBasis (dualMatroid M).toHereditaryFamily (compl B) :=
      (dual_basis_iff M (compl B)).mpr (by rw [compl_compl]; exact hB)
    have hsub : Subset (compl B) (compl I) := compl_subset_compl_iff.mpr hIB
    exact (dualIndep_eq_true_iff (dualMatroid M) I).mpr ⟨compl B, hcB, hsub⟩
  | false =>
    cases hD : (dualMatroid (dualMatroid M)).indep I with
    | false => rfl
    | true =>
      obtain ⟨B, hB, hBsub⟩ := (dualIndep_eq_true_iff (dualMatroid M) I).mp hD
      have hcB : IsBasis M.toHereditaryFamily (compl B) := (dual_basis_iff M B).mp hB
      have hIcB : Subset I (compl B) := by
        have := compl_subset_compl_iff.mpr hBsub
        rw [compl_compl] at this
        exact this
      have ht := M.indep_hereditary I (compl B) hcB.1 hIcB
      rw [ht] at hM; exact absurd hM (by decide)

/-! ## 3. Cocircuits and Circuit–Cocircuit Orthogonality -/

/-- A cocircuit of `M` is a circuit of `M*`. -/
def IsCocircuit {n : Nat} (M : FinMatroid n) (D : FinSubset n) : Prop :=
  IsCircuit (dualMatroid M) D

/-- **Circuit–Cocircuit Orthogonality Theorem:**
No circuit `C` and cocircuit `D` of a finite matroid `M` can intersect in exactly one element. -/
theorem circuit_cocircuit_not_card_one {n : Nat} (M : FinMatroid n) {C D : FinSubset n}
    (hC : IsCircuit M C) (hD : IsCocircuit M D) :
    card (inter C D) ≠ 1 := by
  intro hcard1
  obtain ⟨e, heCD⟩ := exists_mem_of_card_pos (by omega : 0 < card (inter C D))
  obtain ⟨heC, heD⟩ := (mem_inter_iff C D e).mp heCD
  -- First, erase e C ⊆ compl D (since e is the UNIQUE element of C ∩ D)!
  have herC_sub : Subset (erase e C) (compl D) := by
    intro x hx
    obtain ⟨hne, hxC⟩ := (mem_erase_iff e C x).mp hx
    rw [mem_compl_iff]
    cases hxD : D.mem x with
    | false => rfl
    | true =>
      have hxCD : (inter C D).mem x = true := (mem_inter_iff C D x).mpr ⟨hxC, hxD⟩
      have he_not_er : (erase e (inter C D)).mem e = false := mem_erase_self e _
      have hx_in_er : (erase e (inter C D)).mem x = true := (mem_erase_iff e _ x).mpr ⟨hne, hxCD⟩
      have hce := card_erase_of_mem heCD
      have hzero : erase e (inter C D) = empty := (card_eq_zero_iff _).mp (by omega)
      rw [hzero] at hx_in_er
      simp [mem_empty] at hx_in_er
  -- Second, from C being a circuit, e ∈ cl M (erase e C) ⊆ cl M (compl D)!
  have he_clC : (cl M (erase e C)).mem e = true := by
    rw [mem_cl_iff, insert_erase_of_mem heC]
    have hrC := rk_circuit M hC
    have hrer : rk M (erase e C) = card (erase e C) :=
      (rk_eq_card_iff_indep M _).mpr (hC.2 e heC)
    have hce := card_erase_of_mem heC
    omega
  have he_clD : (cl M (compl D)).mem e = true := cl_mono M herC_sub e he_clC
  rw [mem_cl_iff] at he_clD
  -- Third, from D being a cocircuit, rk*(D) = |D| - 1 and rk*(D \ {e}) = |D| - 1!
  have hrD_dual : rk (dualMatroid M) D + 1 = card D := rk_circuit (dualMatroid M) hD
  have hrerD_dual : rk (dualMatroid M) (erase e D) = card (erase e D) :=
    (rk_eq_card_iff_indep (dualMatroid M) _).mpr (hD.2 e heD)
  have hceD : card (erase e D) + 1 = card D := card_erase_of_mem heD
  rw [dual_rank_formula M D] at hrD_dual
  rw [dual_rank_formula M (erase e D)] at hrerD_dual
  have hcompl_er : compl (erase e D) = insert e (compl D) := by
    ext x; simp only [mem_compl, mem_erase, mem_insert]
    by_cases hx : x = e
    · subst hx; simp
    · simp [hx]
  rw [hcompl_er, he_clD] at hrerD_dual
  have hgeD := rk_univ_le_card_add_rk_compl M D
  have hgeEr := rk_univ_le_card_add_rk_compl M (erase e D)
  rw [hcompl_er, he_clD] at hgeEr
  omega

end UniversalMatroid
