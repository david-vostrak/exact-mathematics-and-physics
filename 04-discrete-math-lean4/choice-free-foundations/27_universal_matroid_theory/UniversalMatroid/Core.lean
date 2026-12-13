/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
SPDX-License-Identifier: Apache-2.0
-/

import UniversalMatroid.FinSubset

/-!
# Pillar 1: Universal Matroid Cryptomorphism (Choice-Free, Init-Only)

Establishes the complete cryptomorphism for finite matroids on `Fin n`:
- Independent-set axioms `(I1)–(I3)` (`FinMatroid`) and general hereditary families (`HereditaryFamily`)
- Bases, basis equicardinality, Basis Exchange (`matroid_basis_exchange`),
  and Strong / Symmetric Basis Exchange (`matroid_strong_basis_exchange`)
- Computable rank function `rk`, monotonicity, unit-increment, and full Rank Submodularity
  (`matroid_rank_submodular`)
- Cryptomorphism converses: `matroidOfRank` (with `rk_matroidOfRank`) and `matroidOfBases`
  (with `isBasis_matroidOfBases_iff`)
- Closure operator `cl` (`subset_cl`, `cl_mono`, `rk_cl`, `cl_idem`, `mac_lane_steinitz_exchange`)
- Unique Fundamental Circuit (`unique_fundamental_circuit`) and Circuit Elimination (`circuit_elimination`)

Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/

namespace UniversalMatroid

open FinSubset

/-! ## 1. Hereditary Families and Finite Matroids -/

/-- A nonempty hereditary set system (independence system / simplicial complex) on `Fin n`. -/
structure HereditaryFamily (n : Nat) where
  indep : FinSubset n → Bool
  indep_empty : indep empty = true
  indep_hereditary : ∀ I J : FinSubset n, indep J = true → Subset I J → indep I = true

/-- A finite matroid on `Fin n`, axiomatized by `(I1)` empty, `(I2)` hereditary, `(I3)` augmentation. -/
structure FinMatroid (n : Nat) extends HereditaryFamily n where
  indep_augment :
    ∀ I J : FinSubset n, indep I = true → indep J = true → card I < card J →
      ∃ e : Fin n, J.mem e = true ∧ I.mem e = false ∧ indep (insert e I) = true

@[ext]
theorem FinMatroid.ext {n : Nat} {M₁ M₂ : FinMatroid n}
    (h : ∀ I : FinSubset n, M₁.indep I = M₂.indep I) : M₁ = M₂ := by
  cases M₁ with
  | mk F₁ aug₁ =>
    cases M₂ with
    | mk F₂ aug₂ =>
      cases F₁ with
      | mk ind₁ emp₁ her₁ =>
        cases F₂ with
        | mk ind₂ emp₂ her₂ =>
          have hind : ind₁ = ind₂ := funext h
          subst hind
          rfl

/-! ## 2. Maximal Independent Subsets and Bases -/

/-- `B` is a maximal independent subset of `A` in `F`. -/
def IsMaxIndepIn {n : Nat} (F : HereditaryFamily n) (A B : FinSubset n) : Prop :=
  Subset B A ∧ F.indep B = true ∧
    ∀ J : FinSubset n, Subset J A → F.indep J = true → Subset B J → J = B

/-- `B` is a basis (maximal independent subset of `univ`) in `F`. -/
def IsBasis {n : Nat} (F : HereditaryFamily n) (B : FinSubset n) : Prop :=
  F.indep B = true ∧ ∀ J : FinSubset n, F.indep J = true → Subset B J → J = B

theorem isMaxIndepIn_iff_no_insert {n : Nat} (F : HereditaryFamily n) (A B : FinSubset n) :
    IsMaxIndepIn F A B ↔
      Subset B A ∧ F.indep B = true ∧
        ∀ e : Fin n, A.mem e = true → B.mem e = false → F.indep (insert e B) = false := by
  constructor
  · rintro ⟨hBA, hBind, hmax⟩
    refine ⟨hBA, hBind, ?_⟩
    intro e heA heB
    cases hins : F.indep (insert e B) with
    | false => rfl
    | true =>
      have hsubA : Subset (insert e B) A := insert_subset_iff.mpr ⟨heA, hBA⟩
      have heq := hmax (insert e B) hsubA hins (subset_insert e B)
      have hmem : B.mem e = true := by rw [← heq]; exact mem_insert_self e B
      rw [heB] at hmem
      exact absurd hmem (by decide)
  · rintro ⟨hBA, hBind, hno⟩
    refine ⟨hBA, hBind, ?_⟩
    intro J hJA hJind hBJ
    if heq : J = B then
      exact heq
    else
      have hlt : card B < card J := card_lt_of_ssubset hBJ (Ne.symm heq)
      obtain ⟨e, heJ, heB⟩ := exists_mem_sdiff_of_card_lt hlt
      have heA : A.mem e = true := hJA e heJ
      have hins_sub : Subset (insert e B) J := insert_subset_iff.mpr ⟨heJ, hBJ⟩
      have hins_ind : F.indep (insert e B) = true := F.indep_hereditary _ _ hJind hins_sub
      have hfalse := hno e heA heB
      rw [hins_ind] at hfalse
      exact absurd hfalse (by decide)

theorem isBasis_iff_isMaxIndepIn_univ {n : Nat} (F : HereditaryFamily n) (B : FinSubset n) :
    IsBasis F B ↔ IsMaxIndepIn F univ B := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨subset_univ B, h1, fun J _ hJ hBJ => h2 J hJ hBJ⟩
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, fun J hJ hBJ => h2 J (subset_univ J) hJ hBJ⟩

theorem isBasis_iff_no_insert {n : Nat} (F : HereditaryFamily n) (B : FinSubset n) :
    IsBasis F B ↔
      F.indep B = true ∧ ∀ e : Fin n, B.mem e = false → F.indep (insert e B) = false := by
  rw [isBasis_iff_isMaxIndepIn_univ, isMaxIndepIn_iff_no_insert]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, fun e he => h2 e rfl he⟩
  · rintro ⟨h1, h2⟩; exact ⟨subset_univ B, h1, fun e _ he => h2 e he⟩

/-- Computable `O(n)` test for whether `B` is a basis of `F`. -/
def isBasisBool {n : Nat} (F : HereditaryFamily n) (B : FinSubset n) : Bool :=
  F.indep B && (finList n).all (fun e => B.mem e || !F.indep (insert e B))

theorem isBasisBool_eq_true_iff {n : Nat} (F : HereditaryFamily n) (B : FinSubset n) :
    isBasisBool F B = true ↔ IsBasis F B := by
  rw [isBasis_iff_no_insert]
  unfold isBasisBool
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro e he
    have h3 := h2 e (mem_finList e)
    rw [he] at h3
    simpa using h3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro e _
    cases he : B.mem e with
    | true => rfl
    | false =>
      have h3 := h2 e he
      simp [h3]

/-- Constructive extension of any independent subset `I ⊆ A` to a maximal independent subset of `A`. -/
private theorem exists_maxIndepIn_aux {n : Nat} (F : HereditaryFamily n) (A : FinSubset n) :
    ∀ (k : Nat) (I : FinSubset n), n - card I ≤ k → Subset I A → F.indep I = true →
      ∃ B : FinSubset n, Subset I B ∧ IsMaxIndepIn F A B
  | 0, I, hk, hIA, hIind => by
    refine ⟨I, subset_refl I, (isMaxIndepIn_iff_no_insert F A I).mpr ⟨hIA, hIind, ?_⟩⟩
    intro e _ heI
    have hle : card (insert e I) ≤ n := card_le_n (insert e I)
    have hcard : card (insert e I) = card I + 1 := card_insert_of_not_mem heI
    omega
  | k + 1, I, hk, hIA, hIind => by
    if hno : ∀ e : Fin n, A.mem e = true → I.mem e = false → F.indep (insert e I) = false then
      exact ⟨I, subset_refl I, (isMaxIndepIn_iff_no_insert F A I).mpr ⟨hIA, hIind, hno⟩⟩
    else
      obtain ⟨e, he⟩ := exists_of_not_forall_fin hno
      have heA : A.mem e = true := by
        cases h : A.mem e with
        | true => rfl
        | false => exact absurd (fun h1 => by rw [h] at h1; exact absurd h1 (by decide)) he
      have heI : I.mem e = false := by
        cases h : I.mem e with
        | false => rfl
        | true => exact absurd (fun _ h2 => by rw [h] at h2; exact absurd h2 (by decide)) he
      have hins : F.indep (insert e I) = true := by
        cases h : F.indep (insert e I) with
        | true => rfl
        | false => exact absurd (fun _ _ => h) he
      have hcard : card (insert e I) = card I + 1 := card_insert_of_not_mem heI
      have hle : n - card (insert e I) ≤ k := by omega
      have hsubA : Subset (insert e I) A := insert_subset_iff.mpr ⟨heA, hIA⟩
      obtain ⟨B, hIB, hmax⟩ := exists_maxIndepIn_aux F A k (insert e I) hle hsubA hins
      exact ⟨B, subset_trans (subset_insert e I) hIB, hmax⟩

theorem exists_maxIndepIn_superset {n : Nat} (F : HereditaryFamily n) (A I : FinSubset n)
    (hIA : Subset I A) (hI : F.indep I = true) :
    ∃ B : FinSubset n, Subset I B ∧ IsMaxIndepIn F A B :=
  exists_maxIndepIn_aux F A (n - card I) I (Nat.le_refl _) hIA hI

theorem exists_maxIndepIn {n : Nat} (F : HereditaryFamily n) (A : FinSubset n) :
    ∃ B : FinSubset n, IsMaxIndepIn F A B := by
  obtain ⟨B, _, hmax⟩ := exists_maxIndepIn_superset F A empty (empty_subset A) F.indep_empty
  exact ⟨B, hmax⟩

theorem exists_basis_superset {n : Nat} (F : HereditaryFamily n) (I : FinSubset n)
    (hI : F.indep I = true) :
    ∃ B : FinSubset n, Subset I B ∧ IsBasis F B := by
  obtain ⟨B, hIB, hmax⟩ := exists_maxIndepIn_superset F univ I (subset_univ I) hI
  exact ⟨B, hIB, (isBasis_iff_isMaxIndepIn_univ F B).mpr hmax⟩

theorem exists_basis {n : Nat} (F : HereditaryFamily n) :
    ∃ B : FinSubset n, IsBasis F B := by
  obtain ⟨B, _, hB⟩ := exists_basis_superset F empty F.indep_empty
  exact ⟨B, hB⟩

/-! ## 3. Equicardinality and Basis Exchange in Matroids -/

theorem maxIndepIn_equicardinal {n : Nat} (M : FinMatroid n) {A B₁ B₂ : FinSubset n}
    (h1 : IsMaxIndepIn M.toHereditaryFamily A B₁)
    (h2 : IsMaxIndepIn M.toHereditaryFamily A B₂) :
    card B₁ = card B₂ := by
  have hle : ∀ X Y : FinSubset n,
      IsMaxIndepIn M.toHereditaryFamily A X → IsMaxIndepIn M.toHereditaryFamily A Y →
      card Y ≤ card X := by
    intro X Y hX hY
    if h : card X < card Y then
      obtain ⟨e, heY, heX, hins⟩ := M.indep_augment X Y hX.2.1 hY.2.1 h
      have hno := ((isMaxIndepIn_iff_no_insert M.toHereditaryFamily A X).mp hX).2.2 e (hY.1 e heY) heX
      rw [hins] at hno
      exact absurd hno (by decide)
    else
      exact Nat.le_of_not_lt h
  exact Nat.le_antisymm (hle B₂ B₁ h2 h1) (hle B₁ B₂ h1 h2)

theorem basis_equicardinal {n : Nat} (M : FinMatroid n) {B₁ B₂ : FinSubset n}
    (h1 : IsBasis M.toHereditaryFamily B₁) (h2 : IsBasis M.toHereditaryFamily B₂) :
    card B₁ = card B₂ :=
  maxIndepIn_equicardinal M
    ((isBasis_iff_isMaxIndepIn_univ M.toHereditaryFamily B₁).mp h1)
    ((isBasis_iff_isMaxIndepIn_univ M.toHereditaryFamily B₂).mp h2)

theorem isBasis_of_indep_of_card_eq {n : Nat} (M : FinMatroid n) {B₀ I : FinSubset n}
    (hB₀ : IsBasis M.toHereditaryFamily B₀) (hI : M.indep I = true)
    (hcard : card I = card B₀) : IsBasis M.toHereditaryFamily I := by
  obtain ⟨B, hIB, hB⟩ := exists_basis_superset M.toHereditaryFamily I hI
  have hcb : card B = card B₀ := basis_equicardinal M hB hB₀
  have heq : I = B := eq_of_subset_of_card_le hIB (by omega)
  rw [heq]; exact hB

/-- **Basis Exchange Axiom** for every finite matroid `M`. -/
theorem matroid_basis_exchange {n : Nat} (M : FinMatroid n) {B₁ B₂ : FinSubset n} {e : Fin n}
    (h1 : IsBasis M.toHereditaryFamily B₁) (h2 : IsBasis M.toHereditaryFamily B₂)
    (he1 : B₁.mem e = true) (he2 : B₂.mem e = false) :
    ∃ f : Fin n, B₂.mem f = true ∧ B₁.mem f = false ∧
      IsBasis M.toHereditaryFamily (insert f (erase e B₁)) := by
  have hcard : card B₁ = card B₂ := basis_equicardinal M h1 h2
  have herase_ind : M.indep (erase e B₁) = true :=
    M.indep_hereditary _ _ h1.1 (erase_subset e B₁)
  have hlt : card (erase e B₁) < card B₂ := by
    have := card_erase_of_mem he1
    omega
  obtain ⟨f, hf2, hfe, hins⟩ := M.indep_augment (erase e B₁) B₂ herase_ind h2.1 hlt
  have hne : f ≠ e := by
    intro heq; subst heq; rw [hf2] at he2; exact absurd he2 (by decide)
  have hf1 : B₁.mem f = false := by
    rw [mem_erase_of_ne hne B₁] at hfe
    exact hfe
  have hins_card : card (insert f (erase e B₁)) = card B₁ := by
    rw [card_insert_of_not_mem hfe]
    exact card_erase_of_mem he1
  exact ⟨f, hf2, hf1, isBasis_of_indep_of_card_eq M h1 hins hins_card⟩

/-! ## 4. Computable Rank Function and Full Submodularity -/

/-- Maximum of a list of natural numbers (0 for empty list). -/
def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

theorem le_listMaxNat_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ listMaxNat l
  | [], _, h => nomatch h
  | a :: xs, x, h => by
    simp only [listMaxNat]
    cases h with
    | head => exact Nat.le_max_left a (listMaxNat xs)
    | tail _ h' => exact Nat.le_trans (le_listMaxNat_of_mem h') (Nat.le_max_right a (listMaxNat xs))

theorem listMaxNat_le_of_forall : ∀ {l : List Nat} {k : Nat}, (∀ x ∈ l, x ≤ k) → listMaxNat l ≤ k
  | [], _, _ => Nat.zero_le _
  | a :: xs, k, h => by
    simp only [listMaxNat]
    exact Nat.max_le.mpr ⟨h a (List.Mem.head _),
      listMaxNat_le_of_forall (fun x hx => h x (List.Mem.tail _ hx))⟩

theorem exists_mem_eq_listMaxNat :
    ∀ {l : List Nat}, l ≠ [] → ∃ x ∈ l, x = listMaxNat l
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.Mem.head _, by simp [listMaxNat]⟩
  | a :: b :: xs, _ => by
    obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_listMaxNat (l := b :: xs) (by simp)
    change ∃ x ∈ a :: b :: xs, x = max a (listMaxNat (b :: xs))
    if hle : a ≤ listMaxNat (b :: xs) then
      have hmax : max a (listMaxNat (b :: xs)) = listMaxNat (b :: xs) := Nat.max_eq_right hle
      exact ⟨m, List.Mem.tail _ hm, by rw [hmeq, hmax]⟩
    else
      have hmax : max a (listMaxNat (b :: xs)) = a := Nat.max_eq_left (Nat.le_of_not_le hle)
      exact ⟨a, List.Mem.head _, hmax.symm⟩

/-- Exact computable rank function of a finite matroid `M` on subset `A`. -/
def rk {n : Nat} (M : FinMatroid n) (A : FinSubset n) : Nat :=
  listMaxNat (((allSubsets n).filter (fun I => subsetBool I A && M.indep I)).map card)

theorem card_le_rk_of_indep {n : Nat} (M : FinMatroid n) {A I : FinSubset n}
    (hIA : Subset I A) (hI : M.indep I = true) : card I ≤ rk M A := by
  unfold rk
  apply le_listMaxNat_of_mem
  apply List.mem_map_of_mem
  rw [List.mem_filter]
  refine ⟨mem_allSubsets I, ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨(subsetBool_eq_true_iff I A).mpr hIA, hI⟩

theorem exists_indep_card_eq_rk {n : Nat} (M : FinMatroid n) (A : FinSubset n) :
    ∃ I : FinSubset n, Subset I A ∧ M.indep I = true ∧ card I = rk M A := by
  let L := (allSubsets n).filter (fun I => subsetBool I A && M.indep I)
  have hempty_mem : empty ∈ L := by
    rw [List.mem_filter]
    refine ⟨mem_allSubsets empty, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(subsetBool_eq_true_iff empty A).mpr (empty_subset A), M.indep_empty⟩
  have hne : L.map card ≠ [] := by
    intro hnil
    have hmem : card (empty : FinSubset n) ∈ L.map card := List.mem_map_of_mem hempty_mem
    rw [hnil] at hmem
    exact nomatch hmem
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_eq_listMaxNat hne
  obtain ⟨I, hI_mem, hI_card⟩ := List.mem_map.mp hc_mem
  rw [List.mem_filter, Bool.and_eq_true] at hI_mem
  exact ⟨I, (subsetBool_eq_true_iff I A).mp hI_mem.2.1, hI_mem.2.2, hI_card.trans hc_eq⟩

theorem rk_eq_card_of_maxIndepIn {n : Nat} (M : FinMatroid n) {A B : FinSubset n}
    (hB : IsMaxIndepIn M.toHereditaryFamily A B) : rk M A = card B := by
  obtain ⟨I, hIA, hI, hIcard⟩ := exists_indep_card_eq_rk M A
  obtain ⟨B', hIB', hB'⟩ := exists_maxIndepIn_superset M.toHereditaryFamily A I hIA hI
  have h1 : card B ≤ rk M A := card_le_rk_of_indep M hB.1 hB.2.1
  have h2 : rk M A ≤ card B' := by rw [← hIcard]; exact card_mono hIB'
  have h3 : card B' = card B := maxIndepIn_equicardinal M hB' hB
  omega

theorem rk_empty {n : Nat} (M : FinMatroid n) : rk M empty = 0 := by
  obtain ⟨I, hIe, _, hcard⟩ := exists_indep_card_eq_rk M empty
  have hle : card I ≤ card (empty : FinSubset n) := card_mono hIe
  rw [card_empty] at hle
  omega

theorem rk_le_card {n : Nat} (M : FinMatroid n) (A : FinSubset n) : rk M A ≤ card A := by
  obtain ⟨I, hIA, _, hcard⟩ := exists_indep_card_eq_rk M A
  rw [← hcard]
  exact card_mono hIA

theorem rk_eq_card_iff_indep {n : Nat} (M : FinMatroid n) (A : FinSubset n) :
    rk M A = card A ↔ M.indep A = true := by
  constructor
  · intro heq
    obtain ⟨I, hIA, hI, hcard⟩ := exists_indep_card_eq_rk M A
    have hIA_eq : I = A := eq_of_subset_of_card_le hIA (by omega)
    rw [← hIA_eq]; exact hI
  · intro hA
    exact Nat.le_antisymm (rk_le_card M A) (card_le_rk_of_indep M (subset_refl A) hA)

theorem rk_mono {n : Nat} (M : FinMatroid n) {A B : FinSubset n} (h : Subset A B) :
    rk M A ≤ rk M B := by
  obtain ⟨I, hIA, hI, hcard⟩ := exists_indep_card_eq_rk M A
  rw [← hcard]
  exact card_le_rk_of_indep M (subset_trans hIA h) hI

theorem rk_insert_le {n : Nat} (M : FinMatroid n) (e : Fin n) (A : FinSubset n) :
    rk M (insert e A) ≤ rk M A + 1 := by
  obtain ⟨I, hIsub, hI, hcard⟩ := exists_indep_card_eq_rk M (insert e A)
  have herase_sub : Subset (erase e I) A := by
    intro x hx
    obtain ⟨hne, hxI⟩ := (mem_erase_iff e I x).mp hx
    rcases (mem_insert_iff e A x).mp (hIsub x hxI) with rfl | hxA
    · exact absurd rfl hne
    · exact hxA
  have herase_ind : M.indep (erase e I) = true := M.indep_hereditary _ _ hI (erase_subset e I)
  have hle : card (erase e I) ≤ rk M A := card_le_rk_of_indep M herase_sub herase_ind
  cases he : I.mem e with
  | true =>
    have hce := card_erase_of_mem he
    omega
  | false =>
    rw [card_erase_of_not_mem he] at hle
    omega

/-- **Theorem 1 (Rank Submodularity):** For every finite matroid `M` on `Fin n` and all subsets
`A, B ⊆ Fin n`, `rk M (A ∪ B) + rk M (A ∩ B) ≤ rk M A + rk M B`. -/
theorem matroid_rank_submodular {n : Nat} (M : FinMatroid n) (A B : FinSubset n) :
    rk M (union A B) + rk M (inter A B) ≤ rk M A + rk M B := by
  obtain ⟨I_int, hI_int⟩ := exists_maxIndepIn M.toHereditaryFamily (inter A B)
  have hI_int_sub_cup : Subset I_int (union A B) :=
    subset_trans hI_int.1 (subset_trans (inter_subset_left A B) (subset_union_left A B))
  obtain ⟨I_cup, h_int_le_cup, hI_cup⟩ :=
    exists_maxIndepIn_superset M.toHereditaryFamily (union A B) I_int hI_int_sub_cup hI_int.2.1
  have hr_int : rk M (inter A B) = card I_int := rk_eq_card_of_maxIndepIn M hI_int
  have hr_cup : rk M (union A B) = card I_cup := rk_eq_card_of_maxIndepIn M hI_cup
  have hA_ind : M.indep (inter I_cup A) = true :=
    M.indep_hereditary _ _ hI_cup.2.1 (inter_subset_left I_cup A)
  have hB_ind : M.indep (inter I_cup B) = true :=
    M.indep_hereditary _ _ hI_cup.2.1 (inter_subset_left I_cup B)
  have hcard_A : card (inter I_cup A) ≤ rk M A :=
    card_le_rk_of_indep M (inter_subset_right I_cup A) hA_ind
  have hcard_B : card (inter I_cup B) ≤ rk M B :=
    card_le_rk_of_indep M (inter_subset_right I_cup B) hB_ind
  have hunion_eq : union (inter I_cup A) (inter I_cup B) = I_cup := by
    rw [← inter_union_distrib_left]
    exact inter_eq_right_of_subset hI_cup.1 |> fun _ => by
      rw [inter_comm]; exact inter_eq_right_of_subset hI_cup.1
  have hinter_sub_int : Subset I_int (inter (inter I_cup A) (inter I_cup B)) := by
    intro x hx
    have hx_cup := h_int_le_cup x hx
    have hx_AB := (mem_inter_iff A B x).mp (hI_int.1 x hx)
    simp [hx_cup, hx_AB.1, hx_AB.2]
  have hinter_eq : inter (inter I_cup A) (inter I_cup B) = I_int := by
    apply hI_int.2.2
    · intro x hx
      simp only [mem_inter_iff] at hx ⊢
      exact ⟨hx.1.2, hx.2.2⟩
    · exact M.indep_hereditary _ _ hA_ind (inter_subset_left _ _)
    · exact hinter_sub_int
  have hmod := card_union_add_card_inter (inter I_cup A) (inter I_cup B)
  rw [hunion_eq, hinter_eq] at hmod
  omega

theorem rk_union_le {n : Nat} (M : FinMatroid n) (A B : FinSubset n) :
    rk M (union A B) ≤ rk M A + rk M B := by
  have h := matroid_rank_submodular M A B
  omega

theorem rk_union_le_add_card {n : Nat} (M : FinMatroid n) (A B : FinSubset n) :
    rk M (union A B) ≤ rk M A + card B := by
  have h1 := rk_union_le M A B
  have h2 := rk_le_card M B
  omega

/-! ## 5. Cryptomorphism Converses: Rank → Matroid and Bases → Matroid -/

/-- Auxiliary lemma: if a monotone submodular function `r` has zero marginal gain on every element
of `S`, then `r (I ∪ S) = r I`. -/
private theorem submod_union_eq_of_unit_eq {n : Nat} (r : FinSubset n → Nat)
    (hmono : ∀ A B : FinSubset n, Subset A B → r A ≤ r B)
    (hsubmod : ∀ A B : FinSubset n, r (union A B) + r (inter A B) ≤ r A + r B)
    (I : FinSubset n) :
    ∀ (k : Nat) (S : FinSubset n), card S ≤ k →
      (∀ e : Fin n, S.mem e = true → r (insert e I) = r I) →
      r (union I S) = r I
  | 0, S, hk, _ => by
    have h0 : card S = 0 := Nat.eq_zero_of_le_zero hk
    rw [(card_eq_zero_iff S).mp h0, union_empty]
  | k + 1, S, hk, hunit => by
    if h0 : card S = 0 then
      rw [(card_eq_zero_iff S).mp h0, union_empty]
    else
      obtain ⟨e, heS⟩ := exists_mem_of_card_pos (Nat.pos_of_ne_zero h0)
      let S' := erase e S
      have hcardS' : card S' ≤ k := by dsimp only [S']; have := card_erase_of_mem heS; omega
      have hIS' : r (union I S') = r I :=
        submod_union_eq_of_unit_eq r hmono hsubmod I k S' hcardS'
          (fun x hx => hunit x (erase_subset e S x hx))
      have hIe : r (insert e I) = r I := hunit e heS
      have hsm := hsubmod (union I S') (insert e I)
      have hunion_eq : union (union I S') (insert e I) = union I S := by
        ext x
        simp only [mem_union, mem_insert, S', mem_erase]
        by_cases hx : x = e
        · subst hx; simp [heS]
        · simp only [hx, ↓reduceIte]; cases I.mem x <;> cases S.mem x <;> rfl
      have hI_sub_inter : Subset I (inter (union I S') (insert e I)) :=
        subset_inter_iff.mpr ⟨subset_union_left I S', subset_insert e I⟩
      have hinter_ge : r I ≤ r (inter (union I S') (insert e I)) := hmono _ _ hI_sub_inter
      have hge : r I ≤ r (union I S) := hmono _ _ (subset_union_left I S)
      rw [hunion_eq, hIS', hIe] at hsm
      omega

/-- **Cryptomorphism (Rank → Matroid):** Any normalized, monotone, submodular function
`r : FinSubset n → Nat` with `r A ≤ card A` defines a valid `FinMatroid n`. -/
def matroidOfRank {n : Nat} (r : FinSubset n → Nat)
    (hcard : ∀ A : FinSubset n, r A ≤ card A)
    (hmono : ∀ A B : FinSubset n, Subset A B → r A ≤ r B)
    (hsubmod : ∀ A B : FinSubset n, r (union A B) + r (inter A B) ≤ r A + r B) :
    FinMatroid n where
  indep I := decide (r I = card I)
  indep_empty := by
    have h0 := hcard empty
    rw [card_empty] at h0
    simp [Nat.eq_zero_of_le_zero h0]
  indep_hereditary := by
    intro I J hJ hIJ
    simp only [decide_eq_true_eq] at hJ ⊢
    have hsm := hsubmod I (sdiff J I)
    have hunion : union I (sdiff J I) = J := union_sdiff_of_subset hIJ
    have hinter : inter I (sdiff J I) = empty := by
      ext x; simp only [mem_inter, mem_sdiff, mem_empty]; cases I.mem x <;> cases J.mem x <;> rfl
    rw [hunion, hinter, hJ] at hsm
    have hc1 := hcard I
    have hc2 := hcard (sdiff J I)
    have hsd := card_sdiff_of_subset hIJ
    omega
  indep_augment := by
    intro I J hI hJ hlt
    simp only [decide_eq_true_eq] at hI hJ
    if hex : ∃ e : Fin n, J.mem e = true ∧ I.mem e = false ∧ r (insert e I) = card (insert e I) then
      obtain ⟨e, heJ, heI, hre⟩ := hex
      exact ⟨e, heJ, heI, decide_eq_true_eq.mpr hre⟩
    else
      -- Every e ∈ J \ I has r(insert e I) = r I, so r(I ∪ (J \ I)) = r I < card J = r J, contradiction!
      have hunit : ∀ e : Fin n, (sdiff J I).mem e = true → r (insert e I) = r I := by
        intro e he
        obtain ⟨heJ, heI⟩ := (mem_sdiff_iff J I e).mp he
        have hle1 : r (insert e I) ≤ card (insert e I) := hcard (insert e I)
        have hge1 : r I ≤ r (insert e I) := hmono _ _ (subset_insert e I)
        have hce : card (insert e I) = card I + 1 := card_insert_of_not_mem heI
        have hne : r (insert e I) ≠ card (insert e I) :=
          fun heq => hex ⟨e, heJ, heI, heq⟩
        omega
      have hru := submod_union_eq_of_unit_eq r hmono hsubmod I (card (sdiff J I)) (sdiff J I)
        (Nat.le_refl _) hunit
      have hJ_sub : Subset J (union I (sdiff J I)) := by
        intro x hxJ
        simp only [mem_union, mem_sdiff]
        cases hxI : I.mem x <;> simp [hxJ]
      have hleJ : r J ≤ r (union I (sdiff J I)) := hmono _ _ hJ_sub
      omega

/-- Exact rank recovery: the rank function of `matroidOfRank r` equals `r` on every subset. -/
theorem rk_matroidOfRank {n : Nat} (r : FinSubset n → Nat)
    (hcard : ∀ A : FinSubset n, r A ≤ card A)
    (hmono : ∀ A B : FinSubset n, Subset A B → r A ≤ r B)
    (hsubmod : ∀ A B : FinSubset n, r (union A B) + r (inter A B) ≤ r A + r B)
    (A : FinSubset n) :
    rk (matroidOfRank r hcard hmono hsubmod) A = r A := by
  let M := matroidOfRank r hcard hmono hsubmod
  obtain ⟨B, hB⟩ := exists_maxIndepIn M.toHereditaryFamily A
  have hrk : rk M A = card B := rk_eq_card_of_maxIndepIn M hB
  have hrB : r B = card B := decide_eq_true_eq.mp hB.2.1
  have hunit : ∀ e : Fin n, (sdiff A B).mem e = true → r (insert e B) = r B := by
    intro e he
    obtain ⟨heA, heB⟩ := (mem_sdiff_iff A B e).mp he
    have hno := ((isMaxIndepIn_iff_no_insert M.toHereditaryFamily A B).mp hB).2.2 e heA heB
    have hne : r (insert e B) ≠ card (insert e B) := fun heq => by
      have ht : M.indep (insert e B) = true := decide_eq_true_eq.mpr heq
      rw [ht] at hno; exact absurd hno (by decide)
    have hle := hcard (insert e B)
    have hge := hmono _ _ (subset_insert e B)
    have hce := card_insert_of_not_mem heB
    omega
  have hru := submod_union_eq_of_unit_eq r hmono hsubmod B (card (sdiff A B)) (sdiff A B)
    (Nat.le_refl _) hunit
  rw [union_sdiff_of_subset hB.1] at hru
  dsimp only [M] at hrk
  omega

/-- Auxiliary: bases satisfying `(B2)` exchange are automatically equicardinal. -/
private theorem bases_equicard_of_exchange {n : Nat} (isB : FinSubset n → Bool)
    (hexch : ∀ B₁ B₂ : FinSubset n, ∀ e : Fin n,
      isB B₁ = true → isB B₂ = true → B₁.mem e = true → B₂.mem e = false →
      ∃ f : Fin n, B₂.mem f = true ∧ B₁.mem f = false ∧ isB (insert f (erase e B₁)) = true) :
    ∀ (k : Nat) (B₁ B₂ : FinSubset n),
      card (sdiff B₁ B₂) ≤ k → isB B₁ = true → isB B₂ = true → card B₁ = card B₂
  | 0, B₁, B₂, hk, h1, h2 => by
    have h0 : card (sdiff B₁ B₂) = 0 := Nat.eq_zero_of_le_zero hk
    have hsub : Subset B₁ B₂ := by
      intro x hx1
      cases hx2 : B₂.mem x with
      | true => rfl
      | false =>
        have hm : (sdiff B₁ B₂).mem x = true := (mem_sdiff_iff B₁ B₂ x).mpr ⟨hx1, hx2⟩
        rw [(card_eq_zero_iff _).mp h0] at hm
        simp [mem_empty] at hm
    if heq : B₁ = B₂ then
      rw [heq]
    else
      have hlt : card B₁ < card B₂ := card_lt_of_ssubset hsub heq
      obtain ⟨e, he2, he1⟩ := exists_mem_sdiff_of_card_lt hlt
      obtain ⟨f, hf1, hf2, _⟩ := hexch B₂ B₁ e h2 h1 he2 he1
      have := hsub f hf1
      rw [hf2] at this
      exact absurd this (by decide)
  | k + 1, B₁, B₂, hk, h1, h2 => by
    if h0 : card (sdiff B₁ B₂) = 0 then
      exact bases_equicard_of_exchange isB hexch 0 B₁ B₂ (Nat.le_of_eq h0) h1 h2
    else
      obtain ⟨e, he⟩ := exists_mem_of_card_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨he1, he2⟩ := (mem_sdiff_iff B₁ B₂ e).mp he
      obtain ⟨f, hf2, hf1, h1'⟩ := hexch B₁ B₂ e h1 h2 he1 he2
      let B₁' := insert f (erase e B₁)
      have hne : f ≠ e := by intro h; subst h; rw [hf2] at he2; exact absurd he2 (by decide)
      have hf_er : (erase e B₁).mem f = false := by rw [mem_erase_of_ne hne B₁]; exact hf1
      have hcard_eq : card B₁' = card B₁ := by
        rw [card_insert_of_not_mem hf_er]; exact card_erase_of_mem he1
      have hsd_eq : sdiff B₁' B₂ = erase e (sdiff B₁ B₂) := by
        ext x
        simp only [B₁', mem_sdiff, mem_insert, mem_erase]
        by_cases hxe : x = e
        · subst hxe; simp [he2, Ne.symm hne]
        · by_cases hxf : x = f
          · subst hxf; simp [hf2]
          · simp [hxe, hxf]
      have hsd_card : card (sdiff B₁' B₂) ≤ k := by
        rw [hsd_eq]
        have := card_erase_of_mem he
        omega
      rw [← hcard_eq]
      exact bases_equicard_of_exchange isB hexch k B₁' B₂ hsd_card h1' h2

/-- Auxiliary induction for `(I3)` from basis exchange. -/
private theorem bases_augment_aux {n : Nat} (isB : FinSubset n → Bool)
    (hexch : ∀ B₁ B₂ : FinSubset n, ∀ e : Fin n,
      isB B₁ = true → isB B₂ = true → B₁.mem e = true → B₂.mem e = false →
      ∃ f : Fin n, B₂.mem f = true ∧ B₁.mem f = false ∧ isB (insert f (erase e B₁)) = true)
    (I J B₂ : FinSubset n) (hJB₂ : Subset J B₂) (hB₂ : isB B₂ = true) (hlt : card I < card J) :
    ∀ (k : Nat) (B₁ : FinSubset n),
      card (sdiff B₁ (union I B₂)) ≤ k → Subset I B₁ → isB B₁ = true →
      ∃ e : Fin n, J.mem e = true ∧ I.mem e = false ∧ ∃ B : FinSubset n, isB B = true ∧ Subset (insert e I) B
  | 0, B₁, hk, hIB₁, hB₁ => by
    have h0 : card (sdiff B₁ (union I B₂)) = 0 := Nat.eq_zero_of_le_zero hk
    have hsub_u : Subset B₁ (union I B₂) := by
      intro x hx
      cases hu : (union I B₂).mem x with
      | true => rfl
      | false =>
        have hm : (sdiff B₁ (union I B₂)).mem x = true := (mem_sdiff_iff _ _ x).mpr ⟨hx, hu⟩
        rw [(card_eq_zero_iff _).mp h0] at hm
        simp [mem_empty] at hm
    if hex : ∃ e : Fin n, J.mem e = true ∧ I.mem e = false ∧ B₁.mem e = true then
      obtain ⟨e, heJ, heI, heB₁⟩ := hex
      exact ⟨e, heJ, heI, B₁, hB₁, insert_subset_iff.mpr ⟨heB₁, hIB₁⟩⟩
    else
      -- Every element of B₁ is in I or in B₂ \ J, forcing card B₁ < card B₂, contradiction!
      have hsub2 : Subset B₁ (union I (sdiff B₂ J)) := by
        intro x hxB₁
        simp only [mem_union, mem_sdiff]
        cases hxI : I.mem x with
        | true => simp
        | false =>
          have hxu := (mem_union_iff I B₂ x).mp (hsub_u x hxB₁)
          rcases hxu with hxI' | hxB₂
          · rw [hxI] at hxI'; exact absurd hxI' (by decide)
          · cases hxJ : J.mem x with
            | false => simp [hxB₂]
            | true => exact absurd ⟨x, hxJ, hxI, hxB₁⟩ hex
      have hle1 : card B₁ ≤ card (union I (sdiff B₂ J)) := card_mono hsub2
      have hle2 : card (union I (sdiff B₂ J)) ≤ card I + card (sdiff B₂ J) := by
        have := card_union_add_card_inter I (sdiff B₂ J); omega
      have hsd : card (sdiff B₂ J) + card J = card B₂ := card_sdiff_of_subset hJB₂
      have heq : card B₁ = card B₂ :=
        bases_equicard_of_exchange isB hexch (card (sdiff B₁ B₂)) B₁ B₂ (Nat.le_refl _) hB₁ hB₂
      omega
  | k + 1, B₁, hk, hIB₁, hB₁ => by
    if h0 : card (sdiff B₁ (union I B₂)) = 0 then
      exact bases_augment_aux isB hexch I J B₂ hJB₂ hB₂ hlt 0 B₁ (Nat.le_of_eq h0) hIB₁ hB₁
    else
      obtain ⟨e, he⟩ := exists_mem_of_card_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨heB₁, heU⟩ := (mem_sdiff_iff B₁ (union I B₂) e).mp he
      have heI : I.mem e = false := by
        cases h : I.mem e with
        | false => rfl
        | true => simp [mem_union, h] at heU
      have heB₂ : B₂.mem e = false := by
        cases h : B₂.mem e with
        | false => rfl
        | true => simp [mem_union, h] at heU
      obtain ⟨f, hfB₂, hfB₁, hB₁'⟩ := hexch B₁ B₂ e hB₁ hB₂ heB₁ heB₂
      let B₁' := insert f (erase e B₁)
      have hIB₁' : Subset I B₁' := by
        intro x hxI
        have hne : x ≠ e := by intro h; subst h; rw [hxI] at heI; exact absurd heI (by decide)
        rw [mem_insert_iff, mem_erase_iff]
        exact Or.inr ⟨hne, hIB₁ x hxI⟩
      have hne_fe : f ≠ e := by
        intro h; subst h; rw [hfB₂] at heB₂; exact absurd heB₂ (by decide)
      have hsd_eq : sdiff B₁' (union I B₂) = erase e (sdiff B₁ (union I B₂)) := by
        ext x
        simp only [B₁', mem_sdiff, mem_insert, mem_erase, mem_union]
        by_cases hxe : x = e
        · subst hxe; simp [heI, heB₂, Ne.symm hne_fe]
        · by_cases hxf : x = f
          · subst hxf; simp [hfB₂]
          · simp [hxe, hxf]
      have hsd_le : card (sdiff B₁' (union I B₂)) ≤ k := by
        rw [hsd_eq]
        have := card_erase_of_mem he
        omega
      exact bases_augment_aux isB hexch I J B₂ hJB₂ hB₂ hlt k B₁' hsd_le hIB₁' hB₁'

/-- **Cryptomorphism (Bases → Matroid):** Any nonempty basis family satisfying `(B2)` exchange
defines a valid `FinMatroid n` whose bases are exactly that family. -/
def matroidOfBases {n : Nat} (isB : FinSubset n → Bool)
    (hne : ∃ B₀ : FinSubset n, isB B₀ = true)
    (hexch : ∀ B₁ B₂ : FinSubset n, ∀ e : Fin n,
      isB B₁ = true → isB B₂ = true → B₁.mem e = true → B₂.mem e = false →
      ∃ f : Fin n, B₂.mem f = true ∧ B₁.mem f = false ∧ isB (insert f (erase e B₁)) = true) :
    FinMatroid n where
  indep I := (allSubsets n).any (fun B => isB B && subsetBool I B)
  indep_empty := by
    obtain ⟨B₀, hB₀⟩ := hne
    rw [List.any_eq_true]
    refine ⟨B₀, mem_allSubsets B₀, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨hB₀, (subsetBool_eq_true_iff empty B₀).mpr (empty_subset B₀)⟩
  indep_hereditary := by
    intro I J hJ hIJ
    rw [List.any_eq_true] at hJ ⊢
    obtain ⟨B, hBmem, hB⟩ := hJ
    rw [Bool.and_eq_true] at hB
    refine ⟨B, hBmem, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨hB.1, (subsetBool_eq_true_iff I B).mpr (subset_trans hIJ ((subsetBool_eq_true_iff J B).mp hB.2))⟩
  indep_augment := by
    intro I J hI hJ hlt
    rw [List.any_eq_true] at hI hJ
    obtain ⟨B₁, _, hB₁⟩ := hI
    obtain ⟨B₂, _, hB₂⟩ := hJ
    rw [Bool.and_eq_true] at hB₁ hB₂
    obtain ⟨e, heJ, heI, B, hB, hsub⟩ :=
      bases_augment_aux isB hexch I J B₂ ((subsetBool_eq_true_iff J B₂).mp hB₂.2) hB₂.1 hlt
        (card (sdiff B₁ (union I B₂))) B₁ (Nat.le_refl _)
        ((subsetBool_eq_true_iff I B₁).mp hB₁.2) hB₁.1
    refine ⟨e, heJ, heI, ?_⟩
    rw [List.any_eq_true]
    exact ⟨B, mem_allSubsets B, (Bool.and_eq_true _ _).mpr ⟨hB, (subsetBool_eq_true_iff _ B).mpr hsub⟩⟩

theorem isBasis_matroidOfBases_iff {n : Nat} (isB : FinSubset n → Bool)
    (hne : ∃ B₀ : FinSubset n, isB B₀ = true)
    (hexch : ∀ B₁ B₂ : FinSubset n, ∀ e : Fin n,
      isB B₁ = true → isB B₂ = true → B₁.mem e = true → B₂.mem e = false →
      ∃ f : Fin n, B₂.mem f = true ∧ B₁.mem f = false ∧ isB (insert f (erase e B₁)) = true)
    (B : FinSubset n) :
    IsBasis (matroidOfBases isB hne hexch).toHereditaryFamily B ↔ isB B = true := by
  let M := matroidOfBases isB hne hexch
  constructor
  · intro hB
    have hind : M.indep B = true := hB.1
    rw [show M.indep B = (allSubsets n).any (fun X => isB X && subsetBool B X) from rfl,
        List.any_eq_true] at hind
    obtain ⟨B', _, hB'⟩ := hind
    rw [Bool.and_eq_true] at hB'
    have hB'ind : M.indep B' = true := by
      rw [show M.indep B' = (allSubsets n).any (fun X => isB X && subsetBool B' X) from rfl,
          List.any_eq_true]
      exact ⟨B', mem_allSubsets B', (Bool.and_eq_true _ _).mpr ⟨hB'.1, (subsetBool_eq_true_iff B' B').mpr (subset_refl B')⟩⟩
    have heq := hB.2 B' hB'ind ((subsetBool_eq_true_iff B B').mp hB'.2)
    rw [← heq]; exact hB'.1
  · intro hB
    have hBind : M.indep B = true := by
      rw [show M.indep B = (allSubsets n).any (fun X => isB X && subsetBool B X) from rfl,
          List.any_eq_true]
      exact ⟨B, mem_allSubsets B, (Bool.and_eq_true _ _).mpr ⟨hB, (subsetBool_eq_true_iff B B).mpr (subset_refl B)⟩⟩
    refine ⟨hBind, ?_⟩
    intro J hJ hBJ
    rw [show M.indep J = (allSubsets n).any (fun X => isB X && subsetBool J X) from rfl,
        List.any_eq_true] at hJ
    obtain ⟨B', _, hB'⟩ := hJ
    rw [Bool.and_eq_true] at hB'
    have hJB' : Subset J B' := (subsetBool_eq_true_iff J B').mp hB'.2
    have hcard : card B = card B' :=
      bases_equicard_of_exchange isB hexch (card (sdiff B B')) B B' (Nat.le_refl _) hB hB'.1
    have hle : card J ≤ card B := by have := card_mono hJB'; omega
    exact (eq_of_subset_of_card_le hBJ hle).symm

/-! ## 6. Closure Operator, Fundamental Circuits, Circuit Elimination, Strong Basis Exchange -/

/-- Matroid closure (span) operator `cl M A = { e | rk M (insert e A) = rk M A }`. -/
def cl {n : Nat} (M : FinMatroid n) (A : FinSubset n) : FinSubset n :=
  ⟨fun e => decide (rk M (insert e A) = rk M A)⟩

theorem mem_cl_iff {n : Nat} (M : FinMatroid n) (A : FinSubset n) (e : Fin n) :
    (cl M A).mem e = true ↔ rk M (insert e A) = rk M A := by
  simp [cl]

theorem subset_cl {n : Nat} (M : FinMatroid n) (A : FinSubset n) : Subset A (cl M A) := by
  intro e he
  rw [mem_cl_iff, insert_eq_of_mem he]

theorem cl_mono {n : Nat} (M : FinMatroid n) {A B : FinSubset n} (hAB : Subset A B) :
    Subset (cl M A) (cl M B) := by
  intro e he
  rw [mem_cl_iff] at he ⊢
  have hsm := matroid_rank_submodular M (insert e A) B
  have hunion : union (insert e A) B = insert e B := by
    rw [insert_union_left, union_comm, union_eq_left_of_subset hAB]
  have hA_sub : Subset A (inter (insert e A) B) :=
    subset_inter_iff.mpr ⟨subset_insert e A, hAB⟩
  have hge1 : rk M A ≤ rk M (inter (insert e A) B) := rk_mono M hA_sub
  have hge2 : rk M B ≤ rk M (insert e B) := rk_mono M (subset_insert e B)
  rw [hunion, he] at hsm
  omega

theorem rk_cl {n : Nat} (M : FinMatroid n) (A : FinSubset n) : rk M (cl M A) = rk M A := by
  have hunit : ∀ e : Fin n, (sdiff (cl M A) A).mem e = true → rk M (insert e A) = rk M A := by
    intro e he
    exact (mem_cl_iff M A e).mp ((mem_sdiff_iff _ _ e).mp he).1
  have hru := submod_union_eq_of_unit_eq (rk M) (fun _ _ h => rk_mono M h)
    (fun X Y => matroid_rank_submodular M X Y) A (card (sdiff (cl M A) A)) (sdiff (cl M A) A)
    (Nat.le_refl _) hunit
  rw [union_sdiff_of_subset (subset_cl M A)] at hru
  exact hru

theorem cl_idem {n : Nat} (M : FinMatroid n) (A : FinSubset n) : cl M (cl M A) = cl M A := by
  apply subset_antisymm _ (subset_cl M (cl M A))
  intro e he
  rw [mem_cl_iff] at he ⊢
  have h1 : rk M (insert e A) ≤ rk M (insert e (cl M A)) := by
    apply rk_mono M
    intro x hx
    rcases (mem_insert_iff e A x).mp hx with hxe | hxA
    · rw [hxe]; exact mem_insert_self e (cl M A)
    · exact subset_insert e (cl M A) x (subset_cl M A x hxA)
  have h2 : rk M A ≤ rk M (insert e A) := rk_mono M (subset_insert e A)
  rw [rk_cl M A] at he
  omega

theorem mac_lane_steinitz_exchange {n : Nat} (M : FinMatroid n) (A : FinSubset n) (x y : Fin n)
    (hy_in : (cl M (insert x A)).mem y = true) (hy_not : (cl M A).mem y = false) :
    (cl M (insert y A)).mem x = true := by
  rw [mem_cl_iff] at hy_in ⊢
  have hy_ne : rk M (insert y A) ≠ rk M A := fun h => by
    have ht := (mem_cl_iff M A y).mpr h
    rw [ht] at hy_not; exact absurd hy_not (by decide)
  have hy_ge : rk M A ≤ rk M (insert y A) := rk_mono M (subset_insert y A)
  have hy_le : rk M (insert y A) ≤ rk M A + 1 := rk_insert_le M y A
  have hy_eq : rk M (insert y A) = rk M A + 1 := by omega
  have hxy_comm : insert x (insert y A) = insert y (insert x A) := insert_comm x y A
  have hge : rk M (insert y A) ≤ rk M (insert x (insert y A)) := rk_mono M (subset_insert x _)
  have hx_le : rk M (insert x A) ≤ rk M A + 1 := rk_insert_le M x A
  rw [hxy_comm, hy_in] at hge ⊢
  omega

/-- A circuit of `M` is a minimal dependent subset. -/
def IsCircuit {n : Nat} (M : FinMatroid n) (C : FinSubset n) : Prop :=
  M.indep C = false ∧ ∀ e : Fin n, C.mem e = true → M.indep (erase e C) = true

private theorem exists_circuit_subset_aux {n : Nat} (M : FinMatroid n) :
    ∀ (k : Nat) (D : FinSubset n), card D ≤ k → M.indep D = false →
      ∃ C : FinSubset n, Subset C D ∧ IsCircuit M C
  | 0, D, hk, hD => by
    have h0 : D = empty := (card_eq_zero_iff D).mp (Nat.eq_zero_of_le_zero hk)
    rw [h0, M.indep_empty] at hD
    exact absurd hD (by decide)
  | k + 1, D, hk, hD => by
    if hall : ∀ e : Fin n, D.mem e = true → M.indep (erase e D) = true then
      exact ⟨D, subset_refl D, hD, hall⟩
    else
      obtain ⟨e, he⟩ := exists_of_not_forall_fin hall
      have heD : D.mem e = true := by
        cases h : D.mem e with
        | true => rfl
        | false => exact absurd (fun h1 => by rw [h] at h1; exact absurd h1 (by decide)) he
      have her_dep : M.indep (erase e D) = false := by
        cases h : M.indep (erase e D) with
        | false => rfl
        | true => exact absurd (fun _ => h) he
      have hcard : card (erase e D) ≤ k := by have := card_erase_of_mem heD; omega
      obtain ⟨C, hCD', hC⟩ := exists_circuit_subset_aux M k (erase e D) hcard her_dep
      exact ⟨C, subset_trans hCD' (erase_subset e D), hC⟩

theorem exists_circuit_subset_of_dep {n : Nat} (M : FinMatroid n) {D : FinSubset n}
    (hD : M.indep D = false) :
    ∃ C : FinSubset n, Subset C D ∧ IsCircuit M C :=
  exists_circuit_subset_aux M (card D) D (Nat.le_refl _) hD

theorem rk_circuit {n : Nat} (M : FinMatroid n) {C : FinSubset n} (hC : IsCircuit M C) :
    rk M C + 1 = card C := by
  have hpos : 0 < card C := by
    cases h0 : card C with
    | zero =>
      have he : C = empty := (card_eq_zero_iff C).mp h0
      have h1 := hC.1
      rw [he, M.indep_empty] at h1
      exact absurd h1 (by decide)
    | succ m => exact Nat.zero_lt_succ m
  obtain ⟨e, heC⟩ := exists_mem_of_card_pos hpos
  have her_ind : M.indep (erase e C) = true := hC.2 e heC
  have hge : card (erase e C) ≤ rk M C := card_le_rk_of_indep M (erase_subset e C) her_ind
  have hle : rk M C ≤ card C := rk_le_card M C
  have hne : rk M C ≠ card C := fun heq => by
    have ht := (rk_eq_card_iff_indep M C).mp heq
    have h1 := hC.1
    rw [ht] at h1; exact absurd h1 (by decide)
  have hce := card_erase_of_mem heC
  omega

/-- **Circuit Elimination Axiom:** If `C₁ ≠ C₂` are circuits containing `e`, then
`(C₁ ∪ C₂) \ {e}` contains a circuit `C₃`. -/
theorem circuit_elimination {n : Nat} (M : FinMatroid n) {C₁ C₂ : FinSubset n} {e : Fin n}
    (hC₁ : IsCircuit M C₁) (hC₂ : IsCircuit M C₂) (hne : C₁ ≠ C₂)
    (he1 : C₁.mem e = true) (_he2 : C₂.mem e = true) :
    ∃ C₃ : FinSubset n, IsCircuit M C₃ ∧ Subset C₃ (erase e (union C₁ C₂)) := by
  -- Show erase e (union C₁ C₂) is dependent via rank submodularity!
  have hdep : M.indep (erase e (union C₁ C₂)) = false := by
    cases hind : M.indep (erase e (union C₁ C₂)) with
    | false => rfl
    | true =>
      have heU : (union C₁ C₂).mem e = true := (mem_union_iff C₁ C₂ e).mpr (Or.inl he1)
      have hge_cup : card (erase e (union C₁ C₂)) ≤ rk M (union C₁ C₂) :=
        card_le_rk_of_indep M (erase_subset e (union C₁ C₂)) hind
      have hce_cup : card (erase e (union C₁ C₂)) + 1 = card (union C₁ C₂) :=
        card_erase_of_mem heU
      -- C₁ ∩ C₂ is a proper subset of at least one of C₁, C₂, hence independent!
      have hint_ind : M.indep (inter C₁ C₂) = true := by
        if hsub1 : Subset C₁ C₂ then
          have hlt : card C₁ < card C₂ := card_lt_of_ssubset hsub1 hne
          obtain ⟨x, hx2, hx1⟩ := exists_mem_sdiff_of_card_lt hlt
          have hC₁_sub : Subset C₁ (erase x C₂) := by
            intro y hy
            rw [mem_erase_iff]
            exact ⟨fun h => by subst h; rw [hy] at hx1; exact absurd hx1 (by decide), hsub1 y hy⟩
          have ht := M.indep_hereditary _ _ (hC₂.2 x hx2) hC₁_sub
          have h1 := hC₁.1
          rw [ht] at h1; exact absurd h1 (by decide)
        else
          have hnot : ¬ ∀ x : Fin n, C₁.mem x = true → C₂.mem x = true := hsub1
          obtain ⟨x, hx⟩ := exists_of_not_forall_fin hnot
          have hx1 : C₁.mem x = true := by
            cases h : C₁.mem x with
            | true => rfl
            | false => exact absurd (fun h1 => by rw [h] at h1; exact absurd h1 (by decide)) hx
          have hx2 : C₂.mem x = false := by
            cases h : C₂.mem x with
            | false => rfl
            | true => exact absurd (fun _ => h) hx
          have hint_sub : Subset (inter C₁ C₂) (erase x C₁) := by
            intro y hy
            obtain ⟨hy1, hy2⟩ := (mem_inter_iff C₁ C₂ y).mp hy
            rw [mem_erase_iff]
            exact ⟨fun h => by subst h; rw [hy2] at hx2; exact absurd hx2 (by decide), hy1⟩
          exact M.indep_hereditary _ _ (hC₁.2 x hx1) hint_sub
      have hr_int : rk M (inter C₁ C₂) = card (inter C₁ C₂) :=
        (rk_eq_card_iff_indep M _).mpr hint_ind
      have hr1 := rk_circuit M hC₁
      have hr2 := rk_circuit M hC₂
      have hsm := matroid_rank_submodular M C₁ C₂
      have hmod := card_union_add_card_inter C₁ C₂
      omega
  obtain ⟨C₃, hsub, hC₃⟩ := exists_circuit_subset_of_dep M hdep
  exact ⟨C₃, hC₃, hsub⟩

/-- **Unique Fundamental Circuit Theorem:** For any independent `I` and `e ∉ I` such that
`insert e I` is dependent, there is a unique circuit `C ⊆ insert e I`; moreover `e ∈ C`
and `∀ x ∈ I, x ∈ C ↔ M.indep (insert e (erase x I)) = true`. -/
theorem unique_fundamental_circuit {n : Nat} (M : FinMatroid n) {I : FinSubset n} {e : Fin n}
    (hI : M.indep I = true) (heI : I.mem e = false) (hdep : M.indep (insert e I) = false) :
    ∃ C : FinSubset n,
      IsCircuit M C ∧ Subset C (insert e I) ∧ C.mem e = true ∧
        (∀ C' : FinSubset n, IsCircuit M C' → Subset C' (insert e I) → C' = C) ∧
        (∀ x : Fin n, I.mem x = true → (C.mem x = true ↔ M.indep (insert e (erase x I)) = true)) := by
  obtain ⟨C, hCsub, hC⟩ := exists_circuit_subset_of_dep M hdep
  have hmem_e : ∀ D : FinSubset n, IsCircuit M D → Subset D (insert e I) → D.mem e = true := by
    intro D hD hDsub
    cases heD : D.mem e with
    | true => rfl
    | false =>
      have hDI : Subset D I := by
        intro x hxD
        rcases (mem_insert_iff e I x).mp (hDsub x hxD) with rfl | hxI
        · rw [hxD] at heD; exact absurd heD (by decide)
        · exact hxI
      have ht := M.indep_hereditary _ _ hI hDI
      have h1 := hD.1
      rw [ht] at h1; exact absurd h1 (by decide)
  have heC : C.mem e = true := hmem_e C hC hCsub
  have huniq : ∀ C' : FinSubset n, IsCircuit M C' → Subset C' (insert e I) → C' = C := by
    intro C' hC' hC'sub
    if heq : C' = C then
      exact heq
    else
      have heC' : C'.mem e = true := hmem_e C' hC' hC'sub
      obtain ⟨C₃, hC₃, hC₃sub⟩ := circuit_elimination M hC' hC heq heC' heC
      have hC₃I : Subset C₃ I := by
        intro x hx
        obtain ⟨hne, hxu⟩ := (mem_erase_iff e (union C' C) x).mp (hC₃sub x hx)
        have hxins : (insert e I).mem x = true := by
          rcases (mem_union_iff C' C x).mp hxu with hx1 | hx2
          · exact hC'sub x hx1
          · exact hCsub x hx2
        rcases (mem_insert_iff e I x).mp hxins with rfl | hxI
        · exact absurd rfl hne
        · exact hxI
      have ht := M.indep_hereditary _ _ hI hC₃I
      have h1 := hC₃.1
      rw [ht] at h1; exact absurd h1 (by decide)
  refine ⟨C, hC, hCsub, heC, huniq, ?_⟩
  intro x hxI
  constructor
  · intro hxC
    cases hind : M.indep (insert e (erase x I)) with
    | true => rfl
    | false =>
      obtain ⟨C', hC'sub, hC'⟩ := exists_circuit_subset_of_dep M hind
      have hC'sub2 : Subset C' (insert e I) := by
        intro y hy
        rcases (mem_insert_iff e (erase x I) y).mp (hC'sub y hy) with hye | hyer
        · rw [hye]; exact mem_insert_self e I
        · exact subset_insert e I y (erase_subset x I y hyer)
      have heq := huniq C' hC' hC'sub2
      subst heq
      have hx_in := hC'sub x hxC
      rcases (mem_insert_iff e (erase x I) x).mp hx_in with hxe | hxer
      · subst hxe; rw [hxI] at heI; exact absurd heI (by decide)
      · rw [mem_erase_self] at hxer; exact absurd hxer (by decide)
  · intro hind
    cases hxC : C.mem x with
    | true => rfl
    | false =>
      have hCsub2 : Subset C (insert e (erase x I)) := by
        intro y hyC
        rcases (mem_insert_iff e I y).mp (hCsub y hyC) with hye | hyI
        · rw [hye]; exact mem_insert_self e _
        · rw [mem_insert_iff, mem_erase_iff]
          exact Or.inr ⟨fun h => by subst h; rw [hyC] at hxC; exact absurd hxC (by decide), hyI⟩
      have ht := M.indep_hereditary _ _ hind hCsub2
      have h1 := hC.1
      rw [ht] at h1; exact absurd h1 (by decide)

/-- **Strong (Symmetric) Basis Exchange Theorem (Brualdi 1969):**
For any two bases `B₁, B₂` of `M` and any `e ∈ B₁ \ B₂`, there exists `f ∈ B₂ \ B₁` such that
BOTH `insert f (erase e B₁)` AND `insert e (erase f B₂)` are bases of `M`. -/
theorem matroid_strong_basis_exchange {n : Nat} (M : FinMatroid n) {B₁ B₂ : FinSubset n} {e : Fin n}
    (h1 : IsBasis M.toHereditaryFamily B₁) (h2 : IsBasis M.toHereditaryFamily B₂)
    (he1 : B₁.mem e = true) (he2 : B₂.mem e = false) :
    ∃ f : Fin n, B₂.mem f = true ∧ B₁.mem f = false ∧
      IsBasis M.toHereditaryFamily (insert f (erase e B₁)) ∧
      IsBasis M.toHereditaryFamily (insert e (erase f B₂)) := by
  have hdep : M.indep (insert e B₂) = false :=
    ((isBasis_iff_no_insert M.toHereditaryFamily B₂).mp h2).2 e he2
  obtain ⟨C, hC, hCsub, heC, _, hCchar⟩ := unique_fundamental_circuit M h2.1 he2 hdep
  -- Show there exists f ∈ C \ {e} such that f ∉ cl M (erase e B₁)!
  have hex : ∃ f : Fin n, (erase e C).mem f = true ∧ (cl M (erase e B₁)).mem f = false := by
    if h : ∀ f : Fin n, (erase e C).mem f = true → (cl M (erase e B₁)).mem f = true then
      -- Then erase e C ⊆ cl M (erase e B₁), so e ∈ cl M (erase e C) ⊆ cl M (erase e B₁), contradicting B₁ indep!
      have he_clC : (cl M (erase e C)).mem e = true := by
        rw [mem_cl_iff, insert_erase_of_mem heC]
        have hrC := rk_circuit M hC
        have herC : rk M (erase e C) = card (erase e C) :=
          (rk_eq_card_iff_indep M _).mpr (hC.2 e heC)
        have hce := card_erase_of_mem heC
        omega
      have he_clB₁ : (cl M (erase e B₁)).mem e = true := by
        have hmono := cl_mono M h e he_clC
        rw [cl_idem] at hmono
        exact hmono
      rw [mem_cl_iff, insert_erase_of_mem he1] at he_clB₁
      have hrB₁ : rk M B₁ = card B₁ := (rk_eq_card_iff_indep M B₁).mpr h1.1
      have hrer : rk M (erase e B₁) = card (erase e B₁) :=
        (rk_eq_card_iff_indep M _).mpr (M.indep_hereditary _ _ h1.1 (erase_subset e B₁))
      have hce := card_erase_of_mem he1
      omega
    else
      obtain ⟨f, hf⟩ := exists_of_not_forall_fin h
      have hf1 : (erase e C).mem f = true := by
        cases h' : (erase e C).mem f with
        | true => rfl
        | false => exact absurd (fun h1 => by rw [h'] at h1; exact absurd h1 (by decide)) hf
      have hf2 : (cl M (erase e B₁)).mem f = false := by
        cases h' : (cl M (erase e B₁)).mem f with
        | false => rfl
        | true => exact absurd (fun _ => h') hf
      exact ⟨f, hf1, hf2⟩
  obtain ⟨f, hfC, hf_not_cl⟩ := hex
  obtain ⟨hne, hfC'⟩ := (mem_erase_iff e C f).mp hfC
  have hfB₂ : B₂.mem f = true := by
    rcases (mem_insert_iff e B₂ f).mp (hCsub f hfC') with rfl | hf2
    · exact absurd rfl hne
    · exact hf2
  have hf_not_B₁er : (erase e B₁).mem f = false := by
    cases h : (erase e B₁).mem f with
    | false => rfl
    | true =>
      have := subset_cl M (erase e B₁) f h
      rw [this] at hf_not_cl; exact absurd hf_not_cl (by decide)
  have hfB₁ : B₁.mem f = false := by
    rw [mem_erase_of_ne hne B₁] at hf_not_B₁er; exact hf_not_B₁er
  -- insert f (erase e B₁) is independent because f ∉ cl M (erase e B₁)
  have hins1_ind : M.indep (insert f (erase e B₁)) = true := by
    have hne_rk : rk M (insert f (erase e B₁)) ≠ rk M (erase e B₁) := fun heq => by
      have ht := (mem_cl_iff M (erase e B₁) f).mpr heq
      rw [ht] at hf_not_cl; exact absurd hf_not_cl (by decide)
    have hge := rk_mono M (subset_insert f (erase e B₁))
    have hle := rk_insert_le M f (erase e B₁)
    have hrer : rk M (erase e B₁) = card (erase e B₁) :=
      (rk_eq_card_iff_indep M _).mpr (M.indep_hereditary _ _ h1.1 (erase_subset e B₁))
    have hcard := card_insert_of_not_mem hf_not_B₁er
    exact (rk_eq_card_iff_indep M _).mp (by omega)
  have hins1_card : card (insert f (erase e B₁)) = card B₁ := by
    rw [card_insert_of_not_mem hf_not_B₁er]; exact card_erase_of_mem he1
  -- insert e (erase f B₂) is independent by the fundamental circuit characterization!
  have hins2_ind : M.indep (insert e (erase f B₂)) = true := (hCchar f hfB₂).mp hfC'
  have he_not_B₂er : (erase f B₂).mem e = false := by
    rw [mem_erase_of_ne (Ne.symm hne) B₂]; exact he2
  have hins2_card : card (insert e (erase f B₂)) = card B₂ := by
    rw [card_insert_of_not_mem he_not_B₂er]; exact card_erase_of_mem hfB₂
  exact ⟨f, hfB₂, hfB₁,
    isBasis_of_indep_of_card_eq M h1 hins1_ind hins1_card,
    isBasis_of_indep_of_card_eq M h2 hins2_ind hins2_card⟩

end UniversalMatroid
