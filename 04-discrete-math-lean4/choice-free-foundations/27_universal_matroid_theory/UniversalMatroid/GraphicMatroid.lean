/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
SPDX-License-Identifier: Apache-2.0
-/

import UniversalMatroid.RadoEdmonds

/-!
# Pillar 4: Universal Graphic Matroids & Kruskal MST Optimality

For EVERY finite multigraph `G = (V, E)` (`FinGraph v e` with `v` vertices and `e` edges):
- Constructs computable connectivity (`reachBool G A`) equivalent to graph reachability (`Reach G A`).
- Defines exact connected-component counting (`numComponents G A`) via canonical minimum vertex
  representatives and proves the exact 1-edge merge law (`numComponents_insert_disconnected`).
- Proves submodularity of `graphicRank G A = v - numComponents G A` and exact equivalence
  `graphicRank G A = card A ↔ IsForest G A` (acyclic edge subsets).
- Constructs `graphicMatroid G : FinMatroid e` (`graphic_matroid_valid`, `graphic_matroid_rank`),
  characterizes spanning forests (`isSpanningForest_iff`), and deduces **Kruskal's Maximum and
  Minimum Spanning Forest Optimality Theorems** (`kruskal_max_mst_optimal`, `kruskal_min_mst_optimal`)
  directly from Pillar 2 (`greedy_optimal_of_matroid`).

Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/

namespace UniversalMatroid

open FinSubset

/-! ## 1. Finite Graphs and Inductive Reachability -/

/-- A finite undirected multigraph with `v` vertices (`Fin v`) and `e` edges (`Fin e`). -/
structure FinGraph (v e : Nat) where
  src : Fin e → Fin v
  dst : Fin e → Fin v

/-- Undirected reachability between vertices `x, y : Fin v` using edges in `A : FinSubset e`. -/
inductive Reach {v e : Nat} (G : FinGraph v e) (A : FinSubset e) : Fin v → Fin v → Prop where
  | refl (x : Fin v) : Reach G A x x
  | fwd (idx : Fin e) (hA : A.mem idx = true) {y : Fin v}
      (h : Reach G A (G.dst idx) y) : Reach G A (G.src idx) y
  | bwd (idx : Fin e) (hA : A.mem idx = true) {y : Fin v}
      (h : Reach G A (G.src idx) y) : Reach G A (G.dst idx) y

theorem Reach.trans {v e : Nat} {G : FinGraph v e} {A : FinSubset e} {x y z : Fin v}
    (h1 : Reach G A x y) (h2 : Reach G A y z) : Reach G A x z := by
  induction h1 with
  | refl _ => exact h2
  | fwd idx hA _ ih => exact Reach.fwd idx hA (ih h2)
  | bwd idx hA _ ih => exact Reach.bwd idx hA (ih h2)

theorem Reach.symm {v e : Nat} {G : FinGraph v e} {A : FinSubset e} {x y : Fin v}
    (h : Reach G A x y) : Reach G A y x := by
  induction h with
  | refl _ => exact Reach.refl _
  | fwd idx hA _ ih => exact ih.trans (Reach.bwd idx hA (Reach.refl _))
  | bwd idx hA _ ih => exact ih.trans (Reach.fwd idx hA (Reach.refl _))

theorem Reach.mono {v e : Nat} {G : FinGraph v e} {A B : FinSubset e}
    (hAB : Subset A B) {x y : Fin v} (h : Reach G A x y) : Reach G B x y := by
  induction h with
  | refl _ => exact Reach.refl _
  | fwd idx hA _ ih => exact Reach.fwd idx (hAB idx hA) ih
  | bwd idx hA _ ih => exact Reach.bwd idx (hAB idx hA) ih

/-- Exact 1-edge reachability merge characterization. -/
theorem reach_insert_iff {v e : Nat} (G : FinGraph v e) (A : FinSubset e) (idx : Fin e)
    (x y : Fin v) :
    Reach G (insert idx A) x y ↔
      Reach G A x y ∨
      (Reach G A x (G.src idx) ∧ Reach G A (G.dst idx) y) ∨
      (Reach G A x (G.dst idx) ∧ Reach G A (G.src idx) y) := by
  constructor
  · intro h
    induction h with
    | refl a => exact Or.inl (Reach.refl a)
    | fwd j hj _ ih =>
      rcases (mem_insert_iff idx A j).mp hj with rfl | hjA
      · rcases ih with hdy | ⟨_, hdy⟩ | ⟨_, hsy⟩
        · exact Or.inr (Or.inl ⟨Reach.refl _, hdy⟩)
        · exact Or.inr (Or.inl ⟨Reach.refl _, hdy⟩)
        · exact Or.inl hsy
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Reach.fwd j hjA h1)
        · exact Or.inr (Or.inl ⟨Reach.fwd j hjA h1, h2⟩)
        · exact Or.inr (Or.inr ⟨Reach.fwd j hjA h1, h2⟩)
    | bwd j hj _ ih =>
      rcases (mem_insert_iff idx A j).mp hj with rfl | hjA
      · rcases ih with hsy | ⟨hss, hdy⟩ | ⟨hsd, hsy⟩
        · exact Or.inr (Or.inr ⟨Reach.refl _, hsy⟩)
        · exact Or.inl hdy
        · exact Or.inr (Or.inr ⟨Reach.refl _, hsy⟩)
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Reach.bwd j hjA h1)
        · exact Or.inr (Or.inl ⟨Reach.bwd j hjA h1, h2⟩)
        · exact Or.inr (Or.inr ⟨Reach.bwd j hjA h1, h2⟩)
  · intro h
    have hsub : Subset A (insert idx A) := subset_insert idx A
    have hmem : (insert idx A).mem idx = true := mem_insert_self idx A
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.mono hsub
    · exact (h1.mono hsub).trans (Reach.fwd idx hmem (h2.mono hsub))
    · exact (h1.mono hsub).trans (Reach.bwd idx hmem (h2.mono hsub))

theorem reach_empty_iff {v e : Nat} (G : FinGraph v e) (x y : Fin v) :
    Reach G empty x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | fwd _ hA _ _ => simp [mem_empty] at hA
    | bwd _ hA _ _ => simp [mem_empty] at hA
  · intro h; rw [h]; exact Reach.refl y

/-! ## 2. Computable Connectivity via Iterative Equivalence-Relation Merging -/

/-- Merge the equivalence classes of `u` and `w` in a Boolean relation `rel`. -/
def mergeEdge {v : Nat} (rel : Fin v → Fin v → Bool) (u w : Fin v) : Fin v → Fin v → Bool :=
  fun x y => rel x y || (rel x u && rel w y) || (rel x w && rel u y)

/-- Fold `mergeEdge` across a list of edges. -/
def foldEdges {v e : Nat} (G : FinGraph v e) :
    List (Fin e) → (Fin v → Fin v → Bool) → (Fin v → Fin v → Bool)
  | [], rel => rel
  | idx :: rest, rel => foldEdges G rest (mergeEdge rel (G.src idx) (G.dst idx))

/-- Computable reachability Boolean oracle on `G` restricted to edge subset `A`. -/
def reachBool {v e : Nat} (G : FinGraph v e) (A : FinSubset e) : Fin v → Fin v → Bool :=
  foldEdges G ((finList e).filter A.mem) (fun x y => decide (x = y))

private theorem foldEdges_spec {v e : Nat} (G : FinGraph v e) :
    ∀ (l : List (Fin e)) (S : FinSubset e) (rel : Fin v → Fin v → Bool),
      (∀ x y : Fin v, rel x y = true ↔ Reach G S x y) →
      ∀ x y : Fin v, foldEdges G l rel x y = true ↔ Reach G (union S (ofList l)) x y
  | [], S, rel, hrel, x, y => by
    have heq : union S (ofList ([] : List (Fin e))) = S := by
      ext i; simp [ofList]
    rw [heq]
    exact hrel x y
  | idx :: rest, S, rel, hrel, x, y => by
    have hstep : ∀ a b : Fin v,
        mergeEdge rel (G.src idx) (G.dst idx) a b = true ↔ Reach G (insert idx S) a b := by
      intro a b
      rw [reach_insert_iff]
      simp only [mergeEdge, Bool.or_eq_true, Bool.and_eq_true, hrel]
      exact ⟨fun h => match h with
        | Or.inl (Or.inl h1) => Or.inl h1
        | Or.inl (Or.inr h2) => Or.inr (Or.inl h2)
        | Or.inr h3 => Or.inr (Or.inr h3),
        fun h => match h with
        | Or.inl h1 => Or.inl (Or.inl h1)
        | Or.inr (Or.inl h2) => Or.inl (Or.inr h2)
        | Or.inr (Or.inr h3) => Or.inr h3⟩
    have hunion : union (insert idx S) (ofList rest) = union S (ofList (idx :: rest)) := by
      ext i
      simp only [mem_union, mem_insert, ofList, List.elem_cons]
      by_cases hi : i = idx
      · subst hi; simp only [↓reduceIte, fin_beq_self, Bool.true_or, Bool.or_true]
      · simp only [hi, ↓reduceIte, fin_beq_ne hi]
    rw [← hunion]
    exact foldEdges_spec G rest (insert idx S) (mergeEdge rel (G.src idx) (G.dst idx)) hstep x y

theorem reachBool_eq_true_iff {v e : Nat} (G : FinGraph v e) (A : FinSubset e) (x y : Fin v) :
    reachBool G A x y = true ↔ Reach G A x y := by
  unfold reachBool
  have h0 : ∀ a b : Fin v, decide (a = b) = true ↔ Reach G empty a b := by
    intro a b; rw [decide_eq_true_eq, reach_empty_iff]
  have hspec := foldEdges_spec G ((finList e).filter A.mem) empty (fun a b => decide (a = b)) h0 x y
  have hA : union empty (ofList ((finList e).filter A.mem)) = A := by
    ext i
    simp only [mem_union, mem_empty, Bool.false_or, ofList]
    cases h : A.mem i with
    | true =>
      have hmem : i ∈ (finList e).filter A.mem := List.mem_filter.mpr ⟨mem_finList i, h⟩
      exact (mem_ofList_iff _ i).mpr hmem
    | false =>
      cases he : ((finList e).filter A.mem).elem i with
      | false => rfl
      | true =>
        have hmem := (mem_ofList_iff _ i).mp he
        have hAi := (List.mem_filter.mp hmem).2
        rw [h] at hAi; exact absurd hAi (by decide)
  rw [hA] at hspec
  exact hspec

instance decidableReach {v e : Nat} (G : FinGraph v e) (A : FinSubset e) (x y : Fin v) :
    Decidable (Reach G A x y) :=
  if h : reachBool G A x y = true then
    isTrue ((reachBool_eq_true_iff G A x y).mp h)
  else
    isFalse (fun hr => h ((reachBool_eq_true_iff G A x y).mpr hr))

/-! ## 3. Connected Components and Exact 1-Edge Component Merge Law -/

/-- `x` is the canonical minimum-index representative of its connected component in `(V, A)`. -/
def isCompRep {v e : Nat} (G : FinGraph v e) (A : FinSubset e) (x : Fin v) : Bool :=
  (finList v).all (fun y => !reachBool G A x y || decide (x.val ≤ y.val))

theorem isCompRep_eq_true_iff {v e : Nat} (G : FinGraph v e) (A : FinSubset e) (x : Fin v) :
    isCompRep G A x = true ↔ ∀ y : Fin v, Reach G A x y → x.val ≤ y.val := by
  unfold isCompRep
  rw [List.all_eq_true]
  constructor
  · intro h y hy
    have h1 := h y (mem_finList y)
    have hb := (reachBool_eq_true_iff G A x y).mpr hy
    rw [hb] at h1
    simpa using h1
  · intro h y _
    cases hb : reachBool G A x y with
    | false => rfl
    | true =>
      have hle := h y ((reachBool_eq_true_iff G A x y).mp hb)
      simp [hle]

/-- Exact number of connected components of `(Fin v, A)`. -/
def numComponents {v e : Nat} (G : FinGraph v e) (A : FinSubset e) : Nat :=
  card ⟨isCompRep G A⟩

theorem numComponents_le_v {v e : Nat} (G : FinGraph v e) (A : FinSubset e) :
    numComponents G A ≤ v :=
  card_le_n ⟨isCompRep G A⟩

theorem numComponents_empty {v e : Nat} (G : FinGraph v e) :
    numComponents G empty = v := by
  unfold numComponents
  have heq : (⟨isCompRep G empty⟩ : FinSubset v) = univ := by
    ext x
    rw [mem_univ, isCompRep_eq_true_iff]
    intro y hy
    rw [reach_empty_iff] at hy
    rw [hy]
    exact Nat.le_refl _
  rw [heq, card_univ]

/-- Every vertex `x : Fin v` belongs to a component with a minimum-index representative `r`. -/
private theorem exists_compRep_aux {v e : Nat} (G : FinGraph v e) (A : FinSubset e) :
    ∀ (k : Nat) (x : Fin v), x.val ≤ k →
      ∃ r : Fin v, Reach G A x r ∧ isCompRep G A r = true
  | 0, x, hx => by
    refine ⟨x, Reach.refl x, (isCompRep_eq_true_iff G A x).mpr ?_⟩
    intro y _
    rw [Nat.eq_zero_of_le_zero hx]
    exact Nat.zero_le y.val
  | k + 1, x, hx => by
    if hrep : isCompRep G A x = true then
      exact ⟨x, Reach.refl x, hrep⟩
    else
      have hnot : ¬ ∀ y : Fin v, Reach G A x y → x.val ≤ y.val :=
        fun hall => hrep ((isCompRep_eq_true_iff G A x).mpr hall)
      obtain ⟨y, hy⟩ := exists_of_not_forall_fin hnot
      have hxy : Reach G A x y := by
        if hr : Reach G A x y then exact hr
        else exact absurd (fun h => absurd h hr) hy
      have hlt : y.val < x.val := by
        if hle : x.val ≤ y.val then exact absurd (fun _ => hle) hy
        else exact Nat.lt_of_not_le hle
      obtain ⟨r, hyr, hrep_r⟩ := exists_compRep_aux G A k y (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hx))
      exact ⟨r, hxy.trans hyr, hrep_r⟩

theorem exists_compRep {v e : Nat} (G : FinGraph v e) (A : FinSubset e) (x : Fin v) :
    ∃ r : Fin v, Reach G A x r ∧ isCompRep G A r = true :=
  exists_compRep_aux G A x.val x (Nat.le_refl _)

theorem compRep_unique {v e : Nat} (G : FinGraph v e) (A : FinSubset e) {r₁ r₂ : Fin v}
    (h1 : isCompRep G A r₁ = true) (h2 : isCompRep G A r₂ = true) (hr : Reach G A r₁ r₂) :
    r₁ = r₂ := by
  have hle1 := (isCompRep_eq_true_iff G A r₁).mp h1 r₂ hr
  have hle2 := (isCompRep_eq_true_iff G A r₂).mp h2 r₁ hr.symm
  exact Fin.ext (Nat.le_antisymm hle1 hle2)

/-- Adding an edge whose endpoints are already connected does not change `numComponents`. -/
theorem numComponents_insert_connected {v e : Nat} (G : FinGraph v e) (A : FinSubset e)
    (idx : Fin e) (hconn : Reach G A (G.src idx) (G.dst idx)) :
    numComponents G (insert idx A) = numComponents G A := by
  unfold numComponents
  congr 1
  ext x
  have hiff : ∀ y : Fin v, Reach G (insert idx A) x y ↔ Reach G A x y := by
    intro y
    rw [reach_insert_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact (h1.trans hconn).trans h2
      · exact (h1.trans hconn.symm).trans h2
    · exact Or.inl
  show isCompRep G (insert idx A) x = isCompRep G A x
  cases h1 : isCompRep G (insert idx A) x <;> cases h2 : isCompRep G A x
  · rfl
  · have hA := (isCompRep_eq_true_iff G A x).mp h2
    have hI := (isCompRep_eq_true_iff G (insert idx A) x).mpr (fun y hy => hA y ((hiff y).mp hy))
    rw [h1] at hI; exact absurd hI (by decide)
  · have hI := (isCompRep_eq_true_iff G (insert idx A) x).mp h1
    have hA := (isCompRep_eq_true_iff G A x).mpr (fun y hy => hI y ((hiff y).mpr hy))
    rw [h2] at hA; exact absurd hA (by decide)
  · rfl

/-- Adding an edge between two distinct components decreases `numComponents` by exactly `1`. -/
theorem numComponents_insert_disconnected {v e : Nat} (G : FinGraph v e) (A : FinSubset e)
    (idx : Fin e) (hdisc : ¬ Reach G A (G.src idx) (G.dst idx)) :
    numComponents G (insert idx A) + 1 = numComponents G A := by
  obtain ⟨r₁, hr₁_reach, hr₁_rep⟩ := exists_compRep G A (G.src idx)
  obtain ⟨r₂, hr₂_reach, hr₂_rep⟩ := exists_compRep G A (G.dst idx)
  have hne_r : r₁ ≠ r₂ := by
    intro heq; subst heq
    exact hdisc (hr₁_reach.trans hr₂_reach.symm)
  -- Let big be the larger of r₁, r₂ and small be the smaller!
  let big : Fin v := if r₁.val < r₂.val then r₂ else r₁
  let small : Fin v := if r₁.val < r₂.val then r₁ else r₂
  have hlt_sb : small.val < big.val := by
    dsimp only [small, big]
    split
    · next h => exact h
    · next h =>
      have hne_v : r₁.val ≠ r₂.val := fun hv => hne_r (Fin.ext hv)
      omega
  have hbig_rep : isCompRep G A big = true := by
    dsimp only [big]; split <;> assumption
  have hsmall_rep : isCompRep G A small = true := by
    dsimp only [small]; split <;> assumption
  have hsb_reach_ins : Reach G (insert idx A) big small := by
    rw [reach_insert_iff]
    dsimp only [small, big]
    split
    · exact Or.inr (Or.inr ⟨hr₂_reach.symm, hr₁_reach⟩)
    · exact Or.inr (Or.inl ⟨hr₁_reach.symm, hr₂_reach⟩)
  -- Show ⟨isCompRep G (insert idx A)⟩ = erase big ⟨isCompRep G A⟩!
  have herase_eq : (⟨isCompRep G (insert idx A)⟩ : FinSubset v) = erase big ⟨isCompRep G A⟩ := by
    ext x
    simp only [mem_erase]
    by_cases hxb : x = big
    · subst hxb
      simp only [↓reduceIte]
      cases h : isCompRep G (insert idx A) big with
      | false => rfl
      | true =>
        have hle := (isCompRep_eq_true_iff G (insert idx A) big).mp h small hsb_reach_ins
        omega
    · simp only [hxb, ↓reduceIte]
      cases hI : isCompRep G (insert idx A) x <;> cases hA : isCompRep G A x
      · rfl
      · -- x is a rep in A and x ≠ big; show x is STILL a rep in insert idx A!
        have hA' := (isCompRep_eq_true_iff G A x).mp hA
        have hI' : isCompRep G (insert idx A) x = true := by
          rw [isCompRep_eq_true_iff]
          intro y hy
          rw [reach_insert_iff] at hy
          rcases hy with hxy | ⟨hxs, hdy⟩ | ⟨hxd, hsy⟩
          · exact hA' y hxy
          · -- x is in the component of G.src idx, so x = r₁!
            have hxr₁ : x = r₁ := compRep_unique G A hA hr₁_rep (hxs.trans hr₁_reach)
            -- Since x ≠ big, we must have r₁.val < r₂.val, so r₁ = small and r₁.val < r₂.val ≤ y.val!
            have hr₁_lt : r₁.val < r₂.val := by
              if hlt : r₁.val < r₂.val then exact hlt
              else
                have hb_eq : big = r₁ := by dsimp only [big]; simp [hlt]
                exact absurd (hxr₁.trans hb_eq.symm) hxb
            have hr₂_le_y : r₂.val ≤ y.val :=
              (isCompRep_eq_true_iff G A r₂).mp hr₂_rep y (hr₂_reach.symm.trans hdy)
            rw [hxr₁]; omega
          · -- x is in the component of G.dst idx, so x = r₂!
            have hxr₂ : x = r₂ := compRep_unique G A hA hr₂_rep (hxd.trans hr₂_reach)
            have hr₂_lt : r₂.val < r₁.val := by
              if hlt : r₁.val < r₂.val then
                have hb_eq : big = r₂ := by dsimp only [big]; simp [hlt]
                exact absurd (hxr₂.trans hb_eq.symm) hxb
              else
                have hne_v : r₁.val ≠ r₂.val := fun hv => hne_r (Fin.ext hv)
                omega
            have hr₁_le_y : r₁.val ≤ y.val :=
              (isCompRep_eq_true_iff G A r₁).mp hr₁_rep y (hr₁_reach.symm.trans hsy)
            rw [hxr₂]; omega
        rw [hI] at hI'; exact absurd hI' (by decide)
      · -- x is a rep in insert idx A, hence obviously a rep in A (since Reach A ⊆ Reach insert)!
        have hI' := (isCompRep_eq_true_iff G (insert idx A) x).mp hI
        have hA' : isCompRep G A x = true :=
          (isCompRep_eq_true_iff G A x).mpr (fun y hy => hI' y (hy.mono (subset_insert idx A)))
        rw [hA] at hA'; exact absurd hA' (by decide)
      · rfl
  unfold numComponents
  rw [herase_eq]
  exact card_erase_of_mem (e := big) (A := ⟨isCompRep G A⟩) hbig_rep

/-! ## 4. Graphic Rank, Submodularity, Forests, and the Graphic Matroid `M(G)` -/

/-- Exact graphic rank function `r_G(A) = |V| - c(V, A)`. -/
def graphicRank {v e : Nat} (G : FinGraph v e) (A : FinSubset e) : Nat :=
  v - numComponents G A

theorem graphicRank_empty {v e : Nat} (G : FinGraph v e) : graphicRank G empty = 0 := by
  unfold graphicRank
  rw [numComponents_empty]
  exact Nat.sub_self v

theorem graphicRank_insert_connected {v e : Nat} (G : FinGraph v e) (A : FinSubset e)
    (idx : Fin e) (hconn : Reach G A (G.src idx) (G.dst idx)) :
    graphicRank G (insert idx A) = graphicRank G A := by
  unfold graphicRank
  rw [numComponents_insert_connected G A idx hconn]

theorem graphicRank_insert_disconnected {v e : Nat} (G : FinGraph v e) (A : FinSubset e)
    (idx : Fin e) (hdisc : ¬ Reach G A (G.src idx) (G.dst idx)) :
    graphicRank G (insert idx A) = graphicRank G A + 1 := by
  unfold graphicRank
  have h1 := numComponents_insert_disconnected G A idx hdisc
  have h2 := numComponents_le_v G A
  omega

theorem graphicRank_insert_le {v e : Nat} (G : FinGraph v e) (A : FinSubset e) (idx : Fin e) :
    graphicRank G (insert idx A) ≤ graphicRank G A + 1 := by
  if h : Reach G A (G.src idx) (G.dst idx) then
    rw [graphicRank_insert_connected G A idx h]; exact Nat.le_succ _
  else
    rw [graphicRank_insert_disconnected G A idx h]; exact Nat.le_refl _

theorem graphicRank_insert_ge {v e : Nat} (G : FinGraph v e) (A : FinSubset e) (idx : Fin e) :
    graphicRank G A ≤ graphicRank G (insert idx A) := by
  if h : Reach G A (G.src idx) (G.dst idx) then
    rw [graphicRank_insert_connected G A idx h]; exact Nat.le_refl _
  else
    rw [graphicRank_insert_disconnected G A idx h]; exact Nat.le_succ _

private theorem graphicRank_le_card_aux {v e : Nat} (G : FinGraph v e) :
    ∀ (k : Nat) (A : FinSubset e), card A ≤ k → graphicRank G A ≤ card A
  | 0, A, hk => by
    have h0 : A = empty := (card_eq_zero_iff A).mp (Nat.eq_zero_of_le_zero hk)
    rw [h0, graphicRank_empty, card_empty]; exact Nat.le_refl 0
  | k + 1, A, hk => by
    if h0 : card A = 0 then
      rw [(card_eq_zero_iff A).mp h0, graphicRank_empty, card_empty]; exact Nat.le_refl 0
    else
      obtain ⟨idx, hidx⟩ := exists_mem_of_card_pos (Nat.pos_of_ne_zero h0)
      have hce := card_erase_of_mem hidx
      have ih := graphicRank_le_card_aux G k (erase idx A) (by omega)
      have hins := graphicRank_insert_le G (erase idx A) idx
      rw [insert_erase_of_mem hidx] at hins
      omega

theorem graphicRank_le_card {v e : Nat} (G : FinGraph v e) (A : FinSubset e) :
    graphicRank G A ≤ card A :=
  graphicRank_le_card_aux G (card A) A (Nat.le_refl _)

private theorem graphicRank_mono_aux {v e : Nat} (G : FinGraph v e) :
    ∀ (k : Nat) (A B : FinSubset e), card (sdiff B A) ≤ k → Subset A B →
      graphicRank G A ≤ graphicRank G B
  | 0, A, B, hk, hAB => by
    have h0 : card (sdiff B A) = 0 := Nat.eq_zero_of_le_zero hk
    have hsd := card_sdiff_of_subset hAB
    have heq : A = B := eq_of_subset_of_card_le hAB (by omega)
    rw [heq]; exact Nat.le_refl _
  | k + 1, A, B, hk, hAB => by
    if h0 : card (sdiff B A) = 0 then
      exact graphicRank_mono_aux G 0 A B (Nat.le_of_eq h0) hAB
    else
      obtain ⟨idx, hidx⟩ := exists_mem_of_card_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨hidxB, hidxA⟩ := (mem_sdiff_iff B A idx).mp hidx
      let B' := erase idx B
      have hAB' : Subset A B' := by
        intro x hxA
        rw [mem_erase_iff]
        exact ⟨fun h => by subst h; rw [hxA] at hidxA; exact absurd hidxA (by decide), hAB x hxA⟩
      have hsd_eq : sdiff B' A = erase idx (sdiff B A) := by
        ext x; simp only [B', mem_sdiff, mem_erase]
        by_cases hx : x = idx <;> simp [hx]
      have ih := graphicRank_mono_aux G k A B' (by rw [hsd_eq]; have := card_erase_of_mem hidx; omega) hAB'
      have hstep := graphicRank_insert_ge G B' idx
      dsimp only [B'] at hstep
      rw [insert_erase_of_mem hidxB] at hstep
      exact Nat.le_trans ih hstep

theorem graphicRank_mono {v e : Nat} (G : FinGraph v e) {A B : FinSubset e} (hAB : Subset A B) :
    graphicRank G A ≤ graphicRank G B :=
  graphicRank_mono_aux G (card (sdiff B A)) A B (Nat.le_refl _) hAB

private theorem graphicRank_submodular_aux {v e : Nat} (G : FinGraph v e) :
    ∀ (k : Nat) (A B : FinSubset e), card (sdiff B A) ≤ k →
      graphicRank G (union A B) + graphicRank G (inter A B) ≤ graphicRank G A + graphicRank G B
  | 0, A, B, hk => by
    have h0 : card (sdiff B A) = 0 := Nat.eq_zero_of_le_zero hk
    have hBA : Subset B A := by
      intro x hxB
      cases hxA : A.mem x with
      | true => rfl
      | false =>
        have hm : (sdiff B A).mem x = true := (mem_sdiff_iff B A x).mpr ⟨hxB, hxA⟩
        rw [(card_eq_zero_iff _).mp h0] at hm
        simp [mem_empty] at hm
    rw [union_eq_left_of_subset hBA, inter_eq_right_of_subset hBA]
    exact Nat.le_refl _
  | k + 1, A, B, hk => by
    if h0 : card (sdiff B A) = 0 then
      exact graphicRank_submodular_aux G 0 A B (Nat.le_of_eq h0)
    else
      obtain ⟨idx, hidx⟩ := exists_mem_of_card_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨hidxB, hidxA⟩ := (mem_sdiff_iff B A idx).mp hidx
      let B' := erase idx B
      have hsd_eq : sdiff B' A = erase idx (sdiff B A) := by
        ext x; simp only [B', mem_sdiff, mem_erase]
        by_cases hx : x = idx <;> simp [hx]
      have ih := graphicRank_submodular_aux G k A B' (by rw [hsd_eq]; have := card_erase_of_mem hidx; omega)
      have hinter_eq : inter A B' = inter A B := by
        ext x; simp only [B', mem_inter, mem_erase]
        by_cases hx : x = idx
        · subst hx; simp [hidxA]
        · simp [hx]
      have hunion_eq : insert idx (union A B') = union A B := by
        ext x; simp only [B', mem_insert, mem_union, mem_erase]
        by_cases hx : x = idx
        · subst hx; simp [hidxB]
        · simp [hx]
      have hB_eq : insert idx B' = B := insert_erase_of_mem hidxB
      have hB_rk : graphicRank G B = graphicRank G (insert idx B') := by rw [hB_eq]
      rw [hinter_eq] at ih
      rw [← hunion_eq, hB_rk]
      if hB'conn : Reach G B' (G.src idx) (G.dst idx) then
        have hUconn : Reach G (union A B') (G.src idx) (G.dst idx) :=
          hB'conn.mono (subset_union_right A B')
        rw [graphicRank_insert_connected G B' idx hB'conn,
            graphicRank_insert_connected G (union A B') idx hUconn]
        exact ih
      else
        rw [graphicRank_insert_disconnected G B' idx hB'conn]
        have hstep := graphicRank_insert_le G (union A B') idx
        omega

theorem graphicRank_submodular {v e : Nat} (G : FinGraph v e) (A B : FinSubset e) :
    graphicRank G (union A B) + graphicRank G (inter A B) ≤ graphicRank G A + graphicRank G B :=
  graphicRank_submodular_aux G (card (sdiff B A)) A B (Nat.le_refl _)

/-- An edge subset `A` is a **forest** (acyclic) iff removing any edge `idx ∈ A` disconnects its endpoints. -/
def IsForest {v e : Nat} (G : FinGraph v e) (A : FinSubset e) : Prop :=
  ∀ idx : Fin e, A.mem idx = true → ¬ Reach G (erase idx A) (G.src idx) (G.dst idx)

private theorem graphicRank_eq_card_of_isForest_aux {v e : Nat} (G : FinGraph v e) :
    ∀ (k : Nat) (A : FinSubset e), card A ≤ k → IsForest G A → graphicRank G A = card A
  | 0, A, hk, _ => by
    have h0 : A = empty := (card_eq_zero_iff A).mp (Nat.eq_zero_of_le_zero hk)
    rw [h0, graphicRank_empty, card_empty]
  | k + 1, A, hk, hF => by
    if h0 : card A = 0 then
      rw [(card_eq_zero_iff A).mp h0, graphicRank_empty, card_empty]
    else
      obtain ⟨idx, hidx⟩ := exists_mem_of_card_pos (Nat.pos_of_ne_zero h0)
      have hdisc : ¬ Reach G (erase idx A) (G.src idx) (G.dst idx) := hF idx hidx
      have herF : IsForest G (erase idx A) := by
        intro j hj hreach
        obtain ⟨hne, hjA⟩ := (mem_erase_iff idx A j).mp hj
        have hsub : Subset (erase j (erase idx A)) (erase j A) := by
          intro x hx
          obtain ⟨hxj, hx2⟩ := (mem_erase_iff j (erase idx A) x).mp hx
          obtain ⟨_, hxA⟩ := (mem_erase_iff idx A x).mp hx2
          exact (mem_erase_iff j A x).mpr ⟨hxj, hxA⟩
        exact hF j hjA (hreach.mono hsub)
      have hce := card_erase_of_mem hidx
      have ih := graphicRank_eq_card_of_isForest_aux G k (erase idx A) (by omega) herF
      have hins := graphicRank_insert_disconnected G (erase idx A) idx hdisc
      rw [insert_erase_of_mem hidx] at hins
      omega

theorem graphicRank_eq_card_iff_isForest {v e : Nat} (G : FinGraph v e) (A : FinSubset e) :
    graphicRank G A = card A ↔ IsForest G A := by
  constructor
  · intro heq idx hidx hconn
    have hins := graphicRank_insert_connected G (erase idx A) idx hconn
    rw [insert_erase_of_mem hidx] at hins
    have hle := graphicRank_le_card G (erase idx A)
    have hce := card_erase_of_mem hidx
    omega
  · intro hF
    exact graphicRank_eq_card_of_isForest_aux G (card A) A (Nat.le_refl _) hF

/-- **THEOREM 4A (Universal Graphic Matroid `M(G)`):**
For EVERY finite graph `G = (V, E)`, the acyclic edge subsets (forests) form a valid finite
matroid `graphicMatroid G : FinMatroid e`. -/
def graphicMatroid {v e : Nat} (G : FinGraph v e) : FinMatroid e :=
  matroidOfRank (graphicRank G) (graphicRank_le_card G)
    (fun _ _ h => graphicRank_mono G h) (graphicRank_submodular G)

theorem graphic_matroid_valid {v e : Nat} (G : FinGraph v e) (A : FinSubset e) :
    (graphicMatroid G).indep A = true ↔ IsForest G A := by
  change decide (graphicRank G A = card A) = true ↔ IsForest G A
  rw [decide_eq_true_eq]
  exact graphicRank_eq_card_iff_isForest G A

theorem graphic_matroid_rank {v e : Nat} (G : FinGraph v e) (A : FinSubset e) :
    rk (graphicMatroid G) A = v - numComponents G A :=
  rk_matroidOfRank (graphicRank G) (graphicRank_le_card G)
    (fun _ _ h => graphicRank_mono G h) (graphicRank_submodular G) A

/-! ## 5. Spanning Forests and Kruskal's Exact MST Optimality Theorems -/

/-- A spanning forest of `G` is a basis of the graphic matroid `M(G)`. -/
def IsSpanningForest {v e : Nat} (G : FinGraph v e) (F : FinSubset e) : Prop :=
  IsBasis (graphicMatroid G).toHereditaryFamily F

/-- Graph-theoretic characterization: `F` is a spanning forest iff `F` is a forest connecting
every pair of vertices connected in `G`. -/
theorem isSpanningForest_iff {v e : Nat} (G : FinGraph v e) (F : FinSubset e) :
    IsSpanningForest G F ↔
      IsForest G F ∧ ∀ x y : Fin v, Reach G univ x y → Reach G F x y := by
  unfold IsSpanningForest
  rw [isBasis_iff_no_insert, graphic_matroid_valid]
  constructor
  · rintro ⟨hF, hno⟩
    refine ⟨hF, ?_⟩
    have hedge : ∀ idx : Fin e, Reach G F (G.src idx) (G.dst idx) := by
      intro idx
      cases hmem : F.mem idx with
      | true => exact Reach.fwd idx hmem (Reach.refl _)
      | false =>
        have hdep := hno idx hmem
        if hconn : Reach G F (G.src idx) (G.dst idx) then
          exact hconn
        else
          have hrF : graphicRank G F = card F := (graphicRank_eq_card_iff_isForest G F).mpr hF
          have hrIns := graphicRank_insert_disconnected G F idx hconn
          have hcardIns := card_insert_of_not_mem hmem
          have hind : (graphicMatroid G).indep (insert idx F) = true := by
            change decide (graphicRank G (insert idx F) = card (insert idx F)) = true
            rw [decide_eq_true_eq]; omega
          rw [hind] at hdep; exact absurd hdep (by decide)
    intro x y hxy
    induction hxy with
    | refl a => exact Reach.refl a
    | fwd idx _ _ ih => exact (hedge idx).trans ih
    | bwd idx _ _ ih => exact (hedge idx).symm.trans ih
  · rintro ⟨hF, hconn⟩
    refine ⟨hF, ?_⟩
    intro idx hmem
    have hreach : Reach G F (G.src idx) (G.dst idx) :=
      hconn _ _ (Reach.fwd idx rfl (Reach.refl _))
    cases hind : (graphicMatroid G).indep (insert idx F) with
    | false => rfl
    | true =>
      have hFins : IsForest G (insert idx F) := (graphic_matroid_valid G _).mp hind
      have hdisc := hFins idx (mem_insert_self idx F)
      rw [erase_insert_of_not_mem hmem] at hdisc
      exact absurd hreach hdisc

/-- Kruskal's Maximum Spanning Forest algorithm. -/
def kruskalMax {v e : Nat} (G : FinGraph v e) (w : Fin e → Int) : FinSubset e :=
  greedyBasis (graphicMatroid G).toHereditaryFamily w

/-- Kruskal's Minimum Spanning Forest (MST) algorithm (runs greedy on negated weights). -/
def kruskalMin {v e : Nat} (G : FinGraph v e) (w : Fin e → Int) : FinSubset e :=
  greedyBasis (graphicMatroid G).toHereditaryFamily (fun idx => -(w idx))

theorem kruskalMax_isSpanningForest {v e : Nat} (G : FinGraph v e) (w : Fin e → Int) :
    IsSpanningForest G (kruskalMax G w) :=
  greedyBasis_isBasis (graphicMatroid G).toHereditaryFamily w

theorem kruskalMin_isSpanningForest {v e : Nat} (G : FinGraph v e) (w : Fin e → Int) :
    IsSpanningForest G (kruskalMin G w) :=
  greedyBasis_isBasis (graphicMatroid G).toHereditaryFamily (fun idx => -(w idx))

/-- **THEOREM 4B (Kruskal Maximum Spanning Forest Optimality):**
For EVERY finite graph `G` and EVERY integer edge-weight function `w : Fin e → Int`,
`kruskalMax G w` achieves exact maximum total weight over all spanning forests of `G`. -/
theorem kruskal_max_mst_optimal {v e : Nat} (G : FinGraph v e) (w : Fin e → Int)
    (F : FinSubset e) (hF : IsSpanningForest G F) :
    weightSum w F ≤ weightSum w (kruskalMax G w) :=
  greedy_optimal_of_matroid (graphicMatroid G) w F hF

/-- **THEOREM 4C (Kruskal Minimum Spanning Forest / MST Optimality):**
For EVERY finite graph `G` and EVERY integer edge-weight function `w : Fin e → Int`,
`kruskalMin G w` achieves exact minimum total weight over all spanning forests of `G`. -/
theorem kruskal_min_mst_optimal {v e : Nat} (G : FinGraph v e) (w : Fin e → Int)
    (F : FinSubset e) (hF : IsSpanningForest G F) :
    weightSum w (kruskalMin G w) ≤ weightSum w F := by
  unfold kruskalMin
  have h := greedy_optimal_of_matroid (graphicMatroid G) (fun idx => -(w idx)) F hF
  rw [weightSum_neg, weightSum_neg] at h
  omega

end UniversalMatroid
