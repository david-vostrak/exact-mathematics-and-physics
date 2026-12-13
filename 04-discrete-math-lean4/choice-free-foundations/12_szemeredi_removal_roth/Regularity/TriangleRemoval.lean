-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Regularity.Rat
import Regularity.Graph
import Regularity.Szemeredi

/-!
# THEOREM 2: Triangle Counting Lemma & Ruzsa–Szemerédi Triangle Removal Lemma (`Init`-Only)

Choice-free formalization of:
1. `triangle_counting_lemma`: lower bound `(1 - 2ε)(d_AB - ε)(d_BC - ε)(d_AC - ε)|A||B||C|`
   on triangles across three pairwise ε-regular sets with densities `≥ 2ε`.
2. `triangle_removal_lemma`: explicit computable rational `triangleRemovalDelta ε > 0`
   such that every graph on `Fin n` with at most `δ n^3` triangles can be made
   triangle-free by deleting at most `ε n^2` edges.

Zero Mathlib, zero `Real`, zero `Classical.choice`, zero `sorry`.
-/

namespace Regularity

/-! ### Triangle Counting & Removed Edges -/

/-- Number of ordered triangles `(a, b, c) ∈ A × B × C` in `G`. -/
def trianglesIn {n : Nat} (G : SimpleGraph n) (A B C : Fin n → Bool) : Nat :=
  Q.sumNat (finList n) (fun a =>
    if A a then
      Q.sumNat (finList n) (fun b =>
        if B b && G.adj a b then
          Q.sumNat (finList n) (fun c =>
            if C c && G.adj a c && G.adj b c then 1 else 0)
        else 0)
    else 0)

/-- Total number of ordered triangles `(a, b, c)` in `G`. -/
def orderedTriangles {n : Nat} (G : SimpleGraph n) : Nat :=
  Q.sumNat (finList n) (fun a =>
    Q.sumNat (finList n) (fun b =>
      Q.sumNat (finList n) (fun c =>
        if G.adj a b && G.adj b c && G.adj a c then 1 else 0)))

/-- Total number of unordered triangles `{a, b, c}` (`a < b < c`) in `G`. -/
def unorderedTriangles {n : Nat} (G : SimpleGraph n) : Nat :=
  Q.sumNat (finList n) (fun a =>
    Q.sumNat (finList n) (fun b =>
      Q.sumNat (finList n) (fun c =>
        if a.val < b.val ∧ b.val < c.val ∧
           G.adj a b = true ∧ G.adj b c = true ∧ G.adj a c = true
        then 1 else 0)))

/-- Triangle-freeness predicate. -/
def IsTriangleFree {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ a b c : Fin n, ¬ (G.adj a b = true ∧ G.adj b c = true ∧ G.adj a c = true)

/-- Number of ordered edges deleted when passing from `G` to `G'`. -/
def removedOrderedEdges {n : Nat} (G G' : SimpleGraph n) : Nat :=
  Q.sumNat (finList n) (fun u =>
    Q.sumNat (finList n) (fun v =>
      if G.adj u v = true ∧ G'.adj u v = false then 1 else 0))

/-- Number of unordered edges (`u < v`) deleted when passing from `G` to `G'`. -/
def removedEdges {n : Nat} (G G' : SimpleGraph n) : Nat :=
  Q.sumNat (finList n) (fun u =>
    Q.sumNat (finList n) (fun v =>
      if u.val < v.val ∧ G.adj u v = true ∧ G'.adj u v = false then 1 else 0))

theorem removedEdges_le_ordered {n : Nat} (G G' : SimpleGraph n) :
    removedEdges G G' ≤ removedOrderedEdges G G' := by
  unfold removedEdges removedOrderedEdges
  apply Q.sumNat_le_sumNat; intro u _
  apply Q.sumNat_le_sumNat; intro v _
  by_cases h : G.adj u v = true ∧ G'.adj u v = false
  · by_cases hlt : u.val < v.val <;> simp [h, hlt]
  · simp [h]

theorem removedEdges_self {n : Nat} (G : SimpleGraph n) : removedEdges G G = 0 := by
  unfold removedEdges
  apply sumNat_eq_zero_of_all_zero; intro u _
  apply sumNat_eq_zero_of_all_zero; intro v _
  simp

theorem trianglesIn_le_orderedTriangles {n : Nat} (G : SimpleGraph n) (A B C : Fin n → Bool) :
    trianglesIn G A B C ≤ orderedTriangles G := by
  unfold trianglesIn orderedTriangles
  apply Q.sumNat_le_sumNat; intro a _
  cases A a
  · exact Nat.zero_le _
  · simp only [ite_true]
    apply Q.sumNat_le_sumNat; intro b _
    cases hB : B b <;> cases hAB : G.adj a b
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · simp only [Bool.and_self, ite_true]
      apply Q.sumNat_le_sumNat; intro c _
      cases C c <;> cases G.adj a c <;> cases G.adj b c <;> simp

theorem orderedTriangles_eq_six_mul_unordered {n : Nat} (G : SimpleGraph n) :
    orderedTriangles G = 6 * unorderedTriangles G := by
  let T : Fin n → Fin n → Fin n → Bool := fun a b c => G.adj a b && G.adj b c && G.adj a c
  have hT_symm : ∀ a b c : Fin n,
      T a b c = true →
      T a c b = true ∧ T b a c = true ∧ T b c a = true ∧ T c a b = true ∧ T c b a = true := by
    intro a b c h
    unfold T at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    rcases h with ⟨⟨hab, hbc⟩, hac⟩
    have hba : G.adj b a = true := by rw [G.symm]; exact hab
    have hcb : G.adj c b = true := by rw [G.symm]; exact hbc
    have hca : G.adj c a = true := by rw [G.symm]; exact hac
    exact ⟨⟨⟨hac, hcb⟩, hab⟩, ⟨⟨hba, hac⟩, hbc⟩, ⟨⟨hbc, hca⟩, hba⟩, ⟨⟨hca, hab⟩, hcb⟩, ⟨⟨hcb, hba⟩, hca⟩⟩
  have hT_distinct : ∀ a b c : Fin n, T a b c = true → a.val ≠ b.val ∧ b.val ≠ c.val ∧ a.val ≠ c.val := by
    intro a b c h
    unfold T at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hab, hbc⟩, hac⟩
    refine ⟨?_, ?_, ?_⟩
    · intro heq; have hf : a = b := Fin.ext heq; subst hf; rw [G.loopless] at hab; exact Bool.noConfusion hab
    · intro heq; have hf : b = c := Fin.ext heq; subst hf; rw [G.loopless] at hbc; exact Bool.noConfusion hbc
    · intro heq; have hf : a = c := Fin.ext heq; subst hf; rw [G.loopless] at hac; exact Bool.noConfusion hac
  -- Split indicator of T a b c into the 6 strict orderings
  have hsplit : ∀ a b c : Fin n,
      (if T a b c = true then 1 else 0) =
      (if a.val < b.val ∧ b.val < c.val ∧ T a b c = true then 1 else 0) +
      (if a.val < c.val ∧ c.val < b.val ∧ T a b c = true then 1 else 0) +
      (if b.val < a.val ∧ a.val < c.val ∧ T a b c = true then 1 else 0) +
      (if b.val < c.val ∧ c.val < a.val ∧ T a b c = true then 1 else 0) +
      (if c.val < a.val ∧ a.val < b.val ∧ T a b c = true then 1 else 0) +
      (if c.val < b.val ∧ b.val < a.val ∧ T a b c = true then 1 else 0) := by
    intro a b c
    cases h : T a b c
    · simp
    · simp only [ite_true]
      have ⟨hab, hbc, hac⟩ := hT_distinct a b c h
      cases Nat.lt_or_gt_of_ne hab with
      | inl h1 =>
        cases Nat.lt_or_gt_of_ne hbc with
        | inl h2 =>
          have h3 : a.val < c.val := Nat.lt_trans h1 h2
          have n1 : ¬ (c.val < b.val) := Nat.not_lt.mpr (Nat.le_of_lt h2)
          have n2 : ¬ (b.val < a.val) := Nat.not_lt.mpr (Nat.le_of_lt h1)
          have n3 : ¬ (c.val < a.val) := Nat.not_lt.mpr (Nat.le_of_lt h3)
          simp [h1, h2, n1, n2, n3]
        | inr h2 =>
          cases Nat.lt_or_gt_of_ne hac with
          | inl h3 =>
            have n1 : ¬ (b.val < c.val) := Nat.not_lt.mpr (Nat.le_of_lt h2)
            have n2 : ¬ (b.val < a.val) := Nat.not_lt.mpr (Nat.le_of_lt h1)
            have n3 : ¬ (c.val < a.val) := Nat.not_lt.mpr (Nat.le_of_lt h3)
            simp [h1, h2, h3, n1, n2, n3]
          | inr h3 =>
            have n1 : ¬ (b.val < c.val) := Nat.not_lt.mpr (Nat.le_of_lt h2)
            have n2 : ¬ (a.val < c.val) := Nat.not_lt.mpr (Nat.le_of_lt h3)
            have n3 : ¬ (b.val < a.val) := Nat.not_lt.mpr (Nat.le_of_lt h1)
            simp [h1, h2, h3, n1, n2, n3]
      | inr h1 =>
        cases Nat.lt_or_gt_of_ne hbc with
        | inr h2 =>
          have h3 : c.val < a.val := Nat.lt_trans h2 h1
          have n1 : ¬ (a.val < b.val) := Nat.not_lt.mpr (Nat.le_of_lt h1)
          have n2 : ¬ (a.val < c.val) := Nat.not_lt.mpr (Nat.le_of_lt h3)
          have n3 : ¬ (b.val < c.val) := Nat.not_lt.mpr (Nat.le_of_lt h2)
          simp [h1, h2, h3, n1, n2, n3]
        | inl h2 =>
          cases Nat.lt_or_gt_of_ne hac with
          | inl h3 =>
            have n1 : ¬ (a.val < b.val) := Nat.not_lt.mpr (Nat.le_of_lt h1)
            have n2 : ¬ (c.val < b.val) := Nat.not_lt.mpr (Nat.le_of_lt h2)
            have n3 : ¬ (c.val < a.val) := Nat.not_lt.mpr (Nat.le_of_lt h3)
            simp [h1, h2, h3, n1, n2, n3]
          | inr h3 =>
            have n1 : ¬ (a.val < b.val) := Nat.not_lt.mpr (Nat.le_of_lt h1)
            have n2 : ¬ (a.val < c.val) := Nat.not_lt.mpr (Nat.le_of_lt h3)
            have n3 : ¬ (c.val < b.val) := Nat.not_lt.mpr (Nat.le_of_lt h2)
            simp [h1, h2, h3, n1, n2, n3]
  have hunord : unorderedTriangles G =
      Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
        if a.val < b.val ∧ b.val < c.val ∧ T a b c = true then 1 else 0))) := by
    unfold unorderedTriangles T
    apply Q.sumNat_eq_of_eq; intro a _
    apply Q.sumNat_eq_of_eq; intro b _
    apply Q.sumNat_eq_of_eq; intro c _
    simp only [Bool.and_eq_true, and_assoc]
  have heq_perm : ∀ (f : Fin n → Fin n → Fin n → Nat),
      (∀ x y z : Fin n, f x y z = if x.val < y.val ∧ y.val < z.val ∧ T x y z = true then 1 else 0) →
      Q.sumNat (finList n) (fun x => Q.sumNat (finList n) (fun y => Q.sumNat (finList n) (fun z => f x y z))) =
      unorderedTriangles G := by
    intro f hf
    rw [hunord]
    apply Q.sumNat_eq_of_eq; intro x _
    apply Q.sumNat_eq_of_eq; intro y _
    apply Q.sumNat_eq_of_eq; intro z _
    exact hf x y z
  -- Prove each of the 6 ordering sums equals unorderedTriangles G
  have hS1 : Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
      if a.val < b.val ∧ b.val < c.val ∧ T a b c = true then 1 else 0))) = unorderedTriangles G :=
    hunord.symm
  have hS2 : Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
      if a.val < c.val ∧ c.val < b.val ∧ T a b c = true then 1 else 0))) = unorderedTriangles G := by
    have hsw : Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
        if a.val < c.val ∧ c.val < b.val ∧ T a b c = true then 1 else 0))) =
        Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun c => Q.sumNat (finList n) (fun b =>
          if a.val < c.val ∧ c.val < b.val ∧ T a b c = true then 1 else 0))) :=
      Q.sumNat_eq_of_eq _ _ _ (fun a _ => Q.sumNat_swap _ _ _)
    rw [hsw]
    apply heq_perm
    intro a c b
    have hiff : T a b c = true ↔ T a c b = true := ⟨fun h => (hT_symm a b c h).1, fun h => (hT_symm a c b h).1⟩
    by_cases h1 : a.val < c.val ∧ c.val < b.val ∧ T a b c = true
    · have h2 : a.val < c.val ∧ c.val < b.val ∧ T a c b = true := ⟨h1.1, h1.2.1, hiff.mp h1.2.2⟩
      simp [h1, h2]
    · have h2 : ¬ (a.val < c.val ∧ c.val < b.val ∧ T a c b = true) :=
        fun ⟨p, q, r⟩ => h1 ⟨p, q, hiff.mpr r⟩
      simp [h1, h2]
  have hS3 : Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
      if b.val < a.val ∧ a.val < c.val ∧ T a b c = true then 1 else 0))) = unorderedTriangles G := by
    rw [Q.sumNat_swap]
    apply heq_perm
    intro b a c
    have hiff : T a b c = true ↔ T b a c = true := ⟨fun h => (hT_symm a b c h).2.1, fun h => (hT_symm b a c h).2.1⟩
    by_cases h1 : b.val < a.val ∧ a.val < c.val ∧ T a b c = true
    · have h2 : b.val < a.val ∧ a.val < c.val ∧ T b a c = true := ⟨h1.1, h1.2.1, hiff.mp h1.2.2⟩
      simp [h1, h2]
    · have h2 : ¬ (b.val < a.val ∧ a.val < c.val ∧ T b a c = true) :=
        fun ⟨p, q, r⟩ => h1 ⟨p, q, hiff.mpr r⟩
      simp [h1, h2]
  have hS4 : Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
      if b.val < c.val ∧ c.val < a.val ∧ T a b c = true then 1 else 0))) = unorderedTriangles G := by
    rw [Q.sumNat_swap]
    have hsw : Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun c =>
        if b.val < c.val ∧ c.val < a.val ∧ T a b c = true then 1 else 0))) =
        Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c => Q.sumNat (finList n) (fun a =>
          if b.val < c.val ∧ c.val < a.val ∧ T a b c = true then 1 else 0))) :=
      Q.sumNat_eq_of_eq _ _ _ (fun b _ => Q.sumNat_swap _ _ _)
    rw [hsw]
    apply heq_perm
    intro b c a
    have hiff : T a b c = true ↔ T b c a = true := ⟨fun h => (hT_symm a b c h).2.2.1, fun h => (hT_symm b c a h).2.2.2.1⟩
    by_cases h1 : b.val < c.val ∧ c.val < a.val ∧ T a b c = true
    · have h2 : b.val < c.val ∧ c.val < a.val ∧ T b c a = true := ⟨h1.1, h1.2.1, hiff.mp h1.2.2⟩
      simp [h1, h2]
    · have h2 : ¬ (b.val < c.val ∧ c.val < a.val ∧ T b c a = true) :=
        fun ⟨p, q, r⟩ => h1 ⟨p, q, hiff.mpr r⟩
      simp [h1, h2]
  have hS5 : Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
      if c.val < a.val ∧ a.val < b.val ∧ T a b c = true then 1 else 0))) = unorderedTriangles G := by
    have hsw1 : Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
        if c.val < a.val ∧ a.val < b.val ∧ T a b c = true then 1 else 0))) =
        Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun c => Q.sumNat (finList n) (fun b =>
          if c.val < a.val ∧ a.val < b.val ∧ T a b c = true then 1 else 0))) :=
      Q.sumNat_eq_of_eq _ _ _ (fun a _ => Q.sumNat_swap _ _ _)
    rw [hsw1, Q.sumNat_swap]
    apply heq_perm
    intro c a b
    have hiff : T a b c = true ↔ T c a b = true := ⟨fun h => (hT_symm a b c h).2.2.2.1, fun h => (hT_symm c a b h).2.2.1⟩
    by_cases h1 : c.val < a.val ∧ a.val < b.val ∧ T a b c = true
    · have h2 : c.val < a.val ∧ a.val < b.val ∧ T c a b = true := ⟨h1.1, h1.2.1, hiff.mp h1.2.2⟩
      simp [h1, h2]
    · have h2 : ¬ (c.val < a.val ∧ a.val < b.val ∧ T c a b = true) :=
        fun ⟨p, q, r⟩ => h1 ⟨p, q, hiff.mpr r⟩
      simp [h1, h2]
  have hS6 : Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
      if c.val < b.val ∧ b.val < a.val ∧ T a b c = true then 1 else 0))) = unorderedTriangles G := by
    have hsw1 : Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
        if c.val < b.val ∧ b.val < a.val ∧ T a b c = true then 1 else 0))) =
        Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun c => Q.sumNat (finList n) (fun b =>
          if c.val < b.val ∧ b.val < a.val ∧ T a b c = true then 1 else 0))) :=
      Q.sumNat_eq_of_eq _ _ _ (fun a _ => Q.sumNat_swap _ _ _)
    rw [hsw1, Q.sumNat_swap]
    have hsw2 : Q.sumNat (finList n) (fun c => Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b =>
        if c.val < b.val ∧ b.val < a.val ∧ T a b c = true then 1 else 0))) =
        Q.sumNat (finList n) (fun c => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun a =>
          if c.val < b.val ∧ b.val < a.val ∧ T a b c = true then 1 else 0))) :=
      Q.sumNat_eq_of_eq _ _ _ (fun c _ => Q.sumNat_swap _ _ _)
    rw [hsw2]
    apply heq_perm
    intro c b a
    have hiff : T a b c = true ↔ T c b a = true := ⟨fun h => (hT_symm a b c h).2.2.2.2, fun h => (hT_symm c b a h).2.2.2.2⟩
    by_cases h1 : c.val < b.val ∧ b.val < a.val ∧ T a b c = true
    · have h2 : c.val < b.val ∧ b.val < a.val ∧ T c b a = true := ⟨h1.1, h1.2.1, hiff.mp h1.2.2⟩
      simp [h1, h2]
    · have h2 : ¬ (c.val < b.val ∧ b.val < a.val ∧ T c b a = true) :=
        fun ⟨p, q, r⟩ => h1 ⟨p, q, hiff.mpr r⟩
      simp [h1, h2]
  -- Combine all 6 sums
  unfold orderedTriangles
  have hrew : Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
      if (G.adj a b && G.adj b c && G.adj a c) = true then 1 else 0))) =
      Q.sumNat (finList n) (fun a => Q.sumNat (finList n) (fun b => Q.sumNat (finList n) (fun c =>
        (if a.val < b.val ∧ b.val < c.val ∧ T a b c = true then 1 else 0) +
        (if a.val < c.val ∧ c.val < b.val ∧ T a b c = true then 1 else 0) +
        (if b.val < a.val ∧ a.val < c.val ∧ T a b c = true then 1 else 0) +
        (if b.val < c.val ∧ c.val < a.val ∧ T a b c = true then 1 else 0) +
        (if c.val < a.val ∧ a.val < b.val ∧ T a b c = true then 1 else 0) +
        (if c.val < b.val ∧ b.val < a.val ∧ T a b c = true then 1 else 0)))) :=
    Q.sumNat_eq_of_eq _ _ _ (fun a _ => Q.sumNat_eq_of_eq _ _ _ (fun b _ =>
      Q.sumNat_eq_of_eq _ _ _ (fun c _ => hsplit a b c)))
  rw [hrew]
  simp only [Q.sumNat_add]
  rw [hS1, hS2, hS3, hS4, hS5, hS6]
  have h6 : ∀ u : Nat, u + u + u + u + u + u = 6 * u := by
    intro u
    change u + u + u + u + u + u = (5 + 1) * u
    rw [Nat.add_mul, Nat.one_mul]
    change u + u + u + u + u + u = (4 + 1) * u + u
    rw [Nat.add_mul, Nat.one_mul]
    change u + u + u + u + u + u = (3 + 1) * u + u + u
    rw [Nat.add_mul, Nat.one_mul]
    change u + u + u + u + u + u = (2 + 1) * u + u + u + u
    rw [Nat.add_mul, Nat.one_mul]
    change u + u + u + u + u + u = (1 + 1) * u + u + u + u + u
    rw [Nat.add_mul, Nat.one_mul]
  exact h6 (unorderedTriangles G)

theorem isTriangleFree_of_unorderedTriangles_zero {n : Nat} (G : SimpleGraph n)
    (h0 : unorderedTriangles G = 0) : IsTriangleFree G := by
  intro a b c ⟨hab, hbc, hac⟩
  have hord0 : orderedTriangles G = 0 := by rw [orderedTriangles_eq_six_mul_unordered, h0]
  have hpos : 0 < orderedTriangles G := by
    unfold orderedTriangles
    apply sumNat_pos_of_mem_pos (finList n) _ (mem_finList a)
    apply sumNat_pos_of_mem_pos (finList n) _ (mem_finList b)
    apply sumNat_pos_of_mem_pos (finList n) _ (mem_finList c)
    simp [hab, hbc, hac]
  rw [hord0] at hpos
  exact Nat.lt_irrefl 0 hpos

/-! ### THEOREM 2a: Exact Pure-Rational Triangle Counting Lemma -/

/-- Helper: number of vertices in `A` whose degree into `B` is `< (d(A, B) - ε)|B|` is `< ε|A|`. -/
theorem bad_degree_card_lt {n : Nat} (G : SimpleGraph n) {ε : Q} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (A B : Fin n → Bool) (hreg : IsEpsRegular G ε A B) (hApos : 0 < card A) (hBpos : 0 < card B) :
    let bad : Fin n → Bool := fun a =>
      A a && decide (cardQ (fun b => B b && G.adj a b) < (density G A B - ε) * cardQ B)
    cardQ bad < ε * cardQ A := by
  intro bad
  apply Q.lt_of_not_le
  intro hge
  have hbad_sub : SubsetOf bad A := by
    intro v hv
    simp only [bad, Bool.and_eq_true] at hv
    exact hv.1
  have hB_sub : SubsetOf B B := fun _ h => h
  have hB_size : ε * cardQ B ≤ cardQ B := by
    have := Q.mul_le_mul_of_nonneg_right hε1 (cardQ_nonneg B)
    rw [Q.one_mul] at this
    exact this
  have hbad_pos_q : 0 < cardQ bad :=
    Q.lt_of_lt_of_le (Q.mul_pos hε (Q.ofNat_pos hApos)) hge
  have hbad_pos : 0 < card bad := (Q.ofNat_lt 0 (card bad)).mp hbad_pos_q
  -- There exists at least one vertex a0 ∈ bad
  have hex : ∃ a0 : Fin n, bad a0 = true := by
    by_cases hnone : ∀ v : Fin n, bad v = false
    · have hc0 : card bad = 0 := by
        unfold card
        apply sumNat_eq_zero_of_all_zero; intro v _
        simp [hnone v]
      rw [hc0] at hbad_pos
      exact absurd hbad_pos (Nat.lt_irrefl 0)
    · -- Constructively find an element of finList n where bad holds
      match hf : (finList n).find? bad with
      | some a0 => exact ⟨a0, List.find?_some hf⟩
      | none =>
        exfalso
        apply hnone
        intro v
        have hfalse := List.find?_eq_none.mp hf v (mem_finList v)
        cases hv : bad v
        · rfl
        · exact absurd hv hfalse
  rcases hex with ⟨a0, ha0⟩
  -- Sum degrees over bad: edgesQ G bad B < cardQ bad * ((density G A B - ε) * cardQ B)
  have hedge_sum : edgesQ G bad B =
      Q.sumQ (finList n) (fun a => if bad a then cardQ (fun b => B b && G.adj a b) else 0) := by
    unfold edgesQ edges
    rw [Q.ofNat_sumNat]
    apply Q.sumQ_eq_of_eq; intro a _
    cases bad a
    · rfl
    · rfl
  have hcard_sum : cardQ bad * ((density G A B - ε) * cardQ B) =
      Q.sumQ (finList n) (fun a => if bad a then (density G A B - ε) * cardQ B else 0) := by
    unfold cardQ card
    rw [Q.ofNat_sumNat, ← Q.sumQ_mul_right]
    apply Q.sumQ_eq_of_eq; intro a _
    cases bad a
    · simp [Q.ofNat_zero, Q.zero_mul]
    · simp [Q.ofNat_one, Q.one_mul]
  have hstrict : edgesQ G bad B < cardQ bad * ((density G A B - ε) * cardQ B) := by
    rw [hedge_sum, hcard_sum]
    apply Q.sumQ_lt_sumQ_of_exists_lt (finList n) _ _ _ (mem_finList a0)
    · simp only [ha0, ite_true]
      simp only [bad, Bool.and_eq_true, decide_eq_true_eq] at ha0
      exact ha0.2
    · intro a _
      cases ha : bad a
      · exact Q.le_refl 0
      · simp only [ite_true]
        simp only [bad, Bool.and_eq_true, decide_eq_true_eq] at ha
        exact Q.le_of_lt ha.2
  have hden_pos : 0 < cardQ bad * cardQ B := Q.mul_pos hbad_pos_q (Q.ofNat_pos hBpos)
  have hprod_ne : card bad * card B ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hbad_pos hBpos)
  have hd_lt : density G bad B < density G A B - ε := by
    have hdb : density G bad B = edgesQ G bad B / (cardQ bad * cardQ B) := by
      unfold density; simp [hprod_ne]
    rw [hdb, Q.div_lt_iff hden_pos]
    have hre : (density G A B - ε) * (cardQ bad * cardQ B) =
        cardQ bad * ((density G A B - ε) * cardQ B) := by ac_rfl
    rw [hre]
    exact hstrict
  have hdev : ε < Q.abs (density G bad B - density G A B) := by
    rw [Q.lt_abs]
    apply Or.inr
    rw [Q.neg_sub, Q.lt_sub_iff_add_lt]
    have h1 := Q.lt_sub_iff_add_lt.mp hd_lt
    rw [Q.add_comm] at h1
    exact h1
  exact hreg bad B ⟨hbad_sub, hB_sub, hge, hB_size, hdev⟩

/-- **THEOREM 2a (Triangle Counting Lemma):**
If `(A, B)`, `(B, C)`, `(A, C)` are pairwise ε-regular with densities `≥ 2ε`,
then `G` contains at least `(1 - 2ε)(d_AB - ε)(d_BC - ε)(d_AC - ε) |A| |B| |C|`
ordered triangles in `A × B × C`. -/
theorem triangle_counting_lemma {n : Nat} (G : SimpleGraph n) {ε : Q} (hε : 0 < ε)
    (A B C : Fin n → Bool)
    (hregAB : IsEpsRegular G ε A B)
    (hregBC : IsEpsRegular G ε B C)
    (hregAC : IsEpsRegular G ε A C)
    (hdAB : Q.ofNat 2 * ε ≤ density G A B)
    (hdBC : Q.ofNat 2 * ε ≤ density G B C)
    (hdAC : Q.ofNat 2 * ε ≤ density G A C) :
    (1 - Q.ofNat 2 * ε) * (density G A B - ε) * (density G B C - ε) * (density G A C - ε) *
      cardQ A * cardQ B * cardQ C ≤ Q.ofNat (trianglesIn G A B C) := by
  have h2ε_eq : Q.ofNat 2 * ε = ε + ε := by
    have h2 : Q.ofNat 2 = (1 : Q) + 1 := by
      rw [← Q.ofNat_one, ← Q.ofNat_add]
    rw [h2, Q.right_distrib, Q.one_mul]
  have hAB_ge : ε ≤ density G A B - ε := Q.le_sub_iff_add_le.mpr (h2ε_eq ▸ hdAB)
  have hBC_ge : ε ≤ density G B C - ε := Q.le_sub_iff_add_le.mpr (h2ε_eq ▸ hdBC)
  have hAC_ge : ε ≤ density G A C - ε := Q.le_sub_iff_add_le.mpr (h2ε_eq ▸ hdAC)
  have hAB_nn : 0 ≤ density G A B - ε := Q.le_trans (Q.le_of_lt hε) hAB_ge
  have hBC_nn : 0 ≤ density G B C - ε := Q.le_trans (Q.le_of_lt hε) hBC_ge
  have hAC_nn : 0 ≤ density G A C - ε := Q.le_trans (Q.le_of_lt hε) hAC_ge
  -- Handle degenerate regime `1 ≤ 2ε`
  by_cases h2ε_ge : (1 : Q) ≤ Q.ofNat 2 * ε
  · have hnonpos : 1 - Q.ofNat 2 * ε ≤ 0 := by
      have := Q.sub_le_sub_right h2ε_ge (Q.ofNat 2 * ε)
      rw [Q.sub_self] at this
      exact this
    have hrest_nn : 0 ≤ (density G A B - ε) * (density G B C - ε) * (density G A C - ε) *
        cardQ A * cardQ B * cardQ C :=
      Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hAB_nn hBC_nn) hAC_nn)
        (cardQ_nonneg A)) (cardQ_nonneg B)) (cardQ_nonneg C)
    have hlhs_le : (1 - Q.ofNat 2 * ε) * (density G A B - ε) * (density G B C - ε) *
        (density G A C - ε) * cardQ A * cardQ B * cardQ C ≤ 0 := by
      have hassoc : (1 - Q.ofNat 2 * ε) * (density G A B - ε) * (density G B C - ε) *
          (density G A C - ε) * cardQ A * cardQ B * cardQ C =
          (1 - Q.ofNat 2 * ε) * ((density G A B - ε) * (density G B C - ε) *
          (density G A C - ε) * cardQ A * cardQ B * cardQ C) := by ac_rfl
      rw [hassoc]
      have h := Q.mul_le_mul_of_nonneg_right hnonpos hrest_nn
      rw [Q.zero_mul] at h
      exact h
    exact Q.le_trans hlhs_le (Q.ofNat_nonneg _)
  -- Main regime: 2ε < 1, hence ε < 1
  have h2ε_lt : Q.ofNat 2 * ε < 1 := Q.lt_of_not_le h2ε_ge
  have hε1 : ε ≤ 1 := by
    have hlt : ε < Q.ofNat 2 * ε := by
      rw [h2ε_eq]
      have := Q.add_lt_add_left hε ε
      rw [Q.add_zero] at this
      exact this
    exact Q.le_of_lt (Q.lt_trans hlt h2ε_lt)
  -- Handle empty sets
  by_cases hA0 : card A = 0
  · have hAq : cardQ A = 0 := by unfold cardQ; rw [hA0]; rfl
    rw [hAq, Q.mul_zero, Q.zero_mul, Q.zero_mul]
    exact Q.ofNat_nonneg _
  by_cases hB0 : card B = 0
  · have hBq : cardQ B = 0 := by unfold cardQ; rw [hB0]; rfl
    rw [hBq, Q.mul_zero, Q.zero_mul]
    exact Q.ofNat_nonneg _
  by_cases hC0 : card C = 0
  · have hCq : cardQ C = 0 := by unfold cardQ; rw [hC0]; rfl
    rw [hCq, Q.mul_zero]
    exact Q.ofNat_nonneg _
  have hApos : 0 < card A := Nat.pos_of_ne_zero hA0
  have hBpos : 0 < card B := Nat.pos_of_ne_zero hB0
  have hCpos : 0 < card C := Nat.pos_of_ne_zero hC0
  -- Bad and good vertices in A
  let badB : Fin n → Bool := fun a =>
    A a && decide (cardQ (fun b => B b && G.adj a b) < (density G A B - ε) * cardQ B)
  let badC : Fin n → Bool := fun a =>
    A a && decide (cardQ (fun c => C c && G.adj a c) < (density G A C - ε) * cardQ C)
  let good : Fin n → Bool := fun a => A a && !badB a && !badC a
  have hbadB_lt : cardQ badB < ε * cardQ A := bad_degree_card_lt G hε hε1 A B hregAB hApos hBpos
  have hbadC_lt : cardQ badC < ε * cardQ A := bad_degree_card_lt G hε hε1 A C hregAC hApos hCpos
  have hcard_union : card A ≤ card good + card badB + card badC := by
    unfold card
    rw [← Q.sumNat_add, ← Q.sumNat_add]
    apply Q.sumNat_le_sumNat; intro a _
    show (if A a = true then 1 else 0) ≤
      (if (A a && !badB a && !badC a) = true then 1 else 0) +
      (if badB a = true then 1 else 0) + (if badC a = true then 1 else 0)
    cases hAa : A a <;> cases hBb : badB a <;> cases hCc : badC a <;> simp
  have hgood_lb : (1 - Q.ofNat 2 * ε) * cardQ A ≤ cardQ good := by
    have hq : cardQ A ≤ cardQ good + cardQ badB + cardQ badC := by
      unfold cardQ
      rw [← Q.ofNat_add, ← Q.ofNat_add]
      exact (Q.ofNat_le _ _).mpr hcard_union
    have hbad_sum : cardQ badB + cardQ badC ≤ Q.ofNat 2 * ε * cardQ A := by
      rw [h2ε_eq, Q.right_distrib]
      exact Q.add_le_add (Q.le_of_lt hbadB_lt) (Q.le_of_lt hbadC_lt)
    have h1 : cardQ A ≤ cardQ good + Q.ofNat 2 * ε * cardQ A := by
      rw [Q.add_assoc] at hq
      exact Q.le_trans hq (Q.add_le_add_left hbad_sum (cardQ good))
    rw [Q.sub_mul, Q.one_mul]
    exact Q.sub_le_iff_le_add.mpr h1
  -- For every good vertex a, edges between N_B(a) and N_C(a) is large
  have hgood_tri : ∀ a : Fin n, good a = true →
      (density G A B - ε) * (density G B C - ε) * (density G A C - ε) * cardQ B * cardQ C ≤
      edgesQ G (fun b => B b && G.adj a b) (fun c => C c && G.adj a c) := by
    intro a ha
    have hAa : A a = true := by
      simp only [good, Bool.and_eq_true] at ha; exact ha.1.1
    have hnotB : badB a = false := by
      simp only [good, Bool.and_eq_true, Bool.not_eq_true'] at ha; exact ha.1.2
    have hnotC : badC a = false := by
      simp only [good, Bool.and_eq_true, Bool.not_eq_true'] at ha; exact ha.2
    let nbB : Fin n → Bool := fun b => B b && G.adj a b
    let nbC : Fin n → Bool := fun c => C c && G.adj a c
    have hdegB : (density G A B - ε) * cardQ B ≤ cardQ nbB := by
      apply Q.le_of_not_lt
      intro hlt
      have ht : badB a = true := by
        simp only [badB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hAa, hlt⟩
      rw [hnotB] at ht; exact Bool.noConfusion ht
    have hdegC : (density G A C - ε) * cardQ C ≤ cardQ nbC := by
      apply Q.le_of_not_lt
      intro hlt
      have ht : badC a = true := by
        simp only [badC, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hAa, hlt⟩
      rw [hnotC] at ht; exact Bool.noConfusion ht
    have hnbB_size : ε * cardQ B ≤ cardQ nbB :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right hAB_ge (cardQ_nonneg B)) hdegB
    have hnbC_size : ε * cardQ C ≤ cardQ nbC :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right hAC_ge (cardQ_nonneg C)) hdegC
    have hnbB_sub : SubsetOf nbB B := fun b hb => by simp only [nbB, Bool.and_eq_true] at hb; exact hb.1
    have hnbC_sub : SubsetOf nbC C := fun c hc => by simp only [nbC, Bool.and_eq_true] at hc; exact hc.1
    have hd_reg : Q.abs (density G nbB nbC - density G B C) ≤ ε :=
      (isEpsRegular_iff G ε B C).mp hregBC nbB nbC hnbB_sub hnbC_sub hnbB_size hnbC_size
    have hd_lb : density G B C - ε ≤ density G nbB nbC := by
      have h1 := (Q.abs_le.mp hd_reg).1
      -- -ε ≤ d(nbB, nbC) - d(B, C)
      have h2 := Q.add_le_add_right h1 (density G B C)
      rw [Q.sub_add_cancel, Q.add_comm, ← Q.sub_eq_add_neg] at h2
      exact h2
    have hprod_deg : (density G A B - ε) * (density G A C - ε) * cardQ B * cardQ C ≤
        cardQ nbB * cardQ nbC := by
      have hmul := Q.mul_le_mul hdegB hdegC
        (Q.mul_nonneg hAC_nn (cardQ_nonneg C)) (cardQ_nonneg nbB)
      have heq : (density G A B - ε) * cardQ B * ((density G A C - ε) * cardQ C) =
          (density G A B - ε) * (density G A C - ε) * cardQ B * cardQ C := by ac_rfl
      rw [heq] at hmul
      exact hmul
    have hed := Q.mul_le_mul hprod_deg hd_lb hBC_nn (Q.mul_nonneg (cardQ_nonneg nbB) (cardQ_nonneg nbC))
    rw [cardQ_mul_density G nbB nbC] at hed
    have heq : (density G A B - ε) * (density G A C - ε) * cardQ B * cardQ C * (density G B C - ε) =
        (density G A B - ε) * (density G B C - ε) * (density G A C - ε) * cardQ B * cardQ C := by ac_rfl
    rw [heq] at hed
    exact hed
  -- Sum over all good vertices a
  have htri_ge_sum : Q.sumNat (finList n) (fun a =>
      if good a then edges G (fun b => B b && G.adj a b) (fun c => C c && G.adj a c) else 0) ≤
      trianglesIn G A B C := by
    unfold trianglesIn
    apply Q.sumNat_le_sumNat; intro a _
    cases hga : good a
    · exact Nat.zero_le _
    · have hAa : A a = true := by simp only [good, Bool.and_eq_true] at hga; exact hga.1.1
      simp only [hAa, ite_true]
      unfold edges
      apply Q.sumNat_le_sumNat; intro b _
      cases hB : B b <;> cases hAB : G.adj a b
      · simp [hB, hAB]
      · simp [hB, hAB]
      · simp [hB, hAB]
      · simp only [hB, hAB, Bool.and_self, ite_true]
        apply Q.sumNat_le_sumNat; intro c _
        exact Nat.le_refl _
  let perGood : Q := (density G A B - ε) * (density G B C - ε) * (density G A C - ε) * cardQ B * cardQ C
  have hperGood_nn : 0 ≤ perGood :=
    Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hAB_nn hBC_nn) hAC_nn) (cardQ_nonneg B)) (cardQ_nonneg C)
  have hsum_q : cardQ good * perGood ≤ Q.ofNat (trianglesIn G A B C) := by
    have h1 : cardQ good * perGood = Q.sumQ (finList n) (fun a => if good a then perGood else 0) := by
      unfold cardQ card
      rw [Q.ofNat_sumNat, ← Q.sumQ_mul_right]
      apply Q.sumQ_eq_of_eq; intro a _
      cases good a
      · simp [Q.ofNat_zero, Q.zero_mul]
      · simp [Q.ofNat_one, Q.one_mul]
    have h2 : Q.sumQ (finList n) (fun a => if good a then perGood else 0) ≤
        Q.ofNat (Q.sumNat (finList n) (fun a =>
          if good a then edges G (fun b => B b && G.adj a b) (fun c => C c && G.adj a c) else 0)) := by
      rw [Q.ofNat_sumNat]
      apply Q.sumQ_le_sumQ; intro a _
      cases hga : good a
      · exact Q.le_refl 0
      · simp only [ite_true]
        exact hgood_tri a hga
    exact Q.le_trans (h1 ▸ h2) ((Q.ofNat_le _ _).mpr htri_ge_sum)
  have hfinal := Q.le_trans (Q.mul_le_mul_of_nonneg_right hgood_lb hperGood_nn) hsum_q
  have hre : (1 - Q.ofNat 2 * ε) * cardQ A * perGood =
      (1 - Q.ofNat 2 * ε) * (density G A B - ε) * (density G B C - ε) *
      (density G A C - ε) * cardQ A * cardQ B * cardQ C := by
    dsimp only [perGood]; ac_rfl
  rw [← hre]
  exact hfinal

/-! ### THEOREM 2b: Ruzsa–Szemerédi Triangle Removal Lemma -/

/-- Explicit computable threshold `δ(ε) > 0` for the Triangle Removal Lemma. -/
def triangleRemovalDelta (ε : Q) : Q :=
  let eps0 := Q.min ε 1
  let eta := eps0 / Q.ofNat 8
  let m0 := Q.ceilNat (Q.ofNat 8 / eps0)
  let M := szemerediBound eta m0
  let gammaOverM := eta / Q.ofNat M
  let rawDelta :=
    (1 - Q.ofNat 2 * eta) * (eta * eta * eta) *
    (gammaOverM * gammaOverM * gammaOverM) / Q.ofNat 12
  let smallDelta := 1 / Q.ofNat ((2 * m0) * (2 * m0) * (2 * m0) + 1)
  Q.min rawDelta smallDelta

theorem triangleRemovalDelta_pos {ε : Q} (hε : 0 < ε) : 0 < triangleRemovalDelta ε := by
  unfold triangleRemovalDelta
  dsimp only
  have h1pos : (0 : Q) < 1 := Q.ofNat_pos Nat.zero_lt_one
  have heps0 : 0 < Q.min ε 1 := Q.min_pos hε h1pos
  have heps0_le : Q.min ε 1 ≤ 1 := Q.min_le_right ε 1
  have h8 : (0 : Q) < Q.ofNat 8 := Q.ofNat_pos (Nat.succ_pos 7)
  have heta : 0 < Q.min ε 1 / Q.ofNat 8 := Q.div_pos heps0 h8
  have h2eta_lt : Q.ofNat 2 * (Q.min ε 1 / Q.ofNat 8) < 1 := by
    have hle : Q.min ε 1 / Q.ofNat 8 ≤ 1 / Q.ofNat 8 :=
      Q.div_le_div_of_nonneg_right heps0_le (Q.le_of_lt h8)
    have hmul := Q.mul_le_mul_of_nonneg_left hle (Q.ofNat_nonneg 2)
    have h2lt8 : Q.ofNat 2 * (1 / Q.ofNat 8) < 1 := by
      rw [← Q.mul_div_assoc, Q.mul_one, Q.div_lt_iff h8, Q.one_mul]
      exact (Q.ofNat_lt 2 8).mpr (by decide)
    exact Q.lt_of_le_of_lt hmul h2lt8
  have h1m2 : 0 < 1 - Q.ofNat 2 * (Q.min ε 1 / Q.ofNat 8) := Q.sub_pos.mpr h2eta_lt
  have hm0 : 0 < Q.ceilNat (Q.ofNat 8 / Q.min ε 1) := Q.ceilNat_pos _
  have hMpos : 0 < szemerediBound (Q.min ε 1 / Q.ofNat 8) (Q.ceilNat (Q.ofNat 8 / Q.min ε 1)) := by
    unfold szemerediBound
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) hm0) (towerIter_ge _ _)
  have hgm : 0 < Q.min ε 1 / Q.ofNat 8 / Q.ofNat (szemerediBound (Q.min ε 1 / Q.ofNat 8) (Q.ceilNat (Q.ofNat 8 / Q.min ε 1))) :=
    Q.div_pos heta (Q.ofNat_pos hMpos)
  have hraw : 0 < (1 - Q.ofNat 2 * (Q.min ε 1 / Q.ofNat 8)) *
      (Q.min ε 1 / Q.ofNat 8 * (Q.min ε 1 / Q.ofNat 8) * (Q.min ε 1 / Q.ofNat 8)) *
      (Q.min ε 1 / Q.ofNat 8 / Q.ofNat (szemerediBound (Q.min ε 1 / Q.ofNat 8) (Q.ceilNat (Q.ofNat 8 / Q.min ε 1))) *
       (Q.min ε 1 / Q.ofNat 8 / Q.ofNat (szemerediBound (Q.min ε 1 / Q.ofNat 8) (Q.ceilNat (Q.ofNat 8 / Q.min ε 1)))) *
       (Q.min ε 1 / Q.ofNat 8 / Q.ofNat (szemerediBound (Q.min ε 1 / Q.ofNat 8) (Q.ceilNat (Q.ofNat 8 / Q.min ε 1))))) / Q.ofNat 12 :=
    Q.div_pos (Q.mul_pos (Q.mul_pos h1m2 (Q.mul_pos (Q.mul_pos heta heta) heta))
      (Q.mul_pos (Q.mul_pos hgm hgm) hgm)) (Q.ofNat_pos (Nat.succ_pos 11))
  have hsmall : 0 < 1 / Q.ofNat ((2 * Q.ceilNat (Q.ofNat 8 / Q.min ε 1)) *
      (2 * Q.ceilNat (Q.ofNat 8 / Q.min ε 1)) * (2 * Q.ceilNat (Q.ofNat 8 / Q.min ε 1)) + 1) :=
    Q.div_pos h1pos (Q.ofNat_pos (Nat.succ_pos _))
  exact Q.min_pos hraw hsmall

/-- **THEOREM 2b (Ruzsa–Szemerédi Triangle Removal Lemma):**
For every rational `ε > 0`, every `n : Nat`, and every finite graph `G` on `Fin n`:
if `G` has at most `triangleRemovalDelta ε * n^3` unordered triangles, then there exists
a triangle-free subgraph `G'` of `G` differing from `G` in at most `ε * n^2` edges. -/
theorem triangle_removal_lemma {ε : Q} (hε : 0 < ε) {n : Nat} (G : SimpleGraph n)
    (htri : Q.ofNat (unorderedTriangles G) ≤
      triangleRemovalDelta ε * (Q.ofNat n * Q.ofNat n * Q.ofNat n)) :
    ∃ G' : SimpleGraph n,
      IsSubgraph G' G ∧
      IsTriangleFree G' ∧
      Q.ofNat (removedEdges G G') ≤ ε * (Q.ofNat n * Q.ofNat n) := by
  let eps0 := Q.min ε 1
  let eta := eps0 / Q.ofNat 8
  let m0 := Q.ceilNat (Q.ofNat 8 / eps0)
  let M := szemerediBound eta m0
  let gammaOverM := eta / Q.ofNat M
  let rawDelta :=
    (1 - Q.ofNat 2 * eta) * (eta * eta * eta) *
    (gammaOverM * gammaOverM * gammaOverM) / Q.ofNat 12
  let smallDelta := 1 / Q.ofNat ((2 * m0) * (2 * m0) * (2 * m0) + 1)
  have hdelta_eq : triangleRemovalDelta ε = Q.min rawDelta smallDelta := rfl
  have h1pos : (0 : Q) < 1 := Q.ofNat_pos Nat.zero_lt_one
  have heps0 : 0 < eps0 := Q.min_pos hε h1pos
  have heps0_le_ε : eps0 ≤ ε := Q.min_le_left ε 1
  have heps0_le_1 : eps0 ≤ 1 := Q.min_le_right ε 1
  have h8 : (0 : Q) < Q.ofNat 8 := Q.ofNat_pos (Nat.succ_pos 7)
  have heta : 0 < eta := Q.div_pos heps0 h8
  have hm0 : 0 < m0 := Q.ceilNat_pos _
  -- Case 1: n < 2 * m0 → graph is already triangle-free
  by_cases hn_small : n < 2 * m0
  · refine ⟨G, fun _ _ h => h, ?_, ?_⟩
    · apply isTriangleFree_of_unorderedTriangles_zero
      have hle_small : triangleRemovalDelta ε ≤ smallDelta := by
        rw [hdelta_eq]; exact Q.min_le_right rawDelta smallDelta
      have hn3_nn : 0 ≤ Q.ofNat n * Q.ofNat n * Q.ofNat n :=
        Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg n) (Q.ofNat_nonneg n)) (Q.ofNat_nonneg n)
      have htri_small : Q.ofNat (unorderedTriangles G) ≤
          smallDelta * (Q.ofNat n * Q.ofNat n * Q.ofNat n) :=
        Q.le_trans htri (Q.mul_le_mul_of_nonneg_right hle_small hn3_nn)
      have hn3_lt : n * n * n < (2 * m0) * (2 * m0) * (2 * m0) + 1 := by
        have h1 : n * n ≤ (2 * m0) * (2 * m0) := Nat.mul_le_mul (Nat.le_of_lt hn_small) (Nat.le_of_lt hn_small)
        have h2 : n * n * n ≤ (2 * m0) * (2 * m0) * (2 * m0) := Nat.mul_le_mul h1 (Nat.le_of_lt hn_small)
        exact Nat.lt_succ_of_le h2
      have hlt1 : smallDelta * (Q.ofNat n * Q.ofNat n * Q.ofNat n) < 1 := by
        dsimp only [smallDelta]
        rw [Q.div_mul_eq_mul_div, Q.one_mul, Q.div_lt_iff (Q.ofNat_pos (Nat.succ_pos _)), Q.one_mul]
        rw [← Q.ofNat_mul, ← Q.ofNat_mul]
        exact (Q.ofNat_lt _ _).mpr hn3_lt
      have ht_lt1 : unorderedTriangles G < 1 :=
        (Q.ofNat_lt _ _).mp (Q.lt_of_le_of_lt htri_small hlt1)
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht_lt1)
    · rw [removedEdges_self, Q.ofNat_zero]
      exact Q.mul_nonneg (Q.le_of_lt hε) (Q.mul_nonneg (Q.ofNat_nonneg n) (Q.ofNat_nonneg n))
  -- Case 2: 2 * m0 ≤ n → apply Balanced Szemerédi Regularity Lemma
  have hn_ge : 2 * m0 ≤ n := Nat.le_of_not_lt hn_small
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) hm0) hn_ge
  rcases szemeredi_regularity_balanced G heta m0 hm0 hn_ge with
    ⟨k, c, hk_lb, hk_ub, hdiag, hirreg⟩
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) hm0) hk_lb
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le hk_pos hk_ub
  -- Define cleaned subgraph G'
  let isSmall : Fin k → Bool := fun i => decide (cardQ (partSet c i) < eta * Q.ofNat n / Q.ofNat k)
  let keepAdj : Fin n → Fin n → Bool := fun u v =>
    G.adj u v &&
    !decide (c u = c v) &&
    !isSmall (c u) &&
    !isSmall (c v) &&
    isEpsRegularBool G eta (partSet c (c u)) (partSet c (c v)) &&
    decide (Q.ofNat 2 * eta ≤ density G (partSet c (c u)) (partSet c (c v)))
  have hreg_symm_bool : ∀ X Y : Fin n → Bool,
      isEpsRegularBool G eta X Y = isEpsRegularBool G eta Y X := by
    intro X Y
    apply Bool.eq_iff_iff.mpr
    rw [isEpsRegularBool_iff, isEpsRegularBool_iff]
    exact isEpsRegular_symm G eta X Y
  let G' : SimpleGraph n := {
    adj := keepAdj
    symm := by
      intro u v
      dsimp only [keepAdj]
      rw [G.symm u v, hreg_symm_bool (partSet c (c u)) (partSet c (c v)),
          density_symm G (partSet c (c u)) (partSet c (c v))]
      have heq_symm : decide (c u = c v) = decide (c v = c u) := by
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact eq_comm
      rw [heq_symm]
      cases G.adj v u <;> cases decide (c v = c u) <;> cases isSmall (c u) <;> cases isSmall (c v) <;>
        cases isEpsRegularBool G eta (partSet c (c v)) (partSet c (c u)) <;>
        cases decide (Q.ofNat 2 * eta ≤ density G (partSet c (c v)) (partSet c (c u))) <;> rfl
    loopless := by
      intro u
      dsimp only [keepAdj]
      rw [G.loopless u]
      rfl
  }
  refine ⟨G', ?_, ?_, ?_⟩
  · -- Subgraph property
    intro u v huv
    dsimp only [G', keepAdj] at huv
    simp only [Bool.and_eq_true] at huv
    exact huv.1.1.1.1.1
  · -- Triangle-freeness of G' via Triangle Counting Lemma
    intro a b d ⟨hab, hbd, had⟩
    dsimp only [G', keepAdj] at hab hbd had
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, isEpsRegularBool_iff] at hab hbd had
    let i := c a
    let j := c b
    let l := c d
    have hreg_ij : IsEpsRegular G eta (partSet c i) (partSet c j) := hab.1.2
    have hreg_jl : IsEpsRegular G eta (partSet c j) (partSet c l) := hbd.1.2
    have hreg_il : IsEpsRegular G eta (partSet c i) (partSet c l) := had.1.2
    have hd_ij : Q.ofNat 2 * eta ≤ density G (partSet c i) (partSet c j) := hab.2
    have hd_jl : Q.ofNat 2 * eta ≤ density G (partSet c j) (partSet c l) := hbd.2
    have hd_il : Q.ofNat 2 * eta ≤ density G (partSet c i) (partSet c l) := had.2
    have htc := triangle_counting_lemma G heta (partSet c i) (partSet c j) (partSet c l)
      hreg_ij hreg_jl hreg_il hd_ij hd_jl hd_il
    -- Non-smallness gives |V_i|, |V_j|, |V_l| ≥ (eta / M) * n
    have hnotSmall : ∀ r : Fin k, isSmall r = false → gammaOverM * Q.ofNat n ≤ cardQ (partSet c r) := by
      intro r hr
      have hge_k : eta * Q.ofNat n / Q.ofNat k ≤ cardQ (partSet c r) := by
        apply Q.le_of_not_lt
        intro hlt
        have ht : isSmall r = true := by dsimp only [isSmall]; simp [hlt]
        rw [hr] at ht; exact Bool.noConfusion ht
      have hk_le_M : Q.ofNat k ≤ Q.ofNat M := (Q.ofNat_le k M).mpr hk_ub
      have hinv : Q.inv (Q.ofNat M) ≤ Q.inv (Q.ofNat k) := by
        have h1 : Q.inv (Q.ofNat M) * Q.ofNat k ≤ Q.inv (Q.ofNat M) * Q.ofNat M :=
          Q.mul_le_mul_of_nonneg_left hk_le_M (Q.le_of_lt (Q.inv_pos (Q.ofNat_pos hM_pos)))
        rw [Q.inv_mul_cancel (Q.ofNat_ne_zero hM_pos)] at h1
        have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt (Q.inv_pos (Q.ofNat_pos hk_pos)))
        rw [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (Q.ofNat_ne_zero hk_pos), Q.mul_one] at h2
        exact h2
      have hgm_le : gammaOverM * Q.ofNat n ≤ eta * Q.ofNat n / Q.ofNat k := by
        dsimp only [gammaOverM]
        rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv]
        have hre1 : eta * Q.inv (Q.ofNat M) * Q.ofNat n = (eta * Q.ofNat n) * Q.inv (Q.ofNat M) := by ac_rfl
        rw [hre1]
        exact Q.mul_le_mul_of_nonneg_left hinv (Q.mul_nonneg (Q.le_of_lt heta) (Q.ofNat_nonneg n))
      exact Q.le_trans hgm_le hge_k
    have hVi : gammaOverM * Q.ofNat n ≤ cardQ (partSet c i) := hnotSmall i hab.1.1.1.2
    have hVj : gammaOverM * Q.ofNat n ≤ cardQ (partSet c j) := hnotSmall j hab.1.1.2
    have hVl : gammaOverM * Q.ofNat n ≤ cardQ (partSet c l) := hnotSmall l hbd.1.1.2
    have h2eta_eq : Q.ofNat 2 * eta = eta + eta := by
      have h2 : Q.ofNat 2 = (1 : Q) + 1 := by rw [← Q.ofNat_one, ← Q.ofNat_add]
      rw [h2, Q.right_distrib, Q.one_mul]
    have h1m2_pos : 0 < 1 - Q.ofNat 2 * eta := by
      have hle : eta ≤ 1 / Q.ofNat 8 := Q.div_le_div_of_nonneg_right heps0_le_1 (Q.le_of_lt h8)
      have hmul := Q.mul_le_mul_of_nonneg_left hle (Q.ofNat_nonneg 2)
      have h2lt8 : Q.ofNat 2 * (1 / Q.ofNat 8) < 1 := by
        rw [← Q.mul_div_assoc, Q.mul_one, Q.div_lt_iff h8, Q.one_mul]
        exact (Q.ofNat_lt 2 8).mpr (by decide)
      exact Q.sub_pos.mpr (Q.lt_of_le_of_lt hmul h2lt8)
    have hAB_ge : eta ≤ density G (partSet c i) (partSet c j) - eta :=
      Q.le_sub_iff_add_le.mpr (h2eta_eq ▸ hd_ij)
    have hBC_ge : eta ≤ density G (partSet c j) (partSet c l) - eta :=
      Q.le_sub_iff_add_le.mpr (h2eta_eq ▸ hd_jl)
    have hAC_ge : eta ≤ density G (partSet c i) (partSet c l) - eta :=
      Q.le_sub_iff_add_le.mpr (h2eta_eq ▸ hd_il)
    have hgm_pos : 0 < gammaOverM := Q.div_pos heta (Q.ofNat_pos hM_pos)
    have hgn_nn : 0 ≤ gammaOverM * Q.ofNat n := Q.mul_nonneg (Q.le_of_lt hgm_pos) (Q.ofNat_nonneg n)
    have hlb_chain : (1 - Q.ofNat 2 * eta) * eta * eta * eta *
        (gammaOverM * Q.ofNat n) * (gammaOverM * Q.ofNat n) * (gammaOverM * Q.ofNat n) ≤
        Q.ofNat (orderedTriangles G) := by
      have h1 : (1 - Q.ofNat 2 * eta) * eta ≤ (1 - Q.ofNat 2 * eta) * (density G (partSet c i) (partSet c j) - eta) :=
        Q.mul_le_mul_of_nonneg_left hAB_ge (Q.le_of_lt h1m2_pos)
      have h2 := Q.mul_le_mul h1 hBC_ge (Q.le_of_lt heta)
        (Q.mul_nonneg (Q.le_of_lt h1m2_pos) (Q.le_trans (Q.le_of_lt heta) hAB_ge))
      have h3 := Q.mul_le_mul h2 hAC_ge (Q.le_of_lt heta)
        (Q.mul_nonneg (Q.mul_nonneg (Q.le_of_lt h1m2_pos) (Q.le_trans (Q.le_of_lt heta) hAB_ge))
          (Q.le_trans (Q.le_of_lt heta) hBC_ge))
      have h4 := Q.mul_le_mul h3 hVi hgn_nn
        (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.le_of_lt h1m2_pos) (Q.le_trans (Q.le_of_lt heta) hAB_ge))
          (Q.le_trans (Q.le_of_lt heta) hBC_ge)) (Q.le_trans (Q.le_of_lt heta) hAC_ge))
      have h5 := Q.mul_le_mul h4 hVj hgn_nn
        (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.le_of_lt h1m2_pos) (Q.le_trans (Q.le_of_lt heta) hAB_ge))
          (Q.le_trans (Q.le_of_lt heta) hBC_ge)) (Q.le_trans (Q.le_of_lt heta) hAC_ge)) (cardQ_nonneg _))
      have h6 := Q.mul_le_mul h5 hVl hgn_nn
        (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.le_of_lt h1m2_pos) (Q.le_trans (Q.le_of_lt heta) hAB_ge))
          (Q.le_trans (Q.le_of_lt heta) hBC_ge)) (Q.le_trans (Q.le_of_lt heta) hAC_ge)) (cardQ_nonneg _)) (cardQ_nonneg _))
      exact Q.le_trans (Q.le_trans h6 htc) ((Q.ofNat_le _ _).mpr (trianglesIn_le_orderedTriangles G _ _ _))
    have h12raw : Q.ofNat 12 * (rawDelta * (Q.ofNat n * Q.ofNat n * Q.ofNat n)) =
        (1 - Q.ofNat 2 * eta) * eta * eta * eta *
        (gammaOverM * Q.ofNat n) * (gammaOverM * Q.ofNat n) * (gammaOverM * Q.ofNat n) := by
      dsimp only [rawDelta]
      rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat 12), Q.div_mul_cancel _ (Q.ofNat_ne_zero (Nat.succ_pos 11))]
      ac_rfl
    have hord_ub : Q.ofNat (orderedTriangles G) ≤ Q.ofNat 6 * (rawDelta * (Q.ofNat n * Q.ofNat n * Q.ofNat n)) := by
      rw [orderedTriangles_eq_six_mul_unordered, Q.ofNat_mul]
      have hle_raw : triangleRemovalDelta ε ≤ rawDelta := by
        rw [hdelta_eq]; exact Q.min_le_left rawDelta smallDelta
      have hn3_nn : 0 ≤ Q.ofNat n * Q.ofNat n * Q.ofNat n :=
        Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg n) (Q.ofNat_nonneg n)) (Q.ofNat_nonneg n)
      exact Q.mul_le_mul_of_nonneg_left (Q.le_trans htri (Q.mul_le_mul_of_nonneg_right hle_raw hn3_nn)) (Q.ofNat_nonneg 6)
    have hraw_n3_pos : 0 < rawDelta * (Q.ofNat n * Q.ofNat n * Q.ofNat n) := by
      have hraw_pos : 0 < rawDelta :=
        Q.div_pos (Q.mul_pos (Q.mul_pos h1m2_pos (Q.mul_pos (Q.mul_pos heta heta) heta))
          (Q.mul_pos (Q.mul_pos hgm_pos hgm_pos) hgm_pos)) (Q.ofNat_pos (Nat.succ_pos 11))
      exact Q.mul_pos hraw_pos (Q.mul_pos (Q.mul_pos (Q.ofNat_pos hn_pos) (Q.ofNat_pos hn_pos)) (Q.ofNat_pos hn_pos))
    have h12_le_6 : Q.ofNat 12 * (rawDelta * (Q.ofNat n * Q.ofNat n * Q.ofNat n)) ≤
        Q.ofNat 6 * (rawDelta * (Q.ofNat n * Q.ofNat n * Q.ofNat n)) :=
      Q.le_trans (h12raw ▸ hlb_chain) hord_ub
    have h6_lt_12 : Q.ofNat 6 * (rawDelta * (Q.ofNat n * Q.ofNat n * Q.ofNat n)) <
        Q.ofNat 12 * (rawDelta * (Q.ofNat n * Q.ofNat n * Q.ofNat n)) :=
      Q.mul_lt_mul_of_pos_right ((Q.ofNat_lt 6 12).mpr (by decide)) hraw_n3_pos
    exact Q.not_lt_of_le h12_le_6 h6_lt_12
  · -- Edge removal budget: removedEdges G G' ≤ 6 * eta * n^2 ≤ ε * n^2
    -- Upper bound each deleted ordered edge by sum of the 5 failure indicators
    have hdel_le : removedOrderedEdges G G' ≤
        diagSqWeight c +
        (Q.sumNat (finList k) (fun i => if isSmall i then card (partSet c i) else 0)) * n +
        (Q.sumNat (finList k) (fun j => if isSmall j then card (partSet c j) else 0)) * n +
        irregularWeight G eta c +
        Q.sumNat (finList k) (fun i => Q.sumNat (finList k) (fun j =>
          if Q.ofNat 2 * eta ≤ density G (partSet c i) (partSet c j) then 0
          else edges G (partSet c i) (partSet c j))) := by
      -- First rewrite removedOrderedEdges via fiber sum over (i, j) : Fin k × Fin k
      have hfib : removedOrderedEdges G G' =
          Q.sumNat (finList k) (fun i => Q.sumNat (finList k) (fun j =>
            Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
              if c u = i ∧ c v = j ∧ G.adj u v = true ∧ G'.adj u v = false then 1 else 0)))) := by
        unfold removedOrderedEdges
        rw [← sumNat_fiber c]
        apply Q.sumNat_eq_of_eq; intro i _
        -- Swap inner sumNat_fiber
        have h1 : Q.sumNat (finList n) (fun u =>
            if c u = i then Q.sumNat (finList n) (fun v => if G.adj u v = true ∧ G'.adj u v = false then 1 else 0) else 0) =
            Q.sumNat (finList k) (fun j =>
              Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
                if c u = i ∧ c v = j ∧ G.adj u v = true ∧ G'.adj u v = false then 1 else 0))) := by
          have h2 : ∀ u : Fin n,
              (if c u = i then Q.sumNat (finList n) (fun v => if G.adj u v = true ∧ G'.adj u v = false then 1 else 0) else 0) =
              Q.sumNat (finList k) (fun j => Q.sumNat (finList n) (fun v =>
                if c u = i ∧ c v = j ∧ G.adj u v = true ∧ G'.adj u v = false then 1 else 0)) := by
            intro u
            by_cases hu : c u = i
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
              rw [← sumNat_fiber c]
              apply Q.sumNat_eq_of_eq; intro j _
              apply Q.sumNat_eq_of_eq; intro v _
              by_cases hv : c v = j <;> by_cases hg : G.adj u v = true ∧ G'.adj u v = false <;> simp [hu, hv, hg]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
              symm
              apply sumNat_eq_zero_of_all_zero; intro j _
              apply sumNat_eq_zero_of_all_zero; intro v _
              have hno : ¬ (c u = i ∧ c v = j ∧ G.adj u v = true ∧ G'.adj u v = false) := fun ⟨h, _⟩ => hu h
              simp [hno]
          rw [Q.sumNat_eq_of_eq _ _ _ (fun u _ => h2 u), Q.sumNat_swap]
        exact h1
      -- Bound each (i, j) block
      have hblock : ∀ i j : Fin k,
          Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
            if c u = i ∧ c v = j ∧ G.adj u v = true ∧ G'.adj u v = false then 1 else 0)) ≤
          (if i = j then card (partSet c i) * card (partSet c j) else 0) +
          (if isSmall i then card (partSet c i) * card (partSet c j) else 0) +
          (if isSmall j then card (partSet c i) * card (partSet c j) else 0) +
          (if isEpsRegularBool G eta (partSet c i) (partSet c j) then 0 else card (partSet c i) * card (partSet c j)) +
          (if Q.ofNat 2 * eta ≤ density G (partSet c i) (partSet c j) then 0 else edges G (partSet c i) (partSet c j)) := by
        intro i j
        have hle_edges : Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
            if c u = i ∧ c v = j ∧ G.adj u v = true ∧ G'.adj u v = false then 1 else 0)) ≤
            edges G (partSet c i) (partSet c j) := by
          rw [edges_eq_double_sum]
          apply Q.sumNat_le_sumNat; intro u _
          apply Q.sumNat_le_sumNat; intro v _
          unfold partSet
          by_cases h1 : c u = i <;> by_cases h2 : c v = j <;> cases h3 : G.adj u v <;> cases h4 : G'.adj u v <;> simp [h1, h2]
        have hle_prod : Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
            if c u = i ∧ c v = j ∧ G.adj u v = true ∧ G'.adj u v = false then 1 else 0)) ≤
            card (partSet c i) * card (partSet c j) :=
          Nat.le_trans hle_edges (edges_le_mul G _ _)
        by_cases hij : i = j
        · subst hij
          simp only [ite_true]
          exact Nat.le_trans hle_prod (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
        by_cases hsi : isSmall i = true
        · simp only [hsi, ite_true]
          exact Nat.le_trans hle_prod (Nat.le_trans (Nat.le_add_left _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
        by_cases hsj : isSmall j = true
        · simp only [hsj, ite_true]
          exact Nat.le_trans hle_prod (Nat.le_trans (Nat.le_add_left _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        cases hreg : isEpsRegularBool G eta (partSet c i) (partSet c j)
        · simp only [Bool.false_eq_true, ite_false]
          exact Nat.le_trans hle_prod (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
        by_cases hd : Q.ofNat 2 * eta ≤ density G (partSet c i) (partSet c j)
        · -- All 5 keep conditions hold, so 0 edges deleted in this block!
          have h0 : Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
              if c u = i ∧ c v = j ∧ G.adj u v = true ∧ G'.adj u v = false then 1 else 0)) = 0 := by
            apply sumNat_eq_zero_of_all_zero; intro u _
            apply sumNat_eq_zero_of_all_zero; intro v _
            have hno : ¬ (c u = i ∧ c v = j ∧ G.adj u v = true ∧ G'.adj u v = false) := by
              rintro ⟨hu, hv, hg, hg'⟩
              have hsi' : isSmall i = false := Bool.eq_false_iff.mpr hsi
              have hsj' : isSmall j = false := Bool.eq_false_iff.mpr hsj
              have hkeep : G'.adj u v = true := by
                dsimp only [G', keepAdj]
                rw [hu, hv, hg, hsi', hsj', hreg]
                simp [hij, hd]
              rw [hkeep] at hg'
              exact Bool.noConfusion hg'
            simp [hno]
          rw [h0]
          exact Nat.zero_le _
        · simp only [hd, ite_false]
          exact Nat.le_trans hle_edges (Nat.le_add_left _ _)
      rw [hfib]
      have htot := Q.sumNat_le_sumNat (finList k) _ _ (fun i _ => Q.sumNat_le_sumNat (finList k) _ _ (fun j _ => hblock i j))
      simp only [Q.sumNat_add] at htot
      -- Simplify each of the 5 sums
      have hsum1 : Q.sumNat (finList k) (fun i => Q.sumNat (finList k) (fun j =>
          if i = j then card (partSet c i) * card (partSet c j) else 0)) = diagSqWeight c := by
        unfold diagSqWeight
        apply Q.sumNat_eq_of_eq; intro i _
        have h1 : Q.sumNat (finList k) (fun j => if i = j then card (partSet c i) * card (partSet c j) else 0) =
            Q.sumNat (finList k) (fun j => if j = i then card (partSet c i) * card (partSet c i) else 0) := by
          apply Q.sumNat_eq_of_eq; intro j _
          by_cases hj : j = i
          · subst hj; simp
          · have hne : i ≠ j := fun h => hj h.symm; simp [hj, hne]
        rw [h1, sumNat_fin_single]
      have hsum2 : Q.sumNat (finList k) (fun i => Q.sumNat (finList k) (fun j =>
          if isSmall i then card (partSet c i) * card (partSet c j) else 0)) =
          (Q.sumNat (finList k) (fun i => if isSmall i then card (partSet c i) else 0)) * n := by
        rw [← Q.sumNat_mul_right]
        apply Q.sumNat_eq_of_eq; intro i _
        cases isSmall i
        · simp only [Bool.false_eq_true, ite_false, Nat.zero_mul]
          exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
        · simp only [ite_true]
          rw [Q.sumNat_mul_left, sum_partSet_card]
      have hsum3 : Q.sumNat (finList k) (fun i => Q.sumNat (finList k) (fun j =>
          if isSmall j then card (partSet c i) * card (partSet c j) else 0)) =
          (Q.sumNat (finList k) (fun j => if isSmall j then card (partSet c j) else 0)) * n := by
        rw [Q.sumNat_swap, ← Q.sumNat_mul_right]
        apply Q.sumNat_eq_of_eq; intro j _
        cases isSmall j
        · simp only [Bool.false_eq_true, ite_false, Nat.zero_mul]
          exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
        · simp only [ite_true]
          rw [Q.sumNat_mul_right, sum_partSet_card, Nat.mul_comm]
      rw [hsum1, hsum2, hsum3] at htot
      exact htot
    -- Bound each of the 5 terms over Q
    have ht1 : Q.ofNat (diagSqWeight c) ≤ eta * (Q.ofNat n * Q.ofNat n) := by
      have hm0_inv : 1 / Q.ofNat m0 ≤ eta := by
        have hlt : Q.ofNat 8 / eps0 < Q.ofNat m0 := Q.lt_ceilNat _
        have h1 : Q.ofNat 8 < Q.ofNat m0 * eps0 := (Q.div_lt_iff heps0).mp hlt
        have h2 : Q.ofNat 8 / Q.ofNat 8 < Q.ofNat m0 * eps0 / Q.ofNat 8 :=
          Q.div_lt_iff h8 |>.mpr (by rw [Q.div_mul_cancel _ (Q.ne_of_gt h8)]; exact h1)
        rw [Q.div_self (Q.ne_of_gt h8), Q.mul_div_assoc] at h2
        rw [Q.div_le_iff (Q.ofNat_pos hm0)]
        have h3 : (1 : Q) ≤ eta * Q.ofNat m0 := by
          rw [Q.mul_comm]; exact Q.le_of_lt h2
        exact h3
      have hmul := Q.mul_le_mul_of_nonneg_left hm0_inv (Q.mul_nonneg (Q.ofNat_nonneg n) (Q.ofNat_nonneg n))
      rw [← Q.mul_div_assoc, Q.mul_one, Q.mul_comm (Q.ofNat n * Q.ofNat n) eta] at hmul
      exact Q.le_trans hdiag hmul
    have hsmall_sum : Q.ofNat (Q.sumNat (finList k) (fun i => if isSmall i then card (partSet c i) else 0)) ≤
        eta * Q.ofNat n := by
      rw [Q.ofNat_sumNat]
      have h1 : Q.sumQ (finList k) (fun i => Q.ofNat (if isSmall i then card (partSet c i) else 0)) ≤
          Q.sumQ (finList k) (fun _ => eta * Q.ofNat n / Q.ofNat k) := by
        apply Q.sumQ_le_sumQ; intro i _
        cases hsi : isSmall i
        · simp only [Bool.false_eq_true, ite_false, Q.ofNat_zero]
          exact Q.div_nonneg (Q.mul_nonneg (Q.le_of_lt heta) (Q.ofNat_nonneg n)) (Q.ofNat_nonneg k)
        · simp only [ite_true]
          dsimp only [isSmall] at hsi
          simp only [decide_eq_true_eq] at hsi
          exact Q.le_of_lt hsi
      rw [Q.sumQ_const, length_finList, Q.mul_comm, Q.div_mul_cancel _ (Q.ofNat_ne_zero hk_pos)] at h1
      exact h1
    have ht2 : Q.ofNat ((Q.sumNat (finList k) (fun i => if isSmall i then card (partSet c i) else 0)) * n) ≤
        eta * (Q.ofNat n * Q.ofNat n) := by
      rw [Q.ofNat_mul]
      have := Q.mul_le_mul_of_nonneg_right hsmall_sum (Q.ofNat_nonneg n)
      rw [Q.mul_assoc] at this
      exact this
    have ht5 : Q.ofNat (Q.sumNat (finList k) (fun i => Q.sumNat (finList k) (fun j =>
        if Q.ofNat 2 * eta ≤ density G (partSet c i) (partSet c j) then 0
        else edges G (partSet c i) (partSet c j)))) ≤
        Q.ofNat 2 * eta * (Q.ofNat n * Q.ofNat n) := by
      rw [Q.ofNat_sumNat]
      have h1 : Q.sumQ (finList k) (fun i => Q.ofNat (Q.sumNat (finList k) (fun j =>
          if Q.ofNat 2 * eta ≤ density G (partSet c i) (partSet c j) then 0
          else edges G (partSet c i) (partSet c j)))) ≤
          Q.sumQ (finList k) (fun i => Q.sumQ (finList k) (fun j =>
            Q.ofNat 2 * eta * (cardQ (partSet c i) * cardQ (partSet c j)))) := by
        apply Q.sumQ_le_sumQ; intro i _
        rw [Q.ofNat_sumNat]
        apply Q.sumQ_le_sumQ; intro j _
        by_cases hd : Q.ofNat 2 * eta ≤ density G (partSet c i) (partSet c j)
        · simp only [hd, ite_true, Q.ofNat_zero]
          exact Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 2) (Q.le_of_lt heta))
            (Q.mul_nonneg (cardQ_nonneg _) (cardQ_nonneg _))
        · simp only [hd, ite_false]
          have hdlt : density G (partSet c i) (partSet c j) < Q.ofNat 2 * eta := Q.lt_of_not_le hd
          show edgesQ G (partSet c i) (partSet c j) ≤ _
          rw [← cardQ_mul_density, Q.mul_comm (Q.ofNat 2 * eta)]
          exact Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hdlt)
            (Q.mul_nonneg (cardQ_nonneg (partSet c i)) (cardQ_nonneg (partSet c j)))
      have h2 : Q.sumQ (finList k) (fun i => Q.sumQ (finList k) (fun j =>
          Q.ofNat 2 * eta * (cardQ (partSet c i) * cardQ (partSet c j)))) =
          Q.ofNat 2 * eta * (Q.ofNat n * Q.ofNat n) := by
        have hinner : ∀ i : Fin k,
            Q.sumQ (finList k) (fun j => Q.ofNat 2 * eta * (cardQ (partSet c i) * cardQ (partSet c j))) =
            Q.ofNat 2 * eta * (cardQ (partSet c i) * Q.ofNat n) := by
          intro i
          rw [Q.sumQ_mul_left, Q.sumQ_mul_left, sumQ_partSet_cardQ]
        rw [Q.sumQ_eq_of_eq _ _ _ (fun i _ => hinner i), Q.sumQ_mul_left, Q.sumQ_mul_right, sumQ_partSet_cardQ]
      rw [h2] at h1
      exact h1
    -- Combine all 5 bounds: 1 + 1 + 1 + 1 + 2 = 6 * eta ≤ 8 * eta = eps0 ≤ ε
    have hrem_q : Q.ofNat (removedEdges G G') ≤
        eta * (Q.ofNat n * Q.ofNat n) +
        eta * (Q.ofNat n * Q.ofNat n) +
        eta * (Q.ofNat n * Q.ofNat n) +
        eta * (Q.ofNat n * Q.ofNat n) +
        Q.ofNat 2 * eta * (Q.ofNat n * Q.ofNat n) := by
      have hle1 : Q.ofNat (removedEdges G G') ≤ Q.ofNat (removedOrderedEdges G G') :=
        (Q.ofNat_le _ _).mpr (removedEdges_le_ordered G G')
      have hle2 := (Q.ofNat_le _ _).mpr hdel_le
      rw [Q.ofNat_add, Q.ofNat_add, Q.ofNat_add, Q.ofNat_add] at hle2
      exact Q.le_trans hle1 (Q.le_trans hle2
        (Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.add_le_add ht1 ht2) ht2) hirreg) ht5))
    have h6_eq : eta * (Q.ofNat n * Q.ofNat n) +
        eta * (Q.ofNat n * Q.ofNat n) +
        eta * (Q.ofNat n * Q.ofNat n) +
        eta * (Q.ofNat n * Q.ofNat n) +
        Q.ofNat 2 * eta * (Q.ofNat n * Q.ofNat n) =
        Q.ofNat 6 * eta * (Q.ofNat n * Q.ofNat n) := by
      have h6 : Q.ofNat 6 = (1 : Q) + 1 + 1 + 1 + Q.ofNat 2 := by
        rw [← Q.ofNat_one, ← Q.ofNat_add, ← Q.ofNat_add, ← Q.ofNat_add, ← Q.ofNat_add]
      rw [h6, Q.right_distrib, Q.right_distrib, Q.right_distrib, Q.right_distrib,
          Q.right_distrib, Q.right_distrib, Q.right_distrib, Q.right_distrib]
      simp only [Q.one_mul]
    have h6_le_eps : Q.ofNat 6 * eta ≤ ε := by
      have h6le8 : Q.ofNat 6 * eta ≤ Q.ofNat 8 * eta :=
        Q.mul_le_mul_of_nonneg_right ((Q.ofNat_le 6 8).mpr (by decide)) (Q.le_of_lt heta)
      have h8eta : Q.ofNat 8 * eta = eps0 := by
        dsimp only [eta]; rw [Q.mul_comm, Q.div_mul_cancel _ (Q.ne_of_gt h8)]
      rw [h8eta] at h6le8
      exact Q.le_trans h6le8 heps0_le_ε
    rw [h6_eq] at hrem_q
    exact Q.le_trans hrem_q (Q.mul_le_mul_of_nonneg_right h6_le_eps
      (Q.mul_nonneg (Q.ofNat_nonneg n) (Q.ofNat_nonneg n)))

end Regularity
