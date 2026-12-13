/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ConvexGeom/Helly.lean
  Universal Helly's Theorem for ALL dimensions d : Nat over Q^d.
  Constructive induction on family size m using finite choice (`Q.fin_choice`),
  Universal Radon's Theorem (`radon_theorem_ge`), and support-aware convexity.
  Init-only Lean 4.34.1: zero Mathlib, zero Real, zero Classical.choice, zero sorry.
-/
import ConvexGeom.Radon

namespace ConvexGeom

/-- **THEOREM 3 — Universal Helly's Theorem (all `d : Nat`, all `m ≥ d + 1`)**:
    Given `m ≥ d + 1` `Q`-convex subsets `C_0, ..., C_{m-1} ⊆ Q^d` such that every
    `(d + 1)`-subfamily has a nonempty intersection in `Q^d`, the entire family
    has a nonempty intersection `∃ x ∈ Q^d, ∀ i, C i x`. -/
theorem helly_theorem_all_d (d : Nat) :
    ∀ (m : Nat), d + 1 ≤ m →
      ∀ (C : Fin m → Vec d → Prop),
        (∀ i : Fin m, IsConvex (C i)) →
        (∀ sub : Fin (d + 1) → Fin m, ∃ x : Vec d, ∀ k : Fin (d + 1), C (sub k) x) →
        ∃ x : Vec d, ∀ i : Fin m, C i x := by
  intro m
  induction m with
  | zero =>
    intro hm
    exact False.elim (Nat.not_lt_zero _ hm)
  | succ m ih =>
    intro hm C hconv hsub
    by_cases hbase : m + 1 = d + 1
    · -- Base case: m + 1 = d + 1, apply hsub to the identity bijection
      let castId : Fin (d + 1) → Fin (m + 1) := fun k => ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hbase.symm⟩
      rcases hsub castId with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      intro i
      have hki := hx ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hbase⟩
      have heq : castId ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hbase⟩ = i := Fin.ext rfl
      rwa [heq] at hki
    · -- Inductive step: d + 2 ≤ m + 1, so d + 1 ≤ m
      have hm_ge : d + 1 ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm (fun h => hbase h.symm))
      have hradon_ge : d + 2 ≤ m + 1 := Nat.succ_le_succ hm_ge
      -- For each j : Fin (m + 1), omit C j and apply IH to the remaining m sets
      have hex_each : ∀ j : Fin (m + 1), ∃ x : Vec d, ∀ i : Fin (m + 1), i ≠ j → C i x := by
        intro j
        let Cj : Fin m → Vec d → Prop := fun r => C (Q.finSkip j r)
        have hconv_j : ∀ r : Fin m, IsConvex (Cj r) := fun r => hconv (Q.finSkip j r)
        have hsub_j : ∀ sub : Fin (d + 1) → Fin m, ∃ x : Vec d, ∀ k : Fin (d + 1), Cj (sub k) x := by
          intro sub
          exact hsub (fun k => Q.finSkip j (sub k))
        rcases ih hm_ge Cj hconv_j hsub_j with ⟨xj, hxj⟩
        refine ⟨xj, ?_⟩
        intro i hij
        have hmem := hxj (Q.finUnskip j i hij)
        change C (Q.finSkip j (Q.finUnskip j i hij)) xj at hmem
        rwa [Q.finSkip_finUnskip j i hij] at hmem
      -- Assemble pts : Fin (m + 1) → Vec d using constructive finite choice (0 Classical.choice!)
      rcases Q.fin_choice hex_each with ⟨pts, hpts⟩
      -- Apply Radon's Theorem to the m + 1 ≥ d + 2 points `pts`
      rcases radon_theorem_ge d (m + 1) hradon_ge pts with
        ⟨side, xStar, wPos, wNeg, _, _, hwPos, hsuppPos, hxPos, hwNeg, hsuppNeg, hxNeg⟩
      refine ⟨xStar, ?_⟩
      intro i
      cases hsi : side i
      · -- side i = false: every j in support(wPos) has side j = true ≠ false = side i, so j ≠ i
        rw [← hxPos]
        refine isConvex_closed_under_convComb_support (hconv i) pts wPos hwPos ?_
        intro j hwj
        have hsj : side j = true := by
          cases h : side j
          · exact False.elim (hwj (hsuppPos j h))
          · rfl
        have hij : i ≠ j := by
          intro heq
          subst heq
          rw [hsi] at hsj
          exact Bool.noConfusion hsj
        exact hpts j i hij
      · -- side i = true: every j in support(wNeg) has side j = false ≠ true = side i, so j ≠ i
        rw [← hxNeg]
        refine isConvex_closed_under_convComb_support (hconv i) pts wNeg hwNeg ?_
        intro j hwj
        have hsj : side j = false := by
          cases h : side j
          · rfl
          · exact False.elim (hwj (hsuppNeg j h))
        have hij : i ≠ j := by
          intro heq
          subst heq
          rw [hsi] at hsj
          exact Bool.noConfusion hsj
        exact hpts j i hij

/-- **Universal Helly's Theorem for ANY nonempty finite family (`m ≥ 1`, all `d : Nat`)**:
    Covers both `1 ≤ m ≤ d` (directly via surjection `Fin (d + 1) → Fin m`) and `m ≥ d + 1`. -/
theorem helly_theorem_any_nonempty (d m : Nat) (hm : 0 < m)
    (C : Fin m → Vec d → Prop)
    (hconv : ∀ i : Fin m, IsConvex (C i))
    (hsub : ∀ sub : Fin (d + 1) → Fin m, ∃ x : Vec d, ∀ k : Fin (d + 1), C (sub k) x) :
    ∃ x : Vec d, ∀ i : Fin m, C i x := by
  by_cases hge : d + 1 ≤ m
  · exact helly_theorem_all_d d m hge C hconv hsub
  · -- m ≤ d: build a surjection Fin (d + 1) → Fin m
    let surj : Fin (d + 1) → Fin m := fun k =>
      if hk : k.val < m then ⟨k.val, hk⟩ else ⟨0, hm⟩
    rcases hsub surj with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    intro i
    have hilt : i.val < d + 1 := Nat.lt_trans i.isLt (Nat.lt_of_not_le hge)
    have hki := hx ⟨i.val, hilt⟩
    have heq : surj ⟨i.val, hilt⟩ = i := by
      unfold surj
      simp only [i.isLt, dite_true]
    rwa [heq] at hki

/-- **Helly's Theorem for Finite Families of Closed Halfspaces (`all d, m ≥ 1`)**. -/
theorem helly_halfspaces_all_d (d m : Nat) (hm : 0 < m)
    (a : Fin m → Vec d) (b : Fin m → Q)
    (hsub : ∀ sub : Fin (d + 1) → Fin m,
      ∃ x : Vec d, ∀ k : Fin (d + 1), Vec.vDot (a (sub k)) x ≤ b (sub k)) :
    ∃ x : Vec d, ∀ i : Fin m, Vec.vDot (a i) x ≤ b i :=
  helly_theorem_any_nonempty d m hm
    (fun i x => Vec.vDot (a i) x ≤ b i)
    (fun i => isConvex_halfspace_le (a i) (b i))
    hsub

end ConvexGeom
