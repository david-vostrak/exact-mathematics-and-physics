-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-
  Pillar 1: Constructive Greedy & Degeneracy Coloring for all finite graphs.
  Proves `degeneracy_coloring_le_d_plus_one`, `greedy_coloring_le_delta_plus_one`,
  and the collision-enabled sequential greedy extension used by Brooks's Theorem.
  Pure Init-only constructive Lean 4; no external libraries or choice axioms.
-/
import GraphColoring.Graph

namespace GraphColoring

/-- Neighbors of `i` appearing strictly earlier than `i` in `0, 1, ..., n - 1`. -/
def backNeighbors {n : Nat} (G : SimpleGraph n) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (j.val < i.val) && G.adj i j)

theorem mem_backNeighbors {n : Nat} {G : SimpleGraph n} {i j : Fin n} :
    j ∈ backNeighbors G i ↔ j.val < i.val ∧ G.adj i j = true := by
  simp [backNeighbors]

theorem nodup_backNeighbors {n : Nat} (G : SimpleGraph n) (i : Fin n) :
    (backNeighbors G i).Nodup :=
  (List.nodup_finRange n).filter _

/-- Back-degree of vertex `i` in the natural ordering `0, 1, ..., n - 1`. -/
def backDeg {n : Nat} (G : SimpleGraph n) (i : Fin n) : Nat :=
  (backNeighbors G i).length

theorem backDeg_le_deg {n : Nat} (G : SimpleGraph n) (i : Fin n) :
    backDeg G i ≤ deg G i := by
  apply nodup_length_le_of_subset (nodup_backNeighbors G i)
  intro j hj
  rw [mem_backNeighbors] at hj
  rw [mem_neighbors]
  exact hj.2

/-- A bijection `e` is a `d`-degenerate elimination ordering of `G` if every vertex
    has at most `d` earlier neighbors under `e`. -/
def IsDegenerateOrdering {n : Nat} (G : SimpleGraph n) (e : Bijection n) (d : Nat) : Prop :=
  ∀ i : Fin n, backDeg (relabelGraph G e) i ≤ d

/-- `G` is `d`-degenerate if it admits a `d`-degenerate elimination ordering. -/
def IsDegenerate {n : Nat} (G : SimpleGraph n) (d : Nat) : Prop :=
  ∃ e : Bijection n, IsDegenerateOrdering G e d

/-- Coloring `c` is proper on the induced prefix `{0, ..., t - 1}`. -/
def ProperUpTo {n k : Nat} (G : SimpleGraph n) (t : Nat) (c : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, u.val < t → v.val < t → G.adj u v = true → c u ≠ c v

/-- Extend a partial coloring from prefix `t` to `t + 1` by picking an unused color
    among the deduplicated colors of earlier neighbors of `⟨t, ht⟩`. -/
def greedyExtendStep {n k : Nat} (G : SimpleGraph n) (t : Nat) (ht : t < n)
    (c : Fin n → Fin k) (hprop : ProperUpTo G t c)
    (hlt : (dedupList ((backNeighbors G ⟨t, ht⟩).map c)).length < k) :
    { c' : Fin n → Fin k //
      ProperUpTo G (t + 1) c' ∧ ∀ x : Fin n, x.val < t → c' x = c x } :=
  let v : Fin n := ⟨t, ht⟩
  let used := dedupList ((backNeighbors G v).map c)
  let col := pickUnusedColor used hlt
  let c' : Fin n → Fin k := fun x => if x = v then col.val else c x
  ⟨c', by
    constructor
    · intro u w hu hw huw
      by_cases huv : u = v
      · subst huv
        have hne : w ≠ v := (G.adj_ne huw).symm
        have hwt : w.val < t := by
          have hne_val : w.val ≠ t := fun h => hne (Fin.ext h)
          omega
        have hwmem : w ∈ backNeighbors G v :=
          mem_backNeighbors.mpr ⟨hwt, huw⟩
        have hcmem : c w ∈ used :=
          mem_dedupList.mpr (List.mem_map_of_mem hwmem)
        simp only [c', ite_true, hne, ite_false]
        intro hcol
        exact col.property (hcol ▸ hcmem)
      · by_cases hwv : w = v
        · subst hwv
          have hut : u.val < t := by
            have hne_val : u.val ≠ t := fun h => huv (Fin.ext h)
            omega
          have humem : u ∈ backNeighbors G v :=
            mem_backNeighbors.mpr ⟨hut, G.adj_symm huw⟩
          have hcmem : c u ∈ used :=
            mem_dedupList.mpr (List.mem_map_of_mem humem)
          simp only [c', huv, ite_false, ite_true]
          intro hcol
          exact col.property (hcol.symm ▸ hcmem)
        · have hut : u.val < t := by
            have hne_val : u.val ≠ t := fun h => huv (Fin.ext h)
            omega
          have hwt : w.val < t := by
            have hne_val : w.val ≠ t := fun h => hwv (Fin.ext h)
            omega
          simp only [c', huv, hwv, ite_false]
          exact hprop u w hut hwt huw
    · intro x hx
      have hxv : x ≠ v := by
        intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
      simp [c', hxv]⟩

/-- Sequential greedy loop from `0` up to `t ≤ n` when `backDeg G i < k` for all `i < t`. -/
def sequentialGreedyAux {n k : Nat} (G : SimpleGraph n) (hk : 0 < k) :
    ∀ (t : Nat), t ≤ n → (∀ i : Fin n, i.val < t → backDeg G i < k) →
      { c : Fin n → Fin k // ProperUpTo G t c }
  | 0, _, _ =>
    ⟨fun _ => ⟨0, hk⟩, fun _ _ hu _ _ => False.elim (Nat.not_lt_zero _ hu)⟩
  | t + 1, htn, hbd =>
    let ⟨c, hc⟩ := sequentialGreedyAux G hk t (by omega)
      (fun i hi => hbd i (by omega))
    have hlt : (dedupList ((backNeighbors G ⟨t, by omega⟩).map c)).length < k := by
      have h1 := length_dedupList_le ((backNeighbors G ⟨t, by omega⟩).map c)
      rw [List.length_map] at h1
      have h2 : backDeg G ⟨t, by omega⟩ < k := hbd ⟨t, by omega⟩ (by dsimp; omega)
      unfold backDeg at h2
      omega
    let ⟨c', hc', _⟩ := greedyExtendStep G t (by omega) c hc hlt
    ⟨c', hc'⟩

/-- Constructive sequential greedy coloring for any graph with `∀ i, backDeg G i < k`. -/
def sequentialGreedyColor {n k : Nat} (G : SimpleGraph n)
    (hbd : ∀ i : Fin n, backDeg G i < k) :
    { c : Fin n → Fin k // IsProperColoring G c } :=
  match n with
  | 0 => ⟨fun i => Fin.elim0 i, fun u => Fin.elim0 u⟩
  | m + 1 =>
    have hk : 0 < k := by
      have h0 := hbd ⟨0, Nat.zero_lt_succ m⟩
      omega
    let ⟨c, hc⟩ := sequentialGreedyAux G hk (m + 1) (Nat.le_refl _) (fun i _ => hbd i)
    ⟨c, fun u v huv => hc u v u.isLt v.isLt huv⟩

/-- Constructive `(d + 1)`-coloring of any graph with a `d`-degenerate ordering `e`. -/
def degeneracyColoring {n d : Nat} (G : SimpleGraph n) (e : Bijection n)
    (he : IsDegenerateOrdering G e d) :
    { c : Fin n → Fin (d + 1) // IsProperColoring G c } :=
  let ⟨c, hc⟩ := sequentialGreedyColor (relabelGraph G e)
    (fun i => Nat.lt_succ_of_le (he i))
  ⟨fun v => c (e.invFun v), properColoring_of_relabel hc⟩

/-- **THEOREM 1A (Universal Degeneracy Coloring):**
    Every finite `d`-degenerate graph admits a proper `(d + 1)`-coloring. -/
theorem degeneracy_coloring_le_d_plus_one {n d : Nat} (G : SimpleGraph n)
    (hdeg : IsDegenerate G d) : HasProperColoring G (d + 1) := by
  obtain ⟨e, he⟩ := hdeg
  let ⟨c, hc⟩ := degeneracyColoring G e he
  exact ⟨c, hc⟩

/-- Constructive `(Δ + 1)`-coloring of any graph with maximum degree `≤ Δ`. -/
def greedyColoring {n Δ : Nat} (G : SimpleGraph n) (hΔ : MaxDegLe G Δ) :
    { c : Fin n → Fin (Δ + 1) // IsProperColoring G c } :=
  sequentialGreedyColor G (fun i =>
    Nat.lt_succ_of_le (Nat.le_trans (backDeg_le_deg G i) (hΔ i)))

/-- **THEOREM 1B (Universal Greedy Coloring):**
    Every finite graph of maximum degree at most `Δ` admits a proper `(Δ + 1)`-coloring. -/
theorem greedy_coloring_le_delta_plus_one {n Δ : Nat} (G : SimpleGraph n)
    (hΔ : MaxDegLe G Δ) : HasProperColoring G (Δ + 1) := by
  let ⟨c, hc⟩ := greedyColoring G hΔ
  exact ⟨c, hc⟩

/-! ### Collision-Enabled Sequential Greedy Extension (Brooks Cherry Engine) -/

/-- Extend a partial coloring from prefix `2` up to `t ≤ n - 1`, preserving `c 0 = c 1`. -/
def sequentialGreedyFromTwoAux {n k : Nat} (G : SimpleGraph n) (hk : 0 < k) (hn : 2 ≤ n)
    (h01 : G.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = false) :
    ∀ (t : Nat), 2 ≤ t → t ≤ n → (∀ i : Fin n, 2 ≤ i.val → i.val < t → backDeg G i < k) →
      { c : Fin n → Fin k //
        ProperUpTo G t c ∧ c ⟨0, by omega⟩ = c ⟨1, by omega⟩ }
  | 0, h2, _, _ => False.elim (by omega)
  | 1, h2, _, _ => False.elim (by omega)
  | 2, _, _, _ =>
    ⟨fun _ => ⟨0, hk⟩, by
      refine ⟨?_, rfl⟩
      intro u v hu hv huv
      have hne : u ≠ v := G.adj_ne huv
      have hcases : (u = ⟨0, by omega⟩ ∧ v = ⟨1, by omega⟩) ∨
          (u = ⟨1, by omega⟩ ∧ v = ⟨0, by omega⟩) := by
        have hne_v : u.val ≠ v.val := fun h => hne (Fin.ext h)
        by_cases hu0 : u.val = 0
        · left
          exact ⟨Fin.ext hu0, Fin.ext (by dsimp; omega)⟩
        · right
          exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
      rcases hcases with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
      · rw [hu0, hv1, h01] at huv; exact False.elim (Bool.false_ne_true huv)
      · rw [hu1, hv0, G.symm, h01] at huv; exact False.elim (Bool.false_ne_true huv)⟩
  | t + 3, _, htn, hbd =>
    let ⟨c, hc, hceq⟩ := sequentialGreedyFromTwoAux G hk hn h01 (t + 2) (by omega) (by omega)
      (fun i h2i hit => hbd i h2i (by omega))
    have hlt : (dedupList ((backNeighbors G ⟨t + 2, by omega⟩).map c)).length < k := by
      have h1 := length_dedupList_le ((backNeighbors G ⟨t + 2, by omega⟩).map c)
      rw [List.length_map] at h1
      have h2 := hbd ⟨t + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      unfold backDeg at h2
      omega
    let ⟨c', hc', hpres⟩ := greedyExtendStep G (t + 2) (by omega) c hc hlt
    ⟨c', hc', by
      have h0 : c' ⟨0, by omega⟩ = c ⟨0, by omega⟩ := hpres ⟨0, by omega⟩ (by dsimp; omega)
      have h1 : c' ⟨1, by omega⟩ = c ⟨1, by omega⟩ := hpres ⟨1, by omega⟩ (by dsimp; omega)
      rw [h0, h1, hceq]⟩

/-- Constructive `k`-coloring when vertices `0, 1` are non-adjacent, both adjacent to the
    final vertex `n - 1`, all interior vertices have `backDeg < k`, and `n - 1` has
    `backDeg ≤ k` (the Brooks cherry reduction engine). -/
def sequentialGreedyWithCherry {n k : Nat} (G : SimpleGraph n) (hk : 0 < k) (hn : 3 ≤ n)
    (h01 : G.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = false)
    (hmid : ∀ i : Fin n, 2 ≤ i.val → i.val + 1 < n → backDeg G i < k)
    (hlast_deg : backDeg G ⟨n - 1, by omega⟩ ≤ k)
    (h0last : G.adj ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = true)
    (h1last : G.adj ⟨n - 1, by omega⟩ ⟨1, by omega⟩ = true) :
    { c : Fin n → Fin k // IsProperColoring G c } :=
  let ⟨c, hc, hceq⟩ := sequentialGreedyFromTwoAux G hk (by omega) h01 (n - 1) (by omega)
    (by omega) (fun i h2i hit => hmid i h2i (by omega))
  let last : Fin n := ⟨n - 1, by omega⟩
  have hmem0 : (⟨0, by omega⟩ : Fin n) ∈ backNeighbors G last :=
    mem_backNeighbors.mpr ⟨by dsimp [last]; omega, h0last⟩
  have hmem1 : (⟨1, by omega⟩ : Fin n) ∈ backNeighbors G last :=
    mem_backNeighbors.mpr ⟨by dsimp [last]; omega, h1last⟩
  have hne01 : (⟨0, by omega⟩ : Fin n) ≠ (⟨1, by omega⟩ : Fin n) := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hcollt : (dedupList ((backNeighbors G last).map c)).length < (backNeighbors G last).length :=
    length_dedupList_map_lt_of_collision (nodup_backNeighbors G last) hmem0 hmem1 hne01 hceq
  have hlt : (dedupList ((backNeighbors G last).map c)).length < k := by
    unfold backDeg at hlast_deg
    dsimp only [last] at hcollt ⊢
    omega
  let ⟨c', hc', _⟩ := greedyExtendStep G (n - 1) (by omega) c hc hlt
  ⟨c', fun u v huv => hc' u v (by have := u.isLt; omega) (by have := v.isLt; omega) huv⟩

end GraphColoring
