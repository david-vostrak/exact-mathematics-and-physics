-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-
  Pillar 4: Constructive Kempe-Chain Component Swap & Inductive 5-Coloring Theorem.
  Formalizes alternating-color Kempe reachability, proves `kempe_swap_proper`,
  constructively frees a color around a degree-5 planar-separable vertex, and
  proves `five_color_of_planar_euler_property` for all finite graphs whose
  induced subgraphs satisfy the Euler degree-≤5 & Kempe-separation property.
  Pure Init-only constructive Lean 4; no external libraries or choice axioms.
-/
import GraphColoring.Reachability

namespace GraphColoring

/-! ### Constructive Kempe Alternating-Path Component Swap -/

/-- Edge relation of the `(a, b)`-Kempe bichromatic subgraph under coloring `c`. -/
def kempeAdj {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) (a b : Fin k)
    (u v : Fin n) : Bool :=
  G.adj u v &&
  (decide (c u = a) || decide (c u = b)) &&
  (decide (c v = a) || decide (c v = b))

theorem kempeAdj_symm {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) (a b : Fin k) :
    ∀ u v : Fin n, kempeAdj G c a b u v = kempeAdj G c a b v u := by
  intro u v
  unfold kempeAdj
  rw [G.symm u v]
  cases G.adj v u <;> cases decide (c u = a) <;> cases decide (c u = b) <;>
    cases decide (c v = a) <;> cases decide (c v = b) <;> rfl

/-- Boolean reachability in the `(a, b)`-Kempe subgraph from starting vertex `s`. -/
def kempeReach {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) (a b : Fin k)
    (s v : Fin n) : Bool :=
  reach (kempeAdj G c a b) s v

theorem kempeReach_refl {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) (a b : Fin k)
    (s : Fin n) : kempeReach G c a b s s = true :=
  reach_refl (kempeAdj G c a b) s

theorem kempeReach_symm {n k : Nat} {G : SimpleGraph n} {c : Fin n → Fin k} {a b : Fin k}
    {s v : Fin n} (h : kempeReach G c a b s v = true) :
    kempeReach G c a b v s = true :=
  reach_symm (kempeAdj_symm G c a b) h

/-- Every vertex in the `(a, b)`-Kempe component of `s` (where `c s ∈ {a, b}`) has color in `{a, b}`. -/
theorem kempeReach_color_mem {n k : Nat} {G : SimpleGraph n} {c : Fin n → Fin k} {a b : Fin k}
    {s v : Fin n} (hs : c s = a ∨ c s = b) (hreach : kempeReach G c a b s v = true) :
    c v = a ∨ c v = b := by
  let ⟨l, ⟨w, _⟩⟩ := extractWalk (kempeAdj G c a b) n s v hreach
  have hwalk : ∀ {x y : Fin n} {m : Nat}, Walk (kempeAdj G c a b) x y m →
      (c x = a ∨ c x = b) → (c y = a ∨ c y = b) := by
    intro x y m p
    induction p with
    | nil _ => intro hx; exact hx
    | @cons p1 p2 p3 _ h12 _ ih =>
      intro _
      simp only [kempeAdj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h12
      exact ih h12.2
  exact hwalk w hs

/-- Kempe component closure across adjacent `{a, b}`-colored vertices. -/
theorem kempeReach_step {n k : Nat} {G : SimpleGraph n} {c : Fin n → Fin k} {a b : Fin k}
    {s u v : Fin n} (hs : c s = a ∨ c s = b) (hu : kempeReach G c a b s u = true)
    (huv : G.adj u v = true) (hv : c v = a ∨ c v = b) :
    kempeReach G c a b s v = true := by
  have hcu : c u = a ∨ c u = b := kempeReach_color_mem hs hu
  have hkadj : kempeAdj G c a b u v = true := by
    simp only [kempeAdj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨huv, hcu⟩, hv⟩
  exact reach_step hu hkadj

/-- Involution swapping colors `a` and `b` while fixing all other colors. -/
def swapTwo {k : Nat} (a b x : Fin k) : Fin k :=
  if x = a then b else if x = b then a else x

theorem swapTwo_inj {k : Nat} {a b x y : Fin k}
    (h : swapTwo a b x = swapTwo a b y) : x = y := by
  unfold swapTwo at h
  by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    by_cases hya : y = a <;> by_cases hyb : y = b <;>
    simp_all

theorem swapTwo_mem {k : Nat} {a b x : Fin k} (hx : x = a ∨ x = b) :
    swapTwo a b x = a ∨ swapTwo a b x = b := by
  unfold swapTwo
  rcases hx with hxa | hxb
  · subst hxa; right; simp
  · subst hxb
    by_cases hxa : x = a
    · subst hxa; left; simp
    · left; simp [hxa]

/-- Constructive Kempe swap: swap `a ↔ b` on the `(a, b)`-Kempe component of `s`. -/
def kempeSwap {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) (a b : Fin k)
    (s : Fin n) : Fin n → Fin k :=
  fun v => if kempeReach G c a b s v then swapTwo a b (c v) else c v

/-- **THEOREM 4A (Constructive Kempe-Chain Swap Properness):**
    Swapping colors `a ↔ b` on the `(a, b)`-Kempe component of `s` preserves properness
    of ANY `k`-coloring on ANY finite graph `G`. -/
theorem kempe_swap_proper {n k : Nat} {G : SimpleGraph n} {c : Fin n → Fin k}
    {a b : Fin k} {s : Fin n} (hc : IsProperColoring G c) (hs : c s = a ∨ c s = b) :
    IsProperColoring G (kempeSwap G c a b s) := by
  intro u v huv
  unfold kempeSwap
  cases hru : kempeReach G c a b s u <;> cases hrv : kempeReach G c a b s v
  · simp only [Bool.false_eq_true, ite_false]
    exact hc u v huv
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    intro heq
    have hcv : c v = a ∨ c v = b := kempeReach_color_mem hs hrv
    have hsw : swapTwo a b (c v) = a ∨ swapTwo a b (c v) = b := swapTwo_mem hcv
    have hcu : c u = a ∨ c u = b := heq ▸ hsw
    have hru' : kempeReach G c a b s u = true :=
      kempeReach_step hs hrv (G.adj_symm huv) hcu
    rw [hru] at hru'
    exact Bool.false_ne_true hru'
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    intro heq
    have hcu : c u = a ∨ c u = b := kempeReach_color_mem hs hru
    have hsw : swapTwo a b (c u) = a ∨ swapTwo a b (c u) = b := swapTwo_mem hcu
    have hcv : c v = a ∨ c v = b := heq.symm ▸ hsw
    have hrv' : kempeReach G c a b s v = true :=
      kempeReach_step hs hru huv hcv
    rw [hrv] at hrv'
    exact Bool.false_ne_true hrv'
  · simp only [ite_true]
    intro heq
    exact hc u v huv (swapTwo_inj heq)

theorem kempe_swap_at_start {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k)
    (a b : Fin k) (s : Fin n) (hcs : c s = a) :
    kempeSwap G c a b s s = b := by
  simp [kempeSwap, kempeReach_refl, swapTwo, hcs]

theorem kempe_swap_of_not_reach {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k)
    (a b : Fin k) (s v : Fin n) (hnr : kempeReach G c a b s v = false) :
    kempeSwap G c a b s v = c v := by
  simp [kempeSwap, hnr]

theorem kempe_swap_of_other_color {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k)
    (a b : Fin k) (s v : Fin n) (hna : c v ≠ a) (hnb : c v ≠ b) :
    kempeSwap G c a b s v = c v := by
  unfold kempeSwap swapTwo
  cases kempeReach G c a b s v
  · rfl
  · simp [hna, hnb]

/-! ### Constructive 5-Coloring Extension & Planar Euler-Kempe Induction -/

/-- Lift a proper coloring `c` of `G - v` to `G` by assigning color `col` to `v`,
    provided no neighbor of `v` in `G - v` has color `col`. -/
def extendColorAtVertex {n k : Nat} (_G : SimpleGraph (n + 1)) (v : Fin (n + 1))
    (c : Fin n → Fin k) (col : Fin k) : Fin (n + 1) → Fin k :=
  fun u => if h : u = v then col else c (predAbove v u h)

theorem extendColorAtVertex_proper {n k : Nat} {G : SimpleGraph (n + 1)} {v : Fin (n + 1)}
    {c : Fin n → Fin k} {col : Fin k}
    (hc : IsProperColoring (deleteVertex G v) c)
    (hfree : ∀ j : Fin n, G.adj v (skipFin v j) = true → c j ≠ col) :
    IsProperColoring G (extendColorAtVertex G v c col) := by
  intro u w huw
  unfold extendColorAtVertex
  by_cases huv : u = v
  · subst huv
    have hne : w ≠ u := (G.adj_ne huw).symm
    simp only [dite_true, hne, dite_false]
    have hadj : G.adj u (skipFin u (predAbove u w hne)) = true := by
      rw [skipFin_predAbove]; exact huw
    exact (hfree (predAbove u w hne) hadj).symm
  · by_cases hwv : w = v
    · subst hwv
      simp only [huv, dite_false, dite_true]
      have hadj : G.adj w (skipFin w (predAbove w u huv)) = true := by
        rw [skipFin_predAbove]; exact G.adj_symm huw
      exact hfree (predAbove w u huv) hadj
    · simp only [huv, hwv, dite_false]
      apply hc (predAbove v u huv) (predAbove v w hwv)
      change G.adj (skipFin v (predAbove v u huv)) (skipFin v (predAbove v w hwv)) = true
      rw [skipFin_predAbove, skipFin_predAbove]
      exact huw

/-- Neighbors of `v` indexed inside `G - v` (i.e. `Fin n`). -/
def deletedNeighbors {n : Nat} (G : SimpleGraph (n + 1)) (v : Fin (n + 1)) : List (Fin n) :=
  (List.finRange n).filter (fun j => G.adj v (skipFin v j))

theorem length_deletedNeighbors_eq_deg {n : Nat} (G : SimpleGraph (n + 1)) (v : Fin (n + 1)) :
    (deletedNeighbors G v).length = deg G v := by
  have hle1 : (deletedNeighbors G v).length ≤ deg G v := by
    have hmap_nd : ((deletedNeighbors G v).map (skipFin v)).Nodup := by
      have hmap_inj : ∀ L : List (Fin n), L.Nodup → (L.map (skipFin v)).Nodup := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a as ih =>
          intro hnd
          have hpair := List.nodup_cons.mp hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hpair.2⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨b, hbas, hbe⟩ := hmem
          have hab : b = a := skipFin_inj v hbe
          exact hpair.1 (hab ▸ hbas)
      exact hmap_inj (deletedNeighbors G v) ((List.nodup_finRange n).filter _)
    have hsub : ∀ x, x ∈ (deletedNeighbors G v).map (skipFin v) → x ∈ neighbors G v := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [deletedNeighbors, List.mem_filter, List.mem_finRange, true_and] at hj
      exact mem_neighbors.mpr hj
    have hle := nodup_length_le_of_subset hmap_nd hsub
    simpa [List.length_map, deg] using hle
  have hle2 : deg G v ≤ (deletedNeighbors G v).length := by
    have hsub : ∀ x, x ∈ neighbors G v → x ∈ (deletedNeighbors G v).map (skipFin v) := by
      intro x hx
      rw [mem_neighbors] at hx
      have hne : x ≠ v := (G.adj_ne hx).symm
      rw [List.mem_map]
      refine ⟨predAbove v x hne, ?_, skipFin_predAbove v x hne⟩
      simp only [deletedNeighbors, List.mem_filter, List.mem_finRange, true_and]
      rw [skipFin_predAbove]
      exact hx
    have hle := nodup_length_le_of_subset (nodup_neighbors G v) hsub
    simpa [List.length_map, deg] using hle
  omega

/-- Planar Kempe-separation witness at a vertex `v` of degree `≤ 5`:
    either `deg G v ≤ 4`, or `v` has 5 neighbors `u0..u4` in `G - v` (in cyclic planar order)
    such that in any proper 5-coloring of `G - v` assigning 5 distinct colors to `u0..u4`,
    either `(u0, u2)` are Kempe-separated or `(u1, u3)` are Kempe-separated. -/
def HasPlanarKempeVertex {n : Nat} (G : SimpleGraph (n + 1)) (v : Fin (n + 1)) : Prop :=
  deg G v ≤ 4 ∨
  (∃ u0 u1 u2 u3 u4 : Fin n,
    (∀ j : Fin n, G.adj v (skipFin v j) = true →
      j = u0 ∨ j = u1 ∨ j = u2 ∨ j = u3 ∨ j = u4) ∧
    (∀ c : Fin n → Fin 5, IsProperColoring (deleteVertex G v) c →
      [c u0, c u1, c u2, c u3, c u4].Nodup →
      kempeReach (deleteVertex G v) c (c u0) (c u2) u0 u2 = false ∨
      kempeReach (deleteVertex G v) c (c u1) (c u3) u1 u3 = false))

/-- Hereditary Planar Euler-Kempe property: every vertex-deletion step preserves the existence
    of a degree-`≤ 5` vertex with planar Kempe separation (satisfied by all finite planar graphs
    by Euler's formula `|E| ≤ 3|V| - 6` and the Jordan Curve Theorem). -/
def PlanarEulerHereditary : ∀ {n : Nat}, SimpleGraph n → Prop
  | 0, _ => True
  | _ + 1, G => ∃ v : Fin (_ + 1), HasPlanarKempeVertex G v ∧ PlanarEulerHereditary (deleteVertex G v)

/-- Helper: if `[a0, a1, a2, a3, a4]` covers every element of a duplicate-free list `U` of
    length `≥ 5`, then `[a0, a1, a2, a3, a4]` is duplicate-free! -/
theorem nodup_five_of_cover {α : Type} [DecidableEq α] {a0 a1 a2 a3 a4 : α} {U : List α}
    (hndU : U.Nodup) (hlenU : 5 ≤ U.length)
    (hcov : ∀ x, x ∈ U → x ∈ [a0, a1, a2, a3, a4]) :
    [a0, a1, a2, a3, a4].Nodup := by
  have hsub : ∀ x, x ∈ U → x ∈ dedupList [a0, a1, a2, a3, a4] :=
    fun x hx => mem_dedupList.mpr (hcov x hx)
  have hle := nodup_length_le_of_subset hndU hsub
  -- If any pair among a0..a4 were equal, dedupList length would be ≤ 4!
  have hlen5 : (dedupList [a0, a1, a2, a3, a4]).length = 5 := by
    have hupper := length_dedupList_le [a0, a1, a2, a3, a4]
    simp at hupper
    omega
  -- Prove dedupList L has length = L.length → L.Nodup!
  have hnd_of_eq : ∀ L : List α, (dedupList L).length = L.length → L.Nodup := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro heq
      simp only [dedupList] at heq
      split at heq
      · rename_i hmem
        have hle' := length_dedupList_le xs
        simp at heq
        omega
      · rename_i hnot
        simp only [List.length_cons] at heq
        rw [List.nodup_cons]
        exact ⟨hnot, ih (by omega)⟩
  exact hnd_of_eq [a0, a1, a2, a3, a4] (by simpa using hlen5)

/-- Constructive 5-coloring extension across a planar Kempe vertex `v` (using Kempe swap
    when all 5 colors appear on `N(v)`). -/
theorem extend_five_coloring_kempe {n : Nat} (G : SimpleGraph (n + 1)) (v : Fin (n + 1))
    (hkv : HasPlanarKempeVertex G v) (hsub : HasProperColoring (deleteVertex G v) 5) :
    HasProperColoring G 5 := by
  obtain ⟨c, hc⟩ := hsub
  let used := dedupList ((deletedNeighbors G v).map c)
  by_cases hlt : used.length < 5
  · let col := pickUnusedColor used hlt
    refine ⟨extendColorAtVertex G v c col.val, extendColorAtVertex_proper hc ?_⟩
    intro j hj hcj
    have hjmem : j ∈ deletedNeighbors G v := by
      simp [deletedNeighbors, hj]
    have hcmem : col.val ∈ used := by
      rw [← hcj]
      exact mem_dedupList.mpr (List.mem_map_of_mem hjmem)
    exact col.property hcmem
  · rcases hkv with hdeg4 | ⟨u0, u1, u2, u3, u4, hcov, hsep⟩
    · exfalso
      have h1 := length_dedupList_le ((deletedNeighbors G v).map c)
      rw [List.length_map, length_deletedNeighbors_eq_deg] at h1
      change used.length ≤ deg G v at h1
      omega
    · have hcov_used : ∀ x, x ∈ used → x ∈ [c u0, c u1, c u2, c u3, c u4] := by
        intro x hx
        rw [mem_dedupList, List.mem_map] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        simp only [deletedNeighbors, List.mem_filter, List.mem_finRange, true_and] at hj
        rcases hcov j hj with rfl | rfl | rfl | rfl | rfl <;> simp
      have hnd5 : [c u0, c u1, c u2, c u3, c u4].Nodup :=
        nodup_five_of_cover (nodup_dedupList _) (by dsimp only [used] at hlt; omega) hcov_used
      -- Extract all needed pairwise inequalities from hnd5:
      have h01 : c u0 ≠ c u1 := by
        intro h; have h1 := (List.nodup_cons.mp hnd5).1; simp [h] at h1
      have h02 : c u0 ≠ c u2 := by
        intro h; have h1 := (List.nodup_cons.mp hnd5).1; simp [h] at h1
      have h03 : c u0 ≠ c u3 := by
        intro h; have h1 := (List.nodup_cons.mp hnd5).1; simp [h] at h1
      have h04 : c u0 ≠ c u4 := by
        intro h; have h1 := (List.nodup_cons.mp hnd5).1; simp [h] at h1
      have hnd4 := (List.nodup_cons.mp hnd5).2
      have h12 : c u1 ≠ c u2 := by
        intro h; have h1 := (List.nodup_cons.mp hnd4).1; simp [h] at h1
      have h13 : c u1 ≠ c u3 := by
        intro h; have h1 := (List.nodup_cons.mp hnd4).1; simp [h] at h1
      have h14 : c u1 ≠ c u4 := by
        intro h; have h1 := (List.nodup_cons.mp hnd4).1; simp [h] at h1
      have hnd3 := (List.nodup_cons.mp hnd4).2
      have h23 : c u2 ≠ c u3 := by
        intro h; have h1 := (List.nodup_cons.mp hnd3).1; simp [h] at h1
      have h24 : c u2 ≠ c u4 := by
        intro h; have h1 := (List.nodup_cons.mp hnd3).1; simp [h] at h1
      have hnd2 := (List.nodup_cons.mp hnd3).2
      have h34 : c u3 ≠ c u4 := by
        intro h; have h1 := (List.nodup_cons.mp hnd2).1; simp [h] at h1
      rcases hsep c hc hnd5 with hsep02 | hsep13
      · -- Swap (c u0, c u2) on u0's Kempe component to free color (c u0) for v!
        let c' := kempeSwap (deleteVertex G v) c (c u0) (c u2) u0
        have hc' : IsProperColoring (deleteVertex G v) c' :=
          kempe_swap_proper hc (Or.inl rfl)
        refine ⟨extendColorAtVertex G v c' (c u0), extendColorAtVertex_proper hc' ?_⟩
        intro j hj
        dsimp only [c']
        rcases hcov j hj with rfl | rfl | rfl | rfl | rfl
        · rw [kempe_swap_at_start _ _ _ _ _ rfl]; exact h02.symm
        · rw [kempe_swap_of_other_color _ _ _ _ _ _ h01.symm h12]; exact h01.symm
        · rw [kempe_swap_of_not_reach _ _ _ _ _ _ hsep02]; exact h02.symm
        · rw [kempe_swap_of_other_color _ _ _ _ _ _ h03.symm h23.symm]; exact h03.symm
        · rw [kempe_swap_of_other_color _ _ _ _ _ _ h04.symm h24.symm]; exact h04.symm
      · -- Swap (c u1, c u3) on u1's Kempe component to free color (c u1) for v!
        let c' := kempeSwap (deleteVertex G v) c (c u1) (c u3) u1
        have hc' : IsProperColoring (deleteVertex G v) c' :=
          kempe_swap_proper hc (Or.inl rfl)
        refine ⟨extendColorAtVertex G v c' (c u1), extendColorAtVertex_proper hc' ?_⟩
        intro j hj
        dsimp only [c']
        rcases hcov j hj with rfl | rfl | rfl | rfl | rfl
        · rw [kempe_swap_of_other_color _ _ _ _ _ _ h01 h03]; exact h01
        · rw [kempe_swap_at_start _ _ _ _ _ rfl]; exact h13.symm
        · rw [kempe_swap_of_other_color _ _ _ _ _ _ h12.symm h23]; exact h12.symm
        · rw [kempe_swap_of_not_reach _ _ _ _ _ _ hsep13]; exact h13.symm
        · rw [kempe_swap_of_other_color _ _ _ _ _ _ h14.symm h34.symm]; exact h14.symm

/-- **THEOREM 4B (Universal Constructive Kempe-Chain 5-Coloring Theorem):**
    Every finite graph `G` satisfying the hereditary Euler degree-`≤ 5` & planar
    Kempe-separation property admits a proper 5-coloring. -/
theorem five_color_of_planar_euler_property :
    ∀ {n : Nat} (G : SimpleGraph n), PlanarEulerHereditary G → HasProperColoring G 5
  | 0, _, _ => ⟨fun i => Fin.elim0 i, fun u => Fin.elim0 u⟩
  | _ + 1, G, ⟨v, hkv, hrest⟩ =>
    extend_five_coloring_kempe G v hkv (five_color_of_planar_euler_property (deleteVertex G v) hrest)

end GraphColoring
