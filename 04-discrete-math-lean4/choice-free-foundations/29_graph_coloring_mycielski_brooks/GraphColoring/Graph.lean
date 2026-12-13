-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-
  Core constructive finite simple graph definitions, coloring predicates,
  constructive pigeonhole / missing-color selection, bijections, and induced
  subgraphs in choice-free Init-only Lean 4.34.1.
-/

namespace GraphColoring

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ u : Fin n, adj u u = false
  symm : ∀ u v : Fin n, adj u v = adj v u

namespace SimpleGraph

variable {n : Nat}

theorem adj_ne {G : SimpleGraph n} {u v : Fin n} (h : G.adj u v = true) : u ≠ v := by
  intro heq
  subst heq
  rw [G.loopless] at h
  exact Bool.false_ne_true h

theorem adj_symm {G : SimpleGraph n} {u v : Fin n} (h : G.adj u v = true) :
    G.adj v u = true := by
  rw [G.symm]
  exact h

end SimpleGraph

/-- A proper `k`-coloring assigns distinct colors to adjacent vertices. -/
def IsProperColoring {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → c u ≠ c v

/-- Existence of a proper `k`-coloring. -/
def HasProperColoring {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, IsProperColoring G c

/-- A graph is triangle-free if no three vertices are pairwise adjacent. -/
def TriangleFree {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj u w = false

/-- A graph contains at least one edge. -/
def HasEdge {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ u v : Fin n, G.adj u v = true

/-- The complete graph `K_n` on `Fin n`. -/
def CompleteGraph (n : Nat) : SimpleGraph n where
  adj u v := decide (u ≠ v)
  loopless u := by simp
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun hvu => h hvu.symm
      simp [h, h']

theorem completeGraph_adj {n : Nat} {u v : Fin n} :
    (CompleteGraph n).adj u v = true ↔ u ≠ v := by
  simp [CompleteGraph]

theorem completeGraph_two_triangleFree : TriangleFree (CompleteGraph 2) := by
  intro u v w huv hvw
  have h1 : u ≠ v := (completeGraph_adj.mp huv)
  have h2 : v ≠ w := (completeGraph_adj.mp hvw)
  have huw : u = w := by
    cases u with | mk u hu =>
    cases v with | mk v hv =>
    cases w with | mk w hw =>
    have h1' : u ≠ v := fun h => h1 (Fin.ext h)
    have h2' : v ≠ w := fun h => h2 (Fin.ext h)
    apply Fin.ext
    omega
  subst huw
  exact (CompleteGraph 2).loopless u

theorem completeGraph_two_hasEdge : HasEdge (CompleteGraph 2) :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide⟩

theorem completeGraph_two_no_one_coloring : ¬ HasProperColoring (CompleteGraph 2) 1 := by
  rintro ⟨c, hc⟩
  have hne : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ :=
    hc ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
  have h0 : (c ⟨0, by omega⟩).val = 0 := by omega
  have h1 : (c ⟨1, by omega⟩).val = 0 := by omega
  exact hne (Fin.ext (by omega))

theorem completeGraph_two_two_coloring : HasProperColoring (CompleteGraph 2) 2 := by
  refine ⟨fun i => i, ?_⟩
  intro u v huv
  exact completeGraph_adj.mp huv

/-! ### Constructive Pigeonhole & Missing-Color Selection -/

section Pigeonhole

variable {α : Type} [DecidableEq α]

/-- Erase the first occurrence of `a` from a list using `DecidableEq`. -/
def eraseFirst (a : α) : List α → List α
  | [] => []
  | b :: bs => if a = b then bs else b :: eraseFirst a bs

theorem mem_eraseFirst_of_ne {a x : α} {L : List α} (hne : x ≠ a) (hx : x ∈ L) :
    x ∈ eraseFirst a L := by
  induction L with
  | nil => cases hx
  | cons b bs ih =>
    simp only [eraseFirst]
    split
    · rename_i hab
      subst hab
      cases hx with
      | head => exact False.elim (hne rfl)
      | tail _ h => exact h
    · rename_i hab
      cases hx with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail _ (ih h)

theorem length_eraseFirst_of_mem {a : α} {L : List α} (ha : a ∈ L) :
    (eraseFirst a L).length + 1 = L.length := by
  induction L with
  | nil => cases ha
  | cons b bs ih =>
    simp only [eraseFirst]
    split
    · simp
    · rename_i hab
      cases ha with
      | head => exact False.elim (hab rfl)
      | tail _ h =>
        have hlen := ih h
        simp [hlen]

/-- Constructive pigeonhole principle on lists: a duplicate-free list `L` contained
    in `U` satisfies `L.length ≤ U.length`. -/
theorem nodup_length_le_of_subset {L U : List α}
    (hnd : L.Nodup) (hsub : ∀ x, x ∈ L → x ∈ U) : L.length ≤ U.length := by
  induction L generalizing U with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have hpair := List.nodup_cons.mp hnd
    have haU : a ∈ U := hsub a (List.Mem.head _)
    have hsub' : ∀ x, x ∈ as → x ∈ eraseFirst a U := by
      intro x hx
      have hne : x ≠ a := fun hxa => hpair.1 (hxa ▸ hx)
      exact mem_eraseFirst_of_ne hne (hsub x (List.Mem.tail _ hx))
    have hle := ih hpair.2 hsub'
    have hlen := length_eraseFirst_of_mem haU
    simp only [List.length_cons]
    omega

/-- Scan `L` for the first element not present in `U`. -/
def findNotIn (U : List α) : List α → Option α
  | [] => none
  | a :: as => if a ∈ U then findNotIn U as else some a

theorem findNotIn_some_spec {L U : List α} {x : α} (h : findNotIn U L = some x) :
    x ∈ L ∧ x ∉ U := by
  induction L with
  | nil => simp [findNotIn] at h
  | cons a as ih =>
    simp only [findNotIn] at h
    split at h
    · obtain ⟨hmem, hnot⟩ := ih h
      exact ⟨List.Mem.tail _ hmem, hnot⟩
    · rename_i hnot
      injection h with hax
      subst hax
      exact ⟨List.Mem.head _, hnot⟩

theorem findNotIn_none_subset {L U : List α} (h : findNotIn U L = none) :
    ∀ x, x ∈ L → x ∈ U := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    simp only [findNotIn] at h
    split at h
    · rename_i haU
      intro x hx
      cases hx with
      | head => exact haU
      | tail _ hxs => exact ih h x hxs
    · cases h

/-- Constructively pick an element of duplicate-free `L` not in `U` whenever `U.length < L.length`. -/
def pickNotIn (L U : List α) (hnd : L.Nodup) (hlt : U.length < L.length) :
    { x : α // x ∈ L ∧ x ∉ U } :=
  match h : findNotIn U L with
  | some x => ⟨x, findNotIn_some_spec h⟩
  | none =>
    False.elim (by
      have hsub := findNotIn_none_subset h
      have hle := nodup_length_le_of_subset hnd hsub
      omega)

/-- Remove duplicates while preserving membership (constructive `DecidableEq`). -/
def dedupList : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedupList as else a :: dedupList as

theorem mem_dedupList {a : α} {L : List α} : a ∈ dedupList L ↔ a ∈ L := by
  induction L with
  | nil => simp [dedupList]
  | cons b bs ih =>
    simp only [dedupList]
    split
    · rename_i hbs
      rw [ih]
      constructor
      · intro h; exact List.Mem.tail _ h
      · intro h
        cases h with
        | head => exact hbs
        | tail _ h' => exact h'
    · simp [ih]

theorem nodup_dedupList (L : List α) : (dedupList L).Nodup := by
  induction L with
  | nil => simp [dedupList]
  | cons b bs ih =>
    simp only [dedupList]
    split
    · exact ih
    · rename_i hnot
      rw [List.nodup_cons]
      exact ⟨fun hb => hnot (mem_dedupList.mp hb), ih⟩

theorem length_dedupList_le (L : List α) : (dedupList L).length ≤ L.length := by
  induction L with
  | nil => simp [dedupList]
  | cons b bs ih =>
    simp only [dedupList]
    split
    · simp; omega
    · simp; omega

end Pigeonhole

/-- If two distinct elements of a list `L` are mapped to the same value by `f`,
    then `dedupList (L.map f)` has length strictly less than `L.length`. -/
theorem length_dedupList_map_lt_of_collision {α β : Type} [DecidableEq β]
    {L : List α} {f : α → β} {x y : α}
    (hnd : L.Nodup) (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (hfeq : f x = f y) :
    (dedupList (L.map f)).length < L.length := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    have hpair := List.nodup_cons.mp hnd
    simp only [List.map_cons, dedupList]
    cases hx with
    | head =>
      cases hy with
      | head => exact False.elim (hne rfl)
      | tail _ hyas =>
        have hmem : f x ∈ as.map f := by
          rw [hfeq]
          exact List.mem_map_of_mem hyas
        have hite : (if f x ∈ as.map f then dedupList (as.map f) else f x :: dedupList (as.map f)) =
            dedupList (as.map f) := by simp [hmem]
        rw [hite]
        have hle := length_dedupList_le (as.map f)
        simp at hle ⊢
        omega
    | tail _ hxas =>
      cases hy with
      | head =>
        have hmem : f y ∈ as.map f := by
          rw [← hfeq]
          exact List.mem_map_of_mem hxas
        have hite : (if f y ∈ as.map f then dedupList (as.map f) else f y :: dedupList (as.map f)) =
            dedupList (as.map f) := by simp [hmem]
        rw [hite]
        have hle := length_dedupList_le (as.map f)
        simp at hle ⊢
        omega
      | tail _ hyas =>
        have hlt := ih hpair.2 hxas hyas
        split
        · simp; omega
        · simp; omega

/-- Constructively pick a color in `Fin k` not appearing in `U` whenever `U.length < k`. -/
def pickUnusedColor {k : Nat} (U : List (Fin k)) (hlt : U.length < k) :
    { c : Fin k // c ∉ U } :=
  let res := pickNotIn (List.finRange k) U (List.nodup_finRange k) (by simpa using hlt)
  ⟨res.val, res.property.2⟩

/-! ### Degrees, Neighborhoods, Bijections, and Subgraphs -/

/-- List of all neighbors of `v` in `G`. -/
def neighbors {n : Nat} (G : SimpleGraph n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun u => G.adj v u)

theorem mem_neighbors {n : Nat} {G : SimpleGraph n} {v u : Fin n} :
    u ∈ neighbors G v ↔ G.adj v u = true := by
  simp [neighbors]

theorem nodup_neighbors {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    (neighbors G v).Nodup :=
  (List.nodup_finRange n).filter _

/-- Degree of vertex `v` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  (neighbors G v).length

/-- Maximum degree upper bound predicate `∀ v, deg G v ≤ Δ`. -/
def MaxDegLe {n : Nat} (G : SimpleGraph n) (Δ : Nat) : Prop :=
  ∀ v : Fin n, deg G v ≤ Δ

/-- Cardinality of a boolean vertex subset on `Fin n`. -/
def cardBool {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

theorem cardBool_le_n {n : Nat} (S : Fin n → Bool) : cardBool S ≤ n := by
  have h := List.length_filter_le S (List.finRange n)
  simpa [cardBool] using h

theorem cardBool_le_of_imp {n : Nat} {S T : Fin n → Bool}
    (himp : ∀ v, S v = true → T v = true) : cardBool S ≤ cardBool T := by
  apply nodup_length_le_of_subset ((List.nodup_finRange n).filter S)
  intro x hx
  simp only [List.mem_filter, List.mem_finRange, true_and] at hx ⊢
  exact himp x hx

theorem cardBool_lt_of_ssubset {n : Nat} {S T : Fin n → Bool} {w : Fin n}
    (himp : ∀ v, S v = true → T v = true) (hwS : S w = false) (hwT : T w = true) :
    cardBool S < cardBool T := by
  have hsub : ∀ x, x ∈ (List.finRange n).filter S →
      x ∈ eraseFirst w ((List.finRange n).filter T) := by
    intro x hx
    simp only [List.mem_filter, List.mem_finRange, true_and] at hx
    have hne : x ≠ w := by
      intro hxw
      subst hxw
      rw [hwS] at hx
      exact Bool.false_ne_true hx
    apply mem_eraseFirst_of_ne hne
    simp [himp x hx]
  have hle := nodup_length_le_of_subset ((List.nodup_finRange n).filter S) hsub
  have hwmem : w ∈ (List.finRange n).filter T := by simp [hwT]
  have hlen := length_eraseFirst_of_mem hwmem
  unfold cardBool
  omega

/-- A bijection (permutation) of `Fin n`. -/
structure Bijection (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i : Fin n, invFun (toFun i) = i
  right_inv : ∀ i : Fin n, toFun (invFun i) = i

namespace Bijection

def id (n : Nat) : Bijection n where
  toFun i := i
  invFun i := i
  left_inv _ := rfl
  right_inv _ := rfl

def symm {n : Nat} (e : Bijection n) : Bijection n where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

theorem toFun_inj {n : Nat} (e : Bijection n) {a b : Fin n}
    (h : e.toFun a = e.toFun b) : a = b := by
  have := congrArg e.invFun h
  simpa [e.left_inv] using this

end Bijection

/-- Relabel `G` along bijection `e` so vertex `i` represents `e.toFun i` in `G`. -/
def relabelGraph {n : Nat} (G : SimpleGraph n) (e : Bijection n) : SimpleGraph n where
  adj u v := G.adj (e.toFun u) (e.toFun v)
  loopless u := G.loopless (e.toFun u)
  symm u v := G.symm (e.toFun u) (e.toFun v)

theorem properColoring_of_relabel {n k : Nat} {G : SimpleGraph n} {e : Bijection n}
    {c : Fin n → Fin k} (hc : IsProperColoring (relabelGraph G e) c) :
    IsProperColoring G (fun v => c (e.invFun v)) := by
  intro u v huv
  have huv' : (relabelGraph G e).adj (e.invFun u) (e.invFun v) = true := by
    simp [relabelGraph, e.right_inv, huv]
  exact hc (e.invFun u) (e.invFun v) huv'

/-- Order-preserving injection `Fin n → Fin (n + 1)` skipping vertex `v`. -/
def skipFin {n : Nat} (v : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < v.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipFin_ne_self {n : Nat} (v : Fin (n + 1)) (i : Fin n) :
    skipFin v i ≠ v := by
  unfold skipFin
  split
  · rename_i h; intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  · rename_i h; intro heq; have := congrArg Fin.val heq; dsimp at this; omega

theorem skipFin_inj {n : Nat} (v : Fin (n + 1)) {i j : Fin n}
    (h : skipFin v i = skipFin v j) : i = j := by
  unfold skipFin at h
  split at h <;> split at h <;>
    (have hv := congrArg Fin.val h; dsimp at hv; apply Fin.ext; omega)

/-- Constructive partial inverse of `skipFin v`: maps any `u ≠ v` back to `Fin n`. -/
def predAbove {n : Nat} (v u : Fin (n + 1)) (hne : u ≠ v) : Fin n :=
  if h : u.val < v.val then
    ⟨u.val, by omega⟩
  else
    ⟨u.val - 1, by
      have hne' : u.val ≠ v.val := fun hv => hne (Fin.ext hv)
      omega⟩

theorem skipFin_predAbove {n : Nat} (v u : Fin (n + 1)) (hne : u ≠ v) :
    skipFin v (predAbove v u hne) = u := by
  unfold skipFin predAbove
  split
  · rename_i hlt
    simp
  · rename_i hnlt
    have hne' : u.val ≠ v.val := fun hv => hne (Fin.ext hv)
    have hge : ¬ (u.val - 1 < v.val) := by omega
    simp only [hge, dite_false]
    apply Fin.ext
    dsimp
    omega

theorem predAbove_skipFin {n : Nat} (v : Fin (n + 1)) (i : Fin n) :
    predAbove v (skipFin v i) (skipFin_ne_self v i) = i :=
  skipFin_inj v (skipFin_predAbove v (skipFin v i) (skipFin_ne_self v i))

/-- Vertex deletion `G - v` on `Fin n` via `skipFin v`. -/
def deleteVertex {n : Nat} (G : SimpleGraph (n + 1)) (v : Fin (n + 1)) : SimpleGraph n where
  adj i j := G.adj (skipFin v i) (skipFin v j)
  loopless i := G.loopless (skipFin v i)
  symm i j := G.symm (skipFin v i) (skipFin v j)

/-- Induced subgraph on a duplicate-free vertex list `S`. -/
def induceList {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) : SimpleGraph S.length where
  adj i j := G.adj (S.get i) (S.get j)
  loopless i := G.loopless (S.get i)
  symm i j := G.symm (S.get i) (S.get j)

end GraphColoring
