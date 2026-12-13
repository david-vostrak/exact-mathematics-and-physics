-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-
  Pillar 6: Full Constructive Brooks's Theorem for ALL connected finite graphs.
  Proves:
    - `brooks_nonregular_connected`: connected, max degree ≤ Δ, not Δ-regular ⟹ Δ-colorable.
    - `brooks_cherry_coloring`: Brooks cherry (x ~ z ~ y, x ≁ y, G - {x,y} connected) ⟹ Δ-colorable.
    - `brooks_cut_vertex_reduction`: connected with a cut-vertex ⟹ Δ-colorable.
    - `brooks_two_connected_has_cherry`: every 2-connected Δ-regular (Δ ≥ 3) non-complete graph
      contains a constructive Brooks cherry (via finite minimal-component minimization on `finPairs n`).
    - `brooks_theorem_all_graphs`: EVERY connected finite graph G with MaxDegLe G Δ (Δ ≥ 3)
      that is not complete has a constructive proper Δ-coloring.
  Pure Init-only constructive Lean 4; no external libraries or choice axioms.
-/
import GraphColoring.GreedyDegeneracy
import GraphColoring.Reachability
import GraphColoring.KempeFiveColor

namespace GraphColoring

/-! ### Constructive Descending-Key Sorting Bijection on `Fin n` -/

def insertDesc {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key y ≤ key x then x :: y :: ys else y :: insertDesc key x ys

def sortDesc {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertDesc key x (sortDesc key xs)

theorem length_insertDesc {α : Type} (key : α → Nat) (x : α) (L : List α) :
    (insertDesc key x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · rfl
    · simp [ih]

theorem length_sortDesc {α : Type} (key : α → Nat) (L : List α) :
    (sortDesc key L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sortDesc, length_insertDesc, ih]

theorem mem_insertDesc {α : Type} (key : α → Nat) (x a : α) (L : List α) :
    a ∈ insertDesc key x L ↔ a = x ∨ a ∈ L := by
  induction L with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_sortDesc {α : Type} (key : α → Nat) (a : α) (L : List α) :
    a ∈ sortDesc key L ↔ a ∈ L := by
  induction L with
  | nil => simp [sortDesc]
  | cons x xs ih => simp [sortDesc, mem_insertDesc, ih]

theorem nodup_insertDesc {α : Type} (key : α → Nat) {x : α} {L : List α}
    (hx : x ∉ L) (hnd : L.Nodup) : (insertDesc key x L).Nodup := by
  induction L with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    have hpair := List.nodup_cons.mp hnd
    have hxy : x ≠ y := fun h => hx (h ▸ List.Mem.head _)
    have hxys : x ∉ ys := fun h => hx (List.Mem.tail _ h)
    simp only [insertDesc]
    split
    · rw [List.nodup_cons]; exact ⟨hx, hnd⟩
    · rw [List.nodup_cons]
      refine ⟨?_, ih hxys hpair.2⟩
      intro hy
      rw [mem_insertDesc] at hy
      rcases hy with rfl | hys
      · exact hxy rfl
      · exact hpair.1 hys

theorem nodup_sortDesc {α : Type} (key : α → Nat) {L : List α} (hnd : L.Nodup) :
    (sortDesc key L).Nodup := by
  induction L with
  | nil => simp [sortDesc]
  | cons x xs ih =>
    have hpair := List.nodup_cons.mp hnd
    apply nodup_insertDesc
    · intro hmem; exact hpair.1 ((mem_sortDesc key x xs).mp hmem)
    · exact ih hpair.2

def IsDesc {α : Type} (key : α → Nat) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, key y ≤ key x) ∧ IsDesc key xs

theorem isDesc_insertDesc {α : Type} (key : α → Nat) (x : α) {L : List α}
    (hL : IsDesc key L) : IsDesc key (insertDesc key x L) := by
  induction L with
  | nil => exact ⟨(fun _ h => by cases h), trivial⟩
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · rename_i hle
      refine ⟨?_, hL⟩
      intro z hz
      cases hz with
      | head => exact hle
      | tail _ hzys => exact Nat.le_trans (hL.1 z hzys) hle
    · rename_i hnle
      refine ⟨?_, ih hL.2⟩
      intro z hz
      rw [mem_insertDesc] at hz
      rcases hz with rfl | hzys
      · omega
      · exact hL.1 z hzys

theorem isDesc_sortDesc {α : Type} (key : α → Nat) (L : List α) :
    IsDesc key (sortDesc key L) := by
  induction L with
  | nil => trivial
  | cons x xs ih => exact isDesc_insertDesc key x ih

theorem isDesc_get_le {α : Type} {key : α → Nat} {L : List α} (hL : IsDesc key L)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (hij : i < j) :
    key L[j] ≤ key L[i] := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hj' : j' < as.length := by simp at hj; omega
        exact hL.1 (as[j']'hj') (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hL.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

def indexOfIn {α : Type} [DecidableEq α] (x : α) :
    ∀ (L : List α), x ∈ L → { i : Fin L.length // L.get i = x }
  | [], h => False.elim (by cases h)
  | a :: as, h =>
    if hxa : x = a then
      ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [hxa]⟩
    else
      have hx' : x ∈ as := by
        cases h with
        | head => exact False.elim (hxa rfl)
        | tail _ hmem => exact hmem
      let ⟨i, heq⟩ := indexOfIn x as hx'
      ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, by simpa using heq⟩

theorem getElem_inj_of_nodup {α : Type} {L : List α} (hnd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (heq : L[i] = L[j]) : i = j := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    have hpair := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hpair.1 (heq ▸ List.getElem_mem _))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hpair.1 (heq.symm ▸ List.getElem_mem _))
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hpair.2 (by simp at hi; omega) (by simp at hj; omega) heq
        omega

def sortBijection {n : Nat} (key : Fin n → Nat) : Bijection n :=
  let L := sortDesc key (List.finRange n)
  have hlen : L.length = n := by simp [L, length_sortDesc]
  have hnd : L.Nodup := nodup_sortDesc key (List.nodup_finRange n)
  have hmem : ∀ v : Fin n, v ∈ L := fun v => (mem_sortDesc key v _).mpr (List.mem_finRange v)
  { toFun := fun i => L[i.val]'(by omega)
    invFun := fun v =>
      let idx := indexOfIn v L (hmem v)
      ⟨idx.val.val, by have := idx.val.isLt; omega⟩
    left_inv := fun i => by
      apply Fin.ext
      dsimp
      let idx := indexOfIn (L[i.val]'(by omega)) L (hmem _)
      exact getElem_inj_of_nodup hnd idx.val.isLt (by omega) idx.property
    right_inv := fun v => by
      dsimp
      let idx := indexOfIn v L (hmem v)
      exact idx.property }

theorem sortBijection_desc {n : Nat} (key : Fin n → Nat) {i j : Fin n} (hij : i.val < j.val) :
    key ((sortBijection key).toFun j) ≤ key ((sortBijection key).toFun i) := by
  unfold sortBijection
  dsimp
  have hlen : (sortDesc key (List.finRange n)).length = n := by simp [length_sortDesc]
  exact isDesc_get_le (isDesc_sortDesc key (List.finRange n)) (by omega) (by omega) hij

theorem sortBijection_lt_of_key_gt {n : Nat} (key : Fin n → Nat) {u v : Fin n}
    (hgt : key v < key u) :
    ((sortBijection key).invFun u).val < ((sortBijection key).invFun v).val := by
  let e := sortBijection key
  by_cases hlt : (e.invFun u).val < (e.invFun v).val
  · exact hlt
  · exfalso
    by_cases heq : (e.invFun u).val = (e.invFun v).val
    · have hfin : e.invFun u = e.invFun v := Fin.ext heq
      have huv : u = v := by
        have := congrArg e.toFun hfin
        simpa [e.right_inv] using this
      subst huv
      omega
    · have hji : (e.invFun v).val < (e.invFun u).val := by omega
      have hle := sortBijection_desc key hji
      change key (e.toFun (e.invFun u)) ≤ key (e.toFun (e.invFun v)) at hle
      rw [e.right_inv, e.right_inv] at hle
      omega

theorem deg_relabel {n : Nat} (G : SimpleGraph n) (e : Bijection n) (i : Fin n) :
    deg (relabelGraph G e) i = deg G (e.toFun i) := by
  have hle1 : deg (relabelGraph G e) i ≤ deg G (e.toFun i) := by
    have hmap_nd : ((neighbors (relabelGraph G e) i).map e.toFun).Nodup := by
      have hfn : ∀ L : List (Fin n), L.Nodup → (L.map e.toFun).Nodup := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a as ih =>
          intro hnd
          have hpair := List.nodup_cons.mp hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hpair.2⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨b, hbs, hba⟩ := hm
          exact hpair.1 (e.toFun_inj hba ▸ hbs)
      exact hfn _ (nodup_neighbors _ i)
    have hsub : ∀ x, x ∈ (neighbors (relabelGraph G e) i).map e.toFun → x ∈ neighbors G (e.toFun i) := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [mem_neighbors] at hj ⊢
      exact hj
    have hle := nodup_length_le_of_subset hmap_nd hsub
    simpa [List.length_map, deg] using hle
  have hle2 : deg G (e.toFun i) ≤ deg (relabelGraph G e) i := by
    have hsub : ∀ x, x ∈ neighbors G (e.toFun i) → x ∈ (neighbors (relabelGraph G e) i).map e.toFun := by
      intro x hx
      rw [mem_neighbors] at hx
      rw [List.mem_map]
      refine ⟨e.invFun x, ?_, e.right_inv x⟩
      rw [mem_neighbors]
      change G.adj (e.toFun i) (e.toFun (e.invFun x)) = true
      rw [e.right_inv]
      exact hx
    have hle := nodup_length_le_of_subset (nodup_neighbors G (e.toFun i)) hsub
    simpa [List.length_map, deg] using hle
  omega

theorem backDeg_lt_deg_of_later_neighbor {n : Nat} {G : SimpleGraph n} {i j : Fin n}
    (hadj : G.adj i j = true) (hgt : i.val < j.val) : backDeg G i < deg G i := by
  have hjmem : j ∈ neighbors G i := mem_neighbors.mpr hadj
  have hsub : ∀ x, x ∈ backNeighbors G i → x ∈ eraseFirst j (neighbors G i) := by
    intro x hx
    rw [mem_backNeighbors] at hx
    have hne : x ≠ j := by
      intro h; subst h; omega
    exact mem_eraseFirst_of_ne hne (mem_neighbors.mpr hx.2)
  have hle := nodup_length_le_of_subset (nodup_backNeighbors G i) hsub
  have hlen := length_eraseFirst_of_mem hjmem
  unfold backDeg deg
  omega

/-! ### Connectivity & Vertex-Deletion Relations -/

def IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, reach G.adj u v = true

def adjMinus1 {n : Nat} (G : SimpleGraph n) (v : Fin n) (a b : Fin n) : Bool :=
  decide (a ≠ v) && decide (b ≠ v) && G.adj a b

theorem adjMinus1_symm {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    ∀ a b, adjMinus1 G v a b = adjMinus1 G v b a := by
  intro a b
  unfold adjMinus1
  rw [G.symm a b]
  cases decide (a ≠ v) <;> cases decide (b ≠ v) <;> cases G.adj b a <;> rfl

def adjMinus2 {n : Nat} (G : SimpleGraph n) (x y : Fin n) (a b : Fin n) : Bool :=
  decide (a ≠ x) && decide (a ≠ y) && decide (b ≠ x) && decide (b ≠ y) && G.adj a b

theorem adjMinus2_symm {n : Nat} (G : SimpleGraph n) (x y : Fin n) :
    ∀ a b, adjMinus2 G x y a b = adjMinus2 G x y b a := by
  intro a b
  unfold adjMinus2
  rw [G.symm a b]
  cases decide (a ≠ x) <;> cases decide (a ≠ y) <;>
    cases decide (b ≠ x) <;> cases decide (b ≠ y) <;> cases G.adj b a <;> rfl

def IsTwoConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ v a b : Fin n, a ≠ v → b ≠ v → reach (adjMinus1 G v) a b = true

/-! ### Theorem 6A: Non-Regular Connected Graphs Are `Δ`-Colorable -/

theorem brooks_nonregular_connected {n Δ : Nat} (G : SimpleGraph n)
    (hconn : IsConnected G) (hΔ : MaxDegLe G Δ)
    (r : Fin n) (hr : deg G r < Δ) : HasProperColoring G Δ := by
  let key : Fin n → Nat := fun v => bfsDistNat G.adj r v
  let e := sortBijection key
  let G' := relabelGraph G e
  have hbd : ∀ i : Fin n, backDeg G' i < Δ := by
    intro i
    let v := e.toFun i
    by_cases hvr : v = r
    · have h1 := backDeg_le_deg G' i
      have h2 : deg G' i = deg G r := by
        simpa [G', v, hvr] using deg_relabel G e i
      omega
    · obtain ⟨u, huv, hlt⟩ := bfsDistNat_lt_of_reach_ne (hconn r v) hvr
      have hinv_lt : (e.invFun v).val < (e.invFun u).val :=
        sortBijection_lt_of_key_gt key hlt
      have hi_eq : e.invFun v = i := e.left_inv i
      rw [hi_eq] at hinv_lt
      have hadj' : G'.adj i (e.invFun u) = true := by
        change G.adj (e.toFun i) (e.toFun (e.invFun u)) = true
        rw [e.right_inv]
        exact G.adj_symm huv
      have hblt := backDeg_lt_deg_of_later_neighbor hadj' hinv_lt
      have hdeg : deg G' i = deg G (e.toFun i) := deg_relabel G e i
      have hmax := hΔ (e.toFun i)
      omega
  let ⟨c, hc⟩ := sequentialGreedyColor G' hbd
  exact ⟨fun v => c (e.invFun v), properColoring_of_relabel hc⟩

/-! ### Theorem 6B: Brooks Cherry Reduction -/

def IsBrooksCherry {n : Nat} (G : SimpleGraph n) (x y z : Fin n) : Prop :=
  x ≠ y ∧ G.adj x z = true ∧ G.adj y z = true ∧ G.adj x y = false ∧
  ∀ v : Fin n, v ≠ x → v ≠ y → reach (adjMinus2 G x y) z v = true

theorem brooks_cherry_coloring {n Δ : Nat} (G : SimpleGraph n)
    (hΔ : MaxDegLe G Δ) (hΔpos : 0 < Δ)
    {x y z : Fin n} (hch : IsBrooksCherry G x y z) : HasProperColoring G Δ := by
  obtain ⟨hxy_ne, hxz, hyz, hxy_no, hconn2⟩ := hch
  have hzx_ne : z ≠ x := (G.adj_ne hxz).symm
  have hzy_ne : z ≠ y := (G.adj_ne hyz).symm
  have hn3 : 3 ≤ n := by
    have hnd : ([x, y, z] : List (Fin n)).Nodup := by
      simp [hxy_ne, hzx_ne.symm, hzy_ne.symm]
    have hle := nodup_length_le_of_subset hnd (fun a _ => List.mem_finRange a)
    simpa using hle
  let rel2 := adjMinus2 G x y
  let key : Fin n → Nat := fun v =>
    if v = x then n + 3
    else if v = y then n + 2
    else bfsDistNat rel2 z v
  have hkey_x : key x = n + 3 := by simp [key]
  have hkey_y : key y = n + 2 := by simp [key, hxy_ne.symm]
  have hkey_z : key z = 0 := by
    simp [key, hzx_ne, hzy_ne, bfsDistNat_root]
  have hkey_other_le : ∀ v : Fin n, v ≠ x → v ≠ y → key v ≤ n := by
    intro v hvx hvy
    have hr := hconn2 v hvx hvy
    obtain ⟨d, hd, hdn, _, _⟩ := bfsDist_some_of_reach hr
    simp [key, rel2, hvx, hvy, bfsDistNat, hd, hdn]
  have hkey_other_pos : ∀ v : Fin n, v ≠ x → v ≠ y → v ≠ z → 0 < key v := by
    intro v hvx hvy hvz
    have hr := hconn2 v hvx hvy
    obtain ⟨d, hd, _, _, _⟩ := bfsDist_some_of_reach hr
    have hpos : 0 < d := by
      by_cases h0 : d = 0
      · subst h0
        have := bfsDist_eq_zero_iff.mp hd
        exact False.elim (hvz this.symm)
      · omega
    simp [key, rel2, hvx, hvy, bfsDistNat, hd, hpos]
  let e := sortBijection key
  let G' := relabelGraph G e
  have hinv_x : e.invFun x = ⟨0, by omega⟩ := by
    apply Fin.ext
    dsimp
    by_cases h0 : (e.invFun x).val = 0
    · exact h0
    · exfalso
      have hpos : 0 < (e.invFun x).val := by omega
      let w := e.toFun ⟨0, by omega⟩
      have hle := sortBijection_desc key (i := ⟨0, by omega⟩) (j := e.invFun x) hpos
      change key (e.toFun (e.invFun x)) ≤ key w at hle
      rw [e.right_inv, hkey_x] at hle
      have hwx : w ≠ x := by
        intro hw
        have := congrArg e.invFun hw
        rw [e.left_inv] at this
        have hv := congrArg Fin.val this
        dsimp at hv; omega
      by_cases hwy : w = y
      · rw [hwy, hkey_y] at hle; omega
      · have hle2 := hkey_other_le w hwx hwy; omega
  have hinv_y : e.invFun y = ⟨1, by omega⟩ := by
    apply Fin.ext
    dsimp
    have hne0 : (e.invFun y).val ≠ 0 := by
      intro h0
      have hfin : e.invFun y = e.invFun x := by rw [hinv_x]; exact Fin.ext h0
      have := congrArg e.toFun hfin
      simp only [e.right_inv] at this
      exact hxy_ne this.symm
    by_cases h1 : (e.invFun y).val = 1
    · exact h1
    · exfalso
      have hgt1 : 1 < (e.invFun y).val := by omega
      let w := e.toFun ⟨1, by omega⟩
      have hle := sortBijection_desc key (i := ⟨1, by omega⟩) (j := e.invFun y) hgt1
      change key (e.toFun (e.invFun y)) ≤ key w at hle
      rw [e.right_inv, hkey_y] at hle
      have hwx : w ≠ x := by
        intro hw
        have := congrArg e.invFun hw
        rw [e.left_inv, hinv_x] at this
        have hv := congrArg Fin.val this
        dsimp at hv; omega
      have hwy : w ≠ y := by
        intro hw
        have := congrArg e.invFun hw
        rw [e.left_inv] at this
        have hv := congrArg Fin.val this
        dsimp at hv; omega
      have hle2 := hkey_other_le w hwx hwy
      omega
  have hinv_z : e.invFun z = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    dsimp
    by_cases hlast : (e.invFun z).val = n - 1
    · exact hlast
    · exfalso
      have hlt : (e.invFun z).val < n - 1 := by have := (e.invFun z).isLt; omega
      let w := e.toFun ⟨n - 1, by omega⟩
      have hle := sortBijection_desc key (i := e.invFun z) (j := ⟨n - 1, by omega⟩) hlt
      change key w ≤ key (e.toFun (e.invFun z)) at hle
      rw [e.right_inv, hkey_z] at hle
      have hwz : w ≠ z := by
        intro hw
        have := congrArg e.invFun hw
        rw [e.left_inv] at this
        have hv := congrArg Fin.val this
        dsimp at hv; omega
      by_cases hwx : w = x
      · rw [hwx, hkey_x] at hle; omega
      · by_cases hwy : w = y
        · rw [hwy, hkey_y] at hle; omega
        · have hpos := hkey_other_pos w hwx hwy hwz; omega
  have hto0 : e.toFun ⟨0, by omega⟩ = x := by rw [← hinv_x, e.right_inv]
  have hto1 : e.toFun ⟨1, by omega⟩ = y := by rw [← hinv_y, e.right_inv]
  have htolast : e.toFun ⟨n - 1, by omega⟩ = z := by rw [← hinv_z, e.right_inv]
  have h01' : G'.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = false := by
    change G.adj (e.toFun ⟨0, by omega⟩) (e.toFun ⟨1, by omega⟩) = false
    rw [hto0, hto1]; exact hxy_no
  have h0last' : G'.adj ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = true := by
    change G.adj (e.toFun ⟨n - 1, by omega⟩) (e.toFun ⟨0, by omega⟩) = true
    rw [htolast, hto0]; exact G.adj_symm hxz
  have h1last' : G'.adj ⟨n - 1, by omega⟩ ⟨1, by omega⟩ = true := by
    change G.adj (e.toFun ⟨n - 1, by omega⟩) (e.toFun ⟨1, by omega⟩) = true
    rw [htolast, hto1]; exact G.adj_symm hyz
  have hmid : ∀ i : Fin n, 2 ≤ i.val → i.val + 1 < n → backDeg G' i < Δ := by
    intro i h2i hin
    let v := e.toFun i
    have hvx : v ≠ x := by
      intro h; have := congrArg e.invFun h; rw [e.left_inv, hinv_x] at this
      have hv := congrArg Fin.val this; dsimp at hv; omega
    have hvy : v ≠ y := by
      intro h; have := congrArg e.invFun h; rw [e.left_inv, hinv_y] at this
      have hv := congrArg Fin.val this; dsimp at hv; omega
    have hvz : v ≠ z := by
      intro h; have := congrArg e.invFun h; rw [e.left_inv, hinv_z] at this
      have hv := congrArg Fin.val this; dsimp at hv; omega
    obtain ⟨u, huv2, hlt⟩ := bfsDistNat_lt_of_reach_ne (hconn2 v hvx hvy) hvz
    have hup := huv2
    simp only [adjMinus2, Bool.and_eq_true, decide_eq_true_eq] at hup
    have hux : u ≠ x := hup.1.1.1.1
    have huy : u ≠ y := hup.1.1.1.2
    have huvG : G.adj u v = true := hup.2
    have hkey_lt : key u < key v := by
      simp [key, rel2, hux, huy, hvx, hvy, hlt]
    have hinv_lt : (e.invFun v).val < (e.invFun u).val :=
      sortBijection_lt_of_key_gt key hkey_lt
    have hi_eq : e.invFun v = i := e.left_inv i
    rw [hi_eq] at hinv_lt
    have hadj' : G'.adj i (e.invFun u) = true := by
      change G.adj (e.toFun i) (e.toFun (e.invFun u)) = true
      rw [e.right_inv]; exact G.adj_symm huvG
    have hblt := backDeg_lt_deg_of_later_neighbor hadj' hinv_lt
    have hdeg : deg G' i = deg G (e.toFun i) := deg_relabel G e i
    have hmax := hΔ (e.toFun i)
    omega
  have hlast_deg : backDeg G' ⟨n - 1, by omega⟩ ≤ Δ := by
    have h1 := backDeg_le_deg G' ⟨n - 1, by omega⟩
    have h2 : deg G' ⟨n - 1, by omega⟩ = deg G (e.toFun ⟨n - 1, by omega⟩) :=
      deg_relabel G e ⟨n - 1, by omega⟩
    have h3 := hΔ (e.toFun ⟨n - 1, by omega⟩)
    omega
  let ⟨c, hc⟩ := sequentialGreedyWithCherry G' hΔpos hn3 h01' hmid hlast_deg h0last' h1last'
  exact ⟨fun v => c (e.invFun v), properColoring_of_relabel hc⟩

/-! ### Theorem 6C: Cut-Vertex Reduction (Zero Recursion!) -/

theorem color_induced_with_missing_neighbor {n Δ : Nat} (G : SimpleGraph n)
    (hΔ : MaxDegLe G Δ) (S : List (Fin n)) (hnd : S.Nodup)
    (v : Fin n) (hvS : v ∈ S) (w : Fin n) (hwS : w ∉ S) (hvw : G.adj v w = true)
    (hconnS : IsConnected (induceList G S)) :
    HasProperColoring (induceList G S) Δ := by
  let H := induceList G S
  have hΔH : MaxDegLe H Δ := by
    intro i
    have hmap_nd : ((neighbors H i).map (fun j => S.get j)).Nodup := by
      have hfn : ∀ L : List (Fin S.length), L.Nodup → (L.map (fun j => S.get j)).Nodup := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a as ih =>
          intro hL
          have hp := List.nodup_cons.mp hL
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hp.2⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨b, hbs, hba⟩ := hm
          have hab : b = a := Fin.ext (getElem_inj_of_nodup hnd b.isLt a.isLt hba)
          exact hp.1 (hab ▸ hbs)
      exact hfn _ (nodup_neighbors H i)
    have hsub : ∀ x, x ∈ (neighbors H i).map (fun j => S.get j) → x ∈ neighbors G (S.get i) := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [mem_neighbors] at hj ⊢
      exact hj
    have hle := nodup_length_le_of_subset hmap_nd hsub
    have hmax := hΔ (S.get i)
    simp only [List.length_map] at hle
    unfold deg at hmax ⊢
    omega
  let iv_pair := indexOfIn v S hvS
  let iv : Fin S.length := iv_pair.val
  have hiv_eq : S.get iv = v := iv_pair.property
  have hdeg_lt : deg H iv < Δ := by
    have hmap_nd : ((neighbors H iv).map (fun j => S.get j)).Nodup := by
      have hfn : ∀ L : List (Fin S.length), L.Nodup → (L.map (fun j => S.get j)).Nodup := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a as ih =>
          intro hL
          have hp := List.nodup_cons.mp hL
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hp.2⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨b, hbs, hba⟩ := hm
          have hab : b = a := Fin.ext (getElem_inj_of_nodup hnd b.isLt a.isLt hba)
          exact hp.1 (hab ▸ hbs)
      exact hfn _ (nodup_neighbors H iv)
    have hwmem : w ∈ neighbors G v := mem_neighbors.mpr hvw
    have hsub : ∀ x, x ∈ (neighbors H iv).map (fun j => S.get j) →
        x ∈ eraseFirst w (neighbors G v) := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hne : S.get j ≠ w := fun heq => hwS (heq ▸ List.getElem_mem _)
      apply mem_eraseFirst_of_ne hne
      rw [mem_neighbors] at hj ⊢
      rw [← hiv_eq]
      exact hj
    have hle := nodup_length_le_of_subset hmap_nd hsub
    have hlen := length_eraseFirst_of_mem hwmem
    have hmax := hΔ v
    simp only [List.length_map] at hle
    unfold deg at hmax ⊢
    omega
  exact brooks_nonregular_connected H hconnS hΔH iv hdeg_lt

theorem walk_to_v_first_hit {n : Nat} {G : SimpleGraph n} {v : Fin n} :
    ∀ {u : Fin n} {l : Nat}, Walk G.adj u v l → u ≠ v →
      ∃ y : Fin n, y ≠ v ∧ G.adj y v = true ∧ reach (adjMinus1 G v) u y = true
  | _, 0, .nil _, hne => False.elim (hne rfl)
  | u, _ + 1, @Walk.cons _ _ _ b _ _ hub rest, hne =>
    if hbv : b = v then
      ⟨u, hne, hbv ▸ hub, reach_refl (adjMinus1 G v) u⟩
    else
      let ⟨y, hyv, hyv_adj, hby⟩ := walk_to_v_first_hit rest hbv
      have hub1 : adjMinus1 G v u b = true := by
        simp [adjMinus1, hne, hbv, hub]
      ⟨y, hyv, hyv_adj, reach_trans (reach_of_walk (Walk.cons hub1 (Walk.nil b))) hby⟩

theorem walk_mapRel_toList {n : Nat} {rel1 rel2 : Fin n → Fin n → Bool}
    (himp : ∀ a b, rel1 a b = true → rel2 a b = true)
    {u v : Fin n} {l : Nat} (w : Walk rel1 u v l) :
    (w.mapRel himp).toList = w.toList := by
  induction w with
  | nil _ => rfl
  | cons _ _ ih => simp [Walk.mapRel, Walk.toList, ih]

theorem reach_induce_of_subset_walk {n : Nat} (G : SimpleGraph n) (S : List (Fin n))
    (hnd : S.Nodup) {u v : Fin n} {l : Nat} (w : Walk G.adj u v l)
    (hsub : ∀ x, x ∈ w.toList → x ∈ S)
    (iu iv : Fin S.length) (hu : S.get iu = u) (hv : S.get iv = v) :
    reach (induceList G S).adj iu iv = true := by
  induction w generalizing iu with
  | nil x =>
    have hiu : iu = iv := Fin.ext (getElem_inj_of_nodup hnd iu.isLt iv.isLt (hu.trans hv.symm))
    subst hiu
    exact reach_refl _ iu
  | @cons a b d m hab rest ih =>
    have hbS : b ∈ S := hsub b (List.Mem.tail _ rest.head_mem_toList)
    let ibp := indexOfIn b S hbS
    let ib : Fin S.length := ibp.val
    have hib : S.get ib = b := ibp.property
    have hstep : (induceList G S).adj iu ib = true := by
      change G.adj (S.get iu) (S.get ib) = true
      rw [hu, hib]; exact hab
    have hrest : reach (induceList G S).adj ib iv = true :=
      ih (fun x hx => hsub x (List.Mem.tail _ hx)) ib hib hv
    exact reach_trans (reach_of_walk (Walk.cons hstep (Walk.nil ib))) hrest

/-- **THEOREM 6C (Constructive Cut-Vertex Reduction):**
    Every connected graph with `MaxDegLe G Δ` possessing a cut-vertex `v` has
    a constructive proper `Δ`-coloring. -/
theorem brooks_cut_vertex_reduction {n Δ : Nat} (G : SimpleGraph n)
    (hconn : IsConnected G) (hΔ : MaxDegLe G Δ)
    (v a b : Fin n) (hav : a ≠ v) (hbv : b ≠ v)
    (hdisc : reach (adjMinus1 G v) a b = false) :
    HasProperColoring G Δ := by
  let inA (u : Fin n) : Bool := decide (u = v) || reach (adjMinus1 G v) a u
  let inB (u : Fin n) : Bool := decide (u = v) || !reach (adjMinus1 G v) a u
  let SA : List (Fin n) := (List.finRange n).filter inA
  let SB : List (Fin n) := (List.finRange n).filter inB
  have hndA : SA.Nodup := (List.nodup_finRange n).filter _
  have hndB : SB.Nodup := (List.nodup_finRange n).filter _
  have hvA : v ∈ SA := by simp [SA, inA]
  have hvB : v ∈ SB := by simp [SB, inB]
  -- Every vertex in G - v with reach a u = true has a walk in G - v to a!
  -- Also find neighbors yA ∈ SA \ {v} and yB ∈ SB \ {v} of v:
  let ⟨_, ⟨wa, _⟩⟩ := extractWalk G.adj n a v (hconn a v)
  obtain ⟨yA, hyAv, hyA_adj, hayA⟩ := walk_to_v_first_hit wa hav
  let ⟨_, ⟨wb, _⟩⟩ := extractWalk G.adj n b v (hconn b v)
  obtain ⟨yB, hyBv, hyB_adj, hbyB⟩ := walk_to_v_first_hit wb hbv
  have hayB_false : reach (adjMinus1 G v) a yB = false := by
    cases hr : reach (adjMinus1 G v) a yB with
    | false => rfl
    | true =>
      have hyBb : reach (adjMinus1 G v) yB b = true :=
        reach_symm (adjMinus1_symm G v) hbyB
      have hab := reach_trans hr hyBb
      rw [hdisc] at hab
      exact False.elim (Bool.false_ne_true hab)
  have hyA_in_A : yA ∈ SA := by simp [SA, inA, hayA]
  have hyA_not_B : yA ∉ SB := by
    simp [SB, inB, hyAv, hayA]
  have hyB_not_A : yB ∉ SA := by
    simp [SA, inA, hyBv, hayB_false]
  -- Connectivity of SA: every vertex in SA reaches v inside SA!
  have hconnA : IsConnected (induceList G SA) := by
    let ivp := indexOfIn v SA hvA
    let iv : Fin SA.length := ivp.val
    have hiv : SA.get iv = v := ivp.property
    let iyAp := indexOfIn yA SA hyA_in_A
    let iyA : Fin SA.length := iyAp.val
    have hiyA : SA.get iyA = yA := iyAp.property
    have hto_v : ∀ i : Fin SA.length, reach (induceList G SA).adj i iv = true := by
      intro i
      let u := SA.get i
      by_cases huv : u = v
      · have heq : i = iv := Fin.ext (getElem_inj_of_nodup hndA i.isLt iv.isLt (huv.trans hiv.symm))
        subst heq; exact reach_refl _ iv
      · have huSA : u ∈ SA := List.getElem_mem _
        simp only [SA, inA, List.mem_filter, List.mem_finRange, true_and,
          Bool.or_eq_true, decide_eq_true_eq, huv, false_or] at huSA
        have huyA : reach (adjMinus1 G v) u yA = true :=
          reach_trans (reach_symm (adjMinus1_symm G v) huSA) hayA
        let ⟨_, ⟨w1, _⟩⟩ := extractWalk (adjMinus1 G v) n u yA huyA
        have himp : ∀ p q, adjMinus1 G v p q = true → G.adj p q = true :=
          fun _ _ h => (Bool.and_eq_true _ _).mp h |>.2
        let wG : Walk G.adj u yA _ := w1.mapRel himp
        -- Every vertex on w1 is reachable from a in G - v, so lies in SA!
        have hw1_sub : ∀ {p q : Fin n} {m : Nat} (pw : Walk (adjMinus1 G v) p q m),
            reach (adjMinus1 G v) a p = true →
            ∀ x, x ∈ pw.toList → x ∈ SA := by
          intro p q m pw
          induction pw with
          | nil z =>
            intro hap x hx
            have hxz : x = z := by simpa [Walk.toList] using hx
            subst hxz; simp [SA, inA, hap]
          | @cons p1 p2 p3 _ h12 _ ih =>
            intro hap1 x hx
            cases hx with
            | head => simp [SA, inA, hap1]
            | tail _ hmem => exact ih (reach_step hap1 h12) x hmem
        have hwG_sub : ∀ x, x ∈ wG.toList → x ∈ SA := by
          intro x hx
          rw [walk_mapRel_toList himp w1] at hx
          exact hw1_sub w1 huSA x hx
        have hreach_y : reach (induceList G SA).adj i iyA = true :=
          reach_induce_of_subset_walk G SA hndA wG hwG_sub i iyA rfl hiyA
        have hedge : (induceList G SA).adj iyA iv = true := by
          change G.adj (SA.get iyA) (SA.get iv) = true
          rw [hiyA, hiv]; exact hyA_adj
        exact reach_step hreach_y hedge
    intro i j
    exact reach_trans (hto_v i) (reach_symm (induceList G SA).symm (hto_v j))
  -- Connectivity of SB: every vertex in SB reaches v inside SB!
  have hconnB : IsConnected (induceList G SB) := by
    let ivp := indexOfIn v SB hvB
    let iv : Fin SB.length := ivp.val
    have hiv : SB.get iv = v := ivp.property
    have hto_v : ∀ i : Fin SB.length, reach (induceList G SB).adj i iv = true := by
      intro i
      let u := SB.get i
      by_cases huv : u = v
      · have heq : i = iv := Fin.ext (getElem_inj_of_nodup hndB i.isLt iv.isLt (huv.trans hiv.symm))
        subst heq; exact reach_refl _ iv
      · have huSB : u ∈ SB := List.getElem_mem _
        simp only [SB, inB, List.mem_filter, List.mem_finRange, true_and,
          Bool.or_eq_true, decide_eq_true_eq, huv, false_or, Bool.not_eq_true'] at huSB
        let ⟨_, ⟨wu, _⟩⟩ := extractWalk G.adj n u v (hconn u v)
        obtain ⟨y, hyv, hyv_adj, huy⟩ := walk_to_v_first_hit wu huv
        let ⟨_, ⟨w1, _⟩⟩ := extractWalk (adjMinus1 G v) n u y huy
        have himp : ∀ p q, adjMinus1 G v p q = true → G.adj p q = true :=
          fun _ _ h => (Bool.and_eq_true _ _).mp h |>.2
        let wG : Walk G.adj u y _ := w1.mapRel himp
        have hw1_sub : ∀ {p q : Fin n} {m : Nat} (pw : Walk (adjMinus1 G v) p q m),
            reach (adjMinus1 G v) a p = false →
            ∀ x, x ∈ pw.toList → x ∈ SB := by
          intro p q m pw
          induction pw with
          | nil z =>
            intro hap x hx
            have hxz : x = z := by simpa [Walk.toList] using hx
            subst hxz; simp [SB, inB, hap]
          | @cons p1 p2 p3 _ h12 _ ih =>
            intro hap1 x hx
            have hap2 : reach (adjMinus1 G v) a p2 = false := by
              cases hr : reach (adjMinus1 G v) a p2 with
              | false => rfl
              | true =>
                have h21 : adjMinus1 G v p2 p1 = true := by rw [adjMinus1_symm]; exact h12
                have h1 := reach_step hr h21
                rw [hap1] at h1
                exact False.elim (Bool.false_ne_true h1)
            cases hx with
            | head => simp [SB, inB, hap1]
            | tail _ hmem => exact ih hap2 x hmem
        have hySB : y ∈ SB := hw1_sub w1 huSB y w1.end_mem_toList
        let iyp := indexOfIn y SB hySB
        let iy : Fin SB.length := iyp.val
        have hiy : SB.get iy = y := iyp.property
        have hwG_sub : ∀ x, x ∈ wG.toList → x ∈ SB := by
          intro x hx
          rw [walk_mapRel_toList himp w1] at hx
          exact hw1_sub w1 huSB x hx
        have hreach_y : reach (induceList G SB).adj i iy = true :=
          reach_induce_of_subset_walk G SB hndB wG hwG_sub i iy rfl hiy
        have hedge : (induceList G SB).adj iy iv = true := by
          change G.adj (SB.get iy) (SB.get iv) = true
          rw [hiy, hiv]; exact hyv_adj
        exact reach_step hreach_y hedge
    intro i j
    exact reach_trans (hto_v i) (reach_symm (induceList G SB).symm (hto_v j))
  -- Color SA and SB independently using Theorem 6A!
  obtain ⟨cA, hcA⟩ := color_induced_with_missing_neighbor G hΔ SA hndA v hvA yB hyB_not_A (G.adj_symm hyB_adj) hconnA
  obtain ⟨cB, hcB⟩ := color_induced_with_missing_neighbor G hΔ SB hndB v hvB yA hyA_not_B (G.adj_symm hyA_adj) hconnB
  let ivA_p := indexOfIn v SA hvA
  let ivA : Fin SA.length := ivA_p.val
  let ivB_p := indexOfIn v SB hvB
  let ivB : Fin SB.length := ivB_p.val
  let colVA : Fin Δ := cA ivA
  let colVB : Fin Δ := cB ivB
  let cB' : Fin SB.length → Fin Δ := fun j => swapTwo colVB colVA (cB j)
  have hcB' : IsProperColoring (induceList G SB) cB' := by
    intro i j hij heq
    exact hcB i j hij (swapTwo_inj heq)
  have hcB'_v : cB' ivB = colVA := by
    simp [cB', colVB, swapTwo]
  -- Glue cA and cB' across v!
  let col : Fin n → Fin Δ := fun u =>
    if hu : u ∈ SA then
      cA (indexOfIn u SA hu).val
    else
      have huB : u ∈ SB := by
        simp only [SA, inA, List.mem_filter, List.mem_finRange, true_and,
          Bool.or_eq_true, decide_eq_true_eq, not_or] at hu
        have hfalse : reach (adjMinus1 G v) a u = false := Bool.eq_false_iff.mpr hu.2
        simp [SB, inB, hfalse]
      cB' (indexOfIn u SB huB).val
  refine ⟨col, ?_⟩
  have hcol_v_B : col v = cB' ivB := by
    simp only [col, hvA, dite_true]
    rw [hcB'_v]
  intro u w huw
  by_cases huA : u ∈ SA <;> by_cases hwA : w ∈ SA
  · simp only [col, huA, hwA, dite_true]
    let iu_p := indexOfIn u SA huA
    let iw_p := indexOfIn w SA hwA
    apply hcA iu_p.val iw_p.val
    change G.adj (SA.get iu_p.val) (SA.get iw_p.val) = true
    rw [iu_p.property, iw_p.property]
    exact huw
  · -- u ∈ SA and w ∉ SA ⟹ u MUST be v!
    have huv : u = v := by
      by_cases h : u = v
      · exact h
      · exfalso
        have hwv : w ≠ v := fun hEq => hwA (hEq ▸ hvA)
        simp only [SA, inA, List.mem_filter, List.mem_finRange, true_and,
          Bool.or_eq_true, decide_eq_true_eq, h, false_or] at huA
        have huw1 : adjMinus1 G v u w = true := by simp [adjMinus1, h, hwv, huw]
        have haw : reach (adjMinus1 G v) a w = true := reach_step huA huw1
        exact hwA (by simp [SA, inA, haw])
    subst huv
    rw [hcol_v_B]
    simp only [col, hwA, dite_false]
    have hwB : w ∈ SB := by
      simp only [SA, inA, List.mem_filter, List.mem_finRange, true_and,
        Bool.or_eq_true, decide_eq_true_eq, not_or] at hwA
      have hf : reach (adjMinus1 G u) a w = false := Bool.eq_false_iff.mpr hwA.2
      simp [SB, inB, hf]
    let iw_p := indexOfIn w SB hwB
    apply hcB' ivB iw_p.val
    change G.adj (SB.get ivB) (SB.get iw_p.val) = true
    rw [ivB_p.property, iw_p.property]
    exact huw
  · -- u ∉ SA and w ∈ SA ⟹ w MUST be v!
    have hwv : w = v := by
      by_cases h : w = v
      · exact h
      · exfalso
        have huv : u ≠ v := fun hEq => huA (hEq ▸ hvA)
        simp only [SA, inA, List.mem_filter, List.mem_finRange, true_and,
          Bool.or_eq_true, decide_eq_true_eq, h, false_or] at hwA
        have hwu1 : adjMinus1 G v w u = true := by simp [adjMinus1, h, huv, G.adj_symm huw]
        have hau : reach (adjMinus1 G v) a u = true := reach_step hwA hwu1
        exact huA (by simp [SA, inA, hau])
    subst hwv
    rw [hcol_v_B]
    simp only [col, huA, dite_false]
    have huB : u ∈ SB := by
      simp only [SA, inA, List.mem_filter, List.mem_finRange, true_and,
        Bool.or_eq_true, decide_eq_true_eq, not_or] at huA
      have hf : reach (adjMinus1 G w) a u = false := Bool.eq_false_iff.mpr huA.2
      simp [SB, inB, hf]
    let iu_p := indexOfIn u SB huB
    apply hcB' iu_p.val ivB
    change G.adj (SB.get iu_p.val) (SB.get ivB) = true
    rw [iu_p.property, ivB_p.property]
    exact huw
  · -- Neither in SA ⟹ both in SB!
    simp only [col, huA, hwA, dite_false]
    have huB : u ∈ SB := by
      simp only [SA, inA, List.mem_filter, List.mem_finRange, true_and,
        Bool.or_eq_true, decide_eq_true_eq, not_or] at huA
      have hf : reach (adjMinus1 G v) a u = false := Bool.eq_false_iff.mpr huA.2
      simp [SB, inB, hf]
    have hwB : w ∈ SB := by
      simp only [SA, inA, List.mem_filter, List.mem_finRange, true_and,
        Bool.or_eq_true, decide_eq_true_eq, not_or] at hwA
      have hf : reach (adjMinus1 G v) a w = false := Bool.eq_false_iff.mpr hwA.2
      simp [SB, inB, hf]
    let iu_p := indexOfIn u SB huB
    let iw_p := indexOfIn w SB hwB
    apply hcB' iu_p.val iw_p.val
    change G.adj (SB.get iu_p.val) (SB.get iw_p.val) = true
    rw [iu_p.property, iw_p.property]
    exact huw

/-! ### Theorem 6D: Minimal-Component Brooks Cherry Existence in 2-Connected `Δ`-Regular Graphs -/

/-- Constructive list argmin over a nonempty list. -/
def listArgMin {α : Type} (score : α → Nat) : (L : List α) → L ≠ [] →
    { x : α // x ∈ L ∧ ∀ y ∈ L, score x ≤ score y }
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨a, List.Mem.head _, fun y hy => by
      simp at hy; subst hy; exact Nat.le_refl _⟩
  | a :: b :: rest, _ =>
    let ⟨m, hm_mem, hm_min⟩ := listArgMin score (b :: rest) (by simp)
    if hle : score a ≤ score m then
      ⟨a, List.Mem.head _, fun y hy => by
        cases hy with
        | head => exact Nat.le_refl _
        | tail _ htail => exact Nat.le_trans hle (hm_min y htail)⟩
    else
      ⟨m, List.Mem.tail _ hm_mem, fun y hy => by
        cases hy with
        | head => omega
        | tail _ htail => exact hm_min y htail⟩

/-- Connected component of `s` in `G - {a, c}` (restricted to `V \ {a, c}`). -/
def comp2 {n : Nat} (G : SimpleGraph n) (a c s : Fin n) (u : Fin n) : Bool :=
  decide (u ≠ a) && decide (u ≠ c) && reach (adjMinus2 G a c) s u

theorem comp2_edge_closed {n : Nat} {G : SimpleGraph n} {a c s u v : Fin n}
    (hu : comp2 G a c s u = true) (huv : G.adj u v = true)
    (hva : v ≠ a) (hvc : v ≠ c) : comp2 G a c s v = true := by
  simp only [comp2, Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
  have huv2 : adjMinus2 G a c u v = true := by
    simp [adjMinus2, hu.1.1, hu.1.2, hva, hvc, huv]
  exact ⟨⟨hva, hvc⟩, reach_step hu.2 huv2⟩

/-- Walk-exit lemma: if a walk starts in a set `K` (`K u = true`) and ends outside `K`
    (`K v = false`), there is an edge `(x, y)` on the walk with `K x = true` and `K y = false`. -/
theorem walk_first_exit {n : Nat} {rel : Fin n → Fin n → Bool} {K : Fin n → Bool} :
    ∀ {u v : Fin n} {l : Nat}, Walk rel u v l → K u = true → K v = false →
      ∃ x y : Fin n, K x = true ∧ K y = false ∧ rel x y = true
  | _, _, 0, .nil _, hu, hv => by rw [hu] at hv; exact False.elim (Bool.false_ne_true hv.symm)
  | u, _, _ + 1, @Walk.cons _ _ _ b _ _ hub rest, hu, hv =>
    match hb : K b with
    | false => ⟨u, b, hu, hb, hub⟩
    | true => walk_first_exit rest hb hv

/-- Shortcut lemma: if `K1, K2` are disjoint sets inside `V \ {a}` whose only exits in `G - a`
    go to `c1 ∉ K1 ∪ K2` and `c2 ∉ K1 ∪ K2` respectively, then any walk in `G - a` between
    two vertices outside `K1 ∪ K2` yields a walk avoiding `K1 ∪ K2` (hence avoiding `x ∈ K1, y ∈ K2`). -/
theorem shortcut_avoid_K1_K2 {n : Nat} {G : SimpleGraph n} {a c1 c2 x y : Fin n}
    {K1 K2 : Fin n → Bool}
    (hxa : x ≠ a) (hya : y ≠ a)
    (hxK1 : K1 x = true) (hyK2 : K2 y = true)
    (hc1_not : K1 c1 = false ∧ K2 c1 = false ∧ c1 ≠ a)
    (hc2_not : K1 c2 = false ∧ K2 c2 = false ∧ c2 ≠ a)
    (hexit1 : ∀ u v, K1 u = true → G.adj u v = true → v ≠ a → K1 v = false → v = c1)
    (hexit2 : ∀ u v, K2 u = true → G.adj u v = true → v ≠ a → K2 v = false → v = c2) :
    ∀ (fuel : Nat) {u v : Fin n} {l : Nat}, l ≤ fuel →
      Walk (adjMinus1 G a) u v l →
      K1 u = false → K2 u = false → K1 v = false → K2 v = false →
      reach (adjMinus2 G x y) u v = true
  | 0, _, _, _, hle, .nil u, _, _, _, _ => reach_refl _ u
  | 0, _, _, _ + 1, hle, .cons _ _, _, _, _, _ => False.elim (by omega)
  | fuel + 1, _, _, 0, _, .nil u, _, _, _, _ => reach_refl _ u
  | fuel + 1, u, v, m + 1, hle, @Walk.cons _ _ _ b _ _ hub rest, hu1, hu2, hv1, hv2 => by
    have hub_p := hub
    simp only [adjMinus1, Bool.and_eq_true, decide_eq_true_eq] at hub_p
    have hua : u ≠ a := hub_p.1.1
    have hba : b ≠ a := hub_p.1.2
    have hubG : G.adj u b = true := hub_p.2
    have hux : u ≠ x := fun h => by rw [h, hxK1] at hu1; exact Bool.false_ne_true hu1.symm
    have huy : u ≠ y := fun h => by rw [h, hyK2] at hu2; exact Bool.false_ne_true hu2.symm
    cases hb1 : K1 b with
    | true =>
      -- Entering K1 from u ∉ K1 ⟹ u = c1! Find first exit of `rest` from K1!
      have huc1 : u = c1 := hexit1 b u hb1 (G.adj_symm hubG) hua hu1
      -- Extract suffix of `rest` from the first vertex outside K1 (which MUST be c1 = u)!
      have hexit_suffix : ∀ {p q : Fin n} {r : Nat} (pw : Walk (adjMinus1 G a) p q r),
          K1 p = true → K1 q = false →
          ∃ r' : Nat, r' < r + 1 ∧ Nonempty (Walk (adjMinus1 G a) c1 q r') := by
        intro p q r pw
        induction pw with
        | nil z => intro hp hq; rw [hp] at hq; exact False.elim (Bool.false_ne_true hq.symm)
        | @cons p1 p2 p3 r1 h12 rest1 ih =>
          intro hp1 hq
          cases hp2 : K1 p2 with
          | false =>
            have h12p := h12
            simp only [adjMinus1, Bool.and_eq_true, decide_eq_true_eq] at h12p
            have hp2c1 : p2 = c1 := hexit1 p1 p2 hp1 h12p.2 h12p.1.2 hp2
            subst hp2c1
            exact ⟨r1, by omega, ⟨rest1⟩⟩
          | true =>
            obtain ⟨r', hr', ⟨w'⟩⟩ := ih hp2 hq
            exact ⟨r', by omega, ⟨w'⟩⟩
      obtain ⟨r', hr', ⟨w'⟩⟩ := hexit_suffix rest hb1 hv1
      subst huc1
      exact shortcut_avoid_K1_K2 hxa hya hxK1 hyK2 hc1_not hc2_not hexit1 hexit2
        fuel (by omega) w' hu1 hu2 hv1 hv2
    | false =>
      cases hb2 : K2 b with
      | true =>
        -- Entering K2 from u ∉ K2 ⟹ u = c2!
        have huc2 : u = c2 := hexit2 b u hb2 (G.adj_symm hubG) hua hu2
        have hexit_suffix : ∀ {p q : Fin n} {r : Nat} (pw : Walk (adjMinus1 G a) p q r),
            K2 p = true → K2 q = false →
            ∃ r' : Nat, r' < r + 1 ∧ Nonempty (Walk (adjMinus1 G a) c2 q r') := by
          intro p q r pw
          induction pw with
          | nil z => intro hp hq; rw [hp] at hq; exact False.elim (Bool.false_ne_true hq.symm)
          | @cons p1 p2 p3 r1 h12 rest1 ih =>
            intro hp1 hq
            cases hp2 : K2 p2 with
            | false =>
              have h12p := h12
              simp only [adjMinus1, Bool.and_eq_true, decide_eq_true_eq] at h12p
              have hp2c2 : p2 = c2 := hexit2 p1 p2 hp1 h12p.2 h12p.1.2 hp2
              subst hp2c2
              exact ⟨r1, by omega, ⟨rest1⟩⟩
            | true =>
              obtain ⟨r', hr', ⟨w'⟩⟩ := ih hp2 hq
              exact ⟨r', by omega, ⟨w'⟩⟩
        obtain ⟨r', hr', ⟨w'⟩⟩ := hexit_suffix rest hb2 hv2
        subst huc2
        exact shortcut_avoid_K1_K2 hxa hya hxK1 hyK2 hc1_not hc2_not hexit1 hexit2
          fuel (by omega) w' hu1 hu2 hv1 hv2
      | false =>
        have hbx : b ≠ x := fun h => by rw [h, hxK1] at hb1; exact Bool.false_ne_true hb1.symm
        have hby : b ≠ y := fun h => by rw [h, hyK2] at hb2; exact Bool.false_ne_true hb2.symm
        have hstep : adjMinus2 G x y u b = true := by
          simp [adjMinus2, hux, huy, hbx, hby, hubG]
        have hrest := shortcut_avoid_K1_K2 hxa hya hxK1 hyK2 hc1_not hc2_not hexit1 hexit2
          fuel (by omega) rest hb1 hb2 hv1 hv2
        exact reach_trans (reach_of_walk (Walk.cons hstep (Walk.nil b))) hrest

/-- Every vertex in `K` avoiding `x` that reaches `c` in `G - {a, x}` actually reaches `c`
    inside `(K \ {x}) ∪ {c}`, hence avoids any `y ∉ K ∪ {c}`! -/
theorem walk_inside_K_to_c {n : Nat} {G : SimpleGraph n} {a c x y : Fin n}
    {K : Fin n → Bool}
    (hyK : K y = false) (hyc : y ≠ c) (hxc : x ≠ c)
    (hexit : ∀ u v, K u = true → G.adj u v = true → v ≠ a → K v = false → v = c) :
    ∀ {u : Fin n} {l : Nat}, Walk (adjMinus2 G a x) u c l →
      K u = true → u ≠ x → reach (adjMinus2 G x y) u c = true
  | u, 0, .nil _, huK, hux => by exact reach_refl _ u
  | u, _ + 1, @Walk.cons _ _ _ b _ _ hub rest, huK, hux => by
    have hub_p := hub
    simp only [adjMinus2, Bool.and_eq_true, decide_eq_true_eq] at hub_p
    have hba : b ≠ a := hub_p.1.1.2
    have hbx : b ≠ x := hub_p.1.2
    have hubG : G.adj u b = true := hub_p.2
    have huy : u ≠ y := fun h => by rw [h, hyK] at huK; exact Bool.false_ne_true huK
    cases hbK : K b with
    | false =>
      have hbc : b = c := hexit u b huK hubG hba hbK
      subst hbc
      have hstep : adjMinus2 G x y u b = true := by
        simp [adjMinus2, hux, huy, hxc.symm, hyc.symm, hubG]
      exact reach_of_walk (Walk.cons hstep (Walk.nil b))
    | true =>
      have hby : b ≠ y := fun h => by rw [h, hyK] at hbK; exact Bool.false_ne_true hbK
      have hstep : adjMinus2 G x y u b = true := by
        simp [adjMinus2, hux, huy, hbx, hby, hubG]
      exact reach_trans (reach_of_walk (Walk.cons hstep (Walk.nil b)))
        (walk_inside_K_to_c hyK hyc hxc hexit rest hbK hbx)

/-- Find a vertex at BFS distance 2 from `u0` given any vertex at distance `≥ 2`. -/
theorem find_dist_two {n : Nat} {G : SimpleGraph n} {u0 : Fin n} :
    ∀ (fuel : Nat) (v : Fin n) (d : Nat), d ≤ fuel → 2 ≤ d →
      bfsDist G.adj u0 v = some d →
      ∃ y : Fin n, bfsDist G.adj u0 y = some 2 := by
  intro fuel
  induction fuel with
  | zero => intro _ d hle h2 _; omega
  | succ fuel ih =>
    intro v d hle h2 hd
    by_cases hd2 : d = 2
    · subst hd2; exact ⟨v, hd⟩
    · obtain ⟨w, hwv, dw, hdw, hdw_lt⟩ := bfsDist_pred_exists hd (by omega)
      have hdw_eq : dw = d - 1 := by
        obtain ⟨_, _, hrw, _⟩ := findMinDistAux_spec n 0 dw hdw
        obtain ⟨_, _, _, hmin⟩ := findMinDistAux_spec n 0 d hd
        by_cases hlt : dw + 1 < d
        · exfalso
          have hrv : reachStep G.adj (dw + 1) u0 v = true := reachStep_step hrw hwv
          have hf := hmin (dw + 1) (Nat.zero_le _) hlt
          rw [hf] at hrv
          exact Bool.false_ne_true hrv
        · omega
      exact ih w dw (by omega) (by omega) hdw

/-- Helper: a vertex of degree `≥ 3` always has a neighbor distinct from any two given vertices. -/
theorem exists_third_neighbor {n : Nat} {G : SimpleGraph n} {a x y : Fin n}
    (hdeg : 3 ≤ deg G a) : ∃ w : Fin n, G.adj a w = true ∧ w ≠ x ∧ w ≠ y := by
  have hlt : ([x, y] : List (Fin n)).length < (neighbors G a).length := by
    unfold deg at hdeg; simp; omega
  let res := pickNotIn (neighbors G a) [x, y] (nodup_neighbors G a) hlt
  have hmem : G.adj a res.val = true := mem_neighbors.mp res.property.1
  have hnot := res.property.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
  exact ⟨res.val, hmem, hnot.1, hnot.2⟩

/-- Helper: all ordered pairs on `Fin n` (local copy to avoid extra import). -/
def finPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))

theorem mem_finPairs {n : Nat} (u v : Fin n) : (u, v) ∈ finPairs n := by
  simp [finPairs]

/-- Decidable check that `(c, s)` defines a proper nonempty component of `G - {a, c}`. -/
def isValidSep {n : Nat} (G : SimpleGraph n) (a : Fin n) (p : Fin n × Fin n) : Bool :=
  decide (p.1 ≠ a) && decide (p.2 ≠ a) && decide (p.2 ≠ p.1) &&
    (List.finRange n).any (fun t => decide (t ≠ a) && decide (t ≠ p.1) && !comp2 G a p.1 p.2 t)

/-- **THEOREM 6D (Brooks Cherry Existence in 2-Connected `Δ`-Regular Graphs, `Δ ≥ 3`):**
    Every 2-connected, `Δ`-regular (`Δ ≥ 3`), non-complete finite graph contains a
    Brooks cherry `(x, y, z)`. -/
theorem brooks_two_connected_has_cherry {n Δ : Nat} (G : SimpleGraph n)
    (hconn : IsConnected G) (h2conn : IsTwoConnected G)
    (hreg : ∀ v : Fin n, deg G v = Δ) (hΔ3 : 3 ≤ Δ)
    (hnotK : ∃ u0 v0 : Fin n, u0 ≠ v0 ∧ G.adj u0 v0 = false) :
    ∃ x y z : Fin n, IsBrooksCherry G x y z := by
  -- Check decidably whether there exists any 2-cut `(a, c)` separating some `(s, t)`!
  match hcut : (List.finRange n).find? (fun a => (finPairs n).any (isValidSep G a)) with
  | none =>
    -- G is 3-connected! Use a distance-2 pair (u0, y) with common neighbor z!
    have h3conn : ∀ a c s t : Fin n, a ≠ c → s ≠ a → s ≠ c → t ≠ a → t ≠ c →
        reach (adjMinus2 G a c) s t = true := by
      intro a c s t hac hsa hsc hta htc
      cases hr : reach (adjMinus2 G a c) s t with
      | true => rfl
      | false =>
        exfalso
        have hf := List.find?_eq_none.mp hcut a (List.mem_finRange a)
        have hany : (finPairs n).any (isValidSep G a) = true := by
          rw [List.any_eq_true]
          refine ⟨(c, s), mem_finPairs c s, ?_⟩
          simp only [isValidSep, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
          refine ⟨⟨⟨hac.symm, hsa⟩, hsc⟩, t, List.mem_finRange t, ?_⟩
          simp [comp2, hta, htc, hr]
        rw [hany] at hf
        exact hf rfl
    obtain ⟨u0, v0, huv0, hno_uv0⟩ := hnotK
    obtain ⟨d, hd, hdn, hrd, hmin⟩ := bfsDist_some_of_reach (hconn u0 v0)
    have hd2 : 2 ≤ d := by
      by_cases h0 : d = 0
      · subst h0; exact False.elim (huv0 (bfsDist_eq_zero_iff.mp hd))
      · by_cases h1 : d = 1
        · subst h1
          simp only [reachStep, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hrd
          rcases hrd with rfl | ⟨w, _, hcond⟩
          · exact False.elim (huv0 rfl)
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨rfl, hadj⟩
            rw [hno_uv0] at hadj
            exact False.elim (Bool.false_ne_true hadj)
        · omega
    obtain ⟨y, hy2⟩ := find_dist_two d v0 d (Nat.le_refl d) hd2 hd
    obtain ⟨z, hzy, dz, hdz, hdz_lt⟩ := bfsDist_pred_exists hy2 (by omega)
    have hdz1 : dz = 1 := by
      obtain ⟨_, _, hrz, _⟩ := findMinDistAux_spec n 0 dz hdz
      obtain ⟨_, _, _, hminy⟩ := findMinDistAux_spec n 0 2 hy2
      by_cases h0 : dz = 0
      · subst h0
        have hzu : u0 = z := bfsDist_eq_zero_iff.mp hdz
        subst hzu
        have hr1 : reachStep G.adj 1 u0 y = true := reachStep_step (by simp [reachStep]) hzy
        have hf := hminy 1 (Nat.zero_le _) (by omega)
        rw [hf] at hr1
        exact False.elim (Bool.false_ne_true hr1)
      · omega
    subst hdz1
    have hu0z : G.adj u0 z = true := by
      obtain ⟨_, _, hrz, hminz⟩ := findMinDistAux_spec n 0 1 hdz
      simp only [reachStep, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hrz
      rcases hrz with rfl | ⟨w, _, hcond⟩
      · have hf := hminz 0 (Nat.zero_le _) (by omega)
        simp [reachStep] at hf
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨rfl, hadj⟩
        exact hadj
    have hu0y_ne : u0 ≠ y := by
      intro heq; subst heq
      have h0 : bfsDist G.adj u0 u0 = some 0 := bfsDist_eq_zero_iff.mpr rfl
      rw [h0] at hy2; cases hy2
    have hu0y_no : G.adj u0 y = false := by
      cases hadj : G.adj u0 y with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨_, _, _, hminy⟩ := findMinDistAux_spec n 0 2 hy2
        have hr1 : reachStep G.adj 1 u0 y = true := reachStep_step (by simp [reachStep]) hadj
        have hf := hminy 1 (Nat.zero_le _) (by omega)
        rw [hf] at hr1
        exact Bool.false_ne_true hr1
    have hzu0_ne : z ≠ u0 := (G.adj_ne hu0z).symm
    have hzy_ne : z ≠ y := G.adj_ne hzy
    refine ⟨u0, y, z, hu0y_ne, hu0z, G.adj_symm hzy, hu0y_no, ?_⟩
    intro v hvu0 hvy
    exact h3conn u0 y z v hu0y_ne hzu0_ne hzy_ne hvu0 hvy
  | some a =>
    -- A 2-cut containing `a` exists! Use minimal-component construction!
    have hany_a : (finPairs n).any (isValidSep G a) = true :=
      @List.find?_some _ (fun x => (finPairs n).any (isValidSep G x)) _ _ hcut
    let valid1 := (finPairs n).filter (isValidSep G a)
    have hvalid1_ne : valid1 ≠ [] := by
      intro hemp
      rw [List.any_eq_true] at hany_a
      obtain ⟨p, hp_mem, hp_ok⟩ := hany_a
      have hmem : p ∈ valid1 := List.mem_filter.mpr ⟨hp_mem, hp_ok⟩
      rw [hemp] at hmem; cases hmem
    let min1 := listArgMin (fun p => cardBool (comp2 G a p.1 p.2)) valid1 hvalid1_ne
    let c1 : Fin n := min1.val.1
    let s1 : Fin n := min1.val.2
    let K1 : Fin n → Bool := comp2 G a c1 s1
    have hmin1_ok : isValidSep G a (c1, s1) = true :=
      (List.mem_filter.mp min1.property.1).2
    have hmin1_le : ∀ p : Fin n × Fin n, isValidSep G a p = true →
        cardBool K1 ≤ cardBool (comp2 G a p.1 p.2) := by
      intro p hp
      exact min1.property.2 p (List.mem_filter.mpr ⟨mem_finPairs p.1 p.2, hp⟩)
    simp only [isValidSep, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hmin1_ok
    obtain ⟨⟨⟨hc1a, hs1a⟩, hs1c1⟩, t0, _, ht0_cond⟩ := hmin1_ok
    simp only [Bool.not_eq_true'] at ht0_cond
    obtain ⟨⟨ht0a, ht0c1⟩, ht0K1⟩ := ht0_cond
    have hs1K1 : K1 s1 = true := by simp [K1, comp2, hs1a, hs1c1, reach_refl]
    have hc1K1 : K1 c1 = false := by simp [K1, comp2]
    have haK1 : K1 a = false := by simp [K1, comp2]
    have hexit1 : ∀ u v, K1 u = true → G.adj u v = true → v ≠ a → K1 v = false → v = c1 := by
      intro u v huK1 huv hva hvK1
      by_cases hvc1 : v = c1
      · exact hvc1
      · exfalso
        have htrue : K1 v = true := comp2_edge_closed huK1 huv hva hvc1
        rw [hvK1] at htrue
        exact Bool.false_ne_true htrue
    -- Complement L of K1 in V \ {a, c1}:
    let L : Fin n → Bool := fun v => decide (v ≠ a) && decide (v ≠ c1) && !K1 v
    let isValid2 (p : Fin n × Fin n) : Bool :=
      isValidSep G a p && !K1 p.1 &&
      (List.finRange n).all (fun v => !comp2 G a p.1 p.2 v || L v)
    let valid2 := (finPairs n).filter isValid2
    -- `(c1, t0)` witnesses that `valid2 ≠ []`!
    have hvalid2_t0 : isValid2 (c1, t0) = true := by
      have hK1_disj : ∀ v : Fin n, comp2 G a c1 t0 v = true → K1 v = false := by
        intro v hv
        cases hv1 : K1 v with
        | false => rfl
        | true =>
          exfalso
          simp only [comp2, Bool.and_eq_true, decide_eq_true_eq] at hv
          simp only [K1, comp2, Bool.and_eq_true, decide_eq_true_eq] at hv1
          have ht0_reach : reach (adjMinus2 G a c1) s1 t0 = true :=
            reach_trans hv1.2 (reach_symm (adjMinus2_symm G a c1) hv.2)
          have ht0_in : comp2 G a c1 s1 t0 = true := by simp [comp2, ht0a, ht0c1, ht0_reach]
          rw [ht0K1] at ht0_in
          exact Bool.false_ne_true ht0_in
      simp only [isValid2, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        Bool.or_eq_true]
      refine ⟨⟨?_, hc1K1⟩, ?_⟩
      · simp only [isValidSep, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
        refine ⟨⟨⟨hc1a, ht0a⟩, ht0c1⟩, s1, List.mem_finRange s1, ?_⟩
        simp only [Bool.not_eq_true']
        refine ⟨⟨hs1a, hs1c1⟩, ?_⟩
        cases hs : comp2 G a c1 t0 s1 with
        | false => rfl
        | true =>
          have hf := hK1_disj s1 hs
          rw [hs1K1] at hf
          exact False.elim (Bool.false_ne_true hf.symm)
      · intro v _
        cases hv : comp2 G a c1 t0 v with
        | false => left; rfl
        | true =>
          right
          have hnotK1 := hK1_disj v hv
          simp only [comp2, Bool.and_eq_true, decide_eq_true_eq] at hv
          simp [L, hv.1.1, hv.1.2, hnotK1]
    have hvalid2_ne : valid2 ≠ [] := by
      intro hemp
      have hmem : (c1, t0) ∈ valid2 := List.mem_filter.mpr ⟨mem_finPairs c1 t0, hvalid2_t0⟩
      rw [hemp] at hmem; cases hmem
    let min2 := listArgMin (fun p => cardBool (comp2 G a p.1 p.2)) valid2 hvalid2_ne
    let c2 : Fin n := min2.val.1
    let s2 : Fin n := min2.val.2
    let K2 : Fin n → Bool := comp2 G a c2 s2
    have hmin2_ok : isValid2 (c2, s2) = true :=
      (List.mem_filter.mp min2.property.1).2
    have hmin2_le : ∀ p : Fin n × Fin n, isValid2 p = true →
        cardBool K2 ≤ cardBool (comp2 G a p.1 p.2) := by
      intro p hp
      exact min2.property.2 p (List.mem_filter.mpr ⟨mem_finPairs p.1 p.2, hp⟩)
    simp only [isValid2, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      Bool.or_eq_true] at hmin2_ok
    obtain ⟨⟨hsep2, hc2K1⟩, hK2_sub_L⟩ := hmin2_ok
    simp only [isValidSep, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hsep2
    obtain ⟨⟨⟨hc2a, hs2a⟩, hs2c2⟩, _, _, _⟩ := hsep2
    have hs2K2 : K2 s2 = true := by simp [K2, comp2, hs2a, hs2c2, reach_refl]
    have hc2K2 : K2 c2 = false := by simp [K2, comp2]
    have haK2 : K2 a = false := by simp [K2, comp2]
    have hK2_in_L : ∀ v : Fin n, K2 v = true → L v = true := by
      intro v hv
      rcases hK2_sub_L v (List.mem_finRange v) with h1 | h2
      · change K2 v = false at h1
        rw [hv] at h1; exact False.elim (Bool.false_ne_true h1.symm)
      · exact h2
    have hK1_K2_disj : ∀ v : Fin n, K2 v = true → K1 v = false ∧ v ≠ c1 ∧ v ≠ a := by
      intro v hv
      have hvL := hK2_in_L v hv
      simp only [L, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hvL
      exact ⟨hvL.2, hvL.1.2, hvL.1.1⟩
    have hc1K2 : K2 c1 = false := by
      cases h : K2 c1 with
      | false => rfl
      | true => exact False.elim ((hK1_K2_disj c1 h).2.1 rfl)
    have hexit2 : ∀ u v, K2 u = true → G.adj u v = true → v ≠ a → K2 v = false → v = c2 := by
      intro u v huK2 huv hva hvK2
      by_cases hvc2 : v = c2
      · exact hvc2
      · exfalso
        have htrue : K2 v = true := comp2_edge_closed huK2 huv hva hvc2
        rw [hvK2] at htrue
        exact Bool.false_ne_true htrue
    -- Step 1: Find neighbor `x ∈ K1` of `a` via 2-connectedness (`G - c1` is connected)!
    let ⟨_, ⟨w1a, _⟩⟩ := extractWalk (adjMinus1 G c1) n s1 a (h2conn c1 s1 a hs1c1 hc1a.symm)
    obtain ⟨x, x', hxK1, hx'K1, hxx'⟩ := walk_first_exit w1a hs1K1 haK1
    simp only [adjMinus1, Bool.and_eq_true, decide_eq_true_eq] at hxx'
    have hx'a : x' = a := by
      by_cases h : x' = a
      · exact h
      · exact False.elim (hxx'.1.2 (hexit1 x x' hxK1 hxx'.2 h hx'K1))
    have hxa_adj : G.adj x a = true := hx'a ▸ hxx'.2
    have hxa : x ≠ a := G.adj_ne hxa_adj
    have hxc1 : x ≠ c1 := fun h => by rw [h, hc1K1] at hxK1; exact Bool.false_ne_true hxK1
    -- Step 2: Find neighbor `y ∈ K2` of `a` via 2-connectedness (`G - c2` is connected)!
    let ⟨_, ⟨w2a, _⟩⟩ := extractWalk (adjMinus1 G c2) n s2 a (h2conn c2 s2 a hs2c2 hc2a.symm)
    obtain ⟨y, y', hyK2, hy'K2, hyy'⟩ := walk_first_exit w2a hs2K2 haK2
    simp only [adjMinus1, Bool.and_eq_true, decide_eq_true_eq] at hyy'
    have hy'a : y' = a := by
      by_cases h : y' = a
      · exact h
      · exact False.elim (hyy'.1.2 (hexit2 y y' hyK2 hyy'.2 h hy'K2))
    have hya_adj : G.adj y a = true := hy'a ▸ hyy'.2
    have hya : y ≠ a := G.adj_ne hya_adj
    have hyc2 : y ≠ c2 := fun h => by rw [h, hc2K2] at hyK2; exact Bool.false_ne_true hyK2
    have hyK1 : K1 y = false := (hK1_K2_disj y hyK2).1
    have hyc1 : y ≠ c1 := (hK1_K2_disj y hyK2).2.1
    have hxK2 : K2 x = false := by
      cases h : K2 x with
      | false => rfl
      | true =>
        have hf := (hK1_K2_disj x h).1
        rw [hxK1] at hf; exact False.elim (Bool.false_ne_true hf.symm)
    have hxc2 : x ≠ c2 := fun h => by rw [h, hc2K1] at hxK1; exact Bool.false_ne_true hxK1
    -- Step 3: `x ≠ y` and `G.adj x y = false`!
    have hxy_ne : x ≠ y := fun h => by rw [h, hyK1] at hxK1; exact Bool.false_ne_true hxK1
    have hxy_no : G.adj x y = false := by
      cases h : G.adj x y with
      | false => rfl
      | true =>
        exfalso
        exact hyc1 (hexit1 x y hxK1 h hya hyK1)
    -- Step 4: Every `u ∈ K1 \ {x}` reaches `c1` in `G - {x, y}` (by minimality of K1)!
    have hK1_to_c1 : ∀ u : Fin n, K1 u = true → u ≠ x → reach (adjMinus2 G x y) u c1 = true := by
      intro u huK1 hux
      have hua : u ≠ a := fun h => by rw [h, haK1] at huK1; exact Bool.false_ne_true huK1
      have hreach_c1 : reach (adjMinus2 G a x) u c1 = true := by
        cases hr : reach (adjMinus2 G a x) u c1 with
        | true => rfl
        | false =>
          exfalso
          let M := comp2 G a x u
          -- Show M ⊆ K1 \ {x}: any vertex reached from u in G - {a, x} stays in K1 (else hits c1)!
          have hM_sub : ∀ v : Fin n, M v = true → K1 v = true := by
            intro v hvM
            simp only [M, comp2, Bool.and_eq_true, decide_eq_true_eq] at hvM
            let ⟨_, ⟨wM, _⟩⟩ := extractWalk (adjMinus2 G a x) n u v hvM.2
            cases hvK1 : K1 v with
            | true => rfl
            | false =>
              exfalso
              obtain ⟨p1, p2, hp1, hp2, hp12⟩ := walk_first_exit wM huK1 hvK1
              simp only [adjMinus2, Bool.and_eq_true, decide_eq_true_eq] at hp12
              have hp2c1 : p2 = c1 := hexit1 p1 p2 hp1 hp12.2 hp12.1.1.2 hp2
              -- Since p2 = c1 appears on wM, u reaches c1 in G - {a, x}!
              have hreach_on : ∀ {a1 b1 : Fin n} {l1 : Nat} (pw : Walk (adjMinus2 G a x) a1 b1 l1),
                  K1 a1 = true → K1 b1 = false → reach (adjMinus2 G a x) a1 c1 = true := by
                intro a1 b1 l1 pw
                induction pw with
                | nil z => intro h1 h2; rw [h1] at h2; exact False.elim (Bool.false_ne_true h2.symm)
                | @cons q1 q2 q3 _ h12 rest1 ih1 =>
                  intro hq1 hq3
                  cases hq2 : K1 q2 with
                  | false =>
                    have h12p := h12
                    simp only [adjMinus2, Bool.and_eq_true, decide_eq_true_eq] at h12p
                    have hq2c1 : q2 = c1 := hexit1 q1 q2 hq1 h12p.2 h12p.1.1.2 hq2
                    subst hq2c1
                    exact reach_of_walk (Walk.cons h12 (Walk.nil c1))
                  | true =>
                    exact reach_trans (reach_of_walk (Walk.cons h12 (Walk.nil q2))) (ih1 hq2 hq3)
              have hc1_r := hreach_on wM huK1 hvK1
              rw [hr] at hc1_r
              exact Bool.false_ne_true hc1_r
          have hMx : M x = false := by simp [M, comp2]
          have hlt : cardBool M < cardBool K1 := cardBool_lt_of_ssubset hM_sub hMx hxK1
          have hvalidM : isValidSep G a (x, u) = true := by
            simp only [isValidSep, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
            refine ⟨⟨⟨hxa, hua⟩, hux⟩, c1, List.mem_finRange c1, ?_⟩
            simp [comp2, hc1a, hxc1.symm, hr]
          have hge : cardBool K1 ≤ cardBool M := hmin1_le (x, u) hvalidM
          omega
      let ⟨_, ⟨wux, _⟩⟩ := extractWalk (adjMinus2 G a x) n u c1 hreach_c1
      exact walk_inside_K_to_c hyK1 hyc1 hxc1 hexit1 wux huK1 hux
    -- Step 5: Every `u ∈ K2 \ {y}` reaches `c2` in `G - {x, y}` (by minimality of K2)!
    have hK2_to_c2 : ∀ u : Fin n, K2 u = true → u ≠ y → reach (adjMinus2 G x y) u c2 = true := by
      intro u huK2 huy
      have hua : u ≠ a := fun h => by rw [h, haK2] at huK2; exact Bool.false_ne_true huK2
      have hreach_c2 : reach (adjMinus2 G a y) u c2 = true := by
        cases hr : reach (adjMinus2 G a y) u c2 with
        | true => rfl
        | false =>
          exfalso
          let M := comp2 G a y u
          have hM_sub : ∀ v : Fin n, M v = true → K2 v = true := by
            intro v hvM
            simp only [M, comp2, Bool.and_eq_true, decide_eq_true_eq] at hvM
            let ⟨_, ⟨wM, _⟩⟩ := extractWalk (adjMinus2 G a y) n u v hvM.2
            cases hvK2 : K2 v with
            | true => rfl
            | false =>
              exfalso
              have hreach_on : ∀ {a1 b1 : Fin n} {l1 : Nat} (pw : Walk (adjMinus2 G a y) a1 b1 l1),
                  K2 a1 = true → K2 b1 = false → reach (adjMinus2 G a y) a1 c2 = true := by
                intro a1 b1 l1 pw
                induction pw with
                | nil z => intro h1 h2; rw [h1] at h2; exact False.elim (Bool.false_ne_true h2.symm)
                | @cons q1 q2 q3 _ h12 rest1 ih1 =>
                  intro hq1 hq3
                  cases hq2 : K2 q2 with
                  | false =>
                    have h12p := h12
                    simp only [adjMinus2, Bool.and_eq_true, decide_eq_true_eq] at h12p
                    have hq2c2 : q2 = c2 := hexit2 q1 q2 hq1 h12p.2 h12p.1.1.2 hq2
                    subst hq2c2
                    exact reach_of_walk (Walk.cons h12 (Walk.nil c2))
                  | true =>
                    exact reach_trans (reach_of_walk (Walk.cons h12 (Walk.nil q2))) (ih1 hq2 hq3)
              have hc2_r := hreach_on wM huK2 hvK2
              rw [hr] at hc2_r
              exact Bool.false_ne_true hc2_r
          have hMy : M y = false := by simp [M, comp2]
          have hlt : cardBool M < cardBool K2 := cardBool_lt_of_ssubset hM_sub hMy hyK2
          have hvalidM : isValid2 (y, u) = true := by
            simp only [isValid2, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
              Bool.or_eq_true]
            refine ⟨⟨?_, hyK1⟩, ?_⟩
            · simp only [isValidSep, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
              refine ⟨⟨⟨hya, hua⟩, huy⟩, c2, List.mem_finRange c2, ?_⟩
              simp [comp2, hc2a, hyc2.symm, hr]
            · intro v _
              cases hv : comp2 G a y u v with
              | false => left; rfl
              | true => right; exact hK2_in_L v (hM_sub v hv)
          have hge : cardBool K2 ≤ cardBool M := hmin2_le (y, u) hvalidM
          omega
      let ⟨_, ⟨wuy, _⟩⟩ := extractWalk (adjMinus2 G a y) n u c2 hreach_c2
      have hreach_yx := walk_inside_K_to_c hxK2 hxc2 hyc2 hexit2 wuy huK2 huy
      exact reach_mono_rel (fun p q h => by
        simp only [adjMinus2, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨⟨⟨⟨h.1.1.1.2, h.1.1.1.1⟩, h.1.2⟩, h.1.1.2⟩, h.2⟩) hreach_yx
    -- Step 6: All vertices in `V \ {a, x, y}` are mutually reachable in `G - {x, y}` via `c1`!
    have hS_to_c1 : ∀ u : Fin n, u ≠ a → K1 u = false → K2 u = false →
        reach (adjMinus2 G x y) u c1 = true := by
      intro u hua hu1 hu2
      let ⟨l, ⟨wu, _⟩⟩ := extractWalk (adjMinus1 G a) n u c1 (h2conn a u c1 hua hc1a)
      exact shortcut_avoid_K1_K2 hxa hya hxK1 hyK2 ⟨hc1K1, hc1K2, hc1a⟩
        ⟨hc2K1, hc2K2, hc2a⟩ hexit1 hexit2 l (Nat.le_refl l) wu hu1 hu2 hc1K1 hc1K2
    have h_all_non_a_to_c1 : ∀ u : Fin n, u ≠ a → u ≠ x → u ≠ y →
        reach (adjMinus2 G x y) u c1 = true := by
      intro u hua hux huy
      cases hu1 : K1 u with
      | true => exact hK1_to_c1 u hu1 hux
      | false =>
        cases hu2 : K2 u with
        | true =>
          have huc2 := hK2_to_c2 u hu2 huy
          have hc2c1 := hS_to_c1 c2 hc2a hc2K1 hc2K2
          exact reach_trans huc2 hc2c1
        | false => exact hS_to_c1 u hua hu1 hu2
    -- Step 7: Since `deg G a = Δ ≥ 3`, `a` has a third neighbor `w ∉ {x, y}`, so `a` connects to `c1`!
    obtain ⟨w, haw, hwx, hwy⟩ := exists_third_neighbor (a := a) (x := x) (y := y) (by rw [hreg a]; omega)
    have hwa : w ≠ a := (G.adj_ne haw).symm
    have haw2 : adjMinus2 G x y a w = true := by
      simp [adjMinus2, hxa.symm, hya.symm, hwx, hwy, haw]
    have ha_to_c1 : reach (adjMinus2 G x y) a c1 = true :=
      reach_trans (reach_of_walk (Walk.cons haw2 (Walk.nil w))) (h_all_non_a_to_c1 w hwa hwx hwy)
    -- Therefore `(x, y, a)` IS A BROOKS CHERRY!
    refine ⟨x, y, a, hxy_ne, hxa_adj, hya_adj, hxy_no, ?_⟩
    intro v hvx hvy
    by_cases hva : v = a
    · subst hva; exact reach_refl _ v
    · exact reach_trans ha_to_c1 (reach_symm (adjMinus2_symm G x y) (h_all_non_a_to_c1 v hva hvx hvy))

/-! ### Theorem 6E: FULL UNIVERSAL BROOKS'S THEOREM -/

/-- **THEOREM 6E (Universal Constructive Brooks's Theorem, ALL Finite Connected Graphs):**
    For EVERY finite connected simple graph `G` with maximum degree `≤ Δ` (`Δ ≥ 3`)
    that is not complete (`∃ u v, u ≠ v ∧ G.adj u v = false`), `G` has a constructive
    proper `Δ`-coloring! -/
theorem brooks_theorem_all_graphs {n Δ : Nat} (G : SimpleGraph n)
    (hconn : IsConnected G) (hΔ : MaxDegLe G Δ) (hΔ3 : 3 ≤ Δ)
    (hnotK : ∃ u v : Fin n, u ≠ v ∧ G.adj u v = false) :
    HasProperColoring G Δ := by
  -- Case 1: Check decidably whether some vertex has degree < Δ!
  match hnr : (List.finRange n).find? (fun r => decide (deg G r < Δ)) with
  | some r =>
    have hr : deg G r < Δ :=
      of_decide_eq_true (@List.find?_some _ (fun x => decide (deg G x < Δ)) _ _ hnr)
    exact brooks_nonregular_connected G hconn hΔ r hr
  | none =>
    have hreg : ∀ v : Fin n, deg G v = Δ := by
      intro v
      have hf := List.find?_eq_none.mp hnr v (List.mem_finRange v)
      simp only [decide_eq_true_eq] at hf
      have hle := hΔ v
      omega
    -- Case 2: Check decidably whether G has a cut-vertex!
    let hasCut (v : Fin n) : Bool :=
      (finPairs n).any (fun p => decide (p.1 ≠ v) && decide (p.2 ≠ v) && !reach (adjMinus1 G v) p.1 p.2)
    match hcut : (List.finRange n).find? hasCut with
    | some v =>
      have hv_any : hasCut v = true := @List.find?_some _ hasCut _ _ hcut
      simp only [hasCut, List.any_eq_true] at hv_any
      obtain ⟨⟨a, b⟩, _, hcond⟩ := hv_any
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      exact brooks_cut_vertex_reduction G hconn hΔ v a b hcond.1.1 hcond.1.2 hcond.2
    | none =>
      have h2conn : IsTwoConnected G := by
        intro v a b hav hbv
        cases hr : reach (adjMinus1 G v) a b with
        | true => rfl
        | false =>
          exfalso
          have hf := List.find?_eq_none.mp hcut v (List.mem_finRange v)
          have htrue : hasCut v = true := by
            simp only [hasCut, List.any_eq_true]
            refine ⟨(a, b), mem_finPairs a b, ?_⟩
            simp [hav, hbv, hr]
          rw [htrue] at hf
          exact hf rfl
      obtain ⟨x, y, z, hch⟩ := brooks_two_connected_has_cherry G hconn h2conn hreg hΔ3 hnotK
      exact brooks_cherry_coloring G hΔ (by omega) hch

end GraphColoring

