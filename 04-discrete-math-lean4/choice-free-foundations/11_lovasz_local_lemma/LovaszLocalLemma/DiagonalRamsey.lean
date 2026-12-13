-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import LovaszLocalLemma.HypergraphColoring

/-!
# Theorem 5: Universal Diagonal Ramsey Lower Bound via LLL (Spencer 1975, ALL `n, k ≥ 3`)

Proves constructively (zero `Classical.choice`, `Init`-only) that for ALL `n, k : Nat`
with `3 ≤ k`, letting `m = choose k 2` and `d = m * (choose (n - 2) (k - 2) - 1)`:
- If `d = 0 ∨ (0 < d ∧ (d + 1)^(d + 1) ≤ 2^(m - 1) * d^d)` (`lll_diagonal_ramsey_lower_bound`),
  or in clean Euler-$e$ form `2718281829 * (d + 1) ≤ 1000000000 * 2^(m - 1)`
  (`lll_diagonal_ramsey_e_bound`),
then there exists a computable symmetric 2-coloring `color : Fin n → Fin n → Bool` of the
edges of the complete graph $K_n$ containing **NO monochromatic $k$-clique** (i.e., $R(k, k) > n$).

Derived directly from Theorem 4 (`lll_hypergraph_two_colorable_witness`) applied to the
$\binom{k}{2}$-uniform hypergraph of $k$-cliques on $E(K_n)$.
-/

namespace LovaszLocalLemma

open Q Event ProbSpace

/-! ### Exact Subset Enumeration `allSubsets` and Combinatorial Counts -/

/-- All `r`-element sublists of `L`, enumerated in lexicographic order. -/
def allSubsets {α : Type _} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: t, r + 1 => (allSubsets t r).map (a :: ·) ++ allSubsets t (r + 1)

theorem allSubsets_length {α : Type _} (L : List α) (r : Nat) :
    (allSubsets L r).length = Q.choose L.length r := by
  induction L generalizing r with
  | nil =>
    cases r with
    | zero => rfl
    | succ r => rfl
  | cons a t ih =>
    cases r with
    | zero => rfl
    | succ r =>
      simp only [allSubsets, List.length_append, List.length_map, List.length_cons, Q.choose,
        ih r, ih (r + 1)]

theorem mem_allSubsets_sublist {α : Type _} {L S : List α} {r : Nat}
    (h : S ∈ allSubsets L r) : List.Sublist S L ∧ S.length = r := by
  induction L generalizing S r with
  | nil =>
    cases r with
    | zero =>
      simp only [allSubsets, List.mem_singleton] at h
      subst h
      exact ⟨List.Sublist.slnil, rfl⟩
    | succ r => simp [allSubsets] at h
  | cons a t ih =>
    cases r with
    | zero =>
      simp only [allSubsets, List.mem_singleton] at h
      subst h
      exact ⟨List.nil_sublist _, rfl⟩
    | succ r =>
      simp only [allSubsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨S', hS', rfl⟩ | h2
      · have ⟨hsub, hlen⟩ := ih hS'
        exact ⟨List.Sublist.cons_cons a hsub, by simp [hlen]⟩
      · have ⟨hsub, hlen⟩ := ih h2
        exact ⟨List.Sublist.cons a hsub, hlen⟩

theorem mem_allSubsets_of_sublist {α : Type _} {L S : List α} {r : Nat}
    (hsub : List.Sublist S L) (hlen : S.length = r) : S ∈ allSubsets L r := by
  induction hsub generalizing r with
  | slnil =>
    subst hlen; simp [allSubsets]
  | cons a _ ih =>
    cases r with
    | zero =>
      have hnil : _ = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp [allSubsets]
    | succ r =>
      simp only [allSubsets, List.mem_append]
      exact Or.inr (ih hlen)
  | cons_cons a _ ih =>
    cases r with
    | zero => simp at hlen
    | succ r =>
      simp only [allSubsets, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, ih (Nat.succ.inj hlen), rfl⟩

theorem mem_allSubsets_iff {α : Type _} {L S : List α} {r : Nat} :
    S ∈ allSubsets L r ↔ List.Sublist S L ∧ S.length = r :=
  ⟨mem_allSubsets_sublist, fun ⟨h1, h2⟩ => mem_allSubsets_of_sublist h1 h2⟩

private theorem nodup_map_cons {α : Type _} (a : α) {l : List (List α)} (hnd : l.Nodup) :
    (l.map (a :: ·)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons s ss ihs =>
    have ⟨hsnot, hndss⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ihs hndss⟩
    intro hmem
    have ⟨s', hs', heq⟩ := List.mem_map.mp hmem
    injection heq with _ hs_eq
    exact hsnot (hs_eq ▸ hs')

theorem allSubsets_nodup {α : Type _} {L : List α} (hnd : L.Nodup) (r : Nat) :
    (allSubsets L r).Nodup := by
  induction L generalizing r with
  | nil =>
    cases r <;> simp [allSubsets]
  | cons a t ih =>
    have ⟨hanot, hndt⟩ := List.nodup_cons.mp hnd
    cases r with
    | zero => simp [allSubsets]
    | succ r =>
      simp only [allSubsets]
      rw [List.nodup_append]
      refine ⟨nodup_map_cons a (ih hndt r), ih hndt (r + 1), ?_⟩
      intro S1 h1 S2 h2 heq
      subst heq
      have ⟨S', _, hcons⟩ := List.mem_map.mp h1
      have hsub2 : List.Sublist S1 t := (mem_allSubsets_sublist h2).1
      have haS1 : a ∈ S1 := hcons ▸ List.Mem.head _
      exact hanot (hsub2.subset haS1)

/-- If `L` is duplicate-free and `S, T` are both sublists of `L` with `∀ x ∈ S, x ∈ T`,
then `S` is a sublist of `T`. -/
theorem sublist_of_subset_nodup {α : Type _} {L S T : List α} (hnd : L.Nodup)
    (hSL : List.Sublist S L) (hTL : List.Sublist T L) (hsub : ∀ x ∈ S, x ∈ T) :
    List.Sublist S T := by
  induction L generalizing S T with
  | nil =>
    have hS : S = [] := List.sublist_nil.mp hSL
    subst hS
    exact List.nil_sublist T
  | cons a t ih =>
    have ⟨hanot, hndt⟩ := List.nodup_cons.mp hnd
    cases hSL with
    | cons _ hSt =>
      cases hTL with
      | cons _ hTt =>
        exact ih hndt hSt hTt hsub
      | cons_cons _ hTt =>
        apply List.Sublist.cons a
        refine ih hndt hSt hTt ?_
        intro x hxS
        have hxne : x ≠ a := fun h => hanot (h ▸ hSt.subset hxS)
        cases hsub x hxS with
        | head => exact absurd rfl hxne
        | tail _ hxt => exact hxt
    | cons_cons _ hSt =>
      have haT : a ∈ T := hsub a (List.Mem.head _)
      cases hTL with
      | cons _ hTt =>
        exact absurd (hTt.subset haT) hanot
      | cons_cons _ hTt =>
        apply List.Sublist.cons_cons a
        refine ih hndt hSt hTt ?_
        intro x hxS
        have hxne : x ≠ a := fun h => hanot (h ▸ hSt.subset hxS)
        cases hsub x (List.Mem.tail _ hxS) with
        | head => exact absurd rfl hxne
        | tail _ hxt => exact hxt

private theorem filter_map_cons_len {α : Type _} [DecidableEq α]
    (l : List (List α)) (a c : α) (hne : c ≠ a) :
    ((l.map (c :: ·)).filter (fun S => S.any (· == a))).length =
    (l.filter (fun S => S.any (· == a))).length := by
  induction l with
  | nil => rfl
  | cons s ss ih =>
    have hca : (c == a) = false := beq_false_of_ne hne
    simp only [List.map_cons, List.filter_cons, List.any_cons, hca, Bool.false_or]
    cases s.any (· == a) <;> simp [ih]

private theorem filter_eq_nil_of_forall_false {α : Type _} {l : List α} {p : α → Bool}
    (hall : ∀ x ∈ l, p x = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons s ss ih =>
    have hs := hall s (List.Mem.head _)
    simp only [List.filter_cons, hs, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => hall x (List.Mem.tail _ hx))

private theorem filter_allSubsets_not_mem {α : Type _} [DecidableEq α]
    {L : List α} {a : α} (hanot : a ∉ L) (r : Nat) :
    ((allSubsets L r).filter (fun S => S.any (· == a))).length = 0 := by
  have hnil : (allSubsets L r).filter (fun S => S.any (· == a)) = [] := by
    apply filter_eq_nil_of_forall_false
    intro S hS
    cases h : S.any (· == a) with
    | false => rfl
    | true =>
      have ⟨x, hxS, hxa⟩ := List.any_eq_true.mp h
      have heq : x = a := eq_of_beq hxa
      exact absurd ((mem_allSubsets_sublist hS).1.subset (heq ▸ hxS)) hanot
  rw [hnil]; rfl

/-- Exact count of `r`-subsets of a duplicate-free list `L` containing `a ∈ L`: `choose (|L| - 1) (r - 1)`. -/
theorem count_allSubsets_mem {α : Type _} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) {a : α} (ha : a ∈ L) (r : Nat) (hr : 1 ≤ r) :
    ((allSubsets L r).filter (fun S => S.any (· == a))).length = Q.choose (L.length - 1) (r - 1) := by
  induction L generalizing r with
  | nil => cases ha
  | cons c t ih =>
    have ⟨hcnot, hndt⟩ := List.nodup_cons.mp hnd
    cases r with
    | zero => omega
    | succ r' =>
      simp only [allSubsets, List.filter_append, List.length_append, List.length_cons,
        Nat.add_sub_cancel]
      by_cases hca : c = a
      · subst hca
        have hfirst : ((allSubsets t r').map (c :: ·)).filter (fun S => S.any (· == c)) =
                      (allSubsets t r').map (c :: ·) := by
          clear ih ha hnd hcnot hndt
          induction allSubsets t r' with
          | nil => rfl
          | cons s ss ihs =>
            simp only [List.map_cons, List.filter_cons, List.any_cons, beq_self_cf, Bool.true_or,
              ↓reduceIte, ihs]
        rw [hfirst, List.length_map, allSubsets_length, filter_allSubsets_not_mem hcnot (r' + 1),
            Nat.add_zero]
      · have hat : a ∈ t := by
          cases ha with
          | head => exact absurd rfl hca
          | tail _ hm => exact hm
        rw [filter_map_cons_len _ a c hca]
        cases r' with
        | zero =>
          have h0 : ((allSubsets t 0).filter (fun S => S.any (· == a))).length = 0 := by
            simp [allSubsets]
          rw [h0, Nat.zero_add, ih hndt hat 1 (by omega)]
          simp [Q.choose]
        | succ r'' =>
          have h1 := ih hndt hat (r'' + 1) (by omega)
          have h2 := ih hndt hat (r'' + 2) (by omega)
          rw [h1, h2]
          have htlen : 1 ≤ t.length := by
            cases t with
            | nil => cases hat
            | cons _ _ => simp
          have hsub : t.length = (t.length - 1) + 1 := by omega
          conv => rhs; rw [hsub]
          rfl

private theorem filter_map_cons_len2 {α : Type _} [DecidableEq α]
    (l : List (List α)) (a b c : α) (hna : c ≠ a) (hnb : c ≠ b) :
    ((l.map (c :: ·)).filter (fun S => S.any (· == a) && S.any (· == b))).length =
    (l.filter (fun S => S.any (· == a) && S.any (· == b))).length := by
  induction l with
  | nil => rfl
  | cons s ss ih =>
    have hca : (c == a) = false := beq_false_of_ne hna
    have hcb : (c == b) = false := beq_false_of_ne hnb
    simp only [List.map_cons, List.filter_cons, List.any_cons, hca, hcb, Bool.false_or]
    cases (s.any (· == a) && s.any (· == b)) <;> simp [ih]

private theorem filter_allSubsets_not_mem_left {α : Type _} [DecidableEq α]
    {L : List α} {a b : α} (hanot : a ∉ L) (r : Nat) :
    ((allSubsets L r).filter (fun S => S.any (· == a) && S.any (· == b))).length = 0 := by
  have hle : ((allSubsets L r).filter (fun S => S.any (· == a) && S.any (· == b))).length ≤
             ((allSubsets L r).filter (fun S => S.any (· == a))).length := by
    clear hanot
    induction allSubsets L r with
    | nil => exact Nat.le_refl 0
    | cons s ss ih =>
      simp only [List.filter_cons]
      cases s.any (· == a) <;> cases s.any (· == b) <;> simp only [Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  rw [filter_allSubsets_not_mem hanot r] at hle
  omega

private theorem filter_allSubsets_not_mem_right {α : Type _} [DecidableEq α]
    {L : List α} {a b : α} (hbnot : b ∉ L) (r : Nat) :
    ((allSubsets L r).filter (fun S => S.any (· == a) && S.any (· == b))).length = 0 := by
  have hle : ((allSubsets L r).filter (fun S => S.any (· == a) && S.any (· == b))).length ≤
             ((allSubsets L r).filter (fun S => S.any (· == b))).length := by
    clear hbnot
    induction allSubsets L r with
    | nil => exact Nat.le_refl 0
    | cons s ss ih =>
      simp only [List.filter_cons]
      cases s.any (· == a) <;> cases s.any (· == b) <;> simp only [Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  rw [filter_allSubsets_not_mem hbnot r] at hle
  omega

/-- Exact count of `r`-subsets of a duplicate-free list `L` containing two distinct elements `a, b ∈ L`:
`choose (|L| - 2) (r - 2)`. -/
theorem count_allSubsets_mem_two {α : Type _} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b)
    (r : Nat) (hr : 2 ≤ r) :
    ((allSubsets L r).filter (fun S => S.any (· == a) && S.any (· == b))).length =
      Q.choose (L.length - 2) (r - 2) := by
  induction L generalizing r with
  | nil => cases ha
  | cons c t ih =>
    have ⟨hcnot, hndt⟩ := List.nodup_cons.mp hnd
    cases r with
    | zero => omega
    | succ r' =>
      cases r' with
      | zero => omega
      | succ r'' =>
        simp only [allSubsets, List.filter_append, List.length_append, List.length_cons]
        by_cases hca : c = a
        · subst hca
          have hbt : b ∈ t := by
            cases hb with
            | head => exact absurd rfl hab
            | tail _ hm => exact hm
          have hfirst : ((allSubsets t (r'' + 1)).map (c :: ·)).filter
                          (fun S => S.any (· == c) && S.any (· == b)) =
                        ((allSubsets t (r'' + 1)).filter (fun S => S.any (· == b))).map (c :: ·) := by
            have hcb : (c == b) = false := beq_false_of_ne hab
            clear ih ha hb hnd hcnot hndt hbt
            induction allSubsets t (r'' + 1) with
            | nil => rfl
            | cons s ss ihs =>
              simp only [List.map_cons, List.filter_cons, List.any_cons, beq_self_cf,
                Bool.true_or, hcb, Bool.false_or, Bool.true_and]
              cases s.any (· == b) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ihs]
          rw [hfirst, List.length_map, count_allSubsets_mem hndt hbt (r'' + 1) (by omega),
              filter_allSubsets_not_mem_left hcnot (r'' + 2), Nat.add_zero]
          have hsub : t.length + 1 - 2 = t.length - 1 := by omega
          rw [hsub]
          rfl
        · by_cases hcb : c = b
          · subst hcb
            have hat : a ∈ t := by
              cases ha with
              | head => exact absurd rfl hca
              | tail _ hm => exact hm
            have hfirst : ((allSubsets t (r'' + 1)).map (c :: ·)).filter
                            (fun S => S.any (· == a) && S.any (· == c)) =
                          ((allSubsets t (r'' + 1)).filter (fun S => S.any (· == a))).map (c :: ·) := by
              have hca_b : (c == a) = false := beq_false_of_ne hca
              clear ih ha hb hnd hcnot hndt hat
              induction allSubsets t (r'' + 1) with
              | nil => rfl
              | cons s ss ihs =>
                simp only [List.map_cons, List.filter_cons, List.any_cons, beq_self_cf,
                  Bool.true_or, hca_b, Bool.false_or, Bool.and_true]
                cases s.any (· == a) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ihs]
            rw [hfirst, List.length_map, count_allSubsets_mem hndt hat (r'' + 1) (by omega),
                filter_allSubsets_not_mem_right hcnot (r'' + 2), Nat.add_zero]
            have hsub : t.length + 1 - 2 = t.length - 1 := by omega
            rw [hsub]
            rfl
          · have hat : a ∈ t := by
              cases ha with
              | head => exact absurd rfl hca
              | tail _ hm => exact hm
            have hbt : b ∈ t := by
              cases hb with
              | head => exact absurd rfl hcb
              | tail _ hm => exact hm
            rw [filter_map_cons_len2 _ a b c hca hcb]
            have htlen2 : 2 ≤ t.length := by
              cases t with
              | nil => cases hat
              | cons x xs =>
                cases xs with
                | nil =>
                  have ha1 : a = x := by cases hat with | head => rfl | tail _ h => cases h
                  have hb1 : b = x := by cases hbt with | head => rfl | tail _ h => cases h
                  exact absurd (ha1.trans hb1.symm) hab
                | cons _ _ => simp only [List.length_cons]; omega
            cases r'' with
            | zero =>
              have h0 : ((allSubsets t 1).filter (fun S => S.any (· == a) && S.any (· == b))).length = 0 := by
                have hnil : (allSubsets t 1).filter (fun S => S.any (· == a) && S.any (· == b)) = [] := by
                  apply filter_eq_nil_of_forall_false
                  intro S hS
                  have hlen1 : S.length = 1 := (mem_allSubsets_sublist hS).2
                  cases S with
                  | nil => simp only [List.length_nil] at hlen1; omega
                  | cons x xs =>
                    cases xs with
                    | nil =>
                      simp only [List.any_cons, List.any_nil, Bool.or_false]
                      cases hxa : (x == a) with
                      | false => rfl
                      | true =>
                        have hx_eq : x = a := eq_of_beq hxa
                        subst hx_eq
                        have hxb : (x == b) = false := beq_false_of_ne hab
                        rw [hxb]; rfl
                    | cons _ _ => simp only [List.length_cons] at hlen1; omega
                rw [hnil]; rfl
              rw [h0, Nat.zero_add, ih hndt hat hbt 2 (by omega)]
              show Q.choose (t.length - 2) 0 = Q.choose (t.length + 1 - 2) 0
              simp only [Q.choose]
            | succ r''' =>
              have h1 := ih hndt hat hbt (r''' + 2) (by omega)
              have h2 := ih hndt hat hbt (r''' + 3) (by omega)
              rw [h1, h2]
              have hsub1 : t.length + 1 - 2 = (t.length - 2) + 1 := by omega
              rw [hsub1]
              rfl

/-! ### Complete Graph $K_n$ Clique Hypergraph & Degree Bound -/

/-- All unordered edges of $K_n$, represented as sorted 2-element sublists of `List.finRange n`. -/
def edgesKn (n : Nat) : List (List (Fin n)) :=
  allSubsets (List.finRange n) 2

/-- All `k`-cliques of $K_n$, represented as sorted `k`-element sublists of `List.finRange n`. -/
def cliquesKn (n k : Nat) : List (List (Fin n)) :=
  allSubsets (List.finRange n) k

/-- Does edge `e` lie inside vertex subset `T`? -/
def edgeInClique {n : Nat} (e T : List (Fin n)) : Bool :=
  e.all (fun u => T.any (· == u))

/-- Hyperedge of edge-indices of $K_n$ belonging to the `i`-th `k`-clique. -/
def cliqueHyperedge (n k : Nat) (i : Fin (cliquesKn n k).length) :
    Hyperedge (edgesKn n).length :=
  (List.finRange (edgesKn n).length).filter (fun eIdx =>
    edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[i.val]))

/-- Helper: filtering `List.finRange l.length` by `p (l[idx])` has the same length as `l.filter p`. -/
private theorem length_finRange_filter_get {α : Type _} (l : List α) (p : α → Bool) :
    ((List.finRange l.length).filter (fun idx => p (l[idx.val]))).length = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.length_cons, List.finRange_succ, List.filter_cons]
    have hmap : ((List.finRange t.length).map Fin.succ).filter
                  (fun idx => p ((a :: t)[idx.val])) =
                ((List.finRange t.length).filter (fun idx => p (t[idx.val]))).map Fin.succ := by
      clear ih
      induction List.finRange t.length with
      | nil => rfl
      | cons x xs ihx =>
        simp only [List.map_cons, List.filter_cons, Fin.val_succ, List.getElem_cons_succ]
        by_cases hp : p (t[x.val]) = true <;> simp [hp, ihx]
    rw [hmap]
    by_cases hpa : p a = true <;> simp [hpa, ih]

private theorem nodup_filter_dr {α : Type _} {l : List α} (h : l.Nodup) (p : α → Bool) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have ⟨hanot, hndt⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p a
    · exact ih hndt
    · refine List.nodup_cons.mpr ⟨?_, ih hndt⟩
      intro ha
      exact hanot (List.mem_filter.mp ha).1

/-- Every clique hyperedge is duplicate-free. -/
theorem cliqueHyperedge_nodup (n k : Nat) (i : Fin (cliquesKn n k).length) :
    (cliqueHyperedge n k i).Nodup :=
  nodup_filter_dr (List.nodup_finRange _) _

private theorem mem_erase_of_ne_dr {α : Type _} [DecidableEq α] {a x : α} {l : List α}
    (hne : x ≠ a) (hx : x ∈ l) : x ∈ l.erase a := by
  induction l with
  | nil => cases hx
  | cons b t ih =>
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head]
      cases hx with
      | head => exact absurd rfl hne
      | tail _ hxt => exact hxt
    · have hbeq : (b == a) = false := beq_false_of_ne hba
      simp only [List.erase_cons, hbeq]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hxt => exact List.Mem.tail _ (ih hxt)

private theorem length_erase_of_mem_dr {α : Type _} [DecidableEq α] {a : α} {l : List α}
    (ha : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    by_cases hba : b = a
    · subst hba
      simp [List.erase_cons_head]
    · have hbeq : (b == a) = false := beq_false_of_ne hba
      simp only [List.erase_cons, hbeq, List.length_cons]
      cases ha with
      | head => exact absurd rfl hba
      | tail _ hat => exact congrArg Nat.succ (ih hat)

/-- Exact length of a list filter when the predicate selects exactly the elements of a
duplicate-free subset `A ⊆ B`. -/
private theorem filter_length_eq_of_iff {α : Type _} [DecidableEq α]
    {A B : List α} (hndA : A.Nodup) (hndB : B.Nodup) (p : α → Bool)
    (hiff : ∀ x, x ∈ B ∧ p x = true ↔ x ∈ A) :
    (B.filter p).length = A.length := by
  have hndF : (B.filter p).Nodup := nodup_filter_dr hndB p
  have hsub1 : ∀ x ∈ B.filter p, x ∈ A := fun x hx => (hiff x).mp (List.mem_filter.mp hx)
  have hsub2 : ∀ x ∈ A, x ∈ B.filter p := fun x hx => List.mem_filter.mpr ((hiff x).mpr hx)
  have hle : ∀ {L1 L2 : List α}, L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length := by
    intro L1
    induction L1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro L2 hnd1 hsub
      have ⟨hanot, hndt⟩ := List.nodup_cons.mp hnd1
      have ha2 : a ∈ L2 := hsub a (List.Mem.head _)
      have hsub' : ∀ x ∈ t, x ∈ L2.erase a := by
        intro x hx
        have hxa : x ≠ a := fun h => hanot (h ▸ hx)
        exact mem_erase_of_ne_dr hxa (hsub x (List.Mem.tail _ hx))
      have hrec := ih hndt hsub'
      have hlen_erase : (L2.erase a).length + 1 = L2.length := length_erase_of_mem_dr ha2
      simp only [List.length_cons]
      omega
  exact Nat.le_antisymm (hle hndF hsub1) (hle hndA hsub2)

/-- Every `k`-clique hyperedge contains exact `choose k 2` edges of $K_n$. -/
theorem cliqueHyperedge_length (n k : Nat) (i : Fin (cliquesKn n k).length) :
    (cliqueHyperedge n k i).length = Q.choose k 2 := by
  unfold cliqueHyperedge
  have hfg := length_finRange_filter_get (edgesKn n) (fun e => edgeInClique e ((cliquesKn n k)[i.val]))
  rw [hfg]
  let T := (cliquesKn n k)[i.val]
  have hTmem : T ∈ cliquesKn n k := List.getElem_mem i.isLt
  have ⟨hTsub, hTlen⟩ := mem_allSubsets_sublist hTmem
  have hTnd : T.Nodup := List.Nodup.sublist hTsub (List.nodup_finRange n)
  have hEq : ((edgesKn n).filter (fun e => edgeInClique e T)).length = (allSubsets T 2).length := by
    apply filter_length_eq_of_iff (allSubsets_nodup hTnd 2) (allSubsets_nodup (List.nodup_finRange n) 2)
    intro e
    constructor
    · intro ⟨heKn, hin⟩
      have ⟨heSub, heLen⟩ := mem_allSubsets_sublist heKn
      have hsub : ∀ x ∈ e, x ∈ T := by
        intro x hxe
        have hx := List.all_eq_true.mp hin x hxe
        have ⟨y, hyT, hxy⟩ := List.any_eq_true.mp hx
        exact (eq_of_beq hxy) ▸ hyT
      exact mem_allSubsets_of_sublist (sublist_of_subset_nodup (List.nodup_finRange n) heSub hTsub hsub) heLen
    · intro heT
      have ⟨heSubT, heLen⟩ := mem_allSubsets_sublist heT
      refine ⟨mem_allSubsets_of_sublist (heSubT.trans hTsub) heLen, ?_⟩
      unfold edgeInClique
      rw [List.all_eq_true]
      intro x hxe
      exact List.any_eq_true.mpr ⟨x, heSubT.subset hxe, beq_self_cf x⟩
  rw [hEq, allSubsets_length, hTlen]

/-- Helper: union bound over a list `E` of predicates `q e : α → Bool`. -/
private theorem length_filter_any_le {α β : Type _} (U : List α) (E : List β) (q : β → α → Bool) :
    (U.filter (fun x => E.any (fun e => q e x))).length ≤
      E.foldl (fun acc e => acc + (U.filter (q e)).length) 0 := by
  have hfold : ∀ (E : List β) (acc : Nat),
      E.foldl (fun a e => a + (U.filter (q e)).length) acc =
      acc + E.foldl (fun a e => a + (U.filter (q e)).length) 0 := by
    intro E
    induction E with
    | nil => intro acc; rw [List.foldl_nil, List.foldl_nil, Nat.add_zero]
    | cons e es ihe =>
      intro acc
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ihe (acc + (U.filter (q e)).length), ihe ((U.filter (q e)).length)]
      omega
  induction E with
  | nil =>
    have hflt : U.filter (fun _ => false) = [] := by
      clear hfold
      induction U with
      | nil => rfl
      | cons a t ih => simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte, ih]
    change (U.filter (fun _ => false)).length ≤ 0
    rw [hflt]; exact Nat.le_refl 0
  | cons e es ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [hfold es ((U.filter (q e)).length)]
    have hstep : (U.filter (fun x => q e x || es.any (fun e' => q e' x))).length ≤
                 (U.filter (q e)).length + (U.filter (fun x => es.any (fun e' => q e' x))).length := by
      clear ih hfold
      induction U with
      | nil => exact Nat.le_refl 0
      | cons x xs ihu =>
        simp only [List.filter_cons]
        cases q e x <;> cases es.any (fun e' => q e' x) <;>
          simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    exact Nat.le_trans hstep (Nat.add_le_add_left ih _)

private theorem foldl_add_le_mul {β : Type _} (E : List β) (f : β → Nat) (B : Nat)
    (hB : ∀ e ∈ E, f e ≤ B) :
    E.foldl (fun acc e => acc + f e) 0 ≤ E.length * B := by
  have hgen : ∀ (acc : Nat), E.foldl (fun a e => a + f e) acc ≤ acc + E.length * B := by
    induction E with
    | nil => intro acc; rw [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl acc
    | cons e es ihe =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have he : f e ≤ B := hB e (List.Mem.head _)
      have hrec := ihe (fun x hx => hB x (List.Mem.tail _ hx)) (acc + f e)
      rw [Nat.succ_mul]
      omega
  have h0 := hgen 0
  rw [Nat.zero_add] at h0
  exact h0

/-- **Universal Clique-Intersection Degree Bound (ALL `n, k : Nat` with `2 ≤ k`):**
In the hypergraph of `k`-cliques of $K_n$, every `k`-clique shares an edge with at most
`choose k 2 * (choose (n - 2) (k - 2) - 1)` other `k`-cliques. -/
theorem clique_hypergraph_degree_bound (n k : Nat) (hk : 2 ≤ k)
    (i : Fin (cliquesKn n k).length) :
    (neighbors (hypergraphAdj (cliqueHyperedge n k)) i).length ≤
      Q.choose k 2 * (Q.choose (n - 2) (k - 2) - 1) := by
  let H := cliqueHyperedge n k
  -- Every neighbor j of i satisfies j ≠ i and ∃ eIdx ∈ H i, eIdx ∈ H j
  have hsub_len :
      (neighbors (hypergraphAdj H) i).length ≤
      ((List.finRange (cliquesKn n k).length).filter (fun j =>
        (H i).any (fun eIdx => (j != i) && edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[j.val])))).length := by
    unfold neighbors
    have hmono : ∀ (L : List (Fin (cliquesKn n k).length)) (p q : Fin (cliquesKn n k).length → Bool),
        (∀ x, p x = true → q x = true) → (L.filter p).length ≤ (L.filter q).length := by
      intro L p q hpq
      induction L with
      | nil => exact Nat.le_refl 0
      | cons a t ih =>
        simp only [List.filter_cons]
        cases hpa : p a with
        | false =>
          cases q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        | true =>
          rw [hpq a hpa]; simp only [↓reduceIte, List.length_cons]; omega
    apply hmono
    intro j hj
    have ⟨hji, hadj⟩ := Bool.and_eq_true_iff.mp hj
    unfold hypergraphAdj at hadj
    have ⟨_, hint⟩ := Bool.and_eq_true_iff.mp hadj
    have ⟨eIdx, heHi, heHj⟩ := List.any_eq_true.mp hint
    have ⟨eIdx', heHj', heEq⟩ := List.any_eq_true.mp heHj
    have he_eq : eIdx = eIdx' := eq_of_beq heEq
    rw [← he_eq] at heHj'
    have hInJ : edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[j.val]) = true :=
      (List.mem_filter.mp heHj').2
    exact List.any_eq_true.mpr ⟨eIdx, heHi, Bool.and_eq_true_iff.mpr ⟨hji, hInJ⟩⟩
  have hunion := length_filter_any_le (List.finRange (cliquesKn n k).length) (H i)
    (fun eIdx j => (j != i) && edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[j.val]))
  have hper_edge : ∀ eIdx ∈ H i,
      ((List.finRange (cliquesKn n k).length).filter
        (fun j => (j != i) && edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[j.val]))).length ≤
      Q.choose (n - 2) (k - 2) - 1 := by
    intro eIdx heHi
    have hInI : edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[i.val]) = true :=
      (List.mem_filter.mp heHi).2
    -- Total count including i minus 1 (since i satisfies edgeInClique!)
    have hplus1 :
        ((List.finRange (cliquesKn n k).length).filter
          (fun j => (j != i) && edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[j.val]))).length + 1 =
        ((List.finRange (cliquesKn n k).length).filter
          (fun j => edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[j.val]))).length := by
      have hpa : ((i != i) && edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[i.val])) = false := by
        have hne : (i != i) = false := by
          show (!(i == i)) = false
          rw [beq_self_cf i]; rfl
        rw [hne]; rfl
      have hstep := length_filter_or_eq (List.finRange (cliquesKn n k).length)
        (List.nodup_finRange _) i (List.mem_finRange i)
        (fun j => (j != i) && edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[j.val])) hpa
      rw [← hstep]
      congr 1
      have hfeq : ∀ j : Fin (cliquesKn n k).length,
          ((i == j) || ((j != i) && edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[j.val]))) =
          edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[j.val]) := by
        intro j
        by_cases hji : i = j
        · subst hji
          rw [beq_self_cf i, Bool.true_or, hInI]
        · have h1 : (i == j) = false := beq_false_of_ne hji
          have h2 : (j != i) = true := bne_iff_ne.mpr (Ne.symm hji)
          rw [h1, h2, Bool.false_or, Bool.true_and]
      clear hstep hpa
      induction List.finRange (cliquesKn n k).length with
      | nil => rfl
      | cons a t ih => simp only [List.filter_cons, hfeq a, ih]
    -- Now compute the total count = choose (n - 2) (k - 2)
    have htot :
        ((List.finRange (cliquesKn n k).length).filter
          (fun j => edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[j.val]))).length =
        Q.choose (n - 2) (k - 2) := by
      have hfg := length_finRange_filter_get (cliquesKn n k)
        (fun T => edgeInClique ((edgesKn n)[eIdx.val]) T)
      rw [hfg]
      have heMem : (edgesKn n)[eIdx.val] ∈ edgesKn n := List.getElem_mem eIdx.isLt
      have ⟨heSub, heLen⟩ := mem_allSubsets_sublist heMem
      have heNd : ((edgesKn n)[eIdx.val]).Nodup := List.Nodup.sublist heSub (List.nodup_finRange n)
      cases hE : (edgesKn n)[eIdx.val] with
      | nil => rw [hE] at heLen; simp only [List.length_nil] at heLen; omega
      | cons u rest =>
        cases rest with
        | nil => rw [hE] at heLen; simp only [List.length_cons, List.length_nil] at heLen; omega
        | cons v rest2 =>
          cases rest2 with
          | cons _ _ => rw [hE] at heLen; simp only [List.length_cons] at heLen; omega
          | nil =>
            rw [hE] at heSub heNd
            have hu : u ∈ List.finRange n := heSub.subset (List.Mem.head _)
            have hv : v ∈ List.finRange n := heSub.subset (List.Mem.tail _ (List.Mem.head _))
            have huv : u ≠ v := fun heq => (List.nodup_cons.mp heNd).1 (heq ▸ List.Mem.head _)
            have hcnt := count_allSubsets_mem_two (List.nodup_finRange n) hu hv huv k hk
            rw [List.length_finRange] at hcnt
            have hpred : ∀ T : List (Fin n),
                edgeInClique [u, v] T = (T.any (· == u) && T.any (· == v)) := by
              intro T
              unfold edgeInClique
              simp only [List.all_cons, List.all_nil, Bool.and_true]
            have hfeq : (cliquesKn n k).filter (fun T => edgeInClique [u, v] T) =
                        (cliquesKn n k).filter (fun T => T.any (· == u) && T.any (· == v)) := by
              clear hcnt
              induction cliquesKn n k with
              | nil => rfl
              | cons a t ih => simp only [List.filter_cons, hpred a, ih]
            rw [hfeq]
            exact hcnt
    omega
  have hfold := foldl_add_le_mul (H i)
    (fun eIdx => ((List.finRange (cliquesKn n k).length).filter
      (fun j => (j != i) && edgeInClique ((edgesKn n)[eIdx.val]) ((cliquesKn n k)[j.val]))).length)
    (Q.choose (n - 2) (k - 2) - 1) hper_edge
  have hlenHi : (H i).length = Q.choose k 2 := cliqueHyperedge_length n k i
  rw [hlenHi] at hfold
  exact Nat.le_trans hsub_len (Nat.le_trans hunion hfold)

/-- Convert an edge-index coloring `σ : Fin (edgesKn n).length → Bool` into a symmetric
vertex-pair coloring `Fin n → Fin n → Bool`. -/
def edgeColorToPair {n : Nat} (σ : Fin (edgesKn n).length → Bool) (u v : Fin n) : Bool :=
  let pair : List (Fin n) := if u.val < v.val then [u, v] else [v, u]
  match (List.finRange (edgesKn n).length).find? (fun eIdx => (edgesKn n)[eIdx.val] == pair) with
  | some eIdx => σ eIdx
  | none => false

theorem edgeColorToPair_symm {n : Nat} (σ : Fin (edgesKn n).length → Bool) (u v : Fin n) :
    edgeColorToPair σ u v = edgeColorToPair σ v u := by
  unfold edgeColorToPair
  by_cases hlt : u.val < v.val
  · have hlt2 : ¬ (v.val < u.val) := by omega
    simp only [hlt, hlt2, ↓reduceIte]
  · by_cases hlt2 : v.val < u.val
    · simp only [hlt, hlt2, ↓reduceIte]
    · have heq : u = v := Fin.ext (by omega)
      subst heq
      rfl

private theorem nodup_getElem_inj {α : Type _} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    have ⟨hanot, hndt⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hanot
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hanot
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hndt (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem find?_eq_some_of_unique {α : Type _} (L : List α) (p : α → Bool) (a : α)
    (hmem : a ∈ L) (hpa : p a = true) (huniq : ∀ x, p x = true → x = a) :
    L.find? p = some a := by
  induction L with
  | nil => cases hmem
  | cons b t ih =>
    simp only [List.find?]
    cases hb : p b with
    | true => rw [huniq b hb]
    | false =>
      have hne : b ≠ a := fun h => by rw [h, hpa] at hb; cases hb
      have hat : a ∈ t := by
        cases hmem with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
      exact ih hat

private theorem list_beq_self_cf {α : Type _} [DecidableEq α] (L : List α) : (L == L) = true := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    show ((a == a) && (t == t)) = true
    rw [beq_self_cf a, ih]; rfl

private theorem find?_edge_eq_some {n : Nat} (eIdx : Fin (edgesKn n).length) :
    (List.finRange (edgesKn n).length).find? (fun j => (edgesKn n)[j.val] == (edgesKn n)[eIdx.val]) =
      some eIdx := by
  have hnd : (edgesKn n).Nodup := allSubsets_nodup (List.nodup_finRange n) 2
  refine find?_eq_some_of_unique (List.finRange (edgesKn n).length)
    (fun j => (edgesKn n)[j.val] == (edgesKn n)[eIdx.val]) eIdx
    (List.mem_finRange eIdx) (list_beq_self_cf _) ?_
  intro j hj
  have heq : (edgesKn n)[j.val] = (edgesKn n)[eIdx.val] := eq_of_beq hj
  exact Fin.ext (nodup_getElem_inj hnd j.isLt eIdx.isLt heq)

private theorem edgeColorToPair_on_edge {n : Nat} (σ : Fin (edgesKn n).length → Bool)
    (eIdx : Fin (edgesKn n).length) {u v : Fin n} (heq : (edgesKn n)[eIdx.val] = [u, v]) :
    edgeColorToPair σ u v = σ eIdx := by
  have hmem : [u, v] ∈ edgesKn n := heq ▸ List.getElem_mem eIdx.isLt
  have hsub : List.Sublist [u, v] (List.finRange n) := (mem_allSubsets_sublist hmem).1
  have huv : u.val < v.val := by
    have hgen : ∀ (m : Nat) (a b : Fin m), List.Sublist [a, b] (List.finRange m) → a.val < b.val := by
      intro m
      induction m with
      | zero => intro a; exact Fin.elim0 a
      | succ m ih =>
        intro a b h
        rw [List.finRange_succ] at h
        cases h with
        | cons _ ht =>
          have hmem_a : a ∈ (List.finRange m).map Fin.succ := ht.subset (List.Mem.head _)
          have hmem_b : b ∈ (List.finRange m).map Fin.succ := ht.subset (List.Mem.tail _ (List.Mem.head _))
          have ⟨a', _, ha'⟩ := List.mem_map.mp hmem_a
          have ⟨b', _, hb'⟩ := List.mem_map.mp hmem_b
          subst ha'; subst hb'
          have hsub' : List.Sublist [a', b'] (List.finRange m) := by
            have hmap_sub : ∀ {L : List (Fin m)} {p q : Fin (m + 1)},
                List.Sublist [p, q] (L.map Fin.succ) →
                ∀ x y : Fin m, p = Fin.succ x → q = Fin.succ y → List.Sublist [x, y] L := by
              intro L
              induction L with
              | nil => intro p q h0; cases h0
              | cons z zs ihz =>
                intro p q h0 x y hp hq
                simp only [List.map_cons] at h0
                cases h0 with
                | cons _ h1 => exact List.Sublist.cons z (ihz h1 x y hp hq)
                | cons_cons _ h1 =>
                  have hzx : z = x := Fin.succ_inj.mp hp
                  subst hzx
                  have hy : y ∈ zs := by
                    have hy' : Fin.succ y ∈ zs.map Fin.succ := List.singleton_sublist.mp (hq ▸ h1)
                    have ⟨w, hw, hweq⟩ := List.mem_map.mp hy'
                    exact (Fin.succ_inj.mp hweq) ▸ hw
                  exact List.Sublist.cons_cons z (List.singleton_sublist.mpr hy)
            exact hmap_sub ht a' b' rfl rfl
          have := ih a' b' hsub'
          simp; omega
        | cons_cons _ ht =>
          have hb_mem : b ∈ (List.finRange m).map Fin.succ := List.singleton_sublist.mp ht
          have ⟨b', _, hb'⟩ := List.mem_map.mp hb_mem
          subst hb'
          simp
    exact hgen n u v hsub
  unfold edgeColorToPair
  simp only [huv, ↓reduceIte]
  rw [← heq, find?_edge_eq_some eIdx]

/-- **THEOREM 5A — Universal Diagonal Ramsey Lower Bound via LLL (Spencer 1975, Constructive Witness, ALL `n, k ≥ 3`):**
For ALL `n, k : Nat` with `3 ≤ k`, letting `m = choose k 2` and `d = m * (choose (n - 2) (k - 2) - 1)`,
if `d = 0 ∨ (0 < d ∧ (d + 1)^(d + 1) ≤ 2^(m - 1) * d^d)`, then there exists a computable
symmetric 2-coloring `color : Fin n → Fin n → Bool` of $E(K_n)$ such that **NO $k$-element
subset `T` of `Fin n` is monochromatic** (proving $R(k, k) > n$). -/
def lll_diagonal_ramsey_witness (n k : Nat) (hk : 3 ≤ k)
    (hcond :
      let m := Q.choose k 2
      let d := m * (Q.choose (n - 2) (k - 2) - 1)
      d = 0 ∨ (0 < d ∧ (d + 1) ^ (d + 1) ≤ 2 ^ (m - 1) * d ^ d)) :
    { color : Fin n → Fin n → Bool //
      (∀ u v : Fin n, color u v = color v u) ∧
      (∀ T : List (Fin n), T.Nodup → T.length = k →
        ∀ c : Bool, ¬ (∀ u ∈ T, ∀ v ∈ T, u ≠ v → color u v = c)) } :=
  have hm2 : 2 ≤ Q.choose k 2 := by
    have hch : Q.choose k 2 * 2 = k * (k - 1) := by
      have h1 := Q.choose_mul_fact_eq_descFact k 2
      simp only [Q.fact, Q.descFact, Nat.sub_zero, Nat.mul_one] at h1
      rw [Nat.mul_comm (k - 1) k] at h1
      exact h1
    have hkk : 6 ≤ k * (k - 1) := by
      have h1 : 3 ≤ k := hk
      have h2 : 2 ≤ k - 1 := by omega
      exact Nat.mul_le_mul h1 h2
    omega
  let ⟨σ, hproper⟩ := lll_hypergraph_two_colorable_witness
    (H := cliqueHyperedge n k)
    (k := Q.choose k 2)
    (d := Q.choose k 2 * (Q.choose (n - 2) (k - 2) - 1))
    hm2
    (cliqueHyperedge_nodup n k)
    (cliqueHyperedge_length n k)
    (clique_hypergraph_degree_bound n k (by omega))
    hcond
  ⟨edgeColorToPair σ, edgeColorToPair_symm σ, fun T hTnd hTlen c hmono => by
    -- Sort T into T' = (List.finRange n).filter (listMask T) ∈ cliquesKn n k
    let T' := (List.finRange n).filter (listMask T)
    have hT'sub : List.Sublist T' (List.finRange n) := List.filter_sublist
    have hT'len : T'.length = k := by
      have hpop := popcount_listMask T hTnd
      unfold popcount at hpop
      rw [hpop, hTlen]
    have hT'mem : T' ∈ cliquesKn n k := mem_allSubsets_of_sublist hT'sub hT'len
    -- Extract index i of T' in cliquesKn n k
    have ⟨i, hi_eq⟩ : ∃ i : Fin (cliquesKn n k).length, (cliquesKn n k)[i.val] = T' := by
      have ⟨idx, hlt, heq⟩ := List.getElem_of_mem hT'mem
      exact ⟨⟨idx, hlt⟩, heq⟩
    -- Every edge in cliqueHyperedge n k i has color c under σ, contradicting hproper i
    have hall_c : isAllColor c σ (cliqueHyperedge n k i) = true := by
      unfold isAllColor
      rw [List.all_eq_true]
      intro eIdx heHi
      have hInT' : edgeInClique ((edgesKn n)[eIdx.val]) T' = true := by
        have h := (List.mem_filter.mp heHi).2
        rw [hi_eq] at h
        exact h
      have heMem : (edgesKn n)[eIdx.val] ∈ edgesKn n := List.getElem_mem eIdx.isLt
      have ⟨heSub, heLen⟩ := mem_allSubsets_sublist heMem
      have heNd : ((edgesKn n)[eIdx.val]).Nodup := List.Nodup.sublist heSub (List.nodup_finRange n)
      cases hE : (edgesKn n)[eIdx.val] with
      | nil => rw [hE] at heLen; simp only [List.length_nil] at heLen; omega
      | cons u rest =>
        cases rest with
        | nil => rw [hE] at heLen; simp only [List.length_cons, List.length_nil] at heLen; omega
        | cons v rest2 =>
          cases rest2 with
          | cons _ _ => rw [hE] at heLen; simp only [List.length_cons] at heLen; omega
          | nil =>
            rw [hE] at hInT' heNd
            have huv : u ≠ v := fun h => (List.nodup_cons.mp heNd).1 (h ▸ List.Mem.head _)
            have huT' : u ∈ T' := by
              have h1 := List.all_eq_true.mp hInT' u (List.Mem.head _)
              have ⟨y, hy, huy⟩ := List.any_eq_true.mp h1
              exact (eq_of_beq huy) ▸ hy
            have hvT' : v ∈ T' := by
              have h1 := List.all_eq_true.mp hInT' v (List.Mem.tail _ (List.Mem.head _))
              have ⟨y, hy, hvy⟩ := List.any_eq_true.mp h1
              exact (eq_of_beq hvy) ▸ hy
            have huT : u ∈ T := by
              have hm : listMask T u = true := (List.mem_filter.mp huT').2
              have ⟨y, hy, hyu⟩ := List.any_eq_true.mp hm
              exact (eq_of_beq hyu) ▸ hy
            have hvT : v ∈ T := by
              have hm : listMask T v = true := (List.mem_filter.mp hvT').2
              have ⟨y, hy, hyv⟩ := List.any_eq_true.mp hm
              exact (eq_of_beq hyv) ▸ hy
            have hcol_uv : edgeColorToPair σ u v = c := hmono u huT v hvT huv
            have hsig_eq : σ eIdx = c := by
              rw [← edgeColorToPair_on_edge σ eIdx hE]
              exact hcol_uv
            rw [hsig_eq]
            cases c <;> rfl
    have hmon_true : isMonochromatic σ (cliqueHyperedge n k i) = true := by
      unfold isMonochromatic
      cases c <;> simp [hall_c]
    have hprop := hproper i
    rw [hmon_true] at hprop
    cases hprop⟩

/-- Propositional form of Theorem 5A (`lll_diagonal_ramsey_lower_bound`, Spencer 1975). -/
theorem lll_diagonal_ramsey_lower_bound (n k : Nat) (hk : 3 ≤ k)
    (hcond :
      let m := Q.choose k 2
      let d := m * (Q.choose (n - 2) (k - 2) - 1)
      d = 0 ∨ (0 < d ∧ (d + 1) ^ (d + 1) ≤ 2 ^ (m - 1) * d ^ d)) :
    ∃ color : Fin n → Fin n → Bool,
      (∀ u v : Fin n, color u v = color v u) ∧
      (∀ T : List (Fin n), T.Nodup → T.length = k →
        ∀ c : Bool, ¬ (∀ u ∈ T, ∀ v ∈ T, u ≠ v → color u v = c)) :=
  let ⟨color, hsym, hno⟩ := lll_diagonal_ramsey_witness n k hk hcond
  ⟨color, hsym, hno⟩

/-- **THEOREM 5B — Clean Euler-$e$ Diagonal Ramsey Lower Bound (`lll_diagonal_ramsey_e_bound`, Spencer 1975):**
For ALL `n, k : Nat` with `3 ≤ k`, if
  `2718281829 * (choose k 2 * (choose (n - 2) (k - 2) - 1) + 1) ≤ 1000000000 * 2^(choose k 2 - 1)`,
then $K_n$ admits a symmetric edge 2-coloring with NO monochromatic $K_k$ ($R(k, k) > n$). -/
theorem lll_diagonal_ramsey_e_bound (n k : Nat) (hk : 3 ≤ k)
    (he :
      let m := Q.choose k 2
      let d := m * (Q.choose (n - 2) (k - 2) - 1)
      2718281829 * (d + 1) ≤ 1000000000 * 2 ^ (m - 1)) :
    ∃ color : Fin n → Fin n → Bool,
      (∀ u v : Fin n, color u v = color v u) ∧
      (∀ T : List (Fin n), T.Nodup → T.length = k →
        ∀ c : Bool, ¬ (∀ u ∈ T, ∀ v ∈ T, u ≠ v → color u v = c)) := by
  apply lll_diagonal_ramsey_lower_bound n k hk
  dsimp only
  let m := Q.choose k 2
  let d := m * (Q.choose (n - 2) (k - 2) - 1)
  by_cases hd0 : d = 0
  · exact Or.inl hd0
  · right
    have hd : 0 < d := Nat.pos_of_ne_zero hd0
    refine ⟨hd, ?_⟩
    have hbd := Q.nat_lll_e_bound d hd
    have hmul1 : 1000000000 * (d + 1) ^ (d + 1) ≤ 2718281829 * (d + 1) * d ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm ((d + 1) ^ d) (d + 1)]
      have h1 : (d + 1) * (1000000000 * (d + 1) ^ d) ≤ (d + 1) * (2718281829 * d ^ d) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hbd)
      calc
        1000000000 * ((d + 1) * (d + 1) ^ d)
          = (d + 1) * (1000000000 * (d + 1) ^ d) := by ac_rfl
        _ ≤ (d + 1) * (2718281829 * d ^ d) := h1
        _ = 2718281829 * (d + 1) * d ^ d := by ac_rfl
    have hmul2 : 2718281829 * (d + 1) * d ^ d ≤ 1000000000 * (2 ^ (m - 1) * d ^ d) := by
      calc
        2718281829 * (d + 1) * d ^ d
          ≤ (1000000000 * 2 ^ (m - 1)) * d ^ d := Nat.mul_le_mul_right _ he
        _ = 1000000000 * (2 ^ (m - 1) * d ^ d) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hmul1 hmul2) (by decide)

end LovaszLocalLemma
