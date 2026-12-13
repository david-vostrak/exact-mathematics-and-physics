-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-
  Pillar 2: Universal Gallai-Roy-Hasse-Vitaver Theorem for ALL finite graphs
  and ALL orientations (both acyclic orientations and arbitrary possibly cyclic
  orientations via constructive maximal acyclic sub-digraph extraction).
  Pure Init-only constructive Lean 4; no external libraries or choice axioms.
-/
import GraphColoring.Reachability

namespace GraphColoring

/-- A finite loopless directed graph on vertex set `Fin n`. -/
structure Digraph (n : Nat) where
  arc : Fin n → Fin n → Bool
  loopless : ∀ u : Fin n, arc u u = false

/-- `D` is an orientation of `G` if every arc of `D` is an edge of `G` and every
    edge of `G` receives at least one direction in `D`. -/
def IsOrientation {n : Nat} (G : SimpleGraph n) (D : Digraph n) : Prop :=
  (∀ u v : Fin n, D.arc u v = true → G.adj u v = true) ∧
  (∀ u v : Fin n, G.adj u v = true → D.arc u v = true ∨ D.arc v u = true)

/-- A digraph is acyclic if no vertex has a positive-length directed walk to itself. -/
def IsAcyclic {n : Nat} (D : Digraph n) : Prop :=
  ∀ (v : Fin n) (l : Nat), 0 < l → Walk D.arc v v l → False

theorem Walk.toList_mapRel {n : Nat} {rel1 rel2 : Fin n → Fin n → Bool}
    (himp : ∀ a b, rel1 a b = true → rel2 a b = true)
    {u v : Fin n} {l : Nat} (w : Walk rel1 u v l) :
    (w.mapRel himp).toList = w.toList := by
  induction w with
  | nil _ => rfl
  | cons _ _ ih => simp [Walk.mapRel, Walk.toList, ih]

/-- `D` contains a simple directed path of `l` edges (i.e. `l + 1` distinct vertices). -/
def HasSimpleDirectedPath {n : Nat} (D : Digraph n) (l : Nat) : Prop :=
  ∃ (u v : Fin n) (w : Walk D.arc u v l), w.toList.Nodup

/-! ### Acyclicity Implies All Walks Are Simple Directed Paths -/

/-- Given a walk `w` from `u` to `v` and `x ∈ w.toList`, extract the prefix walk from `u` to `x`. -/
def Walk.prefixTo {n : Nat} {rel : Fin n → Fin n → Bool} {u v : Fin n} {len : Nat}
    (w : Walk rel u v len) (x : Fin n) (hx : x ∈ w.toList) :
    Σ l' : Nat, Walk rel u x l' :=
  match w with
  | .nil y => by
    have hxy : x = y := by simpa [Walk.toList] using hx
    subst hxy
    exact ⟨0, .nil x⟩
  | .cons h rest =>
    if hux : x = u then by
      subst hux
      exact ⟨0, .nil x⟩
    else
      have hx' : x ∈ rest.toList := by
        cases hx with
        | head => exact False.elim (hux rfl)
        | tail _ hmem => exact hmem
      let ⟨l', p⟩ := rest.prefixTo x hx'
      ⟨l' + 1, .cons h p⟩

/-- In an acyclic digraph, every directed walk is automatically simple (`Nodup`). -/
theorem acyclic_walk_nodup {n : Nat} {D : Digraph n} (hacyc : IsAcyclic D)
    {u v : Fin n} {l : Nat} (w : Walk D.arc u v l) : w.toList.Nodup := by
  induction w with
  | nil x => simp [Walk.toList]
  | @cons a b c m hab rest ih =>
    rw [Walk.toList, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hmem
    let ⟨l', p⟩ := rest.prefixTo a hmem
    have cyc : Walk D.arc a a (l' + 1) := Walk.cons hab p
    exact hacyc a (l' + 1) (Nat.succ_pos l') cyc

/-- In an acyclic digraph on `n` vertices, every directed walk has `< n` edges. -/
theorem acyclic_walk_length_lt {n : Nat} {D : Digraph n} (hacyc : IsAcyclic D)
    {u v : Fin n} {l : Nat} (w : Walk D.arc u v l) : l < n :=
  w.length_lt_of_nodup (acyclic_walk_nodup hacyc w)

/-! ### Constructive Dynamic Programming for the Longest Directed Path Ending at `v` -/

/-- Fold helper: maximize `acc` with `f u + 1` over all `u ∈ L` with `D.arc u v = true`. -/
def maxPredStep {n : Nat} (D : Digraph n) (prev : Fin n → Nat) (v : Fin n) :
    List (Fin n) → Nat → Nat
  | [], acc => acc
  | u :: us, acc =>
    let acc' := if D.arc u v then Nat.max acc (prev u + 1) else acc
    maxPredStep D prev v us acc'

theorem maxPredStep_ge_init {n : Nat} (D : Digraph n) (prev : Fin n → Nat) (v : Fin n)
    (L : List (Fin n)) (acc : Nat) : acc ≤ maxPredStep D prev v L acc := by
  induction L generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons u us ih =>
    simp only [maxPredStep]
    have h1 : acc ≤ (if D.arc u v then Nat.max acc (prev u + 1) else acc) := by
      split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    exact Nat.le_trans h1 (ih _)

theorem maxPredStep_ge_mem {n : Nat} (D : Digraph n) (prev : Fin n → Nat) (v : Fin n)
    (L : List (Fin n)) (acc : Nat) {u : Fin n} (hmem : u ∈ L) (harc : D.arc u v = true) :
    prev u + 1 ≤ maxPredStep D prev v L acc := by
  induction L generalizing acc with
  | nil => cases hmem
  | cons a as ih =>
    simp only [maxPredStep]
    cases hmem with
    | head =>
      simp only [harc, ite_true]
      exact Nat.le_trans (Nat.le_max_right acc (prev u + 1)) (maxPredStep_ge_init _ _ _ _ _)
    | tail _ has =>
      exact ih _ has

theorem maxPredStep_witness {n : Nat} (D : Digraph n) (prev : Fin n → Nat) (v : Fin n)
    (L : List (Fin n)) (acc : Nat) :
    maxPredStep D prev v L acc = acc ∨
    ∃ u ∈ L, D.arc u v = true ∧ maxPredStep D prev v L acc = prev u + 1 := by
  induction L generalizing acc with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    simp only [maxPredStep]
    rcases ih (if D.arc a v then Nat.max acc (prev a + 1) else acc) with heq | ⟨u, hu, harc, heq⟩
    · by_cases ha : D.arc a v = true
      · simp only [ha, ite_true] at heq ⊢
        by_cases hle : acc ≤ prev a + 1
        · right
          refine ⟨a, List.Mem.head _, ha, ?_⟩
          rw [heq]; unfold Nat.max; omega
        · left
          rw [heq]; unfold Nat.max; omega
      · have haf : D.arc a v = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ite_false] at heq ⊢
        exact Or.inl heq
    · exact Or.inr ⟨u, List.Mem.tail _ hu, harc, heq⟩

/-- Length (in edges) of the longest directed walk of `≤ s` edges ending at `v`. -/
def longestEndingStep {n : Nat} (D : Digraph n) : Nat → Fin n → Nat
  | 0, _ => 0
  | s + 1, v => maxPredStep D (longestEndingStep D s) v (List.finRange n) (longestEndingStep D s v)

/-- Constructive length (in edges) of the longest directed path ending at `v` in `D`. -/
def longestEndingAt {n : Nat} (D : Digraph n) (v : Fin n) : Nat :=
  longestEndingStep D n v

theorem longestEndingStep_mono {n : Nat} (D : Digraph n) (s : Nat) (v : Fin n) :
    longestEndingStep D s v ≤ longestEndingStep D (s + 1) v :=
  maxPredStep_ge_init D (longestEndingStep D s) v (List.finRange n) (longestEndingStep D s v)

theorem longestEndingStep_mono_le {n : Nat} (D : Digraph n) {s1 s2 : Nat}
    (hle : s1 ≤ s2) (v : Fin n) :
    longestEndingStep D s1 v ≤ longestEndingStep D s2 v := by
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (longestEndingStep_mono D _ v)

theorem longestEndingStep_ge_pred {n : Nat} (D : Digraph n) (s : Nat) {u v : Fin n}
    (harc : D.arc u v = true) :
    longestEndingStep D s u + 1 ≤ longestEndingStep D (s + 1) v :=
  maxPredStep_ge_mem D (longestEndingStep D s) v (List.finRange n)
    (longestEndingStep D s v) (List.mem_finRange u) harc

/-- Every DP value `longestEndingStep D s v` is realized by an actual directed walk ending at `v`. -/
theorem longestEndingStep_has_walk {n : Nat} (D : Digraph n) (s : Nat) (v : Fin n) :
    ∃ u : Fin n, Nonempty (Walk D.arc u v (longestEndingStep D s v)) := by
  induction s generalizing v with
  | zero => exact ⟨v, ⟨Walk.nil v⟩⟩
  | succ s ih =>
    simp only [longestEndingStep]
    rcases maxPredStep_witness D (longestEndingStep D s) v (List.finRange n)
        (longestEndingStep D s v) with heq | ⟨u, _, harc, heq⟩
    · rw [heq]; exact ih v
    · rw [heq]
      obtain ⟨w0, ⟨p⟩⟩ := ih u
      exact ⟨w0, ⟨p.append (Walk.cons harc (Walk.nil v))⟩⟩

/-- Key DP optimality invariant: extending along a walk of `l` edges raises `longestEndingStep`
    by at least `l`. -/
theorem longestEndingStep_walk_add {n : Nat} (D : Digraph n) {u v : Fin n} {l : Nat}
    (w : Walk D.arc u v l) :
    ∀ (s k : Nat), k ≤ longestEndingStep D s u →
      k + l ≤ longestEndingStep D (s + l) v := by
  induction w with
  | nil x =>
    intro s k hk
    simpa using hk
  | @cons a b c m hab rest ih =>
    intro s k hk
    have hstep : k + 1 ≤ longestEndingStep D (s + 1) b :=
      Nat.le_trans (Nat.succ_le_succ hk) (longestEndingStep_ge_pred D s hab)
    have hres := ih (s + 1) (k + 1) hstep
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using hres

theorem walk_len_le_longestEndingStep {n : Nat} (D : Digraph n) {u v : Fin n} {l : Nat}
    (w : Walk D.arc u v l) : l ≤ longestEndingStep D l v := by
  have h := longestEndingStep_walk_add D w 0 0 (Nat.zero_le _)
  simpa using h

/-- In an acyclic digraph, any walk ending at `v` has length `≤ longestEndingAt D v`. -/
theorem walk_len_le_longestEndingAt_acyclic {n : Nat} {D : Digraph n} (hacyc : IsAcyclic D)
    {u v : Fin n} {l : Nat} (w : Walk D.arc u v l) :
    l ≤ longestEndingAt D v := by
  have hlt : l < n := acyclic_walk_length_lt hacyc w
  exact Nat.le_trans (walk_len_le_longestEndingStep D w)
    (longestEndingStep_mono_le D (Nat.le_of_lt hlt) v)

/-- In an acyclic digraph, a positive-length walk from `u` to `v` forces
    `longestEndingAt D u < longestEndingAt D v`. -/
theorem longestEndingAt_lt_of_pos_walk {n : Nat} {D : Digraph n} (hacyc : IsAcyclic D)
    {u v : Fin n} {l : Nat} (hl : 0 < l) (w : Walk D.arc u v l) :
    longestEndingAt D u < longestEndingAt D v := by
  obtain ⟨w0, ⟨p⟩⟩ := longestEndingStep_has_walk D n u
  have combined : Walk D.arc w0 v (longestEndingAt D u + l) := p.append w
  have hle := walk_len_le_longestEndingAt_acyclic hacyc combined
  omega

/-- **THEOREM 2A (Acyclic Gallai-Roy-Hasse-Vitaver):**
    If `D` is an acyclic orientation of `G` with no simple directed path of `k` edges
    (`k + 1` vertices), then `G` admits a constructive proper `k`-coloring. -/
def gallaiRoyAcyclicColoring {n k : Nat} {G : SimpleGraph n} (D : Digraph n)
    (hori : IsOrientation G D) (hacyc : IsAcyclic D)
    (hno : ¬ HasSimpleDirectedPath D k) :
    { c : Fin n → Fin k // IsProperColoring G c } :=
  have hbound : ∀ v : Fin n, longestEndingAt D v < k := by
    intro v
    by_cases hlt : longestEndingAt D v < k
    · exact hlt
    · exfalso
      obtain ⟨u, ⟨w⟩⟩ := longestEndingStep_has_walk D n v
      -- Take a prefix of w of length k? Even simpler: any subwalk of length k exists!
      -- Note: longestEndingStep D n v ≥ k means walk w has length L ≥ k.
      -- Take suffix of length k by walking L - k steps from the front!
      have hge : k ≤ longestEndingAt D v := by omega
      have hex : ∀ {a b : Fin n} {m : Nat} (p : Walk D.arc a b m),
          k ≤ m → HasSimpleDirectedPath D k := by
        intro a b m p
        induction p with
        | nil x =>
          intro hkm
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨x, x, Walk.nil x, by simp [Walk.toList]⟩
        | @cons x y z r hxy rest ih =>
          intro hkm
          by_cases heq : k = r + 1
          · subst heq
            exact ⟨x, z, Walk.cons hxy rest, acyclic_walk_nodup hacyc (Walk.cons hxy rest)⟩
          · exact ih (by omega)
      exact hno (hex w hge)
  ⟨fun v => ⟨longestEndingAt D v, hbound v⟩, by
    intro u v huv
    intro heq
    have hval : longestEndingAt D u = longestEndingAt D v := congrArg Fin.val heq
    rcases hori.2 u v huv with huvD | hvuD
    · have hlt := longestEndingAt_lt_of_pos_walk hacyc (Nat.zero_lt_one)
        (Walk.cons huvD (Walk.nil v))
      omega
    · have hlt := longestEndingAt_lt_of_pos_walk hacyc (Nat.zero_lt_one)
        (Walk.cons hvuD (Walk.nil u))
      omega⟩

theorem gallai_roy_acyclic_all_graphs {n k : Nat} (G : SimpleGraph n) (D : Digraph n)
    (hori : IsOrientation G D) (hacyc : IsAcyclic D)
    (hno : ¬ HasSimpleDirectedPath D k) : HasProperColoring G k := by
  let ⟨c, hc⟩ := gallaiRoyAcyclicColoring D hori hacyc hno
  exact ⟨c, hc⟩

/-! ### Constructive Maximal Acyclic Sub-Digraph (Full General Orientations) -/

/-- Empty digraph on `Fin n`. -/
def emptyDigraph (n : Nat) : Digraph n where
  arc _ _ := false
  loopless _ := rfl

theorem emptyDigraph_acyclic (n : Nat) : IsAcyclic (emptyDigraph n) := by
  intro v l hl w
  cases w with
  | nil _ => omega
  | cons h _ => exact Bool.false_ne_true h

/-- Add a single directed arc `(u, v)` to `H` (assuming `u ≠ v`). -/
def addArc {n : Nat} (H : Digraph n) (u v : Fin n) (hne : u ≠ v) : Digraph n where
  arc a b := H.arc a b || (decide (a = u) && decide (b = v))
  loopless a := by
    simp only [H.loopless, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hau : a = u
    · right; intro hav; exact hne (hau.symm.trans hav)
    · left; exact hau

/-- Any walk in `addArc H u v` either stays purely in `H`, or factors through `u` and `v`. -/
theorem walk_addArc_cases {n : Nat} (H : Digraph n) {u v a b : Fin n}
    (hne : u ≠ v) {l : Nat} (w : Walk (addArc H u v hne).arc a b l) :
    Nonempty (Walk H.arc a b l) ∨ (reach H.arc a u = true ∧ reach H.arc v b = true) := by
  induction w with
  | nil x => exact Or.inl ⟨Walk.nil x⟩
  | @cons x y z m hxy rest ih =>
    simp only [addArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy
    rcases hxy with hH | ⟨rfl, rfl⟩
    · cases ih with
      | inl hp =>
        obtain ⟨p⟩ := hp
        exact Or.inl ⟨Walk.cons hH p⟩
      | inr hpair =>
        exact Or.inr ⟨reach_trans (reach_of_walk (Walk.cons hH (Walk.nil y))) hpair.1, hpair.2⟩
    · cases ih with
      | inl hp =>
        obtain ⟨p⟩ := hp
        exact Or.inr ⟨reach_refl H.arc x, reach_of_walk p⟩
      | inr hpair =>
        exact Or.inr ⟨reach_refl H.arc x, hpair.2⟩

/-- Adding arc `(u, v)` preserves acyclicity whenever `v` cannot already reach `u` in `H`. -/
theorem addArc_preserves_acyclic {n : Nat} {H : Digraph n} (hacyc : IsAcyclic H)
    {u v : Fin n} (hne : u ≠ v) (hnreach : reach H.arc v u = false) :
    IsAcyclic (addArc H u v hne) := by
  intro x l hl w
  cases walk_addArc_cases H hne w with
  | inl hp =>
    obtain ⟨p⟩ := hp
    exact hacyc x l hl p
  | inr hpair =>
    have hvu : reach H.arc v u = true := reach_trans hpair.2 hpair.1
    rw [hnreach] at hvu
    exact Bool.false_ne_true hvu

/-- `H` is a sub-digraph of `D`. -/
def SubDigraph {n : Nat} (H D : Digraph n) : Prop :=
  ∀ u v : Fin n, H.arc u v = true → D.arc u v = true

/-- All ordered pairs `(u, v)` of `Fin n × Fin n`. -/
def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))

theorem mem_allPairs {n : Nat} (u v : Fin n) : (u, v) ∈ allPairs n := by
  simp [allPairs]

/-- Conditionally insert arc `(u, v)` of `D` into `H` if doing so creates no cycle. -/
def tryAddArc {n : Nat} (D H : Digraph n) (p : Fin n × Fin n) : Digraph n :=
  if h : D.arc p.1 p.2 = true ∧ reach H.arc p.2 p.1 = false then
    have hne : p.1 ≠ p.2 := by
      intro heq
      have h1 := h.1
      rw [heq, D.loopless] at h1
      exact Bool.false_ne_true h1
    addArc H p.1 p.2 hne
  else
    H

theorem tryAddArc_mono {n : Nat} (D H : Digraph n) (p : Fin n × Fin n) :
    SubDigraph H (tryAddArc D H p) := by
  intro a b hab
  unfold tryAddArc
  split
  · simp [addArc, hab]
  · exact hab

theorem tryAddArc_sub {n : Nat} (D H : Digraph n) (p : Fin n × Fin n)
    (hsub : SubDigraph H D) : SubDigraph (tryAddArc D H p) D := by
  intro a b hab
  unfold tryAddArc at hab
  split at hab
  · rename_i hcond
    simp only [addArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
    rcases hab with hH | ⟨rfl, rfl⟩
    · exact hsub a b hH
    · exact hcond.1
  · exact hsub a b hab

theorem tryAddArc_acyclic {n : Nat} (D H : Digraph n) (p : Fin n × Fin n)
    (hacyc : IsAcyclic H) : IsAcyclic (tryAddArc D H p) := by
  unfold tryAddArc
  split
  · rename_i hcond
    exact addArc_preserves_acyclic hacyc _ hcond.2
  · exact hacyc

theorem tryAddArc_resolved {n : Nat} (D H : Digraph n) (p : Fin n × Fin n)
    (harc : D.arc p.1 p.2 = true) :
    (tryAddArc D H p).arc p.1 p.2 = true ∨ reach (tryAddArc D H p).arc p.2 p.1 = true := by
  unfold tryAddArc
  split
  · left; simp [addArc]
  · rename_i hnot
    right
    cases hr : reach H.arc p.2 p.1 with
    | true => rfl
    | false => exact False.elim (hnot ⟨harc, hr⟩)

/-- Constructively build a maximal acyclic sub-digraph of `D` by folding over a list of pairs. -/
def buildMaxAcyclicAux {n : Nat} (D : Digraph n) : List (Fin n × Fin n) → Digraph n → Digraph n
  | [], H => H
  | p :: ps, H => buildMaxAcyclicAux D ps (tryAddArc D H p)

theorem buildMaxAcyclicAux_mono {n : Nat} (D : Digraph n) (L : List (Fin n × Fin n))
    (H : Digraph n) : SubDigraph H (buildMaxAcyclicAux D L H) := by
  induction L generalizing H with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    intro a b h
    exact ih (tryAddArc D H p) a b (tryAddArc_mono D H p a b h)

theorem buildMaxAcyclicAux_sub {n : Nat} (D : Digraph n) (L : List (Fin n × Fin n))
    (H : Digraph n) (hsub : SubDigraph H D) :
    SubDigraph (buildMaxAcyclicAux D L H) D := by
  induction L generalizing H with
  | nil => exact hsub
  | cons p ps ih => exact ih (tryAddArc D H p) (tryAddArc_sub D H p hsub)

theorem buildMaxAcyclicAux_acyclic {n : Nat} (D : Digraph n) (L : List (Fin n × Fin n))
    (H : Digraph n) (hacyc : IsAcyclic H) :
    IsAcyclic (buildMaxAcyclicAux D L H) := by
  induction L generalizing H with
  | nil => exact hacyc
  | cons p ps ih => exact ih (tryAddArc D H p) (tryAddArc_acyclic D H p hacyc)

theorem buildMaxAcyclicAux_maximal {n : Nat} (D : Digraph n) (L : List (Fin n × Fin n))
    (H : Digraph n) {u v : Fin n} (hmem : (u, v) ∈ L) (harc : D.arc u v = true) :
    (buildMaxAcyclicAux D L H).arc u v = true ∨
    reach (buildMaxAcyclicAux D L H).arc v u = true := by
  induction L generalizing H with
  | nil => cases hmem
  | cons p ps ih =>
    cases hmem with
    | head =>
      simp only [buildMaxAcyclicAux]
      have hmono := buildMaxAcyclicAux_mono D ps (tryAddArc D H (u, v))
      rcases tryAddArc_resolved D H (u, v) harc with h1 | h2
      · exact Or.inl (hmono u v h1)
      · exact Or.inr (reach_mono_rel hmono h2)
    | tail _ hps =>
      exact ih (tryAddArc D H p) hps

/-- Constructive maximal acyclic sub-digraph `H ⊆ D`. -/
def maximalAcyclicSub {n : Nat} (D : Digraph n) : Digraph n :=
  buildMaxAcyclicAux D (allPairs n) (emptyDigraph n)

theorem maximalAcyclicSub_sub {n : Nat} (D : Digraph n) :
    SubDigraph (maximalAcyclicSub D) D :=
  buildMaxAcyclicAux_sub D (allPairs n) (emptyDigraph n)
    (fun _ _ h => False.elim (Bool.false_ne_true h))

theorem maximalAcyclicSub_acyclic {n : Nat} (D : Digraph n) :
    IsAcyclic (maximalAcyclicSub D) :=
  buildMaxAcyclicAux_acyclic D (allPairs n) (emptyDigraph n) (emptyDigraph_acyclic n)

theorem maximalAcyclicSub_maximal {n : Nat} (D : Digraph n) {u v : Fin n}
    (harc : D.arc u v = true) :
    (maximalAcyclicSub D).arc u v = true ∨ reach (maximalAcyclicSub D).arc v u = true :=
  buildMaxAcyclicAux_maximal D (allPairs n) (emptyDigraph n) (mem_allPairs u v) harc

/-- Constructive `k`-coloring of `G` from ANY orientation `D` (acyclic OR cyclic)
    having no simple directed path of `k` edges (`k + 1` vertices). -/
def gallaiRoyColoring {n k : Nat} {G : SimpleGraph n} (D : Digraph n)
    (hori : IsOrientation G D) (hno : ¬ HasSimpleDirectedPath D k) :
    { c : Fin n → Fin k // IsProperColoring G c } :=
  let H := maximalAcyclicSub D
  have hsub : SubDigraph H D := maximalAcyclicSub_sub D
  have hacyc : IsAcyclic H := maximalAcyclicSub_acyclic D
  have hnoH : ¬ HasSimpleDirectedPath H k := by
    rintro ⟨u, v, w, hnd⟩
    exact hno ⟨u, v, w.mapRel hsub, (Walk.toList_mapRel hsub w).symm ▸ hnd⟩
  -- Use longestEndingAt H as the coloring!
  have hbound : ∀ v : Fin n, longestEndingAt H v < k := by
    intro v
    by_cases hlt : longestEndingAt H v < k
    · exact hlt
    · exfalso
      obtain ⟨u, ⟨w⟩⟩ := longestEndingStep_has_walk H n v
      have hge : k ≤ longestEndingAt H v := by omega
      have hex : ∀ {a b : Fin n} {m : Nat} (p : Walk H.arc a b m),
          k ≤ m → HasSimpleDirectedPath H k := by
        intro a b m p
        induction p with
        | nil x =>
          intro hkm
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨x, x, Walk.nil x, by simp [Walk.toList]⟩
        | @cons x y z r hxy rest ih =>
          intro hkm
          by_cases heq : k = r + 1
          · subst heq
            exact ⟨x, z, Walk.cons hxy rest, acyclic_walk_nodup hacyc (Walk.cons hxy rest)⟩
          · exact ih (by omega)
      exact hnoH (hex w hge)
  ⟨fun v => ⟨longestEndingAt H v, hbound v⟩, by
    intro u v huv
    have hne : u ≠ v := G.adj_ne huv
    intro heq
    have hval : longestEndingAt H u = longestEndingAt H v := congrArg Fin.val heq
    have hstep : ∀ a b : Fin n, a ≠ b → D.arc a b = true →
        longestEndingAt H a ≠ longestEndingAt H b := by
      intro a b hab harc
      rcases maximalAcyclicSub_maximal D harc with hH | hreach
      · have hlt := longestEndingAt_lt_of_pos_walk hacyc Nat.zero_lt_one
          (Walk.cons hH (Walk.nil b))
        omega
      · let ⟨l, ⟨w, _⟩⟩ := extractWalk H.arc n b a hreach
        have hlpos : 0 < l := by
          cases l with
          | zero =>
            cases w with
            | nil _ => exact False.elim (hab rfl)
          | succ _ => exact Nat.succ_pos _
        have hlt := longestEndingAt_lt_of_pos_walk hacyc hlpos w
        omega
    rcases hori.2 u v huv with huvD | hvuD
    · exact hstep u v hne huvD hval
    · exact hstep v u hne.symm hvuD hval.symm⟩

/-- **THEOREM 2B (Universal Gallai-Roy-Hasse-Vitaver Theorem — ALL Orientations):**
    For EVERY finite graph `G` and EVERY orientation `D` of `G` (acyclic or cyclic),
    if `D` has no simple directed path of `k` edges (`k + 1` vertices), then `G` admits
    a proper `k`-coloring. -/
theorem gallai_roy_theorem_all_graphs {n k : Nat} (G : SimpleGraph n) (D : Digraph n)
    (hori : IsOrientation G D) (hno : ¬ HasSimpleDirectedPath D k) :
    HasProperColoring G k := by
  let ⟨c, hc⟩ := gallaiRoyColoring D hori hno
  exact ⟨c, hc⟩

/-- **COROLLARY (Universal Directed Path Lower Bound):**
    If `χ(G) > k` (i.e. `¬ HasProperColoring G k`), then EVERY orientation `D` of `G`
    cannot avoid having a simple directed path of `k` edges (`k + 1` vertices).
    (Constructive double-negation-free version via decidability of `HasSimpleDirectedPath`
    follows below.) -/
theorem gallai_roy_not_avoid_long_path {n k : Nat} (G : SimpleGraph n) (D : Digraph n)
    (hori : IsOrientation G D) (hnoCol : ¬ HasProperColoring G k) :
    ¬ ¬ HasSimpleDirectedPath D k :=
  fun hno => hnoCol (gallai_roy_theorem_all_graphs G D hori hno)

/-- Constructive existence of a simple directed path of `k` edges in EVERY orientation
    when `¬ HasProperColoring G k` (direct extraction from `maximalAcyclicSub D` — ZERO Choice!). -/
theorem gallai_roy_long_path_all_orientations {n k : Nat} (G : SimpleGraph n) (D : Digraph n)
    (hori : IsOrientation G D) (hnoCol : ¬ HasProperColoring G k) :
    HasSimpleDirectedPath D k := by
  let H := maximalAcyclicSub D
  have hsub : SubDigraph H D := maximalAcyclicSub_sub D
  have hacyc : IsAcyclic H := maximalAcyclicSub_acyclic D
  -- Check decidably whether some vertex v has longestEndingAt H v ≥ k!
  match hfind : (List.finRange n).find? (fun v => decide (k ≤ longestEndingAt H v)) with
  | some v =>
    have hge : k ≤ longestEndingAt H v := by
      have hcond := @List.find?_some _ (fun x => decide (k ≤ longestEndingAt H x)) _ _ hfind
      exact of_decide_eq_true hcond
    obtain ⟨u, ⟨w⟩⟩ := longestEndingStep_has_walk H n v
    have hex : ∀ {a b : Fin n} {m : Nat} (p : Walk H.arc a b m),
        k ≤ m → HasSimpleDirectedPath D k := by
      intro a b m p
      induction p with
      | nil x =>
        intro hkm
        have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨x, x, Walk.nil x, by simp [Walk.toList]⟩
      | @cons x y z r hxy rest ih =>
        intro hkm
        by_cases heq : k = r + 1
        · subst heq
          have hndH : (Walk.cons hxy rest).toList.Nodup :=
            acyclic_walk_nodup hacyc (Walk.cons hxy rest)
          exact ⟨x, z, (Walk.cons hxy rest).mapRel hsub,
            (Walk.toList_mapRel hsub (Walk.cons hxy rest)).symm ▸ hndH⟩
        · exact ih (by omega)
    exact hex w hge
  | none =>
    exfalso
    have hbound : ∀ v : Fin n, longestEndingAt H v < k := by
      intro v
      have hfalse := List.find?_eq_none.mp hfind v (List.mem_finRange v)
      simp only [decide_eq_true_eq] at hfalse
      omega
    apply hnoCol
    refine ⟨fun v => ⟨longestEndingAt H v, hbound v⟩, ?_⟩
    intro u v huv heq
    have hne : u ≠ v := G.adj_ne huv
    have hval : longestEndingAt H u = longestEndingAt H v := congrArg Fin.val heq
    have hstep : ∀ a b : Fin n, a ≠ b → D.arc a b = true →
        longestEndingAt H a ≠ longestEndingAt H b := by
      intro a b hab harc
      rcases maximalAcyclicSub_maximal D harc with hH | hreach
      · have hlt := longestEndingAt_lt_of_pos_walk hacyc Nat.zero_lt_one
          (Walk.cons hH (Walk.nil b))
        omega
      · let ⟨l, ⟨w, _⟩⟩ := extractWalk H.arc n b a hreach
        have hlpos : 0 < l := by
          cases l with
          | zero =>
            cases w with
            | nil _ => exact False.elim (hab rfl)
          | succ _ => exact Nat.succ_pos _
        have hlt := longestEndingAt_lt_of_pos_walk hacyc hlpos w
        omega
    rcases hori.2 u v huv with huvD | hvuD
    · exact hstep u v hne huvD hval
    · exact hstep v u hne.symm hvuD hval.symm

end GraphColoring
