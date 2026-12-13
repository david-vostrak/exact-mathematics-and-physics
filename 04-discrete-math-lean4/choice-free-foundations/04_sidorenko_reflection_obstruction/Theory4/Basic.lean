-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Theory4/Basic.lean
  Core definitions and universal obstruction lemmas for Cauchy-Schwarz
  reflection cuts (cut involutions) in simple and bipartite graphs.
  100% Choice-Free Lean 4 (zero Mathlib, zero Classical.choice, zero sorry).
-/

namespace Theory4

/-- A simple undirected graph on vertex type `V`. -/
structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v : V}, adj u v → adj v u
  loopless : ∀ (v : V), ¬ adj v v

/-- An automorphism of a graph `H`. -/
structure GraphAut {V : Type} (H : Graph V) where
  toFun : V → V
  invFun : V → V
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  map_adj : ∀ {u v}, H.adj u v → H.adj (toFun u) (toFun v)
  map_adj_inv : ∀ {u v}, H.adj (toFun u) (toFun v) → H.adj u v

/-- A Cauchy-Schwarz reflection cut (cut involution) of a graph `H`:
    an involutive automorphism `tau ≠ id` together with a half-side `inL`
    partitioning `V \ Fix(tau)` into `L ⊔ tau(L)` with no edges between `L` and `tau(L)`. -/
structure ReflectionCut {V : Type} (H : Graph V) where
  tau : GraphAut H
  tau_invol : ∀ v, tau.toFun (tau.toFun v) = v
  tau_ne_id : ∃ v, tau.toFun v ≠ v
  inL : V → Prop
  disj_fix : ∀ v, inL v → tau.toFun v ≠ v
  disj_swap : ∀ v, inL v → ¬ inL (tau.toFun v)
  cover_nonfix : ∀ v, tau.toFun v ≠ v → inL v ∨ inL (tau.toFun v)
  no_cross_edge : ∀ {u v}, inL u → inL (tau.toFun v) → ¬ H.adj u v

/-- A walk in `H` between `u` and `v`. -/
inductive Walk {V : Type} (H : Graph V) : V → V → Prop where
  | nil (u : V) : Walk H u u
  | cons {u w v : V} : H.adj u w → Walk H w v → Walk H u v

theorem Walk.symm {V : Type} {H : Graph V} {u v : V} (p : Walk H u v) : Walk H v u := by
  induction p with
  | nil _ => exact Walk.nil _
  | cons h _ ih =>
    have rec_app : ∀ {a b c : V}, Walk H a b → H.adj b c → Walk H a c := by
      intro a b c wab hbc
      induction wab with
      | nil _ => exact Walk.cons hbc (Walk.nil _)
      | cons hab _ ih2 => exact Walk.cons hab (ih2 hbc)
    exact rec_app ih (H.symm h)

theorem Walk.trans {V : Type} {H : Graph V} {u w v : V}
    (p : Walk H u w) (q : Walk H w v) : Walk H u v := by
  induction p with
  | nil _ => exact q
  | cons h _ ih => exact Walk.cons h (ih q)

/-- A walk in `H - S` avoiding a predicate `avoid : V → Prop`. -/
inductive WalkAvoid {V : Type} (H : Graph V) (avoid : V → Prop) : V → V → Prop where
  | nil {u : V} : ¬ avoid u → WalkAvoid H avoid u u
  | cons {u w v : V} : ¬ avoid u → H.adj u w → WalkAvoid H avoid w v → WalkAvoid H avoid u v

theorem WalkAvoid.trans {V : Type} {H : Graph V} {avoid : V → Prop} {u w v : V}
    (p : WalkAvoid H avoid u w) (q : WalkAvoid H avoid w v) : WalkAvoid H avoid u v := by
  induction p with
  | nil _ => exact q
  | cons hu hadj _ ih => exact WalkAvoid.cons hu hadj (ih q)

theorem WalkAvoid.end_not_avoid {V : Type} {H : Graph V} {avoid : V → Prop} {u v : V}
    (p : WalkAvoid H avoid u v) : ¬ avoid v := by
  induction p with
  | nil hu => exact hu
  | cons _ _ _ ih => exact ih

theorem WalkAvoid.start_not_avoid {V : Type} {H : Graph V} {avoid : V → Prop} {u v : V}
    (p : WalkAvoid H avoid u v) : ¬ avoid u := by
  cases p with
  | nil hu => exact hu
  | cons hu _ _ => exact hu

theorem WalkAvoid.symm {V : Type} {H : Graph V} {avoid : V → Prop} {u v : V}
    (p : WalkAvoid H avoid u v) : WalkAvoid H avoid v u := by
  induction p with
  | nil hu => exact WalkAvoid.nil hu
  | cons hu hadj rest ih =>
    have append_edge : ∀ {a b c : V}, WalkAvoid H avoid a b → H.adj b c → ¬ avoid c →
        WalkAvoid H avoid a c := by
      intro a b c wab hbc hc
      induction wab with
      | nil ha => exact WalkAvoid.cons ha hbc (WalkAvoid.nil hc)
      | cons ha hab _ ih2 => exact WalkAvoid.cons ha hab (ih2 hbc)
    exact append_edge ih (H.symm hadj) hu

/-- Helper: a single step of a reflection cut keeps a non-fixed neighbor in `L`. -/
theorem step_stays_in_L {V : Type} {H : Graph V} (rc : ReflectionCut H)
    {u w : V} (hu : rc.inL u) (hadj : H.adj u w) (hw : rc.tau.toFun w ≠ w) :
    rc.inL w := by
  cases rc.cover_nonfix w hw with
  | inl h => exact h
  | inr h => exact False.elim (rc.no_cross_edge hu h hadj)

/-- Any walk avoiding `Fix(tau)` that starts in `L` must end in `L`. -/
theorem walk_stays_in_L {V : Type} {H : Graph V} (rc : ReflectionCut H)
    {u v : V} (p : WalkAvoid H (fun x => rc.tau.toFun x = x) u v) (hu : rc.inL u) :
    rc.inL v := by
  induction p with
  | nil _ => exact hu
  | cons _ hadj rest ih =>
    exact ih (step_stays_in_L rc hu hadj rest.start_not_avoid)

/-- Core Walk-to-Image Obstruction Lemma:
    If some non-fixed vertex `u` is connected to `tau(u)` by a walk in `H - Fix(tau)`,
    then `tau` cannot support a reflection cut. -/
theorem no_reflection_cut_of_walk_to_image {V : Type} {H : Graph V} (rc : ReflectionCut H)
    {u : V} (p : WalkAvoid H (fun x => rc.tau.toFun x = x) u (rc.tau.toFun u)) :
    False := by
  have hu_nf : rc.tau.toFun u ≠ u := p.start_not_avoid
  cases rc.cover_nonfix u hu_nf with
  | inl huL =>
    have htuL : rc.inL (rc.tau.toFun u) := walk_stays_in_L rc p huL
    exact rc.disj_swap u huL htuL
  | inr htuL =>
    have huL : rc.inL u := walk_stays_in_L rc p.symm htuL
    exact rc.disj_swap u huL htuL

/-- General Connectivity-Fixed-Point Obstruction Theorem:
    If for every non-identity involution `tau`, `H - Fix(tau)` is connected
    (every pair of non-fixed vertices is joined by a walk avoiding `Fix(tau)`),
    then `H` admits zero Cauchy-Schwarz reflection cuts. -/
theorem no_reflection_cut_of_conn_off_fix {V : Type} {H : Graph V}
    (hconn : ∀ (tau : GraphAut H),
      (∀ v, tau.toFun (tau.toFun v) = v) →
      (∃ v, tau.toFun v ≠ v) →
      ∀ u v, tau.toFun u ≠ u → tau.toFun v ≠ v →
        WalkAvoid H (fun x => tau.toFun x = x) u v)
    (rc : ReflectionCut H) : False := by
  obtain ⟨u, hu⟩ := rc.tau_ne_id
  have htu : rc.tau.toFun (rc.tau.toFun u) ≠ rc.tau.toFun u := by
    rw [rc.tau_invol u]
    intro heq
    exact hu heq.symm
  have p := hconn rc.tau rc.tau_invol ⟨u, hu⟩ u (rc.tau.toFun u) hu htu
  exact no_reflection_cut_of_walk_to_image rc p

/-- Bipartite Part-Preservation Lemma:
    If `H` is connected and bipartite, then no part-swapping involution can form
    a Cauchy-Schwarz reflection cut. -/
theorem bipartite_no_part_swap_reflection_cut {V : Type} {H : Graph V}
    (color : V → Bool)
    (hconn : ∀ u v : V, Walk H u v)
    (rc : ReflectionCut H)
    (hswap : ∀ v : V, color (rc.tau.toFun v) ≠ color v) : False := by
  obtain ⟨u, _⟩ := rc.tau_ne_id
  have hnf : ∀ x : V, rc.tau.toFun x ≠ x := by
    intro x hx
    have hc := hswap x
    rw [hx] at hc
    exact hc rfl
  have lift : ∀ {a b : V}, Walk H a b → WalkAvoid H (fun x => rc.tau.toFun x = x) a b := by
    intro a b w
    induction w with
    | nil x => exact WalkAvoid.nil (hnf x)
    | cons hadj _ ih => exact WalkAvoid.cons (hnf _) hadj ih
  exact no_reflection_cut_of_walk_to_image rc (lift (hconn u (rc.tau.toFun u)))

/-- Any automorphism of a connected bipartite graph either preserves the bipartition
    or swaps the two parts. -/
theorem aut_bipartite_dichotomy {V : Type} {H : Graph V}
    (color : V → Bool)
    (hbip : ∀ {u v}, H.adj u v → color u ≠ color v)
    (hconn : ∀ u v : V, Walk H u v)
    (tau : GraphAut H) (v0 : V) :
    (∀ v, color (tau.toFun v) = color v) ∨ (∀ v, color (tau.toFun v) ≠ color v) := by
  have hstep : ∀ {a b : V}, H.adj a b →
      ((color (tau.toFun a) = color a ↔ color (tau.toFun b) = color b) ∧
       (color (tau.toFun a) ≠ color a ↔ color (tau.toFun b) ≠ color b)) := by
    intro a b hab
    have h1 := hbip hab
    have h2 := hbip (tau.map_adj hab)
    cases ha : color a <;> cases hb : color b <;>
      cases hta : color (tau.toFun a) <;> cases htb : color (tau.toFun b)
    all_goals
      first
      | (rw [ha, hb] at h1; exact False.elim (h1 rfl))
      | (rw [hta, htb] at h2; exact False.elim (h2 rfl))
      | exact ⟨⟨fun _ => rfl, fun _ => rfl⟩,
               ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩⟩
      | exact ⟨⟨fun h => False.elim (Bool.noConfusion h), fun h => False.elim (Bool.noConfusion h)⟩,
               ⟨fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩⟩
  have hwalk_eq : ∀ {a b : V}, Walk H a b →
      color (tau.toFun a) = color a → color (tau.toFun b) = color b := by
    intro a b w
    induction w with
    | nil _ => exact id
    | cons hab _ ih => intro ha; exact ih ((hstep hab).1.mp ha)
  have hwalk_ne : ∀ {a b : V}, Walk H a b →
      color (tau.toFun a) ≠ color a → color (tau.toFun b) ≠ color b := by
    intro a b w
    induction w with
    | nil _ => exact id
    | cons hab _ ih => intro ha; exact ih ((hstep hab).2.mp ha)
  cases h0 : (color (tau.toFun v0) == color v0)
  · right
    intro v
    have hne0 : color (tau.toFun v0) ≠ color v0 := by
      intro heq; rw [heq] at h0; simp at h0
    exact hwalk_ne (hconn v0 v) hne0
  · left
    intro v
    have heq0 : color (tau.toFun v0) = color v0 := by
      cases hta : color (tau.toFun v0) <;> cases ha : color v0 <;>
        rw [hta, ha] at h0 <;> first | rfl | exact False.elim (Bool.noConfusion h0)
    exact hwalk_eq (hconn v0 v) heq0

/-- A finite decidable simple graph on `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

def FinGraph.toGraph {n : Nat} (H : FinGraph n) : Graph (Fin n) where
  adj u v := H.adj u v = true
  symm h := by rw [H.symm]; exact h
  loopless v h := by rw [H.loopless] at h; exact Bool.noConfusion h

/-- Degree of vertex `v` in a finite graph `H` on `Fin n`. -/
def FinGraph.deg {n : Nat} (H : FinGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => H.adj v u)).length

/-- Decidable reflection cut on a finite graph `FinGraph n`. -/
structure FinReflectionCut {n : Nat} (H : FinGraph n) where
  tau : GraphAut H.toGraph
  tau_invol : ∀ v, tau.toFun (tau.toFun v) = v
  tau_ne_id : ∃ v, tau.toFun v ≠ v
  inL : Fin n → Bool
  disj_fix : ∀ v, inL v = true → tau.toFun v ≠ v
  disj_swap : ∀ v, inL v = true → inL (tau.toFun v) = false
  cover_nonfix : ∀ v, tau.toFun v ≠ v → inL v = true ∨ inL (tau.toFun v) = true
  no_cross_edge : ∀ u v, inL u = true → inL (tau.toFun v) = true → H.adj u v = false

def FinReflectionCut.toReflectionCut {n : Nat} {H : FinGraph n}
    (rc : FinReflectionCut H) : ReflectionCut H.toGraph where
  tau := rc.tau
  tau_invol := rc.tau_invol
  tau_ne_id := rc.tau_ne_id
  inL v := rc.inL v = true
  disj_fix := rc.disj_fix
  disj_swap v hv htv := by
    have := rc.disj_swap v hv
    rw [htv] at this
    exact Bool.noConfusion this
  cover_nonfix := rc.cover_nonfix
  no_cross_edge hu htv hadj := by
    have := rc.no_cross_edge _ _ hu htv
    change H.adj _ _ = true at hadj
    rw [this] at hadj
    exact Bool.noConfusion hadj

/-- Filtering a `Nodup` list preserves `Nodup`. -/
theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filter_cons]
    cases p a
    · exact ih hl.2
    · simp only [ite_true, List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hmem
      exact hl.1 (List.mem_filter.mp hmem).1

/-- Constructive choice-free removal of the first occurrence of `a` from a list. -/
def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: t => if x = a then t else x :: eraseFirst a t

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    (eraseFirst a l).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons x t ih =>
    simp only [eraseFirst, List.length_cons]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ite_false, List.length_cons]
      cases h with
      | head => exact absurd rfl hxa
      | tail _ ht => have := ih ht; omega

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a z : α} {l : List α}
    (hne : z ≠ a) (hz : z ∈ l) : z ∈ eraseFirst a l := by
  induction l with
  | nil => cases hz
  | cons x t ih =>
    simp only [eraseFirst]
    by_cases hxa : x = a
    · simp only [hxa, ite_true]
      cases hz with
      | head => exact absurd hxa hne
      | tail _ ht => exact ht
    · simp only [hxa, ite_false]
      cases hz with
      | head => exact List.mem_cons_self ..
      | tail _ ht => exact List.mem_cons_of_mem x (ih ht)

/-- Choice-free pigeonhole length bound for Nodup sublists. -/
theorem nodup_sublist_length_le {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hnd : l1.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hlen_er := length_eraseFirst_of_mem ha
    have hsub' : ∀ x, x ∈ t → x ∈ eraseFirst a l2 := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact mem_eraseFirst_of_ne hne (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (eraseFirst a l2) hnd.2 hsub'
    simp only [List.length_cons]
    omega

/-- Auxiliary: if `f` is an involution on `Fin n` mapping predicate `P` to `Q`,
    then `filter P (finRange n)` and `filter Q (finRange n)` have equal length. -/
private theorem count_eq_of_invol_fin {n : Nat} (f : Fin n → Fin n)
    (hinv : ∀ x, f (f x) = x) (P Q : Fin n → Bool)
    (hPQ : ∀ x, P x = true ↔ Q (f x) = true) :
    ((List.finRange n).filter P).length = ((List.finRange n).filter Q).length := by
  have finj : ∀ x y, f x = f y → x = y := by
    intro x y h
    have := congrArg f h
    rw [hinv x, hinv y] at this
    exact this
  have hnodup_map : ∀ (l : List (Fin n)), l.Nodup → (l.map f).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons]
      rw [List.nodup_cons] at hl ⊢
      refine ⟨?_, ih hl.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b, hb, hfb⟩ := hmem
      exact hl.1 (finj b a hfb ▸ hb)
  have hnd_range : (List.finRange n).Nodup := List.nodup_finRange n
  have hndP : ((List.finRange n).filter P).Nodup := nodup_filter P hnd_range
  have hndQ : ((List.finRange n).filter Q).Nodup := nodup_filter Q hnd_range
  have hle1 : ((List.finRange n).filter P).length ≤ ((List.finRange n).filter Q).length := by
    have hmap_len : (((List.finRange n).filter P).map f).length =
        ((List.finRange n).filter P).length := List.length_map ..
    rw [← hmap_len]
    apply nodup_sublist_length_le _ _ (hnodup_map _ hndP)
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [List.mem_filter] at hx ⊢
    exact ⟨List.mem_finRange _, (hPQ x).mp hx.2⟩
  have hle2 : ((List.finRange n).filter Q).length ≤ ((List.finRange n).filter P).length := by
    have hmap_len : (((List.finRange n).filter Q).map f).length =
        ((List.finRange n).filter Q).length := List.length_map ..
    rw [← hmap_len]
    apply nodup_sublist_length_le _ _ (hnodup_map _ hndQ)
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [List.mem_filter] at hx ⊢
    refine ⟨List.mem_finRange _, (hPQ (f x)).mpr ?_⟩
    rw [hinv x]
    exact hx.2
  exact Nat.le_antisymm hle1 hle2

/-- Auxiliary: partitioning a list filter by a disjoint covering pair of predicates. -/
private theorem filter_partition_length {α : Type} (l : List α) (P A B : α → Bool)
    (hdisj : ∀ x, P x = true → A x = true → B x = false)
    (hcov : ∀ x, P x = true → A x = true ∨ B x = true) :
    (l.filter P).length =
      (l.filter (fun x => P x && A x)).length + (l.filter (fun x => P x && B x)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter]
    cases hPa : P a
    · simp [ih]
    · cases hcov a hPa with
      | inl hAa =>
        have hBa := hdisj a hPa hAa
        simp [hAa, hBa, ih]
        omega
      | inr hBa =>
        have hAa : A a = false := by
          cases hA : A a
          · rfl
          · have := hdisj a hPa hA
            rw [hBa] at this
            exact Bool.noConfusion this
        simp [hAa, hBa, ih]
        omega

/-- Universal Odd-Degree Independent-Reflection-Cut Obstruction Theorem:
    No connected finite graph in which every vertex has odd degree (in particular,
    no connected d-regular graph with odd d, including all connected cubic bipartite graphs)
    admits an independent-set Cauchy-Schwarz reflection cut. -/
theorem odd_degree_no_indep_reflection_cut {n : Nat} (H : FinGraph n)
    (hconn : ∀ u v : Fin n, Walk H.toGraph u v)
    (hodd : ∀ v : Fin n, H.deg v % 2 = 1)
    (rc : FinReflectionCut H)
    (hindep : ∀ u v : Fin n, rc.tau.toFun u = u → rc.tau.toFun v = v → H.adj u v = false) :
    False := by
  -- First show Fix(tau) is empty because any fixed vertex would have even degree!
  have hno_fix : ∀ s : Fin n, rc.tau.toFun s ≠ s := by
    intro s hs
    have hpart := filter_partition_length (List.finRange n)
      (fun u => H.adj s u)
      (fun u => rc.inL u)
      (fun u => rc.inL (rc.tau.toFun u))
      (fun u _ hLu => rc.disj_swap u hLu)
      (fun u hadj => by
        have hunf : rc.tau.toFun u ≠ u := by
          intro hu
          have := hindep s u hs hu
          rw [this] at hadj
          exact Bool.noConfusion hadj
        exact rc.cover_nonfix u hunf)
    have heq := count_eq_of_invol_fin rc.tau.toFun rc.tau_invol
      (fun u => H.adj s u && rc.inL u)
      (fun u => H.adj s u && rc.inL (rc.tau.toFun u))
      (fun u => by
        simp only [Bool.and_eq_true]
        constructor
        · rintro ⟨hadj, hLu⟩
          have hadj' : H.adj s (rc.tau.toFun u) = true := by
            have := rc.tau.map_adj hadj
            change H.adj (rc.tau.toFun s) (rc.tau.toFun u) = true at this
            rw [hs] at this
            exact this
          rw [rc.tau_invol u]
          exact ⟨hadj', hLu⟩
        · rintro ⟨hadj', hLu⟩
          rw [rc.tau_invol u] at hLu
          have hadj : H.adj s u = true := by
            have h1 : H.toGraph.adj (rc.tau.toFun s) (rc.tau.toFun u) := by
              change H.adj (rc.tau.toFun s) (rc.tau.toFun u) = true
              rw [hs]; exact hadj'
            exact rc.tau.map_adj_inv h1
          exact ⟨hadj, hLu⟩)
    have hdeg_even : H.deg s = 2 * ((List.finRange n).filter (fun u => H.adj s u && rc.inL u)).length := by
      unfold FinGraph.deg
      rw [hpart, ← heq]
      omega
    have hodd_s := hodd s
    rw [hdeg_even] at hodd_s
    omega
  -- Since Fix(tau) = empty and H is connected, any u connects to tau(u) off Fix(tau)!
  obtain ⟨u, _⟩ := rc.tau_ne_id
  have lift : ∀ {a b : Fin n}, Walk H.toGraph a b →
      WalkAvoid H.toGraph (fun x => rc.tau.toFun x = x) a b := by
    intro a b w
    induction w with
    | nil x => exact WalkAvoid.nil (hno_fix x)
    | cons hadj _ ih => exact WalkAvoid.cons (hno_fix _) hadj ih
  exact no_reflection_cut_of_walk_to_image rc.toReflectionCut (lift (hconn u (rc.tau.toFun u)))

end Theory4
