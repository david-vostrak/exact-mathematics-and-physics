-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Paper48/Basic.lean
  Core graph, reflection-cut, and bipartite involution definitions and lemmas.
  100% Choice-Free Lean 4.34.1 (zero Mathlib, zero Classical.choice, zero sorry).
-/

namespace Paper48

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

/-- A Cauchy-Schwarz reflection cut (cut involution) of a graph `H`. -/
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

/-- A walk avoiding a predicate `avoid : V → Prop`. -/
inductive WalkAvoid {V : Type} (H : Graph V) (avoid : V → Prop) : V → V → Prop where
  | nil {u : V} : ¬ avoid u → WalkAvoid H avoid u u
  | cons {u w v : V} : ¬ avoid u → H.adj u w → WalkAvoid H avoid w v → WalkAvoid H avoid u v

theorem WalkAvoid.start_not_avoid {V : Type} {H : Graph V} {avoid : V → Prop} {u v : V}
    (p : WalkAvoid H avoid u v) : ¬ avoid u := by
  cases p with
  | nil hu => exact hu
  | cons hu _ _ => exact hu

theorem WalkAvoid.symm {V : Type} {H : Graph V} {avoid : V → Prop} {u v : V}
    (p : WalkAvoid H avoid u v) : WalkAvoid H avoid v u := by
  induction p with
  | nil hu => exact WalkAvoid.nil hu
  | cons hu hadj _ ih =>
    have append_edge : ∀ {a b c : V}, WalkAvoid H avoid a b → H.adj b c → ¬ avoid c →
        WalkAvoid H avoid a c := by
      intro a b c wab hbc hc
      induction wab with
      | nil ha => exact WalkAvoid.cons ha hbc (WalkAvoid.nil hc)
      | cons ha hab _ ih2 => exact WalkAvoid.cons ha hab (ih2 hbc)
    exact append_edge ih (H.symm hadj) hu

/-- A single step of a reflection cut keeps a non-fixed neighbor in `L`. -/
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

/-- Walk-to-Image Obstruction Lemma. -/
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

/-- Bipartite Part-Preservation Lemma. -/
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

/-- Any automorphism of a connected bipartite graph preserves or swaps the bipartition. -/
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

end Paper48
