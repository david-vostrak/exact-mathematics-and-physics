-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Paper48/GeneralizedPolygon.lean
  Universal Thick Generalized d-gon Reflection-Cut Obstruction Theorem:
    For EVERY integer d >= 3 and EVERY bipartite graph H of diameter <= d,
    girth >= 2d, and minimum degree >= 3 (in particular, the bipartite
    incidence graph of EVERY finite or infinite thick generalized d-gon,
    unifying projective planes PG(2,q) (d=3), generalized quadrangles GQ(s,t) (d=4),
    generalized hexagons GH(s,t) (d=6), and generalized octagons GO(s,t) (d=8)),
    H admits ZERO Cauchy-Schwarz reflection cuts!
  100% Choice-Free Lean 4.34.1 (zero Mathlib, zero Classical.choice, zero sorry).
-/
import Paper48.Basic

namespace Paper48

/-! ### List-Based Walks, Non-Backtracking Walks, and Cyclic Girth -/

/-- `IsWalk H u vs v`: `u :: vs` is a walk in `H` from `u` to `v` of length `vs.length`. -/
def IsWalk {V : Type} (H : Graph V) : V → List V → V → Prop
  | u, [], v => u = v
  | u, w :: rest, v => H.adj u w ∧ IsWalk H w rest v

/-- `NoBacktrack prev cur rest`: the sequence `prev :: cur :: rest` has no `a, b, a` backtrack. -/
def NoBacktrack {V : Type} : V → V → List V → Prop
  | _, _, [] => True
  | prev, cur, nxt :: rest => prev ≠ nxt ∧ NoBacktrack cur nxt rest

/-- `IsNBWalk H u vs v`: `u :: vs` is a non-backtracking walk from `u` to `v`. -/
def IsNBWalk {V : Type} (H : Graph V) (u : V) (vs : List V) (v : V) : Prop :=
  IsWalk H u vs v ∧
  match vs with
  | [] => True
  | w :: rest => NoBacktrack u w rest

/-- Second-to-last vertex of `u :: vs` (returns `u` if `vs.length ≤ 1`). -/
def penult {V : Type} : V → List V → V
  | u, [] => u
  | u, [_] => u
  | _, w :: x :: rest => penult w (x :: rest)

/-- `IsCycNBWalk H u vs`: `u :: vs` is a nonempty cyclically non-backtracking closed walk at `u`. -/
def IsCycNBWalk {V : Type} (H : Graph V) (u : V) (vs : List V) : Prop :=
  match vs with
  | [] => False
  | w :: rest => IsNBWalk H u (w :: rest) u ∧ penult u (w :: rest) ≠ w

/-- A thick generalized `d`-gon (`d ≥ 3`), given by its bipartite incidence graph `H`
    of diameter `≤ d`, girth `≥ 2d`, and minimum degree `≥ 3` (`s ≥ 2, t ≥ 2`). -/
structure ThickGeneralizedPolygon (V : Type) (d : Nat) where
  H : Graph V
  hd : 3 ≤ d
  color : V → Bool
  hbip : ∀ {u v : V}, H.adj u v → color u ≠ color v
  hdiam : ∀ u v : V, ∃ vs : List V, IsWalk H u vs v ∧ vs.length ≤ d
  hgirth : ∀ {u : V} {vs : List V}, IsCycNBWalk H u vs → 2 * d ≤ vs.length
  hthick : ∀ v : V, ∃ a b c : V,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ H.adj v a ∧ H.adj v b ∧ H.adj v c

/-! ### Elementary Walk & List Combinators -/

private theorem head?_append_ne_nil {α : Type} {xs : List α} (ys : List α) (h : xs ≠ []) :
    (xs ++ ys).head? = xs.head? := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons a as => rfl

theorem IsWalk.toWalk {V : Type} {H : Graph V} {u v : V} {vs : List V}
    (hw : IsWalk H u vs v) : Walk H u v := by
  induction vs generalizing u with
  | nil =>
    cases hw
    exact Walk.nil _
  | cons w rest ih =>
    exact Walk.cons hw.1 (ih hw.2)

theorem IsWalk.append {V : Type} {H : Graph V} {u w v : V} {vs1 vs2 : List V}
    (h1 : IsWalk H u vs1 w) (h2 : IsWalk H w vs2 v) :
    IsWalk H u (vs1 ++ vs2) v := by
  induction vs1 generalizing u with
  | nil =>
    cases h1
    exact h2
  | cons x rest ih =>
    exact ⟨h1.1, ih h1.2⟩

theorem IsWalk.map_aut {V : Type} {H : Graph V} (tau : GraphAut H)
    {u v : V} {vs : List V} (hw : IsWalk H u vs v) :
    IsWalk H (tau.toFun u) (vs.map tau.toFun) (tau.toFun v) := by
  induction vs generalizing u with
  | nil =>
    cases hw
    rfl
  | cons w rest ih =>
    exact ⟨tau.map_adj hw.1, ih hw.2⟩

theorem GraphAut.inj {V : Type} {H : Graph V} (tau : GraphAut H) {a b : V}
    (h : tau.toFun a = tau.toFun b) : a = b := by
  have h1 := congrArg tau.invFun h
  rw [tau.left_inv, tau.left_inv] at h1
  exact h1

theorem NoBacktrack.map_aut {V : Type} {H : Graph V} (tau : GraphAut H)
    {prev cur : V} {rest : List V} (h : NoBacktrack prev cur rest) :
    NoBacktrack (tau.toFun prev) (tau.toFun cur) (rest.map tau.toFun) := by
  induction rest generalizing prev cur with
  | nil => trivial
  | cons nxt tl ih =>
    exact ⟨fun heq => h.1 (tau.inj heq), ih h.2⟩

theorem IsNBWalk.map_aut {V : Type} {H : Graph V} (tau : GraphAut H)
    {u v : V} {vs : List V} (hw : IsNBWalk H u vs v) :
    IsNBWalk H (tau.toFun u) (vs.map tau.toFun) (tau.toFun v) := by
  refine ⟨hw.1.map_aut tau, ?_⟩
  cases vs with
  | nil => trivial
  | cons w rest => exact hw.2.map_aut tau

/-- Reversal of the vertex tail of a walk `u :: vs` ending at `v`. -/
def revWalk {V : Type} : V → List V → List V
  | _, [] => []
  | u, w :: rest => revWalk w rest ++ [u]

theorem revWalk_length {V : Type} (u : V) (vs : List V) :
    (revWalk u vs).length = vs.length := by
  induction vs generalizing u with
  | nil => rfl
  | cons w rest ih =>
    simp [revWalk, ih]

theorem IsWalk.rev {V : Type} {H : Graph V} {u v : V} {vs : List V}
    (hw : IsWalk H u vs v) : IsWalk H v (revWalk u vs) u := by
  induction vs generalizing u with
  | nil =>
    cases hw
    rfl
  | cons w rest ih =>
    exact (ih hw.2).append ⟨H.symm hw.1, rfl⟩

theorem NoBacktrack.append_singleton {V : Type} {prev cur : V} {rest : List V} {z : V}
    (hnb : NoBacktrack prev cur rest) (hlast : penult prev (cur :: rest) ≠ z) :
    NoBacktrack prev cur (rest ++ [z]) := by
  induction rest generalizing prev cur with
  | nil =>
    exact ⟨hlast, trivial⟩
  | cons nxt tl ih =>
    exact ⟨hnb.1, ih hnb.2 hlast⟩

theorem penult_append_singleton {V : Type} (u : V) (vs : List V) (z : V) :
    penult u (vs ++ [z]) = match vs.reverse with
      | [] => u
      | x :: _ => x := by
  induction vs generalizing u with
  | nil => rfl
  | cons w rest ih =>
    cases rest with
    | nil => rfl
    | cons x tl =>
      have h1 : penult u ((w :: x :: tl) ++ [z]) = penult w ((x :: tl) ++ [z]) := rfl
      rw [h1, ih w]
      have hrev : (w :: x :: tl).reverse = (x :: tl).reverse ++ [w] := List.reverse_cons
      rw [hrev]
      cases hr : (x :: tl).reverse with
      | nil =>
        have hlen := congrArg List.length hr
        simp at hlen
      | cons y ys =>
        rfl

theorem IsWalk.last_eq {V : Type} {H : Graph V} {u v : V} {vs : List V}
    (hw : IsWalk H u vs v) (hne : vs ≠ []) :
    match vs.reverse with
    | [] => True
    | x :: _ => x = v := by
  induction vs generalizing u with
  | nil => exact False.elim (hne rfl)
  | cons w rest ih =>
    cases rest with
    | nil =>
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
      exact hw.2
    | cons x tl =>
      have hsub := ih hw.2 (List.cons_ne_nil x tl)
      have hrev : (w :: x :: tl).reverse = (x :: tl).reverse ++ [w] := List.reverse_cons
      rw [hrev]
      cases hr : (x :: tl).reverse with
      | nil =>
        have hlen := congrArg List.length hr
        simp at hlen
      | cons y ys =>
        rw [hr] at hsub
        exact hsub

theorem penult_revWalk {V : Type} {H : Graph V} {u v : V} {w : V} {rest : List V}
    (hw : IsWalk H u (w :: rest) v) :
    penult v (revWalk u (w :: rest)) = w := by
  simp only [revWalk]
  cases rest with
  | nil =>
    cases hw.2
    rfl
  | cons x tl =>
    have h1 : IsWalk H w (x :: tl) v := hw.2
    have hrev : IsWalk H v (revWalk w (x :: tl)) w := h1.rev
    have hne : revWalk w (x :: tl) ≠ [] := by
      intro hempty
      have hlen := congrArg List.length hempty
      rw [revWalk_length] at hlen
      simp at hlen
    rw [penult_append_singleton]
    have hlast := hrev.last_eq hne
    cases hr : (revWalk w (x :: tl)).reverse with
    | nil =>
      have hlen := congrArg List.length hr
      simp at hlen
      exact False.elim (hne hlen)
    | cons y ys =>
      rw [hr] at hlast
      exact hlast

theorem IsNBWalk.rev {V : Type} {H : Graph V} {u v : V} {vs : List V}
    (hw : IsNBWalk H u vs v) : IsNBWalk H v (revWalk u vs) u := by
  refine ⟨hw.1.rev, ?_⟩
  induction vs generalizing u with
  | nil => trivial
  | cons w rest ih =>
    cases rest with
    | nil =>
      cases hw.1.2
      trivial
    | cons x tl =>
      have hsub : IsNBWalk H w (x :: tl) v := ⟨hw.1.2, hw.2.2⟩
      have ih_nb := ih hsub
      have hne : revWalk w (x :: tl) ≠ [] := by
        intro hempty
        have hlen := congrArg List.length hempty
        rw [revWalk_length] at hlen
        simp at hlen
      cases hr : revWalk w (x :: tl) with
      | nil => exact False.elim (hne hr)
      | cons r0 rrest =>
        rw [hr] at ih_nb
        have hpen : penult v (r0 :: rrest) = x := by
          rw [← hr]
          exact penult_revWalk hsub.1
        have hneq : penult v (r0 :: rrest) ≠ u := by
          rw [hpen]
          exact Ne.symm hw.2.1
        have hrev_eq : revWalk u (w :: x :: tl) = r0 :: (rrest ++ [u]) := by
          change revWalk w (x :: tl) ++ [u] = r0 :: (rrest ++ [u])
          rw [hr, List.cons_append]
        rw [hrev_eq]
        exact NoBacktrack.append_singleton ih_nb hneq

/-- Bipartite parity of walk length. -/
theorem IsWalk.parity {V : Type} {H : Graph V} (color : V → Bool)
    (hbip : ∀ {a b}, H.adj a b → color a ≠ color b)
    {u v : V} {vs : List V} (hw : IsWalk H u vs v) :
    (color u = color v ↔ vs.length % 2 = 0) := by
  induction vs generalizing u with
  | nil =>
    cases hw
    simp
  | cons w rest ih =>
    have hstep := hbip hw.1
    have hrest := ih hw.2
    simp only [List.length_cons]
    cases hu : color u <;> cases hw_c : color w <;> cases hv : color v
    all_goals
      simp only [hu, hw_c, hv] at hstep hrest
    · exact False.elim (hstep rfl)
    · exact False.elim (hstep rfl)
    · simp at hrest ⊢; omega
    · simp at hrest ⊢; omega
    · simp at hrest ⊢; omega
    · simp at hrest ⊢; omega
    · exact False.elim (hstep rfl)
    · exact False.elim (hstep rfl)

/-- Every interior vertex of `vs` (all vertices strictly before the last) satisfies `P`. -/
def InteriorAll {V : Type} (P : V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => P x ∧ InteriorAll P (y :: rest)

theorem InteriorAll.tail {V : Type} {P : V → Prop} {x : V} {rest : List V}
    (h : InteriorAll P (x :: rest)) : InteriorAll P rest := by
  cases rest with
  | nil => trivial
  | cons y tl => exact h.2

theorem InteriorAll.append {V : Type} {P : V → Prop} {xs ys : List V}
    (hx : ∀ a ∈ xs, P a) (hy : InteriorAll P ys) :
    InteriorAll P (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b bs => exact ⟨hx a (List.mem_cons_self ..), hy⟩
    | cons b tl =>
      exact ⟨hx a (List.mem_cons_self ..),
             ih (fun z hz => hx z (List.mem_cons_of_mem a hz))⟩

theorem InteriorAll.all_of_dropLast {V : Type} {P : V → Prop} {vs : List V}
    (h : InteriorAll P vs) : ∀ x ∈ vs.dropLast, P x := by
  induction vs with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    cases rest with
    | nil => intro x hx; cases hx
    | cons b tl =>
      intro x hx
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b tl), List.mem_cons] at hx
      cases hx with
      | inl heq => exact heq ▸ h.1
      | inr hmem => exact ih h.2 x hmem

theorem InteriorAll.of_all_dropLast {V : Type} {P : V → Prop} {vs : List V}
    (h : ∀ x ∈ vs.dropLast, P x) : InteriorAll P vs := by
  induction vs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b tl =>
      refine ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

/-! ### Backtracking Reduction and Cyclic Peeling -/

/-- Reduce any walk to a non-backtracking walk of length `≤` preserving interior predicate `P`. -/
theorem reduce_to_nb {V : Type} [DecidableEq V] {H : Graph V} {P : V → Prop}
    {u v : V} (vs : List V) (hw : IsWalk H u vs v) (hint : InteriorAll P vs) :
    ∃ vs' : List V, IsNBWalk H u vs' v ∧ vs'.length ≤ vs.length ∧ InteriorAll P vs' := by
  induction vs generalizing u with
  | nil =>
    exact ⟨[], ⟨hw, trivial⟩, Nat.le_refl 0, trivial⟩
  | cons w rest ih =>
    obtain ⟨rest', hnb_r, hlen_r, hint_r⟩ := ih hw.2 hint.tail
    cases rest' with
    | nil =>
      refine ⟨[w], ⟨⟨hw.1, hnb_r.1⟩, trivial⟩, by simp, trivial⟩
    | cons x tl =>
      by_cases hxu : x = u
      · subst hxu
        have htl_nb : IsNBWalk H x tl v := by
          refine ⟨hnb_r.1.2, ?_⟩
          cases tl with
          | nil => trivial
          | cons y ys => exact hnb_r.2.2
        exact ⟨tl, htl_nb, by simp only [List.length_cons] at hlen_r ⊢; omega, hint_r.tail⟩
      · have hPw : P w := by
          cases rest with
          | nil => simp at hlen_r
          | cons _ _ => exact hint.1
        refine ⟨w :: x :: tl, ⟨⟨hw.1, hnb_r.1⟩, ⟨Ne.symm hxu, hnb_r.2⟩⟩, ?_, ⟨hPw, hint_r⟩⟩
        simp only [List.length_cons] at hlen_r ⊢
        omega

/-- Split a nonempty NB walk `u → v` into `ws_init : u → penult` and final step `penult — v`. -/
private theorem nb_split_last {V : Type} {H : Graph V} {u v : V} {vs : List V}
    (hnb : IsNBWalk H u vs v) (hne : vs ≠ []) :
    let p := penult u vs
    IsNBWalk H u vs.dropLast p ∧ H.adj p v ∧ vs = vs.dropLast ++ [v] ∧
    revWalk u vs = p :: revWalk u vs.dropLast := by
  induction vs generalizing u with
  | nil => exact False.elim (hne rfl)
  | cons w rest ih =>
    cases rest with
    | nil =>
      cases hnb.1.2
      exact ⟨⟨rfl, trivial⟩, hnb.1.1, rfl, rfl⟩
    | cons x tl =>
      have hsub : IsNBWalk H w (x :: tl) v := ⟨hnb.1.2, hnb.2.2⟩
      obtain ⟨hsub_nb, hsub_adj, hsub_eq, hsub_rev⟩ := ih hsub (List.cons_ne_nil x tl)
      have hdl_cons : (w :: x :: tl).dropLast = w :: (x :: tl).dropLast := rfl
      refine ⟨?_, hsub_adj, ?_, ?_⟩
      · rw [hdl_cons]
        refine ⟨⟨hnb.1.1, hsub_nb.1⟩, ?_⟩
        cases tl with
        | nil =>
          simp only [List.dropLast_singleton]
          trivial
        | cons y ys =>
          have hdl_eq : (x :: y :: ys).dropLast = x :: (y :: ys).dropLast := rfl
          rw [hdl_eq] at hsub_nb ⊢
          exact ⟨hnb.2.1, hsub_nb.2⟩
      · rw [hdl_cons, List.cons_append]
        exact congrArg (w :: ·) hsub_eq
      · rw [hdl_cons]
        change revWalk w (x :: tl) ++ [u] = penult w (x :: tl) :: (revWalk w (x :: tl).dropLast ++ [u])
        rw [hsub_rev, List.cons_append]

private theorem dropLast_isNBWalk_of_penult {V : Type} {H : Graph V} {u w : V} {rest : List V}
    (hnb : IsNBWalk H u (w :: rest) u) (hpen : penult u (w :: rest) = w) :
    ∃ rest' : List V, rest' ≠ [] ∧ IsNBWalk H w rest' w ∧ rest'.length + 2 = (w :: rest).length := by
  cases rest with
  | nil =>
    cases hnb.1.2
    exact False.elim (H.loopless u hnb.1.1)
  | cons x tl =>
    cases tl with
    | nil =>
      have hxu : x = u := hnb.1.2.2
      exact False.elim (hnb.2.1 hxu.symm)
    | cons y ys =>
      have hsub : IsNBWalk H w (x :: y :: ys) u := ⟨hnb.1.2, hnb.2.2⟩
      obtain ⟨hd_nb, _, hd_eq, _⟩ := nb_split_last hsub (List.cons_ne_nil x (y :: ys))
      have hpen_sub : penult w (x :: y :: ys) = w := hpen
      rw [hpen_sub] at hd_nb
      have hlen : (x :: y :: ys).dropLast.length + 1 = (x :: y :: ys).length := by
        have := congrArg List.length hd_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      refine ⟨(x :: y :: ys).dropLast, by simp, hd_nb, ?_⟩
      simp only [List.length_cons] at hlen ⊢
      omega

/-- Peeling Lemma: every nonempty non-backtracking closed walk contains a cyclically
    non-backtracking closed walk of length `≤` its length. -/
theorem peel_closed_nb {V : Type} [DecidableEq V] {H : Graph V} :
    ∀ (k : Nat) (u : V) (vs : List V),
      vs.length ≤ k → vs ≠ [] → IsNBWalk H u vs u →
      ∃ u' : V, ∃ vs' : List V, IsCycNBWalk H u' vs' ∧ vs'.length ≤ vs.length := by
  intro k
  induction k with
  | zero =>
    intro u vs hle hne _
    cases vs with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp at hle
  | succ k' ih =>
    intro u vs hle hne hnb
    cases vs with
    | nil => exact False.elim (hne rfl)
    | cons w rest =>
      by_cases hpen : penult u (w :: rest) = w
      · obtain ⟨rest', hne', hnb', hlen'⟩ := dropLast_isNBWalk_of_penult hnb hpen
        obtain ⟨u', vs', hcyc, hle'⟩ := ih w rest' (by omega) hne' hnb'
        exact ⟨u', vs', hcyc, by omega⟩
      · exact ⟨u, w :: rest, ⟨hnb, hpen⟩, Nat.le_refl _⟩

/-! ### Reflected-Walk Girth Bound (Lemma C) -/

private theorem IsNBWalk.append_of_ne {V : Type} {H : Graph V} {u w v : V}
    {vs1 vs2 : List V}
    (h1 : IsNBWalk H u vs1 w) (h2 : IsNBWalk H w vs2 v)
    (hjoin : ∀ a as b bs, vs1 = a :: as → vs2 = b :: bs → penult u vs1 ≠ b) :
    IsNBWalk H u (vs1 ++ vs2) v := by
  refine ⟨h1.1.append h2.1, ?_⟩
  cases vs1 with
  | nil =>
    cases h1.1
    exact h2.2
  | cons a as =>
    cases vs2 with
    | nil =>
      simp only [List.append_nil]
      exact h1.2
    | cons b bs =>
      have hne : penult u (a :: as) ≠ b := hjoin a as b bs rfl rfl
      have aux : ∀ (l : List V) (p c : V),
          IsWalk H p (c :: l) w → NoBacktrack p c l → penult p (c :: l) ≠ b →
          NoBacktrack p c (l ++ b :: bs) := by
        intro l
        induction l with
        | nil =>
          intro p c hw' _ hne'
          have hcw : c = w := hw'.2
          subst hcw
          exact ⟨hne', h2.2⟩
        | cons x xs ih =>
          intro p c hw' hnb' hne'
          exact ⟨hnb'.1, ih c x hw'.2 hnb'.2 hne'⟩
      exact aux as u a h1.1 h1.2 hne

/-- **Lemma C (Reflected-Walk Girth Bound):**
    Every non-backtracking walk from `s0 ∈ Fix(tau)` to `s1 ∈ Fix(tau)` whose interior
    vertices lie in `L` (and whose first vertex lies in `L`) has length `≥ d`. -/
theorem nbwalk_S_to_S_ge_d {V : Type} [DecidableEq V] {d : Nat}
    (G : ThickGeneralizedPolygon V d) (rc : ReflectionCut G.H)
    {s0 s1 : V} (hs0 : rc.tau.toFun s0 = s0) (hs1 : rc.tau.toFun s1 = s1)
    {u1 : V} {rest : List V}
    (hnb : IsNBWalk G.H s0 (u1 :: rest) s1)
    (hu1 : rc.inL u1) (hint : InteriorAll rc.inL (u1 :: rest)) :
    d ≤ (u1 :: rest).length := by
  have hpenL : rc.inL (penult s0 (u1 :: rest)) := by
    have hne_s1 : u1 ≠ s1 := fun heq => rc.disj_fix u1 hu1 (heq ▸ hs1)
    cases rest with
    | nil => exact False.elim (hne_s1 hnb.1.2)
    | cons x tl =>
      have aux : ∀ (l : List V) (p a b : V),
          rc.inL a → InteriorAll rc.inL (a :: b :: l) → rc.inL (penult p (a :: b :: l)) := by
        intro l
        induction l with
        | nil => intro p a b ha _; exact ha
        | cons c cs ih => intro p a b _ hint'; exact ih a b c hint'.2.1 hint'.2
      exact aux tl s0 u1 x hu1 hint
  have hnb_rev : IsNBWalk G.H s1 (revWalk s0 (u1 :: rest)) s0 := hnb.rev
  have hnb_tau : IsNBWalk G.H (rc.tau.toFun s1) ((revWalk s0 (u1 :: rest)).map rc.tau.toFun)
      (rc.tau.toFun s0) := hnb_rev.map_aut rc.tau
  rw [hs0, hs1] at hnb_tau
  let w2 := (revWalk s0 (u1 :: rest)).map rc.tau.toFun
  have hw2_len : w2.length = (u1 :: rest).length := by
    simp only [w2, List.length_map, revWalk_length]
  obtain ⟨_, _, _, hrev_eq⟩ := nb_split_last hnb (List.cons_ne_nil u1 rest)
  have hw2_eq : w2 = rc.tau.toFun (penult s0 (u1 :: rest)) ::
      (revWalk s0 (u1 :: rest).dropLast).map rc.tau.toFun := by
    simp only [w2, hrev_eq, List.map_cons]
  have hjoin : penult s0 (u1 :: rest) ≠ rc.tau.toFun (penult s0 (u1 :: rest)) :=
    fun heq => rc.disj_fix _ hpenL heq.symm
  have hnb_closed : IsNBWalk G.H s0 ((u1 :: rest) ++ w2) s0 := by
    apply IsNBWalk.append_of_ne hnb hnb_tau
    intro _ _ b bs _ hb
    change w2 = b :: bs at hb
    rw [hw2_eq] at hb
    injection hb with hb0 _
    rw [← hb0]
    exact hjoin
  have hpen_closed : penult s0 ((u1 :: rest) ++ w2) = rc.tau.toFun u1 := by
    have hpen_w2 : penult s1 w2 = rc.tau.toFun u1 := by
      have hpen_rev : penult s1 (revWalk s0 (u1 :: rest)) = u1 := penult_revWalk hnb.1
      have hpen_map : ∀ (a : V) (l : List V),
          penult (rc.tau.toFun a) (l.map rc.tau.toFun) = rc.tau.toFun (penult a l) := by
        intro a l
        induction l generalizing a with
        | nil => rfl
        | cons b bs ih =>
          cases bs with
          | nil => rfl
          | cons c cs =>
            simp only [List.map_cons, penult]
            exact ih b
      have h1 := hpen_map s1 (revWalk s0 (u1 :: rest))
      rw [hs1, hpen_rev] at h1
      exact h1
    have hpen_app : ∀ (a b : V) (l1 l2 : List V),
        IsWalk G.H a l1 b → l2 ≠ [] → penult a (l1 ++ l2) = penult b l2 := by
      intro a b l1 l2
      induction l1 generalizing a with
      | nil => intro hw' _; cases hw'; rfl
      | cons x xs ih =>
        intro hw' hne2
        cases xs with
        | nil =>
          cases hw'.2
          cases l2 with
          | nil => exact False.elim (hne2 rfl)
          | cons y ys => rfl
        | cons y ys =>
          simp only [List.cons_append, penult]
          exact ih x hw'.2 hne2
    rw [hpen_app s0 s1 (u1 :: rest) w2 hnb.1 (by rw [hw2_eq]; exact List.cons_ne_nil _ _)]
    exact hpen_w2
  have hcyc : IsCycNBWalk G.H s0 ((u1 :: rest) ++ w2) := by
    simp only [IsCycNBWalk, List.cons_append]
    refine ⟨hnb_closed, ?_⟩
    rw [← List.cons_append, hpen_closed]
    exact rc.disj_fix u1 hu1
  have hge := G.hgirth hcyc
  rw [List.length_append, hw2_len] at hge
  omega

/-! ### Extending a Non-Backtracking Path Inside `L` -/

theorem neighbor_in_L_of_short_path {V : Type} [DecidableEq V] {d : Nat}
    (G : ThickGeneralizedPolygon V d) (rc : ReflectionCut G.H)
    {s0 xj : V} (hs0 : rc.tau.toFun s0 = s0)
    {u1 : V} {rest : List V}
    (hnb : IsNBWalk G.H s0 (u1 :: rest) xj)
    (hlen : (u1 :: rest).length ≤ d - 2)
    (hallL : ∀ z ∈ u1 :: rest, rc.inL z)
    {w : V} (hadj : G.H.adj xj w) (hne_prev : w ≠ penult s0 (u1 :: rest)) :
    rc.inL w := by
  have hxjL : rc.inL xj := by
    have hlast := hnb.1.last_eq (List.cons_ne_nil u1 rest)
    cases hr : (u1 :: rest).reverse with
    | nil =>
      have := congrArg List.length hr; simp at this
    | cons z zs =>
      rw [hr] at hlast
      have hz_mem : z ∈ u1 :: rest := List.mem_reverse.mp (by rw [hr]; exact List.mem_cons_self ..)
      exact hlast ▸ hallL z hz_mem
  by_cases hwfix : rc.tau.toFun w = w
  · have hstep : IsNBWalk G.H xj [w] w := ⟨⟨hadj, rfl⟩, trivial⟩
    have hnb_ext : IsNBWalk G.H s0 ((u1 :: rest) ++ [w]) w := by
      apply IsNBWalk.append_of_ne hnb hstep
      intro _ _ b _ _ hb
      injection hb with hb0 _
      rw [← hb0]
      exact Ne.symm hne_prev
    have hint_ext : InteriorAll rc.inL ((u1 :: rest) ++ [w]) :=
      InteriorAll.append hallL (by trivial)
    have hge := nbwalk_S_to_S_ge_d G rc hs0 hwfix (u1 := u1) (rest := rest ++ [w])
      hnb_ext (hallL u1 (List.mem_cons_self ..)) hint_ext
    simp only [List.length_cons, List.length_append, List.length_nil] at hge hlen
    exact False.elim (by omega)
  · exact step_stays_in_L rc hxjL hadj hwfix

theorem build_L_path {V : Type} [DecidableEq V] {d : Nat}
    (G : ThickGeneralizedPolygon V d) (rc : ReflectionCut G.H)
    {s0 x1 : V} (hs0 : rc.tau.toFun s0 = s0) (hadj0 : G.H.adj s0 x1) (hx1L : rc.inL x1) :
    ∀ k : Nat, 1 ≤ k → k ≤ d - 1 →
      ∃ xk : V, ∃ vs : List V,
        vs.length = k ∧
        IsNBWalk G.H s0 vs xk ∧
        (∀ z ∈ vs, rc.inL z) := by
  intro k
  induction k with
  | zero => intro h1; exact False.elim (by omega)
  | succ k' ih =>
    intro _ hle
    cases k' with
    | zero =>
      refine ⟨x1, [x1], rfl, ⟨⟨hadj0, rfl⟩, trivial⟩, ?_⟩
      intro z hz
      simp only [List.mem_singleton] at hz
      exact hz ▸ hx1L
    | succ k'' =>
      obtain ⟨prev_end, vs, hvlen, hnb, hallL⟩ := ih (by omega) (by omega)
      cases vs with
      | nil => simp only [List.length_nil] at hvlen; exact False.elim (by omega)
      | cons u1 rest =>
        obtain ⟨a, b, _, hab, _, _, ha, hb, _⟩ := G.hthick prev_end
        have ⟨w, hw_adj, hw_ne⟩ : ∃ w, G.H.adj prev_end w ∧ w ≠ penult s0 (u1 :: rest) := by
          by_cases hpa : a = penult s0 (u1 :: rest)
          · exact ⟨b, hb, fun hpb => hab (hpa.trans hpb.symm)⟩
          · exact ⟨a, ha, hpa⟩
        have hwL : rc.inL w :=
          neighbor_in_L_of_short_path G rc hs0 hnb (by omega) hallL hw_adj hw_ne
        have hstep : IsNBWalk G.H prev_end [w] w := ⟨⟨hw_adj, rfl⟩, trivial⟩
        have hnb_new : IsNBWalk G.H s0 ((u1 :: rest) ++ [w]) w := by
          apply IsNBWalk.append_of_ne hnb hstep
          intro _ _ b' _ _ hb'
          injection hb' with hb0 _
          rw [← hb0]
          exact Ne.symm hw_ne
        have hlen_new : ((u1 :: rest) ++ [w]).length = k'' + 1 + 1 := by
          simp only [List.length_append, List.length_singleton, hvlen]
        refine ⟨w, (u1 :: rest) ++ [w], hlen_new, hnb_new, ?_⟩
        intro z hz
        simp only [List.mem_append, List.mem_singleton] at hz
        cases hz with
        | inl h => exact hallL z h
        | inr h => exact h ▸ hwL

/-! ### Cancellation Join of Two Non-Backtracking Walks -/

theorem nb_cancel_join {V : Type} [DecidableEq V] {H : Graph V} :
    ∀ (n : Nat) {a b c : V} (ws1 ws2 : List V),
      ws1.length = n →
      IsNBWalk H a ws1 b → IsNBWalk H b ws2 c →
      ∃ k : Nat, ∃ ws : List V,
        k ≤ ws1.length ∧ k ≤ ws2.length ∧
        ws.length + 2 * k = ws1.length + ws2.length ∧
        IsNBWalk H a ws c ∧
        (∀ z ∈ ws.dropLast, z ∈ ws1 ∨ z ∈ ws2.dropLast) ∧
        (k < ws1.length → ws.head? = ws1.head?) ∧
        (k = ws1.length → ∃ suf : List V, ws2 = revWalk a ws1 ++ suf) ∧
        (k = 0 → ∀ x xs y ys, ws1 = x :: xs → ws2 = y :: ys → y ≠ penult a ws1) := by
  intro n
  induction n with
  | zero =>
    intro a b c ws1 ws2 hlen h1 h2
    cases ws1 with
    | cons _ _ => simp only [List.length_cons] at hlen; exact False.elim (by omega)
    | nil =>
      cases h1.1
      refine ⟨0, ws2, Nat.le_refl 0, Nat.zero_le _, by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_add], h2,
        fun z hz => Or.inr hz, fun h => False.elim (by omega), fun _ => ⟨ws2, rfl⟩,
        fun _ _ _ _ _ h1' _ => nomatch h1'⟩
  | succ n' ih =>
    intro a b c ws1 ws2 hlen h1 h2
    have hne1 : ws1 ≠ [] := by
      intro hempty; rw [hempty] at hlen; simp only [List.length_nil] at hlen; exact False.elim (by omega)
    obtain ⟨h1_init, h1_adj, h1_eq, h1_rev⟩ := nb_split_last h1 hne1
    let p := penult a ws1
    have hlen_init : ws1.dropLast.length = n' := by
      have := congrArg List.length h1_eq
      simp only [List.length_append, List.length_singleton] at this
      omega
    cases ws2 with
    | nil =>
      cases h2.1
      refine ⟨0, ws1, Nat.zero_le _, Nat.le_refl 0, by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero], h1,
        fun z hz => Or.inl (by rw [h1_eq]; exact List.mem_append_left _ hz),
        fun _ => rfl, fun h => False.elim (by omega), fun _ _ _ _ _ _ h2' => nomatch h2'⟩
    | cons y ys =>
      by_cases hyp : y = p
      · subst hyp
        have hys_nb : IsNBWalk H p ys c := by
          refine ⟨h2.1.2, ?_⟩
          cases ys with
          | nil => trivial
          | cons z zs => exact h2.2.2
        obtain ⟨k', ws, hk1, hk2, hsum, hnb_ws, hdrop, hhead, hfull, _⟩ :=
          ih ws1.dropLast ys hlen_init h1_init hys_nb
        refine ⟨k' + 1, ws, by omega, by simp only [List.length_cons]; omega,
          by simp only [List.length_cons] at hsum ⊢; omega, hnb_ws, ?_, ?_, ?_, fun h => False.elim (by omega)⟩
        · intro z hz
          cases hdrop z hz with
          | inl h => exact Or.inl (by rw [h1_eq]; exact List.mem_append_left _ h)
          | inr h =>
            right
            cases ys with
            | nil => cases h
            | cons _ _ =>
              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons]
              exact Or.inr h
        · intro hlt
          have hlt' : k' < ws1.dropLast.length := by omega
          have hne_init : ws1.dropLast ≠ [] := by
            intro he; rw [he] at hlt'; simp only [List.length_nil] at hlt'; exact False.elim (by omega)
          calc ws.head? = ws1.dropLast.head? := hhead hlt'
            _ = (ws1.dropLast ++ [b]).head? := (head?_append_ne_nil [b] hne_init).symm
            _ = ws1.head? := by rw [← h1_eq]
        · intro heq
          have heq' : k' = ws1.dropLast.length := by omega
          obtain ⟨suf, hsuf⟩ := hfull heq'
          refine ⟨suf, ?_⟩
          rw [h1_rev, List.cons_append, hsuf]
      · have hnb_app : IsNBWalk H a (ws1 ++ y :: ys) c := by
          apply IsNBWalk.append_of_ne h1 h2
          intro _ _ b' _ _ hb'
          injection hb' with hb0 _
          rw [← hb0]
          exact Ne.symm hyp
        refine ⟨0, ws1 ++ y :: ys, Nat.zero_le _, Nat.zero_le _,
          by simp only [List.length_append, List.length_cons, Nat.mul_zero, Nat.add_zero], hnb_app, ?_, ?_,
          fun h => False.elim (by omega), ?_⟩
        · intro z hz
          have hdl_app : (ws1 ++ y :: ys).dropLast = ws1 ++ (y :: ys).dropLast :=
            List.dropLast_append_of_ne_nil (List.cons_ne_nil y ys)
          rw [hdl_app, List.mem_append] at hz
          exact hz
        · intro _
          exact head?_append_ne_nil _ hne1
        · intro _ _ _ y' _ _ hy'
          injection hy' with hy0 _
          rw [← hy0]
          exact hyp

/-- Distance-to-`S` Lower Bound along any `L`-path `s0 - v1 - ... - vk` (`k ≥ 1`). -/
theorem dist_to_S_lower_bound {V : Type} [DecidableEq V] {d : Nat}
    (G : ThickGeneralizedPolygon V d) (rc : ReflectionCut G.H)
    {s0 vk s' : V} (hs0 : rc.tau.toFun s0 = s0) (hs' : rc.tau.toFun s' = s')
    {ws1 ws2 : List V} (hne1 : ws1 ≠ [])
    (h1 : IsNBWalk G.H s0 ws1 vk) (hall1 : ∀ z ∈ ws1, rc.inL z)
    (h2 : IsNBWalk G.H vk ws2 s') (hint2 : InteriorAll rc.inL ws2) :
    (ws2.length = ws1.length ∧ s' = s0) ∨
    (∃ c : Nat, c < ws1.length ∧ d + 2 * c ≤ ws1.length + ws2.length ∧
      (c = 0 → ws2 ≠ [] ∧ ∀ y ys, ws2 = y :: ys → y ≠ penult s0 ws1)) := by
  obtain ⟨c, ws, hc1, hc2, hsum, hnb_ws, hdrop, hhead, hfull, hzero⟩ :=
    nb_cancel_join ws1.length ws1 ws2 rfl h1 h2
  by_cases hceq : c = ws1.length
  · left
    obtain ⟨suf, hsuf⟩ := hfull hceq
    cases ws1 with
    | nil => exact False.elim (hne1 rfl)
    | cons u1 rest =>
      cases suf with
      | nil =>
        rw [List.append_nil] at hsuf
        have hlen_eq : ws2.length = (u1 :: rest).length := by rw [hsuf, revWalk_length]
        have hrev_w : IsWalk G.H vk (revWalk s0 (u1 :: rest)) s0 := h1.1.rev
        rw [← hsuf] at hrev_w
        have hne2 : ws2 ≠ [] := by
          intro he; rw [he] at hlen_eq; simp only [List.length_nil, List.length_cons] at hlen_eq; omega
        have hlast1 := h2.1.last_eq hne2
        have hlast2 := hrev_w.last_eq hne2
        cases hr : ws2.reverse with
        | nil =>
          have h0 := congrArg List.length hr
          simp only [List.length_reverse, List.length_nil] at h0
          exact False.elim (hne2 (List.eq_nil_of_length_eq_zero h0))
        | cons z zs =>
          rw [hr] at hlast1 hlast2
          exact ⟨hlen_eq, hlast1.symm.trans hlast2⟩
      | cons z zs =>
        have hs0_mem : s0 ∈ ws2.dropLast := by
          rw [hsuf, List.dropLast_append_of_ne_nil (List.cons_ne_nil z zs)]
          apply List.mem_append_left
          simp only [revWalk, List.mem_append, List.mem_singleton]
          exact Or.inr trivial
        have hs0_L : rc.inL s0 := InteriorAll.all_of_dropLast hint2 s0 hs0_mem
        exact False.elim (rc.disj_fix s0 hs0_L hs0)
  · right
    have hclt : c < ws1.length := by omega
    cases hws1 : ws1 with
    | nil => exact False.elim (hne1 hws1)
    | cons u1 rest =>
      rw [hws1] at hclt hhead h1 hall1 hsum hdrop hzero
      have hhd := hhead hclt
      cases ws with
      | nil => simp only [List.head?_nil, List.head?_cons] at hhd; exact nomatch hhd
      | cons w0 wrest =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        have hw0_eq : w0 = u1 := hhd
        rw [hw0_eq] at hnb_ws hdrop hsum
        have hint_ws : InteriorAll rc.inL (u1 :: wrest) := by
          apply InteriorAll.of_all_dropLast
          intro z hz
          cases hdrop z hz with
          | inl h => exact hall1 z h
          | inr h => exact InteriorAll.all_of_dropLast hint2 z h
        have hge := nbwalk_S_to_S_ge_d G rc hs0 hs' hnb_ws (hall1 u1 (List.mem_cons_self ..)) hint_ws
        refine ⟨c, hclt, by omega, ?_⟩
        intro hc0
        have hvkL : rc.inL vk := by
          have hlast := h1.1.last_eq (List.cons_ne_nil u1 rest)
          cases hr : (u1 :: rest).reverse with
          | nil =>
            have h0 := congrArg List.length hr
            simp only [List.length_reverse, List.length_nil, List.length_cons] at h0
            exact False.elim (by omega)
          | cons z zs =>
            rw [hr] at hlast
            exact hlast ▸ hall1 z (List.mem_reverse.mp (by rw [hr]; exact List.mem_cons_self ..))
        refine ⟨?_, ?_⟩
        · intro he2
          rw [he2] at h2
          cases h2.1
          exact rc.disj_fix vk hvkL hs'
        · intro y ys h2eq
          exact hzero hc0 u1 rest y ys rfl h2eq

/-! ### Splitting a Walk at the First Fixed Vertex -/

/-- Split any walk starting in `L` and ending outside `L` at its FIRST fixed vertex `s ∈ Fix(tau)`. -/
theorem split_first_fix {V : Type} [DecidableEq V] {H : Graph V} (rc : ReflectionCut H) :
    ∀ {u v : V} (vs : List V),
      IsWalk H u vs v → rc.inL u → ¬ rc.inL v →
      ∃ s : V, ∃ pref suf : List V,
        rc.tau.toFun s = s ∧
        pref ≠ [] ∧
        IsWalk H u pref s ∧
        InteriorAll rc.inL pref ∧
        IsWalk H s suf v ∧
        pref.length + suf.length = vs.length := by
  intro u v vs
  induction vs generalizing u with
  | nil =>
    intro hw hu hnv
    cases hw
    exact False.elim (hnv hu)
  | cons w rest ih =>
    intro hw hu hnv
    by_cases hwfix : rc.tau.toFun w = w
    · refine ⟨w, [w], rest, hwfix, List.cons_ne_nil _ _, ⟨hw.1, rfl⟩, trivial, hw.2, by simp; omega⟩
    · have hwL : rc.inL w := step_stays_in_L rc hu hw.1 hwfix
      obtain ⟨s, pref, suf, hs, hne, hp, hint, hsuf, hlen⟩ := ih hw.2 hwL hnv
      have hint' : InteriorAll rc.inL (w :: pref) := by
        cases pref with
        | nil => exact False.elim (hne rfl)
        | cons _ _ => exact ⟨hwL, hint⟩
      refine ⟨s, w :: pref, suf, hs, List.cons_ne_nil _ _, ⟨hw.1, hp⟩, hint', hsuf, ?_⟩
      simp only [List.length_cons] at hlen ⊢
      omega

/-! ### Main Theorem: Universal Thick Generalized d-gon Reflection-Cut Obstruction -/

/-- **UNIVERSAL THICK GENERALIZED d-GON REFLECTION-CUT OBSTRUCTION THEOREM:**
    For EVERY integer `d ≥ 3` and EVERY thick generalized `d`-gon `G`
    (bipartite incidence graph of diameter `≤ d`, girth `≥ 2d`, and minimum degree `≥ 3`,
     unifying ALL projective planes `PG(2,q)` (`d=3`), generalized quadrangles `GQ(s,t)` (`d=4`),
     generalized hexagons `GH(s,t)` (`d=6`), and generalized octagons `GO(s,t)` (`d=8`),
     finite or infinite), `G.H` admits **ZERO Cauchy-Schwarz reflection cuts**! -/
theorem gp_no_reflection_cut {V : Type} [DecidableEq V] {d : Nat}
    (G : ThickGeneralizedPolygon V d) (rc : ReflectionCut G.H) : False := by
  have hd3 := G.hd
  -- Step 0: Connectivity and bipartition preservation
  have hconn : ∀ u v : V, Walk G.H u v := by
    intro u v
    obtain ⟨vs, hw, _⟩ := G.hdiam u v
    exact hw.toWalk
  obtain ⟨u0, hu0_nf⟩ := rc.tau_ne_id
  have hdich := aut_bipartite_dichotomy G.color G.hbip hconn rc.tau u0
  cases hdich with
  | inr hswap =>
    exact bipartite_no_part_swap_reflection_cut G.color hconn rc hswap
  | inl hpres =>
    -- Step 1: Obtain a boundary edge `s0 — x1` with `s0 ∈ Fix(tau)` and `x1 ∈ L`
    have ⟨uL, huL⟩ : ∃ u : V, rc.inL u := by
      cases rc.cover_nonfix u0 hu0_nf with
      | inl h => exact ⟨u0, h⟩
      | inr h => exact ⟨rc.tau.toFun u0, h⟩
    obtain ⟨w_u, hw_u, _⟩ := G.hdiam uL (rc.tau.toFun uL)
    have hnotL_tu : ¬ rc.inL (rc.tau.toFun uL) := rc.disj_swap uL huL
    obtain ⟨s0, pref0, _, hs0, hne0, hpref0, hint0, _, _⟩ :=
      split_first_fix rc w_u hw_u huL hnotL_tu
    have ⟨x1, hadj_s0_x1, hx1L⟩ : ∃ x1 : V, G.H.adj s0 x1 ∧ rc.inL x1 := by
      have aux : ∀ (a : V) (l : List V), l ≠ [] → IsWalk G.H a l s0 → rc.inL a →
          InteriorAll rc.inL l → ∃ x : V, G.H.adj s0 x ∧ rc.inL x := by
        intro a l
        induction l generalizing a with
        | nil => intro hne; exact False.elim (hne rfl)
        | cons y ys ih =>
          intro _ hw' ha' hint'
          cases ys with
          | nil =>
            cases hw'.2
            exact ⟨a, G.H.symm hw'.1, ha'⟩
          | cons z zs =>
            exact ih y (List.cons_ne_nil z zs) hw'.2 hint'.1 hint'.2
      exact aux uL pref0 hne0 hpref0 huL hint0
    -- Step 2: Set `p = (d - 1) / 2` and `q = d / 2`, so `1 ≤ p ≤ q ≤ p + 1` and `p + q = d - 1`
    let p := (d - 1) / 2
    let q := d / 2
    have hp1 : 1 ≤ p := by omega
    have hp_le : p ≤ d - 2 := by omega
    have hpq : p + q = d - 1 := by omega
    have hq_cases : q = p ∨ q = p + 1 := by omega
    obtain ⟨xp, ws_p, hlen_p, hnb_p, hall_p⟩ :=
      build_L_path G rc hs0 hadj_s0_x1 hx1L p hp1 (by omega)
    have hne_p : ws_p ≠ [] := by intro h; rw [h] at hlen_p; simp only [List.length_nil] at hlen_p; omega
    -- Step 3: At `xp`, pick TWO distinct neighbors `a, b ∈ L \ {penult s0 ws_p}`
    let prev_p := penult s0 ws_p
    obtain ⟨n1, n2, n3, h12, h13, h23, hn1, hn2, hn3⟩ := G.hthick xp
    have ⟨a, b, hab, ha_adj, hb_adj, ha_ne, hb_ne⟩ :
        ∃ a b : V, a ≠ b ∧ G.H.adj xp a ∧ G.H.adj xp b ∧ a ≠ prev_p ∧ b ≠ prev_p := by
      by_cases h1 : n1 = prev_p
      · exact ⟨n2, n3, h23, hn2, hn3, fun h => h12 (h1.trans h.symm), fun h => h13 (h1.trans h.symm)⟩
      · by_cases h2 : n2 = prev_p
        · exact ⟨n1, n3, h13, hn1, hn3, h1, fun h => h23 (h2.trans h.symm)⟩
        · exact ⟨n1, n2, h12, hn1, hn2, h1, h2⟩
    have haL : rc.inL a := by
      cases ws_p with
      | nil => exact False.elim (hne_p rfl)
      | cons _ _ => exact neighbor_in_L_of_short_path G rc hs0 hnb_p (by omega) hall_p ha_adj ha_ne
    have hbL : rc.inL b := by
      cases ws_p with
      | nil => exact False.elim (hne_p rfl)
      | cons _ _ => exact neighbor_in_L_of_short_path G rc hs0 hnb_p (by omega) hall_p hb_adj hb_ne
    -- Extend `ws_p` by `a` to `ws_a : s0 → a` of length `p + 1`
    let ws_a := ws_p ++ [a]
    have hstep_a : IsNBWalk G.H xp [a] a := ⟨⟨ha_adj, rfl⟩, trivial⟩
    have hnb_a : IsNBWalk G.H s0 ws_a a := by
      apply IsNBWalk.append_of_ne hnb_p hstep_a
      intro _ _ b' _ _ hb'
      injection hb' with hb0 _
      rw [← hb0]
      exact Ne.symm ha_ne
    have hlen_a : ws_a.length = p + 1 := by simp only [ws_a, List.length_append, List.length_singleton, hlen_p]
    have hall_a : ∀ z ∈ ws_a, rc.inL z := by
      intro z hz
      simp only [ws_a, List.mem_append, List.mem_singleton] at hz
      cases hz with | inl h => exact hall_p z h | inr h => exact h ▸ haL
    have hpen_a : penult s0 ws_a = xp := by
      simp only [ws_a, penult_append_singleton]
      have hlast := hnb_p.1.last_eq hne_p
      cases hr : ws_p.reverse with
      | nil =>
        have h0 := congrArg List.length hr
        simp only [List.length_reverse, List.length_nil] at h0
        exact False.elim (hne_p (List.eq_nil_of_length_eq_zero h0))
      | cons z zs => rw [hr] at hlast; exact hlast
    -- Extend `ws_p` by `b` to `ws_b0 : s0 → b` of length `p + 1`
    let ws_b0 := ws_p ++ [b]
    have hstep_b : IsNBWalk G.H xp [b] b := ⟨⟨hb_adj, rfl⟩, trivial⟩
    have hnb_b0 : IsNBWalk G.H s0 ws_b0 b := by
      apply IsNBWalk.append_of_ne hnb_p hstep_b
      intro _ _ b' _ _ hb'
      injection hb' with hb0 _
      rw [← hb0]
      exact Ne.symm hb_ne
    have hlen_b0 : ws_b0.length = p + 1 := by simp only [ws_b0, List.length_append, List.length_singleton, hlen_p]
    have hall_b0 : ∀ z ∈ ws_b0, rc.inL z := by
      intro z hz
      simp only [ws_b0, List.mem_append, List.mem_singleton] at hz
      cases hz with | inl h => exact hall_p z h | inr h => exact h ▸ hbL
    have hpen_b0 : penult s0 ws_b0 = xp := by
      simp only [ws_b0, penult_append_singleton]
      have hlast := hnb_p.1.last_eq hne_p
      cases hr : ws_p.reverse with
      | nil =>
        have h0 := congrArg List.length hr
        simp only [List.length_reverse, List.length_nil] at h0
        exact False.elim (hne_p (List.eq_nil_of_length_eq_zero h0))
      | cons z zs => rw [hr] at hlast; exact hlast
    -- Step 4: Construct `b_star ∈ L` at step `q + 1` via branch `b`
    have ⟨b_star, tail_b, hb_starL, htail_nb, htail_head, htail_len, hnb_bstar, hall_bstar, hpen_bstar⟩ :
        ∃ (b_star : V) (tail_b : List V),
          rc.inL b_star ∧
          IsNBWalk G.H xp tail_b b_star ∧
          tail_b.head? = some b ∧
          tail_b.length = q + 1 - p ∧
          IsNBWalk G.H s0 (ws_p ++ tail_b) b_star ∧
          (∀ z ∈ ws_p ++ tail_b, rc.inL z) ∧
          penult s0 (ws_p ++ tail_b) = penult xp tail_b := by
      cases hq_cases with
      | inl hqp =>
        have htlen : ([b] : List V).length = q + 1 - p := by simp only [List.length_singleton]; omega
        refine ⟨b, [b], hbL, hstep_b, rfl, htlen, hnb_b0, hall_b0, hpen_b0⟩
      | inr hqp =>
        have hlen_b0_le : ws_b0.length ≤ d - 2 := by omega
        obtain ⟨m1, m2, _, hm12, _, _, hm1, hm2, _⟩ := G.hthick b
        have ⟨b', hb'_adj, hb'_ne⟩ : ∃ b', G.H.adj b b' ∧ b' ≠ xp := by
          by_cases h1 : m1 = xp
          · exact ⟨m2, hm2, fun h => hm12 (h1.trans h.symm)⟩
          · exact ⟨m1, hm1, h1⟩
        have hne_b0 : ws_b0 ≠ [] := by
          intro h; have := congrArg List.length h; rw [hlen_b0] at this; simp only [List.length_nil] at this; omega
        have hb'L : rc.inL b' := by
          cases hwb0 : ws_b0 with
          | nil => exact False.elim (hne_b0 hwb0)
          | cons u' r' =>
            have hnb' : IsNBWalk G.H s0 (u' :: r') b := hwb0 ▸ hnb_b0
            have hlen' : (u' :: r').length ≤ d - 2 := hwb0 ▸ hlen_b0_le
            have hall' : ∀ z ∈ u' :: r', rc.inL z := hwb0 ▸ hall_b0
            have hne' : b' ≠ penult s0 (u' :: r') := by
              rw [← hwb0, hpen_b0]; exact hb'_ne
            exact neighbor_in_L_of_short_path G rc hs0 hnb' hlen' hall' hb'_adj hne'
        have hstep_b' : IsNBWalk G.H b [b'] b' := ⟨⟨hb'_adj, rfl⟩, trivial⟩
        have hnb_full : IsNBWalk G.H s0 (ws_p ++ [b, b']) b' := by
          have heq : ws_p ++ [b, b'] = ws_b0 ++ [b'] := by
            simp only [ws_b0, List.append_assoc, List.singleton_append]
          rw [heq]
          apply IsNBWalk.append_of_ne hnb_b0 hstep_b'
          intro _ _ c' _ _ hc'
          injection hc' with hc0 _
          rw [← hc0, hpen_b0]
          exact Ne.symm hb'_ne
        have hall_full : ∀ z ∈ ws_p ++ [b, b'], rc.inL z := by
          intro z hz
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with h | h | h
          · exact hall_p z h
          · exact h ▸ hbL
          · exact h ▸ hb'L
        have hpen_full : penult s0 (ws_p ++ [b, b']) = b := by
          have heq : ws_p ++ [b, b'] = ws_b0 ++ [b'] := by
            simp only [ws_b0, List.append_assoc, List.singleton_append]
          rw [heq, penult_append_singleton]
          simp only [ws_b0, List.reverse_append, List.reverse_singleton, List.singleton_append]
        have htlen : ([b, b'] : List V).length = q + 1 - p := by simp only [List.length_cons, List.length_nil]; omega
        refine ⟨b', [b, b'], hb'L, ⟨⟨hb_adj, ⟨hb'_adj, rfl⟩⟩, ⟨Ne.symm hb'_ne, trivial⟩⟩,
          rfl, htlen, hnb_full, hall_full, hpen_full⟩
    let ws_b := ws_p ++ tail_b
    have hlen_b : ws_b.length = q + 1 := by simp only [ws_b, List.length_append, hlen_p, htail_len]; omega
    have hne_b : ws_b ≠ [] := by
      intro h; rw [h] at hlen_b; simp only [List.length_nil] at hlen_b; omega
    -- Step 5: Any walk `P` from `a ∈ L` to `tau(b_star) ∈ tau(L)` of length `≤ d` has length `≤ d - 1`!
    obtain ⟨P, hP_walk, hP_le⟩ := G.hdiam a (rc.tau.toFun b_star)
    have hP_le_dm1 : P.length ≤ d - 1 := by
      have hpar_a := hnb_a.1.parity G.color G.hbip
      have hpar_b := hnb_bstar.1.parity G.color G.hbip
      have hpar_P := hP_walk.parity G.color G.hbip
      have hcol_tb : G.color (rc.tau.toFun b_star) = G.color b_star := hpres b_star
      rw [hcol_tb] at hpar_P
      rw [hlen_a] at hpar_a
      rw [hlen_b] at hpar_b
      cases hca : G.color s0 <;> cases ha_c : G.color a <;> cases hb_c : G.color b_star
      all_goals
        simp only [hca, ha_c, hb_c, Bool.false_eq_true, Bool.true_eq_false, true_iff, false_iff]
          at hpar_a hpar_b hpar_P
        omega
    -- Step 6: Split `P` at first fixed vertex `s1` and reversed suffix (mapped by `tau`) at `s2`
    have hnotL_tb : ¬ rc.inL (rc.tau.toFun b_star) := rc.disj_swap b_star hb_starL
    obtain ⟨s1, pref1, mid_suf, hs1, hne_p1, hwalk_p1, hint_p1, hwalk_mid, hlen_split1⟩ :=
      split_first_fix rc P hP_walk haL hnotL_tb
    have hwalk_rev : IsWalk G.H b_star ((revWalk s1 mid_suf).map rc.tau.toFun) s1 := by
      have h1 := (hwalk_mid.rev).map_aut rc.tau
      rw [rc.tau_invol b_star, hs1] at h1
      exact h1
    have hnotL_s1 : ¬ rc.inL s1 := fun h => rc.disj_fix s1 h hs1
    obtain ⟨s2, pref2, rem, hs2, hne_p2, hwalk_p2, hint_p2, hwalk_rem, hlen_split2⟩ :=
      split_first_fix rc _ hwalk_rev hb_starL hnotL_s1
    have hlen_sum : pref1.length + pref2.length + rem.length = P.length := by
      have hlen_rev : ((revWalk s1 mid_suf).map rc.tau.toFun).length = mid_suf.length := by
        rw [List.length_map, revWalk_length]
      omega
    obtain ⟨Q1, hQ1_nb, hQ1_le, hQ1_int⟩ := reduce_to_nb pref1 hwalk_p1 hint_p1
    obtain ⟨Q2, hQ2_nb, hQ2_le, hQ2_int⟩ := reduce_to_nb pref2 hwalk_p2 hint_p2
    -- Step 7: Apply `dist_to_S_lower_bound` to BOTH `(ws_a, Q1)` and `(ws_b, Q2)`!
    have hne_a : ws_a ≠ [] := by
      intro h; have := congrArg List.length h; rw [hlen_a] at this; simp only [List.length_nil] at this; omega
    have hlb1 := dist_to_S_lower_bound G rc hs0 hs1 hne_a hnb_a hall_a hQ1_nb hQ1_int
    have hlb2 := dist_to_S_lower_bound G rc hs0 hs2 hne_b hnb_bstar hall_bstar hQ2_nb hQ2_int
    have hQ1_ge : q ≤ Q1.length := by
      have aux_eq : ∀ {m : Nat}, m = p + 1 → q ≤ m := fun hm => by
        cases hq_cases with | inl h => rw [h, hm]; exact Nat.le_succ p | inr h => rw [h, hm]; exact Nat.le_refl _
      have aux_ineq : ∀ {m c : Nat}, d + 2 * c ≤ p + 1 + m → q ≤ m := by
        intro m c h
        have h1 : p + q + 1 + 2 * c ≤ p + 1 + m := by
          have : d = p + q + 1 := Nat.eq_add_of_sub_eq (Nat.le_trans (by decide : 1 ≤ 3) hd3) hpq.symm
          rw [← this]; exact h
        exact Nat.le_of_add_le_add_left (a := p + 1) (by
          calc (p + 1) + q = p + q + 1 := by rw [Nat.add_right_comm]
            _ ≤ p + q + 1 + 2 * c := Nat.le_add_right _ _
            _ ≤ p + 1 + m := h1)
      cases hlb1 with
      | inl h => exact aux_eq (hlen_a ▸ h.1)
      | inr h => obtain ⟨c1, _, hge1, _⟩ := h; exact aux_ineq (hlen_a ▸ hge1)
    have hQ2_ge : p ≤ Q2.length := by
      have aux_eq : ∀ {m : Nat}, m = q + 1 → p ≤ m := fun hm => by
        cases hq_cases with
        | inl h => rw [h] at hm; rw [hm]; exact Nat.le_succ p
        | inr h => rw [h] at hm; rw [hm]; exact Nat.le_trans (Nat.le_succ p) (Nat.le_succ _)
      have aux_ineq : ∀ {m c : Nat}, d + 2 * c ≤ q + 1 + m → p ≤ m := by
        intro m c h
        have h1 : p + q + 1 + 2 * c ≤ q + 1 + m := by
          have : d = p + q + 1 := Nat.eq_add_of_sub_eq (Nat.le_trans (by decide : 1 ≤ 3) hd3) hpq.symm
          rw [← this]; exact h
        exact Nat.le_of_add_le_add_left (a := q + 1) (by
          calc (q + 1) + p = p + q + 1 := by rw [Nat.add_comm, Nat.add_assoc]
            _ ≤ p + q + 1 + 2 * c := Nat.le_add_right _ _
            _ ≤ q + 1 + m := h1)
      cases hlb2 with
      | inl h => exact aux_eq (hlen_b ▸ h.1)
      | inr h => obtain ⟨c2, _, hge2, _⟩ := h; exact aux_ineq (hlen_b ▸ hge2)
    have hQ1_eq : Q1.length = q := by clear hlb1 hlb2; omega
    have hQ2_eq : Q2.length = p := by clear hlb1 hlb2; omega
    have hrem0 : rem.length = 0 := by clear hlb1 hlb2; omega
    have hs2_eq_s1 : s2 = s1 := by
      cases rem with
      | nil => exact hwalk_rem
      | cons _ _ => simp only [List.length_cons] at hrem0; exact False.elim (by omega)
    subst hs2_eq_s1
    -- For `Q2`: `Q2.length = p < q + 1 = ws_b.length` forces Case B with `c2 = 0`!
    have hQ2_div : Q2 ≠ [] ∧ ∀ y ys, Q2 = y :: ys → y ≠ penult xp tail_b := by
      cases hlb2 with
      | inl h => rw [hlen_b] at h; exact False.elim (by omega)
      | inr h =>
        obtain ⟨c2, _, hge2, hdiv2⟩ := h
        rw [hlen_b, hQ2_eq] at hge2
        have hc2_0 : c2 = 0 := by omega
        obtain ⟨hne2, hy2⟩ := hdiv2 hc2_0
        exact ⟨hne2, fun y ys heq => by rw [← hpen_bstar]; exact hy2 y ys heq⟩
    have hne_tail : tail_b ≠ [] := by
      intro h; rw [h] at htail_head; simp only [List.head?_nil] at htail_head; exact nomatch htail_head
    have hR2_nb : IsNBWalk G.H xp (tail_b ++ Q2) s2 := by
      apply IsNBWalk.append_of_ne htail_nb hQ2_nb
      intro _ _ y ys _ hy
      exact Ne.symm (hQ2_div.2 y ys hy)
    have hR2_len : (tail_b ++ Q2).length = q + 1 := by
      rw [List.length_append, htail_len, hQ2_eq]
      exact Nat.sub_add_cancel (by cases hq_cases with | inl h => rw [h]; exact Nat.le_succ p | inr h => rw [h]; exact Nat.le_trans (Nat.le_succ p) (Nat.le_succ _))
    have hR2_head : (tail_b ++ Q2).head? = some b := by
      rw [head?_append_ne_nil _ hne_tail, htail_head]
    -- Step 8: Split on `hlb1` (Subcase I: `s2 = s0`, vs Subcase II: `c1 = 0`)!
    cases hlb1 with
    | inl hA =>
      have hs2_s0 : s2 = s0 := hA.2
      have hQ2_to_s0 : IsNBWalk G.H b_star Q2 s0 := hs2_s0 ▸ hQ2_nb
      have hclosed_nb : IsNBWalk G.H s0 (ws_b ++ Q2) s0 := by
        apply IsNBWalk.append_of_ne hnb_bstar hQ2_to_s0
        intro _ _ y ys _ hy
        rw [hpen_bstar]
        exact Ne.symm (hQ2_div.2 y ys hy)
      have hclosed_ne : ws_b ++ Q2 ≠ [] := by
        intro h; have := congrArg List.length h; simp only [List.length_append, List.length_nil, hlen_b] at this; omega
      obtain ⟨u', cyc, hcyc, hcyc_le⟩ :=
        peel_closed_nb (ws_b ++ Q2).length s0 (ws_b ++ Q2) (Nat.le_refl _) hclosed_ne hclosed_nb
      have hge := G.hgirth hcyc
      simp only [List.length_append, hlen_b, hQ2_eq] at hcyc_le
      omega
    | inr hB =>
      obtain ⟨c1, _, hge1, hdiv1⟩ := hB
      rw [hlen_a, hQ1_eq] at hge1
      have hc1_0 : c1 = 0 := by omega
      obtain ⟨hne1, hy1⟩ := hdiv1 hc1_0
      have hR1_nb : IsNBWalk G.H xp (a :: Q1) s2 := by
        cases hQ1 : Q1 with
        | nil => exact False.elim (hne1 hQ1)
        | cons y ys =>
          have hy_ne : y ≠ xp := by rw [← hpen_a]; exact hy1 y ys hQ1
          rw [hQ1] at hQ1_nb
          exact ⟨⟨ha_adj, hQ1_nb.1⟩, ⟨Ne.symm hy_ne, hQ1_nb.2⟩⟩
      have hR1_len : (a :: Q1).length = q + 1 := by simp only [List.length_cons, hQ1_eq]
      have hR2_rev : IsNBWalk G.H s2 (revWalk xp (tail_b ++ Q2)) xp := hR2_nb.rev
      obtain ⟨k, cyc_nb, hk1, hk2, hsum_k, hcyc_nb, _, hhead_k, hfull_k, _⟩ :=
        nb_cancel_join (a :: Q1).length (a :: Q1) (revWalk xp (tail_b ++ Q2)) rfl hR1_nb hR2_rev
      by_cases hk_full : k = (a :: Q1).length
      · obtain ⟨suf, hsuf⟩ := hfull_k hk_full
        have hsuf_nil : suf = [] := by
          have hlen_eq := congrArg List.length hsuf
          simp only [List.length_append, revWalk_length, hR1_len, hR2_len] at hlen_eq
          cases suf with
          | nil => rfl
          | cons _ _ => simp only [List.length_cons] at hlen_eq; exact False.elim (by omega)
        rw [hsuf_nil, List.append_nil] at hsuf
        have hpen_R1 : penult s2 (revWalk xp (a :: Q1)) = a := penult_revWalk hR1_nb.1
        have hpen_R2 : penult s2 (revWalk xp (tail_b ++ Q2)) = b := by
          cases hR2_eq : tail_b ++ Q2 with
          | nil =>
            rw [hR2_eq] at hR2_head
            simp only [List.head?_nil] at hR2_head
            exact nomatch hR2_head
          | cons r0 rrest =>
            rw [hR2_eq] at hR2_head hR2_nb
            simp only [List.head?_cons, Option.some.injEq] at hR2_head
            subst hR2_head
            exact penult_revWalk hR2_nb.1
        rw [hsuf] at hpen_R2
        exact hab (hpen_R1.symm.trans hpen_R2)
      · have hklt : k < (a :: Q1).length := by omega
        have hne_cyc : cyc_nb ≠ [] := by
          intro hempty
          have hhd := hhead_k hklt
          rw [hempty] at hhd
          simp only [List.head?_nil, List.head?_cons] at hhd
          exact nomatch hhd
        obtain ⟨u', cyc, hcyc, hcyc_le⟩ :=
          peel_closed_nb cyc_nb.length xp cyc_nb (Nat.le_refl _) hne_cyc hcyc_nb
        have hge := G.hgirth hcyc
        rw [hR1_len, revWalk_length, hR2_len] at hsum_k
        omega

/-! ### Specialized Corollaries for Projective Planes, GQs, GHs, and GOs -/

/-- Corollary (d = 3): Every thick projective plane (`PG(2,q)` and all non-Desarguesian planes)
    admits ZERO Cauchy-Schwarz reflection cuts. -/
theorem projective_plane_gp_no_reflection_cut {V : Type} [DecidableEq V]
    (G : ThickGeneralizedPolygon V 3) (rc : ReflectionCut G.H) : False :=
  gp_no_reflection_cut G rc

/-- Corollary (d = 4): Every thick generalized quadrangle `GQ(s,t)` (`s, t ≥ 2`)
    admits ZERO Cauchy-Schwarz reflection cuts. -/
theorem gq_gp_no_reflection_cut {V : Type} [DecidableEq V]
    (G : ThickGeneralizedPolygon V 4) (rc : ReflectionCut G.H) : False :=
  gp_no_reflection_cut G rc

/-- Corollary (d = 6): Every thick generalized hexagon `GH(s,t)` (`s, t ≥ 2`,
    including split Cayley hexagons `H(q)` and twisted triality hexagons `T(q, q^3)`)
    admits ZERO Cauchy-Schwarz reflection cuts. -/
theorem gh_no_reflection_cut {V : Type} [DecidableEq V]
    (G : ThickGeneralizedPolygon V 6) (rc : ReflectionCut G.H) : False :=
  gp_no_reflection_cut G rc

/-- Corollary (d = 8): Every thick generalized octagon `GO(s,t)` (`s, t ≥ 2`,
    including all Ree-Tits octagons) admits ZERO Cauchy-Schwarz reflection cuts. -/
theorem go_no_reflection_cut {V : Type} [DecidableEq V]
    (G : ThickGeneralizedPolygon V 8) (rc : ReflectionCut G.H) : False :=
  gp_no_reflection_cut G rc

end Paper48
