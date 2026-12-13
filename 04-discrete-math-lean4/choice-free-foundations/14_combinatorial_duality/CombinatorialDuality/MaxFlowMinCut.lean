-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  CombinatorialDuality.MaxFlowMinCut
  Choice-free universal proof of the Integer Ford-Fulkerson Max-Flow Min-Cut
  Theorem (including the Integrality Theorem) for all finite directed networks
  with `Nat` edge capacities.
-/

import CombinatorialDuality.FinSet

namespace CombinatorialDuality

/-- Total outgoing flow from vertex `u`. -/
def outFlow {n : Nat} (f : Fin n → Fin n → Nat) (u : Fin n) : Nat :=
  finSum n (fun v => f u v)

/-- Total incoming flow into vertex `v`. -/
def inFlow {n : Nat} (f : Fin n → Fin n → Nat) (v : Fin n) : Nat :=
  finSum n (fun u => f u v)

/-- A feasible integer (`Nat`-valued) `s`-`t` flow in a capacitated network `(Fin n, cap)`. -/
structure Flow (n : Nat) (s t : Fin n) (cap : Fin n → Fin n → Nat) where
  f : Fin n → Fin n → Nat
  cap_bound : ∀ u v, f u v ≤ cap u v
  conservation : ∀ v, v ≠ s → v ≠ t → inFlow f v = outFlow f v

/-- The zero flow. -/
def Flow.zero (n : Nat) (s t : Fin n) (cap : Fin n → Fin n → Nat) : Flow n s t cap where
  f := fun _ _ => 0
  cap_bound := fun _ _ => Nat.zero_le _
  conservation := fun _ _ _ => by simp [inFlow, outFlow, finSum_zero]

/-- Net value of a flow leaving the source `s`. -/
def Flow.val {n : Nat} {s t : Fin n} {cap : Fin n → Fin n → Nat}
    (F : Flow n s t cap) : Int :=
  (outFlow F.f s : Int) - (inFlow F.f s : Int)

/-- An `s`-`t` cut partitioning `Fin n` into `inS` (containing `s`) and its complement (containing `t`). -/
structure STCut (n : Nat) (s t : Fin n) where
  inS : Fin n → Bool
  has_s : inS s = true
  no_t : inS t = false

/-- Forward sum across cut `S`: `∑_{u ∈ S, v ∉ S} g u v`. -/
def cutFwdSum {n : Nat} (g : Fin n → Fin n → Nat) (S : Fin n → Bool) : Nat :=
  finSum n (fun u => if S u then finSum n (fun v => if !S v then g u v else 0) else 0)

/-- Backward sum across cut `S`: `∑_{u ∉ S, v ∈ S} g u v`. -/
def cutBackSum {n : Nat} (g : Fin n → Fin n → Nat) (S : Fin n → Bool) : Nat :=
  finSum n (fun u => if !S u then finSum n (fun v => if S v then g u v else 0) else 0)

/-- Capacity of an `s`-`t` cut `K`. -/
def STCut.cap {n : Nat} {s t : Fin n} (K : STCut n s t)
    (cap : Fin n → Fin n → Nat) : Nat :=
  cutFwdSum cap K.inS

/-- Exact pure-`Nat` Flow-Cut Balance Identity:
    `out(s) + backFlow(S) = in(s) + fwdFlow(S)` for every flow `F` and `s`-`t` cut `K`. -/
theorem flow_cut_identity {n : Nat} {s t : Fin n} {cap : Fin n → Fin n → Nat}
    (F : Flow n s t cap) (K : STCut n s t) :
    outFlow F.f s + cutBackSum F.f K.inS = inFlow F.f s + cutFwdSum F.f K.inS := by
  let S := K.inS
  let internal : Nat :=
    finSum n (fun u => if S u then finSum n (fun v => if S v then F.f u v else 0) else 0)
  have hOutSum : finSum n (fun u => if S u then outFlow F.f u else 0) =
      internal + cutFwdSum F.f S := by
    unfold internal cutFwdSum outFlow
    rw [← finSum_add]
    apply finSum_congr
    intro u
    cases hSu : S u
    · simp
    · simp only [↓reduceIte]
      exact finSum_split S (fun v => F.f u v)
  have hInSum : finSum n (fun v => if S v then inFlow F.f v else 0) =
      internal + cutBackSum F.f S := by
    have h1 : finSum n (fun v => if S v then inFlow F.f v else 0) =
        finSum n (fun v => if S v then finSum n (fun u => if S u then F.f u v else 0) else 0) +
        finSum n (fun v => if S v then finSum n (fun u => if !S u then F.f u v else 0) else 0) := by
      unfold inFlow
      rw [← finSum_add]
      apply finSum_congr
      intro v
      cases hSv : S v
      · simp
      · simp only [↓reduceIte]
        exact finSum_split S (fun u => F.f u v)
    have hSwap1 : finSum n (fun v => if S v then finSum n (fun u => if S u then F.f u v else 0) else 0) =
        internal := by
      unfold internal
      have hL : finSum n (fun v => if S v then finSum n (fun u => if S u then F.f u v else 0) else 0) =
          finSum n (fun v => finSum n (fun u => if S u && S v then F.f u v else 0)) := by
        apply finSum_congr; intro v
        cases hSv : S v
        · simp [finSum_zero]
        · simp
      have hR : finSum n (fun u => if S u then finSum n (fun v => if S v then F.f u v else 0) else 0) =
          finSum n (fun u => finSum n (fun v => if S u && S v then F.f u v else 0)) := by
        apply finSum_congr; intro u
        cases hSu : S u
        · simp [finSum_zero]
        · simp
      rw [hL, hR, finSum_swap]
    have hSwap2 : finSum n (fun v => if S v then finSum n (fun u => if !S u then F.f u v else 0) else 0) =
        cutBackSum F.f S := by
      unfold cutBackSum
      have hL : finSum n (fun v => if S v then finSum n (fun u => if !S u then F.f u v else 0) else 0) =
          finSum n (fun v => finSum n (fun u => if !S u && S v then F.f u v else 0)) := by
        apply finSum_congr; intro v
        cases hSv : S v
        · simp [finSum_zero]
        · simp
      have hR : finSum n (fun u => if !S u then finSum n (fun v => if S v then F.f u v else 0) else 0) =
          finSum n (fun u => finSum n (fun v => if !S u && S v then F.f u v else 0)) := by
        apply finSum_congr; intro u
        cases hSu : S u
        · simp
        · simp [finSum_zero]
      rw [hL, hR, finSum_swap]
    rw [h1, hSwap1, hSwap2]
  have hOutSplit := finSum_update_eq (fun u => if S u then outFlow F.f u else 0) s 0
  have hInSplit := finSum_update_eq (fun v => if S v then inFlow F.f v else 0) s 0
  simp only [S, K.has_s, ↓reduceIte, Nat.add_zero] at hOutSplit hInSplit
  have hRestEq : finSum n (fun u => if u = s then 0 else if K.inS u then outFlow F.f u else 0) =
      finSum n (fun v => if v = s then 0 else if K.inS v then inFlow F.f v else 0) := by
    apply finSum_congr
    intro x
    by_cases hxs : x = s
    · simp [hxs]
    · simp only [hxs, ↓reduceIte]
      cases hSx : K.inS x with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hxt : x ≠ t := by
          intro heq; subst heq
          rw [K.no_t] at hSx; contradiction
        exact (F.conservation x hxs hxt).symm
  dsimp only [S] at hOutSum hInSum
  omega

/-- Weak duality: the value of every feasible flow is at most the capacity of every `s`-`t` cut. -/
theorem max_flow_min_cut_weak_duality {n : Nat} {s t : Fin n} {cap : Fin n → Fin n → Nat}
    (F : Flow n s t cap) (K : STCut n s t) :
    F.val ≤ (K.cap cap : Int) := by
  have hid := flow_cut_identity F K
  have hle : cutFwdSum F.f K.inS ≤ K.cap cap := by
    unfold STCut.cap cutFwdSum
    apply finSum_mono
    intro u
    cases K.inS u
    · simp
    · simp only [↓reduceIte]
      apply finSum_mono
      intro v
      cases K.inS v
      · simp [F.cap_bound u v]
      · simp
  unfold Flow.val
  omega

/-! ### Residual Graph & Layered BFS -/

/-- Residual adjacency predicate: either forward slack `f u v < cap u v` or backward flow `0 < f v u`. -/
def resAdj {n : Nat} (cap f : Fin n → Fin n → Nat) (u v : Fin n) : Bool :=
  decide (f u v < cap u v) || decide (0 < f v u)

structure FlowBFS (n : Nat) where
  dist : Fin n → Option Nat
  par  : Fin n → Option (Fin n)

def flowBFSInit {n : Nat} (s : Fin n) : FlowBFS n where
  dist := fun v => if v = s then some 0 else none
  par  := fun _ => none

def flowBFSStep {n : Nat} (res : Fin n → Fin n → Bool) (k : Nat) (st : FlowBFS n) : FlowBFS n :=
  let next : Fin n → Option Nat × Option (Fin n) := fun v =>
    match st.dist v with
    | some d => (some d, st.par v)
    | none =>
      match finExists n (fun u => decide (st.dist u = some k) && res u v) with
      | some u => (some (k + 1), some u)
      | none => (none, none)
  { dist := fun v => (next v).1, par := fun v => (next v).2 }

def flowBFSRun {n : Nat} (res : Fin n → Fin n → Bool) (s : Fin n) : Nat → FlowBFS n
  | 0 => flowBFSInit s
  | k + 1 => flowBFSStep res k (flowBFSRun res s k)

structure FlowBFSInv {n : Nat} (res : Fin n → Fin n → Bool) (s : Fin n)
    (K : Nat) (st : FlowBFS n) : Prop where
  dist_le : ∀ v d, st.dist v = some d → d ≤ K
  dist_zero_iff : ∀ v, st.dist v = some 0 ↔ v = s
  dist_succ : ∀ v d, st.dist v = some (d + 1) →
    ∃ u, st.par v = some u ∧ st.dist u = some d ∧ res u v = true
  edge_closed : ∀ u v d, st.dist u = some d → d < K → res u v = true →
    (st.dist v).isSome = true

theorem flowBFSRun_inv {n : Nat} (res : Fin n → Fin n → Bool) (s : Fin n) :
    ∀ K, FlowBFSInv res s K (flowBFSRun res s K)
  | 0 => {
      dist_le := fun v d h => by
        simp only [flowBFSRun, flowBFSInit] at h
        by_cases hv : v = s
        · simp only [hv, ↓reduceIte] at h
          have hd0 : 0 = d := Option.some.inj h
          omega
        · simp only [hv, ↓reduceIte] at h
          contradiction
      dist_zero_iff := fun v => by
        simp only [flowBFSRun, flowBFSInit]
        by_cases hv : v = s
        · simp only [hv, ↓reduceIte]
        · simp only [hv, ↓reduceIte, reduceCtorEq]
      dist_succ := fun v d h => by
        simp only [flowBFSRun, flowBFSInit] at h
        by_cases hv : v = s
        · simp only [hv, ↓reduceIte] at h
          have hd0 : 0 = d + 1 := Option.some.inj h
          omega
        · simp only [hv, ↓reduceIte] at h
          contradiction
      edge_closed := fun _ _ _ _ hlt _ => nomatch hlt
    }
  | K + 1 => by
    have ih := flowBFSRun_inv res s K
    let st := flowBFSRun res s K
    let next : Fin n → Option Nat × Option (Fin n) := fun v =>
      match st.dist v with
      | some d => (some d, st.par v)
      | none =>
        match finExists n (fun u => decide (st.dist u = some K) && res u v) with
        | some u => (some (K + 1), some u)
        | none => (none, none)
    have hstep_D : ∀ v, (flowBFSRun res s (K + 1)).dist v = (next v).1 := fun _ => rfl
    have hstep_P : ∀ v, (flowBFSRun res s (K + 1)).par v = (next v).2 := fun _ => rfl
    have hmono : ∀ v d, st.dist v = some d →
        (flowBFSRun res s (K + 1)).dist v = some d ∧ (flowBFSRun res s (K + 1)).par v = st.par v := by
      intro v d h
      exact ⟨by simp only [hstep_D, next, h], by simp only [hstep_P, next, h]⟩
    have hcases : ∀ v d, (flowBFSRun res s (K + 1)).dist v = some d →
        (st.dist v = some d ∧ (flowBFSRun res s (K + 1)).par v = st.par v) ∨
        (st.dist v = none ∧ d = K + 1 ∧
          ∃ u, (flowBFSRun res s (K + 1)).par v = some u ∧ st.dist u = some K ∧ res u v = true) := by
      intro v d h
      rw [hstep_D] at h
      dsimp only [next] at h
      cases hD : st.dist v with
      | some d0 =>
        rw [hD] at h
        have hd : d0 = d := Option.some.inj h
        subst hd
        left
        exact ⟨rfl, by simp only [hstep_P, next, hD]⟩
      | none =>
        rw [hD] at h
        cases hfe : finExists n (fun u => decide (st.dist u = some K) && res u v) with
        | none => simp only [hfe] at h; contradiction
        | some u =>
          simp only [hfe] at h
          have hdK : K + 1 = d := Option.some.inj h
          have hp := finExists_some hfe
          have h1 : st.dist u = some K := of_decide_eq_true ((Bool.and_eq_true _ _).mp hp).1
          have h2 : res u v = true := ((Bool.and_eq_true _ _).mp hp).2
          right
          exact ⟨rfl, hdK.symm, u, by simp only [hstep_P, next, hD, hfe], h1, h2⟩
    refine {
      dist_le := fun v d h => by
        rcases hcases v d h with ⟨h0, _⟩ | ⟨_, hEq, _⟩
        · exact Nat.le_trans (ih.dist_le v d h0) (Nat.le_succ K)
        · omega
      dist_zero_iff := fun v => by
        constructor
        · intro h
          rcases hcases v 0 h with ⟨h0, _⟩ | ⟨_, hne, _⟩
          · exact (ih.dist_zero_iff v).mp h0
          · omega
        · intro hvs
          exact (hmono v 0 ((ih.dist_zero_iff v).mpr hvs)).1
      dist_succ := fun v d h => by
        rcases hcases v (d + 1) h with ⟨h0, hP⟩ | ⟨_, hEq, u, hP, huK, hres⟩
        · rcases ih.dist_succ v d h0 with ⟨u, hPu, hu, hres⟩
          exact ⟨u, hP.trans hPu, (hmono u d hu).1, hres⟩
        · have hd : d = K := by omega
          subst d
          exact ⟨u, hP, (hmono u K huK).1, hres⟩
      edge_closed := fun u v d hu hlt hres => by
        have hu_old : st.dist u = some d := by
          rcases hcases u d hu with ⟨h0, _⟩ | ⟨_, hEq, _⟩
          · exact h0
          · omega
        by_cases hltK : d < K
        · have hv_old := ih.edge_closed u v d hu_old hltK hres
          cases hDv : st.dist v with
          | none => rw [hDv] at hv_old; simp at hv_old
          | some dv =>
            rw [(hmono v dv hDv).1]
            rfl
        · have hdK : d = K := by omega
          subst d
          rw [hstep_D]
          dsimp only [next]
          cases hDv : st.dist v with
          | some _ => rfl
          | none =>
            cases hfe : finExists n (fun x => decide (st.dist x = some K) && res x v) with
            | some _ => rfl
            | none =>
              have h0 := finExists_none hfe u
              rw [hu_old, hres] at h0
              simp only [decide_true, Bool.and_self] at h0
              contradiction
    }

/-- Pigeonhole bound: no vertex in `Fin n` can be at shortest residual distance `n`. -/
theorem flowBFSRun_dist_lt_n {n : Nat} (res : Fin n → Fin n → Bool) (s : Fin n)
    (v : Fin n) (d : Nat) (h : (flowBFSRun res s n).dist v = some d) : d < n := by
  have inv := flowBFSRun_inv res s n
  have hle : d ≤ n := inv.dist_le v d h
  by_cases hlt : d < n
  · exact hlt
  · exfalso
    have hdn : d = n := by omega
    subst d
    let st := flowBFSRun res s n
    have stepBack : ∀ (k : Nat) (x : Fin n), st.dist x = some (k + 1) →
        { u : Fin n // st.dist u = some k } := by
      intro k x hx
      cases hp : st.par x with
      | none =>
        exfalso
        rcases inv.dist_succ x k hx with ⟨u, hpu, _, _⟩
        rw [hp] at hpu; contradiction
      | some u =>
        have hu : st.dist u = some k := by
          rcases inv.dist_succ x k hx with ⟨u', hpu', hu', _⟩
          rw [hp] at hpu'
          have := Option.some.inj hpu'
          subst this
          exact hu'
        exact ⟨u, hu⟩
    let rec walk : (r : Nat) → r ≤ n → { x : Fin n // st.dist x = some (n - r) }
      | 0, _ => ⟨v, by simpa using h⟩
      | r + 1, hr =>
        let prev := walk r (Nat.le_of_succ_le hr)
        have hEq : n - r = (n - (r + 1)) + 1 := by omega
        stepBack (n - (r + 1)) prev.1 (by rw [← hEq]; exact prev.2)
    let g : Fin (n + 1) → Fin n := fun r => (walk r.val (Nat.le_of_lt_succ r.isLt)).1
    have hg : ∀ r : Fin (n + 1), st.dist (g r) = some (n - r.val) := fun r =>
      (walk r.val (Nat.le_of_lt_succ r.isLt)).2
    apply no_inj_succ g
    intro r₁ r₂ heq
    have h1 := hg r₁
    have h2 := hg r₂
    rw [heq] at h1
    rw [h1] at h2
    have hsub := Option.some.inj h2
    exact Fin.ext (by omega)

/-! ### Single-Edge Unit Flow Updates -/

def incEdge {n : Nat} (g : Fin n → Fin n → Nat) (u v : Fin n) : Fin n → Fin n → Nat :=
  fun x y => if x = u ∧ y = v then g x y + 1 else g x y

def decEdge {n : Nat} (g : Fin n → Fin n → Nat) (u v : Fin n) : Fin n → Fin n → Nat :=
  fun x y => if x = u ∧ y = v then g x y - 1 else g x y

theorem outFlow_incEdge {n : Nat} (g : Fin n → Fin n → Nat) (u v x : Fin n) :
    outFlow (incEdge g u v) x = if x = u then outFlow g x + 1 else outFlow g x := by
  unfold outFlow incEdge
  by_cases hxu : x = u
  · subst hxu
    have hu := finSum_update_eq (fun y => g x y) v (g x v + 1)
    have hconv : finSum n (fun y => if x = x ∧ y = v then g x y + 1 else g x y) =
        finSum n (fun y => if y = v then g x v + 1 else g x y) := by
      apply finSum_congr; intro y
      by_cases hyv : y = v <;> simp [hyv]
    rw [hconv]
    simp only [↓reduceIte]
    omega
  · simp only [hxu, ↓reduceIte]
    apply finSum_congr; intro y
    simp

theorem inFlow_incEdge {n : Nat} (g : Fin n → Fin n → Nat) (u v y : Fin n) :
    inFlow (incEdge g u v) y = if y = v then inFlow g y + 1 else inFlow g y := by
  unfold inFlow incEdge
  by_cases hyv : y = v
  · subst hyv
    have hu := finSum_update_eq (fun x => g x y) u (g u y + 1)
    have hconv : finSum n (fun x => if x = u ∧ y = y then g x y + 1 else g x y) =
        finSum n (fun x => if x = u then g u y + 1 else g x y) := by
      apply finSum_congr; intro x
      by_cases hxu : x = u <;> simp [hxu]
    rw [hconv]
    simp only [↓reduceIte]
    omega
  · simp only [hyv, ↓reduceIte]
    apply finSum_congr; intro x
    simp

theorem outFlow_decEdge {n : Nat} (g : Fin n → Fin n → Nat) (u v x : Fin n)
    (hpos : 0 < g u v) :
    outFlow (decEdge g u v) x + (if x = u then 1 else 0) = outFlow g x := by
  unfold outFlow decEdge
  by_cases hxu : x = u
  · subst hxu
    have hu := finSum_update_eq (fun y => g x y) v (g x v - 1)
    have hconv : finSum n (fun y => if x = x ∧ y = v then g x y - 1 else g x y) =
        finSum n (fun y => if y = v then g x v - 1 else g x y) := by
      apply finSum_congr; intro y
      by_cases hyv : y = v <;> simp [hyv]
    rw [hconv]
    simp only [↓reduceIte]
    omega
  · simp only [hxu, ↓reduceIte, Nat.add_zero]
    apply finSum_congr; intro y
    simp

theorem inFlow_decEdge {n : Nat} (g : Fin n → Fin n → Nat) (u v y : Fin n)
    (hpos : 0 < g u v) :
    inFlow (decEdge g u v) y + (if y = v then 1 else 0) = inFlow g y := by
  unfold inFlow decEdge
  by_cases hyv : y = v
  · subst hyv
    have hu := finSum_update_eq (fun x => g x y) u (g u y - 1)
    have hconv : finSum n (fun x => if x = u ∧ y = y then g x y - 1 else g x y) =
        finSum n (fun x => if x = u then g u y - 1 else g x y) := by
      apply finSum_congr; intro x
      by_cases hxu : x = u <;> simp [hxu]
    rw [hconv]
    simp only [↓reduceIte]
    omega
  · simp only [hyv, ↓reduceIte, Nat.add_zero]
    apply finSum_congr; intro x
    simp

/-! ### Constructive Unit-Flow Backward Augmentation Along Layered Residual BFS -/

theorem augmentFlow_induction {n : Nat} {s t : Fin n} {cap : Fin n → Fin n → Nat}
    (F : Flow n s t cap) (hs0 : ∀ u, F.f u s = 0)
    (D : Nat) (hD : (flowBFSRun (resAdj cap F.f) s n).dist t = some D) :
    ∀ (d : Nat) (w : Fin n) (g : Fin n → Fin n → Nat),
      (flowBFSRun (resAdj cap F.f) s n).dist w = some d →
      d ≤ D →
      (∀ x y, g x y ≤ cap x y) →
      (∀ x, g x s = 0) →
      outFlow g s = (if d = 0 then outFlow F.f s + 1 else outFlow F.f s) →
      (∀ x y dx, (flowBFSRun (resAdj cap F.f) s n).dist x = some dx → dx < d →
        g x y = F.f x y ∧ g y x = F.f y x) →
      (∀ x, x ≠ s → x ≠ t →
        if x = w then outFlow g x = inFlow g x + 1 else inFlow g x = outFlow g x) →
      ∃ F' : Flow n s t cap, (∀ u, F'.f u s = 0) ∧ outFlow F'.f s = outFlow F.f s + 1 := by
  let st := flowBFSRun (resAdj cap F.f) s n
  have inv := flowBFSRun_inv (resAdj cap F.f) s n
  intro d
  induction d with
  | zero =>
    intro w g hwd _ hcap hins hout _ hcons
    have hws : w = s := (inv.dist_zero_iff w).mp hwd
    have hFlowCons : ∀ x, x ≠ s → x ≠ t → inFlow g x = outFlow g x := by
      intro x hxs hxt
      have hx := hcons x hxs hxt
      have hxw : x ≠ w := by rw [hws]; exact hxs
      simp only [hxw, ↓reduceIte] at hx
      exact hx
    refine ⟨⟨g, hcap, hFlowCons⟩, hins, ?_⟩
    simpa using hout
  | succ d ih =>
    intro w g hwd hdD hcap hins hout hunt hcons
    rcases inv.dist_succ w d hwd with ⟨u, _, hdu, hres⟩
    have hguw : g u w = F.f u w ∧ g w u = F.f w u := hunt u w d hdu (Nat.lt_succ_self d)
    have huw_ne : u ≠ w := by
      intro heq; subst heq
      rw [hdu] at hwd
      have := Option.some.inj hwd
      omega
    have hws_ne : w ≠ s := by
      intro heq; subst heq
      have h0 := (inv.dist_zero_iff w).mpr rfl
      rw [h0] at hwd
      have := Option.some.inj hwd
      omega
    have hut_ne : u ≠ t := by
      intro heq; subst heq
      rw [hD] at hdu
      have := Option.some.inj hdu
      omega
    have hus_iff : u = s ↔ d = 0 := by
      constructor
      · intro heq; subst heq
        have h0 := (inv.dist_zero_iff u).mpr rfl
        rw [h0] at hdu
        exact (Option.some.inj hdu).symm
      · intro hd0; subst hd0
        exact (inv.dist_zero_iff u).mp hdu
    -- Case split: push forward along `(u, w)` if slack exists, else cancel backward along `(w, u)`.
    by_cases hfwd : g u w < cap u w
    · let g' := incEdge g u w
      apply ih u g' hdu (Nat.le_of_succ_le hdD)
      · intro x y
        dsimp only [g', incEdge]
        by_cases hxy : x = u ∧ y = w
        · rcases hxy with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          omega
        · simp only [hxy, ↓reduceIte]
          exact hcap x y
      · intro x
        dsimp only [g', incEdge]
        have hne : ¬ (x = u ∧ s = w) := fun ⟨_, h⟩ => hws_ne h.symm
        simp only [hne, ↓reduceIte]
        exact hins x
      · rw [outFlow_incEdge]
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hout
        by_cases hd0 : d = 0
        · have hus : u = s := hus_iff.mpr hd0
          simp [hd0, hus, hout]
        · have hus : s ≠ u := fun h => hd0 (hus_iff.mp h.symm)
          simp [hd0, hus, hout]
      · intro x y dx hdx hlt
        have hxu : x ≠ u := by
          intro heq; subst heq; rw [hdu] at hdx
          have := Option.some.inj hdx; omega
        have hxw : x ≠ w := by
          intro heq; subst heq; rw [hwd] at hdx
          have := Option.some.inj hdx; omega
        have hprev := hunt x y dx hdx (Nat.lt_trans hlt (Nat.lt_succ_self d))
        dsimp only [g', incEdge]
        have h1 : ¬ (x = u ∧ y = w) := fun ⟨h, _⟩ => hxu h
        have h2 : ¬ (y = u ∧ x = w) := fun ⟨_, h⟩ => hxw h
        simp [h1, h2, hprev]
      · intro x hxs hxt
        rw [outFlow_incEdge, inFlow_incEdge]
        have hx := hcons x hxs hxt
        by_cases hxu : x = u
        · subst hxu
          simp only [huw_ne, ↓reduceIte] at hx ⊢
          omega
        · by_cases hxw : x = w
          · subst hxw
            simp only [hxu, ↓reduceIte] at hx ⊢
            omega
          · simp only [hxu, hxw, ↓reduceIte] at hx ⊢
            exact hx
    · have hback : 0 < g w u := by
        unfold resAdj at hres
        rcases (Bool.or_eq_true _ _).mp hres with h1 | h2
        · exfalso
          have hlt : F.f u w < cap u w := of_decide_eq_true h1
          rw [← hguw.1] at hlt
          exact hfwd hlt
        · rw [hguw.2]
          exact of_decide_eq_true h2
      have hd_ne0 : d ≠ 0 := by
        intro hd0
        have hus : u = s := hus_iff.mpr hd0
        rw [hus, hins w] at hback
        omega
      let g' := decEdge g w u
      apply ih u g' hdu (Nat.le_of_succ_le hdD)
      · intro x y
        dsimp only [g', decEdge]
        by_cases hxy : x = w ∧ y = u
        · rcases hxy with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          exact Nat.le_trans (Nat.sub_le _ _) (hcap x y)
        · simp only [hxy, ↓reduceIte]
          exact hcap x y
      · intro x
        dsimp only [g', decEdge]
        have hne : ¬ (x = w ∧ s = u) := fun ⟨_, h⟩ => hd_ne0 (hus_iff.mp h.symm)
        simp only [hne, ↓reduceIte]
        exact hins x
      · have hdec := outFlow_decEdge g w u s hback
        have hsw : s ≠ w := hws_ne.symm
        simp only [hsw, ↓reduceIte, Nat.add_zero] at hdec
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hout
        dsimp only [g']
        simp [hd_ne0, hdec, hout]
      · intro x y dx hdx hlt
        have hxu : x ≠ u := by
          intro heq; subst heq; rw [hdu] at hdx
          have := Option.some.inj hdx; omega
        have hxw : x ≠ w := by
          intro heq; subst heq; rw [hwd] at hdx
          have := Option.some.inj hdx; omega
        have hprev := hunt x y dx hdx (Nat.lt_trans hlt (Nat.lt_succ_self d))
        dsimp only [g', decEdge]
        have h1 : ¬ (x = w ∧ y = u) := fun ⟨h, _⟩ => hxw h
        have h2 : ¬ (y = w ∧ x = u) := fun ⟨_, h⟩ => hxu h
        simp [h1, h2, hprev]
      · intro x hxs hxt
        have houtD := outFlow_decEdge g w u x hback
        have hinD := inFlow_decEdge g w u x hback
        have hx := hcons x hxs hxt
        dsimp only [g']
        by_cases hxu : x = u
        · subst hxu
          have hne : x ≠ w := huw_ne
          simp only [hne, ↓reduceIte, Nat.add_zero] at hx houtD hinD ⊢
          omega
        · by_cases hxw : x = w
          · subst hxw
            simp only [hxu, ↓reduceIte, Nat.add_zero] at hx houtD hinD ⊢
            omega
          · simp only [hxu, hxw, ↓reduceIte, Nat.add_zero] at hx houtD hinD ⊢
            omega

/-- Single Ford-Fulkerson step: either strictly increase `outFlow F.f s` by 1,
    or certify an `s`-`t` cut `K` with exact equality `outFlow F.f s = K.cap cap`. -/
theorem ford_fulkerson_step {n : Nat} {s t : Fin n} {cap : Fin n → Fin n → Nat}
    (hst : s ≠ t) (F : Flow n s t cap) (hs0 : ∀ u, F.f u s = 0) :
    (∃ F' : Flow n s t cap, (∀ u, F'.f u s = 0) ∧ outFlow F'.f s = outFlow F.f s + 1) ∨
    (∃ K : STCut n s t, outFlow F.f s = K.cap cap) := by
  let st := flowBFSRun (resAdj cap F.f) s n
  have inv := flowBFSRun_inv (resAdj cap F.f) s n
  cases ht : st.dist t with
  | some D =>
    left
    have hD_ne0 : D ≠ 0 := by
      intro h0; subst h0
      exact hst ((inv.dist_zero_iff t).mp ht).symm
    apply augmentFlow_induction F hs0 D ht D t F.f ht (Nat.le_refl D) F.cap_bound hs0
    · simp [hD_ne0]
    · intro _ _ _ _ _; exact ⟨rfl, rfl⟩
    · intro x hxs hxt
      simp only [hxt, ↓reduceIte]
      exact F.conservation x hxs hxt
  | none =>
    right
    let K : STCut n s t := {
      inS := fun v => (st.dist v).isSome
      has_s := by
        have h0 := (inv.dist_zero_iff s).mpr rfl
        rw [h0]; rfl
      no_t := by rw [ht]; rfl
    }
    have hFwdSat : cutFwdSum F.f K.inS = K.cap cap := by
      unfold STCut.cap cutFwdSum
      apply finSum_congr; intro u
      cases hSu : K.inS u with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        apply finSum_congr; intro v
        cases hSv : K.inS v with
        | true => simp
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          have hResFalse : resAdj cap F.f u v = false := by
            cases hDu : st.dist u with
            | none => simp [K, hDu] at hSu
            | some du =>
              cases hres : resAdj cap F.f u v with
              | false => rfl
              | true =>
                exfalso
                have hlt : du < n := flowBFSRun_dist_lt_n (resAdj cap F.f) s u du hDu
                have hvSome : (st.dist v).isSome = true := inv.edge_closed u v du hDu hlt hres
                dsimp only [K] at hSv
                rw [hvSome] at hSv; contradiction
          unfold resAdj at hResFalse
          have hnotlt : ¬ (F.f u v < cap u v) := by
            intro hlt
            have : (decide (F.f u v < cap u v) || decide (0 < F.f v u)) = true := by simp [hlt]
            rw [hResFalse] at this; contradiction
          have hle := F.cap_bound u v
          omega
    have hBackZero : cutBackSum F.f K.inS = 0 := by
      unfold cutBackSum
      apply finSum_eq_zero_iff.mpr
      intro u
      cases hSu : K.inS u with
      | true => simp
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        apply finSum_eq_zero_iff.mpr
        intro v
        cases hSv : K.inS v with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          have hResFalse : resAdj cap F.f v u = false := by
            cases hDv : st.dist v with
            | none => simp [K, hDv] at hSv
            | some dv =>
              cases hres : resAdj cap F.f v u with
              | false => rfl
              | true =>
                exfalso
                have hlt : dv < n := flowBFSRun_dist_lt_n (resAdj cap F.f) s v dv hDv
                have huSome : (st.dist u).isSome = true := inv.edge_closed v u dv hDv hlt hres
                dsimp only [K] at hSu
                rw [huSome] at hSu; contradiction
          unfold resAdj at hResFalse
          by_cases hpos : 0 < F.f u v
          · exfalso
            have : (decide (F.f v u < cap v u) || decide (0 < F.f u v)) = true := by simp [hpos]
            rw [hResFalse] at this; contradiction
          · omega
    have hInZero : inFlow F.f s = 0 := finSum_eq_zero_iff.mpr hs0
    have hid := flow_cut_identity F K
    rw [hFwdSat, hBackZero, hInZero] at hid
    exact ⟨K, by omega⟩

/-- Fuel-bounded Ford-Fulkerson induction terminating at exact max-flow = min-cut. -/
theorem ford_fulkerson_loop {n : Nat} {s t : Fin n} {cap : Fin n → Fin n → Nat}
    (hst : s ≠ t) (fuel : Nat) :
    ∀ (F : Flow n s t cap),
      (∀ u, F.f u s = 0) →
      outFlow cap s - outFlow F.f s ≤ fuel →
      ∃ (Fopt : Flow n s t cap) (K : STCut n s t),
        (∀ u, Fopt.f u s = 0) ∧ outFlow Fopt.f s = K.cap cap := by
  induction fuel with
  | zero =>
    intro F hs0 hfuel
    rcases ford_fulkerson_step hst F hs0 with ⟨F', _, hInc⟩ | ⟨K, hEq⟩
    · exfalso
      have hBound : outFlow F'.f s ≤ outFlow cap s :=
        finSum_mono (fun v => F'.cap_bound s v)
      omega
    · exact ⟨F, K, hs0, hEq⟩
  | succ fuel ih =>
    intro F hs0 hfuel
    rcases ford_fulkerson_step hst F hs0 with ⟨F', hs0', hInc⟩ | ⟨K, hEq⟩
    · have hBound : outFlow F'.f s ≤ outFlow cap s :=
        finSum_mono (fun v => F'.cap_bound s v)
      exact ih F' hs0' (by omega)
    · exact ⟨F, K, hs0, hEq⟩

/-- **THEOREM 5 — Universal Integer Ford-Fulkerson Max-Flow Min-Cut Theorem (all finite networks).**
    For every finite directed network `(Fin n, s, t, cap)` with `s ≠ t` and `Nat` capacities,
    there exist an integer (`Nat`-valued) flow `F` and an `s`-`t` cut `K` such that:
    - `F.val = (K.cap cap : Int)` (strong duality),
    - `outFlow F.f s = K.cap cap` and `inFlow F.f s = 0` (integrality & non-negative exact value),
    - `F` maximizes flow value over all feasible flows, and
    - `K` minimizes cut capacity over all `s`-`t` cuts.
    Zero Choice, `Init`-only. -/
theorem max_flow_min_cut_integer_all_networks (n : Nat) (s t : Fin n) (hst : s ≠ t)
    (cap : Fin n → Fin n → Nat) :
    ∃ (F : Flow n s t cap) (K : STCut n s t),
      F.val = (K.cap cap : Int) ∧
      outFlow F.f s = K.cap cap ∧
      inFlow F.f s = 0 ∧
      (∀ F' : Flow n s t cap, F'.val ≤ F.val) ∧
      (∀ K' : STCut n s t, K.cap cap ≤ K'.cap cap) := by
  rcases ford_fulkerson_loop hst (outFlow cap s) (Flow.zero n s t cap)
      (fun _ => rfl) (Nat.sub_le _ _) with ⟨F, K, hs0, hEq⟩
  have hIn0 : inFlow F.f s = 0 := finSum_eq_zero_iff.mpr hs0
  have hVal : F.val = (K.cap cap : Int) := by
    unfold Flow.val
    rw [hEq, hIn0]
    omega
  refine ⟨F, K, hVal, hEq, hIn0, ?_, ?_⟩
  · intro F'
    rw [hVal]
    exact max_flow_min_cut_weak_duality F' K
  · intro K'
    have hW := max_flow_min_cut_weak_duality F K'
    rw [hVal] at hW
    omega

end CombinatorialDuality
