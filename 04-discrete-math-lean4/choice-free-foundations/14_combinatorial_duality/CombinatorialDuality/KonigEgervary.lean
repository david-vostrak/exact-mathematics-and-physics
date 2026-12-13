-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  CombinatorialDuality.KonigEgervary
  Choice-free universal proof of the Konig-Egervary Min-Max Theorem for all
  finite bipartite graphs (Fin n, Fin m, adj).
-/

import CombinatorialDuality.FinSet

namespace CombinatorialDuality

/-- A matching in the bipartite graph `(Fin n, Fin m, adj)`. -/
structure Matching (n m : Nat) (adj : Fin n → Fin m → Bool) where
  matchL : Fin n → Option (Fin m)
  matchR : Fin m → Option (Fin n)
  consistentLR : ∀ i j, matchL i = some j → matchR j = some i
  consistentRL : ∀ j i, matchR j = some i → matchL i = some j
  valid : ∀ i j, matchL i = some j → adj i j = true

/-- Number of matched edges (counted on the left side). -/
def Matching.size {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) : Nat :=
  card (fun i => (M.matchL i).isSome)

/-- The empty matching of size `0`. -/
def Matching.empty (n m : Nat) (adj : Fin n → Fin m → Bool) : Matching n m adj where
  matchL := fun _ => none
  matchR := fun _ => none
  consistentLR := fun _ _ h => nomatch h
  consistentRL := fun _ _ h => nomatch h
  valid := fun _ _ h => nomatch h

theorem Matching.size_le_left {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) : M.size ≤ n :=
  card_le_n _

/-- The number of matched left vertices equals the number of matched right vertices. -/
theorem Matching.size_eq_right {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) :
    M.size = card (fun j => (M.matchR j).isSome) := by
  cases m with
  | zero =>
    have hL : ∀ i : Fin n, (M.matchL i).isSome = false := by
      intro i
      cases h : M.matchL i with
      | none => rfl
      | some j => exact Fin.elim0 j
    have hR : ∀ j : Fin 0, (M.matchR j).isSome = false := fun j => Fin.elim0 j
    unfold Matching.size
    rw [card_eq_zero_iff.mpr hL, card_eq_zero_iff.mpr hR]
  | succ m' =>
    cases n with
    | zero =>
      have hR : ∀ j : Fin (m' + 1), (M.matchR j).isSome = false := by
        intro j
        cases h : M.matchR j with
        | none => rfl
        | some i => exact Fin.elim0 i
      unfold Matching.size
      rw [card_eq_zero_iff.mpr (fun i => Fin.elim0 i), card_eq_zero_iff.mpr hR]
    | succ n' =>
      let defR : Fin (m' + 1) := ⟨0, Nat.zero_lt_succ m'⟩
      let defL : Fin (n' + 1) := ⟨0, Nat.zero_lt_succ n'⟩
      have hLR : M.size ≤ card (fun j => (M.matchR j).isSome) := by
        unfold Matching.size
        apply card_le_of_injOn (g := fun i => (M.matchL i).getD defR)
        · intro i hi
          cases h : M.matchL i with
          | none => simp [h] at hi
          | some j =>
            simp only [Option.getD_some]
            rw [M.consistentLR i j h]
            rfl
        · intro i₁ i₂ h₁ h₂ heq
          cases hm1 : M.matchL i₁ with
          | none => simp [hm1] at h₁
          | some j₁ =>
            cases hm2 : M.matchL i₂ with
            | none => simp [hm2] at h₂
            | some j₂ =>
              simp only [hm1, hm2, Option.getD_some] at heq
              subst heq
              have hr1 := M.consistentLR i₁ j₁ hm1
              have hr2 := M.consistentLR i₂ j₁ hm2
              rw [hr1] at hr2
              exact Option.some.inj hr2
      have hRL : card (fun j => (M.matchR j).isSome) ≤ M.size := by
        unfold Matching.size
        apply card_le_of_injOn (g := fun j => (M.matchR j).getD defL)
        · intro j hj
          cases h : M.matchR j with
          | none => simp [h] at hj
          | some i =>
            simp only [Option.getD_some]
            rw [M.consistentRL j i h]
            rfl
        · intro j₁ j₂ h₁ h₂ heq
          cases hm1 : M.matchR j₁ with
          | none => simp [hm1] at h₁
          | some i₁ =>
            cases hm2 : M.matchR j₂ with
            | none => simp [hm2] at h₂
            | some i₂ =>
              simp only [hm1, hm2, Option.getD_some] at heq
              subst heq
              have hl1 := M.consistentRL j₁ i₁ hm1
              have hl2 := M.consistentRL j₂ i₁ hm2
              rw [hl1] at hl2
              exact Option.some.inj hl2
      exact Nat.le_antisymm hLR hRL

/-- A vertex cover in the bipartite graph `(Fin n, Fin m, adj)`. -/
structure VertexCover (n m : Nat) (adj : Fin n → Fin m → Bool) where
  coverL : Fin n → Bool
  coverR : Fin m → Bool
  covers : ∀ i j, adj i j = true → coverL i = true ∨ coverR j = true

/-- Total cardinality of a vertex cover. -/
def VertexCover.size {n m : Nat} {adj : Fin n → Fin m → Bool}
    (C : VertexCover n m adj) : Nat :=
  card C.coverL + card C.coverR

/-- Weak duality: every matching has size at most every vertex cover. -/
theorem konig_weak_duality {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) (C : VertexCover n m adj) :
    M.size ≤ C.size := by
  unfold Matching.size VertexCover.size
  rw [card_split (fun i => (M.matchL i).isSome) C.coverL]
  have h1 : card (fun i => (M.matchL i).isSome && C.coverL i) ≤ card C.coverL := by
    apply card_mono
    intro i hi
    cases hC : C.coverL i <;> simp [hC] at hi ⊢
  have h2 : card (fun i => (M.matchL i).isSome && !C.coverL i) ≤ card C.coverR := by
    cases m with
    | zero =>
      have h0 : ∀ i : Fin n, ((M.matchL i).isSome && !C.coverL i) = false := by
        intro i
        cases hm : M.matchL i with
        | none => simp
        | some j => exact Fin.elim0 j
      rw [card_eq_zero_iff.mpr h0]
      exact Nat.zero_le _
    | succ m' =>
      let defR : Fin (m' + 1) := ⟨0, Nat.zero_lt_succ m'⟩
      apply card_le_of_injOn (g := fun i => (M.matchL i).getD defR)
      · intro i hi
        cases hm : M.matchL i with
        | none => simp [hm] at hi
        | some j =>
          simp only [hm, Option.isSome_some, Bool.true_and, Bool.not_eq_true'] at hi
          simp only [Option.getD_some]
          have hadj := M.valid i j hm
          rcases C.covers i j hadj with hL | hR
          · rw [hi] at hL; contradiction
          · exact hR
      · intro i₁ i₂ h₁ h₂ heq
        cases hm1 : M.matchL i₁ with
        | none => simp [hm1] at h₁
        | some j₁ =>
          cases hm2 : M.matchL i₂ with
          | none => simp [hm2] at h₂
          | some j₂ =>
            simp only [hm1, hm2, Option.getD_some] at heq
            subst heq
            have hr1 := M.consistentLR i₁ j₁ hm1
            have hr2 := M.consistentLR i₂ j₁ hm2
            rw [hr1] at hr2
            exact Option.some.inj hr2
  exact Nat.add_le_add h1 h2

/-! ### Layered Alternating BFS for Constructive Augmentation / Cover Extraction -/

structure AltBFS (n m : Nat) where
  distL : Fin n → Option Nat
  distR : Fin m → Option Nat
  parR  : Fin m → Option (Fin n)

def altBFSInit {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) : AltBFS n m where
  distL := fun i => if (M.matchL i).isNone then some 0 else none
  distR := fun _ => none
  parR  := fun _ => none

def altBFSStep {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) (k : Nat) (st : AltBFS n m) : AltBFS n m :=
  let nextR : Fin m → Option Nat × Option (Fin n) := fun j =>
    match st.distR j with
    | some d => (some d, st.parR j)
    | none =>
      match finExists n (fun i => decide (st.distL i = some k) && adj i j) with
      | some i => (some k, some i)
      | none => (none, none)
  let distR' : Fin m → Option Nat := fun j => (nextR j).1
  let parR'  : Fin m → Option (Fin n) := fun j => (nextR j).2
  let distL' : Fin n → Option Nat := fun i =>
    match st.distL i with
    | some d => some d
    | none =>
      match M.matchL i with
      | some j => if distR' j = some k then some (k + 1) else none
      | none => none
  { distL := distL', distR := distR', parR := parR' }

def altBFSRun {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) : Nat → AltBFS n m
  | 0 => altBFSInit M
  | k + 1 => altBFSStep M k (altBFSRun M k)

/-- Combined invariants preserved by every round `K` of `altBFSRun`. -/
structure AltBFSInv {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) (K : Nat) (st : AltBFS n m) : Prop where
  distL_le : ∀ i d, st.distL i = some d → d ≤ K
  distR_lt : ∀ j d, st.distR j = some d → d < K
  distL_zero_iff : ∀ i, st.distL i = some 0 ↔ M.matchL i = none
  distL_succ : ∀ i d, st.distL i = some (d + 1) →
    ∃ j, M.matchL i = some j ∧ st.distR j = some d
  distR_parent : ∀ j d, st.distR j = some d →
    ∃ i, st.parR j = some i ∧ st.distL i = some d ∧ adj i j = true
  edge_closed : ∀ i j d, st.distL i = some d → d < K → adj i j = true →
    (st.distR j).isSome = true
  match_closed : ∀ j i d, st.distR j = some d → d < K → M.matchR j = some i →
    (st.distL i).isSome = true

theorem altBFSRun_inv {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) : ∀ K, AltBFSInv M K (altBFSRun M K)
  | 0 => {
      distL_le := fun i d h => by
        simp only [altBFSRun, altBFSInit] at h
        cases hm : M.matchL i with
        | none =>
          simp only [hm, Option.isNone_none, ↓reduceIte] at h
          have hd0 : 0 = d := Option.some.inj h
          omega
        | some _ =>
          simp only [hm, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
          contradiction
      distR_lt := fun _ _ h => by simp only [altBFSRun, altBFSInit] at h; contradiction
      distL_zero_iff := fun i => by
        simp only [altBFSRun, altBFSInit]
        cases M.matchL i with
        | none => simp only [Option.isNone_none, ↓reduceIte]
        | some _ => simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
      distL_succ := fun i d h => by
        simp only [altBFSRun, altBFSInit] at h
        cases hm : M.matchL i with
        | none =>
          simp only [hm, Option.isNone_none, ↓reduceIte] at h
          have hd0 : 0 = d + 1 := Option.some.inj h
          omega
        | some _ =>
          simp only [hm, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
          contradiction
      distR_parent := fun _ _ h => by simp only [altBFSRun, altBFSInit] at h; contradiction
      edge_closed := fun _ _ _ _ hlt _ => nomatch hlt
      match_closed := fun _ _ _ h _ _ => by simp only [altBFSRun, altBFSInit] at h; contradiction
    }
  | K + 1 => by
    have ih := altBFSRun_inv M K
    let st := altBFSRun M K
    let nextR : Fin m → Option Nat × Option (Fin n) := fun j =>
      match st.distR j with
      | some d => (some d, st.parR j)
      | none =>
        match finExists n (fun i => decide (st.distL i = some K) && adj i j) with
        | some i => (some K, some i)
        | none => (none, none)
    have hstep_R : ∀ j, (altBFSRun M (K + 1)).distR j = (nextR j).1 := fun _ => rfl
    have hstep_P : ∀ j, (altBFSRun M (K + 1)).parR j = (nextR j).2 := fun _ => rfl
    have hmonoR : ∀ j d, st.distR j = some d →
        (altBFSRun M (K + 1)).distR j = some d ∧ (altBFSRun M (K + 1)).parR j = st.parR j := by
      intro j d h
      exact ⟨by simp only [hstep_R, nextR, h], by simp only [hstep_P, nextR, h]⟩
    have hmonoL : ∀ i d, st.distL i = some d → (altBFSRun M (K + 1)).distL i = some d := by
      intro i d h
      change (match st.distL i with | some d' => some d' | none => _) = some d
      rw [h]
    have hR_cases : ∀ j d, (altBFSRun M (K + 1)).distR j = some d →
        (st.distR j = some d ∧ (altBFSRun M (K + 1)).parR j = st.parR j) ∨
        (st.distR j = none ∧ d = K ∧
          ∃ i, (altBFSRun M (K + 1)).parR j = some i ∧ st.distL i = some K ∧ adj i j = true) := by
      intro j d h
      rw [hstep_R] at h
      dsimp only [nextR] at h
      cases hR : st.distR j with
      | some d0 =>
        rw [hR] at h
        have hd : d0 = d := Option.some.inj h
        subst hd
        left
        exact ⟨rfl, by simp only [hstep_P, nextR, hR]⟩
      | none =>
        rw [hR] at h
        cases hfe : finExists n (fun i => decide (st.distL i = some K) && adj i j) with
        | none => simp only [hfe] at h; contradiction
        | some i =>
          simp only [hfe] at h
          have hdK : K = d := Option.some.inj h
          subst hdK
          have hprop := finExists_some hfe
          have h1 : st.distL i = some K := by
            have hb : decide (st.distL i = some K) = true := (Bool.and_eq_true _ _).mp hprop |>.1
            exact of_decide_eq_true hb
          have h2 : adj i j = true := (Bool.and_eq_true _ _).mp hprop |>.2
          right
          exact ⟨rfl, rfl, i, by simp only [hstep_P, nextR, hR, hfe], h1, h2⟩
    have hL_cases : ∀ i d, (altBFSRun M (K + 1)).distL i = some d →
        st.distL i = some d ∨
        (st.distL i = none ∧ d = K + 1 ∧
          ∃ j, M.matchL i = some j ∧ (altBFSRun M (K + 1)).distR j = some K) := by
      intro i d h
      change (match st.distL i with | some d' => some d' | none => _) = some d at h
      cases hL : st.distL i with
      | some d0 =>
        rw [hL] at h
        left
        exact h
      | none =>
        rw [hL] at h
        cases hm : M.matchL i with
        | none => simp only [hm] at h; contradiction
        | some j =>
          simp only [hm] at h
          by_cases hRj : (altBFSRun M (K + 1)).distR j = some K
          · change (if (altBFSRun M (K + 1)).distR j = some K then some (K + 1) else none) = some d at h
            simp only [hRj, ↓reduceIte] at h
            have hdK : K + 1 = d := Option.some.inj h
            right
            exact ⟨rfl, hdK.symm, j, rfl, hRj⟩
          · change (if (altBFSRun M (K + 1)).distR j = some K then some (K + 1) else none) = some d at h
            simp only [hRj, ↓reduceIte] at h
            contradiction
    refine {
      distL_le := fun i d h => by
        rcases hL_cases i d h with h0 | ⟨_, rfl, _⟩
        · exact Nat.le_trans (ih.distL_le i d h0) (Nat.le_succ K)
        · exact Nat.le_refl (K + 1)
      distR_lt := fun j d h => by
        rcases hR_cases j d h with ⟨h0, _⟩ | ⟨_, hEq, _⟩
        · exact Nat.lt_trans (ih.distR_lt j d h0) (Nat.lt_succ_self K)
        · omega
      distL_zero_iff := fun i => by
        constructor
        · intro h
          rcases hL_cases i 0 h with h0 | ⟨_, hne, _⟩
          · exact (ih.distL_zero_iff i).mp h0
          · omega
        · intro hm
          exact hmonoL i 0 ((ih.distL_zero_iff i).mpr hm)
      distL_succ := fun i d h => by
        rcases hL_cases i (d + 1) h with h0 | ⟨_, heq, j, hm, hRj⟩
        · rcases ih.distL_succ i d h0 with ⟨j, hm, hRj⟩
          exact ⟨j, hm, (hmonoR j d hRj).1⟩
        · have hd : d = K := by omega
          subst d
          exact ⟨j, hm, hRj⟩
      distR_parent := fun j d h => by
        rcases hR_cases j d h with ⟨h0, hP⟩ | ⟨_, hEq, i, hP, hLi, hadj⟩
        · rcases ih.distR_parent j d h0 with ⟨i, hPi, hLi, hadj⟩
          exact ⟨i, hP.trans hPi, hmonoL i d hLi, hadj⟩
        · subst d
          exact ⟨i, hP, hmonoL i K hLi, hadj⟩
      edge_closed := fun i j d hLi hlt hadj => by
        have hLi_old : st.distL i = some d := by
          rcases hL_cases i d hLi with h0 | ⟨_, heq, _⟩
          · exact h0
          · omega
        by_cases hltK : d < K
        · have hRold := ih.edge_closed i j d hLi_old hltK hadj
          cases hRj : st.distR j with
          | none => rw [hRj] at hRold; simp at hRold
          | some dR =>
            rw [(hmonoR j dR hRj).1]
            rfl
        · have hdK : d = K := by omega
          subst d
          rw [hstep_R]
          dsimp only [nextR]
          cases hRj : st.distR j with
          | some dR => rfl
          | none =>
            cases hfe : finExists n (fun x => decide (st.distL x = some K) && adj x j) with
            | some _ => rfl
            | none =>
              have h0 := finExists_none hfe i
              rw [hLi_old, hadj] at h0
              simp only [decide_true, Bool.and_self] at h0
              contradiction
      match_closed := fun j i d hRj hlt hmR => by
        rcases hR_cases j d hRj with ⟨h0, _⟩ | ⟨_, hEq, _⟩
        · have hltK : d < K := ih.distR_lt j d h0
          have hLold := ih.match_closed j i d h0 hltK hmR
          cases hLi : st.distL i with
          | none => rw [hLi] at hLold; simp at hLold
          | some dL =>
            rw [hmonoL i dL hLi]
            rfl
        · subst d
          have hmL : M.matchL i = some j := M.consistentRL j i hmR
          change (match st.distL i with | some d' => some d' | none => _).isSome = true
          cases hLi : st.distL i with
          | some _ => rfl
          | none =>
            simp only [hmL]
            change (if (altBFSRun M (K + 1)).distR j = some K then some (K + 1) else none).isSome = true
            simp only [hRj, ↓reduceIte]
            rfl
    }

/-- No left vertex can have alternating distance equal to `n` (pigeonhole on `Fin n`). -/
theorem altBFSRun_distL_lt_n {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) (i : Fin n) (d : Nat)
    (h : (altBFSRun M n).distL i = some d) : d < n := by
  have inv := altBFSRun_inv M n
  have hle : d ≤ n := inv.distL_le i d h
  by_cases hlt : d < n
  · exact hlt
  · exfalso
    have hdn : d = n := by omega
    subst d
    let st := altBFSRun M n
    -- Walk backward one layer from a left vertex at distance `k + 1` to one at distance `k`.
    have stepBack : ∀ (k : Nat) (x : Fin n), st.distL x = some (k + 1) →
        { x' : Fin n // st.distL x' = some k } := by
      intro k x hx
      cases hm : M.matchL x with
      | none =>
        exfalso
        rcases inv.distL_succ x k hx with ⟨j, hmj, _⟩
        rw [hm] at hmj; contradiction
      | some j =>
        have hRj : st.distR j = some k := by
          rcases inv.distL_succ x k hx with ⟨j', hmj', hRj'⟩
          rw [hm] at hmj'
          have := Option.some.inj hmj'
          subst this
          exact hRj'
        cases hp : st.parR j with
        | none =>
          exfalso
          rcases inv.distR_parent j k hRj with ⟨x', hpx', _, _⟩
          rw [hp] at hpx'; contradiction
        | some x' =>
          have hx' : st.distL x' = some k := by
            rcases inv.distR_parent j k hRj with ⟨x'', hpx'', hx'', _⟩
            rw [hp] at hpx''
            have := Option.some.inj hpx''
            subst this
            exact hx''
          exact ⟨x', hx'⟩
    -- Build `n + 1` vertices at distances `n, n-1, ..., 0`.
    let rec walk : (r : Nat) → r ≤ n → { x : Fin n // st.distL x = some (n - r) }
      | 0, _ => ⟨i, by simpa using h⟩
      | r + 1, hr =>
        let prev := walk r (Nat.le_of_succ_le hr)
        have hEq : n - r = (n - (r + 1)) + 1 := by omega
        stepBack (n - (r + 1)) prev.1 (by rw [← hEq]; exact prev.2)
    let g : Fin (n + 1) → Fin n := fun r => (walk r.val (Nat.le_of_lt_succ r.isLt)).1
    have hg_dist : ∀ r : Fin (n + 1), st.distL (g r) = some (n - r.val) := fun r =>
      (walk r.val (Nat.le_of_lt_succ r.isLt)).2
    apply no_inj_succ g
    intro r₁ r₂ heq
    have h1 := hg_dist r₁
    have h2 := hg_dist r₂
    rw [heq] at h1
    rw [h1] at h2
    have hsub := Option.some.inj h2
    exact Fin.ext (by omega)

/-- Reassign left vertex `i` from `j'` to unmatched `j` (preserving matching size). -/
def swapMatchEdge {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) (i : Fin n) (j j' : Fin m)
    (hL : M.matchL i = some j') (hR : M.matchR j = none) (hadj : adj i j = true) :
    Matching n m adj where
  matchL := fun x => if x = i then some j else M.matchL x
  matchR := fun y => if y = j then some i else if y = j' then none else M.matchR y
  consistentLR := fun x y hxy => by
    by_cases hx : x = i
    · subst hx
      simp at hxy
      subst hxy
      simp
    · simp only [hx, ↓reduceIte] at hxy
      have hyj : y ≠ j := by
        intro heq; subst heq
        have := M.consistentLR x y hxy
        rw [hR] at this; contradiction
      have hyj' : y ≠ j' := by
        intro heq; subst y
        have h1 := M.consistentLR x j' hxy
        have h2 := M.consistentLR i j' hL
        rw [h1] at h2
        exact hx (Option.some.inj h2)
      simp only [hyj, hyj', ↓reduceIte]
      exact M.consistentLR x y hxy
  consistentRL := fun y x hyx => by
    by_cases hy : y = j
    · subst hy
      simp at hyx
      subst hyx
      simp
    · by_cases hy' : y = j'
      · subst hy'
        simp [hy] at hyx
      · simp only [hy, hy', ↓reduceIte] at hyx
        have hxi : x ≠ i := by
          intro heq; subst x
          have h1 := M.consistentRL y i hyx
          rw [hL] at h1
          exact hy' (Option.some.inj h1).symm
        simp only [hxi, ↓reduceIte]
        exact M.consistentRL y x hyx
  valid := fun x y hxy => by
    by_cases hx : x = i
    · subst hx
      simp at hxy
      subst hxy
      exact hadj
    · simp only [hx, ↓reduceIte] at hxy
      exact M.valid x y hxy

theorem swapMatchEdge_size {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) (i : Fin n) (j j' : Fin m)
    (hL : M.matchL i = some j') (hR : M.matchR j = none) (hadj : adj i j = true) :
    (swapMatchEdge M i j j' hL hR hadj).size = M.size := by
  unfold Matching.size
  apply card_congr
  intro x
  simp only [swapMatchEdge]
  by_cases hx : x = i
  · subst hx; simp [hL]
  · simp [hx]

/-- Add a brand-new edge `(i, j)` between two unmatched vertices (increases size by 1). -/
def addMatchEdge {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) (i : Fin n) (j : Fin m)
    (hL : M.matchL i = none) (hR : M.matchR j = none) (hadj : adj i j = true) :
    Matching n m adj where
  matchL := fun x => if x = i then some j else M.matchL x
  matchR := fun y => if y = j then some i else M.matchR y
  consistentLR := fun x y hxy => by
    by_cases hx : x = i
    · subst hx; simp at hxy; subst hxy; simp
    · simp only [hx, ↓reduceIte] at hxy
      have hyj : y ≠ j := by
        intro heq; subst heq
        have := M.consistentLR x y hxy
        rw [hR] at this; contradiction
      simp only [hyj, ↓reduceIte]
      exact M.consistentLR x y hxy
  consistentRL := fun y x hyx => by
    by_cases hy : y = j
    · subst hy; simp at hyx; subst hyx; simp
    · simp only [hy, ↓reduceIte] at hyx
      have hxi : x ≠ i := by
        intro heq; subst heq
        have := M.consistentRL y x hyx
        rw [hL] at this; contradiction
      simp only [hxi, ↓reduceIte]
      exact M.consistentRL y x hyx
  valid := fun x y hxy => by
    by_cases hx : x = i
    · subst hx; simp at hxy; subst hxy; exact hadj
    · simp only [hx, ↓reduceIte] at hxy
      exact M.valid x y hxy

theorem addMatchEdge_size {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) (i : Fin n) (j : Fin m)
    (hL : M.matchL i = none) (hR : M.matchR j = none) (hadj : adj i j = true) :
    (addMatchEdge M i j hL hR hadj).size = M.size + 1 := by
  unfold Matching.size
  have hFalse : (M.matchL i).isSome = false := by simp [hL]
  have hIns := card_insert_false (fun x => (M.matchL x).isSome) i hFalse
  rw [← hIns]
  apply card_congr
  intro x
  simp only [addMatchEdge]
  by_cases hx : x = i
  · subst hx; simp
  · simp [hx]

/-- Constructive backward augmentation along layered BFS parents from an unmatched
    reachable right vertex, strictly increasing matching size by `1`. -/
def augmentFrom {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) :
    (d : Nat) → (j : Fin m) → (Mcur : Matching n m adj) →
    (altBFSRun M n).distR j = some d →
    Mcur.matchR j = none →
    (∀ x dx, (altBFSRun M n).distL x = some dx → dx ≤ d → Mcur.matchL x = M.matchL x) →
    (∀ y dy, (altBFSRun M n).distR y = some dy → dy < d → Mcur.matchR y = M.matchR y) →
    Mcur.size = M.size →
    { M' : Matching n m adj // M'.size = M.size + 1 }
  | 0, j, Mcur, hRj, hUnm, hKeepL, _, hSize =>
    let inv := altBFSRun_inv M n
    match hp : (altBFSRun M n).parR j with
    | none =>
      False.elim (by
        rcases inv.distR_parent j 0 hRj with ⟨i, hpi, _, _⟩
        rw [hp] at hpi; contradiction)
    | some i =>
      have hi_prop : (altBFSRun M n).distL i = some 0 ∧ adj i j = true := by
        rcases inv.distR_parent j 0 hRj with ⟨i', hpi', hLi', hadj'⟩
        rw [hp] at hpi'
        have := Option.some.inj hpi'
        subst this
        exact ⟨hLi', hadj'⟩
      have hMi : M.matchL i = none := (inv.distL_zero_iff i).mp hi_prop.1
      have hMcuri : Mcur.matchL i = none := (hKeepL i 0 hi_prop.1 (Nat.le_refl 0)).trans hMi
      ⟨addMatchEdge Mcur i j hMcuri hUnm hi_prop.2, by
        rw [addMatchEdge_size, hSize]⟩
  | d + 1, j, Mcur, hRj, hUnm, hKeepL, hKeepR, hSize =>
    let inv := altBFSRun_inv M n
    match hp : (altBFSRun M n).parR j with
    | none =>
      False.elim (by
        rcases inv.distR_parent j (d + 1) hRj with ⟨i, hpi, _, _⟩
        rw [hp] at hpi; contradiction)
    | some i =>
      have hi_prop : (altBFSRun M n).distL i = some (d + 1) ∧ adj i j = true := by
        rcases inv.distR_parent j (d + 1) hRj with ⟨i', hpi', hLi', hadj'⟩
        rw [hp] at hpi'
        have := Option.some.inj hpi'
        subst this
        exact ⟨hLi', hadj'⟩
      match hm : M.matchL i with
      | none =>
        False.elim (by
          rcases inv.distL_succ i d hi_prop.1 with ⟨j', hmj', _⟩
          rw [hm] at hmj'; contradiction)
      | some j' =>
        have hRj' : (altBFSRun M n).distR j' = some d := by
          rcases inv.distL_succ i d hi_prop.1 with ⟨j'', hmj'', hRj''⟩
          rw [hm] at hmj''
          have := Option.some.inj hmj''
          subst this
          exact hRj''
        have hMcuri : Mcur.matchL i = some j' :=
          (hKeepL i (d + 1) hi_prop.1 (Nat.le_refl (d + 1))).trans hm
        have hj'ne : j' ≠ j := by
          intro heq
          subst heq
          rw [hRj] at hRj'
          have := Option.some.inj hRj'
          omega
        let Mnext := swapMatchEdge Mcur i j j' hMcuri hUnm hi_prop.2
        augmentFrom M d j' Mnext hRj'
          (by simp [Mnext, swapMatchEdge, hj'ne])
          (fun x dx hdx hle => by
            have hxi : x ≠ i := by
              intro heq; subst heq
              rw [hi_prop.1] at hdx
              have := Option.some.inj hdx
              omega
            simp only [Mnext, swapMatchEdge, hxi, ↓reduceIte]
            exact hKeepL x dx hdx (Nat.le_trans hle (Nat.le_succ d)))
          (fun y dy hdy hlt => by
            have hyj : y ≠ j := by
              intro heq; subst heq
              rw [hRj] at hdy
              have := Option.some.inj hdy
              omega
            have hyj' : y ≠ j' := by
              intro heq; subst heq
              rw [hRj'] at hdy
              have := Option.some.inj hdy
              omega
            simp only [Mnext, swapMatchEdge, hyj, hyj', ↓reduceIte]
            exact hKeepR y dy hdy (Nat.lt_trans hlt (Nat.lt_succ_self d)))
          (by rw [swapMatchEdge_size, hSize])

/-- Single constructive Konig step: either strictly augment `M` or extract an
    exact-equality vertex cover `C` with `M.size = C.size`. -/
def konigStep {n m : Nat} {adj : Fin n → Fin m → Bool}
    (M : Matching n m adj) :
    Sum { M' : Matching n m adj // M'.size = M.size + 1 }
        { C : VertexCover n m adj // M.size = C.size } :=
  let st := altBFSRun M n
  let inv := altBFSRun_inv M n
  match hfind : finExists m (fun j => (st.distR j).isSome && (M.matchR j).isNone) with
  | some j =>
    have hj_prop := finExists_some hfind
    have hRsome : (st.distR j).isSome = true := (Bool.and_eq_true _ _).mp hj_prop |>.1
    have hRnone : (M.matchR j).isNone = true := (Bool.and_eq_true _ _).mp hj_prop |>.2
    match hdj : st.distR j with
    | none => False.elim (by simp [hdj] at hRsome)
    | some d =>
      have hUnm : M.matchR j = none := by
        cases hmr : M.matchR j with
        | none => rfl
        | some _ => simp [hmr] at hRnone
      Sum.inl (augmentFrom M d j M hdj hUnm (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rfl)
  | none =>
    have hNoFree : ∀ j, (st.distR j).isSome = true → (M.matchR j).isSome = true := by
      intro j hRj
      have h0 := finExists_none hfind j
      simp only [hRj, Bool.true_and] at h0
      cases hmr : M.matchR j with
      | none => simp [hmr] at h0
      | some _ => rfl
    let C : VertexCover n m adj := {
      coverL := fun i => !(st.distL i).isSome
      coverR := fun j => (st.distR j).isSome
      covers := fun i j hadj => by
        cases hLi : st.distL i with
        | none => left; simp
        | some d =>
          right
          have hlt : d < n := altBFSRun_distL_lt_n M i d hLi
          exact inv.edge_closed i j d hLi hlt hadj
    }
    have hC_le : C.size ≤ M.size := by
      unfold VertexCover.size Matching.size
      rw [card_split (fun i => (M.matchL i).isSome) C.coverL]
      have hL_le : card C.coverL ≤ card (fun i => (M.matchL i).isSome && C.coverL i) := by
        apply card_mono
        intro i hi
        have hLn : st.distL i = none := by
          cases h : st.distL i with
          | none => rfl
          | some _ => simp [C, h] at hi
        have hMsome : (M.matchL i).isSome = true := by
          cases hm : M.matchL i with
          | some _ => rfl
          | none =>
            have h0 := (inv.distL_zero_iff i).mpr hm
            rw [hLn] at h0; contradiction
        simp [hMsome, hi]
      have hR_le : card C.coverR ≤ card (fun i => (M.matchL i).isSome && !C.coverL i) := by
        cases n with
        | zero =>
          have hR0 : ∀ j : Fin m, C.coverR j = false := by
            intro j
            cases hRj : st.distR j with
            | none => simp [C, hRj]
            | some d =>
              rcases inv.distR_parent j d hRj with ⟨i, _, _, _⟩
              exact Fin.elim0 i
          rw [card_eq_zero_iff.mpr hR0]
          exact Nat.zero_le _
        | succ n' =>
          let defL : Fin (n' + 1) := ⟨0, Nat.zero_lt_succ n'⟩
          apply card_le_of_injOn (g := fun j => (M.matchR j).getD defL)
          · intro j hj
            have hMsome := hNoFree j hj
            cases hm : M.matchR j with
            | none => simp [hm] at hMsome
            | some i =>
              simp only [Option.getD_some]
              have hML : M.matchL i = some j := M.consistentRL j i hm
              have hLi : (st.distL i).isSome = true := by
                cases hRj : st.distR j with
                | none => simp [C, hRj] at hj
                | some d =>
                  have hlt : d < n' + 1 := inv.distR_lt j d hRj
                  exact inv.match_closed j i d hRj hlt hm
              simp [C, hML, hLi]
          · intro j₁ j₂ h₁ h₂ heq
            have hM1 := hNoFree j₁ h₁
            have hM2 := hNoFree j₂ h₂
            cases hm1 : M.matchR j₁ with
            | none => simp [hm1] at hM1
            | some i₁ =>
              cases hm2 : M.matchR j₂ with
              | none => simp [hm2] at hM2
              | some i₂ =>
                simp only [hm1, hm2, Option.getD_some] at heq
                subst heq
                have hl1 := M.consistentRL j₁ i₁ hm1
                have hl2 := M.consistentRL j₂ i₁ hm2
                rw [hl1] at hl2
                exact Option.some.inj hl2
      exact Nat.add_le_add hL_le hR_le
    Sum.inr ⟨C, Nat.le_antisymm (konig_weak_duality M C) hC_le⟩

/-- Constructive fuel-bounded loop terminating at an exact Konig min-max pair. -/
def konigLoop {n m : Nat} {adj : Fin n → Fin m → Bool} :
    (fuel : Nat) → (M : Matching n m adj) → n - M.size ≤ fuel →
    { p : Matching n m adj × VertexCover n m adj // p.1.size = p.2.size }
  | 0, M, hf =>
    match konigStep M with
    | Sum.inr ⟨C, hEq⟩ => ⟨(M, C), hEq⟩
    | Sum.inl ⟨M', hInc⟩ =>
      False.elim (by
        have hle := M'.size_le_left
        omega)
  | fuel + 1, M, hf =>
    match konigStep M with
    | Sum.inr ⟨C, hEq⟩ => ⟨(M, C), hEq⟩
    | Sum.inl ⟨M', hInc⟩ =>
      konigLoop fuel M' (by
        have hle := M'.size_le_left
        omega)

/-- Constructive Konig-Egervary witness extractor returning `(M, C)` with `M.size = C.size`. -/
def konigMinMaxWitness (n m : Nat) (adj : Fin n → Fin m → Bool) :
    { p : Matching n m adj × VertexCover n m adj // p.1.size = p.2.size } :=
  konigLoop n (Matching.empty n m adj) (Nat.sub_le n _)

/-- **THEOREM 1 — Universal Konig-Egervary Min-Max Theorem (all finite bipartite graphs).**
    For every finite bipartite graph `(Fin n, Fin m, adj)`, there exist a matching `M`
    and a vertex cover `C` of equal size, which simultaneously certify maximum matching
    size and minimum vertex cover size. Zero Choice, `Init`-only. -/
theorem konig_egervary_all_bipartite (n m : Nat) (adj : Fin n → Fin m → Bool) :
    ∃ (M : Matching n m adj) (C : VertexCover n m adj),
      M.size = C.size ∧
      (∀ M' : Matching n m adj, M'.size ≤ M.size) ∧
      (∀ C' : VertexCover n m adj, C.size ≤ C'.size) := by
  let w := konigMinMaxWitness n m adj
  refine ⟨w.1.1, w.1.2, w.2, ?_, ?_⟩
  · intro M'
    rw [w.2]
    exact konig_weak_duality M' w.1.2
  · intro C'
    rw [← w.2]
    exact konig_weak_duality w.1.1 C'

end CombinatorialDuality
