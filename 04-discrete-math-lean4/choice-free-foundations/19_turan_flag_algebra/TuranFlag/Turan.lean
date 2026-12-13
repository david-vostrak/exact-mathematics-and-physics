-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  TuranFlag/Turan.lean
  Pillar 2: Universal Full Turan's Theorem for ALL n : Nat and ALL r >= 1,
  via constructive Erdos (1970) degree-dominance induction on r,
  giving BOTH the exact Turan-graph bound `|E(G)| <= |E(T(n, r))|`
  AND `2 * r * |E(G)| <= (r - 1) * n^2`, plus exact K_{r+1}-freeness
  and sharpness of the balanced r-partite Turan graph T(n, r).
-/
import TuranFlag.Basic

namespace TuranFlag

/-! ### 1. Constructive Subset Argmax and Pigeonhole Principle (Zero Choice) -/

def argmaxOpt : {n : Nat} → (Fin n → Bool) → (Fin n → Nat) → Option (Fin n)
  | 0, _, _ => none
  | n + 1, S, f =>
    match argmaxOpt (fun i : Fin n => S i.castSucc) (fun i : Fin n => f i.castSucc) with
    | none => if S (Fin.last n) then some (Fin.last n) else none
    | some best =>
      if S (Fin.last n) && decide (f best.castSucc ≤ f (Fin.last n)) then
        some (Fin.last n)
      else
        some best.castSucc

theorem argmaxOpt_none {n : Nat} (S : Fin n → Bool) (f : Fin n → Nat)
    (h : argmaxOpt S f = none) : ∀ v : Fin n, S v = false := by
  induction n with
  | zero => intro v; exact Fin.elim0 v
  | succ n ih =>
    simp only [argmaxOpt] at h
    cases hrec : argmaxOpt (fun i : Fin n => S i.castSucc) (fun i : Fin n => f i.castSucc) with
    | none =>
      rw [hrec] at h
      have hlast : S (Fin.last n) = false := by
        cases hsl : S (Fin.last n)
        · rfl
        · simp [hsl] at h
      have hprev := ih _ _ hrec
      intro v
      by_cases hv : v.val < n
      · let v' : Fin n := ⟨v.val, hv⟩
        have heq : v'.castSucc = v := Fin.ext rfl
        rw [← heq]
        exact hprev v'
      · have heq : v = Fin.last n := Fin.ext (by have := v.isLt; simp [Fin.last]; omega)
        rw [heq]; exact hlast
    | some best =>
      rw [hrec] at h
      cases hcond : (S (Fin.last n) && decide (f best.castSucc ≤ f (Fin.last n))) <;>
        simp [hcond] at h

theorem argmaxOpt_some {n : Nat} (S : Fin n → Bool) (f : Fin n → Nat) (v : Fin n)
    (h : argmaxOpt S f = some v) :
    S v = true ∧ ∀ u : Fin n, S u = true → f u ≤ f v := by
  induction n with
  | zero => exact Fin.elim0 v
  | succ n ih =>
    simp only [argmaxOpt] at h
    cases hrec : argmaxOpt (fun i : Fin n => S i.castSucc) (fun i : Fin n => f i.castSucc) with
    | none =>
      rw [hrec] at h
      cases hsl : S (Fin.last n) with
      | false => simp [hsl] at h
      | true =>
        simp [hsl] at h
        subst h
        refine ⟨hsl, ?_⟩
        intro u hu
        have hprev := argmaxOpt_none _ _ hrec
        by_cases hlt : u.val < n
        · let u' : Fin n := ⟨u.val, hlt⟩
          have heq : u'.castSucc = u := Fin.ext rfl
          rw [← heq] at hu
          have hf := hprev u'
          rw [hf] at hu
          cases hu
        · have heq : u = Fin.last n := Fin.ext (by have := u.isLt; simp [Fin.last]; omega)
          rw [heq]
          exact Nat.le_refl _
    | some best =>
      rw [hrec] at h
      have ⟨hSb, hmaxb⟩ := ih _ _ best hrec
      cases hcond : (S (Fin.last n) && decide (f best.castSucc ≤ f (Fin.last n))) with
      | true =>
        simp [hcond] at h
        subst h
        have hparts : S (Fin.last n) = true ∧ f best.castSucc ≤ f (Fin.last n) := by
          simpa [Bool.and_eq_true] using hcond
        refine ⟨hparts.1, ?_⟩
        intro u hu
        by_cases hlt : u.val < n
        · let u' : Fin n := ⟨u.val, hlt⟩
          have heq : u'.castSucc = u := Fin.ext rfl
          rw [← heq] at hu ⊢
          exact Nat.le_trans (hmaxb u' hu) hparts.2
        · have heq : u = Fin.last n := Fin.ext (by have := u.isLt; simp [Fin.last]; omega)
          rw [heq]; exact Nat.le_refl _
      | false =>
        simp [hcond] at h
        subst h
        refine ⟨hSb, ?_⟩
        intro u hu
        by_cases hlt : u.val < n
        · let u' : Fin n := ⟨u.val, hlt⟩
          have heq : u'.castSucc = u := Fin.ext rfl
          rw [← heq] at hu ⊢
          exact hmaxb u' hu
        · have heq : u = Fin.last n := Fin.ext (by have := u.isLt; simp [Fin.last]; omega)
          rw [heq] at hu ⊢
          rw [hu, Bool.true_and] at hcond
          have hnot : ¬(f best.castSucc ≤ f (Fin.last n)) := by
            intro hle
            have : decide (f best.castSucc ≤ f (Fin.last n)) = true := decide_eq_true hle
            rw [this] at hcond; cases hcond
          omega

/-- Constructive search for an index `i : Fin m` satisfying `f i = target`. -/
def findEqOpt : {m : Nat} → {α : Type} → [DecidableEq α] → (Fin m → α) → α → Option (Fin m)
  | 0, _, _, _, _ => none
  | m + 1, _, _, f, t =>
    if f (Fin.last m) = t then some (Fin.last m)
    else (findEqOpt (fun i : Fin m => f i.castSucc) t).map Fin.castSucc

theorem findEqOpt_some {m : Nat} {α : Type} [DecidableEq α] (f : Fin m → α) (t : α) (i : Fin m)
    (h : findEqOpt f t = some i) : f i = t := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [findEqOpt] at h
    split at h
    · rename_i heq
      injection h with hi; subst hi; exact heq
    · cases hrec : findEqOpt (fun j : Fin m => f j.castSucc) t with
      | none => simp [hrec] at h
      | some j =>
        simp [hrec] at h
        subst h
        exact ih _ j hrec

theorem findEqOpt_none {m : Nat} {α : Type} [DecidableEq α] (f : Fin m → α) (t : α)
    (h : findEqOpt f t = none) : ∀ i : Fin m, f i ≠ t := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    simp only [findEqOpt] at h
    split at h
    · cases h
    · rename_i hne
      have hrec : findEqOpt (fun j : Fin m => f j.castSucc) t = none := by
        cases hr : findEqOpt (fun j : Fin m => f j.castSucc) t with
        | none => rfl
        | some j => simp [hr] at h
      have hprev := ih _ hrec
      intro i
      by_cases hlt : i.val < m
      · let i' : Fin m := ⟨i.val, hlt⟩
        have heq : i'.castSucc = i := Fin.ext rfl
        rw [← heq]; exact hprev i'
      · have heq : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
        rw [heq]; exact hne

/-- Constructive Pigeonhole Principle on `Fin (r + 1) → Fin r` (zero choice). -/
theorem fin_pigeonhole : ∀ (r : Nat) (f : Fin (r + 1) → Fin r),
    ∃ i j : Fin (r + 1), i ≠ j ∧ f i = f j := by
  intro r
  induction r with
  | zero =>
    intro f
    exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | succ r ih =>
    intro f
    let t := f (Fin.last (r + 1))
    cases hfind : findEqOpt (fun i : Fin (r + 1) => f i.castSucc) t with
    | some i =>
      have heq : f i.castSucc = t := findEqOpt_some _ t i hfind
      refine ⟨i.castSucc, Fin.last (r + 1), ?_, heq⟩
      intro h
      have hv := congrArg Fin.val h
      simp [Fin.castSucc, Fin.last] at hv
      omega
    | none =>
      have hne : ∀ i : Fin (r + 1), f i.castSucc ≠ t := findEqOpt_none _ t hfind
      let g : Fin (r + 1) → Fin r := fun i =>
        let x := f i.castSucc
        if hx : x.val < t.val then
          ⟨x.val, by have := t.isLt; omega⟩
        else
          ⟨x.val - 1, by
            have hxlt := x.isLt
            have hneq : x.val ≠ t.val := fun h => hne i (Fin.ext h)
            omega⟩
      obtain ⟨i, j, hij, hge⟩ := ih g
      refine ⟨i.castSucc, j.castSucc, ?_, ?_⟩
      · intro h
        apply hij
        exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)
      · have hv := congrArg Fin.val hge
        have hnei : (f i.castSucc).val ≠ t.val := fun h => hne i (Fin.ext h)
        have hnej : (f j.castSucc).val ≠ t.val := fun h => hne j (Fin.ext h)
        dsimp only [g] at hv
        by_cases hi : (f i.castSucc).val < t.val <;>
          by_cases hj : (f j.castSucc).val < t.val <;>
          simp only [hi, hj, ↓reduceDIte] at hv
        · exact Fin.ext hv
        · omega
        · omega
        · exact Fin.ext (by omega)

/-! ### 2. Complete `r`-Partite Graphs and Erdos (1970) Degree-Dominance Theorem -/

def completeMultipartite {n r : Nat} (c : Fin n → Fin r) : SimpleGraph n where
  adj u v := decide (c u ≠ c v)
  loopless v := by simp
  symm u v := by
    by_cases h : c u = c v
    · simp [h]
    · have h' : c v ≠ c u := fun hvu => h hvu.symm
      simp [h, h']

theorem completeMultipartite_cliqueFree {n r : Nat} (c : Fin n → Fin r) :
    (completeMultipartite c).CliqueFree (r + 1) := by
  intro ⟨f, hf⟩
  obtain ⟨i, j, hij, hceq⟩ := fin_pigeonhole r (fun k => c (f k))
  have hadj := hf i j hij
  simp [completeMultipartite, hceq] at hadj

def degIn {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) (v : Fin n) : Nat :=
  finSum (fun u => if S u && G.adj v u then 1 else 0)

def CliqueFreeIn {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) (k : Nat) : Prop :=
  ¬ ∃ f : Fin k → Fin n, G.IsClique k f ∧ ∀ i : Fin k, S (f i) = true

/--
  Constructive Erdos (1970) Subset Degree-Dominance Theorem:
  Every `K_{r+1}`-free induced subset `S` admits an `r`-coloring `c` whose
  complete `r`-partite graph dominates every vertex degree inside `S`.
-/
theorem erdos_degree_dominance_subset :
    ∀ (r : Nat), 1 ≤ r → ∀ {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool),
      CliqueFreeIn G S (r + 1) →
      ∃ c : Fin n → Fin r, ∀ v : Fin n, S v = true →
        degIn G S v ≤ finSum (fun u => if S u && decide (c v ≠ c u) then 1 else 0) := by
  intro r
  induction r with
  | zero =>
    intro hr; exfalso; omega
  | succ r ih =>
    intro _ n G S hcf
    cases r with
    | zero =>
      -- Base case r = 1: K_2-free in S means no edges inside S
      refine ⟨fun _ => ⟨0, Nat.zero_lt_succ 0⟩, ?_⟩
      intro v hSv
      have hzero : degIn G S v = 0 := by
        unfold degIn
        apply finSum_eq_zero_of_all_zero; intro u
        cases hSu : S u
        · simp
        · cases hadj : G.adj v u
          · simp
          · exfalso
            apply hcf
            let f : Fin 2 → Fin n
              | ⟨0, _⟩ => v
              | ⟨1, _⟩ => u
            refine ⟨f, ?_, ?_⟩
            · intro i j hij
              match i, j with
              | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
              | ⟨0, _⟩, ⟨1, _⟩ => exact hadj
              | ⟨1, _⟩, ⟨0, _⟩ => rw [G.symm]; exact hadj
              | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
            · intro i
              match i with
              | ⟨0, _⟩ => exact hSv
              | ⟨1, _⟩ => exact hSu
      rw [hzero]; exact Nat.zero_le _
    | succ r' =>
      -- Inductive step from (r' + 1) to (r' + 2)
      let k := r' + 1
      cases hmax : argmaxOpt S (fun v => degIn G S v) with
      | none =>
        have hempty := argmaxOpt_none S (fun v => degIn G S v) hmax
        refine ⟨fun _ => ⟨0, Nat.zero_lt_succ k⟩, ?_⟩
        intro v hSv
        rw [hempty v] at hSv; cases hSv
      | some vstar =>
        have ⟨hSvstar, hmaxSpec⟩ := argmaxOpt_some S (fun v => degIn G S v) vstar hmax
        let A : Fin n → Bool := fun u => S u && G.adj vstar u
        have hcfA : CliqueFreeIn G A (k + 1) := by
          intro ⟨f, hfClique, hfA⟩
          apply hcf
          let f' : Fin (k + 2) → Fin n := fun i =>
            if h : i.val < k + 1 then f ⟨i.val, h⟩ else vstar
          refine ⟨f', ?_, ?_⟩
          · intro i j hij
            by_cases hi : i.val < k + 1 <;> by_cases hj : j.val < k + 1
            · simp only [f', hi, hj, ↓reduceDIte]
              apply hfClique
              intro heq
              apply hij
              have hv : i.val = j.val := congrArg (Fin.val (n := k + 1)) heq
              exact Fin.ext hv
            · simp only [f', hi, hj, ↓reduceDIte]
              have hAi : S (f ⟨i.val, hi⟩) = true ∧ G.adj vstar (f ⟨i.val, hi⟩) = true := by
                simpa [A, Bool.and_eq_true] using hfA ⟨i.val, hi⟩
              rw [G.symm]; exact hAi.2
            · simp only [f', hi, hj, ↓reduceDIte]
              have hAj : S (f ⟨j.val, hj⟩) = true ∧ G.adj vstar (f ⟨j.val, hj⟩) = true := by
                simpa [A, Bool.and_eq_true] using hfA ⟨j.val, hj⟩
              exact hAj.2
            · exfalso
              apply hij
              have hilt := i.isLt
              have hjlt := j.isLt
              exact Fin.ext (by omega)
          · intro i
            by_cases hi : i.val < k + 1
            · simp only [f', hi, ↓reduceDIte]
              have hAi : S (f ⟨i.val, hi⟩) = true ∧ G.adj vstar (f ⟨i.val, hi⟩) = true := by
                simpa [A, Bool.and_eq_true] using hfA ⟨i.val, hi⟩
              exact hAi.1
            · simp only [f', hi, ↓reduceDIte]
              exact hSvstar
        obtain ⟨cA, hcA⟩ := ih (by omega) G A hcfA
        let c : Fin n → Fin (k + 1) := fun u =>
          if A u then (cA u).castSucc else Fin.last k
        refine ⟨c, ?_⟩
        intro v hSv
        cases hAv : A v with
        | false =>
          -- v ∈ S \ A: c v = Fin.last k, adjacent in H to all of A
          have hcv : c v = Fin.last k := by simp [c, hAv]
          have hle1 : degIn G S v ≤ degIn G S vstar := hmaxSpec v hSv
          have hcardA : degIn G S vstar = finSum (fun u => if A u then 1 else 0) := rfl
          have hle2 : finSum (fun u => if A u then 1 else 0) ≤
              finSum (fun u => if S u && decide (c v ≠ c u) then 1 else 0) := by
            apply finSum_le_finSum; intro u
            cases hAu : A u
            · exact Nat.zero_le _
            · have hSu : S u = true := by
                have hp : S u = true ∧ G.adj vstar u = true := by
                  simpa [A, Bool.and_eq_true] using hAu
                exact hp.1
              have hcu : c u = (cA u).castSucc := by simp [c, hAu]
              have hne : c v ≠ c u := by
                rw [hcv, hcu]
                intro heq
                have hv := congrArg Fin.val heq
                simp [Fin.last, Fin.castSucc] at hv
                omega
              simp [hSu, hne]
          exact Nat.le_trans hle1 (by rw [hcardA]; exact hle2)
        | true =>
          -- v ∈ A: split neighbors into A and S \ A
          have hcv : c v = (cA v).castSucc := by simp [c, hAv]
          have hsplit : degIn G S v ≤
              degIn G A v + finSum (fun u => if S u && !A u then 1 else 0) := by
            unfold degIn
            rw [← finSum_add]
            apply finSum_le_finSum; intro u
            cases hSu : S u <;> cases hAu : A u <;> cases G.adj v u <;> simp
          have hihv := hcA v hAv
          have hcomb :
              finSum (fun u => if A u && decide (cA v ≠ cA u) then 1 else 0) +
              finSum (fun u => if S u && !A u then 1 else 0) =
              finSum (fun u => if S u && decide (c v ≠ c u) then 1 else 0) := by
            rw [← finSum_add]
            apply finSum_congr; intro u
            cases hAu : A u with
            | true =>
              have hSu : S u = true := by
                have hp : S u = true ∧ G.adj vstar u = true := by
                  simpa [A, Bool.and_eq_true] using hAu
                exact hp.1
              have hcu : c u = (cA u).castSucc := by simp [c, hAu]
              have hiff : (c v ≠ c u) ↔ (cA v ≠ cA u) := by
                rw [hcv, hcu]
                constructor
                · intro h heq; apply h; rw [heq]
                · intro h heq; apply h
                  exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val heq)
              by_cases heq : cA v = cA u
              · have heq2 : c v = c u := by rw [hcv, hcu, heq]
                simp [hSu, heq, heq2]
              · have hneq2 : c v ≠ c u := hiff.mpr heq
                simp [hSu, heq, hneq2]
            | false =>
              have hcu : c u = Fin.last k := by simp [c, hAu]
              have hne : c v ≠ c u := by
                rw [hcv, hcu]
                intro heq
                have hv := congrArg Fin.val heq
                simp [Fin.last, Fin.castSucc] at hv
                omega
              cases hSu : S u <;> simp [hne]
          calc degIn G S v
              ≤ degIn G A v + finSum (fun u => if S u && !A u then 1 else 0) := hsplit
            _ ≤ finSum (fun u => if A u && decide (cA v ≠ cA u) then 1 else 0) +
                finSum (fun u => if S u && !A u then 1 else 0) := Nat.add_le_add_right hihv _
            _ = finSum (fun u => if S u && decide (c v ≠ c u) then 1 else 0) := hcomb

/--
  Erdos (1970) Degree-Dominance Theorem:
  Every `K_{r+1}`-free graph `G` on `Fin n` is degree-dominated by a complete `r`-partite graph.
-/
theorem erdos_1970_degree_dominance {n r : Nat} (hr : 1 ≤ r) (G : SimpleGraph n)
    (hcf : G.CliqueFree (r + 1)) :
    ∃ c : Fin n → Fin r, ∀ v : Fin n, G.deg v ≤ (completeMultipartite c).deg v := by
  have hcfAll : CliqueFreeIn G (fun _ => true) (r + 1) := by
    intro ⟨f, hf, _⟩
    exact hcf ⟨f, hf⟩
  obtain ⟨c, hc⟩ := erdos_degree_dominance_subset r hr G (fun _ => true) hcfAll
  refine ⟨c, ?_⟩
  intro v
  simpa [degIn, SimpleGraph.deg, completeMultipartite] using hc v rfl

/-! ### 3. Class-Size Identities for Complete `r`-Partite Graphs and `T(n, r)` -/

def classSize {n r : Nat} (c : Fin n → Fin r) (a : Fin r) : Nat :=
  finSum (fun v : Fin n => if c v = a then 1 else 0)

theorem sum_classSize {n r : Nat} (c : Fin n → Fin r) :
    finSum (fun a : Fin r => classSize c a) = n := by
  unfold classSize
  rw [finSum_comm]
  have hpt : ∀ v : Fin n, finSum (fun a : Fin r => if c v = a then 1 else 0) = 1 := by
    intro v
    have hswap : ∀ a : Fin r, (if c v = a then 1 else 0) = (if a = c v then 1 else 0) := by
      intro a
      by_cases h : a = c v
      · subst h; simp
      · have h' : c v ≠ a := fun h2 => h h2.symm
        simp [h, h']
    rw [finSum_congr hswap]
    exact finSum_ite_eq (c v) 1
  rw [finSum_congr hpt, finSum_const]
  omega

theorem completeMultipartite_twoE_add_sum_sq {n r : Nat} (c : Fin n → Fin r) :
    (completeMultipartite c).twoE + finSum (fun a : Fin r => classSize c a * classSize c a) =
      n * n := by
  have hdeg : ∀ v : Fin n, (completeMultipartite c).deg v + classSize c (c v) = n := by
    intro v
    unfold SimpleGraph.deg completeMultipartite classSize
    rw [← finSum_add]
    have hpt : ∀ u : Fin n,
        (if decide (c v ≠ c u) = true then 1 else 0) + (if c u = c v then 1 else 0) = 1 := by
      intro u
      by_cases h : c u = c v
      · simp [h]
      · have h' : c v ≠ c u := fun h2 => h h2.symm
        simp [h, h']
    rw [finSum_congr hpt, finSum_const]
    omega
  have hsum : (completeMultipartite c).twoE + finSum (fun v : Fin n => classSize c (c v)) =
      n * n := by
    unfold SimpleGraph.twoE
    rw [← finSum_add, finSum_congr hdeg, finSum_const]
  have hsq : finSum (fun v : Fin n => classSize c (c v)) =
      finSum (fun a : Fin r => classSize c a * classSize c a) := by
    have h1 : ∀ v : Fin n, classSize c (c v) =
        finSum (fun a : Fin r => if c v = a then classSize c a else 0) := by
      intro v
      have hswap : ∀ a : Fin r,
          (if c v = a then classSize c a else 0) = (if a = c v then classSize c (c v) else 0) := by
        intro a
        by_cases h : a = c v
        · subst h; simp
        · have h' : c v ≠ a := fun h2 => h h2.symm
          simp [h, h']
      rw [finSum_congr hswap, finSum_ite_eq]
    rw [finSum_congr h1, finSum_comm]
    apply finSum_congr; intro a
    have hpt : ∀ v : Fin n, (if c v = a then classSize c a else 0) =
        (if c v = a then 1 else 0) * classSize c a := by
      intro v
      by_cases h : c v = a <;> simp [h]
    rw [finSum_congr hpt, finSum_mul_right]
    rfl
  rw [← hsq]
  exact hsum

/-- Balanced `r`-coloring of `Fin n` defining the Turan graph `T(n, r)`. -/
def turanColor (n r : Nat) (hr : 1 ≤ r) (v : Fin n) : Fin r :=
  ⟨v.val % r, Nat.mod_lt v.val (by omega)⟩

/-- The canonical balanced `r`-partite Turan graph `T(n, r)` on `Fin n`. -/
def turanGraph (n r : Nat) (hr : 1 ≤ r) : SimpleGraph n :=
  completeMultipartite (turanColor n r hr)

theorem turanGraph_cliqueFree (n r : Nat) (hr : 1 ≤ r) :
    (turanGraph n r hr).CliqueFree (r + 1) :=
  completeMultipartite_cliqueFree (turanColor n r hr)

/-- Exact class sizes of the balanced Turan graph `T(n, r)`. -/
theorem turanColor_classSize (n r : Nat) (hr : 1 ≤ r) (a : Fin r) :
    classSize (turanColor n r hr) a = n / r + (if a.val < n % r then 1 else 0) := by
  induction n with
  | zero =>
    unfold classSize
    simp [finSum]
  | succ n ih =>
    unfold classSize at ih ⊢
    simp only [finSum]
    have hcast : ∀ i : Fin n,
        (if turanColor (n + 1) r hr i.castSucc = a then 1 else 0) =
        (if turanColor n r hr i = a then 1 else 0) := by
      intro i
      have hsame : turanColor (n + 1) r hr i.castSucc = turanColor n r hr i :=
        Fin.ext rfl
      rw [hsame]
    rw [finSum_congr hcast, ih]
    have hlast : (turanColor (n + 1) r hr (Fin.last n) = a) ↔ (n % r = a.val) := by
      constructor
      · intro h; simpa [turanColor, Fin.last] using congrArg Fin.val h
      · intro h; exact Fin.ext (by simpa [turanColor, Fin.last] using h)
    have hmod : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
    have hmlt : n % r < r := Nat.mod_lt n (by omega)
    by_cases hwrap : n % r + 1 < r
    · have hdiv : (n + 1) / r = n / r := by
        have h1 : n + 1 = r * (n / r) + (n % r + 1) := by omega
        have h2 : (n + 1) / r = (r * (n / r) + (n % r + 1)) / r := congrArg (· / r) h1
        rw [h2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hwrap]
        omega
      have hrem : (n + 1) % r = n % r + 1 := by
        have h1 : n + 1 = r * (n / r) + (n % r + 1) := by omega
        have h2 : (n + 1) % r = (r * (n / r) + (n % r + 1)) % r := congrArg (· % r) h1
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      rw [hdiv, hrem]
      by_cases heq : n % r = a.val
      · have htrue : turanColor (n + 1) r hr (Fin.last n) = a := hlast.mpr heq
        have h1 : ¬(a.val < n % r) := by omega
        have h2 : a.val < n % r + 1 := by omega
        simp [htrue, h1, h2]
      · have hfalse : turanColor (n + 1) r hr (Fin.last n) ≠ a := fun h => heq (hlast.mp h)
        by_cases hlt : a.val < n % r
        · have h2 : a.val < n % r + 1 := by omega
          simp [hfalse, hlt, h2]
        · have h2 : ¬(a.val < n % r + 1) := by omega
          simp [hfalse, hlt, h2]
    · have hmeq : n % r + 1 = r := by omega
      have hdiv : (n + 1) / r = n / r + 1 := by
        have h1 : n + 1 = r * (n / r + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h1, Nat.mul_div_right _ (by omega)]
      have hrem : (n + 1) % r = 0 := by
        have h1 : n + 1 = r * (n / r + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h1, Nat.mul_mod_right]
      rw [hdiv, hrem]
      have halt := a.isLt
      by_cases heq : n % r = a.val
      · have htrue : turanColor (n + 1) r hr (Fin.last n) = a := hlast.mpr heq
        have h1 : ¬(a.val < n % r) := by omega
        simp [htrue, h1]
      · have hfalse : turanColor (n + 1) r hr (Fin.last n) ≠ a := fun h => heq (hlast.mp h)
        have hlt : a.val < n % r := by omega
        simp [hfalse, hlt]

/-- Elementary integer convexity identity: `x^2 + q*(q+1) ≥ (2*q+1)*x` for all `x, q : Nat`. -/
theorem nat_convex_quad_bound (x q : Nat) :
    (2 * q + 1) * x ≤ x * x + q * (q + 1) := by
  by_cases h : x ≤ q
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hexp : x * x + (x + d) * (x + d + 1) = (2 * (x + d) + 1) * x + (d * d + d) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.two_mul,
                 Nat.mul_comm d x]
      omega
    omega
  · have hge : q + 1 ≤ x := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hexp : (q + 1 + d) * (q + 1 + d) + q * (q + 1) =
        (2 * q + 1) * (q + 1 + d) + (d * d + d) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.two_mul,
                 Nat.mul_comm d q]
      omega
    omega

theorem nat_convex_quad_eq_of_q_or_q_succ (x q : Nat) (h : x = q ∨ x = q + 1) :
    x * x + q * (q + 1) = (2 * q + 1) * x := by
  rcases h with rfl | rfl
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.two_mul]
    omega
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.two_mul]
    omega

/-! ### 4. Universal Turan's Theorem (Exact & Asymptotic) + Sharpness -/

/--
  THEOREM 2A (Exact Universal Turan's Theorem, ALL `n : Nat`, ALL `r >= 1`):
  Every finite simple `K_{r+1}`-free graph `G` on `Fin n` has at most as many edges
  as the balanced `r`-partite Turan graph `T(n, r)`.
-/
theorem turan_exact_bound_all_n_r (n r : Nat) (hr : 1 ≤ r) (G : SimpleGraph n)
    (hcf : G.CliqueFree (r + 1)) :
    G.numEdges ≤ (turanGraph n r hr).numEdges := by
  obtain ⟨c, hc⟩ := erdos_1970_degree_dominance hr G hcf
  have htwoE_le : G.twoE ≤ (completeMultipartite c).twoE := finSum_le_finSum hc
  let q := n / r
  have hlow : (2 * q + 1) * n ≤
      finSum (fun a : Fin r => classSize c a * classSize c a) + r * (q * (q + 1)) := by
    have hpt := finSum_le_finSum (fun a : Fin r => nat_convex_quad_bound (classSize c a) q)
    rw [finSum_mul_left, sum_classSize c, finSum_add, finSum_const] at hpt
    exact hpt
  have hbal : finSum (fun a : Fin r => classSize (turanColor n r hr) a *
        classSize (turanColor n r hr) a) + r * (q * (q + 1)) = (2 * q + 1) * n := by
    have hpt : ∀ a : Fin r,
        classSize (turanColor n r hr) a * classSize (turanColor n r hr) a + q * (q + 1) =
        (2 * q + 1) * classSize (turanColor n r hr) a := by
      intro a
      apply nat_convex_quad_eq_of_q_or_q_succ
      rw [turanColor_classSize n r hr a]
      by_cases ha : a.val < n % r
      · right; simp [ha, q]
      · left; simp [ha, q]
    have hsum := finSum_congr hpt
    rw [finSum_add, finSum_const, finSum_mul_left, sum_classSize] at hsum
    exact hsum
  have hsq_le :
      finSum (fun a : Fin r => classSize (turanColor n r hr) a *
        classSize (turanColor n r hr) a) ≤
      finSum (fun a : Fin r => classSize c a * classSize c a) := by
    omega
  have hc_id := completeMultipartite_twoE_add_sum_sq c
  have ht_id := completeMultipartite_twoE_add_sum_sq (turanColor n r hr)
  have htwoE_turan : (completeMultipartite c).twoE ≤ (turanGraph n r hr).twoE := by
    unfold turanGraph
    omega
  have hhandG := G.two_mul_numEdges
  have hhandT := (turanGraph n r hr).two_mul_numEdges
  omega

/--
  THEOREM 2 (Universal Turan's Theorem, ALL `n : Nat`, ALL `r >= 1`):
  Every finite simple `K_{r+1}`-free graph `G` on `Fin n` satisfies:
    `2 * r * |E(G)| <= (r - 1) * n^2`.
-/
theorem turan_theorem_all_n_r (n r : Nat) (hr : 1 ≤ r) (G : SimpleGraph n)
    (hcf : G.CliqueFree (r + 1)) :
    2 * r * G.numEdges ≤ (r - 1) * (n * n) := by
  obtain ⟨c, hc⟩ := erdos_1970_degree_dominance hr G hcf
  have htwoE_le : G.twoE ≤ (completeMultipartite c).twoE := finSum_le_finSum hc
  have hcs : n * n ≤ r * finSum (fun a : Fin r => classSize c a * classSize c a) := by
    have h := finSum_sq_le (fun a : Fin r => classSize c a)
    rw [sum_classSize c] at h
    exact h
  have hid := completeMultipartite_twoE_add_sum_sq c
  have hmul : r * (completeMultipartite c).twoE +
      r * finSum (fun a : Fin r => classSize c a * classSize c a) = r * (n * n) := by
    rw [← Nat.mul_add, hid]
  have hsplit : (r - 1) * (n * n) + n * n = r * (n * n) := by
    have hsub : (r - 1) + 1 = r := by omega
    calc (r - 1) * (n * n) + n * n
        = (r - 1) * (n * n) + 1 * (n * n) := by rw [Nat.one_mul]
      _ = ((r - 1) + 1) * (n * n) := by rw [← Nat.add_mul]
      _ = r * (n * n) := by rw [hsub]
  have hrH : r * (completeMultipartite c).twoE ≤ (r - 1) * (n * n) := by omega
  have hrG : r * G.twoE ≤ (r - 1) * (n * n) :=
    Nat.le_trans (Nat.mul_le_mul_left r htwoE_le) hrH
  have hhand := G.two_mul_numEdges
  have h2r : 2 * r * G.numEdges = r * G.twoE := by
    rw [← hhand, Nat.mul_right_comm 2 r G.numEdges, Nat.mul_comm (2 * G.numEdges) r]
  rw [h2r]
  exact hrG

/--
  Exact Sharpness Witness for Turan's Theorem:
  When `r ∣ n`, the balanced `r`-partite Turan graph `T(n, r)` is `K_{r+1}`-free
  and attains exact equality `2 * r * |E(T(n, r))| = (r - 1) * n^2`.
-/
theorem turanGraph_sharp_when_dvd (n r : Nat) (hr : 1 ≤ r) (hdvd : r ∣ n) :
    (turanGraph n r hr).CliqueFree (r + 1) ∧
    2 * r * (turanGraph n r hr).numEdges = (r - 1) * (n * n) := by
  refine ⟨turanGraph_cliqueFree n r hr, ?_⟩
  have hmod0 : n % r = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hq : r * (n / r) = n := Nat.mul_div_cancel' hdvd
  have hcs : ∀ a : Fin r, classSize (turanColor n r hr) a = n / r := by
    intro a
    rw [turanColor_classSize n r hr a, hmod0]
    simp
  have hsum_sq : finSum (fun a : Fin r =>
      classSize (turanColor n r hr) a * classSize (turanColor n r hr) a) =
      r * ((n / r) * (n / r)) := by
    rw [finSum_congr (fun a => by rw [hcs a]), finSum_const]
  have hr_sq : r * (r * ((n / r) * (n / r))) = n * n := by
    have h1 : (r * (n / r)) * (r * (n / r)) = r * (r * ((n / r) * (n / r))) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (n / r) r (n / r), ← Nat.mul_assoc]
    rw [← h1, hq]
  have hid := completeMultipartite_twoE_add_sum_sq (turanColor n r hr)
  rw [hsum_sq] at hid
  have hmul : r * (turanGraph n r hr).twoE + n * n = r * (n * n) := by
    unfold turanGraph
    calc r * (completeMultipartite (turanColor n r hr)).twoE + n * n
        = r * (completeMultipartite (turanColor n r hr)).twoE +
          r * (r * ((n / r) * (n / r))) := by rw [hr_sq]
      _ = r * ((completeMultipartite (turanColor n r hr)).twoE +
          r * ((n / r) * (n / r))) := by rw [← Nat.mul_add]
      _ = r * (n * n) := by rw [hid]
  have hsplit : (r - 1) * (n * n) + n * n = r * (n * n) := by
    have hsub : (r - 1) + 1 = r := by omega
    calc (r - 1) * (n * n) + n * n
        = (r - 1) * (n * n) + 1 * (n * n) := by rw [Nat.one_mul]
      _ = ((r - 1) + 1) * (n * n) := by rw [← Nat.add_mul]
      _ = r * (n * n) := by rw [hsub]
  have hhand := (turanGraph n r hr).two_mul_numEdges
  have h2r : 2 * r * (turanGraph n r hr).numEdges = r * (turanGraph n r hr).twoE := by
    rw [← hhand, Nat.mul_right_comm 2 r (turanGraph n r hr).numEdges,
        Nat.mul_comm (2 * (turanGraph n r hr).numEdges) r]
  rw [h2r]
  omega

end TuranFlag
