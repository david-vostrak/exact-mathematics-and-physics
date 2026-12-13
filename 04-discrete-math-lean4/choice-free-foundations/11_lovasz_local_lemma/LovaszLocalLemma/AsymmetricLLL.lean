-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import LovaszLocalLemma.ProbSpace

/-!
# Theorem 1: Universal General Asymmetric Lovász Local Lemma (Erdős–Lovász 1975)

Choice-free `Init`-only Lean 4.34.1 proof of the General Asymmetric Lovász Local Lemma
for ALL `n : Nat` on arbitrary finite discrete probability spaces over exact rationals `Q`.

Key innovation: the inductive step avoids all intermediate fraction divisions by proving
the exact multiplicative inequality
  `Pr[A_i ∧ ⋂_{j ∈ S} ¬A_j] ≤ x_i · Pr[⋂_{j ∈ S} ¬A_j]`
simultaneously with the quantitative lower bound
  `∏_{j ∈ S} (1 - x_j) ≤ Pr[⋂_{j ∈ S} ¬A_j]`.
From this we derive:
1. `lll_conditional_bound`: `Pr[A_i | ⋂_{j ∈ S} ¬A_j] ≤ x_i` and `0 < Pr[⋂_{j ∈ S} ¬A_j]`.
2. `asymmetric_lovasz_local_lemma`: `∏_{i=1}^n (1 - x_i) ≤ Pr[⋂_{i=1}^n ¬A_i]` and `> 0`.
3. `asymmetric_lll_witness`: explicit computable witness `{ ω // ω ∈ P.support ∧ ∀ i, A i ω = false }`.
-/

namespace LovaszLocalLemma

open Q Event ProbSpace

/-- Dependency neighborhood `Γ(i) = { j : Fin n | j ≠ i ∧ adj i j = true }`. -/
def neighbors {n : Nat} (adj : Fin n → Fin n → Bool) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j => (j != i) && adj i j)

theorem mem_neighbors_iff {n : Nat} (adj : Fin n → Fin n → Bool) (i j : Fin n) :
    j ∈ neighbors adj i ↔ j ≠ i ∧ adj i j = true := by
  unfold neighbors
  rw [List.mem_filter]
  constructor
  · intro ⟨_, h⟩
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨bne_iff_ne.mp h1, h2⟩
  · intro ⟨hne, hadj⟩
    exact ⟨List.mem_finRange j, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hne, hadj⟩⟩

private theorem nodup_filter {α : Type _} {l : List α} (h : l.Nodup) (p : α → Bool) :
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

theorem neighbors_nodup {n : Nat} (adj : Fin n → Fin n → Bool) (i : Fin n) :
    (neighbors adj i).Nodup :=
  nodup_filter (List.nodup_finRange n) _

private theorem nodup_append_filter {α : Type _} {l : List α} (h : l.Nodup) (p : α → Bool) :
    (l.filter p ++ l.filter (fun x => !p x)).Nodup := by
  rw [List.nodup_append]
  refine ⟨nodup_filter h p, nodup_filter h (fun x => !p x), ?_⟩
  intro a ha b hb hab
  subst hab
  have hpa : p a = true := (List.mem_filter.mp ha).2
  have hnpa : (!p a) = true := (List.mem_filter.mp hb).2
  rw [hpa] at hnpa
  cases hnpa

private theorem length_filter_add_not {α : Type _} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    cases p a <;> simp <;> omega

/-- Complement step lemma: if `Pr[A ∧ E] ≤ x * Pr[E]`, then `(1 - x) * Pr[E] ≤ Pr[¬A ∧ E]`. -/
private theorem prob_avoid_step {Ω : Type u} (P : ProbSpace Ω)
    (A : Event Ω) (E : Event Ω) (x : Q)
    (h : P.prob (andE A E) ≤ x * P.prob E) :
    (Q.one - x) * P.prob E ≤ P.prob (andE (notE A) E) := by
  have hsum : P.prob (andE A E) + P.prob (andE (notE A) E) ≈ P.prob E :=
    P.prob_and_add_and_not A E
  have hsub1 : P.prob E - P.prob (andE A E) ≈ P.prob (andE (notE A) E) := by
    have h1 := Q.add_sub_cancel (P.prob (andE (notE A) E)) (P.prob (andE A E))
    have hcomm : P.prob (andE (notE A) E) + P.prob (andE A E) ≈ P.prob E :=
      Q.eqv_trans (Q.add_comm _ _) hsum
    have hsub_eqv : (P.prob (andE (notE A) E) + P.prob (andE A E)) - P.prob (andE A E) ≈
                    P.prob E - P.prob (andE A E) :=
      Q.add_eqv_add hcomm (Q.eqv_refl _)
    exact Q.eqv_trans (Q.eqv_symm hsub_eqv) h1
  have hle : P.prob E - x * P.prob E ≤ P.prob E - P.prob (andE A E) :=
    Q.sub_le_sub (Q.le_refl _) h
  have hdist : (Q.one - x) * P.prob E ≈ P.prob E - x * P.prob E := by
    have s1 := Q.sub_mul_right Q.one x (P.prob E)
    have s2 := Q.add_eqv_add (Q.one_mul (P.prob E)) (Q.eqv_refl (-(x * P.prob E)))
    exact Q.eqv_trans s1 s2
  exact Q.le_of_eqv_left hdist (Q.le_of_eqv_right hle hsub1)

/-- **Core Inductive Theorem for the General Asymmetric Lovász Local Lemma (ALL `n : Nat`):**
For every duplicate-free subset `S : List (Fin n)`:
1. `∏_{j ∈ S} (1 - x_j) ≤ Pr[⋂_{j ∈ S} ¬A_j]`, and
2. For every `i ∉ S`, `Pr[A_i ∧ ⋂_{j ∈ S} ¬A_j] ≤ x_i · Pr[⋂_{j ∈ S} ¬A_j]`. -/
theorem lll_inductive_core {Ω : Type u} {n : Nat}
    (P : ProbSpace Ω)
    (A : Fin n → Event Ω)
    (adj : Fin n → Fin n → Bool)
    (x : Fin n → Q)
    (hindep : P.MutuallyIndep A adj)
    (hx0 : ∀ i : Fin n, Q.zero ≤ x i)
    (hx1 : ∀ i : Fin n, x i < Q.one)
    (hlll : ∀ i : Fin n, P.prob (A i) ≤ x i * Q.qprod (neighbors adj i) (fun j => Q.one - x j)) :
    ∀ (m : Nat) (S : List (Fin n)), S.Nodup → S.length = m →
      (Q.qprod S (fun j => Q.one - x j) ≤ P.prob (avoidAll A S)) ∧
      (∀ i : Fin n, i ∉ S → P.prob (andE (A i) (avoidAll A S)) ≤ x i * P.prob (avoidAll A S)) := by
  have h1mx_pos : ∀ j : Fin n, Q.zero < Q.one - x j :=
    fun j => Q.sub_pos_of_lt (hx1 j)
  have h1mx_nonneg : ∀ j : Fin n, Q.zero ≤ Q.one - x j :=
    fun j => Q.le_of_lt (h1mx_pos j)
  have h1mx_le_one : ∀ j : Fin n, Q.one - x j ≤ Q.one := by
    intro j
    have hle : Q.one - x j ≤ Q.one - Q.zero := Q.sub_le_sub (Q.le_refl Q.one) (hx0 j)
    have hz : Q.one - Q.zero ≈ Q.one := Q.add_zero Q.one
    exact Q.le_of_eqv_right hle hz
  -- Strong induction on `m = S.length`
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S hSnd hSlen
    -- Part 1: Quantitative lower bound `∏_{j ∈ S} (1 - x_j) ≤ Pr[avoidAll A S]`
    have hlower : Q.qprod S (fun j => Q.one - x j) ≤ P.prob (avoidAll A S) := by
      cases S with
      | nil =>
        exact Q.le_of_eqv (Q.eqv_symm (P.prob_avoidAll_nil A))
      | cons j S' =>
        have ⟨hjnot, hS'nd⟩ := List.nodup_cons.mp hSnd
        have hlt : S'.length < m := by simp only [List.length_cons] at hSlen; omega
        have ⟨hS'low, hS'bnd⟩ := ih S'.length hlt S' hS'nd rfl
        have hstep := prob_avoid_step P (A j) (avoidAll A S') (x j) (hS'bnd j hjnot)
        have heq : P.prob (andE (notE (A j)) (avoidAll A S')) = P.prob (avoidAll A (j :: S')) :=
          P.prob_congr (fun _ _ => rfl)
        rw [heq] at hstep
        have hmul := Q.mul_le_mul_of_nonneg_left hS'low (h1mx_nonneg j)
        exact Q.le_trans hmul hstep
    -- Part 2: Multiplicative conditional bound for all `i ∉ S`
    have hbound : ∀ i : Fin n, i ∉ S →
        P.prob (andE (A i) (avoidAll A S)) ≤ x i * P.prob (avoidAll A S) := by
      intro i hiS
      let S1 := S.filter (adj i)
      let S2 := S.filter (fun j => !adj i j)
      have hS1nd : S1.Nodup := nodup_filter hSnd (adj i)
      have hpart_nd : (S1 ++ S2).Nodup := nodup_append_filter hSnd (adj i)
      have hpart_len : (S1 ++ S2).length = S.length := by
        rw [List.length_append]
        exact length_filter_add_not S (adj i)
      -- Sub-claim A: Numerator upper bound using mutual independence from S2
      have hS2_indep : ∀ j ∈ S2, j ≠ i ∧ adj i j = false := by
        intro j hj
        have ⟨hjS, hnaj⟩ := List.mem_filter.mp hj
        have hjne : j ≠ i := fun heq => hiS (heq ▸ hjS)
        have hadj : adj i j = false := by
          cases h : adj i j
          · rfl
          · rw [h] at hnaj; cases hnaj
        exact ⟨hjne, hadj⟩
      have hmono : P.prob (andE (A i) (avoidAll A S)) ≤ P.prob (andE (A i) (avoidAll A S2)) := by
        apply P.prob_mono
        intro ω _ hω
        have ⟨hAi, hAvS⟩ := Bool.and_eq_true_iff.mp hω
        refine Bool.and_eq_true_iff.mpr ⟨hAi, ?_⟩
        rw [avoidAll_filter_partition A S (adj i) ω, avoidAll_append] at hAvS
        exact (Bool.and_eq_true_iff.mp hAvS).2
      have hind := hindep.avoidAll i S2 hS2_indep
      have hS1_sub : ∀ j ∈ S1, j ∈ neighbors adj i := by
        intro j hj
        have ⟨hjS, hadj⟩ := List.mem_filter.mp hj
        have hjne : j ≠ i := fun heq => hiS (heq ▸ hjS)
        exact (mem_neighbors_iff adj i j).mpr ⟨hjne, hadj⟩
      have hprod_ge : Q.qprod (neighbors adj i) (fun j => Q.one - x j) ≤
                      Q.qprod S1 (fun j => Q.one - x j) :=
        Q.qprod_subset_ge hS1nd hS1_sub (fun j => Q.one - x j)
          (fun j _ => h1mx_nonneg j) (fun j _ => h1mx_le_one j)
      have hAi_le : P.prob (A i) ≤ x i * Q.qprod S1 (fun j => Q.one - x j) :=
        Q.le_trans (hlll i) (Q.mul_le_mul_of_nonneg_left hprod_ge (hx0 i))
      have hnum : P.prob (andE (A i) (avoidAll A S)) ≤
                  (x i * Q.qprod S1 (fun j => Q.one - x j)) * P.prob (avoidAll A S2) :=
        Q.le_trans (Q.le_of_eqv_right hmono hind)
          (Q.mul_le_mul_of_nonneg_right hAi_le (P.prob_nonneg _))
      -- Sub-claim B: Denominator lower bound `(∏_{S1} (1 - x_j)) * Pr[avoidAll A S2] ≤ Pr[avoidAll A (S1 ++ S2)]`
      have hchain : ∀ R : List (Fin n), (R ++ S2).Nodup → (R ++ S2).length ≤ m →
          Q.qprod R (fun j => Q.one - x j) * P.prob (avoidAll A S2) ≤
          P.prob (avoidAll A (R ++ S2)) := by
        intro R
        induction R with
        | nil =>
          intro _ _
          exact Q.le_of_eqv (Q.one_mul _)
        | cons r R' ihR =>
          intro hndR hlenR
          simp only [List.cons_append] at hndR hlenR ⊢
          have ⟨hrnot, hndR'⟩ := List.nodup_cons.mp hndR
          have hltR' : (R' ++ S2).length < m := by
            simp only [List.length_cons] at hlenR; omega
          have hrec := ihR hndR' (Nat.le_of_lt hltR')
          have ⟨_, hRbnd⟩ := ih (R' ++ S2).length hltR' (R' ++ S2) hndR' rfl
          have hstep := prob_avoid_step P (A r) (avoidAll A (R' ++ S2)) (x r) (hRbnd r hrnot)
          have heq : P.prob (andE (notE (A r)) (avoidAll A (R' ++ S2))) =
                     P.prob (avoidAll A (r :: (R' ++ S2))) :=
            P.prob_congr (fun _ _ => rfl)
          rw [heq] at hstep
          have hmul := Q.mul_le_mul_of_nonneg_left hrec (h1mx_nonneg r)
          have hassoc : (Q.one - x r) * Q.qprod R' (fun j => Q.one - x j) * P.prob (avoidAll A S2) ≈
                        (Q.one - x r) * (Q.qprod R' (fun j => Q.one - x j) * P.prob (avoidAll A S2)) :=
            Q.mul_assoc _ _ _
          exact Q.le_trans (Q.le_of_eqv_left hassoc hmul) hstep
      have hden0 : Q.qprod S1 (fun j => Q.one - x j) * P.prob (avoidAll A S2) ≤
                   P.prob (avoidAll A (S1 ++ S2)) :=
        hchain S1 hpart_nd (by omega)
      have hpart_eq : P.prob (avoidAll A (S1 ++ S2)) = P.prob (avoidAll A S) :=
        P.prob_congr (fun ω _ => (avoidAll_filter_partition A S (adj i) ω).symm)
      rw [hpart_eq] at hden0
      have hden : x i * (Q.qprod S1 (fun j => Q.one - x j) * P.prob (avoidAll A S2)) ≤
                  x i * P.prob (avoidAll A S) :=
        Q.mul_le_mul_of_nonneg_left hden0 (hx0 i)
      have hassoc2 : (x i * Q.qprod S1 (fun j => Q.one - x j)) * P.prob (avoidAll A S2) ≈
                     x i * (Q.qprod S1 (fun j => Q.one - x j) * P.prob (avoidAll A S2)) :=
        Q.mul_assoc _ _ _
      exact Q.le_trans hnum (Q.le_of_eqv_left hassoc2 hden)
    exact ⟨hlower, hbound⟩

/-- **Inductive Conditional Probability Bound (`lll_conditional_bound`):**
For every duplicate-free subset `S : List (Fin n)` and every `i ∉ S`:
`0 < Pr[⋂_{j ∈ S} ¬A_j]` and `Pr[A_i | ⋂_{j ∈ S} ¬A_j] ≤ x_i`. -/
theorem lll_conditional_bound {Ω : Type u} {n : Nat}
    (P : ProbSpace Ω)
    (A : Fin n → Event Ω)
    (adj : Fin n → Fin n → Bool)
    (x : Fin n → Q)
    (hindep : P.MutuallyIndep A adj)
    (hx0 : ∀ i : Fin n, Q.zero ≤ x i)
    (hx1 : ∀ i : Fin n, x i < Q.one)
    (hlll : ∀ i : Fin n, P.prob (A i) ≤ x i * Q.qprod (neighbors adj i) (fun j => Q.one - x j))
    (S : List (Fin n)) (hSnd : S.Nodup) (i : Fin n) (hiS : i ∉ S) :
    Q.zero < P.prob (avoidAll A S) ∧ P.condProb (A i) (avoidAll A S) ≤ x i := by
  have ⟨hlow, hbnd⟩ := lll_inductive_core P A adj x hindep hx0 hx1 hlll S.length S hSnd rfl
  have hprod_pos : Q.zero < Q.qprod S (fun j => Q.one - x j) :=
    Q.qprod_pos (fun j _ => Q.sub_pos_of_lt (hx1 j))
  have hpos : Q.zero < P.prob (avoidAll A S) := Q.lt_of_lt_of_le hprod_pos hlow
  have hcond : P.condProb (A i) (avoidAll A S) ≤ x i :=
    (Q.div_le_iff_of_pos hpos).mpr (hbnd i hiS)
  exact ⟨hpos, hcond⟩

/-- **THEOREM 1 — Universal General Asymmetric Lovász Local Lemma (Erdős–Lovász 1975, ALL `n : Nat`):**
Proves both the exact quantitative lower bound
  `Pr[⋂_{i=1}^n ¬A_i] ≥ ∏_{i=1}^n (1 - x_i) > 0`
and existence of a sample `ω ∈ P.support` avoiding ALL `n` bad events. -/
theorem asymmetric_lovasz_local_lemma {Ω : Type u} {n : Nat}
    (P : ProbSpace Ω)
    (A : Fin n → Event Ω)
    (adj : Fin n → Fin n → Bool)
    (x : Fin n → Q)
    (hindep : P.MutuallyIndep A adj)
    (hx0 : ∀ i : Fin n, Q.zero ≤ x i)
    (hx1 : ∀ i : Fin n, x i < Q.one)
    (hlll : ∀ i : Fin n, P.prob (A i) ≤ x i * Q.qprod (neighbors adj i) (fun j => Q.one - x j)) :
    Q.zero < Q.qprod (List.finRange n) (fun i => Q.one - x i) ∧
    Q.qprod (List.finRange n) (fun i => Q.one - x i) ≤ P.prob (avoidAll A (List.finRange n)) ∧
    ∃ ω ∈ P.support, ∀ i : Fin n, A i ω = false := by
  have ⟨hlow, _⟩ := lll_inductive_core P A adj x hindep hx0 hx1 hlll
    (List.finRange n).length (List.finRange n) (List.nodup_finRange n) rfl
  have hprod_pos : Q.zero < Q.qprod (List.finRange n) (fun i => Q.one - x i) :=
    Q.qprod_pos (fun j _ => Q.sub_pos_of_lt (hx1 j))
  have hpos : Q.zero < P.prob (avoidAll A (List.finRange n)) := Q.lt_of_lt_of_le hprod_pos hlow
  have ⟨ω, hsup, havoid⟩ := P.exists_of_prob_pos (avoidAll A (List.finRange n)) hpos
  refine ⟨hprod_pos, hlow, ω, hsup, ?_⟩
  intro i
  have hi : (!A i ω) = true := List.all_eq_true.mp havoid i (List.mem_finRange i)
  cases hAi : A i ω
  · rfl
  · rw [hAi] at hi; cases hi

/-- **Constructive Witness Extractor for the General Asymmetric Lovász Local Lemma (Zero `Classical.choice`):**
Returns an explicit computable witness `ω ∈ P.support` avoiding ALL `n` bad events. -/
def asymmetric_lll_witness {Ω : Type u} {n : Nat}
    (P : ProbSpace Ω)
    (A : Fin n → Event Ω)
    (adj : Fin n → Fin n → Bool)
    (x : Fin n → Q)
    (hindep : P.MutuallyIndep A adj)
    (hx0 : ∀ i : Fin n, Q.zero ≤ x i)
    (hx1 : ∀ i : Fin n, x i < Q.one)
    (hlll : ∀ i : Fin n, P.prob (A i) ≤ x i * Q.qprod (neighbors adj i) (fun j => Q.one - x j)) :
    { ω : Ω // ω ∈ P.support ∧ ∀ i : Fin n, A i ω = false } :=
  have ⟨hlow, _⟩ := lll_inductive_core P A adj x hindep hx0 hx1 hlll
    (List.finRange n).length (List.finRange n) (List.nodup_finRange n) rfl
  have hprod_pos : Q.zero < Q.qprod (List.finRange n) (fun i => Q.one - x i) :=
    Q.qprod_pos (fun j _ => Q.sub_pos_of_lt (hx1 j))
  have hpos : Q.zero < P.prob (avoidAll A (List.finRange n)) := Q.lt_of_lt_of_le hprod_pos hlow
  let ⟨ω, hsup, havoid⟩ := P.findWitness (avoidAll A (List.finRange n)) hpos
  ⟨ω, hsup, fun i => by
    have hi : (!A i ω) = true := List.all_eq_true.mp havoid i (List.mem_finRange i)
    cases hAi : A i ω
    · rfl
    · rw [hAi] at hi; cases hi⟩

end LovaszLocalLemma
