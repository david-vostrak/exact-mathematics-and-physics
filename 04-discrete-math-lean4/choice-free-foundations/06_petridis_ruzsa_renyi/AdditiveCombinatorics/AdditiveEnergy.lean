-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AdditiveCombinatorics/AdditiveEnergy.lean

  Choice-free, Init-only formalization of exact integer Additive Energy
  for ALL finite abelian groups G:
    1. Representation counts `repSum`, `repDiff` and exact fiber identities
    2. Exact Cauchy-Schwarz sumset-energy lower bounds (`additive_energy_cauchy_schwarz`,
       `diff_energy_cauchy_schwarz`)
    3. Quadruple-counting identities (`addEnergy_eq_diffEnergy`, `addEnergy_eq_inner_diff`)
    4. Exact Symmetry/Cauchy-Schwarz Energy Bound (`additive_energy_symm_bound`:
       `E(A, B)^2 ≤ E(A, A) * E(B, B)`)
    5. Exact Plünnecke–Ruzsa–Energy Bridge (`plunnecke_ruzsa_energy_lower_bound`)

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
-/
import AdditiveCombinatorics.RuzsaPetridis

namespace AddComb

section AdditiveEnergy

variable {G : Type u} [AbelianGroup G]

open AbelianGroup FSet

/-- Number of pairs `(a, b) ∈ A × B` with `a + b = s`. -/
def repSum (A B : FSet G) (s : G) : Nat :=
  (A.filter (fun a => decide (sub s a ∈ B))).card

/-- Number of pairs `(a, b) ∈ A × B` with `a - b = d`. -/
def repDiff (A B : FSet G) (d : G) : Nat :=
  (A.filter (fun a => decide (sub a d ∈ B))).card

/-- Exact integer additive energy `E_+(A, B) = ∑_{s ∈ A + B} r_{A+B}(s)^2`. -/
def addEnergy (A B : FSet G) : Nat :=
  (sumset A B).sum (fun s => (repSum A B s) ^ 2)

/-- Exact integer difference energy `E_-(A, B) = ∑_{d ∈ A - B} r_{A-B}(d)^2`. -/
def diffEnergy (A B : FSet G) : Nat :=
  (diffset A B).sum (fun d => (repDiff A B d) ^ 2)

theorem repSum_eq_fiber (A B : FSet G) (s : G) :
    repSum A B s = ((FSet.product A B).filter (fun p => decide (add p.1 p.2 = s))).card := by
  unfold repSum
  refine card_eq_of_bij (fun a => (a, sub s a)) (fun p => p.1) ?_ ?_ ?_ ?_
  · intro a ha
    rcases mem_filter.mp ha with ⟨haA, hsb⟩
    have hsb' : sub s a ∈ B := of_decide_eq_true hsb
    refine mem_filter.mpr ⟨mem_product.mpr ⟨haA, hsb'⟩, ?_⟩
    exact decide_eq_true (by rw [add_comm, sub_add_cancel])
  · intro p hp
    rcases mem_filter.mp hp with ⟨hpAB, hadd⟩
    rcases mem_product.mp hpAB with ⟨haA, hbB⟩
    have hadd' : add p.1 p.2 = s := of_decide_eq_true hadd
    refine mem_filter.mpr ⟨haA, decide_eq_true ?_⟩
    have hsub : sub s p.1 = p.2 := by rw [← hadd', add_sub_cancel_left]
    rw [hsub]; exact hbB
  · intro a _; rfl
  · intro p hp
    rcases mem_filter.mp hp with ⟨_, hadd⟩
    have hadd' : add p.1 p.2 = s := of_decide_eq_true hadd
    have hsub : sub s p.1 = p.2 := by rw [← hadd', add_sub_cancel_left]
    rcases p with ⟨a, b⟩
    simp only at hsub ⊢
    rw [hsub]

theorem repDiff_eq_fiber (A B : FSet G) (d : G) :
    repDiff A B d = ((FSet.product A B).filter (fun p => decide (sub p.1 p.2 = d))).card := by
  unfold repDiff
  refine card_eq_of_bij (fun a => (a, sub a d)) (fun p => p.1) ?_ ?_ ?_ ?_
  · intro a ha
    rcases mem_filter.mp ha with ⟨haA, had⟩
    have had' : sub a d ∈ B := of_decide_eq_true had
    refine mem_filter.mpr ⟨mem_product.mpr ⟨haA, had'⟩, ?_⟩
    exact decide_eq_true (sub_sub_cancel a d)
  · intro p hp
    rcases mem_filter.mp hp with ⟨hpAB, hsub⟩
    rcases mem_product.mp hpAB with ⟨haA, hbB⟩
    have hsub' : sub p.1 p.2 = d := of_decide_eq_true hsub
    refine mem_filter.mpr ⟨haA, decide_eq_true ?_⟩
    have : sub p.1 d = p.2 := by rw [← hsub', sub_sub_cancel]
    rw [this]; exact hbB
  · intro a _; rfl
  · intro p hp
    rcases mem_filter.mp hp with ⟨_, hsub⟩
    have hsub' : sub p.1 p.2 = d := of_decide_eq_true hsub
    have : sub p.1 d = p.2 := by rw [← hsub', sub_sub_cancel]
    rcases p with ⟨a, b⟩
    simp only at this ⊢
    rw [this]

theorem repSum_eq_zero_of_not_mem {A B : FSet G} {s : G} (hs : s ∉ sumset A B) :
    repSum A B s = 0 := by
  unfold repSum
  have h : ∀ x, x ∈ A.filter (fun a => decide (sub s a ∈ B)) ↔ x ∈ (FSet.empty : FSet G) := by
    intro a
    simp only [mem_filter, not_mem_empty, iff_false, not_and]
    intro haA hdec
    have hsb : sub s a ∈ B := of_decide_eq_true hdec
    exact hs (mem_sumset.mpr ⟨a, haA, sub s a, hsb, by rw [add_comm, sub_add_cancel]⟩)
  rw [card_eq_card_of_equiv h, card_empty]

theorem repDiff_eq_zero_of_not_mem {A B : FSet G} {d : G} (hd : d ∉ diffset A B) :
    repDiff A B d = 0 := by
  unfold repDiff
  have h : ∀ x, x ∈ A.filter (fun a => decide (sub a d ∈ B)) ↔ x ∈ (FSet.empty : FSet G) := by
    intro a
    simp only [mem_filter, not_mem_empty, iff_false, not_and]
    intro haA hdec
    have had : sub a d ∈ B := of_decide_eq_true hdec
    exact hd (mem_diffset.mpr ⟨a, haA, sub a d, had, sub_sub_cancel a d⟩)
  rw [card_eq_card_of_equiv h, card_empty]

theorem sum_repSum (A B : FSet G) :
    (sumset A B).sum (repSum A B) = A.card * B.card := by
  rw [← card_product A B]
  symm
  calc (FSet.product A B).card
      = (sumset A B).sum (fun s => ((FSet.product A B).filter (fun p => decide (add p.1 p.2 = s))).card) := by
          apply card_eq_sum_fiber
          intro p hp
          rcases mem_product.mp hp with ⟨ha, hb⟩
          exact mem_sumset.mpr ⟨p.1, ha, p.2, hb, rfl⟩
    _ = (sumset A B).sum (repSum A B) :=
          sum_congr (fun s _ => (repSum_eq_fiber A B s).symm)

theorem sum_repDiff (A B : FSet G) :
    (diffset A B).sum (repDiff A B) = A.card * B.card := by
  rw [← card_product A B]
  symm
  calc (FSet.product A B).card
      = (diffset A B).sum (fun d => ((FSet.product A B).filter (fun p => decide (sub p.1 p.2 = d))).card) := by
          apply card_eq_sum_fiber
          intro p hp
          rcases mem_product.mp hp with ⟨ha, hb⟩
          exact mem_diffset.mpr ⟨p.1, ha, p.2, hb, rfl⟩
    _ = (diffset A B).sum (repDiff A B) :=
          sum_congr (fun d _ => (repDiff_eq_fiber A B d).symm)

/-- **Cauchy-Schwarz Sumset-Energy Lower Bound** (universal for ALL abelian groups `G`):
    `(|A| * |B|)^2 ≤ |A + B| * E(A, B)`. -/
theorem additive_energy_cauchy_schwarz (A B : FSet G) :
    (A.card * B.card) ^ 2 ≤ (sumset A B).card * addEnergy A B := by
  rw [← sum_repSum A B]
  exact cauchy_schwarz_const_one (sumset A B) (repSum A B)

/-- **Cauchy-Schwarz Difference-Energy Lower Bound**:
    `(|A| * |B|)^2 ≤ |A - B| * E_-(A, B)`. -/
theorem diff_energy_cauchy_schwarz (A B : FSet G) :
    (A.card * B.card) ^ 2 ≤ (diffset A B).card * diffEnergy A B := by
  rw [← sum_repDiff A B]
  exact cauchy_schwarz_const_one (diffset A B) (repDiff A B)

/-- Upper bounds on representation counts and additive energy. -/
theorem repSum_le_card_left (A B : FSet G) (s : G) : repSum A B s ≤ A.card :=
  card_le_card_of_subset (filter_subset _ A)

theorem repSum_le_card_right (A B : FSet G) (s : G) : repSum A B s ≤ B.card := by
  unfold repSum
  refine card_le_card_of_inj (fun a => sub s a) ?_ ?_
  · intro a ha
    exact of_decide_eq_true (mem_filter.mp ha).2
  · intro a1 _ a2 _ heq
    have h1 := congrArg (fun x => sub s x) heq
    rw [sub_sub_cancel, sub_sub_cancel] at h1
    exact h1

theorem additive_energy_upper_bound_left (A B : FSet G) :
    addEnergy A B ≤ A.card * (A.card * B.card) := by
  calc addEnergy A B
      = (sumset A B).sum (fun s => repSum A B s * repSum A B s) := by
          apply sum_congr; intro s _; simp [Nat.pow_succ]
    _ ≤ (sumset A B).sum (fun s => A.card * repSum A B s) := by
          apply sum_le_sum; intro s _
          exact Nat.mul_le_mul_right _ (repSum_le_card_left A B s)
    _ = A.card * (sumset A B).sum (repSum A B) := sum_mul_left ..
    _ = A.card * (A.card * B.card) := by rw [sum_repSum]

theorem additive_energy_upper_bound_right (A B : FSet G) :
    addEnergy A B ≤ B.card * (A.card * B.card) := by
  calc addEnergy A B
      = (sumset A B).sum (fun s => repSum A B s * repSum A B s) := by
          apply sum_congr; intro s _; simp [Nat.pow_succ]
    _ ≤ (sumset A B).sum (fun s => B.card * repSum A B s) := by
          apply sum_le_sum; intro s _
          exact Nat.mul_le_mul_right _ (repSum_le_card_right A B s)
    _ = B.card * (sumset A B).sum (repSum A B) := sum_mul_left ..
    _ = B.card * (A.card * B.card) := by rw [sum_repSum]

/-! ### Quadruple-Counting Identities & Symmetry Bound `E(A, B)^2 ≤ E(A, A) * E(B, B)` -/

theorem sum_mul_eq_quad_card [DecidableEq α] [DecidableEq γ]
    (P Q : FSet α) (S : FSet γ) (f : α → γ) (g : α → γ)
    (hf : ∀ p ∈ P, f p ∈ S) :
    S.sum (fun s =>
      (P.filter (fun p => decide (f p = s))).card *
      (Q.filter (fun q => decide (g q = s))).card) =
    ((FSet.product P Q).filter (fun pq => decide (f pq.1 = g pq.2))).card := by
  symm
  have hmap : ∀ pq ∈ (FSet.product P Q).filter (fun pq => decide (f pq.1 = g pq.2)), f pq.1 ∈ S := by
    intro pq hpq
    exact hf pq.1 (mem_product.mp (mem_filter.mp hpq).1).1
  rw [card_eq_sum_fiber _ S (fun pq => f pq.1) hmap]
  apply sum_congr
  intro s _
  rw [← card_product]
  apply card_eq_card_of_equiv
  intro pq
  simp only [mem_filter, mem_product, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hp, hq⟩, hfg⟩, hfs⟩
    exact ⟨⟨hp, hfs⟩, ⟨hq, hfg.symm.trans hfs⟩⟩
  · rintro ⟨⟨hp, hfs⟩, ⟨hq, hgs⟩⟩
    exact ⟨⟨⟨hp, hq⟩, hfs.trans hgs.symm⟩, hfs⟩

theorem addEnergy_eq_quad_card (A B : FSet G) :
    addEnergy A B =
    ((FSet.product (FSet.product A B) (FSet.product A B)).filter
      (fun q => decide (add q.1.1 q.1.2 = add q.2.1 q.2.2))).card := by
  have h1 : addEnergy A B = (sumset A B).sum (fun s =>
      ((FSet.product A B).filter (fun p => decide (add p.1 p.2 = s))).card *
      ((FSet.product A B).filter (fun p => decide (add p.1 p.2 = s))).card) := by
    unfold addEnergy
    apply sum_congr
    intro s _
    rw [repSum_eq_fiber, Nat.pow_succ, Nat.pow_one]
  rw [h1]
  exact sum_mul_eq_quad_card (FSet.product A B) (FSet.product A B) (sumset A B)
    (fun p => add p.1 p.2) (fun p => add p.1 p.2)
    (fun p hp => mem_sumset.mpr ⟨p.1, (mem_product.mp hp).1, p.2, (mem_product.mp hp).2, rfl⟩)

theorem diffEnergy_eq_quad_card (A B : FSet G) :
    diffEnergy A B =
    ((FSet.product (FSet.product A B) (FSet.product A B)).filter
      (fun q => decide (sub q.1.1 q.1.2 = sub q.2.1 q.2.2))).card := by
  have h1 : diffEnergy A B = (diffset A B).sum (fun d =>
      ((FSet.product A B).filter (fun p => decide (sub p.1 p.2 = d))).card *
      ((FSet.product A B).filter (fun p => decide (sub p.1 p.2 = d))).card) := by
    unfold diffEnergy
    apply sum_congr
    intro d _
    rw [repDiff_eq_fiber, Nat.pow_succ, Nat.pow_one]
  rw [h1]
  exact sum_mul_eq_quad_card (FSet.product A B) (FSet.product A B) (diffset A B)
    (fun p => sub p.1 p.2) (fun p => sub p.1 p.2)
    (fun p hp => mem_diffset.mpr ⟨p.1, (mem_product.mp hp).1, p.2, (mem_product.mp hp).2, rfl⟩)

/-- Exact identity `E_+(A, B) = E_-(A, B)` for ALL finite sets `A, B` in ANY abelian group `G`. -/
theorem addEnergy_eq_diffEnergy (A B : FSet G) :
    addEnergy A B = diffEnergy A B := by
  rw [addEnergy_eq_quad_card, diffEnergy_eq_quad_card]
  refine card_eq_of_bij
    (fun q => ((q.1.1, q.2.2), (q.2.1, q.1.2)))
    (fun q => ((q.1.1, q.2.2), (q.2.1, q.1.2))) ?_ ?_ ?_ ?_
  · intro q hq
    rcases mem_filter.mp hq with ⟨hprod, hadd⟩
    rcases mem_product.mp hprod with ⟨hp1, hp2⟩
    rcases mem_product.mp hp1 with ⟨ha1, hb1⟩
    rcases mem_product.mp hp2 with ⟨ha2, hb2⟩
    have hadd' : add q.1.1 q.1.2 = add q.2.1 q.2.2 := of_decide_eq_true hadd
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha1, hb2⟩, mem_product.mpr ⟨ha2, hb1⟩⟩, ?_⟩
    exact decide_eq_true (sub_eq_sub_iff_add_eq_add.mpr hadd')
  · intro q hq
    rcases mem_filter.mp hq with ⟨hprod, hsub⟩
    rcases mem_product.mp hprod with ⟨hp1, hp2⟩
    rcases mem_product.mp hp1 with ⟨ha1, hb2⟩
    rcases mem_product.mp hp2 with ⟨ha2, hb1⟩
    have hsub' : sub q.1.1 q.1.2 = sub q.2.1 q.2.2 := of_decide_eq_true hsub
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha1, hb1⟩, mem_product.mpr ⟨ha2, hb2⟩⟩, ?_⟩
    exact decide_eq_true (sub_eq_sub_iff_add_eq_add.mp hsub')
  · intro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _; rfl
  · intro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _; rfl

/-- Exact inner-product identity:
    `E(A, B) = ∑_{d ∈ (A - A) ∪ (B - B)} r_{A-A}(d) * r_{B-B}(d)`. -/
theorem addEnergy_eq_inner_diff (A B : FSet G) :
    addEnergy A B =
    (FSet.union (diffset A A) (diffset B B)).sum (fun d => repDiff A A d * repDiff B B d) := by
  let U := FSet.union (diffset A A) (diffset B B)
  have hInner :
      U.sum (fun d => repDiff A A d * repDiff B B d) =
      ((FSet.product (FSet.product A A) (FSet.product B B)).filter
        (fun q => decide (sub q.1.1 q.1.2 = sub q.2.1 q.2.2))).card := by
    have hEq : U.sum (fun d => repDiff A A d * repDiff B B d) =
        U.sum (fun d =>
          ((FSet.product A A).filter (fun p => decide (sub p.1 p.2 = d))).card *
          ((FSet.product B B).filter (fun p => decide (sub p.1 p.2 = d))).card) :=
      sum_congr (fun d _ => by rw [repDiff_eq_fiber, repDiff_eq_fiber])
    rw [hEq]
    exact sum_mul_eq_quad_card (FSet.product A A) (FSet.product B B) U
      (fun p => sub p.1 p.2) (fun p => sub p.1 p.2)
      (fun p hp => mem_union.mpr (Or.inl (mem_diffset.mpr ⟨p.1, (mem_product.mp hp).1, p.2, (mem_product.mp hp).2, rfl⟩)))
  rw [addEnergy_eq_quad_card, hInner]
  refine card_eq_of_bij
    (fun q => ((q.1.1, q.2.1), (q.2.2, q.1.2)))
    (fun q => ((q.1.1, q.2.2), (q.1.2, q.2.1))) ?_ ?_ ?_ ?_
  · intro q hq
    rcases mem_filter.mp hq with ⟨hprod, hadd⟩
    rcases mem_product.mp hprod with ⟨hp1, hp2⟩
    rcases mem_product.mp hp1 with ⟨ha1, hb1⟩
    rcases mem_product.mp hp2 with ⟨ha2, hb2⟩
    have hadd' : add q.1.1 q.1.2 = add q.2.1 q.2.2 := of_decide_eq_true hadd
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha1, ha2⟩, mem_product.mpr ⟨hb2, hb1⟩⟩, ?_⟩
    exact decide_eq_true (sub_eq_sub_iff_add_eq_add.mpr (by rw [hadd', add_comm q.2.1 q.2.2]))
  · intro q hq
    rcases mem_filter.mp hq with ⟨hprod, hsub⟩
    rcases mem_product.mp hprod with ⟨hp1, hp2⟩
    rcases mem_product.mp hp1 with ⟨ha1, ha2⟩
    rcases mem_product.mp hp2 with ⟨hb2, hb1⟩
    have hsub' : sub q.1.1 q.1.2 = sub q.2.1 q.2.2 := of_decide_eq_true hsub
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha1, hb1⟩, mem_product.mpr ⟨ha2, hb2⟩⟩, ?_⟩
    exact decide_eq_true (by rw [add_comm q.1.2 q.2.1]; exact sub_eq_sub_iff_add_eq_add.mp hsub')
  · intro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _; rfl
  · intro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _; rfl

/-- **Exact Additive-Energy Cauchy-Schwarz Symmetry Bound**:
    `E(A, B)^2 ≤ E(A, A) * E(B, B)` for ALL finite sets `A, B` in ANY abelian group `G`. -/
theorem additive_energy_symm_bound (A B : FSet G) :
    (addEnergy A B) ^ 2 ≤ addEnergy A A * addEnergy B B := by
  let U := FSet.union (diffset A A) (diffset B B)
  have hCS := cauchy_schwarz_nat U (repDiff A A) (repDiff B B)
  have hA : U.sum (fun d => (repDiff A A d) ^ 2) = diffEnergy A A := by
    symm
    refine sum_subset_of_zero_outside (fun d hd => mem_union.mpr (Or.inl hd)) _ ?_
    intro d _ hdnot
    rw [repDiff_eq_zero_of_not_mem hdnot]
  have hB : U.sum (fun d => (repDiff B B d) ^ 2) = diffEnergy B B := by
    symm
    refine sum_subset_of_zero_outside (fun d hd => mem_union.mpr (Or.inr hd)) _ ?_
    intro d _ hdnot
    rw [repDiff_eq_zero_of_not_mem hdnot]
  rw [addEnergy_eq_inner_diff, addEnergy_eq_diffEnergy A A, addEnergy_eq_diffEnergy B B, ← hA, ← hB]
  exact hCS

/-- **Plünnecke–Ruzsa–Energy Bridge** (universal for ALL `k, l : Nat` and ALL abelian groups `G`):
    If `|A + B| ≤ K * |A|` with `A` nonempty, then
    `(|kB| * |lB|)^2 ≤ K^(k + l) * |A| * E(kB, lB)`. -/
theorem plunnecke_ruzsa_energy_lower_bound (A B : FSet G) (hA : A.card > 0) (K : Nat)
    (hK : (sumset A B).card ≤ K * A.card) (k l : Nat) :
    ((iterSumset k B).card * (iterSumset l B).card) ^ 2 ≤
    K ^ (k + l) * A.card * addEnergy (iterSumset k B) (iterSumset l B) := by
  have hCS := diff_energy_cauchy_schwarz (iterSumset k B) (iterSumset l B)
  have hPR := plunnecke_ruzsa_k_B_sub_l_B A B hA K hK k l
  rw [← addEnergy_eq_diffEnergy] at hCS
  exact Nat.le_trans hCS (Nat.mul_le_mul_right _ hPR)

end AdditiveEnergy

end AddComb
