-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import ShannonCompilerW11
import MatusFamilyW11
import MatusWitnessW11
import MatusRelabelW11
import MatusIrredundantW11

namespace NonPolyhedralW11

open FarkasTransferW10 ShannonCompilerW11 MatusFamilyW11 MatusWitnessW11 MatusRelabelW11 MatusIrredundantW11

def InFam (v : Nat → Int) : Prop := IsPoly v ∧ ∀ s, famV s v ≤ 0

def vadd (v w : Nat → Int) : Nat → Int := fun m => v m + w m

theorem evalRow_vadd (r : LinRow) (v w : Nat → Int) : evalRow r (vadd v w) = evalRow r v + evalRow r w := by
  induction r with
  | nil => rfl
  | cons t rest ih =>
    show t.coeff * (v t.idx + w t.idx) + evalRow rest (vadd v w) =
      (t.coeff * v t.idx + evalRow rest v) + (t.coeff * w t.idx + evalRow rest w)
    rw [ih, Int.mul_add]
    omega

theorem famV_vadd (s : Nat) (v w : Nat → Int) : famV s (vadd v w) = famV s v + famV s w := by
  unfold famV
  rw [evalRow_vadd, evalRow_vadd, evalRow_vadd]
  simp only [Int.mul_add]
  omega

theorem isPoly_vadd (v w : Nat → Int) (hv : IsPoly v) (hw : IsPoly w) : IsPoly (vadd v w) := by
  refine ⟨fun e he => ?_, ?_⟩
  · rw [evalRow_vadd]
    have := hv.1 e he
    have := hw.1 e he
    omega
  · show v 0 + w 0 = 0
    rw [hv.2, hw.2]
    rfl

theorem sq_ge_four (b : Int) (hb : 2 ≤ b ∨ b ≤ -2) : 4 ≤ b * b := by
  rcases hb with hb | hb
  · have := Int.mul_le_mul_of_nonneg_right hb (show (0 : Int) ≤ b by omega)
    have := Int.mul_le_mul_of_nonneg_left hb (show (0 : Int) ≤ 2 by omega)
    omega
  · have h1 : 2 ≤ -b := by omega
    have := Int.mul_le_mul_of_nonneg_right h1 (show (0 : Int) ≤ -b by omega)
    have := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ 2 by omega)
    rw [Int.neg_mul_neg] at *
    omega

theorem sq_sum_ge_two (a b : Int) (hab : 2 ≤ a - b ∨ 2 ≤ b - a) : 2 ≤ a * a + b * b := by
  by_cases h0 : a = 0
  · subst h0
    have := sq_ge_four b (by omega)
    omega
  · by_cases h1 : b = 0
    · subst h1
      have := sq_ge_four a (by omega)
      omega
    · have := sq_ge_one a h0
      have := sq_ge_one b h1
      omega

theorem pair_in_family (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n + 2 ≤ m) :
    InFam (vadd (wIrr n) (wIrr m)) := by
  refine ⟨isPoly_vadd _ _ (irr_polymatroid n hn) (irr_polymatroid m hm), fun s => ?_⟩
  rw [famV_vadd, famV_wIrr, famV_wIrr]
  have := sq_sum_ge_two ((s : Int) - (n : Int)) ((s : Int) - (m : Int)) (Or.inl (by omega))
  omega

def firstBad (v : Nat → Int) : List LinRow → Nat
  | [] => 0
  | r :: rs => if 0 < evalRow r v then 0 else firstBad v rs + 1

theorem firstBad_spec (v : Nat → Int) : ∀ rows : List LinRow, (∃ r, r ∈ rows ∧ 0 < evalRow r v) →
    firstBad v rows < rows.length ∧ 0 < evalRow (rows.getD (firstBad v rows) []) v := by
  intro rows
  induction rows with
  | nil => intro h; obtain ⟨r, hr, _⟩ := h; cases hr
  | cons r rs ih =>
    intro h
    by_cases h0 : 0 < evalRow r v
    · have e : firstBad v (r :: rs) = 0 := by simp only [firstBad, h0, ite_true]
      rw [e]
      exact ⟨Nat.succ_pos _, h0⟩
    · have e : firstBad v (r :: rs) = firstBad v rs + 1 := by simp only [firstBad, h0, ite_false]
      have h' : ∃ r', r' ∈ rs ∧ 0 < evalRow r' v := by
        obtain ⟨r', hr', hp⟩ := h
        rcases List.mem_cons.mp hr' with e' | e'
        · subst e'; exact absurd hp h0
        · exact ⟨r', e', hp⟩
      obtain ⟨i1, i2⟩ := ih h'
      rw [e]
      exact ⟨Nat.succ_lt_succ i1, i2⟩

theorem getD_mem : ∀ (rows : List LinRow) (i : Nat), i < rows.length → rows.getD i [] ∈ rows := by
  intro rows
  induction rows with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons r rs ih =>
    intro i hi
    cases i with
    | zero => exact List.mem_cons_self
    | succ j => exact List.mem_cons_of_mem r (ih j (Nat.lt_of_succ_lt_succ hi))

theorem exists_bad (v : Nat → Int) : ∀ rows : List LinRow, ¬ (∀ r, r ∈ rows → evalRow r v ≤ 0) →
    ∃ r, r ∈ rows ∧ 0 < evalRow r v := by
  intro rows
  induction rows with
  | nil => intro h; exact absurd (fun r hr => by cases hr) h
  | cons r rs ih =>
    intro h
    by_cases h0 : 0 < evalRow r v
    · exact ⟨r, List.mem_cons_self, h0⟩
    · have h' : ¬ (∀ r', r' ∈ rs → evalRow r' v ≤ 0) := by
        intro hall
        apply h
        intro r' hr'
        rcases List.mem_cons.mp hr' with e | e
        · subst e; omega
        · exact hall r' e
      obtain ⟨r', hr', hp⟩ := ih h'
      exact ⟨r', List.mem_cons_of_mem r hr', hp⟩

theorem pigeonhole : ∀ (k : Nat) (f : Nat → Nat), (∀ i, i ≤ k → f i < k) → ∃ i j, i < j ∧ j ≤ k ∧ f i = f j := by
  intro k
  induction k with
  | zero => intro f hf; exact absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ k ih =>
    intro f hf
    by_cases hc : ∃ i, i < k + 1 ∧ f i = f (k + 1)
    · obtain ⟨i, hi, he⟩ := hc
      exact ⟨i, k + 1, hi, Nat.le_refl _, he⟩
    · have hne : ∀ i, i ≤ k → f i ≠ f (k + 1) := fun i hi he => hc ⟨i, Nat.lt_succ_of_le hi, he⟩
      have hg : ∀ i, i ≤ k → (if f i = k then f (k + 1) else f i) < k := by
        intro i hi
        have h1 := hf i (Nat.le_succ_of_le hi)
        have h2 := hf (k + 1) (Nat.le_refl _)
        by_cases hk : f i = k
        · rw [if_pos hk]
          have := hne i hi
          omega
        · rw [if_neg hk]
          omega
      obtain ⟨i, j, hij, hjk, hge⟩ := ih (fun i => if f i = k then f (k + 1) else f i) hg
      refine ⟨i, j, hij, Nat.le_succ_of_le hjk, ?_⟩
      have hni := hne i (by omega)
      have hnj := hne j hjk
      by_cases hi : f i = k
      · by_cases hj : f j = k
        · rw [hi, hj]
        · rw [if_pos hi, if_neg hj] at hge
          exact absurd hge.symm hnj
      · by_cases hj : f j = k
        · rw [if_neg hi, if_pos hj] at hge
          exact absurd hge hni
        · rw [if_neg hi, if_neg hj] at hge
          exact hge

theorem family_not_finitely_axiomatised :
    ¬ ∃ rows : List LinRow, ∀ v : Nat → Int, InFam v ↔ (IsPoly v ∧ ∀ r, r ∈ rows → evalRow r v ≤ 0) := by
  intro ⟨rows, hrows⟩
  have hbad : ∀ i, ∃ r, r ∈ rows ∧ 0 < evalRow r (wIrr (2 * i + 1)) := by
    intro i
    apply exists_bad
    intro hall
    have hin := (hrows (wIrr (2 * i + 1))).mpr ⟨irr_polymatroid (2 * i + 1) (by omega), hall⟩
    have h1 := hin.2 (2 * i + 1)
    rw [(member_irredundant (2 * i + 1)).2] at h1
    exact absurd h1 (by decide)
  let f : Nat → Nat := fun i => firstBad (wIrr (2 * i + 1)) rows
  have hf : ∀ i, i ≤ rows.length → f i < rows.length := fun i _ => (firstBad_spec _ rows (hbad i)).1
  obtain ⟨i, j, hij, _, hfe⟩ := pigeonhole rows.length f hf
  have hi := (firstBad_spec _ rows (hbad i)).2
  have hj := (firstBad_spec _ rows (hbad j)).2
  have hlen := (firstBad_spec _ rows (hbad i)).1
  have hfe' : firstBad (wIrr (2 * i + 1)) rows = firstBad (wIrr (2 * j + 1)) rows := hfe
  rw [← hfe'] at hj
  generalize hr : rows.getD (firstBad (wIrr (2 * i + 1)) rows) [] = r at hi hj
  have hrmem : r ∈ rows := by rw [← hr]; exact getD_mem rows _ hlen
  have hpair := pair_in_family (2 * i + 1) (2 * j + 1) (by omega) (by omega) (by omega)
  have hall := ((hrows _).mp hpair).2 r hrmem
  rw [evalRow_vadd] at hall
  omega

def InFamAll (v : Nat → Int) : Prop := IsPoly v ∧ ∀ σ, σ ∈ perms4 → ∀ t, famR σ t v ≤ 0

theorem famR_vadd (σ : List Nat) (s : Nat) (v w : Nat → Int) : famR σ s (vadd v w) = famR σ s v + famR σ s w := by
  unfold famR
  rw [evalRow_vadd, evalRow_vadd, evalRow_vadd]
  simp only [Int.mul_add]
  omega

theorem pair_in_family_all (n m : Nat) (hn : 2 ≤ n) (hnm : n + 2 ≤ m) : InFamAll (vadd (hI n) (hI m)) := by
  refine ⟨isPoly_vadd _ _ (hI_poly n (by omega)) (hI_poly m (by omega)), fun σ hσ t => ?_⟩
  rw [famR_vadd]
  by_cases hs : σ = [1, 2, 4, 8]
  · rw [hs, identity_relabelling, identity_relabelling, famV_hI, famV_hI]
    have := sq_sum_ge_two ((t : Int) - (n : Int)) ((t : Int) - (m : Int)) (Or.inl (by omega))
    omega
  · have h1 := member_off_base σ hσ hs n hn t
    have h2 := member_off_base σ hσ hs m (by omega) t
    omega

theorem symmetric_family_not_finitely_axiomatised :
    ¬ ∃ rows : List LinRow, ∀ v : Nat → Int, InFamAll v ↔ (IsPoly v ∧ ∀ r, r ∈ rows → evalRow r v ≤ 0) := by
  intro ⟨rows, hrows⟩
  have hbad : ∀ i, ∃ r, r ∈ rows ∧ 0 < evalRow r (hI (2 * i + 2)) := by
    intro i
    apply exists_bad
    intro hall
    have hin := (hrows (hI (2 * i + 2))).mpr ⟨hI_poly (2 * i + 2) (by omega), hall⟩
    have h1 := hin.2 [1, 2, 4, 8] (by decide) (2 * i + 2)
    rw [identity_relabelling, famV_hI, Int.sub_self, Int.mul_zero, Int.sub_zero] at h1
    exact absurd h1 (by decide)
  let f : Nat → Nat := fun i => firstBad (hI (2 * i + 2)) rows
  have hf : ∀ i, i ≤ rows.length → f i < rows.length := fun i _ => (firstBad_spec _ rows (hbad i)).1
  obtain ⟨i, j, hij, _, hfe⟩ := pigeonhole rows.length f hf
  have hi := (firstBad_spec _ rows (hbad i)).2
  have hj := (firstBad_spec _ rows (hbad j)).2
  have hlen := (firstBad_spec _ rows (hbad i)).1
  have hfe' : firstBad (hI (2 * i + 2)) rows = firstBad (hI (2 * j + 2)) rows := hfe
  rw [← hfe'] at hj
  generalize hr : rows.getD (firstBad (hI (2 * i + 2)) rows) [] = r at hi hj
  have hrmem : r ∈ rows := by rw [← hr]; exact getD_mem rows _ hlen
  have hpair := pair_in_family_all (2 * i + 2) (2 * j + 2) (by omega) (by omega)
  have hall := ((hrows _).mp hpair).2 r hrmem
  rw [evalRow_vadd] at hall
  omega

end NonPolyhedralW11
