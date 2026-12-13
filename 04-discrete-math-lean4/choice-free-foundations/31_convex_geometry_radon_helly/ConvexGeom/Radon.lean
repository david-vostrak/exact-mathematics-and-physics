/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ConvexGeom/Radon.lean
  Universal Radon's Theorem for ALL dimensions d : Nat over Q^d.
  Constructive, choice-free, Init-only Lean 4.34.1.
-/
import ConvexGeom.Convexity

namespace ConvexGeom

/-- **THEOREM 1 (General Size) — Universal Radon's Theorem for any `n ≥ d + 2` points in `Q^d`**:
    Every indexed family `p : Fin n → Vec d` with `n ≥ d + 2` admits a constructive partition
    `side : Fin n → Bool` into two nonempty disjoint parts `I⁺ = {i | side i = true}` and
    `I⁻ = {i | side i = false}`, together with an explicit rational point `x ∈ Q^d` and
    normalized convex weights `wPos`, `wNeg` supported on `I⁺` and `I⁻` respectively such that
    `x = ∑ wPos_i p_i = ∑ wNeg_i p_i ∈ conv_Q(I⁺) ∩ conv_Q(I⁻)`. -/
theorem radon_theorem_ge (d n : Nat) (h : d + 2 ≤ n) (p : Fin n → Vec d) :
    ∃ (side : Fin n → Bool) (x : Vec d) (wPos wNeg : Fin n → Q),
      (∃ i : Fin n, side i = true) ∧
      (∃ j : Fin n, side j = false) ∧
      IsConvexWeights wPos ∧
      (∀ i : Fin n, side i = false → wPos i = 0) ∧
      Vec.vSum wPos p = x ∧
      IsConvexWeights wNeg ∧
      (∀ i : Fin n, side i = true → wNeg i = 0) ∧
      Vec.vSum wNeg p = x := by
  have hlt : d + 1 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self (d + 1)) h
  rcases Vec.exists_nonzero_affine_dep_ge d n hlt p with
    ⟨α, ⟨iPos, hiPos⟩, ⟨iNeg, hiNeg⟩, hsumα, hvsumα⟩
  let side : Fin n → Bool := fun i => decide (0 < α i)
  let αPos : Fin n → Q := fun i => if 0 < α i then α i else 0
  let αNeg : Fin n → Q := fun i => if 0 < α i then 0 else -α i
  have hdiff : ∀ i : Fin n, αPos i - αNeg i = α i := by
    intro i
    change (if 0 < α i then α i else 0) - (if 0 < α i then 0 else -α i) = α i
    by_cases hpos : 0 < α i
    · simp only [hpos, ite_true, Q.sub_zero]
    · simp only [hpos, ite_false, Q.zero_sub, Q.neg_neg]
  have hαPos_nonneg : ∀ i : Fin n, 0 ≤ αPos i := by
    intro i
    change 0 ≤ if 0 < α i then α i else 0
    by_cases hpos : 0 < α i
    · simp only [hpos, ite_true]
      exact Q.le_of_lt hpos
    · simp only [hpos, ite_false]
      exact Q.le_refl 0
  have hαNeg_nonneg : ∀ i : Fin n, 0 ≤ αNeg i := by
    intro i
    change 0 ≤ if 0 < α i then 0 else -α i
    by_cases hpos : 0 < α i
    · simp only [hpos, ite_true]
      exact Q.le_refl 0
    · simp only [hpos, ite_false]
      exact Q.neg_nonneg.mpr (Q.not_lt.mp hpos)
  let S : Q := Q.sumFin αPos
  have hS_pos : 0 < S := by
    refine Q.sumFin_pos_of_nonneg_exists_pos hαPos_nonneg ⟨iPos, ?_⟩
    change 0 < if 0 < α iPos then α iPos else 0
    simp only [hiPos, ite_true]
  have hS_ne : S ≠ 0 := Q.ne_of_gt hS_pos
  have hsum_eq : Q.sumFin αPos = Q.sumFin αNeg := by
    have hsub : Q.sumFin αPos - Q.sumFin αNeg = 0 := by
      rw [← Q.sumFin_sub]
      have hcongr : Q.sumFin (fun i => αPos i - αNeg i) = Q.sumFin α :=
        Q.sumFin_congr hdiff
      rw [hcongr, hsumα]
    have h1 := congrArg (· + Q.sumFin αNeg) hsub
    simpa only [Q.sub_add_cancel, Q.zero_add] using h1
  have hvsum_eq : Vec.vSum αPos p = Vec.vSum αNeg p := by
    apply (Vec.vSub_eq_vZero_iff _ _).mp
    rw [← Vec.vSum_sub_weights]
    have hcongr : Vec.vSum (fun i => αPos i - αNeg i) p = Vec.vSum α p :=
      Vec.vSum_congr_weights hdiff p
    rw [hcongr, hvsumα]
  let wPos : Fin n → Q := fun i => αPos i / S
  let wNeg : Fin n → Q := fun i => αNeg i / S
  let x : Vec d := Vec.vSum wPos p
  refine ⟨side, x, wPos, wNeg, ⟨iPos, ?_⟩, ⟨iNeg, ?_⟩, ⟨?_, ?_⟩, ?_, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- side iPos = true
    change decide (0 < α iPos) = true
    exact decide_eq_true hiPos
  · -- side iNeg = false
    change decide (0 < α iNeg) = false
    have hnot : ¬ (0 < α iNeg) := Q.not_lt.mpr (Q.le_of_lt hiNeg)
    exact decide_eq_false hnot
  · -- wPos ≥ 0
    intro i
    exact Q.div_nonneg (hαPos_nonneg i) hS_pos
  · -- ∑ wPos = 1
    change Q.sumFin (fun i => αPos i / S) = 1
    rw [Q.sumFin_div_const]
    exact Q.div_self hS_ne
  · -- side i = false → wPos i = 0
    intro i hfalse
    have hnot : ¬ (0 < α i) := of_decide_eq_false hfalse
    change (if 0 < α i then α i else 0) / S = 0
    simp only [hnot, ite_false, Q.zero_div]
  · -- wNeg ≥ 0
    intro i
    exact Q.div_nonneg (hαNeg_nonneg i) hS_pos
  · -- ∑ wNeg = 1
    change Q.sumFin (fun i => αNeg i / S) = 1
    rw [Q.sumFin_div_const, ← hsum_eq]
    exact Q.div_self hS_ne
  · -- side i = true → wNeg i = 0
    intro i htrue
    have hpos : 0 < α i := of_decide_eq_true htrue
    change (if 0 < α i then 0 else -α i) / S = 0
    simp only [hpos, ite_true, Q.zero_div]
  · -- Vec.vSum wNeg p = x
    change Vec.vSum (fun i => αNeg i / S) p = Vec.vSum (fun i => αPos i / S) p
    rw [Vec.vSum_div_weights, Vec.vSum_div_weights, hvsum_eq]

/-- **THEOREM 1 — Universal Radon's Theorem (all `d : Nat`, `d + 2` points in `Q^d`)**. -/
theorem radon_theorem_all_d (d : Nat) (p : Fin (d + 2) → Vec d) :
    ∃ (side : Fin (d + 2) → Bool) (x : Vec d) (wPos wNeg : Fin (d + 2) → Q),
      (∃ i : Fin (d + 2), side i = true) ∧
      (∃ j : Fin (d + 2), side j = false) ∧
      IsConvexWeights wPos ∧
      (∀ i : Fin (d + 2), side i = false → wPos i = 0) ∧
      Vec.vSum wPos p = x ∧
      IsConvexWeights wNeg ∧
      (∀ i : Fin (d + 2), side i = true → wNeg i = 0) ∧
      Vec.vSum wNeg p = x :=
  radon_theorem_ge d (d + 2) (Nat.le_refl (d + 2)) p

/-- Subset-intersection form of Radon's Theorem: `conv_Q(A) ∩ conv_Q(B)` is nonempty for a
    disjoint partition `A ⊔ B` of `Fin (d + 2)` into two nonempty parts. -/
theorem radon_disjoint_convHull_intersection_all_d (d : Nat) (p : Fin (d + 2) → Vec d) :
    ∃ (side : Fin (d + 2) → Bool) (x : Vec d),
      (∃ i : Fin (d + 2), side i = true) ∧
      (∃ j : Fin (d + 2), side j = false) ∧
      InConvHullSet (fun v => ∃ i : Fin (d + 2), side i = true ∧ p i = v) x ∧
      InConvHullSet (fun v => ∃ j : Fin (d + 2), side j = false ∧ p j = v) x := by
  rcases radon_theorem_all_d d p with
    ⟨side, x, wPos, wNeg, ⟨i0, hi0⟩, ⟨j0, hj0⟩, hwPos, hsuppPos, hxPos, hwNeg, hsuppNeg, hxNeg⟩
  refine ⟨side, x, ⟨i0, hi0⟩, ⟨j0, hj0⟩, ?_, ?_⟩
  · -- Replace zero-weight points outside I⁺ by p i0 (weight 0, leaves vSum unchanged)
    let qPos : Fin (d + 2) → Vec d := fun i => if side i = true then p i else p i0
    refine ⟨d + 2, qPos, wPos, ?_, hwPos, ?_⟩
    · intro i
      change ∃ k : Fin (d + 2), side k = true ∧ p k = (if side i = true then p i else p i0)
      by_cases hsi : side i = true
      · exact ⟨i, hsi, by simp [hsi]⟩
      · exact ⟨i0, hi0, by simp [hsi]⟩
    · rw [← hxPos]
      funext k
      apply Q.sumFin_congr
      intro i
      by_cases hsi : side i = true
      · simp [qPos, hsi]
      · have hsf : side i = false := Bool.eq_false_iff.mpr hsi
        rw [hsuppPos i hsf, Q.zero_mul, Q.zero_mul]
  · let qNeg : Fin (d + 2) → Vec d := fun i => if side i = false then p i else p j0
    refine ⟨d + 2, qNeg, wNeg, ?_, hwNeg, ?_⟩
    · intro i
      change ∃ k : Fin (d + 2), side k = false ∧ p k = (if side i = false then p i else p j0)
      by_cases hsi : side i = false
      · exact ⟨i, hsi, by simp [hsi]⟩
      · exact ⟨j0, hj0, by simp [hsi]⟩
    · rw [← hxNeg]
      funext k
      apply Q.sumFin_congr
      intro i
      by_cases hsi : side i = false
      · simp [qNeg, hsi]
      · have hst : side i = true := by
          cases h : side i
          · exact False.elim (hsi h)
          · rfl
        rw [hsuppNeg i hst, Q.zero_mul, Q.zero_mul]

end ConvexGeom
