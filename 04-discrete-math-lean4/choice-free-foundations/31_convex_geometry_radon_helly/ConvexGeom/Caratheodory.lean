/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ConvexGeom/Caratheodory.lean
  Universal Caratheodory's Theorem for ALL dimensions d : Nat over Q^d.
  Constructive, choice-free, Init-only Lean 4.34.1.
-/
import ConvexGeom.Convexity

namespace ConvexGeom

/-- Constructive argmin of the ratio `w i / α i` over all indices with `0 < α i`. -/
theorem fin_argmin_ratio_pos :
    ∀ {n : Nat} (w α : Fin n → Q), (∃ i : Fin n, 0 < α i) →
      ∃ j0 : Fin n, 0 < α j0 ∧ ∀ i : Fin n, 0 < α i → w j0 / α j0 ≤ w i / α i := by
  intro n
  induction n with
  | zero =>
    intro _ _ ⟨i, _⟩
    exact i.elim0
  | succ n ih =>
    intro w α hex
    let wInit : Fin n → Q := fun i => w i.castSucc
    let αInit : Fin n → Q := fun i => α i.castSucc
    -- Check whether any index in `0 .. n-1` has `0 < αInit i`
    have hdec : (∃ i : Fin n, 0 < αInit i) ∨ (∀ i : Fin n, αInit i ≤ 0) := by
      have h : ∀ {m : Nat} (g : Fin m → Q), (∃ i, 0 < g i) ∨ (∀ i, g i ≤ 0) := by
        intro m
        induction m with
        | zero => intro _; exact Or.inr (fun i => i.elim0)
        | succ m ihm =>
          intro g
          by_cases hl : 0 < g (Fin.last m)
          · exact Or.inl ⟨Fin.last m, hl⟩
          · rcases ihm (fun i => g i.castSucc) with ⟨i, hi⟩ | hall
            · exact Or.inl ⟨i.castSucc, hi⟩
            · exact Or.inr (fun j => Q.finLastCases (Q.not_lt.mp hl) hall j)
      exact h αInit
    rcases hdec with hinit | hall_le
    · rcases ih wInit αInit hinit with ⟨j0, hj0_pos, hj0_min⟩
      by_cases hlast : 0 < α (Fin.last n)
      · by_cases hcmp : w (Fin.last n) / α (Fin.last n) ≤ w j0.castSucc / α j0.castSucc
        · refine ⟨Fin.last n, hlast, ?_⟩
          intro i hi
          exact Q.finLastCases (fun _ => Q.le_refl _) (fun i' hi' => Q.le_trans hcmp (hj0_min i' hi')) i hi
        · refine ⟨j0.castSucc, hj0_pos, ?_⟩
          intro i hi
          refine Q.finLastCases (fun _ => Q.le_of_lt (Q.not_le.mp hcmp)) (fun i' hi' => hj0_min i' hi') i hi
      · refine ⟨j0.castSucc, hj0_pos, ?_⟩
        intro i hi
        refine Q.finLastCases (fun hl => False.elim (hlast hl)) (fun i' hi' => hj0_min i' hi') i hi
    · -- No earlier index is positive, so `Fin.last n` must be positive
      rcases hex with ⟨i, hi⟩
      have hlast : 0 < α (Fin.last n) :=
        Q.finLastCases (fun hl => hl) (fun i' hi' => False.elim ((Q.not_lt.mpr (hall_le i')) hi')) i hi
      refine ⟨Fin.last n, hlast, ?_⟩
      intro k hk
      exact Q.finLastCases (fun _ => Q.le_refl _)
        (fun k' hk' => False.elim ((Q.not_lt.mpr (hall_le k')) hk')) k hk

/-- **Single Constructive Caratheodory Reduction Step**:
    Any convex combination of `k + 1 > d + 1` points in `Q^d` reduces constructively
    to a convex combination of `k` of those points (dropping one vertex via `Q.finSkip`). -/
theorem caratheodory_reduce_step (d k : Nat) (hk : d + 1 < k + 1)
    (p : Fin (k + 1) → Vec d) (w : Fin (k + 1) → Q) (hw : IsConvexWeights w) :
    ∃ (j0 : Fin (k + 1)) (w' : Fin k → Q),
      IsConvexWeights w' ∧
      Vec.vSum w' (fun i : Fin k => p (Q.finSkip j0 i)) = Vec.vSum w p := by
  -- Constructive affine dependence among the k + 1 > d + 1 points
  rcases Vec.exists_nonzero_affine_dep_ge d (k + 1) hk p with
    ⟨α, hposα, _, hsumα, hvsumα⟩
  -- Pick j0 minimizing w_i / α_i over {i | 0 < α_i}
  rcases fin_argmin_ratio_pos w α hposα with ⟨j0, hj0_pos, hj0_min⟩
  let t : Q := w j0 / α j0
  have ht_nonneg : 0 ≤ t := Q.div_nonneg (hw.1 j0) hj0_pos
  let u : Fin (k + 1) → Q := fun i => w i - t * α i
  have hu_j0 : u j0 = 0 := by
    change w j0 - (w j0 / α j0) * α j0 = 0
    rw [Q.div_mul_cancel (w j0) (Q.ne_of_gt hj0_pos), Q.sub_self]
  have hu_nonneg : ∀ i : Fin (k + 1), 0 ≤ u i := by
    intro i
    change 0 ≤ w i - t * α i
    apply Q.sub_nonneg.mpr
    by_cases hαi : 0 < α i
    · exact (Q.le_div_iff hαi).mp (hj0_min i hαi)
    · have hαle : α i ≤ 0 := Q.not_lt.mp hαi
      exact Q.le_trans (Q.mul_nonpos_of_nonneg_of_nonpos ht_nonneg hαle) (hw.1 i)
  have hu_sum : Q.sumFin u = 1 := by
    change Q.sumFin (fun i => w i - t * α i) = 1
    rw [Q.sumFin_sub, Q.sumFin_const_mul, hw.2, hsumα, Q.mul_zero, Q.sub_zero]
  have hu_vsum : Vec.vSum u p = Vec.vSum w p := by
    change Vec.vSum (fun i => w i - t * α i) p = Vec.vSum w p
    rw [Vec.vSum_sub_weights, Vec.vSum_smul_weights, hvsumα, Vec.vSmul_zero, Vec.vSub_zero_right]
  -- Drop vertex j0 where u j0 = 0
  let w' : Fin k → Q := fun i => u (Q.finSkip j0 i)
  refine ⟨j0, w', ⟨fun i => hu_nonneg (Q.finSkip j0 i), ?_⟩, ?_⟩
  · have hsplit := Q.sumFin_finSkip j0 u
    rw [hu_sum, hu_j0, Q.zero_add] at hsplit
    exact hsplit.symm
  · rw [← hu_vsum, Vec.vSum_finSkip_of_zero j0 u p hu_j0]

/-- **THEOREM 2 — Universal Caratheodory's Theorem (indexed finite family, ALL `d m : Nat`)**:
    Every point in the `Q`-convex hull of `m` points in `Q^d` is a rational convex
    combination of at most `d + 1` of those points. -/
theorem caratheodory_theorem_all_d (d : Nat) :
    ∀ (m : Nat) (p : Fin m → Vec d) (x : Vec d),
      InConvHull p x →
      ∃ (k : Nat), k ≤ d + 1 ∧
        ∃ (idx : Fin k → Fin m) (w : Fin k → Q),
          IsConvexWeights w ∧ Vec.vSum w (fun i => p (idx i)) = x := by
  intro m
  induction m with
  | zero =>
    intro p x ⟨w, hw, _⟩
    exact False.elim (Q.zero_ne_one hw.2)
  | succ m ih =>
    intro p x ⟨w, hw, hx⟩
    by_cases hle : m + 1 ≤ d + 1
    · exact ⟨m + 1, hle, id, w, hw, hx⟩
    · have hgt : d + 1 < m + 1 := by omega
      rcases caratheodory_reduce_step d m hgt p w hw with ⟨j0, w', hw', hv'⟩
      have hx' : InConvHull (fun i : Fin m => p (Q.finSkip j0 i)) x :=
        ⟨w', hw', hv'.trans hx⟩
      rcases ih (fun i : Fin m => p (Q.finSkip j0 i)) x hx' with
        ⟨k, hk, idx, wFinal, hwFinal, hvFinal⟩
      exact ⟨k, hk, fun i => Q.finSkip j0 (idx i), wFinal, hwFinal, hvFinal⟩

/-- **THEOREM 2 (Set Form) — Universal Caratheodory's Theorem for arbitrary `S ⊆ Q^d`**:
    `x ∈ conv_Q(S)` iff `x` is a rational convex combination of `k ≤ d + 1` points of `S`. -/
theorem caratheodory_set_all_d (d : Nat) (S : Vec d → Prop) (x : Vec d) :
    InConvHullSet S x ↔
      ∃ (k : Nat), k ≤ d + 1 ∧
        ∃ (q : Fin k → Vec d) (w : Fin k → Q),
          (∀ i : Fin k, S (q i)) ∧ IsConvexWeights w ∧ Vec.vSum w q = x := by
  constructor
  · intro ⟨m, p, w, hS, hw, hx⟩
    rcases caratheodory_theorem_all_d d m p x ⟨w, hw, hx⟩ with
      ⟨k, hk, idx, w', hw', hx'⟩
    exact ⟨k, hk, fun i => p (idx i), w', fun i => hS (idx i), hw', hx'⟩
  · intro ⟨k, _, q, w, hS, hw, hx⟩
    exact ⟨k, q, w, hS, hw, hx⟩

/-- **Exact `(d + 1)`-point form of Caratheodory's Theorem (all `d : Nat`)**:
    Every `x ∈ conv_Q(S)` is a convex combination of exactly `d + 1` points of `S`
    (allowing repetition with zero weight). -/
theorem caratheodory_exact_d_plus_1 (d : Nat) (S : Vec d → Prop) (x : Vec d)
    (hx : InConvHullSet S x) :
    ∃ (q : Fin (d + 1) → Vec d) (w : Fin (d + 1) → Q),
      (∀ i : Fin (d + 1), S (q i)) ∧ IsConvexWeights w ∧ Vec.vSum w q = x := by
  rcases (caratheodory_set_all_d d S x).mp hx with ⟨k, hk, q, w, hS, hw, hv⟩
  have hk_pos : 0 < k := isConvexWeights_pos_len hw
  let q0 : Vec d := q ⟨0, hk_pos⟩
  let qPad : Fin (d + 1) → Vec d := fun i =>
    if hi : i.val < k then q ⟨i.val, hi⟩ else q0
  let wPad : Fin (d + 1) → Q := fun i =>
    if hi : i.val < k then w ⟨i.val, hi⟩ else 0
  have hsum_pad : ∀ (n : Nat) (f : Fin k → Q) (hn : k ≤ n),
      Q.sumFin (fun i : Fin n => if hi : i.val < k then f ⟨i.val, hi⟩ else 0) = Q.sumFin f := by
    intro n
    induction n with
    | zero =>
      intro _ hn
      omega
    | succ n ihn =>
      intro f hn
      by_cases hkn : k ≤ n
      · rw [Q.sumFin_succ_last]
        have hlast_not : ¬ (n < k) := by omega
        simp only [Fin.val_last, hlast_not, dite_false, Q.add_zero]
        exact ihn f hkn
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        apply Q.sumFin_congr
        intro i
        simp only [i.isLt, dite_true]
  refine ⟨qPad, wPad, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i
    unfold qPad
    by_cases hi : i.val < k
    · simp only [hi, dite_true]
      exact hS ⟨i.val, hi⟩
    · simp only [hi, dite_false]
      exact hS ⟨0, hk_pos⟩
  · intro i
    unfold wPad
    by_cases hi : i.val < k
    · simp only [hi, dite_true]
      exact hw.1 ⟨i.val, hi⟩
    · simp only [hi, dite_false]
      exact Q.le_refl 0
  · exact (hsum_pad (d + 1) w hk).trans hw.2
  · rw [← hv]
    funext coord
    have hcoord : (fun i : Fin (d + 1) => wPad i * qPad i coord) =
        (fun i : Fin (d + 1) => if hi : i.val < k then w ⟨i.val, hi⟩ * q ⟨i.val, hi⟩ coord else 0) := by
      funext i
      unfold wPad qPad
      by_cases hi : i.val < k
      · simp only [hi, dite_true]
      · simp only [hi, dite_false, Q.zero_mul]
    change Q.sumFin (fun i : Fin (d + 1) => wPad i * qPad i coord) =
           Q.sumFin (fun i : Fin k => w i * q i coord)
    rw [hcoord]
    exact hsum_pad (d + 1) (fun i => w i * q i coord) hk

end ConvexGeom
