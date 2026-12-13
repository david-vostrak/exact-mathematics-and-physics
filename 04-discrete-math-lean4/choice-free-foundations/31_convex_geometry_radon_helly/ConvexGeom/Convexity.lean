/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ConvexGeom/Convexity.lean
  Q-convexity, finite convex combinations, convex hulls, halfspaces,
  and support-aware closure of convex sets under arbitrary finite convex combinations.
  Init-only Lean 4.34.1: zero Mathlib, zero Real, zero Classical.choice, zero sorry.
-/
import ConvexGeom.LinAlg

namespace ConvexGeom

/-- Nonnegative rational weights summing to `1`. -/
def IsConvexWeights {m : Nat} (w : Fin m → Q) : Prop :=
  (∀ i : Fin m, 0 ≤ w i) ∧ Q.sumFin w = 1

/-- Membership in the `Q`-convex hull of an indexed finite family of `m` points in `Q^d`. -/
def InConvHull {m d : Nat} (p : Fin m → Vec d) (x : Vec d) : Prop :=
  ∃ w : Fin m → Q, IsConvexWeights w ∧ Vec.vSum w p = x

/-- Membership in the `Q`-convex hull of an arbitrary subset `S ⊆ Q^d`. -/
def InConvHullSet {d : Nat} (S : Vec d → Prop) (x : Vec d) : Prop :=
  ∃ (m : Nat) (p : Fin m → Vec d) (w : Fin m → Q),
    (∀ i : Fin m, S (p i)) ∧ IsConvexWeights w ∧ Vec.vSum w p = x

/-- A subset `C ⊆ Q^d` is `Q`-convex if it is closed under all rational 2-point convex combinations. -/
def IsConvex {d : Nat} (C : Vec d → Prop) : Prop :=
  ∀ (x y : Vec d) (t : Q), C x → C y → 0 ≤ t → t ≤ 1 →
    C (Vec.vAdd (Vec.vSmul t x) (Vec.vSmul (1 - t) y))

theorem isConvexWeights_pos_len {m : Nat} {w : Fin m → Q} (hw : IsConvexWeights w) : 0 < m := by
  cases m with
  | zero =>
    exact False.elim (Q.zero_ne_one hw.2)
  | succ m => exact Nat.zero_lt_succ m

/-- **Support-aware closure of `Q`-convex sets under arbitrary finite convex combinations**.
    Crucially, only vertices with nonzero weight `w i ≠ 0` are required to belong to `C`. -/
theorem isConvex_closed_under_convComb_support {d : Nat} {C : Vec d → Prop} (hC : IsConvex C) :
    ∀ {m : Nat} (p : Fin m → Vec d) (w : Fin m → Q),
      IsConvexWeights w → (∀ i : Fin m, w i ≠ 0 → C (p i)) → C (Vec.vSum w p) := by
  intro m
  induction m with
  | zero =>
    intro p w hw _
    exact False.elim (Q.zero_ne_one hw.2)
  | succ m ih =>
    intro p w hw hmem
    let a : Q := w (Fin.last m)
    let w' : Fin m → Q := fun i => w i.castSucc
    let p' : Fin m → Vec d := fun i => p i.castSucc
    have ha_nonneg : 0 ≤ a := hw.1 (Fin.last m)
    have hsum_split : Q.sumFin w' + a = 1 := hw.2
    have hw'_nonneg : ∀ i : Fin m, 0 ≤ w' i := fun i => hw.1 i.castSucc
    have hsum'_nonneg : 0 ≤ Q.sumFin w' := Q.sumFin_nonneg hw'_nonneg
    have hsum'_eq : Q.sumFin w' = 1 - a := by
      have h1 := congrArg (· - a) hsum_split
      simpa only [Q.add_sub_cancel] using h1
    by_cases ha0 : a = 0
    · -- Last weight is 0: drop it and apply IH
      have hsum'1 : Q.sumFin w' = 1 := by
        rw [hsum'_eq, ha0, Q.sub_zero]
      have hveq : Vec.vSum w p = Vec.vSum w' p' := by
        rw [Vec.vSum_succ_last]
        funext k
        change Vec.vSum w' p' k + a * p (Fin.last m) k = Vec.vSum w' p' k
        rw [ha0, Q.zero_mul, Q.add_zero]
      rw [hveq]
      exact ih p' w' ⟨hw'_nonneg, hsum'1⟩ (fun i hi => hmem i.castSucc hi)
    · by_cases ha1 : a = 1
      · -- Last weight is 1: all preceding weights are 0
        have hsum'0 : Q.sumFin w' = 0 := by
          rw [hsum'_eq, ha1, Q.sub_self]
        have hw'0 : ∀ i : Fin m, w' i = 0 := Q.eq_zero_of_nonneg_sum_zero hw'_nonneg hsum'0
        have hveq : Vec.vSum w p = p (Fin.last m) := by
          rw [Vec.vSum_succ_last]
          funext k
          change Q.sumFin (fun i : Fin m => w' i * p' i k) + a * p (Fin.last m) k = p (Fin.last m) k
          have hz : Q.sumFin (fun i : Fin m => w' i * p' i k) = Q.sumFin (fun _ : Fin m => (0 : Q)) :=
            Q.sumFin_congr (fun i => by rw [hw'0 i, Q.zero_mul])
          rw [hz, Q.sumFin_zero, Q.zero_add, ha1, Q.one_mul]
        rw [hveq]
        exact hmem (Fin.last m) ha0
      · -- Strictly interior weight: 0 < a < 1, normalize prefix by s = 1 - a > 0
        have ha_le_one : a ≤ 1 := Q.sub_nonneg.mp (hsum'_eq ▸ hsum'_nonneg)
        have ha_lt_one : a < 1 := Q.lt_of_le_of_ne ha_le_one ha1
        have hs_pos : 0 < 1 - a := Q.sub_pos.mpr ha_lt_one
        have hs_ne : 1 - a ≠ 0 := Q.ne_of_gt hs_pos
        let u : Fin m → Q := fun i => w' i / (1 - a)
        have hu_nonneg : ∀ i : Fin m, 0 ≤ u i := fun i => Q.div_nonneg (hw'_nonneg i) hs_pos
        have hu_sum : Q.sumFin u = 1 := by
          change Q.sumFin (fun i => w' i / (1 - a)) = 1
          rw [Q.sumFin_div_const, hsum'_eq, Q.div_self hs_ne]
        have hu_mem : ∀ i : Fin m, u i ≠ 0 → C (p' i) := by
          intro i hui
          apply hmem i.castSucc
          intro hw0
          apply hui
          change w i.castSucc / (1 - a) = 0
          rw [hw0, Q.zero_div]
        have hCy : C (Vec.vSum u p') := ih p' u ⟨hu_nonneg, hu_sum⟩ hu_mem
        have hCp : C (p (Fin.last m)) := hmem (Fin.last m) ha0
        have hdecomp : Vec.vSum w p = Vec.vAdd (Vec.vSmul a (p (Fin.last m)))
            (Vec.vSmul (1 - a) (Vec.vSum u p')) := by
          rw [Vec.vSum_succ_last]
          funext k
          change Vec.vSum w' p' k + a * p (Fin.last m) k =
                 a * p (Fin.last m) k + (1 - a) * Vec.vSum u p' k
          rw [Q.add_comm]
          congr 1
          unfold Vec.vSum
          rw [← Q.sumFin_const_mul]
          apply Q.sumFin_congr
          intro i
          change w' i * p' i k = (1 - a) * ((w' i / (1 - a)) * p' i k)
          rw [← Q.mul_assoc, Q.mul_comm (1 - a) (w' i / (1 - a)), Q.div_mul_cancel _ hs_ne]
        rw [hdecomp]
        exact hC (p (Fin.last m)) (Vec.vSum u p') a hCp hCy ha_nonneg ha_le_one

/-- Standard closure of `Q`-convex sets under finite convex combinations. -/
theorem isConvex_closed_under_convComb {d m : Nat} {C : Vec d → Prop} (hC : IsConvex C)
    (p : Fin m → Vec d) (w : Fin m → Q) (hw : IsConvexWeights w)
    (hmem : ∀ i : Fin m, C (p i)) : C (Vec.vSum w p) :=
  isConvex_closed_under_convComb_support hC p w hw (fun i _ => hmem i)

/-- Every convex set containing `p_0, ..., p_{m-1}` contains `InConvHull p`. -/
theorem inConvHull_subset_of_isConvex {d m : Nat} {C : Vec d → Prop} (hC : IsConvex C)
    (p : Fin m → Vec d) (hmem : ∀ i : Fin m, C (p i)) {x : Vec d} (hx : InConvHull p x) : C x := by
  rcases hx with ⟨w, hw, rfl⟩
  exact isConvex_closed_under_convComb hC p w hw hmem

/-- Closed halfspaces `{x | a · x ≤ b}` are `Q`-convex. -/
theorem isConvex_halfspace_le {d : Nat} (a : Vec d) (b : Q) :
    IsConvex (fun x : Vec d => Vec.vDot a x ≤ b) := by
  intro x y t hx hy ht0 ht1
  rw [Vec.vDot_add_right, Vec.vDot_smul_right, Vec.vDot_smul_right]
  have h1 : t * Vec.vDot a x ≤ t * b := Q.mul_le_mul_of_nonneg_left hx ht0
  have h2 : (1 - t) * Vec.vDot a y ≤ (1 - t) * b :=
    Q.mul_le_mul_of_nonneg_left hy (Q.sub_nonneg.mpr ht1)
  have h3 := Q.add_le_add h1 h2
  have hrhs : t * b + (1 - t) * b = b := by
    rw [← Q.right_distrib, Q.add_comm t (1 - t), Q.sub_add_cancel, Q.one_mul]
  rwa [hrhs] at h3

/-- Closed upper halfspaces `{x | b ≤ a · x}` are `Q`-convex. -/
theorem isConvex_halfspace_ge {d : Nat} (a : Vec d) (b : Q) :
    IsConvex (fun x : Vec d => b ≤ Vec.vDot a x) := by
  intro x y t hx hy ht0 ht1
  rw [Vec.vDot_add_right, Vec.vDot_smul_right, Vec.vDot_smul_right]
  have h1 : t * b ≤ t * Vec.vDot a x := Q.mul_le_mul_of_nonneg_left hx ht0
  have h2 : (1 - t) * b ≤ (1 - t) * Vec.vDot a y :=
    Q.mul_le_mul_of_nonneg_left hy (Q.sub_nonneg.mpr ht1)
  have h3 := Q.add_le_add h1 h2
  have hlhs : t * b + (1 - t) * b = b := by
    rw [← Q.right_distrib, Q.add_comm t (1 - t), Q.sub_add_cancel, Q.one_mul]
  rwa [hlhs] at h3

/-- Arbitrary intersection of `Q`-convex sets is `Q`-convex. -/
theorem isConvex_iInter {d : Nat} {ι : Type} (F : ι → Vec d → Prop)
    (hF : ∀ i, IsConvex (F i)) : IsConvex (fun x => ∀ i, F i x) :=
  fun x y t hx hy ht0 ht1 i => hF i x y t (hx i) (hy i) ht0 ht1

/-- Convex hull of a finite family is `Q`-convex. -/
theorem isConvex_inConvHull {m d : Nat} (p : Fin m → Vec d) : IsConvex (InConvHull p) := by
  intro x y t hx hy ht0 ht1
  rcases hx with ⟨wx, hwx, rfl⟩
  rcases hy with ⟨wy, hwy, rfl⟩
  let w : Fin m → Q := fun i => t * wx i + (1 - t) * wy i
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact Q.add_nonneg (Q.mul_nonneg ht0 (hwx.1 i))
      (Q.mul_nonneg (Q.sub_nonneg.mpr ht1) (hwy.1 i))
  · change Q.sumFin (fun i => t * wx i + (1 - t) * wy i) = 1
    rw [Q.sumFin_add, Q.sumFin_const_mul, Q.sumFin_const_mul, hwx.2, hwy.2,
        Q.mul_one, Q.mul_one, Q.add_comm t (1 - t), Q.sub_add_cancel]
  · change Vec.vSum (fun i => t * wx i + (1 - t) * wy i) p =
           Vec.vAdd (Vec.vSmul t (Vec.vSum wx p)) (Vec.vSmul (1 - t) (Vec.vSum wy p))
    rw [Vec.vSum_add_weights, Vec.vSum_smul_weights, Vec.vSum_smul_weights]

end ConvexGeom
