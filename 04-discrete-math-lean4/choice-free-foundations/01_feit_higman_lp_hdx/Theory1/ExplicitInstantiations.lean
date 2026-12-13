/-
SPDX-License-Identifier: Apache-2.0

First-Principles Zero-Axiom Instantiations of Theorem Track B:
1. Complete 2-Complex `K_n^{(2)}` (`n >= 4`) for ALL `q >= 1` and ALL `c = cn / cd > 0`:
   - Exact link `q`-Poincare constant `(n - 2) / (n - 1)` for EVERY `RatQMetric q V`
   - Exact zero-loss multiplicative `q`-Poincare transfer: `gamma_global^(q) <= (n - 1) / n`
   - Universal `(q, c)`-harmonic fixed-point rigidity for ALL `q >= 1, c > 0`
   - Explicit `L_4` (`q = 4, c = 1/3`) barycentric spectral gap `55 / 87808` on `Delta_4 = K_5^{(2)}`
2. Complete Tripartite 2-Complex `K_{m,m,m}^{(2)}` (`m >= 1`, links `K_{m,m}`) for ALL
   2-uniformly convex Banach/metric spaces (`L_p` & Schatten `S_p`, `1 < p <= 2`, `c = p - 1`):
   - First-principles 4-cycle proof of `gamma_link^(2)(K_{m,m}) <= (5*cd + cn) / (2*(cd + cn))`
   - Unconditional `L_p / S_p` harmonic rigidity whenever `cd*(5*cd + cn) < 2*(cd + cn)^2`
     (i.e. ALL `L_p` & Schatten `S_p` with `p > (1 + sqrt(33))/4 ~ 1.68614`!)
   - Explicit `L_{7/4} / S_{7/4}` (`c = 3/4`) uniform barycentric spectral gap `>= 4 / 2303`!

Zero axioms: 0 Classical.choice, 0 propext, 0 Quot.sound, 0 sorryAx, 0 Mathlib.
-/

import Theory1.Core
import Theory1.UniformConvexHDX

namespace Theory1.ExplicitInstantiations

open Theory1.Core
open Theory1.UniformConvexHDX

/-! ## 1. Helper Sums for Indicator Functions (Zero Axioms) -/

private theorem zOfNat_zero_mul (a : Z) : zOfNat 0 * a = zZero := zZero_mul a
private theorem zOfNat_one_mul (a : Z) : zOfNat 1 * a = a := zOne_mul a
private theorem n_add_zero (a : Nat) : a + 0 = a := rfl

private theorem sumNat_single (n k : Nat) (hk : k < n) (c : Nat) :
    sumNat n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    rw [sumNat_succ]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt => rw [ih hlt, z_ite_neg (Nat.ne_of_gt hlt), n_add_zero]
    | inr heq =>
      subst heq
      rw [sumNat_eq_zero (fun i hi => z_ite_neg (Nat.ne_of_lt hi)), z_ite_pos rfl, n_zero_add]

theorem sumNat_ne_const (n k : Nat) (hk : k < n) (c : Nat) :
    sumNat n (fun i => if i = k then 0 else c) = (n - 1) * c := by
  have hsplit : sumNat n (fun i => if i = k then 0 else c) + c = n * c := by
    have h1 : sumNat n (fun i => (if i = k then 0 else c) + (if i = k then c else 0)) = n * c := by
      rw [← sumNat_const n c]
      apply sumNat_congr; intro i _
      by_cases h : i = k
      · rw [z_ite_pos h, z_ite_pos h, n_zero_add]
      · rw [z_ite_neg h, z_ite_neg h, n_add_zero]
    rw [sumNat_add, sumNat_single n k hk c] at h1
    exact h1
  have h1le : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have hn : n * c = (n - 1) * c + c := by
    have hsub := n_sub_add_cancel_of_le h1le
    conv => lhs; rw [← hsub]
    rw [n_add_mul (n - 1) 1 c, n_one_mul]
  rw [hn] at hsplit
  exact n_add_right_cancel hsplit

theorem sumNat_ne2_const (n u v : Nat) (hu : u < n) (hv : v < n) (huv : u ≠ v) (c : Nat) :
    sumNat n (fun w => if w ≠ u ∧ w ≠ v then c else 0) = (n - 2) * c := by
  have hsplit : sumNat n (fun w => if w ≠ u ∧ w ≠ v then c else 0) + c + c = n * c := by
    have h1 : sumNat n (fun w => (if w ≠ u ∧ w ≠ v then c else 0) + ((if w = u then c else 0) + (if w = v then c else 0))) = n * c := by
      rw [← sumNat_const n c]
      apply sumNat_congr; intro w _
      by_cases hwu : w = u
      · have hne : ¬(w ≠ u ∧ w ≠ v) := fun h => h.1 hwu
        have hwv : w ≠ v := fun h => huv (hwu.symm.trans h)
        rw [z_ite_neg hne, z_ite_pos hwu, z_ite_neg hwv, n_zero_add, n_add_zero]
      · by_cases hwv : w = v
        · have hne : ¬(w ≠ u ∧ w ≠ v) := fun h => h.2 hwv
          rw [z_ite_neg hne, z_ite_neg hwu, z_ite_pos hwv, n_zero_add, n_zero_add]
        · rw [z_ite_pos ⟨hwu, hwv⟩, z_ite_neg hwu, z_ite_neg hwv, n_add_zero]
    rw [sumNat_add, sumNat_add, sumNat_single n u hu c, sumNat_single n v hv c, ← n_add_assoc] at h1
    exact h1
  have h2le : 2 ≤ n := by
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero u hu)
    | succ n' =>
      cases n' with
      | zero =>
        have hu0 : u = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hu)
        have hv0 : v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hv)
        exact False.elim (huv (hu0.trans hv0.symm))
      | succ n'' => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n''))
  have hn : n * c = (n - 2) * c + c + c := by
    have hsub := n_sub_add_cancel_of_le h2le
    conv => lhs; rw [← hsub]
    rw [n_add_mul (n - 2) 2 c, n_succ_mul 1 c, n_one_mul, ← n_add_assoc]
  rw [hn] at hsplit
  exact n_add_right_cancel (n_add_right_cancel hsplit)

/-! ## 2. Complete 2-Complex `K_n^{(2)}` (`n >= 4`) for ALL `q >= 1` and ALL `c > 0` -/

def completeW (u v w : Nat) : Nat :=
  if u ≠ v ∧ v ≠ w ∧ u ≠ w then 1 else 0

theorem completeW_m1 (n u v : Nat) (hu : u < n) (hv : v < n) :
    sumNat n (fun w => completeW u v w) = if u = v then 0 else n - 2 := by
  by_cases huv : u = v
  · rw [z_ite_pos huv]
    exact sumNat_eq_zero (fun w _ => by unfold completeW; exact z_ite_neg (fun h => h.1 huv))
  · rw [z_ite_neg huv]
    have hcongr : sumNat n (fun w => completeW u v w) = sumNat n (fun w => if w ≠ u ∧ w ≠ v then 1 else 0) := by
      apply sumNat_congr; intro w _
      unfold completeW
      by_cases h1 : w ≠ u ∧ w ≠ v
      · have hp : u ≠ v ∧ v ≠ w ∧ u ≠ w := ⟨huv, fun h => h1.2 h.symm, fun h => h1.1 h.symm⟩
        rw [z_ite_pos hp, z_ite_pos h1]
      · have hnp : ¬(u ≠ v ∧ v ≠ w ∧ u ≠ w) := fun h => h1 ⟨fun e => h.2.2 e.symm, fun e => h.2.1 e.symm⟩
        rw [z_ite_neg hnp, z_ite_neg h1]
    rw [hcongr, sumNat_ne2_const n u v hu hv huv 1, n_mul_one]

theorem completeW_m0 (n v : Nat) (hv : v < n) :
    sumNat n (fun u => sumNat n (fun w => completeW v u w)) = (n - 1) * (n - 2) := by
  have hcongr : sumNat n (fun u => sumNat n (fun w => completeW v u w)) =
      sumNat n (fun u => if u = v then 0 else n - 2) := by
    apply sumNat_congr; intro u hu
    rw [completeW_m1 n v u hv hu]
    by_cases h : v = u
    · rw [z_ite_pos h, z_ite_pos h.symm]
    · rw [z_ite_neg h, z_ite_neg (fun e => h e.symm)]
  rw [hcongr, sumNat_ne_const n v hv (n - 2)]

def complete2Complex (n : Nat) (hn : 4 ≤ n) : Pure2Complex where
  n := n
  n_pos := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn
  W := completeW
  W_sym_12 := fun u v w _ _ _ => by
    unfold completeW
    by_cases h : u ≠ v ∧ v ≠ w ∧ u ≠ w
    · rw [z_ite_pos h, z_ite_pos ⟨fun e => h.1 e.symm, h.2.2, h.2.1⟩]
    · rw [z_ite_neg h, z_ite_neg (fun h' => h ⟨fun e => h'.1 e.symm, h'.2.2, h'.2.1⟩)]
  W_sym_23 := fun u v w _ _ _ => by
    unfold completeW
    by_cases h : u ≠ v ∧ v ≠ w ∧ u ≠ w
    · rw [z_ite_pos h, z_ite_pos ⟨h.2.2, fun e => h.2.1 e.symm, h.1⟩]
    · rw [z_ite_neg h, z_ite_neg (fun h' => h ⟨h'.2.2, fun e => h'.2.1 e.symm, h'.1⟩)]
  W_diag := fun u v _ _ => by unfold completeW; exact z_ite_neg (fun h => h.1 rfl)
  m0_pos := fun v hv => by
    rw [completeW_m0 n v hv]
    have h1 : 0 < n - 1 := by
      rcases n_exists_add_of_le hn with ⟨d, hd⟩
      rw [← hd, n_add_comm 4 d]; change 0 < (d + 3 + 1) - 1; rw [n_add_sub_cancel]; exact Nat.zero_lt_succ _
    have h2 : 0 < n - 2 := by
      rcases n_exists_add_of_le hn with ⟨d, hd⟩
      rw [← hd, n_add_comm 4 d]; change 0 < (d + 2 + 2) - 2; rw [n_add_sub_cancel]; exact Nat.zero_lt_succ _
    exact n_mul_pos h1 h2

/-- **EXACT LINK `q`-POINCARE CONSTANT ON `K_n^{(2)}` FOR EVERY `q >= 1` AND EVERY `RatQMetric q V`:**
    `gamma_link^(q)(K_{n-1}) = (n - 2) / (n - 1)` (with EXACT equality!). -/
theorem complete2Complex_link_q_poincare {q : Nat} {V : Type} (n : Nat) (hn : 4 ≤ n)
    (M : RatQMetric q V) (f : Nat → V) :
    LinkQPoincare (complete2Complex n hn) M f (n - 2) (n - 1) := by
  intro v hv
  let X := complete2Complex n hn
  rcases qScaled_clear_qmat n M f with ⟨K, hK, D, hD, _, _⟩
  have hD_diag : ∀ u, u < n → zEq (D u u) zZero := fun u hu =>
    qScaled_eq_of_qEq (hD u u hu hu) (qScaled_zero K) (M.dq_self (f u))
  have hpv_sc : qScaled K (qLinkPairVar X M v f)
      (sumZ n (fun u => sumZ n (fun w => zOfNat (m1 X v u * m1 X v w) * D u w))) :=
    qScaled_qSum K n _ _ (fun u hu => qScaled_qSum K n _ _ (fun w hw => qScaled_smul _ (hD u w hu hw)))
  have hle_sc : qScaled K (qTwoLinkEnergy X M v f)
      (sumZ n (fun u => sumZ n (fun w => zOfNat (completeW v u w) * D u w))) :=
    qScaled_qSum K n _ _ (fun u hu => qScaled_qSum K n _ _ (fun w hw => qScaled_smul _ (hD u w hu hw)))
  apply qLe_of_qScaled hK (qScaled_smul (zOfNat (n - 1)) hpv_sc) (qScaled_smul (zOfNat ((n - 2) * m0 X v)) hle_sc)
  have hm0 : m0 X v = (n - 1) * (n - 2) := completeW_m0 n v hv
  rw [hm0, ← sumZ_mul_left, ← sumZ_mul_left]
  apply zLe_of_zEq
  apply sumZ_zEq_congr; intro u hu
  rw [← sumZ_mul_left, ← sumZ_mul_left]
  apply sumZ_zEq_congr; intro w hw
  have hm1_vu : m1 X v u = if v = u then 0 else n - 2 := completeW_m1 n v u hv hu
  have hm1_vw : m1 X v w = if v = w then 0 else n - 2 := completeW_m1 n v w hv hw
  rw [hm1_vu, hm1_vw]
  by_cases hvu : v = u
  · rw [z_ite_pos hvu, n_zero_mul, zOfNat_zero_mul, zMul_zero]
    have hW0 : completeW v u w = 0 := by unfold completeW; exact z_ite_neg (fun h => h.1 hvu)
    rw [hW0, zOfNat_zero_mul, zMul_zero]; exact zEq_refl zZero
  · by_cases hvw : v = w
    · rw [z_ite_pos hvw, n_mul_zero, zOfNat_zero_mul, zMul_zero]
      have hW0 : completeW v u w = 0 := by unfold completeW; exact z_ite_neg (fun h => h.2.2 hvw)
      rw [hW0, zOfNat_zero_mul, zMul_zero]; exact zEq_refl zZero
    · rw [z_ite_neg hvu, z_ite_neg hvw]
      by_cases huw : u = w
      · subst huw
        have hW0 : completeW v u u = 0 := by unfold completeW; exact z_ite_neg (fun h => h.2.1 rfl)
        rw [hW0, zOfNat_zero_mul, zMul_zero]
        have h0 := zEq_mul_left_congr (zOfNat (n - 1)) (zEq_mul_left_congr (zOfNat ((n - 2) * (n - 2))) (hD_diag u hu))
        rw [zMul_zero, zMul_zero] at h0; exact h0
      · have hW1 : completeW v u w = 1 := by unfold completeW; exact z_ite_pos ⟨hvu, huw, hvw⟩
        rw [hW1, zOfNat_one_mul, ← zMul_assoc, ← zOfNat_mul]
        apply zEq_of_eq; apply congrArg (· * D u w); apply congrArg zOfNat
        rw [n_mul_comm (n - 1) ((n - 2) * (n - 2)), n_mul_right_comm (n - 2) (n - 2) (n - 1),
            n_mul_assoc (n - 2) (n - 1) (n - 2)]

/-- **EXACT ZERO-LOSS GLOBAL `q`-POINCARE ON `K_n^{(2)}` FOR ALL `q >= 1` (`gamma_global = (n - 1)/n`):**
    Combines `complete2Complex_link_q_poincare` with `q_multiplicative_poincare_transfer`! -/
theorem complete2Complex_global_q_poincare_sharp {q : Nat} {V : Type} (n : Nat) (hn : 4 ≤ n)
    (M : RatQMetric q V) (f : Nat → V) :
    qLe (qSmulNat n (qGlobalAllPairsEnergy (complete2Complex n hn) M f))
        (qSmulNat ((n - 1) * Mtot (complete2Complex n hn)) (qTwoEdgeEnergy (complete2Complex n hn) M f)) := by
  let X := complete2Complex n hn
  rcases qScaled_clear_qmat n M f with ⟨K, hK, D, hD, _, _⟩
  have hD_diag : ∀ u, u < n → zEq (D u u) zZero := fun u hu =>
    qScaled_eq_of_qEq (hD u u hu hu) (qScaled_zero K) (M.dq_self (f u))
  have hG_sc : qScaled K (qGlobalAllPairsEnergy X M f)
      (sumZ n (fun u => sumZ n (fun w => zOfNat (m0 X u * m0 X w) * D u w))) :=
    qScaled_qSum K n _ _ (fun u hu => qScaled_qSum K n _ _ (fun w hw => qScaled_smul _ (hD u w hu hw)))
  have hE_sc : qScaled K (qTwoEdgeEnergy X M f)
      (sumZ n (fun u => sumZ n (fun w => zOfNat (m1 X u w) * D u w))) :=
    qScaled_qSum K n _ _ (fun u hu => qScaled_qSum K n _ _ (fun w hw => qScaled_smul _ (hD u w hu hw)))
  apply qLe_of_qScaled hK (qScaled_smul (zOfNat n) hG_sc) (qScaled_smul (zOfNat ((n - 1) * Mtot X)) hE_sc)
  have hMtot : Mtot X = n * ((n - 1) * (n - 2)) := by
    unfold Mtot m0 m1
    change sumNat n (fun v => sumNat n (fun u => sumNat n (fun w => completeW v u w))) = _
    rw [sumNat_congr (fun v hv => completeW_m0 n v hv), sumNat_const]
  rw [hMtot, ← sumZ_mul_left, ← sumZ_mul_left]
  apply zLe_of_zEq
  apply sumZ_zEq_congr; intro u hu
  rw [← sumZ_mul_left, ← sumZ_mul_left]
  apply sumZ_zEq_congr; intro w hw
  have hm0u : m0 X u = (n - 1) * (n - 2) := completeW_m0 n u hu
  have hm0w : m0 X w = (n - 1) * (n - 2) := completeW_m0 n w hw
  have hm1uw : m1 X u w = if u = w then 0 else n - 2 := completeW_m1 n u w hu hw
  rw [hm0u, hm0w, hm1uw]
  by_cases huw : u = w
  · subst huw; rw [z_ite_pos rfl, zOfNat_zero_mul, zMul_zero]
    have h0 := zEq_mul_left_congr (zOfNat n) (zEq_mul_left_congr (zOfNat (((n - 1) * (n - 2)) * ((n - 1) * (n - 2)))) (hD_diag u hu))
    rw [zMul_zero, zMul_zero] at h0; exact h0
  · rw [z_ite_neg huw, ← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul]
    apply zEq_of_eq; apply congrArg (· * D u w); apply congrArg zOfNat
    -- LHS: n * (((n-1)*(n-2)) * ((n-1)*(n-2))), RHS: (n-1) * (n * ((n-1)*(n-2))) * (n-2)
    rw [← n_mul_assoc (n - 1) n ((n - 1) * (n - 2)), n_mul_comm (n - 1) n,
        n_mul_assoc n (n - 1) ((n - 1) * (n - 2)), n_mul_assoc n ((n - 1) * ((n - 1) * (n - 2))) (n - 2)]
    apply congrArg (n * ·)
    rw [n_mul_assoc (n - 1) ((n - 1) * (n - 2)) (n - 2), n_mul_comm ((n - 1) * (n - 2)) (n - 2),
        ← n_mul_assoc (n - 1) (n - 2) ((n - 1) * (n - 2))]

/-- **UNIVERSAL `L_p / S_p` HARMONIC FIXED-POINT RIGIDITY ON `K_n^{(2)}` (`n >= 4`) FOR ALL `q >= 1`, ALL `c > 0`!** -/
theorem complete2Complex_q_harmonic_rigidity {q : Nat} {V : Type} (n : Nat) (hn : 4 ≤ n)
    (M : RatQMetric q V) (f b : Nat → V) (cn cd : Nat) (hcn : 0 < cn) (hcd : 0 < cd)
    (hbary : ∀ v, v < n → IsQLinkBarycenter (complete2Complex n hn) M cn cd f v (b v))
    (hharm : ∀ v, v < n → qEq (M.dq (f v) (b v)) qZero) :
    ∀ u w, u < n → w < n → u ≠ w → qEq (M.dq (f u) (f w)) qZero := by
  have hlt : (n - 2) * cd < (n - 1) * (cd + cn) := by
    have h1 : n - 2 < n - 1 := by
      rcases n_exists_add_of_le hn with ⟨d, hd⟩
      rw [← hd, n_add_comm 4 d]
      change (d + 2 + 2) - 2 < (d + 3 + 1) - 1
      rw [n_add_sub_cancel, n_add_sub_cancel]; exact Nat.lt_succ_self (d + 2)
    have hA : (n - 2) * cd < (n - 1) * cd := n_mul_lt_mul_of_pos_right h1 hcd
    have hB : (n - 1) * cd < (n - 1) * (cd + cn) := by
      have hpos_n1 : 0 < n - 1 := Nat.lt_of_le_of_lt (Nat.zero_le (n - 2)) h1
      exact n_mul_lt_mul_of_pos_left (n_add_lt_add_left hcn cd) hpos_n1
    exact Nat.lt_trans hA hB
  have hrig := q_unif_convex_harmonic_rigidity (complete2Complex n hn) M f b cn cd (n - 2) (n - 1) hcd hlt
    (complete2Complex_link_q_poincare n hn M f) hbary hharm
  intro u w hu hw huv
  have hm1_pos : 0 < m1 (complete2Complex n hn) u w := by
    unfold m1; change 0 < sumNat n (fun x => completeW u w x)
    rw [completeW_m1 n u w hu hw, z_ite_neg huv]
    rcases n_exists_add_of_le hn with ⟨d, hd⟩
    rw [← hd, n_add_comm 4 d]; change 0 < (d + 2 + 2) - 2; rw [n_add_sub_cancel]; exact Nat.zero_lt_succ _
  exact hrig u w hu hw hm1_pos

/-- **EXPLICIT `L_4` (`q = 4, c = 1/3`) BARYCENTRIC SPECTRAL GAP ON `Delta_4 = K_5^{(2)}`:**
    With `q = 4`, sharp `L_4` barycenter constant `c = 1/3` (`cn = 1, cd = 3`), `r = 7, s = 1` (`t = 7/8`):
      `55 * qTwoEdgeEnergy(f) <= 175616 * qBaryDisplacement(f, b)`,
    equivalently `D^4(f, b) >= (55 / 87808) * E_P^(4)(f)`! -/
theorem delta4_l4_barycentric_gap_55_over_87808 {V : Type} (M : RatQMetric 4 V) (f b : Nat → V)
    (hbary : ∀ v, v < 5 → IsQLinkBarycenter (complete2Complex 5 (Nat.le_succ 4)) M 1 3 f v (b v)) :
    qLe (qSmulNat 55 (qTwoEdgeEnergy (complete2Complex 5 (Nat.le_succ 4)) M f))
        (qSmulNat 175616 (qBaryDisplacement (complete2Complex 5 (Nat.le_succ 4)) M f b)) := by
  have h := q_unif_convex_barycentric_trickling_down (complete2Complex 5 (Nat.le_succ 4)) M f b
    1 3 3 4 7 1 (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 6) Nat.zero_lt_one
    (complete2Complex_link_q_poincare 5 (Nat.le_succ 4) M f) hbary
  -- Check exact integer coefficients:
  -- LHS: 1^3 * (4 * 4 * 343 - 3 * 3 * 512) = 5488 - 4608 = 880 = 16 * 55!
  -- RHS: 4 * 4 * 512 * 343 = 2809856 = 16 * 175616!
  rcases qScaled_clear2 (qTwoEdgeEnergy (complete2Complex 5 (Nat.le_succ 4)) M f)
                        (qBaryDisplacement (complete2Complex 5 (Nat.le_succ 4)) M f b)
    with ⟨K, hK, zE, zD, hE, hD⟩
  have hz := qScaled_le_of_qLe (qScaled_smul _ hE) (qScaled_smul _ hD) h
  have hL : zEq (zOfNat (nPow 1 3) * (zOfNat (4 * (3 + 1) * nPow 7 3) - zOfNat (3 * 3 * nPow (7 + 1) 3)))
                (zOfNat 16 * zOfNat 55) := rfl
  have hR : 4 * (3 + 1) * nPow (7 + 1) 3 * nPow 7 3 = 16 * 175616 := rfl
  rw [hR, zOfNat_mul 16 175616, zMul_assoc (zOfNat 16)] at hz
  have hz' := zLe_of_zEq_left (zEq_mul_right_congr (zEq_symm hL) zE) hz
  rw [zMul_assoc (zOfNat 16)] at hz'
  exact qLe_of_qScaled hK (qScaled_smul (zOfNat 55) hE) (qScaled_smul (zOfNat 175616) hD)
    (zLe_of_mul_pos_left (zOfNat_pos (Nat.zero_lt_succ 15)) hz')

/-! ## 3. Complete Tripartite 2-Complex `K_{m,m,m}^{(2)}` in ALL `2`-Uniformly Convex Spaces (`L_p / S_p`, `1 < p <= 2`) -/

def triPart (m u : Nat) : Nat :=
  if u < m then 0 else if u < m + m then 1 else 2

def triW (m u v w : Nat) : Nat :=
  if triPart m u ≠ triPart m v ∧ triPart m v ≠ triPart m w ∧ triPart m u ≠ triPart m w then 1 else 0

theorem triPart_lt_3 (m u : Nat) : triPart m u < 3 := by
  unfold triPart
  by_cases h1 : u < m
  · rw [z_ite_pos h1]; decide
  · rw [z_ite_neg h1]
    by_cases h2 : u < m + m
    · rw [z_ite_pos h2]; decide
    · rw [z_ite_neg h2]; decide

theorem sumNat_tri_block (m : Nat) (f : Nat → Nat) :
    sumNat (3 * m) f =
      sumNat m (fun i => f i) + sumNat m (fun i => f (m + i)) + sumNat m (fun i => f (m + m + i)) := by
  have h3m : 3 * m = m + m + m := by rw [n_succ_mul 2 m, n_succ_mul 1 m, n_one_mul]
  rw [h3m]
  have hadd : ∀ a b : Nat, ∀ g : Nat → Nat, sumNat (a + b) g = sumNat a g + sumNat b (fun i => g (a + i)) := by
    intro a b g
    induction b with
    | zero => rfl
    | succ b ih =>
      change sumNat ((a + b) + 1) g = sumNat a g + (sumNat b (fun i => g (a + i)) + g (a + b))
      rw [sumNat_succ, ih, n_add_assoc]
  rw [hadd (m + m) m f, hadd m m f]

theorem triPart_0 (m i : Nat) (hi : i < m) : triPart m i = 0 := by
  unfold triPart; exact z_ite_pos hi

theorem triPart_1 (m i : Nat) (hi : i < m) : triPart m (m + i) = 1 := by
  unfold triPart
  rw [z_ite_neg (Nat.not_lt_of_ge (Nat.le_add_right m i)),
      z_ite_pos (n_add_lt_add_left hi m)]

theorem triPart_2 (m i : Nat) (_hi : i < m) : triPart m (m + m + i) = 2 := by
  unfold triPart
  have h1 : ¬ (m + m + i < m) :=
    Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right m m) (Nat.le_add_right (m + m) i))
  have h2 : ¬ (m + m + i < m + m) := Nat.not_lt_of_ge (Nat.le_add_right (m + m) i)
  rw [z_ite_neg h1, z_ite_neg h2]

theorem triW_m1 (m u v : Nat) (_hm : 0 < m) (_hu : u < 3 * m) (_hv : v < 3 * m) :
    sumNat (3 * m) (fun w => triW m u v w) = if triPart m u = triPart m v then 0 else m := by
  have hpu : triPart m u < 3 := triPart_lt_3 m u
  have hpv : triPart m v < 3 := triPart_lt_3 m v
  by_cases heq : triPart m u = triPart m v
  · rw [z_ite_pos heq]
    exact sumNat_eq_zero (fun w _ => by unfold triW; exact z_ite_neg (fun h => h.1 heq))
  · rw [z_ite_neg heq, sumNat_tri_block m]
    have h0 : sumNat m (fun i => triW m u v i) = if triPart m u ≠ 0 ∧ triPart m v ≠ 0 then m else 0 := by
      have hc : sumNat m (fun i => triW m u v i) = sumNat m (fun _ => if triPart m u ≠ 0 ∧ triPart m v ≠ 0 then 1 else 0) := by
        apply sumNat_congr; intro i hi
        unfold triW; rw [triPart_0 m i hi]
        by_cases h : triPart m u ≠ 0 ∧ triPart m v ≠ 0
        · rw [z_ite_pos ⟨heq, h.2, h.1⟩, z_ite_pos h]
        · rw [z_ite_neg (fun h' => h ⟨h'.2.2, h'.2.1⟩), z_ite_neg h]
      rw [hc]
      by_cases h : triPart m u ≠ 0 ∧ triPart m v ≠ 0
      · rw [z_ite_pos h, z_ite_pos h, sumNat_const, n_mul_one]
      · rw [z_ite_neg h, z_ite_neg h, sumNat_eq_zero (fun _ _ => rfl)]
    have h1 : sumNat m (fun i => triW m u v (m + i)) = if triPart m u ≠ 1 ∧ triPart m v ≠ 1 then m else 0 := by
      have hc : sumNat m (fun i => triW m u v (m + i)) = sumNat m (fun _ => if triPart m u ≠ 1 ∧ triPart m v ≠ 1 then 1 else 0) := by
        apply sumNat_congr; intro i hi
        unfold triW; rw [triPart_1 m i hi]
        by_cases h : triPart m u ≠ 1 ∧ triPart m v ≠ 1
        · rw [z_ite_pos ⟨heq, h.2, h.1⟩, z_ite_pos h]
        · rw [z_ite_neg (fun h' => h ⟨h'.2.2, h'.2.1⟩), z_ite_neg h]
      rw [hc]
      by_cases h : triPart m u ≠ 1 ∧ triPart m v ≠ 1
      · rw [z_ite_pos h, z_ite_pos h, sumNat_const, n_mul_one]
      · rw [z_ite_neg h, z_ite_neg h, sumNat_eq_zero (fun _ _ => rfl)]
    have h2 : sumNat m (fun i => triW m u v (m + m + i)) = if triPart m u ≠ 2 ∧ triPart m v ≠ 2 then m else 0 := by
      have hc : sumNat m (fun i => triW m u v (m + m + i)) = sumNat m (fun _ => if triPart m u ≠ 2 ∧ triPart m v ≠ 2 then 1 else 0) := by
        apply sumNat_congr; intro i hi
        unfold triW; rw [triPart_2 m i hi]
        by_cases h : triPart m u ≠ 2 ∧ triPart m v ≠ 2
        · rw [z_ite_pos ⟨heq, h.2, h.1⟩, z_ite_pos h]
        · rw [z_ite_neg (fun h' => h ⟨h'.2.2, h'.2.1⟩), z_ite_neg h]
      rw [hc]
      by_cases h : triPart m u ≠ 2 ∧ triPart m v ≠ 2
      · rw [z_ite_pos h, z_ite_pos h, sumNat_const, n_mul_one]
      · rw [z_ite_neg h, z_ite_neg h, sumNat_eq_zero (fun _ _ => rfl)]
    rw [h0, h1, h2]
    -- Case split on triPart m u < 3 and triPart m v < 3 (with triPart m u != triPart m v):
    generalize triPart m u = pu at hpu heq ⊢
    generalize triPart m v = pv at hpv heq ⊢
    match pu, pv with
    | 0, 1 => exact n_zero_add m
    | 0, 2 => rw [z_ite_neg (by decide), z_ite_pos (by decide), z_ite_neg (by decide), n_zero_add, n_add_zero]
    | 1, 0 => exact n_zero_add m
    | 1, 2 => rfl
    | 2, 0 => rw [z_ite_neg (by decide), z_ite_pos (by decide), z_ite_neg (by decide), n_zero_add, n_add_zero]
    | 2, 1 => rfl
    | 0, 0 => exact False.elim (heq rfl)
    | 1, 1 => exact False.elim (heq rfl)
    | 2, 2 => exact False.elim (heq rfl)
    | k + 3, _ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 k) hpu)
    | _, k + 3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 k) hpv)

theorem triW_m0 (m v : Nat) (hm : 0 < m) (hv : v < 3 * m) :
    sumNat (3 * m) (fun u => sumNat (3 * m) (fun w => triW m v u w)) = 2 * m * m := by
  have hpv : triPart m v < 3 := triPart_lt_3 m v
  rw [sumNat_congr (fun u hu => triW_m1 m v u hm hv hu), sumNat_tri_block m]
  have h0 : sumNat m (fun i => if triPart m v = triPart m i then 0 else m) = if triPart m v = 0 then 0 else m * m := by
    rw [sumNat_congr (fun i hi => by rw [triPart_0 m i hi])]
    by_cases h : triPart m v = 0
    · rw [z_ite_pos h, z_ite_pos h, sumNat_eq_zero (fun _ _ => rfl)]
    · rw [z_ite_neg h, z_ite_neg h, sumNat_const]
  have h1 : sumNat m (fun i => if triPart m v = triPart m (m + i) then 0 else m) = if triPart m v = 1 then 0 else m * m := by
    rw [sumNat_congr (fun i hi => by rw [triPart_1 m i hi])]
    by_cases h : triPart m v = 1
    · rw [z_ite_pos h, z_ite_pos h, sumNat_eq_zero (fun _ _ => rfl)]
    · rw [z_ite_neg h, z_ite_neg h, sumNat_const]
  have h2 : sumNat m (fun i => if triPart m v = triPart m (m + m + i) then 0 else m) = if triPart m v = 2 then 0 else m * m := by
    rw [sumNat_congr (fun i hi => by rw [triPart_2 m i hi])]
    by_cases h : triPart m v = 2
    · rw [z_ite_pos h, z_ite_pos h, sumNat_eq_zero (fun _ _ => rfl)]
    · rw [z_ite_neg h, z_ite_neg h, sumNat_const]
  rw [h0, h1, h2]
  have h2mm : m * m + m * m = 2 * m * m := by
    rw [n_succ_mul 1 m, n_one_mul, n_add_mul]
  generalize triPart m v = pv at hpv ⊢
  match pv with
  | 0 => rw [z_ite_pos rfl, z_ite_neg (by decide), z_ite_neg (by decide), n_zero_add, h2mm]
  | 1 => rw [z_ite_neg (by decide), z_ite_pos rfl, z_ite_neg (by decide), n_add_zero, h2mm]
  | 2 => rw [z_ite_neg (by decide), z_ite_neg (by decide), z_ite_pos rfl, n_add_zero, h2mm]
  | k + 3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 k) hpv)

def tripartite2Complex (m : Nat) (hm : 0 < m) : Pure2Complex where
  n := 3 * m
  n_pos := n_mul_pos (Nat.zero_lt_succ 2) hm
  W := triW m
  W_sym_12 := fun u v w _ _ _ => by
    unfold triW
    by_cases h : triPart m u ≠ triPart m v ∧ triPart m v ≠ triPart m w ∧ triPart m u ≠ triPart m w
    · rw [z_ite_pos h, z_ite_pos ⟨fun e => h.1 e.symm, h.2.2, h.2.1⟩]
    · rw [z_ite_neg h, z_ite_neg (fun h' => h ⟨fun e => h'.1 e.symm, h'.2.2, h'.2.1⟩)]
  W_sym_23 := fun u v w _ _ _ => by
    unfold triW
    by_cases h : triPart m u ≠ triPart m v ∧ triPart m v ≠ triPart m w ∧ triPart m u ≠ triPart m w
    · rw [z_ite_pos h, z_ite_pos ⟨h.2.2, fun e => h.2.1 e.symm, h.1⟩]
    · rw [z_ite_neg h, z_ite_neg (fun h' => h ⟨h'.2.2, fun e => h'.2.1 e.symm, h'.1⟩)]
  W_diag := fun u v _ _ => by unfold triW; exact z_ite_neg (fun h => h.1 rfl)
  m0_pos := fun v hv => by rw [triW_m0 m v hm hv]; exact n_mul_pos (n_mul_pos (Nat.zero_lt_succ 1) hm) hm

/-- **FIRST-PRINCIPLES 4-CYCLE BOUND ON `K_{m,m}` IN ANY `c`-2-UNIFORMLY CONVEX SPACE (`L_p / S_p`, `1 < p <= 2`):**
    Summing `S.four_cycle` over all `m^4` 4-cycles `(a, b, c, d)` (`a, c` in part A, `b, d` in part B) proves:
      `(cd + cn) * (S_AA + S_BB) <= 4 * cd * (S_AB + S_BA)`,
    yielding the exact local link `2`-Poincare constant on EVERY link `K_{m,m}` of `K_{m,m,m}^{(2)}`:
      `gamma_link^(2)(K_{m,m}, L_p / S_p) <= (5*cd + cn) / (2*(cd + cn)) = 1/2 + 2/(1 + c)`! -/
theorem kmm_2unif_convex_sum_bound {cn cd : Nat} {V : Type} (S : Rat2UnifConvex cn cd V)
    (m : Nat) (hm : 0 < m) (A B : Nat → V)
    {K : Nat} (DA DB DAB DBA : Nat → Nat → Z)
    (hDA : ∀ i j, i < m → j < m → qScaled K (S.dq (A i) (A j)) (DA i j))
    (hDB : ∀ i j, i < m → j < m → qScaled K (S.dq (B i) (B j)) (DB i j))
    (hDAB : ∀ i j, i < m → j < m → qScaled K (S.dq (A i) (B j)) (DAB i j))
    (hDBA : ∀ i j, i < m → j < m → qScaled K (S.dq (B i) (A j)) (DBA i j)) :
    zLe (zOfNat (cd + cn) * (sumZ m (fun i => sumZ m (fun j => DA i j)) + sumZ m (fun i => sumZ m (fun j => DB i j))))
        (zOfNat (4 * cd) * (sumZ m (fun i => sumZ m (fun j => DAB i j)) + sumZ m (fun i => sumZ m (fun j => DBA i j)))) := by
  -- Sum 4-cycle over i1, j1, i2, j2 < m:
  --   (cd + cn) * (DA i1 i2 + DB j1 j2) <= 2*cd * (DAB i1 j1 + DBA j1 i2 + DAB i2 j2 + DBA j2 i1)
  have h4 : zLe
      (sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 =>
        zOfNat (cd + cn) * (DA i1 i2 + DB j1 j2))))))
      (sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 =>
        zOfNat (2 * cd) * ((DAB i1 j1 + DBA j1 i2) + (DAB i2 j2 + DBA j2 i1))))))) := by
    apply sumZ_le; intro i1 hi1; apply sumZ_le; intro j1 hj1
    apply sumZ_le; intro i2 hi2; apply sumZ_le; intro j2 hj2
    exact qScaled_le_of_qLe
      (qScaled_smul (zOfNat (cd + cn)) (qScaled_add (hDA i1 i2 hi1 hi2) (hDB j1 j2 hj1 hj2)))
      (qScaled_smul (zOfNat (2 * cd))
        (qScaled_add (qScaled_add (hDAB i1 j1 hi1 hj1) (hDBA j1 i2 hj1 hi2))
                     (qScaled_add (hDAB i2 j2 hi2 hj2) (hDBA j2 i1 hj2 hi1))))
      (S.four_cycle (A i1) (B j1) (A i2) (B j2))
  let SAA := sumZ m (fun i => sumZ m (fun j => DA i j))
  let SBB := sumZ m (fun i => sumZ m (fun j => DB i j))
  let SAB := sumZ m (fun i => sumZ m (fun j => DAB i j))
  let SBA := sumZ m (fun i => sumZ m (fun j => DBA i j))
  have hconst : ∀ z : Z, sumZ m (fun _ => z) = zOfNat m * z := by
    intro z
    have h := sumZ_mul_right m (fun _ => zOfNat 1) z
    rw [sumZ_congr (fun _ _ => zOfNat_one_mul z)] at h
    rw [h, ← zOfNat_sumNat, sumNat_const, n_mul_one]
  -- Evaluate LHS = m^2 * (cd + cn) * (SAA + SBB)
  have eL : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 =>
        zOfNat (cd + cn) * (DA i1 i2 + DB j1 j2))))) =
      zOfNat (m * m) * (zOfNat (cd + cn) * (SAA + SBB)) := by
    have hp1 : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 =>
          zOfNat (cd + cn) * (DA i1 i2 + DB j1 j2))))) =
        zOfNat (cd + cn) * sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 =>
          DA i1 i2 + DB j1 j2)))) := by
      rw [← sumZ_mul_left]; apply sumZ_congr; intro i1 _
      rw [← sumZ_mul_left]; apply sumZ_congr; intro j1 _
      rw [← sumZ_mul_left]; apply sumZ_congr; intro i2 _
      rw [← sumZ_mul_left]
    rw [hp1]
    have hsp : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DA i1 i2 + DB j1 j2)))) =
        zOfNat (m * m) * (SAA + SBB) := by
      have hs : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DA i1 i2 + DB j1 j2)))) =
          sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DA i1 i2)))) +
          sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DB j1 j2)))) := by
        rw [← sumZ_add]; apply sumZ_congr; intro i1 _
        rw [← sumZ_add]; apply sumZ_congr; intro j1 _
        rw [← sumZ_add]; apply sumZ_congr; intro i2 _
        rw [← sumZ_add]
      have hA : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DA i1 i2)))) = zOfNat (m * m) * SAA := by
        have s1 : ∀ i1, sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DA i1 i2))) =
            zOfNat (m * m) * sumZ m (fun i2 => DA i1 i2) := by
          intro i1
          rw [sumZ_congr (fun j1 _ => sumZ_congr (fun i2 _ => hconst (DA i1 i2))),
              sumZ_congr (fun j1 _ => sumZ_mul_left (zOfNat m) m (fun i2 => DA i1 i2)),
              hconst, ← zMul_assoc, ← zOfNat_mul]
        rw [sumZ_congr (fun i1 _ => s1 i1), sumZ_mul_left]
      have hB : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DB j1 j2)))) = zOfNat (m * m) * SBB := by
        have s1 : ∀ j1, sumZ m (fun i2 => sumZ m (fun j2 => DB j1 j2)) = zOfNat m * sumZ m (fun j2 => DB j1 j2) :=
          fun j1 => hconst _
        rw [sumZ_congr (fun i1 _ => sumZ_congr (fun j1 _ => s1 j1)),
            sumZ_congr (fun i1 _ => sumZ_mul_left (zOfNat m) m _),
            hconst, ← zMul_assoc, ← zOfNat_mul]
      rw [hs, hA, hB, ← zMul_add]
    rw [hsp, ← zMul_assoc, zMul_comm (zOfNat (cd + cn)) (zOfNat (m * m)), zMul_assoc]
  -- Evaluate RHS = m^2 * (4 * cd) * (SAB + SBA)
  have eR : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 =>
        zOfNat (2 * cd) * ((DAB i1 j1 + DBA j1 i2) + (DAB i2 j2 + DBA j2 i1)))))) =
      zOfNat (m * m) * (zOfNat (4 * cd) * (SAB + SBA)) := by
    have hp1 : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 =>
          zOfNat (2 * cd) * ((DAB i1 j1 + DBA j1 i2) + (DAB i2 j2 + DBA j2 i1)))))) =
        zOfNat (2 * cd) * sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 =>
          (DAB i1 j1 + DBA j1 i2) + (DAB i2 j2 + DBA j2 i1))))) := by
      rw [← sumZ_mul_left]; apply sumZ_congr; intro i1 _
      rw [← sumZ_mul_left]; apply sumZ_congr; intro j1 _
      rw [← sumZ_mul_left]; apply sumZ_congr; intro i2 _
      rw [← sumZ_mul_left]
    rw [hp1]
    have hsp : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 =>
          (DAB i1 j1 + DBA j1 i2) + (DAB i2 j2 + DBA j2 i1))))) =
        (zOfNat (m * m) * SAB + zOfNat (m * m) * SBA) + (zOfNat (m * m) * SAB + zOfNat (m * m) * SBA) := by
      have hs : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 =>
            (DAB i1 j1 + DBA j1 i2) + (DAB i2 j2 + DBA j2 i1))))) =
          (sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DAB i1 j1)))) +
           sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DBA j1 i2))))) +
          (sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DAB i2 j2)))) +
           sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DBA j2 i1))))) := by
        rw [← sumZ_add, ← sumZ_add, ← sumZ_add]
        apply sumZ_congr; intro i1 _; rw [← sumZ_add, ← sumZ_add, ← sumZ_add]
        apply sumZ_congr; intro j1 _; rw [← sumZ_add, ← sumZ_add, ← sumZ_add]
        apply sumZ_congr; intro i2 _; rw [← sumZ_add, ← sumZ_add, ← sumZ_add]
      have t1 : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DAB i1 j1)))) = zOfNat (m * m) * SAB := by
        rw [sumZ_congr (fun i1 _ => sumZ_congr (fun j1 _ => sumZ_congr (fun i2 _ => hconst (DAB i1 j1)))),
            sumZ_congr (fun i1 _ => sumZ_congr (fun j1 _ => hconst _)),
            sumZ_congr (fun i1 _ => sumZ_congr (fun j1 _ => by rw [← zMul_assoc, ← zOfNat_mul])),
            sumZ_congr (fun i1 _ => sumZ_mul_left (zOfNat (m * m)) m _), sumZ_mul_left]
      have t2 : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DBA j1 i2)))) = zOfNat (m * m) * SBA := by
        rw [sumZ_congr (fun i1 _ => sumZ_congr (fun j1 _ => sumZ_congr (fun i2 _ => hconst (DBA j1 i2)))),
            sumZ_congr (fun i1 _ => sumZ_congr (fun j1 _ => sumZ_mul_left (zOfNat m) m _)),
            sumZ_congr (fun i1 _ => sumZ_mul_left (zOfNat m) m _), hconst, ← zMul_assoc, ← zOfNat_mul]
      have t3 : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DAB i2 j2)))) = zOfNat (m * m) * SAB := by
        rw [sumZ_congr (fun i1 _ => hconst _), hconst, ← zMul_assoc, ← zOfNat_mul]
      have t4 : sumZ m (fun i1 => sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DBA j2 i1)))) = zOfNat (m * m) * SBA := by
        have s4 : ∀ i1, sumZ m (fun j1 => sumZ m (fun i2 => sumZ m (fun j2 => DBA j2 i1))) =
            zOfNat (m * m) * sumZ m (fun j2 => DBA j2 i1) := fun i1 => by
          rw [sumZ_congr (fun j1 _ => hconst _), hconst, ← zMul_assoc, ← zOfNat_mul]
        rw [sumZ_congr (fun i1 _ => s4 i1), sumZ_mul_left, sumZ_swap]
      rw [hs, t1, t2, t3, t4]
    rw [hsp, ← zMul_add, ← zMul_add]
    have h2x : (SAB + SBA) + (SAB + SBA) = zTwo * (SAB + SBA) := by
      change _ = (zOne + zOne) * _; rw [zAdd_mul, zOne_mul]
    rw [h2x, ← zMul_assoc, zMul_comm (zOfNat (2 * cd)) (zOfNat (m * m)),
        zMul_assoc (zOfNat (m * m)), ← zMul_assoc (zOfNat (2 * cd)) zTwo]
    apply congrArg (zOfNat (m * m) * ·)
    have h4c : zOfNat (2 * cd) * zTwo = zOfNat (4 * cd) := by
      rw [zMul_comm]; change zOfNat 2 * zOfNat (2 * cd) = zOfNat (4 * cd)
      rw [← zOfNat_mul, ← n_mul_assoc]
    rw [h4c]
  rw [eL, eR] at h4
  exact zLe_of_mul_pos_left (zOfNat_pos (n_mul_pos hm hm)) h4

/-- **FIRST-PRINCIPLES LINK `2`-POINCARE BOUND ON `K_{m,m,m}^{(2)}` IN ANY `c`-2-UNIFORMLY CONVEX SPACE (`L_p / S_p`):**
    `gamma_link^(2)(K_{m,m}, L_p / S_p) <= (5*cd + cn) / (2*(cd + cn))`! -/
theorem tripartite2Complex_2unif_convex_link_poincare {cn cd : Nat} {V : Type}
    (S : Rat2UnifConvex cn cd V) (m : Nat) (hm : 0 < m) (f : Nat → V) :
    LinkQPoincare (tripartite2Complex m hm) S.toRatQMetric f (5 * cd + cn) (2 * (cd + cn)) := by
  intro v hv
  let X := tripartite2Complex m hm
  rcases qScaled_clear_qmat (3 * m) S.toRatQMetric f with ⟨K, hK, D, hD, _, _⟩
  have hpv_sc : qScaled K (qLinkPairVar X S.toRatQMetric v f)
      (sumZ (3 * m) (fun u => sumZ (3 * m) (fun w => zOfNat (m1 X v u * m1 X v w) * D u w))) :=
    qScaled_qSum K (3 * m) _ _ (fun u hu => qScaled_qSum K (3 * m) _ _ (fun w hw => qScaled_smul _ (hD u w hu hw)))
  have hle_sc : qScaled K (qTwoLinkEnergy X S.toRatQMetric v f)
      (sumZ (3 * m) (fun u => sumZ (3 * m) (fun w => zOfNat (triW m v u w) * D u w))) :=
    qScaled_qSum K (3 * m) _ _ (fun u hu => qScaled_qSum K (3 * m) _ _ (fun w hw => qScaled_smul _ (hD u w hu hw)))
  apply qLe_of_qScaled hK (qScaled_smul (zOfNat (2 * (cd + cn))) hpv_sc)
    (qScaled_smul (zOfNat ((5 * cd + cn) * m0 X v)) hle_sc)
  have hm0 : m0 X v = 2 * m * m := triW_m0 m v hm hv
  rw [hm0]
  -- Pick the two blocks A, B distinct from triPart m v!
  have hpv_lt : triPart m v < 3 := triPart_lt_3 m v
  -- Helper: sumZ over 3*m splits into 3 blocks of size m
  have sumZ_block : ∀ g : Nat → Z, sumZ (3 * m) g =
      sumZ m (fun i => g i) + sumZ m (fun i => g (m + i)) + sumZ m (fun i => g (m + m + i)) := by
    intro g
    have h3m : 3 * m = m + m + m := by rw [n_succ_mul 2 m, n_succ_mul 1 m, n_one_mul]
    rw [h3m]
    have hadd : ∀ a b : Nat, ∀ h : Nat → Z, sumZ (a + b) h = sumZ a h + sumZ b (fun i => h (a + i)) := by
      intro a b h; induction b with
      | zero => rw [sumZ_zero, zAdd_zero]; rfl
      | succ b ih =>
        change sumZ ((a + b) + 1) h = sumZ a h + (sumZ b (fun i => h (a + i)) + h (a + b))
        rw [sumZ_succ, ih, zAdd_assoc]
    rw [hadd (m + m) m g, hadd m m g]
  -- Generic block reduction once we know which two offsets oA, oB are the other two parts!
  have hgen : ∀ oA oB : Nat,
      (∀ i, i < m → oA + i < 3 * m ∧ triPart m (oA + i) ≠ triPart m v) →
      (∀ i, i < m → oB + i < 3 * m ∧ triPart m (oB + i) ≠ triPart m v) →
      (∀ i j, i < m → j < m → triPart m (oA + i) ≠ triPart m (oB + j)) →
      sumZ (3 * m) (fun u => sumZ (3 * m) (fun w => zOfNat (m1 X v u * m1 X v w) * D u w)) =
        zOfNat (m * m) * ((sumZ m (fun i => sumZ m (fun j => D (oA + i) (oA + j))) +
                           sumZ m (fun i => sumZ m (fun j => D (oB + i) (oB + j)))) +
                          (sumZ m (fun i => sumZ m (fun j => D (oA + i) (oB + j))) +
                           sumZ m (fun i => sumZ m (fun j => D (oB + i) (oA + j))))) →
      sumZ (3 * m) (fun u => sumZ (3 * m) (fun w => zOfNat (triW m v u w) * D u w)) =
        sumZ m (fun i => sumZ m (fun j => D (oA + i) (oB + j))) +
        sumZ m (fun i => sumZ m (fun j => D (oB + i) (oA + j))) →
      zLe (zOfNat (2 * (cd + cn)) * sumZ (3 * m) (fun u => sumZ (3 * m) (fun w => zOfNat (m1 X v u * m1 X v w) * D u w)))
          (zOfNat ((5 * cd + cn) * (2 * m * m)) * sumZ (3 * m) (fun u => sumZ (3 * m) (fun w => zOfNat (triW m v u w) * D u w))) := by
    intro oA oB hA hB _ hPV_eq hLE_eq
    rw [hPV_eq, hLE_eq]
    have h4c := kmm_2unif_convex_sum_bound S m hm (fun i => f (oA + i)) (fun i => f (oB + i))
      (fun i j => D (oA + i) (oA + j)) (fun i j => D (oB + i) (oB + j))
      (fun i j => D (oA + i) (oB + j)) (fun i j => D (oB + i) (oA + j))
      (fun i j hi hj => hD _ _ (hA i hi).1 (hA j hj).1)
      (fun i j hi hj => hD _ _ (hB i hi).1 (hB j hj).1)
      (fun i j hi hj => hD _ _ (hA i hi).1 (hB j hj).1)
      (fun i j hi hj => hD _ _ (hB i hi).1 (hA j hj).1)
    let Ssame := sumZ m (fun i => sumZ m (fun j => D (oA + i) (oA + j))) +
                 sumZ m (fun i => sumZ m (fun j => D (oB + i) (oB + j)))
    let Scross := sumZ m (fun i => sumZ m (fun j => D (oA + i) (oB + j))) +
                  sumZ m (fun i => sumZ m (fun j => D (oB + i) (oA + j)))
    change zLe (zOfNat (2 * (cd + cn)) * (zOfNat (m * m) * (Ssame + Scross)))
               (zOfNat ((5 * cd + cn) * (2 * m * m)) * Scross)
    have h1 : zLe (zOfNat (cd + cn) * (Ssame + Scross)) (zOfNat (5 * cd + cn) * Scross) := by
      rw [zMul_add]
      have hadd := zLe_add h4c (zLe_refl (zOfNat (cd + cn) * Scross))
      rw [← zAdd_mul, ← zOfNat_add] at hadd
      have hc : 4 * cd + (cd + cn) = 5 * cd + cn := by
        rw [← n_add_assoc, n_succ_mul 4 cd]
      rw [hc] at hadd; exact hadd
    have hm2 := zMul_le_mul_of_nonneg_left h1 (zOfNat_nonneg (2 * m * m))
    have eL : zOfNat (2 * m * m) * (zOfNat (cd + cn) * (Ssame + Scross)) =
        zOfNat (2 * (cd + cn)) * (zOfNat (m * m) * (Ssame + Scross)) := by
      rw [← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul]
      apply congrArg (fun k => zOfNat k * (Ssame + Scross))
      rw [n_mul_assoc 2 m m, n_mul_assoc 2 (m * m) (cd + cn), n_mul_comm (m * m) (cd + cn),
          ← n_mul_assoc 2 (cd + cn) (m * m)]
    have eR : zOfNat (2 * m * m) * (zOfNat (5 * cd + cn) * Scross) =
        zOfNat ((5 * cd + cn) * (2 * m * m)) * Scross := by
      rw [← zMul_assoc, ← zOfNat_mul, n_mul_comm (2 * m * m)]
    rw [eL, eR] at hm2; exact hm2
  -- Helper to collapse sums on the 3 blocks for any pv in {0, 1, 2}:
  have hlt0 : ∀ i, i < m → 0 + i < 3 * m := fun i hi => by
    rw [n_zero_add]; exact Nat.lt_of_lt_of_le hi (by rw [n_succ_mul 2 m]; exact Nat.le_add_left m (2 * m))
  have hlt1 : ∀ i, i < m → m + i < 3 * m := fun i hi => by
    rw [n_succ_mul 2 m, n_succ_mul 1 m, n_one_mul]
    exact Nat.lt_of_lt_of_le (n_add_lt_add_left hi m) (Nat.le_add_right (m + m) m)
  have hlt2 : ∀ i, i < m → (m + m) + i < 3 * m := fun i hi => by
    rw [n_succ_mul 2 m, n_succ_mul 1 m, n_one_mul]; exact n_add_lt_add_left hi (m + m)
  have hm1_eval : ∀ u, u < 3 * m → m1 X v u = if triPart m v = triPart m u then 0 else m :=
    fun u hu => triW_m1 m v u hm hv hu
  -- Dispatch pv = 0, 1, 2 cleanly:
  have hpv_cases : triPart m v = 0 ∨ triPart m v = 1 ∨ triPart m v = 2 := by
    match h : triPart m v with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr rfl)
    | k + 3 => rw [h] at hpv_lt; exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 k) hpv_lt)
  -- Block evaluator for PV and LE given which block p0 is zeroed:
  rcases hpv_cases with hp0 | hp1 | hp2
  · -- Case triPart m v = 0 -> active blocks are oA = m (part 1), oB = m + m (part 2)
    apply hgen m (m + m)
      (fun i hi => ⟨hlt1 i hi, by rw [triPart_1 m i hi, hp0]; decide⟩)
      (fun i hi => ⟨hlt2 i hi, by rw [triPart_2 m i hi, hp0]; decide⟩)
      (fun i j hi hj => by rw [triPart_1 m i hi, triPart_2 m j hj]; decide)
    · rw [sumZ_block]
      have z0 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (m1 X v i * m1 X v w) * D i w)) = zZero :=
        sumZ_eq_zero (fun i hi => sumZ_eq_zero (fun w _ => by
          have hi3 := hlt0 i hi; rw [n_zero_add] at hi3
          rw [hm1_eval i hi3, triPart_0 m i hi, hp0, z_ite_pos rfl, n_zero_mul, zOfNat_zero_mul]))
      have b12 : ∀ o, (∀ i, i < m → o + i < 3 * m ∧ triPart m (o + i) ≠ 0) →
          sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (m1 X v (o + i) * m1 X v w) * D (o + i) w)) =
          zOfNat (m * m) * (sumZ m (fun i => sumZ m (fun j => D (o + i) (m + j))) +
                            sumZ m (fun i => sumZ m (fun j => D (o + i) (m + m + j)))) := by
        intro o ho
        rw [← sumZ_add, ← sumZ_mul_left]
        apply sumZ_congr; intro i hi
        rw [sumZ_block, hm1_eval (o + i) (ho i hi).1, hp0, z_ite_neg (fun e => (ho i hi).2 e.symm)]
        have zw0 : sumZ m (fun j => zOfNat (m * m1 X v j) * D (o + i) j) = zZero :=
          sumZ_eq_zero (fun j hj => by
            have hj3 := hlt0 j hj; rw [n_zero_add] at hj3
            rw [hm1_eval j hj3, triPart_0 m j hj, hp0, z_ite_pos rfl, n_mul_zero, zOfNat_zero_mul])
        have zw1 : sumZ m (fun j => zOfNat (m * m1 X v (m + j)) * D (o + i) (m + j)) =
            zOfNat (m * m) * sumZ m (fun j => D (o + i) (m + j)) := by
          rw [← sumZ_mul_left]; apply sumZ_congr; intro j hj
          rw [hm1_eval (m + j) (hlt1 j hj), triPart_1 m j hj, hp0, z_ite_neg (by decide)]
        have zw2 : sumZ m (fun j => zOfNat (m * m1 X v (m + m + j)) * D (o + i) (m + m + j)) =
            zOfNat (m * m) * sumZ m (fun j => D (o + i) (m + m + j)) := by
          rw [← sumZ_mul_left]; apply sumZ_congr; intro j hj
          rw [hm1_eval (m + m + j) (hlt2 j hj), triPart_2 m j hj, hp0, z_ite_neg (by decide)]
        rw [zw0, zZero_add, zw1, zw2, ← zMul_add]
      rw [z0, zZero_add,
          b12 m (fun i hi => ⟨hlt1 i hi, by rw [triPart_1 m i hi]; decide⟩),
          b12 (m + m) (fun i hi => ⟨hlt2 i hi, by rw [triPart_2 m i hi]; decide⟩),
          ← zMul_add]
      apply congrArg (zOfNat (m * m) * ·)
      -- (S11 + S12) + (S21 + S22) = (S11 + S22) + (S12 + S21)
      let S11 := sumZ m (fun i => sumZ m (fun j => D (m + i) (m + j)))
      let S12 := sumZ m (fun i => sumZ m (fun j => D (m + i) (m + m + j)))
      let S21 := sumZ m (fun i => sumZ m (fun j => D (m + m + i) (m + j)))
      let S22 := sumZ m (fun i => sumZ m (fun j => D (m + m + i) (m + m + j)))
      change (S11 + S12) + (S21 + S22) = (S11 + S22) + (S12 + S21)
      rw [zAdd_assoc S11 S12 (S21 + S22), ← zAdd_assoc S12 S21 S22, zAdd_comm (S12 + S21) S22,
          ← zAdd_assoc S11 S22 (S12 + S21)]
    · rw [sumZ_block]
      have z0 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (triW m v i w) * D i w)) = zZero :=
        sumZ_eq_zero (fun i hi => sumZ_eq_zero (fun w _ => by
          unfold triW; rw [triPart_0 m i hi, hp0, z_ite_neg (fun h => h.1 rfl), zOfNat_zero_mul]))
      have z1 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (triW m v (m + i) w) * D (m + i) w)) =
          sumZ m (fun i => sumZ m (fun j => D (m + i) (m + m + j))) := by
        apply sumZ_congr; intro i hi; rw [sumZ_block]
        have s0 : sumZ m (fun j => zOfNat (triW m v (m + i) j) * D (m + i) j) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [hp0, triPart_0 m j hj, z_ite_neg (fun h => h.2.2 rfl), zOfNat_zero_mul])
        have s1 : sumZ m (fun j => zOfNat (triW m v (m + i) (m + j)) * D (m + i) (m + j)) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [triPart_1 m i hi, triPart_1 m j hj, z_ite_neg (fun h => h.2.1 rfl), zOfNat_zero_mul])
        have s2 : sumZ m (fun j => zOfNat (triW m v (m + i) (m + m + j)) * D (m + i) (m + m + j)) =
            sumZ m (fun j => D (m + i) (m + m + j)) :=
          sumZ_congr (fun j hj => by unfold triW; rw [hp0, triPart_1 m i hi, triPart_2 m j hj, z_ite_pos (by decide), zOfNat_one_mul])
        rw [s0, s1, zAdd_zero, zZero_add, s2]
      have z2 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (triW m v (m + m + i) w) * D (m + m + i) w)) =
          sumZ m (fun i => sumZ m (fun j => D (m + m + i) (m + j))) := by
        apply sumZ_congr; intro i hi; rw [sumZ_block]
        have s0 : sumZ m (fun j => zOfNat (triW m v (m + m + i) j) * D (m + m + i) j) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [hp0, triPart_0 m j hj, z_ite_neg (fun h => h.2.2 rfl), zOfNat_zero_mul])
        have s1 : sumZ m (fun j => zOfNat (triW m v (m + m + i) (m + j)) * D (m + m + i) (m + j)) =
            sumZ m (fun j => D (m + m + i) (m + j)) :=
          sumZ_congr (fun j hj => by unfold triW; rw [hp0, triPart_2 m i hi, triPart_1 m j hj, z_ite_pos (by decide), zOfNat_one_mul])
        have s2 : sumZ m (fun j => zOfNat (triW m v (m + m + i) (m + m + j)) * D (m + m + i) (m + m + j)) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [triPart_2 m i hi, triPart_2 m j hj, z_ite_neg (fun h => h.2.1 rfl), zOfNat_zero_mul])
        rw [s0, zZero_add, s1, s2, zAdd_zero]
      rw [z0, zZero_add, z1, z2]
  · -- Case triPart m v = 1 -> active blocks are oA = 0 (part 0), oB = m + m (part 2)
    apply hgen 0 (m + m)
      (fun i hi => ⟨hlt0 i hi, by rw [n_zero_add, triPart_0 m i hi, hp1]; decide⟩)
      (fun i hi => ⟨hlt2 i hi, by rw [triPart_2 m i hi, hp1]; decide⟩)
      (fun i j hi hj => by rw [n_zero_add, triPart_0 m i hi, triPart_2 m j hj]; decide)
    · rw [sumZ_block]
      have z1 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (m1 X v (m + i) * m1 X v w) * D (m + i) w)) = zZero :=
        sumZ_eq_zero (fun i hi => sumZ_eq_zero (fun w _ => by
          rw [hm1_eval (m + i) (hlt1 i hi), triPart_1 m i hi, hp1, z_ite_pos rfl, n_zero_mul, zOfNat_zero_mul]))
      have b02 : ∀ o, (∀ i, i < m → o + i < 3 * m ∧ triPart m (o + i) ≠ 1) →
          sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (m1 X v (o + i) * m1 X v w) * D (o + i) w)) =
          zOfNat (m * m) * (sumZ m (fun i => sumZ m (fun j => D (o + i) (0 + j))) +
                            sumZ m (fun i => sumZ m (fun j => D (o + i) (m + m + j)))) := by
        intro o ho
        rw [← sumZ_add, ← sumZ_mul_left]
        apply sumZ_congr; intro i hi
        rw [sumZ_block, hm1_eval (o + i) (ho i hi).1, hp1, z_ite_neg (fun e => (ho i hi).2 e.symm)]
        have zw0 : sumZ m (fun j => zOfNat (m * m1 X v j) * D (o + i) j) =
            zOfNat (m * m) * sumZ m (fun j => D (o + i) (0 + j)) := by
          rw [← sumZ_mul_left]; apply sumZ_congr; intro j hj
          have hj3 := hlt0 j hj; rw [n_zero_add] at hj3
          rw [hm1_eval j hj3, triPart_0 m j hj, hp1, z_ite_neg (by decide), n_zero_add]
        have zw1 : sumZ m (fun j => zOfNat (m * m1 X v (m + j)) * D (o + i) (m + j)) = zZero :=
          sumZ_eq_zero (fun j hj => by
            rw [hm1_eval (m + j) (hlt1 j hj), triPart_1 m j hj, hp1, z_ite_pos rfl, n_mul_zero, zOfNat_zero_mul])
        have zw2 : sumZ m (fun j => zOfNat (m * m1 X v (m + m + j)) * D (o + i) (m + m + j)) =
            zOfNat (m * m) * sumZ m (fun j => D (o + i) (m + m + j)) := by
          rw [← sumZ_mul_left]; apply sumZ_congr; intro j hj
          rw [hm1_eval (m + m + j) (hlt2 j hj), triPart_2 m j hj, hp1, z_ite_neg (by decide)]
        rw [zw0, zw1, zAdd_zero, zw2, ← zMul_add]
      have h0_shift : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (m1 X v i * m1 X v w) * D i w)) =
          sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (m1 X v (0 + i) * m1 X v w) * D (0 + i) w)) :=
        sumZ_congr (fun i _ => by rw [n_zero_add])
      rw [h0_shift, z1, zAdd_zero,
          b02 0 (fun i hi => ⟨hlt0 i hi, by rw [n_zero_add, triPart_0 m i hi]; decide⟩),
          b02 (m + m) (fun i hi => ⟨hlt2 i hi, by rw [triPart_2 m i hi]; decide⟩),
          ← zMul_add]
      apply congrArg (zOfNat (m * m) * ·)
      let S00 := sumZ m (fun i => sumZ m (fun j => D (0 + i) (0 + j)))
      let S02 := sumZ m (fun i => sumZ m (fun j => D (0 + i) (m + m + j)))
      let S20 := sumZ m (fun i => sumZ m (fun j => D (m + m + i) (0 + j)))
      let S22 := sumZ m (fun i => sumZ m (fun j => D (m + m + i) (m + m + j)))
      change (S00 + S02) + (S20 + S22) = (S00 + S22) + (S02 + S20)
      rw [zAdd_assoc S00 S02 (S20 + S22), ← zAdd_assoc S02 S20 S22, zAdd_comm (S02 + S20) S22,
          ← zAdd_assoc S00 S22 (S02 + S20)]
    · rw [sumZ_block]
      have z0 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (triW m v i w) * D i w)) =
          sumZ m (fun i => sumZ m (fun j => D (0 + i) (m + m + j))) := by
        apply sumZ_congr; intro i hi; rw [sumZ_block, n_zero_add]
        have s0 : sumZ m (fun j => zOfNat (triW m v i j) * D i j) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [triPart_0 m i hi, triPart_0 m j hj, z_ite_neg (fun h => h.2.1 rfl), zOfNat_zero_mul])
        have s1 : sumZ m (fun j => zOfNat (triW m v i (m + j)) * D i (m + j)) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [hp1, triPart_1 m j hj, z_ite_neg (fun h => h.2.2 rfl), zOfNat_zero_mul])
        have s2 : sumZ m (fun j => zOfNat (triW m v i (m + m + j)) * D i (m + m + j)) =
            sumZ m (fun j => D i (m + m + j)) :=
          sumZ_congr (fun j hj => by unfold triW; rw [hp1, triPart_0 m i hi, triPart_2 m j hj, z_ite_pos (by decide), zOfNat_one_mul])
        rw [s0, s1, zAdd_zero, zZero_add, s2]
      have z1 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (triW m v (m + i) w) * D (m + i) w)) = zZero :=
        sumZ_eq_zero (fun i hi => sumZ_eq_zero (fun w _ => by
          unfold triW; rw [triPart_1 m i hi, hp1, z_ite_neg (fun h => h.1 rfl), zOfNat_zero_mul]))
      have z2 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (triW m v (m + m + i) w) * D (m + m + i) w)) =
          sumZ m (fun i => sumZ m (fun j => D (m + m + i) (0 + j))) := by
        apply sumZ_congr; intro i hi; rw [sumZ_block]
        have s0 : sumZ m (fun j => zOfNat (triW m v (m + m + i) j) * D (m + m + i) j) =
            sumZ m (fun j => D (m + m + i) (0 + j)) :=
          sumZ_congr (fun j hj => by unfold triW; rw [hp1, triPart_2 m i hi, triPart_0 m j hj, z_ite_pos (by decide), zOfNat_one_mul, n_zero_add])
        have s1 : sumZ m (fun j => zOfNat (triW m v (m + m + i) (m + j)) * D (m + m + i) (m + j)) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [hp1, triPart_1 m j hj, z_ite_neg (fun h => h.2.2 rfl), zOfNat_zero_mul])
        have s2 : sumZ m (fun j => zOfNat (triW m v (m + m + i) (m + m + j)) * D (m + m + i) (m + m + j)) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [triPart_2 m i hi, triPart_2 m j hj, z_ite_neg (fun h => h.2.1 rfl), zOfNat_zero_mul])
        rw [s0, s1, zAdd_zero, s2, zAdd_zero]
      rw [z0, z1, zAdd_zero, z2]
  · -- Case triPart m v = 2 -> active blocks are oA = 0 (part 0), oB = m (part 1)
    apply hgen 0 m
      (fun i hi => ⟨hlt0 i hi, by rw [n_zero_add, triPart_0 m i hi, hp2]; decide⟩)
      (fun i hi => ⟨hlt1 i hi, by rw [triPart_1 m i hi, hp2]; decide⟩)
      (fun i j hi hj => by rw [n_zero_add, triPart_0 m i hi, triPart_1 m j hj]; decide)
    · rw [sumZ_block]
      have z2 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (m1 X v (m + m + i) * m1 X v w) * D (m + m + i) w)) = zZero :=
        sumZ_eq_zero (fun i hi => sumZ_eq_zero (fun w _ => by
          rw [hm1_eval (m + m + i) (hlt2 i hi), triPart_2 m i hi, hp2, z_ite_pos rfl, n_zero_mul, zOfNat_zero_mul]))
      have b01 : ∀ o, (∀ i, i < m → o + i < 3 * m ∧ triPart m (o + i) ≠ 2) →
          sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (m1 X v (o + i) * m1 X v w) * D (o + i) w)) =
          zOfNat (m * m) * (sumZ m (fun i => sumZ m (fun j => D (o + i) (0 + j))) +
                            sumZ m (fun i => sumZ m (fun j => D (o + i) (m + j)))) := by
        intro o ho
        rw [← sumZ_add, ← sumZ_mul_left]
        apply sumZ_congr; intro i hi
        rw [sumZ_block, hm1_eval (o + i) (ho i hi).1, hp2, z_ite_neg (fun e => (ho i hi).2 e.symm)]
        have zw0 : sumZ m (fun j => zOfNat (m * m1 X v j) * D (o + i) j) =
            zOfNat (m * m) * sumZ m (fun j => D (o + i) (0 + j)) := by
          rw [← sumZ_mul_left]; apply sumZ_congr; intro j hj
          have hj3 := hlt0 j hj; rw [n_zero_add] at hj3
          rw [hm1_eval j hj3, triPart_0 m j hj, hp2, z_ite_neg (by decide), n_zero_add]
        have zw1 : sumZ m (fun j => zOfNat (m * m1 X v (m + j)) * D (o + i) (m + j)) =
            zOfNat (m * m) * sumZ m (fun j => D (o + i) (m + j)) := by
          rw [← sumZ_mul_left]; apply sumZ_congr; intro j hj
          rw [hm1_eval (m + j) (hlt1 j hj), triPart_1 m j hj, hp2, z_ite_neg (by decide)]
        have zw2 : sumZ m (fun j => zOfNat (m * m1 X v (m + m + j)) * D (o + i) (m + m + j)) = zZero :=
          sumZ_eq_zero (fun j hj => by
            rw [hm1_eval (m + m + j) (hlt2 j hj), triPart_2 m j hj, hp2, z_ite_pos rfl, n_mul_zero, zOfNat_zero_mul])
        rw [zw0, zw1, zw2, zAdd_zero, ← zMul_add]
      have h0_shift : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (m1 X v i * m1 X v w) * D i w)) =
          sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (m1 X v (0 + i) * m1 X v w) * D (0 + i) w)) :=
        sumZ_congr (fun i _ => by rw [n_zero_add])
      rw [h0_shift, z2, zAdd_zero,
          b01 0 (fun i hi => ⟨hlt0 i hi, by rw [n_zero_add, triPart_0 m i hi]; decide⟩),
          b01 m (fun i hi => ⟨hlt1 i hi, by rw [triPart_1 m i hi]; decide⟩),
          ← zMul_add]
      apply congrArg (zOfNat (m * m) * ·)
      let S00 := sumZ m (fun i => sumZ m (fun j => D (0 + i) (0 + j)))
      let S01 := sumZ m (fun i => sumZ m (fun j => D (0 + i) (m + j)))
      let S10 := sumZ m (fun i => sumZ m (fun j => D (m + i) (0 + j)))
      let S11 := sumZ m (fun i => sumZ m (fun j => D (m + i) (m + j)))
      change (S00 + S01) + (S10 + S11) = (S00 + S11) + (S01 + S10)
      rw [zAdd_assoc S00 S01 (S10 + S11), ← zAdd_assoc S01 S10 S11, zAdd_comm (S01 + S10) S11,
          ← zAdd_assoc S00 S11 (S01 + S10)]
    · rw [sumZ_block]
      have z0 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (triW m v i w) * D i w)) =
          sumZ m (fun i => sumZ m (fun j => D (0 + i) (m + j))) := by
        apply sumZ_congr; intro i hi; rw [sumZ_block, n_zero_add]
        have s0 : sumZ m (fun j => zOfNat (triW m v i j) * D i j) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [triPart_0 m i hi, triPart_0 m j hj, z_ite_neg (fun h => h.2.1 rfl), zOfNat_zero_mul])
        have s1 : sumZ m (fun j => zOfNat (triW m v i (m + j)) * D i (m + j)) =
            sumZ m (fun j => D i (m + j)) :=
          sumZ_congr (fun j hj => by unfold triW; rw [hp2, triPart_0 m i hi, triPart_1 m j hj, z_ite_pos (by decide), zOfNat_one_mul])
        have s2 : sumZ m (fun j => zOfNat (triW m v i (m + m + j)) * D i (m + m + j)) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [hp2, triPart_2 m j hj, z_ite_neg (fun h => h.2.2 rfl), zOfNat_zero_mul])
        rw [s0, zZero_add, s1, s2, zAdd_zero]
      have z1 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (triW m v (m + i) w) * D (m + i) w)) =
          sumZ m (fun i => sumZ m (fun j => D (m + i) (0 + j))) := by
        apply sumZ_congr; intro i hi; rw [sumZ_block]
        have s0 : sumZ m (fun j => zOfNat (triW m v (m + i) j) * D (m + i) j) =
            sumZ m (fun j => D (m + i) (0 + j)) :=
          sumZ_congr (fun j hj => by unfold triW; rw [hp2, triPart_1 m i hi, triPart_0 m j hj, z_ite_pos (by decide), zOfNat_one_mul, n_zero_add])
        have s1 : sumZ m (fun j => zOfNat (triW m v (m + i) (m + j)) * D (m + i) (m + j)) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [triPart_1 m i hi, triPart_1 m j hj, z_ite_neg (fun h => h.2.1 rfl), zOfNat_zero_mul])
        have s2 : sumZ m (fun j => zOfNat (triW m v (m + i) (m + m + j)) * D (m + i) (m + m + j)) = zZero :=
          sumZ_eq_zero (fun j hj => by unfold triW; rw [hp2, triPart_2 m j hj, z_ite_neg (fun h => h.2.2 rfl), zOfNat_zero_mul])
        rw [s0, s1, zAdd_zero, s2, zAdd_zero]
      have z2 : sumZ m (fun i => sumZ (3 * m) (fun w => zOfNat (triW m v (m + m + i) w) * D (m + m + i) w)) = zZero :=
        sumZ_eq_zero (fun i hi => sumZ_eq_zero (fun w _ => by
          unfold triW; rw [triPart_2 m i hi, hp2, z_ite_neg (fun h => h.1 rfl), zOfNat_zero_mul]))
      rw [z0, z1, z2, zAdd_zero]

/-- **HEADLINE INSTANTIATION: UNCONDITIONAL `L_p / S_p` HARMONIC FIXED-POINT RIGIDITY ON `K_{m,m,m}^{(2)}`:**
    For EVERY `m >= 1` and EVERY 2-uniformly convex space (`L_p` or Schatten `S_p`, `1 < p <= 2`, `c = cn/cd = p - 1`)
    satisfying `(5*cd + cn)*cd < 2*(cd + cn)*(cd + cn)` (i.e. `p > (1 + sqrt(33))/4 ~ 1.68614`),
    EVERY `2`-harmonic map `f : V(K_{m,m,m}^{(2)}) -> V` has ZERO edge energy! -/
theorem tripartite2Complex_2unif_convex_harmonic_rigidity {cn cd : Nat} {V : Type}
    (S : Rat2UnifConvex cn cd V) (m : Nat) (hm : 0 < m) (f b : Nat → V)
    (h_thresh : (5 * cd + cn) * cd < 2 * (cd + cn) * (cd + cn))
    (hbary : ∀ v, v < 3 * m → IsQLinkBarycenter (tripartite2Complex m hm) S.toRatQMetric cn cd f v (b v))
    (hharm : ∀ v, v < 3 * m → qEq (S.dq (f v) (b v)) qZero) :
    ∀ u w, u < 3 * m → w < 3 * m → triPart m u ≠ triPart m w → qEq (S.dq (f u) (f w)) qZero := by
  have hrig := q_unif_convex_harmonic_rigidity (tripartite2Complex m hm) S.toRatQMetric f b
    cn cd (5 * cd + cn) (2 * (cd + cn)) S.cd_pos h_thresh
    (tripartite2Complex_2unif_convex_link_poincare S m hm f) hbary hharm
  intro u w hu hw hne
  have hm1_pos : 0 < m1 (tripartite2Complex m hm) u w := by
    unfold m1; change 0 < sumNat (3 * m) (fun x => triW m u w x)
    rw [triW_m1 m u w hm hu hw, z_ite_neg hne]; exact hm
  exact hrig u w hu hw hm1_pos

/-- **EXPLICIT `L_{7/4} / S_{7/4}` (`p = 7/4, c = 3/4`) UNIFORM BARYCENTRIC GAP ON `K_{m,m,m}^{(2)}` (`∀ m >= 1`):**
    Instantiates `cn = 3, cd = 4`, `r = 47, s = 2` (`t = 47/49`), proving:
      `2 * qTwoEdgeEnergy(f) <= 2303 * qBaryDisplacement(f, b)`,
    equivalently `D^2(f, b) >= (4 / 2303) * E_P^(2)(f)` UNIFORMLY FOR ALL `m >= 1`! -/
theorem tripartite2Complex_p74_barycentric_gap_4_over_2303 {V : Type}
    (S : Rat2UnifConvex 3 4 V) (m : Nat) (hm : 0 < m) (f b : Nat → V)
    (hbary : ∀ v, v < 3 * m → IsQLinkBarycenter (tripartite2Complex m hm) S.toRatQMetric 3 4 f v (b v)) :
    qLe (qSmulNat 2 (qTwoEdgeEnergy (tripartite2Complex m hm) S.toRatQMetric f))
        (qSmulNat 2303 (qBaryDisplacement (tripartite2Complex m hm) S.toRatQMetric f b)) := by
  have h := q_unif_convex_barycentric_trickling_down (tripartite2Complex m hm) S.toRatQMetric f b
    3 4 (5 * 4 + 3) (2 * (4 + 3)) 47 2 S.cd_pos (Nat.zero_lt_succ 46) (Nat.zero_lt_succ 1)
    (tripartite2Complex_2unif_convex_link_poincare S m hm f) hbary
  -- LHS coeff = 2 * (14 * 7 * 47 - 23 * 4 * 49) = 2 * (4606 - 4508) = 196 = 98 * 2!
  -- RHS coeff = 14 * 7 * 49 * 47 = 225694 = 98 * 2303!
  rcases qScaled_clear2 (qTwoEdgeEnergy (tripartite2Complex m hm) S.toRatQMetric f)
                        (qBaryDisplacement (tripartite2Complex m hm) S.toRatQMetric f b)
    with ⟨K, hK, zE, zD, hE, hD⟩
  have hz := qScaled_le_of_qLe (qScaled_smul _ hE) (qScaled_smul _ hD) h
  have hL : zEq (zOfNat (nPow 2 1) *
      (zOfNat (2 * (4 + 3) * (4 + 3) * nPow 47 1) - zOfNat ((5 * 4 + 3) * 4 * nPow (47 + 2) 1)))
      (zOfNat 98 * zOfNat 2) := rfl
  have hR : 2 * (4 + 3) * (4 + 3) * nPow (47 + 2) 1 * nPow 47 1 = 98 * 2303 := rfl
  rw [hR, zOfNat_mul 98 2303, zMul_assoc (zOfNat 98)] at hz
  have hz' := zLe_of_zEq_left (zEq_mul_right_congr (zEq_symm hL) zE) hz
  rw [zMul_assoc (zOfNat 98)] at hz'
  exact qLe_of_qScaled hK (qScaled_smul (zOfNat 2) hE) (qScaled_smul (zOfNat 2303) hD)
    (zLe_of_mul_pos_left (zOfNat_pos (Nat.zero_lt_succ 97)) hz')

end Theory1.ExplicitInstantiations
