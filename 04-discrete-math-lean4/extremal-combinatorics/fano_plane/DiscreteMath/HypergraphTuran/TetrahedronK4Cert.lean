-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.TetrahedronK4Data
import DiscreteMath.HypergraphTuran.TetrahedronK4Matrices
import DiscreteMath.HypergraphTuran.TetrahedronK4Ext0
import DiscreteMath.HypergraphTuran.TetrahedronK4Ext1
import DiscreteMath.HypergraphTuran.TetrahedronK4Ext2
import DiscreteMath.HypergraphTuran.TetrahedronK4Reps0
import DiscreteMath.HypergraphTuran.TetrahedronK4Reps1
import DiscreteMath.HypergraphTuran.TetrahedronK4Reps2
import DiscreteMath.HypergraphTuran.TetrahedronK4Reps3
import DiscreteMath.HypergraphTuran.TetrahedronK4Reps4
import DiscreteMath.HypergraphTuran.TetrahedronK4Reps5
import DiscreteMath.HypergraphTuran.TetrahedronK4Reps6
import DiscreteMath.HypergraphTuran.TetrahedronK4Reps7

/-!
# Kernel-Verified Flag-Algebra SDP Upper Bound for Turán's Tetrahedron Problem `K_4^3` (`N = 6`)

Proves the universal finite Turán density upper bound for `K_4^3`-free 3-uniform
hypergraphs (Turán's tetrahedron problem) using an exact integer
rank-106 sum-of-squares flag-algebra certificate at `N = 6` (`964` canonical orbits,
`477,965` labeled `K_4^3`-free 6-graphs):

  `18000000000 * H.edgeCount ≤ 10110445039 * choose3 n + 1421802617280 * (n * n)`

yielding `π(K_4^3) ≤ 10110445039 / 18000000000 = 0.5616913910... < 5617 / 10000`,
within `3 · 10⁻⁵` of Razborov's `0.561666` (2010, *SIAM J. Discrete Math.* 24(3), 946–963)
in pure choice-free Lean 4 without Mathlib.
-/

namespace DiscreteMath.HypergraphTuran.K4Cert

private theorem hStage2 : ∀ r5Idx L, r5Idx < 2 ^ 5 → L < 1024 →
    isFree6 3 (btreeGet 5 reps5Tree r5Idx ||| (L <<< 10)) = true →
    ∃ r6Idx p, isBij6 p = true ∧
      applyPerm6 p (btreeGet 5 reps5Tree r5Idx ||| (L <<< 10)) = btreeGet 10 reps6Tree r6Idx := by
  intro r5Idx L hr5 hL hf
  by_cases hpad : 23 ≤ r5Idx
  · have heq := checkPadRange_sound 5 reps5Tree 23 9 chk_pad5 r5Idx hpad hr5
    rw [heq] at hf ⊢
    exact hExt_0 L hL hf
  · have hcases : r5Idx = 0 ∨ r5Idx = 1 ∨ r5Idx = 2 ∨ r5Idx = 3 ∨ r5Idx = 4 ∨ r5Idx = 5 ∨ r5Idx = 6 ∨ r5Idx = 7 ∨ r5Idx = 8 ∨ r5Idx = 9 ∨ r5Idx = 10 ∨ r5Idx = 11 ∨ r5Idx = 12 ∨ r5Idx = 13 ∨ r5Idx = 14 ∨ r5Idx = 15 ∨ r5Idx = 16 ∨ r5Idx = 17 ∨ r5Idx = 18 ∨ r5Idx = 19 ∨ r5Idx = 20 ∨ r5Idx = 21 ∨ r5Idx = 22 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hExt_0 L hL hf
    · exact hExt_1 L hL hf
    · exact hExt_2 L hL hf
    · exact hExt_3 L hL hf
    · exact hExt_4 L hL hf
    · exact hExt_5 L hL hf
    · exact hExt_6 L hL hf
    · exact hExt_7 L hL hf
    · exact hExt_8 L hL hf
    · exact hExt_9 L hL hf
    · exact hExt_10 L hL hf
    · exact hExt_11 L hL hf
    · exact hExt_12 L hL hf
    · exact hExt_13 L hL hf
    · exact hExt_14 L hL hf
    · exact hExt_15 L hL hf
    · exact hExt_16 L hL hf
    · exact hExt_17 L hL hf
    · exact hExt_18 L hL hf
    · exact hExt_19 L hL hf
    · exact hExt_20 L hL hf
    · exact hExt_21 L hL hf
    · exact hExt_22 L hL hf

private theorem hReps : ∀ r6Idx, evalCert6Fast 10000 q4_0 q4_1 q4_3 q4_7 q2Tree (btreeGet 10 reps6Tree r6Idx) ≤ (40441780156 : Int) := by
  intro r6Idx
  rcases btreeGet_in_range 10 reps6Tree r6Idx with ⟨j, hj, hjeq⟩
  rw [hjeq]
  by_cases hs0 : j < 120
  · exact hReps_shard_0 j (by omega) hs0
  by_cases hs1 : j < 240
  · exact hReps_shard_1 j (by omega) hs1
  by_cases hs2 : j < 360
  · exact hReps_shard_2 j (by omega) hs2
  by_cases hs3 : j < 480
  · exact hReps_shard_3 j (by omega) hs3
  by_cases hs4 : j < 600
  · exact hReps_shard_4 j (by omega) hs4
  by_cases hs5 : j < 720
  · exact hReps_shard_5 j (by omega) hs5
  by_cases hs6 : j < 840
  · exact hReps_shard_6 j (by omega) hs6
  by_cases hs7 : j < 964
  · exact hReps_shard_7 j (by omega) hs7
  have hpad := checkPadRange_sound 10 reps6Tree 964 60 chk_pad6 j (by omega) hj
  rw [hpad]
  exact hReps_shard_0 0 (by omega) (by omega)

private theorem edgeCount_le_choose3 {n : Nat} (H : Hypergraph3 n) : H.edgeCount ≤ choose3 n := by
  have hord : H.orderedEdgeCount ≤ n * (n - 1) * (n - 2) := by
    have hle : H.orderedEdgeCount ≤ sumFin n (fun a => sumFin n fun b => sumFin n fun c => if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then 1 else 0) := by
      unfold Hypergraph3.orderedEdgeCount
      apply sumFin_le_sumFin; intro a; apply sumFin_le_sumFin; intro b; apply sumFin_le_sumFin; intro c
      by_cases h1 : a = b; · subst h1; simp [H.irrefl12]
      by_cases h2 : a = c; · subst h2; simp [H.irrefl13]
      by_cases h3 : b = c; · subst h3; simp [H.irrefl23]
      simp [h1, h2, h3]; cases H.edge a b c <;> decide
    have hcnt : (sumFin n fun a => sumFin n fun b => sumFin n fun c => if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then 1 else 0) ≤ n * (n - 1) * (n - 2) := by
      have h1 : ∀ a b : Fin n, (sumFin n fun c => if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then 1 else 0) ≤ if decide (a ≠ b) then n - 2 else 0 := by
        intro a b; by_cases hab : a = b
        · subst hab; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumFin_const, Nat.mul_zero, Nat.le_refl]
        · simp only [hab, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
          have hsum : (sumFin n fun c => if decide (a ≠ c) && decide (b ≠ c) then 1 else 0) + (sumFin n fun c => if c = a then 1 else 0) + (sumFin n fun c => if c = b then 1 else 0) = n := by
            simp only [← sumFin_add]
            have hc : (sumFin n fun c => (if decide (a ≠ c) && decide (b ≠ c) then 1 else 0) + (if c = a then 1 else 0) + (if c = b then 1 else 0)) = sumFin n (fun _ => 1) := by
              apply sumFin_congr; intro c
              by_cases hca : c = a; · subst hca; simp [hab]
              by_cases hcb : c = b; · subst hcb; simp [Ne.symm hab]
              simp [Ne.symm hca, Ne.symm hcb, hca, hcb]
            rw [hc, sumFin_const, Nat.mul_one]
          rw [sumFin_ite_eq, sumFin_ite_eq] at hsum
          simp only [ne_eq] at hsum; omega
      have h2 : ∀ a : Fin n, (sumFin n fun b => if decide (a ≠ b) then n - 2 else 0) ≤ (n - 1) * (n - 2) := by
        intro a
        have hsum : (sumFin n fun b => if decide (a ≠ b) then 1 else 0) + (sumFin n fun b => if b = a then 1 else 0) = n := by
          rw [← sumFin_add]
          have hc : (sumFin n fun b => (if decide (a ≠ b) then 1 else 0) + (if b = a then 1 else 0)) = sumFin n (fun _ => 1) := by
            apply sumFin_congr; intro b; by_cases hba : b = a; · subst hba; simp
            simp [hba, Ne.symm hba]
          rw [hc, sumFin_const, Nat.mul_one]
        rw [sumFin_ite_eq] at hsum
        have hpull : (sumFin n fun b => if decide (a ≠ b) then n - 2 else 0) = (sumFin n fun b => if decide (a ≠ b) then 1 else 0) * (n - 2) := by
          rw [← sumFin_mul_right]; apply sumFin_congr; intro b; cases decide (a ≠ b) <;> simp
        rw [hpull]; exact Nat.mul_le_mul_right (n - 2) (by omega)
      calc (sumFin n fun a => sumFin n fun b => sumFin n fun c => if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then 1 else 0)
          ≤ sumFin n (fun a => sumFin n fun b => if decide (a ≠ b) then n - 2 else 0) := sumFin_le_sumFin (fun a => sumFin_le_sumFin (fun b => h1 a b))
        _ ≤ sumFin n (fun _ => (n - 1) * (n - 2)) := sumFin_le_sumFin h2
        _ = n * (n - 1) * (n - 2) := by rw [sumFin_const, Nat.mul_assoc]
    omega
  have h6e := H.orderedEdgeCount_eq_six_mul_edgeCount
  have h6c := six_mul_choose3 n
  omega

end DiscreteMath.HypergraphTuran.K4Cert

namespace DiscreteMath.HypergraphTuran

/-- **Exact Rational Flag-Algebra Upper Bound for Turán's Tetrahedron Problem `K_4^3` (`N = 6`)**:
    For EVERY `n : Nat` and EVERY `K_4^3`-free 3-uniform hypergraph `H` on `n` vertices,

      `18000000000 * H.edgeCount ≤ 10110445039 * choose3 n + 1421802617280 * (n * n)`,

    yielding `π(K_4^3) ≤ 10110445039 / 18000000000 = 0.5616913910... < 0.5617`
    (within `3 · 10⁻⁵` of Razborov's `0.561666` for Turán's tetrahedron problem). -/
theorem k4_turan_density_exact_bound (n : Nat) (H : Hypergraph3 n) (hF : H.IsK4Free) :
    18000000000 * H.edgeCount ≤ 10110445039 * choose3 n + 1421802617280 * (n * n) := by
  by_cases hn : 6 ≤ n
  · have hraw := k4_all_n_of_cert 10000 40441780156 5 10
      K4Cert.reps5Tree K4Cert.reps6Tree
      K4Cert.w4_0 K4Cert.w4_1 K4Cert.w4_3 K4Cert.w4_7 K4Cert.w2List
      K4Cert.q4_0 K4Cert.q4_1 K4Cert.q4_3 K4Cert.q4_7 K4Cert.q2Tree
      K4Cert.hq4_0 K4Cert.hq4_1 K4Cert.hq4_3 K4Cert.hq4_7 K4Cert.hq2
      K4Cert.hStage1 K4Cert.hStage2 K4Cert.hReps n hn H hF
    rcases K4Cert.chk_err with ⟨he4, he2⟩
    rw [he4, he2] at hraw
    omega
  · have hle := K4Cert.edgeCount_le_choose3 H
    have hsmall : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [choose3] at hle ⊢; omega)

/-- **Clean Decimal Flag-Algebra Corollary for Turán's Tetrahedron Problem (`π(K_4^3) ≤ 0.5617`)**:
    For EVERY `n : Nat` and EVERY `K_4^3`-free 3-uniform hypergraph `H` on `n` vertices,

      `10000 * H.edgeCount ≤ 5617 * choose3 n + 789891 * (n * n)`. -/
theorem k4_turan_density_upper_bound (n : Nat) (H : Hypergraph3 n) (hF : H.IsK4Free) :
    10000 * H.edgeCount ≤ 5617 * choose3 n + 789891 * (n * n) := by
  have h := k4_turan_density_exact_bound n H hF
  omega

end DiscreteMath.HypergraphTuran
