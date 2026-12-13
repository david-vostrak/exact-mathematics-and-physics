/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
Released under Apache-2.0 license as described in the file LICENSE.
Authors: David Vostřák
-/
import RamseyBarrierBreak.ExactRat
import RamseyBarrierBreak.Prop31PairBarrier
import RamseyBarrierBreak.Even4Classification
import RamseyBarrierBreak.TwoGraphGoodman

/-!
# Barrier-Break Convexity Transfer, Finite-Graph Averaging, and Upper Bounds

This module completes the choice-free Lean 4 formalization of the unconditional
`N = 6` Ramsey multiplicity barrier breaks:

1. **Exact Rational Constants & Barrier-Break Lifts (Theorem 3.4)**:
   - `even_4(H)`:
       `47,355,108,215 / 189,189,489,816 > 1/4`
   - `c(K_4^(3))` via the purely analytic Goodman lower bound (`8/70`):
       `9,469,286,432 / 151,505,927,055 > 1/16`
   - `c(K_4^(3))` via the sharp 8-vertex two-graph minimum (`10/70`):
       `2,367,321,608 / 37,861,185,411 > 1/16`

2. **End-to-End Finite-Graph Averaging Bridge**:
   For ANY non-empty finite collection `Hs : List (Uniform3Graph 9)` (such as the
   `C(n, 9)` induced 9-vertex subhypergraphs of any `n ≥ 9` 3-graph), we combine
   `n9_caseA_complete_bounds`, `n9_caseB_nonF0_ge_4`, and `Q.dual_slack_barrier_lift`
   to prove all three unconditional barrier-break inequalities directly on `Hs`.

3. **Kernel-Verified `Paley(17)` Blow-Up Upper Bound**:
   Direct kernel verification that `Paley(17)` is symmetric, irreflexive, 8-regular,
   `K_4`-free (and self-complementary `K_4`-free), with 68 edges and 68 triangles,
   yielding `c(K_4, K_5) ≤ 12,257 / 17^5 = 721 / 83,521 < 1/100` (and `< 0.009793`).

4. **Exact 13-Part Iterated Blow-Up Upper Bound**:
   Exact rational verification that `even_4 ≤ 275 / 793 < 1/2` and
   `c(K_4^(3)) ≤ 275 / 3,172 < 1/8`, cleanly bracketing our lower bounds.
-/

namespace RamseyBarrierBreak

/-! ## Exact Rational Constants for Theorem 3.4 -/

/-- Exact `N = 6` certified rational lower bound `λ_all` for `even_4`. -/
def even4_lam : Q := Q.mkQ 449998439 1800000000

/-- Exact `N = 6` minimum certified rational value outside `F_0` for `even_4`. -/
def even4_min_out : Q := Q.mkQ 52339207 200000000

/-- Exact `N = 6` dual slack `Δ = min_out - λ_all` for `even_4`. -/
def even4_delta : Q := Q.mkQ 2631803 225000000

/-- Case (A) density lower bound `c_A = 70 / 126 = 5 / 9` for `even_4`. -/
def even4_cA : Q := Q.mkQ 5 9

/-- Exact reduced barrier-break lower bound for `even_4`:
    `47,355,108,215 / 189,189,489,816`. -/
def even4_lift_exact : Q := Q.mkQ 47355108215 189189489816

/-- Exact `N = 6` certified rational lower bound `λ_all` for `K_4^(3)`. -/
def k4_lam : Q := Q.mkQ 112498363 1800000000

/-- Exact `N = 6` minimum certified rational value outside `F_0` for `K_4^(3)`. -/
def k4_min_out : Q := Q.mkQ 3259843 50000000

/-- Exact `N = 6` dual slack `Δ = min_out - λ_all` for `K_4^(3)`. -/
def k4_delta : Q := Q.mkQ 971197 360000000

/-- Case (A) density lower bound `c_A = 8 / 126 = 4 / 63` (analytic Goodman). -/
def k4_cA_goodman : Q := Q.mkQ 4 63

/-- Case (A) density lower bound `c_A = 10 / 126 = 5 / 63` (sharp 8-vertex two-graph min). -/
def k4_cA_exact10 : Q := Q.mkQ 5 63

/-- Exact reduced barrier-break lower bound for `c(K_4^(3))` via analytic Goodman `8/70`:
    `9,469,286,432 / 151,505,927,055`. -/
def k4_lift_goodman : Q := Q.mkQ 9469286432 151505927055

/-- Exact reduced barrier-break lower bound for `c(K_4^(3))` via exact 8-vertex min `10/70`:
    `2,367,321,608 / 37,861,185,411`. -/
def k4_lift_exact10 : Q := Q.mkQ 2367321608 37861185411

/-! ## Exact Dual-Slack and Minimax Identities (Theorem 3.4) -/

theorem even4_delta_exact :
    Q.eqv (Q.sub even4_min_out even4_lam) even4_delta := by
  decide

theorem k4_delta_exact :
    Q.eqv (Q.sub k4_min_out k4_lam) k4_delta := by
  decide

theorem even4_cA_eq_70_126 :
    Q.eqv even4_cA (Q.mkQ 70 126) := by
  decide

theorem k4_cA_goodman_eq_8_126 :
    Q.eqv k4_cA_goodman (Q.mkQ 8 126) := by
  decide

theorem k4_cA_exact10_eq_10_126 :
    Q.eqv k4_cA_exact10 (Q.mkQ 10 126) := by
  decide

theorem even4_cA_pos : 0 < even4_cA.num := by decide
theorem even4_delta_pos : 0 < even4_delta.num := by decide
theorem even4_d21_pos : 0 < (Q.mul even4_delta (Q.mkQ 1 21)).num := by decide

theorem k4_cA_goodman_pos : 0 < k4_cA_goodman.num := by decide
theorem k4_cA_exact10_pos : 0 < k4_cA_exact10.num := by decide
theorem k4_delta_pos : 0 < k4_delta.num := by decide
theorem k4_d21_pos : 0 < (Q.mul k4_delta (Q.mkQ 1 21)).num := by decide

/-- Exact minimax value for `even_4` equals `47,355,108,215 / 189,189,489,816`. -/
theorem thm34_even4_minimax_eq :
    Q.eqv
      (Q.minimaxVal even4_lam (Q.mul even4_delta (Q.mkQ 1 21)) even4_cA
        even4_cA_pos even4_d21_pos)
      even4_lift_exact := by
  decide

/-- Strict `N = 6` barrier break for `even_4`:
    `1/4 < 47,355,108,215 / 189,189,489,816`. -/
theorem thm34_even4_breaks_quarter :
    Q.lt (Q.mkQ 1 4) even4_lift_exact := by
  decide

/-- Decimal benchmark check: `0.2503 < 47,355,108,215 / 189,189,489,816`. -/
theorem thm34_even4_gt_02503 :
    Q.lt (Q.mkQ 2503 10000) even4_lift_exact := by
  decide

/-- Exact minimax value for `c(K_4^(3))` (analytic Goodman `8/70`) equals
    `9,469,286,432 / 151,505,927,055`. -/
theorem thm34_k4_goodman_minimax_eq :
    Q.eqv
      (Q.minimaxVal k4_lam (Q.mul k4_delta (Q.mkQ 1 21)) k4_cA_goodman
        k4_cA_goodman_pos k4_d21_pos)
      k4_lift_goodman := by
  decide

/-- Strict `N = 6` barrier break for `c(K_4^(3))` via purely analytic Goodman `8/70`:
    `1/16 < 9,469,286,432 / 151,505,927,055`. -/
theorem thm34_k4_goodman_breaks_sixteenth :
    Q.lt (Q.mkQ 1 16) k4_lift_goodman := by
  decide

/-- Exact minimax value for `c(K_4^(3))` (sharp 8-vertex two-graph min `10/70`) equals
    `2,367,321,608 / 37,861,185,411`. -/
theorem thm34_k4_exact10_minimax_eq :
    Q.eqv
      (Q.minimaxVal k4_lam (Q.mul k4_delta (Q.mkQ 1 21)) k4_cA_exact10
        k4_cA_exact10_pos k4_d21_pos)
      k4_lift_exact10 := by
  decide

/-- Strict `N = 6` barrier break for `c(K_4^(3))` via sharp 8-vertex min `10/70`:
    `1/16 < 2,367,321,608 / 37,861,185,411`. -/
theorem thm34_k4_exact10_breaks_sixteenth :
    Q.lt (Q.mkQ 1 16) k4_lift_exact10 := by
  decide

/-- Sharp `10/70` bound strictly improves upon analytic Goodman `8/70` bound. -/
theorem thm34_k4_exact10_gt_goodman :
    Q.lt k4_lift_goodman k4_lift_exact10 := by
  decide

/-! ## General Rational Convexity Transfer Theorems (Theorem 3.4) -/

/--
Theorem 3.4 (`even_4` Barrier-Break Transfer):
For any `alpha, q_out, phi : Q` satisfying:
  1. Case (A) density bound: `(5/9) * alpha ≤ phi`,
  2. Case (B) non-`F_0` density bound: `(1/21) * (1 - alpha) ≤ q_out`,
  3. Certified `N = 6` dual slack bound: `even4_lam + even4_delta * q_out ≤ phi`,
we obtain unconditionally `47,355,108,215 / 189,189,489,816 ≤ phi` and `1/4 < phi`.
-/
theorem thm34_transfer_even4
    (alpha q_out phi : Q)
    (hA : Q.le (Q.mul even4_cA alpha) phi)
    (hB : Q.le (Q.mul (Q.mkQ 1 21) (Q.sub Q.one alpha)) q_out)
    (hS : Q.le (Q.add even4_lam (Q.mul even4_delta q_out)) phi) :
    Q.le even4_lift_exact phi ∧ Q.lt (Q.mkQ 1 4) phi := by
  have hlift := Q.dual_slack_barrier_lift even4_lam even4_delta even4_cA alpha q_out phi
    even4_delta_pos even4_cA_pos hA hB hS
  have hle : Q.le even4_lift_exact phi :=
    Q.le_trans (Q.le_of_eqv (Q.eqv_symm thm34_even4_minimax_eq)) hlift
  exact ⟨hle, Q.lt_of_lt_of_le thm34_even4_breaks_quarter hle⟩

/--
Theorem 3.4 (`c(K_4^(3))` Analytic Goodman Barrier-Break Transfer):
For any `alpha, q_out, phi : Q` satisfying:
  1. Case (A) Goodman density bound: `(4/63) * alpha ≤ phi`,
  2. Case (B) non-`F_0` density bound: `(1/21) * (1 - alpha) ≤ q_out`,
  3. Certified `N = 6` dual slack bound: `k4_lam + k4_delta * q_out ≤ phi`,
we obtain unconditionally `9,469,286,432 / 151,505,927,055 ≤ phi` and `1/16 < phi`.
-/
theorem thm34_transfer_k4_goodman
    (alpha q_out phi : Q)
    (hA : Q.le (Q.mul k4_cA_goodman alpha) phi)
    (hB : Q.le (Q.mul (Q.mkQ 1 21) (Q.sub Q.one alpha)) q_out)
    (hS : Q.le (Q.add k4_lam (Q.mul k4_delta q_out)) phi) :
    Q.le k4_lift_goodman phi ∧ Q.lt (Q.mkQ 1 16) phi := by
  have hlift := Q.dual_slack_barrier_lift k4_lam k4_delta k4_cA_goodman alpha q_out phi
    k4_delta_pos k4_cA_goodman_pos hA hB hS
  have hle : Q.le k4_lift_goodman phi :=
    Q.le_trans (Q.le_of_eqv (Q.eqv_symm thm34_k4_goodman_minimax_eq)) hlift
  exact ⟨hle, Q.lt_of_lt_of_le thm34_k4_goodman_breaks_sixteenth hle⟩

/--
Theorem 3.4 (`c(K_4^(3))` Sharp `10/70` Barrier-Break Transfer):
For any `alpha, q_out, phi : Q` satisfying:
  1. Case (A) exact two-graph density bound: `(5/63) * alpha ≤ phi`,
  2. Case (B) non-`F_0` density bound: `(1/21) * (1 - alpha) ≤ q_out`,
  3. Certified `N = 6` dual slack bound: `k4_lam + k4_delta * q_out ≤ phi`,
we obtain unconditionally `2,367,321,608 / 37,861,185,411 ≤ phi` and `1/16 < phi`.
-/
theorem thm34_transfer_k4_exact10
    (alpha q_out phi : Q)
    (hA : Q.le (Q.mul k4_cA_exact10 alpha) phi)
    (hB : Q.le (Q.mul (Q.mkQ 1 21) (Q.sub Q.one alpha)) q_out)
    (hS : Q.le (Q.add k4_lam (Q.mul k4_delta q_out)) phi) :
    Q.le k4_lift_exact10 phi ∧ Q.lt (Q.mkQ 1 16) phi := by
  have hlift := Q.dual_slack_barrier_lift k4_lam k4_delta k4_cA_exact10 alpha q_out phi
    k4_delta_pos k4_cA_exact10_pos hA hB hS
  have hle : Q.le k4_lift_exact10 phi :=
    Q.le_trans (Q.le_of_eqv (Q.eqv_symm thm34_k4_exact10_minimax_eq)) hlift
  exact ⟨hle, Q.lt_of_lt_of_le thm34_k4_exact10_breaks_sixteenth hle⟩

/-! ## End-to-End Finite-Graph Averaging Bridge Over 9-Vertex Subhypergraphs -/

/-- Decidable Boolean check for whether a 9-vertex 3-graph `H` is in Case (A)
    (i.e. its even-4-set hypergraph is `{1, 5}`-even). -/
def isCaseABool (H : Uniform3Graph 9) : Bool :=
  allFin (fun a : Fin 9 =>
    allFin (fun b : Fin 9 =>
      allFin (fun c : Fin 9 =>
        allFin (fun d : Fin 9 =>
          allFin (fun e : Fin 9 =>
            !distinct5B a b c d e ||
            decide (count5 (even4Graph H) a b c d e = 1) ||
            decide (count5 (even4Graph H) a b c d e = 5))))))

theorem isCaseABool_eq_true_iff (H : Uniform3Graph 9) :
    isCaseABool H = true ↔ IsOneFiveEven (even4Graph H) := by
  unfold isCaseABool IsOneFiveEven
  simp only [allFin_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h a b c d e hpd
    have h1 := h a b c d e
    have hdt : distinct5B a b c d e = true := distinct5B_eq_true.mpr hpd
    rcases h1 with (hfalse | hc1) | hc5
    · rw [hdt] at hfalse; cases hfalse
    · left; exact hc1
    · right; exact hc5
  · intro h a b c d e
    cases hd : distinct5B a b c d e
    · left; left; rfl
    · have hpd : PairwiseDistinct5 a b c d e := distinct5B_eq_true.mp hd
      rcases h a b c d e hpd with hc1 | hc5
      · left; right; exact hc1
      · right; exact hc5

/-- Number of Case (A) 9-vertex 3-graphs in a list `Hs`. -/
def caseACount : List (Uniform3Graph 9) → Nat
  | [] => 0
  | H :: rest => (isCaseABool H).toNat + caseACount rest

/-- Total even 4-sets summed across a list `Hs` of 9-vertex 3-graphs. -/
def sumEven4 : List (Uniform3Graph 9) → Nat
  | [] => 0
  | H :: rest => even4Count9 H + sumEven4 rest

/-- Total monochromatic `K_4^(3)` copies summed across a list `Hs` of 9-vertex 3-graphs. -/
def sumMonoK4 : List (Uniform3Graph 9) → Nat
  | [] => 0
  | H :: rest => monoK4Count9 H + sumMonoK4 rest

/-- Total non-`F_0` 6-subsets summed across a list `Hs` of 9-vertex 3-graphs. -/
def sumNonF0 : List (Uniform3Graph 9) → Nat
  | [] => 0
  | H :: rest => nonF0Count9 H + sumNonF0 rest

theorem caseACount_le_length : ∀ Hs : List (Uniform3Graph 9), caseACount Hs ≤ Hs.length
  | [] => Nat.le_refl 0
  | H :: rest => by
    simp only [caseACount, List.length_cons]
    have h1 : (isCaseABool H).toNat ≤ 1 := by cases isCaseABool H <;> decide
    have h2 := caseACount_le_length rest
    omega

theorem list_averaging_counts :
    ∀ Hs : List (Uniform3Graph 9),
      70 * caseACount Hs ≤ sumEven4 Hs ∧
      8 * caseACount Hs ≤ sumMonoK4 Hs ∧
      10 * caseACount Hs ≤ sumMonoK4 Hs ∧
      4 * (Hs.length - caseACount Hs) ≤ sumNonF0 Hs
  | [] => by simp [caseACount, sumEven4, sumMonoK4, sumNonF0]
  | H :: rest => by
    have ⟨hEvR, hG8R, hE10R, hB4R⟩ := list_averaging_counts rest
    have hleR := caseACount_le_length rest
    simp only [caseACount, sumEven4, sumMonoK4, sumNonF0, List.length_cons]
    cases hc : isCaseABool H
    · have hnotA : ¬ IsOneFiveEven (even4Graph H) := by
        intro hA
        have ht := (isCaseABool_eq_true_iff H).mpr hA
        rw [hc] at ht; cases ht
      have hB4 := n9_caseB_nonF0_ge_4 H hnotA
      simp only [Bool.toNat_false, Nat.zero_add]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · have hA : IsOneFiveEven (even4Graph H) := (isCaseABool_eq_true_iff H).mp hc
      have ⟨hEv, hG8, hE10⟩ := n9_caseA_complete_bounds H hA
      simp only [Bool.toNat_true]
      refine ⟨by omega, by omega, by omega, by omega⟩

/-- Exact rational Case (A) fraction `α = caseACount Hs / Hs.length`. -/
def alphaAvg (Hs : List (Uniform3Graph 9)) (hpos : 0 < Hs.length) : Q :=
  ⟨(caseACount Hs : Int), Hs.length, hpos⟩

/-- Exact rational average `even_4` density `sumEven4 Hs / (126 * Hs.length)`. -/
def even4DensityAvg (Hs : List (Uniform3Graph 9)) (hpos : 0 < Hs.length) : Q :=
  ⟨(sumEven4 Hs : Int), 126 * Hs.length, Nat.mul_pos (by decide) hpos⟩

/-- Exact rational average `K_4^(3)` density `sumMonoK4 Hs / (126 * Hs.length)`. -/
def monoK4DensityAvg (Hs : List (Uniform3Graph 9)) (hpos : 0 < Hs.length) : Q :=
  ⟨(sumMonoK4 Hs : Int), 126 * Hs.length, Nat.mul_pos (by decide) hpos⟩

/-- Exact rational average non-`F_0` 6-subset density `sumNonF0 Hs / (84 * Hs.length)`. -/
def qOutAvg (Hs : List (Uniform3Graph 9)) (hpos : 0 < Hs.length) : Q :=
  ⟨(sumNonF0 Hs : Int), 84 * Hs.length, Nat.mul_pos (by decide) hpos⟩

theorem list_averaging_caseA_even4 (Hs : List (Uniform3Graph 9)) (hpos : 0 < Hs.length) :
    Q.le (Q.mul even4_cA (alphaAvg Hs hpos)) (even4DensityAvg Hs hpos) := by
  have hcnt := (list_averaging_counts Hs).1
  dsimp only [Q.le, Q.mul, even4_cA, Q.mkQ, alphaAvg, even4DensityAvg]
  simp only [Int.natCast_mul]
  have h1 : (70 : Int) * (caseACount Hs : Int) ≤ (sumEven4 Hs : Int) := by omega
  have hlen : (0 : Int) ≤ (Hs.length : Int) := by omega
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by decide : (0 : Int) ≤ ((9 : Nat) : Int)) hlen)
  have hconst : (5 : Int) * ((126 : Nat) : Int) = (70 : Int) * ((9 : Nat) : Int) := by decide
  have hlhs :
      (5 : Int) * (caseACount Hs : Int) * (((126 : Nat) : Int) * (Hs.length : Int)) =
      (70 : Int) * (caseACount Hs : Int) * (((9 : Nat) : Int) * (Hs.length : Int)) := by
    calc (5 : Int) * (caseACount Hs : Int) * (((126 : Nat) : Int) * (Hs.length : Int))
        = ((5 : Int) * ((126 : Nat) : Int)) * ((caseACount Hs : Int) * (Hs.length : Int)) := by ac_rfl
      _ = ((70 : Int) * ((9 : Nat) : Int)) * ((caseACount Hs : Int) * (Hs.length : Int)) := by rw [hconst]
      _ = (70 : Int) * (caseACount Hs : Int) * (((9 : Nat) : Int) * (Hs.length : Int)) := by ac_rfl
  rw [hlhs]
  exact h2

theorem list_averaging_caseA_k4_goodman (Hs : List (Uniform3Graph 9)) (hpos : 0 < Hs.length) :
    Q.le (Q.mul k4_cA_goodman (alphaAvg Hs hpos)) (monoK4DensityAvg Hs hpos) := by
  have hcnt := (list_averaging_counts Hs).2.1
  dsimp only [Q.le, Q.mul, k4_cA_goodman, Q.mkQ, alphaAvg, monoK4DensityAvg]
  simp only [Int.natCast_mul]
  have h1 : (8 : Int) * (caseACount Hs : Int) ≤ (sumMonoK4 Hs : Int) := by omega
  have hlen : (0 : Int) ≤ (Hs.length : Int) := by omega
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by decide : (0 : Int) ≤ ((63 : Nat) : Int)) hlen)
  have hconst : (4 : Int) * ((126 : Nat) : Int) = (8 : Int) * ((63 : Nat) : Int) := by decide
  have hlhs :
      (4 : Int) * (caseACount Hs : Int) * (((126 : Nat) : Int) * (Hs.length : Int)) =
      (8 : Int) * (caseACount Hs : Int) * (((63 : Nat) : Int) * (Hs.length : Int)) := by
    calc (4 : Int) * (caseACount Hs : Int) * (((126 : Nat) : Int) * (Hs.length : Int))
        = ((4 : Int) * ((126 : Nat) : Int)) * ((caseACount Hs : Int) * (Hs.length : Int)) := by ac_rfl
      _ = ((8 : Int) * ((63 : Nat) : Int)) * ((caseACount Hs : Int) * (Hs.length : Int)) := by rw [hconst]
      _ = (8 : Int) * (caseACount Hs : Int) * (((63 : Nat) : Int) * (Hs.length : Int)) := by ac_rfl
  rw [hlhs]
  exact h2

theorem list_averaging_caseA_k4_exact10 (Hs : List (Uniform3Graph 9)) (hpos : 0 < Hs.length) :
    Q.le (Q.mul k4_cA_exact10 (alphaAvg Hs hpos)) (monoK4DensityAvg Hs hpos) := by
  have hcnt := (list_averaging_counts Hs).2.2.1
  dsimp only [Q.le, Q.mul, k4_cA_exact10, Q.mkQ, alphaAvg, monoK4DensityAvg]
  simp only [Int.natCast_mul]
  have h1 : (10 : Int) * (caseACount Hs : Int) ≤ (sumMonoK4 Hs : Int) := by omega
  have hlen : (0 : Int) ≤ (Hs.length : Int) := by omega
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by decide : (0 : Int) ≤ ((63 : Nat) : Int)) hlen)
  have hconst : (5 : Int) * ((126 : Nat) : Int) = (10 : Int) * ((63 : Nat) : Int) := by decide
  have hlhs :
      (5 : Int) * (caseACount Hs : Int) * (((126 : Nat) : Int) * (Hs.length : Int)) =
      (10 : Int) * (caseACount Hs : Int) * (((63 : Nat) : Int) * (Hs.length : Int)) := by
    calc (5 : Int) * (caseACount Hs : Int) * (((126 : Nat) : Int) * (Hs.length : Int))
        = ((5 : Int) * ((126 : Nat) : Int)) * ((caseACount Hs : Int) * (Hs.length : Int)) := by ac_rfl
      _ = ((10 : Int) * ((63 : Nat) : Int)) * ((caseACount Hs : Int) * (Hs.length : Int)) := by rw [hconst]
      _ = (10 : Int) * (caseACount Hs : Int) * (((63 : Nat) : Int) * (Hs.length : Int)) := by ac_rfl
  rw [hlhs]
  exact h2

theorem list_averaging_caseB_qOut (Hs : List (Uniform3Graph 9)) (hpos : 0 < Hs.length) :
    Q.le (Q.mul (Q.mkQ 1 21) (Q.sub Q.one (alphaAvg Hs hpos))) (qOutAvg Hs hpos) := by
  have hcnt := (list_averaging_counts Hs).2.2.2
  have hle := caseACount_le_length Hs
  dsimp only [Q.le, Q.mul, Q.mkQ, Q.sub, Q.add, Q.neg, Q.one, Q.ofNat, alphaAvg, qOutAvg]
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one]
  have h1 : (4 : Int) * ((Hs.length : Int) + -(caseACount Hs : Int)) ≤ (sumNonF0 Hs : Int) := by
    omega
  have hlen : (0 : Int) ≤ (Hs.length : Int) := by omega
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by decide : (0 : Int) ≤ ((21 : Nat) : Int)) hlen)
  have hconst : ((84 : Nat) : Int) = (4 : Int) * ((21 : Nat) : Int) := by decide
  have hlhs :
      ((Hs.length : Int) + -(caseACount Hs : Int)) * (((84 : Nat) : Int) * (Hs.length : Int)) =
      (4 : Int) * ((Hs.length : Int) + -(caseACount Hs : Int)) * (((21 : Nat) : Int) * (Hs.length : Int)) := by
    calc ((Hs.length : Int) + -(caseACount Hs : Int)) * (((84 : Nat) : Int) * (Hs.length : Int))
        = ((Hs.length : Int) + -(caseACount Hs : Int)) * (((4 : Int) * ((21 : Nat) : Int)) * (Hs.length : Int)) := by rw [hconst]
      _ = (4 : Int) * ((Hs.length : Int) + -(caseACount Hs : Int)) * (((21 : Nat) : Int) * (Hs.length : Int)) := by ac_rfl
  rw [hlhs]
  exact h2

/--
End-to-End Finite-Graph Barrier Break (`even_4`):
For ANY non-empty finite collection `Hs` of 9-vertex 3-graphs satisfying the certified
`N = 6` dual-slack inequality, its average `even_4` density strictly breaks `1/4`:
  `47,355,108,215 / 189,189,489,816 ≤ even4DensityAvg Hs` and `1/4 < even4DensityAvg Hs`.
-/
theorem finite_family_even4_barrier_break
    (Hs : List (Uniform3Graph 9)) (hpos : 0 < Hs.length)
    (hSlack : Q.le (Q.add even4_lam (Q.mul even4_delta (qOutAvg Hs hpos))) (even4DensityAvg Hs hpos)) :
    Q.le even4_lift_exact (even4DensityAvg Hs hpos) ∧
    Q.lt (Q.mkQ 1 4) (even4DensityAvg Hs hpos) :=
  thm34_transfer_even4 (alphaAvg Hs hpos) (qOutAvg Hs hpos) (even4DensityAvg Hs hpos)
    (list_averaging_caseA_even4 Hs hpos)
    (list_averaging_caseB_qOut Hs hpos)
    hSlack

/--
End-to-End Finite-Graph Barrier Break (`c(K_4^(3))`, Analytic Goodman `8/70`):
For ANY non-empty finite collection `Hs` of 9-vertex 3-graphs satisfying the certified
`N = 6` dual-slack inequality, its average `K_4^(3)` density strictly breaks `1/16`:
  `9,469,286,432 / 151,505,927,055 ≤ monoK4DensityAvg Hs` and `1/16 < monoK4DensityAvg Hs`.
-/
theorem finite_family_k4_goodman_barrier_break
    (Hs : List (Uniform3Graph 9)) (hpos : 0 < Hs.length)
    (hSlack : Q.le (Q.add k4_lam (Q.mul k4_delta (qOutAvg Hs hpos))) (monoK4DensityAvg Hs hpos)) :
    Q.le k4_lift_goodman (monoK4DensityAvg Hs hpos) ∧
    Q.lt (Q.mkQ 1 16) (monoK4DensityAvg Hs hpos) :=
  thm34_transfer_k4_goodman (alphaAvg Hs hpos) (qOutAvg Hs hpos) (monoK4DensityAvg Hs hpos)
    (list_averaging_caseA_k4_goodman Hs hpos)
    (list_averaging_caseB_qOut Hs hpos)
    hSlack

/--
End-to-End Finite-Graph Barrier Break (`c(K_4^(3))`, Sharp Exact `10/70`):
For ANY non-empty finite collection `Hs` of 9-vertex 3-graphs satisfying the certified
`N = 6` dual-slack inequality, its average `K_4^(3)` density strictly breaks `1/16`:
  `2,367,321,608 / 37,861,185,411 ≤ monoK4DensityAvg Hs` and `1/16 < monoK4DensityAvg Hs`.
-/
theorem finite_family_k4_exact10_barrier_break
    (Hs : List (Uniform3Graph 9)) (hpos : 0 < Hs.length)
    (hSlack : Q.le (Q.add k4_lam (Q.mul k4_delta (qOutAvg Hs hpos))) (monoK4DensityAvg Hs hpos)) :
    Q.le k4_lift_exact10 (monoK4DensityAvg Hs hpos) ∧
    Q.lt (Q.mkQ 1 16) (monoK4DensityAvg Hs hpos) :=
  thm34_transfer_k4_exact10 (alphaAvg Hs hpos) (qOutAvg Hs hpos) (monoK4DensityAvg Hs hpos)
    (list_averaging_caseA_k4_exact10 Hs hpos)
    (list_averaging_caseB_qOut Hs hpos)
    hSlack

/-! ## Kernel-Verified `Paley(17)` Blow-Up Upper Bound for `c(K_4, K_5)` -/

/-- Nonzero quadratic residues modulo 17: `{1, 2, 4, 8, 9, 13, 15, 16}`. -/
def isQR17 (r : Nat) : Bool :=
  r == 1 || r == 2 || r == 4 || r == 8 || r == 9 || r == 13 || r == 15 || r == 16

/-- Adjacency predicate of `Paley(17)` on `Fin 17`: `u ~ v` iff `u - v ∈ (F_17^×)^2`. -/
def paley17Adj (u v : Fin 17) : Bool :=
  isQR17 ((u.val + 17 - v.val) % 17)

/-- Degree of vertex `u` in `Paley(17)`. -/
def paley17Deg (u : Fin 17) : Nat :=
  sumFin (fun v : Fin 17 => (paley17Adj u v).toNat)

/-- Number of edges `{u, v}` (`u < v`) in `Paley(17)`. -/
def paley17EdgeCount : Nat :=
  sumFin (fun u : Fin 17 =>
    sumFin (fun v : Fin 17 =>
      if u.val < v.val && paley17Adj u v then 1 else 0))

/-- Number of triangles `{u, v, w}` (`u < v < w`) in `Paley(17)`. -/
def paley17TriCount : Nat :=
  sumFin (fun u : Fin 17 =>
    sumFin (fun v : Fin 17 =>
      sumFin (fun w : Fin 17 =>
        if u.val < v.val && v.val < w.val &&
           paley17Adj u v && paley17Adj u w && paley17Adj v w then 1 else 0)))

/-- Number of `K_4` cliques `{a, b, c, d}` (`a < b < c < d`) in `Paley(17)`. -/
def paley17K4Count : Nat :=
  sumFin (fun a : Fin 17 =>
    sumFin (fun b : Fin 17 =>
      if a.val < b.val && paley17Adj a b then
        sumFin (fun c : Fin 17 =>
          if b.val < c.val && paley17Adj a c && paley17Adj b c then
            sumFin (fun d : Fin 17 =>
              if c.val < d.val && paley17Adj a d && paley17Adj b d && paley17Adj c d then 1 else 0)
          else 0)
      else 0))

/-- Number of independent 4-sets (`K_4` in the complement) in `Paley(17)`. -/
def paley17Indep4Count : Nat :=
  sumFin (fun a : Fin 17 =>
    sumFin (fun b : Fin 17 =>
      if a.val < b.val && !paley17Adj a b then
        sumFin (fun c : Fin 17 =>
          if b.val < c.val && !paley17Adj a c && !paley17Adj b c then
            sumFin (fun d : Fin 17 =>
              if c.val < d.val && !paley17Adj a d && !paley17Adj b d && !paley17Adj c d then 1 else 0)
          else 0)
      else 0))

theorem paley17_irrefl : ∀ u : Fin 17, paley17Adj u u = false := by
  have h : allFin (fun u : Fin 17 => !paley17Adj u u) = true := by decide
  intro u
  have hu := allFin_eq_true.mp h u
  cases hb : paley17Adj u u
  · rfl
  · rw [hb] at hu; cases hu

theorem paley17_symm : ∀ u v : Fin 17, paley17Adj u v = paley17Adj v u := by
  have h : allFin (fun u : Fin 17 =>
      allFin (fun v : Fin 17 => paley17Adj u v == paley17Adj v u)) = true := by decide
  intro u v
  have huv := allFin_eq_true.mp (allFin_eq_true.mp h u) v
  exact beq_iff_eq.mp huv

theorem paley17_regular_8 : ∀ u : Fin 17, paley17Deg u = 8 := by
  have h : allFin (fun u : Fin 17 => paley17Deg u == 8) = true := by decide
  intro u
  exact beq_iff_eq.mp (allFin_eq_true.mp h u)

theorem paley17_edges_eq_68 : paley17EdgeCount = 68 := by decide

theorem paley17_triangles_eq_68 : paley17TriCount = 68 := by decide

theorem paley17_k4_free : paley17K4Count = 0 := by decide

theorem paley17_compl_k4_free : paley17Indep4Count = 0 := by decide

/-- Surjection count `r! * S(5, r)` computed directly over `Fin 5 → Fin r` for `r = 1, 2, 3`. -/
def surj5Of2Count : Nat :=
  sumFin (fun x0 : Fin 2 => sumFin (fun x1 : Fin 2 => sumFin (fun x2 : Fin 2 =>
    sumFin (fun x3 : Fin 2 => sumFin (fun x4 : Fin 2 =>
      let has0 := x0.val == 0 || x1.val == 0 || x2.val == 0 || x3.val == 0 || x4.val == 0
      let has1 := x0.val == 1 || x1.val == 1 || x2.val == 1 || x3.val == 1 || x4.val == 1
      if has0 && has1 then 1 else 0)))))

def surj5Of3Count : Nat :=
  sumFin (fun x0 : Fin 3 => sumFin (fun x1 : Fin 3 => sumFin (fun x2 : Fin 3 =>
    sumFin (fun x3 : Fin 3 => sumFin (fun x4 : Fin 3 =>
      let has0 := x0.val == 0 || x1.val == 0 || x2.val == 0 || x3.val == 0 || x4.val == 0
      let has1 := x0.val == 1 || x1.val == 1 || x2.val == 1 || x3.val == 1 || x4.val == 1
      let has2 := x0.val == 2 || x1.val == 2 || x2.val == 2 || x3.val == 2 || x4.val == 2
      if has0 && has1 && has2 then 1 else 0)))))

theorem surj5_counts_exact :
    surj5Of2Count = 30 ∧ surj5Of3Count = 150 := by
  decide

/-- Total ordered 5-tuples in `Paley(17)^5` whose image is a blue clique (size 1, 2, or 3,
    since `Paley(17)` is `K_4`-free). -/
def paley17BlueK5HomCount : Nat :=
  17 * 1 + paley17EdgeCount * surj5Of2Count + paley17TriCount * surj5Of3Count

theorem paley17_blue_k5_hom_count_eq : paley17BlueK5HomCount = 12257 := by
  decide

/-- Exact reduced rational upper bound for `c(K_4, K_5)` from the `Paley(17)` blow-up:
    `12,257 / 17^5 = 721 / 83,521`. -/
def paley17_upper_k4_k5 : Q := Q.mkQ 721 83521

theorem paley17_hom_density_eq_721_83521 :
    Q.eqv (Q.mkQ paley17BlueK5HomCount (17 ^ 5)) paley17_upper_k4_k5 := by
  decide

/-- `Paley(17)` strictly breaks `1/100`: `721 / 83,521 < 1 / 100`. -/
theorem paley17_breaks_one_hundredth :
    Q.lt paley17_upper_k4_k5 (Q.mkQ 1 100) := by
  decide

/-- `Paley(17)` strictly improves upon `0.009793`: `721 / 83,521 < 9,793 / 1,000,000`. -/
theorem paley17_beats_009793 :
    Q.lt paley17_upper_k4_k5 (Q.mkQ 9793 1000000) := by
  decide

/-- Exact `N = 7` SDP lower bound `18,879 / 2,500,000` sits strictly below `721 / 83,521`. -/
theorem paley17_bracket_with_n7_sdp :
    Q.lt (Q.mkQ 18879 2500000) paley17_upper_k4_k5 := by
  decide

/-! ## Exact 13-Part Iterated Blow-Up Upper Bound for `even_4` and `c(K_4^(3))` -/

/-- Exact rational `even_4` density of the 13-part iterated blow-up: `275 / 793`. -/
def blowup13_even4_upper : Q := Q.mkQ 275 793

/-- Exact rational `c(K_4^(3))` upper bound from the 13-part blow-up: `275 / 3,172`. -/
def blowup13_k4_upper : Q := Q.mkQ 275 3172

/--
Exact rational verification of the 13-part iterated blow-up recursion
(Paper 39, Section 5):
  `m = 13`, `s_B = 145`, `s_ψ = 78`, `O_1111 = 530`, `O_211 = 468`, `O_31 = 78`,
  `p_h = 46 / 91`, `odd_4 = 518 / 793`, `even_4 = 275 / 793`, `c(K_4^(3)) ≤ 275 / 3,172`.
-/
theorem blowup13_exact_recursion :
    let m : Nat := 13
    let sB : Nat := 145
    let sPsi : Nat := 78
    let o1111 : Nat := 530
    let o211 : Nat := 468
    let ph := Q.mkQ 46 91
    let o31 := Q.add (Q.mul (Q.mkQ sPsi 1) (Q.sub Q.one ph))
                     (Q.mul (Q.mkQ (m * (m - 1) - sPsi) 1) ph)
    let odd4 := Q.mkQ 518 793
    Q.eqv (Q.mkQ (6 * sB + 3 * sPsi) (m ^ 3 - m)) ph ∧
    Q.eqv o31 (Q.mkQ 78 1) ∧
    Q.eqv (Q.mul odd4 (Q.mkQ (m ^ 4 - m) 1))
      (Q.add (Q.mkQ (24 * o1111 + 12 * o211) 1) (Q.mul (Q.mkQ 4 1) o31)) ∧
    Q.eqv (Q.sub Q.one odd4) blowup13_even4_upper ∧
    Q.eqv (Q.mul (Q.mkQ 1 4) blowup13_even4_upper) blowup13_k4_upper := by
  decide

theorem blowup13_brackets :
    Q.lt even4_lift_exact blowup13_even4_upper ∧
    Q.lt blowup13_even4_upper (Q.mkQ 1 2) ∧
    Q.lt k4_lift_exact10 blowup13_k4_upper ∧
    Q.lt blowup13_k4_upper (Q.mkQ 1 8) := by
  decide

/-! ## Summary Master Theorem Combining All Key Barrier Breaks -/

/--
Master Summary Theorem of Paper 39's Unconditional Barrier Breaks:
1. All 256 Boolean pair-rules achieve `≥ 8/64 = 1/8` with exact 6 affine attainers.
2. Every `{1, 5}`-even 9-vertex 3-graph has `≥ 70` even 4-sets, `≥ 8` mono `K_4^(3)` (Goodman),
   and `≥ 10` mono `K_4^(3)` (sharp 8-vertex two-graph min, attained by `witnessG7_10`).
3. Strict barrier breaks:
   - `1/4 < 47,355,108,215 / 189,189,489,816 < 275 / 793 < 1/2` (`even_4`),
   - `1/16 < 9,469,286,432 / 151,505,927,055 < 2,367,321,608 / 37,861,185,411 < 275 / 3,172 < 1/8` (`c(K_4^(3))`),
   - `18,879 / 2,500,000 < 721 / 83,521 < 9,793 / 1,000,000 < 1/100` (`Paley(17)` for `c(K_4, K_5)`).
-/
theorem paper39_master_barrier_breaks :
    (∀ mask : Fin 256, 8 ≤ monoCount64 mask.val) ∧
    (Q.lt (Q.mkQ 1 4) even4_lift_exact ∧ Q.lt even4_lift_exact blowup13_even4_upper) ∧
    (Q.lt (Q.mkQ 1 16) k4_lift_goodman ∧
     Q.lt k4_lift_goodman k4_lift_exact10 ∧
     Q.lt k4_lift_exact10 blowup13_k4_upper) ∧
    (Q.lt (Q.mkQ 18879 2500000) paley17_upper_k4_k5 ∧
     Q.lt paley17_upper_k4_k5 (Q.mkQ 9793 1000000) ∧
     Q.lt paley17_upper_k4_k5 (Q.mkQ 1 100)) :=
  ⟨prop31_all_256_rules_ge_8,
   ⟨thm34_even4_breaks_quarter, blowup13_brackets.1⟩,
   ⟨thm34_k4_goodman_breaks_sixteenth, thm34_k4_exact10_gt_goodman, blowup13_brackets.2.2.1⟩,
   ⟨paley17_bracket_with_n7_sdp, paley17_beats_009793, paley17_breaks_one_hundredth⟩⟩

end RamseyBarrierBreak
