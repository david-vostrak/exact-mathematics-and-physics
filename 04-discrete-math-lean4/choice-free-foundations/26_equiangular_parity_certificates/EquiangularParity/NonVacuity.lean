/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

Constructive non-vacuity witnesses and sharpness certificates over RatQ:
  1. Exact Seidel matrix S_8 = I_8 - J_8 (alpha = 1/7, N = 8, d = 7) inhabiting
     EquiangularSeidelConfig RatQ 7 7 8, plus explicit PSD quadratic-form proof
     v^T (7 I_8 + S_8) v >= 0 for all v in K^8.
  2. Exact Seidel matrix S_6 = I_6 - J_6 (alpha = 1/5, N = 6, d = 5) inhabiting
     EquiangularSeidelConfig RatQ 5 5 6.
  3. Exact content(F) = 1 sharpness witness F(w) = (2w - 1)(w - 1) achieving
     sum (w_i^2 - w_i) = -1/4 (exact equality in lead2_four_sum_sq_sub_ge_neg_one).
  4. Exact content(F) = 2 sharpness witness F(w) = 2w(w - 1) achieving
     sum (w_i^2 - w_i) = 0 (exact equality in content2_sum_sq_sub_ge_zero).
-/
import EquiangularParity.Mod2ParityBounds

namespace EquiangularParity
open LOF

/-! ## 1. Explicit Non-Vacuity Witness for `EquiangularSeidelConfig K (n) (n) (n + 1)` -/

theorem isMonicAt_X_sub_one : IntPoly.IsMonicAt (IntPoly.X - 1) 1 := by
  have heq : IntPoly.X - (1 : IntPoly) = IntPoly.X + IntPoly.const (-1) := by
    ext i
    rw [IntPoly.coeff_sub, IntPoly.coeff_add, IntPoly.coeff_one, IntPoly.coeff_const]
    split <;> omega
  rw [heq]
  exact IntPoly.isMonicAt_X_add_const (-1)

theorem splitsAs_X_sub_one_pow {K : Type} [LinOrderedField K] (n : Nat) :
    SplitsAs ((IntPoly.X - 1) ^ n) 1 (List.replicate n (1 : K)) := by
  intro x
  rw [evalK_pow, evalK_sub, evalK_X, evalK_one, ofIntK_one, one_mul]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.map_cons, listProdK, powK_succ, ih, mul_comm]

theorem listSumK_replicate_one {K : Type} [LinOrderedField K] (n : Nat) :
    listSumK (List.replicate n (1 : K)) = ofNatK n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, listSumK, ih, ofNatK, add_comm]

theorem listSumSqK_replicate_one {K : Type} [LinOrderedField K] (n : Nat) :
    listSumSqK (List.replicate n (1 : K)) = ofNatK n := by
  unfold listSumSqK
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.map_cons, listSumK, one_mul, ih, ofNatK, add_comm]

/-- Constructive `EquiangularSeidelConfig K n n (n + 1)` witness for ANY `n ≥ 1`
    using `S_{n+1} = I_{n+1} - J_{n+1}` with Gram matrix `n I_{n+1} + S_{n+1} = (n+1) I_{n+1} - J_{n+1}`. -/
def witnessSeidelNegJ {K : Type} [LinOrderedField K] (n : Nat) (hn : 1 ≤ n) :
    EquiangularSeidelConfig K n n (n + 1) where
  S := seidelNegJ (n + 1)
  d_eff := n
  hd_eff_pos := hn
  hd_eff_le := Nat.le_refl n
  hd_eff_lt_N := Nat.lt_succ_self n
  Q := (IntPoly.X - 1) ^ n
  hQ_monic := by
    have h := IntPoly.hasLeadCoeffAt_pow isMonicAt_X_sub_one n
    rw [Nat.one_mul, Int.one_pow] at h
    exact h
  hCharFactor := by
    rw [Nat.add_sub_cancel_left, IntPoly.pow_one]
    exact charPoly_seidelNegJ n
  eigs := List.replicate n (1 : K)
  heigs_len := List.length_replicate
  hQ_splits := splitsAs_X_sub_one_pow n
  hTrace := by
    rw [listSumK_replicate_one, ← ofIntK_ofNat]
    congr 1; omega
  hFrob := by
    rw [listSumSqK_replicate_one, ← ofIntK_ofNat]
    congr 1
    have hsub : ((n + 1 : Nat) : Int) - (n : Int) = 1 := by omega
    have hsub2 : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
    rw [hsub, hsub2, Int.mul_one]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Non-vacuity witness at `α = 1/7` over constructive `RatQ`: `S_8 = I_8 - J_8` (`N = 8, d = 7`). -/
def witness_equiangular_1_7_d7_N8 : EquiangularSeidelConfig RatQ 7 7 8 :=
  witnessSeidelNegJ 7 (by omega)

/-- Non-vacuity witness at `α = 1/5` over constructive `RatQ`: `S_6 = I_6 - J_6` (`N = 6, d = 5`). -/
def witness_equiangular_1_5_d5_N6 : EquiangularSeidelConfig RatQ 5 5 6 :=
  witnessSeidelNegJ 5 (by omega)

theorem nonvacuity_equiangular_1_7_d7_N8 : Nonempty (EquiangularSeidelConfig RatQ 7 7 8) :=
  ⟨witness_equiangular_1_7_d7_N8⟩

/-- Exact Positive Semidefiniteness (PSD) proof for `G = n I_{n+1} + S_{n+1} = (n+1) I_{n+1} - J_{n+1}`:
    for ANY vector `v` of length `n + 1` in ANY linearly ordered field `K`,
    `v^T G v = (n + 1) ∑ v_i^2 - (∑ v_i)^2 ≥ 0`! -/
theorem witnessSeidelNegJ_psd {K : Type} [LinOrderedField K] (n : Nat) (v : List K)
    (hlen : v.length = n + 1) :
    0 ≤ ofNatK (n + 1) * listSumSqK v - listSumK v * listSumK v := by
  rw [← hlen]
  exact sub_nonneg.mpr (cauchy_schwarz_list v)

/-- Zero-variance integrality check on `S_8` (`a = 7, d = 7, N = 8`):
    `d * (4 Z_2) = (2 Z_1)^2` and `(2 * 7) ∣ (7*(8 - 7) + 7) = 14`, so `z = 1 ∈ Z`. -/
theorem witness_zero_variance_check_d7_N8 :
    let s1 : Int := 7 * (8 - 7)
    let s2 : Int := 8 * 7 - 49 * (8 - 7)
    (7 : Int) * (s2 + 2 * s1 + 7) = (s1 + 7) * (s1 + 7) ∧
    ((2 * 7 : Nat) : Int) ∣ (s1 + 7) := by
  decide

/-! ## 2. Exact Sharpness Witnesses for Content-1 (`-1/4`) and Content-2 (`0`) Bounds -/

/-- Exact `content(F) = 1` sharpness polynomial `F(w) = (2w - 1)(w - 1) = 2w^2 - 3w + 1`
    with roots `[1/2, 1]` over `RatQ`, achieving EXACT equality `4 * (∑ w_i^2 - ∑ w_i) = -1`! -/
theorem sharpness_content1_neg_quarter :
    let F : IntPoly := (IntPoly.scale 2 IntPoly.X - 1) * (IntPoly.X - 1)
    let ws : List RatQ := [invK (ofIntK 2), 1]
    IntPoly.HasLeadCoeffAt F 2 2 ∧
    ¬ IntPoly.PolyDivBy 2 F ∧
    SplitsAs F 2 ws ∧
    ofIntK 4 * (listSumSqK ws - listSumK ws) = ofIntK (-1) := by
  let F : IntPoly := (IntPoly.scale 2 IntPoly.X - 1) * (IntPoly.X - 1)
  let half : RatQ := invK (ofIntK 2)
  let ws : List RatQ := [half, 1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := IntPoly.hasLeadCoeffAt_mul IntPoly.hasLeadCoeffAt_twoX_sub_one isMonicAt_X_sub_one
    simpa [F] using h1
  · intro hdiv
    have h0 := hdiv 0
    have hc0 : F.coeff 0 = 1 := by decide
    rw [hc0] at h0
    omega
  · intro x
    rw [evalK_mul, evalK_sub, evalK_scale, evalK_X, evalK_one, evalK_sub, evalK_X, evalK_one]
    simp only [List.map_cons, List.map_nil, listProdK, mul_one]
    have h2half : ofIntK (K := RatQ) 2 * invK (ofIntK 2) = 1 := mul_inv_cancel (ofIntK 2) two_ne_zero
    rw [← mul_assoc]
    congr 1
    rw [mul_sub, h2half]
  · simp only [listSumSqK, List.map_cons, List.map_nil, listSumK, add_zero, one_mul]
    have h2half : ofIntK (K := RatQ) 2 * half = 1 := mul_inv_cancel (ofIntK 2) two_ne_zero
    have h4eq : ofIntK (K := RatQ) 4 = ofIntK 2 * ofIntK 2 := by rw [← ofIntK_mul]; rfl
    have hsub : (half * half + 1) - (half + 1) = half * half - half := by
      simp only [sub_eq_add_neg, neg_add]
      calc half * half + 1 + (-half + -1)
          = half * half + (1 + (-half + -1)) := add_assoc _ _ _
        _ = half * half + (-half + (1 + -1)) := by
              congr 1; rw [← add_assoc, add_comm (1 : RatQ) (-half), add_assoc]
        _ = half * half + -half := by rw [add_neg_cancel, add_zero]
    rw [hsub, mul_sub, h4eq]
    have ht1 : (ofIntK (K := RatQ) 2 * ofIntK 2) * (half * half) = 1 := by
      calc (ofIntK 2 * ofIntK 2) * (half * half)
          = (ofIntK 2 * half) * (ofIntK 2 * half) := by
              let A := ofIntK (K := RatQ) 2
              show (A * A) * (half * half) = (A * half) * (A * half)
              rw [mul_assoc, ← mul_assoc A half half, mul_comm A half, mul_assoc half,
                  ← mul_assoc, mul_comm half A]
        _ = 1 := by rw [h2half, one_mul]
    have ht2 : (ofIntK (K := RatQ) 2 * ofIntK 2) * half = ofIntK 2 := by
      rw [mul_assoc, h2half, mul_one]
    rw [ht1, ht2, ← ofIntK_one, ← ofIntK_sub]
    rfl

/-- Exact `content(F) = 2` sharpness polynomial `F(w) = 2w(w - 1)` with roots `[0, 1]`
    over `RatQ`, achieving EXACT equality `∑ (w_i^2 - w_i) = 0`! -/
theorem sharpness_content2_zero :
    let F : IntPoly := IntPoly.scale 2 (IntPoly.X * (IntPoly.X - 1))
    let ws : List RatQ := [0, 1]
    IntPoly.HasLeadCoeffAt F 2 2 ∧
    IntPoly.PolyDivBy 2 F ∧
    SplitsAs F 2 ws ∧
    listSumSqK ws - listSumK ws = 0 := by
  let F : IntPoly := IntPoly.scale 2 (IntPoly.X * (IntPoly.X - 1))
  let ws : List RatQ := [0, 1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hX : IntPoly.IsMonicAt IntPoly.X 1 := by
      have h := IntPoly.isMonicAt_X_add_const 0
      rw [IntPoly.const_zero, IntPoly.add_zero] at h
      exact h
    have hM := IntPoly.hasLeadCoeffAt_mul hX isMonicAt_X_sub_one
    have hS := IntPoly.hasLeadCoeffAt_scale (a := 2) hM
    simpa [F] using hS
  · exact IntPoly.polyDivBy_scale 2 _
  · intro x
    rw [evalK_scale, evalK_mul, evalK_X, evalK_sub, evalK_X, evalK_one]
    simp only [List.map_cons, List.map_nil, listProdK, mul_one, sub_eq_add_neg, neg_zero, add_zero]
  · simp only [listSumSqK, List.map_cons, List.map_nil, listSumK, mul_zero, one_mul,
               zero_add, add_zero, sub_self]

end EquiangularParity
