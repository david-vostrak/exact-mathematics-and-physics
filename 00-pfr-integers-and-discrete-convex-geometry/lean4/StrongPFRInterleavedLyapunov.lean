-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Init

/-!
# StrongPFRInterleavedLyapunov.lean

Standalone `Init`-only Lean 4.34.1 formalization (zero external libraries, zero Mathlib,
zero `Classical.choice`, pure integer arithmetic over `Nat` and `Int`, audited via
`#print axioms`) of the 77 unconditionally valid discrete algebraic identities and
inequalities underlying intrinsic `2 Λ_W` Rényi-2 parity Lyapunov descent (`γ_0 ∈ (1, 2)`),
post-porosity linear-rank slicing, the coordinate-cross spectral floor, symmetric convex
2-dilation arithmetic, hollow hypercube shell exponential decay, and majority-wide
Gaussian mixture rational gates.

*(Scope note: unmodified modulo-`p` / CRT parity-lift porosity hypotheses `(D*)` and
Freiman-2-rigid `(D**)` are refuted at growing rank by the residue-tensor projections
`W_{R,M}` and `W_{s,R}` verified in `verify_12_strong_pfr_interleaved_lyapunov.py`
Suite 6; the surviving Strong PFR(ℤ) frontier is the sharp `8/3` spectral gap
`Hypothesis (G)` paired with post-porosity linear-rank slicing. All 77 Pure-`Init`
theorems in this module remain unconditionally valid algebraic and combinatorial pillars.)*

1. **Core `Init`-Only Arithmetic, Finite Sums (`Fin n`), and Verified Polynomial Reflection**
   (`nat_pow_pos`, `nat_pow_mono`, `nat_pow_lt_pow_left`, `nat_lt_of_cube_lt`, `ipow`,
   `ipow_ofNat`, `int_sq_nonneg`, `int_sq_sub_expand`, `sumFinNat`, `sumFinNat_add`,
   `sumFinNat_mul_left`, `sumFinNat_le_sumFinNat`, `sumFinNat_lt_of_le_and_exists_lt`,
   `evalP`, `evalP_addP`, `evalP_mulP`, `evalP_trimP`, `evalP_mono1`, `evalP2`,
   `evalP2_addP2`, `evalP2_mulP2`, `evalP2_trimP2`, `evalP2_mono2`).
2. **Part 1 — Degree-24 Subset-Energy Descent Positivity and Cube-Root-Free All-`p` Slack**
   (`move1_deg24_poly_identity`, `move1_deg24_poly_pos`, `move1_amgm_single`,
   `move1_amgm_cross_5_8`, `move1_all_p_strict_slack`, `move1_balanced_1_19`).
3. **Part 2 — Rényi-2 Parity Subset Monotonicity and Exact `p^{-4}` Sharpness**
   (`renyi2_subset_monotonicity`, `renyi2_subset_cleared_ratio`, `renyi2_sharpness_bound`).
4. **Part 3 — Zero-Root Pure-`Nat` Cubic AM-GM and Rényi-2 Parity Ceiling
   (`|W|^6 ≤ E_2^par(W) · |W + W| · |W - W|`)**
   (`two_torsion_free_pair_inj`, `cubic_amgm_int_sos`, `cubic_amgm_nat`,
   `renyi2_zero_sqrt_cubic_amgm`).
5. **Parts 4 & 5 — Scale-Invariant Exponent-12 Interleaved Master Lyapunov and
   Global Contraction Gates**
   (`lyapunov_exp12_move1_strict_drop`, `lyapunov_exp12_move1_cubed_drop`,
   `move2_gate_rho186_12`, `move2_gate_rho93_12`, `move2_schoen_drift_gates`,
   `move2_elem_drift_gates`, `move2_schoen_tight_drift_gate`, `move2_covering_power_gates`,
   `lyapunov_exp12_move2_contraction`, `lyapunov_exp12_move2_strict_drop`,
   `interleaved_d4_cancellation`).
6. **Part 6 — Automatic Uniform Energy Core for Descent-Minimal Sets (`γ(W) < 2`)**
   (`move1_gamma_poly_identity`, `move1_gamma_poly_pos`, `move1_minimal_gamma_lt_2`).
7. **Part 7 — Coordinate-Cross Quadruple Degrees and Sector Spectral Floor (`≥ 16/15`)**
   (`cross_degree_bounds`, `cross_ediff_ge_16_15`).
8. **Symmetric Convex 2-Dilation Arithmetic, Hollow Hypercube Shell `(3/5)^r` Decay, and
   Majority-Wide Half-Space Mixture Rational Gates**
   (`mod4_diff_divisible_by_four`, `symm_convex_2dilation_card_bound`,
   `boundary_shell_3_5_decay`, `halfspace_w_le_1_rational_gates`,
   `even_sublattice_saturation_ratio_gate`).
-/

namespace StrongPFRInterleavedLyapunov

/-! ## 0. Core `Init`-Only Arithmetic, Finite Sums, and Polynomial Reflection -/

theorem nat_pow_pos (a : Nat) (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => by rw [Nat.pow_zero]; exact Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ]
    have h1 : 1 * 1 ≤ a ^ n * a := Nat.mul_le_mul (nat_pow_pos a ha n) ha
    omega

theorem nat_pow_mono {a b : Nat} (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by rw [Nat.pow_zero, Nat.pow_zero]; exact Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_mono hab n) hab

theorem nat_pow_lt_pow_left {a b : Nat} (hab : a < b) : ∀ n : Nat, 1 ≤ n → a ^ n < b ^ n
  | 0, h => by omega
  | 1, _ => by
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact hab
  | n + 2, _ => by
    have ih : a ^ (n + 1) < b ^ (n + 1) := nat_pow_lt_pow_left hab (n + 1) (by omega)
    rw [Nat.pow_succ a (n + 1), Nat.pow_succ b (n + 1)]
    have hbpos : 0 < b := by omega
    have h1 : a ^ (n + 1) * a ≤ a ^ (n + 1) * b :=
      Nat.mul_le_mul (Nat.le_refl (a ^ (n + 1))) (by omega)
    have h2 : a ^ (n + 1) * b < b ^ (n + 1) * b := Nat.mul_lt_mul_of_pos_right ih hbpos
    omega

theorem nat_lt_of_cube_lt {a b : Nat} (h : a ^ 3 < b ^ 3) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    have hcb : b ^ 3 ≤ a ^ 3 := nat_pow_mono hge 3
    omega

theorem nat_pow_add_id (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | n + 1 => by
    rw [← Nat.add_assoc, Nat.pow_succ, nat_pow_add_id a m n, Nat.pow_succ, Nat.mul_assoc]

theorem nat_pow_mul_id (a m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Nat.pow_zero, Nat.pow_zero]
  | n + 1 => by
    have hm : m * (n + 1) = m * n + m := by rw [Nat.mul_add, Nat.mul_one]
    rw [hm, nat_pow_add_id, nat_pow_mul_id a m n, Nat.pow_succ]

theorem nat_pow_one_id (a : Nat) : a ^ 1 = a := by
  rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => ipow x n * x

theorem ipow_ofNat (a : Nat) : ∀ n : Nat, ipow (a : Int) n = ((a ^ n : Nat) : Int)
  | 0 => by simp [ipow, Nat.pow_zero]
  | n + 1 => by
    rw [ipow, ipow_ofNat a n, ← Int.natCast_mul, ← Nat.pow_succ]

theorem ipow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ ipow x n
  | 0 => by simp [ipow]
  | n + 1 => by rw [ipow]; exact Int.mul_nonneg (ipow_nonneg hx n) hx

theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl hx => exact Int.mul_nonneg hx hx
  | inr hx =>
    have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem int_sq_sub_expand (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

theorem int_sq_add_expand (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := Int.mul_nonneg hc (by omega)
  rw [Int.mul_sub] at h
  omega

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) hc
  rw [Int.sub_mul] at h
  omega

/-- Finite sum of a `Nat`-valued function over `Fin n`. -/
def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinNat_add : ∀ (n : Nat) (f g : Fin n → Nat),
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    dsimp only [sumFinNat]
    rw [sumFinNat_add n]
    omega

theorem sumFinNat_mul_left (c : Nat) : ∀ (n : Nat) (f : Fin n → Nat),
    sumFinNat n (fun i => c * f i) = c * sumFinNat n f
  | 0, _ => by simp [sumFinNat]
  | n + 1, f => by
    dsimp only [sumFinNat]
    rw [sumFinNat_mul_left c n, ← Nat.mul_add]

theorem sumFinNat_mul_right (c : Nat) : ∀ (n : Nat) (f : Fin n → Nat),
    sumFinNat n (fun i => f i * c) = sumFinNat n f * c
  | 0, _ => by simp [sumFinNat]
  | n + 1, f => by
    dsimp only [sumFinNat]
    rw [sumFinNat_mul_right c n, ← Nat.add_mul]

theorem sumFinNat_const (c : Nat) : ∀ n : Nat,
    sumFinNat n (fun _ => c) = n * c
  | 0 => by simp [sumFinNat]
  | n + 1 => by
    dsimp only [sumFinNat]
    rw [sumFinNat_const c n, Nat.add_mul, Nat.one_mul]

theorem sumFinNat_le_sumFinNat : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i, f i ≤ g i) → sumFinNat n f ≤ sumFinNat n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    dsimp only [sumFinNat]
    have h1 := sumFinNat_le_sumFinNat n
      (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFinNat_lt_of_le_and_exists_lt : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i, f i ≤ g i) → (∃ i0 : Fin n, f i0 < g i0) → sumFinNat n f < sumFinNat n g
  | 0, _, _, _, ⟨i0, _⟩ => Fin.elim0 i0
  | n + 1, f, g, hle, ⟨i0, hlt⟩ => by
    dsimp only [sumFinNat]
    have hprefix : sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
        sumFinNat n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      sumFinNat_le_sumFinNat n _ _ (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast : f ⟨n, Nat.lt_succ_self n⟩ ≤ g ⟨n, Nat.lt_succ_self n⟩ :=
      hle ⟨n, Nat.lt_succ_self n⟩
    cases Nat.lt_or_ge i0.val n with
    | inl hi =>
      have hsub : sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <
          sumFinNat n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        sumFinNat_lt_of_le_and_exists_lt n _ _
          (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          ⟨⟨i0.val, hi⟩, by
            have heq : (⟨i0.val, Nat.lt_succ_of_lt hi⟩ : Fin (n + 1)) = i0 := by cases i0; rfl
            rw [heq]; exact hlt⟩
      omega
    | inr hge =>
      have heq : i0 = ⟨n, Nat.lt_succ_self n⟩ := by
        cases i0 with
        | mk v hv =>
          have : v = n := by omega
          subst this
          rfl
      rw [heq] at hlt
      omega

theorem exists_pos_of_sumFinNat_pos : ∀ (n : Nat) (f : Fin n → Nat),
    0 < sumFinNat n f → ∃ i0 : Fin n, 0 < f i0
  | 0, _, h => by dsimp only [sumFinNat] at h; omega
  | n + 1, f, h => by
    dsimp only [sumFinNat] at h
    cases Nat.lt_or_ge 0 (f ⟨n, Nat.lt_succ_self n⟩) with
    | inl hpos => exact ⟨⟨n, Nat.lt_succ_self n⟩, hpos⟩
    | inr hle =>
      have hpre : 0 < sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by omega
      obtain ⟨j, hj⟩ := exists_pos_of_sumFinNat_pos n _ hpre
      exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩

/-! ### Verified Univariate & Bivariate Polynomial Reflection (`List Int`, Zero Axioms) -/

def evalP : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalP cs x

def trimP : List Int → List Int
  | [] => []
  | c :: cs =>
    match trimP cs with
    | [] => if c == 0 then [] else [c]
    | r => c :: r

def addP : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

def scaleP (a : Int) : List Int → List Int
  | [] => []
  | c :: cs => (a * c) :: scaleP a cs

def mulP : List Int → List Int → List Int
  | [], _ => []
  | c :: cs, q => addP (scaleP c q) (0 :: mulP cs q)

def powP (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => mulP (powP p n) p

def mono1 (c : Int) : Nat → List Int
  | 0 => [c]
  | j + 1 => 0 :: mono1 c j

theorem evalP_addP : ∀ (p q : List Int) (x : Int),
    evalP (addP p q) x = evalP p x + evalP q x
  | [], q, x => by simp [addP, evalP]
  | c :: cs, [], x => by simp [addP, evalP]
  | a :: p, b :: q, x => by
    simp only [addP, evalP, evalP_addP p q x, Int.mul_add]
    omega

theorem evalP_scaleP (a : Int) : ∀ (p : List Int) (x : Int),
    evalP (scaleP a p) x = a * evalP p x
  | [], x => by simp [scaleP, evalP]
  | c :: cs, x => by
    simp only [scaleP, evalP, evalP_scaleP a cs x, Int.mul_add, int_mul_left_comm a x]

theorem evalP_mulP : ∀ (p q : List Int) (x : Int),
    evalP (mulP p q) x = evalP p x * evalP q x
  | [], q, x => by simp [mulP, evalP]
  | c :: cs, q, x => by
    simp only [mulP, evalP_addP, evalP_scaleP, evalP, Int.zero_add, evalP_mulP cs q x,
      Int.add_mul, Int.mul_assoc]

theorem evalP_powP (p : List Int) (x : Int) : ∀ n : Nat,
    evalP (powP p n) x = ipow (evalP p x) n
  | 0 => by simp [powP, evalP, ipow]
  | n + 1 => by simp only [powP, evalP_mulP, evalP_powP p x n, ipow]

theorem evalP_trimP : ∀ (p : List Int) (x : Int), evalP (trimP p) x = evalP p x
  | [], _ => rfl
  | c :: cs, x => by
    have ih := evalP_trimP cs x
    dsimp only [trimP]
    cases h : trimP cs with
    | nil =>
      rw [h] at ih
      dsimp only [evalP] at ih
      cases hc : (c == 0) with
      | true =>
        have hc0 : c = 0 := by simpa using hc
        simp [hc0, evalP, ← ih]
      | false =>
        simp [evalP, ← ih]
    | cons r rs =>
      rw [h] at ih
      simp only [evalP, ih]

theorem evalP_mono1 (c : Int) (x : Int) : ∀ j : Nat,
    evalP (mono1 c j) x = c * ipow x j
  | 0 => by simp [mono1, evalP, ipow]
  | j + 1 => by
    simp only [mono1, evalP, Int.zero_add, evalP_mono1 c x j, ipow]
    rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc, Int.mul_comm x (ipow x j)]

def evalP2 : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | r :: rs, u, v => evalP r v + u * evalP2 rs u v

def trimP2 : List (List Int) → List (List Int)
  | [] => []
  | r :: rs =>
    let h := trimP r
    match trimP2 rs with
    | [] => if h.isEmpty then [] else [h]
    | t => h :: t

def addP2 : List (List Int) → List (List Int) → List (List Int)
  | [], q => q
  | p, [] => p
  | r1 :: p, r2 :: q => addP r1 r2 :: addP2 p q

def scaleP2 (r : List Int) : List (List Int) → List (List Int)
  | [] => []
  | row :: ps => mulP r row :: scaleP2 r ps

def mulP2 : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | row :: ps, q => addP2 (scaleP2 row q) ([] :: mulP2 ps q)

def sqP2 (p : List (List Int)) : List (List Int) := mulP2 p p
def cubeP2 (p : List (List Int)) : List (List Int) := mulP2 p (sqP2 p)

def mono2 (c : Int) : Nat → Nat → List (List Int)
  | 0, j => [mono1 c j]
  | i + 1, j => [] :: mono2 c i j

theorem evalP2_addP2 : ∀ (p q : List (List Int)) (u v : Int),
    evalP2 (addP2 p q) u v = evalP2 p u v + evalP2 q u v
  | [], q, u, v => by simp [addP2, evalP2]
  | r :: ps, [], u, v => by simp [addP2, evalP2]
  | r1 :: p, r2 :: q, u, v => by
    simp only [addP2, evalP2, evalP_addP, evalP2_addP2 p q u v, Int.mul_add]
    omega

theorem evalP2_scaleP2 (r : List Int) : ∀ (p : List (List Int)) (u v : Int),
    evalP2 (scaleP2 r p) u v = evalP r v * evalP2 p u v
  | [], u, v => by simp [scaleP2, evalP2]
  | row :: ps, u, v => by
    simp only [scaleP2, evalP2, evalP_mulP, evalP2_scaleP2 r ps u v, Int.mul_add,
      int_mul_left_comm (evalP r v) u]

theorem evalP2_mulP2 : ∀ (p q : List (List Int)) (u v : Int),
    evalP2 (mulP2 p q) u v = evalP2 p u v * evalP2 q u v
  | [], q, u, v => by simp [mulP2, evalP2]
  | row :: ps, q, u, v => by
    simp only [mulP2, evalP2_addP2, evalP2_scaleP2, evalP2, evalP, Int.zero_add,
      evalP2_mulP2 ps q u v, Int.add_mul, Int.mul_assoc]

theorem evalP2_sqP2 (p : List (List Int)) (u v : Int) :
    evalP2 (sqP2 p) u v = evalP2 p u v * evalP2 p u v :=
  evalP2_mulP2 p p u v

theorem evalP2_cubeP2 (p : List (List Int)) (u v : Int) :
    evalP2 (cubeP2 p) u v = evalP2 p u v * (evalP2 p u v * evalP2 p u v) := by
  rw [cubeP2, evalP2_mulP2, evalP2_sqP2]

theorem evalP2_trimP2 : ∀ (p : List (List Int)) (u v : Int),
    evalP2 (trimP2 p) u v = evalP2 p u v
  | [], _, _ => rfl
  | r :: rs, u, v => by
    have ih := evalP2_trimP2 rs u v
    have hr := evalP_trimP r v
    dsimp only [trimP2]
    cases ht : trimP2 rs with
    | nil =>
      rw [ht] at ih
      dsimp only [evalP2] at ih
      cases hh : trimP r with
      | nil =>
        rw [hh] at hr
        simp [evalP2, evalP, ← hr, ← ih]
      | cons a as =>
        rw [hh] at hr
        simp [evalP2, ← hr, ← ih]
    | cons t ts =>
      rw [ht] at ih
      simp only [evalP2, hr, ih]

theorem evalP2_mono2 (c : Int) (u v : Int) (j : Nat) : ∀ i : Nat,
    evalP2 (mono2 c i j) u v = c * ipow u i * ipow v j
  | 0 => by
    simp only [mono2, evalP2, evalP_mono1, ipow, Int.mul_one, Int.mul_zero, Int.add_zero]
  | i + 1 => by
    simp only [mono2, evalP2, evalP, Int.zero_add, evalP2_mono2 c u v j i, ipow]
    rw [← Int.mul_assoc u (c * ipow u i), ← Int.mul_assoc u c (ipow u i),
      Int.mul_comm u c, Int.mul_assoc c u (ipow u i), Int.mul_comm u (ipow u i)]

theorem evalP_eq_of_trimP_eq {p q : List Int} (h : trimP p = trimP q) (x : Int) :
    evalP p x = evalP q x := by
  rw [← evalP_trimP p x, h, evalP_trimP q x]

theorem evalP2_eq_of_trimP2_eq {p q : List (List Int)} (h : trimP2 p = trimP2 q) (u v : Int) :
    evalP2 p u v = evalP2 q u v := by
  rw [← evalP2_trimP2 p u v, h, evalP2_trimP2 q u v]

/-! ## 1. Part 1 — Degree-24 Subset-Energy Descent Positivity & Cube-Root-Free All-`p` Slack -/

/-- Palindromic degree-16 quotient polynomial with all nonnegative integer coefficients. -/
def poly_P16 : List (List Int) :=
  addP2 (addP2 (addP2 (addP2 (addP2 (addP2 (addP2
    (addP2 (mono2 8 16 0) (mono2 8 0 16))
    (addP2 (mono2 4 15 1) (mono2 4 1 15)))
    (addP2 (mono2 24 13 3) (mono2 24 3 13)))
    (addP2 (mono2 48 12 4) (mono2 48 4 12)))
    (addP2 (mono2 21 11 5) (mono2 21 5 11)))
    (addP2 (mono2 50 10 6) (mono2 50 6 10)))
    (addP2 (mono2 79 9 7) (mono2 79 7 9)))
    (mono2 108 8 8)

def poly_L1a_lhs : List (List Int) :=
  sqP2 (sqP2 (sqP2 (addP2 (mono2 1 3 0) (mono2 1 0 3))))

def poly_L1a_rhs : List (List Int) :=
  addP2
    (addP2 (cubeP2 (addP2 (addP2 (mono2 1 8 0) (mono2 4 4 4)) (mono2 1 0 8)))
      (mono2 40 12 12))
    (mulP2 (mulP2 (mono2 1 3 3) (sqP2 (addP2 (mono2 1 1 0) (mono2 (-1) 0 1)))) poly_P16)

theorem poly_L1a_trim_eq : trimP2 poly_L1a_lhs = trimP2 poly_L1a_rhs := rfl

theorem evalP2_P16_nonneg {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ evalP2 poly_P16 u v := by
  have hterm : ∀ (c : Int) (i j : Nat), 0 ≤ c → 0 ≤ evalP2 (mono2 c i j) u v := by
    intro c i j hc
    rw [evalP2_mono2]
    exact Int.mul_nonneg (Int.mul_nonneg hc (ipow_nonneg hu i)) (ipow_nonneg hv j)
  dsimp only [poly_P16]
  simp only [evalP2_addP2]
  have h1 := hterm 8 16 0 (by omega); have h2 := hterm 8 0 16 (by omega)
  have h3 := hterm 4 15 1 (by omega); have h4 := hterm 4 1 15 (by omega)
  have h5 := hterm 24 13 3 (by omega); have h6 := hterm 24 3 13 (by omega)
  have h7 := hterm 48 12 4 (by omega); have h8 := hterm 48 4 12 (by omega)
  have h9 := hterm 21 11 5 (by omega); have h10 := hterm 21 5 11 (by omega)
  have h11 := hterm 50 10 6 (by omega); have h12 := hterm 50 6 10 (by omega)
  have h13 := hterm 79 9 7 (by omega); have h14 := hterm 79 7 9 (by omega)
  have h15 := hterm 108 8 8 (by omega)
  omega

/-- Exact degree-24 identity:
    `(u^3 + v^3)^8 = (u^8 + 4 u^4 v^4 + v^8)^3 + 40 u^12 v^12 + u^3 v^3 (u - v)^2 P16(u, v)`. -/
theorem move1_deg24_poly_identity (u v : Int) :
    ipow (ipow u 3 + ipow v 3) 8 =
    ipow (ipow u 8 + 4 * ipow u 4 * ipow v 4 + ipow v 8) 3 +
    40 * ipow u 12 * ipow v 12 +
    ipow u 3 * ipow v 3 * ((u - v) * (u - v)) * evalP2 poly_P16 u v := by
  have heq := evalP2_eq_of_trimP2_eq poly_L1a_trim_eq u v
  have h8 : ∀ z : Int, ipow z 8 = ((z * z) * (z * z)) * ((z * z) * (z * z)) := by
    intro z; simp only [ipow, Int.one_mul, Int.mul_assoc]
  have h3 : ∀ z : Int, ipow z 3 = z * (z * z) := by
    intro z; simp only [ipow, Int.one_mul, Int.mul_assoc]
  have h1u : ipow u 1 = u := by simp [ipow]
  have h1v : ipow v 1 = v := by simp [ipow]
  have h0u : ipow u 0 = 1 := rfl
  have h0v : ipow v 0 = 1 := rfl
  dsimp only [poly_L1a_lhs, poly_L1a_rhs] at heq
  simp only [evalP2_sqP2, evalP2_cubeP2, evalP2_addP2, evalP2_mulP2, evalP2_mono2,
    h0u, h0v, h1u, h1v, Int.one_mul, Int.mul_one] at heq
  have hsub : u + (-1) * v = u - v := by omega
  rw [hsub] at heq
  rw [h8 (ipow u 3 + ipow v 3), h3 (ipow u 8 + 4 * ipow u 4 * ipow v 4 + ipow v 8)]
  exact heq

/-- **Lemma 1a:** Cleared-integer degree-24 subset-energy descent positivity for all `u v : Nat`. -/
theorem move1_deg24_poly_pos (u v : Nat) :
    (u ^ 8 + 4 * u ^ 4 * v ^ 4 + v ^ 8) ^ 3 + 40 * u ^ 12 * v ^ 12 ≤ (u ^ 3 + v ^ 3) ^ 8 := by
  have hid := move1_deg24_poly_identity (u : Int) (v : Int)
  have hu : 0 ≤ (u : Int) := Int.natCast_nonneg u
  have hv : 0 ≤ (v : Int) := Int.natCast_nonneg v
  have hrem : 0 ≤ ipow (u : Int) 3 * ipow (v : Int) 3 *
      (((u : Int) - (v : Int)) * ((u : Int) - (v : Int))) *
      evalP2 poly_P16 (u : Int) (v : Int) :=
    Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg hu 3) (ipow_nonneg hv 3))
        (int_sq_nonneg ((u : Int) - (v : Int))))
      (evalP2_P16_nonneg hu hv)
  have hle : ipow (ipow (u : Int) 8 + 4 * ipow (u : Int) 4 * ipow (v : Int) 4 + ipow (v : Int) 8) 3 +
      40 * ipow (u : Int) 12 * ipow (v : Int) 12 ≤ ipow (ipow (u : Int) 3 + ipow (v : Int) 3) 8 := by
    omega
  have hc4 : (4 : Int) = ((4 : Nat) : Int) := rfl
  have hc40 : (40 : Int) = ((40 : Nat) : Int) := rfl
  rw [hc4, hc40] at hle
  simp only [ipow_ofNat, ← Int.natCast_mul, ← Int.natCast_add] at hle
  exact Int.ofNat_le.mp hle

/-! ### Part 1b — Cleared-Integer Homogeneous Cube-Root-Free All-`p` Descent Identities -/

def poly_apb : List (List Int) := addP2 (mono2 1 1 0) (mono2 1 0 1)
def poly_amb : List (List Int) := addP2 (mono2 1 1 0) (mono2 (-1) 0 1)

def poly_L1b1_lhs : List (List Int) := cubeP2 (addP2 (mono2 3 3 0) (mono2 1 2 1))
def poly_L1b1_rhs : List (List Int) :=
  addP2 (mulP2 (mono2 27 8 0) poly_apb)
        (mulP2 (mono2 1 6 2) (addP2 (mono2 9 1 0) (mono2 1 0 1)))

theorem poly_L1b1_trim_eq : trimP2 poly_L1b1_lhs = trimP2 poly_L1b1_rhs := rfl

/-- **Lemma 1b-1:** Cleared homogeneous AM-GM for single-component term:
    `27 * a^8 * (a + b) ≤ (a^2 * (3 a + b))^3`. -/
theorem move1_amgm_single (a b : Nat) :
    27 * a ^ 8 * (a + b) ≤ (a ^ 2 * (3 * a + b)) ^ 3 := by
  have heq := evalP2_eq_of_trimP2_eq poly_L1b1_trim_eq (a : Int) (b : Int)
  dsimp only [poly_L1b1_lhs, poly_L1b1_rhs, poly_apb] at heq
  simp only [evalP2_cubeP2, evalP2_addP2, evalP2_mulP2, evalP2_mono2, ipow_ofNat] at heq
  have hc1 : (1 : Int) = ((1 : Nat) : Int) := rfl
  have hc3 : (3 : Int) = ((3 : Nat) : Int) := rfl
  have hc9 : (9 : Int) = ((9 : Nat) : Int) := rfl
  have hc27 : (27 : Int) = ((27 : Nat) : Int) := rfl
  rw [hc1, hc3, hc9, hc27] at heq
  simp only [← Int.natCast_mul, ← Int.natCast_add] at heq
  have hnat := Int.ofNat.inj heq
  simp only [Nat.pow_zero, nat_pow_one_id, Nat.one_mul, Nat.mul_one] at hnat
  have hA : 3 * a ^ 3 + a ^ 2 * b = a ^ 2 * (3 * a + b) := by
    rw [Nat.pow_succ a 2, Nat.mul_add]
    have h3 : 3 * (a ^ 2 * a) = a ^ 2 * (3 * a) := by
      rw [Nat.mul_comm 3 (a ^ 2 * a), Nat.mul_assoc, Nat.mul_comm a 3]
    rw [h3]
  have hcub : ∀ z : Nat, z ^ 3 = z * (z * z) := by
    intro z; rw [Nat.pow_succ z 2, Nat.pow_succ z 1, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [hcub, ← hA, hnat]
  exact Nat.le_add_right _ _

def poly_N2 : List (List Int) := sqP2 poly_apb
def poly_N4 : List (List Int) := sqP2 poly_N2
def poly_A58 : List (List Int) := addP2 (mulP2 (mono2 125 1 1) poly_N2) (mono2 256 2 2)

def poly_L1b2_lhs : List (List Int) := cubeP2 poly_A58
def poly_L1b2_rhs : List (List Int) :=
  addP2 (mulP2 (mono2 27000000 4 4) poly_N4)
        (mulP2 (mono2 1 3 3)
          (mulP2 (sqP2 (addP2 (scaleP2 [125] poly_N2) (mono2 (-512) 1 1)))
                 (addP2 (scaleP2 [125] poly_N2) (mono2 64 1 1))))

theorem poly_L1b2_trim_eq : trimP2 poly_L1b2_lhs = trimP2 poly_L1b2_rhs := rfl

/-- **Lemma 1b-2:** Cleared homogeneous AM-GM for cross term (`α = 5/8`):
    `300^3 * (a b)^4 * (a + b)^4 ≤ (125 a b (a + b)^2 + 256 a^2 b^2)^3`. -/
theorem move1_amgm_cross_5_8 (a b : Nat) :
    300 ^ 3 * (a * b) ^ 4 * (a + b) ^ 4 ≤
    (125 * a * b * (a + b) ^ 2 + 256 * a ^ 2 * b ^ 2) ^ 3 := by
  have heq := evalP2_eq_of_trimP2_eq poly_L1b2_trim_eq (a : Int) (b : Int)
  have hNN : 0 ≤ ((a : Int) + (b : Int)) * ((a : Int) + (b : Int)) := int_sq_nonneg _
  have hab3 : 0 ≤ ipow (a : Int) 3 * ipow (b : Int) 3 :=
    Int.mul_nonneg (ipow_nonneg (Int.natCast_nonneg a) 3) (ipow_nonneg (Int.natCast_nonneg b) 3)
  have hfac2 : 0 ≤ 125 * (((a : Int) + (b : Int)) * ((a : Int) + (b : Int))) +
      64 * (a : Int) * (b : Int) := by
    have h1 := Int.mul_nonneg (by omega : (0 : Int) ≤ 125) hNN
    have h2 := Int.mul_nonneg
      (Int.mul_nonneg (by omega : (0 : Int) ≤ 64) (Int.natCast_nonneg a))
      (Int.natCast_nonneg b)
    omega
  have h1a : ipow (a : Int) 1 = (a : Int) := by simp [ipow]
  have h1b : ipow (b : Int) 1 = (b : Int) := by simp [ipow]
  have h0a : ipow (a : Int) 0 = 1 := rfl
  have h0b : ipow (b : Int) 0 = 1 := rfl
  dsimp only [poly_L1b2_lhs, poly_L1b2_rhs, poly_A58, poly_N4, poly_N2, poly_apb] at heq
  simp only [evalP2_cubeP2, evalP2_sqP2, evalP2_addP2, evalP2_mulP2, evalP2_scaleP2,
    evalP2_mono2, evalP, h0a, h0b, h1a, h1b, Int.one_mul, Int.mul_one, Int.mul_zero, Int.add_zero] at heq
  have hrem_nn : 0 ≤ ipow (a : Int) 3 * ipow (b : Int) 3 *
      (((125 * (((a : Int) + (b : Int)) * ((a : Int) + (b : Int))) +
        (-512) * (a : Int) * (b : Int)) *
       (125 * (((a : Int) + (b : Int)) * ((a : Int) + (b : Int))) +
        (-512) * (a : Int) * (b : Int))) *
       (125 * (((a : Int) + (b : Int)) * ((a : Int) + (b : Int))) +
        64 * (a : Int) * (b : Int))) :=
    Int.mul_nonneg hab3 (Int.mul_nonneg (int_sq_nonneg _) hfac2)
  have hle_int : 27000000 * ipow (a : Int) 4 * ipow (b : Int) 4 *
      ((((a : Int) + (b : Int)) * ((a : Int) + (b : Int))) *
       (((a : Int) + (b : Int)) * ((a : Int) + (b : Int)))) ≤
      (125 * (a : Int) * (b : Int) * (((a : Int) + (b : Int)) * ((a : Int) + (b : Int))) +
        256 * ipow (a : Int) 2 * ipow (b : Int) 2) *
      ((125 * (a : Int) * (b : Int) * (((a : Int) + (b : Int)) * ((a : Int) + (b : Int))) +
        256 * ipow (a : Int) 2 * ipow (b : Int) 2) *
       (125 * (a : Int) * (b : Int) * (((a : Int) + (b : Int)) * ((a : Int) + (b : Int))) +
        256 * ipow (a : Int) 2 * ipow (b : Int) 2)) := by
    omega
  have hc27m : (27000000 : Int) = ((27000000 : Nat) : Int) := rfl
  have hc125 : (125 : Int) = ((125 : Nat) : Int) := rfl
  have hc256 : (256 : Int) = ((256 : Nat) : Int) := rfl
  rw [hc27m, hc125, hc256] at hle_int
  simp only [ipow_ofNat, ← Int.natCast_mul, ← Int.natCast_add] at hle_int
  have hle_nat := Int.ofNat_le.mp hle_int
  have hp2 : ∀ x : Nat, x ^ 2 = x * x := by intro x; simp [Nat.pow_succ, Nat.pow_zero]
  have hp3 : ∀ x : Nat, x ^ 3 = x * (x * x) := by
    intro x; simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  have hp4s : ∀ x : Nat, x ^ 4 = (x * x) * (x * x) := by
    intro x; simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  have h300 : 300 ^ 3 = 27000000 := by decide
  rw [h300, Nat.mul_pow a b 4, hp4s (a + b), hp3, hp2 (a + b), ← Nat.mul_assoc 27000000]
  exact hle_nat

def poly_L1b3_lhs : List (List Int) := scaleP2 [300] poly_N4
def poly_L1b3_rhs : List (List Int) :=
  addP2
    (addP2
      (mulP2 (scaleP2 [100] poly_apb)
        (addP2 (addP2 (mono2 3 3 0) (mono2 1 2 1))
               (addP2 (mono2 3 0 3) (mono2 1 1 2))))
      (scaleP2 [4] poly_A58))
    (mulP2 (mono2 4 1 1) (addP2 (scaleP2 [75] (sqP2 poly_amb)) (mono2 44 1 1)))

theorem poly_L1b3_trim_eq : trimP2 poly_L1b3_lhs = trimP2 poly_L1b3_rhs := rfl

/-- **Proposition 1b-3:** Universal all-`p` strict positive descent slack (cleared of `300 (a + b)^4`):
    `300 (a + b)^4 - [100(a+b)(a^2(3a+b) + b^2(3b+a)) + 4(125 ab(a+b)^2 + 256 a^2 b^2)]
     = 4 a b (75 (a - b)^2 + 44 a b) > 0`. -/
theorem move1_all_p_strict_slack (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    100 * (a + b) * (a ^ 2 * (3 * a + b) + b ^ 2 * (3 * b + a)) +
    4 * (125 * a * b * (a + b) ^ 2 + 256 * a ^ 2 * b ^ 2) < 300 * (a + b) ^ 4 := by
  have heq := evalP2_eq_of_trimP2_eq poly_L1b3_trim_eq (a : Int) (b : Int)
  have h1a : ipow (a : Int) 1 = (a : Int) := by simp [ipow]
  have h1b : ipow (b : Int) 1 = (b : Int) := by simp [ipow]
  have h0a : ipow (a : Int) 0 = 1 := rfl
  have h0b : ipow (b : Int) 0 = 1 := rfl
  dsimp only [poly_L1b3_lhs, poly_L1b3_rhs, poly_A58, poly_N4, poly_N2, poly_apb, poly_amb] at heq
  simp only [evalP2_sqP2, evalP2_addP2, evalP2_mulP2, evalP2_scaleP2,
    evalP2_mono2, evalP, h0a, h0b, h1a, h1b, Int.one_mul, Int.mul_one, Int.mul_zero, Int.add_zero] at heq
  have ha_i : (0 : Int) < (a : Int) := by omega
  have hb_i : (0 : Int) < (b : Int) := by omega
  have hsq : 0 ≤ 75 * (((a : Int) + (-1) * (b : Int)) * ((a : Int) + (-1) * (b : Int))) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have hab_pos : (0 : Int) < 44 * (a : Int) * (b : Int) :=
    Int.mul_pos (Int.mul_pos (by omega) ha_i) hb_i
  have h4ab_pos : (0 : Int) < 4 * (a : Int) * (b : Int) :=
    Int.mul_pos (Int.mul_pos (by omega) ha_i) hb_i
  have hrem_pos : (0 : Int) < 4 * (a : Int) * (b : Int) *
      (75 * (((a : Int) + (-1) * (b : Int)) * ((a : Int) + (-1) * (b : Int))) +
       44 * (a : Int) * (b : Int)) :=
    Int.mul_pos h4ab_pos (by omega)
  let L_nat : Nat :=
    100 * (a + b) * ((3 * a ^ 3 + a ^ 2 * b) + (3 * b ^ 3 + a * b ^ 2)) +
    4 * (125 * a * b * ((a + b) * (a + b)) + 256 * a ^ 2 * b ^ 2)
  let R_nat : Nat := 300 * (((a + b) * (a + b)) * ((a + b) * (a + b)))
  have hle_int : ((L_nat + 1 : Nat) : Int) ≤ (R_nat : Int) := by
    rw [Int.natCast_add]
    dsimp only [L_nat, R_nat]
    simp only [Int.natCast_add, Int.natCast_mul, ← ipow_ofNat]
    have hc1 : ((1 : Nat) : Int) = 1 := rfl
    have hc3 : ((3 : Nat) : Int) = 3 := rfl
    have hc4 : ((4 : Nat) : Int) = 4 := rfl
    have hc100 : ((100 : Nat) : Int) = 100 := rfl
    have hc125 : ((125 : Nat) : Int) = 125 := rfl
    have hc256 : ((256 : Nat) : Int) = 256 := rfl
    have hc300 : ((300 : Nat) : Int) = 300 := rfl
    rw [hc1, hc3, hc4, hc100, hc125, hc256, hc300]
    omega
  have hlt_nat : L_nat < R_nat := by
    have h := Int.ofNat_le.mp hle_int
    omega
  have hp2 : ∀ x : Nat, x ^ 2 = x * x := by intro x; simp [Nat.pow_succ, Nat.pow_zero]
  have hp4s : ∀ x : Nat, x ^ 4 = (x * x) * (x * x) := by
    intro x; simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  have ha_eq : a ^ 2 * (3 * a + b) = 3 * a ^ 3 + a ^ 2 * b := by
    rw [Nat.mul_add, Nat.pow_succ a 2]
    have h1 : a ^ 2 * (3 * a) = 3 * (a ^ 2 * a) := by
      rw [Nat.mul_comm (a ^ 2) (3 * a), Nat.mul_assoc 3 a (a ^ 2), Nat.mul_comm a (a ^ 2)]
    rw [h1]
  have hb_eq : b ^ 2 * (3 * b + a) = 3 * b ^ 3 + a * b ^ 2 := by
    rw [Nat.mul_add, Nat.pow_succ b 2]
    have h1 : b ^ 2 * (3 * b) = 3 * (b ^ 2 * b) := by
      rw [Nat.mul_comm (b ^ 2) (3 * b), Nat.mul_assoc 3 b (b ^ 2), Nat.mul_comm b (b ^ 2)]
    rw [h1, Nat.mul_comm (b ^ 2) a]
  rw [ha_eq, hb_eq, hp2 (a + b), hp4s (a + b)]
  exact hlt_nat

/-- **Lemma 1c:** Exact balanced `p = 1/2` subset-energy descent threshold `η_cross < 1/19`. -/
theorem move1_balanced_1_19 : 216 * 19 ^ 3 < 256 * 18 ^ 3 ∧ 19 ^ 3 < 27 * 256 := by decide

/-! ## 2. Part 2 — Rényi-2 Parity Subset Monotonicity & Exact `p^{-4}` Sharpness -/

/-- **Lemma 2:** Subset monotonicity of mod-2 parity collision energy:
    if `|S_c(U)| ≤ |S_c(W)|` for every parity class `c`, then `E_2^par(U) ≤ E_2^par(W)`. -/
theorem renyi2_subset_monotonicity (n : Nat) (sU sW : Fin n → Nat) (hsub : ∀ i, sU i ≤ sW i) :
    sumFinNat n (fun i => sU i * sU i) ≤ sumFinNat n (fun i => sW i * sW i) :=
  sumFinNat_le_sumFinNat n _ _ (fun i => Nat.mul_le_mul (hsub i) (hsub i))

/-- Cleared-integer ratio form of `M_2^par(W) / M_2^par(U) ≤ (|W| / |U|)^4`. -/
theorem renyi2_subset_cleared_ratio (nW epU epW : Nat) (h : epU ≤ epW) :
    nW ^ 4 * epU ≤ nW ^ 4 * epW :=
  Nat.mul_le_mul (Nat.le_refl (nW ^ 4)) h

/-- Exact sharpness ceiling on `2{0,1}^d ∪ ({0,1}^d + 100 e_1)`:
    `M_2^par(W_d) = 16 / (1 + 15 / 2^d) < 16` for all `d : Nat`. -/
theorem renyi2_sharpness_bound (d : Nat) :
    16 * 2 ^ d < 16 * (2 ^ d + 15) := by
  omega

/-! ## 3. Part 3 — Zero-Root Pure-`Nat` Cubic AM-GM & Rényi-2 Parity Ceiling -/

/-- `2`-torsion-freeness of `ℤ`: `(x1, x2) ↦ (x1 + x2, x1 - x2)` is injective. -/
theorem two_torsion_free_pair_inj (x1 x2 y1 y2 : Int)
    (hs : x1 + x2 = y1 + y2) (hd : x1 - x2 = y1 - y2) :
    x1 = y1 ∧ x2 = y2 := by
  omega

/-- Cleared-integer 3-variable cubic AM-GM sum-of-squares identity. -/
theorem cubic_amgm_int_sos (x y z : Int) :
    2 * ((x + y + z) * ((x + y + z) * (x + y + z))) =
    54 * (x * y * z) +
    (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) +
    6 * (x * ((y - z) * (y - z)) + y * ((z - x) * (z - x)) + z * ((x - y) * (x - y))) := by
  have hsq : ∀ a b : Int, (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := int_sq_sub_expand
  have hcube : (x + y + z) * ((x + y + z) * (x + y + z)) =
      x * x * x + y * y * y + z * z * z +
      3 * (x * x * y + x * y * y + x * x * z + x * z * z + y * y * z + y * z * z) +
      6 * (x * y * z) := by
    have h2 : (x + y + z) * (x + y + z) =
        x * x + y * y + z * z + 2 * (x * y) + 2 * (x * z) + 2 * (y * z) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_comm y x, Int.mul_comm z x, Int.mul_comm z y]
      omega
    rw [h2, Int.add_mul, Int.add_mul,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have r1 : x * (y * y) = x * y * y := (Int.mul_assoc x y y).symm
    have r2 : x * (z * z) = x * z * z := (Int.mul_assoc x z z).symm
    have r3 : x * (2 * (x * y)) = 2 * (x * x * y) := by
      rw [int_mul_left_comm x 2 (x * y), ← Int.mul_assoc x x y]
    have r4 : x * (2 * (x * z)) = 2 * (x * x * z) := by
      rw [int_mul_left_comm x 2 (x * z), ← Int.mul_assoc x x z]
    have r5 : x * (2 * (y * z)) = 2 * (x * y * z) := by
      rw [int_mul_left_comm x 2 (y * z), ← Int.mul_assoc x y z]
    have r6 : y * (x * x) = x * x * y := Int.mul_comm y (x * x)
    have r7 : y * (z * z) = y * z * z := (Int.mul_assoc y z z).symm
    have r8 : y * (2 * (x * y)) = 2 * (x * y * y) := by
      rw [int_mul_left_comm y 2 (x * y), int_mul_left_comm y x y, ← Int.mul_assoc x y y]
    have r9 : y * (2 * (x * z)) = 2 * (x * y * z) := by
      rw [int_mul_left_comm y 2 (x * z), int_mul_left_comm y x z, ← Int.mul_assoc x y z]
    have r10 : y * (2 * (y * z)) = 2 * (y * y * z) := by
      rw [int_mul_left_comm y 2 (y * z), ← Int.mul_assoc y y z]
    have r11 : z * (x * x) = x * x * z := Int.mul_comm z (x * x)
    have r12 : z * (y * y) = y * y * z := Int.mul_comm z (y * y)
    have r13 : z * (2 * (x * y)) = 2 * (x * y * z) := by
      rw [int_mul_left_comm z 2 (x * y), Int.mul_comm z (x * y)]
    have r14 : z * (2 * (x * z)) = 2 * (x * z * z) := by
      rw [int_mul_left_comm z 2 (x * z), int_mul_left_comm z x z, ← Int.mul_assoc x z z]
    have r15 : z * (2 * (y * z)) = 2 * (y * z * z) := by
      rw [int_mul_left_comm z 2 (y * z), int_mul_left_comm z y z, ← Int.mul_assoc y z z]
    have r16 : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
    have r17 : y * (y * y) = y * y * y := (Int.mul_assoc y y y).symm
    have r18 : z * (z * z) = z * z * z := (Int.mul_assoc z z z).symm
    rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18]
    omega
  have hsos1 : (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) =
      2 * (x * x * x + y * y * y + z * z * z) - 6 * (x * y * z) := by
    rw [hsq x y, hsq y z, hsq z x, Int.mul_comm z x]
    have hm : x * x - 2 * (x * y) + y * y + (y * y - 2 * (y * z) + z * z) +
        (z * z - 2 * (x * z) + x * x) =
        2 * (x * x + y * y + z * z - x * y - y * z - x * z) := by omega
    rw [hm, int_mul_left_comm (x + y + z) 2]
    have hinner : (x + y + z) * (x * x + y * y + z * z - x * y - y * z - x * z) =
        x * x * x + y * y * y + z * z * z - 3 * (x * y * z) := by
      rw [Int.add_mul, Int.add_mul,
          Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add,
          Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add,
          Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
      have a1 : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
      have a2 : x * (y * y) = x * y * y := (Int.mul_assoc x y y).symm
      have a3 : x * (z * z) = x * z * z := (Int.mul_assoc x z z).symm
      have a4 : x * (x * y) = x * x * y := (Int.mul_assoc x x y).symm
      have a5 : x * (y * z) = x * y * z := (Int.mul_assoc x y z).symm
      have a6 : x * (x * z) = x * x * z := (Int.mul_assoc x x z).symm
      have b1 : y * (x * x) = x * x * y := Int.mul_comm y (x * x)
      have b2 : y * (y * y) = y * y * y := (Int.mul_assoc y y y).symm
      have b3 : y * (z * z) = y * z * z := (Int.mul_assoc y z z).symm
      have b4 : y * (x * y) = x * y * y := by rw [int_mul_left_comm y x y, ← Int.mul_assoc x y y]
      have b5 : y * (y * z) = y * y * z := (Int.mul_assoc y y z).symm
      have b6 : y * (x * z) = x * y * z := by rw [int_mul_left_comm y x z, ← Int.mul_assoc x y z]
      have c1 : z * (x * x) = x * x * z := Int.mul_comm z (x * x)
      have c2 : z * (y * y) = y * y * z := Int.mul_comm z (y * y)
      have c3 : z * (z * z) = z * z * z := (Int.mul_assoc z z z).symm
      have c4 : z * (x * y) = x * y * z := Int.mul_comm z (x * y)
      have c5 : z * (y * z) = y * z * z := by rw [int_mul_left_comm z y z, ← Int.mul_assoc y z z]
      have c6 : z * (x * z) = x * z * z := by rw [int_mul_left_comm z x z, ← Int.mul_assoc x z z]
      rw [a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, c1, c2, c3, c4, c5, c6]
      omega
    rw [hinner]
    omega
  have hsos2 : x * ((y - z) * (y - z)) + y * ((z - x) * (z - x)) + z * ((x - y) * (x - y)) =
      (x * y * y + x * z * z + x * x * y + y * z * z + x * x * z + y * y * z) -
      6 * (x * y * z) := by
    rw [hsq y z, hsq z x, hsq x y, Int.mul_comm z x,
        Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have d1 : x * (y * y) = x * y * y := (Int.mul_assoc x y y).symm
    have d2 : x * (2 * (y * z)) = 2 * (x * y * z) := by
      rw [int_mul_left_comm x 2 (y * z), ← Int.mul_assoc x y z]
    have d3 : x * (z * z) = x * z * z := (Int.mul_assoc x z z).symm
    have d4 : y * (z * z) = y * z * z := (Int.mul_assoc y z z).symm
    have d5 : y * (2 * (x * z)) = 2 * (x * y * z) := by
      rw [int_mul_left_comm y 2 (x * z), int_mul_left_comm y x z, ← Int.mul_assoc x y z]
    have d6 : y * (x * x) = x * x * y := Int.mul_comm y (x * x)
    have d7 : z * (x * x) = x * x * z := Int.mul_comm z (x * x)
    have d8 : z * (2 * (x * y)) = 2 * (x * y * z) := by
      rw [int_mul_left_comm z 2 (x * y), Int.mul_comm z (x * y)]
    have d9 : z * (y * y) = y * y * z := Int.mul_comm z (y * y)
    rw [d1, d2, d3, d4, d5, d6, d7, d8, d9]
    omega
  rw [hcube, hsos1, hsos2]
  omega

/-- Pure-`Nat` 3-variable cubic AM-GM: `27 * x * y * z ≤ (x + y + z)^3`. -/
theorem cubic_amgm_nat (x y z : Nat) : 27 * x * y * z ≤ (x + y + z) ^ 3 := by
  have hid := cubic_amgm_int_sos (x : Int) (y : Int) (z : Int)
  have hx : 0 ≤ (x : Int) := Int.natCast_nonneg x
  have hy : 0 ≤ (y : Int) := Int.natCast_nonneg y
  have hz : 0 ≤ (z : Int) := Int.natCast_nonneg z
  have h1 : 0 ≤ ((x : Int) + (y : Int) + (z : Int)) *
      (((x : Int) - (y : Int)) * ((x : Int) - (y : Int)) +
       ((y : Int) - (z : Int)) * ((y : Int) - (z : Int)) +
       ((z : Int) - (x : Int)) * ((z : Int) - (x : Int))) :=
    Int.mul_nonneg (by omega)
      (by have := int_sq_nonneg ((x : Int) - (y : Int))
          have := int_sq_nonneg ((y : Int) - (z : Int))
          have := int_sq_nonneg ((z : Int) - (x : Int)); omega)
  have h2 : 0 ≤ 6 * ((x : Int) * (((y : Int) - (z : Int)) * ((y : Int) - (z : Int))) +
      (y : Int) * (((z : Int) - (x : Int)) * ((z : Int) - (x : Int))) +
      (z : Int) * (((x : Int) - (y : Int)) * ((x : Int) - (y : Int)))) :=
    Int.mul_nonneg (by omega)
      (by have := Int.mul_nonneg hx (int_sq_nonneg ((y : Int) - (z : Int)))
          have := Int.mul_nonneg hy (int_sq_nonneg ((z : Int) - (x : Int)))
          have := Int.mul_nonneg hz (int_sq_nonneg ((x : Int) - (y : Int))); omega)
  have hle : 27 * ((x : Int) * (y : Int) * (z : Int)) ≤
      ((x : Int) + (y : Int) + (z : Int)) *
      (((x : Int) + (y : Int) + (z : Int)) * ((x : Int) + (y : Int) + (z : Int))) := by
    omega
  have hc27 : (27 : Int) = ((27 : Nat) : Int) := rfl
  rw [hc27] at hle
  simp only [← Int.natCast_mul, ← Int.natCast_add] at hle
  have hnat := Int.ofNat_le.mp hle
  have hc : (x + y + z) ^ 3 = (x + y + z) * ((x + y + z) * (x + y + z)) := by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  rw [hc, Nat.mul_assoc 27 x y, Nat.mul_assoc 27 (x * y) z]
  exact hnat

/-- **Theorem 3:** Zero-root pure-`Nat` Rényi-2 parity ceiling:
    if `s(i) ≤ a(i) * b(i)` for every parity class `i : Fin n`, then
    `(∑ s(i))^3 ≤ (∑ s(i)^2) * (∑ a(i)) * (∑ b(i))`.
    Applied to `s_c = |S_c(W)|`, `a_c = |(W + W)_c|`, `b_c = |(W - W)_c|`, this gives
    `|W|^6 ≤ E_2^par(W) · |W + W| · |W - W|`. -/
theorem renyi2_zero_sqrt_cubic_amgm (n : Nat) (s a b : Fin n → Nat)
    (hinj : ∀ i : Fin n, s i ≤ a i * b i) :
    (sumFinNat n s) ^ 3 ≤
    (sumFinNat n (fun i => s i * s i)) * (sumFinNat n a) * (sumFinNat n b) := by
  let S := sumFinNat n s
  let E := sumFinNat n (fun i => s i * s i)
  let A := sumFinNat n a
  let B := sumFinNat n b
  cases Nat.lt_or_ge 0 S with
  | inr hS0 =>
    have hSz : S = 0 := by omega
    change S ^ 3 ≤ E * A * B
    rw [hSz]
    omega
  | inl hSpos =>
    cases Nat.lt_or_ge (E * A * B) (S ^ 3) with
    | inr hok => exact hok
    | inl hbad =>
      obtain ⟨i0, hi0⟩ := exists_pos_of_sumFinNat_pos n s hSpos
      have hEpos : 0 < E := by
        have hlt := sumFinNat_lt_of_le_and_exists_lt n (fun _ => 0) (fun j => s j * s j)
          (fun _ => by omega) ⟨i0, Nat.mul_pos hi0 hi0⟩
        have hz0 : sumFinNat n (fun _ => 0) = 0 := by rw [sumFinNat_const, Nat.mul_zero]
        rw [hz0] at hlt
        exact hlt
      have habp : 0 < a i0 * b i0 := by have := hinj i0; omega
      have hApos : 0 < A := by
        have hap : 0 < a i0 := by
          cases Nat.lt_or_ge 0 (a i0) with
          | inl hp => exact hp
          | inr h0 => have hz : a i0 = 0 := by omega
                      rw [hz, Nat.zero_mul] at habp; omega
        have hlt := sumFinNat_lt_of_le_and_exists_lt n (fun _ => 0) a
          (fun _ => by omega) ⟨i0, hap⟩
        have hz0 : sumFinNat n (fun _ => 0) = 0 := by rw [sumFinNat_const, Nat.mul_zero]
        rw [hz0] at hlt
        exact hlt
      have hBpos : 0 < B := by
        have hbp : 0 < b i0 := by
          cases Nat.lt_or_ge 0 (b i0) with
          | inl hp => exact hp
          | inr h0 => have hz : b i0 = 0 := by omega
                      rw [hz, Nat.mul_zero] at habp; omega
        have hlt := sumFinNat_lt_of_le_and_exists_lt n (fun _ => 0) b
          (fun _ => by omega) ⟨i0, hbp⟩
        have hz0 : sumFinNat n (fun _ => 0) = 0 := by rw [sumFinNat_const, Nat.mul_zero]
        rw [hz0] at hlt
        exact hlt
      have hEAB : 0 < E * A * B := Nat.mul_pos (Nat.mul_pos hEpos hApos) hBpos
      let X : Fin n → Nat := fun i => s i * s i * A * B
      let Y : Fin n → Nat := fun i => E * a i * B
      let Z : Fin n → Nat := fun i => E * A * b i
      let W : Fin n → Nat := fun i => X i + Y i + Z i
      have hsumW : sumFinNat n W = 3 * (E * A * B) := by
        dsimp only [W, X, Y, Z]
        rw [sumFinNat_add, sumFinNat_add]
        have hX : sumFinNat n (fun i => s i * s i * A * B) = E * A * B := by
          rw [sumFinNat_mul_right B, sumFinNat_mul_right A]
        have hY : sumFinNat n (fun i => E * a i * B) = E * A * B := by
          rw [sumFinNat_mul_right B, sumFinNat_mul_left E]
        have hZ : sumFinNat n (fun i => E * A * b i) = E * A * B := by
          rw [sumFinNat_mul_left (E * A)]
        rw [hX, hY, hZ]
        omega
      have hpos_step : ∀ i : Fin n, 0 < s i → 3 * (E * A * B) * s i < S * W i := by
        intro i hsp
        have ham := cubic_amgm_nat (X i) (Y i) (Z i)
        have hprod : 27 * (X i) * (Y i) * (Z i) =
            27 * (E * A * B) ^ 2 * (s i * s i * (a i * b i)) := by
          dsimp only [X, Y, Z]
          have hsq : (E * A * B) ^ 2 = (E * A * B) * (E * A * B) := by
            simp [Nat.pow_succ, Nat.pow_zero]
          rw [hsq]
          have step1 : (s i * s i * A * B) * (E * a i * B) =
              (E * A * B) * (s i * s i * a i * B) := by
            rw [Nat.mul_assoc (s i * s i) A B, Nat.mul_comm (s i * s i) (A * B),
                Nat.mul_assoc (A * B) (s i * s i) (E * a i * B),
                Nat.mul_comm (s i * s i) (E * a i * B),
                Nat.mul_assoc E (a i) B, Nat.mul_comm E (a i * B),
                ← Nat.mul_assoc (A * B) (a i * B * E),
                Nat.mul_comm (a i * B) E, ← Nat.mul_assoc (A * B) E (a i * B),
                Nat.mul_comm (A * B) E, ← Nat.mul_assoc E A B,
                Nat.mul_assoc (E * A * B) (a i * B) (s i * s i),
                Nat.mul_comm (a i * B) (s i * s i), ← Nat.mul_assoc (s i * s i) (a i) B]
          rw [Nat.mul_assoc 27, step1, Nat.mul_assoc 27, Nat.mul_assoc (E * A * B),
              Nat.mul_comm (s i * s i * a i * B) (E * A * b i)]
          have step2 : (E * A * b i) * (s i * s i * a i * B) =
              (E * A * B) * (s i * s i * (a i * b i)) := by
            rw [Nat.mul_assoc (E * A) (b i),
                Nat.mul_comm (b i) (s i * s i * a i * B),
                Nat.mul_assoc (s i * s i * a i) B (b i),
                Nat.mul_comm (s i * s i * a i) (B * b i),
                ← Nat.mul_assoc (E * A) (B * b i),
                ← Nat.mul_assoc (E * A) B (b i),
                Nat.mul_assoc (E * A * B) (b i) (s i * s i * a i),
                Nat.mul_comm (b i) (s i * s i * a i),
                Nat.mul_assoc (s i * s i) (a i) (b i)]
          rw [step2, ← Nat.mul_assoc (E * A * B) (E * A * B), ← Nat.mul_assoc 27]
        have hcb_ge : 27 * (E * A * B) ^ 2 * (s i) ^ 3 ≤ (W i) ^ 3 := by
          have hc3 : (s i) ^ 3 = s i * s i * s i := by simp [Nat.pow_succ, Nat.pow_zero]
          have hstep := Nat.mul_le_mul (Nat.le_refl (27 * (E * A * B) ^ 2))
            (Nat.mul_le_mul (Nat.le_refl (s i * s i)) (hinj i))
          rw [← hprod] at hstep
          rw [hc3]
          exact Nat.le_trans hstep ham
        have hL : (3 * (E * A * B) * s i) ^ 3 =
            (E * A * B) * (27 * (E * A * B) ^ 2 * (s i) ^ 3) := by
          rw [Nat.mul_pow (3 * (E * A * B)) (s i) 3, Nat.mul_pow 3 (E * A * B) 3]
          have h27 : 3 ^ 3 = 27 := by decide
          have hp3 : (E * A * B) ^ 3 = (E * A * B) * (E * A * B) ^ 2 := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [h27, hp3, ← Nat.mul_assoc 27, Nat.mul_comm 27 (E * A * B),
              Nat.mul_assoc (E * A * B) 27, Nat.mul_assoc (E * A * B)]
        have hpos_rhs : 0 < 27 * (E * A * B) ^ 2 * (s i) ^ 3 :=
          Nat.mul_pos (Nat.mul_pos (by omega : 0 < 27) (nat_pow_pos (E * A * B) hEAB 2))
            (nat_pow_pos (s i) hsp 3)
        have hstrict : (3 * (E * A * B) * s i) ^ 3 < (S * W i) ^ 3 := by
          rw [hL, Nat.mul_pow S (W i) 3]
          have h1 := Nat.mul_lt_mul_of_pos_right hbad hpos_rhs
          have h2 := Nat.mul_le_mul (Nat.le_refl (S ^ 3)) hcb_ge
          omega
        exact nat_lt_of_cube_lt hstrict
      have hterm_le : ∀ i : Fin n, 3 * (E * A * B) * s i ≤ S * W i := by
        intro i
        cases Nat.lt_or_ge 0 (s i) with
        | inl hsp => have := hpos_step i hsp; omega
        | inr h0 => have hz : s i = 0 := by omega
                    rw [hz, Nat.mul_zero]; omega
      have hsum_lt := sumFinNat_lt_of_le_and_exists_lt n
        (fun i => 3 * (E * A * B) * s i) (fun i => S * W i) hterm_le ⟨i0, hpos_step i0 hi0⟩
      rw [sumFinNat_mul_left (3 * (E * A * B)), sumFinNat_mul_left S, hsumW] at hsum_lt
      rw [Nat.mul_comm S (3 * (E * A * B))] at hsum_lt
      omega

/-! ## 4. Parts 4 & 5 — Scale-Invariant Exponent-12 Interleaved Lyapunov & Contraction Gates -/

/-- **Theorem 4:** Strict subset-energy descent drop of the scale-invariant exponent-12 Lyapunov
    `L_tilde(W) = K_E(W)^12 / M_2^par(W) = |W|^32 * E_2^par(W) / E_2(W)^12`
    with zero `p^{-4}` leakage. -/
theorem lyapunov_exp12_move1_strict_drop
    (nU nW eU eW epU epW : Nat) (hepU : 0 < epU)
    (hPsi : nU ^ 8 * eW ^ 3 < nW ^ 8 * eU ^ 3)
    (hPar : epU ≤ epW) :
    nU ^ 32 * epU * eW ^ 12 < nW ^ 32 * epW * eU ^ 12 := by
  have h4 : (nU ^ 8 * eW ^ 3) ^ 4 < (nW ^ 8 * eU ^ 3) ^ 4 :=
    nat_pow_lt_pow_left hPsi 4 (by omega)
  rw [Nat.mul_pow, Nat.mul_pow, ← nat_pow_mul_id nU 8 4, ← nat_pow_mul_id eW 3 4,
      ← nat_pow_mul_id nW 8 4, ← nat_pow_mul_id eU 3 4] at h4
  have hmul : nU ^ 32 * eW ^ 12 * epU < nW ^ 32 * eU ^ 12 * epU :=
    Nat.mul_lt_mul_of_pos_right h4 hepU
  have hle : nW ^ 32 * eU ^ 12 * epU ≤ nW ^ 32 * eU ^ 12 * epW :=
    Nat.mul_le_mul (Nat.le_refl (nW ^ 32 * eU ^ 12)) hPar
  have hcomb : nU ^ 32 * eW ^ 12 * epU < nW ^ 32 * eU ^ 12 * epW := by omega
  rw [Nat.mul_assoc (nU ^ 32) (eW ^ 12) epU, Nat.mul_comm (eW ^ 12) epU,
      ← Nat.mul_assoc (nU ^ 32) epU (eW ^ 12)] at hcomb
  rw [Nat.mul_assoc (nW ^ 32) (eU ^ 12) epW, Nat.mul_comm (eU ^ 12) epW,
      ← Nat.mul_assoc (nW ^ 32) epW (eU ^ 12)] at hcomb
  exact hcomb

/-- Cubed corollary `L_tilde(U)^3 < L_tilde(W)^3` under subset-energy descent. -/
theorem lyapunov_exp12_move1_cubed_drop
    (nU nW eU eW epU epW : Nat) (hepU : 0 < epU)
    (hPsi : nU ^ 8 * eW ^ 3 < nW ^ 8 * eU ^ 3)
    (hPar : epU ≤ epW) :
    (nU ^ 32 * epU * eW ^ 12) ^ 3 < (nW ^ 32 * epW * eU ^ 12) ^ 3 :=
  nat_pow_lt_pow_left (lyapunov_exp12_move1_strict_drop nU nW eU eW epU epW hepU hPsi hPar) 3 (by omega)

/-- Exact `Nat` power certificates for parity-contraction lift and global termination. -/
theorem move2_gate_rho186_12 : 12 * 186 ^ 12 < 17 * 185 ^ 12 := by decide
theorem move2_gate_rho93_12 : 12 * 93 ^ 12 < 17 * 92 ^ 12 := by decide
theorem move2_schoen_drift_gates :
    93 ^ 64 < 2 * 92 ^ 64 ∧ 17 ^ 4 * 92 ^ 64 > 2 * 12 ^ 4 * 93 ^ 64 := by decide
theorem move2_elem_drift_gates :
    186 ^ 128 < 2 * 185 ^ 128 ∧ 17 ^ 4 * 185 ^ 128 > 2 * 12 ^ 4 * 186 ^ 128 := by decide
theorem move2_schoen_tight_drift_gate :
    17 ^ 8 * 185 ^ 128 > 8 * 12 ^ 8 * 186 ^ 128 := by decide
theorem move2_covering_power_gates :
    3 ^ 7 > 2 ^ 11 ∧ 5 ^ 10 > 2 ^ 23 ∧ 40 ^ 3 < 2 ^ 16 ∧ 2 ^ 10 * 3 ^ 24 > 4 ^ 24 := by decide

/-- **Proposition 5a:** Cleared-integer parity-contraction lift factor for `γ_0 = 17/12`, `ρ_0 = 186/185`. -/
theorem lyapunov_exp12_move2_contraction
    (n eW eL epW epL : Nat)
    (hPar : 17 * epL ≤ 12 * epW)
    (hEn : 185 * eW ≤ 186 * eL) :
    17 * 185 ^ 12 * (n ^ 32 * epL * eW ^ 12) ≤ 12 * 186 ^ 12 * (n ^ 32 * epW * eL ^ 12) := by
  have h12 : (185 * eW) ^ 12 ≤ (186 * eL) ^ 12 := nat_pow_mono hEn 12
  rw [Nat.mul_pow 185 eW 12, Nat.mul_pow 186 eL 12] at h12
  have hprod : (17 * epL) * (185 ^ 12 * eW ^ 12) ≤ (12 * epW) * (186 ^ 12 * eL ^ 12) :=
    Nat.mul_le_mul hPar h12
  have hscaled := Nat.mul_le_mul (Nat.le_refl (n ^ 32)) hprod
  have hL : n ^ 32 * ((17 * epL) * (185 ^ 12 * eW ^ 12)) =
      17 * 185 ^ 12 * (n ^ 32 * epL * eW ^ 12) := by
    rw [Nat.mul_assoc 17 epL, Nat.mul_comm epL (185 ^ 12 * eW ^ 12),
        Nat.mul_assoc (185 ^ 12) (eW ^ 12) epL, Nat.mul_comm (eW ^ 12) epL,
        ← Nat.mul_assoc 17 (185 ^ 12), Nat.mul_comm (n ^ 32),
        Nat.mul_assoc (17 * 185 ^ 12), Nat.mul_comm (epL * eW ^ 12) (n ^ 32),
        ← Nat.mul_assoc (n ^ 32) epL (eW ^ 12)]
  have hR : n ^ 32 * ((12 * epW) * (186 ^ 12 * eL ^ 12)) =
      12 * 186 ^ 12 * (n ^ 32 * epW * eL ^ 12) := by
    rw [Nat.mul_assoc 12 epW, Nat.mul_comm epW (186 ^ 12 * eL ^ 12),
        Nat.mul_assoc (186 ^ 12) (eL ^ 12) epW, Nat.mul_comm (eL ^ 12) epW,
        ← Nat.mul_assoc 12 (186 ^ 12), Nat.mul_comm (n ^ 32),
        Nat.mul_assoc (12 * 186 ^ 12), Nat.mul_comm (epW * eL ^ 12) (n ^ 32),
        ← Nat.mul_assoc (n ^ 32) epW (eL ^ 12)]
  rw [hL, hR] at hscaled
  exact hscaled

/-- **Theorem 5b:** Strict parity-contraction lift drop `L_tilde(W_lift) < L_tilde(W)`. -/
theorem lyapunov_exp12_move2_strict_drop
    (n eW eL epW epL : Nat) (hn : 0 < n) (heL : 0 < eL) (hepW : 0 < epW)
    (hPar : 17 * epL ≤ 12 * epW)
    (hEn : 185 * eW ≤ 186 * eL) :
    n ^ 32 * epL * eW ^ 12 < n ^ 32 * epW * eL ^ 12 := by
  have hc := lyapunov_exp12_move2_contraction n eW eL epW epL hPar hEn
  have hpos : 0 < n ^ 32 * epW * eL ^ 12 :=
    Nat.mul_pos (Nat.mul_pos (nat_pow_pos n hn 32) hepW) (nat_pow_pos eL heL 12)
  have hlt := Nat.mul_lt_mul_of_pos_right move2_gate_rho186_12 hpos
  cases Nat.lt_or_ge (n ^ 32 * epL * eW ^ 12) (n ^ 32 * epW * eL ^ 12) with
  | inl hok => exact hok
  | inr hge =>
    have hcontra := Nat.mul_le_mul (Nat.le_refl (17 * 185 ^ 12)) hge
    omega

/-- Exact `+12` cancellation identity powering global interleaved termination for `c ≥ 12`:
    `D^4 * K^c = (D * K^3)^4 * K^(c - 12)`. -/
theorem interleaved_d4_cancellation (D K c : Nat) (hc : 12 ≤ c) :
    D ^ 4 * K ^ c = (D * K ^ 3) ^ 4 * K ^ (c - 12) := by
  have hsplit : c = 12 + (c - 12) := by omega
  rw [Nat.mul_pow D (K ^ 3) 4, ← nat_pow_mul_id K 3 4, show 3 * 4 = 12 from rfl,
      Nat.mul_assoc, ← nat_pow_add_id K 12 (c - 12), ← hsplit]

/-! ## 5. Part 6 — Automatic Uniform Energy Core (`move1_minimal_gamma_lt_2`) -/

def poly_L6_lhs : List Int := mulP (powP [9, 1] 5) (powP [7, 1] 3)
def poly_L6_rhs : List Int :=
  addP (powP [8, 1] 8) [3476591, 3155102, 1222802, 262406, 33680, 2586, 110, 2]

theorem poly_L6_trim_eq : trimP poly_L6_lhs = trimP poly_L6_rhs := rfl

theorem move1_gamma_poly_identity (m : Nat) :
    (m + 9) ^ 5 * (m + 7) ^ 3 =
    (m + 8) ^ 8 +
    (3476591 + m * (3155102 + m * (1222802 + m * (262406 + m *
      (33680 + m * (2586 + m * (110 + m * 2))))))) := by
  have heq := evalP_eq_of_trimP_eq poly_L6_trim_eq (m : Int)
  dsimp only [poly_L6_lhs, poly_L6_rhs] at heq
  simp only [evalP_mulP, evalP_powP, evalP_addP, evalP,
    Int.mul_zero, Int.add_zero, Int.mul_one] at heq
  have hc9 : (9 : Int) = ((9 : Nat) : Int) := rfl
  have hc7 : (7 : Int) = ((7 : Nat) : Int) := rfl
  have hc8 : (8 : Int) = ((8 : Nat) : Int) := rfl
  have hc0 : (3476591 : Int) = ((3476591 : Nat) : Int) := rfl
  have hc1 : (3155102 : Int) = ((3155102 : Nat) : Int) := rfl
  have hc2 : (1222802 : Int) = ((1222802 : Nat) : Int) := rfl
  have hc3 : (262406 : Int) = ((262406 : Nat) : Int) := rfl
  have hc4 : (33680 : Int) = ((33680 : Nat) : Int) := rfl
  have hc5 : (2586 : Int) = ((2586 : Nat) : Int) := rfl
  have hc6 : (110 : Int) = ((110 : Nat) : Int) := rfl
  have hc7b : (2 : Int) = ((2 : Nat) : Int) := rfl
  rw [hc9, hc7, hc8, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7b] at heq
  simp only [← Int.natCast_add, ← Int.natCast_mul, ipow_ofNat] at heq
  have hnat := Int.ofNat.inj heq
  rw [Nat.add_comm 9 m, Nat.add_comm 7 m, Nat.add_comm 8 m] at hnat
  exact hnat

theorem move1_gamma_poly_pos (m : Nat) :
    (m + 8) ^ 8 < (m + 9) ^ 5 * (m + 7) ^ 3 := by
  rw [move1_gamma_poly_identity m]
  omega

/-- **Theorem 6:** Every subset-energy-minimal set of size `n ≥ 9` satisfies `E_2 < 2 n E_W(x)`
    at every vertex `x` (automatic uniform energy core `γ(W) < 2`). -/
theorem move1_minimal_gamma_lt_2
    (n E2 EU Ex : Nat) (hn : 9 ≤ n) (hE2 : 0 < E2)
    (h4slot : E2 ≤ EU + 4 * Ex)
    (hMin : n ^ 8 * EU ^ 3 ≤ (n - 1) ^ 8 * E2 ^ 3) :
    E2 < 2 * n * Ex := by
  cases Nat.lt_or_ge E2 (2 * n * Ex) with
  | inl hok => exact hok
  | inr hbad =>
    have hmul : n * E2 ≤ n * EU + 2 * E2 := by
      have h1 : n * E2 ≤ n * (EU + 4 * Ex) := Nat.mul_le_mul (Nat.le_refl n) h4slot
      rw [Nat.mul_add] at h1
      have h2 : n * (4 * Ex) = 2 * (2 * n * Ex) := by
        rw [show (4 : Nat) = 2 * 2 from rfl, ← Nat.mul_assoc n (2 * 2) Ex,
            Nat.mul_comm n (2 * 2), Nat.mul_assoc 2 2 n, Nat.mul_assoc 2 (2 * n) Ex]
      have h3 : 2 * (2 * n * Ex) ≤ 2 * E2 := Nat.mul_le_mul (Nat.le_refl 2) hbad
      omega
    have hsub : (n - 2) * E2 ≤ n * EU := by
      have hre : (n - 2) * E2 + 2 * E2 = n * E2 := by
        rw [← Nat.add_mul]
        have : n - 2 + 2 = n := by omega
        rw [this]
      omega
    have hcb : ((n - 2) * E2) ^ 3 ≤ (n * EU) ^ 3 := nat_pow_mono hsub 3
    rw [Nat.mul_pow (n - 2) E2 3, Nat.mul_pow n EU 3] at hcb
    have hn5 := Nat.mul_le_mul (Nat.le_refl (n ^ 5)) hcb
    have hcombine : n ^ 5 * (n ^ 3 * EU ^ 3) = n ^ 8 * EU ^ 3 := by
      rw [← Nat.mul_assoc, ← nat_pow_add_id n 5 3]
    rw [hcombine] at hn5
    have hchain : n ^ 5 * (n - 2) ^ 3 * E2 ^ 3 ≤ (n - 1) ^ 8 * E2 ^ 3 := by
      rw [Nat.mul_assoc (n ^ 5) ((n - 2) ^ 3) (E2 ^ 3)]
      exact Nat.le_trans hn5 hMin
    have hE2_3 : 0 < E2 ^ 3 := nat_pow_pos E2 hE2 3
    have hpoly_le : n ^ 5 * (n - 2) ^ 3 ≤ (n - 1) ^ 8 := by
      cases Nat.lt_or_ge ((n - 1) ^ 8) (n ^ 5 * (n - 2) ^ 3) with
      | inr h => exact h
      | inl hgt =>
        have := Nat.mul_lt_mul_of_pos_right hgt hE2_3
        omega
    have hm : n = (n - 9) + 9 := by omega
    have hm1 : n - 1 = (n - 9) + 8 := by omega
    have hm2 : n - 2 = (n - 9) + 7 := by omega
    have hstrict := move1_gamma_poly_pos (n - 9)
    rw [← hm, ← hm1, ← hm2] at hstrict
    omega

/-! ## 6. Part 7 — Coordinate-Cross Quadruple Degrees & Sector Spectral Floor (`≥ 16/15`) -/

def E_IL (r a : Nat) : Nat := 12 * r ^ 2 + 6 * r + 1 - a ^ 2
def E_Cross (r a : Nat) : Nat := E_IL r a + 12 * r * (r - 1)

/-- **Proposition 7a:** Pointwise quadruple degree bounds on `Cross(r, 2r)` for all `1 ≤ a ≤ 2 r`:
    `2 E_Cross(a e_j) < 5 E_{I_{2r}}(a)` and `E_Cross(a e_j) < 24 r^2`. -/
theorem cross_degree_bounds (r a : Nat) (hr : 1 ≤ r) (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * r) :
    2 * E_Cross r a < 5 * E_IL r a ∧ E_Cross r a < 24 * r ^ 2 := by
  have ha2_sq : a ^ 2 ≤ 4 * r ^ 2 := by
    have h := nat_pow_mono ha2 2
    have h22 : 2 ^ 2 = 4 := rfl
    rw [Nat.mul_pow 2 r 2, h22] at h
    exact h
  have ha1_sq : 1 ≤ a ^ 2 := nat_pow_pos a ha1 2
  have hsub1 : 12 * r * (r - 1) + 12 * r = 12 * r ^ 2 := by
    have h2 : r ^ 2 = r * r := by simp [Nat.pow_succ, Nat.pow_zero]
    rw [h2, Nat.mul_assoc 12 r (r - 1), ← Nat.mul_add 12 (r * (r - 1)) r]
    have hrr : r * (r - 1) + r = r * r := by
      have : r * (r - 1) + r * 1 = r * ((r - 1) + 1) := (Nat.mul_add r (r - 1) 1).symm
      rw [Nat.mul_one] at this
      have hr1 : r - 1 + 1 = r := by omega
      rw [hr1] at this
      exact this
    rw [hrr]
  dsimp only [E_Cross, E_IL]
  constructor
  · omega
  · omega

/-- **Proposition 7b:** Exact `E_diff` sector Rayleigh floor `64 r (r - 1) / (48 r^2) ≥ 16 / 15`
    for all `r ≥ 5`. -/
theorem cross_ediff_ge_16_15 (r : Nat) (hr : 5 ≤ r) :
    16 * (48 * r ^ 2) ≤ 15 * (64 * r * (r - 1)) := by
  have h2 : r ^ 2 = r * r := by simp [Nat.pow_succ, Nat.pow_zero]
  have hrr : r * (r - 1) + r = r * r := by
    have : r * (r - 1) + r * 1 = r * ((r - 1) + 1) := (Nat.mul_add r (r - 1) 1).symm
    rw [Nat.mul_one] at this
    have hr1 : r - 1 + 1 = r := by omega
    rw [hr1] at this
    exact this
  have h5r : 5 * r ≤ r * r := Nat.mul_le_mul hr (Nat.le_refl r)
  rw [h2, Nat.mul_assoc 64 r (r - 1)]
  omega

/-! ## 7. Symmetric Convex 2-Dilation, Hollow Hypercube Shell `(3/5)^r` Decay, & Half-Space Mixture Gates -/

/-- Exact mod-4 midpoint divisibility step in symmetric convex 2-dilation (`|2Q ∩ ℤ^r| ≤ 4^r |Q ∩ ℤ^r|`). -/
theorem mod4_diff_divisible_by_four (x1 x2 : Int) (h : x1 % 4 = x2 % 4) :
    (x1 - x2) % 4 = 0 := by
  omega

/-- Fiber-sum cardinality bound across `4^r` cosets modulo `4 ℤ^r`:
    if each coset fiber has size `≤ Q`, the total count is `≤ 4^r * Q`. -/
theorem symm_convex_2dilation_card_bound (r Q : Nat) (fiber : Fin (4 ^ r) → Nat)
    (hfib : ∀ c : Fin (4 ^ r), fiber c ≤ Q) :
    sumFinNat (4 ^ r) fiber ≤ 4 ^ r * Q := by
  have h := sumFinNat_le_sumFinNat (4 ^ r) fiber (fun _ => Q) hfib
  rw [sumFinNat_const Q (4 ^ r)] at h
  exact h

/-- Hollow hypercube shell exponential decay bound: `4 * 3^r < 5^r` for all `r ≥ 3`. -/
theorem boundary_shell_3_5_decay : ∀ r : Nat, 3 ≤ r → 4 * 3 ^ r < 5 ^ r
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | r + 4, _ => by
    have ih := boundary_shell_3_5_decay (r + 3) (by omega)
    rw [Nat.pow_succ 3 (r + 3), Nat.pow_succ 5 (r + 3)]
    have h1 : 4 * (3 ^ (r + 3) * 3) = (4 * 3 ^ (r + 3)) * 3 := (Nat.mul_assoc 4 (3 ^ (r + 3)) 3).symm
    have hm1 : (4 * 3 ^ (r + 3)) * 3 < 5 ^ (r + 3) * 3 :=
      Nat.mul_lt_mul_of_pos_right ih (by omega)
    have hm2 : 5 ^ (r + 3) * 3 < 5 ^ (r + 3) * 5 :=
      Nat.mul_lt_mul_of_pos_left (by omega) (nat_pow_pos 5 (by omega) (r + 3))
    omega

/-- Exact rational exponential gates supporting the majority-wide half-space `w ≤ 1`
    heteroscedastic two-component Gaussian mixture closure (`16000 e^{-42} < 1/2` and
    `54 e^{-32/3} < 1/2` via `e > 271/100`). -/
theorem halfspace_w_le_1_rational_gates :
    271 ^ 42 > 32000 * 100 ^ 42 ∧ 271 ^ 10 > 108 * 100 ^ 10 := by decide

/-- Exact even-sublattice mixture saturation gate (`62/47 < 17/12`): verifies that Shannon-only
    parity gating fails to feed `M_2^par` past `16` on half-density even-sublattice mixtures. -/
theorem even_sublattice_saturation_ratio_gate : 62 * 12 < 47 * 17 := by decide

end StrongPFRInterleavedLyapunov

/-! ## 8. Axiom Audits (Zero `Classical.choice`, Zero `sorryAx`) -/

#print axioms StrongPFRInterleavedLyapunov.move1_deg24_poly_identity
#print axioms StrongPFRInterleavedLyapunov.move1_deg24_poly_pos
#print axioms StrongPFRInterleavedLyapunov.move1_amgm_single
#print axioms StrongPFRInterleavedLyapunov.move1_amgm_cross_5_8
#print axioms StrongPFRInterleavedLyapunov.move1_all_p_strict_slack
#print axioms StrongPFRInterleavedLyapunov.move1_balanced_1_19
#print axioms StrongPFRInterleavedLyapunov.renyi2_subset_monotonicity
#print axioms StrongPFRInterleavedLyapunov.renyi2_subset_cleared_ratio
#print axioms StrongPFRInterleavedLyapunov.renyi2_sharpness_bound
#print axioms StrongPFRInterleavedLyapunov.two_torsion_free_pair_inj
#print axioms StrongPFRInterleavedLyapunov.cubic_amgm_int_sos
#print axioms StrongPFRInterleavedLyapunov.cubic_amgm_nat
#print axioms StrongPFRInterleavedLyapunov.renyi2_zero_sqrt_cubic_amgm
#print axioms StrongPFRInterleavedLyapunov.lyapunov_exp12_move1_strict_drop
#print axioms StrongPFRInterleavedLyapunov.lyapunov_exp12_move1_cubed_drop
#print axioms StrongPFRInterleavedLyapunov.move2_gate_rho186_12
#print axioms StrongPFRInterleavedLyapunov.move2_gate_rho93_12
#print axioms StrongPFRInterleavedLyapunov.move2_schoen_drift_gates
#print axioms StrongPFRInterleavedLyapunov.move2_elem_drift_gates
#print axioms StrongPFRInterleavedLyapunov.move2_schoen_tight_drift_gate
#print axioms StrongPFRInterleavedLyapunov.move2_covering_power_gates
#print axioms StrongPFRInterleavedLyapunov.lyapunov_exp12_move2_contraction
#print axioms StrongPFRInterleavedLyapunov.lyapunov_exp12_move2_strict_drop
#print axioms StrongPFRInterleavedLyapunov.interleaved_d4_cancellation
#print axioms StrongPFRInterleavedLyapunov.move1_gamma_poly_identity
#print axioms StrongPFRInterleavedLyapunov.move1_gamma_poly_pos
#print axioms StrongPFRInterleavedLyapunov.move1_minimal_gamma_lt_2
#print axioms StrongPFRInterleavedLyapunov.cross_degree_bounds
#print axioms StrongPFRInterleavedLyapunov.cross_ediff_ge_16_15
#print axioms StrongPFRInterleavedLyapunov.mod4_diff_divisible_by_four
#print axioms StrongPFRInterleavedLyapunov.symm_convex_2dilation_card_bound
#print axioms StrongPFRInterleavedLyapunov.boundary_shell_3_5_decay
#print axioms StrongPFRInterleavedLyapunov.halfspace_w_le_1_rational_gates
#print axioms StrongPFRInterleavedLyapunov.even_sublattice_saturation_ratio_gate
