-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Init

/-!
# SpectralF2LaplacianAndL4Doubling.lean

Standalone `Init`-only Lean 4.34.1 formalization (zero external libraries, strictly choice-free,
real-free, and pure integer/rational arithmetic, audited via `#print axioms`) of the
exact discrete `(ℤ, ℚ)` algebraic core of Paper 11 (*Energy-Weighted Freiman-2 Laplacians,
Unconditional L^4 Spectral Doubling, and Matrix-Fisher Scale-Fluctuation Closures*):

1. **Core `Init`-Only Arithmetic, Finite Sums, and Discrete Cauchy–Schwarz**
   (`nat_pow_pos`, `nat_pow_mono`, `int_sq_nonneg`, `int_two_mul_le_sq_sum`,
   `int_four_mul_le_sq_add`, `sumFin_congr`, `sumFin_zero`, `sumFin_add`, `sumFin_sub`,
   `sumFin_mul_left`, `sumFin_mul_right`, `sumFin_comm`, `sumFin_nonneg`,
   `sumFin_le_sumFin`, `sumFin_sq_nonneg`, `sumFin_cauchy_schwarz`).
2. **Freiman-2 Laplacian Quadratic-Form Nonnegativity, Exact Expansion, PSD Gram
   Factorization (`R_- = B^T B`), and Energy-Weighted Rayleigh Bridge**
   (`f2_quad_expand`, `f2_quad_nonneg`, `f2_quad_affine_zero`, `f2_quad_shift_invariant`,
   `f2_laplacian_form_nonneg`, `gram_psd_form_nonneg`,
   `weighted_cs_norm_rayleigh_bridge`, `energy_weighted_rayleigh_lower`).
3. **Exact 1D Interval Spectrum (`> 3`), Unweighted Corner Collapse, and Dimension-Free
   Energy-Weighted Cube Gap (`> 8/3`)**
   (`interval_1d_gap_identity`, `interval_1d_gap_gt_three`,
   `interval_1d_gap_lt_legendre_p2`, `interval_1d_gap_lt_legendre_p3`,
   `interval_1d_energy_peak_ge_endpoint`, `interval_1d_corner_ratio_lt_one`,
   `corner_collapse_pow_decay`, `cube_dimfree_gap_identity`,
   `cube_dimfree_gap_gt_eight_thirds`, `cube_dimfree_tensor_two_odd`,
   `cube_dimfree_tensor_three_odd`, `cube_dimfree_tensor_ev_branch`,
   `cube_dimfree_tensor_od_branch`, `cube_dimfree_min_ge_eight_thirds`).
4. **Four-Bucket Zero-Separation Snapping, Bounded and Periodic Carry Annihilation,
   Violation Cardinality, and Core-to-Spectrum Bounds**
   (`four_bucket_snap_zero_viol`, `bounded_carry_snap_zero_viol`,
   `periodic_carry_quarter_zero_viol`, `rounding_threshold_512_gap`,
   `violation_card_plunnecke_bound`, `halo_four_apx_remaining`,
   `core_to_spec_halo_bound`).
5. **Exact Pure-`ℤ` Energy Log-Convexity (`|A|^2 E_4 ≥ E_2^3`) and Dual Rényi-2 Doubling**
   (`energy_e2_e3_e4_algebra`, `energy_log_convexity_from_sums`,
   `energy_e2_lower_from_doubling`, `dual_n2_p4_ge_p2_cleared`,
   `dual_renyi2_p2_doubling_q2`, `dual_renyi2_p4_doubling_q2`).
6. **Fixed-Lattice `m_0`-Fold Convolution Conservation Algebra**
   (`two_mul_max_ge_add`, `conservation_max_half_bound`, `det2_monotone_scale`,
   `conservation_cleared_psi_identity`, `conservation_cleared_psi_ge`).
7. **Exact Binary Collision-Entropy Sum-of-Squares Identity**
   (`binary_collision_sos_cleared_identity`, `binary_collision_sos_nonneg`,
   `binary_collision_sos_eq_center`, `binary_collision_sos_eq_corner_zero`).
8. **Exact Markov Toeplitz Cholesky Factorization and Variance Dominance
   (`≥ 1/36 D_L^2` and `≥ 19/400 D_L^2 > 5/108 D_L^2`)**
   (`toeplitz_cholesky_telescope`, `geom_sum_int_identity`, `int_pow_abs_le`,
   `markov_a0_lower_all`, `markov_var_ge_one_over_36`, `nat_four_pow_pred_ge_two_pow`,
   `markov_a0_lower_mid`, `markov_a1_lower_mid`, `markov_var_ge_19_over_400`,
   `markov_19_over_400_gt_5_over_108`, `markov_var_ge_5_over_108`).
9. **Anisotropic Gaussian Hermite Mode Dominance and Non-Commuting `Δ_s` Matrix Identity**
   (`hermite_mode_dominance_all`, `hermite_mode_dominance_eq3`,
   `aniso_cs_ratio_bound`, `matMul_add_left`, `matMul_sub_left`,
   `delta_s_matrix_identity`).
-/

namespace SpectralF2LaplacianAndL4Doubling

/-! ## 0. Core Pure-`Init` Arithmetic, Finite Sums, and Discrete Cauchy–Schwarz -/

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

theorem int_two_mul_le_sq_sum (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h := int_sq_nonneg (a - b)
  rw [int_sq_sub_expand] at h
  omega

theorem int_four_mul_le_sq_add (a b : Int) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have h := int_sq_nonneg (a - b)
  rw [int_sq_sub_expand] at h
  rw [int_sq_add_expand]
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

theorem int_sq_le_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b := by
  have hb : 0 ≤ b := by omega
  have h1 : a * a ≤ a * b := int_mul_le_mul_of_nonneg_left hab ha
  have h2 : a * b ≤ b * b := int_mul_le_mul_of_nonneg_right hab hb
  omega

theorem int_le_of_mul_le_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  cases Int.le_total a b with
  | inl hle => exact hle
  | inr hge =>
    have hdiff : 0 ≤ c * (a - b) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hdiff
    cases Int.lt_or_eq_of_le (show 0 ≤ a - b by omega) with
    | inl hpos =>
      have hstrict : 0 < c * (a - b) := Int.mul_pos hc hpos
      rw [Int.mul_sub] at hstrict
      omega
    | inr heq => omega

/-- Choice-free finite sum over `Fin n` into `Int`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
    sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_congr : ∀ (n : Nat) {f g : Fin n → Int}, (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    dsimp only [sumFin]
    rw [sumFin_congr n (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_zero : ∀ n : Nat, sumFin n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    dsimp only [sumFin]
    rw [sumFin_zero n, Int.add_zero]

theorem sumFin_const : ∀ (n : Nat) (c : Int), sumFin n (fun _ => c) = (n : Int) * c
  | 0, c => by dsimp only [sumFin]; rw [Int.zero_mul]
  | n + 1, c => by
    dsimp only [sumFin]
    rw [sumFin_const n c]
    have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul]

theorem sumFin_add : ∀ (n : Nat) (f g : Fin n → Int),
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => by dsimp only [sumFin]; omega
  | n + 1, f, g => by
    dsimp only [sumFin]
    rw [sumFin_add n]
    omega

theorem sumFin_sub : ∀ (n : Nat) (f g : Fin n → Int),
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g
  | 0, _, _ => by dsimp only [sumFin]; omega
  | n + 1, f, g => by
    dsimp only [sumFin]
    rw [sumFin_sub n]
    omega

theorem sumFin_mul_left : ∀ (n : Nat) (c : Int) (f : Fin n → Int),
    sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, c, _ => by dsimp only [sumFin]; rw [Int.mul_zero]
  | n + 1, c, f => by
    dsimp only [sumFin]
    rw [sumFin_mul_left n c, Int.mul_add]

theorem sumFin_mul_right : ∀ (n : Nat) (f : Fin n → Int) (c : Int),
    sumFin n (fun i => f i * c) = sumFin n f * c
  | 0, _, c => by dsimp only [sumFin]; rw [Int.zero_mul]
  | n + 1, f, c => by
    dsimp only [sumFin]
    rw [sumFin_mul_right n _ c, Int.add_mul]

theorem sumFin_comm : ∀ (m n : Nat) (f : Fin m → Fin n → Int),
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j))
  | 0, n, _ => by
    dsimp only [sumFin]
    exact (sumFin_zero n).symm
  | m + 1, n, f => by
    dsimp only [sumFin]
    rw [sumFin_comm m n (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    exact (sumFin_add n _ _).symm

theorem sumFin_nonneg : ∀ (n : Nat) (f : Fin n → Int),
    (∀ i, 0 ≤ f i) → 0 ≤ sumFin n f
  | 0, _, _ => by dsimp only [sumFin]; omega
  | n + 1, f, hf => by
    dsimp only [sumFin]
    have h1 := sumFin_nonneg n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _)
    have h2 := hf ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_le_sumFin (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  have hnn : 0 ≤ sumFin n (fun i => g i - f i) :=
    sumFin_nonneg n (fun i => g i - f i) (fun i => by have hi := h i; omega)
  rw [sumFin_sub] at hnn
  omega

theorem sumFin_sq_nonneg (n : Nat) (f : Fin n → Int) :
    0 ≤ sumFin n (fun i => f i * f i) :=
  sumFin_nonneg n (fun i => f i * f i) (fun i => int_sq_nonneg (f i))

/-- **Choice-Free Integer Cauchy–Schwarz Inequality** over `Fin n`:
    `(∑_i a_i b_i)^2 ≤ (∑_i a_i^2)(∑_i b_i^2)`. -/
theorem sumFin_cauchy_schwarz (n : Nat) (a b : Fin n → Int) :
    (sumFin n (fun i => a i * b i)) * (sumFin n (fun i => a i * b i)) ≤
    (sumFin n (fun i => a i * a i)) * (sumFin n (fun i => b i * b i)) := by
  let S_aa := sumFin n (fun i => a i * a i)
  let S_bb := sumFin n (fun i => b i * b i)
  let S_ab := sumFin n (fun i => a i * b i)
  have hS_bb : 0 ≤ S_bb := sumFin_sq_nonneg n b
  cases Int.lt_or_eq_of_le hS_bb with
  | inr hzero =>
    -- If S_bb = 0 then every b i = 0, so S_ab = 0.
    have hall : ∀ i : Fin n, b i = 0 := by
      have haux : ∀ (m : Nat) (g : Fin m → Int),
          sumFin m (fun i => g i * g i) = 0 → ∀ i : Fin m, g i = 0 := by
        intro m
        induction m with
        | zero => intro _ _ i; exact Fin.elim0 i
        | succ m ih =>
          intro g hg i
          dsimp only [sumFin] at hg
          have h1 := sumFin_sq_nonneg m (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          have h2 := int_sq_nonneg (g ⟨m, Nat.lt_succ_self m⟩)
          have h10 : sumFin m (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by omega
          have h20 : g ⟨m, Nat.lt_succ_self m⟩ * g ⟨m, Nat.lt_succ_self m⟩ = 0 := by omega
          cases Nat.lt_or_ge i.val m with
          | inl hlt =>
            have hres := ih (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) h10 ⟨i.val, hlt⟩
            have heq : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = i := by
              cases i; rfl
            rw [heq] at hres
            exact hres
          | inr hge =>
            have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := by
              cases i with
              | mk v hv =>
                have : v = m := by omega
                subst this
                rfl
            rw [hieq]
            have hgl : g ⟨m, Nat.lt_succ_self m⟩ = 0 := by
              cases Int.le_total 0 (g ⟨m, Nat.lt_succ_self m⟩) with
              | inl hp =>
                cases Int.lt_or_eq_of_le hp with
                | inl hgt =>
                  have := Int.mul_pos hgt hgt
                  omega
                | inr he => exact he.symm
              | inr hn =>
                cases Int.lt_or_eq_of_le (show 0 ≤ -(g ⟨m, Nat.lt_succ_self m⟩) by omega) with
                | inl hgt =>
                  have := Int.mul_pos hgt hgt
                  rw [Int.neg_mul_neg] at this
                  omega
                | inr he => omega
            exact hgl
      exact haux n b hzero.symm
    have hSab0 : S_ab = 0 := by
      dsimp only [S_ab]
      rw [sumFin_congr n (g := fun _ => 0) (fun i => by rw [hall i, Int.mul_zero])]
      exact sumFin_zero n
    rw [hSab0, ← hzero, Int.zero_mul, Int.mul_zero]
    exact Int.le_refl 0
  | inl hpos =>
    -- Expand 0 ≤ ∑_i (S_bb * a_i - S_ab * b_i)^2 = S_bb * (S_bb * S_aa - S_ab * S_ab).
    have hquad : 0 ≤ sumFin n (fun i => (S_bb * a i - S_ab * b i) * (S_bb * a i - S_ab * b i)) :=
      sumFin_sq_nonneg n (fun i => S_bb * a i - S_ab * b i)
    have hexp : sumFin n (fun i => (S_bb * a i - S_ab * b i) * (S_bb * a i - S_ab * b i)) =
        S_bb * (S_bb * S_aa - S_ab * S_ab) := by
      have hterm : ∀ i, (S_bb * a i - S_ab * b i) * (S_bb * a i - S_ab * b i) =
          (S_bb * S_bb) * (a i * a i) - (2 * S_bb * S_ab) * (a i * b i) +
          (S_ab * S_ab) * (b i * b i) := by
        intro i
        rw [int_sq_sub_expand]
        have t1 : (S_bb * a i) * (S_bb * a i) = (S_bb * S_bb) * (a i * a i) := by
          rw [Int.mul_assoc, int_mul_left_comm (a i) S_bb (a i), ← Int.mul_assoc]
        have t2 : (S_ab * b i) * (S_ab * b i) = (S_ab * S_ab) * (b i * b i) := by
          rw [Int.mul_assoc, int_mul_left_comm (b i) S_ab (b i), ← Int.mul_assoc]
        have t3 : 2 * ((S_bb * a i) * (S_ab * b i)) = (2 * S_bb * S_ab) * (a i * b i) := by
          rw [Int.mul_assoc S_bb (a i), int_mul_left_comm (a i) S_ab (b i),
              ← Int.mul_assoc S_bb S_ab, ← Int.mul_assoc 2 (S_bb * S_ab),
              ← Int.mul_assoc 2 S_bb S_ab]
        rw [t1, t2, t3]
      rw [sumFin_congr n hterm, sumFin_add, sumFin_sub,
          sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
      change (S_bb * S_bb) * S_aa - (2 * S_bb * S_ab) * S_ab + (S_ab * S_ab) * S_bb =
             S_bb * (S_bb * S_aa - S_ab * S_ab)
      have m1 : (S_bb * S_bb) * S_aa = S_bb * (S_bb * S_aa) := Int.mul_assoc S_bb S_bb S_aa
      have m2 : (2 * S_bb * S_ab) * S_ab = 2 * (S_bb * (S_ab * S_ab)) := by
        rw [Int.mul_assoc (2 * S_bb) S_ab S_ab, Int.mul_assoc 2 S_bb (S_ab * S_ab)]
      have m3 : (S_ab * S_ab) * S_bb = S_bb * (S_ab * S_ab) := Int.mul_comm _ _
      rw [m1, m2, m3, Int.mul_sub]
      omega
    rw [hexp] at hquad
    have hmul_le : S_bb * (S_ab * S_ab) ≤ S_bb * (S_bb * S_aa) := by
      rw [Int.mul_sub] at hquad
      omega
    have hres := int_le_of_mul_le_mul_left_pos hpos hmul_le
    rw [Int.mul_comm S_bb S_aa] at hres
    exact hres

/-! ## 1. Freiman-2 Laplacian Quadratic-Form Nonnegativity & Energy-Weighted Rayleigh Bridge -/

/-- Exact algebraic expansion of a single Freiman-2 quadruple squared residual (Paper 11, Thm. 2.1). -/
theorem f2_quad_expand (f1 f2 f3 f4 : Int) :
    (f1 + f2 - f3 - f4) * (f1 + f2 - f3 - f4) =
    f1 * f1 + f2 * f2 + f3 * f3 + f4 * f4 +
    2 * (f1 * f2 + f3 * f4) -
    2 * (f1 * f3 + f1 * f4 + f2 * f3 + f2 * f4) := by
  have h1 : f1 + f2 - f3 - f4 = (f1 + f2) - (f3 + f4) := by omega
  rw [h1, int_sq_sub_expand, int_sq_add_expand, int_sq_add_expand,
      Int.add_mul, Int.mul_add, Int.mul_add]
  omega

theorem f2_quad_nonneg (f1 f2 f3 f4 : Int) :
    0 ≤ (f1 + f2 - f3 - f4) * (f1 + f2 - f3 - f4) :=
  int_sq_nonneg (f1 + f2 - f3 - f4)

/-- Every affine function `x ↦ a * x + b` lies in the exact kernel of every Freiman-2 quadruple. -/
theorem f2_quad_affine_zero (a b x1 x2 x3 x4 : Int) (h : x1 + x2 = x3 + x4) :
    ((a * x1 + b) + (a * x2 + b) - (a * x3 + b) - (a * x4 + b)) *
    ((a * x1 + b) + (a * x2 + b) - (a * x3 + b) - (a * x4 + b)) = 0 := by
  have hlin : (a * x1 + b) + (a * x2 + b) - (a * x3 + b) - (a * x4 + b) =
      a * ((x1 + x2) - (x3 + x4)) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add]
    omega
  rw [hlin, h, Int.sub_self, Int.mul_zero, Int.zero_mul]

/-- Shifting a test function by any affine function leaves its Freiman-2 residual invariant. -/
theorem f2_quad_shift_invariant (a b x1 x2 x3 x4 f1 f2 f3 f4 : Int) (h : x1 + x2 = x3 + x4) :
    ((f1 - (a * x1 + b)) + (f2 - (a * x2 + b)) - (f3 - (a * x3 + b)) - (f4 - (a * x4 + b))) =
    (f1 + f2 - f3 - f4) := by
  have hlin : (a * x1 + b) + (a * x2 + b) - (a * x3 + b) - (a * x4 + b) =
      a * ((x1 + x2) - (x3 + x4)) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add]
    omega
  rw [h, Int.sub_self, Int.mul_zero] at hlin
  omega

/-- Choice-free Freiman-2 Dirichlet energy over a finite list of integer quadruples. -/
def f2EnergyFin {n : Nat} (m : Nat) (q1 q2 q3 q4 : Fin m → Fin n) (f : Fin n → Int) : Int :=
  sumFin m (fun k =>
    let d := f (q1 k) + f (q2 k) - f (q3 k) - f (q4 k)
    d * d)

theorem f2_laplacian_form_nonneg {n : Nat} (m : Nat) (q1 q2 q3 q4 : Fin m → Fin n)
    (f : Fin n → Int) : 0 ≤ f2EnergyFin m q1 q2 q3 q4 f :=
  sumFin_nonneg m _ (fun k => int_sq_nonneg _)

/-- **Universal PSD Gram Factorization (`R_- = B^T B ⪰ 0`)** (Paper 11, Thm. 2.1(ii)):
    For any `m × n` integer matrix `B`, the quadratic form `f^T (B^T B) f = ∑_d (∑_x B_{d,x} f_x)^2 ≥ 0`. -/
theorem gram_psd_form_nonneg (m n : Nat) (B : Fin m → Fin n → Int) (f : Fin n → Int) :
    0 ≤ sumFin m (fun d =>
      (sumFin n (fun x => B d x * f x)) * (sumFin n (fun x => B d x * f x))) :=
  sumFin_sq_nonneg m (fun d => sumFin n (fun x => B d x * f x))

/-- **Energy-Weighted Cauchy–Schwarz Bridge** (Paper 11, Thm. 2.4 Step 1):
    If `0 ≤ E(x) ≤ E_max` and `∑_x E(x) f(x) (f(x) - g(x)) = 0` (i.e. `f ⊥_E (f - g)`),
    then `∑_x E(x) f(x)^2 ≤ E_max * ∑_x g(x)^2`. -/
theorem weighted_cs_norm_rayleigh_bridge (n : Nat) (E f g : Fin n → Int) (E_max : Int)
    (hE_nn : ∀ i, 0 ≤ E i) (hE_le : ∀ i, E i ≤ E_max)
    (horth : sumFin n (fun i => E i * f i * f i) = sumFin n (fun i => E i * f i * g i)) :
    sumFin n (fun i => E i * f i * f i) ≤ E_max * sumFin n (fun i => g i * g i) := by
  let S_Ef2 := sumFin n (fun i => E i * f i * f i)
  let S_g2 := sumFin n (fun i => g i * g i)
  have hS_Ef2_nn : 0 ≤ S_Ef2 :=
    sumFin_nonneg n _ (fun i => by
      have h1 : E i * f i * f i = E i * (f i * f i) := Int.mul_assoc _ _ _
      rw [h1]
      exact Int.mul_nonneg (hE_nn i) (int_sq_nonneg (f i)))
  cases Int.lt_or_eq_of_le hS_Ef2_nn with
  | inr hzero =>
    have hEmax_nn : 0 ≤ E_max := by
      cases n with
      | zero =>
        -- S_g2 = 0 when n = 0
        exact Int.le_refl 0
      | succ n' =>
        have h0 := hE_nn ⟨0, Nat.zero_lt_succ n'⟩
        have h1 := hE_le ⟨0, Nat.zero_lt_succ n'⟩
        omega
    have hSg2_nn : 0 ≤ S_g2 := sumFin_sq_nonneg n g
    cases n with
    | zero =>
      dsimp only [S_Ef2, S_g2, sumFin]
      rw [Int.mul_zero]
      exact Int.le_refl 0
    | succ n' =>
      have hprod : 0 ≤ E_max * S_g2 := Int.mul_nonneg hEmax_nn hSg2_nn
      omega
  | inl hpos =>
    -- Apply sumFin_cauchy_schwarz to a_i = E_i * f_i and b_i = g_i:
    -- S_Ef2^2 = (∑ E_i f_i g_i)^2 ≤ (∑ E_i^2 f_i^2) * S_g2 ≤ (E_max * S_Ef2) * S_g2.
    have hcs := sumFin_cauchy_schwarz n (fun i => E i * f i) g
    have hsq_eq : sumFin n (fun i => (E i * f i) * g i) = S_Ef2 := horth.symm
    rw [hsq_eq] at hcs
    have hE2_le : sumFin n (fun i => (E i * f i) * (E i * f i)) ≤ E_max * S_Ef2 := by
      rw [← sumFin_mul_left]
      apply sumFin_le_sumFin
      intro i
      have hL : (E i * f i) * (E i * f i) = E i * (E i * (f i * f i)) := by
        rw [Int.mul_assoc, int_mul_left_comm (f i) (E i) (f i), ← Int.mul_assoc, Int.mul_assoc]
      have hR : E_max * (E i * f i * f i) = E_max * (E i * (f i * f i)) := by
        rw [Int.mul_assoc (E i) (f i) (f i)]
      rw [hL, hR]
      exact int_mul_le_mul_of_nonneg_right (hE_le i) (Int.mul_nonneg (hE_nn i) (int_sq_nonneg (f i)))
    have hSg2_nn : 0 ≤ S_g2 := sumFin_sq_nonneg n g
    have hstep : (sumFin n (fun i => (E i * f i) * (E i * f i))) * S_g2 ≤ (E_max * S_Ef2) * S_g2 :=
      int_mul_le_mul_of_nonneg_right hE2_le hSg2_nn
    have hcomb : S_Ef2 * S_Ef2 ≤ S_Ef2 * (E_max * S_g2) := by
      have hre : (E_max * S_Ef2) * S_g2 = S_Ef2 * (E_max * S_g2) := by
        rw [Int.mul_comm E_max S_Ef2, Int.mul_assoc]
      rw [← hre]
      exact Int.le_trans hcs hstep
    exact int_le_of_mul_le_mul_left_pos hpos hcomb

/-- Cleared Rayleigh lower-bound transfer from unweighted gap `c_unw` to energy-weighted gap `c_unw / E_max`. -/
theorem energy_weighted_rayleigh_lower (E_form S_Ef2 S_g2 c_unw E_max : Int)
    (hc : 0 ≤ c_unw) (hE : 0 ≤ E_max)
    (hunw : c_unw * S_g2 ≤ E_form)
    (hbridge : S_Ef2 ≤ E_max * S_g2) :
    c_unw * S_Ef2 ≤ E_max * E_form := by
  have h1 : c_unw * S_Ef2 ≤ c_unw * (E_max * S_g2) := int_mul_le_mul_of_nonneg_left hbridge hc
  have h2 : E_max * (c_unw * S_g2) ≤ E_max * E_form := int_mul_le_mul_of_nonneg_left hunw hE
  rw [int_mul_left_comm c_unw E_max S_g2] at h1
  exact Int.le_trans h1 h2

/-! ## 2. Exact 1D Interval Spectrum (`> 3`), Corner Collapse, & Dimension-Free Cube Gap (`> 8/3`) -/

/-- Exact remainder identity for the 1D unweighted Freiman-2 spectral gap (Paper 11, Thm. 2.2):
    `6 n (n + 1) - 3 (2 n^2 + 1) = 6 n - 3`. -/
theorem interval_1d_gap_identity (n : Int) :
    6 * n * (n + 1) - 3 * (2 * n * n + 1) = 6 * n - 3 := by
  rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
  have h : 6 * n * n = 3 * (2 * n * n) := by
    rw [← Int.mul_assoc 3 2 n, ← Int.mul_assoc]
  omega

/-- Strict 1D universal spectral gap `6 n (n + 1) / (2 n^2 + 1) > 3` for all `n ≥ 1`. -/
theorem interval_1d_gap_gt_three (n : Int) (hn : 1 ≤ n) :
    3 * (2 * n * n + 1) < 6 * n * (n + 1) := by
  have hid := interval_1d_gap_identity n
  omega

/-- For all `n ≥ 7`, the exact 1D boundary-spike gap lies strictly below the Legendre `P_2` limit `24/7`. -/
theorem interval_1d_gap_lt_legendre_p2 (n : Int) (hn : 7 ≤ n) :
    7 * (6 * n * (n + 1)) < 24 * (2 * n * n + 1) := by
  have hdiff : 24 * (2 * n * n + 1) - 7 * (6 * n * (n + 1)) = 6 * (n * (n - 7) + 4) := by
    rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one, Int.mul_sub]
    have h1 : 24 * (2 * n * n) = 48 * (n * n) := by
      rw [← Int.mul_assoc 24 2 n, ← Int.mul_assoc 48 n n, Int.mul_assoc 48 n n]
    have h2 : 7 * (6 * n * n) = 42 * (n * n) := by
      rw [← Int.mul_assoc 7 6 n, ← Int.mul_assoc 42 n n, Int.mul_assoc 42 n n]
    have h3 : 7 * (6 * n) = 42 * n := by rw [← Int.mul_assoc]
    have h4 : 6 * (n * n - n * 7 + 4) = 6 * (n * n) - 42 * n + 24 := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_comm n 7, ← Int.mul_assoc 6 7 n]
    rw [h1, h2, h3, h4]
    omega
  have hpos : 0 ≤ n * (n - 7) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- For all `n ≥ 9`, the exact 1D boundary-spike gap lies strictly below the Legendre `P_3` limit `10/3`. -/
theorem interval_1d_gap_lt_legendre_p3 (n : Int) (hn : 9 ≤ n) :
    3 * (6 * n * (n + 1)) < 10 * (2 * n * n + 1) := by
  have hdiff : 10 * (2 * n * n + 1) - 3 * (6 * n * (n + 1)) = 2 * (n * (n - 9) + 5) := by
    rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one, Int.mul_sub]
    have h1 : 10 * (2 * n * n) = 20 * (n * n) := by
      rw [← Int.mul_assoc 10 2 n, Int.mul_assoc 20 n n]
    have h2 : 3 * (6 * n * n) = 18 * (n * n) := by
      rw [← Int.mul_assoc 3 6 n, Int.mul_assoc 18 n n]
    have h3 : 3 * (6 * n) = 18 * n := by rw [← Int.mul_assoc]
    have h4 : 2 * (n * n - n * 9 + 5) = 2 * (n * n) - 18 * n + 10 := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_comm n 9, ← Int.mul_assoc 2 9 n]
    rw [h1, h2, h3, h4]
    omega
  have hpos : 0 ≤ n * (n - 9) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Cleared inequality `E(±N) ≤ E(0)` on `[-N, N]`: `2 n (n + 1) ≤ 3 n^2 + 1` for all `n ≥ 1`. -/
theorem interval_1d_energy_peak_ge_endpoint (n : Int) :
    2 * n * (n + 1) ≤ 3 * n * n + 1 := by
  have hsq : 0 ≤ (n - 1) * (n - 1) := int_sq_nonneg (n - 1)
  rw [int_sq_sub_expand, Int.mul_one] at hsq
  rw [Int.mul_add, Int.mul_one]
  omega

/-- Exact unweighted corner-collapse base `< 1`: `3 n (n + 1) < 2 (2 n^2 + 1)` for all `n ≥ 3`. -/
theorem interval_1d_corner_ratio_lt_one (n : Int) (hn : 3 ≤ n) :
    3 * n * (n + 1) < 2 * (2 * n * n + 1) := by
  have hpos : 0 < (n - 1) * (n - 2) := Int.mul_pos (by omega) (by omega)
  have hexp : (n - 1) * (n - 2) = n * n - 3 * n + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_comm n 2]
    omega
  rw [hexp] at hpos
  rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
  have h2 : 2 * (2 * n * n) = 4 * (n * n) := by
    rw [← Int.mul_assoc 2 2 n, Int.mul_assoc 4 n n]
  have h3 : 3 * n * n = 3 * (n * n) := Int.mul_assoc 3 n n
  rw [h2, h3]
  omega

/-- Exponential corner collapse of unweighted cubes: `4 * 3^d < 4^d` for all `d ≥ 5`. -/
theorem corner_collapse_pow_decay : ∀ d : Nat, 5 ≤ d → 4 * 3 ^ d < 4 ^ d
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | d + 6, _ => by
    have ih := corner_collapse_pow_decay (d + 5) (by omega)
    rw [Nat.pow_succ 3 (d + 5), Nat.pow_succ 4 (d + 5)]
    have h1 : 4 * (3 ^ (d + 5) * 3) = (4 * 3 ^ (d + 5)) * 3 := by omega
    have h2 : (4 * 3 ^ (d + 5)) * 3 < 4 ^ (d + 5) * 4 := by
      have hm1 : (4 * 3 ^ (d + 5)) * 3 < 4 ^ (d + 5) * 3 :=
        Nat.mul_lt_mul_of_pos_right ih (by omega)
      have hm2 : 4 ^ (d + 5) * 3 < 4 ^ (d + 5) * 4 :=
        Nat.mul_lt_mul_of_pos_left (by omega) (nat_pow_pos 4 (by omega) (d + 5))
      omega
    omega

/-- Exact remainder identity for the dimension-free energy-weighted cube gap (Paper 11, Thm. 2.4):
    `3 * (8 n (n + 1)) - 8 * (3 n^2 + 1) = 24 n - 8`. -/
theorem cube_dimfree_gap_identity (n : Int) :
    3 * (8 * n * (n + 1)) - 8 * (3 * n * n + 1) = 24 * n - 8 := by
  rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
  have h1 : 3 * (8 * n * n) = 24 * (n * n) := by
    rw [← Int.mul_assoc 3 8 n, Int.mul_assoc 24 n n]
  have h2 : 3 * (8 * n) = 24 * n := by rw [← Int.mul_assoc]
  have h3 : 8 * (3 * n * n) = 24 * (n * n) := by
    rw [← Int.mul_assoc 8 3 n, Int.mul_assoc 24 n n]
  rw [h1, h2, h3]
  omega

/-- Strict dimension-free cube gap `8 n (n + 1) / (3 n^2 + 1) > 8 / 3` for all `n ≥ 1`. -/
theorem cube_dimfree_gap_gt_eight_thirds (n : Int) (hn : 1 ≤ n) :
    8 * (3 * n * n + 1) < 3 * (8 * n * (n + 1)) := by
  have hid := cube_dimfree_gap_identity n
  omega

/-- Tensor-product branch `σ = +1`, `≥ 2` odd factors: `4(1 - 1/9) = 32/9 > 8/3`. -/
theorem cube_dimfree_tensor_two_odd : 8 * 9 < 3 * 32 := by decide

/-- Tensor-product branch `σ = -1`, `≥ 3` odd factors: `4(1 - 3/27) = 32/9 > 8/3`. -/
theorem cube_dimfree_tensor_three_odd : 8 * 27 < 3 * (4 * (27 - 3)) := by decide

/-- Tensor-product even branch monotonicity (cleared by positive denominator `D`). -/
theorem cube_dimfree_tensor_ev_branch (D mu mu_star : Int) (h : mu ≤ mu_star) :
    4 * (D - mu_star) ≤ 4 * (D - mu) := by omega

/-- Tensor-product odd branch monotonicity (cleared by positive denominator `D`). -/
theorem cube_dimfree_tensor_od_branch (D mu mu_star : Int) (h : mu ≤ mu_star) :
    4 * (D - 3 * mu_star) ≤ 4 * (D - 3 * mu) := by omega

/-- Both branches of `min(8n(n+1)/(3n^2+1), 32/9)` strictly exceed `8/3` for all `n ≥ 1`. -/
theorem cube_dimfree_min_ge_eight_thirds (n : Int) (hn : 1 ≤ n) :
    8 * (3 * n * n + 1) < 3 * (8 * n * (n + 1)) ∧ 8 * 9 < 3 * 32 :=
  ⟨cube_dimfree_gap_gt_eight_thirds n hn, cube_dimfree_tensor_two_odd⟩

/-! ## 3. Four-Bucket Zero-Separation Snapping, Carry Annihilation, & Core-to-Spectrum Bounds -/

/-- **Four-Bucket Zero-Separation Snap Lemma** (Paper 11, Lemma 3.1):
    If `f_i = 4 τ z_i + τ u_i + ρ_i` with `0 ≤ ρ_i < τ`, `u_1 = u_3`, `u_2 = u_4`,
    and `-τ < f_1 + f_2 - f_3 - f_4 < τ`, then `z_1 + z_2 = z_3 + z_4` identically! -/
theorem four_bucket_snap_zero_viol
    (tau z1 z2 z3 z4 u1 u2 u3 u4 r1 r2 r3 r4 f1 f2 f3 f4 : Int)
    (htau : 0 < tau)
    (hf1 : f1 = 4 * tau * z1 + tau * u1 + r1)
    (hf2 : f2 = 4 * tau * z2 + tau * u2 + r2)
    (hf3 : f3 = 4 * tau * z3 + tau * u3 + r3)
    (hf4 : f4 = 4 * tau * z4 + tau * u4 + r4)
    (hr1 : 0 ≤ r1 ∧ r1 < tau) (hr2 : 0 ≤ r2 ∧ r2 < tau)
    (hr3 : 0 ≤ r3 ∧ r3 < tau) (hr4 : 0 ≤ r4 ∧ r4 < tau)
    (hu13 : u1 = u3) (hu24 : u2 = u4)
    (hgood_lo : -tau < f1 + f2 - f3 - f4)
    (hgood_hi : f1 + f2 - f3 - f4 < tau) :
    z1 + z2 = z3 + z4 := by
  have hmul : 4 * tau * (z1 + z2 - z3 - z4) =
      (f1 + f2 - f3 - f4) - (r1 + r2 - r3 - r4) := by
    rw [hf1, hf2, hf3, hf4, hu13, hu24,
        Int.mul_sub, Int.mul_sub, Int.mul_add]
    omega
  have hlo : -(3 * tau) < 4 * tau * (z1 + z2 - z3 - z4) := by omega
  have hhi : 4 * tau * (z1 + z2 - z3 - z4) < 3 * tau := by omega
  let dz := z1 + z2 - z3 - z4
  cases Int.le_total 1 dz with
  | inl hge1 =>
    have hge4 : 4 * tau * 1 ≤ 4 * tau * dz :=
      int_mul_le_mul_of_nonneg_left hge1 (by omega)
    rw [Int.mul_one] at hge4
    omega
  | inr hle0 =>
    cases Int.le_total dz (-1) with
    | inl hlem1 =>
      have hle4 : 4 * tau * dz ≤ 4 * tau * (-1) :=
        int_mul_le_mul_of_nonneg_left hlem1 (by omega)
      have hneg : 4 * tau * (-1) = -(4 * tau) := by omega
      omega
    | inr hge0 => omega

/-- **Bounded-Carry Exact Annihilation** (Paper 11, Thm. 3.2(iii)):
    If `|z_1 + z_2 - z_3 - z_4| ≤ B` (`B ≥ 1`) and `z_i = 4 B z'_i + B u_i + ρ_i`
    with `0 ≤ ρ_i < B` and `u_1 = u_3, u_2 = u_4`, then `z'_1 + z'_2 = z'_3 + z'_4`. -/
theorem bounded_carry_snap_zero_viol
    (B z1 z2 z3 z4 zp1 zp2 zp3 zp4 u1 u2 u3 u4 r1 r2 r3 r4 : Int)
    (hB : 0 < B)
    (hz1 : z1 = 4 * B * zp1 + B * u1 + r1)
    (hz2 : z2 = 4 * B * zp2 + B * u2 + r2)
    (hz3 : z3 = 4 * B * zp3 + B * u3 + r3)
    (hz4 : z4 = 4 * B * zp4 + B * u4 + r4)
    (hr1 : 0 ≤ r1 ∧ r1 < B) (hr2 : 0 ≤ r2 ∧ r2 < B)
    (hr3 : 0 ≤ r3 ∧ r3 < B) (hr4 : 0 ≤ r4 ∧ r4 < B)
    (hu13 : u1 = u3) (hu24 : u2 = u4)
    (hlo : -B ≤ z1 + z2 - z3 - z4)
    (hhi : z1 + z2 - z3 - z4 ≤ B) :
    zp1 + zp2 = zp3 + zp4 := by
  have hmul : 4 * B * (zp1 + zp2 - zp3 - zp4) =
      (z1 + z2 - z3 - z4) - (r1 + r2 - r3 - r4) := by
    rw [hz1, hz2, hz3, hz4, hu13, hu24,
        Int.mul_sub, Int.mul_sub, Int.mul_add]
    omega
  have hbd_lo : -(3 * B) < 4 * B * (zp1 + zp2 - zp3 - zp4) := by omega
  have hbd_hi : 4 * B * (zp1 + zp2 - zp3 - zp4) < 3 * B := by omega
  let dz := zp1 + zp2 - zp3 - zp4
  cases Int.le_total 1 dz with
  | inl hge1 =>
    have h1 := int_mul_le_mul_of_nonneg_left hge1 (show 0 ≤ 4 * B by omega)
    rw [Int.mul_one] at h1
    omega
  | inr hle0 =>
    cases Int.le_total dz (-1) with
    | inl hlem1 =>
      have h2 := int_mul_le_mul_of_nonneg_left hlem1 (show 0 ≤ 4 * B by omega)
      have hneg : 4 * B * (-1) = -(4 * B) := by omega
      omega
    | inr hge0 => omega

/-- **Periodic / Crystal Carry Annihilation via `mod g` Quarter-Bucketing** (Paper 11, Thm. 3.2(iv)):
    If `r_1 + r_2 - r_3 - r_4 = g * q + e` with `|e| ≤ B`, `8 B < g`, and all `r_i` lie
    in the same quarter `[j g / 4, (j + 1) g / 4)` (cleared: `j * g ≤ 4 * r_i < (j + 1) * g`),
    then `q = 0` and `r_1 + r_2 - r_3 - r_4 = e` identically! -/
theorem periodic_carry_quarter_zero_viol
    (g B j q e r1 r2 r3 r4 : Int)
    (hB : 0 ≤ B) (hg : 8 * B < g)
    (he_lo : -B ≤ e) (he_hi : e ≤ B)
    (hr1 : j * g ≤ 4 * r1 ∧ 4 * r1 < (j + 1) * g)
    (hr2 : j * g ≤ 4 * r2 ∧ 4 * r2 < (j + 1) * g)
    (hr3 : j * g ≤ 4 * r3 ∧ 4 * r3 < (j + 1) * g)
    (hr4 : j * g ≤ 4 * r4 ∧ 4 * r4 < (j + 1) * g)
    (hrel : r1 + r2 - r3 - r4 = g * q + e) :
    q = 0 ∧ r1 + r2 - r3 - r4 = e := by
  have hg_pos : 0 < g := by omega
  have hmul : 4 * (r1 + r2 - r3 - r4) = 4 * (g * q) + 4 * e := by
    rw [hrel, Int.mul_add]
  have hdiff_lo : -(2 * g) < 4 * (r1 + r2 - r3 - r4) := by
    have h1 : (j + 1) * g = j * g + g := by rw [Int.add_mul, Int.one_mul]
    omega
  have hdiff_hi : 4 * (r1 + r2 - r3 - r4) < 2 * g := by
    have h1 : (j + 1) * g = j * g + g := by rw [Int.add_mul, Int.one_mul]
    omega
  have h4gq_lo : -(3 * g) < 4 * (g * q) := by omega
  have h4gq_hi : 4 * (g * q) < 3 * g := by omega
  have hq0 : q = 0 := by
    cases Int.le_total 1 q with
    | inl hge1 =>
      have h1 : (4 * g) * 1 ≤ (4 * g) * q := int_mul_le_mul_of_nonneg_left hge1 (by omega)
      rw [Int.mul_one, Int.mul_assoc] at h1
      omega
    | inr hle0 =>
      cases Int.le_total q (-1) with
      | inl hlem1 =>
        have h2 : (4 * g) * q ≤ (4 * g) * (-1) := int_mul_le_mul_of_nonneg_left hlem1 (by omega)
        rw [Int.mul_assoc] at h2
        have hneg : 4 * g * (-1) = -(4 * g) := by omega
        omega
      | inr hge0 => omega
  refine ⟨hq0, ?_⟩
  rw [hq0, Int.mul_zero, Int.zero_add] at hrel
  exact hrel

/-- Dimension-free `1/512` rounding surplus: `1/256 - 1/512 = 1/512` in cleared integers. -/
theorem rounding_threshold_512_gap (E_all E_cross E_bad : Int)
    (h1 : E_all ≤ 256 * E_cross) (h2 : 512 * E_bad ≤ E_all) :
    E_all ≤ 512 * (E_cross - E_bad) := by
  omega

/-- Disjoint graph-shift violation cardinality ceiling: `|W_2| |V| ≤ |3Γ_2 - 2Γ_2| ≤ K^5 |W_2| ⇒ |V| ≤ K^5`. -/
theorem violation_card_plunnecke_bound (W2 V T K : Nat)
    (hW2 : 1 ≤ W2) (hdisj : W2 * V ≤ T) (hpr : T ≤ K ^ 5 * W2) :
    V ≤ K ^ 5 := by
  have hcomb : W2 * V ≤ W2 * K ^ 5 := by
    rw [Nat.mul_comm W2 (K ^ 5)]
    exact Nat.le_trans hdisj hpr
  exact Nat.le_of_mul_le_mul_left hcomb (by omega)

/-- Maximal vertex-disjoint 4-approximation packing leaves at least `|W| - 4 |H|` clean vertices. -/
theorem halo_four_apx_remaining (W_sz H_sz M_sz : Nat)
    (hpack : M_sz ≤ H_sz) (h4H : 4 * H_sz ≤ W_sz) :
    W_sz - 4 * H_sz ≤ W_sz - 4 * M_sz := by
  omega

/-- Cleared core-to-spectrum constant: `4 * (3 M)^2 = 36 M^2`. -/
theorem core_to_spec_halo_bound (M : Int) :
    4 * ((3 * M) * (3 * M)) = 36 * (M * M) := by
  rw [Int.mul_assoc 3 M (3 * M), int_mul_left_comm M 3 M, ← Int.mul_assoc 3 3 (M * M),
      ← Int.mul_assoc 4 (3 * 3) (M * M)]

/-! ## 4. Pure-`ℤ` Energy Log-Convexity (`|A|^2 E_4 ≥ E_2^3`) & Dual Rényi-2 Doubling -/

/-- **Pure-`ℤ` Energy Log-Convexity Core** (Paper 11, Thm. 4.1(i)):
    From `E_2^2 ≤ n E_3` and `E_3^2 ≤ E_2 E_4` with `E_2 > 0`, deduce `E_2^3 ≤ n^2 E_4`. -/
theorem energy_e2_e3_e4_algebra (n E2 E3 E4 : Int)
    (hn : 0 ≤ n) (hE2 : 0 < E2)
    (h1 : E2 * E2 ≤ n * E3)
    (h2 : E3 * E3 ≤ E2 * E4) :
    E2 * E2 * E2 ≤ n * n * E4 := by
  have hE2_sq : 0 ≤ E2 * E2 := int_sq_nonneg E2
  have hn_sq : 0 ≤ n * n := int_sq_nonneg n
  have hsq : (E2 * E2) * (E2 * E2) ≤ (n * E3) * (n * E3) :=
    int_sq_le_sq_of_nonneg hE2_sq h1
  have hre : (n * E3) * (n * E3) = (n * n) * (E3 * E3) := by
    rw [Int.mul_assoc, int_mul_left_comm E3 n E3, ← Int.mul_assoc]
  rw [hre] at hsq
  have hstep : (n * n) * (E3 * E3) ≤ (n * n) * (E2 * E4) :=
    int_mul_le_mul_of_nonneg_left h2 hn_sq
  have hcomb : E2 * (E2 * E2 * E2) ≤ E2 * (n * n * E4) := by
    have hl : (E2 * E2) * (E2 * E2) = E2 * (E2 * E2 * E2) := by
      rw [Int.mul_assoc E2 E2 (E2 * E2), ← Int.mul_assoc E2 E2 E2]
    have hr : (n * n) * (E2 * E4) = E2 * (n * n * E4) := by
      rw [int_mul_left_comm (n * n) E2 E4, ← Int.mul_assoc (n * n) E4]
    rw [← hl, ← hr]
    exact Int.le_trans hsq hstep
  exact int_le_of_mul_le_mul_left_pos hE2 hcomb

/-- **Full Finite-Sum Proof of `|A|^2 E_4 ≥ E_2^3`** via `sumFin_cauchy_schwarz`:
    Given `E_2 = ∑_{x ∈ A} r_3(x)`, `E_3 = ∑_u r_2(u) r_4(u)` with `∑_{x ∈ A} r_3(x)^2 ≤ E_3`,
    `E_2 = ∑_u r_2(u)^2`, `E_4 = ∑_u r_4(u)^2`, proves `E_2^3 ≤ n^2 E_4`. -/
theorem energy_log_convexity_from_sums (n m : Nat)
    (r3 : Fin n → Int) (r2 r4 : Fin m → Int) (E2 E3 E4 : Int)
    (hE2_pos : 0 < E2)
    (hE2_r3 : E2 = sumFin n r3)
    (hE3_ge : sumFin n (fun x => r3 x * r3 x) ≤ E3)
    (hE3_id : E3 = sumFin m (fun u => r2 u * r4 u))
    (hE2_r2 : E2 = sumFin m (fun u => r2 u * r2 u))
    (hE4_r4 : E4 = sumFin m (fun u => r4 u * r4 u)) :
    E2 * E2 * E2 ≤ (n : Int) * (n : Int) * E4 := by
  have hcs1 := sumFin_cauchy_schwarz n (fun _ => 1) r3
  have h1s : sumFin n (fun i => (1 : Int) * r3 i) = E2 := by
    rw [sumFin_congr n (g := r3) (fun i => Int.one_mul (r3 i)), ← hE2_r3]
  have h1c : sumFin n (fun _ => (1 : Int) * 1) = (n : Int) := by
    rw [sumFin_const n (1 * 1), Int.mul_one, Int.mul_one]
  rw [h1s, h1c] at hcs1
  have h1 : E2 * E2 ≤ (n : Int) * E3 :=
    Int.le_trans hcs1 (int_mul_le_mul_of_nonneg_left hE3_ge (by omega))
  have hcs2 := sumFin_cauchy_schwarz m r2 r4
  rw [← hE3_id, ← hE2_r2, ← hE4_r4] at hcs2
  exact energy_e2_e3_e4_algebra (n : Int) E2 E3 E4 (by omega) hE2_pos h1 hcs2

/-- Lower energy bound from doubling: `n^4 ≤ |A+A| E_2` and `|A+A| ≤ K n` imply `n^3 ≤ K E_2`. -/
theorem energy_e2_lower_from_doubling (n S K E2 : Int)
    (hn : 0 < n) (hE2 : 0 ≤ E2)
    (hcs : n * n * n * n ≤ S * E2)
    (hdoub : S ≤ K * n) :
    n * n * n ≤ K * E2 := by
  have hstep : S * E2 ≤ (K * n) * E2 := int_mul_le_mul_of_nonneg_right hdoub hE2
  have hcomb : n * (n * n * n) ≤ n * (K * E2) := by
    have hl : n * n * n * n = n * (n * n * n) := by
      rw [Int.mul_comm (n * n * n) n]
    have hr : (K * n) * E2 = n * (K * E2) := by
      rw [Int.mul_comm K n, Int.mul_assoc]
    rw [← hl, ← hr]
    exact Int.le_trans hcs hstep
  exact int_le_of_mul_le_mul_left_pos hn hcomb

/-- Cleared equivalence `N_2(p_4) ≥ N_2(p_2)`: `E_2 / n^2 ≤ E_4 / E_2^2` iff `E_2^3 ≤ n^2 E_4`. -/
theorem dual_n2_p4_ge_p2_cleared (n E2 E4 : Int) (h : E2 * E2 * E2 ≤ n * n * E4) :
    E2 * (E2 * E2) ≤ (n * n) * E4 := by
  rw [← Int.mul_assoc E2 E2 E2]
  exact h

/-- **Cleared `q = 2` Dual Rényi-2 Doubling of `μ_A^{(2)}`** (Paper 11, Thm. 4.1(ii)):
    From `E_2^2 ≤ D_minus * S_4`, `D_minus ≤ K_minus * n`, and `n^3 ≤ K * E_2`,
    deduce `E_2 * n^2 ≤ (K_minus * K) * S_4`. -/
theorem dual_renyi2_p2_doubling_q2 (n E2 S4 D_minus K_minus K : Int)
    (hn : 0 < n) (hE2 : 0 < E2) (hS4 : 0 ≤ S4) (hKm : 0 ≤ K_minus)
    (hholder : E2 * E2 ≤ D_minus * S4)
    (hDm : D_minus ≤ K_minus * n)
    (hE2_lo : n * n * n ≤ K * E2) :
    E2 * (n * n) ≤ (K_minus * K) * S4 := by
  have h1 : E2 * E2 ≤ (K_minus * n) * S4 :=
    Int.le_trans hholder (int_mul_le_mul_of_nonneg_right hDm hS4)
  have h2 : (n * n * n) * E2 ≤ (K * E2) * E2 :=
    int_mul_le_mul_of_nonneg_right hE2_lo (by omega)
  have h3 : K * (E2 * E2) ≤ K * ((K_minus * n) * S4) := by
    have hK : 0 ≤ K := by
      cases Int.le_total 0 K with
      | inl h => exact h
      | inr h =>
        have hneg : K * E2 ≤ 0 := by
          have : 0 ≤ (-K) * E2 := Int.mul_nonneg (by omega) (by omega)
          rw [Int.neg_mul] at this
          omega
        have hn3 : 0 < n * n * n := Int.mul_pos (Int.mul_pos hn hn) hn
        omega
    exact int_mul_le_mul_of_nonneg_left h1 hK
  have hcomb : n * (E2 * (n * n)) ≤ n * ((K_minus * K) * S4) := by
    have hl : (n * n * n) * E2 = n * (E2 * (n * n)) := by
      rw [Int.mul_comm (n * n * n) E2, Int.mul_assoc E2 (n * n) n,
          Int.mul_comm (E2 * (n * n)) n, Int.mul_comm (n * n) n]
    have hm : (K * E2) * E2 = K * (E2 * E2) := Int.mul_assoc K E2 E2
    have hr : K * ((K_minus * n) * S4) = n * ((K_minus * K) * S4) := by
      rw [Int.mul_comm K_minus n, Int.mul_assoc n K_minus S4,
          int_mul_left_comm K n (K_minus * S4), Int.mul_comm K (K_minus * S4),
          Int.mul_assoc K_minus S4 K, Int.mul_comm S4 K, ← Int.mul_assoc K_minus K S4]
    rw [← hl, ← hr]
    exact Int.le_trans h2 (by rw [hm]; exact h3)
  exact int_le_of_mul_le_mul_left_pos hn hcomb

/-- **Cleared `q = 2` Dual Rényi-2 Doubling of `μ_A^{(4)}`** (Paper 11, Thm. 4.1(iii)):
    From `E_4^2 ≤ D_22 * S_8`, `D_22 ≤ K_22 * n`, `n^3 ≤ K * E_2`, and `E_2^3 ≤ n^2 * E_4`,
    deduce `E_4 * E_2^2 ≤ (K_22 * K) * S_8`. -/
theorem dual_renyi2_p4_doubling_q2 (n E2 E4 S8 D22 K22 K : Int)
    (hn : 0 < n) (hE2 : 0 < E2) (hE4 : 0 < E4) (hS8 : 0 ≤ S8)
    (hholder : E4 * E4 ≤ D22 * S8)
    (hD22 : D22 ≤ K22 * n)
    (hE2_lo : n * n * n ≤ K * E2)
    (hlogc : E2 * E2 * E2 ≤ n * n * E4) :
    E4 * (E2 * E2) ≤ (K22 * K) * S8 := by
  have hK : 0 ≤ K := by
    cases Int.le_total 0 K with
    | inl h => exact h
    | inr h =>
      have : 0 ≤ (-K) * E2 := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul] at this
      have hn3 : 0 < n * n * n := Int.mul_pos (Int.mul_pos hn hn) hn
      omega
  -- First derive n * E_2^2 ≤ K * E_4:
  have hn_E2_sq : n * (E2 * E2) ≤ K * E4 := by
    have hmul : (n * n * n) * (E2 * E2) ≤ (K * E2) * (E2 * E2) :=
      int_mul_le_mul_of_nonneg_right hE2_lo (int_sq_nonneg E2)
    have hmul2 : K * (E2 * E2 * E2) ≤ K * (n * n * E4) :=
      int_mul_le_mul_of_nonneg_left hlogc hK
    have hre1 : (K * E2) * (E2 * E2) = K * (E2 * E2 * E2) := by
      rw [Int.mul_assoc K E2 (E2 * E2), ← Int.mul_assoc E2 E2 E2]
    have hcomb : (n * n) * (n * (E2 * E2)) ≤ (n * n) * (K * E4) := by
      have hl : (n * n * n) * (E2 * E2) = (n * n) * (n * (E2 * E2)) :=
        Int.mul_assoc (n * n) n (E2 * E2)
      have hr : K * (n * n * E4) = (n * n) * (K * E4) := by
        rw [int_mul_left_comm K (n * n) E4]
      rw [← hl, ← hr]
      exact Int.le_trans hmul (by rw [hre1]; exact hmul2)
    exact int_le_of_mul_le_mul_left_pos (Int.mul_pos hn hn) hcomb
  -- Now multiply by E_4 and apply E_4^2 ≤ K_22 * n * S_8:
  have h1 : E4 * E4 ≤ (K22 * n) * S8 :=
    Int.le_trans hholder (int_mul_le_mul_of_nonneg_right hD22 hS8)
  have h2 : n * (E4 * (E2 * E2)) ≤ K * (E4 * E4) := by
    have hstep := int_mul_le_mul_of_nonneg_right hn_E2_sq (by omega : 0 ≤ E4)
    have hl : (n * (E2 * E2)) * E4 = n * (E4 * (E2 * E2)) := by
      rw [Int.mul_assoc, Int.mul_comm (E2 * E2) E4]
    have hr : (K * E4) * E4 = K * (E4 * E4) := Int.mul_assoc K E4 E4
    rw [← hl, ← hr]
    exact hstep
  have h3 : K * (E4 * E4) ≤ K * ((K22 * n) * S8) :=
    int_mul_le_mul_of_nonneg_left h1 hK
  have h4 : K * ((K22 * n) * S8) = n * ((K22 * K) * S8) := by
    rw [Int.mul_comm K22 n, Int.mul_assoc n K22 S8,
        int_mul_left_comm K n (K22 * S8), Int.mul_comm K (K22 * S8),
        Int.mul_assoc K22 S8 K, Int.mul_comm S8 K, ← Int.mul_assoc K22 K S8]
  exact int_le_of_mul_le_mul_left_pos hn (Int.le_trans h2 (by rw [← h4]; exact h3))

/-! ## 5. Fixed-Lattice `m_0`-Fold Convolution Conservation Algebra -/

theorem two_mul_max_ge_add (a b : Int) : a + b ≤ 2 * max a b := by
  have h1 : a ≤ max a b := Int.le_max_left a b
  have h2 : b ≤ max a b := Int.le_max_right a b
  omega

/-- **Fixed-Lattice Conservation Corollary** (Paper 11, Thm. 4.2):
    `H_inc + Φ_new ≥ Φ_old` implies `2 * max(H_inc, Φ_new) ≥ Φ_old`. -/
theorem conservation_max_half_bound (H_inc Phi_new Phi_old : Int)
    (h : Phi_old ≤ H_inc + Phi_new) :
    Phi_old ≤ 2 * max H_inc Phi_new :=
  Int.le_trans h (two_mul_max_ge_add H_inc Phi_new)

/-- Exact `2 × 2` regularized determinant monotonicity under `m_0 ≥ 1` scaling:
    for PSD `Σ = [[a, b], [b, d]]` (`a ≥ 0, d ≥ 0, a d ≥ b^2`) and `c ≥ 0`,
    `det(m_0 Σ + c I_2) ≥ det(Σ + c I_2)`. -/
theorem det2_monotone_scale (a b d c m0 : Int)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : 0 ≤ c) (hpsd : b * b ≤ a * d) (hm : 1 ≤ m0) :
    (a + c) * (d + c) - b * b ≤ (m0 * a + c) * (m0 * d + c) - (m0 * b) * (m0 * b) := by
  have hexp1 : (a + c) * (d + c) - b * b = (a * d - b * b) + c * (a + d) + c * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm c d]
    omega
  have hexp2 : (m0 * a + c) * (m0 * d + c) - (m0 * b) * (m0 * b) =
      (m0 * m0) * (a * d - b * b) + m0 * (c * (a + d)) + c * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : (m0 * a) * (m0 * d) = (m0 * m0) * (a * d) := by
      rw [Int.mul_assoc, int_mul_left_comm a m0 d, ← Int.mul_assoc]
    have t2 : (m0 * b) * (m0 * b) = (m0 * m0) * (b * b) := by
      rw [Int.mul_assoc, int_mul_left_comm b m0 b, ← Int.mul_assoc]
    have t3 : (m0 * a) * c + c * (m0 * d) = m0 * (c * (a + d)) := by
      rw [Int.mul_add c a d, Int.mul_add m0 (c * a) (c * d)]
      have u1 : (m0 * a) * c = m0 * (c * a) := by
        rw [Int.mul_assoc, Int.mul_comm a c]
      have u2 : c * (m0 * d) = m0 * (c * d) := int_mul_left_comm c m0 d
      rw [u1, u2]
    rw [t1, t2, Int.mul_sub]
    omega
  rw [hexp1, hexp2]
  have hm2 : 1 ≤ m0 * m0 := by
    have h1 : 1 * 1 ≤ m0 * m0 := int_sq_le_sq_of_nonneg (by omega) hm
    omega
  have hdet_nn : 0 ≤ a * d - b * b := by omega
  have htr_nn : 0 ≤ c * (a + d) := Int.mul_nonneg hc (by omega)
  have p1 : a * d - b * b ≤ (m0 * m0) * (a * d - b * b) := by
    have := int_mul_le_mul_of_nonneg_right hm2 hdet_nn
    rw [Int.one_mul] at this
    exact this
  have p2 : c * (a + d) ≤ m0 * (c * (a + d)) := by
    have := int_mul_le_mul_of_nonneg_right hm htr_nn
    rw [Int.one_mul] at this
    exact this
  omega

/-- Cleared-power `Ψ_M` conservation identity: `(P_W^2 * D_m^M) = (D_1^M * P_W^2) * ...`
    in exact cleared form: `(P_W * P_W) * D_m^M = P_W^2 * D_m^M`, and cancellation of `P_W^2`. -/
theorem conservation_cleared_psi_identity (P_W P_X D1 Dm : Nat) (M : Nat) :
    (P_W * P_W) * (Dm ^ M * P_X * P_X) = (P_X * P_X) * (P_W * P_W * Dm ^ M) := by
  have h1 : (P_W * P_W) * (Dm ^ M * P_X * P_X) = (P_W * P_W * Dm ^ M) * (P_X * P_X) := by
    rw [Nat.mul_assoc (P_W * P_W) (Dm ^ M * P_X) P_X,
        Nat.mul_assoc (P_W * P_W) (Dm ^ M) P_X,
        Nat.mul_assoc (P_W * P_W * Dm ^ M) P_X P_X]
  rw [h1, Nat.mul_comm]

theorem conservation_cleared_psi_ge (P_X D1 Dm M : Nat) (hD : D1 ≤ Dm) :
    D1 ^ M * (P_X * P_X) ≤ Dm ^ M * (P_X * P_X) :=
  Nat.mul_le_mul_right (P_X * P_X) (nat_pow_mono hD M)

/-! ## 6. Exact Binary Collision-Entropy Sum-of-Squares Identity -/

/-- Cleared binary linear/collision entropy `D^2 * L_2(p/D) = 2 p (D - p)`. -/
def binLinEnt (p D : Int) : Int := 2 * p * (D - p)

/-- Cleared sum-of-two-Bernoullis collision entropy `D^4 * L_2(Bern(p/D) + Bern(q/D))`. -/
def binSumLinEnt (p q D : Int) : Int :=
  let p0 := (D - p) * (D - q)
  let p1 := p * (D - q) + (D - p) * q
  let p2 := p * q
  (D * D) * (D * D) - (p0 * p0 + p1 * p1 + p2 * p2)

/-- Exact helper identity `D^4 * L_2(X + Y) = D^2 (L_1 + L_2) - (3/2) L_1 L_2` (cleared by `2`). -/
theorem binSumLinEnt_formula (p q D : Int) :
    2 * binSumLinEnt p q D =
    2 * (D * D) * (binLinEnt p D + binLinEnt q D) - 3 * (binLinEnt p D * binLinEnt q D) := by
  dsimp only [binSumLinEnt, binLinEnt]
  -- Expand using P = p*(D-p) and Q = q*(D-q):
  -- Notice p0 + p1 + p2 = D^2, so (D^2)^2 - (p0^2 + p1^2 + p2^2) = 2*(p0*p1 + p0*p2 + p1*p2).
  let P := p * (D - p)
  let Q := q * (D - q)
  have hp_sum : (D - p) * (D - q) + (p * (D - q) + (D - p) * q) + p * q = D * D := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul]
    omega
  have hsq_sum : (D * D) * (D * D) -
      (((D - p) * (D - q)) * ((D - p) * (D - q)) +
       (p * (D - q) + (D - p) * q) * (p * (D - q) + (D - p) * q) +
       (p * q) * (p * q)) =
      2 * (((D - p) * (D - q)) * (p * (D - q) + (D - p) * q) +
           ((D - p) * (D - q)) * (p * q) +
           (p * (D - q) + (D - p) * q) * (p * q)) := by
    have hs : ((D - p) * (D - q) + (p * (D - q) + (D - p) * q) + p * q) *
              ((D - p) * (D - q) + (p * (D - q) + (D - p) * q) + p * q) = (D * D) * (D * D) := by
      rw [hp_sum]
    rw [← hs]
    set x := (D - p) * (D - q)
    set y := p * (D - q) + (D - p) * q
    set z := p * q
    rw [int_sq_add_expand (x + y) z, int_sq_add_expand x y, Int.add_mul]
    omega
  rw [hsq_sum]
  -- Simplify each product in terms of P = p*(D-p) and Q = q*(D-q):
  have h_mid : ((D - p) * (D - q)) * (p * q) = P * Q := by
    dsimp only [P, Q]
    rw [Int.mul_assoc, int_mul_left_comm (D - q) p q, ← Int.mul_assoc,
        Int.mul_comm (D - p) p, Int.mul_comm (D - q) q]
  have h_p0p1 : ((D - p) * (D - q)) * (p * (D - q) + (D - p) * q) =
      P * ((D - q) * (D - q)) + Q * ((D - p) * (D - p)) := by
    rw [Int.mul_add]
    have t1 : ((D - p) * (D - q)) * (p * (D - q)) = P * ((D - q) * (D - q)) := by
      dsimp only [P]
      rw [Int.mul_assoc, int_mul_left_comm (D - q) p (D - q), ← Int.mul_assoc, Int.mul_comm (D - p) p]
    have t2 : ((D - p) * (D - q)) * ((D - p) * q) = Q * ((D - p) * (D - p)) := by
      dsimp only [Q]
      rw [Int.mul_assoc, int_mul_left_comm (D - q) (D - p) q, ← Int.mul_assoc,
          Int.mul_comm (D - q) q, Int.mul_comm ((D - p) * (D - p)) (q * (D - q))]
    rw [t1, t2]
  have h_p1p2 : (p * (D - q) + (D - p) * q) * (p * q) =
      Q * (p * p) + P * (q * q) := by
    rw [Int.add_mul]
    have t1 : (p * (D - q)) * (p * q) = Q * (p * p) := by
      dsimp only [Q]
      rw [Int.mul_assoc, int_mul_left_comm (D - q) p q, ← Int.mul_assoc,
          Int.mul_comm (D - q) q, Int.mul_comm (p * p) (q * (D - q))]
    have t2 : ((D - p) * q) * (p * q) = P * (q * q) := by
      dsimp only [P]
      rw [Int.mul_assoc, int_mul_left_comm q p q, ← Int.mul_assoc, Int.mul_comm (D - p) p]
    rw [t1, t2]
  have h_sq_P : (D - p) * (D - p) + p * p = D * D - 2 * P := by
    dsimp only [P]
    rw [int_sq_sub_expand, Int.mul_sub, Int.mul_comm D p]
    omega
  have h_sq_Q : (D - q) * (D - q) + q * q = D * D - 2 * Q := by
    dsimp only [Q]
    rw [int_sq_sub_expand, Int.mul_sub, Int.mul_comm D q]
    omega
  rw [h_mid, h_p0p1, h_p1p2]
  have hcomb : P * ((D - q) * (D - q)) + Q * ((D - p) * (D - p)) + P * Q +
               (Q * (p * p) + P * (q * q)) =
               P * (D * D - 2 * Q) + Q * (D * D - 2 * P) + P * Q := by
    rw [← h_sq_P, ← h_sq_Q, Int.mul_add P, Int.mul_add Q]
    omega
  rw [hcomb, Int.mul_sub, Int.mul_sub]
  have hPQ1 : P * (2 * Q) = 2 * (P * Q) := int_mul_left_comm P 2 Q
  have hPQ2 : Q * (2 * P) = 2 * (P * Q) := by
    rw [int_mul_left_comm Q 2 P, Int.mul_comm Q P]
  have hL1 : 2 * p * (D - p) = 2 * P := Int.mul_assoc 2 p (D - p)
  have hL2 : 2 * q * (D - q) = 2 * Q := Int.mul_assoc 2 q (D - q)
  have hLL : (2 * P) * (2 * Q) = 4 * (P * Q) := by
    rw [Int.mul_assoc, int_mul_left_comm P 2 Q, ← Int.mul_assoc]
  rw [hPQ1, hPQ2, hL1, hL2, hLL, Int.mul_add, Int.mul_add]
  have r1 : 2 * (D * D) * (2 * P) = 4 * (P * (D * D)) := by
    rw [Int.mul_assoc, int_mul_left_comm (D * D) 2 P, ← Int.mul_assoc, Int.mul_comm (D * D) P]
  have r2 : 2 * (D * D) * (2 * Q) = 4 * (Q * (D * D)) := by
    rw [Int.mul_assoc, int_mul_left_comm (D * D) 2 Q, ← Int.mul_assoc, Int.mul_comm (D * D) Q]
  rw [r1, r2]
  omega

/-- **Exact Binary Collision-Entropy Sum-of-Squares Identity** (Paper 11, Thm. 4.3):
    `8 L_2(X + Y) - 5 (L_2(X) + L_2(Y)) = 3 (L_2(X)(1 - 2q)^2 + L_2(Y)(1 - 2p)^2)` (cleared by `D^4`). -/
theorem binary_collision_sos_cleared_identity (p q D : Int) :
    8 * binSumLinEnt p q D - 5 * (D * D) * (binLinEnt p D + binLinEnt q D) =
    3 * (binLinEnt p D * ((D - 2 * q) * (D - 2 * q)) +
         binLinEnt q D * ((D - 2 * p) * (D - 2 * p))) := by
  have hf := binSumLinEnt_formula p q D
  have h8 : 8 * binSumLinEnt p q D = 4 * (2 * binSumLinEnt p q D) := by
    rw [← Int.mul_assoc]
  rw [h8, hf]
  have hsq_p : (D - 2 * p) * (D - 2 * p) = D * D - 2 * binLinEnt p D := by
    dsimp only [binLinEnt]
    rw [int_sq_sub_expand, Int.mul_sub, Int.mul_assoc 2 p D, Int.mul_assoc 2 p p]
    have t1 : (2 * p) * (2 * p) = 4 * (p * p) := by
      rw [Int.mul_assoc, int_mul_left_comm p 2 p, ← Int.mul_assoc]
    have t2 : 2 * (D * (2 * p)) = 4 * (p * D) := by
      rw [int_mul_left_comm D 2 p, ← Int.mul_assoc, Int.mul_comm D p]
    rw [t1, t2]
    omega
  have hsq_q : (D - 2 * q) * (D - 2 * q) = D * D - 2 * binLinEnt q D := by
    dsimp only [binLinEnt]
    rw [int_sq_sub_expand, Int.mul_sub, Int.mul_assoc 2 q D, Int.mul_assoc 2 q q]
    have t1 : (2 * q) * (2 * q) = 4 * (q * q) := by
      rw [Int.mul_assoc, int_mul_left_comm q 2 q, ← Int.mul_assoc]
    have t2 : 2 * (D * (2 * q)) = 4 * (q * D) := by
      rw [int_mul_left_comm D 2 q, ← Int.mul_assoc, Int.mul_comm D q]
    rw [t1, t2]
    omega
  rw [hsq_p, hsq_q, Int.mul_sub, Int.mul_sub]
  set L1 := binLinEnt p D
  set L2 := binLinEnt q D
  have c1 : L1 * (2 * L2) = 2 * (L1 * L2) := int_mul_left_comm L1 2 L2
  have c2 : L2 * (2 * L1) = 2 * (L1 * L2) := by
    rw [int_mul_left_comm L2 2 L1, Int.mul_comm L2 L1]
  have c3 : L1 * (D * D) = (D * D) * L1 := Int.mul_comm _ _
  have c4 : L2 * (D * D) = (D * D) * L2 := Int.mul_comm _ _
  rw [c1, c2, c3, c4, Int.mul_sub, Int.mul_add]
  have c5 : 4 * (2 * (D * D) * (L1 + L2)) = 8 * ((D * D) * (L1 + L2)) := by
    rw [← Int.mul_assoc 4 2, Int.mul_assoc 8 (D * D) (L1 + L2)]
  have c6 : 5 * (D * D) * (L1 + L2) = 5 * ((D * D) * (L1 + L2)) := Int.mul_assoc 5 (D * D) (L1 + L2)
  rw [c5, c6, Int.mul_add (D * D) L1 L2]
  omega

/-- Nonnegativity corollary: `L_2(X + Y) ≥ (5/8) (L_2(X) + L_2(Y))` for all `0 ≤ p, q ≤ D`. -/
theorem binary_collision_sos_nonneg (p q D : Int)
    (hp : 0 ≤ p ∧ p ≤ D) (hq : 0 ≤ q ∧ q ≤ D) :
    5 * (D * D) * (binLinEnt p D + binLinEnt q D) ≤ 8 * binSumLinEnt p q D := by
  have hid := binary_collision_sos_cleared_identity p q D
  have hL1 : 0 ≤ binLinEnt p D := by
    dsimp only [binLinEnt]
    exact Int.mul_nonneg (by omega) (by omega)
  have hL2 : 0 ≤ binLinEnt q D := by
    dsimp only [binLinEnt]
    exact Int.mul_nonneg (by omega) (by omega)
  have ht1 : 0 ≤ binLinEnt p D * ((D - 2 * q) * (D - 2 * q)) :=
    Int.mul_nonneg hL1 (int_sq_nonneg _)
  have ht2 : 0 ≤ binLinEnt q D * ((D - 2 * p) * (D - 2 * p)) :=
    Int.mul_nonneg hL2 (int_sq_nonneg _)
  omega

/-- Exact equality at the center `p = q = D / 2` (`2p = D, 2q = D`). -/
theorem binary_collision_sos_eq_center (p q D : Int) (hp : 2 * p = D) (hq : 2 * q = D) :
    8 * binSumLinEnt p q D = 5 * (D * D) * (binLinEnt p D + binLinEnt q D) := by
  have hid := binary_collision_sos_cleared_identity p q D
  have h1 : D - 2 * p = 0 := by omega
  have h2 : D - 2 * q = 0 := by omega
  rw [h1, h2] at hid
  omega

/-- Exact equality at the corner `p = 0, q = 0`. -/
theorem binary_collision_sos_eq_corner_zero (D : Int) :
    8 * binSumLinEnt 0 0 D = 5 * (D * D) * (binLinEnt 0 D + binLinEnt 0 D) := by
  have hid := binary_collision_sos_cleared_identity 0 0 D
  have hL : binLinEnt 0 D = 0 := by dsimp only [binLinEnt]; omega
  rw [hL] at hid
  omega

/-! ## 7. Exact Markov Toeplitz Cholesky Identity & Variance Dominance -/

/-- Exact telescoping Cholesky sum for the Toeplitz entry `ρ^{|j - k|}` (Paper 11, Thm. 4.4):
    cleared by `D^{2 j}` for `j ≤ k`:
    `r^{j + k} + (D^2 - r^2) * ∑_{a = 1}^{j} D^{2(a-1)} r^{j + k - 2a} = D^{2 j} r^{k - j}`. -/
theorem toeplitz_cholesky_telescope (r D : Int) (k : Nat) :
    ∀ j : Nat, j ≤ k →
    r ^ (j + k) + (D * D - r * r) *
      sumFin j (fun a => (D ^ (2 * a.val)) * (r ^ (j + k - 2 * (a.val + 1)))) =
    (D ^ (2 * j)) * (r ^ (k - j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    dsimp only [sumFin]
    rw [Nat.zero_add, Nat.sub_zero, Nat.mul_zero, Int.pow_zero, Int.one_mul, Int.mul_zero, Int.add_zero]
  | succ j ih =>
    intro hjk
    have hj_le : j ≤ k := by omega
    -- Peel the last term a = j from sumFin (j + 1):
    dsimp only [sumFin]
    rw [Int.mul_add]
    -- Show the first j terms factor out r^2:
    have hshift : sumFin j (fun a => (D ^ (2 * a.val)) * (r ^ (j + 1 + k - 2 * (a.val + 1)))) =
        r * sumFin j (fun a => (D ^ (2 * a.val)) * (r ^ (j + k - 2 * (a.val + 1)))) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro a
      have ha : a.val < j := a.isLt
      have hexp : j + 1 + k - 2 * (a.val + 1) = (j + k - 2 * (a.val + 1)) + 1 := by omega
      rw [hexp, Int.pow_succ, int_mul_left_comm r (D ^ (2 * a.val)), Int.mul_comm (r ^ _) r]
    -- Wait: j + 1 + k - 2*(j + 1) = k - j - 1!
    have hlast_exp : j + 1 + k - 2 * (j + 1) = k - (j + 1) := by omega
    rw [hlast_exp, hshift]
    -- Wait: ih has r^(j+k) + (D^2-r^2)*S_j = D^(2j)*r^(k-j); multiply ih by r!
    have hih := ih hj_le
    have hmul_r : r * (r ^ (j + k) + (D * D - r * r) *
        sumFin j (fun a => (D ^ (2 * a.val)) * (r ^ (j + k - 2 * (a.val + 1))))) =
        r * ((D ^ (2 * j)) * (r ^ (k - j))) := by
      rw [hih]
    rw [Int.mul_add] at hmul_r
    have hpow1 : r * r ^ (j + k) = r ^ (j + 1 + k) := by
      have : j + 1 + k = (j + k) + 1 := by omega
      rw [this, Int.pow_succ, Int.mul_comm]
    have hpow2 : r * ((D ^ (2 * j)) * (r ^ (k - j))) =
        (D ^ (2 * j)) * (r * r * (r ^ (k - (j + 1)))) := by
      have hexp : k - j = (k - (j + 1)) + 1 := by omega
      rw [hexp, Int.pow_succ, int_mul_left_comm r (D ^ (2 * j)),
          Int.mul_comm (r ^ (k - (j + 1))) r, Int.mul_assoc]
    have hpow3 : D ^ (2 * (j + 1)) = (D ^ (2 * j)) * (D * D) := by
      have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [this, Int.pow_succ, Int.pow_succ, Int.mul_assoc]
    have hcomm : (D * D - r * r) * (r * sumFin j (fun a => (D ^ (2 * a.val)) * (r ^ (j + k - 2 * (a.val + 1))))) =
        r * ((D * D - r * r) * sumFin j (fun a => (D ^ (2 * a.val)) * (r ^ (j + k - 2 * (a.val + 1))))) :=
      int_mul_left_comm _ r _
    rw [hcomm, ← hpow1, hmul_r, hpow2, hpow3]
    rw [Int.sub_mul, Int.mul_assoc (D * D) (D ^ (2 * j)), Int.mul_comm (D * D) (D ^ (2 * j)),
        Int.mul_assoc (r * r) (D ^ (2 * j)), Int.mul_comm (r * r) (D ^ (2 * j)),
        Int.mul_assoc (D ^ (2 * j)) (D * D), Int.mul_assoc (D ^ (2 * j)) (r * r)]
    omega

/-- Exact cleared geometric sum: `(2 D - r) * ∑_{j=0}^{L-1} (2D)^{L-1-j} r^j = (2D)^L - r^L`. -/
def geomSumInt (b r : Int) : Nat → Int
  | 0 => 0
  | L + 1 => b * geomSumInt b r L + r ^ L

theorem geom_sum_int_identity (b r : Int) : ∀ L : Nat,
    (b - r) * geomSumInt b r L = b ^ L - r ^ L
  | 0 => by
    dsimp only [geomSumInt]
    rw [Int.mul_zero, Int.pow_zero, Int.pow_zero, Int.sub_self]
  | L + 1 => by
    dsimp only [geomSumInt]
    rw [Int.mul_add, int_mul_left_comm (b - r) b (geomSumInt b r L),
        geom_sum_int_identity b r L, Int.mul_sub, Int.sub_mul,
        Int.pow_succ b L, Int.pow_succ r L,
        Int.mul_comm (b ^ L) b, Int.mul_comm (r ^ L) r]
    omega

/-- Bounded-magnitude integer power inequality: `|r| ≤ B` implies `r^L ≤ B^L` (and `-B^L ≤ r^L`). -/
theorem int_pow_abs_le (r B : Int) (hlo : -B ≤ r) (hhi : r ≤ B) :
    ∀ L : Nat, -(B ^ L) ≤ r ^ L ∧ r ^ L ≤ B ^ L
  | 0 => by
    rw [Int.pow_zero, Int.pow_zero]
    omega
  | L + 1 => by
    have ⟨ih_lo, ih_hi⟩ := int_pow_abs_le r B hlo hhi L
    have hB : 0 ≤ B := by omega
    have hBL : 0 ≤ B ^ L := by
      cases Int.le_total 0 (B ^ L) with
      | inl h => exact h
      | inr h => omega
    rw [Int.pow_succ r L, Int.pow_succ B L]
    cases Int.le_total 0 r with
    | inl hr_nn =>
      have u1 : r ^ L * r ≤ B ^ L * r := int_mul_le_mul_of_nonneg_right ih_hi hr_nn
      have u2 : B ^ L * r ≤ B ^ L * B := int_mul_le_mul_of_nonneg_left hhi hBL
      have l1 : -(B ^ L) * r ≤ r ^ L * r := int_mul_le_mul_of_nonneg_right ih_lo hr_nn
      have l2 : -(B ^ L) * B ≤ -(B ^ L) * r := by
        have := int_mul_le_mul_of_nonneg_left hhi hBL
        rw [Int.neg_mul, Int.neg_mul]
        omega
      rw [Int.neg_mul] at l1 l2
      omega
    | inr hr_np =>
      have hnr : 0 ≤ -r := by omega
      have hnr_le : -r ≤ B := by omega
      have u1 : r ^ L * (-r) ≤ B ^ L * (-r) := int_mul_le_mul_of_nonneg_right ih_hi hnr
      have u2 : B ^ L * (-r) ≤ B ^ L * B := int_mul_le_mul_of_nonneg_left hnr_le hBL
      have l1 : -(B ^ L) * (-r) ≤ r ^ L * (-r) := int_mul_le_mul_of_nonneg_right ih_lo hnr
      have l2 : -(B ^ L) * B ≤ -(B ^ L) * (-r) := by
        have := int_mul_le_mul_of_nonneg_left hnr_le hBL
        rw [Int.neg_mul, Int.neg_mul]
        omega
      rw [Int.mul_neg] at u1 l1
      rw [Int.neg_mul, Int.mul_neg] at l2
      rw [Int.neg_mul] at l1
      omega

/-- **Cleared `a_0` Lower Bound for ALL `ρ = r / D ∈ [-1, 1]`** (Paper 11, Thm. 4.4(i)):
    Since `D_L = 2((2D)^L - D^L)/(2D)^L` and `a_0 = 2D * geomSumInt(2D, r, L)/(2D)^L`,
    `3 * a_0 ≥ D_L` is exact in cleared integers as `(2D)^L - D^L ≤ 3 * D * geomSumInt (2D) r L`. -/
theorem markov_a0_lower_all (r D : Int) (L : Nat) (hD : 0 < D) (hlo : -D ≤ r) (hhi : r ≤ D) :
    (2 * D) ^ L - D ^ L ≤ 3 * D * geomSumInt (2 * D) r L := by
  have hid := geom_sum_int_identity (2 * D) r L
  have ⟨_, hr_ub⟩ := int_pow_abs_le r D hlo hhi L
  have h1 : (2 * D) ^ L - D ^ L ≤ (2 * D - r) * geomSumInt (2 * D) r L := by
    rw [hid]
    omega
  have hden : 2 * D - r ≤ 3 * D := by omega
  have hgs_nn : 0 ≤ geomSumInt (2 * D) r L := by
    have hden_pos : 0 < 2 * D - r := by omega
    have hpow_ge : D ^ L ≤ (2 * D) ^ L := (int_pow_abs_le D (2 * D) (by omega) (by omega) L).2
    have hprod_nn : 0 ≤ (2 * D - r) * geomSumInt (2 * D) r L := by omega
    cases Int.le_total 0 (geomSumInt (2 * D) r L) with
    | inl h => exact h
    | inr h =>
      cases Int.lt_or_eq_of_le (show 0 ≤ -(geomSumInt (2 * D) r L) by omega) with
      | inl hgt =>
        have hp := Int.mul_pos hden_pos hgt
        rw [Int.mul_neg] at hp
        omega
      | inr he => omega
  have h2 : (2 * D - r) * geomSumInt (2 * D) r L ≤ (3 * D) * geomSumInt (2 * D) r L :=
    int_mul_le_mul_of_nonneg_right hden hgs_nn
  exact Int.le_trans h1 h2

/-- **Cleared Markov Variance Dominance `V(L, δ) ≥ (1/36) D_L^2` for ALL `δ ∈ [0, 1]`** (Paper 11, Thm. 4.4(i)):
    With `V_a0_num := D^2 * g_0^2` (representing `(1/4) a_0^2 * (2D)^{2L}`) and
    `D_L_sq_num := 4 * ((2D)^L - D^L)^2` (representing `D_L^2 * (2D)^{2L}`),
    `36 * V_a0_num ≥ D_L_sq_num` holds unconditionally (with equality at `r = -D`, even `L`). -/
theorem markov_var_ge_one_over_36 (r D : Int) (L : Nat) (hD : 0 < D) (hlo : -D ≤ r) (hhi : r ≤ D) :
    4 * (((2 * D) ^ L - D ^ L) * ((2 * D) ^ L - D ^ L)) ≤
    36 * ((D * D) * (geomSumInt (2 * D) r L * geomSumInt (2 * D) r L)) := by
  have ha0 := markov_a0_lower_all r D L hD hlo hhi
  have hpow_ge : D ^ L ≤ (2 * D) ^ L := (int_pow_abs_le D (2 * D) (by omega) (by omega) L).2
  have hsq : ((2 * D) ^ L - D ^ L) * ((2 * D) ^ L - D ^ L) ≤
      (3 * D * geomSumInt (2 * D) r L) * (3 * D * geomSumInt (2 * D) r L) :=
    int_sq_le_sq_of_nonneg (by omega) ha0
  have hre : (3 * D * geomSumInt (2 * D) r L) * (3 * D * geomSumInt (2 * D) r L) =
      9 * ((D * D) * (geomSumInt (2 * D) r L * geomSumInt (2 * D) r L)) := by
    set g0 := geomSumInt (2 * D) r L
    rw [Int.mul_assoc (3 * D) g0 (3 * D * g0), int_mul_left_comm g0 (3 * D) g0,
        ← Int.mul_assoc (3 * D) (3 * D) (g0 * g0)]
    have h9 : (3 * D) * (3 * D) = 9 * (D * D) := by
      rw [Int.mul_assoc 3 D (3 * D), int_mul_left_comm D 3 D, ← Int.mul_assoc 3 3 (D * D)]
    rw [h9, Int.mul_assoc 9 (D * D) (g0 * g0)]
  rw [hre] at hsq
  have h4 := int_mul_le_mul_of_nonneg_left hsq (show (0 : Int) ≤ 4 by omega)
  rw [← Int.mul_assoc 4 9] at h4
  exact h4

/-- Helper: `2^L ≤ 4^(L - 1)` for all `L ≥ 2`. -/
theorem nat_four_pow_pred_ge_two_pow : ∀ L : Nat, 2 ≤ L → 2 ^ L ≤ 4 ^ (L - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | L + 3, _ => by
    have ih := nat_four_pow_pred_ge_two_pow (L + 2) (by omega)
    have hsub : L + 3 - 1 = (L + 2 - 1) + 1 := by omega
    rw [hsub, Nat.pow_succ 2 (L + 2), Nat.pow_succ 4 (L + 2 - 1)]
    exact Nat.mul_le_mul ih (by omega)

/-- Helper: `2 D * r^(L - 1) ≤ D^L` for all `L ≥ 2` and `|2 r| ≤ D`. -/
theorem markov_mid_tail_bound (r D : Int) (L : Nat)
    (hL : 2 ≤ L) (hD : 0 < D) (hlo : -D ≤ 2 * r) (hhi : 2 * r ≤ D) :
    2 * D * r ^ (L - 1) ≤ D ^ L := by
  have hpow := (int_pow_abs_le (2 * r) D hlo hhi (L - 1)).2
  have h2r_pow : (2 * r) ^ (L - 1) = (2 : Int) ^ (L - 1) * r ^ (L - 1) := by
    have haux : ∀ (a b : Int) (k : Nat), (a * b) ^ k = a ^ k * b ^ k := by
      intro a b k
      induction k with
      | zero => rw [Int.pow_zero, Int.pow_zero, Int.pow_zero, Int.mul_one]
      | succ k ih =>
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih,
            Int.mul_assoc (a ^ k) (b ^ k), int_mul_left_comm (b ^ k) a b, ← Int.mul_assoc]
    exact haux 2 r (L - 1)
  rw [h2r_pow] at hpow
  -- Multiply hpow by 2 * D > 0:
  have hm := int_mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * D by omega)
  have hD_pow : D ^ L = D * D ^ (L - 1) := by
    have hexp : L = (L - 1) + 1 := by omega
    conv => lhs; rw [hexp, Int.pow_succ, Int.mul_comm]
  have h2_le : (2 : Int) ≤ (2 : Int) ^ (L - 1) := by
    have haux : ∀ k : Nat, 1 ≤ k → (2 : Int) ≤ (2 : Int) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => rw [Int.pow_succ, Int.pow_zero, Int.one_mul]; exact Int.le_refl 2
        | succ k' =>
          have ih' := ih (by omega)
          rw [Int.pow_succ]
          omega
    exact haux (L - 1) (by omega)
  have hDL_nn : 0 ≤ D ^ (L - 1) := by
    have haux : ∀ k : Nat, 0 ≤ D ^ k := by
      intro k
      induction k with
      | zero => rw [Int.pow_zero]; omega
      | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih (by omega)
    exact haux (L - 1)
  have h2pow_pos : (0 : Int) < (2 : Int) ^ (L - 1) := by omega
  have hstep1 : (2 : Int) ^ (L - 1) * (2 * D * r ^ (L - 1)) ≤ (2 : Int) ^ (L - 1) * D ^ L := by
    have hl : (2 : Int) ^ (L - 1) * (2 * D * r ^ (L - 1)) =
        (2 * D) * ((2 : Int) ^ (L - 1) * r ^ (L - 1)) :=
      (int_mul_left_comm (2 * D) ((2 : Int) ^ (L - 1)) (r ^ (L - 1))).symm
    have hr : (2 * D) * D ^ (L - 1) ≤ (2 : Int) ^ (L - 1) * D ^ L := by
      rw [hD_pow, Int.mul_assoc 2 D (D ^ (L - 1))]
      exact int_mul_le_mul_of_nonneg_right h2_le (Int.mul_nonneg (by omega) hDL_nn)
    rw [hl]
    exact Int.le_trans hm hr
  exact int_le_of_mul_le_mul_left_pos h2pow_pos hstep1

/-- **Cleared `a_0` Lower Bound on `δ ∈ [1/4, 3/4]` (`|2 r| ≤ D`)** (Paper 11, Thm. 4.4(ii)):
    `5 * a_0 ≥ 2 * D_L`, cleared as `2 * ((2D)^L - D^L) ≤ 5 * D * geomSumInt (2D) r L`. -/
theorem markov_a0_lower_mid (r D : Int) (L : Nat) (hD : 0 < D) (hlo : -D ≤ 2 * r) (hhi : 2 * r ≤ D) :
    2 * ((2 * D) ^ L - D ^ L) ≤ 5 * D * geomSumInt (2 * D) r L := by
  have hid := geom_sum_int_identity (2 * D) r L
  have ⟨_, hr_ub⟩ := int_pow_abs_le r D (by omega) (by omega) L
  have h1 : 2 * ((2 * D) ^ L - D ^ L) ≤ 2 * ((2 * D - r) * geomSumInt (2 * D) r L) := by
    rw [hid]
    omega
  have hden : 2 * (2 * D - r) ≤ 5 * D := by omega
  have hgs_nn : 0 ≤ geomSumInt (2 * D) r L := by
    have hden_pos : 0 < 2 * D - r := by omega
    have hpow_ge : D ^ L ≤ (2 * D) ^ L := (int_pow_abs_le D (2 * D) (by omega) (by omega) L).2
    have hprod_nn : 0 ≤ (2 * D - r) * geomSumInt (2 * D) r L := by omega
    cases Int.le_total 0 (geomSumInt (2 * D) r L) with
    | inl h => exact h
    | inr h =>
      cases Int.lt_or_eq_of_le (show 0 ≤ -(geomSumInt (2 * D) r L) by omega) with
      | inl hgt =>
        have hp := Int.mul_pos hden_pos hgt
        rw [Int.mul_neg] at hp
        omega
      | inr he => omega
  have h2 : (2 * (2 * D - r)) * geomSumInt (2 * D) r L ≤ (5 * D) * geomSumInt (2 * D) r L :=
    int_mul_le_mul_of_nonneg_right hden hgs_nn
  rw [← Int.mul_assoc 2 (2 * D - r)] at h1
  exact Int.le_trans h1 h2

/-- **Cleared `a_1` Lower Bound on `δ ∈ [1/4, 3/4]` for `L ≥ 2`**:
    `5 * a_1 ≥ 2 * D_L`, cleared as `2 * ((2D)^L - D^L) ≤ 5 * D * (2 * D * geomSumInt (2D) r (L - 1))`. -/
theorem markov_a1_lower_mid (r D : Int) (L : Nat)
    (hL : 2 ≤ L) (hD : 0 < D) (hlo : -D ≤ 2 * r) (hhi : 2 * r ≤ D) :
    2 * ((2 * D) ^ L - D ^ L) ≤ 5 * D * (2 * D * geomSumInt (2 * D) r (L - 1)) := by
  have htail := markov_mid_tail_bound r D L hL hD hlo hhi
  have hid := geom_sum_int_identity (2 * D) r (L - 1)
  have h2DL : (2 * D) ^ L = (2 * D) * (2 * D) ^ (L - 1) := by
    have hexp : L = (L - 1) + 1 := by omega
    conv => lhs; rw [hexp, Int.pow_succ, Int.mul_comm]
  have h1 : 2 * ((2 * D) ^ L - D ^ L) ≤
      (2 * (2 * D - r)) * (2 * D * geomSumInt (2 * D) r (L - 1)) := by
    have hmul : (2 * (2 * D - r)) * (2 * D * geomSumInt (2 * D) r (L - 1)) =
        2 * ((2 * D) * ((2 * D - r) * geomSumInt (2 * D) r (L - 1))) := by
      rw [Int.mul_assoc 2 (2 * D - r), int_mul_left_comm (2 * D - r) (2 * D)]
    rw [hmul, hid, Int.mul_sub, ← h2DL]
    omega
  have hgs_nn : 0 ≤ geomSumInt (2 * D) r (L - 1) := by
    have hden_pos : 0 < 2 * D - r := by omega
    have hpow_ge : r ^ (L - 1) ≤ (2 * D) ^ (L - 1) :=
      (int_pow_abs_le r (2 * D) (by omega) (by omega) (L - 1)).2
    have hprod_nn : 0 ≤ (2 * D - r) * geomSumInt (2 * D) r (L - 1) := by rw [hid]; omega
    cases Int.le_total 0 (geomSumInt (2 * D) r (L - 1)) with
    | inl h => exact h
    | inr h =>
      cases Int.lt_or_eq_of_le (show 0 ≤ -(geomSumInt (2 * D) r (L - 1)) by omega) with
      | inl hgt =>
        have hp := Int.mul_pos hden_pos hgt
        rw [Int.mul_neg] at hp
        omega
      | inr he => omega
  have h2 : (2 * (2 * D - r)) * (2 * D * geomSumInt (2 * D) r (L - 1)) ≤
      (5 * D) * (2 * D * geomSumInt (2 * D) r (L - 1)) :=
    int_mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg (by omega) hgs_nn)
  exact Int.le_trans h1 h2

/-- **Cleared Sharp Markov Variance Dominance `V(L, δ) ≥ (19/400) D_L^2` on `δ ∈ [1/4, 3/4]`** (Paper 11, Thm. 4.4(ii)):
    Using only the `a = 0` and `a = 1` Cholesky terms, proves `19 * D^2 * D_{L,num}^2 ≤ 400 * V_{01,num}`! -/
theorem markov_var_ge_19_over_400 (r D : Int) (L : Nat)
    (hL : 2 ≤ L) (hD : 0 < D) (hlo : -D ≤ 2 * r) (hhi : 2 * r ≤ D) :
    19 * (D * D) * (4 * (((2 * D) ^ L - D ^ L) * ((2 * D) ^ L - D ^ L))) ≤
    25 * (16 * (D * D) * ((D * D) * (geomSumInt (2 * D) r L * geomSumInt (2 * D) r L)) +
          4 * (D * D - r * r) *
            ((2 * D * D * geomSumInt (2 * D) r (L - 1)) *
             (2 * D * D * geomSumInt (2 * D) r (L - 1)))) := by
  have ha0 := markov_a0_lower_mid r D L hD hlo hhi
  have ha1 := markov_a1_lower_mid r D L hL hD hlo hhi
  have hpow_ge : D ^ L ≤ (2 * D) ^ L := (int_pow_abs_le D (2 * D) (by omega) (by omega) L).2
  set Δ := (2 * D) ^ L - D ^ L
  set g0 := geomSumInt (2 * D) r L
  set g1 := geomSumInt (2 * D) r (L - 1)
  have hΔ_nn : 0 ≤ Δ := by omega
  have hsq0 : (2 * Δ) * (2 * Δ) ≤ (5 * D * g0) * (5 * D * g0) :=
    int_sq_le_sq_of_nonneg (by omega) ha0
  have hsq1 : (2 * Δ) * (2 * Δ) ≤ (5 * D * (2 * D * g1)) * (5 * D * (2 * D * g1)) :=
    int_sq_le_sq_of_nonneg (by omega) ha1
  have h4r2 : 4 * (r * r) ≤ D * D := by
    have hsq := (int_pow_abs_le (2 * r) D hlo hhi 2).2
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
        Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul] at hsq
    have h4 : (2 * r) * (2 * r) = 4 * (r * r) := by
      rw [Int.mul_assoc 2 r (2 * r), int_mul_left_comm r 2 r, ← Int.mul_assoc 2 2]
    rw [h4] at hsq
    exact hsq
  have h3D2 : 3 * (D * D) ≤ 4 * (D * D - r * r) := by
    rw [Int.mul_sub]
    omega
  have h2Δ_sq : (2 * Δ) * (2 * Δ) = 4 * (Δ * Δ) := by
    rw [Int.mul_assoc 2 Δ (2 * Δ), int_mul_left_comm Δ 2 Δ, ← Int.mul_assoc 2 2]
  have h5g0_sq : (5 * D * g0) * (5 * D * g0) = 25 * ((D * D) * (g0 * g0)) := by
    rw [Int.mul_assoc (5 * D) g0 (5 * D * g0), int_mul_left_comm g0 (5 * D) g0,
        ← Int.mul_assoc (5 * D) (5 * D) (g0 * g0)]
    have h25 : (5 * D) * (5 * D) = 25 * (D * D) := by
      rw [Int.mul_assoc 5 D (5 * D), int_mul_left_comm D 5 D, ← Int.mul_assoc 5 5]
    rw [h25, Int.mul_assoc 25 (D * D) (g0 * g0)]
  have h5g1_sq : (5 * D * (2 * D * g1)) * (5 * D * (2 * D * g1)) =
      25 * ((2 * D * D * g1) * (2 * D * D * g1)) := by
    set u := 2 * D * D * g1
    have hlin' : 5 * D * (2 * D * g1) = 5 * u := by
      dsimp only [u]
      rw [Int.mul_assoc 5 D (2 * D * g1), Int.mul_assoc 2 D g1,
          int_mul_left_comm D 2 (D * g1), ← Int.mul_assoc 2 D (D * g1),
          ← Int.mul_assoc (2 * D) D g1]
    rw [hlin', Int.mul_assoc 5 u (5 * u), int_mul_left_comm u 5 u, ← Int.mul_assoc 5 5 (u * u)]
  rw [h2Δ_sq, h5g0_sq] at hsq0
  rw [h2Δ_sq, h5g1_sq] at hsq1
  have hterm0 : 16 * (D * D) * (4 * (Δ * Δ)) ≤ 16 * (D * D) * (25 * ((D * D) * (g0 * g0))) :=
    int_mul_le_mul_of_nonneg_left hsq0 (Int.mul_nonneg (by omega) (int_sq_nonneg D))
  have hterm1a : 3 * (D * D) * (4 * (Δ * Δ)) ≤ 3 * (D * D) * (25 * ((2 * D * D * g1) * (2 * D * D * g1))) :=
    int_mul_le_mul_of_nonneg_left hsq1 (Int.mul_nonneg (by omega) (int_sq_nonneg D))
  have hterm1b : 3 * (D * D) * (25 * ((2 * D * D * g1) * (2 * D * D * g1))) ≤
      4 * (D * D - r * r) * (25 * ((2 * D * D * g1) * (2 * D * D * g1))) :=
    int_mul_le_mul_of_nonneg_right h3D2 (Int.mul_nonneg (by omega) (int_sq_nonneg _))
  have hterm1 : 3 * (D * D) * (4 * (Δ * Δ)) ≤
      4 * (D * D - r * r) * (25 * ((2 * D * D * g1) * (2 * D * D * g1))) :=
    Int.le_trans hterm1a hterm1b
  have hsum_lhs : 19 * (D * D) * (4 * (Δ * Δ)) =
      16 * (D * D) * (4 * (Δ * Δ)) + 3 * (D * D) * (4 * (Δ * Δ)) := by
    rw [← Int.add_mul, ← Int.add_mul]
  have hsum_rhs : 25 * (16 * (D * D) * ((D * D) * (g0 * g0)) +
      4 * (D * D - r * r) * ((2 * D * D * g1) * (2 * D * D * g1))) =
      16 * (D * D) * (25 * ((D * D) * (g0 * g0))) +
      4 * (D * D - r * r) * (25 * ((2 * D * D * g1) * (2 * D * D * g1))) := by
    rw [Int.mul_add, int_mul_left_comm 25 (16 * (D * D)),
        int_mul_left_comm 25 (4 * (D * D - r * r))]
  rw [hsum_lhs, hsum_rhs]
  omega

/-- Exact rational comparison `19/400 > 5/108` (`2052 > 2000`). -/
theorem markov_19_over_400_gt_5_over_108 : 5 * 400 < 19 * 108 := by decide

/-- Immediate corollary: `V(L, δ) ≥ (5/108) D_L^2` on `δ ∈ [1/4, 3/4]`. -/
theorem markov_var_ge_5_over_108 (V_num D_sq : Int) (hD_sq : 0 ≤ D_sq)
    (h19 : 19 * D_sq ≤ 400 * V_num) :
    5 * D_sq ≤ 108 * V_num := by
  have h1 : 108 * (19 * D_sq) ≤ 108 * (400 * V_num) :=
    int_mul_le_mul_of_nonneg_left h19 (by omega)
  have h2 : 400 * (5 * D_sq) ≤ 108 * (19 * D_sq) := by
    rw [← Int.mul_assoc 400 5 D_sq, ← Int.mul_assoc 108 19 D_sq]
    exact int_mul_le_mul_of_nonneg_right (by omega) hD_sq
  have h3 : 400 * (5 * D_sq) ≤ 400 * (108 * V_num) := by
    rw [int_mul_left_comm 108 400 V_num] at h1
    exact Int.le_trans h2 h1
  exact int_le_of_mul_le_mul_left_pos (by omega) h3

/-! ## 8. Anisotropic Gaussian Hermite Mode Dominance & Non-Commuting `Δ_s` Matrix Identity -/

/-- **Hermite Mode Dominance** (Paper 11, Thm. 6.1):
    `(m - 1)/(m + 1) ≤ 1 - 2^(2 - m)` for ALL `m ≥ 3`, cleared as
    `(m - 1) * 2^(m - 2) ≤ (m + 1) * (2^(m - 2) - 1)`, i.e. `m + 1 ≤ 2^(m - 1)`! -/
theorem hermite_mode_dominance_all : ∀ m : Nat, 3 ≤ m →
    (m - 1) * 2 ^ (m - 2) + (m + 1) ≤ (m + 1) * 2 ^ (m - 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | m + 4, _ => by
    have ih := hermite_mode_dominance_all (m + 3) (by omega)
    have hpow : 2 ^ (m + 4 - 2) = 2 ^ (m + 3 - 2) * 2 := by
      have : m + 4 - 2 = (m + 3 - 2) + 1 := by omega
      rw [this, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ (m + 3 - 2) := nat_pow_pos 2 (by omega) (m + 3 - 2)
    -- From ih: (m+2)*P + (m+4) ≤ (m+4)*P  ==>  m + 4 ≤ 2 * P.
    -- Need: (m+3)*(2*P) + (m+5) ≤ (m+5)*(2*P)  <==>  m + 5 ≤ 4 * P!
    rw [hpow]
    set P := 2 ^ (m + 3 - 2)
    have hkey : m + 4 ≤ 2 * P := by
      have h1 : (m + 4) * P = (m + 2) * P + 2 * P := by
        have : m + 4 = (m + 2) + 2 := by omega
        rw [this, Nat.add_mul]
      omega
    have hneed : m + 5 ≤ 4 * P := by omega
    have hexp : (m + 5) * (P * 2) = (m + 3) * (P * 2) + 4 * P := by
      have : m + 5 = (m + 3) + 2 := by omega
      rw [this, Nat.add_mul]
      omega
    omega

/-- Exact equality of Hermite mode dominance at `m = 3`: `(3-1)/(3+1) = 1/2 = 1 - 2^{-1}`. -/
theorem hermite_mode_dominance_eq3 : (3 - 1) * 2 ^ (3 - 2) + (3 + 1) = (3 + 1) * 2 ^ (3 - 2) := by
  decide

/-- **Pointwise Anisotropic Cauchy–Schwarz Ratio Bound** (Paper 11, Thm. 6.1 Step 4):
    If `A ≤ m * B`, then `(m + 1) * (A - B) ≤ (m - 1) * (A + B)`. -/
theorem aniso_cs_ratio_bound (m A B : Int) (hcs : A ≤ m * B) :
    (m + 1) * (A - B) ≤ (m - 1) * (A + B) := by
  rw [Int.add_mul, Int.one_mul, Int.sub_mul, Int.one_mul,
      Int.mul_sub, Int.mul_add]
  omega

/-- Generic `r × r` integer matrix multiplication over `Fin r`. -/
def matMul {r : Nat} (A B : Fin r → Fin r → Int) : Fin r → Fin r → Int :=
  fun i j => sumFin r (fun k => A i k * B k j)

def matI (r : Nat) : Fin r → Fin r → Int :=
  fun i j => if i.val = j.val then 1 else 0

def matScale {r : Nat} (c : Int) (A : Fin r → Fin r → Int) : Fin r → Fin r → Int :=
  fun i j => c * A i j

def matSub {r : Nat} (A B : Fin r → Fin r → Int) : Fin r → Fin r → Int :=
  fun i j => A i j - B i j

theorem matMul_add_left {r : Nat} (A B C : Fin r → Fin r → Int) (i j : Fin r) :
    matMul (fun a b => A a b + B a b) C i j = matMul A C i j + matMul B C i j := by
  dsimp only [matMul]
  rw [← sumFin_add]
  apply sumFin_congr
  intro k
  exact Int.add_mul (A i k) (B i k) (C k j)

theorem matMul_sub_left {r : Nat} (A B C : Fin r → Fin r → Int) (i j : Fin r) :
    matMul (matSub A B) C i j = matMul A C i j - matMul B C i j := by
  dsimp only [matMul, matSub]
  rw [← sumFin_sub]
  apply sumFin_congr
  intro k
  exact Int.sub_mul (A i k) (B i k) (C k j)

theorem matMul_sub_right {r : Nat} (A B C : Fin r → Fin r → Int) (i j : Fin r) :
    matMul A (matSub B C) i j = matMul A B i j - matMul A C i j := by
  dsimp only [matMul, matSub]
  rw [← sumFin_sub]
  apply sumFin_congr
  intro k
  exact Int.mul_sub (A i k) (B k j) (C k j)

theorem matMul_scale_left {r : Nat} (c : Int) (A B : Fin r → Fin r → Int) (i j : Fin r) :
    matMul (matScale c A) B i j = c * matMul A B i j := by
  dsimp only [matMul, matScale]
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro k
  exact Int.mul_assoc c (A i k) (B k j)

theorem matMul_scale_right {r : Nat} (c : Int) (A B : Fin r → Fin r → Int) (i j : Fin r) :
    matMul A (matScale c B) i j = c * matMul A B i j := by
  dsimp only [matMul, matScale]
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro k
  exact (int_mul_left_comm c (A i k) (B k j)).symm

theorem matMul_I_left {r : Nat} (A : Fin r → Fin r → Int) (i j : Fin r) :
    matMul (matI r) A i j = A i j := by
  dsimp only [matMul, matI]
  have haux : ∀ (n : Nat) (k : Fin n) (f : Fin n → Int),
      sumFin n (fun m => (if k.val = m.val then (1 : Int) else 0) * f m) = f k := by
    intro n
    induction n with
    | zero => intro k; exact Fin.elim0 k
    | succ n ih =>
      intro k f
      dsimp only [sumFin]
      cases Nat.lt_or_ge k.val n with
      | inl hlt =>
        have hne : k.val ≠ n := by omega
        have hlast : (if k.val = n then (1 : Int) else 0) * f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
          rw [if_neg hne, Int.zero_mul]
        rw [hlast, Int.add_zero]
        have hres := ih ⟨k.val, hlt⟩ (fun m => f ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩)
        rw [hres]
        cases k; rfl
      | inr hge =>
        have hkeq : k.val = n := by have hk := k.isLt; omega
        have hzero : sumFin n (fun m => (if k.val = m.val then (1 : Int) else 0) *
            f ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩) = 0 := by
          rw [sumFin_congr n (g := fun _ => 0) (fun m => by
            have hne : k.val ≠ m.val := by have hm := m.isLt; omega
            rw [if_neg hne, Int.zero_mul])]
          exact sumFin_zero n
        rw [hzero, Int.zero_add, if_pos hkeq, Int.one_mul]
        cases k with
        | mk v hv =>
          have : v = n := hkeq
          subst this
          rfl
  exact haux r i (fun k => A k j)

theorem matMul_I_right {r : Nat} (A : Fin r → Fin r → Int) (i j : Fin r) :
    matMul A (matI r) i j = A i j := by
  dsimp only [matMul, matI]
  have hswap : sumFin r (fun k => A i k * (if k.val = j.val then (1 : Int) else 0)) =
      sumFin r (fun k => (if j.val = k.val then (1 : Int) else 0) * A i k) := by
    apply sumFin_congr
    intro k
    rw [Int.mul_comm]
    cases Decidable.em (k.val = j.val) with
    | inl h => rw [if_pos h, if_pos h.symm]
    | inr h => rw [if_neg h, if_neg (fun hs => h hs.symm)]
  rw [hswap]
  have h1 := matMul_I_left (fun _ k => A i k) j j
  dsimp only [matMul, matI] at h1
  exact h1

/-- **Exact Non-Commuting Negative-Tail `Δ_s` Matrix Identity** (Paper 11, Thm. 6.2(ii)):
    Over ANY dimension `r` and ANY `r × r` integer matrix `A` (with cleared scale `u = 1 + s`),
    setting `Δ := I - u * A`, we have entrywise:
    `u^2 * (A * (I - A)) - s * I = (2 - u) * Δ - Δ * Δ` (equivalently `(1 - s) * Δ - Δ^2`
    when `u = 1 + s`, since `2 - u = 1 - s`, cleared by `(1 + s)^2`!). -/
theorem delta_s_matrix_identity {r : Nat} (s : Int) (A : Fin r → Fin r → Int) (i j : Fin r) :
    let u := 1 + s
    let Δ := matSub (matI r) (matScale u A)
    (u * u) * matMul A (matSub (matI r) A) i j - s * matI r i j =
    (1 - s) * Δ i j - matMul Δ Δ i j := by
  intro u Δ
  -- Expand Δ * Δ = (I - u A)(I - u A) = I - 2 u A + u^2 A^2:
  have hΔ2 : matMul Δ Δ i j =
      matI r i j - 2 * u * A i j + (u * u) * matMul A A i j := by
    dsimp only [Δ]
    rw [matMul_sub_left, matMul_sub_right, matMul_sub_right,
        matMul_I_left, matMul_I_left, matMul_I_right,
        matMul_scale_left, matMul_scale_right, matMul_scale_left, matMul_scale_right]
    dsimp only [matScale]
    have h2u : u * A i j + u * A i j = 2 * u * A i j := by
      rw [Int.mul_assoc 2 u (A i j)]
      omega
    have hu2 : u * (u * matMul A A i j) = (u * u) * matMul A A i j :=
      (Int.mul_assoc u u (matMul A A i j)).symm
    rw [hu2]
    omega
  have hLHS : matMul A (matSub (matI r) A) i j = A i j - matMul A A i j := by
    rw [matMul_sub_right, matMul_I_right]
  rw [hLHS, hΔ2, Int.mul_sub]
  dsimp only [Δ, matSub, matScale]
  rw [Int.mul_sub]
  have hu_def : u = 1 + s := rfl
  have hA_coef : (u * u) * A i j = 2 * u * A i j - (1 - s) * (u * A i j) := by
    have hc : u * u = 2 * u - (1 - s) * u := by
      rw [hu_def, Int.mul_add, Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_one]
      omega
    rw [hc, Int.sub_mul, Int.mul_assoc 2 u (A i j), Int.mul_assoc (1 - s) u (A i j)]
  have hI_coef : (1 - s) * matI r i j - matI r i j = -(s * matI r i j) := by
    rw [Int.sub_mul, Int.one_mul]
    omega
  rw [hA_coef]
  omega

end SpectralF2LaplacianAndL4Doubling

/-! ## Axiom Audit (Pure `Init` Axioms Only) -/
#print axioms SpectralF2LaplacianAndL4Doubling.nat_pow_pos
#print axioms SpectralF2LaplacianAndL4Doubling.nat_pow_mono
#print axioms SpectralF2LaplacianAndL4Doubling.int_sq_nonneg
#print axioms SpectralF2LaplacianAndL4Doubling.int_two_mul_le_sq_sum
#print axioms SpectralF2LaplacianAndL4Doubling.int_four_mul_le_sq_add
#print axioms SpectralF2LaplacianAndL4Doubling.sumFin_congr
#print axioms SpectralF2LaplacianAndL4Doubling.sumFin_add
#print axioms SpectralF2LaplacianAndL4Doubling.sumFin_sub
#print axioms SpectralF2LaplacianAndL4Doubling.sumFin_mul_left
#print axioms SpectralF2LaplacianAndL4Doubling.sumFin_comm
#print axioms SpectralF2LaplacianAndL4Doubling.sumFin_nonneg
#print axioms SpectralF2LaplacianAndL4Doubling.sumFin_cauchy_schwarz
#print axioms SpectralF2LaplacianAndL4Doubling.f2_quad_expand
#print axioms SpectralF2LaplacianAndL4Doubling.f2_quad_nonneg
#print axioms SpectralF2LaplacianAndL4Doubling.f2_quad_affine_zero
#print axioms SpectralF2LaplacianAndL4Doubling.f2_quad_shift_invariant
#print axioms SpectralF2LaplacianAndL4Doubling.f2_laplacian_form_nonneg
#print axioms SpectralF2LaplacianAndL4Doubling.gram_psd_form_nonneg
#print axioms SpectralF2LaplacianAndL4Doubling.weighted_cs_norm_rayleigh_bridge
#print axioms SpectralF2LaplacianAndL4Doubling.energy_weighted_rayleigh_lower
#print axioms SpectralF2LaplacianAndL4Doubling.interval_1d_gap_identity
#print axioms SpectralF2LaplacianAndL4Doubling.interval_1d_gap_gt_three
#print axioms SpectralF2LaplacianAndL4Doubling.interval_1d_gap_lt_legendre_p2
#print axioms SpectralF2LaplacianAndL4Doubling.interval_1d_gap_lt_legendre_p3
#print axioms SpectralF2LaplacianAndL4Doubling.interval_1d_energy_peak_ge_endpoint
#print axioms SpectralF2LaplacianAndL4Doubling.interval_1d_corner_ratio_lt_one
#print axioms SpectralF2LaplacianAndL4Doubling.corner_collapse_pow_decay
#print axioms SpectralF2LaplacianAndL4Doubling.cube_dimfree_gap_identity
#print axioms SpectralF2LaplacianAndL4Doubling.cube_dimfree_gap_gt_eight_thirds
#print axioms SpectralF2LaplacianAndL4Doubling.cube_dimfree_tensor_two_odd
#print axioms SpectralF2LaplacianAndL4Doubling.cube_dimfree_tensor_three_odd
#print axioms SpectralF2LaplacianAndL4Doubling.cube_dimfree_tensor_ev_branch
#print axioms SpectralF2LaplacianAndL4Doubling.cube_dimfree_tensor_od_branch
#print axioms SpectralF2LaplacianAndL4Doubling.cube_dimfree_min_ge_eight_thirds
#print axioms SpectralF2LaplacianAndL4Doubling.four_bucket_snap_zero_viol
#print axioms SpectralF2LaplacianAndL4Doubling.bounded_carry_snap_zero_viol
#print axioms SpectralF2LaplacianAndL4Doubling.periodic_carry_quarter_zero_viol
#print axioms SpectralF2LaplacianAndL4Doubling.rounding_threshold_512_gap
#print axioms SpectralF2LaplacianAndL4Doubling.violation_card_plunnecke_bound
#print axioms SpectralF2LaplacianAndL4Doubling.halo_four_apx_remaining
#print axioms SpectralF2LaplacianAndL4Doubling.core_to_spec_halo_bound
#print axioms SpectralF2LaplacianAndL4Doubling.energy_e2_e3_e4_algebra
#print axioms SpectralF2LaplacianAndL4Doubling.energy_log_convexity_from_sums
#print axioms SpectralF2LaplacianAndL4Doubling.energy_e2_lower_from_doubling
#print axioms SpectralF2LaplacianAndL4Doubling.dual_n2_p4_ge_p2_cleared
#print axioms SpectralF2LaplacianAndL4Doubling.dual_renyi2_p2_doubling_q2
#print axioms SpectralF2LaplacianAndL4Doubling.dual_renyi2_p4_doubling_q2
#print axioms SpectralF2LaplacianAndL4Doubling.two_mul_max_ge_add
#print axioms SpectralF2LaplacianAndL4Doubling.conservation_max_half_bound
#print axioms SpectralF2LaplacianAndL4Doubling.det2_monotone_scale
#print axioms SpectralF2LaplacianAndL4Doubling.conservation_cleared_psi_identity
#print axioms SpectralF2LaplacianAndL4Doubling.conservation_cleared_psi_ge
#print axioms SpectralF2LaplacianAndL4Doubling.binSumLinEnt_formula
#print axioms SpectralF2LaplacianAndL4Doubling.binary_collision_sos_cleared_identity
#print axioms SpectralF2LaplacianAndL4Doubling.binary_collision_sos_nonneg
#print axioms SpectralF2LaplacianAndL4Doubling.binary_collision_sos_eq_center
#print axioms SpectralF2LaplacianAndL4Doubling.binary_collision_sos_eq_corner_zero
#print axioms SpectralF2LaplacianAndL4Doubling.toeplitz_cholesky_telescope
#print axioms SpectralF2LaplacianAndL4Doubling.geom_sum_int_identity
#print axioms SpectralF2LaplacianAndL4Doubling.int_pow_abs_le
#print axioms SpectralF2LaplacianAndL4Doubling.markov_a0_lower_all
#print axioms SpectralF2LaplacianAndL4Doubling.markov_var_ge_one_over_36
#print axioms SpectralF2LaplacianAndL4Doubling.nat_four_pow_pred_ge_two_pow
#print axioms SpectralF2LaplacianAndL4Doubling.markov_mid_tail_bound
#print axioms SpectralF2LaplacianAndL4Doubling.markov_a0_lower_mid
#print axioms SpectralF2LaplacianAndL4Doubling.markov_a1_lower_mid
#print axioms SpectralF2LaplacianAndL4Doubling.markov_var_ge_19_over_400
#print axioms SpectralF2LaplacianAndL4Doubling.markov_19_over_400_gt_5_over_108
#print axioms SpectralF2LaplacianAndL4Doubling.markov_var_ge_5_over_108
#print axioms SpectralF2LaplacianAndL4Doubling.hermite_mode_dominance_all
#print axioms SpectralF2LaplacianAndL4Doubling.hermite_mode_dominance_eq3
#print axioms SpectralF2LaplacianAndL4Doubling.aniso_cs_ratio_bound
#print axioms SpectralF2LaplacianAndL4Doubling.matMul_add_left
#print axioms SpectralF2LaplacianAndL4Doubling.matMul_sub_left
#print axioms SpectralF2LaplacianAndL4Doubling.matMul_sub_right
#print axioms SpectralF2LaplacianAndL4Doubling.matMul_scale_left
#print axioms SpectralF2LaplacianAndL4Doubling.matMul_scale_right
#print axioms SpectralF2LaplacianAndL4Doubling.matMul_I_left
#print axioms SpectralF2LaplacianAndL4Doubling.matMul_I_right
#print axioms SpectralF2LaplacianAndL4Doubling.delta_s_matrix_identity

