-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Init

/-!
# ClusterRectificationAndMatrixFisher.lean

Standalone `Init`-only Lean 4.34.1 formalization (zero Mathlib, zero `Classical.choice`,
zero `sorryAx`, zero `native_decide`, zero `Float`, audited via `#print axioms`) of the
exact discrete `(ℤ, ℚ)` algebraic core of Paper 10 (*Pontryagin–Voronoi Lifting, Rational
Cluster Rectification, and Basis-Free Harder–Narasimhan Reduction over the Integers*) and
its discrete matrix-Fisher extension:

1. **Finite-Index Deletion Monotonicity & Free-Boundary Support Lock (`q(x) < r + 4`)**
   (`finite_index_poly_identity`, `nat_bernoulli_strict`, `finite_index_f_strict_decreasing`,
   `finite_index_3125_cap`, `finite_index_rejection_all_dim`, `nat_one_minus_inv_bernoulli`,
   `hn_support_lock_from_optimality`):
   proves the exact polynomial identity `(k^2 + 3k + 1)(k + 1) = k(k + 2)^2 + 1`, strict
   monotonicity of `f(k) = ((k + 1)/k)^(k + 1)` in cleared integers for all `k ≥ 1`, the
   exact `3125 / 4096 < 1` sublattice-index rejection inequality `n^(r + 4) < m^2 (n - 1)^(r + 4)`
   for ALL dimensions `r ≥ 1`, all `n ≥ r + 4`, and all indices `m ≥ 2`, and the cleared
   integer support lock `q(x) < r + 4`.
2. **Sharpened `(14^r, 35^r)` Ellipsoid Packing, Universal `LDL^T` Snapping Constants, &
   Zero-Separation `4^{-d}` Pointwise Snapping**
   (`weighted_cs_two_three`, `weighted_cs_t4`, `packing_14_35_core_constants`,
   `packing_7_half_pow_bound`, `packing_35_quarter_pow_bound`, `snapping_synced_constants`,
   `snapping_bucket_certificates`, `zerosep_subcube_bucket_range`,
   `freiman2_zero_violation_subcube_1d`, `freiman2_zero_violation_centered_4m_1d`,
   `freiman2_zero_violation_subcube_vec`, `freiman2_zero_violation_centered_4m_vec`,
   `bucket_pigeonhole_exists`, `zerosep_4pow_d_pigeonhole`):
   certifies all packing and synchronized snapping constants (`192 < 196`, `1200 < 1225`,
   `7^2 < 4 * 16`, `35^2 < 16 * 256`, `48 * 53 = 2544`, `108 * 53 = 5724`, plus all five
   binomial-base certificates `48^d, 108^d, 53^d, 128^d, 27^d`), proves the exact 4-bucket
   `{-2, -1, 0, 1}` decomposition, both `q_sub`-sub-cube and `[-m, m)` inside `4m`-grid
   zero-violation Freiman-2 lemmas in arbitrary dimension, and choice-free bucket pigeonhole.
3. **Exact `SL_2(ℤ)` Shear Identity & Gram Determinant Positivity**
   (`mat2Det_mul`, `mat2Det_transpose`, `shearU_det`, `shearU_mul_inv`, `shearU_inv_mul`,
   `shearU_lattice_bijection`, `shearU_gram_det_invariant`, `shearU_annihilates_raw_drift`,
   `shearU_gram_det_pos`):
   proves `det(U) = 1` and `U * U⁻¹ = I_2` for `U = [[1, -GM], [0, 1]]`, exact lattice
   invariance, congruence invariance of Gram determinants, and exact elimination of the
   `Θ(G^2)` raw-basis drift terms in the cluster-lift covariance matrix.
4. **Exact Pure-`ℚ` Discrete Non-Commuting Matrix-Fisher Identity (`Theorem Q7`)**
   (`matMul_assoc`, `one_matMul`, `matMul_one`, `matMul_sub`, `matSub_mul`,
   `discrete_matrix_fisher_identity_scaled`, `discrete_matrix_fisher_identity`,
   `discrete_matrix_fisher_anisotropic_gaussian_zero`,
   `rank1_trace_quadratic_form`, `rank1_trace_nonneg`, `ldlt_sum_trace_nonneg`,
   `noncommuting_3x3_matrix_fisher_witness`):
   over arbitrary dimension `r : Nat` and non-commuting rational (denominator-cleared)
   matrices `M_k, M_{k+1}, J_k, J_{k+1} : Fin r → Fin r → Int`, proves
   `J_k * Δ_k * J_{k+1} = J_k - J_{k+1} - h * (J_k * J_{k+1})`, exact vanishing on every
   anisotropic Gaussian flow `M_{k+1} = M_k + h * I`, exact pure-`ℚ` `LDL^T` trace
   non-negativity `Tr(J Δ J^T) ≥ 0`, and an explicit non-commuting `3 × 3` unimodular witness.
5. **Exact Pure-`ℤ` Homomorphism Fiber-Doubling (`Lemma FIB-DOUB`), General-`s`
   Block-Triangular & Schur-Complement Determinant Identities, and Exact CRT Identity**
   (`fib_doub_max_fiber_bound`, `fib_doub_heavy_mass`, `fib_doub_heavy_image_card`,
   `fib_doub_heavy_doubling`, `mat3Det_upper_block_21`, `mat3Det_lower_block_21`,
   `mat3Det_upper_block_12`, `mat3Det_schur_21_identity`, `mat3Det_schur_12_identity`,
   `mat4Det_block_tri_22`, `dual_primal_crt_exact_identity`):
   proves the complete choice-free list-level heavy-fiber doubling theorem `|Y* + Y*| ≤ 4 K^2 |Y*|`,
   exact `2 × 2`, `3 × 3`, and `4 × 4` block-triangular and cleared Schur-complement
   determinant identities over `Int`, and the exact odd-coprime CRT identity.
-/

namespace ClusterRectificationAndMatrixFisher

/-! ## 0. Core Pure-`Init` Arithmetic & Finite-Sum Helpers -/

theorem nat_pow_pos (a : Nat) (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => by rw [Nat.pow_zero]; exact Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ]
    have h1 : 1 * 1 ≤ a ^ n * a := Nat.mul_le_mul (nat_pow_pos a ha n) ha
    omega

theorem nat_le_of_mul_le_mul_left {c a b : Nat} (hc : 1 ≤ c) (h : c * a ≤ c * b) : a ≤ b :=
  Nat.le_of_mul_le_mul_left h (by omega)

theorem nat_le_of_mul_le_mul_right {a b c : Nat} (hc : 1 ≤ c) (h : a * c ≤ b * c) : a ≤ b :=
  Nat.le_of_mul_le_mul_right h (by omega)

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    have hle : b * c ≤ a * c := Nat.mul_le_mul_right c hge
    omega

theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

theorem int_mul4_swap23 (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl hx => exact Int.mul_nonneg hx hx
  | inr hx =>
    have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem fin_eq_of_val_eq {n : Nat} : ∀ {a b : Fin n}, a.val = b.val → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Exact Kronecker delta on natural indices with `Int` output. -/
def kronecker (i j : Nat) : Int :=
  if i = j then 1 else 0

theorem kronecker_self (n : Nat) : kronecker n n = 1 :=
  if_pos rfl

theorem kronecker_ne {i j : Nat} (h : i ≠ j) : kronecker i j = 0 :=
  if_neg h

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

theorem sumFin_kronecker_left : ∀ (n : Nat) (k : Fin n) (f : Fin n → Int),
    sumFin n (fun i => kronecker k.val i.val * f i) = f k
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, f => by
    dsimp only [sumFin]
    cases Nat.lt_or_ge k.val n with
    | inl hlt =>
      have hne : k.val ≠ n := by omega
      have hlast : kronecker k.val n * f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        rw [kronecker_ne hne, Int.zero_mul]
      rw [hlast, Int.add_zero]
      have ih := sumFin_kronecker_left n ⟨k.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [ih]
      have heq : (⟨k.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = k := fin_eq_of_val_eq rfl
      rw [heq]
    | inr hge =>
      have hkeq : k.val = n := by have hk := k.isLt; omega
      have hzero : sumFin n (fun i => kronecker k.val i.val * f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        rw [sumFin_congr n (g := fun _ => 0) (fun i => by
          have hne : k.val ≠ i.val := by have hi := i.isLt; omega
          rw [kronecker_ne hne, Int.zero_mul])]
        exact sumFin_zero n
      rw [hzero, Int.zero_add, hkeq, kronecker_self, Int.one_mul]
      have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k := fin_eq_of_val_eq hkeq.symm
      rw [heq]

theorem sumFin_kronecker_right (n : Nat) (k : Fin n) (f : Fin n → Int) :
    sumFin n (fun i => f i * kronecker i.val k.val) = f k := by
  have hswap : sumFin n (fun i => f i * kronecker i.val k.val) =
               sumFin n (fun i => kronecker k.val i.val * f i) := by
    apply sumFin_congr
    intro i
    rw [Int.mul_comm]
    cases Decidable.em (i.val = k.val) with
    | inl heq =>
      rw [heq, kronecker_self]
    | inr hne =>
      have hne' : k.val ≠ i.val := fun h => hne h.symm
      rw [kronecker_ne hne, kronecker_ne hne']
  rw [hswap]
  exact sumFin_kronecker_left n k f

/-- Sum of a `Nat` list. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_le_mul_length (M : Nat) : ∀ (xs : List Nat),
    (∀ x ∈ xs, x ≤ M) → sumNat xs ≤ xs.length * M
  | [], _ => by dsimp only [sumNat, List.length]; omega
  | x :: xs, h => by
    dsimp only [sumNat]
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx : x ≤ M := h x (List.mem_cons_self _ _)
    have hxs : sumNat xs ≤ xs.length * M :=
      sumNat_le_mul_length M xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem mul_length_le_sumNat (m : Nat) : ∀ (xs : List Nat),
    (∀ x ∈ xs, m ≤ x) → xs.length * m ≤ sumNat xs
  | [], _ => by dsimp only [sumNat, List.length]; omega
  | x :: xs, h => by
    dsimp only [sumNat]
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx : m ≤ x := h x (List.mem_cons_self _ _)
    have hxs : xs.length * m ≤ sumNat xs :=
      mul_length_le_sumNat m xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumNat_map_mul_left (c : Nat) : ∀ (xs : List Nat),
    sumNat (xs.map (fun x => c * x)) = c * sumNat xs
  | [] => by dsimp only [List.map, sumNat]; rw [Nat.mul_zero]
  | x :: xs => by
    dsimp only [List.map, sumNat]
    rw [sumNat_map_mul_left c xs, Nat.mul_add]

/-- Choice-free Boolean `Nat` inequality helper (zero `Classical.choice`). -/
def natLeBool (a b : Nat) : Bool :=
  if a ≤ b then true else false

theorem natLeBool_eq_false_iff (a b : Nat) : natLeBool a b = false → b < a := by
  dsimp only [natLeBool]
  intro h
  cases Nat.lt_or_ge b a with
  | inl hlt => exact hlt
  | inr hge =>
    rw [if_pos hge] at h
    contradiction

theorem sumNat_filter_partition {α : Type} (p : α → Bool) (f : α → Nat) : ∀ (xs : List α),
    sumNat ((xs.filter p).map f) + sumNat ((xs.filter (fun x => !p x)).map f) =
    sumNat (xs.map f)
  | [] => rfl
  | x :: xs => by
    have ih := sumNat_filter_partition p f xs
    cases hpx : p x with
    | true =>
      dsimp only [List.filter]
      rw [hpx]
      dsimp only [List.map, sumNat]
      omega
    | false =>
      dsimp only [List.filter]
      rw [hpx]
      dsimp only [List.map, sumNat]
      omega

/-! ## 1. Finite-Index Deletion Monotonicity & Free-Boundary Support Lock (`q(x) < r + 4`) -/

/-- Exact polynomial identity `(k^2 + 3k + 1)(k + 1) = k(k + 2)^2 + 1` (Paper 10, Lem. 2.6). -/
theorem finite_index_poly_identity (k : Nat) :
    (k * k + 3 * k + 1) * (k + 1) = k * ((k + 2) * (k + 2)) + 1 := by
  have hL : (k * k + 3 * k + 1) * (k + 1) =
            k * k * k + 4 * (k * k) + 4 * k + 1 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.one_mul,
        Nat.mul_assoc 3 k k]
    omega
  have hR : k * ((k + 2) * (k + 2)) + 1 =
            k * k * k + 4 * (k * k) + 4 * k + 1 := by
    have hsq : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [hsq, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc k 4 k, Nat.mul_comm k 4,
        Nat.mul_assoc 4 k k, ← Nat.mul_assoc k k k]
    omega
  rw [hL, hR]

/-- Exact cleared-integer strict Bernoulli inequality in `Nat`:
    for all `b ≥ 1` and `n ≥ 2`, `b^n + n * b^(n - 1) < (b + 1)^n`. -/
theorem nat_bernoulli_strict (b : Nat) (hb : 1 ≤ b) :
    ∀ n : Nat, 2 ≤ n → b ^ n + n * b ^ (n - 1) < (b + 1) ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    rw [Nat.pow_two, Nat.pow_two, show (2 - 1 : Nat) = 1 from rfl, Nat.pow_one]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  | n + 3, _ => by
    have ih := nat_bernoulli_strict b hb (n + 2) (by omega)
    rw [show n + 2 - 1 = n + 1 from rfl] at ih
    rw [show n + 3 - 1 = n + 2 from rfl]
    rw [Nat.pow_succ (b + 1) (n + 2)]
    have hmul : (b ^ (n + 2) + (n + 2) * b ^ (n + 1)) * (b + 1) < (b + 1) ^ (n + 2) * (b + 1) :=
      Nat.mul_lt_mul_of_pos_right ih (by omega)
    have hexp : (b ^ (n + 2) + (n + 2) * b ^ (n + 1)) * (b + 1) =
                b ^ (n + 3) + (n + 3) * b ^ (n + 2) + (n + 2) * b ^ (n + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.pow_succ b (n + 2),
          Nat.mul_assoc (n + 2) (b ^ (n + 1)) b, ← Nat.pow_succ b (n + 1)]
      have hstep : (n + 3) * b ^ (n + 2) = (n + 2) * b ^ (n + 2) + b ^ (n + 2) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    omega

/-- Exact strict monotonicity of `f(k) = ((k + 1)/k)^(k + 1)` in cleared `Nat` form:
    for ALL `k ≥ 1`, `(k + 2)^(k + 2) * k^(k + 1) < (k + 1)^(k + 1) * (k + 1)^(k + 2)`. -/
theorem finite_index_f_strict_decreasing (k : Nat) (hk : 1 ≤ k) :
    (k + 2) ^ (k + 2) * k ^ (k + 1) < (k + 1) ^ (k + 1) * (k + 1) ^ (k + 2) := by
  let b := k * (k + 2)
  have hb : 1 ≤ b := by
    have h1 : 1 * 1 ≤ k * (k + 2) := Nat.mul_le_mul hk (by omega)
    omega
  have hsq : b + 1 = (k + 1) * (k + 1) := by
    dsimp only [b]
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hbern : b ^ (k + 1) + (k + 1) * b ^ k < (b + 1) ^ (k + 1) := by
    have h0 := nat_bernoulli_strict b hb (k + 1) (by omega)
    rw [show k + 1 - 1 = k from rfl] at h0
    exact h0
  have hfactor : b ^ (k + 1) + (k + 1) * b ^ k = (k * k + 3 * k + 1) * b ^ k := by
    rw [Nat.pow_succ b k, Nat.mul_comm (b ^ k) b, ← Nat.add_mul]
    have hlin : b + (k + 1) = k * k + 3 * k + 1 := by
      dsimp only [b]
      rw [Nat.mul_add]
      omega
    rw [hlin]
  rw [hfactor] at hbern
  have hmul : (k * k + 3 * k + 1) * b ^ k * (k + 1) < (b + 1) ^ (k + 1) * (k + 1) :=
    Nat.mul_lt_mul_of_pos_right hbern (by omega)
  have hL : (k * k + 3 * k + 1) * b ^ k * (k + 1) =
            (k * ((k + 2) * (k + 2)) + 1) * b ^ k := by
    rw [Nat.mul_assoc, Nat.mul_comm (b ^ k) (k + 1), ← Nat.mul_assoc,
        finite_index_poly_identity k]
  have hlower : (k + 2) ^ (k + 2) * k ^ (k + 1) < (k * ((k + 2) * (k + 2)) + 1) * b ^ k := by
    have hbp : 1 ≤ b ^ k := nat_pow_pos b hb k
    have hlhs : (k + 2) ^ (k + 2) * k ^ (k + 1) = k * ((k + 2) * (k + 2)) * b ^ k := by
      rw [Nat.pow_succ (k + 2) (k + 1), Nat.mul_assoc, Nat.mul_comm (k + 2) (k ^ (k + 1)),
          ← Nat.mul_assoc, Nat.mul_comm ((k + 2) ^ (k + 1)) (k ^ (k + 1)),
          ← Nat.mul_pow k (k + 2) (k + 1)]
      change b ^ (k + 1) * (k + 2) = k * ((k + 2) * (k + 2)) * b ^ k
      rw [Nat.pow_succ b k, Nat.mul_assoc (b ^ k) b (k + 2), Nat.mul_comm (b ^ k)]
      dsimp only [b]
      rw [Nat.mul_assoc k (k + 2) (k + 2)]
    rw [hlhs, Nat.add_mul, Nat.one_mul]
    omega
  have hR : (b + 1) ^ (k + 1) * (k + 1) = (k + 1) ^ (k + 1) * (k + 1) ^ (k + 2) := by
    rw [hsq, Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_succ (k + 1) (k + 1)]
  rw [hL, hR] at hmul
  exact Nat.lt_trans hlower hmul

/-- Exact integer cross-multiplied cap `4 * 4^5 > 5^5` (`3125 < 4096`). -/
theorem finite_index_3125_lt_4096 : 5 ^ 5 < 4 * 4 ^ 5 ∧ 3125 < 4096 := by
  decide

/-- For ALL `k ≥ 4`, `1024 * (k + 1)^(k + 1) ≤ 3125 * k^(k + 1)` (i.e., `f(k) ≤ 3125 / 1024`). -/
theorem finite_index_3125_cap : ∀ k : Nat, 4 ≤ k → 1024 * (k + 1) ^ (k + 1) ≤ 3125 * k ^ (k + 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | k + 5, _ => by
    have ih := finite_index_3125_cap (k + 4) (by omega)
    have hdec := finite_index_f_strict_decreasing (k + 4) (by omega)
    have h1 : 1024 * ((k + 6) ^ (k + 6) * (k + 4) ^ (k + 5)) <
              1024 * ((k + 5) ^ (k + 5) * (k + 5) ^ (k + 6)) :=
      Nat.mul_lt_mul_of_pos_left hdec (by omega)
    have h2 : 1024 * ((k + 5) ^ (k + 5) * (k + 5) ^ (k + 6)) ≤
              3125 * (k + 4) ^ (k + 5) * (k + 5) ^ (k + 6) := by
      rw [← Nat.mul_assoc 1024]
      exact Nat.mul_le_mul_right _ ih
    have hcomb : (1024 * (k + 6) ^ (k + 6)) * (k + 4) ^ (k + 5) <
                 (3125 * (k + 5) ^ (k + 6)) * (k + 4) ^ (k + 5) := by
      rw [Nat.mul_assoc 1024, Nat.mul_assoc 3125,
          Nat.mul_comm ((k + 5) ^ (k + 6)) ((k + 4) ^ (k + 5)), ← Nat.mul_assoc 3125]
      exact Nat.lt_of_lt_of_le h1 h2
    have hlt := nat_lt_of_mul_lt_mul_right hcomb
    exact Nat.le_of_lt hlt

/-- **Finite-Index Sublattice Rejection Inequality for ALL Dimensions `r ≥ 1`** (Paper 10, Lem. 2.6):
    For every dimension `r ≥ 1`, sample size `n ≥ r + 4`, and sublattice index `m ≥ 2`,
    both `4096 * n^(r + 4) ≤ 3125 * m^2 * (n - 1)^(r + 4)` and the strict rejection
    `n^(r + 4) < m^2 * (n - 1)^(r + 4)` hold unconditionally. -/
theorem finite_index_rejection_all_dim (r n m : Nat) (hr : 1 ≤ r) (hn : r + 4 ≤ n) (hm : 2 ≤ m) :
    4096 * n ^ (r + 4) ≤ 3125 * (m * m) * (n - 1) ^ (r + 4) ∧
    n ^ (r + 4) < (m * m) * (n - 1) ^ (r + 4) := by
  have hcap := finite_index_3125_cap (r + 3) (by omega)
  have hfrac : n * (r + 3) ≤ (r + 4) * (n - 1) := by
    have hn1 : (n - 1) + 1 = n := by omega
    have hL : n * (r + 3) = (n - 1) * (r + 3) + (r + 3) := by
      rw [← hn1, Nat.add_mul, Nat.one_mul]
    have hR : (r + 4) * (n - 1) = (n - 1) * (r + 3) + (n - 1) := by
      rw [show r + 4 = (r + 3) + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.mul_comm (r + 3) (n - 1)]
    omega
  have hpow : (n * (r + 3)) ^ (r + 4) ≤ ((r + 4) * (n - 1)) ^ (r + 4) :=
    Nat.pow_le_pow_left hfrac (r + 4)
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have h1024 : 1024 * (n ^ (r + 4) * (r + 3) ^ (r + 4)) ≤
               1024 * ((r + 4) ^ (r + 4) * (n - 1) ^ (r + 4)) :=
    Nat.mul_le_mul_left 1024 hpow
  have h3125 : 1024 * ((r + 4) ^ (r + 4) * (n - 1) ^ (r + 4)) ≤
               3125 * (r + 3) ^ (r + 4) * (n - 1) ^ (r + 4) := by
    rw [← Nat.mul_assoc 1024]
    exact Nat.mul_le_mul_right _ hcap
  have hcancel_in : (1024 * n ^ (r + 4)) * (r + 3) ^ (r + 4) ≤
                    (3125 * (n - 1) ^ (r + 4)) * (r + 3) ^ (r + 4) := by
    rw [Nat.mul_assoc 1024, Nat.mul_assoc 3125,
        Nat.mul_comm ((n - 1) ^ (r + 4)) ((r + 3) ^ (r + 4)), ← Nat.mul_assoc 3125]
    exact Nat.le_trans h1024 h3125
  have hpos : 1 ≤ (r + 3) ^ (r + 4) := nat_pow_pos (r + 3) (by omega) (r + 4)
  have hbase : 1024 * n ^ (r + 4) ≤ 3125 * (n - 1) ^ (r + 4) :=
    nat_le_of_mul_le_mul_right hpos hcancel_in
  have hm2 : 4 ≤ m * m := by
    have : 2 * 2 ≤ m * m := Nat.mul_le_mul hm hm
    omega
  have hmain : 4096 * n ^ (r + 4) ≤ 3125 * (m * m) * (n - 1) ^ (r + 4) := by
    have h4 : 4 * (1024 * n ^ (r + 4)) ≤ (m * m) * (3125 * (n - 1) ^ (r + 4)) :=
      Nat.mul_le_mul hm2 hbase
    rw [← Nat.mul_assoc 4 1024, ← Nat.mul_assoc (m * m) 3125,
        Nat.mul_comm (m * m) 3125] at h4
    exact h4
  have hstrict : n ^ (r + 4) < (m * m) * (n - 1) ^ (r + 4) := by
    have hpos_rhs : 1 ≤ (m * m) * (n - 1) ^ (r + 4) := by
      have hnm : 1 ≤ (n - 1) ^ (r + 4) := nat_pow_pos (n - 1) (by omega) (r + 4)
      have := Nat.mul_le_mul (by omega : 1 ≤ m * m) hnm
      omega
    omega
  exact ⟨hmain, hstrict⟩

/-- Strict rational Bernoulli inequality `(1 - 1/N)^m > 1 - m/N` in cleared `Nat` form:
    for all `m ≥ 2` and `N ≥ m`, `(N - m) * N^(m - 1) < (N - 1)^m`. -/
theorem nat_one_minus_inv_bernoulli : ∀ (m N : Nat), 2 ≤ m → m ≤ N →
    (N - m) * N ^ (m - 1) < (N - 1) ^ m
  | 0, _, h, _ => by omega
  | 1, _, h, _ => by omega
  | 2, N, _, hN => by
    rw [show 2 - 1 = 1 from rfl, Nat.pow_one, Nat.pow_two]
    have h1 : (N - 1) * (N - 1) = (N - 2) * N + 1 := by
      have hN2 : N = (N - 2) + 2 := by omega
      have hN1 : N - 1 = (N - 2) + 1 := by omega
      rw [hN1, hN2, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    omega
  | m + 3, N, _, hN => by
    have ih := nat_one_minus_inv_bernoulli (m + 2) N (by omega) (by omega)
    rw [show m + 2 - 1 = m + 1 from rfl] at ih
    rw [show m + 3 - 1 = m + 2 from rfl, Nat.pow_succ (N - 1) (m + 2)]
    have hmul : (N - (m + 2)) * N ^ (m + 1) * (N - 1) < (N - 1) ^ (m + 2) * (N - 1) :=
      Nat.mul_lt_mul_of_pos_right ih (by omega)
    have hlow : (N - (m + 3)) * N ^ (m + 2) ≤ (N - (m + 2)) * N ^ (m + 1) * (N - 1) := by
      rw [Nat.pow_succ N (m + 1), Nat.mul_assoc (N - (m + 2)) (N ^ (m + 1)) (N - 1),
          Nat.mul_comm (N ^ (m + 1)) (N - 1), ← Nat.mul_assoc (N - (m + 2)),
          ← Nat.mul_assoc (N - (m + 3)), Nat.mul_comm (N - (m + 3)) (N ^ (m + 1)),
          Nat.mul_assoc (N ^ (m + 1)), Nat.mul_comm (N ^ (m + 1))]
      have hcoef : (N - (m + 3)) * N ≤ (N - (m + 2)) * (N - 1) := by
        have hN3 : N = (N - (m + 3)) + (m + 3) := by omega
        have hN2 : N - (m + 2) = (N - (m + 3)) + 1 := by omega
        have hN1 : N - 1 = (N - (m + 3)) + (m + 2) := by omega
        rw [hN2, hN1]
        conv => lhs; rw [hN3]
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul]
        omega
      exact Nat.mul_le_mul_right (N ^ (m + 1)) hcoef
    exact Nat.lt_of_le_of_lt hlow hmul

/-- **Free-Boundary Support Lock `q(x) < r + 4`** (Paper 10, Thm. 2.7(ii)):
    Given optimality `N^(r+4) * ((N - 1)*qd - qn) ≥ (N - 1)^(r+4) * (N - 1) * qd`
    with `r ≥ 1`, `N ≥ r + 4`, `qd > 0`, and `qn ≤ (N - 1) * qd`, strictly `qn < (r + 4) * qd`. -/
theorem hn_support_lock_from_optimality (r N qn qd : Nat)
    (hr : 1 ≤ r) (hN : r + 4 ≤ N) (hqd : 1 ≤ qd) (hqn_le : qn ≤ (N - 1) * qd)
    (hopt : (N - 1) ^ (r + 4) * ((N - 1) * qd) ≤ N ^ (r + 4) * ((N - 1) * qd - qn)) :
    qn < (r + 4) * qd := by
  have hbern := nat_one_minus_inv_bernoulli (r + 4) N (by omega) hN
  have hmul : (N - (r + 4)) * N ^ (r + 3) * ((N - 1) * qd) <
              (N - 1) ^ (r + 4) * ((N - 1) * qd) :=
    Nat.mul_lt_mul_of_pos_right hbern (by
      have := Nat.mul_le_mul (by omega : 1 ≤ N - 1) hqd
      omega)
  have htrans := Nat.lt_of_lt_of_le hmul hopt
  have hpowN : N ^ (r + 4) = N ^ (r + 3) * N := Nat.pow_succ N (r + 3)
  rw [hpowN, Nat.mul_assoc (N - (r + 4)) (N ^ (r + 3)),
      Nat.mul_comm (N - (r + 4)) (N ^ (r + 3) * ((N - 1) * qd)),
      Nat.mul_assoc (N ^ (r + 3)) ((N - 1) * qd) (N - (r + 4)),
      Nat.mul_assoc (N ^ (r + 3)) N ((N - 1) * qd - qn)] at htrans
  have hcancel : ((N - 1) * qd) * (N - (r + 4)) < N * ((N - 1) * qd - qn) := by
    cases Nat.lt_or_ge (((N - 1) * qd) * (N - (r + 4))) (N * ((N - 1) * qd - qn)) with
    | inl hlt => exact hlt
    | inr hge =>
      have := Nat.mul_le_mul_left (N ^ (r + 3)) hge
      omega
  have hNsub : N * ((N - 1) * qd - qn) = N * ((N - 1) * qd) - N * qn := Nat.mul_sub N _ _
  have hLsub : ((N - 1) * qd) * (N - (r + 4)) = ((N - 1) * qd) * N - ((N - 1) * qd) * (r + 4) :=
    Nat.mul_sub _ N (r + 4)
  rw [hNsub, hLsub, Nat.mul_comm ((N - 1) * qd) N] at hcancel
  have hqnN : N * qn < ((N - 1) * qd) * (r + 4) := by
    have hle1 : N * qn ≤ N * ((N - 1) * qd) := Nat.mul_le_mul_left N hqn_le
    have hle2 : ((N - 1) * qd) * (r + 4) ≤ N * ((N - 1) * qd) := by
      rw [Nat.mul_comm N ((N - 1) * qd)]
      exact Nat.mul_le_mul_left ((N - 1) * qd) hN
    omega
  have hdrop : ((N - 1) * qd) * (r + 4) < N * ((r + 4) * qd) := by
    rw [Nat.mul_assoc (N - 1) qd (r + 4), Nat.mul_comm qd (r + 4)]
    have hpos_rq : 1 ≤ (r + 4) * qd := by
      have := Nat.mul_le_mul (by omega : 1 ≤ r + 4) hqd
      omega
    exact Nat.mul_lt_mul_of_pos_right (by omega : N - 1 < N) hpos_rq
  have hstrictN : N * qn < N * ((r + 4) * qd) := Nat.lt_trans hqnN hdrop
  cases Nat.lt_or_ge qn ((r + 4) * qd) with
  | inl hlt => exact hlt
  | inr hge =>
    have := Nat.mul_le_mul_left N hge
    omega

/-! ## 2. Sharpened `(14^r, 35^r)` Packing, Snapping Constants, & Zero-Separation `4^{-d}` Snapping -/

/-- Exact rational Young / weighted Cauchy–Schwarz `(a + b)^2 ≤ (3/2) a^2 + 3 b^2`
    in cleared `Int` form (`2 (a + b)^2 ≤ 3 a^2 + 6 b^2`). -/
theorem weighted_cs_two_three (a b : Int) :
    2 * ((a + b) * (a + b)) ≤ 3 * (a * a) + 6 * (b * b) := by
  have hsq : 0 ≤ (a - 2 * b) * (a - 2 * b) := int_sq_nonneg (a - 2 * b)
  have h1 : (a - 2 * b) * (a - 2 * b) = a * a - 4 * (a * b) + 4 * (b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_assoc 2 b a, Int.mul_comm b a,
        ← Int.mul_assoc a 2 b, Int.mul_comm a 2, Int.mul_assoc 2 a b,
        Int.mul_assoc 2 b (2 * b), int_mul_left_comm b 2 b, ← Int.mul_assoc 2 2 (b * b)]
    omega
  have h2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  rw [h1] at hsq
  rw [h2, Int.mul_add, Int.mul_add]
  omega

/-- Exact weighted Cauchy–Schwarz at `t = 4`: `(a + b)^2 ≤ 5 a^2 + (5/4) b^2`
    in cleared `Int` form (`4 (a + b)^2 ≤ 20 a^2 + 5 b^2`, Paper 10 Thm. 2.2 Step 2). -/
theorem weighted_cs_t4 (a b : Int) :
    4 * ((a + b) * (a + b)) ≤ 20 * (a * a) + 5 * (b * b) := by
  have hsq : 0 ≤ (4 * a - b) * (4 * a - b) := int_sq_nonneg (4 * a - b)
  have h1 : (4 * a - b) * (4 * a - b) = 16 * (a * a) - 8 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_assoc 4 a (4 * a), int_mul_left_comm a 4 a, ← Int.mul_assoc 4 4 (a * a),
        Int.mul_assoc 4 a b, ← Int.mul_assoc b 4 a, Int.mul_comm b 4,
        Int.mul_assoc 4 b a, Int.mul_comm b a]
    omega
  have h2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  rw [h1] at hsq
  rw [h2, Int.mul_add, Int.mul_add]
  omega

/-- Exact integer certificates for sharpened `(14^r, 35^r)` ellipsoid packing (Paper 10, Thm. 2.2). -/
theorem packing_14_35_core_constants :
    192 < 14 ^ 2 ∧
    32 * 6 < 14 * 14 ∧
    1200 < 35 ^ 2 ∧
    200 * 6 < 35 * 35 ∧
    7 ^ 2 < 4 * 16 ∧
    35 ^ 2 < 16 * 256 ∧
    128 * 816 ^ 2 < 9232 ^ 2 := by
  decide

/-- Cleared-integer exponential bound `(7/2)^r * M < 2 * M^2` whenever `4^r < 2 * M`
    (Paper 10, Thm. 2.2): `7^r * M < 2 * 2^r * M^2`. -/
theorem packing_7_half_pow_bound (r M : Nat) (hM : 4 ^ r < 2 * M) :
    7 ^ r * M < 2 * 2 ^ r * (M * M) := by
  have h78 : 7 ^ r ≤ 8 ^ r := Nat.pow_le_pow_left (by omega) r
  have h8 : 8 ^ r = 2 ^ r * 4 ^ r := (Nat.mul_pow 2 4 r).symm
  have hMpos : 1 ≤ M := by
    have h4 : 1 ≤ 4 ^ r := nat_pow_pos 4 (by omega) r
    omega
  have h1 : 7 ^ r * M ≤ 2 ^ r * 4 ^ r * M := by
    rw [← h8]
    exact Nat.mul_le_mul_right M h78
  have h2 : 2 ^ r * 4 ^ r * M < 2 ^ r * (2 * M) * M := by
    have h2pos : 1 ≤ 2 ^ r := nat_pow_pos 2 (by omega) r
    have hlt := Nat.mul_lt_mul_of_pos_left hM (by omega : 0 < 2 ^ r)
    exact Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < M)
  have h3 : 2 ^ r * (2 * M) * M = 2 * 2 ^ r * (M * M) := by
    rw [Nat.mul_assoc (2 ^ r) 2 M, Nat.mul_comm (2 ^ r) 2,
        ← Nat.mul_assoc 2 (2 ^ r) M, Nat.mul_assoc (2 * 2 ^ r) M M]
  rw [h3] at h2
  exact Nat.lt_of_le_of_lt h1 h2

/-- Cleared-integer exponential bound `8 * (35/4)^r * M < 32 * M^3` whenever `4^r < 2 * M`
    (Paper 10, Thm. 2.2): `8 * 35^r * M < 32 * 4^r * M^3`. -/
theorem packing_35_quarter_pow_bound (r M : Nat) (hM : 4 ^ r < 2 * M) :
    8 * 35 ^ r * M < 32 * 4 ^ r * (M * M * M) := by
  have h3564 : 35 ^ r ≤ 64 ^ r := Nat.pow_le_pow_left (by omega) r
  have h64 : 64 ^ r = 4 ^ r * (4 ^ r * 4 ^ r) := by
    rw [← Nat.mul_pow 4 4 r, ← Nat.mul_pow 4 16 r]
  have hMpos : 1 ≤ M := by
    have h4 : 1 ≤ 4 ^ r := nat_pow_pos 4 (by omega) r
    omega
  have h4sq : 4 ^ r * 4 ^ r < 4 * (M * M) := by
    have hsq := Nat.mul_lt_mul_of_lt_of_lt hM hM
    have hrhs : (2 * M) * (2 * M) = 4 * (M * M) := by
      rw [Nat.mul_assoc 2 M (2 * M), Nat.mul_left_comm M 2 M, ← Nat.mul_assoc 2 2 (M * M)]
    rw [hrhs] at hsq
    exact hsq
  have h1 : 8 * 35 ^ r * M ≤ 8 * (4 ^ r * (4 ^ r * 4 ^ r)) * M := by
    rw [← h64]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_left 8 h3564)
  have h2 : 8 * (4 ^ r * (4 ^ r * 4 ^ r)) * M < 8 * (4 ^ r * (4 * (M * M))) * M := by
    have h4p : 0 < 4 ^ r := by have := nat_pow_pos 4 (by omega) r; omega
    have hinner := Nat.mul_lt_mul_of_pos_left h4sq h4p
    have h8lt := Nat.mul_lt_mul_of_pos_left hinner (by omega : 0 < 8)
    exact Nat.mul_lt_mul_of_pos_right h8lt (by omega : 0 < M)
  have h3 : 8 * (4 ^ r * (4 * (M * M))) * M = 32 * 4 ^ r * (M * M * M) := by
    rw [Nat.mul_left_comm (4 ^ r) 4 (M * M), ← Nat.mul_assoc 8 4,
        ← Nat.mul_assoc (8 * 4) (4 ^ r) (M * M), Nat.mul_assoc (32 * 4 ^ r) (M * M) M]
  rw [h3] at h2
  exact Nat.lt_of_le_of_lt h1 h2

/-- Synchronized pure-`(ℤ, ℚ)` cluster rectification constants (Paper 10, Thm. 3.3 & Thm. 3.5). -/
theorem snapping_synced_constants :
    48 * 53 = 2544 ∧
    108 * 53 = 5724 ∧
    48 * 128 = 6144 ∧
    108 * 128 = 13824 ∧
    4489 * 144 < 4444 * 169 := by
  decide

/-- Exact integer certificates backing all five exponential bucket bounds
    `48^d` (`q_sub = 3`), `108^d` (`q_sub = 8`), `53^d` (double-counting `2C`),
    `128^d` (`3C - 2C`), and `27^d` (zero-separation cover) (Paper 10, Thms. 3.3 & 3.5). -/
theorem snapping_bucket_certificates :
    16 * 9 ^ 9 < 48 * 8 ^ 9 ∧
    38 * 20 ^ 20 < 108 * 19 ^ 20 ∧
    18 * 10 ^ 10 < 53 * 9 ^ 10 ∧
    46 * 24 ^ 24 < 128 * 23 ^ 24 ∧
    8 * 5 ^ 5 < 27 * 4 ^ 5 := by
  decide

/-- **Exact 4-Bucket Range Lemma (`u(x) ∈ {-2, -1, 0, 1}`)** (Paper 10, Thm. 3.5):
    For any positive scale `m > 0` and rounding residual `diff` with `-m ≤ 2 * diff ≤ m`
    (i.e. `diff ∈ [-m/2, m/2]`), the `q_sub = 3` sub-cube index `u := (3 * diff) / m`
    takes only the 4 integer values `{-2, -1, 0, 1}` and leaves `r := (3 * diff) % m ∈ [0, m)`. -/
theorem zerosep_subcube_bucket_range (m diff : Int) (hm : 0 < m)
    (hlo : -m ≤ 2 * diff) (hhi : 2 * diff ≤ m) :
    let u := (3 * diff) / m
    let r := (3 * diff) % m
    m * u + r = 3 * diff ∧ -2 ≤ u ∧ u ≤ 1 ∧ 0 ≤ r ∧ r < m := by
  dsimp only
  have hdiv : m * ((3 * diff) / m) + (3 * diff) % m = 3 * diff := Int.mul_ediv_add_emod (3 * diff) m
  have hr0 : 0 ≤ (3 * diff) % m := Int.emod_nonneg (3 * diff) (by omega)
  have hrm : (3 * diff) % m < m := Int.emod_lt_of_pos (3 * diff) hm
  have hulo : -2 ≤ (3 * diff) / m := by
    cases Int.le_total (-2) ((3 * diff) / m) with
    | inl h => exact h
    | inr hle =>
      have hu3 : (3 * diff) / m ≤ -3 := by omega
      have hmu : m * ((3 * diff) / m) ≤ m * (-3) :=
        Int.mul_le_mul_of_nonneg_left hu3 (by omega)
      rw [Int.mul_neg] at hmu
      have h3m : m * 3 = 3 * m := Int.mul_comm m 3
      omega
  have huhi : (3 * diff) / m ≤ 1 := by
    cases Int.le_total ((3 * diff) / m) 1 with
    | inl h => exact h
    | inr hge =>
      have hu2 : 2 ≤ (3 * diff) / m := by omega
      have hmu : m * 2 ≤ m * ((3 * diff) / m) :=
        Int.mul_le_mul_of_nonneg_left hu2 (by omega)
      have h2m : m * 2 = 2 * m := Int.mul_comm m 2
      omega
  exact ⟨hdiv, hulo, huhi, hr0, hrm⟩

/-- **1D Sub-Cube Bucket Freiman-2 Zero-Violation Lemma** (Paper 10, Thms. 3.3 & 3.5):
    If `q ≥ 2`, `m > 0`, and `q*m*z_i + m*u + r_i` (`0 ≤ r_i < m`) satisfy
    `x1 + x2 = x3 + x4`, then `z1 + z2 = z3 + z4` identically. -/
theorem freiman2_zero_violation_subcube_1d (q m u z1 z2 z3 z4 r1 r2 r3 r4 : Int)
    (hq : 2 ≤ q) (hm : 0 < m)
    (hr1 : 0 ≤ r1 ∧ r1 < m) (hr2 : 0 ≤ r2 ∧ r2 < m)
    (hr3 : 0 ≤ r3 ∧ r3 < m) (hr4 : 0 ≤ r4 ∧ r4 < m)
    (hsum : (q * m * z1 + m * u + r1) + (q * m * z2 + m * u + r2) =
            (q * m * z3 + m * u + r3) + (q * m * z4 + m * u + r4)) :
    z1 + z2 = z3 + z4 := by
  have hdiff : q * m * (z1 + z2 - z3 - z4) = r3 + r4 - r1 - r2 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
    omega
  have hqm : 2 * m ≤ q * m := Int.mul_le_mul_of_nonneg_right hq (by omega)
  have hdz0 : z1 + z2 - z3 - z4 = 0 := by
    cases Int.le_total 1 (z1 + z2 - z3 - z4) with
    | inl hpos =>
      have hge : q * m * 1 ≤ q * m * (z1 + z2 - z3 - z4) :=
        Int.mul_le_mul_of_nonneg_left hpos (by omega)
      rw [Int.mul_one] at hge
      omega
    | inr hle =>
      cases Int.le_total (z1 + z2 - z3 - z4) (-1) with
      | inl hneg =>
        have hle' : q * m * (z1 + z2 - z3 - z4) ≤ q * m * (-1) :=
          Int.mul_le_mul_of_nonneg_left hneg (by omega)
        rw [Int.mul_neg, Int.mul_one] at hle'
        omega
      | inr hge0 => omega
  omega

/-- **1D Centered `[-m, m)` inside `4m`-Grid Freiman-2 Zero-Violation Lemma**:
    If residuals satisfy `-m ≤ r_i < m` (`m > 0`) on a `4m`-grid, then
    `(4m z1 + r1) + (4m z2 + r2) = (4m z3 + r3) + (4m z4 + r4)` implies `z1 + z2 = z3 + z4`. -/
theorem freiman2_zero_violation_centered_4m_1d (m z1 z2 z3 z4 r1 r2 r3 r4 : Int)
    (hm : 0 < m)
    (hr1 : -m ≤ r1 ∧ r1 < m) (hr2 : -m ≤ r2 ∧ r2 < m)
    (hr3 : -m ≤ r3 ∧ r3 < m) (hr4 : -m ≤ r4 ∧ r4 < m)
    (hsum : (4 * m * z1 + r1) + (4 * m * z2 + r2) =
            (4 * m * z3 + r3) + (4 * m * z4 + r4)) :
    z1 + z2 = z3 + z4 := by
  have hdiff : 4 * m * (z1 + z2 - z3 - z4) = r3 + r4 - r1 - r2 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
    omega
  have hdz0 : z1 + z2 - z3 - z4 = 0 := by
    cases Int.le_total 1 (z1 + z2 - z3 - z4) with
    | inl hpos =>
      have hge : 4 * m * 1 ≤ 4 * m * (z1 + z2 - z3 - z4) :=
        Int.mul_le_mul_of_nonneg_left hpos (by omega)
      rw [Int.mul_one] at hge
      omega
    | inr hle =>
      cases Int.le_total (z1 + z2 - z3 - z4) (-1) with
      | inl hneg =>
        have hle' : 4 * m * (z1 + z2 - z3 - z4) ≤ 4 * m * (-1) :=
          Int.mul_le_mul_of_nonneg_left hneg (by omega)
        rw [Int.mul_neg, Int.mul_one] at hle'
        omega
      | inr hge0 => omega
  omega

/-- **`d`-Dimensional Sub-Cube Bucket Freiman-2 Zero-Violation Theorem**:
    Applies componentwise on `Fin d → Int` for arbitrary dimension `d : Nat`. -/
theorem freiman2_zero_violation_subcube_vec {d : Nat} (q m : Int) (u z1 z2 z3 z4 r1 r2 r3 r4 : Fin d → Int)
    (hq : 2 ≤ q) (hm : 0 < m)
    (hr1 : ∀ i, 0 ≤ r1 i ∧ r1 i < m) (hr2 : ∀ i, 0 ≤ r2 i ∧ r2 i < m)
    (hr3 : ∀ i, 0 ≤ r3 i ∧ r3 i < m) (hr4 : ∀ i, 0 ≤ r4 i ∧ r4 i < m)
    (hsum : ∀ i, (q * m * z1 i + m * u i + r1 i) + (q * m * z2 i + m * u i + r2 i) =
                 (q * m * z3 i + m * u i + r3 i) + (q * m * z4 i + m * u i + r4 i)) :
    ∀ i, z1 i + z2 i = z3 i + z4 i := fun i =>
  freiman2_zero_violation_subcube_1d q m (u i) (z1 i) (z2 i) (z3 i) (z4 i)
    (r1 i) (r2 i) (r3 i) (r4 i) hq hm (hr1 i) (hr2 i) (hr3 i) (hr4 i) (hsum i)

/-- **`d`-Dimensional Centered `[-m, m)` inside `4m`-Grid Freiman-2 Zero-Violation Theorem**. -/
theorem freiman2_zero_violation_centered_4m_vec {d : Nat} (m : Int) (z1 z2 z3 z4 r1 r2 r3 r4 : Fin d → Int)
    (hm : 0 < m)
    (hr1 : ∀ i, -m ≤ r1 i ∧ r1 i < m) (hr2 : ∀ i, -m ≤ r2 i ∧ r2 i < m)
    (hr3 : ∀ i, -m ≤ r3 i ∧ r3 i < m) (hr4 : ∀ i, -m ≤ r4 i ∧ r4 i < m)
    (hsum : ∀ i, (4 * m * z1 i + r1 i) + (4 * m * z2 i + r2 i) =
                 (4 * m * z3 i + r3 i) + (4 * m * z4 i + r4 i)) :
    ∀ i, z1 i + z2 i = z3 i + z4 i := fun i =>
  freiman2_zero_violation_centered_4m_1d m (z1 i) (z2 i) (z3 i) (z4 i)
    (r1 i) (r2 i) (r3 i) (r4 i) hm (hr1 i) (hr2 i) (hr3 i) (hr4 i) (hsum i)

/-- Choice-free finite bucket-cover sum lower bound: if every `x ∈ S` lands in some bucket `b ∈ B`,
    then `S.length ≤ ∑_{b ∈ B} |{x ∈ S : f x = b}|`. -/
theorem bucket_cover_sum_ge {α β : Type} (eqB : β → β → Bool)
    (heq : ∀ b1 b2, eqB b1 b2 = true ↔ b1 = b2)
    (f : α → β) : ∀ (B : List β) (S : List α),
    (∀ x ∈ S, f x ∈ B) →
    S.length ≤ sumNat (B.map (fun b => (S.filter (fun x => eqB (f x) b)).length))
  | [], [], _ => by dsimp only [List.map, sumNat, List.length]; omega
  | [], x :: _, hcov => by
    have hx := hcov x (List.mem_cons_self _ _)
    cases hx
  | b :: B', S, hcov => by
    dsimp only [List.map, sumNat]
    let S_hit := S.filter (fun x => eqB (f x) b)
    let S_rem := S.filter (fun x => !eqB (f x) b)
    have hpart : S_hit.length + S_rem.length = S.length := by
      have h := sumNat_filter_partition (fun x => eqB (f x) b) (fun _ => 1) S
      have hlen : ∀ (L : List α), sumNat (L.map (fun _ => 1)) = L.length := by
        intro L
        induction L with
        | nil => rfl
        | cons _ tl ih => dsimp only [List.map, sumNat]; rw [List.length_cons, ih]; omega
      rw [hlen, hlen, hlen] at h
      exact h
    have hcov_rem : ∀ x ∈ S_rem, f x ∈ B' := by
      intro x hx
      have hx' := List.mem_filter.mp hx
      have hmem := hcov x hx'.1
      cases hmem with
      | head _ =>
        have htrue := (heq (f x) b).mpr rfl
        have hfls := hx'.2
        rw [htrue] at hfls
        contradiction
      | tail _ hm' => exact hm'
    have ih := bucket_cover_sum_ge eqB heq f B' S_rem hcov_rem
    have hmono : ∀ (L : List β),
        sumNat (L.map (fun b' => (S_rem.filter (fun x => eqB (f x) b')).length)) ≤
        sumNat (L.map (fun b' => (S.filter (fun x => eqB (f x) b')).length)) := by
      intro L
      induction L with
      | nil => exact Nat.le_refl 0
      | cons b' bs ihL =>
        dsimp only [List.map, sumNat]
        have hsub : (S_rem.filter (fun x => eqB (f x) b')).length ≤
                    (S.filter (fun x => eqB (f x) b')).length := by
          have haux : ∀ (T : List α),
              ((T.filter (fun x => !eqB (f x) b)).filter (fun x => eqB (f x) b')).length ≤
              (T.filter (fun x => eqB (f x) b')).length := by
            intro T
            induction T with
            | nil => exact Nat.le_refl 0
            | cons y ys ihT =>
              dsimp only [List.filter]
              cases h1 : eqB (f y) b <;> cases h2 : eqB (f y) b' <;>
                dsimp only [List.filter] <;>
                simp only [h2, List.length_cons] <;>
                omega
          exact haux S
        omega
    have hle := Nat.le_trans ih (hmono B')
    omega

/-- Choice-free finite pigeonhole on a nonempty bucket list `B`:
    there exists `b* ∈ B` whose bucket has size `|B| * |S_{b*}| ≥ sumNat (B.map size)`. -/
theorem list_max_bucket_pigeonhole {β : Type} (sz : β → Nat) : ∀ (B : List β),
    B ≠ [] → ∃ b ∈ B, sumNat (B.map sz) ≤ B.length * sz b
  | [], hne => absurd rfl hne
  | [b], _ => ⟨b, List.mem_cons_self _ _, by dsimp only [List.map, sumNat, List.length]; omega⟩
  | b :: b2 :: bs, _ => by
    have ih := list_max_bucket_pigeonhole sz (b2 :: bs) (by intro h; contradiction)
    rcases ih with ⟨b_best, hmem_best, hbound_best⟩
    cases Nat.lt_or_ge (sz b) (sz b_best) with
    | inl hlt =>
      refine ⟨b_best, List.mem_cons_of_mem _ hmem_best, ?_⟩
      dsimp only [List.map, sumNat]
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    | inr hge =>
      refine ⟨b, List.mem_cons_self _ _, ?_⟩
      dsimp only [List.map, sumNat]
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hmul : (b2 :: bs).length * sz b_best ≤ (b2 :: bs).length * sz b :=
        Nat.mul_le_mul_left _ hge
      omega

/-- **Exact `4^{-d}` Bucket-Pigeonhole Theorem** (Paper 10, Thm. 3.5):
    If `f : α → β` maps `S` into a bucket list `B` of length `1 ≤ B.length ≤ 4^d`,
    there constructively exists a bucket `b* ∈ B` with `4^d * |S_{b*}| ≥ |S|`. -/
theorem zerosep_4pow_d_pigeonhole {α β : Type} (d : Nat) (eqB : β → β → Bool)
    (heq : ∀ b1 b2, eqB b1 b2 = true ↔ b1 = b2)
    (f : α → β) (B : List β) (S : List α)
    (hB_ne : B ≠ []) (hB_le : B.length ≤ 4 ^ d)
    (hcov : ∀ x ∈ S, f x ∈ B) :
    ∃ b ∈ B, S.length ≤ 4 ^ d * (S.filter (fun x => eqB (f x) b)).length := by
  have hsum := bucket_cover_sum_ge eqB heq f B S hcov
  have hpig := list_max_bucket_pigeonhole (fun b => (S.filter (fun x => eqB (f x) b)).length) B hB_ne
  rcases hpig with ⟨b, hb, hbound⟩
  have hstep : B.length * (S.filter (fun x => eqB (f x) b)).length ≤
               4 ^ d * (S.filter (fun x => eqB (f x) b)).length :=
    Nat.mul_le_mul_right _ hB_le
  exact ⟨b, hb, Nat.le_trans hsum (Nat.le_trans hbound hstep)⟩

/-! ## 3. Exact `SL_2(ℤ)` Shear Identity & Gram Determinant Positivity -/

/-- Explicit `2 × 2` integer matrix. -/
structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq

def mat2I : Mat2 := ⟨1, 0, 0, 1⟩
def mat2Zero : Mat2 := ⟨0, 0, 0, 0⟩

def mat2Det (A : Mat2) : Int :=
  A.a11 * A.a22 - A.a12 * A.a21

def mat2Transpose (A : Mat2) : Mat2 :=
  ⟨A.a11, A.a21, A.a12, A.a22⟩

def mat2Mul (A B : Mat2) : Mat2 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21, A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21, A.a21 * B.a12 + A.a22 * B.a22⟩

/-- Unimodular shear `U(g) = [[1, -g], [0, 1]] ∈ SL_2(ℤ)` (Paper 10, Rem. 3.2: `g = G * M`). -/
def shearU (g : Int) : Mat2 := ⟨1, -g, 0, 1⟩

/-- Inverse unimodular shear `U(g)⁻¹ = [[1, g], [0, 1]] ∈ SL_2(ℤ)`. -/
def shearUInv (g : Int) : Mat2 := ⟨1, g, 0, 1⟩

theorem mat2Det_transpose (A : Mat2) : mat2Det (mat2Transpose A) = mat2Det A := by
  dsimp only [mat2Det, mat2Transpose]
  rw [Int.mul_comm A.a21 A.a12]

theorem mat2Det_mul (A B : Mat2) : mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  dsimp only [mat2Det, mat2Mul]
  rw [Int.add_mul, Int.mul_add, Int.mul_add,
      Int.add_mul, Int.mul_add, Int.mul_add,
      Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have t1 : A.a11 * B.a11 * (A.a21 * B.a12) = A.a11 * B.a12 * (A.a21 * B.a11) := by
    rw [int_mul4_swap23 A.a11 B.a11 A.a21 B.a12, int_mul4_swap23 A.a11 B.a12 A.a21 B.a11,
        Int.mul_comm B.a11 B.a12]
  have t2 : A.a12 * B.a21 * (A.a22 * B.a22) = A.a12 * B.a22 * (A.a22 * B.a21) := by
    rw [int_mul4_swap23 A.a12 B.a21 A.a22 B.a22, int_mul4_swap23 A.a12 B.a22 A.a22 B.a21,
        Int.mul_comm B.a21 B.a22]
  have t3 : A.a11 * B.a11 * (A.a22 * B.a22) = A.a11 * A.a22 * (B.a11 * B.a22) :=
    int_mul4_swap23 A.a11 B.a11 A.a22 B.a22
  have t4 : A.a12 * B.a21 * (A.a21 * B.a12) = A.a12 * A.a21 * (B.a12 * B.a21) := by
    rw [int_mul4_swap23 A.a12 B.a21 A.a21 B.a12, Int.mul_comm B.a21 B.a12]
  have t5 : A.a11 * B.a12 * (A.a22 * B.a21) = A.a11 * A.a22 * (B.a12 * B.a21) :=
    int_mul4_swap23 A.a11 B.a12 A.a22 B.a21
  have t6 : A.a12 * B.a22 * (A.a21 * B.a11) = A.a12 * A.a21 * (B.a11 * B.a22) := by
    rw [int_mul4_swap23 A.a12 B.a22 A.a21 B.a11, Int.mul_comm B.a22 B.a11]
  omega

theorem shearU_det (g : Int) : mat2Det (shearU g) = 1 ∧ mat2Det (shearUInv g) = 1 := by
  dsimp only [mat2Det, shearU, shearUInv]
  omega

theorem shearU_mul_inv (g : Int) : mat2Mul (shearU g) (shearUInv g) = mat2I := by
  dsimp only [mat2Mul, shearU, shearUInv, mat2I]
  congr 1 <;> (rw [Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul]; omega)

theorem shearU_inv_mul (g : Int) : mat2Mul (shearUInv g) (shearU g) = mat2I := by
  dsimp only [mat2Mul, shearU, shearUInv, mat2I]
  congr 1 <;> (rw [Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul]; omega)

/-- Exact lattice-bijection invariance of `U(g)` on `ℤ^2`. -/
def mat2Apply (A : Mat2) (v : Int × Int) : Int × Int :=
  (A.a11 * v.1 + A.a12 * v.2, A.a21 * v.1 + A.a22 * v.2)

theorem shearU_lattice_bijection (g : Int) (v : Int × Int) :
    mat2Apply (shearUInv g) (mat2Apply (shearU g) v) = v ∧
    mat2Apply (shearU g) (mat2Apply (shearUInv g) v) = v := by
  rcases v with ⟨x, y⟩
  dsimp only [mat2Apply, shearU, shearUInv]
  constructor <;> (congr 1 <;> (rw [Int.neg_mul]; omega))

/-- Exact Gram determinant congruence invariance under `U(g) ∈ SL_2(ℤ)`. -/
theorem shearU_gram_det_invariant (g : Int) (S : Mat2) :
    mat2Det (mat2Mul (mat2Mul (shearU g) S) (mat2Transpose (shearU g))) = mat2Det S := by
  rw [mat2Det_mul, mat2Det_mul, mat2Det_transpose, (shearU_det g).1, Int.one_mul, Int.mul_one]

/-- Exact elimination of raw-basis `Θ(g^2)` drift covariance via `U(g)` (Paper 10, Rem. 3.2):
    conjugating `Sig_raw = [[g^2 va + 2 g c + vd + ve, g va + c], [g va + c, va]]`
    by `U(g)` yields `[[vd + ve, c], [c, va]]` identically. -/
theorem shearU_annihilates_raw_drift (g va vd ve c : Int) :
    let Sig_raw : Mat2 :=
      ⟨g * g * va + 2 * g * c + vd + ve, g * va + c, g * va + c, va⟩
    mat2Mul (mat2Mul (shearU g) Sig_raw) (mat2Transpose (shearU g)) =
      ⟨vd + ve, c, c, va⟩ := by
  dsimp only [mat2Mul, mat2Transpose, shearU]
  have h1 : 1 * (g * g * va + 2 * g * c + vd + ve) + (-g) * (g * va + c) =
            g * c + vd + ve := by
    rw [Int.one_mul, Int.neg_mul, Int.mul_add, ← Int.mul_assoc g g va, Int.mul_assoc 2 g c]
    omega
  have h2 : 1 * (g * va + c) + (-g) * va = c := by
    rw [Int.one_mul, Int.neg_mul]
    omega
  have h3 : (g * c + vd + ve) * 1 + c * (-g) = vd + ve := by
    rw [Int.mul_one, Int.mul_neg, Int.mul_comm c g]
    omega
  congr 1
  · rw [h1, h2]; exact h3
  · rw [h1, h2, Int.mul_zero, Int.mul_one]; omega
  · rw [Int.zero_mul, Int.one_mul, Int.zero_add, Int.mul_one, Int.mul_neg, Int.mul_comm va g]
    omega
  · rw [Int.zero_mul, Int.one_mul, Int.zero_add, Int.mul_zero, Int.mul_one]; omega

/-- Gram determinant positivity for the sheared covariance `[[vd + ve, c], [c, va]]`
    and its raw pre-image `Sig_raw`. -/
theorem shearU_gram_det_pos (g va vd ve c : Int) (hdet : c * c < (vd + ve) * va) :
    let Sig_raw : Mat2 :=
      ⟨g * g * va + 2 * g * c + vd + ve, g * va + c, g * va + c, va⟩
    0 < mat2Det Sig_raw ∧ mat2Det Sig_raw = (vd + ve) * va - c * c := by
  dsimp only
  have hinv := shearU_gram_det_invariant g
    ⟨g * g * va + 2 * g * c + vd + ve, g * va + c, g * va + c, va⟩
  rw [shearU_annihilates_raw_drift] at hinv
  dsimp only [mat2Det] at hinv
  omega

/-! ## 4. Pure-`ℚ` Discrete Non-Commuting Matrix-Fisher Identity (`Theorem Q7`) -/

/-- General `r × r` matrix over `Int` (representing exact rational matrices after common
    positive integer denominator clearing). -/
abbrev Mat (r : Nat) := Fin r → Fin r → Int

def matZero (r : Nat) : Mat r := fun _ _ => 0
def matI (r : Nat) : Mat r := fun i j => kronecker i.val j.val
def matAdd {r : Nat} (A B : Mat r) : Mat r := fun i j => A i j + B i j
def matSub {r : Nat} (A B : Mat r) : Mat r := fun i j => A i j - B i j
def matScale {r : Nat} (c : Int) (A : Mat r) : Mat r := fun i j => c * A i j
def matTranspose {r : Nat} (A : Mat r) : Mat r := fun i j => A j i
def matMul {r : Nat} (A B : Mat r) : Mat r :=
  fun i j => sumFin r (fun k => A i k * B k j)
def matVec {r : Nat} (A : Mat r) (u : Fin r → Int) : Fin r → Int :=
  fun i => sumFin r (fun j => A i j * u j)
def matTrace {r : Nat} (A : Mat r) : Int :=
  sumFin r (fun i => A i i)
def rank1Mat {r : Nat} (u : Fin r → Int) : Mat r :=
  fun i j => u i * u j

theorem matSub_self {r : Nat} (A : Mat r) : matSub A A = matZero r := by
  funext i j
  dsimp only [matSub, matZero]
  omega

theorem matScale_zero_mat {r : Nat} (c : Int) : matScale c (matZero r) = matZero r := by
  funext i j
  dsimp only [matScale, matZero]
  rw [Int.mul_zero]

theorem matScale_mul_scale {r : Nat} (a b : Int) (A : Mat r) :
    matScale a (matScale b A) = matScale (a * b) A := by
  funext i j
  dsimp only [matScale]
  rw [Int.mul_assoc]

theorem matScale_sub {r : Nat} (c : Int) (A B : Mat r) :
    matScale c (matSub A B) = matSub (matScale c A) (matScale c B) := by
  funext i j
  dsimp only [matScale, matSub]
  rw [Int.mul_sub]

theorem matMul_zero_left {r : Nat} (A : Mat r) : matMul (matZero r) A = matZero r := by
  funext i j
  dsimp only [matMul, matZero]
  rw [sumFin_congr r (g := fun _ => 0) (fun k => Int.zero_mul (A k j))]
  exact sumFin_zero r

theorem matMul_zero_right {r : Nat} (A : Mat r) : matMul A (matZero r) = matZero r := by
  funext i j
  dsimp only [matMul, matZero]
  rw [sumFin_congr r (g := fun _ => 0) (fun k => Int.mul_zero (A i k))]
  exact sumFin_zero r

theorem matMul_assoc {r : Nat} (A B C : Mat r) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp only [matMul]
  have h1 : sumFin r (fun k => sumFin r (fun l => A i l * B l k) * C k j) =
            sumFin r (fun k => sumFin r (fun l => (A i l * B l k) * C k j)) := by
    apply sumFin_congr
    intro k
    exact (sumFin_mul_right r (fun l => A i l * B l k) (C k j)).symm
  have h2 : sumFin r (fun l => A i l * sumFin r (fun k => B l k * C k j)) =
            sumFin r (fun l => sumFin r (fun k => A i l * (B l k * C k j))) := by
    apply sumFin_congr
    intro l
    exact (sumFin_mul_left r (A i l) (fun k => B l k * C k j)).symm
  rw [h1, h2, sumFin_comm]
  apply sumFin_congr
  intro l
  apply sumFin_congr
  intro k
  exact Int.mul_assoc (A i l) (B l k) (C k j)

theorem one_matMul {r : Nat} (A : Mat r) : matMul (matI r) A = A := by
  funext i j
  dsimp only [matMul, matI]
  exact sumFin_kronecker_left r i (fun k => A k j)

theorem matMul_one {r : Nat} (A : Mat r) : matMul A (matI r) = A := by
  funext i j
  dsimp only [matMul, matI]
  exact sumFin_kronecker_right r j (fun k => A i k)

theorem matMul_sub {r : Nat} (A B C : Mat r) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  dsimp only [matMul, matSub]
  rw [sumFin_congr r (g := fun k => A i k * B k j - A i k * C k j)
        (fun k => Int.mul_sub (A i k) (B k j) (C k j))]
  exact sumFin_sub r _ _

theorem matSub_mul {r : Nat} (A B C : Mat r) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  dsimp only [matMul, matSub]
  rw [sumFin_congr r (g := fun k => A i k * C k j - B i k * C k j)
        (fun k => Int.sub_mul (A i k) (B i k) (C k j))]
  exact sumFin_sub r _ _

theorem matMul_scale_left {r : Nat} (c : Int) (A B : Mat r) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  dsimp only [matMul, matScale]
  rw [sumFin_congr r (g := fun k => c * (A i k * B k j)) (fun k => Int.mul_assoc c (A i k) (B k j))]
  exact sumFin_mul_left r c _

theorem matMul_scale_right {r : Nat} (c : Int) (A B : Mat r) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  dsimp only [matMul, matScale]
  rw [sumFin_congr r (g := fun k => c * (A i k * B k j)) (fun k => int_mul_left_comm (A i k) c (B k j))]
  exact sumFin_mul_left r c _

/-- **Denominator-Cleared Pure-`ℚ` Discrete Non-Commuting Matrix-Fisher Identity (`Theorem Q7`)**:
    For ANY dimension `r`, ANY (possibly non-commuting) matrices `J_k, M_k, J_{k+1}, M_{k+1}`,
    and ANY integer scaling factors `c, h_num, h_den` (representing rational inverses
    `J_k M_k = c I`, `M_{k+1} J_{k+1} = c I`, and rational step `h = h_num / h_den`),
    setting `Δ_cl := h_den (M_{k+1} - M_k) - h_num I` yields identically
    `J_k * Δ_cl * J_{k+1} = (h_den * c) * (J_k - J_{k+1}) - h_num * (J_k * J_{k+1})`. -/
theorem discrete_matrix_fisher_identity_scaled {r : Nat}
    (J_k M_k J_next M_next : Mat r) (c h_num h_den : Int)
    (hL : matMul J_k M_k = matScale c (matI r))
    (hR : matMul M_next J_next = matScale c (matI r)) :
    let Delta_cl := matSub (matScale h_den (matSub M_next M_k)) (matScale h_num (matI r))
    matMul (matMul J_k Delta_cl) J_next =
      matSub (matScale (h_den * c) (matSub J_k J_next)) (matScale h_num (matMul J_k J_next)) := by
  dsimp only
  rw [matMul_sub, matSub_mul, matMul_scale_right, matMul_scale_left,
      matMul_scale_right, matMul_scale_left, matMul_one]
  rw [matMul_sub, matSub_mul, matMul_assoc J_k M_next J_next, hR, hL,
      matMul_scale_right, matMul_one, matMul_scale_left, one_matMul,
      ← matScale_sub, matScale_mul_scale]

/-- **Unit-Scale Non-Commuting Matrix-Fisher Identity (`c = 1, h_den = 1`)**:
    If `J_k * M_k = I` and `M_{k+1} * J_{k+1} = I` and `Δ = M_{k+1} - M_k - h * I`, then
    `J_k * Δ * J_{k+1} = J_k - J_{k+1} - h * (J_k * J_{k+1})`. -/
theorem discrete_matrix_fisher_identity {r : Nat}
    (J_k M_k J_next M_next : Mat r) (h : Int)
    (hL : matMul J_k M_k = matI r)
    (hR : matMul M_next J_next = matI r) :
    let Delta := matSub (matSub M_next M_k) (matScale h (matI r))
    matMul (matMul J_k Delta) J_next =
      matSub (matSub J_k J_next) (matScale h (matMul J_k J_next)) := by
  have h1 : ∀ A : Mat r, matScale 1 A = A := by
    intro A; funext i j; dsimp only [matScale]; rw [Int.one_mul]
  have hmain := discrete_matrix_fisher_identity_scaled J_k M_k J_next M_next 1 h 1
    (by rw [h1]; exact hL) (by rw [h1]; exact hR)
  dsimp only at hmain
  rw [h1, show (1 : Int) * 1 = 1 from rfl, h1] at hmain
  exact hmain

/-- **Exact Vanishing on Arbitrary Anisotropic Gaussian Flow `M_{k+1} = M_k + h * I`**:
    When `h_den * (M_{k+1} - M_k) = h_num * I` (e.g., `M_k = Σ_0 + s_k I` for ANY
    anisotropic covariance `Σ_0`), both `Δ_cl = 0` and the discrete Matrix-Fisher deficit
    `(h_den * c) * (J_k - J_{k+1}) - h_num * (J_k * J_{k+1}) = 0` vanish identically! -/
theorem discrete_matrix_fisher_anisotropic_gaussian_zero {r : Nat}
    (J_k M_k J_next M_next : Mat r) (c h_num h_den : Int)
    (hL : matMul J_k M_k = matScale c (matI r))
    (hR : matMul M_next J_next = matScale c (matI r))
    (hflow : matScale h_den (matSub M_next M_k) = matScale h_num (matI r)) :
    matSub (matScale h_den (matSub M_next M_k)) (matScale h_num (matI r)) = matZero r ∧
    matSub (matScale (h_den * c) (matSub J_k J_next)) (matScale h_num (matMul J_k J_next)) =
      matZero r := by
  have hDelta : matSub (matScale h_den (matSub M_next M_k)) (matScale h_num (matI r)) = matZero r := by
    rw [hflow, matSub_self]
  have hid := discrete_matrix_fisher_identity_scaled J_k M_k J_next M_next c h_num h_den hL hR
  dsimp only at hid
  rw [hDelta, matMul_zero_right, matMul_zero_left] at hid
  exact ⟨hDelta, hid.symm⟩

/-- **Exact Pure-`ℚ` Rank-1 Trace Quadratic Form (`Theorem Q7(ii)`)**:
    `Tr(J * (d * u u^T) * J^T) = d * ∑_i (J u)_i^2`. -/
theorem rank1_trace_quadratic_form {r : Nat} (J : Mat r) (d : Int) (u : Fin r → Int) :
    matTrace (matMul (matMul J (matScale d (rank1Mat u))) (matTranspose J)) =
    d * sumFin r (fun i => matVec J u i * matVec J u i) := by
  dsimp only [matTrace, matMul, matScale, rank1Mat, matTranspose, matVec]
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  have hinner : ∀ k : Fin r,
      sumFin r (fun l => J i l * (d * (u l * u k))) =
      d * (sumFin r (fun l => J i l * u l) * u k) := by
    intro k
    have hstep : sumFin r (fun l => J i l * (d * (u l * u k))) =
                 sumFin r (fun l => d * ((J i l * u l) * u k)) := by
      apply sumFin_congr
      intro l
      rw [int_mul_left_comm (J i l) d (u l * u k), ← Int.mul_assoc (J i l) (u l) (u k)]
    rw [hstep, sumFin_mul_left, sumFin_mul_right]
  have houter : sumFin r (fun k => sumFin r (fun l => J i l * (d * (u l * u k))) * J i k) =
                sumFin r (fun k => d * (sumFin r (fun l => J i l * u l) * (J i k * u k))) := by
    apply sumFin_congr
    intro k
    rw [hinner k, Int.mul_assoc d, Int.mul_assoc (sumFin r (fun l => J i l * u l)),
        Int.mul_comm (u k) (J i k)]
  rw [houter, sumFin_mul_left, sumFin_mul_left]

/-- Exact non-negativity of a single `LDL^T` rank-1 trace term whenever `d ≥ 0`. -/
theorem rank1_trace_nonneg {r : Nat} (J : Mat r) (d : Int) (u : Fin r → Int) (hd : 0 ≤ d) :
    0 ≤ matTrace (matMul (matMul J (matScale d (rank1Mat u))) (matTranspose J)) := by
  rw [rank1_trace_quadratic_form]
  exact Int.mul_nonneg hd (sumFin_nonneg r _ (fun i => int_sq_nonneg _))

/-- Sum of `LDL^T` rank-1 trace contributions for a finite list of `(d_m, u_m)` terms. -/
def ldltTraceSum {r : Nat} (J : Mat r) : List (Int × (Fin r → Int)) → Int
  | [] => 0
  | (d, u) :: rest =>
    matTrace (matMul (matMul J (matScale d (rank1Mat u))) (matTranspose J)) + ldltTraceSum J rest

/-- Exact pure-`ℚ` non-negativity of `Tr(J Δ J^T)` for any `Δ = ∑_m d_m u_m u_m^T` with `d_m ≥ 0`. -/
theorem ldlt_sum_trace_nonneg {r : Nat} (J : Mat r) :
    ∀ (terms : List (Int × (Fin r → Int))),
    (∀ p ∈ terms, 0 ≤ p.1) → 0 ≤ ldltTraceSum J terms
  | [], _ => by dsimp only [ldltTraceSum]; omega
  | (d, u) :: rest, h => by
    dsimp only [ldltTraceSum]
    have h1 := rank1_trace_nonneg J d u (h (d, u) (List.mem_cons_self _ _))
    have h2 := ldlt_sum_trace_nonneg J rest (fun p hp => h p (List.mem_cons_of_mem _ hp))
    omega

/-- Explicit concrete non-commuting `3 × 3` unimodular SPD witness for `Theorem Q7`:
    `M0 * M1 ≠ M1 * M0`, `J0 * M0 = I_3`, `M1 * J1 = I_3`, and exact zero residual. -/
def mat3FromFn (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | _, 0 => a20 | _, 1 => a21 | _, _ => a22

def witM0 : Mat 3 := mat3FromFn 1 1 0  1 2 1  0 1 2
def witJ0 : Mat 3 := mat3FromFn 3 (-2) 1  (-2) 2 (-1)  1 (-1) 1
def witM1 : Mat 3 := mat3FromFn 1 0 1  0 1 2  1 2 6
def witJ1 : Mat 3 := mat3FromFn 2 2 (-1)  2 5 (-2)  (-1) (-2) 1

theorem noncommuting_3x3_matrix_fisher_witness :
    (∀ i j : Fin 3, matMul witJ0 witM0 i j = matI 3 i j) ∧
    (∀ i j : Fin 3, matMul witM1 witJ1 i j = matI 3 i j) ∧
    matMul witM0 witM1 ⟨0, by omega⟩ ⟨2, by omega⟩ ≠
      matMul witM1 witM0 ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
    (∀ i j : Fin 3,
      let Delta := matSub (matSub witM1 witM0) (matScale 1 (matI 3))
      matMul (matMul witJ0 Delta) witJ1 i j =
        matSub (matSub witJ0 witJ1) (matScale 1 (matMul witJ0 witJ1)) i j) := by
  have hL : matMul witJ0 witM0 = matI 3 := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => decide
  have hR : matMul witM1 witJ1 = matI 3 := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => decide
  have hnc : matMul witM0 witM1 ⟨0, by omega⟩ ⟨2, by omega⟩ ≠
             matMul witM1 witM0 ⟨0, by omega⟩ ⟨2, by omega⟩ := by decide
  have hid := discrete_matrix_fisher_identity witJ0 witM0 witJ1 witM1 1 hL hR
  exact ⟨fun i j => congrFun (congrFun hL i) j,
         fun i j => congrFun (congrFun hR i) j,
         hnc,
         fun i j => congrFun (congrFun hid i) j⟩

/-! ## 5. Homomorphism Fiber-Doubling (`Lemma FIB-DOUB`), Block-Triangular & Schur Determinants, and CRT -/

/-- **Lemma FIB-DOUB Part 1 (Max Fiber Bound `F_max * |Y| ≤ |S + S|`)** (Paper 10, Lem. 3.1(ii)):
    If each image element `y ∈ Y` contributes a fiber of `S + S` of size `≥ F_max`,
    and their fiber counts sum to at most `nSS`, then `|Y| * F_max ≤ nSS`. -/
theorem fib_doub_max_fiber_bound {β : Type} (Y : List β) (fibSS : β → Nat) (F_max nSS : Nat)
    (hge : ∀ y ∈ Y, F_max ≤ fibSS y)
    (hsum : sumNat (Y.map fibSS) ≤ nSS) :
    Y.length * F_max ≤ nSS := by
  have hlow : (Y.map fibSS).length * F_max ≤ sumNat (Y.map fibSS) := by
    apply mul_length_le_sumNat
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact hge y hy
  rw [List.length_map] at hlow
  exact Nat.le_trans hlow hsum

/-- **Lemma FIB-DOUB Part 2 (Heavy-Fiber Mass `|S| ≤ 2 * |S ∩ f⁻¹(Y*)|`)**:
    Defining `Y* := Y.filter (fun y => nS ≤ 2 * Y.length * fib y)`, the light fibers carry
    at most `nS / 2`, so the heavy fibers carry at least half of `nS`. -/
theorem fib_doub_heavy_mass {β : Type} (Y : List β) (fib : β → Nat) (nS : Nat)
    (hYpos : 1 ≤ Y.length)
    (htot : sumNat (Y.map fib) = nS) :
    let Y_heavy := Y.filter (fun y => natLeBool nS (2 * Y.length * fib y))
    nS ≤ 2 * sumNat (Y_heavy.map fib) := by
  dsimp only
  let p : β → Bool := fun y => natLeBool nS (2 * Y.length * fib y)
  have hpart := sumNat_filter_partition p fib Y
  rw [htot] at hpart
  let Y_light := Y.filter (fun y => !p y)
  have hlight_each : ∀ x ∈ Y_light.map (fun y => 2 * Y.length * fib y), x ≤ nS := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hy' := List.mem_filter.mp hy
    have hnot : p y = false := by
      cases hp : p y with
      | true => rw [hp] at hy'; exact absurd hy'.2 (by decide)
      | false => rfl
    exact Nat.le_of_lt (natLeBool_eq_false_iff nS (2 * Y.length * fib y) hnot)
  have hsum_light := sumNat_le_mul_length nS (Y_light.map (fun y => 2 * Y.length * fib y)) hlight_each
  rw [List.length_map] at hsum_light
  have hmap_eq : Y_light.map (fun y => 2 * Y.length * fib y) =
                 (Y_light.map fib).map (fun x => (2 * Y.length) * x) := by
    rw [List.map_map]
    rfl
  rw [hmap_eq, sumNat_map_mul_left] at hsum_light
  have hlen_le : Y_light.length ≤ Y.length := List.length_filter_le _ _
  have hle_nS : 2 * Y.length * sumNat (Y_light.map fib) ≤ Y.length * nS :=
    Nat.le_trans hsum_light (Nat.mul_le_mul_right nS hlen_le)
  have hswap : 2 * Y.length * sumNat (Y_light.map fib) =
               Y.length * (2 * sumNat (Y_light.map fib)) := by
    rw [Nat.mul_comm 2 Y.length, Nat.mul_assoc Y.length 2]
  rw [hswap] at hle_nS
  have hlight_half : 2 * sumNat (Y_light.map fib) ≤ nS :=
    nat_le_of_mul_le_mul_left hYpos hle_nS
  omega

/-- **Lemma FIB-DOUB Part 3 (Heavy Image Cardinality `|Y*| ≥ |Y| / (2 K(S))`)**:
    In cleared integers: `nS * |Y| ≤ 2 * |Y*| * nSS`. -/
theorem fib_doub_heavy_image_card {β : Type} (Y : List β) (fib : β → Nat)
    (nS nSS F_max : Nat)
    (hYpos : 1 ≤ Y.length)
    (htot : sumNat (Y.map fib) = nS)
    (hmax : ∀ y ∈ Y, fib y ≤ F_max)
    (hFmax_bound : Y.length * F_max ≤ nSS) :
    let Y_heavy := Y.filter (fun y => natLeBool nS (2 * Y.length * fib y))
    nS * Y.length ≤ 2 * Y_heavy.length * nSS := by
  dsimp only
  let Y_heavy := Y.filter (fun y => natLeBool nS (2 * Y.length * fib y))
  have hmass : nS ≤ 2 * sumNat (Y_heavy.map fib) :=
    fib_doub_heavy_mass Y fib nS hYpos htot
  have hheavy_le : sumNat (Y_heavy.map fib) ≤ Y_heavy.length * F_max := by
    have h1 := sumNat_le_mul_length F_max (Y_heavy.map fib) (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact hmax y (List.mem_filter.mp hy).1)
    rw [List.length_map] at h1
    exact h1
  have hnS_le : nS ≤ 2 * Y_heavy.length * F_max := by
    have := Nat.mul_le_mul_left 2 hheavy_le
    rw [← Nat.mul_assoc] at this
    exact Nat.le_trans hmass this
  have hmul := Nat.mul_le_mul_right Y.length hnS_le
  rw [Nat.mul_assoc (2 * Y_heavy.length) F_max Y.length, Nat.mul_comm F_max Y.length] at hmul
  exact Nat.le_trans hmul (Nat.mul_le_mul_left (2 * Y_heavy.length) hFmax_bound)

/-- **Lemma FIB-DOUB Part 4 (Heavy Image Doubling `|Y* + Y*| ≤ 4 K(S)^2 |Y*|`)** (Paper 10, Lem. 3.1(ii)):
    In cleared integers: `nYY * nS^2 ≤ 4 * nSS^2 * |Y*|`. -/
theorem fib_doub_heavy_doubling (nS nSS nY nY_heavy nYY : Nat)
    (hcard : nS * nY ≤ 2 * nY_heavy * nSS)
    (hsumset : nYY * nS ≤ 2 * nY * nSS) :
    nYY * (nS * nS) ≤ 4 * (nSS * nSS) * nY_heavy := by
  have h1 : nYY * nS * nS ≤ 2 * nY * nSS * nS :=
    Nat.mul_le_mul_right nS hsumset
  have hre1 : 2 * nY * nSS * nS = 2 * (nS * nY) * nSS := by
    rw [Nat.mul_assoc (2 * nY) nSS nS, Nat.mul_comm nSS nS, ← Nat.mul_assoc (2 * nY) nS nSS,
        Nat.mul_assoc 2 nY nS, Nat.mul_comm nY nS]
  rw [Nat.mul_assoc nYY nS nS, hre1] at h1
  have h2 : 2 * (nS * nY) * nSS ≤ 2 * (2 * nY_heavy * nSS) * nSS :=
    Nat.mul_le_mul_right nSS (Nat.mul_le_mul_left 2 hcard)
  have hre2 : 2 * (2 * nY_heavy * nSS) * nSS = 4 * (nSS * nSS) * nY_heavy := by
    rw [← Nat.mul_assoc 2 2, Nat.mul_assoc (4 * nY_heavy) nSS nSS,
        Nat.mul_assoc 4 nY_heavy (nSS * nSS), Nat.mul_comm nY_heavy (nSS * nSS),
        ← Nat.mul_assoc 4 (nSS * nSS) nY_heavy]
  rw [hre2] at h2
  exact Nat.le_trans h1 h2

/-- Explicit `3 × 3` integer matrix. -/
structure Mat3 where
  a11 : Int; a12 : Int; a13 : Int
  a21 : Int; a22 : Int; a23 : Int
  a31 : Int; a32 : Int; a33 : Int
  deriving DecidableEq

/-- Exact `3 × 3` determinant (cofactor expansion along row 3). -/
def mat3Det (M : Mat3) : Int :=
  M.a31 * (M.a12 * M.a23 - M.a13 * M.a22)
  - M.a32 * (M.a11 * M.a23 - M.a13 * M.a21)
  + M.a33 * (M.a11 * M.a22 - M.a12 * M.a21)

/-- Exact equivalence between row-3 and row-1 cofactor expansions of `mat3Det`. -/
theorem mat3Det_eq_row1 (M : Mat3) :
    mat3Det M =
      M.a11 * (M.a22 * M.a33 - M.a23 * M.a32)
      - M.a12 * (M.a21 * M.a33 - M.a23 * M.a31)
      + M.a13 * (M.a21 * M.a32 - M.a22 * M.a31) := by
  dsimp only [mat3Det]
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have e1 : M.a31 * (M.a12 * M.a23) = M.a12 * (M.a23 * M.a31) := by
    rw [← Int.mul_assoc, Int.mul_comm M.a31 M.a12, Int.mul_assoc, Int.mul_comm M.a31 M.a23]
  have e2 : M.a31 * (M.a13 * M.a22) = M.a13 * (M.a22 * M.a31) := by
    rw [← Int.mul_assoc, Int.mul_comm M.a31 M.a13, Int.mul_assoc, Int.mul_comm M.a31 M.a22]
  have e3 : M.a32 * (M.a11 * M.a23) = M.a11 * (M.a23 * M.a32) := by
    rw [← Int.mul_assoc, Int.mul_comm M.a32 M.a11, Int.mul_assoc, Int.mul_comm M.a32 M.a23]
  have e4 : M.a32 * (M.a13 * M.a21) = M.a13 * (M.a21 * M.a32) := by
    rw [← Int.mul_assoc, Int.mul_comm M.a32 M.a13, Int.mul_assoc, Int.mul_comm M.a32 M.a21]
  have e5 : M.a33 * (M.a11 * M.a22) = M.a11 * (M.a22 * M.a33) := by
    rw [← Int.mul_assoc, Int.mul_comm M.a33 M.a11, Int.mul_assoc, Int.mul_comm M.a33 M.a22]
  have e6 : M.a33 * (M.a12 * M.a21) = M.a12 * (M.a21 * M.a33) := by
    rw [← Int.mul_assoc, Int.mul_comm M.a33 M.a12, Int.mul_assoc, Int.mul_comm M.a33 M.a21]
  omega

/-- `3 × 3` upper `(2 + 1)` block-triangular determinant identity. -/
theorem mat3Det_upper_block_21 (A : Mat2) (b1 b2 c : Int) :
    mat3Det ⟨A.a11, A.a12, b1, A.a21, A.a22, b2, 0, 0, c⟩ = mat2Det A * c := by
  dsimp only [mat3Det, mat2Det]
  rw [Int.zero_mul, Int.zero_mul, Int.mul_comm c]
  omega

/-- `3 × 3` lower `(2 + 1)` block-triangular determinant identity. -/
theorem mat3Det_lower_block_21 (A : Mat2) (c1 c2 d : Int) :
    mat3Det ⟨A.a11, A.a12, 0, A.a21, A.a22, 0, c1, c2, d⟩ = mat2Det A * d := by
  dsimp only [mat3Det, mat2Det]
  rw [Int.mul_zero, Int.zero_mul, Int.mul_zero, Int.zero_mul,
      Int.sub_self, Int.mul_zero, Int.mul_zero, Int.mul_comm d]
  omega

/-- `3 × 3` upper `(1 + 2)` block-triangular determinant identity. -/
theorem mat3Det_upper_block_12 (a b1 b2 : Int) (D : Mat2) :
    mat3Det ⟨a, b1, b2, 0, D.a11, D.a12, 0, D.a21, D.a22⟩ = a * mat2Det D := by
  rw [mat3Det_eq_row1]
  dsimp only [mat2Det]
  rw [Int.zero_mul, Int.zero_mul, Int.mul_zero, Int.mul_zero,
      Int.sub_self, Int.mul_zero, Int.mul_zero]
  omega

/-- **Exact `3 × 3` Cleared `(2 + 1)` Schur Complement Determinant Identity** (Paper 10, Thm. 5.4, `s = 1`):
    Let `S11` be the top-left `2 × 2` block with determinant `D11 = mat2Det S11`, and let
    `schur_cl = D11 * M.a33 - S21 * adj(S11) * S12` be the adjugate-cleared Schur complement.
    Then `mat3Det M = schur_cl` identically over `Int` (so `det(M) = det(S11) * det(S22 - S21 S11⁻¹ S12)`). -/
theorem mat3Det_schur_21_identity (M : Mat3) :
    let S11 : Mat2 := ⟨M.a11, M.a12, M.a21, M.a22⟩
    let D11 := mat2Det S11
    let schur_cl :=
      D11 * M.a33
      - (M.a31 * (M.a22 * M.a13 - M.a12 * M.a23)
         + M.a32 * (-M.a21 * M.a13 + M.a11 * M.a23))
    mat3Det M = schur_cl := by
  dsimp only [mat3Det, mat2Det]
  have h1 : M.a22 * M.a13 = M.a13 * M.a22 := Int.mul_comm M.a22 M.a13
  have h2 : M.a21 * M.a13 = M.a13 * M.a21 := Int.mul_comm M.a21 M.a13
  have h3 : (M.a11 * M.a22 - M.a12 * M.a21) * M.a33 = M.a33 * (M.a11 * M.a22 - M.a12 * M.a21) :=
    Int.mul_comm _ M.a33
  rw [h1, h2, h3, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.neg_mul, Int.mul_neg]
  omega

/-- **Exact `3 × 3` Cleared `(1 + 2)` Schur Complement Determinant Identity** (Paper 10, Thm. 5.4):
    Setting `S_cond_cl := [[a11*a22 - a21*a12, a11*a23 - a21*a13], [a11*a32 - a31*a12, a11*a33 - a31*a13]]`,
    `M.a11 * mat3Det M = mat2Det S_cond_cl` identically over `Int`. -/
theorem mat3Det_schur_12_identity (M : Mat3) :
    let S_cond_cl : Mat2 :=
      ⟨M.a11 * M.a22 - M.a21 * M.a12, M.a11 * M.a23 - M.a21 * M.a13,
       M.a11 * M.a32 - M.a31 * M.a12, M.a11 * M.a33 - M.a31 * M.a13⟩
    M.a11 * mat3Det M = mat2Det S_cond_cl := by
  dsimp only [mat3Det, mat2Det]
  rw [Int.mul_add, Int.mul_sub,
      Int.mul_sub, Int.mul_sub, Int.mul_sub,
      Int.sub_mul, Int.mul_sub, Int.mul_sub,
      Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have c_cancel : M.a21 * M.a12 * (M.a31 * M.a13) = M.a21 * M.a13 * (M.a31 * M.a12) := by
    rw [int_mul4_swap23 M.a21 M.a12 M.a31 M.a13, int_mul4_swap23 M.a21 M.a13 M.a31 M.a12,
        Int.mul_comm M.a12 M.a13]
  have e1 : M.a11 * (M.a31 * (M.a12 * M.a23)) = M.a11 * M.a23 * (M.a31 * M.a12) := by
    rw [← Int.mul_assoc M.a11 M.a31 (M.a12 * M.a23),
        Int.mul_comm M.a12 M.a23,
        int_mul4_swap23 M.a11 M.a31 M.a23 M.a12]
  have e2 : M.a11 * (M.a31 * (M.a13 * M.a22)) = M.a11 * M.a22 * (M.a31 * M.a13) := by
    rw [← Int.mul_assoc M.a11 M.a31 (M.a13 * M.a22),
        Int.mul_comm M.a13 M.a22,
        int_mul4_swap23 M.a11 M.a31 M.a22 M.a13]
  have e3 : M.a11 * (M.a32 * (M.a11 * M.a23)) = M.a11 * M.a23 * (M.a11 * M.a32) := by
    rw [← Int.mul_assoc M.a11 M.a32 (M.a11 * M.a23),
        Int.mul_comm (M.a11 * M.a32) (M.a11 * M.a23)]
  have e4 : M.a11 * (M.a32 * (M.a13 * M.a21)) = M.a21 * M.a13 * (M.a11 * M.a32) := by
    rw [← Int.mul_assoc M.a11 M.a32 (M.a13 * M.a21),
        Int.mul_comm M.a13 M.a21,
        Int.mul_comm (M.a11 * M.a32) (M.a21 * M.a13)]
  have e5 : M.a11 * (M.a33 * (M.a11 * M.a22)) = M.a11 * M.a22 * (M.a11 * M.a33) := by
    rw [← Int.mul_assoc M.a11 M.a33 (M.a11 * M.a22),
        Int.mul_comm (M.a11 * M.a33) (M.a11 * M.a22)]
  have e6 : M.a11 * (M.a33 * (M.a12 * M.a21)) = M.a21 * M.a12 * (M.a11 * M.a33) := by
    rw [← Int.mul_assoc M.a11 M.a33 (M.a12 * M.a21),
        Int.mul_comm M.a12 M.a21,
        Int.mul_comm (M.a11 * M.a33) (M.a21 * M.a12)]
  have s1 : M.a11 * (M.a31 * (M.a12 * M.a23) - M.a31 * (M.a13 * M.a22)) =
            M.a11 * (M.a31 * (M.a12 * M.a23)) - M.a11 * (M.a31 * (M.a13 * M.a22)) := Int.mul_sub _ _ _
  have s2 : M.a11 * (M.a32 * (M.a11 * M.a23) - M.a32 * (M.a13 * M.a21)) =
            M.a11 * (M.a32 * (M.a11 * M.a23)) - M.a11 * (M.a32 * (M.a13 * M.a21)) := Int.mul_sub _ _ _
  have s3 : M.a11 * (M.a33 * (M.a11 * M.a22) - M.a33 * (M.a12 * M.a21)) =
            M.a11 * (M.a33 * (M.a11 * M.a22)) - M.a11 * (M.a33 * (M.a12 * M.a21)) := Int.mul_sub _ _ _
  rw [s1, s2, s3]
  omega

/-- Block `4 × 4` integer matrix partitioned into four `2 × 2` blocks `[[A, B], [C, D]]`. -/
structure Mat4Block where
  A : Mat2
  B : Mat2
  C : Mat2
  D : Mat2
  deriving DecidableEq

/-- Exact `4 × 4` determinant via Laplace cofactor expansion along row 4. -/
def mat4Det (M : Mat4Block) : Int :=
  - M.C.a21 * mat3Det ⟨M.A.a12, M.B.a11, M.B.a12, M.A.a22, M.B.a21, M.B.a22, M.C.a12, M.D.a11, M.D.a12⟩
  + M.C.a22 * mat3Det ⟨M.A.a11, M.B.a11, M.B.a12, M.A.a21, M.B.a21, M.B.a22, M.C.a11, M.D.a11, M.D.a12⟩
  - M.D.a21 * mat3Det ⟨M.A.a11, M.A.a12, M.B.a12, M.A.a21, M.A.a22, M.B.a22, M.C.a11, M.C.a12, M.D.a12⟩
  + M.D.a22 * mat3Det ⟨M.A.a11, M.A.a12, M.B.a11, M.A.a21, M.A.a22, M.B.a21, M.C.a11, M.C.a12, M.D.a11⟩

/-- **Exact `4 × 4` `(2 + 2)` Block-Triangular Determinant Identity** (Paper 10, Thm. 5.4, `s = 2`):
    `det [[A, B], [0, D]] = det(A) * det(D)` identically over `Int`. -/
theorem mat4Det_block_tri_22 (A B D : Mat2) :
    mat4Det ⟨A, B, mat2Zero, D⟩ = mat2Det A * mat2Det D := by
  dsimp only [mat4Det, mat2Zero]
  rw [Int.neg_zero, Int.zero_mul, Int.zero_mul,
      mat3Det_upper_block_21 A B.a12 B.a22 D.a12,
      mat3Det_upper_block_21 A B.a11 B.a21 D.a11]
  dsimp only [mat2Det]
  rw [Int.mul_sub, int_mul_left_comm D.a21 (A.a11 * A.a22 - A.a12 * A.a21) D.a12,
      int_mul_left_comm D.a22 (A.a11 * A.a22 - A.a12 * A.a21) D.a11,
      Int.mul_comm D.a21 D.a12, Int.mul_comm D.a22 D.a11]
  omega

/-- **Exact Dual–Primal Chinese Remainder Identity** (Paper 10, Prop. 3.7(i) & Thm. B(iii)):
    For any integers `p1, p2, a1, a2, u1, u2` satisfying the Bézout relation
    `a1 * p1 + a2 * p2 = 1`,
    `(a2 * p2 - a1 * p1) * (p1 * u1 + p2 * u2) - (p2 * u2 - p1 * u1) = 2 * p1 * p2 * (a2 * u1 - a1 * u2)`,
    so dividing by `2 * p1 * p2` gives `⟨ξ*(w), p1 u1 + p2 u2⟩ ≡ (1/2)⟨w, p2 u2 - p1 u1⟩ (mod 1)`. -/
theorem dual_primal_crt_exact_identity (p1 p2 a1 a2 u1 u2 : Int)
    (hbez : a1 * p1 + a2 * p2 = 1) :
    (a2 * p2 - a1 * p1) * (p1 * u1 + p2 * u2) - (p2 * u2 - p1 * u1) =
    2 * p1 * p2 * (a2 * u1 - a1 * u2) := by
  have hsub1 : p2 * u2 = (a1 * p1 + a2 * p2) * (p2 * u2) := by rw [hbez, Int.one_mul]
  have hsub2 : p1 * u1 = (a1 * p1 + a2 * p2) * (p1 * u1) := by rw [hbez, Int.one_mul]
  conv => lhs; rhs; rw [hsub1, hsub2]
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_sub]
  have m1 : a2 * p2 * (p1 * u1) = p1 * p2 * (a2 * u1) := by
    rw [Int.mul_comm a2 p2, int_mul4_swap23 p2 a2 p1 u1, Int.mul_comm p2 p1]
  have m2 : a1 * p1 * (p2 * u2) = p1 * p2 * (a1 * u2) := by
    rw [Int.mul_comm a1 p1, int_mul4_swap23 p1 a1 p2 u2]
  have r1 : 2 * p1 * p2 * (a2 * u1) = 2 * (p1 * p2 * (a2 * u1)) := by
    rw [Int.mul_assoc 2 p1 p2, Int.mul_assoc 2 (p1 * p2) (a2 * u1)]
  have r2 : 2 * p1 * p2 * (a1 * u2) = 2 * (p1 * p2 * (a1 * u2)) := by
    rw [Int.mul_assoc 2 p1 p2, Int.mul_assoc 2 (p1 * p2) (a1 * u2)]
  omega

end ClusterRectificationAndMatrixFisher

/-! ## Axiom Audit (Zero `Classical.choice`, Zero `sorryAx`, Zero `Lean.ofReduceBool`) -/
#print axioms ClusterRectificationAndMatrixFisher.finite_index_poly_identity
#print axioms ClusterRectificationAndMatrixFisher.nat_bernoulli_strict
#print axioms ClusterRectificationAndMatrixFisher.finite_index_f_strict_decreasing
#print axioms ClusterRectificationAndMatrixFisher.finite_index_3125_lt_4096
#print axioms ClusterRectificationAndMatrixFisher.finite_index_3125_cap
#print axioms ClusterRectificationAndMatrixFisher.finite_index_rejection_all_dim
#print axioms ClusterRectificationAndMatrixFisher.nat_one_minus_inv_bernoulli
#print axioms ClusterRectificationAndMatrixFisher.hn_support_lock_from_optimality
#print axioms ClusterRectificationAndMatrixFisher.weighted_cs_two_three
#print axioms ClusterRectificationAndMatrixFisher.weighted_cs_t4
#print axioms ClusterRectificationAndMatrixFisher.packing_14_35_core_constants
#print axioms ClusterRectificationAndMatrixFisher.packing_7_half_pow_bound
#print axioms ClusterRectificationAndMatrixFisher.packing_35_quarter_pow_bound
#print axioms ClusterRectificationAndMatrixFisher.snapping_synced_constants
#print axioms ClusterRectificationAndMatrixFisher.snapping_bucket_certificates
#print axioms ClusterRectificationAndMatrixFisher.zerosep_subcube_bucket_range
#print axioms ClusterRectificationAndMatrixFisher.freiman2_zero_violation_subcube_1d
#print axioms ClusterRectificationAndMatrixFisher.freiman2_zero_violation_centered_4m_1d
#print axioms ClusterRectificationAndMatrixFisher.freiman2_zero_violation_subcube_vec
#print axioms ClusterRectificationAndMatrixFisher.freiman2_zero_violation_centered_4m_vec
#print axioms ClusterRectificationAndMatrixFisher.bucket_cover_sum_ge
#print axioms ClusterRectificationAndMatrixFisher.list_max_bucket_pigeonhole
#print axioms ClusterRectificationAndMatrixFisher.zerosep_4pow_d_pigeonhole
#print axioms ClusterRectificationAndMatrixFisher.mat2Det_transpose
#print axioms ClusterRectificationAndMatrixFisher.mat2Det_mul
#print axioms ClusterRectificationAndMatrixFisher.shearU_det
#print axioms ClusterRectificationAndMatrixFisher.shearU_mul_inv
#print axioms ClusterRectificationAndMatrixFisher.shearU_inv_mul
#print axioms ClusterRectificationAndMatrixFisher.shearU_lattice_bijection
#print axioms ClusterRectificationAndMatrixFisher.shearU_gram_det_invariant
#print axioms ClusterRectificationAndMatrixFisher.shearU_annihilates_raw_drift
#print axioms ClusterRectificationAndMatrixFisher.shearU_gram_det_pos
#print axioms ClusterRectificationAndMatrixFisher.matMul_assoc
#print axioms ClusterRectificationAndMatrixFisher.one_matMul
#print axioms ClusterRectificationAndMatrixFisher.matMul_one
#print axioms ClusterRectificationAndMatrixFisher.discrete_matrix_fisher_identity_scaled
#print axioms ClusterRectificationAndMatrixFisher.discrete_matrix_fisher_identity
#print axioms ClusterRectificationAndMatrixFisher.discrete_matrix_fisher_anisotropic_gaussian_zero
#print axioms ClusterRectificationAndMatrixFisher.rank1_trace_quadratic_form
#print axioms ClusterRectificationAndMatrixFisher.rank1_trace_nonneg
#print axioms ClusterRectificationAndMatrixFisher.ldlt_sum_trace_nonneg
#print axioms ClusterRectificationAndMatrixFisher.noncommuting_3x3_matrix_fisher_witness
#print axioms ClusterRectificationAndMatrixFisher.fib_doub_max_fiber_bound
#print axioms ClusterRectificationAndMatrixFisher.fib_doub_heavy_mass
#print axioms ClusterRectificationAndMatrixFisher.fib_doub_heavy_image_card
#print axioms ClusterRectificationAndMatrixFisher.fib_doub_heavy_doubling
#print axioms ClusterRectificationAndMatrixFisher.mat3Det_eq_row1
#print axioms ClusterRectificationAndMatrixFisher.mat3Det_upper_block_21
#print axioms ClusterRectificationAndMatrixFisher.mat3Det_lower_block_21
#print axioms ClusterRectificationAndMatrixFisher.mat3Det_upper_block_12
#print axioms ClusterRectificationAndMatrixFisher.mat3Det_schur_21_identity
#print axioms ClusterRectificationAndMatrixFisher.mat3Det_schur_12_identity
#print axioms ClusterRectificationAndMatrixFisher.mat4Det_block_tri_22
#print axioms ClusterRectificationAndMatrixFisher.dual_primal_crt_exact_identity
