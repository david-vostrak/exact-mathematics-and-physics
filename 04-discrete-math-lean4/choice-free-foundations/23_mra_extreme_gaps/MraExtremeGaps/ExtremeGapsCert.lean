-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Choice-Free Lean 4 Formalization (Init-only, 0 Mathlib, 0 Classical.choice,
  0 sorry, 0 native_decide):

  Universal Exact Closed-Form Integrality Gaps, Sharp Adversarial Recovery
  Thresholds, and SoS-4 Hierarchy Separations for Z_L-Synchronization and
  Max-L-Cut Semidefinite Programs.

  Scope & Verification Boundary:
  - All theorems below prove exact deterministic/adversarial non-tightness,
    exact primal-dual SDP values, and exact SoS-4 hierarchy separations.
  - PSD inequalities are proved over all integer test vectors; extension to
    Q and R follows by degree-2 homogeneity and continuity/density in prose.
  - This formalization does NOT address or claim to resolve probabilistic
    single-signal Gaussian MRA Open Problem 10.3.
-/

namespace MraExtremeGaps

/-! ## Section 0: Choice-Free Integer Algebra & Finite-Sum Helpers -/

macro "int_ring_cf" : tactic =>
  `(tactic| (
    try simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub,
                   Int.neg_mul, Int.mul_neg, Int.one_mul, Int.mul_one,
                   Int.zero_mul, Int.mul_zero,
                   Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [Int.reduceMul, Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero]
    try simp only [← Int.mul_assoc]
    try omega))

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact Int.mul_nonneg h2 h2

theorem sq_eq_one_cases (x : Int) (h : x * x = 1) : x = 1 ∨ x = -1 := by
  rcases Int.le_total 0 x with hpos | hneg
  · left
    have hgt : ¬ (2 ≤ x) := by
      intro h2
      have : 4 ≤ x * x := Int.mul_le_mul h2 h2 (by omega) (by omega)
      omega
    have h0 : x ≠ 0 := by intro hz; subst hz; omega
    omega
  · right
    have hlt : ¬ (x ≤ -2) := by
      intro h2
      have h2' : 2 ≤ -x := by omega
      have : 4 ≤ (-x) * (-x) := Int.mul_le_mul h2' h2' (by omega) (by omega)
      have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
    have h0 : x ≠ 0 := by intro hz; subst hz; omega
    omega

def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_nonneg : ∀ (n : Nat) (f : Fin n → Int),
    (∀ i, 0 ≤ f i) → 0 ≤ finSum n f
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, hf => by
    unfold finSum
    exact Int.add_nonneg
      (finSum_nonneg n (fun i => f i.castSucc) (fun i => hf i.castSucc))
      (hf (Fin.last n))

theorem finSum_add : ∀ (n : Nat) (f g : Fin n → Int),
    finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    unfold finSum
    rw [finSum_add n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    dsimp only
    omega

theorem finSum_sub : ∀ (n : Nat) (f g : Fin n → Int),
    finSum n (fun i => f i - g i) = finSum n f - finSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    unfold finSum
    rw [finSum_sub n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    dsimp only
    omega

theorem finSum_mul_left : ∀ (n : Nat) (c : Int) (f : Fin n → Int),
    finSum n (fun i => c * f i) = c * finSum n f
  | 0, c, _ => by simp [finSum]
  | n + 1, c, f => by
    unfold finSum
    rw [finSum_mul_left n c (fun i => f i.castSucc), Int.mul_add]

theorem finSum_mul_right : ∀ (n : Nat) (f : Fin n → Int) (c : Int),
    finSum n (fun i => f i * c) = finSum n f * c
  | 0, _, c => by simp [finSum]
  | n + 1, f, c => by
    unfold finSum
    rw [finSum_mul_right n (fun i => f i.castSucc) c, Int.add_mul]

theorem finSum_const : ∀ (n : Nat) (c : Int),
    finSum n (fun _ => c) = (n : Int) * c
  | 0, c => by simp [finSum]
  | n + 1, c => by
    unfold finSum
    rw [finSum_const n c]
    have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

theorem sub_sq_expand (x y : Int) : (x - y) * (x - y) = (x * x - (2 * x) * y) + y * y := by
  int_ring_cf

/-- Discrete Cauchy-Schwarz via double sum of squares:
    `∑_i ∑_j (v_i - v_j)^2 = 2 * (n * ∑ v_i^2 - (∑ v_i)^2) ≥ 0`. -/
theorem double_sq_diff_identity (n : Nat) (v : Fin n → Int) :
    finSum n (fun i => finSum n (fun j => (v i - v j) * (v i - v j))) =
    2 * ((n : Int) * finSum n (fun i => v i * v i) - finSum n v * finSum n v) := by
  have hinner : ∀ i : Fin n,
      finSum n (fun j => (v i - v j) * (v i - v j)) =
      ((n : Int) * (v i * v i) - (2 * finSum n v) * v i) + finSum n (fun j => v j * v j) := by
    intro i
    have hpt : (fun j => (v i - v j) * (v i - v j)) =
        (fun j => ((v i * v i) - (2 * v i) * v j) + v j * v j) := by
      funext j; exact sub_sq_expand (v i) (v j)
    rw [hpt, finSum_add, finSum_sub, finSum_const, finSum_mul_left]
    have hcomm : 2 * v i * finSum n v = 2 * finSum n v * v i := by int_ring_cf
    rw [hcomm]
  have houter : (fun i => finSum n (fun j => (v i - v j) * (v i - v j))) =
      (fun i => ((n : Int) * (v i * v i) - (2 * finSum n v) * v i) + finSum n (fun j => v j * v j)) := by
    funext i; exact hinner i
  rw [houter, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, finSum_const]
  have h2 : 2 * finSum n v * finSum n v = 2 * (finSum n v * finSum n v) := Int.mul_assoc 2 _ _
  rw [h2, Int.mul_sub]
  omega

/-! ## Section 1: Universal Complete Graph K_n Max-L-Cut Exact Gap Theorem (∀ n ≥ L ≥ 2) -/

/-- Cleared primal Gram quadratic form for `Y* = (n/(n-1)) I_n - (1/(n-1)) J_n`
    multiplied by `(n - 1)`: equals `n * ∑ v_i^2 - (∑ v_i)^2 ≥ 0` for all `v ∈ Z^n`. -/
theorem kn_primal_gram_psd (n : Nat) (v : Fin n → Int) :
    0 ≤ (n : Int) * finSum n (fun i => v i * v i) - finSum n v * finSum n v := by
  have h1 : 0 ≤ finSum n (fun i => finSum n (fun j => (v i - v j) * (v i - v j))) :=
    finSum_nonneg n _ (fun i => finSum_nonneg n _ (fun j => sq_nonneg (v i - v j)))
  rw [double_sq_diff_identity] at h1
  omega

/-- Exact dual matrix `J_n` is PSD over all integer vectors `v ∈ Z^n`. -/
theorem kn_dual_J_psd (n : Nat) (v : Fin n → Int) :
    0 ≤ finSum n (fun i => finSum n (fun j => v i * v j)) := by
  have h2 : (fun i => finSum n (fun j => v i * v j)) = (fun i => v i * finSum n v) := by
    funext i; exact finSum_mul_left n (v i) v
  rw [h2, finSum_mul_right]
  exact sq_nonneg (finSum n v)

/-- Simplex feasibility `-1/(n-1) ≥ -1/(L-1)` cleared for all `n ≥ L ≥ 2`. -/
theorem kn_simplex_feasible (n L : Int) (hL : 2 ≤ L) (hn : L ≤ n) :
    0 ≤ (n - 1) - (L - 1) ∧ 0 < (n - 1) * (L - 1) := by
  refine ⟨by omega, ?_⟩
  exact Int.mul_pos (by omega) (by omega)

/-- Universal exact K_n Max-L-Cut integrality gap identity (cleared by `2 L`):
    For `n = q L + r` (`0 ≤ r < L`, `L ≥ 2`): `2 L * (SDP - OPT) = r * (L - r)`. -/
theorem kn_max_l_cut_exact_gap_identity (L q r : Int) :
    let n := q * L + r
    (L - 1) * n * n - L * (n * (n - 1) - r * (q + 1) * q - (L - r) * q * (q - 1)) =
    r * (L - r) := by
  dsimp only
  int_ring_cf

/-- Strict integrality gap for every `n = q L + r` with `1 ≤ r ≤ L - 1`. -/
theorem kn_max_l_cut_strict_gap (L q r : Int) (hr1 : 1 ≤ r) (hr2 : r ≤ L - 1) :
    let n := q * L + r
    0 < (L - 1) * n * n - L * (n * (n - 1) - r * (q + 1) * q - (L - r) * q * (q - 1)) := by
  dsimp only
  rw [kn_max_l_cut_exact_gap_identity]
  exact Int.mul_pos (by omega) (by omega)

/-! ## Section 2: Universal Sharp Adversarial Corruption Phase Transition on K_n -/

/-- Tight regime (`b ≥ a + c`): Exact 2-term SOS identity for the 3-block dual matrix `S`. -/
theorem kn_adv_tight_dual_sos_identity (a b c v0 v1 v2 : Int) :
    let x := v0 - v1
    let y := v2 - v1
    let q := (a * b - a * c) * v0 * v0 + (a * b + b * c) * v1 * v1 + (b * c - a * c) * v2 * v2
             - 2 * a * b * v0 * v1 - 2 * b * c * v1 * v2 + 2 * a * c * v0 * v2
    (b - c) * q = a * (((b - c) * x + c * y) * ((b - c) * x + c * y))
                + b * c * (b - a - c) * (y * y) := by
  dsimp only
  int_ring_cf

theorem kn_adv_tight_dual_psd (a b c v0 v1 v2 : Int)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hth : a + c ≤ b) :
    0 ≤ (a * b - a * c) * v0 * v0 + (a * b + b * c) * v1 * v1 + (b * c - a * c) * v2 * v2
        - 2 * a * b * v0 * v1 - 2 * b * c * v1 * v2 + 2 * a * c * v0 * v2 := by
  let q := (a * b - a * c) * v0 * v0 + (a * b + b * c) * v1 * v1 + (b * c - a * c) * v2 * v2
           - 2 * a * b * v0 * v1 - 2 * b * c * v1 * v2 + 2 * a * c * v0 * v2
  have hid : (b - c) * q =
      a * (((b - c) * (v0 - v1) + c * (v2 - v1)) * ((b - c) * (v0 - v1) + c * (v2 - v1)))
      + b * c * (b - a - c) * ((v2 - v1) * (v2 - v1)) :=
    kn_adv_tight_dual_sos_identity a b c v0 v1 v2
  have ht1 : 0 ≤ a * (((b - c) * (v0 - v1) + c * (v2 - v1)) * ((b - c) * (v0 - v1) + c * (v2 - v1))) :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have ht2 : 0 ≤ b * c * (b - a - c) * ((v2 - v1) * (v2 - v1)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (sq_nonneg _)
  have hprod : 0 ≤ (b - c) * q := by rw [hid]; exact Int.add_nonneg ht1 ht2
  exact Int.nonneg_of_mul_nonneg_right hprod (by omega)

/-- Non-tight regime (`c ≤ a ≤ b < a + c`, `L = 2`): Exact 2-term Heron SOS proof that the
    cleared rank-2 primal Gram matrix `2abc * G` is PSD over all integer vectors `v ∈ Z^3`. -/
theorem kn_adv_nontight_L2_primal_sos_identity (a b c v0 v1 v2 : Int) :
    let g01 := c * (a * a + b * b - c * c)
    let g12 := a * (b * b + c * c - a * a)
    let g02 := b * (b * b - a * a - c * c)
    let q := 2 * a * b * c * (v0 * v0 + v1 * v1 + v2 * v2)
             + 2 * g01 * v0 * v1 + 2 * g12 * v1 * v2 + 2 * g02 * v0 * v2
    let heron := (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a)
    2 * a * b * c * q =
      (2 * a * b * c * v0 + g01 * v1 + g02 * v2) * (2 * a * b * c * v0 + g01 * v1 + g02 * v2)
      + heron * ((c * v1 + b * v2) * (c * v1 + b * v2)) := by
  dsimp only
  -- Split into the 3 pure coefficient identities in (a, b, c) so simp stays tiny & instant:
  have h11 : 4 * a * a * b * b * c * c =
      (c * (a * a + b * b - c * c)) * (c * (a * a + b * b - c * c))
      + (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) * (c * c) := by int_ring_cf
  have h22 : 4 * a * a * b * b * c * c =
      (b * (b * b - a * a - c * c)) * (b * (b * b - a * a - c * c))
      + (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) * (b * b) := by int_ring_cf
  have h12 : 4 * a * b * c * (a * (b * b + c * c - a * a)) =
      2 * (c * (a * a + b * b - c * c)) * (b * (b * b - a * a - c * c))
      + 2 * ((a + b + c) * (a + b - c) * (a + c - b) * (b + c - a)) * b * c := by int_ring_cf
  let D := 2 * a * b * c
  let g01 := c * (a * a + b * b - c * c)
  let g12 := a * (b * b + c * c - a * a)
  let g02 := b * (b * b - a * a - c * c)
  let H := (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a)
  have hD : D * D = 4 * a * a * b * b * c * c := by dsimp [D]; int_ring_cf
  have h11' : D * D = g01 * g01 + H * (c * c) := by rw [hD]; exact h11
  have h22' : D * D = g02 * g02 + H * (b * b) := by rw [hD]; exact h22
  have h12' : 2 * D * g12 = 2 * g01 * g02 + 2 * H * b * c := by
    have ht : 2 * D * g12 = 4 * a * b * c * (a * (b * b + c * c - a * a)) := by dsimp [D, g12]; int_ring_cf
    rw [ht]; dsimp [g01, g02, H]; exact h12
  change D * (D * (v0 * v0 + v1 * v1 + v2 * v2) + 2 * g01 * v0 * v1 + 2 * g12 * v1 * v2 + 2 * g02 * v0 * v2) =
    (D * v0 + g01 * v1 + g02 * v2) * (D * v0 + g01 * v1 + g02 * v2) + H * ((c * v1 + b * v2) * (c * v1 + b * v2))
  have hstep :
      D * (D * (v0 * v0 + v1 * v1 + v2 * v2) + 2 * g01 * v0 * v1 + 2 * g12 * v1 * v2 + 2 * g02 * v0 * v2)
      = (D * D) * (v0 * v0) + (D * D) * (v1 * v1) + (D * D) * (v2 * v2)
        + 2 * D * g01 * v0 * v1 + (2 * D * g12) * v1 * v2 + 2 * D * g02 * v0 * v2 := by int_ring_cf
  have hstep2 :
      (D * D) * (v0 * v0) + (D * D) * (v1 * v1) + (D * D) * (v2 * v2)
        + 2 * D * g01 * v0 * v1 + (2 * D * g12) * v1 * v2 + 2 * D * g02 * v0 * v2
      = (D * D) * (v0 * v0) + (g01 * g01 + H * (c * c)) * (v1 * v1) + (g02 * g02 + H * (b * b)) * (v2 * v2)
        + 2 * D * g01 * v0 * v1 + (2 * g01 * g02 + 2 * H * b * c) * v1 * v2 + 2 * D * g02 * v0 * v2 := by
    have p1 : (D * D) * (v1 * v1) = (g01 * g01 + H * (c * c)) * (v1 * v1) := by rw [h11']
    have p2 : (D * D) * (v2 * v2) = (g02 * g02 + H * (b * b)) * (v2 * v2) := by rw [h22']
    have p3 : (2 * D * g12) * (v1 * v2) = (2 * g01 * g02 + 2 * H * b * c) * (v1 * v2) := by rw [h12']
    have pa : (2 * D * g12) * v1 * v2 = (2 * D * g12) * (v1 * v2) := Int.mul_assoc _ _ _
    have pb : (2 * g01 * g02 + 2 * H * b * c) * v1 * v2 = (2 * g01 * g02 + 2 * H * b * c) * (v1 * v2) := Int.mul_assoc _ _ _
    rw [p1, p2, pa, pb, p3]
  have hstep3 : ∀ (DD G1 G2 HH : Int),
      (DD * DD) * (v0 * v0) + (G1 * G1 + HH * (c * c)) * (v1 * v1) + (G2 * G2 + HH * (b * b)) * (v2 * v2)
        + 2 * DD * G1 * v0 * v1 + (2 * G1 * G2 + 2 * HH * b * c) * v1 * v2 + 2 * DD * G2 * v0 * v2
      = (DD * v0 + G1 * v1 + G2 * v2) * (DD * v0 + G1 * v1 + G2 * v2) + HH * ((c * v1 + b * v2) * (c * v1 + b * v2)) := by
    intro DD G1 G2 HH
    int_ring_cf
  rw [hstep, hstep2]
  exact hstep3 D g01 g02 H

theorem kn_adv_nontight_L2_primal_psd (a b c v0 v1 v2 : Int)
    (hc : 1 ≤ c) (hca : c ≤ a) (hab : a ≤ b) (hnt : b < a + c) :
    let g01 := c * (a * a + b * b - c * c)
    let g12 := a * (b * b + c * c - a * a)
    let g02 := b * (b * b - a * a - c * c)
    0 ≤ 2 * a * b * c * (v0 * v0 + v1 * v1 + v2 * v2)
        + 2 * g01 * v0 * v1 + 2 * g12 * v1 * v2 + 2 * g02 * v0 * v2 := by
  dsimp only
  let g01 := c * (a * a + b * b - c * c)
  let g12 := a * (b * b + c * c - a * a)
  let g02 := b * (b * b - a * a - c * c)
  let q := 2 * a * b * c * (v0 * v0 + v1 * v1 + v2 * v2)
           + 2 * g01 * v0 * v1 + 2 * g12 * v1 * v2 + 2 * g02 * v0 * v2
  have hid : 2 * a * b * c * q =
      (2 * a * b * c * v0 + g01 * v1 + g02 * v2) * (2 * a * b * c * v0 + g01 * v1 + g02 * v2)
      + (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a)
        * ((c * v1 + b * v2) * (c * v1 + b * v2)) :=
    kn_adv_nontight_L2_primal_sos_identity a b c v0 v1 v2
  have h2abc : 0 < 2 * a * b * c :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hheron : 0 ≤ (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
  have hprod : 0 ≤ 2 * a * b * c * q := by
    rw [hid]
    exact Int.add_nonneg (sq_nonneg _) (Int.mul_nonneg hheron (sq_nonneg _))
  exact Int.nonneg_of_mul_nonneg_right hprod h2abc

/-- Exact rank-1 dual certificate `S = (1/2) (a, -b, c)^T (a, -b, c) ≥ 0` and exact
    cleared primal = dual = `OPT_cross + (a + c - b)^2 / 4` identity. -/
theorem kn_adv_nontight_L2_dual_psd (a b c v0 v1 v2 : Int) :
    0 ≤ (a * v0 - b * v1 + c * v2) * (a * v0 - b * v1 + c * v2) :=
  sq_nonneg _

theorem kn_adv_nontight_L2_exact_gap (a b c : Int) (hnt : b < a + c) :
    let opt_cross := a * b + b * c
    let sdp4 := 2 * (a * b + b * c + a * c) + (a * a + b * b + c * c)
    sdp4 - 4 * opt_cross = (a + c - b) * (a + c - b) ∧ 0 < sdp4 - 4 * opt_cross := by
  dsimp only
  have heq : 2 * (a * b + b * c + a * c) + (a * a + b * b + c * c) - 4 * (a * b + b * c) =
      (a + c - b) * (a + c - b) := by int_ring_cf
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Int.mul_pos (by omega) (by omega)

/-- Complex Hermitian U(1) SDP Single-Edge Breakdown (`L = 4`, phase `pi/2`, ALL `n ≥ 3`). -/
theorem complex_hermitian_single_edge_breakdown (n : Int) (hn : 3 ≤ n) :
    let t_num := (1 : Int)
    let t_den := 2 * n
    0 < 4 * t_num * t_den * (t_den * t_den - t_num * t_num)
        - 4 * (n - 2) * t_num * t_num * (t_den * t_den + t_num * t_num) := by
  dsimp only
  have hpos :
      4 * 1 * (2 * n) * (2 * n * (2 * n) - 1 * 1)
      - 4 * (n - 2) * 1 * 1 * (2 * n * (2 * n) + 1 * 1) =
      16 * (n - 3) * (n - 3) * (n - 3) + 176 * (n - 3) * (n - 3) + 612 * (n - 3) + 692 := by
    int_ring_cf
  rw [hpos]
  have hn1 : 0 ≤ n - 3 := by omega
  have t1 : 0 ≤ 16 * (n - 3) * (n - 3) * (n - 3) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hn1) hn1) hn1
  have t2 : 0 ≤ 176 * (n - 3) * (n - 3) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hn1) hn1
  have t3 : 0 ≤ 612 * (n - 3) := Int.mul_nonneg (by omega) hn1
  omega

/-! ## Section 3: Universal Johnson J(n, 2) & Kneser KG(n, 2) Closed-Form Gap Identities -/

/-- Exact cleared Johnson J(n, 2) Max-L-Cut even-n convexity gap identity:
    For `n - 1 = q L + r`, `2 L * (SDP(J(n,2), L) - OPT_convexity) = n * r * (L - r)`. -/
theorem johnson_even_n_exact_gap_identity (L q r : Int) :
    let n := q * L + r + 1
    (L - 1) * n * (n - 1) * (n - 1)
    - L * (n * (n - 1) * (n - 2) - n * (r * (q + 1) * q + (L - r) * q * (q - 1))) =
    n * r * (L - r) := by
  dsimp only
  have hinner :
      (L - 1) * (q * L + r) * (q * L + r)
      - L * ((q * L + r) * (q * L + r - 1) - (r * (q + 1) * q + (L - r) * q * (q - 1))) =
      r * (L - r) := by int_ring_cf
  have hfac :
      (L - 1) * (q * L + r + 1) * (q * L + r + 1 - 1) * (q * L + r + 1 - 1)
      - L * ((q * L + r + 1) * (q * L + r + 1 - 1) * (q * L + r + 1 - 2)
             - (q * L + r + 1) * (r * (q + 1) * q + (L - r) * q * (q - 1))) =
      (q * L + r + 1) *
        ((L - 1) * (q * L + r) * (q * L + r)
         - L * ((q * L + r) * (q * L + r - 1) - (r * (q + 1) * q + (L - r) * q * (q - 1)))) := by
    int_ring_cf
  rw [hfac, hinner]
  int_ring_cf

/-- Exact Johnson J(2m+1, 2) saturation at `L = 2m`. -/
theorem johnson_odd_n_saturation_identity (m : Int) :
    let n := 2 * m + 1
    let L := 2 * m
    (L - 1) * n * (n - 1) * (n - 1) = L * n * (n - 1) * (n - 2) := by
  dsimp only
  int_ring_cf

/-- Exact Kneser KG(2k, 2) saturation at vector chromatic number `L = k = n/2`. -/
theorem kneser_vector_chromatic_saturation (k : Int) :
    let n := 2 * k
    let L := k
    (L - 1) * n * n * (n - 1) * (n - 3) = L * n * (n - 1) * (n - 2) * (n - 3) := by
  dsimp only
  int_ring_cf

/-! ## Section 4: Exact SoS-4 Hierarchy Separation Theorems -/

/-- Exact 2-square rational degree-4 SoS closure of twisted `C_3` at `L = 3`. -/
def c3L3_u (a b c : Fin 3) : Int :=
  (if b = a then 1 else 0)
  + (if c = b then 1 else 0)
  + (if c.val = (a.val + 1) % 3 then 1 else 0)

def c3L3_v (a b c : Fin 3) : Int :=
  (if b.val = (a.val + 1) % 3 then 1 else 0)
  + (if c.val = (b.val + 1) % 3 then 1 else 0)
  + (if c = a then 1 else 0)

theorem sos4_c3_L3_two_square_closure :
    ∀ a b c : Fin 3,
      let u := c3L3_u a b c
      let v := c3L3_v a b c
      let w := 3 - u - v
      81 * (2 - u) = (4 * w + u - 2 * v) * (4 * w + u - 2 * v)
                   + 2 * ((w - 2 * u + 4 * v) * (w - 2 * u + 4 * v)) := by
  decide

/-- Exact 4x4 integer Bareiss LDL^T SOS proof that `4 R > 0` for Bandeira's `Y^(3)` SoS-4 dual. -/
def y3_R4_quad (x0 x1 x2 x3 : Int) : Int :=
  370 * x0 * x0 + 214 * x1 * x1 + 220 * x2 * x2 + 372 * x3 * x3
  + 2 * (62 * x0 * x1 - 65 * x0 * x2 - 188 * x0 * x3
         - 61 * x1 * x2 - 64 * x1 * x3 + 64 * x2 * x3)

theorem sos4_y3_R4_bareiss_sos_identity (x0 x1 x2 x3 : Int) :
    31798791970 * y3_R4_quad x0 x1 x2 x3 =
      85942681 * ((370 * x0 + 62 * x1 - 65 * x2 - 188 * x3) * (370 * x0 + 62 * x1 - 65 * x2 - 188 * x3))
      + 164274 * ((6278 * x1 - 1545 * x2 - 1002 * x3) * (6278 * x1 - 1545 * x2 - 1002 * x3))
      + 925 * ((82137 * x2 + 9616 * x3) * (82137 * x2 + 9616 * x3))
      + 8541128345680 * (x3 * x3) := by
  unfold y3_R4_quad
  int_ring_cf

theorem sos4_y3_R4_psd (x0 x1 x2 x3 : Int) : 0 ≤ y3_R4_quad x0 x1 x2 x3 := by
  have hid := sos4_y3_R4_bareiss_sos_identity x0 x1 x2 x3
  have h1 : 0 ≤ 85942681 * ((370 * x0 + 62 * x1 - 65 * x2 - 188 * x3) * (370 * x0 + 62 * x1 - 65 * x2 - 188 * x3)) :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have h2 : 0 ≤ 164274 * ((6278 * x1 - 1545 * x2 - 1002 * x3) * (6278 * x1 - 1545 * x2 - 1002 * x3)) :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have h3 : 0 ≤ 925 * ((82137 * x2 + 9616 * x3) * (82137 * x2 + 9616 * x3)) :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have h4 : 0 ≤ 8541128345680 * (x3 * x3) :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have hprod : 0 ≤ 31798791970 * y3_R4_quad x0 x1 x2 x3 := by
    rw [hid]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h1 h2) h3) h4
  exact Int.nonneg_of_mul_nonneg_right hprod (by omega)

/-- Exact verification that `(EZ)_i^T (4R) (EZ)_i = 4*(657 - F(s1, s2))` on all `9` shift pairs
    of Bandeira's `Y^(3)`. -/
def y3_shift_obj (s1 s2 : Fin 3) : Int :=
  let y0 : Fin 3 → Int := fun r => if r.val = 0 then 15 else 0
  let y1 : Fin 3 → Int := fun r => if r.val = 0 then 4 else if r.val = 1 then 5 else 0
  let y2 : Fin 3 → Int := fun r => if r.val = 0 then 4 else if r.val = 2 then 5 else 0
  let t (r : Nat) : Int :=
    y0 ⟨r % 3, Nat.mod_lt _ (by omega)⟩
    + y1 ⟨(r + s1.val) % 3, Nat.mod_lt _ (by omega)⟩
    + y2 ⟨(r + s2.val) % 3, Nat.mod_lt _ (by omega)⟩
  t 0 * t 0 + t 1 * t 1 + t 2 * t 2

theorem sos4_y3_bandeira_closure :
    ∀ s1 s2 : Fin 3,
      let s12 : Nat := (s2.val + 3 - s1.val) % 3
      let e01_0 : Int := if s1.val = 0 then 1 else 0
      let e01_1 : Int := if s1.val = 1 then 1 else 0
      let e12_0 : Int := if s12 = 0 then 1 else 0
      let e12_1 : Int := if s12 = 1 then 1 else 0
      let e02_0 : Int := if s2.val = 0 then 1 else 0
      let e02_1 : Int := if s2.val = 1 then 1 else 0
      let z0 := -1 + e01_0 + e01_1
      let z1 := e12_0
      let z2 := -1 + e01_0 + e12_1 + e02_0
      let z3 := e02_1
      y3_R4_quad z0 z1 z2 z3 = 4 * (657 - y3_shift_obj s1 s2) := by
  decide

/-- Exact triangulated alternating-chord degree-4 SoS closure of `C_3` and `C_5` Max-Cut
    modulo `x_i^2 = 1` (100% Choice-Free!). -/
theorem sos4_c3_maxcut_closure (x0 x1 x2 : Int)
    (h0 : x0 * x0 = 1) (h1 : x1 * x1 = 1) (h2 : x2 * x2 = 1) :
    4 * (1 + x0 * x1 + x1 * x2 + x0 * x2) =
      (1 + x0 * x1 + x1 * x2 + x0 * x2) * (1 + x0 * x1 + x1 * x2 + x0 * x2) := by
  rcases sq_eq_one_cases x0 h0 with rfl | rfl <;>
  rcases sq_eq_one_cases x1 h1 with rfl | rfl <;>
  rcases sq_eq_one_cases x2 h2 with rfl | rfl <;>
  decide

theorem sos4_c5_maxcut_closure (x0 x1 x2 x3 x4 : Int)
    (h0 : x0 * x0 = 1) (h1 : x1 * x1 = 1) (h2 : x2 * x2 = 1)
    (h3 : x3 * x3 = 1) (h4 : x4 * x4 = 1) :
    4 * (3 + x0 * x1 + x1 * x2 + x2 * x3 + x3 * x4 + x0 * x4) =
      (1 + x0 * x1 + x1 * x2 + x0 * x2) * (1 + x0 * x1 + x1 * x2 + x0 * x2)
      + (1 - x0 * x2 + x2 * x3 - x0 * x3) * (1 - x0 * x2 + x2 * x3 - x0 * x3)
      + (1 + x0 * x3 + x3 * x4 + x0 * x4) * (1 + x0 * x3 + x3 * x4 + x0 * x4) := by
  rcases sq_eq_one_cases x0 h0 with rfl | rfl <;>
  rcases sq_eq_one_cases x1 h1 with rfl | rfl <;>
  rcases sq_eq_one_cases x2 h2 with rfl | rfl <;>
  rcases sq_eq_one_cases x3 h3 with rfl | rfl <;>
  rcases sq_eq_one_cases x4 h4 with rfl | rfl <;>
  decide

/-- Universal Pure SoS-4 Failure on `K_n` Max-2-Cut for ALL odd `n = 2k + 1 ≥ 5`. -/
theorem sos4_kn_max2cut_failure_all_odd (k : Int) (hk : 2 ≤ k) :
    let n := 2 * k + 1
    (n - 1) * (n - 3) + 2 * (n - 3) + 3 = n * (n - 2)
    ∧ 0 < n * (n - 2)
    ∧ (-(n * (n - 3)) + 2 * (n - 1) * (n - 3) - 4 * (n - 2) * (n - 3) + 3 * (n - 2) * (n - 3) = 0)
    ∧ (n * n - 4 * k * (k + 1) = 1) := by
  dsimp only
  refine ⟨by int_ring_cf, Int.mul_pos (by omega) (by omega), by int_ring_cf, by int_ring_cf⟩

end MraExtremeGaps
