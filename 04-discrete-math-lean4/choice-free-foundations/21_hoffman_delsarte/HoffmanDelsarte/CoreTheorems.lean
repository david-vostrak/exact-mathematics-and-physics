-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  CoreTheorems.lean
  100% Axiom-Free (`0` Classical.choice, `0` propext, `0` Quot.sound, `0` sorryAx)
  Universal Constructive Theorems for:
    1. Strongly Regular Graph Hoffman-Delsarte Ratio Bound (`hoffman_srg_universal`)
    2. Exact Tightness & Neighborhood Regularity (`hoffman_srg_tightness`)
    3. Universal Girth-5 Moore Graph Closed Form & Open k=57 Moore Graph M_3250 (`hoffman_moore_girth5_universal`, `hoffman_open_moore_3250`)
    4. General Finite-Graph Hoffman-Delsarte via Exact Integer Gram + Diagonally Dominant Remainder (`hoffman_gram_dd_universal`)
    5. General Weighted Gram / Bareiss LDL^T & Symmetric Polynomial SOS (`quadForm_ldlt_nonneg`, `hoffman_poly_sos3_universal`)
    6. General Constructive Dual Lovasz theta SDP Upper Bound (`lovasz_theta_dual_sdp_universal`)
    7. Bipartite k-Regular Double-Counting Bound (`bipartite_regular_universal`)
    8. Local Non-Neighborhood Sub-SRG Lifting Theorem (`local_sub_srg_lifting_universal`)
-/

import HoffmanDelsarte.ZeroAxiomInt

namespace HoffmanDelsarte

/-! ### Part 1: Matrix Operations, Quadratic Forms, and Independent Set Indicators -/

def matVec (n : Nat) (M : Nat → Nat → Int) (x : Nat → Int) (i : Nat) : Int :=
  sumN n (fun j => M i j * x j)

def matMul (n : Nat) (A B : Nat → Nat → Int) (i j : Nat) : Int :=
  sumN n (fun t => A i t * B t j)

def quadForm (n : Nat) (M : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sumN n (fun i => x i * sumN n (fun j => M i j * x j))

def IsSymm (n : Nat) (M : Nat → Nat → Int) : Prop :=
  ∀ i, i < n → ∀ j, j < n → M i j = M j i

def IsBinaryVec (n : Nat) (x : Nat → Int) : Prop :=
  ∀ i, i < n → x i = 0 ∨ x i = 1

def IsIndepIndicator (n : Nat) (A : Nat → Nat → Int) (x : Nat → Int) : Prop :=
  IsBinaryVec n x ∧ ∀ i, i < n → ∀ j, j < n → A i j ≠ 0 → x i * x j = 0

def cardNat : Nat → (Nat → Int) → Nat
  | 0, _ => 0
  | n + 1, x => cardNat n x + (if Nat.beq (toPair (x n)).1 1 then 1 else 0)

theorem cardNat_eq_sumN {n : Nat} {x : Nat → Int} (hb : IsBinaryVec n x) :
    Int.ofNat (cardNat n x) = sumN n x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    change Int.ofNat (cardNat k x + (if Nat.beq (toPair (x k)).1 1 then 1 else 0)) =
           sumN k x + x k
    rw [z_ofNat_add, hprev]
    cases hb k (Nat.lt_succ_self k) with
    | inl h0 => rw [h0]; rfl
    | inr h1 => rw [h1]; rfl

theorem binary_sq {n : Nat} {x : Nat → Int} (hb : IsBinaryVec n x) {i : Nat} (hi : i < n) :
    x i * x i = x i := by
  cases hb i hi with
  | inl h0 => rw [h0]; rfl
  | inr h1 => rw [h1]; rfl

theorem quadForm_indep_adj_zero {n : Nat} {A : Nat → Nat → Int} {x : Nat → Int}
    (hind : IsIndepIndicator n A x) : quadForm n A x = 0 := by
  unfold quadForm
  rw [← sumN_zero n]
  apply sumN_congr
  intro i hi
  rw [← sumN_const_mul]
  rw [← sumN_zero n]
  apply sumN_congr
  intro j hj
  cases hA : zLeB (A i j) 0 && zLeB 0 (A i j) with
  | true =>
    have h0 : A i j = 0 := z_eq_of_zEqB hA
    rw [h0, z_zero_mul, z_mul_zero]
  | false =>
    have hne : A i j ≠ 0 := by
      intro h0
      rw [h0] at hA
      exact Bool.noConfusion hA
    have hxy : x i * x j = 0 := hind.2 i hi j hj hne
    calc x i * (A i j * x j)
        = (x i * A i j) * x j := (z_mul_assoc (x i) (A i j) (x j)).symm
      _ = (A i j * x i) * x j := congrArg (· * x j) (z_mul_comm (x i) (A i j))
      _ = A i j * (x i * x j) := z_mul_assoc (A i j) (x i) (x j)
      _ = A i j * 0           := congrArg (A i j * ·) hxy
      _ = 0                   := z_mul_zero (A i j)

theorem quadForm_delta_binary {n : Nat} {x : Nat → Int} (hb : IsBinaryVec n x) :
    quadForm n delta x = sumN n x := by
  unfold quadForm
  apply sumN_congr
  intro i hi
  rw [sumN_delta_right n i hi x, binary_sq hb hi]

theorem quadForm_ones (n : Nat) (x : Nat → Int) :
    quadForm n (fun _ _ => 1) x = sumN n x * sumN n x := by
  unfold quadForm
  have h1 : sumN n (fun i => x i * sumN n (fun j => 1 * x j)) =
            sumN n (fun i => x i * sumN n x) := by
    apply sumN_congr
    intro i _
    congr 1
    exact sumN_congr (fun j _ => z_one_mul (x j))
  rw [h1, sumN_mul_const]

theorem quadForm_congr {n : Nat} {M N : Nat → Nat → Int} (x : Nat → Int)
    (h : ∀ i, i < n → ∀ j, j < n → M i j = N i j) :
    quadForm n M x = quadForm n N x := by
  unfold quadForm
  apply sumN_congr
  intro i hi
  congr 1
  apply sumN_congr
  intro j hj
  rw [h i hi j hj]

theorem quadForm_add (n : Nat) (M N : Nat → Nat → Int) (x : Nat → Int) :
    quadForm n (fun i j => M i j + N i j) x = quadForm n M x + quadForm n N x := by
  unfold quadForm
  rw [← sumN_add]
  apply sumN_congr
  intro i _
  have h1 : sumN n (fun j => (M i j + N i j) * x j) =
            sumN n (fun j => M i j * x j) + sumN n (fun j => N i j * x j) := by
    rw [← sumN_add]
    apply sumN_congr
    intro j _
    exact z_add_mul (M i j) (N i j) (x j)
  rw [h1, z_mul_add]

theorem quadForm_sub (n : Nat) (M N : Nat → Nat → Int) (x : Nat → Int) :
    quadForm n (fun i j => M i j - N i j) x = quadForm n M x - quadForm n N x := by
  unfold quadForm
  rw [← sumN_sub]
  apply sumN_congr
  intro i _
  have h1 : sumN n (fun j => (M i j - N i j) * x j) =
            sumN n (fun j => M i j * x j) - sumN n (fun j => N i j * x j) := by
    rw [← sumN_sub]
    apply sumN_congr
    intro j _
    exact z_sub_mul (M i j) (N i j) (x j)
  rw [h1, z_mul_sub]

theorem quadForm_const_mul (n : Nat) (c : Int) (M : Nat → Nat → Int) (x : Nat → Int) :
    quadForm n (fun i j => c * M i j) x = c * quadForm n M x := by
  unfold quadForm
  rw [← sumN_const_mul]
  apply sumN_congr
  intro i _
  have h1 : sumN n (fun j => c * M i j * x j) = c * sumN n (fun j => M i j * x j) := by
    rw [← sumN_const_mul]
    apply sumN_congr
    intro j _
    exact z_mul_assoc c (M i j) (x j)
  rw [h1, ← z_mul_assoc, z_mul_comm (x i) c, z_mul_assoc]

/-! ### Part 2: General Positive Semidefiniteness Certificates (0 Axioms) -/

/-- `x^T (B^T B) x = ∑_{k < r} (B x)_k^2 ≥ 0` for any `r × n` matrix `B`. -/
theorem quadForm_gram_eq_norm_sq (r n : Nat) (B : Nat → Nat → Int) (x : Nat → Int) :
    quadForm n (fun i j => sumN r (fun k => B k i * B k j)) x =
    sumN r (fun k => matVec n B x k * matVec n B x k) := by
  unfold quadForm matVec
  have h1 : sumN n (fun i => x i * sumN n (fun j => sumN r (fun k => B k i * B k j) * x j)) =
            sumN n (fun i => sumN r (fun k => (B k i * x i) * sumN n (fun j => B k j * x j))) := by
    apply sumN_congr
    intro i _
    have inner1 : sumN n (fun j => sumN r (fun k => B k i * B k j) * x j) =
                  sumN r (fun k => B k i * sumN n (fun j => B k j * x j)) := by
      have step1 : sumN n (fun j => sumN r (fun k => B k i * B k j) * x j) =
                   sumN n (fun j => sumN r (fun k => B k i * (B k j * x j))) := by
        apply sumN_congr; intro j _
        rw [← sumN_mul_const]
        exact sumN_congr (fun k _ => z_mul_assoc (B k i) (B k j) (x j))
      rw [step1, sumN_swap]
      apply sumN_congr; intro k _
      exact sumN_const_mul n (B k i) (fun j => B k j * x j)
    rw [inner1, ← sumN_const_mul]
    apply sumN_congr; intro k _
    rw [← z_mul_assoc, z_mul_comm (x i) (B k i)]
  rw [h1, sumN_swap]
  apply sumN_congr
  intro k _
  rw [sumN_mul_const]

theorem quadForm_gram_nonneg (r n : Nat) (B : Nat → Nat → Int) (x : Nat → Int) :
    0 ≤ quadForm n (fun i j => sumN r (fun k => B k i * B k j)) x := by
  rw [quadForm_gram_eq_norm_sq]
  exact sumN_sq_nonneg r (fun k => matVec n B x k)

/-- Weighted Gram / Exact Bareiss `LDL^T` Positivity:
    if `M_{ij} = ∑_{k < r} w_k * B_{ki} * B_{kj}` with `w_k ≥ 0`, then `x^T M x ≥ 0`. -/
theorem quadForm_weighted_gram_eq (r n : Nat) (w : Nat → Int) (B : Nat → Nat → Int) (x : Nat → Int) :
    quadForm n (fun i j => sumN r (fun k => w k * (B k i * B k j))) x =
    sumN r (fun k => w k * (matVec n B x k * matVec n B x k)) := by
  unfold quadForm matVec
  have h1 : sumN n (fun i => x i * sumN n (fun j => sumN r (fun k => w k * (B k i * B k j)) * x j)) =
            sumN n (fun i => sumN r (fun k => (w k * (B k i * x i)) * sumN n (fun j => B k j * x j))) := by
    apply sumN_congr; intro i _
    have inner1 : sumN n (fun j => sumN r (fun k => w k * (B k i * B k j)) * x j) =
                  sumN r (fun k => (w k * B k i) * sumN n (fun j => B k j * x j)) := by
      have step1 : sumN n (fun j => sumN r (fun k => w k * (B k i * B k j)) * x j) =
                   sumN n (fun j => sumN r (fun k => (w k * B k i) * (B k j * x j))) := by
        apply sumN_congr; intro j _
        rw [← sumN_mul_const]
        apply sumN_congr; intro k _
        rw [← z_mul_assoc (w k) (B k i) (B k j), z_mul_assoc (w k * B k i) (B k j) (x j)]
      rw [step1, sumN_swap]
      apply sumN_congr; intro k _
      exact sumN_const_mul n (w k * B k i) (fun j => B k j * x j)
    rw [inner1, ← sumN_const_mul]
    apply sumN_congr; intro k _
    have hl : x i * (w k * B k i) = w k * (B k i * x i) := by
      rw [← z_mul_assoc, z_mul_comm (x i) (w k), z_mul_assoc, z_mul_comm (x i) (B k i)]
    rw [← z_mul_assoc, hl]
  rw [h1, sumN_swap]
  apply sumN_congr; intro k _
  rw [sumN_mul_const, sumN_const_mul, z_mul_assoc]

theorem quadForm_weighted_gram_nonneg {r n : Nat} {w : Nat → Int} (hw : ∀ k, k < r → 0 ≤ w k)
    (B : Nat → Nat → Int) (x : Nat → Int) :
    0 ≤ quadForm n (fun i j => sumN r (fun k => w k * (B k i * B k j))) x := by
  rw [quadForm_weighted_gram_eq]
  exact sumN_nonneg (fun k hk => z_mul_nonneg (hw k hk) (z_sq_nonneg (matVec n B x k)))

/-- For any symmetric `n × n` matrix `Q`, `x^T (Q^2) x = ∑_{k < n} (Q x)_k^2 ≥ 0`. -/
theorem quadForm_symm_sq_eq {n : Nat} {Q : Nat → Nat → Int} (hsym : IsSymm n Q) (x : Nat → Int) :
    quadForm n (matMul n Q Q) x = sumN n (fun k => matVec n Q x k * matVec n Q x k) := by
  have hc : quadForm n (matMul n Q Q) x =
            quadForm n (fun i j => sumN n (fun k => Q k i * Q k j)) x := by
    apply quadForm_congr
    intro i hi j hj
    unfold matMul
    apply sumN_congr
    intro k hk
    rw [hsym i hi k hk]
  rw [hc, quadForm_gram_eq_norm_sq]

/-- Symmetric Diagonally Dominant Matrix Positivity (Gershgorin / Sum-of-Squares):
    if `R` is symmetric and `∑_{j ≠ i} |R_{ij}| ≤ R_{ii}` for all `i < n`, then `0 ≤ x^T R x`. -/
def offDiag (R : Nat → Nat → Int) (i j : Nat) : Int :=
  if Nat.beq i j then 0 else R i j

def IsDiagDom (n : Nat) (R : Nat → Nat → Int) : Prop :=
  IsSymm n R ∧ ∀ i, i < n → sumN n (fun j => zAbs (offDiag R i j)) ≤ R i i

theorem offDiag_symm {n : Nat} {R : Nat → Nat → Int} (hsym : IsSymm n R)
    {i j : Nat} (hi : i < n) (hj : j < n) : offDiag R i j = offDiag R j i := by
  unfold offDiag
  cases h1 : Nat.beq i j with
  | true =>
    have heq := Nat.eq_of_beq_eq_true h1
    rw [heq, n_beq_refl]
  | false =>
    cases h2 : Nat.beq j i with
    | false => exact hsym i hi j hj
    | true =>
      have heq := Nat.eq_of_beq_eq_true h2
      rw [heq, n_beq_refl] at h1
      exact Bool.noConfusion h1

theorem offDiag_add_diag (R : Nat → Nat → Int) (i j : Nat) :
    R i j = R i i * delta i j + offDiag R i j := by
  unfold delta offDiag
  cases h : Nat.beq i j with
  | true =>
    have heq := Nat.eq_of_beq_eq_true h
    change R i j = R i i * 1 + 0
    rw [heq, z_mul_one, z_add_zero]
  | false =>
    change R i j = R i i * 0 + R i j
    rw [z_mul_zero, z_zero_add]

theorem quadForm_diag_dom_nonneg {n : Nat} {R : Nat → Nat → Int}
    (hdd : IsDiagDom n R) (x : Nat → Int) : 0 ≤ quadForm n R x := by
  -- Prove 0 ≤ 2 * x^T R x using the exact double-sum SOS decomposition!
  apply z_mul_pos_cancel_left (c := 2) (Nat.succ_pos 1)
  have h2 : Int.ofNat 2 * quadForm n R x =
      sumN n (fun i => Int.ofNat 2 * (R i i - sumN n (fun j => zAbs (offDiag R i j))) * (x i * x i)) +
      sumN n (fun i => sumN n (fun j =>
        zAbs (offDiag R i j) * (x i * x i) + zAbs (offDiag R i j) * (x j * x j) +
        (offDiag R i j * (x i * x j) + offDiag R i j * (x i * x j)))) := by
    -- Expand the double sum into 3 terms
    have hsplit : sumN n (fun i => sumN n (fun j =>
        zAbs (offDiag R i j) * (x i * x i) + zAbs (offDiag R i j) * (x j * x j) +
        (offDiag R i j * (x i * x j) + offDiag R i j * (x i * x j)))) =
      (sumN n (fun i => sumN n (fun j => zAbs (offDiag R i j)) * (x i * x i)) +
       sumN n (fun i => sumN n (fun j => zAbs (offDiag R i j)) * (x i * x i))) +
      Int.ofNat 2 * quadForm n (offDiag R) x := by
      have s1 : sumN n (fun i => sumN n (fun j =>
          (zAbs (offDiag R i j) * (x i * x i) + zAbs (offDiag R i j) * (x j * x j)) +
          (offDiag R i j * (x i * x j) + offDiag R i j * (x i * x j)))) =
        (sumN n (fun i => sumN n (fun j => zAbs (offDiag R i j) * (x i * x i))) +
         sumN n (fun i => sumN n (fun j => zAbs (offDiag R i j) * (x j * x j)))) +
        sumN n (fun i => sumN n (fun j => offDiag R i j * (x i * x j) + offDiag R i j * (x i * x j))) := by
        rw [← sumN_add, ← sumN_add]
        apply sumN_congr; intro i _
        rw [← sumN_add, ← sumN_add]
      rw [s1]
      -- First double sum: factor out x_i^2
      have t1 : sumN n (fun i => sumN n (fun j => zAbs (offDiag R i j) * (x i * x i))) =
                sumN n (fun i => sumN n (fun j => zAbs (offDiag R i j)) * (x i * x i)) :=
        sumN_congr (fun i _ => sumN_mul_const n (fun j => zAbs (offDiag R i j)) (x i * x i))
      -- Second double sum: swap i, j and use symmetry of offDiag R
      have t2 : sumN n (fun i => sumN n (fun j => zAbs (offDiag R i j) * (x j * x j))) =
                sumN n (fun i => sumN n (fun j => zAbs (offDiag R i j)) * (x i * x i)) := by
        rw [sumN_swap]
        apply sumN_congr; intro j hj
        rw [sumN_mul_const]
        congr 1
        exact sumN_congr (fun i hi => congrArg zAbs (offDiag_symm hdd.1 hi hj))
      -- Third double sum: equals 2 * quadForm n (offDiag R) x
      have t3 : sumN n (fun i => sumN n (fun j => offDiag R i j * (x i * x j) + offDiag R i j * (x i * x j))) =
                Int.ofNat 2 * quadForm n (offDiag R) x := by
        have htwo : ∀ a : Int, a + a = Int.ofNat 2 * a := fun a => by
          change a + a = (1 + 1) * a
          rw [z_add_mul, z_one_mul]
        unfold quadForm
        rw [← sumN_const_mul]
        apply sumN_congr; intro i _
        have hi1 : sumN n (fun j => offDiag R i j * (x i * x j) + offDiag R i j * (x i * x j)) =
                   Int.ofNat 2 * (x i * sumN n (fun j => offDiag R i j * x j)) := by
          rw [← sumN_const_mul, ← sumN_const_mul]
          apply sumN_congr; intro j _
          rw [htwo]
          congr 1
          rw [← z_mul_assoc, z_mul_comm (offDiag R i j) (x i), z_mul_assoc]
        exact hi1
      rw [t1, t2, t3]
    rw [hsplit]
    -- Combine diagonal margin sum + 2 * ∑_i (∑_j |R'_ij|) x_i^2 = 2 * ∑_i R_ii x_i^2
    have hdiag : sumN n (fun i => Int.ofNat 2 * (R i i - sumN n (fun j => zAbs (offDiag R i j))) * (x i * x i)) +
        (sumN n (fun i => sumN n (fun j => zAbs (offDiag R i j)) * (x i * x i)) +
         sumN n (fun i => sumN n (fun j => zAbs (offDiag R i j)) * (x i * x i))) =
        Int.ofNat 2 * sumN n (fun i => R i i * (x i * x i)) := by
      have htwo : ∀ a : Int, a + a = Int.ofNat 2 * a := fun a => by
        change a + a = (1 + 1) * a
        rw [z_add_mul, z_one_mul]
      rw [htwo (sumN n (fun i => sumN n (fun j => zAbs (offDiag R i j)) * (x i * x i))),
          ← sumN_const_mul, ← sumN_const_mul, ← sumN_add]
      apply sumN_congr; intro i _
      let s := sumN n (fun j => zAbs (offDiag R i j))
      calc Int.ofNat 2 * (R i i - s) * (x i * x i) + Int.ofNat 2 * (s * (x i * x i))
          = Int.ofNat 2 * ((R i i - s) * (x i * x i)) + Int.ofNat 2 * (s * (x i * x i)) :=
              congrArg (· + _) (z_mul_assoc _ _ _)
        _ = Int.ofNat 2 * ((R i i - s) * (x i * x i) + s * (x i * x i)) := (z_mul_add _ _ _).symm
        _ = Int.ofNat 2 * (((R i i - s) + s) * (x i * x i)) := congrArg (Int.ofNat 2 * ·) (z_add_mul _ _ _).symm
        _ = Int.ofNat 2 * (R i i * (x i * x i)) := by
              have hc : (R i i - s) + s = R i i := by
                rw [z_sub_eq, z_add_assoc, z_neg_add, z_add_zero]
              rw [hc]
    rw [← z_add_assoc, hdiag, ← z_mul_add]
    congr 1
    -- Finally, quadForm n R x = ∑_i R_ii x_i^2 + quadForm n (offDiag R) x
    have hR : quadForm n R x = quadForm n (fun i j => R i i * delta i j + offDiag R i j) x :=
      quadForm_congr x (fun i _ j _ => offDiag_add_diag R i j)
    rw [hR, quadForm_add]
    congr 1
    unfold quadForm
    apply sumN_congr; intro i hi
    have hinner : sumN n (fun j => R i i * delta i j * x j) = R i i * x i := by
      have hstep : sumN n (fun j => R i i * delta i j * x j) =
                   R i i * sumN n (fun j => delta i j * x j) := by
        rw [← sumN_const_mul]
        exact sumN_congr (fun j _ => z_mul_assoc (R i i) (delta i j) (x j))
      rw [hstep, sumN_delta_right n i hi x]
    rw [hinner, ← z_mul_assoc, z_mul_comm (x i) (R i i), z_mul_assoc]
  rw [h2]
  apply z_nonneg_add
  · apply sumN_nonneg; intro i hi
    apply z_mul_nonneg
    · exact z_mul_nonneg (z_ofNat_nonneg 2) (z_sub_nonneg_of_le (hdd.2 i hi))
    · exact z_sq_nonneg (x i)
  · apply sumN_nonneg; intro i _
    apply sumN_nonneg; intro j _
    exact z_dd_pair_nonneg (offDiag R i j) (x i) (x j)

/-! ### Part 3: THEOREM 1 & 2 — Universal SRG Hoffman-Delsarte & Exact Tightness -/

structure IsSRG (n k lam mu : Nat) (A : Nat → Nat → Int) : Prop where
  symm : IsSymm n A
  reg  : ∀ i, i < n → sumN n (fun j => A i j) = Int.ofNat k
  srgEq : ∀ i, i < n → ∀ j, j < n →
    matMul n A A i j =
      (Int.ofNat k - Int.ofNat mu) * delta i j +
      (Int.ofNat lam - Int.ofNat mu) * A i j +
      Int.ofNat mu

def srgQ (n k s : Nat) (A : Nat → Nat → Int) (i j : Nat) : Int :=
  Int.ofNat n * (A i j + Int.ofNat s * delta i j) - Int.ofNat (k + s)

theorem srgQ_symm {n k lam mu s : Nat} {A : Nat → Nat → Int} (h : IsSRG n k lam mu A) :
    IsSymm n (srgQ n k s A) := by
  intro i hi j hj
  unfold srgQ
  rw [h.symm i hi j hj, delta_symm i j]

/-- Key Exact Algebraic Identity for ALL Strongly Regular Graphs:
    `Q^2 = n * (r + s) * Q` where `Q = n*(A + s*I) - (k + s)*J`. -/
theorem srgQ_sq_eq {n k lam mu r s : Nat} {A : Nat → Nat → Int}
    (h : IsSRG n k lam mu A)
    (hdiff : Int.ofNat r - Int.ofNat s = Int.ofNat lam - Int.ofNat mu)
    (hprod : Int.ofNat r * Int.ofNat s = Int.ofNat k - Int.ofNat mu)
    (hmu   : Int.ofNat mu * Int.ofNat n = (Int.ofNat k - Int.ofNat r) * Int.ofNat (k + s))
    (i j : Nat) (hi : i < n) (hj : j < n) :
    matMul n (srgQ n k s A) (srgQ n k s A) i j =
      Int.ofNat (n * (r + s)) * srgQ n k s A i j := by
  let N := Int.ofNat n
  let K := Int.ofNat k
  let S := Int.ofNat s
  let R := Int.ofNat r
  let KS := Int.ofNat (k + s)
  let RS := Int.ofNat (r + s)
  have hKS : KS = K + S := rfl
  have hRS : RS = R + S := rfl
  -- Define P i t = A i t + S * delta i t
  let P : Nat → Nat → Int := fun a b => A a b + S * delta a b
  have hP_row : ∀ a, a < n → sumN n (fun t => P a t) = KS := by
    intro a ha
    change sumN n (fun t => A a t + S * delta a t) = KS
    rw [sumN_add, h.reg a ha, sumN_const_mul]
    have hd : sumN n (fun t => delta a t) = 1 := by
      have h1 : sumN n (fun t => delta a t) = sumN n (fun t => delta a t * 1) :=
        sumN_congr (fun t _ => (z_mul_one _).symm)
      rw [h1, sumN_delta_right n a ha (fun _ => 1)]
    rw [hd, z_mul_one, hKS]
  have hP_col : ∀ b, b < n → sumN n (fun t => P t b) = KS := by
    intro b hb
    have hc : sumN n (fun t => P t b) = sumN n (fun t => P b t) := by
      apply sumN_congr; intro t ht
      change A t b + S * delta t b = A b t + S * delta b t
      rw [h.symm t ht b hb, delta_symm t b]
    exact hc.trans (hP_row b hb)
  -- Expand matMul Q Q = N^2 * (P^2) - 2*N*KS*KS + N*KS^2 = N^2 * (P^2) - N*KS^2
  have hQ_mul : matMul n (srgQ n k s A) (srgQ n k s A) i j =
      N * N * matMul n P P i j - N * (KS * KS) := by
    unfold matMul srgQ
    have hexp : ∀ t, (N * P i t - KS) * (N * P t j - KS) =
        N * N * (P i t * P t j) - (N * KS) * P i t - (N * KS) * P t j + KS * KS := by
      intro t
      rw [z_sub_mul, z_mul_sub, z_mul_sub]
      have a1 : N * P i t * (N * P t j) = N * N * (P i t * P t j) := by
        rw [z_mul_assoc, ← z_mul_assoc (P i t) N (P t j), z_mul_comm (P i t) N,
            z_mul_assoc N (P i t) (P t j), ← z_mul_assoc]
      have a2 : N * P i t * KS = N * KS * P i t := by
        rw [z_mul_assoc, z_mul_comm (P i t) KS, ← z_mul_assoc]
      have a3 : KS * (N * P t j) = N * KS * P t j := by
        rw [← z_mul_assoc, z_mul_comm KS N]
      rw [a1, a2, a3, z_sub_eq, z_sub_eq, z_sub_eq, z_sub_eq,
          z_neg_add_distrib, z_neg_neg, ← z_add_assoc]
    have hsum := sumN_congr (n := n) (fun t _ => hexp t)
    rw [hsum, sumN_add, sumN_sub, sumN_sub, sumN_const_mul, sumN_const_mul, sumN_const_mul,
        sumN_const, hP_row i hi, hP_col j hj]
    have hnk : N * KS * KS = N * (KS * KS) := z_mul_assoc N KS KS
    change (N * N * sumN n fun t => P i t * P t j) - N * KS * KS - N * KS * KS + N * (KS * KS) =
           (N * N * sumN n fun t => P i t * P t j) - N * (KS * KS)
    rw [hnk, z_sub_eq, z_sub_eq, z_add_assoc, z_neg_add, z_add_zero]
  -- Now expand P^2 = (R + S) * P + mu
  have hP2 : matMul n P P i j = RS * P i j + Int.ofNat mu := by
    unfold matMul
    have hexp : ∀ t, P i t * P t j =
        A i t * A t j + S * (A i t * delta t j) + S * (delta i t * A t j) + S * S * (delta i t * delta t j) := by
      intro t
      change (A i t + S * delta i t) * (A t j + S * delta t j) = _
      rw [z_add_mul, z_mul_add, z_mul_add]
      have c1 : A i t * (S * delta t j) = S * (A i t * delta t j) := by
        rw [← z_mul_assoc, z_mul_comm (A i t) S, z_mul_assoc]
      have c2 : S * delta i t * A t j = S * (delta i t * A t j) := z_mul_assoc S (delta i t) (A t j)
      have c3 : S * delta i t * (S * delta t j) = S * S * (delta i t * delta t j) := by
        rw [z_mul_assoc, ← z_mul_assoc (delta i t) S (delta t j), z_mul_comm (delta i t) S,
            z_mul_assoc S (delta i t) (delta t j), ← z_mul_assoc]
      rw [c1, c2, c3, ← z_add_assoc]
    rw [sumN_congr (fun t _ => hexp t), sumN_add, sumN_add, sumN_add,
        sumN_const_mul, sumN_const_mul, sumN_const_mul]
    have hA2 := h.srgEq i hi j hj
    unfold matMul at hA2
    rw [hA2, ← hprod, ← hdiff]
    rw [sumN_mul_delta n j hj (fun t => A i t),
        sumN_delta_right n i hi (fun t => A t j),
        sumN_delta_right n i hi (fun t => delta t j)]
    have h1 : (R - S) * A i j + S * A i j + S * A i j = (R + S) * A i j := by
      rw [← z_add_mul, ← z_add_mul, z_sub_eq, z_add_assoc R (-S) S, z_neg_add, z_add_zero]
    have h2 : R * S * delta i j + S * S * delta i j = (R + S) * (S * delta i j) := by
      rw [← z_add_mul, ← z_add_mul, z_mul_assoc]
    -- Rearrange LHS cleanly
    let d := delta i j
    let a := A i j
    let m := Int.ofNat mu
    change (((R * S * d + (R - S) * a) + m) + S * a + S * a) + S * S * d = RS * (a + S * d) + m
    rw [hRS, z_mul_add, ← h1, ← h2]
    -- Both sides are sums of the same 6 terms!
    rw [z_add_comm (R * S * d + (R - S) * a) m]
    rw [z_add_assoc m (R * S * d + (R - S) * a) (S * a)]
    rw [z_add_assoc m ((R * S * d + (R - S) * a) + S * a) (S * a)]
    rw [z_add_assoc m (((R * S * d + (R - S) * a) + S * a) + S * a) (S * S * d)]
    rw [z_add_comm m]
    congr 1
    rw [z_add_assoc (R * S * d) ((R - S) * a) (S * a)]
    rw [z_add_assoc (R * S * d) ((R - S) * a + S * a) (S * a)]
    rw [z_add_comm (R * S * d)]
    rw [z_add_assoc (((R - S) * a + S * a) + S * a) (R * S * d) (S * S * d)]
  -- Substitute hP2 into hQ_mul and apply hmu : mu * N = (K - R) * KS
  rw [hQ_mul, hP2, z_mul_add]
  change N * N * (RS * P i j) + N * N * Int.ofNat mu - N * (KS * KS) =
         Int.ofNat (n * (r + s)) * (N * P i j - KS)
  have hL1 : N * N * (RS * P i j) = (N * RS) * (N * P i j) := by
    rw [z_mul_assoc N N (RS * P i j), ← z_mul_assoc N RS (P i j), z_mul_comm N RS,
        z_mul_assoc RS N (P i j), ← z_mul_assoc N RS (N * P i j), z_mul_comm N RS]
  have hL2 : N * N * Int.ofNat mu - N * (KS * KS) = -((N * RS) * KS) := by
    have hm1 : N * N * Int.ofNat mu = N * (Int.ofNat mu * N) := by
      rw [z_mul_assoc, z_mul_comm N (Int.ofNat mu)]
    rw [hm1, hmu, ← z_mul_assoc N (K - R) KS, ← z_mul_assoc N KS KS, ← z_sub_mul, ← z_mul_sub]
    have hk : (K - R) - KS = -RS := by
      rw [hKS, hRS, z_sub_eq, z_sub_eq, z_neg_add_distrib, z_add_comm (-K) (-S),
          ← z_add_assoc, z_add_comm (K + -R) (-S)]
      rw [z_add_assoc (-S) (K + -R) (-K)]
      rw [z_add_comm K (-R), z_add_assoc (-R) K (-K), z_add_neg, z_add_zero]
      rw [z_neg_add_distrib, z_add_comm (-R) (-S)]
    rw [hk, z_mul_neg, z_neg_mul]
  rw [z_ofNat_mul, z_mul_sub]
  change N * N * (RS * P i j) + N * N * Int.ofNat mu - N * (KS * KS) =
         N * RS * (N * P i j) - N * RS * KS
  rw [hL1, z_sub_eq, z_add_assoc, ← z_sub_eq, hL2, ← z_sub_eq]

/-- **THEOREM 1 (Universal Constructive Hoffman-Delsarte Ratio Bound for ALL SRGs)**:
    For ANY strongly regular graph `srg(n, k, lam, mu)` with eigenvalue parameters `(r, s)`
    (`n > 0`, `r + s > 0`), EVERY independent set `S` satisfies `(k + s) * |S| ≤ n * s`. -/
theorem hoffman_srg_quadForm_nonneg {n k lam mu r s : Nat} {A : Nat → Nat → Int}
    (h : IsSRG n k lam mu A)
    (hn : 0 < n) (hrs : 0 < r + s)
    (hdiff : Int.ofNat r - Int.ofNat s = Int.ofNat lam - Int.ofNat mu)
    (hprod : Int.ofNat r * Int.ofNat s = Int.ofNat k - Int.ofNat mu)
    (hmu   : Int.ofNat mu * Int.ofNat n = (Int.ofNat k - Int.ofNat r) * Int.ofNat (k + s))
    (x : Nat → Int) :
    0 ≤ quadForm n (srgQ n k s A) x := by
  apply z_mul_pos_cancel_left (c := n * (r + s)) (Nat.mul_pos hn hrs)
  have h1 : Int.ofNat (n * (r + s)) * quadForm n (srgQ n k s A) x =
            quadForm n (matMul n (srgQ n k s A) (srgQ n k s A)) x := by
    rw [← quadForm_const_mul]
    exact (quadForm_congr x (fun i hi j hj => srgQ_sq_eq h hdiff hprod hmu i j hi hj)).symm
  rw [h1, quadForm_symm_sq_eq (srgQ_symm h) x]
  exact sumN_sq_nonneg n (fun t => matVec n (srgQ n k s A) x t)

theorem quadForm_srgQ_indep {n k s : Nat} {A : Nat → Nat → Int} {x : Nat → Int}
    (hind : IsIndepIndicator n A x) :
    quadForm n (srgQ n k s A) x =
      Int.ofNat (n * s * cardNat n x) - Int.ofNat ((k + s) * cardNat n x * cardNat n x) := by
  unfold srgQ
  have h1 : quadForm n (fun i j => Int.ofNat n * (A i j + Int.ofNat s * delta i j) - Int.ofNat (k + s)) x =
            quadForm n (fun i j => Int.ofNat n * (A i j + Int.ofNat s * delta i j)) x -
            quadForm n (fun _ _ => Int.ofNat (k + s) * 1) x := by
    have hsub := quadForm_sub n
      (fun i j => Int.ofNat n * (A i j + Int.ofNat s * delta i j))
      (fun _ _ => Int.ofNat (k + s) * 1) x
    rw [← hsub]
    apply quadForm_congr; intro i _ j _
    rw [z_mul_one]
  rw [h1, quadForm_const_mul, quadForm_add, quadForm_indep_adj_zero hind, z_zero_add,
      quadForm_const_mul, quadForm_delta_binary hind.1, quadForm_const_mul, quadForm_ones,
      ← cardNat_eq_sumN hind.1]
  rw [← z_mul_assoc, ← z_ofNat_mul, ← z_ofNat_mul, ← z_mul_assoc, ← z_ofNat_mul, ← z_ofNat_mul]

theorem hoffman_srg_universal {n k lam mu r s : Nat} {A : Nat → Nat → Int}
    (h : IsSRG n k lam mu A)
    (hn : 0 < n) (hrs : 0 < r + s)
    (hdiff : Int.ofNat r - Int.ofNat s = Int.ofNat lam - Int.ofNat mu)
    (hprod : Int.ofNat r * Int.ofNat s = Int.ofNat k - Int.ofNat mu)
    (hmu   : Int.ofNat mu * Int.ofNat n = (Int.ofNat k - Int.ofNat r) * Int.ofNat (k + s))
    {x : Nat → Int} (hind : IsIndepIndicator n A x) :
    (k + s) * cardNat n x ≤ n * s := by
  cases hm : cardNat n x with
  | zero => exact Nat.zero_le (n * s)
  | succ m' =>
    have hnn := hoffman_srg_quadForm_nonneg h hn hrs hdiff hprod hmu x
    rw [quadForm_srgQ_indep hind, hm] at hnn
    have hle : Int.ofNat ((k + s) * (m' + 1) * (m' + 1)) ≤ Int.ofNat (n * s * (m' + 1)) :=
      z_le_of_sub_nonneg hnn
    have hnat : (k + s) * (m' + 1) * (m' + 1) ≤ n * s * (m' + 1) := z_le_of_ofNat_le hle
    have hcomm : (m' + 1) * ((k + s) * (m' + 1)) ≤ (m' + 1) * (n * s) := by
      rw [Nat.mul_comm (m' + 1) ((k + s) * (m' + 1)), Nat.mul_comm (m' + 1) (n * s)]
      exact hnat
    exact n_mul_pos_cancel_left (Nat.succ_pos m') hcomm

/-- **THEOREM 2 (Exact Tightness & Neighborhood Regularity Characterization)**:
    If an independent set `S` attains the Hoffman-Delsarte bound `(k + s) * |S| = n * s`,
    then EVERY vertex `i < n` outside `S` (`x i = 0`) has EXACTLY `s` neighbors in `S`
    (and every `i ∈ S` has `0` neighbors in `S`)! -/
theorem hoffman_srg_tightness {n k lam mu r s : Nat} {A : Nat → Nat → Int}
    (h : IsSRG n k lam mu A)
    (hn : 0 < n) (_hrs : 0 < r + s)
    (hdiff : Int.ofNat r - Int.ofNat s = Int.ofNat lam - Int.ofNat mu)
    (hprod : Int.ofNat r * Int.ofNat s = Int.ofNat k - Int.ofNat mu)
    (hmu   : Int.ofNat mu * Int.ofNat n = (Int.ofNat k - Int.ofNat r) * Int.ofNat (k + s))
    {x : Nat → Int} (hind : IsIndepIndicator n A x)
    (htight : (k + s) * cardNat n x = n * s) :
    ∀ i, i < n → sumN n (fun j => A i j * x j) + Int.ofNat s * x i = Int.ofNat s := by
  have hq0 : quadForm n (srgQ n k s A) x = 0 := by
    rw [quadForm_srgQ_indep hind, htight, z_sub_self]
  have hnorm0 : sumN n (fun t => matVec n (srgQ n k s A) x t * matVec n (srgQ n k s A) x t) = 0 := by
    rw [← quadForm_symm_sq_eq (srgQ_symm h) x]
    have h1 : quadForm n (matMul n (srgQ n k s A) (srgQ n k s A)) x =
              Int.ofNat (n * (r + s)) * quadForm n (srgQ n k s A) x := by
      rw [← quadForm_const_mul]
      exact quadForm_congr x (fun i hi j hj => srgQ_sq_eq h hdiff hprod hmu i j hi hj)
    rw [h1, hq0, z_mul_zero]
  intro i hi
  have hQx0 : matVec n (srgQ n k s A) x i = 0 := sumN_sq_eq_zero hnorm0 i hi
  unfold matVec srgQ at hQx0
  -- Expand matVec Q x i = n * (Ax_i + s * x_i) - (k + s) * |S| = n * (Ax_i + s * x_i - s) = 0
  have hexp : sumN n (fun j => (Int.ofNat n * (A i j + Int.ofNat s * delta i j) - Int.ofNat (k + s)) * x j) =
      Int.ofNat n * ((sumN n (fun j => A i j * x j) + Int.ofNat s * x i) - Int.ofNat s) := by
    have s1 : sumN n (fun j => (Int.ofNat n * (A i j + Int.ofNat s * delta i j) - Int.ofNat (k + s)) * x j) =
              sumN n (fun j => Int.ofNat n * (A i j * x j) + Int.ofNat n * (Int.ofNat s * (delta i j * x j))) -
              sumN n (fun j => Int.ofNat (k + s) * x j) := by
      rw [← sumN_sub]
      apply sumN_congr; intro j _
      rw [z_sub_mul, z_mul_add, z_add_mul, z_mul_assoc, z_mul_assoc, z_mul_assoc]
    rw [s1, sumN_add, sumN_const_mul, sumN_const_mul, sumN_const_mul, sumN_const_mul,
        sumN_delta_right n i hi x, ← cardNat_eq_sumN hind.1, ← z_ofNat_mul, htight, z_ofNat_mul]
    rw [← z_mul_add, ← z_mul_sub]
  rw [hexp] at hQx0
  exact z_eq_of_sub_eq_zero (z_mul_pos_eq_zero_right hn hQx0)

theorem hoffman_srg_tightness_outside {n k lam mu r s : Nat} {A : Nat → Nat → Int}
    (h : IsSRG n k lam mu A) (hn : 0 < n) (hrs : 0 < r + s)
    (hdiff : Int.ofNat r - Int.ofNat s = Int.ofNat lam - Int.ofNat mu)
    (hprod : Int.ofNat r * Int.ofNat s = Int.ofNat k - Int.ofNat mu)
    (hmu   : Int.ofNat mu * Int.ofNat n = (Int.ofNat k - Int.ofNat r) * Int.ofNat (k + s))
    {x : Nat → Int} (hind : IsIndepIndicator n A x)
    (htight : (k + s) * cardNat n x = n * s)
    {i : Nat} (hi : i < n) (hout : x i = 0) :
    sumN n (fun j => A i j * x j) = Int.ofNat s := by
  have heq := hoffman_srg_tightness h hn hrs hdiff hprod hmu hind htight i hi
  rw [hout, z_mul_zero, z_add_zero] at heq
  exact heq

/-! ### Part 4: THEOREM 3 — Universal Girth-5 Moore Graph Closed Form & Open M_3250 -/

/-- **THEOREM 3 (Universal Parametric Hoffman-Delsarte for ALL Girth-5 Moore Graphs)**:
    For ANY girth-5 Moore graph `srg(k^2 + 1, k, 0, 1)` with integer parameter `s ≥ 1`
    (`k = s^2 - s + 1 = s*(s-1) + 1`, `r = s - 1`, `n = k^2 + 1`),
    EVERY independent set `S` satisfies the exact closed-form polynomial bound:
      `|S| ≤ s * ((s - 1)^2 + 1) = s * (s^2 - 2s + 2)`!
    (Covers Petersen `s=2 -> 4`, Hoffman-Singleton `s=3 -> 15`, Open Moore M_3250 `s=8 -> 400`!) -/
theorem hoffman_moore_girth5_universal (m : Nat) {A : Nat → Nat → Int}
    (h : IsSRG ((m * (m + 1) + 1) * (m * (m + 1) + 1) + 1) (m * (m + 1) + 1) 0 1 A)
    {x : Nat → Int} (hind : IsIndepIndicator ((m * (m + 1) + 1) * (m * (m + 1) + 1) + 1) A x) :
    cardNat ((m * (m + 1) + 1) * (m * (m + 1) + 1) + 1) x ≤ (m + 1) * (m * m + 1) := by
  -- Here s = m + 1, r = m, k = m*(m+1) + 1 = s^2 - s + 1, n = k^2 + 1
  let s := m + 1
  let r := m
  let k := m * (m + 1) + 1
  let n := k * k + 1
  have hdiff : Int.ofNat r - Int.ofNat s = Int.ofNat 0 - Int.ofNat 1 := by
    change Int.ofNat m - Int.ofNat (m + 1) = Int.ofNat 0 - Int.ofNat 1
    rw [z_ofNat_add, z_sub_eq, z_neg_add_distrib, ← z_add_assoc, z_add_neg, z_zero_add, z_sub_eq]
    exact (z_zero_add (-Int.ofNat 1)).symm
  have hprod : Int.ofNat r * Int.ofNat s = Int.ofNat k - Int.ofNat 1 := by
    change Int.ofNat m * Int.ofNat (m + 1) = Int.ofNat (m * (m + 1) + 1) - Int.ofNat 1
    rw [z_ofNat_add (m * (m + 1)) 1, z_sub_eq, z_add_assoc, z_add_neg, z_add_zero, z_ofNat_mul]
  -- Check k + s = s^2 + 1 = (m+1)*(m+1) + 1 and n = (k + s) * (m*m + 1)!
  have hks_eq : k + s = (m + 1) * (m + 1) + 1 := by
    change (m * (m + 1) + 1) + (m + 1) = (m + 1) * (m + 1) + 1
    have h1 : (m + 1) * (m + 1) = m * (m + 1) + (m + 1) := by
      rw [n_right_distrib, Nat.one_mul]
    rw [h1, Nat.add_assoc, Nat.add_comm 1 (m + 1), ← Nat.add_assoc]
  have hn_factor : n = (k + s) * (m * m + 1) := by
    rw [hks_eq]
    have hk2 : k = m * m + m + 1 := by
      change m * (m + 1) + 1 = m * m + m + 1
      rw [Nat.left_distrib, Nat.mul_one]
    have hk_alt : k = (m * m + 1) + m := by
      rw [hk2, Nat.add_assoc, Nat.add_comm m 1, ← Nat.add_assoc]
    let u := m * m + 1
    have hn_eq : k * k + 1 = u * u + u * m + u * m + u := by
      have hkm : (u + m) * (u + m) = u * u + u * m + u * m + m * m := by
        rw [n_right_distrib u m (u + m), Nat.left_distrib u u m, Nat.left_distrib m u m,
            Nat.mul_comm m u, ← Nat.add_assoc (u * u + u * m) (u * m) (m * m)]
      have hkk : k * k = (u + m) * (u + m) := by rw [hk_alt]
      rw [hkk, hkm, Nat.add_assoc (u * u + u * m + u * m) (m * m) 1]
    have hmul : ((m + 1) * (m + 1) + 1) * u = (u + m + m + 1) * u := by
      congr 1
      rw [n_right_distrib, Nat.left_distrib, Nat.mul_one, Nat.one_mul]
      change m * m + m + (m + 1) + 1 = (m * m + 1) + m + m + 1
      rw [Nat.add_assoc (m * m) m (m + 1), ← Nat.add_assoc m m 1,
          Nat.add_comm (m + m) 1, ← Nat.add_assoc (m * m) 1 (m + m), ← Nat.add_assoc (m * m + 1) m m]
    rw [hmul, n_right_distrib, n_right_distrib, n_right_distrib, Nat.one_mul, Nat.mul_comm m u]
    exact hn_eq
  -- Check hmu: 1 * n = (k - r) * (k + s), since k - r = m*m + 1!
  have hkr : Int.ofNat k - Int.ofNat r = Int.ofNat (m * m + 1) := by
    change Int.ofNat (m * (m + 1) + 1) - Int.ofNat m = Int.ofNat (m * m + 1)
    have hk3 : m * (m + 1) + 1 = (m * m + 1) + m := by
      rw [Nat.left_distrib, Nat.mul_one, Nat.add_assoc, Nat.add_comm m 1, ← Nat.add_assoc]
    rw [hk3, z_ofNat_add, z_sub_eq, z_add_assoc, z_add_neg, z_add_zero]
  have hmu : Int.ofNat 1 * Int.ofNat n = (Int.ofNat k - Int.ofNat r) * Int.ofNat (k + s) := by
    rw [hkr, ← z_ofNat_mul, Nat.one_mul, ← z_ofNat_mul, Nat.mul_comm (m * m + 1) (k + s), hn_factor]
  have hbound : (k + s) * cardNat n x ≤ n * s :=
    hoffman_srg_universal h (Nat.succ_pos (k * k)) (Nat.succ_pos (r + m)) hdiff hprod hmu hind
  have hbound2 : (k + s) * cardNat n x ≤ (k + s) * ((m * m + 1) * s) := by
    have hrhs : n * s = (k + s) * ((m * m + 1) * s) := by
      rw [hn_factor, n_mul_assoc]
    exact hrhs ▸ hbound
  have hks_pos : 0 < k + s := Nat.succ_pos (k + m)
  have hle : cardNat n x ≤ (m * m + 1) * s := n_mul_pos_cancel_left hks_pos hbound2
  rw [Nat.mul_comm (m * m + 1) s] at hle
  exact hle

/-- **COROLLARY (Open k=57 Moore Graph `M_3250 = srg(3250, 57, 0, 1)`)**:
    IF a Moore graph of valency 57 and girth 5 exists, EVERY independent set has size `≤ 400`! -/
theorem hoffman_open_moore_3250 {A : Nat → Nat → Int} (h : IsSRG 3250 57 0 1 A)
    {x : Nat → Int} (hind : IsIndepIndicator 3250 A x) :
    cardNat 3250 x ≤ 400 :=
  hoffman_moore_girth5_universal 7 h hind

/-! ### Part 5: THEOREM 4 & 5 — General Gram + DD, Bareiss LDL^T, and Polynomial SOS Bounds -/

/-- **THEOREM 4 (General Finite-Graph Hoffman-Delsarte via Exact Integer Gram + DD Remainder)**:
    If `D > 0` and `D^2 * (a*A + b*I - c*J) = U^T U + R` with `R` symmetric diagonally dominant,
    then for EVERY independent set `S`, `c * |S| ≤ b`! -/
theorem hoffman_gram_dd_universal {n r D a b c : Nat} {A U R : Nat → Nat → Int}
    (hD : 0 < D)
    (hDD : IsDiagDom n R)
    (hEq : ∀ i, i < n → ∀ j, j < n →
      Int.ofNat (D * D) * (Int.ofNat a * A i j + Int.ofNat b * delta i j - Int.ofNat c) =
      sumN r (fun t => U t i * U t j) + R i j)
    {x : Nat → Int} (hind : IsIndepIndicator n A x) :
    c * cardNat n x ≤ b := by
  let M : Nat → Nat → Int := fun i j => Int.ofNat a * A i j + Int.ofNat b * delta i j - Int.ofNat c
  have hMnn : 0 ≤ quadForm n M x := by
    apply z_mul_pos_cancel_left (c := D * D) (Nat.mul_pos hD hD)
    rw [← quadForm_const_mul, quadForm_congr x hEq, quadForm_add]
    exact z_nonneg_add (quadForm_gram_nonneg r n U x) (quadForm_diag_dom_nonneg hDD x)
  have hMval : quadForm n M x =
      Int.ofNat (b * cardNat n x) - Int.ofNat (c * cardNat n x * cardNat n x) := by
    have h1 : quadForm n M x =
              quadForm n (fun i j => Int.ofNat a * A i j + Int.ofNat b * delta i j) x -
              quadForm n (fun _ _ => Int.ofNat c * 1) x := by
      rw [← quadForm_sub]
      exact quadForm_congr x (fun i _ j _ => by change _ = _ - Int.ofNat c * 1; rw [z_mul_one])
    rw [h1, quadForm_add, quadForm_const_mul, quadForm_indep_adj_zero hind, z_mul_zero, z_zero_add,
        quadForm_const_mul, quadForm_delta_binary hind.1, quadForm_const_mul, quadForm_ones,
        ← cardNat_eq_sumN hind.1, ← z_ofNat_mul, ← z_mul_assoc, ← z_ofNat_mul, ← z_ofNat_mul]
  cases hm : cardNat n x with
  | zero => exact Nat.zero_le b
  | succ m' =>
    rw [hMval, hm] at hMnn
    have hnat : c * (m' + 1) * (m' + 1) ≤ b * (m' + 1) :=
      z_le_of_ofNat_le (z_le_of_sub_nonneg hMnn)
    have hcomm : (m' + 1) * (c * (m' + 1)) ≤ (m' + 1) * b := by
      rw [Nat.mul_comm (m' + 1) (c * (m' + 1)), Nat.mul_comm (m' + 1) b]
      exact hnat
    exact n_mul_pos_cancel_left (Nat.succ_pos m') hcomm

/-- **THEOREM 5a (General Weighted Gram / Exact Integer Bareiss `LDL^T` Hoffman Bound)**:
    If `D > 0` and `D * (a*A + b*I - c*J) = L * diag(w) * L^T` with `w ≥ 0`,
    then for EVERY independent set `S`, `c * |S| ≤ b`. -/
theorem hoffman_ldlt_universal {n r D a b c : Nat} {w : Nat → Int} {A B : Nat → Nat → Int}
    (hD : 0 < D) (hw : ∀ k, k < r → 0 ≤ w k)
    (hEq : ∀ i, i < n → ∀ j, j < n →
      Int.ofNat D * (Int.ofNat a * A i j + Int.ofNat b * delta i j - Int.ofNat c) =
      sumN r (fun k => w k * (B k i * B k j)))
    {x : Nat → Int} (hind : IsIndepIndicator n A x) :
    c * cardNat n x ≤ b := by
  let M : Nat → Nat → Int := fun i j => Int.ofNat a * A i j + Int.ofNat b * delta i j - Int.ofNat c
  have hMnn : 0 ≤ quadForm n M x := by
    apply z_mul_pos_cancel_left (c := D) hD
    rw [← quadForm_const_mul, quadForm_congr x hEq]
    exact quadForm_weighted_gram_nonneg hw B x
  have hMval : quadForm n M x =
      Int.ofNat (b * cardNat n x) - Int.ofNat (c * cardNat n x * cardNat n x) := by
    have h1 : quadForm n M x =
              quadForm n (fun i j => Int.ofNat a * A i j + Int.ofNat b * delta i j) x -
              quadForm n (fun _ _ => Int.ofNat c * 1) x := by
      rw [← quadForm_sub]
      exact quadForm_congr x (fun i _ j _ => by change _ = _ - Int.ofNat c * 1; rw [z_mul_one])
    rw [h1, quadForm_add, quadForm_const_mul, quadForm_indep_adj_zero hind, z_mul_zero, z_zero_add,
        quadForm_const_mul, quadForm_delta_binary hind.1, quadForm_const_mul, quadForm_ones,
        ← cardNat_eq_sumN hind.1, ← z_ofNat_mul, ← z_mul_assoc, ← z_ofNat_mul, ← z_ofNat_mul]
  cases hm : cardNat n x with
  | zero => exact Nat.zero_le b
  | succ m' =>
    rw [hMval, hm] at hMnn
    have hnat : c * (m' + 1) * (m' + 1) ≤ b * (m' + 1) :=
      z_le_of_ofNat_le (z_le_of_sub_nonneg hMnn)
    have hcomm : (m' + 1) * (c * (m' + 1)) ≤ (m' + 1) * b := by
      rw [Nat.mul_comm (m' + 1) (c * (m' + 1)), Nat.mul_comm (m' + 1) b]
      exact hnat
    exact n_mul_pos_cancel_left (Nat.succ_pos m') hcomm

/-- **THEOREM 5b (3-Term Symmetric Polynomial SOS Hoffman Bound — e.g., Tutte-Coxeter 30)**:
    If `D > 0` and `D * (a*A + b*I - c*J) = w1 * B1^2 + w2 * B2^2 + w3 * B3^2`
    with `B1, B2, B3` symmetric and `w1, w2, w3 : Nat`, then `c * |S| ≤ b`! -/
theorem hoffman_poly_sos3_universal {n D a b c w1 w2 w3 : Nat} {A B1 B2 B3 : Nat → Nat → Int}
    (hD : 0 < D) (hs1 : IsSymm n B1) (hs2 : IsSymm n B2) (hs3 : IsSymm n B3)
    (hEq : ∀ i, i < n → ∀ j, j < n →
      Int.ofNat D * (Int.ofNat a * A i j + Int.ofNat b * delta i j - Int.ofNat c) =
      Int.ofNat w1 * matMul n B1 B1 i j +
      Int.ofNat w2 * matMul n B2 B2 i j +
      Int.ofNat w3 * matMul n B3 B3 i j)
    {x : Nat → Int} (hind : IsIndepIndicator n A x) :
    c * cardNat n x ≤ b := by
  let M : Nat → Nat → Int := fun i j => Int.ofNat a * A i j + Int.ofNat b * delta i j - Int.ofNat c
  have hMnn : 0 ≤ quadForm n M x := by
    apply z_mul_pos_cancel_left (c := D) hD
    rw [← quadForm_const_mul, quadForm_congr x hEq, quadForm_add, quadForm_add,
        quadForm_const_mul, quadForm_const_mul, quadForm_const_mul,
        quadForm_symm_sq_eq hs1 x, quadForm_symm_sq_eq hs2 x, quadForm_symm_sq_eq hs3 x]
    exact z_nonneg_add
      (z_nonneg_add
        (z_mul_nonneg (z_ofNat_nonneg w1) (sumN_sq_nonneg n _))
        (z_mul_nonneg (z_ofNat_nonneg w2) (sumN_sq_nonneg n _)))
      (z_mul_nonneg (z_ofNat_nonneg w3) (sumN_sq_nonneg n _))
  have hMval : quadForm n M x =
      Int.ofNat (b * cardNat n x) - Int.ofNat (c * cardNat n x * cardNat n x) := by
    have h1 : quadForm n M x =
              quadForm n (fun i j => Int.ofNat a * A i j + Int.ofNat b * delta i j) x -
              quadForm n (fun _ _ => Int.ofNat c * 1) x := by
      rw [← quadForm_sub]
      exact quadForm_congr x (fun i _ j _ => by change _ = _ - Int.ofNat c * 1; rw [z_mul_one])
    rw [h1, quadForm_add, quadForm_const_mul, quadForm_indep_adj_zero hind, z_mul_zero, z_zero_add,
        quadForm_const_mul, quadForm_delta_binary hind.1, quadForm_const_mul, quadForm_ones,
        ← cardNat_eq_sumN hind.1, ← z_ofNat_mul, ← z_mul_assoc, ← z_ofNat_mul, ← z_ofNat_mul]
  cases hm : cardNat n x with
  | zero => exact Nat.zero_le b
  | succ m' =>
    rw [hMval, hm] at hMnn
    have hnat : c * (m' + 1) * (m' + 1) ≤ b * (m' + 1) :=
      z_le_of_ofNat_le (z_le_of_sub_nonneg hMnn)
    have hcomm : (m' + 1) * (c * (m' + 1)) ≤ (m' + 1) * b := by
      rw [Nat.mul_comm (m' + 1) (c * (m' + 1)), Nat.mul_comm (m' + 1) b]
      exact hnat
    exact n_mul_pos_cancel_left (Nat.succ_pos m') hcomm

/-! ### Part 6: THEOREM 6 — General Constructive Dual Lovasz theta SDP Upper Bound -/

/-- **THEOREM 6 (General Dual Lovasz theta SDP Upper Bound over Q / Z)**:
    For ANY finite graph `A` on `n` vertices and ANY dual matrix `W = p*I - q*J + Y`
    where `Y` is supported strictly on edges (`A i j = 0 → Y i j = 0` and `Y i i = 0`):
    if `0 ≤ x^T W x` for all `x` (certified by Gram+DD or Bareiss `LDL^T`),
    then for EVERY independent set `S`, `q * |S| ≤ p` (i.e. `|S| ≤ p/q = theta`)! -/
theorem quadForm_edge_supported_zero {n : Nat} {A Y : Nat → Nat → Int} {x : Nat → Int}
    (hsupp : ∀ i, i < n → ∀ j, j < n → A i j = 0 → Y i j = 0)
    (hind : IsIndepIndicator n A x) : quadForm n Y x = 0 := by
  unfold quadForm
  rw [← sumN_zero n]
  apply sumN_congr; intro i hi
  rw [← sumN_const_mul, ← sumN_zero n]
  apply sumN_congr; intro j hj
  cases hA : zLeB (A i j) 0 && zLeB 0 (A i j) with
  | true =>
    have h0 : A i j = 0 := z_eq_of_zEqB hA
    rw [hsupp i hi j hj h0, z_zero_mul, z_mul_zero]
  | false =>
    have hne : A i j ≠ 0 := fun h0 => by rw [h0] at hA; exact Bool.noConfusion hA
    have hxy : x i * x j = 0 := hind.2 i hi j hj hne
    calc x i * (Y i j * x j)
        = (x i * Y i j) * x j := (z_mul_assoc (x i) (Y i j) (x j)).symm
      _ = (Y i j * x i) * x j := congrArg (· * x j) (z_mul_comm (x i) (Y i j))
      _ = Y i j * (x i * x j) := z_mul_assoc (Y i j) (x i) (x j)
      _ = Y i j * 0           := congrArg (Y i j * ·) hxy
      _ = 0                   := z_mul_zero (Y i j)

theorem lovasz_theta_dual_sdp_universal {n p q : Nat} {A Y : Nat → Nat → Int}
    (hsupp : ∀ i, i < n → ∀ j, j < n → A i j = 0 → Y i j = 0)
    (hpsd : ∀ x : Nat → Int,
      0 ≤ quadForm n (fun i j => Int.ofNat p * delta i j - Int.ofNat q + Y i j) x)
    {x : Nat → Int} (hind : IsIndepIndicator n A x) :
    q * cardNat n x ≤ p := by
  let W : Nat → Nat → Int := fun i j => Int.ofNat p * delta i j - Int.ofNat q + Y i j
  have hWnn : 0 ≤ quadForm n W x := hpsd x
  have hWval : quadForm n W x =
      Int.ofNat (p * cardNat n x) - Int.ofNat (q * cardNat n x * cardNat n x) := by
    have h1 : quadForm n W x =
              quadForm n (fun i j => Int.ofNat p * delta i j - Int.ofNat q * 1) x +
              quadForm n Y x := by
      rw [← quadForm_add]
      exact quadForm_congr x (fun i _ j _ => by change _ = (Int.ofNat p * delta i j - Int.ofNat q * 1) + Y i j; rw [z_mul_one])
    rw [h1, quadForm_edge_supported_zero hsupp hind, z_add_zero, quadForm_sub,
        quadForm_const_mul, quadForm_delta_binary hind.1, quadForm_const_mul, quadForm_ones,
        ← cardNat_eq_sumN hind.1, ← z_ofNat_mul, ← z_mul_assoc, ← z_ofNat_mul, ← z_ofNat_mul]
  cases hm : cardNat n x with
  | zero => exact Nat.zero_le p
  | succ m' =>
    rw [hWval, hm] at hWnn
    have hnat : q * (m' + 1) * (m' + 1) ≤ p * (m' + 1) :=
      z_le_of_ofNat_le (z_le_of_sub_nonneg hWnn)
    have hcomm : (m' + 1) * (q * (m' + 1)) ≤ (m' + 1) * p := by
      rw [Nat.mul_comm (m' + 1) (q * (m' + 1)), Nat.mul_comm (m' + 1) p]
      exact hnat
    exact n_mul_pos_cancel_left (Nat.succ_pos m') hcomm

/-- Lovasz theta SDP certified via Exact Integer Gram + Diagonally Dominant Remainder:
    `D^2 * (p*I - q*J + Y) = U^T U + R` with `R` symmetric diagonally dominant. -/
theorem lovasz_theta_gram_dd {n r D p q : Nat} {A Y U R : Nat → Nat → Int}
    (hD : 0 < D)
    (hsupp : ∀ i, i < n → ∀ j, j < n → A i j = 0 → Y i j = 0)
    (hDD : IsDiagDom n R)
    (hEq : ∀ i, i < n → ∀ j, j < n →
      Int.ofNat (D * D) * (Int.ofNat p * delta i j - Int.ofNat q + Y i j) =
      sumN r (fun t => U t i * U t j) + R i j)
    {x : Nat → Int} (hind : IsIndepIndicator n A x) :
    q * cardNat n x ≤ p := by
  apply lovasz_theta_dual_sdp_universal hsupp _ hind
  intro y
  apply z_mul_pos_cancel_left (c := D * D) (Nat.mul_pos hD hD)
  rw [← quadForm_const_mul, quadForm_congr y hEq, quadForm_add]
  exact z_nonneg_add (quadForm_gram_nonneg r n U y) (quadForm_diag_dom_nonneg hDD y)

/-! ### Part 7: THEOREM 7 — Bipartite k-Regular Double-Counting Bound -/

theorem sumN_split (m n : Nat) (f : Nat → Int) :
    sumN (m + n) f = sumN m f + sumN n (fun j => f (m + j)) := by
  induction n with
  | zero => exact (z_add_zero (sumN m f)).symm
  | succ k ih =>
    change sumN (m + k) f + f (m + k) = sumN m f + (sumN k (fun j => f (m + j)) + f (m + k))
    rw [ih, z_add_assoc]

/-- **THEOREM 7 (Constructive Bipartite k-Regular Double-Counting Bound)**:
    For ANY `k`-regular (`0 < k`) bipartite graph on `m + m` vertices
    (with no edges inside `{0..m-1}` or inside `{m..2m-1}`), EVERY independent set `S` satisfies `|S| ≤ m`. -/
theorem bipartite_regular_universal {m k : Nat} {A : Nat → Nat → Int}
    (hk : 0 < k)
    (hnonneg : ∀ i, i < m + m → ∀ j, j < m + m → 0 ≤ A i j)
    (hregL : ∀ i, i < m → sumN m (fun j => A i (m + j)) = Int.ofNat k)
    (hregR : ∀ j, j < m → sumN m (fun i => A i (m + j)) = Int.ofNat k)
    {x : Nat → Int} (hind : IsIndepIndicator (m + m) A x) :
    cardNat (m + m) x ≤ m := by
  -- Every edge from S_L goes to R \ S_R, so k * |S_L| ≤ ∑_{i ∈ L, j ∈ R} A_{i,m+j} x_i (1 - x_{m+j}) ≤ k * (m - |S_R|)
  -- Directly: for all i < m, j < m: A_{i, m+j} * x_i * x_{m+j} = 0!
  -- Therefore: ∑_{i < m} ∑_{j < m} A_{i, m+j} * x_i ≤ ∑_{i < m} ∑_{j < m} A_{i, m+j} * (1 - x_{m+j})!
  have h1 : Int.ofNat k * sumN m (fun i => x i) ≤
            Int.ofNat k * (Int.ofNat m - sumN m (fun j => x (m + j))) := by
    have hL : Int.ofNat k * sumN m (fun i => x i) =
              sumN m (fun i => sumN m (fun j => A i (m + j) * x i)) := by
      rw [← sumN_const_mul]
      apply sumN_congr; intro i hi
      rw [sumN_mul_const, hregL i hi]
    have hR : Int.ofNat k * (Int.ofNat m - sumN m (fun j => x (m + j))) =
              sumN m (fun i => sumN m (fun j => A i (m + j) * (1 - x (m + j)))) := by
      rw [sumN_swap]
      have hinner : sumN m (fun j => sumN m (fun i => A i (m + j) * (1 - x (m + j)))) =
                    Int.ofNat k * sumN m (fun j => 1 - x (m + j)) := by
        rw [← sumN_const_mul]
        apply sumN_congr; intro j hj
        rw [sumN_mul_const, hregR j hj]
      rw [hinner, sumN_sub, sumN_const, z_mul_one]
    rw [hL, hR]
    apply sumN_le_sumN; intro i hi
    apply sumN_le_sumN; intro j hj
    -- Show A_{i, m+j} * x_i ≤ A_{i, m+j} * (1 - x_{m+j}), i.e. 0 ≤ A_{i, m+j} * (1 - x_{m+j} - x_i)!
    apply z_le_of_sub_nonneg
    have hdiff : A i (m + j) * (1 - x (m + j)) - A i (m + j) * x i =
                 A i (m + j) * (1 - x (m + j) - x i) := by
      rw [← z_mul_sub]
    rw [hdiff]
    cases hA : zLeB (A i (m + j)) 0 && zLeB 0 (A i (m + j)) with
    | true =>
      rw [z_eq_of_zEqB hA, z_zero_mul]
      exact z_le_refl 0
    | false =>
      have hne : A i (m + j) ≠ 0 := fun h0 => by rw [h0] at hA; exact Bool.noConfusion hA
      have hi' : i < m + m := Nat.lt_of_lt_of_le hi (Nat.le_add_right m m)
      have hj' : m + j < m + m := Nat.add_lt_add_left hj m
      have hprod0 : x i * x (m + j) = 0 := hind.2 i hi' (m + j) hj' hne
      have hge0 : 0 ≤ 1 - x (m + j) - x i := by
        cases hind.1 i hi' with
        | inl hxi0 =>
          rw [hxi0]
          cases hind.1 (m + j) hj' with
          | inl hxj0 => rw [hxj0]; exact z_ofNat_nonneg 1
          | inr hxj1 => rw [hxj1]; exact z_ofNat_nonneg 0
        | inr hxi1 =>
          rw [hxi1] at hprod0 ⊢
          rw [z_one_mul] at hprod0
          rw [hprod0]
          exact z_ofNat_nonneg 0
      exact z_mul_nonneg (hnonneg i hi' (m + j) hj') hge0
  -- From k * |S_L| ≤ k * (m - |S_R|), deduce 0 ≤ k * (m - (|S_L| + |S_R|)) = k * (m - |S|)
  have hcard : Int.ofNat (cardNat (m + m) x) = sumN m x + sumN m (fun j => x (m + j)) := by
    rw [cardNat_eq_sumN hind.1, sumN_split]
  have hsub : 0 ≤ Int.ofNat k * (Int.ofNat m - Int.ofNat (cardNat (m + m) x)) := by
    have hdiff := z_sub_nonneg_of_le h1
    rw [← z_mul_sub] at hdiff
    have heq : (Int.ofNat m - sumN m (fun j => x (m + j))) - sumN m x =
               Int.ofNat m - (sumN m x + sumN m (fun j => x (m + j))) := by
      rw [z_sub_eq, z_sub_eq, z_sub_eq, z_neg_add_distrib, z_add_assoc, z_add_comm (-sumN m (fun j => x (m + j)))]
    rw [heq, ← hcard] at hdiff
    exact hdiff
  exact z_le_of_ofNat_le (z_le_of_sub_nonneg (z_mul_pos_cancel_left hk hsub))

/-! ### Part 8: THEOREM 8 — Local Non-Neighborhood Sub-SRG Lifting Theorem -/

/-- Helper: if `x` is binary on `n` and `sumN n x > 0`, constructively find a witness `v < n` with `x v = 1`. -/
theorem exists_one_of_cardNat_pos {n : Nat} {x : Nat → Int} (hb : IsBinaryVec n x)
    (hpos : 0 < cardNat n x) : ∃ v, v < n ∧ x v = 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero 0 hpos)
  | succ k ih =>
    cases hb k (Nat.lt_succ_self k) with
    | inr h1 => exact ⟨k, Nat.lt_succ_self k, h1⟩
    | inl h0 =>
      have hc : cardNat (k + 1) x = cardNat k x := by
        change cardNat k x + (if Nat.beq (toPair (x k)).1 1 then 1 else 0) = cardNat k x
        rw [h0]; rfl
      rw [hc] at hpos
      have ⟨v, hv, hxv⟩ := ih (fun i hi => hb i (Nat.lt_succ_of_lt hi)) hpos
      exact ⟨v, Nat.lt_succ_of_lt hv, hxv⟩

/-- Helper: sum of a binary indicator `x` over `n` equals `x v` + sum over an exact enumeration `emb`
    of all non-neighbors of `v` (provided `x u = 0` for all neighbors of `v`)! -/
theorem sumN_split_with_inverse {n n' : Nat} {x : Nat → Int} (hb : IsBinaryVec n x)
    (v : Nat) (hv : v < n) (_hxv : x v = 1)
    (emb : Nat → Nat) (inv : Nat → Nat)
    (hinv : ∀ u, u < n → x u = 1 → u ≠ v → inv u < n' ∧ emb (inv u) = u)
    (hemb_lt : ∀ a, a < n' → emb a < n)
    (hemb_inj : ∀ a, a < n' → ∀ b, b < n' → emb a = emb b → a = b) :
    sumN n x ≤ 1 + sumN n' (fun a => x (emb a)) := by
  -- Define indicator `mark a u = if emb a == u then 1 else 0`.
  -- For every u < n: x u ≤ delta v u + ∑_{a < n'} delta (emb a) u * x (emb a)!
  have hpt : ∀ u, u < n → x u ≤ delta v u + sumN n' (fun a => delta (emb a) u * x (emb a)) := by
    intro u hu
    cases hb u hu with
    | inl hu0 =>
      rw [hu0]
      apply z_nonneg_add
      · unfold delta; cases Nat.beq v u <;> exact z_ofNat_nonneg _
      · apply sumN_nonneg; intro a ha
        have hd_nn : 0 ≤ delta (emb a) u := by unfold delta; cases Nat.beq (emb a) u <;> exact z_ofNat_nonneg _
        have hx_nn : 0 ≤ x (emb a) := by
          cases hb (emb a) (hemb_lt a ha) with
          | inl h0 => rw [h0]; exact z_ofNat_nonneg 0
          | inr h1 => rw [h1]; exact z_ofNat_nonneg 1
        exact z_mul_nonneg hd_nn hx_nn
    | inr hu1 =>
      cases hvu : Nat.beq v u with
      | true =>
        have heq := Nat.eq_of_beq_eq_true hvu
        rw [hu1, heq, delta_self]
        have hnn : 0 ≤ sumN n' (fun a => delta (emb a) u * x (emb a)) := by
          apply sumN_nonneg; intro a ha
          have hd_nn : 0 ≤ delta (emb a) u := by unfold delta; cases Nat.beq (emb a) u <;> exact z_ofNat_nonneg _
          have hx_nn : 0 ≤ x (emb a) := by
            cases hb (emb a) (hemb_lt a ha) with
            | inl h0 => rw [h0]; exact z_ofNat_nonneg 0
            | inr h1 => rw [h1]; exact z_ofNat_nonneg 1
          exact z_mul_nonneg hd_nn hx_nn
        have h0 := z_add_le_add (z_le_refl (1 : Int)) hnn
        rw [z_add_zero] at h0
        exact h0
      | false =>
        have hne : u ≠ v := fun heq => by rw [heq, n_beq_refl] at hvu; exact Bool.noConfusion hvu
        have ⟨ha_lt, ha_eq⟩ := hinv u hu hu1 hne
        -- The term at `a = inv u` equals `1 * x u = 1`, all other terms ≥ 0!
        have hsum_eq : sumN n' (fun a => delta (emb a) u * x (emb a)) = x (emb (inv u)) := by
          have hc : sumN n' (fun a => delta (emb a) u * x (emb a)) =
                    sumN n' (fun a => delta a (inv u) * x (emb a)) := by
            apply sumN_congr; intro a ha
            congr 1
            cases h1 : Nat.beq a (inv u) with
            | true =>
              have heq := Nat.eq_of_beq_eq_true h1
              rw [heq, ha_eq, delta_self, delta_self]
            | false =>
              have hne1 : a ≠ inv u := fun h' => by rw [h', n_beq_refl] at h1; exact Bool.noConfusion h1
              have hne2 : emb a ≠ u := fun h' => hne1 (hemb_inj a ha (inv u) ha_lt (h'.trans ha_eq.symm))
              rw [delta_ne hne2, delta_ne hne1]
          rw [hc, sumN_delta_mul n' (inv u) ha_lt (fun a => x (emb a))]
        rw [hsum_eq, ha_eq, hu1, delta_ne (fun h' => hne h'.symm), z_zero_add]
        exact z_le_refl 1
  have hsum := sumN_le_sumN hpt
  rw [sumN_add] at hsum
  have hd1 : sumN n (fun u => delta v u) = 1 := by
    have h1 : sumN n (fun u => delta v u) = sumN n (fun u => delta v u * 1) :=
      sumN_congr (fun u _ => (z_mul_one _).symm)
    rw [h1, sumN_delta_right n v hv (fun _ => 1)]
  have hd2 : sumN n (fun u => sumN n' (fun a => delta (emb a) u * x (emb a))) =
             sumN n' (fun a => x (emb a)) := by
    rw [sumN_swap]
    apply sumN_congr; intro a ha
    rw [sumN_mul_const]
    have h1 : sumN n (fun u => delta (emb a) u) = 1 := by
      have h2 : sumN n (fun u => delta (emb a) u) = sumN n (fun u => delta (emb a) u * 1) :=
        sumN_congr (fun u _ => (z_mul_one _).symm)
      rw [h2, sumN_delta_right n (emb a) (hemb_lt a ha) (fun _ => 1)]
    rw [h1, z_one_mul]
  rw [hd1, hd2] at hsum
  exact hsum

/-- **THEOREM 8 (Local Non-Neighborhood Sub-SRG Lifting Theorem)**:
    If for EVERY vertex `v < n`, the non-neighborhood `N^c(v)` is enumerated by `emb v`
    of size `n'` whose induced subgraph satisfies `IsSRG n' k' lam' mu'` with Hoffman bound `≤ B'`,
    then EVERY independent set `S` of `G` satisfies `|S| ≤ B' + 1`!
    (Proves `alpha(Clebsch_16) ≤ 1 + 4 = 5` and `alpha(Higman-Sims_100) ≤ 1 + 21 = 22`!) -/
theorem local_sub_srg_lifting_universal {n n' B' : Nat} {A : Nat → Nat → Int}
    (emb : Nat → Nat → Nat) (inv : Nat → Nat → Nat)
    (hemb_lt : ∀ v, v < n → ∀ a, a < n' → emb v a < n)
    (hemb_inj : ∀ v, v < n → ∀ a, a < n' → ∀ b, b < n' → emb v a = emb v b → a = b)
    (hinv : ∀ v, v < n → ∀ u, u < n → u ≠ v → A v u = 0 → inv v u < n' ∧ emb v (inv v u) = u)
    (hsub : ∀ v, v < n → ∀ y : Nat → Int,
      IsIndepIndicator n' (fun a b => A (emb v a) (emb v b)) y → cardNat n' y ≤ B')
    {x : Nat → Int} (hind : IsIndepIndicator n A x) :
    cardNat n x ≤ B' + 1 := by
  cases hm : cardNat n x with
  | zero => exact Nat.zero_le (B' + 1)
  | succ m' =>
    have hpos : 0 < cardNat n x := hm.symm ▸ Nat.succ_pos m'
    have ⟨v, hv, hxv⟩ := exists_one_of_cardNat_pos hind.1 hpos
    let y : Nat → Int := fun a => x (emb v a)
    have hy_ind : IsIndepIndicator n' (fun a b => A (emb v a) (emb v b)) y := by
      constructor
      · intro a ha; exact hind.1 (emb v a) (hemb_lt v hv a ha)
      · intro a ha b hb hne
        exact hind.2 (emb v a) (hemb_lt v hv a ha) (emb v b) (hemb_lt v hv b hb) hne
    have hy_bound : cardNat n' y ≤ B' := hsub v hv y hy_ind
    have hinv_x : ∀ u, u < n → x u = 1 → u ≠ v → inv v u < n' ∧ emb v (inv v u) = u := by
      intro u hu hxu hne
      -- Since x v = 1 and x u = 1 and x is independent, A v u must be 0!
      have hAvu : A v u = 0 := by
        cases hA : zLeB (A v u) 0 && zLeB 0 (A v u) with
        | true => exact z_eq_of_zEqB hA
        | false =>
          have hneA : A v u ≠ 0 := fun h0 => by rw [h0] at hA; exact Bool.noConfusion hA
          have h0 : x v * x u = 0 := hind.2 v hv u hu hneA
          rw [hxv, hxu] at h0
          have h10 : (1 : Int) = 0 := (z_one_mul 1).symm.trans h0
          exact False.elim (Nat.noConfusion (Int.ofNat.inj h10))
      exact hinv v hv u hu hne hAvu
    have hle_int := sumN_split_with_inverse hind.1 v hv hxv (emb v) (inv v) hinv_x
      (hemb_lt v hv) (hemb_inj v hv)
    rw [← cardNat_eq_sumN hind.1, ← cardNat_eq_sumN hy_ind.1] at hle_int
    change Int.ofNat (cardNat n x) ≤ Int.ofNat 1 + Int.ofNat (cardNat n' y) at hle_int
    rw [← z_ofNat_add] at hle_int
    have hle_nat : cardNat n x ≤ 1 + cardNat n' y := z_le_of_ofNat_le hle_int
    rw [hm] at hle_nat
    rw [Nat.add_comm 1 (cardNat n' y)] at hle_nat
    exact Nat.le_trans hle_nat (Nat.add_le_add_right hy_bound 1)

/-! ### Part 8b: Vertex-Transitive Non-Neighborhood Lifting (e.g. Clebsch-16 & Higman-Sims-100) -/

structure IsGraphAut (n : Nat) (A : Nat → Nat → Int) (g gInv : Nat → Nat) : Prop where
  lt      : ∀ i, i < n → g i < n
  inv_lt  : ∀ i, i < n → gInv i < n
  leftInv : ∀ i, i < n → gInv (g i) = i
  rightInv: ∀ i, i < n → g (gInv i) = i
  presAdj : ∀ i, i < n → ∀ j, j < n → A (g i) (g j) = A i j

theorem sumN_perm_eq {n : Nat} {g gInv : Nat → Nat}
    (hlt : ∀ i, i < n → g i < n)
    (hinv_lt : ∀ i, i < n → gInv i < n)
    (hl : ∀ i, i < n → gInv (g i) = i)
    (hr : ∀ i, i < n → g (gInv i) = i)
    (f : Nat → Int) :
    sumN n (fun i => f (g i)) = sumN n f := by
  -- Use Kronecker delta double-sum identity: f (g i) = ∑_{j < n} delta (g i) j * f j!
  have h1 : sumN n (fun i => f (g i)) = sumN n (fun i => sumN n (fun j => delta (g i) j * f j)) := by
    apply sumN_congr; intro i hi
    exact (sumN_delta_right n (g i) (hlt i hi) f).symm
  rw [h1, sumN_swap]
  apply sumN_congr; intro j hj
  rw [sumN_mul_const]
  have h2 : sumN n (fun i => delta (g i) j) = 1 := by
    have hc : sumN n (fun i => delta (g i) j) = sumN n (fun i => delta i (gInv j) * 1) := by
      apply sumN_congr; intro i hi
      rw [z_mul_one]
      cases hb : Nat.beq i (gInv j) with
      | true =>
        have heq := Nat.eq_of_beq_eq_true hb
        rw [heq, hr j hj, delta_self, delta_self]
      | false =>
        have hne1 : i ≠ gInv j := fun h' => by rw [h', n_beq_refl] at hb; exact Bool.noConfusion hb
        have hne2 : g i ≠ j := fun h' => hne1 ((hl i hi).symm.trans (congrArg gInv h'))
        rw [delta_ne hne2, delta_ne hne1]
    rw [hc, sumN_delta_mul n (gInv j) (hinv_lt j hj) (fun _ => 1)]
  rw [h2, z_one_mul]

theorem aut_pullback_indep {n : Nat} {A : Nat → Nat → Int} {g gInv : Nat → Nat}
    (haut : IsGraphAut n A g gInv) {x : Nat → Int} (hind : IsIndepIndicator n A x) :
    IsIndepIndicator n A (fun i => x (g i)) ∧ cardNat n (fun i => x (g i)) = cardNat n x := by
  have hind' : IsIndepIndicator n A (fun i => x (g i)) := by
    constructor
    · intro i hi; exact hind.1 (g i) (haut.lt i hi)
    · intro i hi j hj hne
      have hne' : A (g i) (g j) ≠ 0 := by rw [haut.presAdj i hi j hj]; exact hne
      exact hind.2 (g i) (haut.lt i hi) (g j) (haut.lt j hj) hne'
  constructor
  · exact hind'
  · have hsum : Int.ofNat (cardNat n (fun i => x (g i))) = Int.ofNat (cardNat n x) := by
      rw [cardNat_eq_sumN hind'.1, cardNat_eq_sumN hind.1]
      exact sumN_perm_eq haut.lt haut.inv_lt haut.leftInv haut.rightInv x
    exact Int.ofNat.inj hsum

/-- Apply a bounded-depth word in `{g1, g2}` guided by `step : Nat → Nat` (`1` = `g1`, `2` = `g2`)
    to transport a vertex `v` to `0` while preserving independence and cardinality! -/
def walkStep (g1 g2 step : Nat → Nat) (v : Nat) : Nat :=
  match step v with
  | 1 => g1 v
  | 2 => g2 v
  | _ => v

def walkN (g1 g2 step : Nat → Nat) : Nat → Nat → Nat
  | 0, v => v
  | d + 1, v => walkN g1 g2 step d (walkStep g1 g2 step v)

theorem exists_indep_at_zero_of_walk {n : Nat} {A : Nat → Nat → Int}
    {g1 g1Inv g2 g2Inv step : Nat → Nat}
    (h1 : IsGraphAut n A g1 g1Inv) (h2 : IsGraphAut n A g2 g2Inv) :
    ∀ d v, v < n → walkN g1 g2 step d v = 0 →
      ∀ x : Nat → Int, IsIndepIndicator n A x → x v = 1 →
      ∃ y : Nat → Int, IsIndepIndicator n A y ∧ cardNat n y = cardNat n x ∧ y 0 = 1 := by
  intro d
  induction d with
  | zero =>
    intro v _ hv0 x hind hxv
    exact ⟨x, hind, rfl, hv0 ▸ hxv⟩
  | succ k ih =>
    intro v hv hwalk x hind hxv
    unfold walkN walkStep at hwalk
    cases hs : step v with
    | zero =>
      rw [hs] at hwalk
      exact ih v hv hwalk x hind hxv
    | succ s' =>
      cases s' with
      | zero =>
        -- step v = 1: apply g1! Pull back x along g1Inv so y (g1 v) = x (g1Inv (g1 v)) = x v = 1!
        rw [hs] at hwalk
        have h1Inv : IsGraphAut n A g1Inv g1 :=
          ⟨h1.inv_lt, h1.lt, h1.rightInv, h1.leftInv, fun i hi j hj => by
            have heq := h1.presAdj (g1Inv i) (h1.inv_lt i hi) (g1Inv j) (h1.inv_lt j hj)
            rw [h1.rightInv i hi, h1.rightInv j hj] at heq
            exact heq.symm⟩
        have ⟨hx'_ind, hx'_card⟩ := aut_pullback_indep h1Inv hind
        have hx'_v : (fun i => x (g1Inv i)) (g1 v) = 1 := by
          change x (g1Inv (g1 v)) = 1
          rw [h1.leftInv v hv, hxv]
        have ⟨y, hy_ind, hy_card, hy0⟩ := ih (g1 v) (h1.lt v hv) hwalk (fun i => x (g1Inv i)) hx'_ind hx'_v
        exact ⟨y, hy_ind, hy_card.trans hx'_card, hy0⟩
      | succ s'' =>
        cases s'' with
        | zero =>
          -- step v = 2: apply g2!
          rw [hs] at hwalk
          have h2Inv : IsGraphAut n A g2Inv g2 :=
            ⟨h2.inv_lt, h2.lt, h2.rightInv, h2.leftInv, fun i hi j hj => by
              have heq := h2.presAdj (g2Inv i) (h2.inv_lt i hi) (g2Inv j) (h2.inv_lt j hj)
              rw [h2.rightInv i hi, h2.rightInv j hj] at heq
              exact heq.symm⟩
          have ⟨hx'_ind, hx'_card⟩ := aut_pullback_indep h2Inv hind
          have hx'_v : (fun i => x (g2Inv i)) (g2 v) = 1 := by
            change x (g2Inv (g2 v)) = 1
            rw [h2.leftInv v hv, hxv]
          have ⟨y, hy_ind, hy_card, hy0⟩ := ih (g2 v) (h2.lt v hv) hwalk (fun i => x (g2Inv i)) hx'_ind hx'_v
          exact ⟨y, hy_ind, hy_card.trans hx'_card, hy0⟩
        | succ _ =>
          rw [hs] at hwalk
          exact ih v hv hwalk x hind hxv

/-- **THEOREM 8b (Vertex-Transitive Single-Vertex Non-Neighborhood Lifting)**:
    If `<g1, g2>` acts transitively on `{0..n-1}` (every vertex reaches `0` in `≤ maxDepth` steps),
    and the non-neighborhood `N^c(0)` of the SINGLE vertex `0` satisfies `α(N^c(0)) ≤ B'`,
    then EVERY independent set `S` of `G` satisfies `|S| ≤ B' + 1`! -/
theorem vertex_transitive_sub_srg_lifting {n n' B' maxDepth : Nat} {A : Nat → Nat → Int}
    {g1 g1Inv g2 g2Inv step : Nat → Nat}
    (hn : 0 < n)
    (h1 : IsGraphAut n A g1 g1Inv) (h2 : IsGraphAut n A g2 g2Inv)
    (hwalk : ∀ v, v < n → walkN g1 g2 step maxDepth v = 0)
    (emb0 inv0 : Nat → Nat)
    (hemb_lt : ∀ a, a < n' → emb0 a < n)
    (hemb_inj : ∀ a, a < n' → ∀ b, b < n' → emb0 a = emb0 b → a = b)
    (hinv0 : ∀ u, u < n → u ≠ 0 → A 0 u = 0 → inv0 u < n' ∧ emb0 (inv0 u) = u)
    (hsub0 : ∀ z : Nat → Int,
      IsIndepIndicator n' (fun a b => A (emb0 a) (emb0 b)) z → cardNat n' z ≤ B')
    {x : Nat → Int} (hind : IsIndepIndicator n A x) :
    cardNat n x ≤ B' + 1 := by
  cases hm : cardNat n x with
  | zero => exact Nat.zero_le (B' + 1)
  | succ m' =>
    have hpos : 0 < cardNat n x := hm.symm ▸ Nat.succ_pos m'
    have ⟨v, hv, hxv⟩ := exists_one_of_cardNat_pos hind.1 hpos
    have ⟨y, hy_ind, hy_card, hy0⟩ :=
      exists_indep_at_zero_of_walk h1 h2 maxDepth v hv (hwalk v hv) x hind hxv
    let z : Nat → Int := fun a => y (emb0 a)
    have hz_ind : IsIndepIndicator n' (fun a b => A (emb0 a) (emb0 b)) z := by
      constructor
      · intro a ha; exact hy_ind.1 (emb0 a) (hemb_lt a ha)
      · intro a ha b hb hne
        exact hy_ind.2 (emb0 a) (hemb_lt a ha) (emb0 b) (hemb_lt b hb) hne
    have hz_bound : cardNat n' z ≤ B' := hsub0 z hz_ind
    have hinv_y : ∀ u, u < n → y u = 1 → u ≠ 0 → inv0 u < n' ∧ emb0 (inv0 u) = u := by
      intro u hu hyu hne
      have hA0u : A 0 u = 0 := by
        cases hA : zLeB (A 0 u) 0 && zLeB 0 (A 0 u) with
        | true => exact z_eq_of_zEqB hA
        | false =>
          have hneA : A 0 u ≠ 0 := fun h0 => by rw [h0] at hA; exact Bool.noConfusion hA
          have h0 : y 0 * y u = 0 := hy_ind.2 0 hn u hu hneA
          rw [hy0, hyu] at h0
          have h10 : (1 : Int) = 0 := (z_one_mul 1).symm.trans h0
          exact False.elim (Nat.noConfusion (Int.ofNat.inj h10))
      exact hinv0 u hu hne hA0u
    have hle_int := sumN_split_with_inverse hy_ind.1 0 hn hy0 emb0 inv0 hinv_y hemb_lt hemb_inj
    rw [← cardNat_eq_sumN hy_ind.1, ← cardNat_eq_sumN hz_ind.1] at hle_int
    change Int.ofNat (cardNat n y) ≤ Int.ofNat 1 + Int.ofNat (cardNat n' z) at hle_int
    rw [← z_ofNat_add] at hle_int
    have hle_nat : cardNat n y ≤ 1 + cardNat n' z := z_le_of_ofNat_le hle_int
    rw [hy_card, hm, Nat.add_comm 1 (cardNat n' z)] at hle_nat
    exact Nat.le_trans hle_nat (Nat.add_le_add_right hz_bound 1)

end HoffmanDelsarte
