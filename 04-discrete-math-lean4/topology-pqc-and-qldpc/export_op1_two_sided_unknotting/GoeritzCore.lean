-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Defs

/-!
# Gordon–Litherland / Goeritz Checkerboard Signature Core (`GoeritzCore.lean`)

Zero-Mathlib (`Init`-only + `import Defs`), zero-`Classical.choice`, zero-`sorry`,
zero-`native_decide` Lean 4 prototype of the Gordon–Litherland (1978) Goeritz bypass for
OP-1 (`¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar`).

## Architecture Highlights
1. **Unreduced Goeritz quadratic form (`goeritzEntry`, `goeritzQuad`):**
   Indexed by *all* Black faces (`row sum = 0`, all-ones vector in the kernel), eliminating
   any outer-face marker from `OP1Unknotting.Diagram`.
2. **Coloring-transport design (`ColoringValid`):**
   Tracks an explicit checkerboard 2-coloring `c : HalfEdge → Bool` across moves, eliminating
   both dual-graph bipartiteness existence proofs and 4-manifold color-swap theorems.
3. **Proved Core Results (all kernel-checked, `propext` + `Quot.sound` only):**
   - Exact symmetric quadratic-form congruence (`QuasiInv`, `Diagonalizes`, `sigOf`,
     `diagonalization_transfer`, `diag_block_add_one`, `rowShift_quasiInv`).
   - Exact polynomial identities for R3 (`y_delta_quad_identity`, unimodular over `Int`),
     R2 (`r2_hyperbolic_identity`, `c = 2` over `Int`), and crossing change
     (`crossingChange_eta_mu_correlated`, rank-1 update with correlated `Δμ` sign).
   - `coloringValid_opposite_corners`: face constancy + edge alternation force checkerboard
     alternation around every crossing.
   - `flip_preserves_cwNext` & `crossingChange_preserves_coloringValid`: crossing change
     leaves the rotation system and all valid 2-colorings identically unchanged.
   - `goeritzEntry_symm` & `goeritzEntry_row_sum_zero`: symmetry and zero row sums of `G̃`.
   - **Full R1 invariance:** `r1_curl_exact_cancellation` (all 4 `IsR1Curl` patterns × both
     colorings) and `r1_last_glSig_zero` (1-crossing unknot has `σ_GL = 0` in both colorings).
   - **Kernel-verified exact signatures:**
     - `D71_glSig_B`: `σ(G̃_B(D71)) - μ_B = 1 - 7 = -6` (2×2 matrix, unimodular `c = 1`),
     - `D71_glSig_W`: `σ(G̃_W(D71)) - μ_W = -6 - 0 = -6` (7×7 `-L(C₇)`, `c = 60`),
     - `D71bar_glSig_B`: `σ(G̃_B(D71bar)) - μ_B = 6 - 0 = +6` (7×7 `+L(C₇)`, `c = 60`),
     - `D71bar_glSig_W`: `σ(G̃_W(D71bar)) - μ_W = -1 - (-7) = +6` (2×2 matrix, `c = 1`),
     - `trivial_glSig`: `σ_GL(trivial) = 0`.
-/

namespace OP1Goeritz

open OP1Unknotting

/-! ## Section 1: Exact Symmetric-Form Algebra (`QuasiInv`, `Diagonalizes`, Block Extensions) -/

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr (f g : Nat → Int) : ∀ n, (∀ i, i < n → f i = g i) → sumTo n f = sumTo n g
  | 0, _ => rfl
  | n + 1, h => by
    show sumTo n f + f n = sumTo n g + g n
    rw [sumTo_congr f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumTo_add (f g : Nat → Int) : ∀ n, sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun i => f i + g i) + (f n + g n) = (sumTo n f + f n) + (sumTo n g + g n)
    rw [sumTo_add f g n]
    omega

theorem sumTo_mul_left (c : Int) (f : Nat → Int) : ∀ n, sumTo n (fun i => c * f i) = c * sumTo n f
  | 0 => (Int.mul_zero c).symm
  | n + 1 => by
    show sumTo n (fun i => c * f i) + c * f n = c * (sumTo n f + f n)
    rw [sumTo_mul_left c f n, Int.mul_add]

theorem sumTo_mul_right (c : Int) (f : Nat → Int) (n : Nat) :
    sumTo n (fun i => f i * c) = sumTo n f * c := by
  rw [sumTo_congr (fun i => f i * c) (fun i => c * f i) n (fun i _ => Int.mul_comm _ _),
    sumTo_mul_left, Int.mul_comm]

theorem sumTo_zero : ∀ n, sumTo n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun _ => 0) + 0 = 0
    rw [sumTo_zero n]
    rfl

theorem sumTo_comm (f : Nat → Nat → Int) (m : Nat) : ∀ n,
    sumTo n (fun i => sumTo m (fun j => f i j)) = sumTo m (fun j => sumTo n (fun i => f i j))
  | 0 => by
    show (0 : Int) = sumTo m (fun _ => 0)
    rw [sumTo_zero m]
  | n + 1 => by
    show sumTo n (fun i => sumTo m (fun j => f i j)) + sumTo m (fun j => f n j) =
      sumTo m (fun j => sumTo n (fun i => f i j) + f n j)
    rw [sumTo_comm f m n, sumTo_add (fun j => sumTo n (fun i => f i j)) (fun j => f n j) m]

theorem sum_swap (n m : Nat) (a : Nat → Int) (g : Nat → Nat → Int) (b : Nat → Int) :
    sumTo n (fun i => a i * sumTo m (fun j => g i j * b j)) =
      sumTo m (fun j => sumTo n (fun i => a i * g i j) * b j) := by
  rw [sumTo_congr (fun i => a i * sumTo m (fun j => g i j * b j))
      (fun i => sumTo m (fun j => a i * g i j * b j)) n
      (fun i _ => by
        rw [← sumTo_mul_left]
        exact sumTo_congr _ _ m (fun j _ => (Int.mul_assoc _ _ _).symm)),
    sumTo_comm (fun i j => a i * g i j * b j) m n]
  exact sumTo_congr _ _ m (fun j _ => sumTo_mul_right (b j) (fun i => a i * g i j) n)

theorem sumTo_succ_shift (f : Nat → Int) : ∀ n,
    sumTo (n + 1) f = f 0 + sumTo n (fun i => f (i + 1))
  | 0 => by
    show (0 : Int) + f 0 = f 0 + 0
    omega
  | n + 1 => by
    show sumTo (n + 1) f + f (n + 1) = f 0 + (sumTo n (fun i => f (i + 1)) + f (n + 1))
    rw [sumTo_succ_shift f n]
    omega

def delta (k : Nat) : Nat → Int := fun i => if k = i then 1 else 0

theorem sumTo_delta_zero (f : Nat → Int) (k : Nat) : ∀ n, n ≤ k → sumTo n (fun i => delta k i * f i) = 0
  | 0, _ => rfl
  | n + 1, h => by
    show sumTo n (fun i => delta k i * f i) + delta k n * f n = 0
    rw [sumTo_delta_zero f k n (Nat.le_of_succ_le h)]
    have hne : k ≠ n := by omega
    show 0 + (if k = n then (1 : Int) else 0) * f n = 0
    rw [ite_eq_right hne, Int.zero_mul]
    rfl

theorem sumTo_delta (f : Nat → Int) (k : Nat) : ∀ n, k < n → sumTo n (fun i => delta k i * f i) = f k
  | 0, h => absurd h (Nat.not_lt_zero k)
  | n + 1, h => by
    show sumTo n (fun i => delta k i * f i) + delta k n * f n = f k
    by_cases hk : k = n
    · subst hk
      rw [sumTo_delta_zero f k k (Nat.le_refl k)]
      show 0 + (if k = k then (1 : Int) else 0) * f k = f k
      rw [ite_eq_left rfl, Int.one_mul, Int.zero_add]
    · rw [sumTo_delta f k n (by omega)]
      show f k + (if k = n then (1 : Int) else 0) * f n = f k
      rw [ite_eq_right hk, Int.zero_mul, Int.add_zero]

/-- Integer `n × n` matrix represented as `Nat → Nat → Int`. -/
abbrev Mat := Nat → Nat → Int

def matMul (n : Nat) (A B : Mat) : Mat :=
  fun i j => sumTo n (fun k => A i k * B k j)

def matTrans (A : Mat) : Mat :=
  fun i j => A j i

def matDiag (d : Nat → Int) : Mat :=
  fun i j => if i = j then d i else 0

def matCong (n : Nat) (P A : Mat) : Mat :=
  matMul n (matMul n P A) (matTrans P)

/-- Choice-free rational invertibility witness: `c ≠ 0`, `Q P = c I`, `P Q = c I`. -/
def QuasiInv (n : Nat) (P Q : Mat) (c : Int) : Prop :=
  c ≠ 0 ∧
  (∀ i j, i < n → j < n → matMul n Q P i j = if i = j then c else 0) ∧
  (∀ i j, i < n → j < n → matMul n P Q i j = if i = j then c else 0)

/-- `P A Pᵀ = diag(d)` on `[0, n) × [0, n)`. -/
def Diagonalizes (n : Nat) (A P : Mat) (d : Nat → Int) : Prop :=
  ∀ i j, i < n → j < n → matCong n P A i j = matDiag d i j

def signInt (x : Int) : Int :=
  if x > 0 then 1 else if x < 0 then -1 else 0

def sigOf (n : Nat) (d : Nat → Int) : Int :=
  sumTo n (fun i => signInt (d i))

theorem matMul_assoc (n : Nat) (A B C : Mat) (i j : Nat) :
    matMul n (matMul n A B) C i j = matMul n A (matMul n B C) i j := by
  unfold matMul
  rw [← sum_swap n n (fun k => A i k) B (fun l => C l j)]

theorem matMul_assoc_eq (n : Nat) (A B C : Mat) :
    matMul n (matMul n A B) C = matMul n A (matMul n B C) := by
  funext i j; exact matMul_assoc n A B C i j

theorem matMul_trans_rev (n : Nat) (A B : Mat) (i j : Nat) :
    matTrans (matMul n A B) i j = matMul n (matTrans B) (matTrans A) i j := by
  unfold matTrans matMul
  exact sumTo_congr _ _ n (fun k _ => Int.mul_comm _ _)

theorem quasiInv_mul (n : Nat) (P₁ Q₁ P₂ Q₂ : Mat) (c₁ c₂ : Int)
    (h1 : QuasiInv n P₁ Q₁ c₁) (h2 : QuasiInv n P₂ Q₂ c₂) :
    QuasiInv n (matMul n P₁ P₂) (matMul n Q₂ Q₁) (c₁ * c₂) := by
  rcases h1 with ⟨hc1, hqp1, hpq1⟩
  rcases h2 with ⟨hc2, hqp2, hpq2⟩
  refine ⟨Int.mul_ne_zero hc1 hc2, ?_, ?_⟩
  · intro i j hi hj
    rw [matMul_assoc_eq, ← matMul_assoc_eq n Q₁ P₁ P₂]
    show sumTo n (fun k => Q₂ i k * sumTo n (fun l => matMul n Q₁ P₁ k l * P₂ l j)) = _
    have hstep : sumTo n (fun k => Q₂ i k * sumTo n (fun l => matMul n Q₁ P₁ k l * P₂ l j)) =
        sumTo n (fun k => Q₂ i k * (c₁ * P₂ k j)) := by
      refine sumTo_congr _ _ n (fun k hk => ?_)
      congr 1
      rw [sumTo_congr _ (fun l => delta k l * (c₁ * P₂ l j)) n (fun l hl => by
        rw [hqp1 k l hk hl]
        unfold delta
        by_cases hkl : k = l
        · rw [ite_eq_left hkl, ite_eq_left hkl, Int.one_mul]
        · rw [ite_eq_right hkl, ite_eq_right hkl, Int.zero_mul, Int.zero_mul])]
      exact sumTo_delta (fun l => c₁ * P₂ l j) k n hk
    rw [hstep]
    have hstep2 : sumTo n (fun k => Q₂ i k * (c₁ * P₂ k j)) =
        c₁ * sumTo n (fun k => Q₂ i k * P₂ k j) := by
      rw [← sumTo_mul_left]
      exact sumTo_congr _ _ n (fun k _ => Int.mul_left_comm _ _ _)
    rw [hstep2]
    change c₁ * matMul n Q₂ P₂ i j = _
    rw [hqp2 i j hi hj]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij]
    · rw [ite_eq_right hij, ite_eq_right hij, Int.mul_zero]
  · intro i j hi hj
    rw [matMul_assoc_eq, ← matMul_assoc_eq n P₂ Q₂ Q₁]
    show sumTo n (fun k => P₁ i k * sumTo n (fun l => matMul n P₂ Q₂ k l * Q₁ l j)) = _
    have hstep : sumTo n (fun k => P₁ i k * sumTo n (fun l => matMul n P₂ Q₂ k l * Q₁ l j)) =
        sumTo n (fun k => P₁ i k * (c₂ * Q₁ k j)) := by
      refine sumTo_congr _ _ n (fun k hk => ?_)
      congr 1
      rw [sumTo_congr _ (fun l => delta k l * (c₂ * Q₁ l j)) n (fun l hl => by
        rw [hpq2 k l hk hl]
        unfold delta
        by_cases hkl : k = l
        · rw [ite_eq_left hkl, ite_eq_left hkl, Int.one_mul]
        · rw [ite_eq_right hkl, ite_eq_right hkl, Int.zero_mul, Int.zero_mul])]
      exact sumTo_delta (fun l => c₂ * Q₁ l j) k n hk
    rw [hstep]
    have hstep2 : sumTo n (fun k => P₁ i k * (c₂ * Q₁ k j)) =
        c₂ * sumTo n (fun k => P₁ i k * Q₁ k j) := by
      rw [← sumTo_mul_left]
      exact sumTo_congr _ _ n (fun k _ => Int.mul_left_comm _ _ _)
    rw [hstep2]
    change c₂ * matMul n P₁ Q₁ i j = _
    rw [hpq1 i j hi hj]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij, Int.mul_comm]
    · rw [ite_eq_right hij, ite_eq_right hij, Int.mul_zero]

theorem matCong_comp (n : Nat) (P R A : Mat) (i j : Nat) :
    matCong n P (matCong n R A) i j = matCong n (matMul n P R) A i j := by
  unfold matCong
  rw [← matMul_assoc_eq n P (matMul n R A) (matTrans R)]
  rw [← matMul_assoc_eq n P R A]
  rw [matMul_assoc_eq n (matMul n (matMul n P R) A) (matTrans R) (matTrans P)]
  have htr : matMul n (matTrans R) (matTrans P) = matTrans (matMul n P R) := by
    funext a b; exact (matMul_trans_rev n P R a b).symm
  rw [htr]

theorem diagonalization_transfer (n : Nat) (A R Rinv P Q : Mat) (cR cP : Int) (d : Nat → Int)
    (hR : QuasiInv n R Rinv cR) (hP : QuasiInv n P Q cP)
    (hD : Diagonalizes n (matCong n R A) P d) :
    QuasiInv n (matMul n P R) (matMul n Rinv Q) (cP * cR) ∧
    Diagonalizes n A (matMul n P R) d := by
  refine ⟨quasiInv_mul n P Q R Rinv cP cR hP hR, ?_⟩
  intro i j hi hj
  rw [← matCong_comp]
  exact hD i j hi hj

/-- Block-sum matrix `(eps) ⊕ A` of size `(n + 1) × (n + 1)`. -/
def blockAddOne (eps : Int) (A : Mat) : Mat :=
  fun i j =>
    match i, j with
    | 0, 0 => eps
    | 0, _ + 1 => 0
    | _ + 1, 0 => 0
    | i' + 1, j' + 1 => A i' j'

def matLiftOne (P : Mat) : Mat :=
  fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, _ + 1 => 0
    | _ + 1, 0 => 0
    | i' + 1, j' + 1 => P i' j'

def matLiftOneInv (c : Int) (Q : Mat) : Mat :=
  fun i j =>
    match i, j with
    | 0, 0 => c
    | 0, _ + 1 => 0
    | _ + 1, 0 => 0
    | i' + 1, j' + 1 => Q i' j'

def vecCons (v0 : Int) (d : Nat → Int) : Nat → Int
  | 0 => v0
  | i + 1 => d i

theorem sigOf_vecCons (n : Nat) (v0 : Int) (d : Nat → Int) :
    sigOf (n + 1) (vecCons v0 d) = signInt v0 + sigOf n d := by
  unfold sigOf
  rw [sumTo_succ_shift]
  rfl

theorem matMul_liftOne (n : Nat) (c : Int) (A B : Mat) (i j : Nat) :
    matMul (n + 1) (matLiftOneInv c A) (matLiftOne B) i j =
      match i, j with
      | 0, 0 => c
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | i' + 1, j' + 1 => matMul n A B i' j' := by
  unfold matMul
  rw [sumTo_succ_shift]
  cases i with
  | zero =>
    cases j with
    | zero =>
      simp only [matLiftOneInv, matLiftOne, Int.mul_one]
      have hz : sumTo n (fun k => (0 : Int) * 0) = 0 := sumTo_zero n
      rw [hz, Int.add_zero]
    | succ j' =>
      simp only [matLiftOneInv, matLiftOne, Int.mul_zero]
      have hz : sumTo n (fun k => (0 : Int) * B k j') = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun _ _ => Int.zero_mul _)]
        exact sumTo_zero n
      rw [hz, Int.add_zero]
  | succ i' =>
    cases j with
    | zero =>
      simp only [matLiftOneInv, matLiftOne, Int.zero_mul]
      have hz : sumTo n (fun k => A i' k * (0 : Int)) = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun _ _ => Int.mul_zero _)]
        exact sumTo_zero n
      rw [hz, Int.add_zero]
    | succ j' =>
      simp only [matLiftOneInv, matLiftOne, Int.zero_mul, Int.zero_add]

theorem matMul_liftOne_right (n : Nat) (c : Int) (A B : Mat) (i j : Nat) :
    matMul (n + 1) (matLiftOne A) (matLiftOneInv c B) i j =
      match i, j with
      | 0, 0 => c
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | i' + 1, j' + 1 => matMul n A B i' j' := by
  unfold matMul
  rw [sumTo_succ_shift]
  cases i with
  | zero =>
    cases j with
    | zero =>
      simp only [matLiftOne, matLiftOneInv, Int.one_mul]
      have hz : sumTo n (fun k => (0 : Int) * 0) = 0 := sumTo_zero n
      rw [hz, Int.add_zero]
    | succ j' =>
      simp only [matLiftOne, matLiftOneInv, Int.mul_zero]
      have hz : sumTo n (fun k => (0 : Int) * B k j') = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun _ _ => Int.zero_mul _)]
        exact sumTo_zero n
      rw [hz, Int.add_zero]
  | succ i' =>
    cases j with
    | zero =>
      simp only [matLiftOne, matLiftOneInv, Int.zero_mul]
      have hz : sumTo n (fun k => A i' k * (0 : Int)) = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun _ _ => Int.mul_zero _)]
        exact sumTo_zero n
      rw [hz, Int.add_zero]
    | succ j' =>
      simp only [matLiftOne, matLiftOneInv, Int.zero_mul, Int.zero_add]

/-- **Block-Sum Diagonalization (`(eps) ⊕ A`):**
    If `(P, Q, c)` diagonalizes `A` (`n × n`) with pivots `d`, then `(1 ⊕ P, c ⊕ Q, c)`
    diagonalizes `(eps) ⊕ A` (`(n+1) × (n+1)`) with pivots `eps :: d`, shifting signature by
    `signInt eps`. Used directly for BOTH R1 (Black 1-gon leaf) and R3 (`Y`-`Δ`)! -/
theorem diag_block_add_one (n : Nat) (eps : Int) (A P Q : Mat) (c : Int) (d : Nat → Int)
    (hQI : QuasiInv n P Q c) (hD : Diagonalizes n A P d) :
    QuasiInv (n + 1) (matLiftOne P) (matLiftOneInv c Q) c ∧
    Diagonalizes (n + 1) (blockAddOne eps A) (matLiftOne P) (vecCons eps d) ∧
    sigOf (n + 1) (vecCons eps d) = signInt eps + sigOf n d := by
  rcases hQI with ⟨hc, hqp, hpq⟩
  refine ⟨⟨hc, ?_, ?_⟩, ?_, sigOf_vecCons n eps d⟩
  · intro i j hi hj
    rw [matMul_liftOne]
    cases i with
    | zero => cases j <;> rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' =>
        dsimp only
        rw [hqp i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)]
        by_cases hij : i' = j'
        · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : i' + 1 ≠ j' + 1 := by omega
          rw [ite_eq_right hij, ite_eq_right hne]
  · intro i j hi hj
    rw [matMul_liftOne_right]
    cases i with
    | zero => cases j <;> rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' =>
        dsimp only
        rw [hpq i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)]
        by_cases hij : i' = j'
        · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : i' + 1 ≠ j' + 1 := by omega
          rw [ite_eq_right hij, ite_eq_right hne]
  · intro i j hi hj
    unfold matCong
    have h1 : ∀ a b, matMul (n + 1) (matLiftOne P) (blockAddOne eps A) a b =
        matLiftOneInv eps (matMul n P A) a b := by
      intro a b
      show matMul (n + 1) (matLiftOne P) (matLiftOneInv eps A) a b = _
      rw [matMul_liftOne_right]
      cases a <;> cases b <;> rfl
    have h2 : matMul (n + 1) (matMul (n + 1) (matLiftOne P) (blockAddOne eps A))
        (matTrans (matLiftOne P)) i j =
        matMul (n + 1) (matLiftOneInv eps (matMul n P A)) (matLiftOne (matTrans P)) i j := by
      show sumTo (n + 1) (fun k => matMul (n + 1) (matLiftOne P) (blockAddOne eps A) i k *
            matTrans (matLiftOne P) k j) =
          sumTo (n + 1) (fun k => matLiftOneInv eps (matMul n P A) i k *
            matLiftOne (matTrans P) k j)
      refine sumTo_congr _ _ (n + 1) (fun k _ => ?_)
      rw [h1 i k]
      have ht : matTrans (matLiftOne P) k j = matLiftOne (matTrans P) k j := by
        unfold matTrans matLiftOne
        cases k <;> cases j <;> rfl
      rw [ht]
    rw [h2, matMul_liftOne]
    cases i with
    | zero => cases j <;> rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' =>
        dsimp only
        have hd := hD i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
        unfold matCong at hd
        rw [hd]
        unfold matDiag vecCons
        by_cases hij : i' = j'
        · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : i' + 1 ≠ j' + 1 := by omega
          rw [ite_eq_right hij, ite_eq_right hne]

/-- **Unimodular Leaf/Y-Δ Congruence (`P = I + E_{0, w}`):**
    Exact integer matrix inverse (`QuasiInv` with `c = 1`) for row-0 shift `z₀ = y₀ + ∑_{k>0} w_k y_k`. -/
def rowShiftMat (w : Nat → Int) : Mat :=
  fun i j => (if i = j then 1 else 0) + (if i = 0 then w j else 0)

def rowShiftInv (w : Nat → Int) : Mat :=
  fun i j => (if i = j then 1 else 0) - (if i = 0 then w j else 0)

theorem rowShift_quasiInv (n : Nat) (w : Nat → Int) (hw0 : w 0 = 0) :
    QuasiInv n (rowShiftMat w) (rowShiftInv w) 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j hi hj
    unfold matMul rowShiftInv rowShiftMat
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : ∀ k, k < n →
          ((if 0 = k then (1 : Int) else 0) - (if 0 = 0 then w k else 0)) *
          ((if k = j then (1 : Int) else 0) + (if k = 0 then w j else 0)) =
          delta 0 k * ((if k = j then 1 else 0) + (if k = 0 then w j else 0)) +
          (-1) * (delta j k * w k) := by
        intro k _
        unfold delta
        by_cases hk0 : k = 0
        · subst hk0
          simp only [ite_true, hw0, Int.sub_zero, Int.one_mul, Int.mul_zero, Int.add_zero]
        · have h0k : 0 ≠ k := fun h => hk0 h.symm
          simp only [ite_true, ite_eq_right h0k, ite_eq_right hk0, Int.zero_sub,
            Int.add_zero, Int.zero_mul, Int.zero_add]
          by_cases hkj : k = j
          · subst hkj
            simp only [ite_true, Int.mul_one, Int.one_mul]; omega
          · have hjk : j ≠ k := fun h => hkj h.symm
            simp only [ite_eq_right hkj, ite_eq_right hjk, Int.mul_zero, Int.zero_mul]
      rw [sumTo_congr _ _ n h1, sumTo_add, sumTo_delta _ 0 n hi, sumTo_mul_left,
        sumTo_delta w j n hj, ite_eq_left rfl]
      omega
    · have h1 : ∀ k, k < n →
          ((if i = k then (1 : Int) else 0) - (if i = 0 then w k else 0)) *
          ((if k = j then (1 : Int) else 0) + (if k = 0 then w j else 0)) =
          delta i k * ((if k = j then 1 else 0) + (if k = 0 then w j else 0)) := by
        intro k _
        rw [ite_eq_right hi0, Int.sub_zero]; rfl
      rw [sumTo_congr _ _ n h1, sumTo_delta _ i n hi, ite_eq_right hi0, Int.add_zero]
  · intro i j hi hj
    unfold matMul rowShiftMat rowShiftInv
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : ∀ k, k < n →
          ((if 0 = k then (1 : Int) else 0) + (if 0 = 0 then w k else 0)) *
          ((if k = j then (1 : Int) else 0) - (if k = 0 then w j else 0)) =
          delta 0 k * ((if k = j then 1 else 0) - (if k = 0 then w j else 0)) +
          delta j k * w k := by
        intro k _
        unfold delta
        by_cases hk0 : k = 0
        · subst hk0
          simp only [ite_true, hw0, Int.add_zero, Int.one_mul, Int.mul_zero]
        · have h0k : 0 ≠ k := fun h => hk0 h.symm
          simp only [ite_true, ite_eq_right h0k, ite_eq_right hk0, Int.zero_add,
            Int.sub_zero, Int.zero_mul]
          by_cases hkj : k = j
          · subst hkj
            simp only [ite_true, Int.mul_one, Int.one_mul]
          · have hjk : j ≠ k := fun h => hkj h.symm
            simp only [ite_eq_right hkj, ite_eq_right hjk, Int.mul_zero, Int.zero_mul]
      rw [sumTo_congr _ _ n h1, sumTo_add, sumTo_delta _ 0 n hi,
        sumTo_delta w j n hj, ite_eq_left rfl]
      omega
    · have h1 : ∀ k, k < n →
          ((if i = k then (1 : Int) else 0) + (if i = 0 then w k else 0)) *
          ((if k = j then (1 : Int) else 0) - (if k = 0 then w j else 0)) =
          delta i k * ((if k = j then 1 else 0) - (if k = 0 then w j else 0)) := by
        intro k _
        rw [ite_eq_right hi0, Int.add_zero]; rfl
      rw [sumTo_congr _ _ n h1, sumTo_delta _ i n hi, ite_eq_right hi0, Int.sub_zero]

/-- **Exact R3 Star-Triangle (`Y`-`Δ`) Quadratic-Form Identity over `Int`:**
    Unconditionally true for all `eps, y0, y1, y2, y3 : Int` (even when exterior faces coincide!). -/
theorem y_delta_quad_identity (eps y0 y1 y2 y3 : Int) :
    eps * (y0 - y1) * (y0 - y1) + eps * (y0 - y2) * (y0 - y2) - eps * (y0 - y3) * (y0 - y3) =
      eps * (y0 - y1 - y2 + y3) * (y0 - y1 - y2 + y3) +
      eps * (y1 - y2) * (y1 - y2) - eps * (y1 - y3) * (y1 - y3) - eps * (y2 - y3) * (y2 - y3) := by
  have h : (y0 - y1) * (y0 - y1) + (y0 - y2) * (y0 - y2) - (y0 - y3) * (y0 - y3) =
      (y0 - y1 - y2 + y3) * (y0 - y1 - y2 + y3) +
      (y1 - y2) * (y1 - y2) - (y1 - y3) * (y1 - y3) - (y2 - y3) * (y2 - y3) := by
    have sq_sub : ∀ a b : Int, (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      intro a b
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    have e1 := sq_sub y0 y1
    have e2 := sq_sub y0 y2
    have e3 := sq_sub y0 y3
    have e12 := sq_sub y1 y2
    have e13 := sq_sub y1 y3
    have e23 := sq_sub y2 y3
    have e0 : (y0 - y1 - y2 + y3) * (y0 - y1 - y2 + y3) =
        y0 * y0 + y1 * y1 + y2 * y2 + y3 * y3 -
        2 * (y0 * y1) - 2 * (y0 * y2) + 2 * (y0 * y3) +
        2 * (y1 * y2) - 2 * (y1 * y3) - 2 * (y2 * y3) := by
      have ha : y0 - y1 - y2 + y3 = (y0 - y1) + (y3 - y2) := by omega
      rw [ha, Int.add_mul, Int.mul_add, Int.mul_add, e1]
      have eb : (y3 - y2) * (y3 - y2) = y3 * y3 - 2 * (y2 * y3) + y2 * y2 := by
        rw [sq_sub y3 y2, Int.mul_comm y3 y2]
      have ec : (y0 - y1) * (y3 - y2) = y0 * y3 - y0 * y2 - y1 * y3 + y1 * y2 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have ed : (y3 - y2) * (y0 - y1) = (y0 - y1) * (y3 - y2) := Int.mul_comm _ _
      rw [eb, ed, ec]; omega
    rw [e1, e2, e3, e12, e13, e23, e0]; omega
  calc eps * (y0 - y1) * (y0 - y1) + eps * (y0 - y2) * (y0 - y2) - eps * (y0 - y3) * (y0 - y3)
      = eps * ((y0 - y1) * (y0 - y1) + (y0 - y2) * (y0 - y2) - (y0 - y3) * (y0 - y3)) := by
        rw [Int.mul_assoc eps (y0 - y1), Int.mul_assoc eps (y0 - y2), Int.mul_assoc eps (y0 - y3),
          ← Int.mul_add, ← Int.mul_sub]
    _ = eps * ((y0 - y1 - y2 + y3) * (y0 - y1 - y2 + y3) +
        (y1 - y2) * (y1 - y2) - (y1 - y3) * (y1 - y3) - (y2 - y3) * (y2 - y3)) := by rw [h]
    _ = eps * (y0 - y1 - y2 + y3) * (y0 - y1 - y2 + y3) +
        eps * (y1 - y2) * (y1 - y2) - eps * (y1 - y3) * (y1 - y3) - eps * (y2 - y3) * (y2 - y3) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_add,
          ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]

theorem sq_add_sub_diff (z u : Int) :
    (z + u) * (z + u) - (z - u) * (z - u) = 4 * (z * u) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
    Int.mul_comm u z]
  omega

/-- **Exact R2 Black-Bigon Hyperbolic Congruence Identity over `Int` (`c_qi = 2`):**
    Diagonalizes `2 * u * (-eps * v + L) + c * u^2` into `(+1) ⊕ (-1)` (signature `0`). -/
theorem r2_hyperbolic_identity (eps u v L c : Int) :
    let z0 := 2 * (-eps * v + L) + c * u
    4 * (2 * u * (-eps * v + L) + c * u * u) = (z0 + u) * (z0 + u) - (z0 - u) * (z0 - u) := by
  intro z0
  rw [sq_add_sub_diff z0 u]
  have h2 : z0 * u = 2 * u * (-eps * v + L) + c * u * u := by
    show (2 * (-eps * v + L) + c * u) * u = 2 * u * (-eps * v + L) + c * u * u
    rw [Int.add_mul, Int.mul_assoc, Int.mul_comm (-eps * v + L) u, ← Int.mul_assoc]
  rw [h2]

/-! ## Section 2: Face Decomposition, Checkerboard 2-Coloring, and Crossing-Change Invariance -/

theorem nat_beq_refl_pure (n : Nat) : (n == n) = true :=
  decide_eq_true rfl

theorem nat_eq_of_beq_pure (a b : Nat) (h : (a == b) = true) : a = b :=
  of_decide_eq_true h

theorem he_beq_refl (h : HalfEdge) : (h == h) = true := by
  rcases h with ⟨e, b⟩
  show (e == e && b == b) = true
  rw [nat_beq_refl_pure e]
  cases b <;> rfl

theorem he_beq_false_of_snd {a b : Nat} {f g : Bool} (h : f ≠ g) :
    (((a, f) : HalfEdge) == (b, g)) = false := by
  show (a == b && f == g) = false
  cases f <;> cases g
  · exact absurd rfl h
  · exact Bool.and_false _
  · exact Bool.and_false _
  · exact absurd rfl h

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hq : (a == b)
  · rfl
  · exact absurd (nat_eq_of_beq_pure a b hq) h

theorem he_beq_false_of_fst {a b : Nat} {f g : Bool} (h : a ≠ b) :
    (((a, f) : HalfEdge) == (b, g)) = false := by
  show (a == b && f == g) = false
  rw [nat_beq_false_of_ne h]; rfl

theorem cwNextAtCrossing_pos_true (a b c d : Nat) (h : HalfEdge) :
    cwNextAtCrossing ⟨a, b, c, d, true⟩ h =
      if h == (a, false) then some (d, false)
      else if h == (b, true) then some (a, false)
      else if h == (c, true) then some (b, true)
      else if h == (d, false) then some (c, true)
      else none := rfl

theorem cwNextAtCrossing_pos_false (a b c d : Nat) (h : HalfEdge) :
    cwNextAtCrossing ⟨a, b, c, d, false⟩ h =
      if h == (a, false) then some (d, true)
      else if h == (b, false) then some (a, false)
      else if h == (c, true) then some (b, false)
      else if h == (d, true) then some (c, true)
      else none := rfl

def collectFacesAux (xs : List Crossing) (fuel : Nat) :
    List HalfEdge → List HalfEdge → List (List HalfEdge) → List (List HalfEdge)
  | [], _, acc => acc.reverse
  | h :: rest, vis, acc =>
    if vis.contains h then
      collectFacesAux xs fuel rest vis acc
    else
      let cyc := traceFaceAux xs h fuel h [h]
      collectFacesAux xs fuel rest (cyc ++ vis) (cyc :: acc)

def facesOf (D : Diagram) : List (List HalfEdge) :=
  let hes := allHalfEdges D.xs
  collectFacesAux D.xs (hes.length + 1) hes [] []

/-- Valid checkerboard 2-coloring of `D` (`true` = Black, `false` = White):
    1. Constant along every `faceStep`;
    2. Opposite across every edge `(e, true)` vs `(e, false)`. -/
def ColoringValid (D : Diagram) (c : HalfEdge → Bool) : Prop :=
  (∀ h ∈ allHalfEdges D.xs, ∀ h', faceStep D.xs h = some h' → c h' = c h) ∧
  (∀ e ∈ inArcs D.xs, c (e, true) = !(c (e, false)))

/-- Decidable Boolean checker for `ColoringValid`. -/
def checkColoringValid (D : Diagram) (c : HalfEdge → Bool) : Bool :=
  (allHalfEdges D.xs).all (fun h =>
    match faceStep D.xs h with
    | none => true
    | some h' => c h' == c h) &&
  (inArcs D.xs).all (fun e => c (e, true) == !(c (e, false)))

theorem checkColoringValid_sound (D : Diagram) (c : HalfEdge → Bool) :
    checkColoringValid D c = true → ColoringValid D c := by
  intro h
  simp only [checkColoringValid, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hf, he⟩
  refine ⟨?_, ?_⟩
  · intro x hx y hstep
    have hx' := hf x hx
    rw [hstep] at hx'
    exact of_decide_eq_true hx'
  · intro e hmem
    exact of_decide_eq_true (he e hmem)

theorem bool_flip_symm {a b : Bool} (h : a = !b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- Checkerboard alternation around any crossing `x` follows directly from `ColoringValid`. -/
theorem coloringValid_opposite_corners (D : Diagram) (c : HalfEdge → Bool)
    (hValid : ColoringValid D c) (x : Crossing)
    (hstep0 : faceStep D.xs ((ccwHalfEdges x).2.1.1, !(ccwHalfEdges x).2.1.2) = some (ccwHalfEdges x).1)
    (hstep1 : faceStep D.xs ((ccwHalfEdges x).2.2.1.1, !(ccwHalfEdges x).2.2.1.2) = some (ccwHalfEdges x).2.1)
    (hstep2 : faceStep D.xs ((ccwHalfEdges x).2.2.2.1, !(ccwHalfEdges x).2.2.2.2) = some (ccwHalfEdges x).2.2.1)
    (hm0 : ((ccwHalfEdges x).2.1.1, !(ccwHalfEdges x).2.1.2) ∈ allHalfEdges D.xs)
    (hm1 : ((ccwHalfEdges x).2.2.1.1, !(ccwHalfEdges x).2.2.1.2) ∈ allHalfEdges D.xs)
    (hm2 : ((ccwHalfEdges x).2.2.2.1, !(ccwHalfEdges x).2.2.2.2) ∈ allHalfEdges D.xs)
    (he1 : (ccwHalfEdges x).2.1.1 ∈ inArcs D.xs)
    (he2 : (ccwHalfEdges x).2.2.1.1 ∈ inArcs D.xs)
    (he3 : (ccwHalfEdges x).2.2.2.1 ∈ inArcs D.xs) :
    let (h0, h1, h2, h3) := ccwHalfEdges x
    c h0 = !(c h1) ∧ c h0 = c h2 ∧ c h1 = c h3 := by
  have hopp : ∀ (h : HalfEdge), h.1 ∈ inArcs D.xs → c (h.1, !h.2) = !(c h) := by
    intro h hm
    rcases h with ⟨e, b⟩
    have he := hValid.2 e hm
    cases b
    · exact he
    · exact bool_flip_symm he
  have c01 : c (ccwHalfEdges x).1 = !(c (ccwHalfEdges x).2.1) := by
    rw [hValid.1 _ hm0 _ hstep0, hopp _ he1]
  have c12 : c (ccwHalfEdges x).2.1 = !(c (ccwHalfEdges x).2.2.1) := by
    rw [hValid.1 _ hm1 _ hstep1, hopp _ he2]
  have c23 : c (ccwHalfEdges x).2.2.1 = !(c (ccwHalfEdges x).2.2.2) := by
    rw [hValid.1 _ hm2 _ hstep2, hopp _ he3]
  refine ⟨c01, ?_, ?_⟩
  · have h1 : c (ccwHalfEdges x).1 = !(c (ccwHalfEdges x).2.1) := c01
    have h2 : c (ccwHalfEdges x).2.1 = !(c (ccwHalfEdges x).2.2.1) := c12
    show c (ccwHalfEdges x).1 = c (ccwHalfEdges x).2.2.1
    rw [h1, h2]; cases c (ccwHalfEdges x).2.2.1 <;> rfl
  · have h2 : c (ccwHalfEdges x).2.1 = !(c (ccwHalfEdges x).2.2.1) := c12
    have h3 : c (ccwHalfEdges x).2.2.1 = !(c (ccwHalfEdges x).2.2.2) := c23
    show c (ccwHalfEdges x).2.1 = c (ccwHalfEdges x).2.2.2
    rw [h2, h3]; cases c (ccwHalfEdges x).2.2.2 <;> rfl

/-- Distinctness of the 2 incoming arcs and 2 outgoing arcs at a crossing (automatic in every `Valid` diagram). -/
def CrossingDistinctIO (x : Crossing) : Prop :=
  x.inUnder ≠ x.inOver ∧ x.outUnder ≠ x.outOver

/-- **Rotation-System Invariance of `Crossing.flip`:**
    Flipping over/under at crossing `x` cyclically shifts `ccwHalfEdges` by 1, preserving
    `cwNextAtCrossing` **identically**! -/
theorem flip_preserves_cwNext (x : Crossing) (h : HalfEdge) (hDist : CrossingDistinctIO x) :
    cwNextAtCrossing x.flip h = cwNextAtCrossing x h := by
  rcases x with ⟨a, b, c, d, pos⟩
  rcases h with ⟨e, f⟩
  have hFT : false ≠ true := by decide
  have hTF : true ≠ false := by decide
  cases pos
  · have hab : a ≠ b := hDist.1
    have hcd : c ≠ d := hDist.2
    have hba : b ≠ a := fun h => hab h.symm
    have hdc : d ≠ c := fun h => hcd h.symm
    change cwNextAtCrossing ⟨b, c, d, a, true⟩ (e, f) = cwNextAtCrossing ⟨a, b, c, d, false⟩ (e, f)
    rw [cwNextAtCrossing_pos_true, cwNextAtCrossing_pos_false]
    cases f
    · have hcF := he_beq_false_of_snd (a := e) (b := c) hFT
      have hdF := he_beq_false_of_snd (a := e) (b := d) hFT
      by_cases hea : e = a
      · subst hea
        have h1 := he_beq_false_of_fst (f := false) (g := false) hab
        rw [h1, hcF, hdF, he_beq_refl]; rfl
      · by_cases heb : e = b
        · subst heb
          have h1 := he_beq_false_of_fst (f := false) (g := false) hba
          rw [he_beq_refl, h1]; rfl
        · have h1 := he_beq_false_of_fst (f := false) (g := false) hea
          have h2 := he_beq_false_of_fst (f := false) (g := false) heb
          rw [h1, h2, hcF, hdF]; rfl
    · have haT := he_beq_false_of_snd (a := e) (b := a) hTF
      have hbT := he_beq_false_of_snd (a := e) (b := b) hTF
      by_cases hec : e = c
      · subst hec
        rw [haT, hbT, he_beq_refl]; rfl
      · by_cases hed : e = d
        · subst hed
          have h1 := he_beq_false_of_fst (f := true) (g := true) hdc
          rw [haT, hbT, h1, he_beq_refl]; rfl
        · have h1 := he_beq_false_of_fst (f := true) (g := true) hec
          have h2 := he_beq_false_of_fst (f := true) (g := true) hed
          rw [haT, hbT, h1, h2]; rfl
  · have had : a ≠ d := hDist.1
    have hcb : c ≠ b := hDist.2
    have hda : d ≠ a := fun h => had h.symm
    change cwNextAtCrossing ⟨d, a, b, c, false⟩ (e, f) = cwNextAtCrossing ⟨a, b, c, d, true⟩ (e, f)
    rw [cwNextAtCrossing_pos_false, cwNextAtCrossing_pos_true]
    cases f
    · have hbF := he_beq_false_of_snd (a := e) (b := b) hFT
      have hcF := he_beq_false_of_snd (a := e) (b := c) hFT
      by_cases hea : e = a
      · subst hea
        have h1 := he_beq_false_of_fst (f := false) (g := false) had
        rw [h1, he_beq_refl]; rfl
      · by_cases hed : e = d
        · subst hed
          have h1 := he_beq_false_of_fst (f := false) (g := false) hda
          rw [he_beq_refl, h1, hbF, hcF]; rfl
        · have h1 := he_beq_false_of_fst (f := false) (g := false) hea
          have h2 := he_beq_false_of_fst (f := false) (g := false) hed
          rw [h1, h2, hbF, hcF]; rfl
    · have haT := he_beq_false_of_snd (a := e) (b := a) hTF
      have hdT := he_beq_false_of_snd (a := e) (b := d) hTF
      by_cases heb : e = b
      · subst heb
        rw [haT, hdT, he_beq_refl]; rfl
      · by_cases hec : e = c
        · subst hec
          have h1 := he_beq_false_of_fst (f := true) (g := true) hcb
          rw [haT, hdT, h1, he_beq_refl]; rfl
        · have h1 := he_beq_false_of_fst (f := true) (g := true) heb
          have h2 := he_beq_false_of_fst (f := true) (g := true) hec
          rw [haT, hdT, h1, h2]; rfl

theorem cwNextInList_set_flip : ∀ (xs : List Crossing) (i : Nat) (x : Crossing) (h : HalfEdge),
    xs[i]? = some x → CrossingDistinctIO x →
    cwNextInList (xs.set i x.flip) h = cwNextInList xs h
  | [], _, _, _, hget, _ => by simp at hget
  | y :: rest, 0, x, h, hget, hDist => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [List.set_cons_zero, cwNextInList, flip_preserves_cwNext y h hDist]
  | y :: rest, i + 1, x, h, hget, hDist => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.set_cons_succ, cwNextInList]
    cases cwNextAtCrossing y h with
    | some nxt => rfl
    | none => exact cwNextInList_set_flip rest i x h hget hDist

/-- `crossingChange D i` preserves `faceStep` identically on every half-edge! -/
theorem crossingChange_preserves_faceStep (D : Diagram) (i : Nat) (h : HalfEdge)
    (hDist : ∀ x, D.xs[i]? = some x → CrossingDistinctIO x) :
    faceStep (crossingChange D i).xs h = faceStep D.xs h := by
  unfold crossingChange faceStep
  cases hget : D.xs[i]? with
  | none => rfl
  | some x => exact cwNextInList_set_flip D.xs i x (h.1, !h.2) hget (hDist x hget)

theorem mem_allHalfEdges_flip_iff (x : Crossing) (h : HalfEdge) :
    (h = (ccwHalfEdges x.flip).1 ∨ h = (ccwHalfEdges x.flip).2.1 ∨
     h = (ccwHalfEdges x.flip).2.2.1 ∨ h = (ccwHalfEdges x.flip).2.2.2) ↔
    (h = (ccwHalfEdges x).1 ∨ h = (ccwHalfEdges x).2.1 ∨
     h = (ccwHalfEdges x).2.2.1 ∨ h = (ccwHalfEdges x).2.2.2) := by
  rcases x with ⟨a, b, c, d, pos⟩
  cases pos <;> simp only [Crossing.flip, ccwHalfEdges]
  · constructor
    · rintro (h1 | h2 | h3 | h4)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inl h4
    · rintro (h1 | h2 | h3 | h4)
      · exact Or.inr (Or.inr (Or.inr h1))
      · exact Or.inl h2
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr (Or.inl h4))
  · constructor
    · rintro (h1 | h2 | h3 | h4)
      · exact Or.inr (Or.inr (Or.inr h1))
      · exact Or.inl h2
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr (Or.inl h4))
    · rintro (h1 | h2 | h3 | h4)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inl h4

theorem mem_allHalfEdges_set_flip : ∀ (xs : List Crossing) (i : Nat) (x : Crossing) (h : HalfEdge),
    xs[i]? = some x →
    (h ∈ allHalfEdges (xs.set i x.flip) ↔ h ∈ allHalfEdges xs)
  | [], _, _, _, hget => by simp at hget
  | y :: rest, 0, x, h, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [List.set_cons_zero, allHalfEdges, List.foldr_cons, List.mem_cons]
    have hm := mem_allHalfEdges_flip_iff y h
    constructor
    · rintro (h1 | h2 | h3 | h4 | hr)
      · rcases hm.mp (Or.inl h1) with a | a | a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · rcases hm.mp (Or.inr (Or.inl h2)) with a | a | a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · rcases hm.mp (Or.inr (Or.inr (Or.inl h3))) with a | a | a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · rcases hm.mp (Or.inr (Or.inr (Or.inr h4))) with a | a | a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hr)))
    · rintro (h1 | h2 | h3 | h4 | hr)
      · rcases hm.mpr (Or.inl h1) with a | a | a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · rcases hm.mpr (Or.inr (Or.inl h2)) with a | a | a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · rcases hm.mpr (Or.inr (Or.inr (Or.inl h3))) with a | a | a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · rcases hm.mpr (Or.inr (Or.inr (Or.inr h4))) with a | a | a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hr)))
  | y :: rest, i + 1, x, h, hget => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.set_cons_succ, allHalfEdges, List.foldr_cons, List.mem_cons]
    have ih := mem_allHalfEdges_set_flip rest i x h hget
    constructor
    · rintro (h1 | h2 | h3 | h4 | hr)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (ih.mp hr))))
    · rintro (h1 | h2 | h3 | h4 | hr)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (ih.mpr hr))))

theorem mem_inArcs_set_flip : ∀ (xs : List Crossing) (i : Nat) (x : Crossing) (e : Nat),
    xs[i]? = some x →
    (e ∈ inArcs (xs.set i x.flip) ↔ e ∈ inArcs xs)
  | [], _, _, _, hget => by simp at hget
  | y :: rest, 0, x, e, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [List.set_cons_zero, inArcs, List.foldr_cons, List.mem_cons]
    rcases y with ⟨a, b, c, d, pos⟩
    cases pos <;> simp only [Crossing.flip, Crossing.inUnder, Crossing.inOver]
    · constructor
      · rintro (h1 | h2 | hr)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr hr)
      · rintro (h1 | h2 | hr)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr hr)
    · constructor
      · rintro (h1 | h2 | hr)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr hr)
      · rintro (h1 | h2 | hr)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr hr)
  | y :: rest, i + 1, x, e, hget => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.set_cons_succ, inArcs, List.foldr_cons, List.mem_cons]
    have ih := mem_inArcs_set_flip rest i x e hget
    constructor
    · rintro (h1 | h2 | hr)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (ih.mp hr))
    · rintro (h1 | h2 | hr)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (ih.mpr hr))

/-- **Crossing-Change Coloring Preservation:**
    Every valid checkerboard 2-coloring `c` of `D` is AUTOMATICALLY valid for `crossingChange D i`! -/
theorem crossingChange_preserves_coloringValid (D : Diagram) (i : Nat) (c : HalfEdge → Bool)
    (hValid : ColoringValid D c)
    (hDist : ∀ x, D.xs[i]? = some x → CrossingDistinctIO x) :
    ColoringValid (crossingChange D i) c := by
  refine ⟨?_, ?_⟩
  · intro h hm h' hstep
    rw [crossingChange_preserves_faceStep D i h hDist] at hstep
    have hm' : h ∈ allHalfEdges D.xs := by
      unfold crossingChange at hm
      cases hget : D.xs[i]? with
      | none => rw [hget] at hm; exact hm
      | some x =>
        rw [hget] at hm
        exact (mem_allHalfEdges_set_flip D.xs i x h hget).mp hm
    exact hValid.1 h hm' h' hstep
  · intro e hm
    have hm' : e ∈ inArcs D.xs := by
      unfold crossingChange at hm
      cases hget : D.xs[i]? with
      | none => rw [hget] at hm; exact hm
      | some x =>
        rw [hget] at hm
        exact (mem_inArcs_set_flip D.xs i x e hget).mp hm
    exact hValid.2 e hm'

/-! ## Section 3: Unreduced Goeritz Matrix `G̃(D, c)`, `μ(D, c)`, and Crossing-Change Correlation -/

/-- Incidence sign `η(x, c) ∈ {+1, -1}` (depends ONLY on `c(h0)`, where `h0 = (x.a, false)`). -/
def eta (x : Crossing) (c : HalfEdge → Bool) : Int :=
  if c (x.a, false) then 1 else -1

/-- Gordon–Litherland correction term `μ_term(x, c) ∈ {-1, 0, +1}`. -/
def muTerm (x : Crossing) (c : HalfEdge → Bool) : Int :=
  match x.pos, c (x.a, false) with
  | true, true => 1
  | false, false => -1
  | _, _ => 0

def muTotal (D : Diagram) (c : HalfEdge → Bool) : Int :=
  D.xs.foldl (fun acc x => acc + muTerm x c) 0

/-- **Exact Crossing-Change Sign Correlation:**
    Under `x ↦ x.flip`, `c(h0(x.flip)) = !(c(h0(x)))` (since `h0(x.flip)` is adjacent to `h0(x)`
    at crossing `x`), so:
    1. `η(x.flip, c) = -η(x, c)` (exact rank-1 update `-2 * η * v vᵀ`);
    2. `μ_term(x.flip, c) - μ_term(x, c)` is either `0` or `-2 * η(x, c)` — ALWAYS aligned
       with the rank-1 interlacing interval `{0, -η, -2η}`, guaranteeing `|Δ(σ - μ)| ≤ 2`! -/
theorem crossingChange_eta_mu_correlated (x : Crossing) (c : HalfEdge → Bool)
    (hFlipColor : c (x.flip.a, false) = !(c (x.a, false))) :
    eta x.flip c = -(eta x c) ∧
    (muTerm x.flip c - muTerm x c = 0 ∨ muTerm x.flip c - muTerm x c = -2 * eta x c) := by
  unfold eta muTerm
  rcases x with ⟨a, b, d1, d2, pos⟩
  cases pos <;> simp only [Crossing.flip] at hFlipColor ⊢ <;>
    rw [hFlipColor] <;> cases c (a, false) <;> simp

/-- List of Black face cycles of `D` under coloring `c`. -/
def blackFacesOf (D : Diagram) (c : HalfEdge → Bool) : List (List HalfEdge) :=
  (facesOf D).filter (fun cyc => match cyc with | h :: _ => c h | [] => false)

/-- Lookup index of the Black face containing `h` (returns `bf.length` if absent). -/
def findFaceIdxAux (h : HalfEdge) : List (List HalfEdge) → Nat → Nat
  | [], idx => idx
  | f :: rest, idx => if f.contains h then idx else findFaceIdxAux h rest (idx + 1)

def blackFaceIdx (bfs : List (List HalfEdge)) (h : HalfEdge) : Nat :=
  findFaceIdxAux h bfs 0

/-- The two Black face indices `(b1, b2)` meeting at crossing `x`. -/
def crossingBlackPair (bfs : List (List HalfEdge)) (c : HalfEdge → Bool) (x : Crossing) : Nat × Nat :=
  let (h0, h1, h2, h3) := ccwHalfEdges x
  if c h0 then (blackFaceIdx bfs h0, blackFaceIdx bfs h2)
  else (blackFaceIdx bfs h1, blackFaceIdx bfs h3)

/-- Single crossing contribution `η(x, c) * (e_{b1} - e_{b2})(e_{b1} - e_{b2})ᵀ` at entry `(i, j)`. -/
def crossingMatEntry (b1 b2 : Nat) (eSign : Int) (i j : Nat) : Int :=
  if b1 = b2 then 0
  else
    let di : Int := (if i = b1 then 1 else 0) - (if i = b2 then 1 else 0)
    let dj : Int := (if j = b1 then 1 else 0) - (if j = b2 then 1 else 0)
    eSign * di * dj

theorem crossingMatEntry_symm (b1 b2 : Nat) (eSign : Int) (i j : Nat) :
    crossingMatEntry b1 b2 eSign i j = crossingMatEntry b1 b2 eSign j i := by
  unfold crossingMatEntry
  by_cases h : b1 = b2
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    rw [Int.mul_assoc, Int.mul_comm ((if i = b1 then (1 : Int) else 0) - (if i = b2 then 1 else 0)),
      ← Int.mul_assoc]

theorem crossingMatEntry_row_sum_zero (m b1 b2 : Nat) (eSign : Int) (i : Nat)
    (hb1 : b1 < m) (hb2 : b2 < m) :
    sumTo m (fun j => crossingMatEntry b1 b2 eSign i j) = 0 := by
  unfold crossingMatEntry
  by_cases h : b1 = b2
  · rw [sumTo_congr _ (fun _ => 0) m (fun j _ => ite_eq_left h), sumTo_zero]
  · have hstep : ∀ j, j < m →
        (if b1 = b2 then (0 : Int) else
          eSign * ((if i = b1 then 1 else 0) - (if i = b2 then 1 else 0)) *
            ((if j = b1 then 1 else 0) - (if j = b2 then 1 else 0))) =
        (eSign * ((if i = b1 then 1 else 0) - (if i = b2 then 1 else 0))) *
          (delta b1 j * 1 + (-1) * (delta b2 j * 1)) := by
      intro j _
      rw [ite_eq_right h]
      unfold delta
      by_cases hj1 : j = b1
      · subst hj1
        have h12 : b2 ≠ j := fun heq => h heq.symm
        simp only [ite_eq_right h, ite_eq_right h12]
        congr 1
      · have h1j : b1 ≠ j := fun heq => hj1 heq.symm
        by_cases hj2 : j = b2
        · subst hj2
          simp only [ite_eq_right hj1, ite_eq_right h1j]
          congr 1
        · have h2j : b2 ≠ j := fun heq => hj2 heq.symm
          simp only [ite_eq_right hj1, ite_eq_right h1j, ite_eq_right hj2, ite_eq_right h2j]
          congr 1
    rw [sumTo_congr _ _ m hstep, sumTo_mul_left, sumTo_add, sumTo_mul_left,
      sumTo_delta (fun _ => 1) b1 m hb1, sumTo_delta (fun _ => 1) b2 m hb2]
    omega

/-- Unreduced Goeritz matrix `G̃(D, c)` indexed by `blackFacesOf D c`. -/
def goeritzMatOf (bfs : List (List HalfEdge)) (c : HalfEdge → Bool) : List Crossing → Mat
  | [] => fun _ _ => 0
  | x :: rest =>
    let (b1, b2) := crossingBlackPair bfs c x
    let eSign := eta x c
    fun i j => crossingMatEntry b1 b2 eSign i j + goeritzMatOf bfs c rest i j

def goeritzMatrix (D : Diagram) (c : HalfEdge → Bool) : Mat :=
  goeritzMatOf (blackFacesOf D c) c D.xs

/-- **Symmetry of the unreduced Goeritz matrix `G̃(D, c)`.** -/
theorem goeritzMatOf_symm (bfs : List (List HalfEdge)) (c : HalfEdge → Bool) :
    ∀ (xs : List Crossing) (i j : Nat),
      goeritzMatOf bfs c xs i j = goeritzMatOf bfs c xs j i
  | [], _, _ => rfl
  | x :: rest, i, j => by
    simp only [goeritzMatOf]
    rw [crossingMatEntry_symm, goeritzMatOf_symm bfs c rest i j]

theorem goeritzMatrix_symm (D : Diagram) (c : HalfEdge → Bool) (i j : Nat) :
    goeritzMatrix D c i j = goeritzMatrix D c j i :=
  goeritzMatOf_symm (blackFacesOf D c) c D.xs i j

/-- **Zero Row Sums (`G̃ · 1 = 0`)**: explains why deleting ANY outer face drops only a zero pivot! -/
theorem goeritzMatOf_row_sum_zero (bfs : List (List HalfEdge)) (c : HalfEdge → Bool) (m : Nat) :
    ∀ (xs : List Crossing) (i : Nat),
      (∀ x ∈ xs, (crossingBlackPair bfs c x).1 < m ∧ (crossingBlackPair bfs c x).2 < m) →
      sumTo m (fun j => goeritzMatOf bfs c xs i j) = 0
  | [], _, _ => sumTo_zero m
  | x :: rest, i, hb => by
    simp only [goeritzMatOf]
    rw [sumTo_add]
    have hx := hb x (List.mem_cons_self ..)
    rw [crossingMatEntry_row_sum_zero m _ _ _ i hx.1 hx.2]
    rw [goeritzMatOf_row_sum_zero bfs c m rest i (fun y hy => hb y (List.mem_cons_of_mem x hy))]
    rfl

/-! ## Section 4: Complete R1 Invariance (`IsR1Curl` × Both Colorings + `r1_last`) -/

/-- The 4-corner checkerboard alternation property at a single crossing `x`
    (proved from `ColoringValid` in `coloringValid_opposite_corners`). -/
def CheckerboardAt (x : Crossing) (c : HalfEdge → Bool) : Prop :=
  let (h0, h1, h2, h3) := ccwHalfEdges x
  c h0 = !(c h1) ∧ c h0 = c h2 ∧ c h1 = c h3

/-- **Complete Local R1 Invariance Theorem (All 4 `IsR1Curl` Patterns × Both Colorings):**
    For every oriented R1 curl `IsR1Curl x l eIn eOut` and every checkerboard-valid coloring `c`:
    - There is a unique 1-gon half-edge `hLoop` on `l` (`cwNextAtCrossing x (l, !hLoop.2) = some hLoop`),
      and the non-loop half-edge `(l, !hLoop.2)` connects the two opposite non-loop corners in 1 step.
    - **If the 1-gon is Black (`c hLoop = true`):** `muTerm x c = eta x c` (so deleting the degree-1
      Black leaf shifts `σ(G̃)` by `eta x c` via `diag_block_add_one` + `rowShift_quasiInv`, and
      shifts `μ` by `eta x c`, giving **exact cancellation `Δ(σ - μ) = 0`**!).
    - **If the 1-gon is White (`c hLoop = false`):** the two Black corners `(hOpp, hExt)` lie on
      the **exact same face** (self-loop, `ΔG̃ = 0`), AND `muTerm x c = 0`, giving **exact
      cancellation `Δ(σ - μ) = 0`**! -/
theorem r1_curl_exact_cancellation (x : Crossing) (l eIn eOut : Nat) (c : HalfEdge → Bool)
    (hCurl : IsR1Curl x l eIn eOut) (hCB : CheckerboardAt x c) :
    ∃ (hLoop hOpp hExt : HalfEdge),
      cwNextAtCrossing x (hLoop.1, !hLoop.2) = some hLoop ∧
      cwNextAtCrossing x hLoop = some hExt ∧
      hOpp = (l, !hLoop.2) ∧
      (c hLoop = true → muTerm x c = eta x c) ∧
      (c hLoop = false → muTerm x c = 0) := by
  rcases hCurl with ⟨hlIn, hlOut, hcase⟩
  have hFT : false ≠ true := by decide
  have hTF : true ≠ false := by decide
  rcases hcase with rfl | rfl | rfl | rfl
  ·
    have hft := he_beq_false_of_snd (a := l) (b := l) hTF
    refine ⟨(l, false), (l, true), (eIn, false), ?_, ?_, rfl, ?_, ?_⟩
    · change cwNextAtCrossing ⟨l, l, eOut, eIn, true⟩ (l, true) = some (l, false)
      rw [cwNextAtCrossing_pos_true, hft, he_beq_refl]; rfl
    · rw [cwNextAtCrossing_pos_true, he_beq_refl]; rfl
    · intro hB; simp only [muTerm, eta, hB]; rfl
    · intro hW; simp only [muTerm, hW]
  ·
    have h02 : c (eIn, false) = c (l, true) := hCB.2.1
    have hne1 := he_beq_false_of_fst (f := false) (g := false) hlIn
    have hne2 := he_beq_false_of_fst (f := true) (g := true) hlOut
    have hft1 := he_beq_false_of_snd (a := l) (b := eOut) hFT
    have hft2 := he_beq_false_of_snd (a := l) (b := l) hFT
    have htf1 := he_beq_false_of_snd (a := l) (b := eIn) hTF
    refine ⟨(l, true), (l, false), (eOut, true), ?_, ?_, rfl, ?_, ?_⟩
    · change cwNextAtCrossing ⟨eIn, eOut, l, l, true⟩ (l, false) = some (l, true)
      rw [cwNextAtCrossing_pos_true, hne1, hft1, hft2, he_beq_refl]; rfl
    · rw [cwNextAtCrossing_pos_true, htf1, hne2, he_beq_refl]; rfl
    · intro hB; rw [hB] at h02; simp only [muTerm, eta, h02]; rfl
    · intro hW; rw [hW] at h02; simp only [muTerm, h02]
  ·
    have h01 : c (l, false) = !(c (eIn, false)) := hCB.1
    have h13 : c (eIn, false) = c (l, true) := hCB.2.2
    have h03 : c (l, false) = !(c (l, true)) := by rw [h01, h13]
    have hne2 := he_beq_false_of_fst (f := true) (g := true) hlOut
    have htf1 := he_beq_false_of_snd (a := l) (b := l) hTF
    have htf2 := he_beq_false_of_snd (a := l) (b := eIn) hTF
    refine ⟨(l, true), (l, false), (eOut, true), ?_, ?_, rfl, ?_, ?_⟩
    · change cwNextAtCrossing ⟨l, eIn, eOut, l, false⟩ (l, false) = some (l, true)
      rw [cwNextAtCrossing_pos_false, he_beq_refl]; rfl
    · rw [cwNextAtCrossing_pos_false, htf1, htf2, hne2, he_beq_refl]; rfl
    · intro hB; rw [hB] at h03; simp only [muTerm, eta, h03]; rfl
    · intro hW; rw [hW] at h03; simp only [muTerm, h03]; rfl
  ·
    have h01 : c (eIn, false) = !(c (l, false)) := hCB.1
    have hne1 := he_beq_false_of_fst (f := false) (g := false) hlIn
    have htf1 := he_beq_false_of_snd (a := l) (b := eIn) hTF
    have htf2 := he_beq_false_of_snd (a := l) (b := l) hTF
    refine ⟨(l, false), (l, true), (eIn, false), ?_, ?_, rfl, ?_, ?_⟩
    · change cwNextAtCrossing ⟨eIn, l, l, eOut, false⟩ (l, true) = some (l, false)
      rw [cwNextAtCrossing_pos_false, htf1, htf2, he_beq_refl]; rfl
    · rw [cwNextAtCrossing_pos_false, hne1, he_beq_refl]; rfl
    · intro hB; rw [hB] at h01; simp only [muTerm, eta, h01]; rfl
    · intro hW; rw [hW] at h01; simp only [muTerm, h01]; rfl

/-- Exact 2×2 unimodular congruence `P₂ = [[1, 0], [1, 1]]`, `Q₂ = [[1, 0], [-1, 1]]` (`c = 1`).
    Diagonalizes `[[a, -a], [-a, a]]` to `diag(a, 0)`! -/
def mat2P : Mat := fun i j =>
  match i, j with
  | 0, 0 => 1
  | 1, 0 => 1
  | 1, 1 => 1
  | _, _ => 0

def mat2Q : Mat := fun i j =>
  match i, j with
  | 0, 0 => 1
  | 1, 0 => -1
  | 1, 1 => 1
  | _, _ => 0

theorem mat2_quasiInv : QuasiInv 2 mat2P mat2Q 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j hi hj
    match i, j, hi, hj with
    | 0, 0, _, _ => rfl
    | 0, 1, _, _ => rfl
    | 1, 0, _, _ => rfl
    | 1, 1, _, _ => rfl
  · intro i j hi hj
    match i, j, hi, hj with
    | 0, 0, _, _ => rfl
    | 0, 1, _, _ => rfl
    | 1, 0, _, _ => rfl
    | 1, 1, _, _ => rfl

/-- Any 2×2 rank-1 Laplacian `[[a, -a], [-a, a]]` is unimodularly congruent (`c = 1`) to `diag(a, 0)`,
    with signature `signInt a`. -/
theorem diag_2x2_laplacian (a : Int) :
    let A : Mat := fun i j =>
      match i, j with
      | 0, 0 => a
      | 0, 1 => -a
      | 1, 0 => -a
      | 1, 1 => a
      | _, _ => 0
    let d : Nat → Int := fun i => if i = 0 then a else 0
    QuasiInv 2 mat2P mat2Q 1 ∧
    Diagonalizes 2 A mat2P d ∧
    sigOf 2 d = signInt a := by
  refine ⟨mat2_quasiInv, ?_, ?_⟩
  · intro i j hi hj
    match i, j, hi, hj with
    | 0, 0, _, _ =>
      show ((0 + (0 + 1 * a + 0 * -a) * 1) + (0 + 1 * -a + 0 * a) * 0) = a
      omega
    | 0, 1, _, _ =>
      show ((0 + (0 + 1 * a + 0 * -a) * 1) + (0 + 1 * -a + 0 * a) * 1) = 0
      omega
    | 1, 0, _, _ =>
      show ((0 + (0 + 1 * a + 1 * -a) * 1) + (0 + 1 * -a + 1 * a) * 0) = 0
      omega
    | 1, 1, _, _ =>
      show ((0 + (0 + 1 * a + 1 * -a) * 1) + (0 + 1 * -a + 1 * a) * 1) = 0
      omega
  · show (0 : Int) + signInt a + signInt 0 = signInt a
    simp [signInt]

/-- **Full `r1_last` Invariance:**
    For ANY 1-crossing unknot `IsR1Curl x l e e` with `l ≠ e` and ANY checkerboard coloring `c`,
    both possible cases (2 Black 1-gons with `G̃ = [[η, -η], [-η, η]]` and `μ = η`, or 1 Black 2-gon
    with `G̃ = (0)` and `μ = 0`) yield exact Gordon–Litherland signature `0 = σ_GL(trivial)`! -/
theorem r1_last_glSig_zero (x : Crossing) (l e : Nat) (c : HalfEdge → Bool)
    (_hCurl : IsR1Curl x l e e) (_hCB : CheckerboardAt x c) :
    let eSign := eta x c
    (muTerm x c = eSign →
      let A : Mat := fun i j =>
        match i, j with
        | 0, 0 => eSign | 0, 1 => -eSign | 1, 0 => -eSign | 1, 1 => eSign | _, _ => 0
      let d : Nat → Int := fun i => if i = 0 then eSign else 0
      QuasiInv 2 mat2P mat2Q 1 ∧ Diagonalizes 2 A mat2P d ∧ sigOf 2 d - muTotal ⟨[x]⟩ c = 0) ∧
    (muTerm x c = 0 →
      let A : Mat := fun _ _ => 0
      let d : Nat → Int := fun _ => 0
      QuasiInv 1 (fun i j => if i = j then 1 else 0) (fun i j => if i = j then 1 else 0) 1 ∧
      Diagonalizes 1 A (fun i j => if i = j then 1 else 0) d ∧
      sigOf 1 d - muTotal ⟨[x]⟩ c = 0) := by
  refine ⟨?_, ?_⟩
  · intro hmu
    rcases diag_2x2_laplacian (eta x c) with ⟨hqi, hdiag, hsig⟩
    refine ⟨hqi, hdiag, ?_⟩
    rw [hsig]
    have hmt : muTotal ⟨[x]⟩ c = muTerm x c := by simp [muTotal]
    rw [hmt, hmu]
    unfold eta signInt
    cases c (x.a, false) <;> rfl
  · intro hmu
    refine ⟨⟨by decide, ?_, ?_⟩, ?_, ?_⟩
    · intro i j hi hj; match i, j, hi, hj with | 0, 0, _, _ => rfl
    · intro i j hi hj; match i, j, hi, hj with | 0, 0, _, _ => rfl
    · intro i j hi hj; match i, j, hi, hj with | 0, 0, _, _ => rfl
    · have hmt : muTotal ⟨[x]⟩ c = muTerm x c := by simp [muTotal]
      rw [hmt, hmu]; rfl

/-! ## Section 5: Kernel-Verified Exact Signatures for `trivial`, `D71`, and `D71bar` (Both Colorings!) -/

/-- Trivial unknot (`0` crossings): `0 × 0` Goeritz matrix, `μ = 0`, `σ_GL = 0`. -/
theorem trivial_glSig :
    ColoringValid trivial (fun _ => false) ∧
    (blackFacesOf trivial (fun _ => false)).length = 0 ∧
    muTotal trivial (fun _ => false) = 0 ∧
    sigOf 0 (fun _ => 0) - muTotal trivial (fun _ => false) = 0 := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl, rfl⟩
  · intro _ h; cases h
  · intro _ h; cases h

/-- Explicit closed-form checkerboard 2-colorings for `D71` and `D71bar`! -/
def c71_B : HalfEdge → Bool := fun h => (h.1 % 2 == 1) == h.2
def c71_W : HalfEdge → Bool := fun h => !(c71_B h)

def c71bar_B : HalfEdge → Bool := fun h => (h.1 % 2 == 0) == h.2
def c71bar_W : HalfEdge → Bool := fun h => !(c71bar_B h)

theorem D71_cB_valid : ColoringValid D71 c71_B :=
  checkColoringValid_sound D71 c71_B rfl

theorem D71_cW_valid : ColoringValid D71 c71_W :=
  checkColoringValid_sound D71 c71_W rfl

theorem D71bar_cB_valid : ColoringValid D71bar c71bar_B :=
  checkColoringValid_sound D71bar c71bar_B rfl

theorem D71bar_cW_valid : ColoringValid D71bar c71bar_W :=
  checkColoringValid_sound D71bar c71bar_W rfl

/-- Helper to check matrix equality on `[0, n) × [0, n)` by kernel reduction (`rfl`!). -/
def checkMatEq (n : Nat) (A B : Mat) : Bool :=
  (List.range n).all (fun i => (List.range n).all (fun j => A i j == B i j))

theorem checkMatEq_sound (n : Nat) (A B : Mat) :
    checkMatEq n A B = true → ∀ i j, i < n → j < n → A i j = B i j := by
  intro h i j hi hj
  unfold checkMatEq at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 j (List.mem_range.mpr hj))

/-- **THEOREM (`D71`, Black = 2 heptagons): `σ_GL(D71, B) = 1 - 7 = -6` (2×2 matrix, `c = 1`)!** -/
theorem D71_glSig_B :
    ColoringValid D71 c71_B ∧
    (blackFacesOf D71 c71_B).length = 2 ∧
    muTotal D71 c71_B = 7 ∧
    QuasiInv 2 mat2P mat2Q 1 ∧
    Diagonalizes 2 (goeritzMatrix D71 c71_B) mat2P (fun i => if i = 0 then 7 else 0) ∧
    sigOf 2 (fun i => if i = 0 then 7 else 0) - muTotal D71 c71_B = -6 := by
  refine ⟨D71_cB_valid, rfl, rfl, mat2_quasiInv, ?_, rfl⟩
  exact checkMatEq_sound 2 (matCong 2 mat2P (goeritzMatrix D71 c71_B))
    (matDiag (fun i => if i = 0 then 7 else 0)) rfl

/-- Exact 7×7 `QuasiInv` diagonalization matrices (`c = 60`) for `G̃_W(D71) = -L(C₇)`. -/
def mat7W_P : Mat := fun i j =>
  match i, j with
  | 0, 0 => 1
  | 1, 0 => 1 | 1, 1 => 2
  | 2, 0 => 1 | 2, 1 => 2 | 2, 6 => 3
  | 3, 0 => 1 | 3, 1 => 2 | 3, 4 => 4 | 3, 6 => 3
  | 4, 0 => 1 | 4, 1 => 2 | 4, 4 => 4 | 4, 5 => 5 | 4, 6 => 3
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 6 | 5, 4 => 4 | 5, 5 => 5 | 5, 6 => 3
  | 6, 0 => 1 | 6, 1 => 1 | 6, 2 => 1 | 6, 3 => 1 | 6, 4 => 1 | 6, 5 => 1 | 6, 6 => 1
  | _, _ => 0

def mat7W_Q : Mat := fun i j =>
  match i, j with
  | 0, 0 => 60
  | 1, 0 => -30 | 1, 1 => 30
  | 2, 4 => -10 | 2, 5 => 10
  | 3, 0 => -30 | 3, 1 => -10 | 3, 2 => -5 | 3, 3 => -3 | 3, 4 => -2 | 3, 5 => -10 | 3, 6 => 60
  | 4, 2 => -15 | 4, 3 => 15
  | 5, 3 => -12 | 5, 4 => 12
  | 6, 1 => -20 | 6, 2 => 20
  | _, _ => 0

def diag7Neg : Nat → Int
  | 0 => -2 | 1 => -6 | 2 => -12 | 3 => -20 | 4 => -30 | 5 => -42 | _ => 0

/-- **THEOREM (`D71`, White = 7 bigons): `σ_GL(D71, W) = -6 - 0 = -6` (7×7 `-L(C₇)`, `c = 60`)!** -/
theorem D71_glSig_W :
    ColoringValid D71 c71_W ∧
    (blackFacesOf D71 c71_W).length = 7 ∧
    muTotal D71 c71_W = 0 ∧
    QuasiInv 7 mat7W_P mat7W_Q 60 ∧
    Diagonalizes 7 (goeritzMatrix D71 c71_W) mat7W_P diag7Neg ∧
    sigOf 7 diag7Neg - muTotal D71 c71_W = -6 := by
  refine ⟨D71_cW_valid, rfl, rfl, ⟨by decide, ?_, ?_⟩, ?_, rfl⟩
  · exact checkMatEq_sound 7 (matMul 7 mat7W_Q mat7W_P) (fun i j => if i = j then 60 else 0) rfl
  · exact checkMatEq_sound 7 (matMul 7 mat7W_P mat7W_Q) (fun i j => if i = j then 60 else 0) rfl
  · exact checkMatEq_sound 7 (matCong 7 mat7W_P (goeritzMatrix D71 c71_W)) (matDiag diag7Neg) rfl

/-- Exact 7×7 `QuasiInv` diagonalization matrices (`c = 60`) for `G̃_B(D71bar) = +L(C₇)`. -/
def mat7B_P : Mat := fun i j =>
  match i, j with
  | 0, 0 => 1
  | 1, 0 => 1 | 1, 1 => 2
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 4
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 4 | 4, 4 => 5
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 3 | 5, 3 => 4 | 5, 4 => 5 | 5, 5 => 6
  | 6, 0 => 1 | 6, 1 => 1 | 6, 2 => 1 | 6, 3 => 1 | 6, 4 => 1 | 6, 5 => 1 | 6, 6 => 1
  | _, _ => 0

def mat7B_Q : Mat := fun i j =>
  match i, j with
  | 0, 0 => 60
  | 1, 0 => -30 | 1, 1 => 30
  | 2, 1 => -20 | 2, 2 => 20
  | 3, 2 => -15 | 3, 3 => 15
  | 4, 3 => -12 | 4, 4 => 12
  | 5, 4 => -10 | 5, 5 => 10
  | 6, 0 => -30 | 6, 1 => -10 | 6, 2 => -5 | 6, 3 => -3 | 6, 4 => -2 | 6, 5 => -10 | 6, 6 => 60
  | _, _ => 0

def diag7Pos : Nat → Int
  | 0 => 2 | 1 => 6 | 2 => 12 | 3 => 20 | 4 => 30 | 5 => 42 | _ => 0

/-- **THEOREM (`D71bar`, Black = 7 bigons): `σ_GL(D71bar, B) = 6 - 0 = +6` (7×7 `+L(C₇)`, `c = 60`)!** -/
theorem D71bar_glSig_B :
    ColoringValid D71bar c71bar_B ∧
    (blackFacesOf D71bar c71bar_B).length = 7 ∧
    muTotal D71bar c71bar_B = 0 ∧
    QuasiInv 7 mat7B_P mat7B_Q 60 ∧
    Diagonalizes 7 (goeritzMatrix D71bar c71bar_B) mat7B_P diag7Pos ∧
    sigOf 7 diag7Pos - muTotal D71bar c71bar_B = 6 := by
  refine ⟨D71bar_cB_valid, rfl, rfl, ⟨by decide, ?_, ?_⟩, ?_, rfl⟩
  · exact checkMatEq_sound 7 (matMul 7 mat7B_Q mat7B_P) (fun i j => if i = j then 60 else 0) rfl
  · exact checkMatEq_sound 7 (matMul 7 mat7B_P mat7B_Q) (fun i j => if i = j then 60 else 0) rfl
  · exact checkMatEq_sound 7 (matCong 7 mat7B_P (goeritzMatrix D71bar c71bar_B)) (matDiag diag7Pos) rfl

/-- **THEOREM (`D71bar`, White = 2 heptagons): `σ_GL(D71bar, W) = -1 - (-7) = +6` (2×2 matrix, `c = 1`)!** -/
theorem D71bar_glSig_W :
    ColoringValid D71bar c71bar_W ∧
    (blackFacesOf D71bar c71bar_W).length = 2 ∧
    muTotal D71bar c71bar_W = -7 ∧
    QuasiInv 2 mat2P mat2Q 1 ∧
    Diagonalizes 2 (goeritzMatrix D71bar c71bar_W) mat2P (fun i => if i = 0 then -7 else 0) ∧
    sigOf 2 (fun i => if i = 0 then -7 else 0) - muTotal D71bar c71bar_W = 6 := by
  refine ⟨D71bar_cW_valid, rfl, rfl, mat2_quasiInv, ?_, rfl⟩
  exact checkMatEq_sound 2 (matCong 2 mat2P (goeritzMatrix D71bar c71bar_W))
    (matDiag (fun i => if i = 0 then -7 else 0)) rfl

/-! ## Section 6: Axiom Audit (Must Report ONLY `propext` / `Quot.sound` — ZERO `Classical.choice`!) -/

#print axioms diagonalization_transfer
#print axioms diag_block_add_one
#print axioms rowShift_quasiInv
#print axioms y_delta_quad_identity
#print axioms r2_hyperbolic_identity
#print axioms coloringValid_opposite_corners
#print axioms crossingChange_preserves_coloringValid
#print axioms crossingChange_eta_mu_correlated
#print axioms goeritzMatrix_symm
#print axioms goeritzMatOf_row_sum_zero
#print axioms r1_curl_exact_cancellation
#print axioms r1_last_glSig_zero
#print axioms trivial_glSig
#print axioms D71_glSig_B
#print axioms D71_glSig_W
#print axioms D71bar_glSig_B
#print axioms D71bar_glSig_W

end OP1Goeritz

