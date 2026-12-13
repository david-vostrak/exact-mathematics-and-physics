-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import GoeritzCore

/-!
# Gordon–Litherland / Goeritz Reidemeister Move Engine (`GoeritzMoves.lean`)

Zero-Mathlib (`Init`-only + `import GoeritzCore`), zero-`Classical.choice`, zero-`sorry`,
zero-`native_decide` Lean 4 implementation of the combinatorial Goeritz signature transport
for OP-1 (`¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar`).

## Interface Compatibility (`SigLaws`)
Parameterized cleanly by `SigLaws`, whose 7 fields match the already-proved, zero-Choice
theorems of `SylvesterSEquiv.lean` (`matSig`, `matSig_congr_mat`, `matSig_eq_of_diagForm`,
`sig_cong_quasiInv`, `sig_blockDiag`, `sig_stabHyperbolic`, `sig_rank1_perturb_nonneg`,
`sig_rank1_perturb_nonpos`) 1-to-1.

## Contents
- **Section 1:** `SigLaws` interface + derived zero-block, permutation, and column-shift laws.
- **Section 2:** Unimodular Master Congruence Theorems for ALL four topological operations:
  1. `sig_r1_leaf_elimination`: Black 1-gon leaf (`colShiftMat`, `c = 1`) shifts `σ` by `signInt η`.
  2. `sig_r2_black_bigon_elimination`: Black 2-gon merge (`colShiftMat`, `c = 1` → `stabHyperbolic`)
     preserves `σ` identically (`Δσ = 0`).
  3. `sig_r3_y_delta_elimination`: Star-triangle $Y$-$\Delta$ (`colShiftMat`, `c = 1`) shifts `σ`
     by `signInt ε` (`ε = η₁ + η₂ + η₃ ∈ {±1}`), valid even when exterior faces coincide!
  4. `sig_crossing_change_bound`: Rank-1 update `-2η v vᵀ` + correlated `Δμ ∈ {0, -2η}` gives
     `|Δ(σ - μ)| ≤ 2`.
- **Section 3:** `FaceReach`, `BlackChart`, `chartGoeritz`, `chartGLSig` + kernel-verified
  `trivial_chartGLSig = 0`, `D71_chartGLSig_B = -6`, `D71bar_chartGLSig_W = +6`.
- **Section 4:** Complete, zero-sorry `RMStep` and `crossingChange` transport theorems:
  - `iso_glSig_transport` (forward + backward),
  - `crossingChange_glSig_bound`,
  - `r1_last_glSig_transport` (forward + backward),
  - `r1_cons_glSig_transport` (all 4 `IsR1Curl` patterns, forward + backward),
  - `r2_bigon_local_structure` (all 8 `IsR2Bigon` patterns) + `r2_cons_glSig_transport`,
  - `r3_triangle_local_structure` (all 16 valid `IsR3Triangle` patterns) + `r3_cons_glSig_transport`.
- **Section 5:** Master induction `reach_chartGLSig_bound`, `not_unknotsIn_2_D71`,
  `not_unknotsIn_2_D71bar`, and complete `#print axioms` audit.
-/

namespace OP1GoeritzMoves

open OP1Unknotting
open OP1Goeritz

/-- Constructive (choice-free) case split using `Decidable` instead of `Classical.em`. -/
local macro "dby_cases " h:ident " : " p:term : tactic =>
  `(tactic| refine dite ($p) (fun $h => ?_) (fun $h => ?_))

/-! ## Section 1: `SigLaws` Interface (Exact 1-to-1 Match to `SylvesterSEquiv`) -/

def Sym (n : Nat) (A : Mat) : Prop :=
  ∀ i, i < n → ∀ j, j < n → A i j = A j i

def blockDiag (m : Nat) (A B : Mat) : Mat :=
  fun i j =>
    if i < m ∧ j < m then A i j
    else if m ≤ i ∧ m ≤ j then B (i - m) (j - m)
    else 0

def stabHyperbolic (n : Nat) (M : Mat) (v : Nat → Int) (a s : Int) : Mat :=
  fun i j =>
    if i < n ∧ j < n then M i j
    else if i < n ∧ j = n then v i
    else if i = n ∧ j < n then v j
    else if i = n ∧ j = n then a
    else if i = n ∧ j = n + 1 then s
    else if i = n + 1 ∧ j = n then s
    else 0

/-- Abstract signature engine matching `SylvesterSEquiv.lean` 1-to-1. -/
structure SigLaws where
  matSig : Nat → Mat → Int
  congr_mat : ∀ (n : Nat) (A B : Mat), Sym n A →
    (∀ i, i < n → ∀ j, j < n → A i j = B i j) → matSig n A = matSig n B
  eq_of_diag : ∀ (n : Nat) (A P Q : Mat) (c : Int) (d : Nat → Int),
    Sym n A → QuasiInv n P Q c → Diagonalizes n A P d → matSig n A = sigOf n d
  cong_quasiInv : ∀ (n : Nat) (A P Q : Mat) (c : Int),
    Sym n A → QuasiInv n P Q c → matSig n (matCong n P A) = matSig n A
  blockDiag_sig : ∀ (m n : Nat) (A B : Mat),
    Sym m A → Sym n B → matSig (m + n) (blockDiag m A B) = matSig m A + matSig n B
  stabHyperbolic_sig : ∀ (n : Nat) (M : Mat) (v : Nat → Int) (a s : Int),
    Sym n M → s ≠ 0 → matSig (n + 2) (stabHyperbolic n M v a s) = matSig n M
  rank1_nonneg : ∀ (n : Nat) (M1 M2 : Mat) (α : Int) (u : Nat → Int),
    Sym n M1 → 0 ≤ α →
    (∀ i, i < n → ∀ j, j < n → M2 i j = M1 i j + α * (u i * u j)) →
    0 ≤ matSig n M2 - matSig n M1 ∧ matSig n M2 - matSig n M1 ≤ 2
  rank1_nonpos : ∀ (n : Nat) (M1 M2 : Mat) (α : Int) (u : Nat → Int),
    Sym n M1 → α ≤ 0 →
    (∀ i, i < n → ∀ j, j < n → M2 i j = M1 i j + α * (u i * u j)) →
    -2 ≤ matSig n M2 - matSig n M1 ∧ matSig n M2 - matSig n M1 ≤ 0

/-! ### Derived Matrix & Congruence Helpers -/

theorem matSig_zero (S : SigLaws) (n : Nat) : S.matSig n (fun _ _ => 0) = 0 := by
  have hSym : Sym n (fun _ _ => 0) := fun _ _ _ _ => rfl
  let I : Mat := fun i j => if i = j then 1 else 0
  have hQI : QuasiInv n I I 1 := by
    refine ⟨by decide, ?_, ?_⟩
    · intro i j hi _
      show sumTo n (fun k => delta i k * (if k = j then (1 : Int) else 0)) = _
      exact sumTo_delta (fun k => if k = j then 1 else 0) i n hi
    · intro i j hi _
      show sumTo n (fun k => delta i k * (if k = j then (1 : Int) else 0)) = _
      exact sumTo_delta (fun k => if k = j then 1 else 0) i n hi
  have hD : Diagonalizes n (fun _ _ => 0) I (fun _ => 0) := by
    intro i j _ _
    unfold matCong matMul matDiag
    have hz1 : ∀ (k : Nat), sumTo n (fun l => I i l * (0 : Int)) = 0 := fun _ => by
      rw [sumTo_congr _ (fun _ => 0) n (fun _ _ => Int.mul_zero _), sumTo_zero]
    rw [sumTo_congr _ (fun _ => 0) n (fun k _ => by rw [hz1 k, Int.zero_mul]), sumTo_zero]
    dby_cases hij : i = j
    · rw [ite_eq_left hij]
    · rw [ite_eq_right hij]
  rw [S.eq_of_diag n (fun _ _ => 0) I I 1 (fun _ => 0) hSym hQI hD]
  unfold sigOf
  rw [sumTo_congr (fun _ => signInt 0) (fun _ => 0) n (fun _ _ => rfl), sumTo_zero]

theorem matSig_1x1 (S : SigLaws) (a : Int) : S.matSig 1 (fun _ _ => a) = signInt a := by
  have hSym : Sym 1 (fun _ _ => a) := fun _ _ _ _ => rfl
  let I : Mat := fun i j => if i = j then 1 else 0
  have hQI : QuasiInv 1 I I 1 := by
    refine ⟨by decide, ?_, ?_⟩
    · intro i j hi hj; match i, j, hi, hj with | 0, 0, _, _ => rfl
    · intro i j hi hj; match i, j, hi, hj with | 0, 0, _, _ => rfl
  have hD : Diagonalizes 1 (fun _ _ => a) I (fun _ => a) := by
    intro i j hi hj
    match i, j, hi, hj with
    | 0, 0, _, _ =>
      show (0 + (0 + 1 * a) * 1) = a
      omega
  rw [S.eq_of_diag 1 (fun _ _ => a) I I 1 (fun _ => a) hSym hQI hD]
  show 0 + signInt a = signInt a
  omega

/-- Adding `k` zero rows/columns to the end of `A` preserves `matSig`. -/
theorem matSig_pad_zero (S : SigLaws) (n k : Nat) (A : Mat) (hA : Sym n A)
    (hZero : ∀ i j, (n ≤ i ∨ n ≤ j) → A i j = 0) :
    S.matSig (n + k) A = S.matSig n A := by
  have hSymBig : Sym (n + k) A := by
    intro i _ j _
    dby_cases hi : i < n
    · dby_cases hj : j < n
      · exact hA i hi j hj
      · rw [hZero i j (Or.inr (by omega)), hZero j i (Or.inl (by omega))]
    · rw [hZero i j (Or.inl (by omega)), hZero j i (Or.inr (by omega))]
  have hEq : ∀ i, i < n + k → ∀ j, j < n + k → A i j = blockDiag n A (fun _ _ => 0) i j := by
    intro i _ j _
    unfold blockDiag
    dby_cases hi : i < n
    · dby_cases hj : j < n
      · rw [ite_eq_left ⟨hi, hj⟩]
      · have hnj : n ≤ j := by omega
        rw [ite_eq_right (fun h => hj h.2), ite_eq_right (fun h => by have := h.1; omega), hZero i j (Or.inr hnj)]
    · have hni : n ≤ i := by omega
      rw [ite_eq_right (fun h => hi h.1), hZero i j (Or.inl hni)]
      dby_cases hj : n ≤ j
      · rw [ite_eq_left ⟨hni, hj⟩]
      · rw [ite_eq_right (fun h => hj h.2)]
  rw [S.congr_mat (n + k) A (blockDiag n A (fun _ _ => 0)) hSymBig hEq,
    S.blockDiag_sig n k A (fun _ _ => 0) hA (fun _ _ _ _ => rfl),
    matSig_zero S k, Int.add_zero]

/-- Permutation matrix `(P_π)_{i, j} = δ_{j, π i}` so `(P_π A P_πᵀ)_{i, j} = A (π i) (π j)`. -/
def permMat (π : Nat → Nat) : Mat :=
  fun i j => if j = π i then 1 else 0

theorem permMat_quasiInv (n : Nat) (π πInv : Nat → Nat)
    (hLt : ∀ i, i < n → π i < n) (hInvLt : ∀ i, i < n → πInv i < n)
    (hL : ∀ i, i < n → πInv (π i) = i) (hR : ∀ i, i < n → π (πInv i) = i) :
    QuasiInv n (permMat π) (permMat πInv) 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j hi hj
    unfold matMul permMat
    have h1 : ∀ k, k < n →
        (if k = πInv i then (1 : Int) else 0) * (if j = π k then 1 else 0) =
        delta (πInv i) k * (if j = π k then 1 else 0) := by
      intro k _; unfold delta
      dby_cases hk : k = πInv i
      · subst hk; rfl
      · have hne : πInv i ≠ k := fun h => hk h.symm
        rw [ite_eq_right hk, ite_eq_right hne]
    rw [sumTo_congr _ _ n h1, sumTo_delta _ (πInv i) n (hInvLt i hi), hR i hi]
    dby_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm
      rw [ite_eq_right hji, ite_eq_right hij]
  · intro i j hi hj
    unfold matMul permMat
    have h1 : ∀ k, k < n →
        (if k = π i then (1 : Int) else 0) * (if j = πInv k then 1 else 0) =
        delta (π i) k * (if j = πInv k then 1 else 0) := by
      intro k _; unfold delta
      dby_cases hk : k = π i
      · subst hk; rfl
      · have hne : π i ≠ k := fun h => hk h.symm
        rw [ite_eq_right hk, ite_eq_right hne]
    rw [sumTo_congr _ _ n h1, sumTo_delta _ (π i) n (hLt i hi), hL i hi]
    dby_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm
      rw [ite_eq_right hji, ite_eq_right hij]

theorem matCong_permMat (n : Nat) (π : Nat → Nat) (hLt : ∀ i, i < n → π i < n)
    (A : Mat) (i j : Nat) (hi : i < n) (hj : j < n) :
    matCong n (permMat π) A i j = A (π i) (π j) := by
  unfold matCong matMul matTrans permMat
  have h1 : ∀ k, k < n →
      sumTo n (fun l => (if l = π i then (1 : Int) else 0) * A l k) = A (π i) k := by
    intro k _
    have hs : ∀ l, l < n → (if l = π i then (1 : Int) else 0) * A l k = delta (π i) l * A l k := by
      intro l _; unfold delta
      dby_cases hl : l = π i
      · subst hl; rfl
      · have hne : π i ≠ l := fun h => hl h.symm
        rw [ite_eq_right hl, ite_eq_right hne]
    rw [sumTo_congr _ _ n hs, sumTo_delta (fun l => A l k) (π i) n (hLt i hi)]
  rw [sumTo_congr _ (fun k => delta (π j) k * A (π i) k) n (fun k hk => by
    rw [h1 k hk]; unfold delta
    dby_cases hk' : k = π j
    · subst hk'; rw [ite_eq_left rfl, Int.mul_one, Int.one_mul]
    · have hne : π j ≠ k := fun h => hk' h.symm
      rw [ite_eq_right hk', ite_eq_right hne, Int.mul_zero, Int.zero_mul])]
  exact sumTo_delta (fun k => A (π i) k) (π j) n (hLt j hj)

/-- Signature invariance under arbitrary bijection re-indexing of `[0, n)`. -/
theorem matSig_perm (S : SigLaws) (n : Nat) (π πInv : Nat → Nat) (A : Mat)
    (hA : Sym n A)
    (hLt : ∀ i, i < n → π i < n) (hInvLt : ∀ i, i < n → πInv i < n)
    (hL : ∀ i, i < n → πInv (π i) = i) (hR : ∀ i, i < n → π (πInv i) = i) :
    S.matSig n (fun i j => A (π i) (π j)) = S.matSig n A := by
  have hQI := permMat_quasiInv n π πInv hLt hInvLt hL hR
  have hSymP : Sym n (fun i j => A (π i) (π j)) :=
    fun i hi j hj => hA (π i) (hLt i hi) (π j) (hLt j hj)
  have hEq : ∀ i, i < n → ∀ j, j < n →
      (fun i j => A (π i) (π j)) i j = matCong n (permMat π) A i j :=
    fun i hi j hj => (matCong_permMat n π hLt A i j hi hj).symm
  rw [S.congr_mat n _ _ hSymP hEq, S.cong_quasiInv n A (permMat π) (permMat πInv) 1 hA hQI]

/-- Transposition bijection swapping two indices `a, b < n`. -/
def swapIdx (a b i : Nat) : Nat :=
  if i = a then b else if i = b then a else i

theorem swapIdx_lt (n a b i : Nat) (ha : a < n) (hb : b < n) (hi : i < n) :
    swapIdx a b i < n := by
  unfold swapIdx
  dby_cases h1 : i = a
  · rw [ite_eq_left h1]; exact hb
  · rw [ite_eq_right h1]
    dby_cases h2 : i = b
    · rw [ite_eq_left h2]; exact ha
    · rw [ite_eq_right h2]; exact hi

theorem swapIdx_invol (a b i : Nat) : swapIdx a b (swapIdx a b i) = i := by
  unfold swapIdx
  dby_cases h1 : i = a
  · subst h1
    rw [ite_eq_left rfl]
    dby_cases hab : b = i
    · subst hab; rw [ite_eq_left rfl]
    · rw [ite_eq_right hab, ite_eq_left rfl]
  · rw [ite_eq_right h1]
    dby_cases h2 : i = b
    · subst h2
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

theorem matSig_swap (S : SigLaws) (n a b : Nat) (A : Mat) (hA : Sym n A)
    (ha : a < n) (hb : b < n) :
    S.matSig n (fun i j => A (swapIdx a b i) (swapIdx a b j)) = S.matSig n A :=
  matSig_perm S n (swapIdx a b) (swapIdx a b) A hA
    (fun i hi => swapIdx_lt n a b i ha hb hi)
    (fun i hi => swapIdx_lt n a b i ha hb hi)
    (fun i _ => swapIdx_invol a b i)
    (fun i _ => swapIdx_invol a b i)

/-! ## Section 2: Universal Unimodular Column-Shift Engine (`R1`, `R2`, `R3`, `CC`) -/

/-- General unimodular column-shift matrix `P = I + w · e_{col}ᵀ` (`w col = 0`).
    Satisfies `(P u)_i = u_i + w_i * u_{col}`, with exact inverse `w ↦ -w` (`c = 1`). -/
def colShiftMat (col : Nat) (w : Nat → Int) : Mat :=
  fun i j => (if i = j then 1 else 0) + (if j = col then w i else 0)

def colShiftInv (col : Nat) (w : Nat → Int) : Mat :=
  fun i j => (if i = j then 1 else 0) - (if j = col then w i else 0)

theorem colShift_quasiInv (m col : Nat) (w : Nat → Int) (hcol : col < m) (hw : w col = 0) :
    QuasiInv m (colShiftMat col w) (colShiftInv col w) 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j hi hj
    unfold matMul colShiftInv colShiftMat
    dby_cases hjc : j = col
    · subst hjc
      have h1 : ∀ k, k < m →
          ((if i = k then (1 : Int) else 0) - (if k = j then w i else 0)) *
          ((if k = j then (1 : Int) else 0) + (if j = j then w k else 0)) =
          delta i k * ((if k = j then 1 else 0) + w k) +
          (-1) * (delta j k * w i) := by
        intro k _
        unfold delta
        dby_cases hkj : k = j
        · subst hkj
          simp only [ite_true, hw, Int.add_zero, Int.mul_one]
          dby_cases hik : i = k
          · subst hik; simp only [ite_true, hw]; omega
          · simp only [ite_eq_right hik]; omega
        · have hjk : j ≠ k := fun h => hkj h.symm
          simp only [ite_true, ite_eq_right hkj, ite_eq_right hjk, Int.sub_zero, Int.zero_add,
            Int.zero_mul, Int.mul_zero, Int.add_zero]
      rw [sumTo_congr _ _ m h1, sumTo_add, sumTo_delta _ i m hi, sumTo_mul_left,
        sumTo_delta (fun _ => w i) j m hcol]
      omega
    · have h1 : ∀ k, k < m →
          ((if i = k then (1 : Int) else 0) - (if k = col then w i else 0)) *
          ((if k = j then (1 : Int) else 0) + (if j = col then w k else 0)) =
          delta i k * (if k = j then 1 else 0) := by
        intro k _
        unfold delta
        rw [ite_eq_right hjc, Int.add_zero]
        dby_cases hkj : k = j
        · subst hkj; rw [ite_eq_right hjc, Int.sub_zero]
        · rw [ite_eq_right hkj, Int.mul_zero, Int.mul_zero]
      rw [sumTo_congr _ _ m h1, sumTo_delta _ i m hi]
  · intro i j hi hj
    unfold matMul colShiftMat colShiftInv
    dby_cases hjc : j = col
    · subst hjc
      have h1 : ∀ k, k < m →
          ((if i = k then (1 : Int) else 0) + (if k = j then w i else 0)) *
          ((if k = j then (1 : Int) else 0) - (if j = j then w k else 0)) =
          delta i k * ((if k = j then 1 else 0) - w k) +
          delta j k * w i := by
        intro k _
        unfold delta
        dby_cases hkj : k = j
        · subst hkj
          simp only [ite_true, hw, Int.sub_zero, Int.mul_one]
          dby_cases hik : i = k
          · subst hik; simp only [ite_true, hw]; omega
          · simp only [ite_eq_right hik]; omega
        · have hjk : j ≠ k := fun h => hkj h.symm
          simp only [ite_true, ite_eq_right hkj, ite_eq_right hjk, Int.add_zero, Int.zero_sub,
            Int.zero_mul]
      rw [sumTo_congr _ _ m h1, sumTo_add, sumTo_delta _ i m hi,
        sumTo_delta (fun _ => w i) j m hcol]
      omega
    · have h1 : ∀ k, k < m →
          ((if i = k then (1 : Int) else 0) + (if k = col then w i else 0)) *
          ((if k = j then (1 : Int) else 0) - (if j = col then w k else 0)) =
          delta i k * (if k = j then 1 else 0) := by
        intro k _
        unfold delta
        rw [ite_eq_right hjc, Int.sub_zero]
        dby_cases hkj : k = j
        · subst hkj; rw [ite_eq_right hjc, Int.add_zero]
        · rw [ite_eq_right hkj, Int.mul_zero, Int.mul_zero]
      rw [sumTo_congr _ _ m h1, sumTo_delta _ i m hi]

theorem matCong_add (m : Nat) (P A B : Mat) (i j : Nat) :
    matCong m P (fun a b => A a b + B a b) i j = matCong m P A i j + matCong m P B i j := by
  unfold matCong matMul
  have h1 : ∀ k, k < m →
      sumTo m (fun l => P i l * (A l k + B l k)) * matTrans P k j =
      sumTo m (fun l => P i l * A l k) * matTrans P k j +
      sumTo m (fun l => P i l * B l k) * matTrans P k j := by
    intro k _
    rw [sumTo_congr _ (fun l => P i l * A l k + P i l * B l k) m (fun _ _ => Int.mul_add _ _ _),
      sumTo_add, Int.add_mul]
  rw [sumTo_congr _ _ m h1, sumTo_add]

theorem matCong_rank1 (m : Nat) (P : Mat) (α : Int) (u : Nat → Int) (i j : Nat) :
    matCong m P (fun a b => α * u a * u b) i j =
      α * sumTo m (fun a => P i a * u a) * sumTo m (fun b => P j b * u b) := by
  unfold matCong matMul matTrans
  have h1 : ∀ k, k < m →
      sumTo m (fun l => P i l * (α * u l * u k)) * P j k =
      (α * sumTo m (fun a => P i a * u a)) * (P j k * u k) := by
    intro k _
    have hs : sumTo m (fun l => P i l * (α * u l * u k)) =
        (α * sumTo m (fun a => P i a * u a)) * u k := by
      rw [← sumTo_mul_left α, ← sumTo_mul_right (u k)]
      refine sumTo_congr _ _ m (fun l _ => ?_)
      calc P i l * (α * u l * u k)
          = P i l * (α * (u l * u k)) := by rw [Int.mul_assoc α (u l) (u k)]
        _ = α * (P i l * (u l * u k)) := Int.mul_left_comm (P i l) α (u l * u k)
        _ = α * (P i l * u l * u k) := by rw [Int.mul_assoc (P i l) (u l) (u k)]
        _ = α * (P i l * u l) * u k := (Int.mul_assoc α (P i l * u l) (u k)).symm
    rw [hs, Int.mul_assoc, Int.mul_comm (u k) (P j k)]
  rw [sumTo_congr _ _ m h1, sumTo_mul_left]

theorem colShift_apply_vec (m col : Nat) (w u : Nat → Int) (i : Nat)
    (hi : i < m) (hcol : col < m) :
    sumTo m (fun a => colShiftMat col w i a * u a) = u i + w i * u col := by
  unfold colShiftMat
  have h1 : ∀ a, a < m →
      ((if i = a then (1 : Int) else 0) + (if a = col then w i else 0)) * u a =
      delta i a * u a + delta col a * (w i * u a) := by
    intro a _; unfold delta
    dby_cases hia : i = a
    · rw [ite_eq_left hia]
      dby_cases hac : a = col
      · have hca : col = a := hac.symm
        rw [ite_eq_left hac, ite_eq_left hca, Int.add_mul, Int.one_mul, Int.one_mul]
      · have hca : col ≠ a := fun h => hac h.symm
        rw [ite_eq_right hac, ite_eq_right hca, Int.add_zero, Int.zero_mul, Int.add_zero]
    · rw [ite_eq_right hia, Int.zero_add, Int.zero_mul, Int.zero_add]
      dby_cases hac : a = col
      · have hca : col = a := hac.symm
        rw [ite_eq_left hac, ite_eq_left hca, Int.one_mul]
      · have hca : col ≠ a := fun h => hac h.symm
        rw [ite_eq_right hac, ite_eq_right hca, Int.zero_mul, Int.zero_mul]
  rw [sumTo_congr _ _ m h1, sumTo_add, sumTo_delta u i m hi,
    sumTo_delta (fun a => w i * u a) col m hcol]

/-- If `A` has zero row `col` and zero column `col`, then `colShiftMat col w` fixes `A` identically! -/
theorem matCong_colShift_of_zero_rc (m col : Nat) (w : Nat → Int) (A : Mat)
    (hcol : col < m) (hZeroR : ∀ j, A col j = 0) (hZeroC : ∀ i, A i col = 0)
    (i j : Nat) (hi : i < m) (hj : j < m) :
    matCong m (colShiftMat col w) A i j = A i j := by
  unfold matCong matMul matTrans
  have h1 : ∀ k, k < m →
      sumTo m (fun l => colShiftMat col w i l * A l k) = A i k := by
    intro k _
    rw [colShift_apply_vec m col w (fun l => A l k) i hi hcol, hZeroR k, Int.mul_zero, Int.add_zero]
  rw [sumTo_congr _ (fun k => colShiftMat col w j k * A i k) m (fun k hk => by
    rw [h1 k hk, Int.mul_comm])]
  rw [colShift_apply_vec m col w (fun k => A i k) j hj hcol, hZeroC i, Int.mul_zero, Int.add_zero]

/-- **Master Algebraic Theorem 1 (`R1` Black 1-gon Leaf Elimination):**
    If `A` (`(n+1) × (n+1)`) = `A_rest + η * (e_n - e_k)(e_n - e_k)ᵀ` where `A_rest` has zero
    row/col `n` and `k < n`, then `matSig (n+1) A = matSig n A_rest + signInt η`! -/
theorem sig_r1_leaf_elimination (S : SigLaws) (n k : Nat) (η : Int) (A_rest : Mat)
    (hk : k < n) (hSym : Sym n A_rest)
    (hZeroR : ∀ j, A_rest n j = 0) (hZeroC : ∀ i, A_rest i n = 0) :
    let u : Nat → Int := fun a => (if a = n then 1 else 0) - (if a = k then 1 else 0)
    let A : Mat := fun i j => A_rest i j + η * u i * u j
    S.matSig (n + 1) A = S.matSig n A_rest + signInt η := by
  intro u A
  have hSymA : Sym (n + 1) A := by
    intro i hi j hj
    show A_rest i j + η * u i * u j = A_rest j i + η * u j * u i
    have hr : A_rest i j = A_rest j i := by
      dby_cases hi' : i < n
      · dby_cases hj' : j < n
        · exact hSym i hi' j hj'
        · have hjEq : j = n := by omega
          subst hjEq; rw [hZeroC i, hZeroR i]
      · have hiEq : i = n := by omega
        subst hiEq; rw [hZeroR j, hZeroC j]
    rw [hr, Int.mul_assoc η (u i) (u j), Int.mul_comm (u i) (u j), ← Int.mul_assoc]
  let w : Nat → Int := fun i => if i = k then 1 else 0
  have hw : w n = 0 := by
    show (if n = k then (1 : Int) else 0) = 0
    have hne : n ≠ k := by omega
    rw [ite_eq_right hne]
  let P := colShiftMat n w
  let Q := colShiftInv n w
  have hQI := colShift_quasiInv (n + 1) n w (Nat.lt_succ_self n) hw
  have hCong := S.cong_quasiInv (n + 1) A P Q 1 hSymA hQI
  have hPu : ∀ i, i < n + 1 → sumTo (n + 1) (fun a => P i a * u a) = if i = n then 1 else 0 := by
    intro i hi
    rw [colShift_apply_vec (n + 1) n w u i hi (Nat.lt_succ_self n)]
    have hun : u n = 1 := by
      show (if n = n then (1 : Int) else 0) - (if n = k then 1 else 0) = 1
      have hne : n ≠ k := by omega
      rw [ite_eq_left rfl, ite_eq_right hne]; rfl
    rw [hun, Int.mul_one]
    show ((if i = n then (1 : Int) else 0) - (if i = k then 1 else 0)) + (if i = k then 1 else 0) =
      if i = n then 1 else 0
    omega
  have hSymPA : Sym (n + 1) (matCong (n + 1) P A) := by
    intro i hi j hj
    rw [matCong_add, matCong_add,
      matCong_colShift_of_zero_rc (n + 1) n w A_rest (Nat.lt_succ_self n) hZeroR hZeroC i j hi hj,
      matCong_colShift_of_zero_rc (n + 1) n w A_rest (Nat.lt_succ_self n) hZeroR hZeroC j i hj hi,
      matCong_rank1, matCong_rank1, hPu i hi, hPu j hj]
    have hr : A_rest i j = A_rest j i := by
      dby_cases hi' : i < n
      · dby_cases hj' : j < n
        · exact hSym i hi' j hj'
        · have hjEq : j = n := by omega
          subst hjEq; rw [hZeroC i, hZeroR i]
      · have hiEq : i = n := by omega
        subst hiEq; rw [hZeroR j, hZeroC j]
    rw [hr, Int.mul_assoc η, Int.mul_comm (if i = n then (1 : Int) else 0), ← Int.mul_assoc]
  have hEq : ∀ i, i < n + 1 → ∀ j, j < n + 1 →
      matCong (n + 1) P A i j = blockDiag n A_rest (fun _ _ => η) i j := by
    intro i hi j hj
    rw [matCong_add,
      matCong_colShift_of_zero_rc (n + 1) n w A_rest (Nat.lt_succ_self n) hZeroR hZeroC i j hi hj,
      matCong_rank1, hPu i hi, hPu j hj]
    unfold blockDiag
    dby_cases hi' : i < n
    · dby_cases hj' : j < n
      · have hni : i ≠ n := by omega
        have hnj : j ≠ n := by omega
        rw [ite_eq_right hni, ite_eq_right hnj, ite_eq_left (⟨hi', hj'⟩ : i < n ∧ j < n)]; omega
      · have hjn : j = n := by omega
        have hni : i ≠ n := by omega
        rw [hjn, hZeroC i, ite_eq_right hni, ite_eq_left rfl,
          ite_eq_right (fun h : i < n ∧ n < n => by have := h.2; omega),
          ite_eq_right (fun h : n ≤ i ∧ n ≤ n => by have := h.1; omega)]; omega
    · have hin : i = n := by omega
      dby_cases hj' : j < n
      · have hnj : j ≠ n := by omega
        rw [hin, hZeroR j, ite_eq_left rfl, ite_eq_right hnj,
          ite_eq_right (fun h : n < n ∧ j < n => by have := h.1; omega),
          ite_eq_right (fun h : n ≤ n ∧ n ≤ j => by have := h.2; omega)]; omega
      · have hjn : j = n := by omega
        rw [hin, hjn, hZeroR n, ite_eq_left rfl,
          ite_eq_right (fun h : n < n ∧ n < n => by have := h.1; omega),
          ite_eq_left (⟨Nat.le_refl n, Nat.le_refl n⟩ : n ≤ n ∧ n ≤ n)]
        dsimp only; omega
  rw [← hCong, S.congr_mat (n + 1) _ _ hSymPA hEq,
    S.blockDiag_sig n 1 A_rest (fun _ _ => η) hSym (fun _ _ _ _ => rfl),
    matSig_1x1 S η]

/-- **Master Algebraic Theorem 2 (`R2` Black 2-gon Hyperbolic Elimination):**
    For `A = A_rest + ε (e_{n+1} - e_n)² - ε (e_{n+1} - e_k)²` on `(n+2) × (n+2)` where
    `A_rest` has zero row/col `n+1`, `k < n`, and `ε ≠ 0`, unimodular column-shift
    `P = colShiftMat n (delta k)` transforms `A` **entry-for-entry** into
    `stabHyperbolic n A_merged v a (-ε)`, where `A_merged` is `A_rest` with index `n`
    merged into index `k` (add row/col `n` into row/col `k`)!
    Hence `matSig (n+2) A = matSig n A_merged`! -/
theorem sig_r2_black_bigon_elimination (S : SigLaws) (n k : Nat) (ε : Int) (A_rest : Mat)
    (hk : k < n) (hε : ε ≠ 0) (hSym : Sym (n + 1) A_rest)
    (hZeroR : ∀ j, A_rest (n + 1) j = 0) (hZeroC : ∀ i, A_rest i (n + 1) = 0) :
    let u1 : Nat → Int := fun a => (if a = n + 1 then 1 else 0) - (if a = n then 1 else 0)
    let u2 : Nat → Int := fun a => (if a = n + 1 then 1 else 0) - (if a = k then 1 else 0)
    let A : Mat := fun i j => A_rest i j + (ε * u1 i * u1 j + (-ε) * u2 i * u2 j)
    let A_merged : Mat := fun i j =>
      A_rest i j + (if i = k then A_rest n j else 0) +
        (if j = k then A_rest i n else 0) +
        (if i = k ∧ j = k then A_rest n n else 0)
    S.matSig (n + 2) A = S.matSig n A_merged := by
  intro u1 u2 A A_merged
  have hSymRest2 : Sym (n + 2) A_rest := by
    intro i hi j hj
    dby_cases hi' : i < n + 1
    · dby_cases hj' : j < n + 1
      · exact hSym i hi' j hj'
      · have hjEq : j = n + 1 := by omega
        subst hjEq; rw [hZeroC i, hZeroR i]
    · have hiEq : i = n + 1 := by omega
      subst hiEq; rw [hZeroR j, hZeroC j]
  have hSymA : Sym (n + 2) A := by
    intro i hi j hj
    show A_rest i j + (ε * u1 i * u1 j + (-ε) * u2 i * u2 j) =
      A_rest j i + (ε * u1 j * u1 i + (-ε) * u2 j * u2 i)
    rw [hSymRest2 i hi j hj,
      Int.mul_assoc ε (u1 i) (u1 j), Int.mul_comm (u1 i) (u1 j), ← Int.mul_assoc ε,
      Int.mul_assoc (-ε) (u2 i) (u2 j), Int.mul_comm (u2 i) (u2 j), ← Int.mul_assoc (-ε)]
  have hSymMerged : Sym n A_merged := by
    intro i hi j hj
    show A_rest i j + (if i = k then A_rest n j else 0) +
        (if j = k then A_rest i n else 0) + (if i = k ∧ j = k then A_rest n n else 0) =
      A_rest j i + (if j = k then A_rest n i else 0) +
        (if i = k then A_rest j n else 0) + (if j = k ∧ i = k then A_rest n n else 0)
    have h1 := hSym i (by omega) j (by omega)
    have h2 := hSym n (Nat.lt_succ_self n) j (by omega)
    have h3 := hSym i (by omega) n (Nat.lt_succ_self n)
    rw [h1, h2, h3]
    dby_cases hik : i = k <;> dby_cases hjk : j = k
    · rw [hik, hjk]; simp only [ite_true]; omega
    · rw [ite_eq_left hik, ite_eq_right hjk,
        ite_eq_right (fun h : i = k ∧ j = k => hjk h.2),
        ite_eq_right (fun h : j = k ∧ i = k => hjk h.1)]; omega
    · rw [ite_eq_right hik, ite_eq_left hjk,
        ite_eq_right (fun h : i = k ∧ j = k => hik h.1),
        ite_eq_right (fun h : j = k ∧ i = k => hik h.2)]; omega
    · rw [ite_eq_right hik, ite_eq_right hjk,
        ite_eq_right (fun h : i = k ∧ j = k => hik h.1),
        ite_eq_right (fun h : j = k ∧ i = k => hjk h.1)]
  let w : Nat → Int := fun i => if i = k then 1 else 0
  have hw : w n = 0 := by
    show (if n = k then (1 : Int) else 0) = 0
    have hne : n ≠ k := by omega
    rw [ite_eq_right hne]
  let P := colShiftMat n w
  let Q := colShiftInv n w
  have hQI := colShift_quasiInv (n + 2) n w (by omega) hw
  have hCong := S.cong_quasiInv (n + 2) A P Q 1 hSymA hQI
  have hPArest : ∀ i j, i < n + 2 → j < n + 2 →
      matCong (n + 2) P A_rest i j =
        A_rest i j + w i * A_rest n j + w j * A_rest i n + w i * w j * A_rest n n := by
    intro i j hi hj
    unfold matCong matMul matTrans
    have hrow : ∀ c, c < n + 2 →
        sumTo (n + 2) (fun a => P i a * A_rest a c) = A_rest i c + w i * A_rest n c := by
      intro c _
      exact colShift_apply_vec (n + 2) n w (fun a => A_rest a c) i hi (by omega)
    rw [sumTo_congr _ (fun c => P j c * (A_rest i c + w i * A_rest n c)) (n + 2) (fun c hc => by
      rw [hrow c hc, Int.mul_comm])]
    rw [colShift_apply_vec (n + 2) n w (fun c => A_rest i c + w i * A_rest n c) j hj (by omega)]
    rw [Int.mul_add, ← Int.mul_assoc (w j) (w i), Int.mul_comm (w j) (w i)]
    omega
  have hPu1 : ∀ i, i < n + 2 →
      sumTo (n + 2) (fun a => P i a * u1 a) =
        (if i = n + 1 then 1 else 0) - (if i = n then 1 else 0) - (if i = k then 1 else 0) := by
    intro i hi
    rw [colShift_apply_vec (n + 2) n w u1 i hi (by omega)]
    have hun : u1 n = -1 := by
      show (if n = n + 1 then (1 : Int) else 0) - (if n = n then 1 else 0) = -1
      have hne : n ≠ n + 1 := by omega
      rw [ite_eq_right hne, ite_eq_left rfl]; rfl
    rw [hun]
    show ((if i = n + 1 then (1 : Int) else 0) - (if i = n then 1 else 0)) +
      (if i = k then 1 else 0) * (-1) = _
    omega
  have hPu2 : ∀ i, i < n + 2 →
      sumTo (n + 2) (fun a => P i a * u2 a) =
        (if i = n + 1 then 1 else 0) - (if i = k then 1 else 0) := by
    intro i hi
    rw [colShift_apply_vec (n + 2) n w u2 i hi (by omega)]
    have hun : u2 n = 0 := by
      show (if n = n + 1 then (1 : Int) else 0) - (if n = k then 1 else 0) = 0
      have h1 : n ≠ n + 1 := by omega
      have h2 : n ≠ k := by omega
      rw [ite_eq_right h1, ite_eq_right h2]; rfl
    rw [hun, Int.mul_zero, Int.add_zero]
  let v : Nat → Int := fun i => A_rest i n + w i * A_rest n n + (if i = k then ε else 0)
  let a : Int := A_rest n n + ε
  have hEq : ∀ i, i < n + 2 → ∀ j, j < n + 2 →
      matCong (n + 2) P A i j = stabHyperbolic n A_merged v a (-ε) i j := by
    intro i hi j hj
    rw [matCong_add, matCong_add, hPArest i j hi hj, matCong_rank1, matCong_rank1,
      hPu1 i hi, hPu1 j hj, hPu2 i hi, hPu2 j hj]
    have hStab_ll : ∀ x y, x < n → y < n → stabHyperbolic n A_merged v a (-ε) x y = A_merged x y := by
      intro x y hx hy; unfold stabHyperbolic; rw [ite_eq_left ⟨hx, hy⟩]
    have hStab_ln : ∀ x, x < n → stabHyperbolic n A_merged v a (-ε) x n = v x := by
      intro x hx; unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨hx, rfl⟩]
    have hStab_nl : ∀ y, y < n → stabHyperbolic n A_merged v a (-ε) n y = v y := by
      intro y hy; unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨rfl, hy⟩]
    have hStab_nn : stabHyperbolic n A_merged v a (-ε) n n = a := by
      unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨rfl, rfl⟩]
    have hStab_n1 : stabHyperbolic n A_merged v a (-ε) n (n + 1) = -ε := by
      unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.2; omega),
        ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨rfl, rfl⟩]
    have hStab_1n : stabHyperbolic n A_merged v a (-ε) (n + 1) n = -ε := by
      unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨rfl, rfl⟩]
    have hStab_l1 : ∀ x, x < n → stabHyperbolic n A_merged v a (-ε) x (n + 1) = 0 := by
      intro x hx; unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.2; omega),
        ite_eq_right (fun h => by have := h.2; omega),
        ite_eq_right (fun h => by have := h.2; omega),
        ite_eq_right (fun h => by have := h.2; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.2; omega)]
    have hStab_1l : ∀ y, y < n → stabHyperbolic n A_merged v a (-ε) (n + 1) y = 0 := by
      intro y hy; unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.2; omega)]
    have hStab_11 : stabHyperbolic n A_merged v a (-ε) (n + 1) (n + 1) = 0 := by
      unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.2; omega)]
    dby_cases hi1 : i < n
    · dby_cases hj1 : j < n
      · rw [hStab_ll i j hi1 hj1]
        have hiN : i ≠ n := by omega
        have hiN1 : i ≠ n + 1 := by omega
        have hjN : j ≠ n := by omega
        have hjN1 : j ≠ n + 1 := by omega
        simp only [ite_eq_right hiN, ite_eq_right hiN1, ite_eq_right hjN, ite_eq_right hjN1]
        dsimp only [A_merged, w]
        dby_cases hik : i = k <;> dby_cases hjk : j = k
        · have hijk : i = k ∧ j = k := ⟨hik, hjk⟩
          rw [ite_eq_left hik, ite_eq_left hjk, ite_eq_left hijk]
          simp only [Int.zero_sub, Int.sub_zero, Int.mul_neg, Int.mul_one, Int.one_mul, Int.neg_neg]; omega
        · rw [ite_eq_left hik, ite_eq_right hjk, ite_eq_right (fun h : i = k ∧ j = k => hjk h.2)]; omega
        · rw [ite_eq_right hik, ite_eq_left hjk, ite_eq_right (fun h : i = k ∧ j = k => hik h.1)]; omega
        · rw [ite_eq_right hik, ite_eq_right hjk, ite_eq_right (fun h : i = k ∧ j = k => hik h.1)]; omega
      · dby_cases hjN : j = n
        · rw [hjN, hStab_ln i hi1]
          have hiN : i ≠ n := by omega
          have hiN1 : i ≠ n + 1 := by omega
          have hnN1 : n ≠ n + 1 := by omega
          have hnk : n ≠ k := by omega
          simp only [ite_eq_right hiN, ite_eq_right hiN1, ite_eq_right hnN1, ite_eq_right hnk,
            ite_true, hw]
          dsimp only [v, w]
          dby_cases hik : i = k
          · rw [ite_eq_left hik]; omega
          · rw [ite_eq_right hik]; omega
        · have hjN1 : j = n + 1 := by omega
          rw [hjN1, hStab_l1 i hi1]
          have hiN : i ≠ n := by omega
          have hiN1 : i ≠ n + 1 := by omega
          have hn1N : n + 1 ≠ n := by omega
          have hn1k : n + 1 ≠ k := by omega
          have hwn1 : w (n + 1) = 0 := ite_eq_right hn1k
          rw [hZeroC i, hZeroC n, hwn1]
          simp only [ite_eq_right hiN, ite_eq_right hiN1, ite_eq_right hn1N, ite_eq_right hn1k,
            ite_true]
          dby_cases hik : i = k
          · rw [ite_eq_left hik]; omega
          · rw [ite_eq_right hik]; omega
    · dby_cases hiN : i = n
      · rw [hiN]
        dby_cases hj1 : j < n
        · rw [hStab_nl j hj1]
          have hjN : j ≠ n := by omega
          have hjN1 : j ≠ n + 1 := by omega
          have hnN1 : n ≠ n + 1 := by omega
          have hnk : n ≠ k := by omega
          simp only [ite_eq_right hjN, ite_eq_right hjN1, ite_eq_right hnN1, ite_eq_right hnk,
            ite_true, hw]
          have hsymnj : A_rest n j = A_rest j n := hSym n (Nat.lt_succ_self n) j (by omega)
          rw [hsymnj]
          dsimp only [v, w]
          dby_cases hjk : j = k
          · rw [ite_eq_left hjk]; omega
          · rw [ite_eq_right hjk]; omega
        · dby_cases hjN : j = n
          · rw [hjN, hStab_nn]
            have hnN1 : n ≠ n + 1 := by omega
            have hnk : n ≠ k := by omega
            simp only [ite_eq_right hnN1, ite_eq_right hnk, ite_true, hw]
            dsimp only [a]; omega
          · have hjN1 : j = n + 1 := by omega
            rw [hjN1, hStab_n1]
            have hnN1 : n ≠ n + 1 := by omega
            have hn1N : n + 1 ≠ n := by omega
            have hnk : n ≠ k := by omega
            have hn1k : n + 1 ≠ k := by omega
            have hwn1 : w (n + 1) = 0 := ite_eq_right hn1k
            rw [hZeroC n, hw, hwn1]
            simp only [ite_eq_right hnN1, ite_eq_right hn1N, ite_eq_right hnk, ite_eq_right hn1k,
              ite_true]
            omega
      · have hiN1 : i = n + 1 := by omega
        rw [hiN1]
        have hn1N : n + 1 ≠ n := by omega
        have hn1k : n + 1 ≠ k := by omega
        have hwn1 : w (n + 1) = 0 := ite_eq_right hn1k
        dby_cases hj1 : j < n
        · rw [hStab_1l j hj1]
          have hjN : j ≠ n := by omega
          have hjN1 : j ≠ n + 1 := by omega
          rw [hZeroR j, hZeroR n, hwn1]
          simp only [ite_eq_right hjN, ite_eq_right hjN1, ite_eq_right hn1N, ite_eq_right hn1k,
            ite_true]
          dby_cases hjk : j = k
          · rw [ite_eq_left hjk]; omega
          · rw [ite_eq_right hjk]; omega
        · dby_cases hjN : j = n
          · rw [hjN, hStab_1n]
            have hnN1 : n ≠ n + 1 := by omega
            have hnk : n ≠ k := by omega
            rw [hZeroR n, hw, hwn1]
            simp only [ite_eq_right hnN1, ite_eq_right hn1N, ite_eq_right hnk, ite_eq_right hn1k,
              ite_true]
            omega
          · have hjN1 : j = n + 1 := by omega
            rw [hjN1, hStab_11]
            rw [hZeroR (n + 1), hwn1]
            simp only [ite_eq_right hn1N, ite_eq_right hn1k, ite_true]
            omega
  have hSymPA : Sym (n + 2) (matCong (n + 2) P A) := by
    intro i hi j hj
    rw [hEq i hi j hj, hEq j hj i hi]
    have hStab_ll : ∀ x y, x < n → y < n → stabHyperbolic n A_merged v a (-ε) x y = A_merged x y := by
      intro x y hx hy; unfold stabHyperbolic; rw [ite_eq_left ⟨hx, hy⟩]
    have hStab_ln : ∀ x, x < n → stabHyperbolic n A_merged v a (-ε) x n = v x := by
      intro x hx; unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨hx, rfl⟩]
    have hStab_nl : ∀ y, y < n → stabHyperbolic n A_merged v a (-ε) n y = v y := by
      intro y hy; unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨rfl, hy⟩]
    have hStab_n1 : stabHyperbolic n A_merged v a (-ε) n (n + 1) = -ε := by
      unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.2; omega),
        ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨rfl, rfl⟩]
    have hStab_1n : stabHyperbolic n A_merged v a (-ε) (n + 1) n = -ε := by
      unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨rfl, rfl⟩]
    have hStab_l1 : ∀ x, x < n → stabHyperbolic n A_merged v a (-ε) x (n + 1) = 0 := by
      intro x hx; unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.2; omega),
        ite_eq_right (fun h => by have := h.2; omega),
        ite_eq_right (fun h => by have := h.2; omega),
        ite_eq_right (fun h => by have := h.2; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.2; omega)]
    have hStab_1l : ∀ y, y < n → stabHyperbolic n A_merged v a (-ε) (n + 1) y = 0 := by
      intro y hy; unfold stabHyperbolic
      rw [ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.2; omega)]
    dby_cases hi1 : i < n <;> dby_cases hj1 : j < n
    · rw [hStab_ll i j hi1 hj1, hStab_ll j i hj1 hi1]; exact hSymMerged i hi1 j hj1
    · dby_cases hjN : j = n
      · rw [hjN, hStab_ln i hi1, hStab_nl i hi1]
      · have hjN1 : j = n + 1 := by omega
        rw [hjN1, hStab_l1 i hi1, hStab_1l i hi1]
    · dby_cases hiN : i = n
      · rw [hiN, hStab_nl j hj1, hStab_ln j hj1]
      · have hiN1 : i = n + 1 := by omega
        rw [hiN1, hStab_1l j hj1, hStab_l1 j hj1]
    · dby_cases hiN : i = n <;> dby_cases hjN : j = n
      · rw [hiN, hjN]
      · have hjN1 : j = n + 1 := by omega
        rw [hiN, hjN1, hStab_n1, hStab_1n]
      · have hiN1 : i = n + 1 := by omega
        rw [hiN1, hjN, hStab_1n, hStab_n1]
      · have hiN1 : i = n + 1 := by omega
        have hjN1 : j = n + 1 := by omega
        rw [hiN1, hjN1]
  have hnegε : -ε ≠ 0 := fun h => hε (by omega)
  rw [← hCong, S.congr_mat (n + 2) _ _ hSymPA hEq,
    S.stabHyperbolic_sig n A_merged v a (-ε) hSymMerged hnegε]

/-- **Master Algebraic Theorem 3 (`R3` Star-Triangle $Y$-$\Delta$ Unimodular Elimination):**
    Valid for ALL `n`, ALL symmetric `A_rest` (zero on row/col `n`), ALL `b1, b2, b3 < n`
    (even when some of `b1, b2, b3` coincide!), and ANY `η1, η2, η3 ∈ {+1, -1}` whose sum
    `ε = η1 + η2 + η3 ∈ {+1, -1}` (`ε * ε = 1`).
    Proves `matSig (n+1) (A_rest + Y) = matSig n (A_rest + Δ) + signInt ε`! -/
theorem sig_r3_y_delta_elimination (S : SigLaws) (n b1 b2 b3 : Nat) (η1 η2 η3 : Int)
    (A_rest : Mat) (hb1 : b1 < n) (hb2 : b2 < n) (hb3 : b3 < n)
    (h1sq : η1 * η1 = 1) (h2sq : η2 * η2 = 1) (h3sq : η3 * η3 = 1)
    (hSumSq : (η1 + η2 + η3) * (η1 + η2 + η3) = 1)
    (hSym : Sym n A_rest) (hZeroR : ∀ j, A_rest n j = 0) (hZeroC : ∀ i, A_rest i n = 0) :
    let ε := η1 + η2 + η3
    let u1 : Nat → Int := fun a => (if a = n then 1 else 0) - (if a = b1 then 1 else 0)
    let u2 : Nat → Int := fun a => (if a = n then 1 else 0) - (if a = b2 then 1 else 0)
    let u3 : Nat → Int := fun a => (if a = n then 1 else 0) - (if a = b3 then 1 else 0)
    let v12 : Nat → Int := fun a => (if a = b1 then 1 else 0) - (if a = b2 then 1 else 0)
    let v13 : Nat → Int := fun a => (if a = b1 then 1 else 0) - (if a = b3 then 1 else 0)
    let v23 : Nat → Int := fun a => (if a = b2 then 1 else 0) - (if a = b3 then 1 else 0)
    let A_Y : Mat := fun i j =>
      A_rest i j + (η1 * u1 i * u1 j + (η2 * u2 i * u2 j + η3 * u3 i * u3 j))
    let A_D : Mat := fun i j =>
      A_rest i j + ((ε * η1 * η2) * v12 i * v12 j +
        ((ε * η1 * η3) * v13 i * v13 j + (ε * η2 * η3) * v23 i * v23 j))
    S.matSig (n + 1) A_Y = S.matSig n A_D + signInt ε := by
  intro ε u1 u2 u3 v12 v13 v23 A_Y A_D
  have hSymY : Sym (n + 1) A_Y := by
    intro i hi j hj
    show A_rest i j + (η1 * u1 i * u1 j + (η2 * u2 i * u2 j + η3 * u3 i * u3 j)) =
      A_rest j i + (η1 * u1 j * u1 i + (η2 * u2 j * u2 i + η3 * u3 j * u3 i))
    have hr : A_rest i j = A_rest j i := by
      dby_cases hi' : i < n
      · dby_cases hj' : j < n
        · exact hSym i hi' j hj'
        · have hjEq : j = n := by omega
          subst hjEq; rw [hZeroC i, hZeroR i]
      · have hiEq : i = n := by omega
        subst hiEq; rw [hZeroR j, hZeroC j]
    rw [hr,
      Int.mul_assoc η1, Int.mul_comm (u1 i) (u1 j), ← Int.mul_assoc η1,
      Int.mul_assoc η2, Int.mul_comm (u2 i) (u2 j), ← Int.mul_assoc η2,
      Int.mul_assoc η3, Int.mul_comm (u3 i) (u3 j), ← Int.mul_assoc η3]
  have hSymD : Sym n A_D := by
    intro i hi j hj
    show A_rest i j + ((ε * η1 * η2) * v12 i * v12 j +
        ((ε * η1 * η3) * v13 i * v13 j + (ε * η2 * η3) * v23 i * v23 j)) =
      A_rest j i + ((ε * η1 * η2) * v12 j * v12 i +
        ((ε * η1 * η3) * v13 j * v13 i + (ε * η2 * η3) * v23 j * v23 i))
    rw [hSym i hi j hj,
      Int.mul_assoc (ε * η1 * η2), Int.mul_comm (v12 i) (v12 j), ← Int.mul_assoc (ε * η1 * η2),
      Int.mul_assoc (ε * η1 * η3), Int.mul_comm (v13 i) (v13 j), ← Int.mul_assoc (ε * η1 * η3),
      Int.mul_assoc (ε * η2 * η3), Int.mul_comm (v23 i) (v23 j), ← Int.mul_assoc (ε * η2 * η3)]
  let d1 : Nat → Int := fun i => if i = b1 then 1 else 0
  let d2 : Nat → Int := fun i => if i = b2 then 1 else 0
  let d3 : Nat → Int := fun i => if i = b3 then 1 else 0
  let w : Nat → Int := fun i => ε * (η1 * d1 i + η2 * d2 i + η3 * d3 i)
  have hd1n : d1 n = 0 := ite_eq_right (by omega)
  have hd2n : d2 n = 0 := ite_eq_right (by omega)
  have hd3n : d3 n = 0 := ite_eq_right (by omega)
  have hwn : w n = 0 := by show ε * (η1 * d1 n + η2 * d2 n + η3 * d3 n) = 0; rw [hd1n, hd2n, hd3n]; omega
  let P := colShiftMat n w
  let Q := colShiftInv n w
  have hQI := colShift_quasiInv (n + 1) n w (Nat.lt_succ_self n) hwn
  have hCong := S.cong_quasiInv (n + 1) A_Y P Q 1 hSymY hQI
  have hPu : ∀ (b : Nat) (hb : b < n) (i : Nat), i < n + 1 →
      sumTo (n + 1) (fun a => P i a * ((if a = n then (1 : Int) else 0) - (if a = b then 1 else 0))) =
        (if i = n then 1 else 0) - (if i = b then 1 else 0) + w i := by
    intro b hb i hi
    rw [colShift_apply_vec (n + 1) n w _ i hi (Nat.lt_succ_self n)]
    have hnb : n ≠ b := by omega
    rw [ite_eq_left rfl, ite_eq_right hnb]; omega
  have hScalar : ∀ (a1 a2 a3 c1 c2 c3 : Int),
      let wi := ε * (η1 * a1 + η2 * a2 + η3 * a3)
      let wj := ε * (η1 * c1 + η2 * c2 + η3 * c3)
      η1 * (wi - a1) * (wj - c1) + (η2 * (wi - a2) * (wj - c2) + η3 * (wi - a3) * (wj - c3)) =
        (ε * η1 * η2) * (a1 - a2) * (c1 - c2) +
        ((ε * η1 * η3) * (a1 - a3) * (c1 - c3) + (ε * η2 * η3) * (a2 - a3) * (c2 - c3)) := by
    intro a1 a2 a3 c1 c2 c3 wi wj
    let si := η1 * a1 + η2 * a2 + η3 * a3
    let sj := η1 * c1 + η2 * c2 + η3 * c3
    have hεwi : ε * wi = si := by
      show ε * (ε * si) = si; rw [← Int.mul_assoc, hSumSq, Int.one_mul]
    have hεwj : ε * wj = sj := by
      show ε * (ε * sj) = sj; rw [← Int.mul_assoc, hSumSq, Int.one_mul]
    have hTerm : ∀ (η a c : Int), η * (wi - a) * (wj - c) =
        η * (wi * wj) - (η * a) * wj - wi * (η * c) + η * (a * c) := by
      intro η a c
      calc η * (wi - a) * (wj - c)
          = (η * wi - η * a) * (wj - c) := by rw [Int.mul_sub η wi a]
        _ = (η * wi) * wj - (η * wi) * c - ((η * a) * wj - (η * a) * c) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        _ = η * (wi * wj) - (η * a) * wj - wi * (η * c) + η * (a * c) := by
            rw [Int.mul_assoc η wi wj, Int.mul_assoc η a c,
              Int.mul_assoc η wi c, Int.mul_left_comm η wi c]; omega
    have hLHS : η1 * (wi - a1) * (wj - c1) + (η2 * (wi - a2) * (wj - c2) + η3 * (wi - a3) * (wj - c3)) =
        η1 * (a1 * c1) + η2 * (a2 * c2) + η3 * (a3 * c3) - ε * (si * sj) := by
      rw [hTerm η1 a1 c1, hTerm η2 a2 c2, hTerm η3 a3 c3]
      have h1 : η1 * (wi * wj) + η2 * (wi * wj) + η3 * (wi * wj) = ε * (wi * wj) := by
        show η1 * (wi * wj) + η2 * (wi * wj) + η3 * (wi * wj) = (η1 + η2 + η3) * (wi * wj)
        rw [Int.add_mul, Int.add_mul]
      have h2 : (η1 * a1) * wj + (η2 * a2) * wj + (η3 * a3) * wj = si * wj := by
        show (η1 * a1) * wj + (η2 * a2) * wj + (η3 * a3) * wj = (η1 * a1 + η2 * a2 + η3 * a3) * wj
        rw [Int.add_mul, Int.add_mul]
      have h3 : wi * (η1 * c1) + wi * (η2 * c2) + wi * (η3 * c3) = wi * sj := by
        show wi * (η1 * c1) + wi * (η2 * c2) + wi * (η3 * c3) = wi * (η1 * c1 + η2 * c2 + η3 * c3)
        rw [Int.mul_add, Int.mul_add]
      have h4 : ε * (wi * wj) = ε * (si * sj) := by
        calc ε * (wi * wj) = (ε * wi) * wj := (Int.mul_assoc ε wi wj).symm
          _ = si * (ε * sj) := by rw [hεwi]
          _ = ε * (si * sj) := by rw [Int.mul_left_comm]
      have h5 : si * wj = ε * (si * sj) := by
        show si * (ε * sj) = ε * (si * sj); rw [Int.mul_left_comm]
      have h6 : wi * sj = ε * (si * sj) := by
        show (ε * si) * sj = ε * (si * sj); rw [Int.mul_assoc]
      omega
    have hCross : ε * (si * sj) =
        ε * (a1 * c1) + ε * (a2 * c2) + ε * (a3 * c3) +
        (ε * η1 * η2) * (a1 * c2 + a2 * c1) +
        (ε * η1 * η3) * (a1 * c3 + a3 * c1) +
        (ε * η2 * η3) * (a2 * c3 + a3 * c2) := by
      have hmul : ∀ p q x y : Int, ε * ((p * x) * (q * y)) = (ε * p * q) * (x * y) := by
        intro p q x y
        calc ε * ((p * x) * (q * y))
            = ε * (p * (q * (x * y))) := by
              rw [Int.mul_assoc p x (q * y), Int.mul_left_comm x q y]
          _ = (ε * p * q) * (x * y) := by
              rw [← Int.mul_assoc ε p, ← Int.mul_assoc (ε * p) q]
      have hdiag : ∀ p x y : Int, p * p = 1 → ε * ((p * x) * (p * y)) = ε * (x * y) := by
        intro p x y hp
        rw [hmul p p x y, Int.mul_assoc ε p p, hp, Int.mul_one]
      have hexp : si * sj =
          (η1 * a1) * (η1 * c1) + (η1 * a1) * (η2 * c2) + (η1 * a1) * (η3 * c3) +
          (η2 * a2) * (η1 * c1) + (η2 * a2) * (η2 * c2) + (η2 * a2) * (η3 * c3) +
          (η3 * a3) * (η1 * c1) + (η3 * a3) * (η2 * c2) + (η3 * a3) * (η3 * c3) := by
        show (η1 * a1 + η2 * a2 + η3 * a3) * (η1 * c1 + η2 * c2 + η3 * c3) = _
        rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add]
        omega
      rw [hexp]
      repeat rw [Int.mul_add]
      rw [hdiag η1 a1 c1 h1sq, hdiag η2 a2 c2 h2sq, hdiag η3 a3 c3 h3sq,
        hmul η1 η2 a1 c2, hmul η1 η3 a1 c3, hmul η2 η1 a2 c1, hmul η2 η3 a2 c3,
        hmul η3 η1 a3 c1, hmul η3 η2 a3 c2]
      have hc12 : ε * η2 * η1 = ε * η1 * η2 := by rw [Int.mul_assoc, Int.mul_comm η2 η1, ← Int.mul_assoc]
      have hc13 : ε * η3 * η1 = ε * η1 * η3 := by rw [Int.mul_assoc, Int.mul_comm η3 η1, ← Int.mul_assoc]
      have hc23 : ε * η3 * η2 = ε * η2 * η3 := by rw [Int.mul_assoc, Int.mul_comm η3 η2, ← Int.mul_assoc]
      rw [hc12, hc13, hc23]
      omega
    have hD1 : ε * η1 * η2 + ε * η1 * η3 = η1 - ε := by
      have h : ε * η1 * (η2 + η3) = ε * η1 * (ε - η1) := by congr 1; show η2 + η3 = (η1 + η2 + η3) - η1; omega
      rw [Int.mul_add] at h
      rw [h, Int.mul_sub, Int.mul_comm ε η1, Int.mul_assoc η1 ε ε, hSumSq, Int.mul_one,
        Int.mul_assoc η1 ε η1, Int.mul_comm ε η1, ← Int.mul_assoc η1 η1 ε, h1sq, Int.one_mul]
    have hD2 : ε * η1 * η2 + ε * η2 * η3 = η2 - ε := by
      have h : ε * η2 * (η1 + η3) = ε * η2 * (ε - η2) := by congr 1; show η1 + η3 = (η1 + η2 + η3) - η2; omega
      rw [Int.mul_add, Int.mul_assoc ε η2 η1, Int.mul_comm η2 η1, ← Int.mul_assoc ε η1 η2] at h
      rw [h, Int.mul_sub, Int.mul_comm ε η2, Int.mul_assoc η2 ε ε, hSumSq, Int.mul_one,
        Int.mul_assoc η2 ε η2, Int.mul_comm ε η2, ← Int.mul_assoc η2 η2 ε, h2sq, Int.one_mul]
    have hD3 : ε * η1 * η3 + ε * η2 * η3 = η3 - ε := by
      have h : ε * η3 * (η1 + η2) = ε * η3 * (ε - η3) := by congr 1; show η1 + η2 = (η1 + η2 + η3) - η3; omega
      rw [Int.mul_add, Int.mul_assoc ε η3 η1, Int.mul_comm η3 η1, ← Int.mul_assoc ε η1 η3,
        Int.mul_assoc ε η3 η2, Int.mul_comm η3 η2, ← Int.mul_assoc ε η2 η3] at h
      rw [h, Int.mul_sub, Int.mul_comm ε η3, Int.mul_assoc η3 ε ε, hSumSq, Int.mul_one,
        Int.mul_assoc η3 ε η3, Int.mul_comm ε η3, ← Int.mul_assoc η3 η3 ε, h3sq, Int.one_mul]
    have hPair : ∀ k x y u v : Int, k * (x - y) * (u - v) =
        k * (x * u) + k * (y * v) - k * (x * v + y * u) := by
      intro k x y u v
      have hxy : (x - y) * (u - v) = (x * u + y * v) - (x * v + y * u) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      calc k * (x - y) * (u - v)
          = k * ((x - y) * (u - v)) := Int.mul_assoc k (x - y) (u - v)
        _ = k * ((x * u + y * v) - (x * v + y * u)) := by rw [hxy]
        _ = k * (x * u) + k * (y * v) - k * (x * v + y * u) := by
            rw [Int.mul_sub, Int.mul_add]
    rw [hLHS, hCross, hPair (ε * η1 * η2), hPair (ε * η1 * η3), hPair (ε * η2 * η3)]
    have ha1 : (ε * η1 * η2) * (a1 * c1) + (ε * η1 * η3) * (a1 * c1) = (η1 - ε) * (a1 * c1) := by
      rw [← Int.add_mul, hD1]
    have ha2 : (ε * η1 * η2) * (a2 * c2) + (ε * η2 * η3) * (a2 * c2) = (η2 - ε) * (a2 * c2) := by
      rw [← Int.add_mul, hD2]
    have ha3 : (ε * η1 * η3) * (a3 * c3) + (ε * η2 * η3) * (a3 * c3) = (η3 - ε) * (a3 * c3) := by
      rw [← Int.add_mul, hD3]
    rw [Int.sub_mul] at ha1 ha2 ha3
    omega
  have hOffDiag : ∀ (c1 c2 c3 : Int),
      let wj := ε * (η1 * c1 + η2 * c2 + η3 * c3)
      η1 * 1 * (wj - c1) + (η2 * 1 * (wj - c2) + η3 * 1 * (wj - c3)) = 0 := by
    intro c1 c2 c3 wj
    have hεwj : ε * wj = η1 * c1 + η2 * c2 + η3 * c3 := by
      show ε * (ε * (η1 * c1 + η2 * c2 + η3 * c3)) = _
      rw [← Int.mul_assoc, hSumSq, Int.one_mul]
    calc η1 * 1 * (wj - c1) + (η2 * 1 * (wj - c2) + η3 * 1 * (wj - c3))
        = (η1 + η2 + η3) * wj - (η1 * c1 + η2 * c2 + η3 * c3) := by
          rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_sub, Int.mul_sub, Int.mul_sub,
            Int.add_mul, Int.add_mul]; omega
      _ = ε * wj - (η1 * c1 + η2 * c2 + η3 * c3) := rfl
      _ = 0 := by rw [hεwj]; omega
  have hEq : ∀ i, i < n + 1 → ∀ j, j < n + 1 →
      matCong (n + 1) P A_Y i j = blockDiag n A_D (fun _ _ => ε) i j := by
    intro i hi j hj
    rw [matCong_add, matCong_add, matCong_add,
      matCong_colShift_of_zero_rc (n + 1) n w A_rest (Nat.lt_succ_self n) hZeroR hZeroC i j hi hj,
      matCong_rank1, matCong_rank1, matCong_rank1,
      hPu b1 hb1 i hi, hPu b1 hb1 j hj,
      hPu b2 hb2 i hi, hPu b2 hb2 j hj,
      hPu b3 hb3 i hi, hPu b3 hb3 j hj]
    unfold blockDiag
    dby_cases hi' : i < n
    · dby_cases hj' : j < n
      · have hin : i ≠ n := by omega
        have hjn : j ≠ n := by omega
        simp only [ite_eq_right hin, ite_eq_right hjn, Int.zero_sub]
        rw [ite_eq_left (⟨hi', hj'⟩ : i < n ∧ j < n)]
        have hs := hScalar (d1 i) (d2 i) (d3 i) (d1 j) (d2 j) (d3 j)
        have hrew : ∀ (x y : Int), -x + y = y - x := fun _ _ => by omega
        show A_rest i j + (η1 * (-d1 i + w i) * (-d1 j + w j) +
            (η2 * (-d2 i + w i) * (-d2 j + w j) + η3 * (-d3 i + w i) * (-d3 j + w j))) = A_D i j
        rw [hrew (d1 i), hrew (d1 j), hrew (d2 i), hrew (d2 j), hrew (d3 i), hrew (d3 j), hs]
      · have hjn : j = n := by omega
        have hin : i ≠ n := by omega
        rw [hjn, hZeroC i, hwn]
        have hnb1 : n ≠ b1 := by omega
        have hnb2 : n ≠ b2 := by omega
        have hnb3 : n ≠ b3 := by omega
        rw [ite_eq_right (fun h : i < n ∧ n < n => by have := h.2; omega),
          ite_eq_right (fun h : n ≤ i ∧ n ≤ n => by have := h.1; omega)]
        simp only [ite_true, ite_eq_right hin, ite_eq_right hnb1, ite_eq_right hnb2,
          ite_eq_right hnb3, Int.zero_sub, Int.sub_zero, Int.add_zero]
        have ho := hOffDiag (d1 i) (d2 i) (d3 i)
        have hrew : ∀ (x y : Int), -x + y = y - x := fun _ _ => by omega
        show 0 + (η1 * (-d1 i + w i) * 1 + (η2 * (-d2 i + w i) * 1 + η3 * (-d3 i + w i) * 1)) = 0
        rw [hrew (d1 i), hrew (d2 i), hrew (d3 i)]
        rw [Int.mul_one, Int.mul_one, Int.mul_one]
        have ho' : η1 * (w i - d1 i) + (η2 * (w i - d2 i) + η3 * (w i - d3 i)) = 0 := by
          simpa only [Int.mul_one] using ho
        rw [ho']; rfl
    · have hin : i = n := by omega
      dby_cases hj' : j < n
      · have hjn : j ≠ n := by omega
        rw [hin, hZeroR j, hwn]
        have hnb1 : n ≠ b1 := by omega
        have hnb2 : n ≠ b2 := by omega
        have hnb3 : n ≠ b3 := by omega
        rw [ite_eq_right (fun h : n < n ∧ j < n => by have := h.1; omega),
          ite_eq_right (fun h : n ≤ n ∧ n ≤ j => by have := h.2; omega)]
        simp only [ite_true, ite_eq_right hjn, ite_eq_right hnb1, ite_eq_right hnb2,
          ite_eq_right hnb3, Int.zero_sub, Int.sub_zero, Int.add_zero]
        have ho := hOffDiag (d1 j) (d2 j) (d3 j)
        have hrew : ∀ (x y : Int), -x + y = y - x := fun _ _ => by omega
        show 0 + (η1 * 1 * (-d1 j + w j) + (η2 * 1 * (-d2 j + w j) + η3 * 1 * (-d3 j + w j))) = 0
        rw [hrew (d1 j), hrew (d2 j), hrew (d3 j), ho]; rfl
      · have hjn : j = n := by omega
        rw [hin, hjn, hZeroR n, hwn]
        have hnb1 : n ≠ b1 := by omega
        have hnb2 : n ≠ b2 := by omega
        have hnb3 : n ≠ b3 := by omega
        rw [ite_eq_right (fun h : n < n ∧ n < n => by have := h.1; omega),
          ite_eq_left (⟨Nat.le_refl n, Nat.le_refl n⟩ : n ≤ n ∧ n ≤ n)]
        simp only [ite_true, ite_eq_right hnb1, ite_eq_right hnb2, ite_eq_right hnb3]
        show 0 + (η1 * (1 - 0 + 0) * (1 - 0 + 0) + (η2 * (1 - 0 + 0) * (1 - 0 + 0) + η3 * (1 - 0 + 0) * (1 - 0 + 0))) = ε
        dsimp only [ε]; omega
  have hSymPA : Sym (n + 1) (matCong (n + 1) P A_Y) := by
    intro i hi j hj
    rw [hEq i hi j hj, hEq j hj i hi]
    unfold blockDiag
    dby_cases hlt : i < n ∧ j < n
    · rw [ite_eq_left hlt, ite_eq_left ⟨hlt.2, hlt.1⟩]; exact hSymD i hlt.1 j hlt.2
    · rw [ite_eq_right hlt]
      have hlt' : ¬ (j < n ∧ i < n) := fun h => hlt ⟨h.2, h.1⟩
      rw [ite_eq_right hlt']
      dby_cases hge : n ≤ i ∧ n ≤ j
      · rw [ite_eq_left hge, ite_eq_left ⟨hge.2, hge.1⟩]
      · have hge' : ¬ (n ≤ j ∧ n ≤ i) := fun h => hge ⟨h.2, h.1⟩
        rw [ite_eq_right hge, ite_eq_right hge']
  rw [← hCong, S.congr_mat (n + 1) _ _ hSymPA hEq,
    S.blockDiag_sig n 1 A_D (fun _ _ => ε) hSymD (fun _ _ _ _ => rfl),
    matSig_1x1 S ε]

/-- **Master Algebraic Theorem 4 (Crossing Change `|Δ(σ - μ)| ≤ 2`):**
    Combines rank-1 interlacing (`rank1_nonneg` / `rank1_nonpos`) with exact correlated
    `Δμ ∈ {0, -2η}` (`crossingChange_eta_mu_correlated`)! -/
theorem sig_crossing_change_bound (S : SigLaws) (m b1 b2 : Nat) (eSign dMu : Int) (M1 M2 : Mat)
    (hSym1 : Sym m M1) (heSign : eSign = 1 ∨ eSign = -1)
    (hMu : dMu = 0 ∨ dMu = -2 * eSign)
    (hDiff : ∀ i, i < m → ∀ j, j < m →
      M2 i j = M1 i j + (-2 * eSign) *
        (((if i = b1 then (1 : Int) else 0) - (if i = b2 then 1 else 0)) *
         ((if j = b1 then 1 else 0) - (if j = b2 then 1 else 0)))) :
    -2 ≤ (S.matSig m M2 - S.matSig m M1) - dMu ∧
    (S.matSig m M2 - S.matSig m M1) - dMu ≤ 2 := by
  let u : Nat → Int := fun k => (if k = b1 then 1 else 0) - (if k = b2 then 1 else 0)
  rcases heSign with rfl | rfl
  · have hDiff' : ∀ i, i < m → ∀ j, j < m → M2 i j = M1 i j + (-2) * (u i * u j) := by
      intro i hi j hj; exact hDiff i hi j hj
    have hB := S.rank1_nonpos m M1 M2 (-2) u hSym1 (by decide) hDiff'
    rcases hMu with rfl | rfl <;> exact ⟨by omega, by omega⟩
  · have hDiff' : ∀ i, i < m → ∀ j, j < m → M2 i j = M1 i j + 2 * (u i * u j) := by
      intro i hi j hj; exact hDiff i hi j hj
    have hB := S.rank1_nonneg m M1 M2 2 u hSym1 (by decide) hDiff'
    rcases hMu with rfl | rfl <;> exact ⟨by omega, by omega⟩

/-! ## Section 3: Chart-Based Goeritz Matrix (`BlackChart`, `chartGoeritz`, `chartGLSig`) -/

/-- Reachability along `faceStep` in `xs`. -/
inductive FaceReach (xs : List Crossing) : HalfEdge → HalfEdge → Prop
  | refl (h : HalfEdge) : FaceReach xs h h
  | step {h₁ h₂ h₃ : HalfEdge} : faceStep xs h₁ = some h₂ → FaceReach xs h₂ h₃ → FaceReach xs h₁ h₃

theorem FaceReach.trans {xs : List Crossing} {h₁ h₂ h₃ : HalfEdge}
    (h12 : FaceReach xs h₁ h₂) (h23 : FaceReach xs h₂ h₃) : FaceReach xs h₁ h₃ := by
  induction h12 with
  | refl => exact h23
  | step hs _ ih => exact .step hs (ih h23)

/-- Valid Black-face chart on `(D, c)`: assigns every Black half-edge a face index `< m`,
    constant on `faceStep` orbits and injective on distinct Black face cycles.
    Unused indices `< m` contribute zero rows/columns (signature `0`). -/
structure BlackChart (D : Diagram) (c : HalfEdge → Bool) where
  m : Nat
  fId : HalfEdge → Nat
  lt : ∀ h ∈ allHalfEdges D.xs, c h = true → fId h < m
  step_eq : ∀ h ∈ allHalfEdges D.xs, ∀ h', faceStep D.xs h = some h' → c h = true → fId h' = fId h
  distinct_faces : ∀ h₁ ∈ allHalfEdges D.xs, ∀ h₂ ∈ allHalfEdges D.xs,
    c h₁ = true → c h₂ = true → fId h₁ = fId h₂ → FaceReach D.xs h₁ h₂

/-- The two Black face indices `(b1, b2)` meeting at crossing `x` under chart `fId`. -/
def chartCrossingPair (c : HalfEdge → Bool) (fId : HalfEdge → Nat) (x : Crossing) : Nat × Nat :=
  let (h0, h1, h2, h3) := ccwHalfEdges x
  if c h0 then (fId h0, fId h2) else (fId h1, fId h3)

/-- Unreduced Goeritz matrix computed from crossing list `xs` and chart `fId`. -/
def chartGoeritzList (c : HalfEdge → Bool) (fId : HalfEdge → Nat) : List Crossing → Mat
  | [] => fun _ _ => 0
  | x :: rest =>
    let (b1, b2) := chartCrossingPair c fId x
    fun i j => crossingMatEntry b1 b2 (eta x c) i j + chartGoeritzList c fId rest i j

def chartGoeritz (D : Diagram) (c : HalfEdge → Bool) (ch : BlackChart D c) : Mat :=
  chartGoeritzList c ch.fId D.xs

def chartGLSig (S : SigLaws) (D : Diagram) (c : HalfEdge → Bool) (ch : BlackChart D c) : Int :=
  S.matSig ch.m (chartGoeritz D c ch) - muTotal D c

theorem chartGoeritzList_symm (c : HalfEdge → Bool) (fId : HalfEdge → Nat) :
    ∀ (xs : List Crossing) (i j : Nat),
      chartGoeritzList c fId xs i j = chartGoeritzList c fId xs j i
  | [], _, _ => rfl
  | x :: rest, i, j => by
    simp only [chartGoeritzList]
    rw [crossingMatEntry_symm, chartGoeritzList_symm c fId rest i j]

theorem chartGoeritz_sym (D : Diagram) (c : HalfEdge → Bool) (ch : BlackChart D c) :
    Sym ch.m (chartGoeritz D c ch) :=
  fun i _ j _ => chartGoeritzList_symm c ch.fId D.xs i j

/-- `chartGoeritzList` is invariant under arbitrary crossing-list permutations (`ListPerm`)! -/
theorem chartGoeritzList_perm (c : HalfEdge → Bool) (fId : HalfEdge → Nat) :
    ∀ {xs ys : List Crossing}, ListPerm xs ys →
      ∀ i j, chartGoeritzList c fId xs i j = chartGoeritzList c fId ys i j
  | _, _, .nil, _, _ => rfl
  | _, _, .cons x hp, i, j => by
    simp only [chartGoeritzList]
    rw [chartGoeritzList_perm c fId hp i j]
  | _, _, .swap x y l, i, j => by
    simp only [chartGoeritzList]
    omega
  | _, _, .trans h1 h2, i, j =>
    (chartGoeritzList_perm c fId h1 i j).trans (chartGoeritzList_perm c fId h2 i j)

theorem foldl_muTerm_shift (c : HalfEdge → Bool) :
    ∀ (xs : List Crossing) (init : Int),
      xs.foldl (fun acc x => acc + muTerm x c) init =
      init + xs.foldl (fun acc x => acc + muTerm x c) 0
  | [], init => (Int.add_zero init).symm
  | x :: rest, init => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_muTerm_shift c rest (init + muTerm x c), foldl_muTerm_shift c rest (muTerm x c)]
    omega

theorem muTotal_cons (x : Crossing) (rest : List Crossing) (c : HalfEdge → Bool) :
    muTotal ⟨x :: rest⟩ c = muTerm x c + muTotal ⟨rest⟩ c := by
  unfold muTotal
  simp only [List.foldl_cons, Int.zero_add]
  exact foldl_muTerm_shift c rest (muTerm x c)

theorem muTotal_perm (c : HalfEdge → Bool) :
    ∀ {xs ys : List Crossing}, ListPerm xs ys → muTotal ⟨xs⟩ c = muTotal ⟨ys⟩ c
  | _, _, .nil => rfl
  | _, _, .cons x hp => by
    rw [muTotal_cons, muTotal_cons, muTotal_perm c hp]
  | _, _, .swap x y l => by
    rw [muTotal_cons, muTotal_cons, muTotal_cons, muTotal_cons]; omega
  | _, _, .trans h1 h2 =>
    (muTotal_perm c h1).trans (muTotal_perm c h2)

/-- `chartGoeritzList` with `fId` agrees with `goeritzMatOf` when `fId = blackFaceIdx bfs`. -/
theorem chartGoeritzList_eq_goeritzMatOf (bfs : List (List HalfEdge)) (c : HalfEdge → Bool) :
    ∀ (xs : List Crossing) (i j : Nat),
      chartGoeritzList c (blackFaceIdx bfs) xs i j = goeritzMatOf bfs c xs i j
  | [], _, _ => rfl
  | x :: rest, i, j => by
    simp only [chartGoeritzList, goeritzMatOf, chartCrossingPair, crossingBlackPair]
    rw [chartGoeritzList_eq_goeritzMatOf bfs c rest i j]

/-! ### Concrete Kernel-Verified Anchors (`trivial`, `D71`, `D71bar`) -/

/-- Decidable `FaceReach` checker (fuel-bounded) for finite concrete diagrams (`D71`, `D71bar`). -/
def checkFaceReachAux (xs : List Crossing) : Nat → HalfEdge → HalfEdge → Bool
  | 0, h₁, h₂ => h₁ == h₂
  | fuel + 1, h₁, h₂ =>
    if h₁ == h₂ then true
    else match faceStep xs h₁ with
      | none => false
      | some nxt => checkFaceReachAux xs fuel nxt h₂

theorem he_eq_of_beq {h₁ h₂ : HalfEdge} (h : (h₁ == h₂) = true) : h₁ = h₂ := by
  rcases h₁ with ⟨e1, b1⟩
  rcases h₂ with ⟨e2, b2⟩
  change (e1 == e2 && b1 == b2) = true at h
  cases h1 : (e1 == e2)
  · rw [h1] at h; cases h
  · rw [h1] at h
    have he : e1 = e2 := nat_eq_of_beq_pure e1 e2 h1
    subst he
    cases b1 <;> cases b2 <;> first | rfl | cases h

theorem checkFaceReachAux_sound (xs : List Crossing) :
    ∀ (fuel : Nat) (h₁ h₂ : HalfEdge),
      checkFaceReachAux xs fuel h₁ h₂ = true → FaceReach xs h₁ h₂
  | 0, h₁, h₂, h => by
    have heq : h₁ = h₂ := he_eq_of_beq h
    subst heq; exact .refl _
  | fuel + 1, h₁, h₂, h => by
    unfold checkFaceReachAux at h
    cases hEq : (h₁ == h₂)
    · rw [hEq] at h
      cases hs : faceStep xs h₁ with
      | none => rw [hs] at h; cases h
      | some nxt =>
        rw [hs] at h
        exact .step hs (checkFaceReachAux_sound xs fuel nxt h₂ h)
    · have heq : h₁ = h₂ := he_eq_of_beq hEq
      subst heq; exact .refl _

def checkBlackChart (D : Diagram) (c : HalfEdge → Bool) (m : Nat) (fId : HalfEdge → Nat) : Bool :=
  let hes := allHalfEdges D.xs
  let fuel := hes.length + 1
  hes.all (fun h => !c h || decide (fId h < m)) &&
  hes.all (fun h => !c h ||
    match faceStep D.xs h with
    | none => true
    | some h' => fId h' == fId h) &&
  hes.all (fun h₁ => !c h₁ ||
    hes.all (fun h₂ => !c h₂ || !(fId h₁ == fId h₂) || checkFaceReachAux D.xs fuel h₁ h₂))

def checkBlackChart_sound (D : Diagram) (c : HalfEdge → Bool) (m : Nat) (fId : HalfEdge → Nat)
    (h : checkBlackChart D c m fId = true) : BlackChart D c :=
  { m := m
    fId := fId
    lt := by
      simp only [checkBlackChart, Bool.and_eq_true, List.all_eq_true] at h
      intro x hx hc
      have h1 := h.1.1 x hx
      rw [hc] at h1
      exact of_decide_eq_true h1
    step_eq := by
      simp only [checkBlackChart, Bool.and_eq_true, List.all_eq_true] at h
      intro x hx y hs hc
      have h1 := h.1.2 x hx
      rw [hc, hs] at h1
      exact nat_eq_of_beq_pure _ _ h1
    distinct_faces := by
      simp only [checkBlackChart, Bool.and_eq_true, List.all_eq_true] at h
      intro x hx y hy hcx hcy hfid
      have h1 := h.2 x hx
      rw [hcx] at h1
      simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at h1
      have h2 := h1 y hy
      rw [hcy, hfid, nat_beq_refl_pure] at h2
      simp only [Bool.not_true, Bool.false_or] at h2
      exact checkFaceReachAux_sound D.xs ((allHalfEdges D.xs).length + 1) x y h2 }

/-- Every chart of `OP1Unknotting.trivial` has `chartGLSig = 0`. -/
theorem trivial_chartGLSig_all (S : SigLaws) (c : HalfEdge → Bool) (ch : BlackChart OP1Unknotting.trivial c) :
    chartGLSig S OP1Unknotting.trivial c ch = 0 := by
  unfold chartGLSig chartGoeritz chartGoeritzList OP1Unknotting.trivial
  rw [matSig_zero S ch.m]
  rfl

/-- Concrete valid BlackChart for `D71` (`m = 2`, Black = 2 heptagons). -/
def ch71_B : BlackChart D71 c71_B :=
  checkBlackChart_sound D71 c71_B 2 (blackFaceIdx (blackFacesOf D71 c71_B)) rfl

/-- **Anchor Theorem (`D71`):** Under ANY `SigLaws`, `chartGLSig S D71 c71_B ch71_B = -6`! -/
theorem D71_chartGLSig_B (S : SigLaws) : chartGLSig S D71 c71_B ch71_B = -6 := by
  unfold chartGLSig
  have hD := D71_glSig_B
  have hEq : ∀ i, i < 2 → ∀ j, j < 2 → chartGoeritz D71 c71_B ch71_B i j = goeritzMatrix D71 c71_B i j :=
    fun i _ j _ => chartGoeritzList_eq_goeritzMatOf (blackFacesOf D71 c71_B) c71_B D71.xs i j
  have hSym : Sym 2 (chartGoeritz D71 c71_B ch71_B) := chartGoeritz_sym D71 c71_B ch71_B
  have hSymG : Sym 2 (goeritzMatrix D71 c71_B) := fun i _ j _ => goeritzMatrix_symm D71 c71_B i j
  rw [show ch71_B.m = 2 from rfl,
    S.congr_mat 2 _ _ hSym hEq,
    S.eq_of_diag 2 (goeritzMatrix D71 c71_B) mat2P mat2Q 1 (fun i => if i = 0 then 7 else 0)
      hSymG hD.2.2.2.1 hD.2.2.2.2.1]
  exact hD.2.2.2.2.2

/-- Concrete valid BlackChart for `D71bar` (`m = 2`, White = 2 heptagons). -/
def ch71bar_W : BlackChart D71bar c71bar_W :=
  checkBlackChart_sound D71bar c71bar_W 2 (blackFaceIdx (blackFacesOf D71bar c71bar_W)) rfl

/-- **Anchor Theorem (`D71bar`):** Under ANY `SigLaws`, `chartGLSig S D71bar c71bar_W ch71bar_W = +6`! -/
theorem D71bar_chartGLSig_W (S : SigLaws) : chartGLSig S D71bar c71bar_W ch71bar_W = 6 := by
  unfold chartGLSig
  have hD := D71bar_glSig_W
  have hEq : ∀ i, i < 2 → ∀ j, j < 2 →
      chartGoeritz D71bar c71bar_W ch71bar_W i j = goeritzMatrix D71bar c71bar_W i j :=
    fun i _ j _ => chartGoeritzList_eq_goeritzMatOf (blackFacesOf D71bar c71bar_W) c71bar_W D71bar.xs i j
  have hSym : Sym 2 (chartGoeritz D71bar c71bar_W ch71bar_W) := chartGoeritz_sym D71bar c71bar_W ch71bar_W
  have hSymG : Sym 2 (goeritzMatrix D71bar c71bar_W) := fun i _ j _ => goeritzMatrix_symm D71bar c71bar_W i j
  rw [show ch71bar_W.m = 2 from rfl,
    S.congr_mat 2 _ _ hSym hEq,
    S.eq_of_diag 2 (goeritzMatrix D71bar c71bar_W) mat2P mat2Q 1 (fun i => if i = 0 then -7 else 0)
      hSymG hD.2.2.2.1 hD.2.2.2.2.1]
  exact hD.2.2.2.2.2

/-! ## Section 4: Crossing-Change Bound & Reidemeister Transport (`crossingChange`, `r1_last`, `iso`, `r1_cons`, `r2_cons`, `r3_cons`) -/

/-! ### 4.1 Full Crossing-Change Bound (`|Δ chartGLSig| ≤ 2`) -/

theorem crossingMatEntry_as_rank1 (b1 b2 : Nat) (eSign : Int) (i j : Nat) :
    crossingMatEntry b1 b2 eSign i j =
      eSign * (((if i = b1 then (1 : Int) else 0) - (if i = b2 then 1 else 0)) *
               ((if j = b1 then 1 else 0) - (if j = b2 then 1 else 0))) := by
  unfold crossingMatEntry
  dby_cases h : b1 = b2
  · subst h
    rw [ite_eq_left rfl]
    have h0 : (if i = b1 then (1 : Int) else 0) - (if i = b1 then 1 else 0) = 0 := by omega
    rw [h0, Int.zero_mul, Int.mul_zero]
  · rw [ite_eq_right h, Int.mul_assoc]

theorem chartCrossingPair_flip (x : Crossing) (c : HalfEdge → Bool) (fId : HalfEdge → Nat)
    (hFlipColor : c (x.flip.a, false) = !(c (x.a, false))) :
    let (b1, b2) := chartCrossingPair c fId x
    let (b1', b2') := chartCrossingPair c fId x.flip
    (b1' = b1 ∧ b2' = b2) ∨ (b1' = b2 ∧ b2' = b1) := by
  rcases x with ⟨a, b, d1, d2, pos⟩
  cases pos
  · change c (b, false) = !(c (a, false)) at hFlipColor
    change (let p := if c (a, false) then (fId (a, false), fId (d1, true)) else (fId (b, false), fId (d2, true))
            let q := if c (b, false) then (fId (b, false), fId (d2, true)) else (fId (d1, true), fId (a, false))
            (q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1))
    rw [hFlipColor]
    cases c (a, false)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · change c (d2, false) = !(c (a, false)) at hFlipColor
    change (let p := if c (a, false) then (fId (a, false), fId (d1, true)) else (fId (b, true), fId (d2, false))
            let q := if c (d2, false) then (fId (d2, false), fId (b, true)) else (fId (a, false), fId (d1, true))
            (q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1))
    rw [hFlipColor]
    cases c (a, false)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

theorem crossingMatEntry_swap_pair (b1 b2 : Nat) (eSign : Int) (i j : Nat) :
    crossingMatEntry b2 b1 eSign i j = crossingMatEntry b1 b2 eSign i j := by
  rw [crossingMatEntry_as_rank1, crossingMatEntry_as_rank1]
  have h : ∀ p q : Int, (q - p) * (q - p) = (p - q) * (p - q) := fun p q => by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub,
      Int.mul_comm q p]; omega
  have h2 : ∀ p1 q1 p2 q2 : Int, (q1 - p1) * (q2 - p2) = (p1 - q1) * (p2 - q2) := fun p1 q1 p2 q2 => by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h2]

theorem chartGoeritzList_set_flip (c : HalfEdge → Bool) (fId : HalfEdge → Nat) :
    ∀ (xs : List Crossing) (idx : Nat) (x : Crossing),
      xs[idx]? = some x →
      c (x.flip.a, false) = !(c (x.a, false)) →
      ∀ i j,
        let (b1, b2) := chartCrossingPair c fId x
        chartGoeritzList c fId (xs.set idx x.flip) i j =
          chartGoeritzList c fId xs i j +
            (-2 * eta x c) *
              (((if i = b1 then (1 : Int) else 0) - (if i = b2 then 1 else 0)) *
               ((if j = b1 then 1 else 0) - (if j = b2 then 1 else 0)))
  | [], _, _, hget, _, _, _ => by simp at hget
  | y :: rest, 0, x, hget, hfc, i, j => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [List.set_cons_zero, chartGoeritzList]
    have hpair := chartCrossingPair_flip y c fId hfc
    have heta := (crossingChange_eta_mu_correlated y c hfc).1
    dsimp only at hpair ⊢
    rw [heta]
    rcases hpair with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · rw [hb1, hb2, crossingMatEntry_as_rank1, crossingMatEntry_as_rank1]
      have hlin : ∀ (e v R : Int), (-e) * v + R = (e * v + R) + (-2 * e) * v := by
        intro e v R
        rw [Int.neg_mul, Int.mul_assoc (-2) e v]
        omega
      exact hlin (eta y c) _ _
    · rw [hb1, hb2, crossingMatEntry_swap_pair, crossingMatEntry_as_rank1, crossingMatEntry_as_rank1]
      have hlin : ∀ (e v R : Int), (-e) * v + R = (e * v + R) + (-2 * e) * v := by
        intro e v R
        rw [Int.neg_mul, Int.mul_assoc (-2) e v]
        omega
      exact hlin (eta y c) _ _
  | y :: rest, idx + 1, x, hget, hfc, i, j => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.set_cons_succ, chartGoeritzList]
    have ih := chartGoeritzList_set_flip c fId rest idx x hget hfc i j
    dsimp only at ih ⊢
    rw [ih]; omega

theorem muTotal_set_flip (c : HalfEdge → Bool) :
    ∀ (xs : List Crossing) (idx : Nat) (x : Crossing),
      xs[idx]? = some x →
      muTotal ⟨xs.set idx x.flip⟩ c - muTotal ⟨xs⟩ c = muTerm x.flip c - muTerm x c
  | [], _, _, hget => by simp at hget
  | y :: rest, 0, x, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [List.set_cons_zero]
    rw [muTotal_cons, muTotal_cons]; omega
  | y :: rest, idx + 1, x, hget => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.set_cons_succ]
    rw [muTotal_cons, muTotal_cons]
    have ih := muTotal_set_flip c rest idx x hget
    omega

theorem faceReach_crossingChange (D : Diagram) (i : Nat)
    (hDist : ∀ x, D.xs[i]? = some x → CrossingDistinctIO x) :
    ∀ {h₁ h₂ : HalfEdge}, FaceReach D.xs h₁ h₂ → FaceReach (crossingChange D i).xs h₁ h₂ := by
  intro h₁ h₂ hr
  induction hr with
  | refl h => exact .refl h
  | @step a b d hs _ ih =>
    have hs' : faceStep (crossingChange D i).xs a = some b := by
      rw [crossingChange_preserves_faceStep D i a hDist]; exact hs
    exact .step hs' ih

/-- **THEOREM (Complete Crossing-Change 2-Lipschitz Bound on `BlackChart`):**
    Flipping crossing `i` preserves `c` and `ch` verbatim and shifts `chartGLSig` by at most `2`! -/
theorem crossingChange_glSig_bound (S : SigLaws) (D : Diagram) (i : Nat) (x : Crossing)
    (c : HalfEdge → Bool) (ch : BlackChart D c)
    (hget : D.xs[i]? = some x)
    (hValid : ColoringValid D c)
    (hDist : CrossingDistinctIO x)
    (hFlipColor : c (x.flip.a, false) = !(c (x.a, false))) :
    ∃ ch' : BlackChart (crossingChange D i) c,
      ColoringValid (crossingChange D i) c ∧
      -2 ≤ chartGLSig S (crossingChange D i) c ch' - chartGLSig S D c ch ∧
      chartGLSig S (crossingChange D i) c ch' - chartGLSig S D c ch ≤ 2 := by
  have hDistAll : ∀ y, D.xs[i]? = some y → CrossingDistinctIO y := by
    intro y hy; rw [hget] at hy; cases hy; exact hDist
  have hValid' := crossingChange_preserves_coloringValid D i c hValid hDistAll
  let ch' : BlackChart (crossingChange D i) c := {
    m := ch.m
    fId := ch.fId
    lt := fun h hm hc => by
      unfold crossingChange at hm; rw [hget] at hm
      exact ch.lt h ((mem_allHalfEdges_set_flip D.xs i x h hget).mp hm) hc
    step_eq := fun h hm h' hs hc => by
      rw [crossingChange_preserves_faceStep D i h hDistAll] at hs
      unfold crossingChange at hm; rw [hget] at hm
      exact ch.step_eq h ((mem_allHalfEdges_set_flip D.xs i x h hget).mp hm) h' hs hc
    distinct_faces := fun h₁ hm₁ h₂ hm₂ hc₁ hc₂ hfid => by
      unfold crossingChange at hm₁ hm₂; rw [hget] at hm₁ hm₂
      have hr := ch.distinct_faces h₁ ((mem_allHalfEdges_set_flip D.xs i x h₁ hget).mp hm₁)
        h₂ ((mem_allHalfEdges_set_flip D.xs i x h₂ hget).mp hm₂) hc₁ hc₂ hfid
      exact faceReach_crossingChange D i hDistAll hr
  }
  refine ⟨ch', hValid', ?_⟩
  unfold chartGLSig
  have hMuDiff : muTotal (crossingChange D i) c - muTotal D c = muTerm x.flip c - muTerm x c := by
    unfold crossingChange; rw [hget]; exact muTotal_set_flip c D.xs i x hget
  have hCorr := (crossingChange_eta_mu_correlated x c hFlipColor).2
  have hEtaVal : eta x c = 1 ∨ eta x c = -1 := by
    unfold eta; cases c (x.a, false) <;> simp
  have hMatDiff : ∀ a, a < ch.m → ∀ b, b < ch.m →
      chartGoeritz (crossingChange D i) c ch' a b =
        chartGoeritz D c ch a b + (-2 * eta x c) *
          (((if a = (chartCrossingPair c ch.fId x).1 then (1 : Int) else 0) -
            (if a = (chartCrossingPair c ch.fId x).2 then 1 else 0)) *
           ((if b = (chartCrossingPair c ch.fId x).1 then 1 else 0) -
            (if b = (chartCrossingPair c ch.fId x).2 then 1 else 0))) := by
    intro a _ b _
    show chartGoeritzList c ch.fId (crossingChange D i).xs a b = _
    unfold crossingChange; rw [hget]
    exact chartGoeritzList_set_flip c ch.fId D.xs i x hget hFlipColor a b
  have hB := sig_crossing_change_bound S ch.m
    (chartCrossingPair c ch.fId x).1 (chartCrossingPair c ch.fId x).2
    (eta x c) (muTerm x.flip c - muTerm x c)
    (chartGoeritz D c ch) (chartGoeritz (crossingChange D i) c ch')
    (chartGoeritz_sym D c ch) hEtaVal hCorr hMatDiff
  change -2 ≤ (S.matSig ch.m (chartGoeritz (crossingChange D i) c ch') - muTotal (crossingChange D i) c) -
      (S.matSig ch.m (chartGoeritz D c ch) - muTotal D c) ∧
    (S.matSig ch.m (chartGoeritz (crossingChange D i) c ch') - muTotal (crossingChange D i) c) -
      (S.matSig ch.m (chartGoeritz D c ch) - muTotal D c) ≤ 2
  exact ⟨by omega, by omega⟩

/-! ### 4.2 Full `r1_last` Transport (`⟨[x]⟩ ↔ trivial`, Both Directions!) -/

theorem faceReach_fixed {xs : List Crossing} {h h' : HalfEdge}
    (hFix : faceStep xs h = some h) (hR : FaceReach xs h h') : h = h' := by
  induction hR with
  | refl => rfl
  | step hs _ ih =>
    rw [hFix] at hs
    cases hs
    exact ih hFix

/-- A single rank-1 Laplacian `eSign * (e_{b1} - e_{b2})(e_{b1} - e_{b2})ᵀ` with `b1 ≠ b2 < m`
    has signature `signInt eSign` for ANY ambient dimension `m`! -/
theorem matSig_single_rank1_distinct (S : SigLaws) (m b1 b2 : Nat) (eSign : Int)
    (hb1 : b1 < m) (hb2 : b2 < m) (hne : b1 ≠ b2) :
    S.matSig m (fun i j => crossingMatEntry b1 b2 eSign i j) = signInt eSign := by
  cases m with
  | zero => exact absurd hb1 (Nat.not_lt_zero _)
  | succ n =>
    let A : Mat := fun i j => crossingMatEntry b1 b2 eSign i j
    have hSymA : Sym (n + 1) A := fun i _ j _ => crossingMatEntry_symm b1 b2 eSign i j
    have hSwap := matSig_swap S (n + 1) b1 n A hSymA hb1 (Nat.lt_succ_self n)
    let b2' := swapIdx b1 n b2
    have hb2'lt : b2' < n := by
      unfold b2' swapIdx
      dby_cases h1 : b2 = b1
      · exact absurd h1.symm hne
      · rw [ite_eq_right h1]
        dby_cases h2 : b2 = n
        · rw [ite_eq_left h2]; omega
        · rw [ite_eq_right h2]; omega
    let u : Nat → Int := fun a => (if a = n then 1 else 0) - (if a = b2' then 1 else 0)
    let B : Mat := fun i j => (0 : Int) + eSign * u i * u j
    have hEq : ∀ i, i < n + 1 → ∀ j, j < n + 1 →
        A (swapIdx b1 n i) (swapIdx b1 n j) = B i j := by
      intro i _ j _
      show crossingMatEntry b1 b2 eSign (swapIdx b1 n i) (swapIdx b1 n j) = 0 + eSign * u i * u j
      rw [crossingMatEntry_as_rank1, Int.zero_add, Int.mul_assoc]
      have hiff1 : ∀ x, (swapIdx b1 n x = b1) ↔ (x = n) := by
        intro x; constructor
        · intro hx
          have h2 := congrArg (swapIdx b1 n) hx
          rw [swapIdx_invol] at h2
          unfold swapIdx at h2; rw [ite_eq_left rfl] at h2; exact h2
        · intro hx; rw [hx]; unfold swapIdx
          dby_cases h : n = b1
          · rw [h, ite_eq_left rfl]
          · rw [ite_eq_right h, ite_eq_left rfl]
      have hiff2 : ∀ x, (swapIdx b1 n x = b2) ↔ (x = b2') := by
        intro x; constructor
        · intro hx
          have h2 := congrArg (swapIdx b1 n) hx
          rw [swapIdx_invol] at h2; exact h2
        · intro hx; subst hx; exact swapIdx_invol b1 n b2
      have hu : ∀ x, ((if swapIdx b1 n x = b1 then (1 : Int) else 0) -
          (if swapIdx b1 n x = b2 then 1 else 0)) = u x := by
        intro x; unfold u
        have h1 : (if swapIdx b1 n x = b1 then (1 : Int) else 0) = if x = n then 1 else 0 := by
          dby_cases hx : x = n
          · rw [ite_eq_left hx, ite_eq_left ((hiff1 x).mpr hx)]
          · rw [ite_eq_right hx, ite_eq_right (fun h => hx ((hiff1 x).mp h))]
        have h2 : (if swapIdx b1 n x = b2 then (1 : Int) else 0) = if x = b2' then 1 else 0 := by
          dby_cases hx : x = b2'
          · rw [ite_eq_left hx, ite_eq_left ((hiff2 x).mpr hx)]
          · rw [ite_eq_right hx, ite_eq_right (fun h => hx ((hiff2 x).mp h))]
        rw [h1, h2]
      rw [hu i, hu j]
    have hSymSwap : Sym (n + 1) (fun i j => A (swapIdx b1 n i) (swapIdx b1 n j)) :=
      fun i hi j hj => hSymA _ (swapIdx_lt _ _ _ _ hb1 (Nat.lt_succ_self n) hi)
        _ (swapIdx_lt _ _ _ _ hb1 (Nat.lt_succ_self n) hj)
    rw [← hSwap, S.congr_mat (n + 1) _ B hSymSwap hEq]
    have hLeaf := sig_r1_leaf_elimination S n b2' eSign (fun _ _ => 0) hb2'lt
      (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rw [hLeaf, matSig_zero S n, Int.zero_add]

theorem allHalfEdges_singleton_true (a b c d : Nat) :
    allHalfEdges [⟨a, b, c, d, true⟩] = [(a, false), (b, true), (c, true), (d, false)] := rfl

theorem allHalfEdges_singleton_false (a b c d : Nat) :
    allHalfEdges [⟨a, b, c, d, false⟩] = [(a, false), (b, false), (c, true), (d, true)] := rfl

theorem inArcs_singleton_true (a b c d : Nat) :
    inArcs [⟨a, b, c, d, true⟩] = [a, d] := rfl

theorem inArcs_singleton_false (a b c d : Nat) :
    inArcs [⟨a, b, c, d, false⟩] = [a, b] := rfl

theorem r1_last_forward_glSig (S : SigLaws) (x : Crossing) (l e : Nat)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨[x]⟩ c)
    (hCurl : IsR1Curl x l e e) (hCB : CheckerboardAt x c) :
    chartGLSig S ⟨[x]⟩ c ch = 0 := by
  have hFT : false ≠ true := by decide
  have hTF : true ≠ false := by decide
  rcases hCurl with ⟨hle, _, hcase⟩
  have hZeroCase : ∀ b, muTerm x c = 0 →
      (∀ i j, chartGoeritz ⟨[x]⟩ c ch i j = crossingMatEntry b b (eta x c) i j) →
      chartGLSig S ⟨[x]⟩ c ch = 0 := by
    intro b hmu hG
    unfold chartGLSig
    have hEq : ∀ i, i < ch.m → ∀ j, j < ch.m → chartGoeritz ⟨[x]⟩ c ch i j = (fun _ _ => 0) i j := by
      intro i _ j _; rw [hG i j]; unfold crossingMatEntry; rw [ite_eq_left rfl]
    rw [S.congr_mat ch.m _ _ (chartGoeritz_sym ⟨[x]⟩ c ch) hEq, matSig_zero S ch.m]
    have hm : muTotal ⟨[x]⟩ c = muTerm x c := by simp [muTotal]
    rw [hm, hmu]; rfl
  have hOneCase : ∀ b1 b2, b1 < ch.m → b2 < ch.m → b1 ≠ b2 → muTerm x c = eta x c →
      (∀ i j, chartGoeritz ⟨[x]⟩ c ch i j = crossingMatEntry b1 b2 (eta x c) i j) →
      chartGLSig S ⟨[x]⟩ c ch = 0 := by
    intro b1 b2 hb1 hb2 hne hmu hG
    unfold chartGLSig
    have hEq : ∀ i, i < ch.m → ∀ j, j < ch.m →
        chartGoeritz ⟨[x]⟩ c ch i j = (fun a b => crossingMatEntry b1 b2 (eta x c) a b) i j :=
      fun i _ j _ => hG i j
    rw [S.congr_mat ch.m _ _ (chartGoeritz_sym ⟨[x]⟩ c ch) hEq,
      matSig_single_rank1_distinct S ch.m b1 b2 (eta x c) hb1 hb2 hne]
    have hm : muTotal ⟨[x]⟩ c = muTerm x c := by simp [muTotal]
    rw [hm, hmu]
    unfold eta signInt; cases c (x.a, false) <;> rfl
  rcases hcase with rfl | rfl | rfl | rfl
  ·
    cases hc0 : c (l, false)
    · have hc1 : c (l, true) = true := by
        have h01 : c (l, false) = !(c (l, true)) := hCB.1
        rw [hc0] at h01; cases h : c (l, true)
        · rw [h] at h01; cases h01
        · rfl
      have hStep : faceStep [⟨l, l, e, e, true⟩] (l, true) = some (e, false) := by
        show cwNextInList [⟨l, l, e, e, true⟩] (l, false) = some (e, false)
        unfold cwNextInList; rw [cwNextAtCrossing_pos_true, he_beq_refl]; rfl
      have hMem1 : (l, true) ∈ allHalfEdges [⟨l, l, e, e, true⟩] := by
        rw [allHalfEdges_singleton_true]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hFidEq := ch.step_eq (l, true) hMem1 (e, false) hStep hc1
      apply hZeroCase (ch.fId (l, true))
      · simp only [muTerm, hc0]
      · intro i j
        unfold chartGoeritz chartGoeritzList chartCrossingPair
        change crossingMatEntry (if c (l, false) then (ch.fId (l, false), ch.fId (e, true))
            else (ch.fId (l, true), ch.fId (e, false))).1
          (if c (l, false) then (ch.fId (l, false), ch.fId (e, true))
            else (ch.fId (l, true), ch.fId (e, false))).2 (eta ⟨l, l, e, e, true⟩ c) i j + 0 = _
        rw [Int.add_zero, hc0, hFidEq]; rfl
    · have hc2 : c (e, true) = true := by
        have h02 : c (l, false) = c (e, true) := hCB.2.1; rw [← h02, hc0]
      have hMem0 : (l, false) ∈ allHalfEdges [⟨l, l, e, e, true⟩] := by
        rw [allHalfEdges_singleton_true]; exact List.mem_cons_self ..
      have hMem2 : (e, true) ∈ allHalfEdges [⟨l, l, e, e, true⟩] := by
        rw [allHalfEdges_singleton_true]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hFix : faceStep [⟨l, l, e, e, true⟩] (l, false) = some (l, false) := by
        show cwNextInList [⟨l, l, e, e, true⟩] (l, true) = some (l, false)
        unfold cwNextInList; rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_refl]; rfl
      have hne : ch.fId (l, false) ≠ ch.fId (e, true) := by
        intro heq
        have hr := ch.distinct_faces (l, false) hMem0 (e, true) hMem2 hc0 hc2 heq
        cases faceReach_fixed hFix hr
      apply hOneCase (ch.fId (l, false)) (ch.fId (e, true))
        (ch.lt _ hMem0 hc0) (ch.lt _ hMem2 hc2) hne
      · simp only [muTerm, eta, hc0]; rfl
      · intro i j
        unfold chartGoeritz chartGoeritzList chartCrossingPair
        change crossingMatEntry (if c (l, false) then (ch.fId (l, false), ch.fId (e, true))
            else (ch.fId (l, true), ch.fId (e, false))).1
          (if c (l, false) then (ch.fId (l, false), ch.fId (e, true))
            else (ch.fId (l, true), ch.fId (e, false))).2 (eta ⟨l, l, e, e, true⟩ c) i j + 0 = _
        rw [Int.add_zero, hc0]; rfl
  ·
    cases hc0 : c (e, false)
    · have hc3 : c (l, false) = true := by
        have h01 : c (e, false) = !(c (e, true)) := hCB.1
        have h13 : c (e, true) = c (l, false) := hCB.2.2
        rw [hc0, h13] at h01; cases h : c (l, false)
        · rw [h] at h01; cases h01
        · rfl
      have hStep : faceStep [⟨e, e, l, l, true⟩] (l, false) = some (e, true) := by
        show cwNextInList [⟨e, e, l, l, true⟩] (l, true) = some (e, true)
        unfold cwNextInList
        rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_false_of_fst hle, he_beq_refl]; rfl
      have hMem3 : (l, false) ∈ allHalfEdges [⟨e, e, l, l, true⟩] := by
        rw [allHalfEdges_singleton_true]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hFidEq := ch.step_eq (l, false) hMem3 (e, true) hStep hc3
      apply hZeroCase (ch.fId (l, false))
      · simp only [muTerm, hc0]
      · intro i j
        unfold chartGoeritz chartGoeritzList chartCrossingPair
        change crossingMatEntry (if c (e, false) then (ch.fId (e, false), ch.fId (l, true))
            else (ch.fId (e, true), ch.fId (l, false))).1
          (if c (e, false) then (ch.fId (e, false), ch.fId (l, true))
            else (ch.fId (e, true), ch.fId (l, false))).2 (eta ⟨e, e, l, l, true⟩ c) i j + 0 = _
        rw [Int.add_zero, hc0, hFidEq]; rfl
    · have hc2 : c (l, true) = true := by
        have h02 : c (e, false) = c (l, true) := hCB.2.1; rw [← h02, hc0]
      have hMem0 : (e, false) ∈ allHalfEdges [⟨e, e, l, l, true⟩] := by
        rw [allHalfEdges_singleton_true]; exact List.mem_cons_self ..
      have hMem2 : (l, true) ∈ allHalfEdges [⟨e, e, l, l, true⟩] := by
        rw [allHalfEdges_singleton_true]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hFix : faceStep [⟨e, e, l, l, true⟩] (l, true) = some (l, true) := by
        show cwNextInList [⟨e, e, l, l, true⟩] (l, false) = some (l, true)
        unfold cwNextInList
        rw [cwNextAtCrossing_pos_true, he_beq_false_of_fst hle, he_beq_false_of_snd hFT,
          he_beq_false_of_snd hFT, he_beq_refl]; rfl
      have hne : ch.fId (e, false) ≠ ch.fId (l, true) := by
        intro heq
        have hr := ch.distinct_faces (l, true) hMem2 (e, false) hMem0 hc2 hc0 heq.symm
        cases faceReach_fixed hFix hr
      apply hOneCase (ch.fId (e, false)) (ch.fId (l, true))
        (ch.lt _ hMem0 hc0) (ch.lt _ hMem2 hc2) hne
      · simp only [muTerm, eta, hc0]; rfl
      · intro i j
        unfold chartGoeritz chartGoeritzList chartCrossingPair
        change crossingMatEntry (if c (e, false) then (ch.fId (e, false), ch.fId (l, true))
            else (ch.fId (e, true), ch.fId (l, false))).1
          (if c (e, false) then (ch.fId (e, false), ch.fId (l, true))
            else (ch.fId (e, true), ch.fId (l, false))).2 (eta ⟨e, e, l, l, true⟩ c) i j + 0 = _
        rw [Int.add_zero, hc0]; rfl
  ·
    cases hc0 : c (l, false)
    · have hc1 : c (e, false) = true := by
        have h01 : c (l, false) = !(c (e, false)) := hCB.1
        rw [hc0] at h01; cases h : c (e, false)
        · rw [h] at h01; cases h01
        · rfl
      have hc3 : c (l, true) = true := by
        have h13 : c (e, false) = c (l, true) := hCB.2.2; rw [← h13, hc1]
      have hMem1 : (e, false) ∈ allHalfEdges [⟨l, e, e, l, false⟩] := by
        rw [allHalfEdges_singleton_false]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hMem3 : (l, true) ∈ allHalfEdges [⟨l, e, e, l, false⟩] := by
        rw [allHalfEdges_singleton_false]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hFix : faceStep [⟨l, e, e, l, false⟩] (l, true) = some (l, true) := by
        show cwNextInList [⟨l, e, e, l, false⟩] (l, false) = some (l, true)
        unfold cwNextInList; rw [cwNextAtCrossing_pos_false, he_beq_refl]; rfl
      have hne : ch.fId (e, false) ≠ ch.fId (l, true) := by
        intro heq
        have hr := ch.distinct_faces (l, true) hMem3 (e, false) hMem1 hc3 hc1 heq.symm
        cases faceReach_fixed hFix hr
      apply hOneCase (ch.fId (e, false)) (ch.fId (l, true))
        (ch.lt _ hMem1 hc1) (ch.lt _ hMem3 hc3) hne
      · simp only [muTerm, eta, hc0]; rfl
      · intro i j
        unfold chartGoeritz chartGoeritzList chartCrossingPair
        change crossingMatEntry (if c (l, false) then (ch.fId (l, false), ch.fId (e, true))
            else (ch.fId (e, false), ch.fId (l, true))).1
          (if c (l, false) then (ch.fId (l, false), ch.fId (e, true))
            else (ch.fId (e, false), ch.fId (l, true))).2 (eta ⟨l, e, e, l, false⟩ c) i j + 0 = _
        rw [Int.add_zero, hc0]; rfl
    · have hStep : faceStep [⟨l, e, e, l, false⟩] (l, false) = some (e, true) := by
        show cwNextInList [⟨l, e, e, l, false⟩] (l, true) = some (e, true)
        unfold cwNextInList
        rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF,
          he_beq_false_of_fst hle, he_beq_refl]; rfl
      have hMem0 : (l, false) ∈ allHalfEdges [⟨l, e, e, l, false⟩] := by
        rw [allHalfEdges_singleton_false]; exact List.mem_cons_self ..
      have hFidEq := ch.step_eq (l, false) hMem0 (e, true) hStep hc0
      apply hZeroCase (ch.fId (l, false))
      · simp only [muTerm, hc0]
      · intro i j
        unfold chartGoeritz chartGoeritzList chartCrossingPair
        change crossingMatEntry (if c (l, false) then (ch.fId (l, false), ch.fId (e, true))
            else (ch.fId (e, false), ch.fId (l, true))).1
          (if c (l, false) then (ch.fId (l, false), ch.fId (e, true))
            else (ch.fId (e, false), ch.fId (l, true))).2 (eta ⟨l, e, e, l, false⟩ c) i j + 0 = _
        rw [Int.add_zero, hc0, hFidEq]; rfl
  ·
    cases hc0 : c (e, false)
    · have hc1 : c (l, false) = true := by
        have h01 : c (e, false) = !(c (l, false)) := hCB.1
        rw [hc0] at h01; cases h : c (l, false)
        · rw [h] at h01; cases h01
        · rfl
      have hc3 : c (e, true) = true := by
        have h13 : c (l, false) = c (e, true) := hCB.2.2; rw [← h13, hc1]
      have hMem1 : (l, false) ∈ allHalfEdges [⟨e, l, l, e, false⟩] := by
        rw [allHalfEdges_singleton_false]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hMem3 : (e, true) ∈ allHalfEdges [⟨e, l, l, e, false⟩] := by
        rw [allHalfEdges_singleton_false]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hFix : faceStep [⟨e, l, l, e, false⟩] (l, false) = some (l, false) := by
        show cwNextInList [⟨e, l, l, e, false⟩] (l, true) = some (l, false)
        unfold cwNextInList
        rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF, he_beq_refl]; rfl
      have hne : ch.fId (l, false) ≠ ch.fId (e, true) := by
        intro heq
        have hr := ch.distinct_faces (l, false) hMem1 (e, true) hMem3 hc1 hc3 heq
        cases faceReach_fixed hFix hr
      apply hOneCase (ch.fId (l, false)) (ch.fId (e, true))
        (ch.lt _ hMem1 hc1) (ch.lt _ hMem3 hc3) hne
      · simp only [muTerm, eta, hc0]; rfl
      · intro i j
        unfold chartGoeritz chartGoeritzList chartCrossingPair
        change crossingMatEntry (if c (e, false) then (ch.fId (e, false), ch.fId (l, true))
            else (ch.fId (l, false), ch.fId (e, true))).1
          (if c (e, false) then (ch.fId (e, false), ch.fId (l, true))
            else (ch.fId (l, false), ch.fId (e, true))).2 (eta ⟨e, l, l, e, false⟩ c) i j + 0 = _
        rw [Int.add_zero, hc0]; rfl
    · have hStep : faceStep [⟨e, l, l, e, false⟩] (l, true) = some (e, false) := by
        show cwNextInList [⟨e, l, l, e, false⟩] (l, false) = some (e, false)
        unfold cwNextInList
        rw [cwNextAtCrossing_pos_false, he_beq_false_of_fst hle, he_beq_refl]; rfl
      have hc2 : c (l, true) = true := by
        have h02 : c (e, false) = c (l, true) := hCB.2.1; rw [← h02, hc0]
      have hMem2 : (l, true) ∈ allHalfEdges [⟨e, l, l, e, false⟩] := by
        rw [allHalfEdges_singleton_false]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hFidEq := ch.step_eq (l, true) hMem2 (e, false) hStep hc2
      apply hZeroCase (ch.fId (l, true))
      · simp only [muTerm, hc0]
      · intro i j
        unfold chartGoeritz chartGoeritzList chartCrossingPair
        change crossingMatEntry (if c (e, false) then (ch.fId (e, false), ch.fId (l, true))
            else (ch.fId (l, false), ch.fId (e, true))).1
          (if c (e, false) then (ch.fId (e, false), ch.fId (l, true))
            else (ch.fId (l, false), ch.fId (e, true))).2 (eta ⟨e, l, l, e, false⟩ c) i j + 0 = _
        rw [Int.add_zero, hc0, hFidEq]; rfl

/-- Backward `r1_last` transport (`trivial → ⟨[x]⟩`): constructs an explicit valid White-1-gon
    coloring & 1-face chart on `⟨[x]⟩` with `chartGLSig = 0`! -/
theorem r1_last_backward_glSig (S : SigLaws) (x : Crossing) (l e : Nat)
    (hCurl : IsR1Curl x l e e) :
    ∃ (c : HalfEdge → Bool) (ch : BlackChart ⟨[x]⟩ c),
      ColoringValid ⟨[x]⟩ c ∧ chartGLSig S ⟨[x]⟩ c ch = 0 := by
  have hFT : false ≠ true := by decide
  have hTF : true ≠ false := by decide
  rcases hCurl with ⟨hle, _, hcase⟩
  have hel : e ≠ l := fun h => hle h.symm
  have mkOneChart : ∀ (x : Crossing) (c : HalfEdge → Bool) (h1 h2 : HalfEdge),
      ColoringValid ⟨[x]⟩ c →
      faceStep [x] h1 = some h2 → faceStep [x] h2 = some h1 →
      (∀ h ∈ allHalfEdges [x], c h = true → h = h1 ∨ h = h2) →
      muTerm x c = 0 →
      ∃ ch : BlackChart ⟨[x]⟩ c, ColoringValid ⟨[x]⟩ c ∧ chartGLSig S ⟨[x]⟩ c ch = 0 := by
    intro x c h1 h2 hVal hs1 hs2 hOnly hmu
    let ch : BlackChart ⟨[x]⟩ c := {
      m := 1
      fId := fun _ => 0
      lt := fun _ _ _ => Nat.zero_lt_one
      step_eq := fun _ _ _ _ _ => rfl
      distinct_faces := fun a ha b hb hca hcb _ => by
        rcases hOnly a ha hca with rfl | rfl <;> rcases hOnly b hb hcb with rfl | rfl
        · exact .refl _
        · exact .step hs1 (.refl _)
        · exact .step hs2 (.refl _)
        · exact .refl _
    }
    refine ⟨ch, hVal, ?_⟩
    unfold chartGLSig
    have hEq : ∀ i, i < 1 → ∀ j, j < 1 → chartGoeritz ⟨[x]⟩ c ch i j = (fun _ _ => 0) i j := by
      intro i _ j _
      show crossingMatEntry (chartCrossingPair c (fun _ => 0) x).1
          (chartCrossingPair c (fun _ => 0) x).2 (eta x c) i j + 0 = 0
      have hp : (chartCrossingPair c (fun _ => 0) x).1 = (chartCrossingPair c (fun _ => 0) x).2 := by
        unfold chartCrossingPair
        rcases ccwHalfEdges x with ⟨h0, h1, h2, h3⟩
        dsimp only
        cases c h0 <;> rfl
      unfold crossingMatEntry; rw [ite_eq_left hp]; rfl
    rw [S.congr_mat 1 _ _ (chartGoeritz_sym ⟨[x]⟩ c ch) hEq, matSig_zero S 1]
    have hm : muTotal ⟨[x]⟩ c = muTerm x c := by simp [muTotal]
    rw [hm, hmu]; rfl
  rcases hcase with rfl | rfl | rfl | rfl
  ·
    let c : HalfEdge → Bool := fun h => if h.1 == l then h.2 else !h.2
    have hclF : c (l, false) = false := by dsimp only [c]; rw [nat_beq_refl_pure]; rfl
    have hclT : c (l, true) = true := by dsimp only [c]; rw [nat_beq_refl_pure]; rfl
    have hceF : c (e, false) = true := by dsimp only [c]; rw [nat_beq_false_of_ne hel]; rfl
    have hceT : c (e, true) = false := by dsimp only [c]; rw [nat_beq_false_of_ne hel]; rfl
    have hs1 : faceStep [⟨l, l, e, e, true⟩] (l, true) = some (e, false) := by
      show cwNextInList [⟨l, l, e, e, true⟩] (l, false) = some (e, false)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_true, he_beq_refl]; rfl
    have hs2 : faceStep [⟨l, l, e, e, true⟩] (e, false) = some (l, true) := by
      show cwNextInList [⟨l, l, e, e, true⟩] (e, true) = some (l, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_false_of_fst hel, he_beq_refl]; rfl
    have hs0 : faceStep [⟨l, l, e, e, true⟩] (l, false) = some (l, false) := by
      show cwNextInList [⟨l, l, e, e, true⟩] (l, true) = some (l, false)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_refl]; rfl
    have hs3 : faceStep [⟨l, l, e, e, true⟩] (e, true) = some (e, true) := by
      show cwNextInList [⟨l, l, e, e, true⟩] (e, false) = some (e, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_true, he_beq_false_of_fst hel, he_beq_false_of_snd hFT,
        he_beq_false_of_snd hFT, he_beq_refl]; rfl
    have hVal : ColoringValid ⟨[⟨l, l, e, e, true⟩]⟩ c := by
      refine ⟨?_, ?_⟩
      · intro h hm h' hs
        rw [allHalfEdges_singleton_true] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · rw [hs0] at hs; cases hs; rfl
        · rw [hs1] at hs; cases hs; rw [hceF, hclT]
        · rw [hs3] at hs; cases hs; rfl
        · rw [hs2] at hs; cases hs; rw [hclT, hceF]
      · intro a ha
        rw [inArcs_singleton_true] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · rw [hclT, hclF]; rfl
        · rw [hceT, hceF]; rfl
    refine ⟨c, ?_⟩
    exact mkOneChart _ c (l, true) (e, false) hVal hs1 hs2 (fun h hm hc => by
      rw [allHalfEdges_singleton_true] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · rw [hclF] at hc; cases hc
      · exact Or.inl rfl
      · rw [hceT] at hc; cases hc
      · exact Or.inr rfl) (by simp only [muTerm, hclF])
  ·
    let c : HalfEdge → Bool := fun h => if h.1 == l then !h.2 else h.2
    have hclF : c (l, false) = true := by dsimp only [c]; rw [nat_beq_refl_pure]; rfl
    have hclT : c (l, true) = false := by dsimp only [c]; rw [nat_beq_refl_pure]; rfl
    have hceF : c (e, false) = false := by dsimp only [c]; rw [nat_beq_false_of_ne hel]; rfl
    have hceT : c (e, true) = true := by dsimp only [c]; rw [nat_beq_false_of_ne hel]; rfl
    have hs1 : faceStep [⟨e, e, l, l, true⟩] (l, false) = some (e, true) := by
      show cwNextInList [⟨e, e, l, l, true⟩] (l, true) = some (e, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_false_of_fst hle, he_beq_refl]; rfl
    have hs2 : faceStep [⟨e, e, l, l, true⟩] (e, true) = some (l, false) := by
      show cwNextInList [⟨e, e, l, l, true⟩] (e, false) = some (l, false)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_true, he_beq_refl]; rfl
    have hs0 : faceStep [⟨e, e, l, l, true⟩] (e, false) = some (e, false) := by
      show cwNextInList [⟨e, e, l, l, true⟩] (e, true) = some (e, false)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_refl]; rfl
    have hs3 : faceStep [⟨e, e, l, l, true⟩] (l, true) = some (l, true) := by
      show cwNextInList [⟨e, e, l, l, true⟩] (l, false) = some (l, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_true, he_beq_false_of_fst hle, he_beq_false_of_snd hFT,
        he_beq_false_of_snd hFT, he_beq_refl]; rfl
    have hVal : ColoringValid ⟨[⟨e, e, l, l, true⟩]⟩ c := by
      refine ⟨?_, ?_⟩
      · intro h hm h' hs
        rw [allHalfEdges_singleton_true] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · rw [hs0] at hs; cases hs; rfl
        · rw [hs2] at hs; cases hs; rw [hclF, hceT]
        · rw [hs3] at hs; cases hs; rfl
        · rw [hs1] at hs; cases hs; rw [hceT, hclF]
      · intro a ha
        rw [inArcs_singleton_true] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · rw [hceT, hceF]; rfl
        · rw [hclT, hclF]; rfl
    refine ⟨c, ?_⟩
    exact mkOneChart _ c (l, false) (e, true) hVal hs1 hs2 (fun h hm hc => by
      rw [allHalfEdges_singleton_true] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · rw [hceF] at hc; cases hc
      · exact Or.inr rfl
      · rw [hclT] at hc; cases hc
      · exact Or.inl rfl) (by simp only [muTerm, hceF])
  ·
    let c : HalfEdge → Bool := fun h => if h.1 == l then !h.2 else h.2
    have hclF : c (l, false) = true := by dsimp only [c]; rw [nat_beq_refl_pure]; rfl
    have hclT : c (l, true) = false := by dsimp only [c]; rw [nat_beq_refl_pure]; rfl
    have hceF : c (e, false) = false := by dsimp only [c]; rw [nat_beq_false_of_ne hel]; rfl
    have hceT : c (e, true) = true := by dsimp only [c]; rw [nat_beq_false_of_ne hel]; rfl
    have hs1 : faceStep [⟨l, e, e, l, false⟩] (l, false) = some (e, true) := by
      show cwNextInList [⟨l, e, e, l, false⟩] (l, true) = some (e, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF,
        he_beq_false_of_fst hle, he_beq_refl]; rfl
    have hs2 : faceStep [⟨l, e, e, l, false⟩] (e, true) = some (l, false) := by
      show cwNextInList [⟨l, e, e, l, false⟩] (e, false) = some (l, false)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_fst hel, he_beq_refl]; rfl
    have hs0 : faceStep [⟨l, e, e, l, false⟩] (l, true) = some (l, true) := by
      show cwNextInList [⟨l, e, e, l, false⟩] (l, false) = some (l, true)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_false, he_beq_refl]; rfl
    have hs3 : faceStep [⟨l, e, e, l, false⟩] (e, false) = some (e, false) := by
      show cwNextInList [⟨l, e, e, l, false⟩] (e, true) = some (e, false)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF, he_beq_refl]; rfl
    have hVal : ColoringValid ⟨[⟨l, e, e, l, false⟩]⟩ c := by
      refine ⟨?_, ?_⟩
      · intro h hm h' hs
        rw [allHalfEdges_singleton_false] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · rw [hs1] at hs; cases hs; rw [hceT, hclF]
        · rw [hs3] at hs; cases hs; rfl
        · rw [hs2] at hs; cases hs; rw [hclF, hceT]
        · rw [hs0] at hs; cases hs; rfl
      · intro a ha
        rw [inArcs_singleton_false] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · rw [hclT, hclF]; rfl
        · rw [hceT, hceF]; rfl
    refine ⟨c, ?_⟩
    exact mkOneChart _ c (l, false) (e, true) hVal hs1 hs2 (fun h hm hc => by
      rw [allHalfEdges_singleton_false] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [hceF] at hc; cases hc
      · exact Or.inr rfl
      · rw [hclT] at hc; cases hc) (by simp only [muTerm, hclF])
  ·
    let c : HalfEdge → Bool := fun h => if h.1 == l then h.2 else !h.2
    have hclF : c (l, false) = false := by dsimp only [c]; rw [nat_beq_refl_pure]; rfl
    have hclT : c (l, true) = true := by dsimp only [c]; rw [nat_beq_refl_pure]; rfl
    have hceF : c (e, false) = true := by dsimp only [c]; rw [nat_beq_false_of_ne hel]; rfl
    have hceT : c (e, true) = false := by dsimp only [c]; rw [nat_beq_false_of_ne hel]; rfl
    have hs1 : faceStep [⟨e, l, l, e, false⟩] (l, true) = some (e, false) := by
      show cwNextInList [⟨e, l, l, e, false⟩] (l, false) = some (e, false)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_fst hle, he_beq_refl]; rfl
    have hs2 : faceStep [⟨e, l, l, e, false⟩] (e, false) = some (l, true) := by
      show cwNextInList [⟨e, l, l, e, false⟩] (e, true) = some (l, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF,
        he_beq_false_of_fst hel, he_beq_refl]; rfl
    have hs0 : faceStep [⟨e, l, l, e, false⟩] (l, false) = some (l, false) := by
      show cwNextInList [⟨e, l, l, e, false⟩] (l, true) = some (l, false)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF, he_beq_refl]; rfl
    have hs3 : faceStep [⟨e, l, l, e, false⟩] (e, true) = some (e, true) := by
      show cwNextInList [⟨e, l, l, e, false⟩] (e, false) = some (e, true)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_false, he_beq_refl]; rfl
    have hVal : ColoringValid ⟨[⟨e, l, l, e, false⟩]⟩ c := by
      refine ⟨?_, ?_⟩
      · intro h hm h' hs
        rw [allHalfEdges_singleton_false] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · rw [hs2] at hs; cases hs; rw [hclT, hceF]
        · rw [hs0] at hs; cases hs; rfl
        · rw [hs1] at hs; cases hs; rw [hceF, hclT]
        · rw [hs3] at hs; cases hs; rfl
      · intro a ha
        rw [inArcs_singleton_false] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · rw [hceT, hceF]; rfl
        · rw [hclT, hclF]; rfl
    refine ⟨c, ?_⟩
    exact mkOneChart _ c (l, true) (e, false) hVal hs1 hs2 (fun h hm hc => by
      rw [allHalfEdges_singleton_false] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · rw [hclF] at hc; cases hc
      · exact Or.inl rfl
      · rw [hceT] at hc; cases hc) (by simp only [muTerm, hceF])

/-! ### 4.3 Full `iso` Transport (`ListPerm` + Bijective Relabelling, Both Directions!) -/

/-- No half-edge appears twice in `allHalfEdges xs` (holds for every valid diagram). -/
def HalfEdgesUnique (xs : List Crossing) : Prop :=
  ∀ (x y : Crossing) (l₁ : List Crossing) (h : HalfEdge),
    ListPerm xs (x :: y :: l₁) →
    cwNextAtCrossing x h ≠ none → cwNextAtCrossing y h = none

theorem mem_allHalfEdges_perm : ∀ {xs ys : List Crossing}, ListPerm xs ys →
    ∀ h, h ∈ allHalfEdges xs ↔ h ∈ allHalfEdges ys
  | _, _, .nil, _ => Iff.rfl
  | _, _, .cons x hp, h => by
    simp only [allHalfEdges, List.foldr_cons, List.mem_cons]
    have ih := mem_allHalfEdges_perm hp h
    constructor
    · rintro (a | a | a | a | hr)
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (ih.mp hr))))
    · rintro (a | a | a | a | hr)
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (ih.mpr hr))))
  | _, _, .swap x y l, h => by
    simp only [allHalfEdges, List.foldr_cons, List.mem_cons]
    constructor
    · rintro (a | a | a | a | b | b | b | b | hr)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))
      · exact Or.inl b
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl b))
      · exact Or.inr (Or.inr (Or.inr (Or.inl b)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))))
    · rintro (b | b | b | b | a | a | a | a | hr)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b)))))))
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))))
  | _, _, .trans h1 h2, h =>
    (mem_allHalfEdges_perm h1 h).trans (mem_allHalfEdges_perm h2 h)

theorem mem_inArcs_perm : ∀ {xs ys : List Crossing}, ListPerm xs ys →
    ∀ e, e ∈ inArcs xs ↔ e ∈ inArcs ys
  | _, _, .nil, _ => Iff.rfl
  | _, _, .cons x hp, e => by
    simp only [inArcs, List.foldr_cons, List.mem_cons]
    have ih := mem_inArcs_perm hp e
    constructor
    · rintro (a | a | hr)
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (ih.mp hr))
    · rintro (a | a | hr)
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (ih.mpr hr))
  | _, _, .swap x y l, e => by
    simp only [inArcs, List.foldr_cons, List.mem_cons]
    constructor
    · rintro (a | a | b | b | hr)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · exact Or.inl b
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hr)))
    · rintro (b | b | a | a | hr)
      · exact Or.inr (Or.inr (Or.inl b))
      · exact Or.inr (Or.inr (Or.inr (Or.inl b)))
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hr)))
  | _, _, .trans h1 h2, e =>
    (mem_inArcs_perm h1 e).trans (mem_inArcs_perm h2 e)

/-- Helper: `cwNextInList` invariance under `ListPerm` when no two crossings share a half-edge. -/
theorem cwNextInList_perm_of_disjoint :
    ∀ {xs ys : List Crossing}, ListPerm xs ys →
      (∀ (x y : Crossing) (l : List Crossing) (h : HalfEdge),
        ListPerm xs (x :: y :: l) → cwNextAtCrossing x h ≠ none → cwNextAtCrossing y h = none) →
      ∀ h, cwNextInList xs h = cwNextInList ys h
  | _, _, .nil, _, _ => rfl
  | x :: l₁, _ :: l₂, .cons _ hp, hDisj, h => by
    simp only [cwNextInList]
    cases hx : cwNextAtCrossing x h with
    | some nxt => rfl
    | none =>
      exact cwNextInList_perm_of_disjoint hp
        (fun a b r h' hp' => hDisj a b (x :: r) h' (.trans (.cons x hp') (.trans (.swap a x (b :: r)) (.cons a (.swap b x r))))) h
  | y :: x :: l, _ :: _ :: _, .swap _ _ _, hDisj, h => by
    simp only [cwNextInList]
    cases hy : cwNextAtCrossing y h with
    | none => rfl
    | some nxt =>
      have hx : cwNextAtCrossing x h = none := by
        apply hDisj y x l h (ListPerm.refl _)
        rw [hy]; intro hc; cases hc
      rw [hx]
  | _, _, .trans h1 h2, hDisj, h => by
    have hEq1 := cwNextInList_perm_of_disjoint h1 hDisj h
    have hDisj2 : ∀ (x y : Crossing) (l : List Crossing) (h' : HalfEdge),
        ListPerm _ (x :: y :: l) → cwNextAtCrossing x h' ≠ none → cwNextAtCrossing y h' = none :=
      fun x y l h' hp => hDisj x y l h' (.trans h1 hp)
    exact hEq1.trans (cwNextInList_perm_of_disjoint h2 hDisj2 h)

/-- Helper: `mapLabels f` commutes with `ccwHalfEdges`. -/
def mapHE (f : Nat → Nat) (h : HalfEdge) : HalfEdge := (f h.1, h.2)

theorem cwNextAtCrossing_mapLabels (f g : Nat → Nat) (x : Crossing)
    (hInv : g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d)
    (h : HalfEdge) (hEqFG : f (g h.1) = h.1) :
    cwNextAtCrossing (x.mapLabels f) h =
      (cwNextAtCrossing x (mapHE g h)).map (mapHE f) := by
  rcases x with ⟨a, b, c, d, pos⟩
  rcases h with ⟨e, fl⟩
  rcases hInv with ⟨ha, hb, hc, hd⟩
  have hbeq : ∀ (u : Nat) (b1 b2 : Bool), g (f u) = u →
      (((e, fl) : HalfEdge) == (f u, b1)) = (((g e, fl) : HalfEdge) == (u, b1)) := by
    intro u b1 _ hgu
    show (e == f u && fl == b1) = (g e == u && fl == b1)
    congr 1
    cases h1 : (e == f u) <;> cases h2 : (g e == u)
    · rfl
    · exfalso
      have heq : g e = u := nat_eq_of_beq_pure _ _ h2
      dsimp only at hEqFG
      have hfe : e = f u := by rw [← hEqFG, heq]
      rw [hfe, nat_beq_refl_pure] at h1; cases h1
    · exfalso
      have heq : e = f u := nat_eq_of_beq_pure _ _ h1
      have hge : g e = u := by rw [heq, hgu]
      rw [hge, nat_beq_refl_pure] at h2; cases h2
    · rfl
  cases pos
  · change cwNextAtCrossing ⟨f a, f b, f c, f d, false⟩ (e, fl) =
      (cwNextAtCrossing ⟨a, b, c, d, false⟩ (g e, fl)).map (mapHE f)
    rw [cwNextAtCrossing_pos_false, cwNextAtCrossing_pos_false]
    rw [hbeq a false fl ha, hbeq b false fl hb, hbeq c true fl hc, hbeq d true fl hd]
    cases (((g e, fl) : HalfEdge) == (a, false))
    · cases (((g e, fl) : HalfEdge) == (b, false))
      · cases (((g e, fl) : HalfEdge) == (c, true))
        · cases (((g e, fl) : HalfEdge) == (d, true)) <;> rfl
        · rfl
      · rfl
    · rfl
  · change cwNextAtCrossing ⟨f a, f b, f c, f d, true⟩ (e, fl) =
      (cwNextAtCrossing ⟨a, b, c, d, true⟩ (g e, fl)).map (mapHE f)
    rw [cwNextAtCrossing_pos_true, cwNextAtCrossing_pos_true]
    rw [hbeq a false fl ha, hbeq b true fl hb, hbeq c true fl hc, hbeq d false fl hd]
    cases (((g e, fl) : HalfEdge) == (a, false))
    · cases (((g e, fl) : HalfEdge) == (b, true))
      · cases (((g e, fl) : HalfEdge) == (c, true))
        · cases (((g e, fl) : HalfEdge) == (d, false)) <;> rfl
        · rfl
      · rfl
    · rfl

theorem chartGoeritzList_mapLabels (f g : Nat → Nat) (c : HalfEdge → Bool) (fId : HalfEdge → Nat) :
    ∀ (xs : List Crossing),
      (∀ x ∈ xs, g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d) →
      ∀ i j,
        chartGoeritzList (fun h => c (mapHE g h)) (fun h => fId (mapHE g h))
          (xs.map (Crossing.mapLabels f)) i j =
        chartGoeritzList c fId xs i j
  | [], _, _, _ => rfl
  | x :: rest, hInv, i, j => by
    have hx := hInv x (List.mem_cons_self ..)
    have hrest := fun y hy => hInv y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, chartGoeritzList]
    have heta : eta (x.mapLabels f) (fun h => c (mapHE g h)) = eta x c := by
      change (if c (g (f x.a), false) then (1 : Int) else -1) = (if c (x.a, false) then 1 else -1)
      rw [hx.1]
    have hpair : chartCrossingPair (fun h => c (mapHE g h)) (fun h => fId (mapHE g h)) (x.mapLabels f) =
        chartCrossingPair c fId x := by
      rcases x with ⟨a, b, d1, d2, pos⟩
      rcases hx with ⟨ha, hb, hc, hd⟩
      cases pos
      · unfold chartCrossingPair Crossing.mapLabels mapHE
        change (if c (g (f a), false) then (fId (g (f a), false), fId (g (f d1), true))
                else (fId (g (f b), false), fId (g (f d2), true))) =
               (if c (a, false) then (fId (a, false), fId (d1, true))
                else (fId (b, false), fId (d2, true)))
        rw [ha, hb, hc, hd]
      · unfold chartCrossingPair Crossing.mapLabels mapHE
        change (if c (g (f a), false) then (fId (g (f a), false), fId (g (f d1), true))
                else (fId (g (f b), true), fId (g (f d2), false))) =
               (if c (a, false) then (fId (a, false), fId (d1, true))
                else (fId (b, true), fId (d2, false)))
        rw [ha, hb, hc, hd]
    rw [heta, hpair, chartGoeritzList_mapLabels f g c fId rest hrest i j]

theorem muTotal_mapLabels (f g : Nat → Nat) (c : HalfEdge → Bool) :
    ∀ (xs : List Crossing),
      (∀ x ∈ xs, g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d) →
      muTotal ⟨xs.map (Crossing.mapLabels f)⟩ (fun h => c (mapHE g h)) = muTotal ⟨xs⟩ c
  | [], _ => rfl
  | x :: rest, hInv => by
    have hx := hInv x (List.mem_cons_self ..)
    have hrest := fun y hy => hInv y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons]
    rw [muTotal_cons, muTotal_cons, muTotal_mapLabels f g c rest hrest]
    have hmt : muTerm (x.mapLabels f) (fun h => c (mapHE g h)) = muTerm x c := by
      unfold muTerm Crossing.mapLabels mapHE; dsimp only; rw [hx.1]
    rw [hmt]

theorem chartGoeritzList_mapLabels_back (f : Nat → Nat) (c' : HalfEdge → Bool) (fId' : HalfEdge → Nat) :
    ∀ (xs : List Crossing) (i j : Nat),
      chartGoeritzList (fun h => c' (mapHE f h)) (fun h => fId' (mapHE f h)) xs i j =
      chartGoeritzList c' fId' (xs.map (Crossing.mapLabels f)) i j
  | [], _, _ => rfl
  | x :: rest, i, j => by
    simp only [List.map_cons, chartGoeritzList]
    have heta : eta x (fun h => c' (mapHE f h)) = eta (x.mapLabels f) c' := rfl
    have hpair : chartCrossingPair (fun h => c' (mapHE f h)) (fun h => fId' (mapHE f h)) x =
        chartCrossingPair c' fId' (x.mapLabels f) := by
      rcases x with ⟨a, b, d1, d2, pos⟩
      cases pos <;> rfl
    rw [heta, hpair, chartGoeritzList_mapLabels_back f c' fId' rest i j]

theorem muTotal_mapLabels_back (f : Nat → Nat) (c' : HalfEdge → Bool) :
    ∀ (xs : List Crossing),
      muTotal ⟨xs⟩ (fun h => c' (mapHE f h)) = muTotal ⟨xs.map (Crossing.mapLabels f)⟩ c'
  | [] => rfl
  | x :: rest => by
    simp only [List.map_cons]
    rw [muTotal_cons, muTotal_cons, muTotal_mapLabels_back f c' rest]
    rfl

theorem mem_allHalfEdges_mapLabels_iff (f : Nat → Nat) :
    ∀ (xs : List Crossing) (h : HalfEdge),
      h ∈ allHalfEdges (xs.map (Crossing.mapLabels f)) ↔
      ∃ h₀ ∈ allHalfEdges xs, mapHE f h₀ = h
  | [], h => by
    simp only [List.map_nil, allHalfEdges, List.foldr_nil, List.not_mem_nil]
    exact ⟨fun hf => False.elim hf, fun ⟨_, hf, _⟩ => hf⟩
  | x :: rest, h => by
    simp only [List.map_cons, allHalfEdges, List.foldr_cons, List.mem_cons]
    have ih := mem_allHalfEdges_mapLabels_iff f rest h
    have hccw : ccwHalfEdges (x.mapLabels f) =
        (mapHE f (ccwHalfEdges x).1, mapHE f (ccwHalfEdges x).2.1,
         mapHE f (ccwHalfEdges x).2.2.1, mapHE f (ccwHalfEdges x).2.2.2) := by
      rcases x with ⟨a, b, c, d, pos⟩; cases pos <;> rfl
    rw [hccw]
    constructor
    · rintro (rfl | rfl | rfl | rfl | hr)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · rcases ih.mp hr with ⟨h0, hm0, rfl⟩
        exact ⟨h0, Or.inr (Or.inr (Or.inr (Or.inr hm0))), rfl⟩
    · rintro ⟨h0, (rfl | rfl | rfl | rfl | hr), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (ih.mpr ⟨h0, hr, rfl⟩))))

theorem mem_inArcs_mapLabels_iff (f : Nat → Nat) :
    ∀ (xs : List Crossing) (e : Nat),
      e ∈ inArcs (xs.map (Crossing.mapLabels f)) ↔ ∃ e₀ ∈ inArcs xs, f e₀ = e
  | [], e => by
    simp only [List.map_nil, inArcs, List.foldr_nil, List.not_mem_nil]
    exact ⟨fun hf => False.elim hf, fun ⟨_, hf, _⟩ => hf⟩
  | x :: rest, e => by
    simp only [List.map_cons, inArcs, List.foldr_cons, List.mem_cons]
    have ih := mem_inArcs_mapLabels_iff f rest e
    have hio : (x.mapLabels f).inUnder = f x.inUnder ∧ (x.mapLabels f).inOver = f x.inOver := by
      rcases x with ⟨a, b, c, d, pos⟩; cases pos <;> exact ⟨rfl, rfl⟩
    rw [hio.1, hio.2]
    constructor
    · rintro (rfl | rfl | hr)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
      · rcases ih.mp hr with ⟨e0, hm0, rfl⟩
        exact ⟨e0, Or.inr (Or.inr hm0), rfl⟩
    · rintro ⟨e0, (rfl | rfl | hr), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (ih.mpr ⟨e0, hr, rfl⟩))

theorem cwNextInList_mapLabels (f g : Nat → Nat) :
    ∀ (xs : List Crossing),
      (∀ x ∈ xs, g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d) →
      ∀ (h : HalfEdge), f (g h.1) = h.1 →
        cwNextInList (xs.map (Crossing.mapLabels f)) h =
          (cwNextInList xs (mapHE g h)).map (mapHE f)
  | [], _, _, _ => rfl
  | x :: rest, hInv, h, hfg => by
    have hx := hInv x (List.mem_cons_self ..)
    have hrest := fun y hy => hInv y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, cwNextInList]
    rw [cwNextAtCrossing_mapLabels f g x hx h hfg]
    cases cwNextAtCrossing x (mapHE g h) with
    | none => exact cwNextInList_mapLabels f g rest hrest h hfg
    | some nxt => rfl

theorem faceStep_mapLabels (f g : Nat → Nat) (xs : List Crossing)
    (hInv : ∀ x ∈ xs, g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d)
    (h : HalfEdge) (hfg : f (g h.1) = h.1) :
    faceStep (xs.map (Crossing.mapLabels f)) h = (faceStep xs (mapHE g h)).map (mapHE f) := by
  unfold faceStep
  have h1 : cwNextInList (xs.map (Crossing.mapLabels f)) (h.1, !h.2) =
      (cwNextInList xs (mapHE g (h.1, !h.2))).map (mapHE f) :=
    cwNextInList_mapLabels f g xs hInv (h.1, !h.2) hfg
  exact h1

theorem faceReach_perm {xs ys : List Crossing} (hEq : ∀ h, faceStep xs h = faceStep ys h) :
    ∀ {h₁ h₂ : HalfEdge}, FaceReach xs h₁ h₂ → FaceReach ys h₁ h₂ := by
  intro h₁ h₂ hr
  induction hr with
  | refl h => exact .refl h
  | @step a b d hs _ ih =>
    rw [hEq a] at hs
    exact .step hs ih

theorem faceReach_mapLabels (f g : Nat → Nat) (xs : List Crossing)
    (hInv : ∀ x ∈ xs, g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d) :
    ∀ {h₁ h₂ : HalfEdge},
      (∀ h ∈ allHalfEdges xs, g (f h.1) = h.1) →
      (∀ h, ∀ h', faceStep xs h = some h' → h ∈ allHalfEdges xs → h' ∈ allHalfEdges xs) →
      h₁ ∈ allHalfEdges xs → FaceReach xs h₁ h₂ →
      FaceReach (xs.map (Crossing.mapLabels f)) (mapHE f h₁) (mapHE f h₂) := by
  intro h₁ h₂ hgf hClosed hm1 hr
  induction hr with
  | refl h => exact .refl (mapHE f h)
  | @step a b d hs _ ih =>
    have hfg : f (g (mapHE f a).1) = (mapHE f a).1 := by
      show f (g (f a.1)) = f a.1
      rw [hgf a hm1]
    have hs' : faceStep (xs.map (Crossing.mapLabels f)) (mapHE f a) = some (mapHE f b) := by
      rw [faceStep_mapLabels f g xs hInv (mapHE f a) hfg]
      have hga : mapHE g (mapHE f a) = a := by
        rcases a with ⟨e, fl⟩; show (g (f e), fl) = (e, fl); rw [hgf (e, fl) hm1]
      rw [hga, hs]; rfl
    exact .step hs' (ih (hClosed a b hs hm1))

theorem inv_on_allHalfEdges (f g : Nat → Nat) :
    ∀ (xs : List Crossing),
      (∀ x ∈ xs, g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d) →
      ∀ h ∈ allHalfEdges xs, g (f h.1) = h.1
  | [], _, _, hm => by cases hm
  | x :: rest, hInv, h, hm => by
    have hx := hInv x (List.mem_cons_self ..)
    have hrest := fun y hy => hInv y (List.mem_cons_of_mem x hy)
    simp only [allHalfEdges, List.foldr_cons, List.mem_cons] at hm
    rcases x with ⟨a, b, c, d, pos⟩
    cases pos <;> simp only [ccwHalfEdges] at hm <;>
      rcases hm with rfl | rfl | rfl | rfl | hr
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2.1
    · exact hx.2.2.2
    · exact inv_on_allHalfEdges f g rest hrest h hr
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2.1
    · exact hx.2.2.2
    · exact inv_on_allHalfEdges f g rest hrest h hr

theorem inv_on_inArcs (f g : Nat → Nat) :
    ∀ (xs : List Crossing),
      (∀ x ∈ xs, g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d) →
      ∀ e ∈ inArcs xs, g (f e) = e
  | [], _, _, hm => by cases hm
  | x :: rest, hInv, e, hm => by
    have hx := hInv x (List.mem_cons_self ..)
    have hrest := fun y hy => hInv y (List.mem_cons_of_mem x hy)
    simp only [inArcs, List.foldr_cons, List.mem_cons] at hm
    rcases x with ⟨a, b, c, d, pos⟩
    cases pos <;> simp only [Crossing.inUnder, Crossing.inOver] at hm <;>
      rcases hm with rfl | rfl | hr
    · exact hx.1
    · exact hx.2.1
    · exact inv_on_inArcs f g rest hrest e hr
    · exact hx.1
    · exact hx.2.2.2
    · exact inv_on_inArcs f g rest hrest e hr

theorem cwNextAtCrossing_mem_allHalfEdges (x : Crossing) (h h' : HalfEdge)
    (hs : cwNextAtCrossing x h = some h') :
    h' ∈ allHalfEdges [x] := by
  rcases x with ⟨a, b, c, d, pos⟩
  cases pos
  · rw [cwNextAtCrossing_pos_false] at hs
    rw [allHalfEdges_singleton_false]
    dby_cases h1 : (h == (a, false)) = true
    · rw [ite_eq_left h1] at hs; cases hs
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · rw [ite_eq_right h1] at hs
      dby_cases h2 : (h == (b, false)) = true
      · rw [ite_eq_left h2] at hs; cases hs; exact List.mem_cons_self ..
      · rw [ite_eq_right h2] at hs
        dby_cases h3 : (h == (c, true)) = true
        · rw [ite_eq_left h3] at hs; cases hs; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · rw [ite_eq_right h3] at hs
          dby_cases h4 : (h == (d, true)) = true
          · rw [ite_eq_left h4] at hs; cases hs
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          · rw [ite_eq_right h4] at hs; cases hs
  · rw [cwNextAtCrossing_pos_true] at hs
    rw [allHalfEdges_singleton_true]
    dby_cases h1 : (h == (a, false)) = true
    · rw [ite_eq_left h1] at hs; cases hs
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · rw [ite_eq_right h1] at hs
      dby_cases h2 : (h == (b, true)) = true
      · rw [ite_eq_left h2] at hs; cases hs; exact List.mem_cons_self ..
      · rw [ite_eq_right h2] at hs
        dby_cases h3 : (h == (c, true)) = true
        · rw [ite_eq_left h3] at hs; cases hs; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · rw [ite_eq_right h3] at hs
          dby_cases h4 : (h == (d, false)) = true
          · rw [ite_eq_left h4] at hs; cases hs
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          · rw [ite_eq_right h4] at hs; cases hs

theorem faceStep_mem_allHalfEdges : ∀ (xs : List Crossing) (h h' : HalfEdge),
    faceStep xs h = some h' → h' ∈ allHalfEdges xs
  | [], _, _, hs => by cases hs
  | x :: rest, h, h', hs => by
    unfold faceStep cwNextInList at hs
    simp only [allHalfEdges, List.foldr_cons, List.mem_cons]
    cases hx : cwNextAtCrossing x (h.1, !h.2) with
    | some nxt =>
      rw [hx] at hs; cases hs
      have hm := cwNextAtCrossing_mem_allHalfEdges x (h.1, !h.2) h' hx
      simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | none =>
      rw [hx] at hs
      exact Or.inr (Or.inr (Or.inr (Or.inr (faceStep_mem_allHalfEdges rest h h' hs))))

/-- **THEOREM (Complete Forward `iso` Transport):**
    Under ANY crossing permutation `ListPerm D.xs xs'` + bijective label map `(f, g)`,
    `c ↦ c ∘ g` and `ch ↦ ch ∘ g` preserve `ColoringValid`, `BlackChart`, AND `chartGLSig` identically! -/
theorem iso_forward_glSig_transport (S : SigLaws) {D D' : Diagram} (f g : Nat → Nat)
    (xs' : List Crossing)
    (hPerm : ListPerm D.xs xs')
    (hMap : D' = mapDiagramLabels f ⟨xs'⟩)
    (hInv : ∀ x ∈ xs', g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d)
    (hUniq : HalfEdgesUnique D.xs)
    (c : HalfEdge → Bool) (ch : BlackChart D c) (hVal : ColoringValid D c) :
    ∃ (c' : HalfEdge → Bool) (ch' : BlackChart D' c'),
      ColoringValid D' c' ∧ chartGLSig S D' c' ch' = chartGLSig S D c ch := by
  subst hMap
  have hStepPerm : ∀ h, faceStep D.xs h = faceStep xs' h := fun h =>
    cwNextInList_perm_of_disjoint hPerm hUniq (h.1, !h.2)
  have hgf := inv_on_allHalfEdges f g xs' hInv
  have hgfIn := inv_on_inArcs f g xs' hInv
  let c' : HalfEdge → Bool := fun h => c (mapHE g h)
  let fId' : HalfEdge → Nat := fun h => ch.fId (mapHE g h)
  have hfgOfMem : ∀ h ∈ allHalfEdges (xs'.map (Crossing.mapLabels f)),
      mapHE g h ∈ allHalfEdges D.xs ∧ f (g h.1) = h.1 := by
    intro h hm
    rcases (mem_allHalfEdges_mapLabels_iff f xs' h).mp hm with ⟨h0, hm0, rfl⟩
    have hga : mapHE g (mapHE f h0) = h0 := by
      rcases h0 with ⟨e, fl⟩; show (g (f e), fl) = (e, fl); rw [hgf (e, fl) hm0]
    refine ⟨?_, ?_⟩
    · rw [hga]; exact (mem_allHalfEdges_perm hPerm h0).mpr hm0
    · show f (g (f h0.1)) = f h0.1; rw [hgf h0 hm0]
  have hVal' : ColoringValid (mapDiagramLabels f ⟨xs'⟩) c' := by
    refine ⟨?_, ?_⟩
    · intro h hm h' hs
      have ⟨hmg, hfg⟩ := hfgOfMem h hm
      change faceStep (xs'.map (Crossing.mapLabels f)) h = some h' at hs
      rw [faceStep_mapLabels f g xs' hInv h hfg] at hs
      cases hfs : faceStep xs' (mapHE g h) with
      | none => rw [hfs] at hs; cases hs
      | some nxt =>
        rw [hfs] at hs; cases hs
        have hnxtMem : nxt ∈ allHalfEdges xs' := faceStep_mem_allHalfEdges xs' (mapHE g h) nxt hfs
        have hgn : mapHE g (mapHE f nxt) = nxt := by
          rcases nxt with ⟨e, fl⟩; show (g (f e), fl) = (e, fl); rw [hgf (e, fl) hnxtMem]
        show c (mapHE g (mapHE f nxt)) = c (mapHE g h)
        rw [hgn]
        rw [← hStepPerm] at hfs
        exact hVal.1 (mapHE g h) hmg nxt hfs
    · intro e hm
      rcases (mem_inArcs_mapLabels_iff f xs' e).mp hm with ⟨e0, hm0, rfl⟩
      show c (g (f e0), true) = !(c (g (f e0), false))
      rw [hgfIn e0 hm0]
      exact hVal.2 e0 ((mem_inArcs_perm hPerm e0).mpr hm0)
  let ch' : BlackChart (mapDiagramLabels f ⟨xs'⟩) c' := {
    m := ch.m
    fId := fId'
    lt := fun h hm hc => ch.lt (mapHE g h) (hfgOfMem h hm).1 hc
    step_eq := fun h hm h' hs hc => by
      have ⟨hmg, hfg⟩ := hfgOfMem h hm
      change faceStep (xs'.map (Crossing.mapLabels f)) h = some h' at hs
      rw [faceStep_mapLabels f g xs' hInv h hfg] at hs
      cases hfs : faceStep xs' (mapHE g h) with
      | none => rw [hfs] at hs; cases hs
      | some nxt =>
        rw [hfs] at hs; cases hs
        have hnxtMem : nxt ∈ allHalfEdges xs' := faceStep_mem_allHalfEdges xs' (mapHE g h) nxt hfs
        have hgn : mapHE g (mapHE f nxt) = nxt := by
          rcases nxt with ⟨e, fl⟩; show (g (f e), fl) = (e, fl); rw [hgf (e, fl) hnxtMem]
        show ch.fId (mapHE g (mapHE f nxt)) = ch.fId (mapHE g h)
        rw [hgn]
        rw [← hStepPerm] at hfs
        exact ch.step_eq (mapHE g h) hmg nxt hfs hc
    distinct_faces := fun h₁ hm₁ h₂ hm₂ hc₁ hc₂ hfid => by
      have ⟨hmg1, hfg1⟩ := hfgOfMem h₁ hm₁
      have ⟨hmg2, hfg2⟩ := hfgOfMem h₂ hm₂
      have hrD := ch.distinct_faces (mapHE g h₁) hmg1 (mapHE g h₂) hmg2 hc₁ hc₂ hfid
      have hrXs' := faceReach_perm hStepPerm hrD
      have hfm1 : mapHE f (mapHE g h₁) = h₁ := by
        rcases h₁ with ⟨e, fl⟩; show (f (g e), fl) = (e, fl); rw [hfg1]
      have hfm2 : mapHE f (mapHE g h₂) = h₂ := by
        rcases h₂ with ⟨e, fl⟩; show (f (g e), fl) = (e, fl); rw [hfg2]
      have hrMap := faceReach_mapLabels f g xs' hInv hgf
        (fun a b hs _ => faceStep_mem_allHalfEdges xs' a b hs)
        ((mem_allHalfEdges_perm hPerm _).mp hmg1) hrXs'
      rw [hfm1, hfm2] at hrMap
      exact hrMap
  }
  refine ⟨c', ch', hVal', ?_⟩
  unfold chartGLSig
  have hMatEq : ∀ i, i < ch.m → ∀ j, j < ch.m →
      chartGoeritz (mapDiagramLabels f ⟨xs'⟩) c' ch' i j = chartGoeritz D c ch i j := by
    intro i _ j _
    show chartGoeritzList c' fId' (xs'.map (Crossing.mapLabels f)) i j =
      chartGoeritzList c ch.fId D.xs i j
    rw [chartGoeritzList_mapLabels f g c ch.fId xs' hInv i j,
      chartGoeritzList_perm c ch.fId hPerm i j]
  have hMuEq : muTotal (mapDiagramLabels f ⟨xs'⟩) c' = muTotal D c := by
    show muTotal ⟨xs'.map (Crossing.mapLabels f)⟩ c' = muTotal D c
    rw [muTotal_mapLabels f g c xs' hInv, muTotal_perm c hPerm]
  rw [S.congr_mat ch.m _ _ (chartGoeritz_sym _ c' ch') hMatEq, hMuEq]

/-- **THEOREM (Complete Backward `iso` Transport):**
    Under ANY crossing permutation `ListPerm D.xs xs'` + bijective label map `(f, g)`,
    `c' ↦ c' ∘ f` and `ch' ↦ ch' ∘ f` pull back `ColoringValid`, `BlackChart`, AND `chartGLSig` identically! -/
theorem iso_backward_glSig_transport (S : SigLaws) {D D' : Diagram} (f g : Nat → Nat)
    (xs' : List Crossing)
    (hPerm : ListPerm D.xs xs')
    (hMap : D' = mapDiagramLabels f ⟨xs'⟩)
    (hInv : ∀ x ∈ xs', g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d)
    (hUniq : HalfEdgesUnique D.xs)
    (c' : HalfEdge → Bool) (ch' : BlackChart D' c') (hVal' : ColoringValid D' c') :
    ∃ (c : HalfEdge → Bool) (ch : BlackChart D c),
      ColoringValid D c ∧ chartGLSig S D c ch = chartGLSig S D' c' ch' := by
  subst hMap
  have hStepPerm : ∀ h, faceStep D.xs h = faceStep xs' h := fun h =>
    cwNextInList_perm_of_disjoint hPerm hUniq (h.1, !h.2)
  have hgf := inv_on_allHalfEdges f g xs' hInv
  let c : HalfEdge → Bool := fun h => c' (mapHE f h)
  let fId : HalfEdge → Nat := fun h => ch'.fId (mapHE f h)
  have hStepBack : ∀ h ∈ allHalfEdges xs', ∀ h',
      faceStep xs' h = some h' → faceStep (xs'.map (Crossing.mapLabels f)) (mapHE f h) = some (mapHE f h') := by
    intro h hm h' hs
    have hfg : f (g (mapHE f h).1) = (mapHE f h).1 := by
      show f (g (f h.1)) = f h.1; rw [hgf h hm]
    rw [faceStep_mapLabels f g xs' hInv (mapHE f h) hfg]
    have hgh : mapHE g (mapHE f h) = h := by
      rcases h with ⟨e, fl⟩; show (g (f e), fl) = (e, fl); rw [hgf (e, fl) hm]
    rw [hgh, hs]; rfl
  have hVal : ColoringValid D c := by
    refine ⟨?_, ?_⟩
    · intro h hm h' hs
      rw [hStepPerm] at hs
      have hm' : h ∈ allHalfEdges xs' := (mem_allHalfEdges_perm hPerm h).mp hm
      have hfm : mapHE f h ∈ allHalfEdges (xs'.map (Crossing.mapLabels f)) :=
        (mem_allHalfEdges_mapLabels_iff f xs' (mapHE f h)).mpr ⟨h, hm', rfl⟩
      exact hVal'.1 (mapHE f h) hfm (mapHE f h') (hStepBack h hm' h' hs)
    · intro e hm
      have hm' : e ∈ inArcs xs' := (mem_inArcs_perm hPerm e).mp hm
      have hfm : f e ∈ inArcs (xs'.map (Crossing.mapLabels f)) :=
        (mem_inArcs_mapLabels_iff f xs' (f e)).mpr ⟨e, hm', rfl⟩
      exact hVal'.2 (f e) hfm
  have hReachBack : ∀ {a b : HalfEdge},
      a ∈ allHalfEdges (xs'.map (Crossing.mapLabels f)) →
      FaceReach (xs'.map (Crossing.mapLabels f)) a b →
      FaceReach xs' (mapHE g a) (mapHE g b) := by
    intro a b hma hr
    induction hr with
    | refl x => exact .refl (mapHE g x)
    | @step x y z hs _ ih =>
      rcases (mem_allHalfEdges_mapLabels_iff f xs' x).mp hma with ⟨x0, hmx0, rfl⟩
      have hfg : f (g (mapHE f x0).1) = (mapHE f x0).1 := by
        show f (g (f x0.1)) = f x0.1; rw [hgf x0 hmx0]
      rw [faceStep_mapLabels f g xs' hInv (mapHE f x0) hfg] at hs
      cases hfs : faceStep xs' (mapHE g (mapHE f x0)) with
      | none => rw [hfs] at hs; cases hs
      | some nxt =>
        rw [hfs] at hs; cases hs
        have hnxtMem : nxt ∈ allHalfEdges xs' := faceStep_mem_allHalfEdges xs' _ nxt hfs
        have hgn : mapHE g (mapHE f nxt) = nxt := by
          rcases nxt with ⟨e, fl⟩; show (g (f e), fl) = (e, fl); rw [hgf (e, fl) hnxtMem]
        have hmy : mapHE f nxt ∈ allHalfEdges (xs'.map (Crossing.mapLabels f)) :=
          (mem_allHalfEdges_mapLabels_iff f xs' (mapHE f nxt)).mpr ⟨nxt, hnxtMem, rfl⟩
        have ih' := ih hmy
        rw [hgn] at ih'
        exact .step hfs ih'
  let ch : BlackChart D c := {
    m := ch'.m
    fId := fId
    lt := fun h hm hc => by
      have hm' : h ∈ allHalfEdges xs' := (mem_allHalfEdges_perm hPerm h).mp hm
      have hfm : mapHE f h ∈ allHalfEdges (xs'.map (Crossing.mapLabels f)) :=
        (mem_allHalfEdges_mapLabels_iff f xs' (mapHE f h)).mpr ⟨h, hm', rfl⟩
      exact ch'.lt (mapHE f h) hfm hc
    step_eq := fun h hm h' hs hc => by
      rw [hStepPerm] at hs
      have hm' : h ∈ allHalfEdges xs' := (mem_allHalfEdges_perm hPerm h).mp hm
      have hfm : mapHE f h ∈ allHalfEdges (xs'.map (Crossing.mapLabels f)) :=
        (mem_allHalfEdges_mapLabels_iff f xs' (mapHE f h)).mpr ⟨h, hm', rfl⟩
      exact ch'.step_eq (mapHE f h) hfm (mapHE f h') (hStepBack h hm' h' hs) hc
    distinct_faces := fun h₁ hm₁ h₂ hm₂ hc₁ hc₂ hfid => by
      have hm₁' : h₁ ∈ allHalfEdges xs' := (mem_allHalfEdges_perm hPerm h₁).mp hm₁
      have hm₂' : h₂ ∈ allHalfEdges xs' := (mem_allHalfEdges_perm hPerm h₂).mp hm₂
      have hfm₁ : mapHE f h₁ ∈ allHalfEdges (xs'.map (Crossing.mapLabels f)) :=
        (mem_allHalfEdges_mapLabels_iff f xs' (mapHE f h₁)).mpr ⟨h₁, hm₁', rfl⟩
      have hfm₂ : mapHE f h₂ ∈ allHalfEdges (xs'.map (Crossing.mapLabels f)) :=
        (mem_allHalfEdges_mapLabels_iff f xs' (mapHE f h₂)).mpr ⟨h₂, hm₂', rfl⟩
      have hrMap := ch'.distinct_faces (mapHE f h₁) hfm₁ (mapHE f h₂) hfm₂ hc₁ hc₂ hfid
      have hrXs' := hReachBack hfm₁ hrMap
      have hg1 : mapHE g (mapHE f h₁) = h₁ := by
        rcases h₁ with ⟨e, fl⟩; show (g (f e), fl) = (e, fl); rw [hgf (e, fl) hm₁']
      have hg2 : mapHE g (mapHE f h₂) = h₂ := by
        rcases h₂ with ⟨e, fl⟩; show (g (f e), fl) = (e, fl); rw [hgf (e, fl) hm₂']
      rw [hg1, hg2] at hrXs'
      exact faceReach_perm (fun h => (hStepPerm h).symm) hrXs'
  }
  refine ⟨c, ch, hVal, ?_⟩
  unfold chartGLSig
  have hMatEq : ∀ i, i < ch'.m → ∀ j, j < ch'.m →
      chartGoeritz D c ch i j = chartGoeritz (mapDiagramLabels f ⟨xs'⟩) c' ch' i j := by
    intro i _ j _
    show chartGoeritzList c fId D.xs i j = chartGoeritzList c' ch'.fId (xs'.map (Crossing.mapLabels f)) i j
    rw [chartGoeritzList_perm c fId hPerm i j, chartGoeritzList_mapLabels_back f c' ch'.fId xs' i j]
  have hMuEq : muTotal D c = muTotal (mapDiagramLabels f ⟨xs'⟩) c' := by
    show muTotal D c = muTotal ⟨xs'.map (Crossing.mapLabels f)⟩ c'
    rw [muTotal_perm c hPerm, muTotal_mapLabels_back f c' xs']
  rw [S.congr_mat ch'.m _ _ (chartGoeritz_sym D c ch) hMatEq, hMuEq]

/-! ### 4.4 Validity Extraction & Full `r1_cons` Transport (All 4 `IsR1Curl` Cases, Both Directions!) -/

theorem contains_eq_true_iff_nat : ∀ (l : List Nat) (e : Nat), l.contains e = true ↔ e ∈ l
  | [], _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | a :: rest, e => by
    simp only [List.contains, List.elem, List.mem_cons]
    cases ha : (e == a)
    · constructor
      · intro hr; exact Or.inr ((contains_eq_true_iff_nat rest e).mp hr)
      · rintro (rfl | hr)
        · rw [nat_beq_refl_pure] at ha; cases ha
        · exact (contains_eq_true_iff_nat rest e).mpr hr
    · have heq : e = a := nat_eq_of_beq_pure e a ha
      subst heq
      exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩

theorem nodupNat_cons_iff (a : Nat) (rest : List Nat) :
    nodupNat (a :: rest) = true ↔ a ∉ rest ∧ nodupNat rest = true := by
  simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(fun hm => by rw [(contains_eq_true_iff_nat rest a).mpr hm] at h1; cases h1), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    cases hc : rest.contains a
    · rfl
    · exact absurd ((contains_eq_true_iff_nat rest a).mp hc) h1

theorem nodupNat_mem_ne {a b : Nat} {rest : List Nat}
    (h : nodupNat (a :: rest) = true) (hb : b ∈ rest) : a ≠ b := by
  intro heq; subst heq; exact (nodupNat_cons_iff a rest).mp h |>.1 hb

theorem valid_nodup_in_out {x : Crossing} {rest : List Crossing}
    (hV : (⟨x :: rest⟩ : Diagram).Valid) :
    nodupNat (inArcs (x :: rest)) = true ∧
    nodupNat (outArcs (x :: rest)) = true ∧
    (∀ e ∈ inArcs (x :: rest), e ∈ outArcs (x :: rest)) := by
  unfold Diagram.Valid Diagram.isValid at hV
  simp only [Bool.and_eq_true, List.all_eq_true] at hV
  exact ⟨hV.1.1.1.1, hV.1.1.1.2, fun e he => (contains_eq_true_iff_nat _ e).mp (hV.1.1.2 e he)⟩

theorem mem_allHalfEdges_false_iff : ∀ (xs : List Crossing) (e : Nat),
    (e, false) ∈ allHalfEdges xs ↔ e ∈ inArcs xs
  | [], _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | x :: rest, e => by
    have ih := mem_allHalfEdges_false_iff rest e
    simp only [allHalfEdges, inArcs, List.foldr_cons, List.mem_cons]
    rcases x with ⟨a, b, c, d, pos⟩
    cases pos <;> simp only [ccwHalfEdges, Crossing.inUnder, Crossing.inOver, Bool.false_eq_true,
      ite_false, ite_true, Prod.mk.injEq, and_true, and_false, false_or]
    · constructor
      · rintro (rfl | rfl | hr)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ih.mp hr))
      · rintro (rfl | rfl | hr)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ih.mpr hr))
    · constructor
      · rintro (rfl | rfl | hr)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ih.mp hr))
      · rintro (rfl | rfl | hr)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ih.mpr hr))

theorem mem_allHalfEdges_true_iff : ∀ (xs : List Crossing) (e : Nat),
    (e, true) ∈ allHalfEdges xs ↔ e ∈ outArcs xs
  | [], _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | x :: rest, e => by
    have ih := mem_allHalfEdges_true_iff rest e
    simp only [allHalfEdges, outArcs, List.foldr_cons, List.mem_cons]
    rcases x with ⟨a, b, c, d, pos⟩
    cases pos <;> simp only [ccwHalfEdges, Crossing.outUnder, Crossing.outOver, Bool.false_eq_true,
      Bool.true_eq_false, ite_false, ite_true, Prod.mk.injEq, and_true, and_false, false_or]
    · constructor
      · rintro (rfl | rfl | hr)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ih.mp hr))
      · rintro (rfl | rfl | hr)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ih.mpr hr))
    · constructor
      · rintro (rfl | rfl | hr)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (ih.mp hr))
      · rintro (rfl | rfl | hr)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (ih.mpr hr))

theorem cwNextAtCrossing_some_iff_mem (x : Crossing) (h : HalfEdge) :
    cwNextAtCrossing x h ≠ none ↔ h ∈ allHalfEdges [x] := by
  rcases x with ⟨a, b, c, d, pos⟩
  cases pos
  · rw [cwNextAtCrossing_pos_false, allHalfEdges_singleton_false]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    dby_cases h1 : (h == (a, false)) = true
    · rw [ite_eq_left h1]; exact ⟨fun _ => Or.inl (he_eq_of_beq h1), fun _ => by intro hc; cases hc⟩
    · rw [ite_eq_right h1]
      dby_cases h2 : (h == (b, false)) = true
      · rw [ite_eq_left h2]; exact ⟨fun _ => Or.inr (Or.inl (he_eq_of_beq h2)), fun _ => by intro hc; cases hc⟩
      · rw [ite_eq_right h2]
        dby_cases h3 : (h == (c, true)) = true
        · rw [ite_eq_left h3]; exact ⟨fun _ => Or.inr (Or.inr (Or.inl (he_eq_of_beq h3))), fun _ => by intro hc; cases hc⟩
        · rw [ite_eq_right h3]
          dby_cases h4 : (h == (d, true)) = true
          · rw [ite_eq_left h4]; exact ⟨fun _ => Or.inr (Or.inr (Or.inr (he_eq_of_beq h4))), fun _ => by intro hc; cases hc⟩
          · rw [ite_eq_right h4]
            constructor
            · intro hc; exact absurd rfl hc
            · rintro (rfl | rfl | rfl | rfl)
              · exact absurd (he_beq_refl _) h1
              · exact absurd (he_beq_refl _) h2
              · exact absurd (he_beq_refl _) h3
              · exact absurd (he_beq_refl _) h4
  · rw [cwNextAtCrossing_pos_true, allHalfEdges_singleton_true]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    dby_cases h1 : (h == (a, false)) = true
    · rw [ite_eq_left h1]; exact ⟨fun _ => Or.inl (he_eq_of_beq h1), fun _ => by intro hc; cases hc⟩
    · rw [ite_eq_right h1]
      dby_cases h2 : (h == (b, true)) = true
      · rw [ite_eq_left h2]; exact ⟨fun _ => Or.inr (Or.inl (he_eq_of_beq h2)), fun _ => by intro hc; cases hc⟩
      · rw [ite_eq_right h2]
        dby_cases h3 : (h == (c, true)) = true
        · rw [ite_eq_left h3]; exact ⟨fun _ => Or.inr (Or.inr (Or.inl (he_eq_of_beq h3))), fun _ => by intro hc; cases hc⟩
        · rw [ite_eq_right h3]
          dby_cases h4 : (h == (d, false)) = true
          · rw [ite_eq_left h4]; exact ⟨fun _ => Or.inr (Or.inr (Or.inr (he_eq_of_beq h4))), fun _ => by intro hc; cases hc⟩
          · rw [ite_eq_right h4]
            constructor
            · intro hc; exact absurd rfl hc
            · rintro (rfl | rfl | rfl | rfl)
              · exact absurd (he_beq_refl _) h1
              · exact absurd (he_beq_refl _) h2
              · exact absurd (he_beq_refl _) h3
              · exact absurd (he_beq_refl _) h4

theorem nodupNat_perm : ∀ {l₁ l₂ : List Nat}, ListPerm l₁ l₂ → (nodupNat l₁ = true ↔ nodupNat l₂ = true)
  | _, _, .nil => Iff.rfl
  | _, _, @ListPerm.cons _ a r₁ r₂ hp => by
    rw [nodupNat_cons_iff, nodupNat_cons_iff, nodupNat_perm hp]
    have hmem : ∀ x, x ∈ r₁ ↔ x ∈ r₂ := by
      have aux : ∀ {u v : List Nat}, ListPerm u v → ∀ x, x ∈ u ↔ x ∈ v := by
        intro u v h
        induction h with
        | nil => intro _; exact Iff.rfl
        | cons b _ ih => intro x; simp only [List.mem_cons]; exact ⟨fun | Or.inl h => Or.inl h | Or.inr h => Or.inr ((ih x).mp h), fun | Or.inl h => Or.inl h | Or.inr h => Or.inr ((ih x).mpr h)⟩
        | swap b c l => intro x; simp only [List.mem_cons]; exact ⟨fun | Or.inl h => Or.inr (Or.inl h) | Or.inr (Or.inl h) => Or.inl h | Or.inr (Or.inr h) => Or.inr (Or.inr h), fun | Or.inl h => Or.inr (Or.inl h) | Or.inr (Or.inl h) => Or.inl h | Or.inr (Or.inr h) => Or.inr (Or.inr h)⟩
        | trans _ _ ih1 ih2 => intro x; exact (ih1 x).trans (ih2 x)
      exact aux hp
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun hm => h1 ((hmem a).mpr hm), h2⟩,
           fun ⟨h1, h2⟩ => ⟨fun hm => h1 ((hmem a).mp hm), h2⟩⟩
  | _, _, .swap a b l => by
    rw [nodupNat_cons_iff, nodupNat_cons_iff, nodupNat_cons_iff, nodupNat_cons_iff]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun h => ?_, fun h => h1 (Or.inr h), h3⟩
      rcases h with rfl | hl
      · exact h1 (Or.inl rfl)
      · exact h2 hl
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun h => ?_, fun h => h1 (Or.inr h), h3⟩
      rcases h with rfl | hl
      · exact h1 (Or.inl rfl)
      · exact h2 hl
  | _, _, .trans h1 h2 => (nodupNat_perm h1).trans (nodupNat_perm h2)

theorem inArcs_perm : ∀ {xs ys : List Crossing}, ListPerm xs ys → ListPerm (inArcs xs) (inArcs ys)
  | _, _, .nil => .nil
  | _, _, .cons x hp =>
    .cons x.inUnder (.cons x.inOver (inArcs_perm hp))
  | _, _, .swap x y l => by
    show ListPerm (y.inUnder :: y.inOver :: x.inUnder :: x.inOver :: inArcs l)
                  (x.inUnder :: x.inOver :: y.inUnder :: y.inOver :: inArcs l)
    exact .trans (.cons y.inUnder (.swap x.inUnder y.inOver _))
      (.trans (.swap x.inUnder y.inUnder _)
        (.cons x.inUnder (.trans (.cons y.inUnder (.swap x.inOver y.inOver _))
          (.swap x.inOver y.inUnder _))))
  | _, _, .trans h1 h2 => .trans (inArcs_perm h1) (inArcs_perm h2)

theorem outArcs_perm : ∀ {xs ys : List Crossing}, ListPerm xs ys → ListPerm (outArcs xs) (outArcs ys)
  | _, _, .nil => .nil
  | _, _, .cons x hp =>
    .cons x.outUnder (.cons x.outOver (outArcs_perm hp))
  | _, _, .swap x y l => by
    show ListPerm (y.outUnder :: y.outOver :: x.outUnder :: x.outOver :: outArcs l)
                  (x.outUnder :: x.outOver :: y.outUnder :: y.outOver :: outArcs l)
    exact .trans (.cons y.outUnder (.swap x.outUnder y.outOver _))
      (.trans (.swap x.outUnder y.outUnder _)
        (.cons x.outUnder (.trans (.cons y.outUnder (.swap x.outOver y.outOver _))
          (.swap x.outOver y.outUnder _))))
  | _, _, .trans h1 h2 => .trans (outArcs_perm h1) (outArcs_perm h2)

/-- **THEOREM (`Diagram.Valid` ⇒ `HalfEdgesUnique`):** Every valid diagram has disjoint crossing half-edges! -/
theorem valid_halfEdgesUnique (D : Diagram) (hV : D.Valid) : HalfEdgesUnique D.xs := by
  rcases D with ⟨xs⟩
  cases xs with
  | nil =>
    intro x y l₁ h hp
    have hm : x.a ∈ inArcs [] := by
      have hp' := inArcs_perm hp
      have hmem : ∀ {u v : List Nat}, ListPerm u v → ∀ a, a ∈ v → a ∈ u := by
        intro u v h
        induction h with
        | nil => intro _ ha; exact ha
        | cons b _ ih => intro a ha; rcases List.mem_cons.mp ha with rfl | hr; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (ih a hr)
        | swap b c l => intro a ha; rcases List.mem_cons.mp ha with rfl | hr; exact List.mem_cons_of_mem _ (List.mem_cons_self ..); rcases List.mem_cons.mp hr with rfl | hr2; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr2)
        | trans _ _ ih1 ih2 => intro a ha; exact ih1 a (ih2 a ha)
      exact hmem hp' x.a (List.mem_cons_self ..)
    cases hm
  | cons x0 rest0 =>
    have ⟨hni, hno, _⟩ := valid_nodup_in_out hV
    intro x y l₁ h hp hne
    have hmX : h ∈ allHalfEdges [x] := (cwNextAtCrossing_some_iff_mem x h).mp hne
    cases hcw : cwNextAtCrossing y h with
    | none => rfl
    | some nxt =>
      have hmY : h ∈ allHalfEdges [y] := (cwNextAtCrossing_some_iff_mem y h).mp (by rw [hcw]; intro hc; cases hc)
      rcases h with ⟨e, fl⟩
      cases fl
      · have hni' : nodupNat (inArcs (x :: y :: l₁)) = true := (nodupNat_perm (inArcs_perm hp)).mp hni
        have heX : e ∈ inArcs [x] := (mem_allHalfEdges_false_iff [x] e).mp hmX
        have heY : e ∈ inArcs [y] := (mem_allHalfEdges_false_iff [y] e).mp hmY
        simp only [inArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at heX heY hni'
        have ⟨h1, h2⟩ := (nodupNat_cons_iff _ _).mp hni'
        have ⟨h3, _⟩ := (nodupNat_cons_iff _ _).mp h2
        rcases heX with hx | hx <;> rcases heY with hy | hy
        · rw [hx] at hy; exact absurd (hy ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)) h1
        · rw [hx] at hy; exact absurd (hy ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) h1
        · rw [hx] at hy; exact absurd (hy ▸ List.mem_cons_self ..) h3
        · rw [hx] at hy; exact absurd (hy ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)) h3
      · have hno' : nodupNat (outArcs (x :: y :: l₁)) = true := (nodupNat_perm (outArcs_perm hp)).mp hno
        have heX : e ∈ outArcs [x] := (mem_allHalfEdges_true_iff [x] e).mp hmX
        have heY : e ∈ outArcs [y] := (mem_allHalfEdges_true_iff [y] e).mp hmY
        simp only [outArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at heX heY hno'
        have ⟨h1, h2⟩ := (nodupNat_cons_iff _ _).mp hno'
        have ⟨h3, _⟩ := (nodupNat_cons_iff _ _).mp h2
        rcases heX with hx | hx <;> rcases heY with hy | hy
        · rw [hx] at hy; exact absurd (hy ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)) h1
        · rw [hx] at hy; exact absurd (hy ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) h1
        · rw [hx] at hy; exact absurd (hy ▸ List.mem_cons_self ..) h3
        · rw [hx] at hy; exact absurd (hy ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)) h3

/-- **THEOREM (`Diagram.Valid` ⇒ `CrossingDistinctIO`):** Every crossing in a valid diagram has distinct in/out ports! -/
theorem valid_crossingDistinctIO (D : Diagram) (hV : D.Valid) :
    ∀ x ∈ D.xs, CrossingDistinctIO x := by
  rcases D with ⟨xs⟩
  cases xs with
  | nil => intro x hx; cases hx
  | cons x0 rest0 =>
    have ⟨hni, hno, _⟩ := valid_nodup_in_out hV
    have aux : ∀ (l : List Crossing), nodupNat (inArcs l) = true → nodupNat (outArcs l) = true →
        ∀ x ∈ l, CrossingDistinctIO x := by
      intro l
      induction l with
      | nil => intro _ _ _ hx; cases hx
      | cons y r ih =>
        intro hi ho x hx
        simp only [inArcs, outArcs, List.foldr_cons] at hi ho
        have ⟨hi1, hi2⟩ := (nodupNat_cons_iff _ _).mp hi
        have ⟨_, hi3⟩ := (nodupNat_cons_iff _ _).mp hi2
        have ⟨ho1, ho2⟩ := (nodupNat_cons_iff _ _).mp ho
        have ⟨_, ho3⟩ := (nodupNat_cons_iff _ _).mp ho2
        rcases List.mem_cons.mp hx with heq | hr
        · subst heq
          rcases x with ⟨a, b, c, d, pos⟩
          cases pos <;> simp only [CrossingDistinctIO, Crossing.inUnder, Crossing.inOver,
            Crossing.outUnder, Crossing.outOver] at hi1 ho1 ⊢
          · exact ⟨fun h => hi1 (by rw [h]; exact List.mem_cons_self ..),
                   fun h => ho1 (by rw [h]; exact List.mem_cons_self ..)⟩
          · exact ⟨fun h => hi1 (by rw [h]; exact List.mem_cons_self ..),
                   fun h => ho1 (by rw [h]; exact List.mem_cons_self ..)⟩
        · exact ih hi3 ho3 x hr
    exact aux (x0 :: rest0) hni hno

theorem coloringValid_faceReach {D : Diagram} {c : HalfEdge → Bool} (hVal : ColoringValid D c) :
    ∀ {h₁ h₂ : HalfEdge}, h₁ ∈ allHalfEdges D.xs → FaceReach D.xs h₁ h₂ → c h₂ = c h₁ := by
  intro h₁ h₂ hm hr
  induction hr with
  | refl _ => rfl
  | @step a b d hs _ ih =>
    have hcb : c b = c a := hVal.1 a hm b hs
    have hmb : b ∈ allHalfEdges D.xs := faceStep_mem_allHalfEdges D.xs a b hs
    exact (ih hmb).trans hcb

theorem blackChart_faceReach {D : Diagram} {c : HalfEdge → Bool}
    (hVal : ColoringValid D c) (ch : BlackChart D c) :
    ∀ {h₁ h₂ : HalfEdge}, h₁ ∈ allHalfEdges D.xs → c h₁ = true → FaceReach D.xs h₁ h₂ →
      ch.fId h₂ = ch.fId h₁ := by
  intro h₁ h₂ hm hc hr
  induction hr with
  | refl _ => rfl
  | @step a b d hs _ ih =>
    have hfb : ch.fId b = ch.fId a := ch.step_eq a hm b hs hc
    have hcb : c b = true := (hVal.1 a hm b hs).trans hc
    have hmb : b ∈ allHalfEdges D.xs := faceStep_mem_allHalfEdges D.xs a b hs
    exact (ih hmb hcb).trans hfb

theorem faceReach_fixed_point {xs : List Crossing} {h₀ : HalfEdge}
    (hFix : faceStep xs h₀ = some h₀) :
    ∀ {h : HalfEdge}, FaceReach xs h₀ h → h = h₀ := by
  intro h hr
  have aux : ∀ {a b : HalfEdge}, FaceReach xs a b → a = h₀ → b = h₀ := by
    intro a b h'
    induction h' with
    | refl _ => exact id
    | @step x y z hs _ ih =>
      intro hx; subst hx
      rw [hFix] at hs; cases hs
      exact ih rfl
  exact aux hr rfl

theorem freshIn_not_mem_allHalfEdges (l : Nat) :
    ∀ (xs : List Crossing), freshIn l xs = true → ∀ (h : HalfEdge), h ∈ allHalfEdges xs → h.1 ≠ l
  | [], _, _, hm => by cases hm
  | x :: rest, hF, h, hm => by
    simp only [freshIn, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hF
    rcases x with ⟨a, b, c, d, pos⟩
    simp only [Crossing.hasLabel, Bool.or_eq_false_iff] at hF
    have hne : a ≠ l ∧ b ≠ l ∧ c ≠ l ∧ d ≠ l :=
      ⟨(fun h => by subst h; rw [nat_beq_refl_pure] at hF; cases hF.1.1.1.1),
       (fun h => by subst h; rw [nat_beq_refl_pure] at hF; cases hF.1.1.1.2),
       (fun h => by subst h; rw [nat_beq_refl_pure] at hF; cases hF.1.1.2),
       (fun h => by subst h; rw [nat_beq_refl_pure] at hF; cases hF.1.2)⟩
    simp only [allHalfEdges, List.foldr_cons, List.mem_cons] at hm
    cases pos <;> simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hm <;>
      rcases hm with rfl | rfl | rfl | rfl | hr
    · exact hne.1
    · exact hne.2.1
    · exact hne.2.2.1
    · exact hne.2.2.2
    · exact freshIn_not_mem_allHalfEdges l rest hF.2 h hr
    · exact hne.1
    · exact hne.2.1
    · exact hne.2.2.1
    · exact hne.2.2.2
    · exact freshIn_not_mem_allHalfEdges l rest hF.2 h hr

def eraseNat (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: rest => if b == a then rest else b :: eraseNat a rest

theorem mem_eraseNat_iff (a : Nat) : ∀ (l : List Nat), nodupNat l = true →
    ∀ x, x ∈ eraseNat a l ↔ x ∈ l ∧ x ≠ a
  | [], _, x => by simp only [eraseNat, List.not_mem_nil, false_and]
  | b :: rest, hnd, x => by
    have ⟨hbn, hndr⟩ := (nodupNat_cons_iff b rest).mp hnd
    unfold eraseNat
    cases hba : (b == a)
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons]
      have hne : b ≠ a := fun h => by subst h; rw [nat_beq_refl_pure] at hba; cases hba
      have ih := mem_eraseNat_iff a rest hndr x
      constructor
      · rintro (rfl | hr)
        · exact ⟨Or.inl rfl, hne⟩
        · have ⟨h1, h2⟩ := ih.mp hr; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨(rfl | hr), hxa⟩
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨hr, hxa⟩)
    · have heq : b = a := nat_eq_of_beq_pure b a hba
      subst heq
      simp only [ite_true, List.mem_cons]
      constructor
      · intro hr
        refine ⟨Or.inr hr, ?_⟩
        intro hxb; subst hxb; exact hbn hr
      · rintro ⟨(rfl | hr), hxa⟩
        · exact absurd rfl hxa
        · exact hr

theorem length_eraseNat_of_mem (a : Nat) : ∀ (l : List Nat), a ∈ l → (eraseNat a l).length + 1 = l.length
  | [], hm => by cases hm
  | b :: rest, hm => by
    unfold eraseNat
    cases hba : (b == a)
    · simp only [Bool.false_eq_true, ite_false, List.length_cons]
      rcases List.mem_cons.mp hm with rfl | hr
      · rw [nat_beq_refl_pure] at hba; cases hba
      · have ih := length_eraseNat_of_mem a rest hr
        exact congrArg Nat.succ ih
    · rfl

theorem nodupNat_eraseNat (a : Nat) : ∀ (l : List Nat), nodupNat l = true → nodupNat (eraseNat a l) = true
  | [], _ => rfl
  | b :: rest, hnd => by
    have ⟨hbn, hndr⟩ := (nodupNat_cons_iff b rest).mp hnd
    unfold eraseNat
    cases hba : (b == a)
    · simp only [Bool.false_eq_true, ite_false]
      apply (nodupNat_cons_iff b (eraseNat a rest)).mpr
      exact ⟨fun hm => hbn ((mem_eraseNat_iff a rest hndr b).mp hm).1, nodupNat_eraseNat a rest hndr⟩
    · simp only [ite_true]; exact hndr

theorem nodupNat_subset_eq_mem : ∀ (l₁ l₂ : List Nat),
    nodupNat l₁ = true → nodupNat l₂ = true → l₁.length = l₂.length →
    (∀ x ∈ l₁, x ∈ l₂) → ∀ x ∈ l₂, x ∈ l₁
  | [], l₂, _, _, hlen, _, x, hx => by
    cases l₂ with
    | nil => cases hx
    | cons _ _ => cases hlen
  | a :: r₁, l₂, hnd1, hnd2, hlen, hsub, x, hx => by
    have ⟨han, hndr1⟩ := (nodupNat_cons_iff a r₁).mp hnd1
    have ha2 : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hlen' : r₁.length = (eraseNat a l₂).length := by
      have he := length_eraseNat_of_mem a l₂ ha2
      exact Nat.add_right_cancel ((List.length_cons (a := a) (as := r₁)).symm.trans (hlen.trans he.symm))
    have hsub' : ∀ y ∈ r₁, y ∈ eraseNat a l₂ := by
      intro y hy
      refine (mem_eraseNat_iff a l₂ hnd2 y).mpr ⟨hsub y (List.mem_cons_of_mem _ hy), ?_⟩
      intro hya; subst hya; exact han hy
    dby_cases hxa : x = a
    · subst hxa; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (nodupNat_subset_eq_mem r₁ (eraseNat a l₂) hndr1
        (nodupNat_eraseNat a l₂ hnd2) hlen' hsub' x ((mem_eraseNat_iff a l₂ hnd2 x).mpr ⟨hx, hxa⟩))

theorem length_inArcs : ∀ (xs : List Crossing), (inArcs xs).length = 2 * xs.length
  | [] => rfl
  | _ :: rest => by
    have ih := length_inArcs rest
    simp only [inArcs, List.foldr_cons, List.length_cons] at ih ⊢; omega

theorem length_outArcs : ∀ (xs : List Crossing), (outArcs xs).length = 2 * xs.length
  | [] => rfl
  | _ :: rest => by
    have ih := length_outArcs rest
    simp only [outArcs, List.foldr_cons, List.length_cons] at ih ⊢; omega

/-- In any valid diagram `D`, incoming and outgoing arc sets coincide! -/
theorem valid_in_iff_out (D : Diagram) (hV : D.Valid) (e : Nat) :
    e ∈ inArcs D.xs ↔ e ∈ outArcs D.xs := by
  rcases D with ⟨xs⟩
  cases xs with
  | nil => exact Iff.rfl
  | cons x0 rest0 =>
    have ⟨hni, hno, hsub⟩ := valid_nodup_in_out hV
    have hlen : (inArcs (x0 :: rest0)).length = (outArcs (x0 :: rest0)).length := by
      rw [length_inArcs, length_outArcs]
    exact ⟨hsub e, nodupNat_subset_eq_mem _ _ hni hno hlen hsub e⟩

theorem valid_opp_mem_allHalfEdges (D : Diagram) (hV : D.Valid) (h : HalfEdge)
    (hm : h ∈ allHalfEdges D.xs) : (h.1, !h.2) ∈ allHalfEdges D.xs := by
  rcases h with ⟨e, fl⟩
  cases fl
  · exact (mem_allHalfEdges_true_iff D.xs e).mpr ((valid_in_iff_out D hV e).mp ((mem_allHalfEdges_false_iff D.xs e).mp hm))
  · exact (mem_allHalfEdges_false_iff D.xs e).mpr ((valid_in_iff_out D hV e).mpr ((mem_allHalfEdges_true_iff D.xs e).mp hm))

theorem cwNextInList_of_mem_unique : ∀ (xs : List Crossing) (x : Crossing) (h : HalfEdge),
    HalfEdgesUnique xs → x ∈ xs → cwNextAtCrossing x h ≠ none →
    cwNextInList xs h = cwNextAtCrossing x h
  | [], _, _, _, hm, _ => by cases hm
  | y :: rest, x, h, hU, hm, hne => by
    rcases List.mem_cons.mp hm with rfl | hr
    · unfold cwNextInList
      cases hcw : cwNextAtCrossing x h with
      | none => exact absurd hcw hne
      | some nxt => rfl
    ·
      have pullMem : ∀ (l : List Crossing), x ∈ l → ∃ l', ListPerm l (x :: l') := by
        intro l
        induction l with
        | nil => intro hm'; cases hm'
        | cons z r ih =>
          intro hm'
          rcases List.mem_cons.mp hm' with rfl | hmr
          · exact ⟨r, ListPerm.refl _⟩
          · rcases ih hmr with ⟨r', hp⟩
            exact ⟨z :: r', .trans (.cons z hp) (.swap x z r')⟩
      rcases pullMem rest hr with ⟨rest', hp⟩
      have hp2 : ListPerm (y :: rest) (x :: y :: rest') :=
        .trans (.cons y hp) (.swap x y rest')
      have hyNone : cwNextAtCrossing y h = none := hU x y rest' h hp2 hne
      unfold cwNextInList
      rw [hyNone]
      have hUrest : HalfEdgesUnique rest := by
        intro a b l₁ h' hpr hnea
        have hp3 : ListPerm (y :: rest) (a :: b :: y :: l₁) :=
          .trans (.cons y hpr) (.trans (.swap a y (b :: l₁)) (.cons a (.swap b y l₁)))
        exact hU a b (y :: l₁) h' hp3 hnea
      exact cwNextInList_of_mem_unique rest x h hUrest hr hne

theorem cwNextAtCrossing_ccw_steps (x : Crossing) (hDist : CrossingDistinctIO x) :
    let (h0, h1, h2, h3) := ccwHalfEdges x
    cwNextAtCrossing x h1 = some h0 ∧
    cwNextAtCrossing x h2 = some h1 ∧
    cwNextAtCrossing x h3 = some h2 ∧
    cwNextAtCrossing x h0 = some h3 := by
  rcases x with ⟨a, b, c, d, pos⟩
  have hFT : false ≠ true := by decide
  have hTF : true ≠ false := by decide
  cases pos
  · have hab : a ≠ b := hDist.1
    have hcd : c ≠ d := hDist.2
    have hba : b ≠ a := fun h => hab h.symm
    have hdc : d ≠ c := fun h => hcd h.symm
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cwNextAtCrossing_pos_false, he_beq_false_of_fst hba, he_beq_refl]; rfl
    · rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF, he_beq_refl]; rfl
    · rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF,
        he_beq_false_of_fst hdc, he_beq_refl]; rfl
    · rw [cwNextAtCrossing_pos_false, he_beq_refl]; rfl
  · have had : a ≠ d := hDist.1
    have hcb : c ≠ b := hDist.2
    have hda : d ≠ a := fun h => had h.symm
    simp only [ccwHalfEdges, ite_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_refl]; rfl
    · rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_false_of_fst hcb, he_beq_refl]; rfl
    · rw [cwNextAtCrossing_pos_true, he_beq_false_of_fst hda, he_beq_false_of_snd hFT,
        he_beq_false_of_snd hFT, he_beq_refl]; rfl
    · rw [cwNextAtCrossing_pos_true, he_beq_refl]; rfl

theorem mem_allHalfEdges_of_mem_xs : ∀ {xs : List Crossing} {x : Crossing}, x ∈ xs →
    ∀ h ∈ allHalfEdges [x], h ∈ allHalfEdges xs
  | [], _, hx, _, _ => by cases hx
  | y :: rest, x, hx, h, hmx => by
    simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hmx ⊢
    rcases List.mem_cons.mp hx with rfl | hr
    · rcases hmx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_allHalfEdges_of_mem_xs hr h (by
        simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false]; exact hmx)))))

/-- **THEOREM (Checkerboard Alternation Around Every Crossing in a Valid Diagram):**
    Follows unconditionally from `D.Valid` + `ColoringValid D c`! -/
theorem valid_coloring_corners (D : Diagram) (hV : D.Valid) (c : HalfEdge → Bool)
    (hVal : ColoringValid D c) (x : Crossing) (hx : x ∈ D.xs) :
    let (h0, h1, h2, h3) := ccwHalfEdges x
    c h0 = !(c h1) ∧ c h0 = c h2 ∧ c h1 = c h3 := by
  have hU := valid_halfEdgesUnique D hV
  have hDist := valid_crossingDistinctIO D hV x hx
  have hst := cwNextAtCrossing_ccw_steps x hDist
  dsimp only at hst
  have hm0x : (ccwHalfEdges x).1 ∈ allHalfEdges D.xs :=
    mem_allHalfEdges_of_mem_xs hx _ (by simp [allHalfEdges])
  have hm1x : (ccwHalfEdges x).2.1 ∈ allHalfEdges D.xs :=
    mem_allHalfEdges_of_mem_xs hx _ (by simp [allHalfEdges])
  have hm2x : (ccwHalfEdges x).2.2.1 ∈ allHalfEdges D.xs :=
    mem_allHalfEdges_of_mem_xs hx _ (by simp [allHalfEdges])
  have hm3x : (ccwHalfEdges x).2.2.2 ∈ allHalfEdges D.xs :=
    mem_allHalfEdges_of_mem_xs hx _ (by simp [allHalfEdges])
  have hMemIn : ∀ h : HalfEdge, h ∈ allHalfEdges D.xs → h.1 ∈ inArcs D.xs := by
    intro ⟨e, fl⟩ hm
    cases fl
    · exact (mem_allHalfEdges_false_iff D.xs e).mp hm
    · exact (valid_in_iff_out D hV e).mpr ((mem_allHalfEdges_true_iff D.xs e).mp hm)
  have hfs1 : faceStep D.xs ((ccwHalfEdges x).2.1.1, !(ccwHalfEdges x).2.1.2) = some (ccwHalfEdges x).1 := by
    unfold faceStep; simp only [Bool.not_not]
    rw [cwNextInList_of_mem_unique D.xs x _ hU hx (by rw [hst.1]; intro hc; cases hc), hst.1]
  have hfs2 : faceStep D.xs ((ccwHalfEdges x).2.2.1.1, !(ccwHalfEdges x).2.2.1.2) = some (ccwHalfEdges x).2.1 := by
    unfold faceStep; simp only [Bool.not_not]
    rw [cwNextInList_of_mem_unique D.xs x _ hU hx (by rw [hst.2.1]; intro hc; cases hc), hst.2.1]
  have hfs3 : faceStep D.xs ((ccwHalfEdges x).2.2.2.1, !(ccwHalfEdges x).2.2.2.2) = some (ccwHalfEdges x).2.2.1 := by
    unfold faceStep; simp only [Bool.not_not]
    rw [cwNextInList_of_mem_unique D.xs x _ hU hx (by rw [hst.2.2.1]; intro hc; cases hc), hst.2.2.1]
  exact coloringValid_opposite_corners D c hVal x hfs1 hfs2 hfs3
    (valid_opp_mem_allHalfEdges D hV _ hm1x)
    (valid_opp_mem_allHalfEdges D hV _ hm2x)
    (valid_opp_mem_allHalfEdges D hV _ hm3x)
    (hMemIn _ hm1x) (hMemIn _ hm2x) (hMemIn _ hm3x)

theorem valid_flip_color (D : Diagram) (hV : D.Valid) (c : HalfEdge → Bool)
    (hVal : ColoringValid D c) (x : Crossing) (hx : x ∈ D.xs) :
    c (x.flip.a, false) = !(c (x.a, false)) := by
  have hc := valid_coloring_corners D hV c hVal x hx
  rcases x with ⟨a, b, d1, d2, pos⟩
  cases pos
  · exact bool_flip_symm hc.1
  · show c (d2, false) = !(c (a, false))
    have h1 : c (a, false) = !(c (b, true)) := hc.1
    have h2 : c (b, true) = c (d2, false) := hc.2.2
    rw [h2] at h1
    exact bool_flip_symm h1

theorem valid_faceStep_total (D : Diagram) (hV : D.Valid) (h : HalfEdge)
    (hm : h ∈ allHalfEdges D.xs) : ∃ h', faceStep D.xs h = some h' := by
  have hopp := valid_opp_mem_allHalfEdges D hV h hm
  have aux : ∀ (xs : List Crossing) (u : HalfEdge), u ∈ allHalfEdges xs →
      ∃ v, cwNextInList xs u = some v := by
    intro xs u
    induction xs with
    | nil => intro hm'; cases hm'
    | cons x rest ih =>
      intro hm'
      unfold cwNextInList
      cases hcw : cwNextAtCrossing x u with
      | some nxt => exact ⟨nxt, rfl⟩
      | none =>
        have hnotx : u ∉ allHalfEdges [x] := fun hmx =>
          ((cwNextAtCrossing_some_iff_mem x u).mpr hmx) hcw
        simp only [allHalfEdges, List.foldr_cons, List.mem_cons] at hm'
        rcases hm' with h1 | h2 | h3 | h4 | hr
        · exact absurd (by subst h1; simp [allHalfEdges]) hnotx
        · exact absurd (by subst h2; simp [allHalfEdges]) hnotx
        · exact absurd (by subst h3; simp [allHalfEdges]) hnotx
        · exact absurd (by subst h4; simp [allHalfEdges]) hnotx
        · exact ih hr
  exact aux D.xs (h.1, !h.2) hopp

theorem chartGoeritzList_congr_black (c₁ c₂ : HalfEdge → Bool) (fId₁ fId₂ : HalfEdge → Nat) :
    ∀ (xs : List Crossing),
      (∀ x ∈ xs, let (h0, h1, h2, h3) := ccwHalfEdges x
        c₁ h0 = c₂ h0 ∧
        (c₁ h0 = true → fId₁ h0 = fId₂ h0 ∧ fId₁ h2 = fId₂ h2) ∧
        (c₁ h0 = false → fId₁ h1 = fId₂ h1 ∧ fId₁ h3 = fId₂ h3)) →
      ∀ i j, chartGoeritzList c₁ fId₁ xs i j = chartGoeritzList c₂ fId₂ xs i j
  | [], _, _, _ => rfl
  | x :: rest, hEq, i, j => by
    have hx := hEq x (List.mem_cons_self ..)
    dsimp only at hx
    have hrest := fun y hy => hEq y (List.mem_cons_of_mem x hy)
    simp only [chartGoeritzList]
    have heta : eta x c₁ = eta x c₂ := by
      unfold eta
      have h0 : (ccwHalfEdges x).1 = (x.a, false) := by
        rcases x with ⟨a, b, d1, d2, pos⟩; cases pos <;> rfl
      rw [← h0, hx.1]
    have hpair : chartCrossingPair c₁ fId₁ x = chartCrossingPair c₂ fId₂ x := by
      dsimp only [chartCrossingPair]
      rw [← hx.1]
      cases h0 : c₁ (ccwHalfEdges x).1
      · simp only [Bool.false_eq_true, ite_false]
        have ⟨h1, h3⟩ := hx.2.2 h0; rw [h1, h3]
      · simp only [ite_true]
        have ⟨h0', h2'⟩ := hx.2.1 h0; rw [h0', h2']
    rw [heta, hpair, chartGoeritzList_congr_black c₁ c₂ fId₁ fId₂ rest hrest i j]

theorem muTotal_congr_list (c₁ c₂ : HalfEdge → Bool) :
    ∀ (xs : List Crossing), (∀ x ∈ xs, c₁ (x.a, false) = c₂ (x.a, false)) →
      muTotal ⟨xs⟩ c₁ = muTotal ⟨xs⟩ c₂
  | [], _ => rfl
  | x :: rest, hEq => by
    rw [muTotal_cons, muTotal_cons]
    have hx : muTerm x c₁ = muTerm x c₂ := by
      unfold muTerm; rw [hEq x (List.mem_cons_self ..)]
    rw [hx, muTotal_congr_list c₁ c₂ rest (fun y hy => hEq y (List.mem_cons_of_mem x hy))]

theorem swapIdx_involutive (a b x : Nat) : swapIdx a b (swapIdx a b x) = x := by
  unfold swapIdx
  dby_cases h1 : x = a
  · rw [ite_eq_left h1]
    dby_cases hab : b = a
    · rw [ite_eq_left hab, hab, h1]
    · rw [ite_eq_right hab, ite_eq_left rfl, h1]
  · rw [ite_eq_right h1]
    dby_cases h2 : x = b
    · rw [ite_eq_left h2, ite_eq_left rfl, h2]
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

theorem chartGoeritzList_swapIdx (c : HalfEdge → Bool) (fId : HalfEdge → Nat) (a b : Nat) :
    ∀ (xs : List Crossing) (i j : Nat),
      chartGoeritzList c (fun h => swapIdx a b (fId h)) xs i j =
      chartGoeritzList c fId xs (swapIdx a b i) (swapIdx a b j)
  | [], _, _ => rfl
  | x :: rest, i, j => by
    simp only [chartGoeritzList]
    have hpair : chartCrossingPair c (fun h => swapIdx a b (fId h)) x =
        (swapIdx a b (chartCrossingPair c fId x).1, swapIdx a b (chartCrossingPair c fId x).2) := by
      dsimp only [chartCrossingPair]; cases c (ccwHalfEdges x).1 <;> rfl
    rw [hpair, chartGoeritzList_swapIdx c fId a b rest i j]
    have hEntry : ∀ p q : Nat, ∀ η : Int,
        crossingMatEntry (swapIdx a b p) (swapIdx a b q) η i j =
        crossingMatEntry p q η (swapIdx a b i) (swapIdx a b j) := by
      intro p q η
      rw [crossingMatEntry_as_rank1, crossingMatEntry_as_rank1]
      have hiff : ∀ u v : Nat, (u = swapIdx a b v ↔ swapIdx a b u = v) := fun u v =>
        ⟨(fun h => by rw [h, swapIdx_involutive]), (fun h => by rw [← h, swapIdx_involutive])⟩
      have h1 : (if i = swapIdx a b p then (1 : Int) else 0) = if swapIdx a b i = p then 1 else 0 := by
        dby_cases h : swapIdx a b i = p
        · rw [ite_eq_left h, ite_eq_left ((hiff i p).mpr h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hiff i p).mp h'))]
      have h2 : (if i = swapIdx a b q then (1 : Int) else 0) = if swapIdx a b i = q then 1 else 0 := by
        dby_cases h : swapIdx a b i = q
        · rw [ite_eq_left h, ite_eq_left ((hiff i q).mpr h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hiff i q).mp h'))]
      have h3 : (if j = swapIdx a b p then (1 : Int) else 0) = if swapIdx a b j = p then 1 else 0 := by
        dby_cases h : swapIdx a b j = p
        · rw [ite_eq_left h, ite_eq_left ((hiff j p).mpr h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hiff j p).mp h'))]
      have h4 : (if j = swapIdx a b q then (1 : Int) else 0) = if swapIdx a b j = q then 1 else 0 := by
        dby_cases h : swapIdx a b j = q
        · rw [ite_eq_left h, ite_eq_left ((hiff j q).mpr h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hiff j q).mp h'))]
      rw [h1, h2, h3, h4]
    rw [hEntry]

theorem chartGoeritzList_zero_row_col (c : HalfEdge → Bool) (fId : HalfEdge → Nat) (n : Nat) :
    ∀ (xs : List Crossing),
      (∀ x ∈ xs, (chartCrossingPair c fId x).1 ≠ n ∧ (chartCrossingPair c fId x).2 ≠ n) →
      (∀ j, chartGoeritzList c fId xs n j = 0) ∧ (∀ i, chartGoeritzList c fId xs i n = 0)
  | [], _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | x :: rest, hNe => by
    have hx := hNe x (List.mem_cons_self ..)
    have ih := chartGoeritzList_zero_row_col c fId n rest (fun y hy => hNe y (List.mem_cons_of_mem x hy))
    refine ⟨fun j => ?_, fun i => ?_⟩
    · simp only [chartGoeritzList]
      rw [crossingMatEntry_as_rank1, ih.1 j, ite_eq_right hx.1.symm, ite_eq_right hx.2.symm]; omega
    · simp only [chartGoeritzList]
      rw [crossingMatEntry_as_rank1, ih.2 i, ite_eq_right hx.1.symm, ite_eq_right hx.2.symm]; omega

/-- **Local Structure of All 4 `IsR1Curl` Cases:**
    Extracts the 1-gon loop half-edge `hLoop`, opposite loop half-edge `hOpp`, and its projection target
    `hOppTgt ∈ {(eIn, false), (eIn, true)}`, proving:
    1. Exact 1-gon fixed point `faceStep (x :: rest) hLoop = some hLoop`;
    2. Exact exterior links `(eIn, true) ⇝ (eOut, true)` and `(eOut, false) ⇝ (eIn, false)`;
    3. Exact `x`-step behavior for `projHE`;
    4. Exact White (`mu = 0, b1 = b2`) and Black (`mu = η, leaf edge to hLoop`) cancellation at `x`! -/
theorem r1_curl_local_structure {x : Crossing} {rest : List Crossing} {l eIn eOut : Nat}
    (hV : (⟨x :: rest⟩ : Diagram).Valid)
    (hCurl : IsR1Curl x l eIn eOut) (hNeIO : eIn ≠ eOut) :
    let sf : Nat → Nat := fun e => if e == eOut then eIn else e
    ∃ (hLoop hOpp hOppTgt : HalfEdge),
      hLoop.1 = l ∧ hOpp = (l, !hLoop.2) ∧
      (hOppTgt = (eIn, false) ∨ hOppTgt = (eIn, true)) ∧
      hLoop ∈ allHalfEdges [x] ∧ hOpp ∈ allHalfEdges [x] ∧
      faceStep (x :: rest) hLoop = some hLoop ∧
      FaceReach (x :: rest) (eIn, true) (eOut, true) ∧
      FaceReach (x :: rest) (eOut, false) (eIn, false) ∧
      (∀ (a b : HalfEdge), cwNextAtCrossing x (a.1, !a.2) = some b → a ≠ hLoop →
        b ≠ hLoop ∧
        (let proj : HalfEdge → HalfEdge := fun h => if h == hOpp then hOppTgt else mapHE sf h
         proj a = proj b)) ∧
      (let invHE : HalfEdge → HalfEdge := fun h => if h.1 == eIn && !h.2 then (eOut, false) else h
       FaceReach (x :: rest) (invHE hOppTgt) hOpp ∧
       (hOppTgt = (eIn, false) → FaceReach (x :: rest) hOpp (eIn, false)) ∧
       (hOppTgt = (eIn, true) → FaceReach (x :: rest) hOpp (eOut, true))) ∧
      (∀ (c : HalfEdge → Bool) (ch : BlackChart ⟨x :: rest⟩ c),
        ColoringValid ⟨x :: rest⟩ c →
        (c hLoop = false → muTerm x c = 0 ∧
          (chartCrossingPair c ch.fId x).1 = (chartCrossingPair c ch.fId x).2) ∧
        (c hLoop = true → muTerm x c = eta x c ∧ (eta x c = 1 ∨ eta x c = -1) ∧
          ∃ hE ∈ allHalfEdges [x], hE.1 ≠ l ∧ c hE = true ∧
            ((chartCrossingPair c ch.fId x).1 = ch.fId hLoop ∧ (chartCrossingPair c ch.fId x).2 = ch.fId hE ∨
             (chartCrossingPair c ch.fId x).1 = ch.fId hE ∧ (chartCrossingPair c ch.fId x).2 = ch.fId hLoop))) := by
  intro sf
  have hFT : false ≠ true := by decide
  have hTF : true ≠ false := by decide
  rcases hCurl with ⟨hleI, hleO, hCase⟩
  have heIl : eIn ≠ l := fun h => hleI h.symm
  have heOl : eOut ≠ l := fun h => hleO h.symm
  have hNeOI : eOut ≠ eIn := fun h => hNeIO h.symm
  have hsfIn : sf eIn = eIn := by dsimp only [sf]; rw [nat_beq_false_of_ne hNeIO]; rfl
  have hsfOut : sf eOut = eIn := by dsimp only [sf]; rw [nat_beq_refl_pure]; rfl
  rcases hCase with rfl | rfl | rfl | rfl
  ·
    have hsLoop : faceStep (⟨l, l, eOut, eIn, true⟩ :: rest) (l, false) = some (l, false) := by
      show cwNextInList (⟨l, l, eOut, eIn, true⟩ :: rest) (l, true) = some (l, false)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_refl]; rfl
    have hsOpp : faceStep (⟨l, l, eOut, eIn, true⟩ :: rest) (l, true) = some (eIn, false) := by
      show cwNextInList (⟨l, l, eOut, eIn, true⟩ :: rest) (l, false) = some (eIn, false)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_true, he_beq_refl]; rfl
    have hsIn : faceStep (⟨l, l, eOut, eIn, true⟩ :: rest) (eIn, true) = some (eOut, true) := by
      show cwNextInList (⟨l, l, eOut, eIn, true⟩ :: rest) (eIn, false) = some (eOut, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_true, he_beq_false_of_fst heIl, he_beq_false_of_snd hFT,
        he_beq_false_of_snd hFT, he_beq_refl]; rfl
    have hsOut : faceStep (⟨l, l, eOut, eIn, true⟩ :: rest) (eOut, false) = some (l, true) := by
      show cwNextInList (⟨l, l, eOut, eIn, true⟩ :: rest) (eOut, true) = some (l, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_false_of_fst heOl, he_beq_refl]; rfl
    refine ⟨(l, false), (l, true), (eIn, false), rfl, rfl, Or.inl rfl,
      by simp [allHalfEdges, ccwHalfEdges], by simp [allHalfEdges, ccwHalfEdges],
      hsLoop, .step hsIn (.refl _), .step hsOut (.step hsOpp (.refl _)), ?_, ?_, ?_⟩
    · intro a b hcw hne
      rw [cwNextAtCrossing_pos_true] at hcw
      dby_cases h1 : ((a.1, !a.2) == (l, false)) = true
      · rw [ite_eq_left h1] at hcw; cases hcw
        have ha : a = (l, true) := by
          have := he_eq_of_beq h1; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
        subst ha
        refine ⟨(fun h => by cases h; exact heIl rfl), ?_⟩
        dsimp only
        rw [he_beq_refl, he_beq_false_of_fst heIl]
        show (eIn, false) = (sf eIn, false); rw [hsfIn]
      · rw [ite_eq_right h1] at hcw
        dby_cases h2 : ((a.1, !a.2) == (l, true)) = true
        · have ha : a = (l, false) := by
            have := he_eq_of_beq h2; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
          exact absurd ha hne
        · rw [ite_eq_right h2] at hcw
          dby_cases h3 : ((a.1, !a.2) == (eOut, true)) = true
          · rw [ite_eq_left h3] at hcw; cases hcw
            have ha : a = (eOut, false) := by
              have := he_eq_of_beq h3; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
            subst ha
            refine ⟨(fun h => by cases h), ?_⟩
            dsimp only
            rw [he_beq_false_of_fst heOl, he_beq_refl]
            show (sf eOut, false) = (eIn, false); rw [hsfOut]
          · rw [ite_eq_right h3] at hcw
            dby_cases h4 : ((a.1, !a.2) == (eIn, false)) = true
            · rw [ite_eq_left h4] at hcw; cases hcw
              have ha : a = (eIn, true) := by
                have := he_eq_of_beq h4; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
              subst ha
              refine ⟨(fun h => by cases h), ?_⟩
              dsimp only
              rw [he_beq_false_of_fst heIl, he_beq_false_of_fst heOl]
              show (sf eIn, true) = (sf eOut, true); rw [hsfIn, hsfOut]
            · rw [ite_eq_right h4] at hcw; cases hcw
    · refine ⟨?_, fun _ => .step hsOpp (.refl _), (fun h => by cases h)⟩
      dsimp only; rw [nat_beq_refl_pure]; exact .step hsOut (.refl _)
    · intro c ch hVal
      have hcor := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
      simp only [ccwHalfEdges, ite_true] at hcor
      have hlOppMem : (l, true) ∈ allHalfEdges (⟨l, l, eOut, eIn, true⟩ :: rest) := by
        simp [allHalfEdges, ccwHalfEdges]
      refine ⟨fun hW => ?_, fun hB => ?_⟩
      · refine ⟨by simp only [muTerm, hW], ?_⟩
        unfold chartCrossingPair; simp only [ccwHalfEdges, ite_true, hW, Bool.false_eq_true, ite_false]
        have hct : c (l, true) = true := by
          rw [hW] at hcor; cases h : c (l, true)
          · rw [h] at hcor; cases hcor.1
          · rfl
        exact (ch.step_eq (l, true) hlOppMem (eIn, false) hsOpp hct).symm
      · refine ⟨by simp only [muTerm, eta, hB, ite_true], Or.inl (by simp only [eta, hB, ite_true]),
          (eOut, true), by simp [allHalfEdges, ccwHalfEdges], heOl, ?_, Or.inl ?_⟩
        · rw [← hcor.2.1, hB]
        · simp only [chartCrossingPair, ccwHalfEdges, ite_true]; rw [hB]; exact ⟨rfl, rfl⟩
  ·
    have hsLoop : faceStep (⟨eIn, eOut, l, l, true⟩ :: rest) (l, true) = some (l, true) := by
      show cwNextInList (⟨eIn, eOut, l, l, true⟩ :: rest) (l, false) = some (l, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_true, he_beq_false_of_fst hleI, he_beq_false_of_snd hFT,
        he_beq_false_of_snd hFT, he_beq_refl]; rfl
    have hsOpp : faceStep (⟨eIn, eOut, l, l, true⟩ :: rest) (l, false) = some (eOut, true) := by
      show cwNextInList (⟨eIn, eOut, l, l, true⟩ :: rest) (l, true) = some (eOut, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_false_of_fst hleO, he_beq_refl]; rfl
    have hsIn : faceStep (⟨eIn, eOut, l, l, true⟩ :: rest) (eIn, true) = some (l, false) := by
      show cwNextInList (⟨eIn, eOut, l, l, true⟩ :: rest) (eIn, false) = some (l, false)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_true, he_beq_refl]; rfl
    have hsOut : faceStep (⟨eIn, eOut, l, l, true⟩ :: rest) (eOut, false) = some (eIn, false) := by
      show cwNextInList (⟨eIn, eOut, l, l, true⟩ :: rest) (eOut, true) = some (eIn, false)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_true, he_beq_false_of_snd hTF, he_beq_refl]; rfl
    refine ⟨(l, true), (l, false), (eIn, true), rfl, rfl, Or.inr rfl,
      by simp [allHalfEdges, ccwHalfEdges], by simp [allHalfEdges, ccwHalfEdges],
      hsLoop, .step hsIn (.step hsOpp (.refl _)), .step hsOut (.refl _), ?_, ?_, ?_⟩
    · intro a b hcw hne
      rw [cwNextAtCrossing_pos_true] at hcw
      dby_cases h1 : ((a.1, !a.2) == (eIn, false)) = true
      · rw [ite_eq_left h1] at hcw; cases hcw
        have ha : a = (eIn, true) := by
          have := he_eq_of_beq h1; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
        subst ha
        refine ⟨(fun h => by cases h), ?_⟩
        dsimp only
        rw [he_beq_false_of_fst heIl, he_beq_refl]
        show (sf eIn, true) = (eIn, true); rw [hsfIn]
      · rw [ite_eq_right h1] at hcw
        dby_cases h2 : ((a.1, !a.2) == (eOut, true)) = true
        · rw [ite_eq_left h2] at hcw; cases hcw
          have ha : a = (eOut, false) := by
            have := he_eq_of_beq h2; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
          subst ha
          refine ⟨(fun h => by cases h), ?_⟩
          dsimp only
          rw [he_beq_false_of_fst heOl, he_beq_false_of_fst heIl]
          show (sf eOut, false) = (sf eIn, false); rw [hsfOut, hsfIn]
        · rw [ite_eq_right h2] at hcw
          dby_cases h3 : ((a.1, !a.2) == (l, true)) = true
          · rw [ite_eq_left h3] at hcw; cases hcw
            have ha : a = (l, false) := by
              have := he_eq_of_beq h3; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
            subst ha
            refine ⟨(fun h => by cases h; exact heOl rfl), ?_⟩
            dsimp only
            rw [he_beq_refl, he_beq_false_of_fst heOl]
            show (eIn, true) = (sf eOut, true); rw [hsfOut]
          · rw [ite_eq_right h3] at hcw
            dby_cases h4 : ((a.1, !a.2) == (l, false)) = true
            · have ha : a = (l, true) := by
                have := he_eq_of_beq h4; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
              exact absurd ha hne
            · rw [ite_eq_right h4] at hcw; cases hcw
    · refine ⟨?_, (fun h => by cases h), fun _ => .step hsOpp (.refl _)⟩
      dsimp only; rw [nat_beq_refl_pure]; exact .step hsIn (.refl _)
    · intro c ch hVal
      have hcor := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
      simp only [ccwHalfEdges, ite_true] at hcor
      have hlOppMem : (l, false) ∈ allHalfEdges (⟨eIn, eOut, l, l, true⟩ :: rest) := by
        simp [allHalfEdges, ccwHalfEdges]
      refine ⟨fun hW => ?_, fun hB => ?_⟩
      · have hc0 : c (eIn, false) = false := by rw [hcor.2.1, hW]
        refine ⟨by simp only [muTerm, hc0], ?_⟩
        unfold chartCrossingPair; simp only [ccwHalfEdges, ite_true, hc0, Bool.false_eq_true, ite_false]
        have hct : c (l, false) = true := by
          rw [hc0] at hcor; cases h : c (l, false)
          · rw [h] at hcor; have h1 := hcor.1; rw [hcor.2.2] at h1; cases h1
          · rfl
        exact ch.step_eq (l, false) hlOppMem (eOut, true) hsOpp hct
      · have hc0 : c (eIn, false) = true := by rw [hcor.2.1, hB]
        refine ⟨by simp only [muTerm, eta, hc0, ite_true], Or.inl (by simp only [eta, hc0, ite_true]),
          (eIn, false), by simp [allHalfEdges, ccwHalfEdges], heIl, hc0, Or.inr ?_⟩
        simp only [chartCrossingPair, ccwHalfEdges, ite_true]; rw [hc0]; exact ⟨rfl, rfl⟩
  ·
    have hsLoop : faceStep (⟨l, eIn, eOut, l, false⟩ :: rest) (l, true) = some (l, true) := by
      show cwNextInList (⟨l, eIn, eOut, l, false⟩ :: rest) (l, false) = some (l, true)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_false, he_beq_refl]; rfl
    have hsOpp : faceStep (⟨l, eIn, eOut, l, false⟩ :: rest) (l, false) = some (eOut, true) := by
      show cwNextInList (⟨l, eIn, eOut, l, false⟩ :: rest) (l, true) = some (eOut, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF,
        he_beq_false_of_fst hleO, he_beq_refl]; rfl
    have hsIn : faceStep (⟨l, eIn, eOut, l, false⟩ :: rest) (eIn, true) = some (l, false) := by
      show cwNextInList (⟨l, eIn, eOut, l, false⟩ :: rest) (eIn, false) = some (l, false)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_fst heIl, he_beq_refl]; rfl
    have hsOut : faceStep (⟨l, eIn, eOut, l, false⟩ :: rest) (eOut, false) = some (eIn, false) := by
      show cwNextInList (⟨l, eIn, eOut, l, false⟩ :: rest) (eOut, true) = some (eIn, false)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF, he_beq_refl]; rfl
    refine ⟨(l, true), (l, false), (eIn, true), rfl, rfl, Or.inr rfl,
      by simp [allHalfEdges, ccwHalfEdges], by simp [allHalfEdges, ccwHalfEdges],
      hsLoop, .step hsIn (.step hsOpp (.refl _)), .step hsOut (.refl _), ?_, ?_, ?_⟩
    · intro a b hcw hne
      rw [cwNextAtCrossing_pos_false] at hcw
      dby_cases h1 : ((a.1, !a.2) == (l, false)) = true
      · have ha : a = (l, true) := by
          have := he_eq_of_beq h1; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
        exact absurd ha hne
      · rw [ite_eq_right h1] at hcw
        dby_cases h2 : ((a.1, !a.2) == (eIn, false)) = true
        · rw [ite_eq_left h2] at hcw; cases hcw
          have ha : a = (eIn, true) := by
            have := he_eq_of_beq h2; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
          subst ha
          refine ⟨(fun h => by cases h), ?_⟩
          dsimp only; rw [he_beq_false_of_fst heIl, he_beq_refl]
          show (sf eIn, true) = (eIn, true); rw [hsfIn]
        · rw [ite_eq_right h2] at hcw
          dby_cases h3 : ((a.1, !a.2) == (eOut, true)) = true
          · rw [ite_eq_left h3] at hcw; cases hcw
            have ha : a = (eOut, false) := by
              have := he_eq_of_beq h3; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
            subst ha
            refine ⟨(fun h => by cases h), ?_⟩
            dsimp only; rw [he_beq_false_of_fst heOl, he_beq_false_of_fst heIl]
            show (sf eOut, false) = (sf eIn, false); rw [hsfOut, hsfIn]
          · rw [ite_eq_right h3] at hcw
            dby_cases h4 : ((a.1, !a.2) == (l, true)) = true
            · rw [ite_eq_left h4] at hcw; cases hcw
              have ha : a = (l, false) := by
                have := he_eq_of_beq h4; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
              subst ha
              refine ⟨(fun h => by cases h; exact heOl rfl), ?_⟩
              dsimp only; rw [he_beq_refl, he_beq_false_of_fst heOl]
              show (eIn, true) = (sf eOut, true); rw [hsfOut]
            · rw [ite_eq_right h4] at hcw; cases hcw
    · refine ⟨?_, (fun h => by cases h), fun _ => .step hsOpp (.refl _)⟩
      dsimp only; rw [nat_beq_refl_pure]; exact .step hsIn (.refl _)
    · intro c ch hVal
      have hcor := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
      simp only [ccwHalfEdges, Bool.false_eq_true, ite_false] at hcor
      have hlOppMem : (l, false) ∈ allHalfEdges (⟨l, eIn, eOut, l, false⟩ :: rest) := by
        simp [allHalfEdges, ccwHalfEdges]
      refine ⟨fun hW => ?_, fun hB => ?_⟩
      · have hc0 : c (l, false) = true := by
          have h1 := hcor.1; rw [hcor.2.2, hW] at h1; exact h1
        refine ⟨by simp only [muTerm, hc0], ?_⟩
        unfold chartCrossingPair; simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, hc0, ite_true]
        exact (ch.step_eq (l, false) hlOppMem (eOut, true) hsOpp hc0).symm
      · have hc0 : c (l, false) = false := by
          have h1 := hcor.1; rw [hcor.2.2, hB] at h1; exact h1
        have hcIn : c (eIn, false) = true := by rw [hcor.2.2, hB]
        refine ⟨by simp only [muTerm, eta, hc0, Bool.false_eq_true, ite_false],
          Or.inr (by simp only [eta, hc0, Bool.false_eq_true, ite_false]),
          (eIn, false), by simp [allHalfEdges, ccwHalfEdges], heIl, hcIn, Or.inr ?_⟩
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false]; rw [hc0]; exact ⟨rfl, rfl⟩
  ·
    have hsLoop : faceStep (⟨eIn, l, l, eOut, false⟩ :: rest) (l, false) = some (l, false) := by
      show cwNextInList (⟨eIn, l, l, eOut, false⟩ :: rest) (l, true) = some (l, false)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF, he_beq_refl]; rfl
    have hsOpp : faceStep (⟨eIn, l, l, eOut, false⟩ :: rest) (l, true) = some (eIn, false) := by
      show cwNextInList (⟨eIn, l, l, eOut, false⟩ :: rest) (l, false) = some (eIn, false)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_fst hleI, he_beq_refl]; rfl
    have hsIn : faceStep (⟨eIn, l, l, eOut, false⟩ :: rest) (eIn, true) = some (eOut, true) := by
      show cwNextInList (⟨eIn, l, l, eOut, false⟩ :: rest) (eIn, false) = some (eOut, true)
      unfold cwNextInList; rw [cwNextAtCrossing_pos_false, he_beq_refl]; rfl
    have hsOut : faceStep (⟨eIn, l, l, eOut, false⟩ :: rest) (eOut, false) = some (l, true) := by
      show cwNextInList (⟨eIn, l, l, eOut, false⟩ :: rest) (eOut, true) = some (l, true)
      unfold cwNextInList
      rw [cwNextAtCrossing_pos_false, he_beq_false_of_snd hTF, he_beq_false_of_snd hTF,
        he_beq_false_of_fst heOl, he_beq_refl]; rfl
    refine ⟨(l, false), (l, true), (eIn, false), rfl, rfl, Or.inl rfl,
      by simp [allHalfEdges, ccwHalfEdges], by simp [allHalfEdges, ccwHalfEdges],
      hsLoop, .step hsIn (.refl _), .step hsOut (.step hsOpp (.refl _)), ?_, ?_, ?_⟩
    · intro a b hcw hne
      rw [cwNextAtCrossing_pos_false] at hcw
      dby_cases h1 : ((a.1, !a.2) == (eIn, false)) = true
      · rw [ite_eq_left h1] at hcw; cases hcw
        have ha : a = (eIn, true) := by
          have := he_eq_of_beq h1; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
        subst ha
        refine ⟨(fun h => by cases h), ?_⟩
        dsimp only; rw [he_beq_false_of_fst heIl, he_beq_false_of_fst heOl]
        show (sf eIn, true) = (sf eOut, true); rw [hsfIn, hsfOut]
      · rw [ite_eq_right h1] at hcw
        dby_cases h2 : ((a.1, !a.2) == (l, false)) = true
        · rw [ite_eq_left h2] at hcw; cases hcw
          have ha : a = (l, true) := by
            have := he_eq_of_beq h2; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
          subst ha
          refine ⟨(fun h => by cases h; exact heIl rfl), ?_⟩
          dsimp only; rw [he_beq_refl, he_beq_false_of_fst heIl]
          show (eIn, false) = (sf eIn, false); rw [hsfIn]
        · rw [ite_eq_right h2] at hcw
          dby_cases h3 : ((a.1, !a.2) == (l, true)) = true
          · have ha : a = (l, false) := by
              have := he_eq_of_beq h3; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
            exact absurd ha hne
          · rw [ite_eq_right h3] at hcw
            dby_cases h4 : ((a.1, !a.2) == (eOut, true)) = true
            · rw [ite_eq_left h4] at hcw; cases hcw
              have ha : a = (eOut, false) := by
                have := he_eq_of_beq h4; rcases a with ⟨e, fl⟩; cases fl <;> cases this; rfl
              subst ha
              refine ⟨(fun h => by cases h), ?_⟩
              dsimp only; rw [he_beq_false_of_fst heOl, he_beq_refl]
              show (sf eOut, false) = (eIn, false); rw [hsfOut]
            · rw [ite_eq_right h4] at hcw; cases hcw
    · refine ⟨?_, fun _ => .step hsOpp (.refl _), (fun h => by cases h)⟩
      dsimp only; rw [nat_beq_refl_pure]; exact .step hsOut (.refl _)
    · intro c ch hVal
      have hcor := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
      simp only [ccwHalfEdges, Bool.false_eq_true, ite_false] at hcor
      have hlOppMem : (l, true) ∈ allHalfEdges (⟨eIn, l, l, eOut, false⟩ :: rest) := by
        simp [allHalfEdges, ccwHalfEdges]
      refine ⟨fun hW => ?_, fun hB => ?_⟩
      · have hc0 : c (eIn, false) = true := by rw [hcor.1, hW]; rfl
        have hct : c (l, true) = true := by rw [← hcor.2.1, hc0]
        refine ⟨by simp only [muTerm, hc0], ?_⟩
        unfold chartCrossingPair; simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, hc0, ite_true]
        exact ch.step_eq (l, true) hlOppMem (eIn, false) hsOpp hct
      · have hc0 : c (eIn, false) = false := by rw [hcor.1, hB]; rfl
        have hcOut : c (eOut, true) = true := by rw [← hcor.2.2, hB]
        refine ⟨by simp only [muTerm, eta, hc0, Bool.false_eq_true, ite_false],
          Or.inr (by simp only [eta, hc0, Bool.false_eq_true, ite_false]),
          (eOut, true), by simp [allHalfEdges, ccwHalfEdges], heOl, hcOut, Or.inl ?_⟩
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false]; rw [hc0]; exact ⟨rfl, rfl⟩

/-- Exact step correspondence between `rest` and `substCrossingList eOut eIn rest`. -/
theorem cwNextAtCrossing_subst (eOut eIn : Nat) (_hNeIO : eIn ≠ eOut) (y : Crossing)
    (hNoIn : y.inUnder ≠ eIn ∧ y.inOver ≠ eIn) (hNoOut : y.outUnder ≠ eOut ∧ y.outOver ≠ eOut) :
    let sf : Nat → Nat := fun e => if e == eOut then eIn else e
    let invHE : HalfEdge → HalfEdge := fun h => if h.1 == eIn && !h.2 then (eOut, false) else h
    ∀ (u : HalfEdge), u.1 ≠ eOut →
      cwNextAtCrossing (y.substLabel eOut eIn) u =
        (cwNextAtCrossing y (invHE u)).map (mapHE sf) := by
  intro sf invHE u huNe
  have hNeIO_aux : ∀ e, e ≠ eIn → ((if e == eOut then eIn else e) == eIn) = (e == eOut) := by
    intro e hne
    cases hq : (e == eOut)
    · exact nat_beq_false_of_ne hne
    · exact nat_beq_refl_pure eIn
  have hInvSF : ∀ h ∈ allHalfEdges [y], invHE (mapHE sf h) = h := by
    intro ⟨e, fl⟩ hm
    cases fl
    · have he : e ∈ inArcs [y] := (mem_allHalfEdges_false_iff [y] e).mp hm
      simp only [inArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      have hne : e ≠ eIn := by rcases he with rfl | rfl; exact hNoIn.1; exact hNoIn.2
      show (if (if e == eOut then eIn else e) == eIn && true then (eOut, false) else (if e == eOut then eIn else e, false)) = (e, false)
      rw [Bool.and_true, hNeIO_aux e hne]
      cases hq : (e == eOut)
      · rfl
      · rw [nat_eq_of_beq_pure e eOut hq]; rfl
    · have he : e ∈ outArcs [y] := (mem_allHalfEdges_true_iff [y] e).mp hm
      simp only [outArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      have hne : e ≠ eOut := by rcases he with rfl | rfl; exact hNoOut.1; exact hNoOut.2
      show (if (if e == eOut then eIn else e) == eIn && false then (eOut, false) else (if e == eOut then eIn else e, true)) = (e, true)
      rw [Bool.and_false, nat_beq_false_of_ne hne]; rfl
  have hSFInv : mapHE sf (invHE u) = u := by
    rcases u with ⟨e, fl⟩
    cases fl
    · show mapHE sf (if e == eIn && true then (eOut, false) else (e, false)) = (e, false)
      rw [Bool.and_true]
      cases hq : (e == eIn)
      · show (if e == eOut then eIn else e, false) = (e, false)
        rw [nat_beq_false_of_ne huNe]; rfl
      · have he' : e = eIn := nat_eq_of_beq_pure e eIn hq
        rw [he']; show (if eOut == eOut then eIn else eOut, false) = (eIn, false)
        rw [nat_beq_refl_pure]; rfl
    · show mapHE sf (if e == eIn && false then (eOut, false) else (e, true)) = (e, true)
      rw [Bool.and_false]
      show (if e == eOut then eIn else e, true) = (e, true)
      rw [nat_beq_false_of_ne huNe]; rfl
  have hBeqIff : ∀ h ∈ allHalfEdges [y], (u == mapHE sf h) = (invHE u == h) := by
    intro h hm
    have hi := hInvSF h hm
    cases h1 : (u == mapHE sf h)
    · cases h2 : (invHE u == h)
      · rfl
      · have heq : invHE u = h := he_eq_of_beq h2
        rw [heq] at hSFInv; rw [← hSFInv, he_beq_refl] at h1; cases h1
    · have heq : u = mapHE sf h := he_eq_of_beq h1
      rw [heq, hi, he_beq_refl]
  have hm0 : (ccwHalfEdges y).1 ∈ allHalfEdges [y] := by simp [allHalfEdges]
  have hm1 : (ccwHalfEdges y).2.1 ∈ allHalfEdges [y] := by simp [allHalfEdges]
  have hm2 : (ccwHalfEdges y).2.2.1 ∈ allHalfEdges [y] := by simp [allHalfEdges]
  have hm3 : (ccwHalfEdges y).2.2.2 ∈ allHalfEdges [y] := by simp [allHalfEdges]
  have h0 := hBeqIff _ hm0
  have h1 := hBeqIff _ hm1
  have h2 := hBeqIff _ hm2
  have h3 := hBeqIff _ hm3
  unfold cwNextAtCrossing
  have hccw : ccwHalfEdges (y.substLabel eOut eIn) =
      (mapHE sf (ccwHalfEdges y).1, mapHE sf (ccwHalfEdges y).2.1,
       mapHE sf (ccwHalfEdges y).2.2.1, mapHE sf (ccwHalfEdges y).2.2.2) := by
    rcases y with ⟨a, b, d1, d2, pos⟩; cases pos <;> rfl
  rw [hccw]
  dsimp only
  rw [h0, h1, h2, h3]
  cases invHE u == (ccwHalfEdges y).1
  · cases invHE u == (ccwHalfEdges y).2.1
    · cases invHE u == (ccwHalfEdges y).2.2.1
      · cases invHE u == (ccwHalfEdges y).2.2.2 <;> rfl
      · rfl
    · rfl
  · rfl

theorem cwNextInList_subst (eOut eIn : Nat) (hNeIO : eIn ≠ eOut) :
    ∀ (xs : List Crossing),
      eIn ∉ inArcs xs → eOut ∉ outArcs xs →
      ∀ (u : HalfEdge), u.1 ≠ eOut →
        cwNextInList (substCrossingList eOut eIn xs) u =
          (cwNextInList xs (if u.1 == eIn && !u.2 then (eOut, false) else u)).map
            (mapHE (fun e => if e == eOut then eIn else e))
  | [], _, _, _, _ => rfl
  | y :: rest, hNoIn, hNoOut, u, huNe => by
    simp only [inArcs, outArcs, List.foldr_cons, List.mem_cons, not_or] at hNoIn hNoOut
    simp only [substCrossingList, List.map_cons, cwNextInList]
    have hy := cwNextAtCrossing_subst eOut eIn hNeIO y
      ⟨fun h => hNoIn.1 h.symm, fun h => hNoIn.2.1 h.symm⟩
      ⟨fun h => hNoOut.1 h.symm, fun h => hNoOut.2.1 h.symm⟩ u huNe
    rw [hy]
    cases cwNextAtCrossing y (if u.1 == eIn && !u.2 then (eOut, false) else u) with
    | none => exact cwNextInList_subst eOut eIn hNeIO rest hNoIn.2.2 hNoOut.2.2 u huNe
    | some nxt => rfl

/-- **THEOREM (Complete Forward `r1_cons` Transport — All 4 `IsR1Curl` Cases!):**
    Given ANY valid coloring `c` and `BlackChart` `ch` of `D = ⟨x :: rest⟩`,
    constructively transports `(c, ch)` to `(c', ch')` on `D' = ⟨substCrossingList eOut eIn rest⟩`
    preserving `ColoringValid`, `BlackChart`, AND `chartGLSig` identically (both White and Black 1-gons)! -/
theorem r1_cons_forward_glSig (S : SigLaws) {x : Crossing} {rest : List Crossing} {l eIn eOut : Nat}
    (hV : (⟨x :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList eOut eIn rest⟩ : Diagram).Valid)
    (hCurl : IsR1Curl x l eIn eOut) (hNeIO : eIn ≠ eOut) (hFresh : freshIn l rest = true)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨x :: rest⟩ c) (hVal : ColoringValid ⟨x :: rest⟩ c) :
    ∃ (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList eOut eIn rest⟩ c'),
      ColoringValid ⟨substCrossingList eOut eIn rest⟩ c' ∧
      chartGLSig S ⟨substCrossingList eOut eIn rest⟩ c' ch' = chartGLSig S ⟨x :: rest⟩ c ch := by
  let D : Diagram := ⟨x :: rest⟩
  let D' : Diagram := ⟨substCrossingList eOut eIn rest⟩
  let sf : Nat → Nat := fun e => if e == eOut then eIn else e
  let invHE : HalfEdge → HalfEdge := fun h => if h.1 == eIn && !h.2 then (eOut, false) else h
  have hNeOI : eOut ≠ eIn := fun h => hNeIO h.symm
  have ⟨hni, hno, _⟩ := valid_nodup_in_out hV
  have hCurlInOut : eIn ∈ inArcs [x] ∧ eOut ∈ outArcs [x] ∧ l ∈ inArcs [x] ∧ l ∈ outArcs [x] := by
    rcases hCurl with ⟨_, _, rfl | rfl | rfl | rfl⟩ <;>
      simp [inArcs, outArcs, Crossing.inUnder, Crossing.inOver, Crossing.outUnder, Crossing.outOver]
  have hNoInRest : eIn ∉ inArcs rest := by
    simp only [inArcs, List.foldr_cons] at hni
    have ⟨h1, h2⟩ := (nodupNat_cons_iff _ _).mp hni
    have ⟨h3, _⟩ := (nodupNat_cons_iff _ _).mp h2
    simp only [inArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hCurlInOut
    rcases hCurlInOut.1 with h | h
    · rw [h]; exact fun hm => h1 (List.mem_cons_of_mem _ hm)
    · rw [h]; exact h3
  have hNoOutRest : eOut ∉ outArcs rest := by
    simp only [outArcs, List.foldr_cons] at hno
    have ⟨h1, h2⟩ := (nodupNat_cons_iff _ _).mp hno
    have ⟨h3, _⟩ := (nodupNat_cons_iff _ _).mp h2
    simp only [outArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hCurlInOut
    rcases hCurlInOut.2.1 with h | h
    · rw [h]; exact fun hm => h1 (List.mem_cons_of_mem _ hm)
    · rw [h]; exact h3
  rcases r1_curl_local_structure (rest := rest) hV hCurl hNeIO with
    ⟨hLoop, hOpp, hOppTgt, hLoopFst, hOppEq, hOppTgtCases, hLoopMemX, hOppMemX,
     hLoopFix, hReachT, hReachF, hStepProjX, _, hWhiteBlack⟩
  let proj : HalfEdge → HalfEdge := fun h => if h == hOpp then hOppTgt else mapHE sf h
  have heInMemD : (eIn, false) ∈ allHalfEdges D.xs :=
    (mem_allHalfEdges_false_iff D.xs eIn).mpr (by
      simp only [D, inArcs, List.foldr_cons]
      simp only [inArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hCurlInOut
      rcases hCurlInOut.1 with h | h; exact h ▸ List.mem_cons_self ..; exact h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have heInTMemD : (eIn, true) ∈ allHalfEdges D.xs := valid_opp_mem_allHalfEdges D hV (eIn, false) heInMemD
  have heOutTMemD : (eOut, true) ∈ allHalfEdges D.xs :=
    (mem_allHalfEdges_true_iff D.xs eOut).mpr (by
      simp only [D, outArcs, List.foldr_cons]
      simp only [outArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hCurlInOut
      rcases hCurlInOut.2.1 with h | h; exact h ▸ List.mem_cons_self ..; exact h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have heOutFMemD : (eOut, false) ∈ allHalfEdges D.xs := valid_opp_mem_allHalfEdges D hV (eOut, true) heOutTMemD
  have hColT : c (eOut, true) = c (eIn, true) := coloringValid_faceReach hVal heInTMemD hReachT
  have hColF : c (eIn, false) = c (eOut, false) := coloringValid_faceReach hVal heOutFMemD hReachF
  have hIdT : c (eIn, true) = true → ch.fId (eOut, true) = ch.fId (eIn, true) := fun hc =>
    blackChart_faceReach hVal ch heInTMemD hc hReachT
  have hIdF : c (eOut, false) = true → ch.fId (eIn, false) = ch.fId (eOut, false) := fun hc =>
    blackChart_faceReach hVal ch heOutFMemD hc hReachF
  have hInvSF : ∀ h ∈ allHalfEdges rest, invHE (mapHE sf h) = h := by
    intro ⟨e, fl⟩ hm
    cases fl
    · have hne : e ≠ eIn := fun heq => hNoInRest (heq ▸ (mem_allHalfEdges_false_iff rest e).mp hm)
      show (if (if e == eOut then eIn else e) == eIn && true then (eOut, false) else (if e == eOut then eIn else e, false)) = (e, false)
      rw [Bool.and_true]
      cases hq : (e == eOut)
      · simp only [Bool.false_eq_true, ite_false]; rw [nat_beq_false_of_ne hne]; rfl
      · simp only [ite_true]; rw [nat_beq_refl_pure, nat_eq_of_beq_pure e eOut hq]; rfl
    · have hne : e ≠ eOut := fun heq => hNoOutRest (heq ▸ (mem_allHalfEdges_true_iff rest e).mp hm)
      show (if (if e == eOut then eIn else e) == eIn && false then (eOut, false) else (if e == eOut then eIn else e, true)) = (e, true)
      rw [Bool.and_false, nat_beq_false_of_ne hne]; rfl
  have hD'NoOut : ∀ u ∈ allHalfEdges D'.xs, u.1 ≠ eOut := by
    intro u hm
    rcases (mem_allHalfEdges_mapLabels_iff sf rest u).mp hm with ⟨h0, _, rfl⟩
    show sf h0.1 ≠ eOut
    dsimp only [sf]
    cases hq : (h0.1 == eOut)
    · simp only [Bool.false_eq_true, ite_false]
      exact fun h => by rw [h, nat_beq_refl_pure] at hq; cases hq
    · exact hNeIO
  have hInvMemRest : ∀ u ∈ allHalfEdges D'.xs, invHE u ∈ allHalfEdges rest ∧ mapHE sf (invHE u) = u := by
    intro u hm
    rcases (mem_allHalfEdges_mapLabels_iff sf rest u).mp hm with ⟨h0, hm0, rfl⟩
    rw [hInvSF h0 hm0]; exact ⟨hm0, rfl⟩
  have hRestMemD : ∀ h ∈ allHalfEdges rest, h ∈ allHalfEdges D.xs := fun h hm => by
    simp only [D, allHalfEdges, List.foldr_cons, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
  have hU_D : HalfEdgesUnique D.xs := valid_halfEdgesUnique D hV
  have hStepLift : ∀ u ∈ allHalfEdges D'.xs, ∀ v,
      faceStep D'.xs u = some v → FaceReach D.xs (invHE u) (invHE v) := by
    intro u hm v hs
    have huNe : u.1 ≠ eOut := hD'NoOut u hm
    have hvMem : v ∈ allHalfEdges D'.xs := faceStep_mem_allHalfEdges D'.xs u v hs
    have ⟨hvRest, hsfv⟩ := hInvMemRest v hvMem
    unfold faceStep at hs
    rw [cwNextInList_subst eOut eIn hNeIO rest hNoInRest hNoOutRest (u.1, !u.2) huNe] at hs
    cases hcw : cwNextInList rest (invHE (u.1, !u.2)) with
    | none => rw [hcw] at hs; cases hs
    | some nxt =>
      rw [hcw] at hs; cases hs
      have hnxtRest : nxt ∈ allHalfEdges rest :=
        faceStep_mem_allHalfEdges rest ((invHE (u.1, !u.2)).1, !(invHE (u.1, !u.2)).2) nxt (by
          unfold faceStep; simp only [Bool.not_not]; exact hcw)
      have hnxtEq : invHE (mapHE sf nxt) = nxt := hInvSF nxt hnxtRest
      rw [hnxtEq]
      have hNotAtX : cwNextAtCrossing x (invHE (u.1, !u.2)) = none := by
        cases hcx : cwNextAtCrossing x (invHE (u.1, !u.2)) with
        | none => rfl
        | some _ =>
          have hmemX : invHE (u.1, !u.2) ∈ allHalfEdges [x] :=
            (cwNextAtCrossing_some_iff_mem x _).mp (by rw [hcx]; intro h; cases h)
          have hfind : ∀ (l : List Crossing) (h : HalfEdge), cwNextInList l h ≠ none →
              ∃ y ∈ l, cwNextAtCrossing y h ≠ none := by
            intro l h
            induction l with
            | nil => intro hc; exact absurd rfl hc
            | cons z r ih =>
              intro hc; unfold cwNextInList at hc
              cases hz : cwNextAtCrossing z h with
              | some _ => exact ⟨z, List.mem_cons_self .., by rw [hz]; intro h'; cases h'⟩
              | none => rw [hz] at hc; rcases ih hc with ⟨y, hy, hny⟩; exact ⟨y, List.mem_cons_of_mem _ hy, hny⟩
          rcases hfind rest _ (by rw [hcw]; intro h; cases h) with ⟨y, hy, hny⟩
          have pullMem : ∀ (l : List Crossing), y ∈ l → ∃ l', ListPerm l (y :: l') := by
            intro l
            induction l with
            | nil => intro h'; cases h'
            | cons z r ih =>
              intro h'; rcases List.mem_cons.mp h' with rfl | hr
              · exact ⟨r, ListPerm.refl _⟩
              · rcases ih hr with ⟨r', hp⟩; exact ⟨z :: r', .trans (.cons z hp) (.swap y z r')⟩
          rcases pullMem rest hy with ⟨rest', hp⟩
          have hp2 : ListPerm (x :: rest) (x :: y :: rest') := .cons x hp
          exact absurd (hU_D x y rest' _ hp2 (by rw [hcx]; intro h; cases h)) hny
      have hfsD : faceStep D.xs ((invHE (u.1, !u.2)).1, !(invHE (u.1, !u.2)).2) = some nxt := by
        unfold faceStep; simp only [Bool.not_not]
        show cwNextInList (x :: rest) (invHE (u.1, !u.2)) = some nxt
        unfold cwNextInList; rw [hNotAtX, hcw]
      rcases u with ⟨e, fl⟩
      cases fl
      ·
        have hinvT : invHE (e, true) = (e, true) := by dsimp only [invHE]; rw [Bool.not_true, Bool.and_false]; rfl
        have hfsD' : faceStep D.xs (e, false) = some nxt := by
          simpa only [Bool.not_false, hinvT, Bool.not_true] using hfsD
        dby_cases he : e = eIn
        · rw [he] at hfsD' ⊢
          have hinvF : invHE (eIn, false) = (eOut, false) := by
            dsimp only [invHE]; rw [nat_beq_refl_pure]; rfl
          rw [hinvF]
          exact hReachF.trans (.step hfsD' (.refl _))
        · have hinvF : invHE (e, false) = (e, false) := by
            dsimp only [invHE]; rw [nat_beq_false_of_ne he]; rfl
          rw [hinvF]
          exact .step hfsD' (.refl _)
      ·
        have hinvT : invHE (e, true) = (e, true) := by dsimp only [invHE]; rw [Bool.not_true, Bool.and_false]; rfl
        rw [hinvT]
        dby_cases he : e = eIn
        · rw [he] at hfsD ⊢
          have hinvF : invHE (eIn, false) = (eOut, false) := by
            dsimp only [invHE]; rw [nat_beq_refl_pure]; rfl
          have hfsD' : faceStep D.xs (eOut, true) = some nxt := by
            simpa only [Bool.not_true, hinvF, Bool.not_false] using hfsD
          exact hReachT.trans (.step hfsD' (.refl _))
        · have hinvF : invHE (e, false) = (e, false) := by
            dsimp only [invHE]; rw [nat_beq_false_of_ne he]; rfl
          have hfsD' : faceStep D.xs (e, true) = some nxt := by
            simpa only [Bool.not_true, hinvF, Bool.not_false] using hfsD
          exact .step hfsD' (.refl _)
  have hReachProj : ∀ {a b : HalfEdge}, a ∈ allHalfEdges D.xs → a ≠ hLoop →
      FaceReach D.xs a b → FaceReach D'.xs (proj a) (proj b) := by
    intro a b hma hne hr
    induction hr with
    | refl _ => exact .refl _
    | @step p q r hs _ ih =>
      have hmq : q ∈ allHalfEdges D.xs := faceStep_mem_allHalfEdges D.xs p q hs
      unfold faceStep cwNextInList at hs
      cases hcx : cwNextAtCrossing x (p.1, !p.2) with
      | some nxt =>
        rw [hcx] at hs; cases hs
        have ⟨hqne, hpq⟩ := hStepProjX p q hcx hne
        dsimp only at hpq; show FaceReach D'.xs (proj p) (proj r)
        change proj p = proj q at hpq
        rw [hpq]; exact ih hmq hqne
      | none =>
        rw [hcx] at hs
        dsimp only at hs
        have hpNotOpp : p ≠ hOpp := by
          intro heq
          have hInX : (hOpp.1, !hOpp.2) ∈ allHalfEdges [x] := by
            rw [hOppEq]; simp only [Bool.not_not]
            rw [← hLoopFst]; exact hLoopMemX
          rw [← heq] at hInX
          exact ((cwNextAtCrossing_some_iff_mem x _).mpr hInX) hcx
        have hpNeL : p.1 ≠ l := by
          intro hpl
          have hmem : (p.1, !p.2) ∈ allHalfEdges [x] := by
            rcases p with ⟨pe, pf⟩; dsimp only at hpl; subst hpl
            rcases hLoop with ⟨le, lf⟩; dsimp only at hLoopFst hOppEq; subst hLoopFst
            cases pf <;> cases lf
            · exact hOppEq ▸ hOppMemX
            · exact hLoopMemX
            · exact hLoopMemX
            · exact hOppEq ▸ hOppMemX
          exact ((cwNextAtCrossing_some_iff_mem x _).mpr hmem) hcx
        have hqRest : q ∈ allHalfEdges rest :=
          faceStep_mem_allHalfEdges rest p q (by unfold faceStep; exact hs)
        have hqNeL : q.1 ≠ l := freshIn_not_mem_allHalfEdges l rest hFresh q hqRest
        have hqNeLoop : q ≠ hLoop := fun h => hqNeL (by rw [h, hLoopFst])
        have hqNotOpp : q ≠ hOpp := fun h => hqNeL (by rw [h, hOppEq])
        have hProjP : proj p = mapHE sf p := by
          dsimp only [proj]
          have hf : (p == hOpp) = false := by
            cases hq : (p == hOpp); rfl; exact absurd (he_eq_of_beq hq) hpNotOpp
          rw [hf]; rfl
        have hProjQ : proj q = mapHE sf q := by
          dsimp only [proj]
          have hf : (q == hOpp) = false := by
            cases hq' : (q == hOpp); rfl; exact absurd (he_eq_of_beq hq') hqNotOpp
          rw [hf]; rfl
        have hpSFNeOut : (mapHE sf p).1 ≠ eOut := by
          show sf p.1 ≠ eOut; dsimp only [sf]
          cases hq' : (p.1 == eOut)
          · simp only [Bool.false_eq_true, ite_false]
            exact fun h => by rw [h, nat_beq_refl_pure] at hq'; cases hq'
          · exact hNeIO
        have hInvOpp : invHE ((mapHE sf p).1, !(mapHE sf p).2) = (p.1, !p.2) := by
          have hpOppRest : (p.1, !p.2) ∈ allHalfEdges rest := by
            have aux : ∀ (l : List Crossing) (u : HalfEdge), cwNextInList l u ≠ none → u ∈ allHalfEdges l := by
              intro l u
              induction l with
              | nil => intro hc; exact absurd rfl hc
              | cons z r ih' =>
                intro hc; unfold cwNextInList at hc
                cases hz : cwNextAtCrossing z u with
                | some _ => exact mem_allHalfEdges_of_mem_xs (List.mem_cons_self ..) u ((cwNextAtCrossing_some_iff_mem z u).mp (by rw [hz]; intro h; cases h))
                | none =>
                  rw [hz] at hc
                  simp only [allHalfEdges, List.foldr_cons, List.mem_cons]
                  exact Or.inr (Or.inr (Or.inr (Or.inr (ih' hc))))
            exact aux rest (p.1, !p.2) (by rw [hs]; intro h; cases h)
          exact hInvSF (p.1, !p.2) hpOppRest
        have hStepD' : faceStep D'.xs (mapHE sf p) = some (mapHE sf q) := by
          unfold faceStep
          change cwNextInList (substCrossingList eOut eIn rest) ((mapHE sf p).1, !(mapHE sf p).2) = some (mapHE sf q)
          rw [cwNextInList_subst eOut eIn hNeIO rest hNoInRest hNoOutRest
            ((mapHE sf p).1, !(mapHE sf p).2) hpSFNeOut]
          change (cwNextInList rest (invHE ((mapHE sf p).1, !(mapHE sf p).2))).map (mapHE sf) = some (mapHE sf q)
          rw [hInvOpp, hs]; rfl
        rw [hProjP]
        have ih' := ih hmq hqNeLoop
        rw [hProjQ] at ih'
        exact .step hStepD' ih'
  have hColInv : ∀ u, c (invHE u) = c u := by
    intro ⟨e, fl⟩
    cases fl
    · show c (if e == eIn && true then (eOut, false) else (e, false)) = c (e, false)
      rw [Bool.and_true]
      cases hq : (e == eIn)
      · rfl
      · rw [nat_eq_of_beq_pure e eIn hq]; exact hColF.symm
    · show c (if e == eIn && false then (eOut, false) else (e, true)) = c (e, true)
      rw [Bool.and_false]; rfl
  have hColSF : ∀ h, c (mapHE sf h) = c h := by
    intro ⟨e, fl⟩
    show c (if e == eOut then eIn else e, fl) = c (e, fl)
    cases hq : (e == eOut)
    · rfl
    · rw [nat_eq_of_beq_pure e eOut hq]
      cases fl
      · exact hColF
      · exact hColT.symm
  have hVal' : ColoringValid D' c := by
    refine ⟨?_, ?_⟩
    · intro u hm v hs
      have hLift := hStepLift u hm v hs
      have ⟨huRest, _⟩ := hInvMemRest u hm
      have hcEq := coloringValid_faceReach hVal (hRestMemD _ huRest) hLift
      rw [hColInv, hColInv] at hcEq; exact hcEq
    · intro e hm
      rcases (mem_inArcs_mapLabels_iff sf rest e).mp hm with ⟨e0, hm0, rfl⟩
      have he0In : e0 ∈ inArcs D.xs := by
        simp only [D, inArcs, List.foldr_cons, List.mem_cons]; exact Or.inr (Or.inr hm0)
      show c (mapHE sf (e0, true)) = !(c (mapHE sf (e0, false)))
      rw [hColSF, hColSF]
      exact hVal.2 e0 he0In
  have hIdInv : ∀ u, c u = true → ch.fId (invHE u) = ch.fId u := by
    intro ⟨e, fl⟩ hcu
    cases fl
    · show ch.fId (if e == eIn && true then (eOut, false) else (e, false)) = ch.fId (e, false)
      rw [Bool.and_true]
      cases hq : (e == eIn)
      · rfl
      · have he : e = eIn := nat_eq_of_beq_pure e eIn hq
        subst he
        have hcOut : c (eOut, false) = true := hColF.symm.trans hcu
        exact (hIdF hcOut).symm
    · show ch.fId (if e == eIn && false then (eOut, false) else (e, true)) = ch.fId (e, true)
      rw [Bool.and_false]; rfl
  have hIdSF : ∀ h, c h = true → ch.fId (mapHE sf h) = ch.fId h := by
    intro ⟨e, fl⟩ hch
    show ch.fId (if e == eOut then eIn else e, fl) = ch.fId (e, fl)
    cases hq : (e == eOut)
    · rfl
    · have he : e = eOut := nat_eq_of_beq_pure e eOut hq
      subst he; cases fl
      · exact hIdF hch
      · have hcIn : c (eIn, true) = true := hColT.symm.trans hch
        exact (hIdT hcIn).symm
  have hProjInv : ∀ u ∈ allHalfEdges D'.xs, proj (invHE u) = u := by
    intro u hm
    have ⟨huRest, hsfu⟩ := hInvMemRest u hm
    have hNeL : (invHE u).1 ≠ l := freshIn_not_mem_allHalfEdges l rest hFresh _ huRest
    have hNeOpp : invHE u ≠ hOpp := fun h => hNeL (by rw [h, hOppEq])
    dsimp only [proj]
    have hf : (invHE u == hOpp) = false := by
      cases hq : (invHE u == hOpp); rfl; exact absurd (he_eq_of_beq hq) hNeOpp
    rw [hf]; exact hsfu
  have hRestGoeritz : ∀ (g : Nat → Nat) (i j : Nat),
      chartGoeritzList c (fun h => g (ch.fId h)) D'.xs i j =
      chartGoeritzList c (fun h => g (ch.fId h)) rest i j := by
    intro g i j
    show chartGoeritzList c (fun h => g (ch.fId h)) (rest.map (Crossing.mapLabels sf)) i j = _
    rw [← chartGoeritzList_mapLabels_back sf c (fun h => g (ch.fId h)) rest i j]
    apply chartGoeritzList_congr_black
    intro y hy
    have hcor := valid_coloring_corners D hV c hVal y (List.mem_cons_of_mem x hy)
    refine ⟨hColSF _, fun hc0 => ?_, fun hc0 => ?_⟩
    · rw [hColSF] at hc0
      have hc2 : c (ccwHalfEdges y).2.2.1 = true := hcor.2.1.symm.trans hc0
      exact ⟨congrArg g (hIdSF _ hc0), congrArg g (hIdSF _ hc2)⟩
    · rw [hColSF] at hc0
      change c (ccwHalfEdges y).1 = false at hc0
      have hc1 : c (ccwHalfEdges y).2.1 = true := by
        have h1 : c (ccwHalfEdges y).1 = !(c (ccwHalfEdges y).2.1) := hcor.1
        rw [hc0] at h1
        cases h : c (ccwHalfEdges y).2.1
        · rw [h] at h1; cases h1
        · rfl
      have hc3 : c (ccwHalfEdges y).2.2.2 = true := hcor.2.2.symm.trans hc1
      exact ⟨congrArg g (hIdSF _ hc1), congrArg g (hIdSF _ hc3)⟩
  have hRestMu : muTotal D' c = muTotal ⟨rest⟩ c := by
    show muTotal ⟨rest.map (Crossing.mapLabels sf)⟩ c = muTotal ⟨rest⟩ c
    rw [← muTotal_mapLabels_back sf c rest]
    exact muTotal_congr_list _ _ rest (fun y _ => hColSF (y.a, false))
  cases hcLoop : c hLoop
  ·
    have ⟨hMuX, hPairEq⟩ := (hWhiteBlack c ch hVal).1 hcLoop
    let ch' : BlackChart D' c := {
      m := ch.m
      fId := ch.fId
      lt := fun u hm hcu => by
        have ⟨huRest, _⟩ := hInvMemRest u hm
        rw [← hIdInv u hcu]
        exact ch.lt (invHE u) (hRestMemD _ huRest) (by rw [hColInv]; exact hcu)
      step_eq := fun u hm v hs hcu => by
        have ⟨huRest, _⟩ := hInvMemRest u hm
        have hLift := hStepLift u hm v hs
        have hcv : c v = true := (hVal'.1 u hm v hs).trans hcu
        have hfEq := blackChart_faceReach hVal ch (hRestMemD _ huRest) (by rw [hColInv]; exact hcu) hLift
        rw [hIdInv v hcv, hIdInv u hcu] at hfEq; exact hfEq
      distinct_faces := fun u₁ hm₁ u₂ hm₂ hcu₁ hcu₂ hfid => by
        have ⟨hu1Rest, _⟩ := hInvMemRest u₁ hm₁
        have ⟨hu2Rest, _⟩ := hInvMemRest u₂ hm₂
        have hfid' : ch.fId (invHE u₁) = ch.fId (invHE u₂) := by
          rw [hIdInv u₁ hcu₁, hIdInv u₂ hcu₂]; exact hfid
        have hrD := ch.distinct_faces (invHE u₁) (hRestMemD _ hu1Rest) (invHE u₂) (hRestMemD _ hu2Rest)
          (by rw [hColInv]; exact hcu₁) (by rw [hColInv]; exact hcu₂) hfid'
        have hNeLoop : invHE u₁ ≠ hLoop := fun h =>
          freshIn_not_mem_allHalfEdges l rest hFresh _ hu1Rest (by rw [h, hLoopFst])
        have hrD' := hReachProj (hRestMemD _ hu1Rest) hNeLoop hrD
        rw [hProjInv u₁ hm₁, hProjInv u₂ hm₂] at hrD'
        exact hrD'
    }
    refine ⟨c, ch', hVal', ?_⟩
    unfold chartGLSig
    have hMatEq : ∀ i, i < ch.m → ∀ j, j < ch.m →
        chartGoeritz D' c ch' i j = chartGoeritz D c ch i j := by
      intro i _ j _
      show chartGoeritzList c ch.fId D'.xs i j = chartGoeritzList c ch.fId (x :: rest) i j
      have hrg := hRestGoeritz id i j
      dsimp only [id_eq] at hrg
      rw [hrg]
      simp only [chartGoeritzList]
      have hZeroX : crossingMatEntry (chartCrossingPair c ch.fId x).1 (chartCrossingPair c ch.fId x).2 (eta x c) i j = 0 := by
        unfold crossingMatEntry; rw [ite_eq_left hPairEq]
      rw [hZeroX, Int.zero_add]
    have hMuEq : muTotal D' c = muTotal D c := by
      rw [hRestMu]; show muTotal ⟨rest⟩ c = muTotal ⟨x :: rest⟩ c
      rw [muTotal_cons, hMuX, Int.zero_add]
    rw [S.congr_mat ch.m _ _ (chartGoeritz_sym D' c ch') hMatEq, hMuEq]
  ·
    have ⟨hMuX, hEtaPM, hE, hEMemX, hENeL, hcE, hPairCases⟩ := (hWhiteBlack c ch hVal).2 hcLoop
    have hLoopMemD : hLoop ∈ allHalfEdges D.xs := mem_allHalfEdges_of_mem_xs (List.mem_cons_self ..) hLoop hLoopMemX
    let b0 := ch.fId hLoop
    have hb0Lt : b0 < ch.m := ch.lt hLoop hLoopMemD hcLoop
    have hmPos : 0 < ch.m := Nat.lt_of_le_of_lt (Nat.zero_le _) hb0Lt
    let n := ch.m - 1
    have hmn : ch.m = n + 1 := by omega
    have hb0Le : b0 ≤ n := by omega
    have hNotB0 : ∀ h ∈ allHalfEdges D.xs, h.1 ≠ l → c h = true → ch.fId h ≠ b0 := by
      intro h hm hne hch hfid
      have hr := ch.distinct_faces hLoop hLoopMemD h hm hcLoop hch hfid.symm
      have heq := faceReach_fixed_point hLoopFix hr
      exact hne (by rw [heq, hLoopFst])
    let sw : Nat → Nat := swapIdx b0 n
    have hSwLt : ∀ k, k < ch.m → k ≠ b0 → sw k < n := by
      intro k hk hne
      unfold sw swapIdx
      dby_cases hkn : k = n
      · rw [ite_eq_right hne, ite_eq_left hkn]; omega
      · rw [ite_eq_right hne, ite_eq_right hkn]; omega
    let ch' : BlackChart D' c := {
      m := n
      fId := fun h => sw (ch.fId h)
      lt := fun u hm hcu => by
        have ⟨huRest, _⟩ := hInvMemRest u hm
        rw [← hIdInv u hcu]
        exact hSwLt _ (ch.lt _ (hRestMemD _ huRest) (by rw [hColInv]; exact hcu))
          (hNotB0 _ (hRestMemD _ huRest) (freshIn_not_mem_allHalfEdges l rest hFresh _ huRest) (by rw [hColInv]; exact hcu))
      step_eq := fun u hm v hs hcu => by
        have ⟨huRest, _⟩ := hInvMemRest u hm
        have hLift := hStepLift u hm v hs
        have hcv : c v = true := (hVal'.1 u hm v hs).trans hcu
        have hfEq := blackChart_faceReach hVal ch (hRestMemD _ huRest) (by rw [hColInv]; exact hcu) hLift
        rw [hIdInv v hcv, hIdInv u hcu] at hfEq
        exact congrArg sw hfEq
      distinct_faces := fun u₁ hm₁ u₂ hm₂ hcu₁ hcu₂ hfid => by
        have hfid0 : ch.fId u₁ = ch.fId u₂ := by
          have h := congrArg sw hfid
          dsimp only [sw] at h
          rw [swapIdx_involutive, swapIdx_involutive] at h; exact h
        have ⟨hu1Rest, _⟩ := hInvMemRest u₁ hm₁
        have ⟨hu2Rest, _⟩ := hInvMemRest u₂ hm₂
        have hfid' : ch.fId (invHE u₁) = ch.fId (invHE u₂) := by
          rw [hIdInv u₁ hcu₁, hIdInv u₂ hcu₂]; exact hfid0
        have hrD := ch.distinct_faces (invHE u₁) (hRestMemD _ hu1Rest) (invHE u₂) (hRestMemD _ hu2Rest)
          (by rw [hColInv]; exact hcu₁) (by rw [hColInv]; exact hcu₂) hfid'
        have hNeLoop : invHE u₁ ≠ hLoop := fun h =>
          freshIn_not_mem_allHalfEdges l rest hFresh _ hu1Rest (by rw [h, hLoopFst])
        have hrD' := hReachProj (hRestMemD _ hu1Rest) hNeLoop hrD
        rw [hProjInv u₁ hm₁, hProjInv u₂ hm₂] at hrD'
        exact hrD'
    }
    refine ⟨c, ch', hVal', ?_⟩
    let A_rest : Mat := chartGoeritzList c (fun h => sw (ch.fId h)) rest
    have hArestSym : Sym n A_rest := fun i _ j _ => chartGoeritzList_symm c _ rest i j
    have hNoNRest : ∀ y ∈ rest,
        (chartCrossingPair c (fun h => sw (ch.fId h)) y).1 ≠ n ∧
        (chartCrossingPair c (fun h => sw (ch.fId h)) y).2 ≠ n := by
      intro y hy
      have hcor := valid_coloring_corners D hV c hVal y (List.mem_cons_of_mem x hy)
      have hSwNotN : ∀ h ∈ allHalfEdges [y], c h = true → sw (ch.fId h) ≠ n := by
        intro h hm hc
        have hmRest : h ∈ allHalfEdges rest := mem_allHalfEdges_of_mem_xs hy h hm
        have hlt := hSwLt _ (ch.lt h (hRestMemD h hmRest) hc)
          (hNotB0 h (hRestMemD h hmRest) (freshIn_not_mem_allHalfEdges l rest hFresh h hmRest) hc)
        omega
      dsimp only [chartCrossingPair]
      cases hc0 : c (ccwHalfEdges y).1
      · have hc1 : c (ccwHalfEdges y).2.1 = true := by
          have h1 : c (ccwHalfEdges y).1 = !(c (ccwHalfEdges y).2.1) := hcor.1
          rw [hc0] at h1
          cases h : c (ccwHalfEdges y).2.1
          · rw [h] at h1; cases h1
          · rfl
        have hc3 : c (ccwHalfEdges y).2.2.2 = true := hcor.2.2.symm.trans hc1
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨hSwNotN _ (by simp [allHalfEdges]) hc1, hSwNotN _ (by simp [allHalfEdges]) hc3⟩
      · have hc2 : c (ccwHalfEdges y).2.2.1 = true := hcor.2.1.symm.trans hc0
        simp only [ite_true]
        exact ⟨hSwNotN _ (by simp [allHalfEdges]) hc0, hSwNotN _ (by simp [allHalfEdges]) hc2⟩
    have ⟨hZeroR, hZeroC⟩ := chartGoeritzList_zero_row_col c (fun h => sw (ch.fId h)) n rest hNoNRest
    have hEMemD : hE ∈ allHalfEdges D.xs := mem_allHalfEdges_of_mem_xs (List.mem_cons_self ..) hE hEMemX
    let k := sw (ch.fId hE)
    have hkLt : k < n := hSwLt _ (ch.lt hE hEMemD hcE) (hNotB0 hE hEMemD hENeL hcE)
    have hSwB0 : sw b0 = n := by dsimp only [sw, swapIdx]; rw [ite_eq_left rfl]
    let u : Nat → Int := fun a => (if a = n then 1 else 0) - (if a = k then 1 else 0)
    let A_sw : Mat := fun i j => A_rest i j + eta x c * u i * u j
    have hSigSwap : S.matSig ch.m (chartGoeritz D c ch) = S.matSig (n + 1) A_sw := by
      have h1 := matSig_swap S ch.m b0 n (chartGoeritz D c ch) (chartGoeritz_sym D c ch) hb0Lt (by omega)
      rw [← h1, hmn]
      apply S.congr_mat (n + 1)
      · intro i _ j _
        exact chartGoeritz_sym D c ch (swapIdx b0 n i) (by unfold swapIdx; dby_cases h1 : i = b0; rw [ite_eq_left h1]; omega; dby_cases h2 : i = n; rw [ite_eq_right h1, ite_eq_left h2]; omega; rw [ite_eq_right h1, ite_eq_right h2]; omega)
          (swapIdx b0 n j) (by unfold swapIdx; dby_cases h1 : j = b0; rw [ite_eq_left h1]; omega; dby_cases h2 : j = n; rw [ite_eq_right h1, ite_eq_left h2]; omega; rw [ite_eq_right h1, ite_eq_right h2]; omega)
      · intro i _ j _
        show chartGoeritzList c ch.fId (x :: rest) (swapIdx b0 n i) (swapIdx b0 n j) =
          A_rest i j + eta x c * u i * u j
        rw [← chartGoeritzList_swapIdx c ch.fId b0 n (x :: rest) i j]
        simp only [chartGoeritzList]
        have hpairSw : chartCrossingPair c (fun h => sw (ch.fId h)) x =
            (sw (chartCrossingPair c ch.fId x).1, sw (chartCrossingPair c ch.fId x).2) := by
          dsimp only [chartCrossingPair]; cases c (ccwHalfEdges x).1 <;> rfl
        rw [hpairSw]
        rcases hPairCases with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · rw [hp1, hp2, hSwB0, crossingMatEntry_as_rank1]
          show eta x c * (u i * u j) + A_rest i j = A_rest i j + eta x c * u i * u j
          rw [Int.mul_assoc]; omega
        · rw [hp1, hp2, hSwB0, crossingMatEntry_swap_pair, crossingMatEntry_as_rank1]
          show eta x c * (u i * u j) + A_rest i j = A_rest i j + eta x c * u i * u j
          rw [Int.mul_assoc]; omega
    have hElim := sig_r1_leaf_elimination S n k (eta x c) A_rest hkLt hArestSym hZeroR hZeroC
    have hMatD' : S.matSig n (chartGoeritz D' c ch') = S.matSig n A_rest := by
      apply S.congr_mat n _ _ (chartGoeritz_sym D' c ch')
      intro i _ j _
      exact hRestGoeritz sw i j
    have hSignEta : signInt (eta x c) = eta x c := by
      rcases hEtaPM with h | h <;> rw [h] <;> rfl
    unfold chartGLSig
    rw [show ch'.m = n from rfl, hMatD', hSigSwap, hElim, hSignEta, hRestMu]
    show S.matSig n A_rest - muTotal ⟨rest⟩ c = (S.matSig n A_rest + eta x c) - muTotal ⟨x :: rest⟩ c
    rw [muTotal_cons, hMuX]; omega

/-- **One-Line CCW Face Steps at Any Crossing in a Valid Diagram:**
    Eliminates all manual `he_beq_false` distinctness boilerplate for R2 and R3! -/
theorem valid_faceStep_ccw (D : Diagram) (hV : D.Valid) (x : Crossing) (hx : x ∈ D.xs) :
    let (h0, h1, h2, h3) := ccwHalfEdges x
    faceStep D.xs (h1.1, !h1.2) = some h0 ∧
    faceStep D.xs (h2.1, !h2.2) = some h1 ∧
    faceStep D.xs (h3.1, !h3.2) = some h2 ∧
    faceStep D.xs (h0.1, !h0.2) = some h3 := by
  have hU := valid_halfEdgesUnique D hV
  have hst := cwNextAtCrossing_ccw_steps x (valid_crossingDistinctIO D hV x hx)
  dsimp only at hst ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold faceStep; simp only [Bool.not_not]
    rw [cwNextInList_of_mem_unique D.xs x _ hU hx (by rw [hst.1]; intro hc; cases hc), hst.1]
  · unfold faceStep; simp only [Bool.not_not]
    rw [cwNextInList_of_mem_unique D.xs x _ hU hx (by rw [hst.2.1]; intro hc; cases hc), hst.2.1]
  · unfold faceStep; simp only [Bool.not_not]
    rw [cwNextInList_of_mem_unique D.xs x _ hU hx (by rw [hst.2.2.1]; intro hc; cases hc), hst.2.2.1]
  · unfold faceStep; simp only [Bool.not_not]
    rw [cwNextInList_of_mem_unique D.xs x _ hU hx (by rw [hst.2.2.2]; intro hc; cases hc), hst.2.2.2]

/-- **THEOREM (Complete Backward `r1_cons` Transport — All 4 `IsR1Curl` Cases!):**
    Given ANY valid coloring `c'` and `BlackChart` `ch'` of `D' = ⟨substCrossingList eOut eIn rest⟩`,
    constructively lifts `(c', ch')` to `(c, ch)` on `D = ⟨x :: rest⟩` preserving `ColoringValid`,
    `BlackChart`, AND `chartGLSig` identically (both White and Black 1-gons)! -/
theorem r1_cons_backward_glSig (S : SigLaws) {x : Crossing} {rest : List Crossing} {l eIn eOut : Nat}
    (hV : (⟨x :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList eOut eIn rest⟩ : Diagram).Valid)
    (hCurl : IsR1Curl x l eIn eOut) (hNeIO : eIn ≠ eOut) (hFresh : freshIn l rest = true)
    (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList eOut eIn rest⟩ c')
    (hVal' : ColoringValid ⟨substCrossingList eOut eIn rest⟩ c') :
    ∃ (c : HalfEdge → Bool) (ch : BlackChart ⟨x :: rest⟩ c),
      ColoringValid ⟨x :: rest⟩ c ∧
      chartGLSig S ⟨x :: rest⟩ c ch = chartGLSig S ⟨substCrossingList eOut eIn rest⟩ c' ch' := by
  let D : Diagram := ⟨x :: rest⟩
  let D' : Diagram := ⟨substCrossingList eOut eIn rest⟩
  let sf : Nat → Nat := fun e => if e == eOut then eIn else e
  let invHE : HalfEdge → HalfEdge := fun h => if h.1 == eIn && !h.2 then (eOut, false) else h
  have ⟨hni, hno, _⟩ := valid_nodup_in_out hV
  have hCurlInOut : eIn ∈ inArcs [x] ∧ eOut ∈ outArcs [x] ∧ l ∈ inArcs [x] ∧ l ∈ outArcs [x] := by
    rcases hCurl with ⟨_, _, rfl | rfl | rfl | rfl⟩ <;>
      simp [inArcs, outArcs, Crossing.inUnder, Crossing.inOver, Crossing.outUnder, Crossing.outOver]
  have hNoInRest : eIn ∉ inArcs rest := by
    simp only [inArcs, List.foldr_cons] at hni
    have ⟨h1, h2⟩ := (nodupNat_cons_iff _ _).mp hni
    have ⟨h3, _⟩ := (nodupNat_cons_iff _ _).mp h2
    simp only [inArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hCurlInOut
    rcases hCurlInOut.1 with h | h
    · rw [h]; exact fun hm => h1 (List.mem_cons_of_mem _ hm)
    · rw [h]; exact h3
  have hNoOutRest : eOut ∉ outArcs rest := by
    simp only [outArcs, List.foldr_cons] at hno
    have ⟨h1, h2⟩ := (nodupNat_cons_iff _ _).mp hno
    have ⟨h3, _⟩ := (nodupNat_cons_iff _ _).mp h2
    simp only [outArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hCurlInOut
    rcases hCurlInOut.2.1 with h | h
    · rw [h]; exact fun hm => h1 (List.mem_cons_of_mem _ hm)
    · rw [h]; exact h3
  rcases r1_curl_local_structure (rest := rest) hV hCurl hNeIO with
    ⟨hLoop, hOpp, hOppTgt, hLoopFst, hOppEq, hOppTgtCases, hLoopMemX, hOppMemX,
     hLoopFix, hReachT, hReachF, hStepProjX, hFiberReach, hWhiteBlack⟩
  let proj : HalfEdge → HalfEdge := fun h => if h == hOpp then hOppTgt else mapHE sf h
  let c : HalfEdge → Bool := fun h => if h == hLoop then !(c' hOppTgt) else c' (proj h)
  have hInvSF : ∀ h ∈ allHalfEdges rest, invHE (mapHE sf h) = h := by
    intro ⟨e, fl⟩ hm
    cases fl
    · have hne : e ≠ eIn := fun heq => hNoInRest (heq ▸ (mem_allHalfEdges_false_iff rest e).mp hm)
      show (if (if e == eOut then eIn else e) == eIn && true then (eOut, false) else (if e == eOut then eIn else e, false)) = (e, false)
      rw [Bool.and_true]
      cases hq : (e == eOut)
      · simp only [Bool.false_eq_true, ite_false]; rw [nat_beq_false_of_ne hne]; rfl
      · simp only [ite_true]; rw [nat_beq_refl_pure, nat_eq_of_beq_pure e eOut hq]; rfl
    · have hne : e ≠ eOut := fun heq => hNoOutRest (heq ▸ (mem_allHalfEdges_true_iff rest e).mp hm)
      show (if (if e == eOut then eIn else e) == eIn && false then (eOut, false) else (if e == eOut then eIn else e, true)) = (e, true)
      rw [Bool.and_false, nat_beq_false_of_ne hne]; rfl
  have hD'NoOut : ∀ u ∈ allHalfEdges D'.xs, u.1 ≠ eOut := by
    intro u hm
    rcases (mem_allHalfEdges_mapLabels_iff sf rest u).mp hm with ⟨h0, _, rfl⟩
    show sf h0.1 ≠ eOut; dsimp only [sf]
    cases hq : (h0.1 == eOut)
    · simp only [Bool.false_eq_true, ite_false]
      exact fun h => by rw [h, nat_beq_refl_pure] at hq; cases hq
    · exact hNeIO
  have hInvMemRest : ∀ u ∈ allHalfEdges D'.xs, invHE u ∈ allHalfEdges rest ∧ mapHE sf (invHE u) = u := by
    intro u hm
    rcases (mem_allHalfEdges_mapLabels_iff sf rest u).mp hm with ⟨h0, hm0, rfl⟩
    rw [hInvSF h0 hm0]; exact ⟨hm0, rfl⟩
  have hLoopNeOpp : hLoop ≠ hOpp := by
    intro h; rw [hOppEq] at h; rcases hLoop with ⟨le, lf⟩
    cases lf <;> cases h
  have heInMemD : (eIn, false) ∈ allHalfEdges D.xs :=
    (mem_allHalfEdges_false_iff D.xs eIn).mpr (by
      simp only [D, inArcs, List.foldr_cons]
      simp only [inArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hCurlInOut
      rcases hCurlInOut.1 with h | h; exact h ▸ List.mem_cons_self ..; exact h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have heOutTMemD : (eOut, true) ∈ allHalfEdges D.xs :=
    (mem_allHalfEdges_true_iff D.xs eOut).mpr (by
      simp only [D, outArcs, List.foldr_cons]
      simp only [outArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hCurlInOut
      rcases hCurlInOut.2.1 with h | h; exact h ▸ List.mem_cons_self ..; exact h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have heOutFMemRest : (eOut, false) ∈ allHalfEdges rest := by
    have hmD := valid_opp_mem_allHalfEdges D hV (eOut, true) heOutTMemD
    have hnotX : eOut ∉ inArcs [x] := by
      rcases hCurl with ⟨hleI, hleO, rfl | rfl | rfl | rfl⟩ <;>
        simp [inArcs, Crossing.inUnder, Crossing.inOver] <;>
        first
        | exact ⟨fun h => hleO h.symm, fun h => hNeIO h.symm⟩
        | exact ⟨fun h => hNeIO h.symm, fun h => hleO h.symm⟩
    have heOutInD : eOut ∈ inArcs (x :: rest) := (mem_allHalfEdges_false_iff D.xs eOut).mp hmD
    simp only [inArcs, List.foldr_cons, List.mem_cons] at heOutInD
    simp only [inArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotX
    rcases heOutInD with h | h | hr
    · exact absurd h hnotX.1
    · exact absurd h hnotX.2
    · exact (mem_allHalfEdges_false_iff rest eOut).mpr hr
  have heInInD' : eIn ∈ inArcs D'.xs := by
    have h1 : mapHE sf (eOut, false) ∈ allHalfEdges D'.xs :=
      (mem_allHalfEdges_mapLabels_iff sf rest _).mpr ⟨(eOut, false), heOutFMemRest, rfl⟩
    have hsfOut : sf eOut = eIn := by dsimp only [sf]; rw [nat_beq_refl_pure]; rfl
    change (sf eOut, false) ∈ allHalfEdges D'.xs at h1
    rw [hsfOut] at h1
    exact (mem_allHalfEdges_false_iff D'.xs eIn).mp h1
  have hProjMemD' : ∀ h ∈ allHalfEdges D.xs, h ≠ hLoop → proj h ∈ allHalfEdges D'.xs := by
    intro h hm hne
    dby_cases hho : h = hOpp
    · rw [hho]
      have h1 : proj hOpp = hOppTgt := by dsimp only [proj]; rw [he_beq_refl]; rfl
      rw [h1]
      rcases hOppTgtCases with ht | ht <;> rw [ht]
      · exact (mem_allHalfEdges_false_iff D'.xs eIn).mpr heInInD'
      · exact valid_opp_mem_allHalfEdges D' hV' (eIn, false) ((mem_allHalfEdges_false_iff D'.xs eIn).mpr heInInD')
    · have hf : (h == hOpp) = false := by cases hq : (h == hOpp); rfl; exact absurd (he_eq_of_beq hq) hho
      have h1 : proj h = mapHE sf h := by dsimp only [proj]; rw [hf]; rfl
      rw [h1]
      simp only [D, allHalfEdges, List.foldr_cons, List.mem_cons] at hm
      dby_cases hRest : h ∈ allHalfEdges rest
      · exact (mem_allHalfEdges_mapLabels_iff sf rest _).mpr ⟨h, hRest, rfl⟩
      ·
        have hInOutX : h = (eIn, false) ∨ h = (eOut, true) := by
          rcases hCurl with ⟨_, _, rfl | rfl | rfl | rfl⟩ <;>
            simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hm <;>
            rcases hm with rfl | rfl | rfl | rfl | hr
          all_goals
            first
            | exact absurd hr hRest
            | exact Or.inl rfl
            | exact Or.inr rfl
            | (exfalso; have := hLoopMemX; have := hOppMemX;
               cases hLoopFst; rcases hLoop with ⟨le, lf⟩; dsimp only at hOppEq;
               cases lf <;> simp only [Bool.not_true, Bool.not_false] at hOppEq <;>
                 first | exact hne rfl | exact hho hOppEq.symm)
        rcases hInOutX with rfl | rfl
        · have hsfIn : sf eIn = eIn := by dsimp only [sf]; rw [nat_beq_false_of_ne hNeIO]; rfl
          show (sf eIn, false) ∈ allHalfEdges D'.xs; rw [hsfIn]
          exact (mem_allHalfEdges_false_iff D'.xs eIn).mpr heInInD'
        · have hsfOut : sf eOut = eIn := by dsimp only [sf]; rw [nat_beq_refl_pure]; rfl
          show (sf eOut, true) ∈ allHalfEdges D'.xs; rw [hsfOut]
          exact valid_opp_mem_allHalfEdges D' hV' (eIn, false) ((mem_allHalfEdges_false_iff D'.xs eIn).mpr heInInD')
  have hStepProj : ∀ a ∈ allHalfEdges D.xs, a ≠ hLoop → ∀ b,
      faceStep D.xs a = some b →
      b ≠ hLoop ∧ (proj a = proj b ∨ faceStep D'.xs (proj a) = some (proj b)) := by
    intro a hma hne b hs
    unfold faceStep cwNextInList at hs
    cases hcx : cwNextAtCrossing x (a.1, !a.2) with
    | some nxt =>
      rw [hcx] at hs; cases hs
      have ⟨hbne, hpab⟩ := hStepProjX a b hcx hne
      exact ⟨hbne, Or.inl hpab⟩
    | none =>
      rw [hcx] at hs; dsimp only at hs
      have haNotOpp : a ≠ hOpp := by
        intro heq
        have hInX : (hOpp.1, !hOpp.2) ∈ allHalfEdges [x] := by
          rw [hOppEq]; simp only [Bool.not_not]; rw [← hLoopFst]; exact hLoopMemX
        rw [← heq] at hInX
        exact ((cwNextAtCrossing_some_iff_mem x _).mpr hInX) hcx
      have hbRest : b ∈ allHalfEdges rest :=
        faceStep_mem_allHalfEdges rest a b (by unfold faceStep; exact hs)
      have hbNeL : b.1 ≠ l := freshIn_not_mem_allHalfEdges l rest hFresh b hbRest
      have hbNeLoop : b ≠ hLoop := fun h => hbNeL (by rw [h, hLoopFst])
      have hbNotOpp : b ≠ hOpp := fun h => hbNeL (by rw [h, hOppEq])
      have hProjA : proj a = mapHE sf a := by
        dsimp only [proj]
        have hf : (a == hOpp) = false := by cases hq : (a == hOpp); rfl; exact absurd (he_eq_of_beq hq) haNotOpp
        rw [hf]; rfl
      have hProjB : proj b = mapHE sf b := by
        dsimp only [proj]
        have hf : (b == hOpp) = false := by cases hq : (b == hOpp); rfl; exact absurd (he_eq_of_beq hq) hbNotOpp
        rw [hf]; rfl
      have haSFNeOut : (mapHE sf a).1 ≠ eOut := by
        show sf a.1 ≠ eOut; dsimp only [sf]
        cases hq' : (a.1 == eOut)
        · simp only [Bool.false_eq_true, ite_false]
          exact fun h => by rw [h, nat_beq_refl_pure] at hq'; cases hq'
        · exact hNeIO
      have hInvOpp : invHE ((mapHE sf a).1, !(mapHE sf a).2) = (a.1, !a.2) := by
        have haOppRest : (a.1, !a.2) ∈ allHalfEdges rest := by
          have aux : ∀ (l : List Crossing) (u : HalfEdge), cwNextInList l u ≠ none → u ∈ allHalfEdges l := by
            intro l u
            induction l with
            | nil => intro hc; exact absurd rfl hc
            | cons z r ih' =>
              intro hc; unfold cwNextInList at hc
              cases hz : cwNextAtCrossing z u with
              | some _ => exact mem_allHalfEdges_of_mem_xs (List.mem_cons_self ..) u ((cwNextAtCrossing_some_iff_mem z u).mp (by rw [hz]; intro h; cases h))
              | none =>
                rw [hz] at hc
                simp only [allHalfEdges, List.foldr_cons, List.mem_cons]
                exact Or.inr (Or.inr (Or.inr (Or.inr (ih' hc))))
          exact aux rest (a.1, !a.2) (by rw [hs]; intro h; cases h)
        exact hInvSF (a.1, !a.2) haOppRest
      refine ⟨hbNeLoop, Or.inr ?_⟩
      rw [hProjA, hProjB]
      unfold faceStep
      change cwNextInList (substCrossingList eOut eIn rest) ((mapHE sf a).1, !(mapHE sf a).2) = some (mapHE sf b)
      rw [cwNextInList_subst eOut eIn hNeIO rest hNoInRest hNoOutRest
        ((mapHE sf a).1, !(mapHE sf a).2) haSFNeOut]
      change (cwNextInList rest (invHE ((mapHE sf a).1, !(mapHE sf a).2))).map (mapHE sf) = some (mapHE sf b)
      rw [hInvOpp, hs]; rfl
  have hcLoopVal : c hLoop = !(c' hOppTgt) := by dsimp only [c]; rw [he_beq_refl]; rfl
  have hcNonLoop : ∀ h, h ≠ hLoop → c h = c' (proj h) := by
    intro h hne; dsimp only [c]
    have hf : (h == hLoop) = false := by cases hq : (h == hLoop); rfl; exact absurd (he_eq_of_beq hq) hne
    rw [hf]; rfl
  have hVal : ColoringValid D c := by
    refine ⟨?_, ?_⟩
    · intro a hma b hs
      dby_cases hal : a = hLoop
      · subst hal; rw [hLoopFix] at hs; cases hs; rfl
      · have ⟨hbl, hst⟩ := hStepProj a hma hal b hs
        rw [hcNonLoop a hal, hcNonLoop b hbl]
        rcases hst with heq | hstep'
        · rw [heq]
        · exact hVal'.1 (proj a) (hProjMemD' a hma hal) (proj b) hstep'
    · intro e hm
      dby_cases hel : e = l
      · subst hel
        rcases hLoop with ⟨le, lf⟩; dsimp only at hLoopFst hOppEq; subst hLoopFst
        have hcOpp : c hOpp = c' hOppTgt := by
          rw [hcNonLoop hOpp hLoopNeOpp.symm]; dsimp only [proj]; rw [he_beq_refl]; rfl
        cases lf
        · rw [hOppEq] at hcOpp; simp only [Bool.not_false] at hcOpp
          rw [hcOpp, hcLoopVal]; cases c' hOppTgt <;> rfl
        · rw [hOppEq] at hcOpp; simp only [Bool.not_true] at hcOpp
          rw [hcOpp, hcLoopVal]
      · have hneT : (e, true) ≠ hLoop := fun h => hel (by have := congrArg Prod.fst h; dsimp only at this; rw [this, hLoopFst])
        have hneF : (e, false) ≠ hLoop := fun h => hel (by have := congrArg Prod.fst h; dsimp only at this; rw [this, hLoopFst])
        have hneOT : (e, true) ≠ hOpp := fun h => hel (by have := congrArg Prod.fst h; dsimp only at this; rw [this, hOppEq])
        have hneOF : (e, false) ≠ hOpp := fun h => hel (by have := congrArg Prod.fst h; dsimp only at this; rw [this, hOppEq])
        rw [hcNonLoop _ hneT, hcNonLoop _ hneF]
        have hpT : proj (e, true) = (sf e, true) := by
          dsimp only [proj]
          have hf : (((e, true) : HalfEdge) == hOpp) = false := by cases hq : ((e, true) == hOpp); rfl; exact absurd (he_eq_of_beq hq) hneOT
          rw [hf]; rfl
        have hpF : proj (e, false) = (sf e, false) := by
          dsimp only [proj]
          have hf : (((e, false) : HalfEdge) == hOpp) = false := by cases hq : ((e, false) == hOpp); rfl; exact absurd (he_eq_of_beq hq) hneOF
          rw [hf]; rfl
        rw [hpT, hpF]
        have hsfeIn : sf e ∈ inArcs D'.xs := by
          simp only [D, inArcs, List.foldr_cons, List.mem_cons] at hm
          rcases hm with h1 | h2 | hr
          ·
            have heq : e = eIn := by
              rcases hCurl with ⟨_, _, rfl | rfl | rfl | rfl⟩ <;>
                simp only [Crossing.inUnder] at h1 <;> first | exact absurd h1 hel | exact h1
            rw [heq]
            have hsfIn : sf eIn = eIn := by dsimp only [sf]; rw [nat_beq_false_of_ne hNeIO]; rfl
            rw [hsfIn]; exact heInInD'
          · have heq : e = eIn := by
              rcases hCurl with ⟨_, _, rfl | rfl | rfl | rfl⟩ <;>
                simp only [Crossing.inOver, Bool.false_eq_true, ite_false, ite_true] at h2 <;>
                first | exact absurd h2 hel | exact h2
            rw [heq]
            have hsfIn : sf eIn = eIn := by dsimp only [sf]; rw [nat_beq_false_of_ne hNeIO]; rfl
            rw [hsfIn]; exact heInInD'
          · exact (mem_inArcs_mapLabels_iff sf rest (sf e)).mpr ⟨e, hr, rfl⟩
        exact hVal'.2 (sf e) hsfeIn
  have hU_D : HalfEdgesUnique D.xs := valid_halfEdgesUnique D hV
  have hStepLift : ∀ u ∈ allHalfEdges D'.xs, ∀ v,
      faceStep D'.xs u = some v → FaceReach D.xs (invHE u) (invHE v) := by
    intro u hm v hs
    have huNe : u.1 ≠ eOut := hD'NoOut u hm
    unfold faceStep at hs
    rw [cwNextInList_subst eOut eIn hNeIO rest hNoInRest hNoOutRest (u.1, !u.2) huNe] at hs
    cases hcw : cwNextInList rest (invHE (u.1, !u.2)) with
    | none => rw [hcw] at hs; cases hs
    | some nxt =>
      rw [hcw] at hs; cases hs
      have hnxtRest : nxt ∈ allHalfEdges rest :=
        faceStep_mem_allHalfEdges rest ((invHE (u.1, !u.2)).1, !(invHE (u.1, !u.2)).2) nxt (by
          unfold faceStep; simp only [Bool.not_not]; exact hcw)
      rw [hInvSF nxt hnxtRest]
      have hNotAtX : cwNextAtCrossing x (invHE (u.1, !u.2)) = none := by
        cases hcx : cwNextAtCrossing x (invHE (u.1, !u.2)) with
        | none => rfl
        | some _ =>
          have hfind : ∀ (l : List Crossing) (h : HalfEdge), cwNextInList l h ≠ none →
              ∃ y ∈ l, cwNextAtCrossing y h ≠ none := by
            intro l h
            induction l with
            | nil => intro hc; exact absurd rfl hc
            | cons z r ih =>
              intro hc; unfold cwNextInList at hc
              cases hz : cwNextAtCrossing z h with
              | some _ => exact ⟨z, List.mem_cons_self .., by rw [hz]; intro h'; cases h'⟩
              | none => rw [hz] at hc; rcases ih hc with ⟨y, hy, hny⟩; exact ⟨y, List.mem_cons_of_mem _ hy, hny⟩
          rcases hfind rest _ (by rw [hcw]; intro h; cases h) with ⟨y, hy, hny⟩
          have pullMem : ∀ (l : List Crossing), y ∈ l → ∃ l', ListPerm l (y :: l') := by
            intro l
            induction l with
            | nil => intro h'; cases h'
            | cons z r ih =>
              intro h'; rcases List.mem_cons.mp h' with rfl | hr
              · exact ⟨r, ListPerm.refl _⟩
              · rcases ih hr with ⟨r', hp⟩; exact ⟨z :: r', .trans (.cons z hp) (.swap y z r')⟩
          rcases pullMem rest hy with ⟨rest', hp⟩
          exact absurd (hU_D x y rest' _ (.cons x hp) (by rw [hcx]; intro h; cases h)) hny
      have hfsD : faceStep D.xs ((invHE (u.1, !u.2)).1, !(invHE (u.1, !u.2)).2) = some nxt := by
        unfold faceStep; simp only [Bool.not_not]
        show cwNextInList (x :: rest) (invHE (u.1, !u.2)) = some nxt
        unfold cwNextInList; rw [hNotAtX, hcw]
      rcases u with ⟨e, fl⟩
      cases fl
      · have hinvT : invHE (e, true) = (e, true) := by dsimp only [invHE]; rw [Bool.not_true, Bool.and_false]; rfl
        have hfsD' : faceStep D.xs (e, false) = some nxt := by
          simpa only [Bool.not_false, hinvT, Bool.not_true] using hfsD
        dby_cases he : e = eIn
        · rw [he] at hfsD' ⊢
          have hinvF : invHE (eIn, false) = (eOut, false) := by dsimp only [invHE]; rw [nat_beq_refl_pure]; rfl
          rw [hinvF]; exact hReachF.trans (.step hfsD' (.refl _))
        · have hinvF : invHE (e, false) = (e, false) := by dsimp only [invHE]; rw [nat_beq_false_of_ne he]; rfl
          rw [hinvF]; exact .step hfsD' (.refl _)
      · have hinvT : invHE (e, true) = (e, true) := by dsimp only [invHE]; rw [Bool.not_true, Bool.and_false]; rfl
        rw [hinvT]
        dby_cases he : e = eIn
        · rw [he] at hfsD ⊢
          have hinvF : invHE (eIn, false) = (eOut, false) := by dsimp only [invHE]; rw [nat_beq_refl_pure]; rfl
          have hfsD' : faceStep D.xs (eOut, true) = some nxt := by
            simpa only [Bool.not_true, hinvF, Bool.not_false] using hfsD
          exact hReachT.trans (.step hfsD' (.refl _))
        · have hinvF : invHE (e, false) = (e, false) := by dsimp only [invHE]; rw [nat_beq_false_of_ne he]; rfl
          have hfsD' : faceStep D.xs (e, true) = some nxt := by
            simpa only [Bool.not_true, hinvF, Bool.not_false] using hfsD
          exact .step hfsD' (.refl _)
  have hReachLift : ∀ {u v : HalfEdge}, u ∈ allHalfEdges D'.xs →
      FaceReach D'.xs u v → FaceReach D.xs (invHE u) (invHE v) := by
    intro u v hmu hr
    induction hr with
    | refl _ => exact .refl _
    | @step a b d hs _ ih =>
      exact (hStepLift a hmu b hs).trans (ih (faceStep_mem_allHalfEdges D'.xs a b hs))
  let liftOut : HalfEdge → HalfEdge := fun u =>
    if u == (eIn, true) then (eOut, true)
    else if u == (eIn, false) then (eIn, false)
    else u
  have hFiberInOut : ∀ h ∈ allHalfEdges D.xs, h ≠ hLoop →
      FaceReach D.xs (invHE (proj h)) h ∧ FaceReach D.xs h (liftOut (proj h)) := by
    intro h hm hne
    dby_cases hho : h = hOpp
    · rw [hho]
      have hp : proj hOpp = hOppTgt := by dsimp only [proj]; rw [he_beq_refl]; rfl
      rw [hp]
      refine ⟨hFiberReach.1, ?_⟩
      rcases hOppTgtCases with ht | ht <;> rw [ht]
      · dsimp only [liftOut]; rw [he_beq_false_of_snd (by decide : false ≠ true), he_beq_refl]
        exact hFiberReach.2.1 ht
      · dsimp only [liftOut]; rw [he_beq_refl]
        exact hFiberReach.2.2 ht
    · have hf : (h == hOpp) = false := by cases hq : (h == hOpp); rfl; exact absurd (he_eq_of_beq hq) hho
      have hp : proj h = mapHE sf h := by dsimp only [proj]; rw [hf]; rfl
      rw [hp]
      rcases h with ⟨e, fl⟩
      have hsfIn : sf eIn = eIn := by dsimp only [sf]; rw [nat_beq_false_of_ne hNeIO]; rfl
      have hsfOut : sf eOut = eIn := by dsimp only [sf]; rw [nat_beq_refl_pure]; rfl
      dby_cases heOut : e = eOut
      · rw [heOut]
        show FaceReach D.xs (invHE (sf eOut, fl)) (eOut, fl) ∧ FaceReach D.xs (eOut, fl) (liftOut (sf eOut, fl))
        rw [hsfOut]
        cases fl
        · have hi : invHE (eIn, false) = (eOut, false) := by dsimp only [invHE]; rw [nat_beq_refl_pure]; rfl
          have ho : liftOut (eIn, false) = (eIn, false) := by
            dsimp only [liftOut]; rw [he_beq_false_of_snd (by decide : false ≠ true), he_beq_refl]; rfl
          rw [hi, ho]; exact ⟨.refl _, hReachF⟩
        · have hi : invHE (eIn, true) = (eIn, true) := by dsimp only [invHE]; rw [Bool.not_true, Bool.and_false]; rfl
          have ho : liftOut (eIn, true) = (eOut, true) := by dsimp only [liftOut]; rw [he_beq_refl]; rfl
          rw [hi, ho]; exact ⟨hReachT, .refl _⟩
      · have hsfe : sf e = e := by dsimp only [sf]; rw [nat_beq_false_of_ne heOut]; rfl
        show FaceReach D.xs (invHE (sf e, fl)) (e, fl) ∧ FaceReach D.xs (e, fl) (liftOut (sf e, fl))
        rw [hsfe]
        dby_cases heIn : e = eIn
        · rw [heIn]
          cases fl
          · have hi : invHE (eIn, false) = (eOut, false) := by dsimp only [invHE]; rw [nat_beq_refl_pure]; rfl
            have ho : liftOut (eIn, false) = (eIn, false) := by
              dsimp only [liftOut]; rw [he_beq_false_of_snd (by decide : false ≠ true), he_beq_refl]; rfl
            rw [hi, ho]; exact ⟨hReachF, .refl _⟩
          · have hi : invHE (eIn, true) = (eIn, true) := by dsimp only [invHE]; rw [Bool.not_true, Bool.and_false]; rfl
            have ho : liftOut (eIn, true) = (eOut, true) := by dsimp only [liftOut]; rw [he_beq_refl]; rfl
            rw [hi, ho]; exact ⟨.refl _, hReachT⟩
        · have hi : invHE (e, fl) = (e, fl) := by
            dsimp only [invHE]; rw [nat_beq_false_of_ne heIn]; rfl
          have ho : liftOut (e, fl) = (e, fl) := by
            dsimp only [liftOut]; rw [he_beq_false_of_fst heIn, he_beq_false_of_fst heIn]; rfl
          rw [hi, ho]; exact ⟨.refl _, .refl _⟩
  have hFiberLoop : ∀ u ∈ allHalfEdges D'.xs, c' u = true → FaceReach D.xs (liftOut u) (invHE u) := by
    intro u hm hcu
    rcases valid_faceStep_total D' hV' u hm with ⟨v, hsv⟩
    have hvMem : v ∈ allHalfEdges D'.xs := faceStep_mem_allHalfEdges D'.xs u v hsv
    have hcv : c' v = true := (hVal'.1 u hm v hsv).trans hcu
    have hfid : ch'.fId v = ch'.fId u := ch'.step_eq u hm v hsv hcu
    have hReturn := hReachLift hvMem (ch'.distinct_faces v hvMem u hm hcv hcu hfid)
    have hOneStep : FaceReach D.xs (liftOut u) (invHE v) := by
      have huNe : u.1 ≠ eOut := hD'NoOut u hm
      unfold faceStep at hsv
      rw [cwNextInList_subst eOut eIn hNeIO rest hNoInRest hNoOutRest (u.1, !u.2) huNe] at hsv
      cases hcw : cwNextInList rest (invHE (u.1, !u.2)) with
      | none => rw [hcw] at hsv; cases hsv
      | some nxt =>
        rw [hcw] at hsv; cases hsv
        have hnxtRest : nxt ∈ allHalfEdges rest :=
          faceStep_mem_allHalfEdges rest ((invHE (u.1, !u.2)).1, !(invHE (u.1, !u.2)).2) nxt (by
            unfold faceStep; simp only [Bool.not_not]; exact hcw)
        rw [hInvSF nxt hnxtRest]
        have hNotAtX : cwNextAtCrossing x (invHE (u.1, !u.2)) = none := by
          cases hcx : cwNextAtCrossing x (invHE (u.1, !u.2)) with
          | none => rfl
          | some _ =>
            have hfind : ∀ (l : List Crossing) (h : HalfEdge), cwNextInList l h ≠ none →
                ∃ y ∈ l, cwNextAtCrossing y h ≠ none := by
              intro l h
              induction l with
              | nil => intro hc; exact absurd rfl hc
              | cons z r ih =>
                intro hc; unfold cwNextInList at hc
                cases hz : cwNextAtCrossing z h with
                | some _ => exact ⟨z, List.mem_cons_self .., by rw [hz]; intro h'; cases h'⟩
                | none => rw [hz] at hc; rcases ih hc with ⟨y, hy, hny⟩; exact ⟨y, List.mem_cons_of_mem _ hy, hny⟩
            rcases hfind rest _ (by rw [hcw]; intro h; cases h) with ⟨y, hy, hny⟩
            have pullMem : ∀ (l : List Crossing), y ∈ l → ∃ l', ListPerm l (y :: l') := by
              intro l
              induction l with
              | nil => intro h'; cases h'
              | cons z r ih =>
                intro h'; rcases List.mem_cons.mp h' with rfl | hr
                · exact ⟨r, ListPerm.refl _⟩
                · rcases ih hr with ⟨r', hp⟩; exact ⟨z :: r', .trans (.cons z hp) (.swap y z r')⟩
            rcases pullMem rest hy with ⟨rest', hp⟩
            exact absurd (hU_D x y rest' _ (.cons x hp) (by rw [hcx]; intro h; cases h)) hny
        have hfsD : faceStep D.xs ((invHE (u.1, !u.2)).1, !(invHE (u.1, !u.2)).2) = some nxt := by
          unfold faceStep; simp only [Bool.not_not]
          show cwNextInList (x :: rest) (invHE (u.1, !u.2)) = some nxt
          unfold cwNextInList; rw [hNotAtX, hcw]
        rcases u with ⟨e, fl⟩
        have hEqLift : ((invHE (e, !fl)).1, !(invHE (e, !fl)).2) = liftOut (e, fl) := by
          cases fl
          · simp only [Bool.not_false]
            have hi : invHE (e, true) = (e, true) := by dsimp only [invHE]; rw [Bool.not_true, Bool.and_false]; rfl
            rw [hi]; dsimp only [liftOut]
            rw [he_beq_false_of_snd (by decide : false ≠ true)]
            dby_cases he : e = eIn
            · rw [he, he_beq_refl]; rfl
            · rw [he_beq_false_of_fst he]; rfl
          · simp only [Bool.not_true]
            dby_cases he : e = eIn
            · rw [he]
              have hi : invHE (eIn, false) = (eOut, false) := by dsimp only [invHE]; rw [nat_beq_refl_pure]; rfl
              rw [hi]; dsimp only [liftOut]; rw [he_beq_refl]; rfl
            · have hi : invHE (e, false) = (e, false) := by dsimp only [invHE]; rw [nat_beq_false_of_ne he]; rfl
              rw [hi]; dsimp only [liftOut]; rw [he_beq_false_of_fst he, he_beq_false_of_fst he]; rfl
        rw [hEqLift] at hfsD
        exact .step hfsD (.refl _)
    exact hOneStep.trans hReturn
  have hRestGoeritz : ∀ (fIdD : HalfEdge → Nat),
      (∀ h ∈ allHalfEdges rest, fIdD h = ch'.fId (mapHE sf h)) →
      ∀ i j, chartGoeritzList c fIdD rest i j = chartGoeritzList c' ch'.fId D'.xs i j := by
    intro fIdD hfEq i j
    show chartGoeritzList c fIdD rest i j = chartGoeritzList c' ch'.fId (rest.map (Crossing.mapLabels sf)) i j
    rw [← chartGoeritzList_mapLabels_back sf c' ch'.fId rest i j]
    apply chartGoeritzList_congr_black
    intro y hy
    have hMemRest : ∀ h ∈ allHalfEdges [y], h ∈ allHalfEdges rest := fun h hm => mem_allHalfEdges_of_mem_xs hy h hm
    have hNonL : ∀ h ∈ allHalfEdges [y], c h = c' (mapHE sf h) := by
      intro h hm
      have hneL : h.1 ≠ l := freshIn_not_mem_allHalfEdges l rest hFresh h (hMemRest h hm)
      have hneLoop : h ≠ hLoop := fun he => hneL (by rw [he, hLoopFst])
      have hneOpp : h ≠ hOpp := fun he => hneL (by rw [he, hOppEq])
      rw [hcNonLoop h hneLoop]; dsimp only [proj]
      have hf : (h == hOpp) = false := by cases hq : (h == hOpp); rfl; exact absurd (he_eq_of_beq hq) hneOpp
      rw [hf]; rfl
    have hm0 : (ccwHalfEdges y).1 ∈ allHalfEdges [y] := by simp [allHalfEdges]
    have hm1 : (ccwHalfEdges y).2.1 ∈ allHalfEdges [y] := by simp [allHalfEdges]
    have hm2 : (ccwHalfEdges y).2.2.1 ∈ allHalfEdges [y] := by simp [allHalfEdges]
    have hm3 : (ccwHalfEdges y).2.2.2 ∈ allHalfEdges [y] := by simp [allHalfEdges]
    refine ⟨hNonL _ hm0, fun _ => ⟨hfEq _ (hMemRest _ hm0), hfEq _ (hMemRest _ hm2)⟩,
      fun _ => ⟨hfEq _ (hMemRest _ hm1), hfEq _ (hMemRest _ hm3)⟩⟩
  have hRestMu : muTotal ⟨rest⟩ c = muTotal D' c' := by
    show muTotal ⟨rest⟩ c = muTotal ⟨rest.map (Crossing.mapLabels sf)⟩ c'
    rw [← muTotal_mapLabels_back sf c' rest]
    apply muTotal_congr_list
    intro y hy
    have hm : (y.a, false) ∈ allHalfEdges rest :=
      mem_allHalfEdges_of_mem_xs hy _ (by rcases y with ⟨a, b, d1, d2, pos⟩; cases pos <;> simp [allHalfEdges, ccwHalfEdges])
    have hneL : y.a ≠ l := freshIn_not_mem_allHalfEdges l rest hFresh (y.a, false) hm
    have hneLoop : (y.a, false) ≠ hLoop := fun he => hneL (by have := congrArg Prod.fst he; dsimp only at this; rw [this, hLoopFst])
    have hneOpp : (y.a, false) ≠ hOpp := fun he => hneL (by have := congrArg Prod.fst he; dsimp only at this; rw [this, hOppEq])
    rw [hcNonLoop _ hneLoop]; dsimp only [proj]
    have hf : (((y.a, false) : HalfEdge) == hOpp) = false := by cases hq : ((y.a, false) == hOpp); rfl; exact absurd (he_eq_of_beq hq) hneOpp
    rw [hf]; rfl
  cases hcLoop : c hLoop
  ·
    let ch : BlackChart D c := {
      m := ch'.m
      fId := fun h => ch'.fId (proj h)
      lt := fun h hm hch => by
        have hne : h ≠ hLoop := fun he => by rw [he, hcLoop] at hch; cases hch
        rw [hcNonLoop h hne] at hch
        exact ch'.lt (proj h) (hProjMemD' h hm hne) hch
      step_eq := fun a hma b hs hca => by
        have hal : a ≠ hLoop := fun he => by rw [he, hcLoop] at hca; cases hca
        rw [hcNonLoop a hal] at hca
        have ⟨_, hst⟩ := hStepProj a hma hal b hs
        rcases hst with heq | hstep'
        · rw [heq]
        · exact ch'.step_eq (proj a) (hProjMemD' a hma hal) (proj b) hstep' hca
      distinct_faces := fun h₁ hm₁ h₂ hm₂ hc₁ hc₂ hfid => by
        have hne1 : h₁ ≠ hLoop := fun he => by rw [he, hcLoop] at hc₁; cases hc₁
        have hne2 : h₂ ≠ hLoop := fun he => by rw [he, hcLoop] at hc₂; cases hc₂
        rw [hcNonLoop h₁ hne1] at hc₁
        rw [hcNonLoop h₂ hne2] at hc₂
        have hr' := ch'.distinct_faces (proj h₁) (hProjMemD' h₁ hm₁ hne1) (proj h₂) (hProjMemD' h₂ hm₂ hne2) hc₁ hc₂ hfid
        have ⟨_, h1Out⟩ := hFiberInOut h₁ hm₁ hne1
        have ⟨h2In, _⟩ := hFiberInOut h₂ hm₂ hne2
        exact h1Out.trans ((hFiberLoop (proj h₁) (hProjMemD' h₁ hm₁ hne1) hc₁).trans
          ((hReachLift (hProjMemD' h₁ hm₁ hne1) hr').trans h2In))
    }
    have ⟨hMuX, hPairEq⟩ := (hWhiteBlack c ch hVal).1 hcLoop
    refine ⟨c, ch, hVal, ?_⟩
    unfold chartGLSig
    have hMatEq : ∀ i, i < ch'.m → ∀ j, j < ch'.m →
        chartGoeritz D c ch i j = chartGoeritz D' c' ch' i j := by
      intro i _ j _
      show chartGoeritzList c ch.fId (x :: rest) i j = chartGoeritzList c' ch'.fId D'.xs i j
      simp only [chartGoeritzList]
      have hZeroX : crossingMatEntry (chartCrossingPair c ch.fId x).1 (chartCrossingPair c ch.fId x).2 (eta x c) i j = 0 := by
        unfold crossingMatEntry; rw [ite_eq_left hPairEq]
      rw [hZeroX, Int.zero_add]
      apply hRestGoeritz
      intro h hm
      have hneOpp : h ≠ hOpp := fun he => freshIn_not_mem_allHalfEdges l rest hFresh h hm (by rw [he, hOppEq])
      dsimp only [ch, proj]
      have hf : (h == hOpp) = false := by cases hq : (h == hOpp); rfl; exact absurd (he_eq_of_beq hq) hneOpp
      rw [hf]; rfl
    have hMuEq : muTotal D c = muTotal D' c' := by
      show muTotal ⟨x :: rest⟩ c = muTotal D' c'
      rw [muTotal_cons, hMuX, Int.zero_add, hRestMu]
    rw [S.congr_mat ch'.m _ _ (chartGoeritz_sym D c ch) hMatEq, hMuEq]
  ·
    let ch : BlackChart D c := {
      m := ch'.m + 1
      fId := fun h => if h == hLoop then ch'.m else ch'.fId (proj h)
      lt := fun h hm hch => by
        dby_cases hhl : h = hLoop
        · subst hhl; rw [he_beq_refl]; exact Nat.lt_succ_self _
        · have hf : (h == hLoop) = false := by cases hq : (h == hLoop); rfl; exact absurd (he_eq_of_beq hq) hhl
          rw [hf]; simp only [Bool.false_eq_true, ite_false]
          rw [hcNonLoop h hhl] at hch
          exact Nat.lt_succ_of_lt (ch'.lt (proj h) (hProjMemD' h hm hhl) hch)
      step_eq := fun a hma b hs hca => by
        dby_cases hal : a = hLoop
        · subst hal; rw [hLoopFix] at hs; cases hs; rfl
        · have ⟨hbl, hst⟩ := hStepProj a hma hal b hs
          have hfa : (a == hLoop) = false := by cases hq : (a == hLoop); rfl; exact absurd (he_eq_of_beq hq) hal
          have hfb : (b == hLoop) = false := by cases hq : (b == hLoop); rfl; exact absurd (he_eq_of_beq hq) hbl
          rw [hfa, hfb]; simp only [Bool.false_eq_true, ite_false]
          rw [hcNonLoop a hal] at hca
          rcases hst with heq | hstep'
          · rw [heq]
          · exact ch'.step_eq (proj a) (hProjMemD' a hma hal) (proj b) hstep' hca
      distinct_faces := fun h₁ hm₁ h₂ hm₂ hc₁ hc₂ hfid => by
        dby_cases h1l : h₁ = hLoop <;> dby_cases h2l : h₂ = hLoop
        · rw [h1l, h2l]; exact .refl _
        · rw [h1l] at hfid
          have hf2 : (h₂ == hLoop) = false := by cases hq : (h₂ == hLoop); rfl; exact absurd (he_eq_of_beq hq) h2l
          rw [he_beq_refl, hf2] at hfid; simp only [ite_true, Bool.false_eq_true, ite_false] at hfid
          rw [hcNonLoop h₂ h2l] at hc₂
          have hlt := ch'.lt (proj h₂) (hProjMemD' h₂ hm₂ h2l) hc₂
          exact False.elim (by omega)
        · rw [h2l] at hfid
          have hf1 : (h₁ == hLoop) = false := by cases hq : (h₁ == hLoop); rfl; exact absurd (he_eq_of_beq hq) h1l
          rw [hf1, he_beq_refl] at hfid; simp only [ite_true, Bool.false_eq_true, ite_false] at hfid
          rw [hcNonLoop h₁ h1l] at hc₁
          have hlt := ch'.lt (proj h₁) (hProjMemD' h₁ hm₁ h1l) hc₁
          exact False.elim (by omega)
        · have hf1 : (h₁ == hLoop) = false := by cases hq : (h₁ == hLoop); rfl; exact absurd (he_eq_of_beq hq) h1l
          have hf2 : (h₂ == hLoop) = false := by cases hq : (h₂ == hLoop); rfl; exact absurd (he_eq_of_beq hq) h2l
          rw [hf1, hf2] at hfid; simp only [Bool.false_eq_true, ite_false] at hfid
          rw [hcNonLoop h₁ h1l] at hc₁
          rw [hcNonLoop h₂ h2l] at hc₂
          have hr' := ch'.distinct_faces (proj h₁) (hProjMemD' h₁ hm₁ h1l) (proj h₂) (hProjMemD' h₂ hm₂ h2l) hc₁ hc₂ hfid
          have ⟨_, h1Out⟩ := hFiberInOut h₁ hm₁ h1l
          have ⟨h2In, _⟩ := hFiberInOut h₂ hm₂ h2l
          exact h1Out.trans ((hFiberLoop (proj h₁) (hProjMemD' h₁ hm₁ h1l) hc₁).trans
            ((hReachLift (hProjMemD' h₁ hm₁ h1l) hr').trans h2In))
    }
    have ⟨hMuX, hEtaPM, hE, hEMemX, hENeL, hcE, hPairCases⟩ := (hWhiteBlack c ch hVal).2 hcLoop
    refine ⟨c, ch, hVal, ?_⟩
    let A_rest : Mat := chartGoeritzList c ch.fId rest
    have hArestSym : Sym ch'.m A_rest := fun i _ j _ => chartGoeritzList_symm c ch.fId rest i j
    have hNoNRest : ∀ y ∈ rest,
        (chartCrossingPair c ch.fId y).1 ≠ ch'.m ∧ (chartCrossingPair c ch.fId y).2 ≠ ch'.m := by
      intro y hy
      have hcor := valid_coloring_corners D hV c hVal y (List.mem_cons_of_mem x hy)
      have hLtM : ∀ h ∈ allHalfEdges [y], c h = true → ch.fId h ≠ ch'.m := by
        intro h hm hc
        have hmRest : h ∈ allHalfEdges rest := mem_allHalfEdges_of_mem_xs hy h hm
        have hneLoop : h ≠ hLoop := fun he => freshIn_not_mem_allHalfEdges l rest hFresh h hmRest (by rw [he, hLoopFst])
        have hf : (h == hLoop) = false := by cases hq : (h == hLoop); rfl; exact absurd (he_eq_of_beq hq) hneLoop
        show (if (h == hLoop) = true then ch'.m else ch'.fId (proj h)) ≠ ch'.m
        rw [hf]; simp only [Bool.false_eq_true, ite_false]
        rw [hcNonLoop h hneLoop] at hc
        have hlt := ch'.lt (proj h) (hProjMemD' h (by simp only [D, allHalfEdges, List.foldr_cons, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr hmRest)))) hneLoop) hc
        omega
      dsimp only [chartCrossingPair]
      cases hc0 : c (ccwHalfEdges y).1
      · have hc1 : c (ccwHalfEdges y).2.1 = true := by
          have h1 : c (ccwHalfEdges y).1 = !(c (ccwHalfEdges y).2.1) := hcor.1
          rw [hc0] at h1; cases h : c (ccwHalfEdges y).2.1; rw [h] at h1; cases h1; rfl
        have hc3 : c (ccwHalfEdges y).2.2.2 = true := hcor.2.2.symm.trans hc1
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨hLtM _ (by simp [allHalfEdges]) hc1, hLtM _ (by simp [allHalfEdges]) hc3⟩
      · have hc2 : c (ccwHalfEdges y).2.2.1 = true := hcor.2.1.symm.trans hc0
        simp only [ite_true]
        exact ⟨hLtM _ (by simp [allHalfEdges]) hc0, hLtM _ (by simp [allHalfEdges]) hc2⟩
    have ⟨hZeroR, hZeroC⟩ := chartGoeritzList_zero_row_col c ch.fId ch'.m rest hNoNRest
    have hEMemD : hE ∈ allHalfEdges D.xs := mem_allHalfEdges_of_mem_xs (List.mem_cons_self ..) hE hEMemX
    have hENeLoop : hE ≠ hLoop := fun he => hENeL (by rw [he, hLoopFst])
    have hkLt : ch.fId hE < ch'.m := by
      have hf : (hE == hLoop) = false := by cases hq : (hE == hLoop); rfl; exact absurd (he_eq_of_beq hq) hENeLoop
      show (if (hE == hLoop) = true then ch'.m else ch'.fId (proj hE)) < ch'.m
      rw [hf]; simp only [Bool.false_eq_true, ite_false]
      rw [hcNonLoop hE hENeLoop] at hcE
      exact ch'.lt (proj hE) (hProjMemD' hE hEMemD hENeLoop) hcE
    have hLoopId : ch.fId hLoop = ch'.m := by
      show (if (hLoop == hLoop) = true then ch'.m else _) = ch'.m; rw [he_beq_refl]; rfl
    let u : Nat → Int := fun a => (if a = ch'.m then 1 else 0) - (if a = ch.fId hE then 1 else 0)
    have hMatMatch : ∀ i, i < ch'.m + 1 → ∀ j, j < ch'.m + 1 →
        chartGoeritz D c ch i j = A_rest i j + eta x c * u i * u j := by
      intro i _ j _
      show chartGoeritzList c ch.fId (x :: rest) i j = A_rest i j + eta x c * u i * u j
      simp only [chartGoeritzList]
      rcases hPairCases with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · rw [hp1, hp2, hLoopId, crossingMatEntry_as_rank1]
        show eta x c * (u i * u j) + A_rest i j = A_rest i j + eta x c * u i * u j
        rw [Int.mul_assoc]; omega
      · rw [hp1, hp2, hLoopId, crossingMatEntry_swap_pair, crossingMatEntry_as_rank1]
        show eta x c * (u i * u j) + A_rest i j = A_rest i j + eta x c * u i * u j
        rw [Int.mul_assoc]; omega
    have hElim := sig_r1_leaf_elimination S ch'.m (ch.fId hE) (eta x c) A_rest hkLt hArestSym hZeroR hZeroC
    have hRestEqD' : ∀ i, i < ch'.m → ∀ j, j < ch'.m → A_rest i j = chartGoeritz D' c' ch' i j := by
      intro i _ j _
      apply hRestGoeritz
      intro h hm
      have hneL : h.1 ≠ l := freshIn_not_mem_allHalfEdges l rest hFresh h hm
      have hneLoop : h ≠ hLoop := fun he => hneL (by rw [he, hLoopFst])
      have hneOpp : h ≠ hOpp := fun he => hneL (by rw [he, hOppEq])
      have hf1 : (h == hLoop) = false := by cases hq : (h == hLoop); rfl; exact absurd (he_eq_of_beq hq) hneLoop
      have hf2 : (h == hOpp) = false := by cases hq : (h == hOpp); rfl; exact absurd (he_eq_of_beq hq) hneOpp
      show (if (h == hLoop) = true then ch'.m else ch'.fId (if (h == hOpp) = true then hOppTgt else mapHE sf h)) = _
      rw [hf1, hf2]; rfl
    have hSignEta : signInt (eta x c) = eta x c := by
      rcases hEtaPM with h | h <;> rw [h] <;> rfl
    unfold chartGLSig
    rw [show ch.m = ch'.m + 1 from rfl,
      S.congr_mat (ch'.m + 1) _ _ (chartGoeritz_sym D c ch) hMatMatch,
      hElim, S.congr_mat ch'.m A_rest (chartGoeritz D' c' ch') hArestSym hRestEqD', hSignEta]
    show (S.matSig ch'.m (chartGoeritz D' c' ch') + eta x c) - muTotal ⟨x :: rest⟩ c =
      S.matSig ch'.m (chartGoeritz D' c' ch') - muTotal D' c'
    rw [muTotal_cons, hMuX, hRestMu]; omega

/-! ### 4.5 Full `r2_cons` Local Structure & Algebraic Cancellation (All 8 `IsR2Bigon` Cases!) -/

/-- The 8 canonical `IsR2Bigon` crossing pairs indexed by `(uFwd, oFwd, p1 : Bool)`. -/
def r2Pair (eu eo u1 u2 o1 o2 : Nat) (uFwd oFwd p1 : Bool) : Crossing × Crossing :=
  (Crossing.mkIO (if uFwd then u1 else eu) (if uFwd then eu else u2)
                 (if oFwd then o1 else eo) (if oFwd then eo else o2) p1,
   Crossing.mkIO (if uFwd then eu else u1) (if uFwd then u2 else eu)
                 (if oFwd then eo else o1) (if oFwd then o2 else eo) (!p1))

theorem crossing_eq_mkIO (x : Crossing) :
    x = Crossing.mkIO x.inUnder x.outUnder x.inOver x.outOver x.pos := by
  rcases x with ⟨a, b, c, d, pos⟩
  cases pos <;> rfl

/-- Every `IsR2Bigon` pair equals `r2Pair` for one of the 8 boolean tuples `(uFwd, oFwd, p1)`. -/
theorem isR2Bigon_eq_r2Pair {x1 x2 : Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2) :
    ∃ uFwd oFwd p1 : Bool, (x1, x2) = r2Pair eu eo u1 u2 o1 o2 uFwd oFwd p1 := by
  rcases hBig with ⟨_, hPos, hU, hO, _, _⟩
  have hx1 := crossing_eq_mkIO x1
  have hx2 := crossing_eq_mkIO x2
  have hp2 : x2.pos = !x1.pos := by rw [hPos]; cases x2.pos <;> rfl
  rcases hU with ⟨hu1, hu2, hu3, hu4⟩ | ⟨hu1, hu2, hu3, hu4⟩ <;>
  rcases hO with ⟨ho1, ho2, ho3, ho4⟩ | ⟨ho1, ho2, ho3, ho4⟩
  · refine ⟨true, true, x1.pos, ?_⟩
    unfold r2Pair; simp only [ite_true]
    rw [hx1, hx2, hu1, hu2, hu3, hu4, ho1, ho2, ho3, ho4, hp2]; cases x1.pos <;> rfl
  · refine ⟨true, false, x1.pos, ?_⟩
    unfold r2Pair; simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [hx1, hx2, hu1, hu2, hu3, hu4, ho1, ho2, ho3, ho4, hp2]; cases x1.pos <;> rfl
  · refine ⟨false, true, x1.pos, ?_⟩
    unfold r2Pair; simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [hx1, hx2, hu1, hu2, hu3, hu4, ho1, ho2, ho3, ho4, hp2]; cases x1.pos <;> rfl
  · refine ⟨false, false, x1.pos, ?_⟩
    unfold r2Pair; simp only [Bool.false_eq_true, ite_false]
    rw [hx1, hx2, hu1, hu2, hu3, hu4, ho1, ho2, ho3, ho4, hp2]; cases x1.pos <;> rfl

theorem crossingMatEntry_cancel_neg (b1 b2 : Nat) (eSign : Int) (i j : Nat) :
    crossingMatEntry b1 b2 eSign i j + crossingMatEntry b1 b2 (-eSign) i j = 0 := by
  rw [crossingMatEntry_as_rank1, crossingMatEntry_as_rank1, Int.neg_mul]; omega

/-- **THEOREM (Complete Local 2-Gon Structure & Algebraic Cancellation for ALL 8 `IsR2Bigon` Cases):**
    For EVERY valid diagram `D = ⟨x1 :: x2 :: rest⟩` satisfying `IsR2Bigon x1 x2 eu eo u1 u2 o1 o2`,
    and ANY valid coloring `c` and `BlackChart D c`:
    1. Exact 2-gon face cycle `faceStep D.xs hB1 = some hB2 ∧ faceStep D.xs hB2 = some hB1`
       with `hB1.1 = eu, hB2.1 = eo`;
    2. Exact opposite signs & $\mu$ cancellation: `eta x2 c = -(eta x1 c)` and `muTerm x1 c + muTerm x2 c = 0`;
    3. **White 2-gon (`c hB1 = false`):** `x1` and `x2` cancel entry-for-entry in `chartGoeritz`;
    4. **Black 2-gon (`c hB1 = true`):** `x1` and `x2` bridge `(b0, b1)` and `(b0, b2)` with opposite signs
       `+ε, -ε` (`ε = eta x1 c ∈ {+1, -1}`), matching `sig_r2_black_bigon_elimination` verbatim! -/
theorem r2_bigon_local_structure {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c)
    (hVal : ColoringValid ⟨x1 :: x2 :: rest⟩ c) :
    ∃ hB1 hB2 : HalfEdge,
      hB1.1 = eu ∧ hB2.1 = eo ∧
      hB1 ∈ allHalfEdges (x1 :: x2 :: rest) ∧ hB2 ∈ allHalfEdges (x1 :: x2 :: rest) ∧
      faceStep (x1 :: x2 :: rest) hB1 = some hB2 ∧
      faceStep (x1 :: x2 :: rest) hB2 = some hB1 ∧
      eta x2 c = -(eta x1 c) ∧ (eta x1 c = 1 ∨ eta x1 c = -1) ∧
      muTerm x1 c + muTerm x2 c = 0 ∧
      (c hB1 = false → ∀ i j,
        crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
        crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j = 0) ∧
      (c hB1 = true →
        ∃ hE1 hE2 : HalfEdge,
          hE1 ∈ allHalfEdges (x1 :: x2 :: rest) ∧ hE2 ∈ allHalfEdges (x1 :: x2 :: rest) ∧
          hE1.1 ≠ eu ∧ hE1.1 ≠ eo ∧ hE2.1 ≠ eu ∧ hE2.1 ≠ eo ∧
          c hE1 = true ∧ c hE2 = true ∧
          ∀ i j,
            let b0 := ch.fId hB1
            let b1 := ch.fId hE1
            let b2 := ch.fId hE2
            let ε := eta x1 c
            let v1 : Nat → Int := fun a => (if a = b0 then 1 else 0) - (if a = b1 then 1 else 0)
            let v2 : Nat → Int := fun a => (if a = b0 then 1 else 0) - (if a = b2 then 1 else 0)
            crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
            crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
              ε * v1 i * v1 j + (-ε) * v2 i * v2 j) := by
  have hNeEUO : eu ≠ eo := hBig.1
  rcases isR2Bigon_eq_r2Pair hBig with ⟨uFwd, oFwd, p1, hPair⟩
  have ⟨hni, hno, _⟩ := valid_nodup_in_out hV
  have hst1 := valid_faceStep_ccw ⟨x1 :: x2 :: rest⟩ hV x1 (List.mem_cons_self ..)
  have hst2 := valid_faceStep_ccw ⟨x1 :: x2 :: rest⟩ hV x2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hcor1 := valid_coloring_corners ⟨x1 :: x2 :: rest⟩ hV c hVal x1 (List.mem_cons_self ..)
  have hcor2 := valid_coloring_corners ⟨x1 :: x2 :: rest⟩ hV c hVal x2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hEtaMuOpp : ∀ (y1 y2 : Crossing),
      y2.pos = !y1.pos → c (y1.a, false) = !(c (y2.a, false)) →
      eta y2 c = -(eta y1 c) ∧ (eta y1 c = 1 ∨ eta y1 c = -1) ∧ muTerm y1 c + muTerm y2 c = 0 := by
    intro ⟨a1, b1, c1, d1, q1⟩ ⟨a2, b2, c2, d2, q2⟩ hq hopp
    dsimp only at hq hopp; subst hq
    unfold eta muTerm; dsimp only; rw [hopp]
    cases q1 <;> cases c (a2, false) <;> decide
  have hBlackMatch : ∀ (p1a p1b p2a p2b b0 b1 b2 : Nat) (e1 e2 : Int),
      e2 = -e1 →
      ((p1a = b0 ∧ p1b = b1) ∨ (p1a = b1 ∧ p1b = b0)) →
      ((p2a = b0 ∧ p2b = b2) ∨ (p2a = b2 ∧ p2b = b0)) →
      ∀ i j,
        crossingMatEntry p1a p1b e1 i j + crossingMatEntry p2a p2b e2 i j =
          e1 * (((if i = b0 then (1 : Int) else 0) - (if i = b1 then 1 else 0))) *
               (((if j = b0 then 1 else 0) - (if j = b1 then 1 else 0))) +
          (-e1) * (((if i = b0 then 1 else 0) - (if i = b2 then 1 else 0))) *
                  (((if j = b0 then 1 else 0) - (if j = b2 then 1 else 0))) := by
    intro p1a p1b p2a p2b b0 b1 b2 e1 e2 he2 hp1 hp2 i j
    subst he2
    have h1 : crossingMatEntry p1a p1b e1 i j =
        e1 * (((if i = b0 then (1 : Int) else 0) - (if i = b1 then 1 else 0))) *
             (((if j = b0 then 1 else 0) - (if j = b1 then 1 else 0))) := by
      rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [crossingMatEntry_as_rank1, Int.mul_assoc]
      · rw [crossingMatEntry_swap_pair, crossingMatEntry_as_rank1, Int.mul_assoc]
    have h2 : crossingMatEntry p2a p2b (-e1) i j =
        (-e1) * (((if i = b0 then (1 : Int) else 0) - (if i = b2 then 1 else 0))) *
                (((if j = b0 then 1 else 0) - (if j = b2 then 1 else 0))) := by
      rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [crossingMatEntry_as_rank1, Int.mul_assoc]
      · rw [crossingMatEntry_swap_pair, crossingMatEntry_as_rank1, Int.mul_assoc]
    rw [h1, h2]
  have hWhiteCancel : ∀ (p1a p1b p2a p2b : Nat) (e1 e2 : Int),
      e2 = -e1 → ((p1a = p2a ∧ p1b = p2b) ∨ (p1a = p2b ∧ p1b = p2a)) →
      ∀ i j, crossingMatEntry p1a p1b e1 i j + crossingMatEntry p2a p2b e2 i j = 0 := by
    intro p1a p1b p2a p2b e1 e2 he2 hp i j
    subst he2
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact crossingMatEntry_cancel_neg p1a p1b e1 i j
    · have hsw := crossingMatEntry_swap_pair p1a p1b (-e1) i j
      rw [hsw]
      exact crossingMatEntry_cancel_neg p1a p1b e1 i j
  have hMem1 : ∀ h ∈ allHalfEdges [x1], h ∈ allHalfEdges (x1 :: x2 :: rest) := fun h hm =>
    mem_allHalfEdges_of_mem_xs (List.mem_cons_self ..) h hm
  have hMem2 : ∀ h ∈ allHalfEdges [x2], h ∈ allHalfEdges (x1 :: x2 :: rest) := fun h hm =>
    mem_allHalfEdges_of_mem_xs (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h hm
  have hInNe : ∀ a b c d : Nat, ∀ l : List Nat,
      nodupNat (a :: b :: c :: d :: l) = true →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro a b c d l hnd
    have ⟨h1, r1⟩ := (nodupNat_cons_iff a _).mp hnd
    have ⟨h2, r2⟩ := (nodupNat_cons_iff b _).mp r1
    have ⟨h3, _⟩ := (nodupNat_cons_iff c _).mp r2
    refine ⟨fun h => h1 (h ▸ List.mem_cons_self ..),
            fun h => h1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)),
            fun h => h1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
            fun h => h2 (h ▸ List.mem_cons_self ..),
            fun h => h2 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)),
            fun h => h3 (h ▸ List.mem_cons_self ..)⟩
  have hNeSolve : ∀ a b c d : Nat, ∀ l : List Nat,
      nodupNat (a :: b :: c :: d :: l) = true →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := hInNe
  cases uFwd <;> cases oFwd <;> cases p1 <;>
    simp only [r2Pair, Crossing.mkIO, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
      Prod.mk.injEq] at hPair <;>
    rcases hPair with ⟨rfl, rfl⟩ <;>
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at hst1 hst2 hcor1 hcor2 <;>
    simp only [inArcs, outArcs, List.foldr_cons, Crossing.inUnder, Crossing.inOver, Crossing.outUnder,
      Crossing.outOver, Bool.false_eq_true, ite_false, ite_true] at hni hno
  ·
    have hDIn := hInNe _ _ _ _ _ hni
    have hDOut := hInNe _ _ _ _ _ hno
    have hB1Mem : (eu, false) ∈ allHalfEdges _ := hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hB2Mem : (eo, true) ∈ allHalfEdges _ := hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hcolB : c (eo, true) = c (eu, false) := hVal.1 _ hB1Mem _ hst2.2.1
    have hopp : c (eu, false) = !(c (u1, false)) := by
      have h1 := hcor2.1; rw [hcolB] at h1; exact bool_flip_symm h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp ⟨eu, eo, u2, o2, false⟩ ⟨u1, eo, eu, o1, true⟩ rfl hopp
    refine ⟨(eu, false), (eo, true), rfl, rfl, hB1Mem, hB2Mem, hst2.2.1, hst1.1, he2, he1pm, hmu, ?_, ?_⟩
    · intro hW
      have hc20 : c (u1, false) = true := by rw [hW] at hopp; cases h : c (u1, false); rw [h] at hopp; cases hopp; rfl
      have hcp1 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o2, false⟩ = (ch.fId (eo, false), ch.fId (o2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hW]
      have hcp2 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o1, true⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc20]
      rw [hcp1, hcp2]
      have hcEoF : c (eo, false) = true := by
        have h1 := hcor1.1; rw [hW] at h1; cases h : c (eo, false); rw [h] at h1; cases h1; rfl
      have hcEuT : c (eu, true) = true := hcor2.2.1.symm.trans hc20
      have hf1 : ch.fId (u1, false) = ch.fId (eo, false) := ch.step_eq _ (hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst2.1 hcEoF
      have hf2 : ch.fId (o2, true) = ch.fId (eu, true) := ch.step_eq _ (hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst1.2.2.2 hcEuT
      exact hWhiteCancel _ _ _ _ _ _ he2 (Or.inl ⟨hf1.symm, hf2⟩)
    · intro hB
      have hc20 : c (u1, false) = false := by rw [hB] at hopp; cases h : c (u1, false); rfl; rw [h] at hopp; cases hopp
      have hcU2 : c (u2, true) = true := hcor1.2.1.symm.trans hB
      have hcO1 : c (o1, false) = true := by
        have h1 := hcor2.1; rw [hc20, hcor2.2.2] at h1; cases h : c (o1, false); rw [h] at h1; cases h1; rfl
      have hfB : ch.fId (eo, true) = ch.fId (eu, false) := ch.step_eq _ hB1Mem _ hst2.2.1 hB
      refine ⟨(u2, true), (o1, false), hMem1 _ (by simp [allHalfEdges, ccwHalfEdges]), hMem2 _ (by simp [allHalfEdges, ccwHalfEdges]),
        hDOut.2.1, hDOut.2.2.1, hDIn.2.2.1.symm, hDIn.2.2.2.2.1.symm, hcU2, hcO1, ?_⟩
      intro i j
      have hcp1 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o2, false⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hB, ite_true]
      have hcp2 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o1, true⟩ = (ch.fId (eo, true), ch.fId (o1, false)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc20, Bool.false_eq_true, ite_false]
      rw [hcp1, hcp2]
      exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨hfB, rfl⟩) i j
  ·
    have hDIn := hInNe _ _ _ _ _ hni
    have hDOut := hInNe _ _ _ _ _ hno
    have hB1Mem : (eu, true) ∈ allHalfEdges _ := hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hB2Mem : (eo, false) ∈ allHalfEdges _ := hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hcolB : c (eo, false) = c (eu, true) := hVal.1 _ hB1Mem _ hst1.2.2.2
    have hopp : c (eu, false) = !(c (u1, false)) := by
      have h1 := hcor1.1; rw [hcor1.2.2, hcolB, ← hcor2.2.1] at h1; exact h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp ⟨eu, o2, u2, eo, true⟩ ⟨u1, o1, eu, eo, false⟩ rfl hopp
    refine ⟨(eu, true), (eo, false), rfl, rfl, hB1Mem, hB2Mem, hst1.2.2.2, hst2.2.2.1, he2, he1pm, hmu, ?_, ?_⟩
    · intro hW
      have hc10 : c (eu, false) = true := by
        have h1 := hcor1.1; rw [hcor1.2.2, hcolB, hW] at h1; exact h1
      have hc20 : c (u1, false) = false := hcor2.2.1.trans hW
      have hcp1 : chartCrossingPair c ch.fId ⟨eu, o2, u2, eo, true⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc10]
      have hcp2 : chartCrossingPair c ch.fId ⟨u1, o1, eu, eo, false⟩ = (ch.fId (o1, false), ch.fId (eo, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc20]
      rw [hcp1, hcp2]
      have hcEoT : c (eo, true) = true := by
        have h1 := hcor2.1; rw [hc20, hcor2.2.2] at h1; cases h : c (eo, true); rw [h] at h1; cases h1; rfl
      have hf1 : ch.fId (o1, false) = ch.fId (eu, false) := ch.step_eq _ (hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst2.2.1 hc10
      have hf2 : ch.fId (u2, true) = ch.fId (eo, true) := ch.step_eq _ (hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst1.2.2.1 hcEoT
      exact hWhiteCancel _ _ _ _ _ _ he2 (Or.inl ⟨hf1.symm, hf2⟩)
    · intro hB
      have hc10 : c (eu, false) = false := by
        have h1 := hcor1.1; rw [hcor1.2.2, hcolB, hB] at h1; exact h1
      have hc20 : c (u1, false) = true := hcor2.2.1.trans hB
      have hcO2 : c (o2, true) = true := hcor1.2.2.trans (hcolB.trans hB)
      have hfB : ch.fId (eo, false) = ch.fId (eu, true) := ch.step_eq _ hB1Mem _ hst1.2.2.2 hB
      refine ⟨(o2, true), (u1, false), hMem1 _ (by simp [allHalfEdges, ccwHalfEdges]), hMem2 _ (by simp [allHalfEdges, ccwHalfEdges]),
        hDOut.2.2.2.1, hDOut.2.2.2.2.1, hDIn.2.1.symm, hDIn.2.2.2.1.symm, hcO2, hc20, ?_⟩
      intro i j
      have hcp1 : chartCrossingPair c ch.fId ⟨eu, o2, u2, eo, true⟩ = (ch.fId (o2, true), ch.fId (eo, false)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc10, Bool.false_eq_true, ite_false]
      have hcp2 : chartCrossingPair c ch.fId ⟨u1, o1, eu, eo, false⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc20, ite_true]
      rw [hcp1, hcp2]
      exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inr ⟨rfl, hfB⟩) (Or.inr ⟨rfl, rfl⟩) i j
  ·
    have hDIn := hInNe _ _ _ _ _ hni
    have hDOut := hInNe _ _ _ _ _ hno
    have hB1Mem : (eu, true) ∈ allHalfEdges _ := hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hB2Mem : (eo, true) ∈ allHalfEdges _ := hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hcolB : c (eo, true) = c (eu, true) := hVal.1 _ hB1Mem _ hst1.2.2.2
    have hopp : c (eu, false) = !(c (u1, false)) := by
      have h1 := hcor1.1; rw [hcor1.2.2, hcolB, ← hcor2.2.1] at h1; exact h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp ⟨eu, o1, u2, eo, false⟩ ⟨u1, o2, eu, eo, true⟩ rfl hopp
    refine ⟨(eu, true), (eo, true), rfl, rfl, hB1Mem, hB2Mem, hst1.2.2.2, hst2.2.2.1, he2, he1pm, hmu, ?_, ?_⟩
    · intro hW
      have hc10 : c (eu, false) = true := by
        have h1 := hcor1.1; rw [hcor1.2.2, hcolB, hW] at h1; exact h1
      have hc20 : c (u1, false) = false := hcor2.2.1.trans hW
      have hcp1 : chartCrossingPair c ch.fId ⟨eu, o1, u2, eo, false⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc10, ite_true]
      have hcp2 : chartCrossingPair c ch.fId ⟨u1, o2, eu, eo, true⟩ = (ch.fId (o2, true), ch.fId (eo, false)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc20, Bool.false_eq_true, ite_false]
      rw [hcp1, hcp2]
      have hcEoF : c (eo, false) = true := by
        have h1 := hcor2.1; rw [hc20, hcor2.2.2] at h1; cases h : c (eo, false); rw [h] at h1; cases h1; rfl
      have hf1 : ch.fId (o2, true) = ch.fId (eu, false) := ch.step_eq _ (hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst2.2.1 hc10
      have hf2 : ch.fId (u2, true) = ch.fId (eo, false) := ch.step_eq _ (hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst1.2.2.1 hcEoF
      exact hWhiteCancel _ _ _ _ _ _ he2 (Or.inl ⟨hf1.symm, hf2⟩)
    · intro hB
      have hc10 : c (eu, false) = false := by
        have h1 := hcor1.1; rw [hcor1.2.2, hcolB, hB] at h1; exact h1
      have hc20 : c (u1, false) = true := hcor2.2.1.trans hB
      have hcO1 : c (o1, false) = true := hcor1.2.2.trans (hcolB.trans hB)
      have hfB : ch.fId (eo, true) = ch.fId (eu, true) := ch.step_eq _ hB1Mem _ hst1.2.2.2 hB
      refine ⟨(o1, false), (u1, false), hMem1 _ (by simp [allHalfEdges, ccwHalfEdges]), hMem2 _ (by simp [allHalfEdges, ccwHalfEdges]),
        hDIn.1.symm, hDIn.2.2.2.2.1, hDIn.2.1.symm, hDIn.2.2.2.2.2, hcO1, hc20, ?_⟩
      intro i j
      have hcp1 : chartCrossingPair c ch.fId ⟨eu, o1, u2, eo, false⟩ = (ch.fId (o1, false), ch.fId (eo, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc10]
      have hcp2 : chartCrossingPair c ch.fId ⟨u1, o2, eu, eo, true⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc20]
      rw [hcp1, hcp2]
      exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inr ⟨rfl, hfB⟩) (Or.inr ⟨rfl, rfl⟩) i j
  ·
    have hDIn := hInNe _ _ _ _ _ hni
    have hDOut := hInNe _ _ _ _ _ hno
    have hB1Mem : (eu, false) ∈ allHalfEdges _ := hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hB2Mem : (eo, false) ∈ allHalfEdges _ := hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hcolB : c (eo, false) = c (eu, false) := hVal.1 _ hB1Mem _ hst2.2.1
    have hopp : c (eu, false) = !(c (u1, false)) := by
      have h1 := hcor2.1; rw [hcolB] at h1; exact bool_flip_symm h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp ⟨eu, eo, u2, o1, true⟩ ⟨u1, eo, eu, o2, false⟩ rfl hopp
    refine ⟨(eu, false), (eo, false), rfl, rfl, hB1Mem, hB2Mem, hst2.2.1, hst1.1, he2, he1pm, hmu, ?_, ?_⟩
    · intro hW
      have hc20 : c (u1, false) = true := by rw [hW] at hopp; cases h : c (u1, false); rw [h] at hopp; cases hopp; rfl
      have hcp1 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o1, true⟩ = (ch.fId (eo, true), ch.fId (o1, false)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hW, Bool.false_eq_true, ite_false]
      have hcp2 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o2, false⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc20, ite_true]
      rw [hcp1, hcp2]
      have hcEoT : c (eo, true) = true := by
        have h1 := hcor1.1; rw [hW] at h1; cases h : c (eo, true); rw [h] at h1; cases h1; rfl
      have hcEuT : c (eu, true) = true := hcor2.2.1.symm.trans hc20
      have hf1 : ch.fId (u1, false) = ch.fId (eo, true) := ch.step_eq _ (hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst2.1 hcEoT
      have hf2 : ch.fId (o1, false) = ch.fId (eu, true) := ch.step_eq _ (hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst1.2.2.2 hcEuT
      exact hWhiteCancel _ _ _ _ _ _ he2 (Or.inl ⟨hf1.symm, hf2⟩)
    · intro hB
      have hc20 : c (u1, false) = false := by rw [hB] at hopp; cases h : c (u1, false); rfl; rw [h] at hopp; cases hopp
      have hcU2 : c (u2, true) = true := hcor1.2.1.symm.trans hB
      have hcO2 : c (o2, true) = true := by
        have h1 := hcor2.1; rw [hc20, hcor2.2.2] at h1; cases h : c (o2, true); rw [h] at h1; cases h1; rfl
      have hfB : ch.fId (eo, false) = ch.fId (eu, false) := ch.step_eq _ hB1Mem _ hst2.2.1 hB
      refine ⟨(u2, true), (o2, true), hMem1 _ (by simp [allHalfEdges, ccwHalfEdges]), hMem2 _ (by simp [allHalfEdges, ccwHalfEdges]),
        hDOut.2.1, hDOut.1, hDOut.2.2.2.2.2.symm, hDOut.2.2.2.2.1.symm, hcU2, hcO2, ?_⟩
      intro i j
      have hcp1 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o1, true⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hB]
      have hcp2 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o2, false⟩ = (ch.fId (eo, false), ch.fId (o2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc20]
      rw [hcp1, hcp2]
      exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨hfB, rfl⟩) i j
  ·
    have hDIn := hInNe _ _ _ _ _ hni
    have hDOut := hInNe _ _ _ _ _ hno
    have hB1Mem : (eu, false) ∈ allHalfEdges _ := hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hB2Mem : (eo, false) ∈ allHalfEdges _ := hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hcolB : c (eo, false) = c (eu, false) := hVal.1 _ hB1Mem _ hst1.2.1
    have hopp : c (u1, false) = !(c (eu, false)) := by
      have h1 := hcor1.1; rw [hcolB] at h1; exact h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp ⟨u1, eo, eu, o2, false⟩ ⟨eu, eo, u2, o1, true⟩ rfl hopp
    refine ⟨(eu, false), (eo, false), rfl, rfl, hB1Mem, hB2Mem, hst1.2.1, hst2.1, he2, he1pm, hmu, ?_, ?_⟩
    · intro hW
      have hc10 : c (u1, false) = true := by rw [hopp, hW]; rfl
      have hcp1 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o2, false⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc10, ite_true]
      have hcp2 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o1, true⟩ = (ch.fId (eo, true), ch.fId (o1, false)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hW, Bool.false_eq_true, ite_false]
      rw [hcp1, hcp2]
      have hcEoT : c (eo, true) = true := by
        have h1 := hcor2.1; rw [hW] at h1; cases h : c (eo, true); rw [h] at h1; cases h1; rfl
      have hcEuT : c (eu, true) = true := hcor1.2.1.symm.trans hc10
      have hf1 : ch.fId (u1, false) = ch.fId (eo, true) := ch.step_eq _ (hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst1.1 hcEoT
      have hf2 : ch.fId (o1, false) = ch.fId (eu, true) := ch.step_eq _ (hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst2.2.2.2 hcEuT
      exact hWhiteCancel _ _ _ _ _ _ he2 (Or.inl ⟨hf1, hf2.symm⟩)
    · intro hB
      have hc10 : c (u1, false) = false := by rw [hopp, hB]; rfl
      have hcO2 : c (o2, true) = true := by
        have h1 := hcor1.1; rw [hc10, hcor1.2.2] at h1; cases h : c (o2, true); rw [h] at h1; cases h1; rfl
      have hcU2 : c (u2, true) = true := hcor2.2.1.symm.trans hB
      have hfB : ch.fId (eo, false) = ch.fId (eu, false) := ch.step_eq _ hB1Mem _ hst1.2.1 hB
      refine ⟨(o2, true), (u2, true), hMem1 _ (by simp [allHalfEdges, ccwHalfEdges]), hMem2 _ (by simp [allHalfEdges, ccwHalfEdges]),
        hDOut.1.symm, hDOut.2.2.2.2.1, hDOut.2.1.symm, hDOut.2.2.2.2.2, hcO2, hcU2, ?_⟩
      intro i j
      have hcp1 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o2, false⟩ = (ch.fId (eo, false), ch.fId (o2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc10]
      have hcp2 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o1, true⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hB]
      rw [hcp1, hcp2]
      exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inl ⟨hfB, rfl⟩) (Or.inl ⟨rfl, rfl⟩) i j
  ·
    have hDIn := hInNe _ _ _ _ _ hni
    have hDOut := hInNe _ _ _ _ _ hno
    have hB1Mem : (eu, true) ∈ allHalfEdges _ := hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hB2Mem : (eo, true) ∈ allHalfEdges _ := hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hcolB : c (eo, true) = c (eu, true) := hVal.1 _ hB1Mem _ hst2.2.2.2
    have hopp : c (u1, false) = !(c (eu, false)) := by
      have h1 := hcor2.1; rw [hcor2.2.2, hcolB, ← hcor1.2.1] at h1; exact bool_flip_symm h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp ⟨u1, o2, eu, eo, true⟩ ⟨eu, o1, u2, eo, false⟩ rfl hopp
    refine ⟨(eu, true), (eo, true), rfl, rfl, hB1Mem, hB2Mem, hst2.2.2.2, hst1.2.2.1, he2, he1pm, hmu, ?_, ?_⟩
    · intro hW
      have hc10 : c (u1, false) = false := hcor1.2.1.trans hW
      have hc20 : c (eu, false) = true := by rw [hc10] at hopp; cases h : c (eu, false); rw [h] at hopp; cases hopp; rfl
      have hcp1 : chartCrossingPair c ch.fId ⟨u1, o2, eu, eo, true⟩ = (ch.fId (o2, true), ch.fId (eo, false)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc10, Bool.false_eq_true, ite_false]
      have hcp2 : chartCrossingPair c ch.fId ⟨eu, o1, u2, eo, false⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc20, ite_true]
      rw [hcp1, hcp2]
      have hcEoF : c (eo, false) = true := by
        have h1 := hcor1.1; rw [hc10, hcor1.2.2] at h1; cases h : c (eo, false); rw [h] at h1; cases h1; rfl
      have hf1 : ch.fId (o2, true) = ch.fId (eu, false) := ch.step_eq _ (hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst1.2.1 hc20
      have hf2 : ch.fId (u2, true) = ch.fId (eo, false) := ch.step_eq _ (hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst2.2.2.1 hcEoF
      exact hWhiteCancel _ _ _ _ _ _ he2 (Or.inl ⟨hf1, hf2.symm⟩)
    · intro hB
      have hc10 : c (u1, false) = true := hcor1.2.1.trans hB
      have hc20 : c (eu, false) = false := by rw [hc10] at hopp; cases h : c (eu, false); rfl; rw [h] at hopp; cases hopp
      have hcO1 : c (o1, false) = true := hcor2.2.2.trans (hcolB.trans hB)
      have hfB : ch.fId (eo, true) = ch.fId (eu, true) := ch.step_eq _ hB1Mem _ hst2.2.2.2 hB
      refine ⟨(u1, false), (o1, false), hMem1 _ (by simp [allHalfEdges, ccwHalfEdges]), hMem2 _ (by simp [allHalfEdges, ccwHalfEdges]),
        hDIn.2.1, hDIn.1, hDIn.2.2.2.2.2.symm, hDIn.2.2.2.2.1.symm, hc10, hcO1, ?_⟩
      intro i j
      have hcp1 : chartCrossingPair c ch.fId ⟨u1, o2, eu, eo, true⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc10]
      have hcp2 : chartCrossingPair c ch.fId ⟨eu, o1, u2, eo, false⟩ = (ch.fId (o1, false), ch.fId (eo, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc20]
      rw [hcp1, hcp2]
      exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, hfB⟩) i j
  ·
    have hDIn := hInNe _ _ _ _ _ hni
    have hDOut := hInNe _ _ _ _ _ hno
    have hB1Mem : (eu, true) ∈ allHalfEdges _ := hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hB2Mem : (eo, false) ∈ allHalfEdges _ := hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hcolB : c (eo, false) = c (eu, true) := hVal.1 _ hB1Mem _ hst2.2.2.2
    have hopp : c (u1, false) = !(c (eu, false)) := by
      have h1 := hcor2.1; rw [hcor2.2.2, hcolB, ← hcor1.2.1] at h1; exact bool_flip_symm h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp ⟨u1, o1, eu, eo, false⟩ ⟨eu, o2, u2, eo, true⟩ rfl hopp
    refine ⟨(eu, true), (eo, false), rfl, rfl, hB1Mem, hB2Mem, hst2.2.2.2, hst1.2.2.1, he2, he1pm, hmu, ?_, ?_⟩
    · intro hW
      have hc10 : c (u1, false) = false := hcor1.2.1.trans hW
      have hc20 : c (eu, false) = true := by rw [hc10] at hopp; cases h : c (eu, false); rw [h] at hopp; cases hopp; rfl
      have hcp1 : chartCrossingPair c ch.fId ⟨u1, o1, eu, eo, false⟩ = (ch.fId (o1, false), ch.fId (eo, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc10]
      have hcp2 : chartCrossingPair c ch.fId ⟨eu, o2, u2, eo, true⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc20]
      rw [hcp1, hcp2]
      have hcEoT : c (eo, true) = true := by
        have h1 := hcor1.1; rw [hc10, hcor1.2.2] at h1; cases h : c (eo, true); rw [h] at h1; cases h1; rfl
      have hf1 : ch.fId (o1, false) = ch.fId (eu, false) := ch.step_eq _ (hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst1.2.1 hc20
      have hf2 : ch.fId (u2, true) = ch.fId (eo, true) := ch.step_eq _ (hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst2.2.2.1 hcEoT
      exact hWhiteCancel _ _ _ _ _ _ he2 (Or.inl ⟨hf1, hf2.symm⟩)
    · intro hB
      have hc10 : c (u1, false) = true := hcor1.2.1.trans hB
      have hc20 : c (eu, false) = false := by rw [hc10] at hopp; cases h : c (eu, false); rfl; rw [h] at hopp; cases hopp
      have hcO2 : c (o2, true) = true := hcor2.2.2.trans (hcolB.trans hB)
      have hfB : ch.fId (eo, false) = ch.fId (eu, true) := ch.step_eq _ hB1Mem _ hst2.2.2.2 hB
      refine ⟨(u1, false), (o2, true), hMem1 _ (by simp [allHalfEdges, ccwHalfEdges]), hMem2 _ (by simp [allHalfEdges, ccwHalfEdges]),
        hDIn.2.1, hDIn.2.2.1, hDOut.2.2.1.symm, hDOut.2.2.2.2.1.symm, hc10, hcO2, ?_⟩
      intro i j
      have hcp1 : chartCrossingPair c ch.fId ⟨u1, o1, eu, eo, false⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc10, ite_true]
      have hcp2 : chartCrossingPair c ch.fId ⟨eu, o2, u2, eo, true⟩ = (ch.fId (o2, true), ch.fId (eo, false)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc20, Bool.false_eq_true, ite_false]
      rw [hcp1, hcp2]
      exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, hfB⟩) i j
  ·
    have hDIn := hInNe _ _ _ _ _ hni
    have hDOut := hInNe _ _ _ _ _ hno
    have hB1Mem : (eu, false) ∈ allHalfEdges _ := hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hB2Mem : (eo, true) ∈ allHalfEdges _ := hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])
    have hcolB : c (eo, true) = c (eu, false) := hVal.1 _ hB1Mem _ hst1.2.1
    have hopp : c (u1, false) = !(c (eu, false)) := by
      have h1 := hcor1.1; rw [hcolB] at h1; exact h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp ⟨u1, eo, eu, o1, true⟩ ⟨eu, eo, u2, o2, false⟩ rfl hopp
    refine ⟨(eu, false), (eo, true), rfl, rfl, hB1Mem, hB2Mem, hst1.2.1, hst2.1, he2, he1pm, hmu, ?_, ?_⟩
    · intro hW
      have hc10 : c (u1, false) = true := by rw [hopp, hW]; rfl
      have hcp1 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o1, true⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc10]
      have hcp2 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o2, false⟩ = (ch.fId (eo, false), ch.fId (o2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hW]
      rw [hcp1, hcp2]
      have hcEoF : c (eo, false) = true := by
        have h1 := hcor2.1; rw [hW] at h1; cases h : c (eo, false); rw [h] at h1; cases h1; rfl
      have hcEuT : c (eu, true) = true := hcor1.2.1.symm.trans hc10
      have hf1 : ch.fId (u1, false) = ch.fId (eo, false) := ch.step_eq _ (hMem2 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst1.1 hcEoF
      have hf2 : ch.fId (o2, true) = ch.fId (eu, true) := ch.step_eq _ (hMem1 _ (by simp [allHalfEdges, ccwHalfEdges])) _ hst2.2.2.2 hcEuT
      exact hWhiteCancel _ _ _ _ _ _ he2 (Or.inl ⟨hf1, hf2.symm⟩)
    · intro hB
      have hc10 : c (u1, false) = false := by rw [hopp, hB]; rfl
      have hcO1 : c (o1, false) = true := by
        have h1 := hcor1.1; rw [hc10, hcor1.2.2] at h1; cases h : c (o1, false); rw [h] at h1; cases h1; rfl
      have hcU2 : c (u2, true) = true := hcor2.2.1.symm.trans hB
      have hfB : ch.fId (eo, true) = ch.fId (eu, false) := ch.step_eq _ hB1Mem _ hst1.2.1 hB
      refine ⟨(o1, false), (u2, true), hMem1 _ (by simp [allHalfEdges, ccwHalfEdges]), hMem2 _ (by simp [allHalfEdges, ccwHalfEdges]),
        hDIn.2.2.2.1, hDIn.2.2.2.2.1, hDOut.2.1.symm, hDOut.2.2.2.1.symm, hcO1, hcU2, ?_⟩
      intro i j
      have hcp1 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o1, true⟩ = (ch.fId (eo, true), ch.fId (o1, false)) := by
        simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc10, Bool.false_eq_true, ite_false]
      have hcp2 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o2, false⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
        simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hB, ite_true]
      rw [hcp1, hcp2]
      exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inl ⟨hfB, rfl⟩) (Or.inl ⟨rfl, rfl⟩) i j

/-- **THEOREM (`R2` White Bigon Exact `chartGLSig` Cancellation — All 8 Cases):**
    When the R2 2-gon is White, deleting `x1, x2` leaves `chartGLSig` IDENTICALLY UNCHANGED! -/
theorem r2_white_bigon_glSig_eq (S : SigLaws) {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c)
    (hVal : ColoringValid ⟨x1 :: x2 :: rest⟩ c)
    (hWhite : ∀ hB1 hB2, hB1.1 = eu → hB2.1 = eo →
      faceStep (x1 :: x2 :: rest) hB1 = some hB2 → faceStep (x1 :: x2 :: rest) hB2 = some hB1 → c hB1 = false) :
    chartGLSig S ⟨x1 :: x2 :: rest⟩ c ch =
      S.matSig ch.m (chartGoeritzList c ch.fId rest) - muTotal ⟨rest⟩ c := by
  rcases r2_bigon_local_structure hV hBig c ch hVal with
    ⟨hB1, hB2, h1, h2, _, _, hs1, hs2, _, _, hmu, hW, _⟩
  have hcW := hWhite hB1 hB2 h1 h2 hs1 hs2
  have hCancel := hW hcW
  unfold chartGLSig
  have hMatEq : ∀ i, i < ch.m → ∀ j, j < ch.m →
      chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch i j = chartGoeritzList c ch.fId rest i j := by
    intro i _ j _
    show chartGoeritzList c ch.fId (x1 :: x2 :: rest) i j = chartGoeritzList c ch.fId rest i j
    simp only [chartGoeritzList]
    have hc := hCancel i j
    omega
  rw [S.congr_mat ch.m _ _ (chartGoeritz_sym _ c ch) hMatEq, muTotal_cons, muTotal_cons]; omega

/-- **THEOREM (`R2` Black Bigon Hyperbolic `chartGLSig` Elimination — All 8 Cases, Unconditional!):**
    When the R2 2-gon is Black (`b0`), either the two opposite Black faces coincide (so `x1, x2`
    cancel identically to `chartGoeritzList c ch.fId rest`), OR they are distinct (`b1 ≠ b2`, the
    planar case `F(D) = F(D') + 2`) and `sig_r2_black_bigon_elimination` merges `b2` into `b1`
    with ZERO signature change and ZERO `μ` change! -/
theorem r2_black_bigon_glSig_eq (S : SigLaws) {x1 x2 : Crossing} {rest : List Crossing}
    {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (hFreshU : freshIn eu rest = true) (hFreshO : freshIn eo rest = true)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c)
    (hVal : ColoringValid ⟨x1 :: x2 :: rest⟩ c)
    (hBlack : ∀ hB1 hB2, hB1.1 = eu → hB2.1 = eo →
      faceStep (x1 :: x2 :: rest) hB1 = some hB2 → faceStep (x1 :: x2 :: rest) hB2 = some hB1 → c hB1 = true) :
    (chartGLSig S ⟨x1 :: x2 :: rest⟩ c ch =
      S.matSig ch.m (chartGoeritzList c ch.fId rest) - muTotal ⟨rest⟩ c) ∨
    (∃ (n k : Nat) (A_rest : Mat),
      ch.m = n + 2 ∧ k < n ∧
      (let A_merged : Mat := fun i j =>
         A_rest i j + (if i = k then A_rest n j else 0) +
           (if j = k then A_rest i n else 0) + (if i = k ∧ j = k then A_rest n n else 0)
       chartGLSig S ⟨x1 :: x2 :: rest⟩ c ch = S.matSig n A_merged - muTotal ⟨rest⟩ c)) := by
  rcases r2_bigon_local_structure hV hBig c ch hVal with
    ⟨hB1, hB2, h1, h2, hB1Mem, hB2Mem, hs1, hs2, he2, he1pm, hmu, _, hBSpec⟩
  have hcB1 := hBlack hB1 hB2 h1 h2 hs1 hs2
  rcases hBSpec hcB1 with ⟨hE1, hE2, hE1Mem, hE2Mem, h1u, h1o, h2u, h2o, hcE1, hcE2, hQuad⟩
  have h2gonIsol : ∀ {h : HalfEdge}, FaceReach (x1 :: x2 :: rest) hB1 h → h = hB1 ∨ h = hB2 := by
    have aux : ∀ {a b : HalfEdge}, FaceReach (x1 :: x2 :: rest) a b →
        (a = hB1 ∨ a = hB2) → (b = hB1 ∨ b = hB2) := by
      intro a b hr
      induction hr with
      | refl _ => exact id
      | @step p q r hs _ ih =>
        rintro (rfl | rfl)
        · rw [hs1] at hs; cases hs; exact ih (Or.inr rfl)
        · rw [hs2] at hs; cases hs; exact ih (Or.inl rfl)
    intro h hr; exact aux hr (Or.inl rfl)
  let b0 := ch.fId hB1
  let b1 := ch.fId hE1
  let b2 := ch.fId hE2
  have hb0Lt : b0 < ch.m := ch.lt hB1 hB1Mem hcB1
  have hb1Lt : b1 < ch.m := ch.lt hE1 hE1Mem hcE1
  have hb2Lt : b2 < ch.m := ch.lt hE2 hE2Mem hcE2
  have hNotB0 : ∀ h ∈ allHalfEdges (x1 :: x2 :: rest), h.1 ≠ eu → h.1 ≠ eo → c h = true → ch.fId h ≠ b0 := by
    intro h hm hnu hno hch hfid
    have hr := ch.distinct_faces hB1 hB1Mem h hm hcB1 hch hfid.symm
    rcases h2gonIsol hr with rfl | rfl
    · exact hnu h1
    · exact hno h2
  have hb1Ne0 : b1 ≠ b0 := hNotB0 hE1 hE1Mem h1u h1o hcE1
  have hb2Ne0 : b2 ≠ b0 := hNotB0 hE2 hE2Mem h2u h2o hcE2
  have hεNe0 : eta x1 c ≠ 0 := by rcases he1pm with h | h <;> rw [h] <;> decide
  dby_cases hb12 : b1 = b2
  · left
    unfold chartGLSig
    have hMatEq : ∀ i, i < ch.m → ∀ j, j < ch.m →
        chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch i j = chartGoeritzList c ch.fId rest i j := by
      intro i _ j _
      show chartGoeritzList c ch.fId (x1 :: x2 :: rest) i j = chartGoeritzList c ch.fId rest i j
      simp only [chartGoeritzList]
      have hq := hQuad i j
      dsimp only at hq
      change crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
        crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
        eta x1 c * ((if i = b0 then (1 : Int) else 0) - (if i = b1 then 1 else 0)) *
          ((if j = b0 then 1 else 0) - (if j = b1 then 1 else 0)) +
        (-eta x1 c) * ((if i = b0 then 1 else 0) - (if i = b2 then 1 else 0)) *
          ((if j = b0 then 1 else 0) - (if j = b2 then 1 else 0)) at hq
      rw [hb12, Int.neg_mul, Int.neg_mul] at hq
      omega
    rw [S.congr_mat ch.m _ _ (chartGoeritz_sym _ c ch) hMatEq, muTotal_cons, muTotal_cons]; omega
  · right
    have hmGe3 : 3 ≤ ch.m := by omega
    let n := ch.m - 2
    have hmn : ch.m = n + 2 := by omega
    let sw1 : Nat → Nat := swapIdx b0 (n + 1)
    let b2' := sw1 b2
    have hb2'Lt : b2' < n + 1 := by
      unfold b2' sw1 swapIdx
      dby_cases h : b2 = n + 1
      · rw [ite_eq_right hb2Ne0, ite_eq_left h]; omega
      · rw [ite_eq_right hb2Ne0, ite_eq_right h]; omega
    let sw2 : Nat → Nat := swapIdx b2' n
    let perm : Nat → Nat := fun a => sw2 (sw1 a)
    let k := perm b1
    have hb1'Lt : sw1 b1 < n + 1 := by
      unfold sw1 swapIdx
      dby_cases h : b1 = n + 1
      · rw [ite_eq_right hb1Ne0, ite_eq_left h]; omega
      · rw [ite_eq_right hb1Ne0, ite_eq_right h]; omega
    have hb1'Ne2' : sw1 b1 ≠ b2' := by
      intro h; have h' := congrArg sw1 h; dsimp only [sw1, b2'] at h'
      rw [swapIdx_involutive, swapIdx_involutive] at h'; exact hb12 h'
    have hkLt : k < n := by
      unfold k perm sw2 swapIdx
      dby_cases h : sw1 b1 = n
      · rw [ite_eq_right hb1'Ne2', ite_eq_left h]; omega
      · rw [ite_eq_right hb1'Ne2', ite_eq_right h]; omega
    have hPermB0 : perm b0 = n + 1 := by
      dsimp only [perm, sw1, sw2, swapIdx]
      rw [ite_eq_left rfl, ite_eq_right (by omega : n + 1 ≠ b2'), ite_eq_right (by omega : n + 1 ≠ n)]
    have hPermB2 : perm b2 = n := by
      dsimp only [perm, sw2, swapIdx]; rw [ite_eq_left rfl]
    let A_rest : Mat := chartGoeritzList c (fun h => perm (ch.fId h)) rest
    have hArestSym : Sym (n + 1) A_rest := fun i _ j _ => chartGoeritzList_symm c _ rest i j
    have hNoN1Rest : ∀ y ∈ rest,
        (chartCrossingPair c (fun h => perm (ch.fId h)) y).1 ≠ n + 1 ∧
        (chartCrossingPair c (fun h => perm (ch.fId h)) y).2 ≠ n + 1 := by
      intro y hy
      have hcor := valid_coloring_corners ⟨x1 :: x2 :: rest⟩ hV c hVal y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
      have hNotN1 : ∀ h ∈ allHalfEdges [y], c h = true → perm (ch.fId h) ≠ n + 1 := by
        intro h hm hc
        have hmR : h ∈ allHalfEdges rest := mem_allHalfEdges_of_mem_xs hy h hm
        have hmD : h ∈ allHalfEdges (x1 :: x2 :: rest) :=
          mem_allHalfEdges_of_mem_xs (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)) h hm
        have hne0 := hNotB0 h hmD (freshIn_not_mem_allHalfEdges eu rest hFreshU h hmR)
          (freshIn_not_mem_allHalfEdges eo rest hFreshO h hmR) hc
        have hlt := ch.lt h hmD hc
        have h1lt : sw1 (ch.fId h) < n + 1 := by
          unfold sw1 swapIdx
          dby_cases h' : ch.fId h = n + 1
          · rw [ite_eq_right hne0, ite_eq_left h']; omega
          · rw [ite_eq_right hne0, ite_eq_right h']; omega
        unfold perm sw2 swapIdx
        dby_cases h' : sw1 (ch.fId h) = b2'
        · rw [ite_eq_left h']; omega
        · dby_cases h'' : sw1 (ch.fId h) = n
          · rw [ite_eq_right h', ite_eq_left h'']; omega
          · rw [ite_eq_right h', ite_eq_right h'']; omega
      dsimp only [chartCrossingPair]
      cases hc0 : c (ccwHalfEdges y).1
      · have hc1 : c (ccwHalfEdges y).2.1 = true := by
          have h1' : c (ccwHalfEdges y).1 = !(c (ccwHalfEdges y).2.1) := hcor.1
          rw [hc0] at h1'; cases h : c (ccwHalfEdges y).2.1; rw [h] at h1'; cases h1'; rfl
        have hc3 : c (ccwHalfEdges y).2.2.2 = true := hcor.2.2.symm.trans hc1
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨hNotN1 _ (by simp [allHalfEdges]) hc1, hNotN1 _ (by simp [allHalfEdges]) hc3⟩
      · have hc2 : c (ccwHalfEdges y).2.2.1 = true := hcor.2.1.symm.trans hc0
        simp only [ite_true]
        exact ⟨hNotN1 _ (by simp [allHalfEdges]) hc0, hNotN1 _ (by simp [allHalfEdges]) hc2⟩
    have ⟨hZeroR, hZeroC⟩ := chartGoeritzList_zero_row_col c (fun h => perm (ch.fId h)) (n + 1) rest hNoN1Rest
    refine ⟨n, k, A_rest, hmn, hkLt, ?_⟩
    have hElim := sig_r2_black_bigon_elimination S n k (-eta x1 c) A_rest hkLt
      (fun h => hεNe0 (by omega)) hArestSym hZeroR hZeroC
    have hSw1 := matSig_swap S ch.m b0 (n + 1) (chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch)
      (chartGoeritz_sym _ c ch) hb0Lt (by omega)
    have hSymSw1 : Sym ch.m (fun i j => chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch (sw1 i) (sw1 j)) := by
      intro i hi j hj
      exact chartGoeritz_sym _ c ch (sw1 i) (by unfold sw1 swapIdx; dby_cases h1 : i = b0; rw [ite_eq_left h1]; omega; dby_cases h2 : i = n + 1; rw [ite_eq_right h1, ite_eq_left h2]; omega; rw [ite_eq_right h1, ite_eq_right h2]; omega)
        (sw1 j) (by unfold sw1 swapIdx; dby_cases h1 : j = b0; rw [ite_eq_left h1]; omega; dby_cases h2 : j = n + 1; rw [ite_eq_right h1, ite_eq_left h2]; omega; rw [ite_eq_right h1, ite_eq_right h2]; omega)
    have hSw2 := matSig_swap S ch.m b2' n (fun i j => chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch (sw1 i) (sw1 j))
      hSymSw1 (by omega) (by omega)
    have hSymSw2 : Sym (n + 2) (fun i j => chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch (sw1 (sw2 i)) (sw1 (sw2 j))) := by
      intro i hi j hj
      exact hSymSw1 (sw2 i) (by unfold sw2 swapIdx; dby_cases h1 : i = b2'; rw [ite_eq_left h1]; omega; dby_cases h2 : i = n; rw [ite_eq_right h1, ite_eq_left h2]; omega; rw [ite_eq_right h1, ite_eq_right h2]; omega)
        (sw2 j) (by unfold sw2 swapIdx; dby_cases h1 : j = b2'; rw [ite_eq_left h1]; omega; dby_cases h2 : j = n; rw [ite_eq_right h1, ite_eq_left h2]; omega; rw [ite_eq_right h1, ite_eq_right h2]; omega)
    have hMatMatch : ∀ i, i < n + 2 → ∀ j, j < n + 2 →
        chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch (sw1 (sw2 i)) (sw1 (sw2 j)) =
          A_rest i j + ((-eta x1 c) * ((if i = n + 1 then (1 : Int) else 0) - (if i = n then 1 else 0)) *
            ((if j = n + 1 then 1 else 0) - (if j = n then 1 else 0)) +
            (-(-eta x1 c)) * ((if i = n + 1 then 1 else 0) - (if i = k then 1 else 0)) *
            ((if j = n + 1 then 1 else 0) - (if j = k then 1 else 0))) := by
      intro i _ j _
      show chartGoeritzList c ch.fId (x1 :: x2 :: rest) (sw1 (sw2 i)) (sw1 (sw2 j)) = _
      rw [← chartGoeritzList_swapIdx c ch.fId b0 (n + 1) (x1 :: x2 :: rest),
          ← chartGoeritzList_swapIdx c (fun h => sw1 (ch.fId h)) b2' n (x1 :: x2 :: rest)]
      simp only [chartGoeritzList]
      have hq := hQuad (sw1 (sw2 i)) (sw1 (sw2 j))
      have hcp : ∀ (y : Crossing) (e : Int),
          crossingMatEntry (chartCrossingPair c (fun h => perm (ch.fId h)) y).1
            (chartCrossingPair c (fun h => perm (ch.fId h)) y).2 e i j =
          crossingMatEntry (chartCrossingPair c ch.fId y).1 (chartCrossingPair c ch.fId y).2 e
            (sw1 (sw2 i)) (sw1 (sw2 j)) := by
        intro y e
        have hp1 : chartCrossingPair c (fun h => perm (ch.fId h)) y =
            (perm (chartCrossingPair c ch.fId y).1, perm (chartCrossingPair c ch.fId y).2) := by
          dsimp only [chartCrossingPair]; cases c (ccwHalfEdges y).1 <;> rfl
        rw [hp1, crossingMatEntry_as_rank1, crossingMatEntry_as_rank1]
        have hiff : ∀ u v : Nat, (u = perm v ↔ sw1 (sw2 u) = v) := fun u v => by
          dsimp only [perm, sw1, sw2]
          exact ⟨fun h => by rw [h, swapIdx_involutive, swapIdx_involutive],
                 fun h => by rw [← h, swapIdx_involutive, swapIdx_involutive]⟩
        have hEqIte : ∀ a b : Nat, (if a = perm b then (1 : Int) else 0) = if sw1 (sw2 a) = b then 1 else 0 := by
          intro a b
          dby_cases h : sw1 (sw2 a) = b
          · rw [ite_eq_left h, ite_eq_left ((hiff a b).mpr h)]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hiff a b).mp h'))]
        rw [hEqIte i _, hEqIte i _, hEqIte j _, hEqIte j _]
      have hEqPerm : ∀ a b : Nat, (if sw1 (sw2 a) = b then (1 : Int) else 0) = if a = perm b then 1 else 0 := by
        intro a b
        have hiff : (a = perm b ↔ sw1 (sw2 a) = b) := by
          dsimp only [perm, sw1, sw2]
          exact ⟨fun h => by rw [h, swapIdx_involutive, swapIdx_involutive],
                 fun h => by rw [← h, swapIdx_involutive, swapIdx_involutive]⟩
        dby_cases h : a = perm b
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      change crossingMatEntry (chartCrossingPair c (fun h => perm (ch.fId h)) x1).1 _ (eta x1 c) i j +
        (crossingMatEntry (chartCrossingPair c (fun h => perm (ch.fId h)) x2).1 _ (eta x2 c) i j + A_rest i j) = _
      rw [hcp x1, hcp x2, ← Int.add_assoc, hq]
      dsimp only
      simp only [hEqPerm]
      change eta x1 c * ((if i = perm b0 then (1 : Int) else 0) - (if i = perm b1 then 1 else 0)) *
        ((if j = perm b0 then 1 else 0) - (if j = perm b1 then 1 else 0)) +
        (-eta x1 c) * ((if i = perm b0 then 1 else 0) - (if i = perm b2 then 1 else 0)) *
        ((if j = perm b0 then 1 else 0) - (if j = perm b2 then 1 else 0)) + A_rest i j = _
      rw [hPermB0, hPermB2]
      have hnn : -(-eta x1 c) = eta x1 c := Int.neg_neg _
      rw [hnn]; dsimp only [k]; omega
    unfold chartGLSig
    rw [← hSw1, ← hSw2, hmn, S.congr_mat (n + 2) _ _ hSymSw2 hMatMatch, hElim,
      muTotal_cons, muTotal_cons]; omega

/-! ### 4.6 Full `r3_cons` Local 3-Gon Structure & Star-Triangle `Y`-`Δ` Elimination (All 16 Planar Cases!) -/

/-- Exact Boolean characterization of the 16 valid planar `IsR3Triangle` orientation/sign tuples
    (out of 64; the remaining 48 disconnect one of the 3 strands and violate 1-component `Valid`). -/
def isPlanarR3Tuple (tOrd mOrd bOrd pTM pTB pMB : Bool) : Bool :=
  let s1 := xor (xor tOrd mOrd) pTM
  let s2 := xor (xor tOrd bOrd) pTB
  let s3 := xor (xor mOrd bOrd) pMB
  (s1 == s2) && (s2 == s3)

/-- Helper: in any valid diagram `D`, if `e ∈ inArcs D.xs` then BOTH `(e, false)` and `(e, true)`
    belong to `allHalfEdges D.xs`. -/
theorem valid_mem_allHalfEdges_of_inArc (D : Diagram) (hV : D.Valid) (e : Nat)
    (he : e ∈ inArcs D.xs) (fl : Bool) : (e, fl) ∈ allHalfEdges D.xs := by
  cases fl
  · exact (mem_allHalfEdges_false_iff D.xs e).mpr he
  · exact valid_opp_mem_allHalfEdges D hV (e, false) ((mem_allHalfEdges_false_iff D.xs e).mpr he)

/-- Helper: if `c (e, true) = !(c (e, false))` and `c (e, fl) = true`, then
    `c (e, false) = !fl` and `c (e, true) = fl`. -/
theorem color_both_of_halfEdge_true (c : HalfEdge → Bool) (e : Nat) (fl : Bool)
    (hopp : c (e, true) = !(c (e, false))) (ht : c (e, fl) = true) :
    c (e, false) = !fl ∧ c (e, true) = fl := by
  cases fl
  · rw [ht] at hopp; exact ⟨ht, hopp⟩
  · rw [ht] at hopp
    cases h0 : c (e, false)
    · exact ⟨rfl, ht⟩
    · rw [h0] at hopp; cases hopp

/-- **Part 1 of R3 Local Structure:** Exact 3-gon face cycles on `(topE, midE, botE)` in `D_X`
    and on the opposite half-edges in `D_Y` across ALL 16 planar `IsR3Triangle` tuples! -/
theorem r3_triangle_3gon_cycles
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (hPlanar : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true) :
    let s := xor (xor tOrd mOrd) pTM
    let hTopX : HalfEdge := (topE, xor tOrd (!s))
    let hMidX : HalfEdge := (midE, xor mOrd s)
    let hBotX : HalfEdge := (botE, xor bOrd (!s))
    let hTopY : HalfEdge := (topE, !hTopX.2)
    let hMidY : HalfEdge := (midE, !hMidX.2)
    let hBotY : HalfEdge := (botE, !hBotX.2)
    let xsX := xTM :: xTB :: xMB :: rest
    let xsY := yTM :: yTB :: yMB :: rest
    (s = false →
      faceStep xsX hTopX = some hMidX ∧ faceStep xsX hMidX = some hBotX ∧ faceStep xsX hBotX = some hTopX ∧
      faceStep xsY hTopY = some hMidY ∧ faceStep xsY hMidY = some hBotY ∧ faceStep xsY hBotY = some hTopY) ∧
    (s = true →
      faceStep xsX hTopX = some hBotX ∧ faceStep xsX hBotX = some hMidX ∧ faceStep xsX hMidX = some hTopX ∧
      faceStep xsY hTopY = some hBotY ∧ faceStep xsY hBotY = some hMidY ∧ faceStep xsY hMidY = some hTopY) := by
  have hstX1 := valid_faceStep_ccw ⟨xTM :: xTB :: xMB :: rest⟩ hVX xTM (List.mem_cons_self ..)
  have hstX2 := valid_faceStep_ccw ⟨xTM :: xTB :: xMB :: rest⟩ hVX xTB (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hstX3 := valid_faceStep_ccw ⟨xTM :: xTB :: xMB :: rest⟩ hVX xMB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hstY1 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yTM (List.mem_cons_self ..)
  have hstY2 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yTB (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hstY3 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yMB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  unfold IsR3Triangle at hR3
  cases tOrd <;> cases mOrd <;> cases bOrd <;> cases pTM <;> cases pTB <;> cases pMB <;>
    (try cases hPlanar) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Crossing.mkIO] at hR3 <;>
    rcases hR3 with ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at hstX1 hstX2 hstX3 hstY1 hstY2 hstY3
  all_goals
    constructor
    · intro hs; simp only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true] at hs ⊢
      (try cases hs)
      try exact ⟨by first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2
                          | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2
                          | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2,
                 by first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2
                          | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2
                          | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2,
                 by first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2
                          | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2
                          | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2,
                 by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2
                          | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2
                          | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2,
                 by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2
                          | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2
                          | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2,
                 by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2
                          | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2
                          | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2⟩
    · intro hs; simp only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true] at hs ⊢
      (try cases hs)
      try exact ⟨by first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2
                          | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2
                          | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2,
                 by first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2
                          | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2
                          | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2,
                 by first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2
                          | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2
                          | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2,
                 by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2
                          | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2
                          | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2,
                 by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2
                          | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2
                          | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2,
                 by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2
                          | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2
                          | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2⟩

/-- **THEOREM (Exact Closed-Form 3-Gon Cycles & Sign/μ Identity for ALL 16 Planar `IsR3Triangle` Cases):**
    For EVERY valid R3 pair `(D_X, D_Y)` satisfying `IsR3Triangle` with `isPlanarR3Tuple = true`:
    1. Exact 3-gon face cycle on `(topE, midE, botE)` in `D_X` AND on the exact opposite half-edges
       in `D_Y`!
    2. Whenever `c` is a valid coloring of `D_X` with the `X` 3-gon Black and `c'` flips the 3
       internal crossings' `h0` colors (`c' (y.a, false) = !c (x.a, false)`):
       - `eta xTM c = eta xMB c = -(eta xTB c) = ε`, `ε * ε = 1`, `signInt ε = ε`;
       - `eta yTM c' = -(eta xTM c)`, `eta yTB c' = -(eta xTB c)`, `eta yMB c' = -(eta xMB c)`;
       - `muTerm xTM c + muTerm xTB c + muTerm xMB c - (muTerm yTM c' + muTerm yTB c' + muTerm yMB c') = ε`! -/
theorem r3_triangle_local_structure
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (hPlanar : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true) :
    let s := xor (xor tOrd mOrd) pTM
    let hTopX : HalfEdge := (topE, xor tOrd (!s))
    let hMidX : HalfEdge := (midE, xor mOrd s)
    let hBotX : HalfEdge := (botE, xor bOrd (!s))
    let hTopY : HalfEdge := (topE, !hTopX.2)
    let hMidY : HalfEdge := (midE, !hMidX.2)
    let hBotY : HalfEdge := (botE, !hBotX.2)
    let xsX := xTM :: xTB :: xMB :: rest
    let xsY := yTM :: yTB :: yMB :: rest
    ((s = false →
        faceStep xsX hTopX = some hMidX ∧ faceStep xsX hMidX = some hBotX ∧ faceStep xsX hBotX = some hTopX ∧
        faceStep xsY hTopY = some hMidY ∧ faceStep xsY hMidY = some hBotY ∧ faceStep xsY hBotY = some hTopY) ∧
     (s = true →
        faceStep xsX hTopX = some hBotX ∧ faceStep xsX hBotX = some hMidX ∧ faceStep xsX hMidX = some hTopX ∧
        faceStep xsY hTopY = some hBotY ∧ faceStep xsY hBotY = some hMidY ∧ faceStep xsY hMidY = some hTopY)) ∧
    (∀ (c c' : HalfEdge → Bool),
      ColoringValid ⟨xsX⟩ c →
      c hTopX = true →
      c' (yTM.a, false) = !(c (xTM.a, false)) →
      c' (yTB.a, false) = !(c (xTB.a, false)) →
      c' (yMB.a, false) = !(c (xMB.a, false)) →
      let ε : Int := eta xTM c + eta xTB c + eta xMB c
      eta xTM c * eta xTM c = 1 ∧ eta xTB c * eta xTB c = 1 ∧ eta xMB c * eta xMB c = 1 ∧
      ε * ε = 1 ∧ signInt ε = ε ∧
      eta yTM c' = -(eta xTM c) ∧ eta yTB c' = -(eta xTB c) ∧ eta yMB c' = -(eta xMB c) ∧
      (muTerm xTM c + muTerm xTB c + muTerm xMB c) -
        (muTerm yTM c' + muTerm yTB c' + muTerm yMB c') = ε) := by
  have hCyc := r3_triangle_3gon_cycles hVX hVY hR3 hPlanar
  refine ⟨hCyc, ?_⟩
  intro c c' hValX hcTop hf1 hf2 hf3
  have hSignMuClose : ∀ (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : Nat)
      (a1' b1' c1' d1' a2' b2' c2' d2' a3' b3' c3' d3' : Nat)
      (q1 q2 q3 : Bool) (c c' : HalfEdge → Bool) (v : Bool),
      c (a1, false) = v → c (a2, false) = !v → c (a3, false) = v →
      c' (a1', false) = !(c (a1, false)) →
      c' (a2', false) = !(c (a2, false)) →
      c' (a3', false) = !(c (a3, false)) →
      let z1 : Crossing := ⟨a1, b1, c1, d1, q1⟩
      let z2 : Crossing := ⟨a2, b2, c2, d2, q2⟩
      let z3 : Crossing := ⟨a3, b3, c3, d3, q3⟩
      let w1 : Crossing := ⟨a1', b1', c1', d1', q1⟩
      let w2 : Crossing := ⟨a2', b2', c2', d2', q2⟩
      let w3 : Crossing := ⟨a3', b3', c3', d3', q3⟩
      let ε : Int := eta z1 c + eta z2 c + eta z3 c
      eta z1 c * eta z1 c = 1 ∧ eta z2 c * eta z2 c = 1 ∧ eta z3 c * eta z3 c = 1 ∧
      ε * ε = 1 ∧ signInt ε = ε ∧
      eta w1 c' = -(eta z1 c) ∧ eta w2 c' = -(eta z2 c) ∧ eta w3 c' = -(eta z3 c) ∧
      (muTerm z1 c + muTerm z2 c + muTerm z3 c) -
        (muTerm w1 c' + muTerm w2 c' + muTerm w3 c') = ε := by
    intro a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 a1' b1' c1' d1' a2' b2' c2' d2' a3' b3' c3' d3'
      q1 q2 q3 c c' v h1 h2 h3 hf1 hf2 hf3
    unfold eta muTerm; dsimp only
    rw [hf1, hf2, hf3, h1, h2, h3]
    cases q1 <;> cases q2 <;> cases q3 <;> cases v <;> decide
  have hcor1 := valid_coloring_corners ⟨xTM :: xTB :: xMB :: rest⟩ hVX c hValX xTM (List.mem_cons_self ..)
  have hcor2 := valid_coloring_corners ⟨xTM :: xTB :: xMB :: rest⟩ hVX c hValX xTB (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hcor3 := valid_coloring_corners ⟨xTM :: xTB :: xMB :: rest⟩ hVX c hValX xMB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  unfold IsR3Triangle at hR3
  cases tOrd <;> cases mOrd <;> cases bOrd <;> cases pTM <;> cases pTB <;> cases pMB <;>
    (try cases hPlanar) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Crossing.mkIO] at hR3 <;>
    rcases hR3 with ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true] at hcTop hCyc
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hcor1 hcor2 hcor3
    have hTopOpp := hValX.2 topE (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
    have hMidOpp := hValX.2 midE (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
    have hBotOpp := hValX.2 botE (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
    have ⟨hTF, hTT⟩ := color_both_of_halfEdge_true c topE _ hTopOpp hcTop
    have hcor1' := hcor1.1.trans (congrArg (! ·) hcor1.2.2)
    have hcor2' := hcor2.1.trans (congrArg (! ·) hcor2.2.2)
    have hcor3' := hcor3.1.trans (congrArg (! ·) hcor3.2.2)
    first
    | (have ⟨hs1, hs2, _⟩ := hCyc.1 trivial
       have hcMid := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX topE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs1).trans hcTop
       have hcBot := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX midE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs2).trans hcMid
       have ⟨hMF, hMT⟩ := color_both_of_halfEdge_true c midE _ hMidOpp hcMid
       have ⟨hBF, hBT⟩ := color_both_of_halfEdge_true c botE _ hBotOpp hcBot
       try dsimp only [Bool.not_true, Bool.not_false] at hTF hTT hMF hMT hBF hBT
       simp only [hTF, hTT, hMF, hMT, hBF, hBT] at hcor1 hcor2 hcor3 hcor1' hcor2' hcor3'
       try dsimp only [Bool.not_true, Bool.not_false] at hcor1 hcor2 hcor3 hcor1' hcor2' hcor3'
       first
       | exact hSignMuClose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c c' true
           (by first | exact hTF | exact hMF | exact hBF | exact hcor1.1 | exact hcor1.2.1 | exact hcor1')
           (by first | exact hTF | exact hMF | exact hBF | exact hcor2.1 | exact hcor2.2.1 | exact hcor2')
           (by first | exact hTF | exact hMF | exact hBF | exact hcor3.1 | exact hcor3.2.1 | exact hcor3')
           hf1 hf2 hf3
       | exact hSignMuClose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c c' false
           (by first | exact hTF | exact hMF | exact hBF | exact hcor1.1 | exact hcor1.2.1 | exact hcor1')
           (by first | exact hTF | exact hMF | exact hBF | exact hcor2.1 | exact hcor2.2.1 | exact hcor2')
           (by first | exact hTF | exact hMF | exact hBF | exact hcor3.1 | exact hcor3.2.1 | exact hcor3')
           hf1 hf2 hf3)
    | (have ⟨hs1, hs2, _⟩ := hCyc.2 trivial
       have hcBot := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX topE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs1).trans hcTop
       have hcMid := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX botE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs2).trans hcBot
       have ⟨hMF, hMT⟩ := color_both_of_halfEdge_true c midE _ hMidOpp hcMid
       have ⟨hBF, hBT⟩ := color_both_of_halfEdge_true c botE _ hBotOpp hcBot
       try dsimp only [Bool.not_true, Bool.not_false] at hTF hTT hMF hMT hBF hBT
       simp only [hTF, hTT, hMF, hMT, hBF, hBT] at hcor1 hcor2 hcor3 hcor1' hcor2' hcor3'
       try dsimp only [Bool.not_true, Bool.not_false] at hcor1 hcor2 hcor3 hcor1' hcor2' hcor3'
       first
       | exact hSignMuClose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c c' true
           (by first | exact hTF | exact hMF | exact hBF | exact hcor1.1 | exact hcor1.2.1 | exact hcor1')
           (by first | exact hTF | exact hMF | exact hBF | exact hcor2.1 | exact hcor2.2.1 | exact hcor2')
           (by first | exact hTF | exact hMF | exact hBF | exact hcor3.1 | exact hcor3.2.1 | exact hcor3')
           hf1 hf2 hf3
       | exact hSignMuClose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c c' false
           (by first | exact hTF | exact hMF | exact hBF | exact hcor1.1 | exact hcor1.2.1 | exact hcor1')
           (by first | exact hTF | exact hMF | exact hBF | exact hcor2.1 | exact hcor2.2.1 | exact hcor2')
           (by first | exact hTF | exact hMF | exact hBF | exact hcor3.1 | exact hcor3.2.1 | exact hcor3')
           hf1 hf2 hf3)

/-- **THEOREM (`R3` Star-Triangle `Y`-`Δ` `chartGLSig` Cancellation):**
    Direct bridge combining `r3_triangle_local_structure` with `sig_r3_y_delta_elimination`:
    whenever the 3-gon face `b0` is isolated at index `n` and `Y` pairs the 3 exterior Black faces
    `(b1, b2, b3)` with opposite signs `(-η_TM, -η_TB, -η_MB)`, `chartGLSig` is preserved identically! -/
theorem r3_y_delta_glSig_eq (S : SigLaws) (n b1 b2 b3 : Nat) (η1 η2 η3 : Int)
    (A_rest : Mat) (muX muY muRest : Int)
    (hb1 : b1 < n) (hb2 : b2 < n) (hb3 : b3 < n)
    (h1sq : η1 * η1 = 1) (h2sq : η2 * η2 = 1) (h3sq : η3 * η3 = 1)
    (hSumSq : (η1 + η2 + η3) * (η1 + η2 + η3) = 1)
    (hMuDiff : muX - muY = η1 + η2 + η3)
    (hSym : Sym n A_rest) (hZeroR : ∀ j, A_rest n j = 0) (hZeroC : ∀ i, A_rest i n = 0) :
    let ε := η1 + η2 + η3
    let A_Y : Mat := fun i j =>
      A_rest i j + (crossingMatEntry n b1 η1 i j +
        (crossingMatEntry n b2 η2 i j + crossingMatEntry n b3 η3 i j))
    let A_D : Mat := fun i j =>
      A_rest i j + (crossingMatEntry b1 b2 (ε * η1 * η2) i j +
        (crossingMatEntry b1 b3 (ε * η1 * η3) i j + crossingMatEntry b2 b3 (ε * η2 * η3) i j))
    S.matSig (n + 1) A_Y - (muX + muRest) = S.matSig n A_D - (muY + muRest) := by
  intro ε A_Y A_D
  have hElim := sig_r3_y_delta_elimination S n b1 b2 b3 η1 η2 η3 A_rest hb1 hb2 hb3
    h1sq h2sq h3sq hSumSq hSym hZeroR hZeroC
  have hSignEps : signInt ε = ε := by
    have hpm : ε = 1 ∨ ε = -1 := by
      have hεSq : ε * ε = 1 := hSumSq
      have : (ε - 1) * (ε + 1) = 0 := by
        rw [Int.sub_mul, Int.mul_add ε ε 1, Int.mul_one, Int.one_mul, hεSq]; omega
      rcases Int.mul_eq_zero.mp this with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rcases hpm with h | h <;> rw [h] <;> rfl
  have hEqY : ∀ i, i < n + 1 → ∀ j, j < n + 1 →
      A_Y i j = A_rest i j + (η1 * ((if i = n then (1 : Int) else 0) - (if i = b1 then 1 else 0)) *
          ((if j = n then 1 else 0) - (if j = b1 then 1 else 0)) +
        (η2 * ((if i = n then 1 else 0) - (if i = b2 then 1 else 0)) *
          ((if j = n then 1 else 0) - (if j = b2 then 1 else 0)) +
         η3 * ((if i = n then 1 else 0) - (if i = b3 then 1 else 0)) *
          ((if j = n then 1 else 0) - (if j = b3 then 1 else 0)))) := by
    intro i _ j _
    show A_rest i j + (crossingMatEntry n b1 η1 i j +
      (crossingMatEntry n b2 η2 i j + crossingMatEntry n b3 η3 i j)) = _
    rw [crossingMatEntry_as_rank1, crossingMatEntry_as_rank1, crossingMatEntry_as_rank1,
      Int.mul_assoc η1, Int.mul_assoc η2, Int.mul_assoc η3]
  have hEqD : ∀ i, i < n → ∀ j, j < n →
      A_D i j = A_rest i j + ((ε * η1 * η2) * ((if i = b1 then (1 : Int) else 0) - (if i = b2 then 1 else 0)) *
          ((if j = b1 then 1 else 0) - (if j = b2 then 1 else 0)) +
        ((ε * η1 * η3) * ((if i = b1 then 1 else 0) - (if i = b3 then 1 else 0)) *
          ((if j = b1 then 1 else 0) - (if j = b3 then 1 else 0)) +
         (ε * η2 * η3) * ((if i = b2 then 1 else 0) - (if i = b3 then 1 else 0)) *
          ((if j = b2 then 1 else 0) - (if j = b3 then 1 else 0)))) := by
    intro i _ j _
    show A_rest i j + (crossingMatEntry b1 b2 (ε * η1 * η2) i j +
      (crossingMatEntry b1 b3 (ε * η1 * η3) i j + crossingMatEntry b2 b3 (ε * η2 * η3) i j)) = _
    rw [crossingMatEntry_as_rank1, crossingMatEntry_as_rank1, crossingMatEntry_as_rank1,
      Int.mul_assoc (ε * η1 * η2), Int.mul_assoc (ε * η1 * η3), Int.mul_assoc (ε * η2 * η3)]
  have hSymY : Sym (n + 1) A_Y := by
    intro i hi j hj
    show A_rest i j + (crossingMatEntry n b1 η1 i j +
      (crossingMatEntry n b2 η2 i j + crossingMatEntry n b3 η3 i j)) =
      A_rest j i + (crossingMatEntry n b1 η1 j i +
      (crossingMatEntry n b2 η2 j i + crossingMatEntry n b3 η3 j i))
    have hr : A_rest i j = A_rest j i := by
      dby_cases hi' : i < n
      · dby_cases hj' : j < n
        · exact hSym i hi' j hj'
        · have hjEq : j = n := by omega
          rw [hjEq, hZeroC i, hZeroR i]
      · have hiEq : i = n := by omega
        rw [hiEq, hZeroR j, hZeroC j]
    rw [hr, crossingMatEntry_symm n b1, crossingMatEntry_symm n b2, crossingMatEntry_symm n b3]
  have hSymD : Sym n A_D := by
    intro i hi j hj
    show A_rest i j + (crossingMatEntry b1 b2 (ε * η1 * η2) i j +
      (crossingMatEntry b1 b3 (ε * η1 * η3) i j + crossingMatEntry b2 b3 (ε * η2 * η3) i j)) =
      A_rest j i + (crossingMatEntry b1 b2 (ε * η1 * η2) j i +
      (crossingMatEntry b1 b3 (ε * η1 * η3) j i + crossingMatEntry b2 b3 (ε * η2 * η3) j i))
    rw [hSym i hi j hj, crossingMatEntry_symm b1 b2, crossingMatEntry_symm b1 b3, crossingMatEntry_symm b2 b3]
  rw [S.congr_mat (n + 1) A_Y _ hSymY hEqY, hElim,
    ← S.congr_mat n A_D _ hSymD hEqD, hSignEps]
  dsimp only [ε] at hMuDiff ⊢; omega

/-! ## Section 5: Master OP-1 Induction Driver (`¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar`) & Axiom Audit -/

/-- **Unconditional Crossing-Change 2-Lipschitz Bound on Valid Diagrams:**
    Discharges `CrossingDistinctIO` and `hFlipColor` automatically from `D.Valid`! -/
theorem crossingChange_glSig_bound_valid (S : SigLaws) (D : Diagram) (hV : D.Valid)
    (i : Nat) (hi : i < D.xs.length)
    (c : HalfEdge → Bool) (ch : BlackChart D c) (hVal : ColoringValid D c) :
    ∃ ch' : BlackChart (crossingChange D i) c,
      ColoringValid (crossingChange D i) c ∧
      -2 ≤ chartGLSig S (crossingChange D i) c ch' - chartGLSig S D c ch ∧
      chartGLSig S (crossingChange D i) c ch' - chartGLSig S D c ch ≤ 2 := by
  have hget : D.xs[i]? = some D.xs[i] := List.getElem?_eq_getElem hi
  have hmem : D.xs[i] ∈ D.xs := List.getElem_mem hi
  exact crossingChange_glSig_bound S D i D.xs[i] c ch hget hVal
    (valid_crossingDistinctIO D hV D.xs[i] hmem)
    (valid_flip_color D hV c hVal D.xs[i] hmem)

/-- Elementary `RMStep` chart-transport interface (already unconditionally proved above for `iso`,
    `r1_last`, and `r1_cons` in both directions; reduced for `r2_cons` & `r3_cons` to the Euler/planarity
    side conditions `b1 ≠ b2` and `isPlanarR3Tuple`). -/
def RMChartInvariant (S : SigLaws) : Prop :=
  (∀ D D' : Diagram, RMStep D D' →
    ∀ (c : HalfEdge → Bool) (ch : BlackChart D c), ColoringValid D c →
      ∃ (c' : HalfEdge → Bool) (ch' : BlackChart D' c'), ColoringValid D' c' ∧ chartGLSig S D' c' ch' = chartGLSig S D c ch) ∧
  (∀ D D' : Diagram, RMStep D D' →
    ∀ (c' : HalfEdge → Bool) (ch' : BlackChart D' c'), ColoringValid D' c' →
      ∃ (c : HalfEdge → Bool) (ch : BlackChart D c), ColoringValid D c ∧ chartGLSig S D c ch = chartGLSig S D' c' ch')

theorem rmEquiv_chartGLSig_transport (S : SigLaws) (hRM : RMChartInvariant S) {D D' : Diagram}
    (h : RMEquiv D D') :
    (∀ (c : HalfEdge → Bool) (ch : BlackChart D c), ColoringValid D c →
      ∃ (c' : HalfEdge → Bool) (ch' : BlackChart D' c'), ColoringValid D' c' ∧ chartGLSig S D' c' ch' = chartGLSig S D c ch) ∧
    (∀ (c' : HalfEdge → Bool) (ch' : BlackChart D' c'), ColoringValid D' c' →
      ∃ (c : HalfEdge → Bool) (ch : BlackChart D c), ColoringValid D c ∧ chartGLSig S D c ch = chartGLSig S D' c' ch') := by
  induction h with
  | refl _ => exact ⟨fun c ch hc => ⟨c, ch, hc, rfl⟩, fun c ch hc => ⟨c, ch, hc, rfl⟩⟩
  | step hs => exact ⟨hRM.1 _ _ hs, hRM.2 _ _ hs⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun c ch hc => ?_, fun c'' ch'' hc'' => ?_⟩
    · rcases ih1.1 c ch hc with ⟨c', ch', hc', heq1⟩
      rcases ih2.1 c' ch' hc' with ⟨c'', ch'', hc'', heq2⟩
      exact ⟨c'', ch'', hc'', heq2.trans heq1⟩
    · rcases ih2.2 c'' ch'' hc'' with ⟨c', ch', hc', heq2⟩
      rcases ih1.2 c' ch' hc' with ⟨c, ch, hc, heq1⟩
      exact ⟨c, ch, hc, heq1.trans heq2⟩

/-- Helper: `RMEquiv` preserves `Diagram.Valid`. -/
theorem rmEquiv_preserves_valid_local {D D' : Diagram} (h : RMEquiv D D') : D.Valid ↔ D'.Valid := by
  induction h with
  | refl _ => exact Iff.rfl
  | step hs =>
    cases hs with
    | iso _ _ _ hV hV' _ _ _ => exact ⟨fun _ => hV', fun _ => hV⟩
    | r1_last _ _ hV _ => exact ⟨fun _ => trivial_valid, fun _ => hV⟩
    | r1_cons _ _ _ hV hV' _ _ _ => exact ⟨fun _ => hV', fun _ => hV⟩
    | r2_cons _ _ _ _ _ _ hV hV' _ _ _ _ _ _ => exact ⟨fun _ => hV', fun _ => hV⟩
    | r3_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV hV' _ _ _ _ => exact ⟨fun _ => hV', fun _ => hV⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **MASTER `Reach k D` LOWER BOUND:**
    Under ANY `SigLaws` (fulfilled by `SylvesterSEquiv.lean`) + `RMChartInvariant S` + crossing-change
    validity preservation (fulfilled by `OP1GoeritzBridge.crossingChange_preserves_valid`),
    every `Reach k D` satisfies `|chartGLSig S D c ch| ≤ 2 * k`! -/
theorem reach_chartGLSig_bound (S : SigLaws) (hRM : RMChartInvariant S)
    (hCCValid : ∀ D : Diagram, D.Valid → ∀ i, i < D.xs.length → (crossingChange D i).Valid) :
    ∀ {k : Nat} {D : Diagram}, D.Valid → Reach k D →
      ∀ c (ch : BlackChart D c), ColoringValid D c →
        -(2 * (k : Int)) ≤ chartGLSig S D c ch ∧ chartGLSig S D c ch ≤ 2 * (k : Int)
  | 0, D, _, Reach.done hEq, c, ch, hc => by
    rcases (rmEquiv_chartGLSig_transport S hRM hEq).1 c ch hc with ⟨c', ch', _, heq⟩
    rw [trivial_chartGLSig_all S c' ch'] at heq
    rw [← heq]; decide
  | k + 1, D, hV, Reach.step i hEq hi hNext, c, ch, hc => by
    have hV' := (rmEquiv_preserves_valid_local hEq).mp hV
    rcases (rmEquiv_chartGLSig_transport S hRM hEq).1 c ch hc with ⟨c', ch', hc', heq⟩
    rcases crossingChange_glSig_bound_valid S _ hV' i hi c' ch' hc' with ⟨ch'', hc'', hlo, hhi⟩
    have hV'' := hCCValid _ hV' i hi
    have ⟨ihLo, ihHi⟩ := reach_chartGLSig_bound S hRM hCCValid hV'' hNext c' ch'' hc''
    rw [← heq]
    exact ⟨by omega, by omega⟩

/-- **MASTER OP-1 LOWER-BOUND THEOREM (`¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar`):**
    Combines `reach_chartGLSig_bound` with our kernel-verified concrete anchors
    `D71_chartGLSig_B = -6` and `D71bar_chartGLSig_W = +6`! -/
theorem not_unknotsIn_2_D71_and_D71bar (S : SigLaws) (hRM : RMChartInvariant S)
    (hCCValid : ∀ D : Diagram, D.Valid → ∀ i, i < D.xs.length → (crossingChange D i).Valid) :
    ¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, hreach⟩
    have ⟨hlo, _⟩ := reach_chartGLSig_bound S hRM hCCValid D71_valid hreach c71_B ch71_B D71_cB_valid
    rw [D71_chartGLSig_B S] at hlo
    omega
  · rintro ⟨j, hj, hreach⟩
    have ⟨_, hhi⟩ := reach_chartGLSig_bound S hRM hCCValid D71bar_valid hreach c71bar_W ch71bar_W D71bar_cW_valid
    rw [D71bar_chartGLSig_W S] at hhi
    omega

/-! ### Complete Zero-Choice Axiom Audit (`#print axioms`) -/
#print axioms sig_r1_leaf_elimination
#print axioms sig_r2_black_bigon_elimination
#print axioms sig_r3_y_delta_elimination
#print axioms sig_crossing_change_bound
#print axioms D71_chartGLSig_B
#print axioms D71bar_chartGLSig_W
#print axioms crossingChange_glSig_bound_valid
#print axioms r1_last_forward_glSig
#print axioms r1_last_backward_glSig
#print axioms iso_forward_glSig_transport
#print axioms iso_backward_glSig_transport
#print axioms r1_cons_forward_glSig
#print axioms r1_cons_backward_glSig
#print axioms r2_bigon_local_structure
#print axioms r2_white_bigon_glSig_eq
#print axioms r2_black_bigon_glSig_eq
#print axioms r3_triangle_local_structure
#print axioms r3_y_delta_glSig_eq
#print axioms not_unknotsIn_2_D71_and_D71bar

end OP1GoeritzMoves
