-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Init

/-!
# SymmetryCenterZeroWrap.lean

Standalone `Init`-only Lean 4.34.1 formalization (zero Mathlib, audited via `#print axioms`
with zero choice, zero unfinished proofs, and zero native evaluation) of quarter-arc Freiman-2 rounding,
exact zero-wrap modular lifting, uniform box moment dominance, popular-degree density
retention, canonical re-lift uniqueness, and step-t inequality bounds (19 public theorems).
-/

namespace SymmetryCenterZeroWrap

/-! ## 0. Shared Pure-`Int` Helpers -/

theorem int_mul_eq_zero_of_abs_lt {K D R : Int}
    (hK : 0 < K) (heq : K * D = R) (hlo : -K < R) (hhi : R < K) : D = 0 := by
  cases Decidable.em (1 ≤ D) with
  | inl h1 =>
    have hm : K * 1 ≤ K * D := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    rw [Int.mul_one] at hm
    omega
  | inr h1 =>
    cases Decidable.em (D ≤ -1) with
    | inl h2 =>
      have hm : K * D ≤ K * (-1) := Int.mul_le_mul_of_nonneg_left h2 (by omega)
      rw [Int.mul_neg, Int.mul_one] at hm
      omega
    | inr h2 =>
      omega

theorem int_mul_le_mul_of_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d := Int.mul_le_mul_of_nonneg_left hcd (by omega)
  omega

/-! ## 1. A1 Theorem 3C Core: 6-Point `ℤ^d` 2-Adic Lock, Trigger Window, Doubling & Entropy -/

/-- Exact 1-bit XOR on `{0, 1} ⊂ Nat`. -/
def bitXor (a b : Nat) : Nat := (a + b) % 2

/-- Coordinatewise `v''_i = v_i * 1[¬(u_i = 0 ∧ v_i = 1)]` used in Lemma 3C.1. -/
def splitV2 (u v : Nat) : Nat := if u = 0 then 0 else v

/-- **A1 Lemma 3C.1 (1D Exact `ℤ` 6-Point Quadruple-Pair Identity):**
    For ALL `x, u, v ∈ {0, 1}`, setting `v'' = splitV2 u v`,
    `(Q1) x + (x ⊕ u) = (x ⊕ v'') + (x ⊕ u ⊕ v'')` AND
    `(Q2) (x ⊕ v'') + (x ⊕ u ⊕ v) = (x ⊕ u ⊕ v'') + (x ⊕ v)` hold in `Nat` (not merely mod 2!). -/
theorem a1_thm3C_quadruple_pair_1d (x u v : Nat) (hx : x ≤ 1) (hu : u ≤ 1) (_hv : v ≤ 1) :
    let vpp := splitV2 u v
    let p1 := x
    let p2 := bitXor x u
    let p3 := bitXor x v
    let p4 := bitXor (bitXor x u) v
    let p5 := bitXor x vpp
    let p6 := bitXor (bitXor x u) vpp
    p1 + p2 = p5 + p6 ∧ p5 + p4 = p6 + p3 := by
  dsimp only [splitV2, bitXor]
  cases Decidable.em (u = 0) with
  | inl h0 =>
    simp only [h0, ite_true]
    exact ⟨by omega, by omega⟩
  | inr h0 =>
    simp only [h0, ite_false]
    exact ⟨by omega, by omega⟩

/-- Coordinatewise bit-vector `List Nat` membership in `{0, 1}^d`. -/
inductive BitVecList : List Nat → Prop where
  | nil : BitVecList []
  | cons (b : Nat) {bs : List Nat} (hb : b ≤ 1) (ht : BitVecList bs) : BitVecList (b :: bs)

/-- Coordinatewise XOR of two bit-vector lists. -/
def xorVec : List Nat → List Nat → List Nat
  | a :: as, b :: bs => bitXor a b :: xorVec as bs
  | _, _ => []

/-- Coordinatewise `splitV2` on two bit-vector lists. -/
def splitV2Vec : List Nat → List Nat → List Nat
  | u :: us, v :: vs => splitV2 u v :: splitV2Vec us vs
  | _, _ => []

/-- **A1 Lemma 3C.1 (Full `d`-Dimensional `ℤ^d` 6-Point Quadruple-Pair Identity):**
    For ALL `x, u, v ∈ {0, 1}^d` of matching length, `(Q1) p1 + p2 = p5 + p6` and
    `(Q2) p5 + p4 = p6 + p3` hold coordinatewise in `ℕ^d ⊂ ℤ^d`! -/
theorem a1_thm3C_quadruple_pair_list (xs us vs : List Nat)
    (hbx : BitVecList xs) (hbu : BitVecList us) (hbv : BitVecList vs)
    (hl1 : xs.length = us.length) (hl2 : us.length = vs.length) :
    let vpp := splitV2Vec us vs
    let p1 := xs
    let p2 := xorVec xs us
    let p3 := xorVec xs vs
    let p4 := xorVec (xorVec xs us) vs
    let p5 := xorVec xs vpp
    let p6 := xorVec (xorVec xs us) vpp
    List.zipWith (· + ·) p1 p2 = List.zipWith (· + ·) p5 p6 ∧
    List.zipWith (· + ·) p5 p4 = List.zipWith (· + ·) p6 p3 := by
  induction hbx generalizing us vs with
  | nil =>
    cases hbu with
    | nil =>
      cases hbv with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ _ => simp only [List.length] at hl2; omega
    | cons _ _ _ => simp only [List.length] at hl1; omega
  | cons x hx tx ih =>
    cases hbu with
    | nil => simp only [List.length] at hl1; omega
    | cons u hu tu =>
      cases hbv with
      | nil => simp only [List.length] at hl2; omega
      | cons v hv tv =>
        simp only [List.length] at hl1 hl2
        have h1d := a1_thm3C_quadruple_pair_1d x u v hx hu hv
        have hrec := ih _ _ tu tv (by omega) (by omega)
        simp only [splitV2Vec, xorVec, List.zipWith_cons_cons, List.cons.injEq]
        exact ⟨⟨h1d.1, hrec.1⟩, ⟨h1d.2, hrec.2⟩⟩

/-- **A1 Lemma 3C.1 (`1/21` Linearity & Uniqueness Margin):**
    For `δ = dNum / dDen < 1/21` (`21 * dNum < dDen`), both `δ < 1 - 12δ` (`13 * dNum < dDen`)
    AND `1 - (35/2)δ > 0` (`35 * dNum < 2 * dDen`) hold strictly! -/
theorem a1_lemma3C1_linearity_margin (dNum dDen : Nat) (h : 21 * dNum < dDen) :
    13 * dNum < dDen ∧ 35 * dNum < 2 * dDen := by
  exact ⟨by omega, by omega⟩

/-- **A1 Theorem 3C-Cube Step 4 (Trigger-Window Contradiction — Pure `Int`, Zero Square Roots):**
    For cleared `γ = g / D ∈ [1/400, 3/100)`, `η = e / D ≤ 10^-5`, `W_1 = w / D ≥ 0`:
    if `W_1 ≥ γ - 8γ^2 - 12η` (`D * w ≥ D * g - 8 * g * g - 12 * D * e`) AND
    Lemma 3C.2 holds (`D * w * w ≤ 3 * g * g * g`), then `False`! -/
theorem a1_thm3C_trigger_window_contradiction (D g e w : Int)
    (hD : 1 ≤ D) (_hw : 0 ≤ w) (he : 0 ≤ e)
    (h_eta : 100000 * e ≤ D)
    (h_glo : D ≤ 400 * g) (h_ghi : 100 * g < 3 * D)
    (h_lb : D * g - 8 * (g * g) - 12 * (D * e) ≤ D * w)
    (h_l3c2 : D * (w * w) ≤ 3 * (g * (g * g))) : False := by
  -- Show 2 * g < 3 * w (from D * w > (89/125) * D * g > (2/3) * D * g)
  have hg_pos : 0 < g := by omega
  have h8g : 800 * (g * g) ≤ 24 * (D * g) := by
    have h1 : 100 * g ≤ 3 * D := by omega
    have h2 : 8 * (100 * g) * g ≤ 8 * (3 * D) * g :=
      Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h1 (by omega)) (by omega)
    have hl : 8 * (100 * g) * g = 800 * (g * g) := by
      rw [← Int.mul_assoc 8 100 g, Int.mul_assoc (8 * 100) g g]
      rfl
    have hr : 8 * (3 * D) * g = 24 * (D * g) := by
      rw [← Int.mul_assoc 8 3 D, Int.mul_assoc (8 * 3) D g]
      rfl
    rw [hl, hr] at h2
    exact h2
  have h12e : 12000 * (D * e) ≤ 48 * (D * g) := by
    have h1 : 100000 * e ≤ 400 * g := by omega
    have h2 : 12 * D * (100000 * e) ≤ 12 * D * (400 * g) :=
      Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have hl : 12 * D * (100000 * e) = 100 * (12000 * (D * e)) := by
      rw [← Int.mul_assoc (12 * D) 100000 e, Int.mul_assoc 12 D 100000, Int.mul_comm D 100000,
          ← Int.mul_assoc 12 100000 D, Int.mul_assoc (12 * 100000) D e,
          ← Int.mul_assoc 100 12000 (D * e)]
      rfl
    have hr : 12 * D * (400 * g) = 100 * (48 * (D * g)) := by
      rw [← Int.mul_assoc (12 * D) 400 g, Int.mul_assoc 12 D 400, Int.mul_comm D 400,
          ← Int.mul_assoc 12 400 D, Int.mul_assoc (12 * 400) D g,
          ← Int.mul_assoc 100 48 (D * g)]
      rfl
    rw [hl, hr] at h2
    omega
  -- Combine: 1000 * (D * w) ≥ 1000 * (D * g) - 240 * (D * g) - 48 * (D * g) = 712 * (D * g)
  have h712 : 712 * (D * g) ≤ 1000 * (D * w) := by omega
  have h23 : 2 * g ≤ 3 * w := by
    -- 2000 * (D * g) ≤ 2136 * (D * g) ≤ 3000 * (D * w), cancel 1000 * D > 0
    have h3 : 2000 * (D * g) ≤ 3000 * (D * w) := by
      have hdg_pos : 0 < D * g := Int.mul_pos hD hg_pos
      omega
    cases Decidable.em (3 * w < 2 * g) with
    | inl hlt =>
      have hle : 3 * w + 1 ≤ 2 * g := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ 1000 * D)
      have hl : 1000 * D * (3 * w + 1) = 3000 * (D * w) + 1000 * D := by
        rw [Int.mul_add, Int.mul_one, Int.mul_assoc 1000 D (3 * w),
            ← Int.mul_assoc D 3 w, Int.mul_comm D 3, Int.mul_assoc 3 D w,
            ← Int.mul_assoc 1000 3 (D * w)]
        rfl
      have hr : 1000 * D * (2 * g) = 2000 * (D * g) := by
        rw [Int.mul_assoc 1000 D (2 * g), ← Int.mul_assoc D 2 g, Int.mul_comm D 2,
            Int.mul_assoc 2 D g, ← Int.mul_assoc 1000 2 (D * g)]
        rfl
      rw [hl, hr] at hm
      omega
    | inr hlt =>
      omega
  -- Square 2*g ≤ 3*w: 4 * D * (g * g) ≤ 9 * D * (w * w) ≤ 27 * g * (g * g) => 4*D ≤ 27*g < 27*(3/100)*D, contradiction!
  have hsq : (2 * g) * (2 * g) ≤ (3 * w) * (3 * w) :=
    int_mul_le_mul_of_nonneg (by omega) (by omega) h23 h23
  have hsq4 : 4 * (g * g) ≤ 9 * (w * w) := by
    have hl : (2 * g) * (2 * g) = 4 * (g * g) := by
      rw [Int.mul_assoc 2 g (2 * g), ← Int.mul_assoc g 2 g, Int.mul_comm g 2,
          Int.mul_assoc 2 g g, ← Int.mul_assoc 2 2 (g * g)]
      rfl
    have hr : (3 * w) * (3 * w) = 9 * (w * w) := by
      rw [Int.mul_assoc 3 w (3 * w), ← Int.mul_assoc w 3 w, Int.mul_comm w 3,
          Int.mul_assoc 3 w w, ← Int.mul_assoc 3 3 (w * w)]
      rfl
    rw [hl, hr] at hsq
    exact hsq
  have hmulD : 4 * D * (g * g) ≤ 27 * g * (g * g) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hsq4 (by omega : 0 ≤ D)
    have h2 := Int.mul_le_mul_of_nonneg_left h_l3c2 (by omega : 0 ≤ (9 : Int))
    have hl1 : D * (4 * (g * g)) = 4 * D * (g * g) := by
      rw [← Int.mul_assoc D 4 (g * g), Int.mul_comm D 4]
    have hr1 : D * (9 * (w * w)) = 9 * (D * (w * w)) := by
      rw [← Int.mul_assoc D 9 (w * w), Int.mul_comm D 9, Int.mul_assoc 9 D (w * w)]
    have hr2 : 9 * (3 * (g * (g * g))) = 27 * g * (g * g) := by
      rw [← Int.mul_assoc 9 3 (g * (g * g)), ← Int.mul_assoc (9 * 3) g (g * g)]
      rfl
    rw [hl1, hr1] at h1
    rw [hr2] at h2
    omega
  -- Yet 400*D > 81*D = 27*(3*D) > 27*(100*g) = 2700*g => 27*g < 4*D, multiplying by g*g > 0 contradicts hmulD!
  have hgg_pos : 0 < g * g := Int.mul_pos hg_pos hg_pos
  have hlt_dg : 27 * g + 1 ≤ 4 * D := by omega
  have hcontra := Int.mul_le_mul_of_nonneg_right hlt_dg (by omega : 0 ≤ g * g)
  rw [Int.add_mul, Int.one_mul] at hcontra
  omega

/-- **A1 Theorem 3C-Cube Step 5 (Square-Root-Free Linear Amplification `γ < 14η`):**
    For cleared `γ = g / D ∈ (0, 1/400)`, `η = e / D ≥ 0`, `W_1 = w / D ≥ 0`:
    if `W_1 ≥ γ - 8γ^2 - 12η` and `W_1^2 ≤ 3γ^3`, then `89 * g < 1200 * e` (hence `g < 14 * e`)! -/
theorem a1_thm3C_linear_amplification (D g e w : Int)
    (hD : 1 ≤ D) (hg : 1 ≤ g) (_he : 0 ≤ e) (hw : 0 ≤ w)
    (h_ghi : 400 * g < D)
    (h_lb : D * g - 8 * (g * g) - 12 * (D * e) ≤ D * w)
    (h_l3c2 : D * (w * w) ≤ 3 * (g * (g * g))) :
    89 * g < 1200 * e ∧ g < 14 * e := by
  -- 1. Prove 100 * w < 9 * g via 10000 * D * w^2 ≤ 30000 * g^3 < 75 * D * g^2 < 81 * D * g^2
  have hgg_pos : 0 < g * g := Int.mul_pos hg hg
  have hw_lt : 100 * w < 9 * g := by
    cases Decidable.em (9 * g ≤ 100 * w) with
    | inl hge =>
      have hsq := int_mul_le_mul_of_nonneg (by omega) (by omega) hge hge
      have h81 : 81 * (g * g) ≤ 10000 * (w * w) := by
        have hl : (9 * g) * (9 * g) = 81 * (g * g) := by
          rw [Int.mul_assoc 9 g (9 * g), ← Int.mul_assoc g 9 g, Int.mul_comm g 9,
              Int.mul_assoc 9 g g, ← Int.mul_assoc 9 9 (g * g)]
          rfl
        have hr : (100 * w) * (100 * w) = 10000 * (w * w) := by
          rw [Int.mul_assoc 100 w (100 * w), ← Int.mul_assoc w 100 w, Int.mul_comm w 100,
              Int.mul_assoc 100 w w, ← Int.mul_assoc 100 100 (w * w)]
          rfl
        rw [hl, hr] at hsq
        exact hsq
      have hmul1 : 81 * (D * (g * g)) ≤ 30000 * (g * (g * g)) := by
        have h1 := Int.mul_le_mul_of_nonneg_left h81 (by omega : 0 ≤ D)
        have h2 := Int.mul_le_mul_of_nonneg_left h_l3c2 (by omega : 0 ≤ (10000 : Int))
        have hl1 : D * (81 * (g * g)) = 81 * (D * (g * g)) := by
          rw [← Int.mul_assoc D 81 (g * g), Int.mul_comm D 81, Int.mul_assoc 81 D (g * g)]
        have hr1 : D * (10000 * (w * w)) = 10000 * (D * (w * w)) := by
          rw [← Int.mul_assoc D 10000 (w * w), Int.mul_comm D 10000, Int.mul_assoc 10000 D (w * w)]
        have hr2 : 10000 * (3 * (g * (g * g))) = 30000 * (g * (g * g)) := by
          rw [← Int.mul_assoc 10000 3 (g * (g * g))]
          rfl
        rw [hl1, hr1] at h1
        rw [hr2] at h2
        omega
      have h75 : 30000 * (g * (g * g)) ≤ 75 * (D * (g * g)) := by
        have h1 : 400 * g ≤ D := by omega
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ (75 : Int))
        have h3 := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ g * g)
        have hl : 75 * (400 * g) * (g * g) = 30000 * (g * (g * g)) := by
          rw [← Int.mul_assoc 75 400 g, Int.mul_assoc (75 * 400) g (g * g)]
          rfl
        have hr : 75 * D * (g * g) = 75 * (D * (g * g)) := Int.mul_assoc 75 D (g * g)
        rw [hl, hr] at h3
        exact h3
      have hDgg_pos : 0 < D * (g * g) := Int.mul_pos hD hgg_pos
      omega
    | inr hge =>
      omega
  -- 2. Prove 8 * g * g * 100 < 2 * D * g
  have h8g : 800 * (g * g) < 2 * (D * g) := by
    have h1 : 400 * g + 1 ≤ D := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ (2 : Int))
    have h3 := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ g)
    have hl : 2 * (400 * g + 1) * g = 800 * (g * g) + 2 * g := by
      rw [Int.mul_add, Int.mul_one, Int.add_mul, ← Int.mul_assoc 2 400 g, Int.mul_assoc (2 * 400) g g]
      rfl
    have hr : 2 * D * g = 2 * (D * g) := Int.mul_assoc 2 D g
    rw [hl, hr] at h3
    omega
  -- 3. Combine: 100 * (D * w) < 9 * (D * g) and 100 * (D * g) - 2 * (D * g) - 1200 * (D * e) < 100 * (D * w)
  have hDw_lt : 100 * (D * w) < 9 * (D * g) := by
    have h1 : 100 * w + 1 ≤ 9 * g := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ D)
    have hl : D * (100 * w + 1) = 100 * (D * w) + D := by
      rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc D 100 w, Int.mul_comm D 100, Int.mul_assoc 100 D w]
    have hr : D * (9 * g) = 9 * (D * g) := by
      rw [← Int.mul_assoc D 9 g, Int.mul_comm D 9, Int.mul_assoc 9 D g]
    rw [hl, hr] at h2
    omega
  have h89D : 89 * (D * g) < 1200 * (D * e) := by omega
  have h89 : 89 * g < 1200 * e := by
    cases Decidable.em (1200 * e ≤ 89 * g) with
    | inl hge =>
      have hm := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ D)
      have hl : D * (1200 * e) = 1200 * (D * e) := by
        rw [← Int.mul_assoc D 1200 e, Int.mul_comm D 1200, Int.mul_assoc 1200 D e]
      have hr : D * (89 * g) = 89 * (D * g) := by
        rw [← Int.mul_assoc D 89 g, Int.mul_comm D 89, Int.mul_assoc 89 D g]
      rw [hl, hr] at hm
      omega
    | inr hge =>
      omega
  exact ⟨h89, by omega⟩

/-- **A1 Theorem 3C Step 6 (`∑ μ_L(s)^2 = (2L^2+1)/(3L^3) ≤ 3/(4L)` Cleared):**
    For all `L ≥ 2`, `4 * (2 * L^2 + 1) ≤ 9 * L^2`. -/
theorem a1_thm3C_sum_muL_sq_bound (L : Nat) (hL : 2 ≤ L) :
    4 * (2 * (L * L) + 1) ≤ 9 * (L * L) := by
  have h4 : 4 ≤ L * L := Nat.mul_le_mul hL hL
  omega

/-- **A1 Theorem 3C Step 6 (`2^d ≤ K_1^4` Exponential Core):**
    `256 > 3 * 81` (`(4/3)^4 > 3`) and `3 * 2^d ≤ 2 * 3^d` for all `d ≥ 1`. -/
theorem a1_thm3C_doubling_2d_le_K4 (d : Nat) (hd : 1 ≤ d) :
    3 * 81 < 256 ∧ 3 * 2 ^ d ≤ 2 * 3 ^ d := by
  refine ⟨by omega, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, d = 1 + k := ⟨d - 1, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep1 : 3 * 2 ^ (1 + (k + 1)) = 2 * (3 * 2 ^ (1 + k)) := by
      have he : 1 + (k + 1) = (1 + k) + 1 := by omega
      rw [he, Nat.pow_succ, Nat.mul_comm (2 ^ (1 + k)) 2,
          ← Nat.mul_assoc 3 2, Nat.mul_comm 3 2, Nat.mul_assoc 2 3]
    have hstep2 : 2 * 3 ^ (1 + (k + 1)) = 3 * (2 * 3 ^ (1 + k)) := by
      have he : 1 + (k + 1) = (1 + k) + 1 := by omega
      rw [he, Nat.pow_succ, Nat.mul_comm (3 ^ (1 + k)) 3,
          ← Nat.mul_assoc 2 3, Nat.mul_comm 2 3, Nat.mul_assoc 3 2]
    rw [hstep1, hstep2]
    omega

/-- **A1 Theorem 3C Step 7 (`H_∞(π(Z)) > 13/25 b = 0.52 b` Big-Integer Kernel Certificate):**
    `2^13 * 200^25 < 291^25` proved directly in the Lean kernel (direct kernel proof). -/
theorem a1_thm3C_parity_entropy_291 : 2 ^ 13 * 200 ^ 25 < 291 ^ 25 := by
  decide

/-! ## 2. A3 Theorem 6 Core (`Φ_Bohr` Zero-LLL Unimodular Bohr-Quotient Lift) -/

/-- **A3 Theorem 6 (Part 1 — Exact Affine Decoding):** Coordinate 0 recovers `a = a0 + (a - a0)`. -/
theorem a3_thm6_affine_decode (a a0 : Int) : a0 + (a - a0) = a := by
  omega

/-- **A3 Theorem 6 (Part 2a — Universal `{-1, 0, +1}` Quotient Jump Bound):**
    For any `P ≥ 1`, `a + b = c + d`, and Euclidean-centered quotients `P * q_x + r_x = xi * (x - a0)`
    with `-P < 2 * r_x ∧ 2 * r_x < P`, the quotient sum discrepancy lies in `{-1, 0, +1}`. -/
theorem a3_thm6_quotient_jump_bound (P xi a0 a b c d qa qb qc qd ra rb rc rd : Int)
    (hP : 1 ≤ P) (hsum : a + b = c + d)
    (ha : P * qa + ra = xi * (a - a0)) (hb : P * qb + rb = xi * (b - a0))
    (hc : P * qc + rc = xi * (c - a0)) (hd : P * qd + rd = xi * (d - a0))
    (hra : -P < 2 * ra ∧ 2 * ra < P) (hrb : -P < 2 * rb ∧ 2 * rb < P)
    (hrc : -P < 2 * rc ∧ 2 * rc < P) (hrd : -P < 2 * rd ∧ 2 * rd < P) :
    -1 ≤ (qa + qb) - (qc + qd) ∧ (qa + qb) - (qc + qd) ≤ 1 := by
  have hxi : xi * (a - a0) + xi * (b - a0) = xi * (c - a0) + xi * (d - a0) := by
    rw [← Int.mul_add, ← Int.mul_add]
    have h1 : (a - a0) + (b - a0) = (c - a0) + (d - a0) := by omega
    rw [h1]
  have hfact : P * ((qa + qb) - (qc + qd)) = (rc + rd) - (ra + rb) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add]
    omega
  constructor
  · cases Decidable.em ((qa + qb) - (qc + qd) ≤ -2) with
    | inl hlt =>
      have hm : P * ((qa + qb) - (qc + qd)) ≤ P * (-2) :=
        Int.mul_le_mul_of_nonneg_left hlt (by omega)
      have h2 : P * (-2) = -(2 * P) := by rw [Int.mul_neg, Int.mul_comm P 2]
      rw [h2] at hm
      omega
    | inr hlt =>
      omega
  · cases Decidable.em (2 ≤ (qa + qb) - (qc + qd)) with
    | inl hgt =>
      have hm : P * 2 ≤ P * ((qa + qb) - (qc + qd)) :=
        Int.mul_le_mul_of_nonneg_left hgt (by omega)
      have h2 : P * 2 = 2 * P := Int.mul_comm P 2
      rw [h2] at hm
      omega
    | inr hgt =>
      omega

/-- **A3 Theorem 6 (Part 2b — Exact Quarter-Arc Freiman-2 Pair Preservation):**
    On the blind observable quarter-arc bulk (`|r_i| < P/4`, i.e., `-P < 4*r ∧ 4*r < P`),
    `a + b = c + d` forces `qa + qb = qc + qd` IDENTICALLY over `ℤ`! -/
theorem a3_thm6_quarter_arc_freiman2 (P xi a0 a b c d qa qb qc qd ra rb rc rd : Int)
    (hP : 1 ≤ P) (hsum : a + b = c + d)
    (ha : P * qa + ra = xi * (a - a0)) (hb : P * qb + rb = xi * (b - a0))
    (hc : P * qc + rc = xi * (c - a0)) (hd : P * qd + rd = xi * (d - a0))
    (hra : -P < 4 * ra ∧ 4 * ra < P) (hrb : -P < 4 * rb ∧ 4 * rb < P)
    (hrc : -P < 4 * rc ∧ 4 * rc < P) (hrd : -P < 4 * rd ∧ 4 * rd < P) :
    qa + qb = qc + qd := by
  have hxi : xi * (a - a0) + xi * (b - a0) = xi * (c - a0) + xi * (d - a0) := by
    rw [← Int.mul_add, ← Int.mul_add]
    have h1 : (a - a0) + (b - a0) = (c - a0) + (d - a0) := by omega
    rw [h1]
  have hfact : P * ((qa + qb) - (qc + qd)) = (rc + rd) - (ra + rb) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add]
    omega
  have hD0 : (qa + qb) - (qc + qd) = 0 :=
    int_mul_eq_zero_of_abs_lt (by omega) hfact (by omega) (by omega)
  omega

/-- **A3 Theorem 6 (Part 3 — Exact Non-Wrapping Nearest-Integer Rounding Uniqueness):**
    If `P * q + r = P * m + err` with `|r| < P/2` and `|err| < P/2`, then `q = m` identically! -/
theorem a3_thm6_nowrap_exact_round (P q m r err : Int)
    (hP : 1 ≤ P) (heq : P * q + r = P * m + err)
    (hr : -P < 2 * r ∧ 2 * r < P) (herr : -P < 2 * err ∧ 2 * err < P) :
    q = m := by
  have hfact : P * (q - m) = err - r := by
    rw [Int.mul_sub]; omega
  have hD0 : q - m = 0 :=
    int_mul_eq_zero_of_abs_lt (by omega) hfact (by omega) (by omega)
  omega

/-! ## 3. Box Moments, Popular-Degree Retention, Re-Lift & Step-`t` Inequality -/

/-- Double factorial `(2s - 1)!!` for `s : Nat` (`doubleFact 0 = 1`, `doubleFact 1 = 1`, `doubleFact 2 = 3`, ...). -/
def doubleFact : Nat → Nat
  | 0 => 1
  | s + 1 => (2 * s + 1) * doubleFact s

/-- **1D Uniform Box Moment Dominance:**
    For all `R ≥ 1`, `R^2 < R * (R + 2)` (i.e. `R^2/4 < 3 Var`), AND `3^(s - 1) ≤ (2s - 1)!!` for all `s ≥ 1`. -/
theorem a4_w41_box_moment_core (R s : Nat) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    R * R < R * (R + 2) ∧ 3 ^ (s - 1) ≤ doubleFact s := by
  refine ⟨by rw [Nat.mul_add]; omega, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep1 : 3 ^ (k + 1 + 1 - 1) = 3 * 3 ^ (k + 1 - 1) := by
      have he1 : k + 1 + 1 - 1 = (k + 1 - 1) + 1 := by omega
      rw [he1, Nat.pow_succ, Nat.mul_comm]
    have hstep2 : doubleFact (k + 1 + 1) = (2 * (k + 1) + 1) * doubleFact (k + 1) := rfl
    rw [hstep1, hstep2]
    have hge3 : 3 ≤ 2 * (k + 1) + 1 := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left 3 hprev) (Nat.mul_le_mul_right _ hge3)

/-- **Popular-Degree Density Retention (Cleared Pure `Int`):**
    If `(D - e) * A^2 < D * sumDeg` and `D * sumDeg ≤ D * clean * A + (A - clean) * (del * A)`
    with `0 < A`, `0 < D`, `del < D`, then `(D - del - e) * A < (D - del) * clean`
    (i.e. `|A_clean| > (1 - ε / (1 - δ)) |A_cut|`). -/
theorem a4_w41_popular_degree_retention (D e del A clean sumDeg : Int)
    (hA : 1 ≤ A) (_hD : 1 ≤ D) (_hdel : del < D)
    (hlo : (D - e) * (A * A) < D * sumDeg)
    (hhi : D * sumDeg ≤ D * (clean * A) + (A - clean) * (del * A)) :
    (D - del - e) * A < (D - del) * clean := by
  have hcomb : (D - del - e) * (A * A) < (D - del) * (clean * A) := by
    have hrhs : D * (clean * A) + (A - clean) * (del * A) =
                (D - del) * (clean * A) + del * (A * A) := by
      rw [Int.sub_mul, Int.sub_mul]
      have h1 : A * (del * A) = del * (A * A) := by
        rw [← Int.mul_assoc A del A, Int.mul_comm A del, Int.mul_assoc del A A]
      have h2 : clean * (del * A) = del * (clean * A) := by
        rw [← Int.mul_assoc clean del A, Int.mul_comm clean del, Int.mul_assoc del clean A]
      rw [h1, h2]; omega
    rw [hrhs] at hhi
    have hsub : (D - del - e) * (A * A) = (D - e) * (A * A) - del * (A * A) := by
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]; omega
    rw [hsub]
    omega
  cases Decidable.em ((D - del) * clean ≤ (D - del - e) * A) with
  | inl hge =>
    have hm := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ A)
    have hl : (D - del) * clean * A = (D - del) * (clean * A) := Int.mul_assoc (D - del) clean A
    have hr : (D - del - e) * A * A = (D - del - e) * (A * A) := Int.mul_assoc (D - del - e) A A
    rw [hl, hr] at hm
    omega
  | inr hge =>
    omega

/-- **Canonical Zero-Wrap Re-Lift Uniqueness & Kernel Elimination:**
    1. If `|φ_y|, |φ_x0|, |φ_y0| < Q/4` and `φ_y + φ_x0 - φ_y0 = n * Q + r` with `|r| < Q/4`, then `n = 0`!
    2. If `|φ_1|, |φ_2|, |φ_3|, |φ_4| < Q/4` and `φ_1 + φ_2 - φ_3 - φ_4 = u * Q`, then `u = 0`! -/
theorem a4_w41_canonical_relift_zero_wrap (Q py px0 py0 r n p1 p2 p3 p4 u : Int)
    (hQ : 1 ≤ Q)
    (hpy : -Q < 4 * py ∧ 4 * py < Q) (hpx0 : -Q < 4 * px0 ∧ 4 * px0 < Q)
    (hpy0 : -Q < 4 * py0 ∧ 4 * py0 < Q) (hr : -Q < 4 * r ∧ 4 * r < Q)
    (hrelift : py + px0 - py0 = n * Q + r)
    (hp1 : -Q < 4 * p1 ∧ 4 * p1 < Q) (hp2 : -Q < 4 * p2 ∧ 4 * p2 < Q)
    (hp3 : -Q < 4 * p3 ∧ 4 * p3 < Q) (hp4 : -Q < 4 * p4 ∧ 4 * p4 < Q)
    (hquad : p1 + p2 - p3 - p4 = u * Q) :
    n = 0 ∧ u = 0 := by
  have hn : n = 0 := by
    have hfact : Q * n = py + px0 - py0 - r := by rw [Int.mul_comm Q n]; omega
    exact int_mul_eq_zero_of_abs_lt hQ hfact (by omega) (by omega)
  have hu : u = 0 := by
    have hfact : Q * u = p1 + p2 - p3 - p4 := by rw [Int.mul_comm Q u]; omega
    exact int_mul_eq_zero_of_abs_lt hQ hfact (by omega) (by omega)
  exact ⟨hn, hu⟩

/-- **Step-`t` Variance Inequality (`σ_i^2 ≤ 1/(128k)`, `m = 9k`):**
    `8192 * k < 27 * 2^(16 * k)` holds for ALL `k ≥ 1`, guaranteeing `(†)` at EVERY step `t = 0..k-1`! -/
theorem a4_w41_step_t_rescue_bound (k : Nat) (hk : 1 ≤ k) :
    8192 * k < 27 * 2 ^ (16 * k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have hprev := ih (by omega)
    have hpow : 2 ^ (16 * (m + 1 + 1)) = 2 ^ 16 * 2 ^ (16 * (m + 1)) := by
      have he : 16 * (m + 1 + 1) = 16 + 16 * (m + 1) := by omega
      rw [he, Nat.pow_add]
    have h16 : 2 ^ 16 = 65536 := rfl
    rw [hpow, h16]
    have hstep : 27 * (65536 * 2 ^ (16 * (m + 1))) = 65536 * (27 * 2 ^ (16 * (m + 1))) := by
      rw [← Nat.mul_assoc 27 65536, Nat.mul_comm 27 65536, Nat.mul_assoc 65536 27]
    rw [hstep]
    omega

/-- **Kernel Counterexample Witnesses for the Sharper Variance Threshold (`σ_i^2 ≤ 1/(64k)`):**
    1. At `k = 1`, Step-`t` LHS `2 * 2^-9` exceeds RHS `1 / (512 * 4)` (`2 * 2048 > 512`, i.e., `8×` violation).
    2. At `k = 10`, degraded retention `(1 - 3/40)^10 < 1/2` (`2 * 37^10 < 40^10`), breaking `n_t ≥ N/2`. -/
theorem a4_w41_part_e_step_t_counterexample :
    2 ^ 9 < 2 * 512 * 4 ∧ 2 * 37 ^ 10 < 40 ^ 10 := by
  decide

end SymmetryCenterZeroWrap

/-! ## Axiom Audit (Zero `Classical.choice`, Zero `sorryAx`, Zero `Lean.ofReduceBool`) -/
#print axioms SymmetryCenterZeroWrap.int_mul_eq_zero_of_abs_lt
#print axioms SymmetryCenterZeroWrap.int_mul_le_mul_of_nonneg
#print axioms SymmetryCenterZeroWrap.a1_thm3C_quadruple_pair_1d
#print axioms SymmetryCenterZeroWrap.a1_thm3C_quadruple_pair_list
#print axioms SymmetryCenterZeroWrap.a1_lemma3C1_linearity_margin
#print axioms SymmetryCenterZeroWrap.a1_thm3C_trigger_window_contradiction
#print axioms SymmetryCenterZeroWrap.a1_thm3C_linear_amplification
#print axioms SymmetryCenterZeroWrap.a1_thm3C_sum_muL_sq_bound
#print axioms SymmetryCenterZeroWrap.a1_thm3C_doubling_2d_le_K4
#print axioms SymmetryCenterZeroWrap.a1_thm3C_parity_entropy_291
#print axioms SymmetryCenterZeroWrap.a3_thm6_affine_decode
#print axioms SymmetryCenterZeroWrap.a3_thm6_quotient_jump_bound
#print axioms SymmetryCenterZeroWrap.a3_thm6_quarter_arc_freiman2
#print axioms SymmetryCenterZeroWrap.a3_thm6_nowrap_exact_round
#print axioms SymmetryCenterZeroWrap.a4_w41_box_moment_core
#print axioms SymmetryCenterZeroWrap.a4_w41_popular_degree_retention
#print axioms SymmetryCenterZeroWrap.a4_w41_canonical_relift_zero_wrap
#print axioms SymmetryCenterZeroWrap.a4_w41_step_t_rescue_bound
#print axioms SymmetryCenterZeroWrap.a4_w41_part_e_step_t_counterexample
