-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Init

/-!
# FinitaryPrimitives.lean

Standalone `Init`-only Lean 4.34.1 formalization (zero Mathlib, audited via `#print axioms`
with zero choice, zero unfinished proofs, and zero native evaluation) of finitary arithmetic primitives,
list Cauchy-Schwarz inequalities, discrete tent-kernel soundness and Markov arc bounds over
odd cyclic moduli, general-box rigidity lemmas, and color-partition potential bounds
(34 public theorems).
-/

namespace FinitaryPrimitives

/-! ## 0. Self-Contained Pure-`Nat` / Pure-`Int` Helpers -/

theorem nat_divmod_eq {M a q r : Nat} (hM : 0 < M) (hr : r < M) (heq : M * q + r = a) :
    a / M = q ∧ a % M = r := by
  have hdm : M * (a / M) + a % M = a := Nat.div_add_mod a M
  have hrm : a % M < M := Nat.mod_lt a hM
  have hq_eq : a / M = q := by
    cases Decidable.em (a / M + 1 ≤ q) with
    | inl h1 =>
      have hm := Nat.mul_le_mul_left M h1
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    | inr h1 =>
      cases Decidable.em (q + 1 ≤ a / M) with
      | inl h2 =>
        have hm := Nat.mul_le_mul_left M h2
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      | inr h2 =>
        omega
  rw [hq_eq] at hdm
  exact ⟨hq_eq, by omega⟩

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases Decidable.em (0 ≤ z) with
  | inl h =>
    exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -z := by omega
    have hprod : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hprod
    exact hprod

theorem int_mul_le_mul_of_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d := Int.mul_le_mul_of_nonneg_left hcd (by omega)
  omega

/-- Pure-`Int` absolute value (`0 ≤ intAbs z`, avoids `Nat` casts). -/
def intAbs (z : Int) : Int := if 0 ≤ z then z else -z

theorem intAbs_spec (z : Int) :
    (0 ≤ z ∧ intAbs z = z) ∨ (z < 0 ∧ intAbs z = -z) := by
  unfold intAbs
  cases Decidable.em (0 ≤ z) with
  | inl h =>
    left; exact ⟨h, by simp [h]⟩
  | inr h =>
    right; exact ⟨by omega, by simp [h]⟩

theorem intAbs_nonneg (z : Int) : 0 ≤ intAbs z := by
  cases intAbs_spec z with
  | inl h => omega
  | inr h => omega

theorem intAbs_ge_self (z : Int) : z ≤ intAbs z ∧ -z ≤ intAbs z := by
  cases intAbs_spec z with
  | inl h => exact ⟨by omega, by omega⟩
  | inr h => exact ⟨by omega, by omega⟩

theorem intAbs_sq (z : Int) : intAbs z * intAbs z = z * z := by
  cases intAbs_spec z with
  | inl h => rw [h.2]
  | inr h =>
    rw [h.2, Int.neg_mul, Int.mul_neg, Int.neg_neg]

/-! ## 1. A3 Lemma 4.1 & Theorem 4: Pure-`Int` Tent-Spectrum Soundness, Converse & Markov Arc -/

/-- Exact modular difference `(u - v) mod P` in `{0, ..., P - 1}` for `P ≥ 1`. -/
def modDiff (P u v : Nat) : Nat := (u % P + P - v % P) % P

/-- Cycle distance `dist_P(u, v) = min((u-v) mod P, (v-u) mod P) ∈ {0, ..., ⌊P/2⌋}`. -/
def distP (P u v : Nat) : Nat :=
  let d := modDiff P u v
  if d ≤ P / 2 then d else P - d

/-- Shifted pure-integer tent kernel `C_P(u - c) = P - 4 * dist_P(u, c)`. -/
def tentCAt (P c u : Nat) : Int := (P : Int) - 4 * (distP P u c : Int)

theorem modDiff_lt {P u v : Nat} (hP : 0 < P) : modDiff P u v < P :=
  Nat.mod_lt _ hP

theorem modDiff_eq_cases {P u v : Nat} (hP : 0 < P) :
    (v % P ≤ u % P ∧ modDiff P u v = u % P - v % P) ∨
    (u % P < v % P ∧ modDiff P u v = u % P + P - v % P) := by
  have hu : u % P < P := Nat.mod_lt u hP
  have hv : v % P < P := Nat.mod_lt v hP
  unfold modDiff
  cases Decidable.em (v % P ≤ u % P) with
  | inl h =>
    left
    have hmod : (u % P + P - v % P) % P = u % P - v % P :=
      (nat_divmod_eq hP (by omega : u % P - v % P < P)
        (by rw [Nat.mul_one]; omega : P * 1 + (u % P - v % P) = u % P + P - v % P)).2
    exact ⟨h, hmod⟩
  | inr h =>
    right
    have hmod : (u % P + P - v % P) % P = u % P + P - v % P :=
      (nat_divmod_eq hP (by omega : u % P + P - v % P < P)
        (by omega : P * 0 + (u % P + P - v % P) = u % P + P - v % P)).2
    exact ⟨by omega, hmod⟩

theorem distP_le_half {P u v : Nat} (hP : 0 < P) : distP P u v ≤ P / 2 := by
  have hlt := modDiff_lt (u := u) (v := v) hP
  unfold distP
  dsimp only
  cases Decidable.em (modDiff P u v ≤ P / 2) with
  | inl h =>
    simp only [h, ite_true]
  | inr h =>
    simp only [h, ite_false]; omega

theorem distP_eq_spec {P u v : Nat} (_hP : 0 < P) :
    (modDiff P u v ≤ P / 2 ∧ distP P u v = modDiff P u v) ∨
    (P / 2 < modDiff P u v ∧ distP P u v = P - modDiff P u v) := by
  unfold distP
  dsimp only
  cases Decidable.em (modDiff P u v ≤ P / 2) with
  | inl h =>
    left; exact ⟨h, by simp [h]⟩
  | inr h =>
    right; exact ⟨by omega, by simp [h]⟩

theorem distP_of_lt {P u v : Nat} (hP : 0 < P) :
    (v % P ≤ u % P ∧ distP P u v =
      if u % P - v % P ≤ P / 2 then u % P - v % P else P - (u % P - v % P)) ∨
    (u % P < v % P ∧ distP P u v =
      if v % P - u % P ≤ P / 2 then v % P - u % P else P - (v % P - u % P)) := by
  have hu : u % P < P := Nat.mod_lt u hP
  have hv : v % P < P := Nat.mod_lt v hP
  cases modDiff_eq_cases (u := u) (v := v) hP with
  | inl h =>
    left
    refine ⟨h.1, ?_⟩
    unfold distP
    dsimp only
    rw [h.2]
  | inr h =>
    right
    refine ⟨h.1, ?_⟩
    unfold distP
    dsimp only
    rw [h.2]
    cases Decidable.em (u % P + P - v % P ≤ P / 2) with
    | inl h1 =>
      cases Decidable.em (v % P - u % P ≤ P / 2) with
      | inl h2 =>
        simp only [h1, h2, ite_true]
        omega
      | inr h2 =>
        simp only [h1, h2, ite_true, ite_false]
        omega
    | inr h1 =>
      cases Decidable.em (v % P - u % P ≤ P / 2) with
      | inl h2 =>
        simp only [h1, h2, ite_true, ite_false]
        omega
      | inr h2 =>
        simp only [h1, h2, ite_false]
        omega

/-- Triangle inequality on the discrete cycle `ℤ/Pℤ`: `dist_P(u, w) ≤ dist_P(u, v) + dist_P(v, w)`. -/
theorem distP_triangle (P u v w : Nat) (hP : 0 < P) :
    distP P u w ≤ distP P u v + distP P v w := by
  have hu : u % P < P := Nat.mod_lt u hP
  have hv : v % P < P := Nat.mod_lt v hP
  have hw : w % P < P := Nat.mod_lt w hP
  have h1 := distP_eq_spec (u := u) (v := w) hP
  have h2 := distP_eq_spec (u := u) (v := v) hP
  have h3 := distP_eq_spec (u := v) (v := w) hP
  have m1 := modDiff_eq_cases (u := u) (v := w) hP
  have m2 := modDiff_eq_cases (u := u) (v := v) hP
  have m3 := modDiff_eq_cases (u := v) (v := w) hP
  cases m1 with
  | inl m1 =>
    cases m2 with
    | inl m2 =>
      cases m3 with
      | inl m3 => cases h1 <;> cases h2 <;> cases h3 <;> omega
      | inr m3 => cases h1 <;> cases h2 <;> cases h3 <;> omega
    | inr m2 =>
      cases m3 with
      | inl m3 => cases h1 <;> cases h2 <;> cases h3 <;> omega
      | inr m3 => cases h1 <;> cases h2 <;> cases h3 <;> omega
  | inr m1 =>
    cases m2 with
    | inl m2 =>
      cases m3 with
      | inl m3 => cases h1 <;> cases h2 <;> cases h3 <;> omega
      | inr m3 => cases h1 <;> cases h2 <;> cases h3 <;> omega
    | inr m2 =>
      cases m3 with
      | inl m3 => cases h1 <;> cases h2 <;> cases h3 <;> omega
      | inr m3 => cases h1 <;> cases h2 <;> cases h3 <;> omega

/-- **A3 Lemma 4.1 (Part 1 — Pure-Integer Diamond Norm):**
    For every odd `P ≥ 5` and every `u : Nat`, `|C_P(u)| + |S_P(u)| ≥ 4 * (P / 4) ≥ P - 3`,
    and `C_P(u)^2 + S_P(u)^2 ≥ 8 * (P / 4)^2`. -/
theorem a3_lemma41_diamond_norm (P u : Nat) (hP : 5 ≤ P) (hodd : P % 2 = 1) :
    4 * (P / 4 : Int) ≤ intAbs (tentCAt P 0 u) + intAbs (tentCAt P (P / 4) u) ∧
    (P : Int) - 3 ≤ 4 * (P / 4 : Int) ∧
    8 * ((P / 4 : Int) * (P / 4 : Int)) ≤
      tentCAt P 0 u * tentCAt P 0 u + tentCAt P (P / 4) u * tentCAt P (P / 4) u := by
  have hpos : 0 < P := by omega
  have hu : u % P < P := Nat.mod_lt u hpos
  have h0mod : 0 % P = 0 := (nat_divmod_eq hpos hpos (by omega : P * 0 + 0 = 0)).2
  have hq4mod : (P / 4) % P = P / 4 := (nat_divmod_eq hpos (by omega) (by omega : P * 0 + P / 4 = P / 4)).2
  have hd0 := distP_eq_spec (u := u) (v := 0) hpos
  have hdq := distP_eq_spec (u := u) (v := P / 4) hpos
  have hm0 := modDiff_eq_cases (u := u) (v := 0) hpos
  have hmq := modDiff_eq_cases (u := u) (v := P / 4) hpos
  rw [h0mod] at hm0
  rw [hq4mod] at hmq
  have hsum_abs : 4 * (P / 4 : Int) ≤ intAbs (tentCAt P 0 u) + intAbs (tentCAt P (P / 4) u) := by
    have ha1 := intAbs_ge_self (tentCAt P 0 u)
    have ha2 := intAbs_ge_self (tentCAt P (P / 4) u)
    dsimp only [tentCAt] at ha1 ha2 ⊢
    cases hm0 with
    | inl hm0 =>
      cases hmq with
      | inl hmq => cases hd0 <;> cases hdq <;> omega
      | inr hmq => cases hd0 <;> cases hdq <;> omega
    | inr hm0 =>
      cases hmq with
      | inl hmq => cases hd0 <;> cases hdq <;> omega
      | inr hmq => cases hd0 <;> cases hdq <;> omega
  have hq4_ge : (P : Int) - 3 ≤ 4 * (P / 4 : Int) := by omega
  have hsq : 8 * ((P / 4 : Int) * (P / 4 : Int)) ≤
             tentCAt P 0 u * tentCAt P 0 u + tentCAt P (P / 4) u * tentCAt P (P / 4) u := by
    let a : Int := intAbs (tentCAt P 0 u)
    let b : Int := intAbs (tentCAt P (P / 4) u)
    have hdiff_nn : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
    have h2ab : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
      have hid1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
      have hid2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
      omega
    have hlb : (4 * (P / 4 : Int)) * (4 * (P / 4 : Int)) ≤ (a + b) * (a + b) :=
      int_mul_le_mul_of_nonneg (by omega) (by omega) hsum_abs hsum_abs
    have h16 : (4 * (P / 4 : Int)) * (4 * (P / 4 : Int)) = 16 * ((P / 4 : Int) * (P / 4 : Int)) := by
      rw [Int.mul_assoc 4 (P / 4 : Int) (4 * (P / 4 : Int)),
          ← Int.mul_assoc (P / 4 : Int) 4 (P / 4 : Int),
          Int.mul_comm (P / 4 : Int) 4,
          Int.mul_assoc 4 (P / 4 : Int) (P / 4 : Int),
          ← Int.mul_assoc 4 4 ((P / 4 : Int) * (P / 4 : Int))]
      rfl
    have ha_sq : a * a = tentCAt P 0 u * tentCAt P 0 u := intAbs_sq _
    have hb_sq : b * b = tentCAt P (P / 4) u * tentCAt P (P / 4) u := intAbs_sq _
    rw [h16] at hlb
    rw [ha_sq, hb_sq] at h2ab
    omega
  exact ⟨hsum_abs, hq4_ge, hsq⟩

/-- **A3 Lemma 4.1 (Part 2 — Exact 4-Lipschitz Property on `ℤ/Pℤ`):**
    For any `P ≥ 1` and any `c, u, v : Nat`, `|C_P(u - c) - C_P(v - c)| ≤ 4 * dist_P(u, v)`. -/
theorem a3_lemma41_lipschitz (P c u v : Nat) (hP : 0 < P) :
    -(4 * (distP P u v : Int)) ≤ tentCAt P c u - tentCAt P c v ∧
    tentCAt P c u - tentCAt P c v ≤ 4 * (distP P u v : Int) := by
  have ht1 : distP P u c ≤ distP P u v + distP P v c := distP_triangle P u v c hP
  have ht2 : distP P v c ≤ distP P v u + distP P u c := distP_triangle P v u c hP
  have hsym : distP P v u = distP P u v := by
    have hm1 := distP_of_lt (u := u) (v := v) hP
    have hm2 := distP_of_lt (u := v) (v := u) hP
    cases hm1 with
    | inl hm1 =>
      cases hm2 with
      | inl hm2 =>
        have heq : u % P = v % P := by omega
        rw [hm1.2, hm2.2, heq]
      | inr hm2 =>
        rw [hm1.2, hm2.2]
    | inr hm1 =>
      cases hm2 with
      | inl hm2 =>
        rw [hm1.2, hm2.2]
      | inr hm2 => omega
  rw [hsym] at ht2
  dsimp only [tentCAt]
  exact ⟨by omega, by omega⟩

/-- **A3 Lemma 4.1 (Part 3 — General Shifted Antipodal Sign-Flip Identity):**
    For every odd `P ≥ 5` and any center `s` and point `u`,
    `C_P(u - (s + ⌊P/2⌋)) + C_P(u - s) ∈ [-2, +2]` (in fact ∈ `{-2, +2}`). -/
theorem a3_lemma41_antipodal_flip (P s u : Nat) (hP : 5 ≤ P) (hodd : P % 2 = 1) :
    -2 ≤ tentCAt P ((s + P / 2) % P) u + tentCAt P s u ∧
    tentCAt P ((s + P / 2) % P) u + tentCAt P s u ≤ 2 := by
  have hpos : 0 < P := by omega
  have hs : s % P < P := Nat.mod_lt s hpos
  have hu : u % P < P := Nat.mod_lt u hpos
  have hsp_mod : (s + P / 2) % P = if s % P + P / 2 < P then s % P + P / 2 else s % P + P / 2 - P := by
    have hsdm : P * (s / P) + s % P = s := Nat.div_add_mod s P
    cases Decidable.em (s % P + P / 2 < P) with
    | inl hlt =>
      have hm := (nat_divmod_eq hpos hlt (by omega : P * (s / P) + (s % P + P / 2) = s + P / 2)).2
      simp only [hlt, ite_true]; exact hm
    | inr hlt =>
      have hm := (nat_divmod_eq hpos (by omega : s % P + P / 2 - P < P)
        (by rw [Nat.mul_add, Nat.mul_one]; omega : P * (s / P + 1) + (s % P + P / 2 - P) = s + P / 2)).2
      simp only [hlt, ite_false]; exact hm
  let t : Nat := (s + P / 2) % P
  change -2 ≤ tentCAt P t u + tentCAt P s u ∧ tentCAt P t u + tentCAt P s u ≤ 2
  have ht_mod : t % P = t :=
    (nat_divmod_eq hpos (Nat.mod_lt _ hpos) (by omega : P * 0 + t = t)).2
  have hd1 := distP_eq_spec (u := u) (v := s) hpos
  have hd2 := distP_eq_spec (u := u) (v := t) hpos
  have hm1 := modDiff_eq_cases (u := u) (v := s) hpos
  have hm2 := modDiff_eq_cases (u := u) (v := t) hpos
  rw [ht_mod] at hm2
  dsimp only [tentCAt]
  cases Decidable.em (s % P + P / 2 < P) with
  | inl hlt =>
    have ht_val : t = s % P + P / 2 := by
      simp only [hlt, ite_true] at hsp_mod
      exact hsp_mod
    refine ⟨?_, ?_⟩
    · cases hm1 with
      | inl hm1 =>
        cases hm2 with
        | inl hm2 => cases hd1 <;> cases hd2 <;> omega
        | inr hm2 => cases hd1 <;> cases hd2 <;> omega
      | inr hm1 =>
        cases hm2 with
        | inl hm2 => cases hd1 <;> cases hd2 <;> omega
        | inr hm2 => cases hd1 <;> cases hd2 <;> omega
    · cases hm1 with
      | inl hm1 =>
        cases hm2 with
        | inl hm2 => cases hd1 <;> cases hd2 <;> omega
        | inr hm2 => cases hd1 <;> cases hd2 <;> omega
      | inr hm1 =>
        cases hm2 with
        | inl hm2 => cases hd1 <;> cases hd2 <;> omega
        | inr hm2 => cases hd1 <;> cases hd2 <;> omega
  | inr hlt =>
    have ht_val : t = s % P + P / 2 - P := by
      simp only [hlt, ite_false] at hsp_mod
      exact hsp_mod
    refine ⟨?_, ?_⟩
    · cases hm1 with
      | inl hm1 =>
        cases hm2 with
        | inl hm2 => cases hd1 <;> cases hd2 <;> omega
        | inr hm2 => cases hd1 <;> cases hd2 <;> omega
      | inr hm1 =>
        cases hm2 with
        | inl hm2 => cases hd1 <;> cases hd2 <;> omega
        | inr hm2 => cases hd1 <;> cases hd2 <;> omega
    · cases hm1 with
      | inl hm1 =>
        cases hm2 with
        | inl hm2 => cases hd1 <;> cases hd2 <;> omega
        | inr hm2 => cases hd1 <;> cases hd2 <;> omega
      | inr hm1 =>
        cases hm2 with
        | inl hm2 => cases hd1 <;> cases hd2 <;> omega
        | inr hm2 => cases hd1 <;> cases hd2 <;> omega

/-- Sum of `tentCAt P c (xi * x)` over a finite list `A : List Nat`. -/
def sumTent (P xi c : Nat) : List Nat → Int
  | [] => 0
  | x :: xs => tentCAt P c (xi * x) + sumTent P xi c xs

/-- Sum of cycle distances `dist_P(xi * x, c)` over `A : List Nat`. -/
def sumDist (P xi c : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => distP P (xi * x) c + sumDist P xi c xs

/-- Pure-integer tent energy `E_P(A; xi) = (∑ C_P(xi x))^2 + (∑ S_P(xi x))^2`. -/
def tentEnergy (P xi : Nat) (A : List Nat) : Int :=
  sumTent P xi 0 A * sumTent P xi 0 A + sumTent P xi (P / 4) A * sumTent P xi (P / 4) A

theorem sumTent_eq_linear (P xi c : Nat) (A : List Nat) :
    sumTent P xi c A = (P : Int) * (A.length : Int) - 4 * (sumDist P xi c A : Int) := by
  induction A with
  | nil =>
    simp only [sumTent, sumDist, List.length]
    omega
  | cons x xs ih =>
    simp only [sumTent, sumDist, List.length, tentCAt]
    have hlen : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [ih, hlen, Int.mul_add, Int.mul_one]
    omega

theorem sumTent_lipschitz_dev (P xi c s : Nat) (hP : 0 < P) (A : List Nat) :
    -(4 * (sumDist P xi c A : Int)) ≤ sumTent P xi s A - (A.length : Int) * tentCAt P s c ∧
    sumTent P xi s A - (A.length : Int) * tentCAt P s c ≤ 4 * (sumDist P xi c A : Int) := by
  induction A with
  | nil =>
    simp only [sumTent, sumDist, List.length]
    exact ⟨by omega, by omega⟩
  | cons x xs ih =>
    have hl := a3_lemma41_lipschitz P s (xi * x) c hP
    simp only [sumTent, sumDist, List.length]
    have hcast : ((xs.length + 1 : Nat) : Int) * tentCAt P s c =
                 (xs.length : Int) * tentCAt P s c + tentCAt P s c := by
      have h1 : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.one_mul]
    rw [hcast]
    exact ⟨by omega, by omega⟩

theorem sumTent_antipodal_lb (P xi s : Nat) (hP : 5 ≤ P) (hodd : P % 2 = 1) (A : List Nat) :
    -sumTent P xi s A - 2 * (A.length : Int) ≤ sumTent P xi ((s + P / 2) % P) A := by
  induction A with
  | nil =>
    simp only [sumTent, List.length]
    omega
  | cons x xs ih =>
    have hf := a3_lemma41_antipodal_flip P s (xi * x) hP hodd
    simp only [sumTent, List.length]
    omega

/-- **A3 Theorem 4 (Part 1 — Soundness: Bohr Average ⇒ Giant Pure-Integer Tent Energy):**
    For every odd `P ≥ 5`, finite `A`, frequency `xi`, and ANY center `c`:
    if `sumDist P xi c A ≤ D` and `0 ≤ 2 * (P / 4) * |A| - 4 * D`, then
    `(2 * (P / 4) * |A| - 4 * D)^2 ≤ tentEnergy P xi A`. -/
theorem a3_thm4_soundness (P xi c D : Nat) (A : List Nat)
    (hP : 5 ≤ P) (hodd : P % 2 = 1)
    (hD : sumDist P xi c A ≤ D)
    (hnn : 0 ≤ 2 * (P / 4 : Int) * (A.length : Int) - 4 * (D : Int)) :
    (2 * (P / 4 : Int) * (A.length : Int) - 4 * (D : Int)) *
    (2 * (P / 4 : Int) * (A.length : Int) - 4 * (D : Int)) ≤ tentEnergy P xi A := by
  have hpos : 0 < P := by omega
  have hdia := (a3_lemma41_diamond_norm P c hP hodd).1
  have hmax : 2 * (P / 4 : Int) ≤ intAbs (tentCAt P 0 c) ∨
              2 * (P / 4 : Int) ≤ intAbs (tentCAt P (P / 4) c) := by
    cases Decidable.em (2 * (P / 4 : Int) ≤ intAbs (tentCAt P 0 c)) with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr (by omega)
  have hbranch : ∀ s : Nat, 2 * (P / 4 : Int) ≤ intAbs (tentCAt P s c) →
      (2 * (P / 4 : Int) * (A.length : Int) - 4 * (D : Int)) *
      (2 * (P / 4 : Int) * (A.length : Int) - 4 * (D : Int)) ≤
      sumTent P xi s A * sumTent P xi s A := by
    intro s hs
    have hdev := sumTent_lipschitz_dev P xi c s hpos A
    have hprod : (2 * (P / 4 : Int)) * (A.length : Int) ≤ intAbs (tentCAt P s c) * (A.length : Int) :=
      Int.mul_le_mul_of_nonneg_right hs (by omega)
    have hlb : 2 * (P / 4 : Int) * (A.length : Int) - 4 * (D : Int) ≤ intAbs (sumTent P xi s A) := by
      have haS := intAbs_ge_self (sumTent P xi s A)
      cases intAbs_spec (tentCAt P s c) with
      | inl h =>
        rw [h.2, Int.mul_comm (tentCAt P s c) (A.length : Int)] at hprod
        omega
      | inr h =>
        rw [h.2, Int.neg_mul, Int.mul_comm (tentCAt P s c) (A.length : Int)] at hprod
        omega
    have hsq := int_mul_le_mul_of_nonneg hnn hnn hlb hlb
    rw [intAbs_sq] at hsq
    exact hsq
  unfold tentEnergy
  cases hmax with
  | inl h0 =>
    have h1 := hbranch 0 h0
    have h2 : 0 ≤ sumTent P xi (P / 4) A * sumTent P xi (P / 4) A := int_sq_nonneg _
    omega
  | inr hq =>
    have h1 := hbranch (P / 4) hq
    have h2 : 0 ≤ sumTent P xi 0 A * sumTent P xi 0 A := int_sq_nonneg _
    omega

/-- **A3 Theorem 4 (Part 2 — Converse: Giant Tent Energy ⇒ Explicit Cardinal-Center Concentration):**
    For every odd `P ≥ 5`, finite `A`, frequency `xi`, and cleared rational `α = num / den` (`num ≥ 0, den ≥ 1`):
    if `den^2 * tentEnergy P xi A ≥ 2 * (num * P * |A|)^2` (which implies `den * max(|∑C_P|, |∑S_P|) ≥ num * P * |A|`),
    then one of the four explicit cardinal centers `c ∈ {0, P/4, P/2, (P/2 + P/4) % P}` satisfies
    `4 * den * sumDist P xi c A ≤ ((den - num) * P + 2 * den) * |A|`. -/
theorem a3_thm4_converse (P xi : Nat) (num den : Int) (A : List Nat)
    (hP : 5 ≤ P) (hodd : P % 2 = 1) (hnum : 0 ≤ num) (hden : 1 ≤ den)
    (hE : 2 * (num * (P : Int) * (A.length : Int)) * (num * (P : Int) * (A.length : Int)) ≤
          den * den * tentEnergy P xi A) :
    ∃ c : Nat,
      (c = 0 ∨ c = P / 4 ∨ c = P / 2 ∨ c = (P / 2 + P / 4) % P) ∧
      4 * den * (sumDist P xi c A : Int) ≤ ((den - num) * (P : Int) + 2 * den) * (A.length : Int) := by
  let M : Int := num * (P : Int) * (A.length : Int)
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ num * (P : Int) := Int.mul_nonneg hnum (by omega)
    exact Int.mul_nonneg h1 (by omega)
  let sC : Int := sumTent P xi 0 A
  let sS : Int := sumTent P xi (P / 4) A
  have hpick : M ≤ den * intAbs sC ∨ M ≤ den * intAbs sS := by
    cases Decidable.em (M ≤ den * intAbs sC) with
    | inl h1 =>
      exact Or.inl h1
    | inr h1 =>
      cases Decidable.em (M ≤ den * intAbs sS) with
      | inl h2 =>
        exact Or.inr h2
      | inr h2 =>
        have hlt1 : den * intAbs sC + 1 ≤ M := by omega
        have hlt2 : den * intAbs sS + 1 ≤ M := by omega
        have ha1 : 0 ≤ den * intAbs sC := Int.mul_nonneg (by omega) (intAbs_nonneg sC)
        have ha2 : 0 ≤ den * intAbs sS := Int.mul_nonneg (by omega) (intAbs_nonneg sS)
        have hsq1 : (den * intAbs sC + 1) * (den * intAbs sC + 1) ≤ M * M :=
          int_mul_le_mul_of_nonneg (by omega) (by omega) hlt1 hlt1
        have hsq2 : (den * intAbs sS + 1) * (den * intAbs sS + 1) ≤ M * M :=
          int_mul_le_mul_of_nonneg (by omega) (by omega) hlt2 hlt2
        have hexp1 : (den * intAbs sC + 1) * (den * intAbs sC + 1) =
                     den * den * (sC * sC) + 2 * (den * intAbs sC) + 1 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]
          have hm : (den * intAbs sC) * (den * intAbs sC) = den * den * (sC * sC) := by
            rw [Int.mul_assoc den (intAbs sC) (den * intAbs sC),
                ← Int.mul_assoc (intAbs sC) den (intAbs sC),
                Int.mul_comm (intAbs sC) den,
                Int.mul_assoc den (intAbs sC) (intAbs sC),
                intAbs_sq, ← Int.mul_assoc den den (sC * sC)]
          rw [hm]; omega
        have hexp2 : (den * intAbs sS + 1) * (den * intAbs sS + 1) =
                     den * den * (sS * sS) + 2 * (den * intAbs sS) + 1 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]
          have hm : (den * intAbs sS) * (den * intAbs sS) = den * den * (sS * sS) := by
            rw [Int.mul_assoc den (intAbs sS) (den * intAbs sS),
                ← Int.mul_assoc (intAbs sS) den (intAbs sS),
                Int.mul_comm (intAbs sS) den,
                Int.mul_assoc den (intAbs sS) (intAbs sS),
                intAbs_sq, ← Int.mul_assoc den den (sS * sS)]
          rw [hm]; omega
        have hE' : 2 * (M * M) ≤ den * den * (sC * sC) + den * den * (sS * sS) := by
          dsimp only [tentEnergy, sC, sS, M] at hE ⊢
          rw [Int.mul_add] at hE
          have h2m : 2 * M * M = 2 * (M * M) := Int.mul_assoc 2 M M
          rw [h2m] at hE
          exact hE
        omega
  have hfinish : ∀ s : Nat, (s = 0 ∨ s = P / 4) → M ≤ den * intAbs (sumTent P xi s A) →
      ∃ c : Nat,
        (c = 0 ∨ c = P / 4 ∨ c = P / 2 ∨ c = (P / 2 + P / 4) % P) ∧
        4 * den * (sumDist P xi c A : Int) ≤ ((den - num) * (P : Int) + 2 * den) * (A.length : Int) := by
    intro s hs hbound
    have hrhs_id : ((den - num) * (P : Int) + 2 * den) * (A.length : Int) =
                   den * ((P : Int) * (A.length : Int)) - M + 2 * den * (A.length : Int) := by
      dsimp only [M]
      rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
      have h1 : den * (P : Int) * (A.length : Int) = den * ((P : Int) * (A.length : Int)) :=
        Int.mul_assoc den (P : Int) (A.length : Int)
      rw [h1]
    cases intAbs_spec (sumTent P xi s A) with
    | inl hpos_s =>
      refine ⟨s, by cases hs with | inl h => exact Or.inl h | inr h => exact Or.inr (Or.inl h), ?_⟩
      rw [hpos_s.2, sumTent_eq_linear] at hbound
      rw [Int.mul_sub] at hbound
      have h4 : den * (4 * (sumDist P xi s A : Int)) = 4 * den * (sumDist P xi s A : Int) := by
        rw [← Int.mul_assoc den 4, Int.mul_comm den 4]
      rw [h4] at hbound
      rw [hrhs_id]
      have h2dn : 0 ≤ 2 * den * (A.length : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
    | inr hneg_s =>
      let c : Nat := (s + P / 2) % P
      have hc_mem : c = 0 ∨ c = P / 4 ∨ c = P / 2 ∨ c = (P / 2 + P / 4) % P := by
        cases hs with
        | inl h0 =>
          right; right; left
          dsimp only [c]; rw [h0, Nat.zero_add]
          exact (nat_divmod_eq (by omega) (by omega) (by omega : P * 0 + P / 2 = P / 2)).2
        | inr hq =>
          right; right; right
          dsimp only [c]; rw [hq, Nat.add_comm]
      refine ⟨c, hc_mem, ?_⟩
      have hflip := sumTent_antipodal_lb P xi s hP hodd A
      have hmul_flip : den * (-sumTent P xi s A - 2 * (A.length : Int)) ≤ den * sumTent P xi c A :=
        Int.mul_le_mul_of_nonneg_left hflip (by omega)
      rw [hneg_s.2, Int.mul_neg] at hbound
      have h2d : den * (2 * (A.length : Int)) = 2 * den * (A.length : Int) := by
        rw [← Int.mul_assoc den 2, Int.mul_comm den 2]
      have h4c : den * (4 * (sumDist P xi c A : Int)) = 4 * den * (sumDist P xi c A : Int) := by
        rw [← Int.mul_assoc den 4, Int.mul_comm den 4]
      rw [Int.mul_sub, Int.mul_neg, h2d] at hmul_flip
      have hM_c : M - 2 * den * (A.length : Int) ≤ den * sumTent P xi c A := by omega
      rw [sumTent_eq_linear, Int.mul_sub, h4c] at hM_c
      rw [hrhs_id]
      omega
  cases hpick with
  | inl h0 => exact hfinish 0 (Or.inl rfl) h0
  | inr hq => exact hfinish (P / 4) (Or.inr rfl) hq

/-- Count of elements `x ∈ A` lying outside the Bohr arc `dist_P(xi * x, c) ≤ (rNum / rDen) * P`. -/
def countOutsideArc (P xi c rNum rDen : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
      (if rNum * P < rDen * distP P (xi * x) c then 1 else 0) + countOutsideArc P xi c rNum rDen xs

/-- **A3 Theorem 4 (Part 3 — Pure-`Nat` Markov Bohr-Arc Inequality):**
    For any rational radius `ρ = rNum / rDen`,
    `rNum * P * countOutsideArc P xi c rNum rDen A ≤ rDen * sumDist P xi c A`. -/
theorem a3_thm4_markov_arc (P xi c rNum rDen : Nat) (A : List Nat) :
    rNum * P * countOutsideArc P xi c rNum rDen A ≤ rDen * sumDist P xi c A := by
  induction A with
  | nil =>
    simp only [countOutsideArc, sumDist, Nat.mul_zero]
    exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [countOutsideArc, sumDist, Nat.mul_add]
    cases Decidable.em (rNum * P < rDen * distP P (xi * x) c) with
    | inl h =>
      simp only [h, ite_true, Nat.mul_one]
      omega
    | inr h =>
      simp only [h, ite_false, Nat.mul_zero]
      omega

/-- **Kernel Witness for Implication Direction ("equivalently" → "which implies"):**
    At `P = 5, A = [0], xi = 1`, `max(|∑C_5|, |∑S_5|) = 5 = 1 * 5 * 1` while `tentEnergy 5 1 [0] = 26 < 50`. -/
theorem a3_thm4_L62_reverse_witness :
    sumTent 5 1 0 [0] = 5 ∧ tentEnergy 5 1 [0] = 26 ∧ tentEnergy 5 1 [0] < 2 * 5 * 5 := by
  decide

/-! ## 2. A1 Lemma 3B.1, Lemma 3B.2 & Theorem 3B (Universal General-Box Rigidity Core) -/

/-- **Strict Boundary Inequality at `η = 1/32`:**
    With cleared denominators `P_sum = p / D`, `∑ p_i^2 = s2 / D^2`, `η = a / b`,
    keeping the positive dropped term `s2 > 0` proves `p < D` (`P_sum < 1`) STRICTLY
    even at the exact boundary `32 * a = b` (`η = 1/32`)! -/
theorem a1_lemma3B1_strict_bound (_D p s2 a b : Int)
    (_hD : 1 ≤ _D) (hp : 1 ≤ p) (hs2 : 1 ≤ s2) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (heta : 32 * a ≤ b)
    (hcs : b * (p * p) ≤ 16 * a * (p * p + _D * p - s2)) :
    p < _D := by
  cases Decidable.em (a = 0) with
  | inl ha0 =>
    rw [ha0] at hcs
    have hpp : 0 < p * p := Int.mul_pos hp hp
    have hbpp : 0 < b * (p * p) := Int.mul_pos hb hpp
    omega
  | inr ha0 =>
    have hap : 1 ≤ a := by omega
    have hterm : p * p + _D * p - s2 ≤ p * p + _D * p - 1 := by omega
    have hstep1 : 16 * a * (p * p + _D * p - s2) ≤ 16 * a * (p * p + _D * p - 1) :=
      Int.mul_le_mul_of_nonneg_left hterm (by omega)
    have hstep2 : 32 * a * (p * p) ≤ b * (p * p) :=
      Int.mul_le_mul_of_nonneg_right heta (Int.mul_nonneg (by omega) (by omega))
    have hcomb : 32 * a * (p * p) ≤ 16 * a * (p * p + _D * p - 1) := by omega
    have hexp : 16 * a * (p * p + _D * p - 1) =
                16 * a * (p * p) + 16 * a * (_D * p) - 16 * a := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one]
    rw [hexp] at hcomb
    have h32 : 32 * a * (p * p) = 2 * (16 * a * (p * p)) := by
      rw [← Int.mul_assoc 2 (16 * a) (p * p), ← Int.mul_assoc 2 16 a]
      rfl
    rw [h32] at hcomb
    have hstrict : 16 * a * (p * p) < 16 * a * (_D * p) := by omega
    cases Decidable.em (_D ≤ p) with
    | inl hge =>
      have hdp : _D * p ≤ p * p := Int.mul_le_mul_of_nonneg_right hge (by omega)
      have hmul : 16 * a * (_D * p) ≤ 16 * a * (p * p) :=
        Int.mul_le_mul_of_nonneg_left hdp (by omega)
      omega
    | inr hge =>
      omega

/-- **A1 Theorem 3B Step 1 Bound (`16η / (1 - 16η) ≤ 17η` at `η ≤ 10⁻⁷`):**
    Cleared denominator form for `η = a / b` (`10^7 * a ≤ b`, `a ≥ 0, b ≥ 1`). -/
theorem a1_lemma3B1_le_17_eta (a b : Int) (ha : 0 ≤ a) (hb : 1 ≤ b) (heta : 10000000 * a ≤ b) :
    16 * a * b ≤ 17 * a * (b - 16 * a) := by
  have hdiff : 17 * a * (b - 16 * a) - 16 * a * b = a * (b - 272 * a) := by
    rw [Int.mul_sub, Int.mul_sub]
    have h1 : 17 * a * b = 17 * (a * b) := Int.mul_assoc 17 a b
    have h2 : 16 * a * b = 16 * (a * b) := Int.mul_assoc 16 a b
    have h3 : 17 * a * (16 * a) = 272 * (a * a) := by
      rw [Int.mul_assoc 17 a (16 * a), ← Int.mul_assoc a 16 a, Int.mul_comm a 16,
          Int.mul_assoc 16 a a, ← Int.mul_assoc 17 16 (a * a)]
      rfl
    have h4 : a * (272 * a) = 272 * (a * a) := by
      rw [← Int.mul_assoc a 272 a, Int.mul_comm a 272, Int.mul_assoc 272 a a]
    rw [h1, h2, h3, h4]
    omega
  have hpos : 0 ≤ a * (b - 272 * a) := Int.mul_nonneg ha (by omega)
  omega

/-- **A1 Theorem 3B Step 4 Pure-Rational AM-GM Identity (`(1/80 + 12500u)^2 ≥ 625u`):**
    Cleared by `6400 * uDen^2` (`u = uNum / uDen`), zero square roots, zero rationals! -/
theorem a1_thm3B_amgm_cleared (uNum uDen : Int) :
    4000000 * uNum * uDen ≤ (uDen + 1000000 * uNum) * (uDen + 1000000 * uNum) := by
  have hsq : 0 ≤ (uDen - 1000000 * uNum) * (uDen - 1000000 * uNum) := int_sq_nonneg _
  have hid : (uDen + 1000000 * uNum) * (uDen + 1000000 * uNum) -
             (uDen - 1000000 * uNum) * (uDen - 1000000 * uNum) =
             4000000 * uNum * uDen := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc1 : uDen * (1000000 * uNum) = 1000000 * (uNum * uDen) := by
      rw [← Int.mul_assoc, Int.mul_comm uDen 1000000, Int.mul_assoc, Int.mul_comm uDen uNum]
    have hc2 : (1000000 * uNum) * uDen = 1000000 * (uNum * uDen) := Int.mul_assoc 1000000 uNum uDen
    have hc3 : 4000000 * uNum * uDen = 4000000 * (uNum * uDen) := Int.mul_assoc 4000000 uNum uDen
    rw [hc1, hc2, hc3]
    omega
  omega

/-- **A1 Theorem 3B Final Split Bound (`min(α, β) < 1/39`):**
    Cleared integer cardinalities `aG = |P∩G|, bG = |Q∩G|, G = |G|, B = |B|, aM = |P|, bM = |Q|`. -/
theorem a1_thm3B_final_split_bound (aG bG G B aM bM : Int)
    (haG : 0 ≤ aG) (hbG : 0 ≤ bG) (hG : 1 ≤ G) (hGB : G ≤ B)
    (hprod : 400 * (aG * bG) ≤ 9 * (G * G))
    (hsum : 99 * G ≤ 100 * (aG + bG))
    (haM : aM ≤ aG + (B - G)) (hbM : bM ≤ bG + (B - G))
    (hBG : 10000000 * (B - G) ≤ 17 * B) :
    39 * min aM bM < B := by
  have hminG : 40 * min aG bG < G := by
    have hcontra : ∀ u v : Int, 0 ≤ u → 0 ≤ v → u ≤ v →
        400 * (u * v) ≤ 9 * (G * G) → 99 * G ≤ 100 * (u + v) → 40 * u < G := by
      intro u v hu hv huv hpr hsu
      cases Decidable.em (G ≤ 40 * u) with
      | inl hge =>
        have hfv : G ≤ 40 * v := by omega
        have hquad : 0 ≤ (40 * u - G) * (40 * v - G) := Int.mul_nonneg (by omega) (by omega)
        have hexp : (40 * u - G) * (40 * v - G) = 1600 * (u * v) - 40 * G * (u + v) + G * G := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add]
          have h1 : (40 * u) * (40 * v) = 1600 * (u * v) := by
            rw [Int.mul_assoc 40 u (40 * v), ← Int.mul_assoc u 40 v, Int.mul_comm u 40,
                Int.mul_assoc 40 u v, ← Int.mul_assoc 40 40 (u * v)]
            rfl
          have h2 : (40 * u) * G = 40 * G * u := by
            rw [Int.mul_assoc 40 u G, Int.mul_comm u G, ← Int.mul_assoc 40 G u]
          have h3 : G * (40 * v) = 40 * G * v := by
            rw [← Int.mul_assoc G 40 v, Int.mul_comm G 40]
          rw [h1, h2, h3]; omega
        have hmul_su : 40 * G * (99 * G) ≤ 40 * G * (100 * (u + v)) :=
          Int.mul_le_mul_of_nonneg_left hsu (by omega)
        have h99 : 40 * G * (99 * G) = 3960 * (G * G) := by
          rw [Int.mul_assoc 40 G (99 * G), ← Int.mul_assoc G 99 G, Int.mul_comm G 99,
              Int.mul_assoc 99 G G, ← Int.mul_assoc 40 99 (G * G)]
          rfl
        have h100 : 40 * G * (100 * (u + v)) = 100 * (40 * G * (u + v)) := by
          rw [← Int.mul_assoc (40 * G) 100 (u + v), Int.mul_comm (40 * G) 100, Int.mul_assoc]
        rw [h99, h100] at hmul_su
        have hG2_pos : 0 < G * G := Int.mul_pos hG hG
        omega
      | inr hge =>
        omega
    cases Decidable.em (aG ≤ bG) with
    | inl hab =>
      have hm : min aG bG = aG := by omega
      rw [hm]
      exact hcontra aG bG haG hbG hab hprod hsum
    | inr hab =>
      have hm : min aG bG = bG := by omega
      rw [hm]
      have hprod' : 400 * (bG * aG) ≤ 9 * (G * G) := by rw [Int.mul_comm bG aG]; exact hprod
      have hsum' : 99 * G ≤ 100 * (bG + aG) := by rw [Int.add_comm bG aG]; exact hsum
      exact hcontra bG aG hbG haG (by omega) hprod' hsum'
  have hmin_tr : min aM bM ≤ min aG bG + (B - G) := by omega
  omega

/-- Finite sum and sum-of-squares over `List Int` for Lemma 3B.2 Cauchy–Schwarz core. -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def sumSqInt : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqInt xs

/-- **A1 Lemma 3B.2 Core (Exact Finite-List Cauchy–Schwarz over `ℤ`):**
    For every finite list `xs : List Int`, `(∑ xs)^2 ≤ xs.length * ∑ x^2`. -/
theorem a1_lemma3B2_list_cs (xs : List Int) :
    sumInt xs * sumInt xs ≤ (xs.length : Int) * sumSqInt xs := by
  induction xs with
  | nil =>
    simp only [sumInt, sumSqInt, List.length]
    omega
  | cons x xs ih =>
    have hsum_sq : ∀ ys : List Int, 0 ≤ (ys.length : Int) * (x * x) - 2 * x * sumInt ys + sumSqInt ys := by
      intro ys
      induction ys with
      | nil =>
        simp only [sumInt, sumSqInt, List.length]
        omega
      | cons y ys ih2 =>
        have hxy : 0 ≤ (x - y) * (x - y) := int_sq_nonneg (x - y)
        have hexp : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
        simp only [sumInt, sumSqInt, List.length]
        have hl : ((ys.length + 1 : Nat) : Int) * (x * x) = (ys.length : Int) * (x * x) + x * x := by
          have h1 : ((ys.length + 1 : Nat) : Int) = (ys.length : Int) + 1 := by omega
          rw [h1, Int.add_mul, Int.one_mul]
        have h2x : 2 * x * (y + sumInt ys) = 2 * (x * y) + 2 * x * sumInt ys := by
          rw [Int.mul_add, Int.mul_assoc 2 x y]
        rw [hl, h2x]
        omega
    have hdiff := hsum_sq xs
    simp only [sumInt, sumSqInt, List.length]
    have hl : ((xs.length + 1 : Nat) : Int) * (x * x + sumSqInt xs) =
              (xs.length : Int) * (x * x) + (xs.length : Int) * sumSqInt xs + x * x + sumSqInt xs := by
      have h1 : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.one_mul, Int.mul_add]
      omega
    have hlhs : (x + sumInt xs) * (x + sumInt xs) =
                x * x + 2 * x * sumInt xs + sumInt xs * sumInt xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (sumInt xs) x]
      have h2 : x * sumInt xs + x * sumInt xs = 2 * x * sumInt xs := by
        rw [Int.mul_assoc 2 x (sumInt xs)]; omega
      omega
    rw [hl, hlhs]
    omega

/-! ## 3. Mode A Pigeonhole, Mode B Density, Energy & Monotone-Doubling Bounds -/

/-- Sum of piece sizes `List Nat`. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_le_length_mul_max (bs : List Nat) (B : Nat)
    (hall : ∀ b, b ∈ bs → b ≤ B) : sumNat bs ≤ bs.length * B := by
  induction bs with
  | nil => simp only [sumNat, List.length, Nat.zero_mul]; exact Nat.le_refl 0
  | cons b tl ih =>
    have hb : b ≤ B := hall b (List.Mem.head tl)
    have htl : sumNat tl ≤ tl.length * B := ih (fun x hx => hall x (List.Mem.tail _ hx))
    simp only [sumNat, List.length]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **Mode A — Finite Rational Pigeonhole (Cleared Denominators):**
    If `bs` has length `1 ≤ bs.length ≤ M` and `N ≤ D * sumNat bs`, then there exists
    a single piece `b ∈ bs` with `N ≤ (D * M) * b` (giving `n_* ≥ N * 2^{-(C_α + C_b) k}`). -/
theorem a5_w4_modeA_pigeonhole (bs : List Nat) (N D M : Nat)
    (hne : bs ≠ []) (hM : bs.length ≤ M) (hsum : N ≤ D * sumNat bs) :
    ∃ b, b ∈ bs ∧ N ≤ (D * M) * b := by
  have hex_max : ∀ l : List Nat, l ≠ [] → ∃ m, m ∈ l ∧ ∀ x, x ∈ l → x ≤ m := by
    intro l
    induction l with
    | nil => intro h; exact False.elim (h rfl)
    | cons a tl ih =>
      intro _
      cases tl with
      | nil =>
        refine ⟨a, List.Mem.head [], ?_⟩
        intro x hx
        cases hx with
        | head => exact Nat.le_refl a
        | tail _ h => cases h
      | cons a2 tl2 =>
        have hrec := ih (by intro h; cases h)
        cases hrec with
        | intro m hm =>
          cases Decidable.em (m ≤ a) with
          | inl ham =>
            refine ⟨a, List.Mem.head _, ?_⟩
            intro x hx
            cases hx with
            | head => exact Nat.le_refl a
            | tail _ hxt => exact Nat.le_trans (hm.2 x hxt) ham
          | inr ham =>
            refine ⟨m, List.Mem.tail _ hm.1, ?_⟩
            intro x hx
            cases hx with
            | head => omega
            | tail _ hxt => exact hm.2 x hxt
  cases hex_max bs hne with
  | intro bstar hb =>
    refine ⟨bstar, hb.1, ?_⟩
    have hle1 : sumNat bs ≤ bs.length * bstar := sumNat_le_length_mul_max bs bstar hb.2
    have hle2 : bs.length * bstar ≤ M * bstar := Nat.mul_le_mul_right bstar hM
    have hle3 : D * sumNat bs ≤ D * (M * bstar) := Nat.mul_le_mul_left D (Nat.le_trans hle1 hle2)
    rw [← Nat.mul_assoc D M bstar] at hle3
    exact Nat.le_trans hsum hle3

/-- **Mode B — Cleared-Denominator Termination Density Bound:**
    From `Φ(j_*) ≤ Φ(0)` cleared as
    `N * S_end^θ * 2^(λ * d_0) * n_0^θ ≤ n_end * S_0^θ * 2^(λ * d_end) * n_end^θ`,
    together with `n_end ≤ S_end` (`K_{j_*} ≥ 1`), `S_0 ≤ 2^k * n_0` (`K_0 ≤ 2^k`),
    and `d_end ≤ C1 * k`, we prove `N ≤ n_end * 2^((θ + λ * C1) * k)`. -/
theorem a5_w4_modeB_density_bound (N n0 S0 nEnd SEnd k θ lam d0 dEnd C1 : Nat)
    (hn0 : 1 ≤ n0) (hnEnd : 1 ≤ nEnd)
    (hK_end : nEnd ≤ SEnd) (hK0 : S0 ≤ 2 ^ k * n0)
    (hdEnd : dEnd ≤ C1 * k)
    (hphi : N * SEnd ^ θ * 2 ^ (lam * d0) * n0 ^ θ ≤
            nEnd * S0 ^ θ * 2 ^ (lam * dEnd) * nEnd ^ θ) :
    N ≤ nEnd * 2 ^ ((θ + lam * C1) * k) := by
  have pow_mono_base : ∀ (a b e : Nat), a ≤ b → a ^ e ≤ b ^ e := by
    intro a b e hab
    induction e with
    | zero => exact Nat.le_refl 1
    | succ e ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.le_trans (Nat.mul_le_mul_right a ih) (Nat.mul_le_mul_left (b ^ e) hab)
  have pow2_mono : ∀ (a b : Nat), a ≤ b → 2 ^ a ≤ 2 ^ b := by
    intro a b hab
    obtain ⟨t, rfl⟩ : ∃ t, b = a + t := ⟨b - a, by omega⟩
    rw [Nat.pow_add]
    have hpos : 1 ≤ 2 ^ t := Nat.pow_pos (by omega)
    have hm := Nat.mul_le_mul_left (2 ^ a) hpos
    rw [Nat.mul_one] at hm
    exact hm
  have hS0_pow : S0 ^ θ ≤ (2 ^ k) ^ θ * n0 ^ θ := by
    have h1 := pow_mono_base S0 (2 ^ k * n0) θ hK0
    rw [Nat.mul_pow] at h1
    exact h1
  have hEnd_pow : nEnd ^ θ ≤ SEnd ^ θ := pow_mono_base nEnd SEnd θ hK_end
  have hd_pow : 2 ^ (lam * dEnd) ≤ 2 ^ (lam * C1 * k) := by
    have hle : lam * dEnd ≤ lam * (C1 * k) := Nat.mul_le_mul_left lam hdEnd
    rw [← Nat.mul_assoc lam C1 k] at hle
    exact pow2_mono _ _ hle
  have hd0_ge1 : 1 ≤ 2 ^ (lam * d0) := Nat.pow_pos (by omega)
  have hLHS : N * (nEnd ^ θ * n0 ^ θ) ≤ N * SEnd ^ θ * 2 ^ (lam * d0) * n0 ^ θ := by
    have h1 : N * nEnd ^ θ ≤ N * SEnd ^ θ := Nat.mul_le_mul_left N hEnd_pow
    have h2 : N * nEnd ^ θ * 1 ≤ N * SEnd ^ θ * 2 ^ (lam * d0) :=
      Nat.le_trans (Nat.mul_le_mul_right 1 h1) (Nat.mul_le_mul_left (N * SEnd ^ θ) hd0_ge1)
    rw [Nat.mul_one] at h2
    have h3 : N * nEnd ^ θ * n0 ^ θ ≤ N * SEnd ^ θ * 2 ^ (lam * d0) * n0 ^ θ :=
      Nat.mul_le_mul_right (n0 ^ θ) h2
    rw [Nat.mul_assoc N (nEnd ^ θ) (n0 ^ θ)] at h3
    exact h3
  have hRHS : nEnd * S0 ^ θ * 2 ^ (lam * dEnd) * nEnd ^ θ ≤
              (nEnd * 2 ^ ((θ + lam * C1) * k)) * (nEnd ^ θ * n0 ^ θ) := by
    have h1 : nEnd * S0 ^ θ ≤ nEnd * ((2 ^ k) ^ θ * n0 ^ θ) := Nat.mul_le_mul_left nEnd hS0_pow
    have h2 : nEnd * S0 ^ θ * 2 ^ (lam * dEnd) ≤
              nEnd * ((2 ^ k) ^ θ * n0 ^ θ) * 2 ^ (lam * C1 * k) :=
      Nat.le_trans (Nat.mul_le_mul_right (2 ^ (lam * dEnd)) h1)
        (Nat.mul_le_mul_left _ hd_pow)
    have h3 : nEnd * S0 ^ θ * 2 ^ (lam * dEnd) * nEnd ^ θ ≤
              nEnd * ((2 ^ k) ^ θ * n0 ^ θ) * 2 ^ (lam * C1 * k) * nEnd ^ θ :=
      Nat.mul_le_mul_right (nEnd ^ θ) h2
    have hpow_comb : (2 ^ k) ^ θ * 2 ^ (lam * C1 * k) = 2 ^ ((θ + lam * C1) * k) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_mul, Nat.mul_comm k θ]
    have hrearr : nEnd * ((2 ^ k) ^ θ * n0 ^ θ) * 2 ^ (lam * C1 * k) * nEnd ^ θ =
                  (nEnd * 2 ^ ((θ + lam * C1) * k)) * (nEnd ^ θ * n0 ^ θ) := by
      rw [← hpow_comb]
      calc nEnd * ((2 ^ k) ^ θ * n0 ^ θ) * 2 ^ (lam * C1 * k) * nEnd ^ θ
        _ = nEnd * (2 ^ k) ^ θ * n0 ^ θ * 2 ^ (lam * C1 * k) * nEnd ^ θ := by
              rw [← Nat.mul_assoc nEnd ((2 ^ k) ^ θ) (n0 ^ θ)]
        _ = nEnd * (2 ^ k) ^ θ * (n0 ^ θ * 2 ^ (lam * C1 * k)) * nEnd ^ θ := by
              rw [Nat.mul_assoc (nEnd * (2 ^ k) ^ θ) (n0 ^ θ) (2 ^ (lam * C1 * k))]
        _ = nEnd * (2 ^ k) ^ θ * (2 ^ (lam * C1 * k) * n0 ^ θ) * nEnd ^ θ := by
              rw [Nat.mul_comm (n0 ^ θ) (2 ^ (lam * C1 * k))]
        _ = (nEnd * ((2 ^ k) ^ θ * 2 ^ (lam * C1 * k))) * n0 ^ θ * nEnd ^ θ := by
              rw [← Nat.mul_assoc (nEnd * (2 ^ k) ^ θ) (2 ^ (lam * C1 * k)) (n0 ^ θ),
                  Nat.mul_assoc nEnd ((2 ^ k) ^ θ) (2 ^ (lam * C1 * k))]
        _ = (nEnd * ((2 ^ k) ^ θ * 2 ^ (lam * C1 * k))) * (n0 ^ θ * nEnd ^ θ) := by
              rw [Nat.mul_assoc]
        _ = (nEnd * ((2 ^ k) ^ θ * 2 ^ (lam * C1 * k))) * (nEnd ^ θ * n0 ^ θ) := by
              rw [Nat.mul_comm (n0 ^ θ) (nEnd ^ θ)]
    rw [hrearr] at h3
    exact h3
  have hchain : N * (nEnd ^ θ * n0 ^ θ) ≤ (nEnd * 2 ^ ((θ + lam * C1) * k)) * (nEnd ^ θ * n0 ^ θ) :=
    Nat.le_trans hLHS (Nat.le_trans hphi hRHS)
  have hpos : 0 < nEnd ^ θ * n0 ^ θ :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  exact Nat.le_of_mul_le_mul_right hchain hpos

/-- **Sharpened Lifted Additive Energy Bound:**
    Under `N ≤ n_* * 2^(C_* k)`, `S_A ≤ N * 2^k` (`K ≤ 2^k`), `1 ≤ k_* ≤ 2^(C_b k)`,
    and Cauchy–Schwarz `2 * n_*^4 ≤ S_A * k_* * (k_* + 1) * E_X`,
    proves `n_*^3 ≤ 2^((C_* + 2 * C_b + 1) * k) * E_X` (tighter by a factor of `2^k` than A5's `C_* + 2 C_b + 2`). -/
theorem a5_w4_lifted_energy_bound (N S_A nStar kStar E_X k CStar Cb : Nat)
    (hnStar : 1 ≤ nStar) (_hkStar : 1 ≤ kStar)
    (hn_lb : N ≤ nStar * 2 ^ (CStar * k))
    (hK : S_A ≤ N * 2 ^ k)
    (hpal : kStar ≤ 2 ^ (Cb * k))
    (hcs : 2 * nStar ^ 4 ≤ S_A * kStar * (kStar + 1) * E_X) :
    nStar ^ 3 ≤ 2 ^ ((CStar + 2 * Cb + 1) * k) * E_X := by
  have hkk : kStar * (kStar + 1) ≤ 2 * 2 ^ (2 * Cb * k) := by
    have h1 : kStar + 1 ≤ 2 * 2 ^ (Cb * k) := by
      have hp : 1 ≤ 2 ^ (Cb * k) := Nat.pow_pos (by omega)
      omega
    have h2 : kStar * (kStar + 1) ≤ 2 ^ (Cb * k) * (2 * 2 ^ (Cb * k)) :=
      Nat.le_trans (Nat.mul_le_mul_left kStar h1) (Nat.mul_le_mul_right _ hpal)
    have h3 : 2 ^ (Cb * k) * (2 * 2 ^ (Cb * k)) = 2 * 2 ^ (2 * Cb * k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (Cb * k)) 2, Nat.mul_assoc, ← Nat.pow_add]
      have he : Cb * k + Cb * k = 2 * Cb * k := by
        rw [Nat.mul_assoc 2 Cb k]; omega
      rw [he]
    rw [h3] at h2
    exact h2
  have hSA : S_A ≤ nStar * 2 ^ ((CStar + 1) * k) := by
    have h1 : S_A ≤ nStar * 2 ^ (CStar * k) * 2 ^ k :=
      Nat.le_trans hK (Nat.mul_le_mul_right (2 ^ k) hn_lb)
    have h2 : nStar * 2 ^ (CStar * k) * 2 ^ k = nStar * 2 ^ ((CStar + 1) * k) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_mul, Nat.one_mul]
    rw [h2] at h1
    exact h1
  have hprod : S_A * (kStar * (kStar + 1)) ≤ (2 * nStar) * 2 ^ ((CStar + 2 * Cb + 1) * k) := by
    have h1 : S_A * (kStar * (kStar + 1)) ≤
              (nStar * 2 ^ ((CStar + 1) * k)) * (2 * 2 ^ (2 * Cb * k)) :=
      Nat.le_trans (Nat.mul_le_mul_left S_A hkk) (Nat.mul_le_mul_right _ hSA)
    have h2 : (nStar * 2 ^ ((CStar + 1) * k)) * (2 * 2 ^ (2 * Cb * k)) =
              (2 * nStar) * 2 ^ ((CStar + 2 * Cb + 1) * k) := by
      calc (nStar * 2 ^ ((CStar + 1) * k)) * (2 * 2 ^ (2 * Cb * k))
        _ = nStar * (2 ^ ((CStar + 1) * k) * 2 * 2 ^ (2 * Cb * k)) := by
              rw [Nat.mul_assoc nStar, ← Nat.mul_assoc (2 ^ ((CStar + 1) * k)) 2]
        _ = nStar * (2 * 2 ^ ((CStar + 1) * k) * 2 ^ (2 * Cb * k)) := by
              rw [Nat.mul_comm (2 ^ ((CStar + 1) * k)) 2]
        _ = (2 * nStar) * (2 ^ ((CStar + 1) * k) * 2 ^ (2 * Cb * k)) := by
              rw [Nat.mul_assoc 2 (2 ^ ((CStar + 1) * k)), ← Nat.mul_assoc nStar 2, Nat.mul_comm nStar 2]
        _ = (2 * nStar) * 2 ^ ((CStar + 2 * Cb + 1) * k) := by
              rw [← Nat.pow_add]
              have he : (CStar + 1) * k + 2 * Cb * k = (CStar + 2 * Cb + 1) * k := by
                rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
              rw [he]
    rw [h2] at h1
    exact h1
  have hcs2 : (2 * nStar) * nStar ^ 3 ≤ (2 * nStar) * (2 ^ ((CStar + 2 * Cb + 1) * k) * E_X) := by
    have hlhs : (2 * nStar) * nStar ^ 3 = 2 * nStar ^ 4 := by
      rw [Nat.mul_assoc 2 nStar (nStar ^ 3), Nat.pow_succ nStar 3, Nat.mul_comm nStar (nStar ^ 3)]
    have hrhs1 : S_A * kStar * (kStar + 1) * E_X = S_A * (kStar * (kStar + 1)) * E_X := by
      rw [Nat.mul_assoc S_A kStar (kStar + 1)]
    have hrhs2 : S_A * (kStar * (kStar + 1)) * E_X ≤
                 (2 * nStar) * (2 ^ ((CStar + 2 * Cb + 1) * k) * E_X) := by
      rw [← Nat.mul_assoc (2 * nStar)]
      exact Nat.mul_le_mul_right E_X hprod
    rw [hlhs]
    exact Nat.le_trans hcs (hrhs1 ▸ hrhs2)
  exact Nat.le_of_mul_le_mul_left hcs2 (by omega)

/-- **Monotone Running Doubling Bound (`K̃_j = min_{t≤j} K_t`):**
    If `K̃_{j+1} ≤ K̃_j` (`sNext * dPrev ≤ sPrev * dNext`), `n_j ≤ 2 * n_{j+1}`, `d_{j+1} = d_j + 1`,
    and `λ ≥ 1`, then `Φ̃(j+1) ≤ Φ̃(j)` holds UNCONDITIONALLY for EVERY halving cut (even if raw `K_{j+1} > K_j`)! -/
theorem a5_w4_monotone_doubling_round2_rescue (nPrev nNext sPrev dPrev sNext dNext θ lam : Nat)
    (hlam : 1 ≤ lam) (hhalf : nPrev ≤ 2 * nNext)
    (hmono : sNext * dPrev ≤ sPrev * dNext) :
    nPrev * (sNext * dPrev) ^ θ ≤ nNext * (sPrev * dNext) ^ θ * 2 ^ lam := by
  have pow_mono : ∀ (a b e : Nat), a ≤ b → a ^ e ≤ b ^ e := by
    intro a b e hab
    induction e with
    | zero => exact Nat.le_refl 1
    | succ e ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.le_trans (Nat.mul_le_mul_right a ih) (Nat.mul_le_mul_left (b ^ e) hab)
  have h1 : (sNext * dPrev) ^ θ ≤ (sPrev * dNext) ^ θ := pow_mono _ _ θ hmono
  have h2 : 2 ≤ 2 ^ lam := by
    obtain ⟨t, rfl⟩ : ∃ t, lam = 1 + t := ⟨lam - 1, by omega⟩
    rw [Nat.pow_add, Nat.pow_one]
    have hp : 1 ≤ 2 ^ t := Nat.pow_pos (by omega)
    omega
  have h3 : nPrev * (sNext * dPrev) ^ θ ≤ (2 * nNext) * (sPrev * dNext) ^ θ :=
    Nat.le_trans (Nat.mul_le_mul_left nPrev h1) (Nat.mul_le_mul_right _ hhalf)
  have h4 : (2 * nNext) * (sPrev * dNext) ^ θ ≤ nNext * (sPrev * dNext) ^ θ * 2 ^ lam := by
    have hrew : (2 * nNext) * (sPrev * dNext) ^ θ = nNext * (sPrev * dNext) ^ θ * 2 := by
      rw [Nat.mul_comm 2 nNext, Nat.mul_assoc nNext 2, Nat.mul_comm 2 ((sPrev * dNext) ^ θ),
          ← Nat.mul_assoc]
    rw [hrew]
    exact Nat.mul_le_mul_left _ h2
  exact Nat.le_trans h3 h4

/-- **Kernel Witnesses for Hadamard 3-Cube (`A_Had-3cube`) Boundary Checks:**
    1. Round 1 under total `Hom_2` rank (`r = 4`, `Δd = -3`): `θ = 3` FAILS (`5^9 < 27 * 8 * 3^9`),
       whereas `θ = 4` SUCCEEDS (`5^12 > 27 * 8 * 3^12`).
    2. Round 2 with raw `K_j` at `λ = 1, θ = 3`: `K_next = 101/100 * K_j` on a 50/50 split (`n_j/n_{j+1} = 2`)
       FAILS (`2 * 100^3 < 2 * 101^3`!). -/
theorem a5_w4_ahad_3cube_audit_witnesses :
    5 ^ 9 < 27 * 8 * 3 ^ 9 ∧
    27 * 8 * 3 ^ 12 < 5 ^ 12 ∧
    2 * 100 ^ 3 < 2 * 101 ^ 3 := by
  decide

end FinitaryPrimitives

/-! ## Axiom Audit (Zero `Classical.choice`, Zero `sorryAx`, Zero `Lean.ofReduceBool`) -/
#print axioms FinitaryPrimitives.nat_divmod_eq
#print axioms FinitaryPrimitives.int_sq_nonneg
#print axioms FinitaryPrimitives.int_mul_le_mul_of_nonneg
#print axioms FinitaryPrimitives.intAbs_spec
#print axioms FinitaryPrimitives.intAbs_nonneg
#print axioms FinitaryPrimitives.intAbs_ge_self
#print axioms FinitaryPrimitives.intAbs_sq
#print axioms FinitaryPrimitives.modDiff_lt
#print axioms FinitaryPrimitives.modDiff_eq_cases
#print axioms FinitaryPrimitives.distP_le_half
#print axioms FinitaryPrimitives.distP_eq_spec
#print axioms FinitaryPrimitives.distP_of_lt
#print axioms FinitaryPrimitives.distP_triangle
#print axioms FinitaryPrimitives.a3_lemma41_diamond_norm
#print axioms FinitaryPrimitives.a3_lemma41_lipschitz
#print axioms FinitaryPrimitives.a3_lemma41_antipodal_flip
#print axioms FinitaryPrimitives.sumTent_eq_linear
#print axioms FinitaryPrimitives.sumTent_lipschitz_dev
#print axioms FinitaryPrimitives.sumTent_antipodal_lb
#print axioms FinitaryPrimitives.a3_thm4_soundness
#print axioms FinitaryPrimitives.a3_thm4_converse
#print axioms FinitaryPrimitives.a3_thm4_markov_arc
#print axioms FinitaryPrimitives.a3_thm4_L62_reverse_witness
#print axioms FinitaryPrimitives.a1_lemma3B1_strict_bound
#print axioms FinitaryPrimitives.a1_lemma3B1_le_17_eta
#print axioms FinitaryPrimitives.a1_thm3B_amgm_cleared
#print axioms FinitaryPrimitives.a1_thm3B_final_split_bound
#print axioms FinitaryPrimitives.a1_lemma3B2_list_cs
#print axioms FinitaryPrimitives.sumNat_le_length_mul_max
#print axioms FinitaryPrimitives.a5_w4_modeA_pigeonhole
#print axioms FinitaryPrimitives.a5_w4_modeB_density_bound
#print axioms FinitaryPrimitives.a5_w4_lifted_energy_bound
#print axioms FinitaryPrimitives.a5_w4_monotone_doubling_round2_rescue
#print axioms FinitaryPrimitives.a5_w4_ahad_3cube_audit_witnesses
