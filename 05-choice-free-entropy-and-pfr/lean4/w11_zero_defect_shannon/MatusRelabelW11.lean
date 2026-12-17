-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import ShannonCompilerW11
import MatusFamilyW11
import MatusWitnessW11

namespace MatusRelabelW11

open FarkasTransferW10 ShannonCompilerW11 MatusFamilyW11 MatusWitnessW11

def perms4 : List (List Nat) :=
  [[1, 2, 4, 8], [1, 2, 8, 4], [1, 4, 2, 8], [1, 4, 8, 2], [1, 8, 2, 4], [1, 8, 4, 2], [2, 1, 4, 8], [2, 1, 8, 4],
   [2, 4, 1, 8], [2, 4, 8, 1], [2, 8, 1, 4], [2, 8, 4, 1], [4, 1, 2, 8], [4, 1, 8, 2], [4, 2, 1, 8], [4, 2, 8, 1],
   [4, 8, 1, 2], [4, 8, 2, 1], [8, 1, 2, 4], [8, 1, 4, 2], [8, 2, 1, 4], [8, 2, 4, 1], [8, 4, 1, 2], [8, 4, 2, 1]]

def relMask (σ : List Nat) (m : Nat) : Nat :=
  cond (m.testBit 0) (σ.getD 0 0) 0 ||| cond (m.testBit 1) (σ.getD 1 0) 0 |||
    cond (m.testBit 2) (σ.getD 2 0) 0 ||| cond (m.testBit 3) (σ.getD 3 0) 0

def relRow (σ : List Nat) (r : LinRow) : LinRow := r.map (fun t => ⟨relMask σ t.idx, t.coeff⟩)

def famR (σ : List Nat) (s : Nat) (v : Nat → Int) : Int :=
  (s : Int) * evalRow (relRow σ nING) v + evalRow (relRow σ nIBC) v + (tri s : Int) * evalRow (relRow σ nX) v

def vK (m : Nat) : Int := [0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1].getD m 0

def vH0 (m : Nat) : Int := vP m + vK m

def hRel (n : Nat) (m : Nat) : Int := vH0 m + (n : Int) * vQ m

theorem evalRow_hRel (r : LinRow) (n : Nat) :
    evalRow r (hRel n) = evalRow r vH0 + (n : Int) * evalRow r vQ := by
  induction r with
  | nil => show (0 : Int) = 0 + (n : Int) * 0; rw [Int.mul_zero]; rfl
  | cons t rest ih =>
    show t.coeff * (vH0 t.idx + (n : Int) * vQ t.idx) + evalRow rest (hRel n) =
      (t.coeff * vH0 t.idx + evalRow rest vH0) + (n : Int) * (t.coeff * vQ t.idx + evalRow rest vQ)
    rw [ih, Int.mul_add, Int.mul_add, Int.mul_left_comm t.coeff (n : Int)]
    omega

def cls (x0 x1 y0 y1 z0 z1 : Int) : Bool :=
  (decide (x0 ≤ 0) && decide (x1 ≤ 0) && decide (y0 ≤ 0) && decide (y1 ≤ 0) && decide (z0 ≤ 0) && decide (z1 ≤ 0)) ||
  (decide (x0 = 1) && decide (x1 = 0) && decide (y0 ≤ 0) && decide (y1 ≤ 0) && decide (z0 ≤ 0) && decide (z1 ≤ -1)) ||
  (decide (x0 = 1) && decide (x1 = 0) && decide (y0 ≤ 0) && decide (y1 ≤ 0) && decide (z0 ≤ -1) && decide (z1 ≤ 0)) ||
  (decide (x0 = 1) && decide (x1 = 0) && decide (y0 ≤ 0) && decide (y1 ≤ -1) && decide (z0 ≤ 0) && decide (z1 ≤ 0))

theorem classes_ok : ∀ σ, σ ∈ perms4 →
    cls (evalRow (relRow σ nING) vH0) (evalRow (relRow σ nING) vQ) (evalRow (relRow σ nIBC) vH0)
      (evalRow (relRow σ nIBC) vQ) (evalRow (relRow σ nX) vH0) (evalRow (relRow σ nX) vQ) = true := by decide

theorem le_tri (t : Nat) : t ≤ tri t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ k ih => show k + 1 ≤ tri k + (k + 1); omega

theorem member_from_class (x0 x1 y0 y1 z0 z1 : Int) (t n : Nat) (ht : t ≤ n) (hn : 1 ≤ n)
    (hc : cls x0 x1 y0 y1 z0 z1 = true) :
    (t : Int) * (x0 + (n : Int) * x1) + (y0 + (n : Int) * y1) + (tri t : Int) * (z0 + (n : Int) * z1) ≤ 0 := by
  have hT : (t : Int) ≤ (tri t : Int) := Int.ofNat_le.mpr (le_tri t)
  have hTn : (tri t : Int) ≤ (tri t : Int) * (n : Int) := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (n : Int) by omega) (Int.natCast_nonneg (tri t))
    rw [Int.mul_one] at this
    exact this
  have h0t : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
  have h0n : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  have h0T : (0 : Int) ≤ (tri t : Int) := Int.natCast_nonneg _
  unfold cls at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ | ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩) | ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩) |
      ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩
  · have e1 : (n : Int) * x1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a2
    have e2 : (n : Int) * y1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a4
    have e3 : (n : Int) * z1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a6
    have f1 : (t : Int) * (x0 + (n : Int) * x1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0t (by omega)
    have f3 : (tri t : Int) * (z0 + (n : Int) * z1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0T (by omega)
    omega
  · subst a1; subst a2
    have e2 : (n : Int) * y1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a4
    have e3 : (n : Int) * z1 ≤ (n : Int) * (-1) := Int.mul_le_mul_of_nonneg_left a6 h0n
    have f3 : (tri t : Int) * (z0 + (n : Int) * z1) ≤ (tri t : Int) * (-(n : Int)) :=
      Int.mul_le_mul_of_nonneg_left (by omega) h0T
    rw [Int.mul_neg] at f3
    rw [Int.mul_zero, Int.add_zero, Int.mul_one]
    omega
  · subst a1; subst a2
    have e2 : (n : Int) * y1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a4
    have e3 : (n : Int) * z1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a6
    have f3 : (tri t : Int) * (z0 + (n : Int) * z1) ≤ (tri t : Int) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) h0T
    rw [Int.mul_neg, Int.mul_one] at f3
    rw [Int.mul_zero, Int.add_zero, Int.mul_one]
    omega
  · subst a1; subst a2
    have e2 : (n : Int) * y1 ≤ (n : Int) * (-1) := Int.mul_le_mul_of_nonneg_left a4 h0n
    have e3 : (n : Int) * z1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0n a6
    have f3 : (tri t : Int) * (z0 + (n : Int) * z1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0T (by omega)
    rw [Int.mul_zero, Int.add_zero, Int.mul_one]
    rw [Int.mul_neg, Int.mul_one] at e2
    omega

theorem shannon_H0 : (∀ e, e ∈ elems4 → evalRow e.row vH0 ≤ 0) ∧ vH0 0 = 0 := by decide

theorem hRel_poly (n : Nat) : IsPoly (hRel n) := by
  refine ⟨fun e he => ?_, ?_⟩
  · rw [evalRow_hRel]
    have h1 := shannon_H0.1 e he
    have h2 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) (shannon_parts.2.1 e he)
    omega
  · show vH0 0 + (n : Int) * vQ 0 = 0
    rw [shannon_H0.2]
    show 0 + (n : Int) * 0 = 0
    rw [Int.mul_zero]
    rfl

theorem base_values : evalRow nING vH0 = 1 ∧ evalRow nING vQ = 0 ∧ evalRow nIBC vH0 = 0 ∧ evalRow nIBC vQ = -1 ∧
    evalRow nX vH0 = 0 ∧ evalRow nX vQ = 0 := by decide

theorem all_relabellings_do_not_suffice (n : Nat) (hn : 1 ≤ n) :
    ∃ v : Nat → Int, IsPoly v ∧ (∀ σ, σ ∈ perms4 → ∀ t, t ≤ n → famR σ t v ≤ 0) ∧ 0 < famV (n + 1) v := by
  refine ⟨hRel n, hRel_poly n, fun σ hσ t ht => ?_, ?_⟩
  · unfold famR
    rw [evalRow_hRel, evalRow_hRel, evalRow_hRel]
    exact member_from_class _ _ _ _ _ _ t n ht hn (classes_ok σ hσ)
  · unfold famV
    rw [evalRow_hRel, evalRow_hRel, evalRow_hRel]
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := base_values
    rw [b1, b2, b3, b4, b5, b6]
    simp only [Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add, Int.mul_neg]
    omega

theorem perms4_complete : perms4.length = 24 ∧ perms4.Nodup ∧
    (∀ σ, σ ∈ perms4 → σ.length = 4 ∧ ∀ x, x ∈ [1, 2, 4, 8] → x ∈ σ) := by decide

theorem identity_relabelling (s : Nat) (v : Nat → Int) : famR [1, 2, 4, 8] s v = famV s v := by
  have e1 : relRow [1, 2, 4, 8] nING = nING := by decide
  have e2 : relRow [1, 2, 4, 8] nIBC = nIBC := by decide
  have e3 : relRow [1, 2, 4, 8] nX = nX := by decide
  unfold famR famV
  rw [e1, e2, e3]

end MatusRelabelW11
