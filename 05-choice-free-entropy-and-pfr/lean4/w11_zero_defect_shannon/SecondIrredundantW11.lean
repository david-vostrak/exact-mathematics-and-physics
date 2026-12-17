-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import ShannonCompilerW11
import MatusFamilyW11
import MatusWitnessW11
import FamilyCompilerW11
import SecondFamilyW11
import MatusRelabelW11
import CrossIndependenceW11
import MatusIrredundantW11

namespace SecondIrredundantW11

open FarkasTransferW10 ShannonCompilerW11 MatusFamilyW11 MatusWitnessW11 FamilyCompilerW11 SecondFamilyW11
open MatusRelabelW11 CrossIndependenceW11 MatusIrredundantW11

def vV9 (m : Nat) : Int := [0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1].getD m 0

def hJ (n : Nat) (m : Nat) : Int :=
  (2 * (n : Int) + 1) * wP m + ((n : Int) * (n : Int) - 1) * wQ m + 2 * vG m + (2 * (n : Int) + 1) * vV9 m

theorem evalRow_hJ (r : LinRow) (n : Nat) :
    evalRow r (hJ n) = (2 * (n : Int) + 1) * evalRow r wP + ((n : Int) * (n : Int) - 1) * evalRow r wQ +
      2 * evalRow r vG + (2 * (n : Int) + 1) * evalRow r vV9 :=
  evalRow_lin4 r _ _ _ _ wP wQ vG vV9

def sumS2 (σ : List Nat) (h : Nat → Int) : Int := evalRow (relRow σ nING2) h + evalRow (relRow σ nX) h

def clsJ (σ : List Nat) : Bool :=
  let sP := sumS2 σ wP
  let sQ := sumS2 σ wQ
  let sG := sumS2 σ vG
  let s9 := sumS2 σ vV9
  decide (evalRow (relRow σ nIBC) wP ≤ 0) && decide (evalRow (relRow σ nIBC) wQ ≤ 0) &&
  decide (evalRow (relRow σ nIBC) vG ≤ 0) && decide (evalRow (relRow σ nIBC) vV9 ≤ 0) &&
  decide (evalRow (relRow σ nX) wP ≤ 0) && decide (evalRow (relRow σ nX) wQ ≤ 0) &&
  decide (evalRow (relRow σ nX) vG ≤ 0) && decide (evalRow (relRow σ nX) vV9 ≤ 0) &&
  decide (sQ ≤ 0) && decide (sP + s9 ≤ 0) && decide (sP - sQ + 2 * sG + s9 ≤ 0)

theorem classesJ_ok : ∀ σ, σ ∈ perms4 → σ ≠ [1, 2, 4, 8] → σ ≠ [2, 1, 4, 8] → clsJ σ = true := by decide

theorem poly_bound2 (n : Int) (hn : 0 ≤ n) (sP sQ sG s9 : Int)
    (h1 : sQ ≤ 0) (h2 : sP + s9 ≤ 0) (h3 : sP - sQ + 2 * sG + s9 ≤ 0) :
    (2 * n + 1) * sP + (n * n - 1) * sQ + 2 * sG + (2 * n + 1) * s9 ≤ 0 := by
  have e1 : (2 * n + 1) * sP = 2 * (n * sP) + sP := by rw [Int.add_mul, Int.mul_assoc, Int.one_mul]
  have e2 : (n * n - 1) * sQ = n * n * sQ - sQ := by rw [Int.sub_mul, Int.one_mul]
  have e4 : (2 * n + 1) * s9 = 2 * (n * s9) + s9 := by rw [Int.add_mul, Int.mul_assoc, Int.one_mul]
  have e5 : n * (sP + s9) = n * sP + n * s9 := Int.mul_add _ _ _
  rw [e1, e2, e4]
  have a := Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg hn hn) h1
  have b := Int.mul_nonpos_of_nonneg_of_nonpos hn h2
  omega

theorem member2_off_base (σ : List Nat) (hσ : σ ∈ perms4) (hne : σ ≠ [1, 2, 4, 8]) (hne2 : σ ≠ [2, 1, 4, 8])
    (n : Nat) (hn : 1 ≤ n) (t : Nat) : famGR σ t (hJ n) ≤ 0 := by
  have hc := classesJ_ok σ hσ hne hne2
  unfold clsJ at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, z1⟩, z2⟩, z3⟩, z4⟩, p1⟩, p2⟩, p3⟩ := hc
  unfold sumS2 at p1 p2 p3
  unfold famGR
  rw [evalRow_hJ, evalRow_hJ, evalRow_hJ]
  have hn' : (1 : Int) ≤ (n : Int) := by omega
  have w1 : (0 : Int) ≤ 2 * (n : Int) + 1 := by omega
  have w2 : (0 : Int) ≤ (n : Int) * (n : Int) - 1 := by
    have := Int.mul_le_mul_of_nonneg_right hn' (show (0 : Int) ≤ (n : Int) by omega)
    omega
  have hpb := poly_bound2 (n : Int) (by omega) _ _ _ _ p1 p2 p3
  generalize evalRow (relRow σ nING2) wP = xP at hpb ⊢
  generalize evalRow (relRow σ nING2) wQ = xQ at hpb ⊢
  generalize evalRow (relRow σ nING2) vG = xG at hpb ⊢
  generalize evalRow (relRow σ nING2) vV9 = x9 at hpb ⊢
  generalize evalRow (relRow σ nX) wP = zP at hpb z1 ⊢
  generalize evalRow (relRow σ nX) wQ = zQ at hpb z2 ⊢
  generalize evalRow (relRow σ nX) vG = zG at hpb z3 ⊢
  generalize evalRow (relRow σ nX) vV9 = z9 at hpb z4 ⊢
  generalize evalRow (relRow σ nIBC) wP = yP at y1 ⊢
  generalize evalRow (relRow σ nIBC) wQ = yQ at y2 ⊢
  generalize evalRow (relRow σ nIBC) vG = yG at y3 ⊢
  generalize evalRow (relRow σ nIBC) vV9 = y9 at y4 ⊢
  generalize 2 * (n : Int) + 1 = a at w1 hpb ⊢
  generalize (n : Int) * (n : Int) - 1 = b at w2 hpb ⊢
  have Y : a * yP + b * yQ + 2 * yG + a * y9 ≤ 0 := by
    have := Int.mul_nonpos_of_nonneg_of_nonpos w1 y1
    have := Int.mul_nonpos_of_nonneg_of_nonpos w2 y2
    have := Int.mul_nonpos_of_nonneg_of_nonpos w1 y4
    omega
  have Z : a * zP + b * zQ + 2 * zG + a * z9 ≤ 0 := by
    have := Int.mul_nonpos_of_nonneg_of_nonpos w1 z1
    have := Int.mul_nonpos_of_nonneg_of_nonpos w2 z2
    have := Int.mul_nonpos_of_nonneg_of_nonpos w1 z4
    omega
  have XZ : (a * xP + b * xQ + 2 * xG + a * x9) + (a * zP + b * zQ + 2 * zG + a * z9) ≤ 0 := by
    have e : (a * xP + b * xQ + 2 * xG + a * x9) + (a * zP + b * zQ + 2 * zG + a * z9) =
        a * (xP + zP) + b * (xQ + zQ) + 2 * (xG + zG) + a * (x9 + z9) := by
      simp only [Int.mul_add]
      omega
    rw [e]
    exact hpb
  generalize a * xP + b * xQ + 2 * xG + a * x9 = X at XZ ⊢
  generalize a * zP + b * zQ + 2 * zG + a * z9 = Zs at XZ Z ⊢
  generalize a * yP + b * yQ + 2 * yG + a * y9 = Ys at Y ⊢
  have hT : (t : Int) ≤ (tri t : Int) := Int.ofNat_le.mpr (le_tri t)
  have h0t : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
  have k1 : (tri t : Int) * Zs ≤ (t : Int) * Zs := Int.mul_le_mul_of_nonpos_right hT Z
  have k2 : (t : Int) * (X + Zs) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0t XZ
  rw [Int.mul_add] at k2
  omega

theorem base_values_J : evalRow nING2 wP = 1 ∧ evalRow nING2 wQ = 0 ∧ evalRow nING2 vG = 0 ∧ evalRow nING2 vV9 = 0 ∧
    evalRow nIBC wP = 0 ∧ evalRow nIBC wQ = -1 ∧ evalRow nIBC vG = 0 ∧ evalRow nIBC vV9 = 0 ∧
    evalRow nX wP = 0 ∧ evalRow nX wQ = 0 ∧ evalRow nX vG = -1 ∧ evalRow nX vV9 = 0 := by decide

theorem famG_hJ (n t : Nat) :
    famG nING2 nIBC nX t (hJ n) = 1 - ((t : Int) - (n : Int)) * ((t : Int) - (n : Int)) := by
  unfold famG
  rw [evalRow_hJ, evalRow_hJ, evalRow_hJ]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := base_values_J
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]
  have hT := two_tri t
  generalize (tri t : Int) = T at hT ⊢
  generalize (t : Int) = S at hT ⊢
  generalize (n : Int) = N
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_neg, Int.mul_add, Int.mul_sub,
    Int.sub_mul]
  rw [Int.mul_left_comm S 2 N, Int.mul_comm N S]
  omega

theorem hJ_poly (n : Nat) (hn : 1 ≤ n) : IsPoly (hJ n) := by
  have sG : (∀ e, e ∈ elems4 → evalRow e.row vG ≤ 0) ∧ vG 0 = 0 := ⟨shannon_parts.2.2, rfl⟩
  have s9 : (∀ e, e ∈ elems4 → evalRow e.row vV9 ≤ 0) ∧ vV9 0 = 0 := by decide
  have hn' : (1 : Int) ≤ (n : Int) := by omega
  have w2 : (0 : Int) ≤ (n : Int) * (n : Int) - 1 := by
    have := Int.mul_le_mul_of_nonneg_right hn' (show (0 : Int) ≤ (n : Int) by omega)
    omega
  refine ⟨fun e he => ?_, ?_⟩
  · rw [evalRow_hJ]
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ 2 * (n : Int) + 1 by omega) (shannon_parts2.1 e he)
    have := Int.mul_nonpos_of_nonneg_of_nonpos w2 (shannon_parts2.2.1 e he)
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ 2 by omega) (sG.1 e he)
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ 2 * (n : Int) + 1 by omega) (s9.1 e he)
    omega
  · show (2 * (n : Int) + 1) * wP 0 + ((n : Int) * (n : Int) - 1) * wQ 0 + 2 * vG 0 + (2 * (n : Int) + 1) * vV9 0 = 0
    have p0 : wP 0 = 0 := rfl
    have q0 : wQ 0 = 0 := rfl
    rw [p0, q0, sG.2, s9.2]
    simp only [Int.mul_zero, Int.add_zero]

theorem swap_is_same_member (t : Nat) (v : Nat → Int) : famGR [2, 1, 4, 8] t v = famG nING2 nIBC nX t v := by
  have e1 : relRow [2, 1, 4, 8] nING2 = [⟨2, 1⟩, ⟨1, 1⟩, ⟨3, -1⟩, ⟨6, -1⟩, ⟨5, -1⟩, ⟨7, 1⟩, ⟨10, -1⟩, ⟨9, -1⟩, ⟨11, 1⟩, ⟨12, 1⟩] := by
    decide
  have e2 : relRow [2, 1, 4, 8] nIBC = [⟨4, 1⟩, ⟨6, -1⟩, ⟨5, -1⟩, ⟨7, 1⟩] := by decide
  have e3 : relRow [2, 1, 4, 8] nX = [⟨2, 1⟩, ⟨1, 1⟩, ⟨3, -2⟩, ⟨6, -1⟩, ⟨5, -1⟩, ⟨7, 2⟩] := by decide
  have f1 : evalRow (relRow [2, 1, 4, 8] nING2) v = evalRow nING2 v := by
    rw [e1]; simp only [evalRow, nING2]; omega
  have f2 : evalRow (relRow [2, 1, 4, 8] nIBC) v = evalRow nIBC v := by
    rw [e2]; simp only [evalRow, nIBC]; omega
  have f3 : evalRow (relRow [2, 1, 4, 8] nX) v = evalRow nX v := by
    rw [e3]; simp only [evalRow, nX]; omega
  unfold famGR famG
  rw [f1, f2, f3]

theorem identity_relabelling2 (t : Nat) (v : Nat → Int) : famGR [1, 2, 4, 8] t v = famG nING2 nIBC nX t v := by
  have e1 : relRow [1, 2, 4, 8] nING2 = nING2 := by decide
  have e2 : relRow [1, 2, 4, 8] nIBC = nIBC := by decide
  have e3 : relRow [1, 2, 4, 8] nX = nX := by decide
  unfold famGR famG
  rw [e1, e2, e3]

theorem second_member_irredundant_all_relabellings (n : Nat) (hn : 1 ≤ n) :
    ∃ v : Nat → Int, IsPoly v ∧
      (∀ σ, σ ∈ perms4 → ∀ t, ((σ ≠ [1, 2, 4, 8] ∧ σ ≠ [2, 1, 4, 8]) ∨ t ≠ n) → famGR σ t v ≤ 0) ∧
      0 < famG nING2 nIBC nX n v := by
  refine ⟨hJ n, hJ_poly n hn, fun σ hσ t h => ?_, ?_⟩
  · by_cases hs1 : σ = [1, 2, 4, 8]
    · have ht : t ≠ n := by
        rcases h with h | h
        · exact absurd hs1 h.1
        · exact h
      rw [hs1, identity_relabelling2, famG_hJ]
      have hd : (t : Int) - (n : Int) ≠ 0 := by omega
      have := sq_ge_one _ hd
      omega
    · by_cases hs2 : σ = [2, 1, 4, 8]
      · have ht : t ≠ n := by
          rcases h with h | h
          · exact absurd hs2 h.2
          · exact h
        rw [hs2, swap_is_same_member, famG_hJ]
        have hd : (t : Int) - (n : Int) ≠ 0 := by omega
        have := sq_ge_one _ hd
        omega
      · exact member2_off_base σ hσ hs1 hs2 n hn t
  · rw [famG_hJ, Int.sub_self, Int.mul_zero, Int.sub_zero]
    decide

end SecondIrredundantW11
