-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import ShannonCompilerW11
import MatusFamilyW11
import MatusWitnessW11
import MatusRelabelW11

namespace MatusIrredundantW11

open FarkasTransferW10 ShannonCompilerW11 MatusFamilyW11 MatusWitnessW11 MatusRelabelW11

def vV5 (m : Nat) : Int := [0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1].getD m 0

def wts (n : Nat) : Int × Int × Int × Int :=
  (2 * (n : Int) + 3, (n : Int) * (n : Int) - 1, 2, 2 * (n : Int) - 1)

def hI (n : Nat) (m : Nat) : Int :=
  (2 * (n : Int) + 3) * vP m + ((n : Int) * (n : Int) - 1) * vQ m + 2 * vV5 m + (2 * (n : Int) - 1) * vK m

theorem evalRow_lin4 (r : LinRow) (a b c d : Int) (p q u w : Nat → Int) :
    evalRow r (fun m => a * p m + b * q m + c * u m + d * w m) =
      a * evalRow r p + b * evalRow r q + c * evalRow r u + d * evalRow r w := by
  induction r with
  | nil => show (0 : Int) = a * 0 + b * 0 + c * 0 + d * 0; simp only [Int.mul_zero, Int.add_zero]
  | cons t rest ih =>
    show t.coeff * (a * p t.idx + b * q t.idx + c * u t.idx + d * w t.idx) +
        evalRow rest (fun m => a * p m + b * q m + c * u m + d * w m) =
      a * (t.coeff * p t.idx + evalRow rest p) + b * (t.coeff * q t.idx + evalRow rest q) +
        c * (t.coeff * u t.idx + evalRow rest u) + d * (t.coeff * w t.idx + evalRow rest w)
    rw [ih]
    simp only [Int.mul_add]
    rw [Int.mul_left_comm t.coeff a, Int.mul_left_comm t.coeff b, Int.mul_left_comm t.coeff c,
      Int.mul_left_comm t.coeff d]
    omega

theorem evalRow_hI (r : LinRow) (n : Nat) :
    evalRow r (hI n) = (2 * (n : Int) + 3) * evalRow r vP + ((n : Int) * (n : Int) - 1) * evalRow r vQ +
      2 * evalRow r vV5 + (2 * (n : Int) - 1) * evalRow r vK :=
  evalRow_lin4 r _ _ _ _ vP vQ vV5 vK

def sumS (σ : List Nat) (h : Nat → Int) : Int := evalRow (relRow σ nING) h + evalRow (relRow σ nX) h

def clsI (σ : List Nat) : Bool :=
  let sP := sumS σ vP
  let sQ := sumS σ vQ
  let s5 := sumS σ vV5
  let sK := sumS σ vK
  decide (evalRow (relRow σ nIBC) vP ≤ 0) && decide (evalRow (relRow σ nIBC) vQ ≤ 0) &&
  decide (evalRow (relRow σ nIBC) vV5 ≤ 0) && decide (evalRow (relRow σ nIBC) vK ≤ 0) &&
  decide (evalRow (relRow σ nX) vP ≤ 0) && decide (evalRow (relRow σ nX) vQ ≤ 0) &&
  decide (evalRow (relRow σ nX) vV5 ≤ 0) && decide (evalRow (relRow σ nX) vK ≤ 0) &&
  ((decide (sQ ≤ 0) && decide (sP + sK ≤ 0) && decide (3 * sP - sQ + 2 * s5 - sK ≤ 0)) ||
   (decide (sQ = -1) && decide (sP + sK = 1) && decide (3 * sP - sQ + 2 * s5 - sK = 0)))

theorem classesI_ok : ∀ σ, σ ∈ perms4 → σ ≠ [1, 2, 4, 8] → clsI σ = true := by decide

theorem poly_bound (n : Int) (hn : 2 ≤ n) (sP sQ s5 sK : Int)
    (hc : (sQ ≤ 0 ∧ sP + sK ≤ 0 ∧ 3 * sP - sQ + 2 * s5 - sK ≤ 0) ∨
      (sQ = -1 ∧ sP + sK = 1 ∧ 3 * sP - sQ + 2 * s5 - sK = 0)) :
    (2 * n + 3) * sP + (n * n - 1) * sQ + 2 * s5 + (2 * n - 1) * sK ≤ 0 := by
  have e1 : (2 * n + 3) * sP = 2 * (n * sP) + 3 * sP := by rw [Int.add_mul, Int.mul_assoc]
  have e2 : (n * n - 1) * sQ = n * n * sQ - sQ := by rw [Int.sub_mul, Int.one_mul]
  have e4 : (2 * n - 1) * sK = 2 * (n * sK) - sK := by rw [Int.sub_mul, Int.mul_assoc, Int.one_mul]
  have e5 : n * (sP + sK) = n * sP + n * sK := Int.mul_add _ _ _
  rw [e1, e2, e4]
  have hn0 : 0 ≤ n := by omega
  rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have a := Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg hn0 hn0) h1
    have b := Int.mul_nonpos_of_nonneg_of_nonpos hn0 h2
    omega
  · subst h1
    have b : n * (sP + sK) = n := by rw [h2, Int.mul_one]
    have c : n * n * (-1) = -(n * n) := by rw [Int.mul_neg, Int.mul_one]
    have d : 2 * n ≤ n * n := Int.mul_le_mul_of_nonneg_right hn hn0
    omega

theorem member_off_base (σ : List Nat) (hσ : σ ∈ perms4) (hne : σ ≠ [1, 2, 4, 8]) (n : Nat) (hn : 2 ≤ n) (t : Nat) :
    famR σ t (hI n) ≤ 0 := by
  have hc := classesI_ok σ hσ hne
  unfold clsI at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, z1⟩, z2⟩, z3⟩, z4⟩, hpoly⟩ := hc
  unfold sumS at hpoly
  unfold famR
  rw [evalRow_hI, evalRow_hI, evalRow_hI]
  have hn' : (2 : Int) ≤ (n : Int) := by omega
  have w1 : (0 : Int) ≤ 2 * (n : Int) + 3 := by omega
  have w2 : (0 : Int) ≤ (n : Int) * (n : Int) - 1 := by
    have := Int.mul_le_mul_of_nonneg_right hn' (show (0 : Int) ≤ (n : Int) by omega)
    omega
  have w4 : (0 : Int) ≤ 2 * (n : Int) - 1 := by omega
  have hpb := poly_bound (n : Int) hn' _ _ _ _ (by
    rcases hpoly with ⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩
    · exact Or.inl ⟨a1, a2, a3⟩
    · exact Or.inr ⟨a1, a2, a3⟩)
  generalize evalRow (relRow σ nING) vP = xP at hpb ⊢
  generalize evalRow (relRow σ nING) vQ = xQ at hpb ⊢
  generalize evalRow (relRow σ nING) vV5 = x5 at hpb ⊢
  generalize evalRow (relRow σ nING) vK = xK at hpb ⊢
  generalize evalRow (relRow σ nX) vP = zP at hpb z1 ⊢
  generalize evalRow (relRow σ nX) vQ = zQ at hpb z2 ⊢
  generalize evalRow (relRow σ nX) vV5 = z5 at hpb z3 ⊢
  generalize evalRow (relRow σ nX) vK = zK at hpb z4 ⊢
  generalize evalRow (relRow σ nIBC) vP = yP at y1 ⊢
  generalize evalRow (relRow σ nIBC) vQ = yQ at y2 ⊢
  generalize evalRow (relRow σ nIBC) vV5 = y5 at y3 ⊢
  generalize evalRow (relRow σ nIBC) vK = yK at y4 ⊢
  generalize 2 * (n : Int) + 3 = a at w1 hpb ⊢
  generalize (n : Int) * (n : Int) - 1 = b at w2 hpb ⊢
  generalize 2 * (n : Int) - 1 = d at w4 hpb ⊢
  have Y : a * yP + b * yQ + 2 * y5 + d * yK ≤ 0 := by
    have := Int.mul_nonpos_of_nonneg_of_nonpos w1 y1
    have := Int.mul_nonpos_of_nonneg_of_nonpos w2 y2
    have := Int.mul_nonpos_of_nonneg_of_nonpos w4 y4
    omega
  have Z : a * zP + b * zQ + 2 * z5 + d * zK ≤ 0 := by
    have := Int.mul_nonpos_of_nonneg_of_nonpos w1 z1
    have := Int.mul_nonpos_of_nonneg_of_nonpos w2 z2
    have := Int.mul_nonpos_of_nonneg_of_nonpos w4 z4
    omega
  have XZ : (a * xP + b * xQ + 2 * x5 + d * xK) + (a * zP + b * zQ + 2 * z5 + d * zK) ≤ 0 := by
    have e : (a * xP + b * xQ + 2 * x5 + d * xK) + (a * zP + b * zQ + 2 * z5 + d * zK) =
        a * (xP + zP) + b * (xQ + zQ) + 2 * (x5 + z5) + d * (xK + zK) := by
      simp only [Int.mul_add]
      omega
    rw [e]
    exact hpb
  generalize a * xP + b * xQ + 2 * x5 + d * xK = X at XZ ⊢
  generalize a * zP + b * zQ + 2 * z5 + d * zK = Zs at XZ Z ⊢
  generalize a * yP + b * yQ + 2 * y5 + d * yK = Ys at Y ⊢
  have hT : (t : Int) ≤ (tri t : Int) := Int.ofNat_le.mpr (le_tri t)
  have h0t : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
  have k1 : (tri t : Int) * Zs ≤ (t : Int) * Zs := Int.mul_le_mul_of_nonpos_right hT Z
  have k2 : (t : Int) * (X + Zs) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0t XZ
  rw [Int.mul_add] at k2
  omega

theorem base_values_I : evalRow nING vP = 1 ∧ evalRow nING vQ = 0 ∧ evalRow nING vV5 = -1 ∧ evalRow nING vK = 0 ∧
    evalRow nIBC vP = 0 ∧ evalRow nIBC vQ = -1 ∧ evalRow nIBC vV5 = 0 ∧ evalRow nIBC vK = 0 ∧
    evalRow nX vP = 0 ∧ evalRow nX vQ = 0 ∧ evalRow nX vV5 = -1 ∧ evalRow nX vK = 0 := by decide

theorem famV_hI (n t : Nat) :
    famV t (hI n) = 1 - ((t : Int) - (n : Int)) * ((t : Int) - (n : Int)) := by
  unfold famV
  rw [evalRow_hI, evalRow_hI, evalRow_hI]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := base_values_I
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]
  have hT := two_tri t
  generalize (tri t : Int) = T at hT ⊢
  generalize (t : Int) = S at hT ⊢
  generalize (n : Int) = N
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_neg, Int.mul_add, Int.mul_sub,
    Int.sub_mul, Int.add_mul]
  rw [Int.mul_left_comm S 2 N, Int.mul_comm N S]
  omega

theorem hI_poly (n : Nat) (hn : 1 ≤ n) : IsPoly (hI n) := by
  have sV5 : (∀ e, e ∈ elems4 → evalRow e.row vV5 ≤ 0) ∧ vV5 0 = 0 := by decide
  have sK : (∀ e, e ∈ elems4 → evalRow e.row vK ≤ 0) ∧ vK 0 = 0 := by decide
  have hn' : (1 : Int) ≤ (n : Int) := by omega
  have w2 : (0 : Int) ≤ (n : Int) * (n : Int) - 1 := by
    have := Int.mul_le_mul_of_nonneg_right hn' (show (0 : Int) ≤ (n : Int) by omega)
    omega
  refine ⟨fun e he => ?_, ?_⟩
  · rw [evalRow_hI]
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ 2 * (n : Int) + 3 by omega) (shannon_parts.1 e he)
    have := Int.mul_nonpos_of_nonneg_of_nonpos w2 (shannon_parts.2.1 e he)
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ 2 by omega) (sV5.1 e he)
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ 2 * (n : Int) - 1 by omega) (sK.1 e he)
    omega
  · show (2 * (n : Int) + 3) * vP 0 + ((n : Int) * (n : Int) - 1) * vQ 0 + 2 * vV5 0 + (2 * (n : Int) - 1) * vK 0 = 0
    have p0 : vP 0 = 0 := rfl
    have q0 : vQ 0 = 0 := rfl
    rw [p0, q0, sV5.2, sK.2]
    simp only [Int.mul_zero, Int.add_zero]

theorem each_member_irredundant_all_relabellings (n : Nat) (hn : 2 ≤ n) :
    ∃ v : Nat → Int, IsPoly v ∧
      (∀ σ, σ ∈ perms4 → ∀ t, (σ ≠ [1, 2, 4, 8] ∨ t ≠ n) → famR σ t v ≤ 0) ∧ 0 < famV n v := by
  refine ⟨hI n, hI_poly n (by omega), fun σ hσ t h => ?_, ?_⟩
  · by_cases hs : σ = [1, 2, 4, 8]
    · have ht : t ≠ n := by
        rcases h with h | h
        · exact absurd hs h
        · exact h
      rw [hs, identity_relabelling, famV_hI]
      have hd : (t : Int) - (n : Int) ≠ 0 := by omega
      have := sq_ge_one _ hd
      omega
    · exact member_off_base σ hσ hs n hn t
  · rw [famV_hI, Int.sub_self, Int.mul_zero, Int.sub_zero]
    decide

end MatusIrredundantW11
