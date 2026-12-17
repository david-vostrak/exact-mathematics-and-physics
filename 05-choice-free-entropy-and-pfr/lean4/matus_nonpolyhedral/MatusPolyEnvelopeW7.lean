-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import MatusIrredundantW11

namespace MatusPolyEnvelopeW7

open FarkasTransferW10 ShannonCompilerW11 MatusFamilyW11 MatusWitnessW11 MatusRelabelW11 MatusIrredundantW11

def hE (n : Nat) (m : Nat) : Int := hI n m + vQ m

theorem evalRow_add (r : LinRow) (p q : Nat → Int) :
    evalRow r (fun m => p m + q m) = evalRow r p + evalRow r q := by
  induction r with
  | nil => show (0 : Int) = 0 + 0; rfl
  | cons t rest ih =>
    show t.coeff * (p t.idx + q t.idx) + evalRow rest (fun m => p m + q m) =
      (t.coeff * p t.idx + evalRow rest p) + (t.coeff * q t.idx + evalRow rest q)
    rw [ih, Int.mul_add]
    omega

theorem famR_add (σ : List Nat) (s : Nat) (p q : Nat → Int) :
    famR σ s (fun m => p m + q m) = famR σ s p + famR σ s q := by
  unfold famR
  rw [evalRow_add, evalRow_add, evalRow_add]
  simp only [Int.mul_add]
  omega

theorem vQ_poly : (∀ e, e ∈ elems4 → evalRow e.row vQ ≤ 0) ∧ vQ 0 = 0 := by decide

theorem vQ_rows_nonpos :
    perms4.all (fun σ => decide (evalRow (relRow σ nING) vQ ≤ 0) && decide (evalRow (relRow σ nIBC) vQ ≤ 0) &&
      decide (evalRow (relRow σ nX) vQ ≤ 0)) = true := by decide

theorem vQ_base : evalRow nING vQ = 0 ∧ evalRow nIBC vQ = -1 ∧ evalRow nX vQ = 0 := by decide

theorem famR_vQ_nonpos (σ : List Nat) (hσ : σ ∈ perms4) (s : Nat) : famR σ s vQ ≤ 0 := by
  have h := List.all_eq_true.mp vQ_rows_nonpos σ hσ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold famR
  have a1 := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ (s : Int) by omega) h1
  have a3 := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ (tri s : Int) by omega) h3
  omega

theorem famV_vQ (s : Nat) : famV s vQ = -1 := by
  unfold famV
  obtain ⟨b1, b2, b3⟩ := vQ_base
  rw [b1, b2, b3]
  simp only [Int.mul_zero, Int.zero_add, Int.add_zero]

theorem hE_poly (n : Nat) (hn : 1 ≤ n) : IsPoly (hE n) := by
  have hp := hI_poly n hn
  refine ⟨fun e he => ?_, ?_⟩
  · show evalRow e.row (fun m => hI n m + vQ m) ≤ 0
    rw [evalRow_add]
    have := hp.1 e he
    have := vQ_poly.1 e he
    omega
  · show hI n 0 + vQ 0 = 0
    rw [hp.2, vQ_poly.2]
    rfl

theorem famV_hE (n t : Nat) : famV t (hE n) = -(((t : Int) - (n : Int)) * ((t : Int) - (n : Int))) := by
  have e1 : famV t (hE n) = famR [1, 2, 4, 8] t (fun m => hI n m + vQ m) := (identity_relabelling t _).symm
  rw [e1, famR_add, identity_relabelling, identity_relabelling, famV_hI, famV_vQ]
  omega

theorem neg_sq_nonpos (x : Int) : -(x * x) ≤ 0 := by
  rcases Int.le_total 0 x with h | h
  · have := Int.mul_nonneg h h
    omega
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at this
    omega

theorem polymatroid_envelope (n : Nat) (hn : 2 ≤ n) :
    IsPoly (hE n) ∧ (∀ σ, σ ∈ perms4 → ∀ t, famR σ t (hE n) ≤ 0) ∧ famV n (hE n) = 0 := by
  refine ⟨hE_poly n (by omega), fun σ hσ t => ?_, ?_⟩
  · by_cases hs : σ = [1, 2, 4, 8]
    · rw [hs, identity_relabelling, famV_hE]
      exact neg_sq_nonpos _
    · show famR σ t (fun m => hI n m + vQ m) ≤ 0
      rw [famR_add]
      have h1 := member_off_base σ hσ hs n hn t
      have h2 := famR_vQ_nonpos σ hσ t
      omega
  · rw [famV_hE, Int.sub_self, Int.mul_zero, Int.neg_zero]

theorem envelope_values (n : Nat) :
    evalRow nING (hE n) = 2 * (n : Int) + 1 ∧ evalRow nIBC (hE n) = -((n : Int) * (n : Int)) ∧
      evalRow nX (hE n) = -2 := by
  have e : hE n = (fun m => hI n m + vQ m) := rfl
  rw [e, evalRow_add, evalRow_add, evalRow_add, evalRow_hI, evalRow_hI, evalRow_hI]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := base_values_I
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_neg] <;> omega

end MatusPolyEnvelopeW7
