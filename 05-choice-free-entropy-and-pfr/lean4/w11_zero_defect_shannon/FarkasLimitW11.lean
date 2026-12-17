-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import ShannonLimitW11

namespace FarkasLimitW11

open FlogW10 GibbsW10 EntropyW10 FarkasTransferW10 LimitOrderW11 ShannonLimitW11

def unitSlack (ub : List SlackedUbRow) : List SlackedUbRow :=
  ub.map (fun r => ⟨r.weight, 1, r.row⟩)

theorem maxIdxUb_unitSlack (ub : List SlackedUbRow) : maxIdxUb (unitSlack ub) = maxIdxUb ub := by
  induction ub with
  | nil => rfl
  | cons r rest ih =>
    show max (maxIdxRow r.row) (maxIdxUb (unitSlack rest)) = max (maxIdxRow r.row) (maxIdxUb rest)
    rw [ih]

theorem combCoeffUb_unitSlack (ub : List SlackedUbRow) (i : Nat) :
    combCoeffUb (unitSlack ub) i = combCoeffUb ub i := by
  induction ub with
  | nil => rfl
  | cons r rest ih =>
    show r.weight * coeffOf r.row i + combCoeffUb (unitSlack rest) i =
      r.weight * coeffOf r.row i + combCoeffUb rest i
    rw [ih]

theorem checkUbNonneg_unitSlack (ub : List SlackedUbRow) (h : checkUbNonneg ub = true) :
    checkUbNonneg (unitSlack ub) = true := by
  induction ub with
  | nil => rfl
  | cons r rest ih =>
    simp only [checkUbNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    show (decide (0 ≤ r.weight ∧ (0 : Int) ≤ 1) && checkUbNonneg (unitSlack rest)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h.1.1, by decide⟩, ih h.2⟩

theorem checkAllIndices_unitSlack (n : Nat) (target : LinRow) (ub : List SlackedUbRow)
    (eq : List ExactEqRow) :
    checkAllIndices n target (unitSlack ub) eq = checkAllIndices n target ub eq := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [checkAllIndices, combCoeffUb_unitSlack, ih]

theorem verify_unitSlack (target : LinRow) (ub : List SlackedUbRow) (eq : List ExactEqRow)
    (h : verifySlackedFarkas target ub eq = true) :
    verifySlackedFarkas target (unitSlack ub) eq = true := by
  unfold verifySlackedFarkas at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rw [maxIdxUb_unitSlack, checkAllIndices_unitSlack]
  exact ⟨checkUbNonneg_unitSlack ub h.1, h.2⟩

theorem checkUbNonneg_weights (ub : List SlackedUbRow) (h : checkUbNonneg ub = true) :
    ∀ r, r ∈ ub → 0 ≤ r.weight := by
  induction ub with
  | nil => intro r hr; cases hr
  | cons r0 rest ih =>
    simp only [checkUbNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1.1
    · exact ih h.2 r hr

theorem totalWeightedSlack_unitSlack_nonneg (ub : List SlackedUbRow)
    (hw : ∀ r, r ∈ ub → 0 ≤ r.weight) : 0 ≤ totalWeightedSlack (unitSlack ub) := by
  induction ub with
  | nil => exact Int.le_refl 0
  | cons r rest ih =>
    show 0 ≤ r.weight * 1 + totalWeightedSlack (unitSlack rest)
    have h1 := hw r (List.mem_cons_self ..)
    have h2 := ih (fun r' hr' => hw r' (List.mem_cons_of_mem r hr'))
    rw [Int.mul_one]
    omega

theorem evalRow_smul (row : LinRow) (c : Int) (v : Nat → Int) :
    evalRow row (fun i => c * v i) = c * evalRow row v := by
  induction row with
  | nil => show (0 : Int) = c * 0; rw [Int.mul_zero]
  | cons t rest ih =>
    show t.coeff * (c * v t.idx) + evalRow rest (fun i => c * v i) = c * (t.coeff * v t.idx + evalRow rest v)
    rw [ih, Int.mul_add, Int.mul_left_comm]

theorem limNonpos_list {ι : Type} (rows : List ι) (F : ι → Nat → Int) (W : Nat)
    (h : ∀ r, r ∈ rows → LimNonpos (F r) W) :
    ∀ K : Nat, 0 < K → ∃ M0 : Nat, ∀ M : Nat, M0 ≤ M → ∀ r, r ∈ rows →
      (K : Int) * F r M ≤ (M : Int) * (W : Int) := by
  induction rows with
  | nil => intro K _; exact ⟨0, fun _ _ r hr => by cases hr⟩
  | cons r0 rest ih =>
    intro K hK
    obtain ⟨A, hA⟩ := h r0 (List.mem_cons_self ..) K hK
    obtain ⟨B, hB⟩ := ih (fun r hr => h r (List.mem_cons_of_mem r0 hr)) K hK
    refine ⟨A + B, fun M hM r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hA M (by omega)
    · exact hB M (by omega) r hr'

theorem farkas_limit_compiler (target : LinRow) (ub : List SlackedUbRow) (eq : List ExactEqRow)
    (v : Nat → Nat → Int) (W : Nat)
    (hcert : verifySlackedFarkas target ub eq = true)
    (hub : ∀ r, r ∈ ub → LimNonpos (fun M => evalRow r.row (v M)) W)
    (heq : ∀ r, r ∈ eq → ∀ M, evalRow r.row (v M) = 0) :
    LimNonpos (fun M => evalRow target (v M)) W := by
  have hcert1 := verify_unitSlack target ub eq hcert
  have hw : ∀ r, r ∈ ub → 0 ≤ r.weight := by
    unfold verifySlackedFarkas at hcert
    simp only [Bool.and_eq_true] at hcert
    exact checkUbNonneg_weights ub hcert.1
  have hT := totalWeightedSlack_unitSlack_nonneg ub hw
  intro K hK
  have hKT : 0 < K * ((totalWeightedSlack (unitSlack ub)).toNat + 1) :=
    Nat.mul_pos hK (Nat.succ_pos _)
  obtain ⟨M0, hM0⟩ := limNonpos_list ub (fun r M => evalRow r.row (v M)) W hub _ hKT
  refine ⟨M0, fun M hM => ?_⟩
  let K' : Int := ((K * ((totalWeightedSlack (unitSlack ub)).toNat + 1) : Nat) : Int)
  have hfar := farkas_transfer_general target (unitSlack ub) eq (fun i => K' * v M i)
    ((M : Int) * (W : Int)) hcert1
    (fun r hr => by
      rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
      show evalRow r0.row (fun i => K' * v M i) ≤ 1 * ((M : Int) * (W : Int))
      rw [evalRow_smul, Int.one_mul]
      exact hM0 M hM r0 hr0)
    (fun r hr => by
      rw [evalRow_smul, heq r hr M, Int.mul_zero])
  rw [evalRow_smul] at hfar
  have hK'e : K' = (K : Int) * (totalWeightedSlack (unitSlack ub) + 1) := by
    show ((K * ((totalWeightedSlack (unitSlack ub)).toNat + 1) : Nat) : Int) =
      (K : Int) * (totalWeightedSlack (unitSlack ub) + 1)
    rw [Int.natCast_mul, Int.natCast_add, Int.toNat_of_nonneg hT, Int.natCast_one]
  rw [hK'e] at hfar
  show (K : Int) * evalRow target (v M) ≤ (M : Int) * (W : Int)
  generalize totalWeightedSlack (unitSlack ub) = T at hfar hT
  generalize evalRow target (v M) = t at hfar ⊢
  have hMW : 0 ≤ (M : Int) * (W : Int) := Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg W)
  rcases Int.lt_or_le 0 t with hpos | hnp
  · have e1 : (K : Int) * (T + 1) * t = (K : Int) * t * (T + 1) := by
      rw [Int.mul_assoc, Int.mul_comm (T + 1), ← Int.mul_assoc]
    have e2 : (M : Int) * (W : Int) * (T + 1) = T * ((M : Int) * (W : Int)) + (M : Int) * (W : Int) := by
      rw [Int.mul_add, Int.mul_one, Int.mul_comm ((M : Int) * (W : Int)) T]
    have h1 : (K : Int) * t * (T + 1) ≤ (M : Int) * (W : Int) * (T + 1) := by
      rw [← e1, e2]
      omega
    exact Int.le_of_mul_le_mul_right h1 (by omega)
  · have : (K : Int) * t ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg K) hnp
    omega

theorem farkas_band_compiler (target : LinRow) (ub : List SlackedUbRow) (eq : List ExactEqRow)
    (v : Nat → Nat → Int) (W : Nat)
    (hcert : verifySlackedFarkas target ub eq = true)
    (hub : ∀ r, r ∈ ub → ∃ C : Nat, ∀ M : Nat, 0 < M → evalRow r.row (v M) ≤ (C : Int) * (W : Int))
    (heq : ∀ r, r ∈ eq → ∀ M, evalRow r.row (v M) = 0) :
    LimNonpos (fun M => evalRow target (v M)) W :=
  farkas_limit_compiler target ub eq v W hcert
    (fun r hr => by
      obtain ⟨C, hC⟩ := hub r hr
      exact limNonpos_of_band _ C W hC)
    heq

def hanTarget : LinRow := [⟨0, 2⟩, ⟨1, -1⟩, ⟨2, -1⟩, ⟨3, -1⟩]

def hanUbRows : List SlackedUbRow := [
  ⟨1, 2, [⟨0, 1⟩, ⟨4, 1⟩, ⟨3, -1⟩, ⟨2, -1⟩]⟩,
  ⟨1, 2, [⟨0, 1⟩, ⟨1, -1⟩, ⟨4, -1⟩]⟩
]

theorem han_farkas_cert : verifySlackedFarkas hanTarget hanUbRows [] = true := rfl

theorem limit_han3 {α β γ δ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (L : Law α) (x : α → β) (y : α → γ) (z : α → δ) :
    LimLe (fun M => 2 * S M L (fun a => (x a, y a, z a)))
      (fun M => S M L (fun a => (x a, y a)) + S M L (fun a => (y a, z a)) + S M L (fun a => (x a, z a)))
      L.pts.length := by
  let v : Nat → Nat → Int := fun M i =>
    match i with
    | 0 => S M L (fun a => (x a, y a, z a))
    | 1 => S M L (fun a => (x a, y a))
    | 2 => S M L (fun a => (y a, z a))
    | 3 => S M L (fun a => (x a, z a))
    | 4 => S M L z
    | _ => 0
  have hc := farkas_band_compiler hanTarget hanUbRows [] v L.pts.length han_farkas_cert
    (fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨2, fun M hM => ?_⟩
        have hs := submod_band M L x z y hM
        have h1 : S M L (fun a => (x a, z a, y a)) = S M L (fun a => (x a, y a, z a)) :=
          S_eq_of_iff M L _ _ (fun _ _ _ _ =>
            ⟨fun heq => Prod.ext (Prod.mk.inj heq).1
                (Prod.ext (Prod.mk.inj (Prod.mk.inj heq).2).2 (Prod.mk.inj (Prod.mk.inj heq).2).1),
             fun heq => Prod.ext (Prod.mk.inj heq).1
                (Prod.ext (Prod.mk.inj (Prod.mk.inj heq).2).2 (Prod.mk.inj (Prod.mk.inj heq).2).1)⟩)
        have h2 : S M L (fun a => (z a, y a)) = S M L (fun a => (y a, z a)) := S_pair_comm M L z y
        rw [h1, h2] at hs
        show 1 * S M L (fun a => (x a, y a, z a)) + (1 * S M L z + (-1 * S M L (fun a => (x a, z a)) +
          (-1 * S M L (fun a => (y a, z a)) + 0))) ≤ ((2 : Nat) : Int) * (L.pts.length : Int)
        have e2 : ((2 : Nat) : Int) = 2 := rfl
        rw [e2]
        omega
      · rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨2, fun M hM => ?_⟩
          have hs := S_subadd_band M L (fun a => (x a, y a)) z hM
          have h1 : S M L (fun a => ((x a, y a), z a)) = S M L (fun a => (x a, y a, z a)) :=
            S_pair_assoc M L x y z
          rw [h1] at hs
          show 1 * S M L (fun a => (x a, y a, z a)) + (-1 * S M L (fun a => (x a, y a)) +
            (-1 * S M L z + 0)) ≤ ((2 : Nat) : Int) * (L.pts.length : Int)
          have e2 : ((2 : Nat) : Int) = 2 := rfl
          rw [e2]
          omega
        · cases hr)
    (fun r hr => by cases hr)
  exact limNonpos_mono _ _ _ (fun M => by
      show 2 * S M L (fun a => (x a, y a, z a)) -
          (S M L (fun a => (x a, y a)) + S M L (fun a => (y a, z a)) + S M L (fun a => (x a, z a))) ≤
        2 * S M L (fun a => (x a, y a, z a)) + (-1 * S M L (fun a => (x a, y a)) +
          (-1 * S M L (fun a => (y a, z a)) + (-1 * S M L (fun a => (x a, z a)) + 0)))
      omega) hc

end FarkasLimitW11
