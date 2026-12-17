-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import H21ConcreteW10
import LimitOrderW11
import ShannonLimitW11
import DecisionW11

namespace BandsW11

open FlogW10 GibbsW10 EntropyW10 FarkasTransferW10 H21ConcreteW10 LimitOrderW11 ShannonLimitW11 DecisionW11

theorem sums_band_of_counts {α : Type} (P N : List (Obs α)) (L : Law α) (hle : lhsW P N L ≤ rhsW P N L)
    (M : Nat) (hM : 0 < M) :
    sumEnt P M L ≤ sumEnt N M L + (N.length : Int) * (L.pts.length : Int) := by
  have hY : 0 < rhsW P N L := Nat.mul_pos (Nat.pow_pos L.hpos) (prodCnt_pos P L)
  obtain ⟨sp, hsp, hp1, _⟩ := sumEnt_sandwich P M L hM
  obtain ⟨sn, hsn, _, hn2⟩ := sumEnt_sandwich N M L hM
  rw [vpow_eq] at hp1 hn2
  have hA : 2 ^ sp * rhsW P N L ^ M ≤
      (L.pts.length ^ (L.pts.length * P.length)) ^ M * (L.pts.length ^ (L.pts.length * N.length)) ^ M := by
    unfold rhsW
    rw [Nat.mul_pow, Nat.mul_left_comm, Nat.mul_comm ((L.pts.length ^ (L.pts.length * P.length)) ^ M)]
    exact Nat.mul_le_mul_left _ hp1
  have hB : (L.pts.length ^ (L.pts.length * P.length)) ^ M * (L.pts.length ^ (L.pts.length * N.length)) ^ M ≤
      2 ^ (sn + N.length * L.pts.length) * lhsW P N L ^ M := by
    unfold lhsW
    rw [Nat.mul_pow, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hn2
  have hC : 2 ^ (sn + N.length * L.pts.length) * lhsW P N L ^ M ≤
      2 ^ (sn + N.length * L.pts.length) * rhsW P N L ^ M :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle M)
  have hD := le_of_two_pow_mul_le_cf (Nat.pow_pos hY) (Nat.le_trans hA (Nat.le_trans hB hC))
  rw [hsp, hsn]
  have e1 : ((N.length : Nat) : Int) * (L.pts.length : Int) = ((N.length * L.pts.length : Nat) : Int) := by
    rw [Int.natCast_mul]
  rw [e1]
  omega

theorem sums_band_of_limLe {α : Type} (P N : List (Obs α)) (L : Law α)
    (h : LimLe (fun M => sumEnt P M L) (fun M => sumEnt N M L) L.pts.length) (M : Nat) (hM : 0 < M) :
    sumEnt P M L ≤ sumEnt N M L + (N.length : Int) * (L.pts.length : Int) :=
  sums_band_of_counts P N L ((limLe_sums_iff P N L).mp h) M hM

theorem H2_1_band_four {G H : Type} [DecidableEq G] [DecidableEq H]
    [gG : AbelianGroup G] [gH : AbelianGroup H]
    (π : G → H) (hπ : ∀ a b, π (gG.add a b) = gH.add (π a) (π b)) (L : Law G)
    (M : Nat) (hM : 0 < M) :
    S M (h21Join L π) (fun t => (gG.add t.1.1 t.1.2, π t.1.1)) - S M (h21Join L π) (fun t => t.1.1) ≤
      2 * ((S M (h21Join L π) (fun t => gG.add t.1.1 t.2) - S M (h21Join L π) (fun t => t.1.1)) -
        (S M (h21Join L π) (fun t => π (gG.add t.1.1 t.2)) - S M (h21Join L π) (fun t => π t.1.1))) +
      4 * ((h21Join L π).pts.length : Int) := by
  let J := h21Join L π
  let oRQ : Obs ((G × G) × G) := ⟨G × H, inferInstance, fun t => (gG.add t.1.1 t.1.2, π t.1.1)⟩
  let oX : Obs ((G × G) × G) := ⟨G, inferInstance, fun t => t.1.1⟩
  let oS : Obs ((G × G) × G) := ⟨G, inferInstance, fun t => gG.add t.1.1 t.2⟩
  let oQS : Obs ((G × G) × G) := ⟨H, inferInstance, fun t => π (gG.add t.1.1 t.2)⟩
  let oQ : Obs ((G × G) × G) := ⟨H, inferInstance, fun t => π t.1.1⟩
  have hL := limit_H2_1 π hπ L
  have hL' : LimLe (fun M => sumEnt [oRQ, oX, oQS, oQS] M J) (fun M => sumEnt [oS, oS, oQ, oQ] M J) J.pts.length :=
    limNonpos_mono _ _ _ (fun M => by
        show S M J (fun t => (gG.add t.1.1 t.1.2, π t.1.1)) + (S M J (fun t => t.1.1) +
            (S M J (fun t => π (gG.add t.1.1 t.2)) + (S M J (fun t => π (gG.add t.1.1 t.2)) + 0))) -
          (S M J (fun t => gG.add t.1.1 t.2) + (S M J (fun t => gG.add t.1.1 t.2) +
            (S M J (fun t => π t.1.1) + (S M J (fun t => π t.1.1) + 0)))) ≤
          (S M J (fun t => (gG.add t.1.1 t.1.2, π t.1.1)) - S M J (fun t => t.1.1)) -
          2 * ((S M J (fun t => gG.add t.1.1 t.2) - S M J (fun t => t.1.1)) -
            (S M J (fun t => π (gG.add t.1.1 t.2)) - S M J (fun t => π t.1.1)))
        omega) hL
  have hb := sums_band_of_limLe [oRQ, oX, oQS, oQS] [oS, oS, oQ, oQ] J hL' M hM
  change S M J (fun t => (gG.add t.1.1 t.1.2, π t.1.1)) + (S M J (fun t => t.1.1) +
      (S M J (fun t => π (gG.add t.1.1 t.2)) + (S M J (fun t => π (gG.add t.1.1 t.2)) + 0))) ≤
    (S M J (fun t => gG.add t.1.1 t.2) + (S M J (fun t => gG.add t.1.1 t.2) +
      (S M J (fun t => π t.1.1) + (S M J (fun t => π t.1.1) + 0)))) +
    ((4 : Nat) : Int) * (J.pts.length : Int) at hb
  have e4 : ((4 : Nat) : Int) = 4 := rfl
  rw [e4] at hb
  show S M J (fun t => (gG.add t.1.1 t.1.2, π t.1.1)) - S M J (fun t => t.1.1) ≤
      2 * ((S M J (fun t => gG.add t.1.1 t.2) - S M J (fun t => t.1.1)) -
        (S M J (fun t => π (gG.add t.1.1 t.2)) - S M J (fun t => π t.1.1))) + 4 * (J.pts.length : Int)
  omega

theorem C2A_band_two {G : Type} [DecidableEq G] [grp : NonAbelianGroup G] (L : Law G)
    (M : Nat) (hM : 0 < M) :
    S M (condSelfJoin L) (fun r => (grp.mul (grp.inv r.2.1) r.1.1, grp.mul r.1.1 r.1.2)) ≤
      2 * S M (condSelfJoin L) (fun r => grp.mul r.1.1 r.1.2) +
      2 * ((condSelfJoin L).pts.length : Int) := by
  let J := condSelfJoin L
  let oDS : Obs ((G × G) × (G × G)) := ⟨G × G, inferInstance, fun r => (grp.mul (grp.inv r.2.1) r.1.1, grp.mul r.1.1 r.1.2)⟩
  let oS : Obs ((G × G) × (G × G)) := ⟨G, inferInstance, fun r => grp.mul r.1.1 r.1.2⟩
  have hL := limit_C2A_nonabelian L
  have hL' : LimLe (fun M => sumEnt [oDS] M J) (fun M => sumEnt [oS, oS] M J) J.pts.length :=
    limNonpos_mono _ _ _ (fun M => by
        show S M J (fun r => (grp.mul (grp.inv r.2.1) r.1.1, grp.mul r.1.1 r.1.2)) + 0 -
            (S M J (fun r => grp.mul r.1.1 r.1.2) + (S M J (fun r => grp.mul r.1.1 r.1.2) + 0)) ≤
          (S M J (fun r => (grp.mul (grp.inv r.2.1) r.1.1, grp.mul r.1.1 r.1.2)) - 2 * S M J (fun r => r.1.1)) -
          2 * (S M J (fun r => grp.mul r.1.1 r.1.2) - S M J (fun r => r.1.1))
        omega) hL
  have hb := sums_band_of_limLe [oDS] [oS, oS] J hL' M hM
  change S M J (fun r => (grp.mul (grp.inv r.2.1) r.1.1, grp.mul r.1.1 r.1.2)) + 0 ≤
    (S M J (fun r => grp.mul r.1.1 r.1.2) + (S M J (fun r => grp.mul r.1.1 r.1.2) + 0)) +
    ((2 : Nat) : Int) * (J.pts.length : Int) at hb
  have e2 : ((2 : Nat) : Int) = 2 := rfl
  rw [e2] at hb
  show S M J (fun r => (grp.mul (grp.inv r.2.1) r.1.1, grp.mul r.1.1 r.1.2)) ≤
    2 * S M J (fun r => grp.mul r.1.1 r.1.2) + 2 * (J.pts.length : Int)
  omega

theorem lemma_H2_1_band_two {G : Type} [DecidableEq G] [grp : AbelianGroup G] (LU LV : Law G)
    (M : Nat) (hM : 0 < M) :
    S M ((LU.prod LU).prod LV) (fun t => grp.add t.1.1 t.1.2) +
        S M ((LU.prod LU).prod LV) (fun t => t.2) ≤
      2 * S M ((LU.prod LU).prod LV) (fun t => grp.add t.1.1 t.2) +
        2 * (((LU.prod LU).prod LV).pts.length : Int) := by
  let J := (LU.prod LU).prod LV
  let oU : Obs ((G × G) × G) := ⟨G, inferInstance, fun t => grp.add t.1.1 t.1.2⟩
  let oV : Obs ((G × G) × G) := ⟨G, inferInstance, fun t => t.2⟩
  let oW : Obs ((G × G) × G) := ⟨G, inferInstance, fun t => grp.add t.1.1 t.2⟩
  have hL := limit_lemma_H2_1 LU LV
  have hL' : LimLe (fun M => sumEnt [oU, oV] M J) (fun M => sumEnt [oW, oW] M J) J.pts.length :=
    limNonpos_mono _ _ _ (fun M => by
        show S M J (fun t => grp.add t.1.1 t.1.2) + (S M J (fun t => t.2) + 0) -
            (S M J (fun t => grp.add t.1.1 t.2) + (S M J (fun t => grp.add t.1.1 t.2) + 0)) ≤
          (S M J (fun t => grp.add t.1.1 t.1.2) + S M J (fun t => t.2)) - 2 * S M J (fun t => grp.add t.1.1 t.2)
        omega) hL
  have hb := sums_band_of_limLe [oU, oV] [oW, oW] J hL' M hM
  change S M J (fun t => grp.add t.1.1 t.1.2) + (S M J (fun t => t.2) + 0) ≤
    (S M J (fun t => grp.add t.1.1 t.2) + (S M J (fun t => grp.add t.1.1 t.2) + 0)) +
    ((2 : Nat) : Int) * (J.pts.length : Int) at hb
  have e2 : ((2 : Nat) : Int) = 2 := rfl
  rw [e2] at hb
  show S M J (fun t => grp.add t.1.1 t.1.2) + S M J (fun t => t.2) ≤
    2 * S M J (fun t => grp.add t.1.1 t.2) + 2 * (J.pts.length : Int)
  omega

end BandsW11
