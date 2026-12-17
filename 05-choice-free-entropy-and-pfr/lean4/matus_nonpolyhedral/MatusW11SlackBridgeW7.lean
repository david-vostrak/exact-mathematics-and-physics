-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import MatusW11BridgeW7
import MatusBishopNPW7

namespace MatusW11SlackBridgeW7

open FlogW10 GibbsW10 EntropyW10 LimitOrderW11 ShannonLimitW11 SemanticsW11 DecisionW11 TangentLawW11
open MatusTangentBandW7 MatusTangentGlueW7 MatusTangentSymW7 MatusIntegerFacetW7 MatusRationalFacetW7
open MatusBishopFacetW7 MatusW11BridgeW7 MatusBishopNPW7

theorem limLe_sums_slack2_iff {α : Type} (P N : List (Obs α)) (L : Law α) (sL sR : Nat) :
    LimLe (fun M => sumEnt P M L + (M : Int) * (sL : Int))
          (fun M => sumEnt N M L + (M : Int) * (sR : Int)) L.pts.length ↔
      2 ^ sL * lhsW P N L ≤ 2 ^ sR * rhsW P N L := by
  have hW := L.hpos
  have hPc := prodCnt_pos P L
  have hNc := prodCnt_pos N L
  have hX : 0 < 2 ^ sL * lhsW P N L := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos hW) hNc)
  have hY : 0 < 2 ^ sR * rhsW P N L := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos hW) hPc)
  have hY0 : 0 < rhsW P N L := Nat.mul_pos (Nat.pow_pos hW) hPc
  constructor
  · intro hL
    rcases Nat.lt_or_ge (2 ^ sR * rhsW P N L) (2 ^ sL * lhsW P N L) with hlt | hge
    · exfalso
      let g : Nat := (P.length + N.length) * L.pts.length + P.length * L.pts.length + 1
      let M : Nat := (2 ^ sR * rhsW P N L) * g
      have hMpos : 0 < M := Nat.mul_pos hY (Nat.succ_pos _)
      have hreg : Regular (fun K => (sumEnt P K L + (K : Int) * (sL : Int)) -
          (sumEnt N K L + (K : Int) * (sR : Int))) (P.length + N.length) L.pts.length := by
        have r := regular_add _ _ _ _ _ (sumEnt_regular P L) (regular_neg _ _ _ (sumEnt_regular N L))
        intro K N' hK hN'
        have h := r K N' hK hN'
        dsimp only at h
        have eK : (N' : Int) * ((sumEnt P K L + (K : Int) * (sL : Int)) -
            (sumEnt N K L + (K : Int) * (sR : Int))) -
            (K : Int) * ((sumEnt P N' L + (N' : Int) * (sL : Int)) -
            (sumEnt N N' L + (N' : Int) * (sR : Int))) =
            (N' : Int) * (sumEnt P K L + -sumEnt N K L) -
            (K : Int) * (sumEnt P N' L + -sumEnt N N' L) := by
          rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
            Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_neg,
            Int.mul_left_comm (N' : Int) (K : Int) (sL : Int),
            Int.mul_left_comm (N' : Int) (K : Int) (sR : Int)]
          omega
        show (N' : Int) * ((sumEnt P K L + (K : Int) * (sL : Int)) -
            (sumEnt N K L + (K : Int) * (sR : Int))) -
            (K : Int) * ((sumEnt P N' L + (N' : Int) * (sL : Int)) -
            (sumEnt N N' L + (N' : Int) * (sR : Int))) ≤ _
        rw [eK]
        exact h
      apply not_limNonpos_of_witness _ (P.length + N.length) L.pts.length M hreg hMpos _ hL
      obtain ⟨sp, hsp, _, hp2⟩ := sumEnt_sandwich P M L hMpos
      obtain ⟨sn, hsn, hn1, _⟩ := sumEnt_sandwich N M L hMpos
      have hgap := pow_gap_gen (2 ^ sR * rhsW P N L) (2 ^ sL * lhsW P N L) g hY hlt
      rw [vpow_eq] at hp2 hn1
      have hgap' : 2 ^ (g + sR * M) * rhsW P N L ^ M ≤ 2 ^ (sL * M) * lhsW P N L ^ M := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at hgap
        rw [Nat.pow_add, Nat.mul_assoc]
        exact hgap
      have hA : 2 ^ sn * lhsW P N L ^ M ≤
          (L.pts.length ^ (L.pts.length * P.length)) ^ M * (L.pts.length ^ (L.pts.length * N.length)) ^ M := by
        unfold lhsW
        rw [Nat.mul_pow, Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ hn1
      have hB : (L.pts.length ^ (L.pts.length * P.length)) ^ M * (L.pts.length ^ (L.pts.length * N.length)) ^ M ≤
          2 ^ (sp + P.length * L.pts.length) * rhsW P N L ^ M := by
        unfold rhsW
        rw [Nat.mul_pow, Nat.mul_left_comm, Nat.mul_comm ((L.pts.length ^ (L.pts.length * P.length)) ^ M)]
        exact Nat.mul_le_mul_left _ hp2
      have hAB : 2 ^ (sL * M) * (2 ^ sn * lhsW P N L ^ M) ≤
          2 ^ (sp + P.length * L.pts.length + sL * M) * rhsW P N L ^ M := by
        have hm := Nat.mul_le_mul_left (2 ^ (sL * M)) (Nat.le_trans hA hB)
        conv at hm => rhs; rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (sL * M) (sp + P.length * L.pts.length)]
        exact hm
      have hC : 2 ^ (sn + g + sR * M) * rhsW P N L ^ M ≤
          2 ^ (sL * M) * (2 ^ sn * lhsW P N L ^ M) := by
        have hm := Nat.mul_le_mul_left (2 ^ sn) hgap'
        have eL : 2 ^ sn * (2 ^ (g + sR * M) * rhsW P N L ^ M) =
            2 ^ (sn + g + sR * M) * rhsW P N L ^ M := by
          rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.add_assoc sn g (sR * M)]
        have eR : 2 ^ sn * (2 ^ (sL * M) * lhsW P N L ^ M) =
            2 ^ (sL * M) * (2 ^ sn * lhsW P N L ^ M) := by
          rw [Nat.mul_left_comm]
        rw [eL, eR] at hm
        exact hm
      have hD := le_of_two_pow_mul_le_cf (Nat.pow_pos hY0) (Nat.le_trans hC hAB)
      show ((P.length + N.length : Nat) : Int) * (L.pts.length : Int) <
        (sumEnt P M L + (M : Int) * (sL : Int)) - (sumEnt N M L + (M : Int) * (sR : Int))
      rw [hsp, hsn]
      have e1 : ((P.length + N.length : Nat) : Int) * (L.pts.length : Int) =
          (((P.length + N.length) * L.pts.length : Nat) : Int) := by rw [Int.natCast_mul]
      have eL : (M : Int) * (sL : Int) = ((sL * M : Nat) : Int) := by
        rw [← Int.natCast_mul, Nat.mul_comm]
      have eR : (M : Int) * (sR : Int) = ((sR * M : Nat) : Int) := by
        rw [← Int.natCast_mul, Nat.mul_comm]
      rw [e1, eL, eR]
      have e2 : g = (P.length + N.length) * L.pts.length + P.length * L.pts.length + 1 := rfl
      omega
    · exact hge
  · intro hle
    apply limLe_of_band _ _ N.length L.pts.length
    intro M hM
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
    have hAB := Nat.mul_le_mul_left (2 ^ (sL * M)) (Nat.le_trans hA hB)
    have hC : 2 ^ (sL * M) * (2 ^ (sn + N.length * L.pts.length) * lhsW P N L ^ M) ≤
        2 ^ (sn + sR * M + N.length * L.pts.length) * rhsW P N L ^ M := by
      have hp := Nat.pow_le_pow_left hle M
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at hp
      have hm := Nat.mul_le_mul_left (2 ^ (sn + N.length * L.pts.length)) hp
      have eL : 2 ^ (sL * M) * (2 ^ (sn + N.length * L.pts.length) * lhsW P N L ^ M) =
          2 ^ (sn + N.length * L.pts.length) * (2 ^ (sL * M) * lhsW P N L ^ M) := by
        rw [Nat.mul_left_comm]
      have eR : 2 ^ (sn + N.length * L.pts.length) * (2 ^ (sR * M) * rhsW P N L ^ M) =
          2 ^ (sn + sR * M + N.length * L.pts.length) * rhsW P N L ^ M := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, show sn + N.length * L.pts.length + sR * M = sn + sR * M + N.length * L.pts.length by omega]
      rw [eL, ← eR]
      exact hm
    have hD_raw := Nat.le_trans hAB hC
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (sL * M) sp] at hD_raw
    have hD := le_of_two_pow_mul_le_cf (Nat.pow_pos hY0) hD_raw
    rw [hsp, hsn]
    have e1 : ((N.length : Nat) : Int) * (L.pts.length : Int) = ((N.length * L.pts.length : Nat) : Int) := by
      rw [Int.natCast_mul]
    have eL : (M : Int) * (sL : Int) = ((sL * M : Nat) : Int) := by
      rw [← Int.natCast_mul, Nat.mul_comm]
    have eR : (M : Int) * (sR : Int) = ((sR * M : Nat) : Int) := by
      rw [← Int.natCast_mul, Nat.mul_comm]
    rw [e1, eL, eR]
    omega

theorem limLe_sums_slack_iff {α : Type} (P N : List (Obs α)) (L : Law α) (s : Nat) :
    LimLe (fun M => sumEnt P M L) (fun M => sumEnt N M L + (M : Int) * (s : Int)) L.pts.length ↔
      lhsW P N L ≤ 2 ^ s * rhsW P N L := by
  have h := limLe_sums_slack2_iff P N L 0 s
  have eL : (fun M : Nat => sumEnt P M L + (M : Int) * ((0 : Nat) : Int)) = (fun M => sumEnt P M L) := by
    funext M
    rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
  have eR : 2 ^ 0 * lhsW P N L = lhsW P N L := by
    rw [Nat.pow_zero, Nat.one_mul]
  rw [eL, eR] at h
  exact h

def signedEnt (z : Nat → Int) (K : Nat) (L : Law (Nat × Nat × Nat × Nat)) : Int :=
  sumInt (ms.map (fun S => z S * (maskObs S).ent K L))

theorem sumEnt_append {α : Type} (os1 os2 : List (Obs α)) (K : Nat) (L : Law α) :
    sumEnt (os1 ++ os2) K L = sumEnt os1 K L + sumEnt os2 K L := by
  unfold sumEnt
  rw [List.map_append, sumInt_append]

theorem sumEnt_replicate {α : Type} (m : Nat) (o : Obs α) (K : Nat) (L : Law α) :
    sumEnt (List.replicate m o) K L = (m : Int) * o.ent K L := by
  induction m with
  | zero =>
    rw [List.replicate_zero]
    change sumInt [] = ((0 : Nat) : Int) * o.ent K L
    rw [sumInt_nil, Int.natCast_zero, Int.zero_mul]
  | succ k ih =>
    rw [List.replicate_succ]
    change o.ent K L + sumEnt (List.replicate k o) K L = ((k + 1 : Nat) : Int) * o.ent K L
    rw [ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem sumEnt_obsList_aux (k : Nat → Nat) (l : List Nat) (K : Nat) (L : Law (Nat × Nat × Nat × Nat)) :
    sumEnt (obsList k l) K L = sumInt (l.map (fun S => (k S : Int) * (maskObs S).ent K L)) := by
  induction l with
  | nil => rfl
  | cons S rest ih =>
    show sumEnt (List.replicate (k S) (maskObs S) ++ obsList k rest) K L =
      (k S : Int) * (maskObs S).ent K L + sumInt (rest.map (fun S => (k S : Int) * (maskObs S).ent K L))
    rw [sumEnt_append, sumEnt_replicate, ih]

theorem sumEnt_obsList_sub (z : Nat → Int) (K : Nat) (L : Law (Nat × Nat × Nat × Nat)) :
    sumEnt (obsList (fun S => (z S).toNat) ms) K L -
      sumEnt (obsList (fun S => (-(z S)).toNat) ms) K L = signedEnt z K L := by
  rw [sumEnt_obsList_aux, sumEnt_obsList_aux, ← sumInt_map_sub]
  unfold signedEnt
  apply sumInt_map_congr ms
  intro S _
  have htn := tn (z S)
  rw [← Int.sub_mul, htn]

theorem sumEnt_obsList_smul (r : Nat) (k : Nat → Nat) (l : List Nat) (K : Nat)
    (L : Law (Nat × Nat × Nat × Nat)) :
    sumEnt (obsList (fun S => r * k S) l) K L = (r : Int) * sumEnt (obsList k l) K L := by
  rw [sumEnt_obsList_aux, sumEnt_obsList_aux, ← sumInt_map_mul_left]
  apply sumInt_map_congr l
  intro S _
  rw [Int.natCast_mul, Int.mul_assoc]

theorem obsList_lhs_tangent (ap an : Nat → Nat) (m : Nat) :
    lhsW (obsList an ms) (obsList ap ms) (tangentLaw m) =
      (3 * m + 1) ^ ((3 * m + 1) * sumOver ms an) *
        prodOver ms (fun S => prodS S [m, m, m, 1] ^ ap S) := by
  unfold lhsW
  rw [obsList_length, obsList_prodCnt, tangent_length]
  congr 1
  apply prod_congr
  intro S h
  rw [cnt_eq_prodS S m (ms_range S h)]

theorem obsList_rhs_tangent (ap an : Nat → Nat) (m : Nat) :
    rhsW (obsList an ms) (obsList ap ms) (tangentLaw m) =
      (3 * m + 1) ^ ((3 * m + 1) * sumOver ms ap) *
        prodOver ms (fun S => prodS S [m, m, m, 1] ^ an S) := by
  unfold rhsW
  rw [obsList_length, obsList_prodCnt, tangent_length]
  congr 1
  apply prod_congr
  intro S h
  rw [cnt_eq_prodS S m (ms_range S h)]

theorem w11_valid_iff_validAt_slack (r : Row) (m s : Nat) :
    LimLe (fun K => sumEnt (obsList r.an ms) K (tangentLaw m))
          (fun K => sumEnt (obsList r.ap ms) K (tangentLaw m) + (K : Int) * (s : Int))
          (tangentLaw m).pts.length ↔
      (3 * m + 1) ^ ((3 * m + 1) * r.sn) * prodOver ms (fun S => prodS S [m, m, m, 1] ^ r.ap S) ≤
        2 ^ s * ((3 * m + 1) ^ ((3 * m + 1) * r.sp) * prodOver ms (fun S => prodS S [m, m, m, 1] ^ r.an S)) := by
  rw [limLe_sums_slack_iff, obsList_lhs_tangent, obsList_rhs_tangent]
  rfl

theorem w11_valid_iff_nonnegAt (a : BishopRow) (m M : Nat) :
    LimLe (fun K => sumEnt (obsList (a.seq.an M) ms) K (tangentLaw m))
          (fun K => sumEnt (obsList (a.seq.ap M) ms) K (tangentLaw m) +
            (K : Int) * ((32 * (tangentLaw m).pts.length : Nat) : Int))
          (tangentLaw m).pts.length ↔
      (3 * m + 1) ^ ((3 * m + 1) * a.seq.sn M) * prodOver ms (fun S => prodS S [m, m, m, 1] ^ a.seq.ap M S) ≤
        2 ^ (32 * (3 * m + 1)) * ((3 * m + 1) ^ ((3 * m + 1) * a.seq.sp M) *
          prodOver ms (fun S => prodS S [m, m, m, 1] ^ a.seq.an M S)) := by
  rw [limLe_sums_slack_iff, obsList_lhs_tangent, obsList_rhs_tangent, tangent_length]
  rfl

theorem w11_valid_iff_nonnegOn (a : BishopRow) (m : Nat) :
    (∀ M : Nat, LimLe (fun K => sumEnt (obsList (a.seq.an M) ms) K (tangentLaw m))
          (fun K => sumEnt (obsList (a.seq.ap M) ms) K (tangentLaw m) +
            (K : Int) * ((32 * (tangentLaw m).pts.length : Nat) : Int))
          (tangentLaw m).pts.length) ↔
      nonnegOn a m := by
  unfold nonnegOn
  constructor
  · intro h M
    exact (w11_valid_iff_nonnegAt a m M).mp (h M)
  · intro h M
    exact (w11_valid_iff_nonnegAt a m M).mpr (h M)

theorem limLe_neg_signed_iff (z : Nat → Int) (L : Law (Nat × Nat × Nat × Nat)) (sL sR : Nat) :
    LimLe (fun K => -(signedEnt z K L) + (K : Int) * (sL : Int))
          (fun K => (K : Int) * (sR : Int)) L.pts.length ↔
      LimLe (fun K => sumEnt (obsList (fun S => (-(z S)).toNat) ms) K L + (K : Int) * (sL : Int))
            (fun K => sumEnt (obsList (fun S => (z S).toNat) ms) K L + (K : Int) * (sR : Int)) L.pts.length := by
  unfold LimLe
  have e : (fun K => -(signedEnt z K L) + (K : Int) * (sL : Int) - (K : Int) * (sR : Int)) =
      (fun K => (sumEnt (obsList (fun S => (-(z S)).toNat) ms) K L + (K : Int) * (sL : Int)) -
        (sumEnt (obsList (fun S => (z S).toNat) ms) K L + (K : Int) * (sR : Int))) := by
    funext K
    have hs := sumEnt_obsList_sub z K L
    omega
  rw [e]

theorem limLe_pos_signed_iff (z : Nat → Int) (L : Law (Nat × Nat × Nat × Nat)) (sL sR : Nat) :
    LimLe (fun K => signedEnt z K L + (K : Int) * (sL : Int))
          (fun K => (K : Int) * (sR : Int)) L.pts.length ↔
      LimLe (fun K => sumEnt (obsList (fun S => (z S).toNat) ms) K L + (K : Int) * (sL : Int))
            (fun K => sumEnt (obsList (fun S => (-(z S)).toNat) ms) K L + (K : Int) * (sR : Int)) L.pts.length := by
  unfold LimLe
  have e : (fun K => signedEnt z K L + (K : Int) * (sL : Int) - (K : Int) * (sR : Int)) =
      (fun K => (sumEnt (obsList (fun S => (z S).toNat) ms) K L + (K : Int) * (sL : Int)) -
        (sumEnt (obsList (fun S => (-(z S)).toNat) ms) K L + (K : Int) * (sR : Int))) := by
    funext K
    have hs := sumEnt_obsList_sub z K L
    omega
  rw [e]

theorem w11_signed_iff_nonnegOn (a : BishopRow) (m : Nat) :
    (∀ M : Nat, LimLe (fun K => -(signedEnt (a.z M) K (tangentLaw m)))
          (fun K => (K : Int) * ((32 * (tangentLaw m).pts.length : Nat) : Int))
          (tangentLaw m).pts.length) ↔
      nonnegOn a m := by
  have e : ∀ M, LimLe (fun K => -(signedEnt (a.z M) K (tangentLaw m)))
      (fun K => (K : Int) * ((32 * (tangentLaw m).pts.length : Nat) : Int)) (tangentLaw m).pts.length ↔
      LimLe (fun K => sumEnt (obsList (a.seq.an M) ms) K (tangentLaw m))
            (fun K => sumEnt (obsList (a.seq.ap M) ms) K (tangentLaw m) +
              (K : Int) * ((32 * (tangentLaw m).pts.length : Nat) : Int))
            (tangentLaw m).pts.length := by
    intro M
    have h := limLe_neg_signed_iff (a.z M) (tangentLaw m) 0 (32 * (tangentLaw m).pts.length)
    have e1 : (fun K : Nat => -(signedEnt (a.z M) K (tangentLaw m)) + (K : Int) * ((0 : Nat) : Int)) =
        (fun K => -(signedEnt (a.z M) K (tangentLaw m))) := by
      funext K; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
    have e2 : (fun K : Nat => sumEnt (obsList (fun S => (-(a.z M S)).toNat) ms) K (tangentLaw m) +
        (K : Int) * ((0 : Nat) : Int)) =
        (fun K => sumEnt (obsList (a.seq.an M) ms) K (tangentLaw m)) := by
      funext K; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]; rfl
    rw [e1, e2] at h
    exact h
  rw [← w11_valid_iff_nonnegOn a m]
  constructor
  · intro h M; exact (e M).mp (h M)
  · intro h M; exact (e M).mpr (h M)

theorem obsList_lhs_p0 (ap an : Nat → Nat) :
    lhsW (obsList an ms) (obsList ap ms) p0Law = 27 ^ sumOver ms an * 4 ^ sumOver ms (fun S => qInd S * ap S) := by
  unfold lhsW
  rw [obsList_length, obsList_prodCnt, prodOver_pow4 ms ap (fun _ h => h)]
  show 3 ^ (3 * sumOver ms an) * 4 ^ sumOver ms (fun S => qInd S * ap S) = _
  rw [Nat.pow_mul]

theorem obsList_rhs_p0 (ap an : Nat → Nat) :
    rhsW (obsList an ms) (obsList ap ms) p0Law = 27 ^ sumOver ms ap * 4 ^ sumOver ms (fun S => qInd S * an S) := by
  unfold rhsW
  rw [obsList_length, obsList_prodCnt, prodOver_pow4 ms an (fun _ h => h)]
  show 3 ^ (3 * sumOver ms ap) * 4 ^ sumOver ms (fun S => qInd S * an S) = _
  rw [Nat.pow_mul]

theorem w11_signed_iff_orthH0 (a : BishopRow) :
    (∀ M : Nat, LimLe (fun K => signedEnt (a.z M) K p0Law)
          (fun K => (K : Int) * ((32 * p0Law.pts.length : Nat) : Int)) p0Law.pts.length) ↔
      orthH0 a := by
  unfold orthH0
  constructor
  · intro h M
    have h1 := (limLe_pos_signed_iff (a.z M) p0Law 0 (32 * p0Law.pts.length)).mp (by
      have hm := h M
      have e : (fun K : Nat => signedEnt (a.z M) K p0Law + (K : Int) * ((0 : Nat) : Int)) =
          (fun K => signedEnt (a.z M) K p0Law) := by
        funext K; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
      rw [e]
      exact hm)
    have e2 : (fun K : Nat => sumEnt (obsList (fun S => (a.z M S).toNat) ms) K p0Law +
        (K : Int) * ((0 : Nat) : Int)) =
        (fun K => sumEnt (obsList (fun S => (a.z M S).toNat) ms) K p0Law) := by
      funext K; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
    rw [e2] at h1
    have h2 := (limLe_sums_slack_iff _ _ p0Law (32 * p0Law.pts.length)).mp h1
    rw [obsList_lhs_p0, obsList_rhs_p0] at h2
    exact h2
  · intro h M
    have h2 : lhsW (obsList (fun S => (a.z M S).toNat) ms) (obsList (fun S => (-(a.z M S)).toNat) ms) p0Law ≤
        2 ^ (32 * p0Law.pts.length) *
          rhsW (obsList (fun S => (a.z M S).toNat) ms) (obsList (fun S => (-(a.z M S)).toNat) ms) p0Law := by
      rw [obsList_lhs_p0, obsList_rhs_p0]
      exact h M
    have h1 := (limLe_sums_slack_iff _ _ p0Law (32 * p0Law.pts.length)).mpr h2
    have h3 := (limLe_pos_signed_iff (a.z M) p0Law 0 (32 * p0Law.pts.length)).mpr (by
      have e2 : (fun K : Nat => sumEnt (obsList (fun S => (a.z M S).toNat) ms) K p0Law +
          (K : Int) * ((0 : Nat) : Int)) =
          (fun K => sumEnt (obsList (fun S => (a.z M S).toNat) ms) K p0Law) := by
        funext K; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
      rw [e2]
      exact h1)
    have e : (fun K : Nat => signedEnt (a.z M) K p0Law + (K : Int) * ((0 : Nat) : Int)) =
        (fun K => signedEnt (a.z M) K p0Law) := by
      funext K; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
    rw [e] at h3
    exact h3

theorem w11_signed_iff_h0Lower (a : BRow) (C M : Nat) :
    LimLe (fun K => -(signedEnt (a.row.z M) K p0Law))
          (fun K => (K : Int) * ((C * p0Law.pts.length : Nat) : Int)) p0Law.pts.length ↔
      h0Lower a C M := by
  unfold h0Lower
  have h1 := limLe_neg_signed_iff (a.row.z M) p0Law 0 (C * p0Law.pts.length)
  have e1 : (fun K : Nat => -(signedEnt (a.row.z M) K p0Law) + (K : Int) * ((0 : Nat) : Int)) =
      (fun K => -(signedEnt (a.row.z M) K p0Law)) := by
    funext K; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
  have e2 : (fun K : Nat => sumEnt (obsList (fun S => (-(a.row.z M S)).toNat) ms) K p0Law +
      (K : Int) * ((0 : Nat) : Int)) =
      (fun K => sumEnt (obsList (fun S => (-(a.row.z M S)).toNat) ms) K p0Law) := by
    funext K; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
  rw [e1, e2] at h1
  rw [h1, limLe_sums_slack_iff, obsList_lhs_p0, obsList_rhs_p0]
  have ep : C * p0Law.pts.length = 3 * C := by
    show C * 3 = 3 * C
    exact Nat.mul_comm C 3
  rw [ep]
  rfl

theorem sum_qInd_smul (r : Nat) (k : Nat → Nat) :
    sumOver ms (fun S => qInd S * (r * k S)) = r * sumOver ms (fun S => qInd S * k S) := by
  rw [← sum_mul_const]
  apply sum_congr
  intro S _
  rw [Nat.mul_left_comm]

theorem w11_signed_iff_posWit (a : BRow) (p r M : Nat) :
    LimLe (fun K => (K : Int) * ((M * p : Nat) : Int) - (r : Int) * signedEnt (a.row.z M) K p0Law)
          (fun K => (K : Int) * ((96 * r : Nat) : Int)) p0Law.pts.length ↔
      posWit a p r M := by
  unfold posWit
  let P := obsList (fun S => r * a.row.seq.an M S) ms
  let N := obsList (fun S => r * a.row.seq.ap M S) ms
  have hdiff : ∀ K : Nat,
      ((K : Int) * ((M * p : Nat) : Int) - (r : Int) * signedEnt (a.row.z M) K p0Law) -
        (K : Int) * ((96 * r : Nat) : Int) =
      (sumEnt P K p0Law + (K : Int) * ((M * p : Nat) : Int)) -
        (sumEnt N K p0Law + (K : Int) * ((96 * r : Nat) : Int)) := by
    intro K
    have hP : sumEnt P K p0Law = (r : Int) * sumEnt (obsList (a.row.seq.an M) ms) K p0Law :=
      sumEnt_obsList_smul r (a.row.seq.an M) ms K p0Law
    have hN : sumEnt N K p0Law = (r : Int) * sumEnt (obsList (a.row.seq.ap M) ms) K p0Law :=
      sumEnt_obsList_smul r (a.row.seq.ap M) ms K p0Law
    have hs := sumEnt_obsList_sub (a.row.z M) K p0Law
    have hP' : sumEnt (obsList (a.row.seq.an M) ms) K p0Law =
        sumEnt (obsList (fun S => (-(a.row.z M S)).toNat) ms) K p0Law := rfl
    have hN' : sumEnt (obsList (a.row.seq.ap M) ms) K p0Law =
        sumEnt (obsList (fun S => (a.row.z M S).toNat) ms) K p0Law := rfl
    rw [hP, hN, hP', hN']
    rw [← hs, Int.mul_sub]
    omega
  have hlim : LimLe (fun K => (K : Int) * ((M * p : Nat) : Int) - (r : Int) * signedEnt (a.row.z M) K p0Law)
      (fun K => (K : Int) * ((96 * r : Nat) : Int)) p0Law.pts.length ↔
      LimLe (fun K => sumEnt P K p0Law + (K : Int) * ((M * p : Nat) : Int))
            (fun K => sumEnt N K p0Law + (K : Int) * ((96 * r : Nat) : Int)) p0Law.pts.length := by
    unfold LimLe
    have ef : (fun K : Nat => ((K : Int) * ((M * p : Nat) : Int) - (r : Int) * signedEnt (a.row.z M) K p0Law) -
        (K : Int) * ((96 * r : Nat) : Int)) =
        (fun K : Nat => (sumEnt P K p0Law + (K : Int) * ((M * p : Nat) : Int)) -
          (sumEnt N K p0Law + (K : Int) * ((96 * r : Nat) : Int))) := by
      funext K; exact hdiff K
    rw [ef]
  rw [hlim, limLe_sums_slack2_iff]
  have eL : lhsW P N p0Law = 27 ^ (r * a.row.seq.sn M) * 4 ^ (r * a.row.seq.wp M) := by
    dsimp only [P, N]
    rw [obsList_lhs_p0, sum_mul_const, sum_qInd_smul]
    rfl
  have eR : rhsW P N p0Law = 27 ^ (r * a.row.seq.sp M) * 4 ^ (r * a.row.seq.wn M) := by
    dsimp only [P, N]
    rw [obsList_rhs_p0, sum_mul_const, sum_qInd_smul]
    rfl
  rw [eL, eR, Nat.mul_comm (2 ^ (M * p))]

end MatusW11SlackBridgeW7
