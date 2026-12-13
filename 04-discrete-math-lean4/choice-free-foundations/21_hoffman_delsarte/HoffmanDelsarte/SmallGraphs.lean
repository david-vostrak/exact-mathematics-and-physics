-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  SmallGraphs.lean
  100% Axiom-Free (`0` axioms) Lean 4 formalizations of:
    1. Petersen_10: srg(10,3,0,1), alpha = 4 (Hoffman tight + neighborhood regularity s=2)
    2. Clebsch_16: srg(16,5,0,2), Hoffman <= 6, exact alpha = 5 via vertex-transitive N^c(0)=srg(10,3,0,1) lifting + witness
    3. Clebsch_comp_16: srg(16,10,6,6), alpha = 2 (Hoffman <= floor(8/3) = 2 + witness)
    4. Schlafli_27: srg(27,16,10,8), alpha = 3 (Hoffman tight + neighborhood regularity s=2)
    5. Schlafli_comp_27: srg(27,10,1,5), Hoffman <= 9, exact alpha = 6 via 3-level tower
       Petersen_10 -> Clebsch_16 -> Schlafli_comp_27 + witness!
-/

import HoffmanDelsarte.BitmaskBridge

namespace HoffmanDelsarte

/-! ### 1. Petersen Graph `srg(10, 3, 0, 1)` (`alpha = 4`) -/

def petersenMask (i : Nat) : Nat :=
  if i < 10 then
    (if i < 5 then
    (if i < 2 then
      (if i < 1 then 896 else 608)
    else
      (if i < 3 then 336 else (if i < 4 then 176 else 524)))
  else
    (if i < 7 then
      (if i < 6 then 266 else 134)
    else
      (if i < 8 then 73 else (if i < 9 then 37 else 19))))
  else 0

def petersenAdj : Nat → Nat → Int := adjOfMask petersenMask
def petersenWitMask : Nat := 15

theorem petersen_isSRG : IsSRG 10 3 0 1 petersenAdj :=
  isSRG_of_checkSRGMask (rfl : checkSRGMask 10 3 0 1 petersenMask = true)

theorem petersen_hoffman_upper {x : Nat → Int} (hind : IsIndepIndicator 10 petersenAdj x) :
    cardNat 10 x ≤ 4 :=
  n_le_of_mul_le_lt
    (hoffman_srg_universal (r := 1) (s := 2) petersen_isSRG (Nat.succ_pos 9) (Nat.succ_pos 2) rfl rfl rfl hind)
    (nat_lt_of_blt (rfl : Nat.blt 20 25 = true))

theorem petersen_witness :
    IsIndepIndicator 10 petersenAdj (fun i => bitAt petersenWitMask i) ∧
    cardNat 10 (fun i => bitAt petersenWitMask i) = 4 :=
  indepWitness_of_check (rfl : checkIndepWitness 10 4 petersenMask petersenWitMask = true)

theorem petersen_tightness_regularity {x : Nat → Int} (hind : IsIndepIndicator 10 petersenAdj x)
    (hcard : cardNat 10 x = 4) {i : Nat} (hi : i < 10) (hout : x i = 0) :
    sumN 10 (fun j => petersenAdj i j * x j) = 2 :=
  hoffman_srg_tightness_outside (r := 1) (s := 2) petersen_isSRG
    (Nat.succ_pos 9) (Nat.succ_pos 2) rfl rfl rfl hind (congrArg (5 * ·) hcard) hi hout

/-! ### 2. Clebsch Graph `srg(16, 5, 0, 2)` (`Hoffman ≤ 6`, exact `alpha = 5`) -/

def clebschMask (i : Nat) : Nat :=
  if i < 16 then
    (if i < 8 then
    (if i < 4 then
      (if i < 2 then (if i < 1 then 59520 else 54336) else (if i < 3 then 45600 else 28944))
    else
      (if i < 6 then (if i < 5 then 36360 else 19716) else (if i < 7 then 11010 else 5889)))
  else
    (if i < 12 then
      (if i < 10 then (if i < 9 then 33000 else 16596) else (if i < 11 then 8370 else 4209))
    else
      (if i < 14 then (if i < 13 then 2190 else 1101) else (if i < 15 then 555 else 279))))
  else 0

def clebschAdj : Nat → Nat → Int := adjOfMask clebschMask
def clebschWitMask : Nat := 59520

theorem clebsch_isSRG : IsSRG 16 5 0 2 clebschAdj :=
  isSRG_of_checkSRGMask (rfl : checkSRGMask 16 5 0 2 clebschMask = true)

theorem clebsch_hoffman_upper {x : Nat → Int} (hind : IsIndepIndicator 16 clebschAdj x) :
    cardNat 16 x ≤ 6 :=
  n_le_of_mul_le_lt
    (hoffman_srg_universal (r := 1) (s := 3) clebsch_isSRG (Nat.succ_pos 15) (Nat.succ_pos 3) rfl rfl rfl hind)
    (nat_lt_of_blt (rfl : Nat.blt 48 56 = true))

def clebschG1 (i : Nat) : Nat :=
  if i < 16 then
    (if i < 8 then
    (if i < 4 then
      (if i < 2 then (if i < 1 then 1 else 0) else (if i < 3 then 3 else 2))
    else
      (if i < 6 then (if i < 5 then 5 else 4) else (if i < 7 then 7 else 6)))
  else
    (if i < 12 then
      (if i < 10 then (if i < 9 then 9 else 8) else (if i < 11 then 11 else 10))
    else
      (if i < 14 then (if i < 13 then 13 else 12) else (if i < 15 then 15 else 14))))
  else 0

def clebschG1Inv (i : Nat) : Nat :=
  if i < 16 then
    (if i < 8 then
    (if i < 4 then
      (if i < 2 then (if i < 1 then 1 else 0) else (if i < 3 then 3 else 2))
    else
      (if i < 6 then (if i < 5 then 5 else 4) else (if i < 7 then 7 else 6)))
  else
    (if i < 12 then
      (if i < 10 then (if i < 9 then 9 else 8) else (if i < 11 then 11 else 10))
    else
      (if i < 14 then (if i < 13 then 13 else 12) else (if i < 15 then 15 else 14))))
  else 0

def clebschG2 (i : Nat) : Nat :=
  if i < 16 then
    (if i < 8 then
    (if i < 4 then
      (if i < 2 then (if i < 1 then 0 else 3) else (if i < 3 then 5 else 6))
    else
      (if i < 6 then (if i < 5 then 9 else 10) else (if i < 7 then 12 else 15)))
  else
    (if i < 12 then
      (if i < 10 then (if i < 9 then 1 else 2) else (if i < 11 then 4 else 7))
    else
      (if i < 14 then (if i < 13 then 8 else 11) else (if i < 15 then 13 else 14))))
  else 0

def clebschG2Inv (i : Nat) : Nat :=
  if i < 16 then
    (if i < 8 then
    (if i < 4 then
      (if i < 2 then (if i < 1 then 0 else 8) else (if i < 3 then 9 else 1))
    else
      (if i < 6 then (if i < 5 then 10 else 2) else (if i < 7 then 3 else 11)))
  else
    (if i < 12 then
      (if i < 10 then (if i < 9 then 12 else 4) else (if i < 11 then 5 else 13))
    else
      (if i < 14 then (if i < 13 then 6 else 14) else (if i < 15 then 15 else 7))))
  else 0

def clebschStep (i : Nat) : Nat :=
  if i < 16 then
    (if i < 8 then
    (if i < 4 then
      (if i < 2 then (if i < 1 then 0 else 1) else (if i < 3 then 2 else 2))
    else
      (if i < 6 then (if i < 5 then 2 else 1) else (if i < 7 then 2 else 1)))
  else
    (if i < 12 then
      (if i < 10 then (if i < 9 then 2 else 1) else (if i < 11 then 2 else 1))
    else
      (if i < 14 then (if i < 13 then 2 else 1) else (if i < 15 then 2 else 1))))
  else 0

def clebschEmb0 (i : Nat) : Nat :=
  if i < 10 then
    (if i < 5 then
    (if i < 2 then
      (if i < 1 then 1 else 2)
    else
      (if i < 3 then 3 else (if i < 4 then 4 else 5)))
  else
    (if i < 7 then
      (if i < 6 then 6 else 8)
    else
      (if i < 8 then 9 else (if i < 9 then 10 else 12))))
  else 0

def clebschInv0 (i : Nat) : Nat :=
  if i < 16 then
    (if i < 8 then
    (if i < 4 then
      (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 1 else 2))
    else
      (if i < 6 then (if i < 5 then 3 else 4) else (if i < 7 then 5 else 0)))
  else
    (if i < 12 then
      (if i < 10 then (if i < 9 then 6 else 7) else (if i < 11 then 8 else 0))
    else
      (if i < 14 then (if i < 13 then 9 else 0) else (if i < 15 then 0 else 0))))
  else 0

def clebschSub0Mask (i : Nat) : Nat :=
  if i < 10 then
    (if i < 5 then
    (if i < 2 then
      (if i < 1 then 800 else 656)
    else
      (if i < 3 then 584 else (if i < 4 then 388 else 322)))
  else
    (if i < 7 then
      (if i < 6 then 193 else 52)
    else
      (if i < 8 then 42 else (if i < 9 then 25 else 7))))
  else 0


theorem clebsch_sub0_isSRG : IsSRG 10 3 0 1 (adjOfMask clebschSub0Mask) :=
  isSRG_of_checkSRGMask (rfl : checkSRGMask 10 3 0 1 clebschSub0Mask = true)

theorem clebsch_sub0_eq :
    ∀ a, a < 10 → ∀ b, b < 10 →
      clebschAdj (clebschEmb0 a) (clebschEmb0 b) = adjOfMask clebschSub0Mask a b :=
  fun a ha b hb =>
    bitAt_eq_of_bitAtB_eq (allN2_spec (rfl : allN 10 (fun i => allN 10 (fun j =>
      bitAtB (clebschMask (clebschEmb0 i)) (clebschEmb0 j) == bitAtB (clebschSub0Mask i) j)) = true) a ha b hb)

theorem clebsch_exact_upper {x : Nat → Int} (hind : IsIndepIndicator 16 clebschAdj x) :
    cardNat 16 x ≤ 5 := by
  have h1 : IsGraphAut 16 clebschAdj clebschG1 clebschG1Inv :=
    isGraphAut_of_check (rfl : checkGraphAut 16 clebschMask clebschG1 clebschG1Inv = true)
  have h2 : IsGraphAut 16 clebschAdj clebschG2 clebschG2Inv :=
    isGraphAut_of_check (rfl : checkGraphAut 16 clebschMask clebschG2 clebschG2Inv = true)
  have hw := walkToZero_of_check (rfl : checkWalkToZero 16 6 clebschG1 clebschG2 clebschStep = true)
  have hlt : ∀ a, a < 10 → clebschEmb0 a < 16 :=
    fun a ha => nat_lt_of_blt (allN_spec (rfl : allN 10 (fun i => Nat.blt (clebschEmb0 i) 16) = true) a ha)
  have hinj : ∀ a, a < 10 → ∀ b, b < 10 → clebschEmb0 a = clebschEmb0 b → a = b := by
    have hchk := allN2_spec (rfl : allN 10 (fun a => allN 10 (fun b =>
      !(Nat.beq (clebschEmb0 a) (clebschEmb0 b)) || Nat.beq a b)) = true)
    intro a ha b hb heq
    have hc := hchk a ha b hb
    rw [heq, n_beq_refl] at hc
    exact Nat.eq_of_beq_eq_true hc
  have hinv : ∀ u, u < 16 → u ≠ 0 → clebschAdj 0 u = 0 →
      clebschInv0 u < 10 ∧ clebschEmb0 (clebschInv0 u) = u := by
    have hchk := allN_spec (rfl : allN 16 (fun u =>
      Nat.beq u 0 || bitAtB (clebschMask 0) u ||
      (Nat.blt (clebschInv0 u) 10 && Nat.beq (clebschEmb0 (clebschInv0 u)) u)) = true)
    intro u hu hne hA0
    have hc := hchk u hu
    have hu0 : Nat.beq u 0 = false := by
      cases hb : Nat.beq u 0 with
      | false => rfl
      | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    have hbit : bitAtB (clebschMask 0) u = false := by
      cases hb : bitAtB (clebschMask 0) u with
      | false => rfl
      | true =>
        have h10 : (1 : Int) = 0 := (bitAt_eq_one_of_true hb).symm.trans hA0
        exact False.elim (Nat.noConfusion (Int.ofNat.inj h10))
    rw [hu0, hbit] at hc
    exact ⟨nat_lt_of_blt (bool_and_left hc), Nat.eq_of_beq_eq_true (bool_and_right hc)⟩
  have hsub : ∀ z : Nat → Int,
      IsIndepIndicator 10 (fun a b => clebschAdj (clebschEmb0 a) (clebschEmb0 b)) z → cardNat 10 z ≤ 4 := by
    intro z hz
    have hz' : IsIndepIndicator 10 (adjOfMask clebschSub0Mask) z := by
      refine ⟨hz.1, fun a ha b hb hne => hz.2 a ha b hb (by
        change clebschAdj (clebschEmb0 a) (clebschEmb0 b) ≠ 0
        rw [clebsch_sub0_eq a ha b hb]; exact hne)⟩
    exact n_le_of_mul_le_lt
      (hoffman_srg_universal (r := 1) (s := 2) clebsch_sub0_isSRG (Nat.succ_pos 9) (Nat.succ_pos 2) rfl rfl rfl hz')
      (nat_lt_of_blt (rfl : Nat.blt 20 25 = true))
  exact vertex_transitive_sub_srg_lifting (Nat.succ_pos 15) h1 h2 hw clebschEmb0 clebschInv0 hlt hinj hinv hsub hind

theorem clebsch_witness :
    IsIndepIndicator 16 clebschAdj (fun i => bitAt clebschWitMask i) ∧
    cardNat 16 (fun i => bitAt clebschWitMask i) = 5 :=
  indepWitness_of_check (rfl : checkIndepWitness 16 5 clebschMask clebschWitMask = true)

/-! ### 3. Clebsch Complement `srg(16, 10, 6, 6)` (`alpha = 2`) -/

def clebschCompMask (i : Nat) : Nat :=
  if i < 16 then
    (if i < 8 then
    (if i < 4 then
      (if i < 2 then (if i < 1 then 6014 else 11197) else (if i < 3 then 19931 else 36583))
    else
      (if i < 6 then (if i < 5 then 29159 else 45787) else (if i < 7 then 54461 else 59518)))
  else
    (if i < 12 then
      (if i < 10 then (if i < 9 then 32279 else 48427) else (if i < 11 then 56141 else 59278))
    else
      (if i < 14 then (if i < 13 then 59249 else 56242) else (if i < 15 then 48596 else 32488))))
  else 0

def clebschCompAdj : Nat → Nat → Int := adjOfMask clebschCompMask
def clebschCompWitMask : Nat := 129

theorem clebschComp_isSRG : IsSRG 16 10 6 6 clebschCompAdj :=
  isSRG_of_checkSRGMask (rfl : checkSRGMask 16 10 6 6 clebschCompMask = true)

theorem clebschComp_hoffman_upper {x : Nat → Int} (hind : IsIndepIndicator 16 clebschCompAdj x) :
    cardNat 16 x ≤ 2 :=
  n_le_of_mul_le_lt
    (hoffman_srg_universal (r := 2) (s := 2) clebschComp_isSRG (Nat.succ_pos 15) (Nat.succ_pos 3) rfl rfl rfl hind)
    (nat_lt_of_blt (rfl : Nat.blt 32 36 = true))

theorem clebschComp_witness :
    IsIndepIndicator 16 clebschCompAdj (fun i => bitAt clebschCompWitMask i) ∧
    cardNat 16 (fun i => bitAt clebschCompWitMask i) = 2 :=
  indepWitness_of_check (rfl : checkIndepWitness 16 2 clebschCompMask clebschCompWitMask = true)

/-! ### 4. Schlafli Graph `srg(27, 16, 10, 8)` (`alpha = 3`) -/

def schlafliMask (i : Nat) : Nat :=
  if i < 27 then
    (if i < 13 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then 134086782 else (if i < 2 then 132243645 else 119394619))
      else
        (if i < 4 then 81506871 else (if i < 5 then 45577263 else 24049695)))
    else
      (if i < 9 then
        (if i < 7 then 134090625 else (if i < 8 then 132247362 else 119398084))
      else
        (if i < 11 then (if i < 10 then 81509832 else 45579216) else (if i < 12 then 24049632 else 2092860))))
  else
    (if i < 20 then
      (if i < 16 then
        (if i < 14 then 14933690 else (if i < 15 then 52805046 else 88701870))
      else
        (if i < 18 then (if i < 17 then 110163870 else 16531065) else (if i < 19 then 54156661 else 89561965)))
    else
      (if i < 23 then
        (if i < 21 then 110040925 else (if i < 22 then 63335667 else 95070955))
      else
        (if i < 25 then (if i < 24 then 108209883 else 107792871) else (if i < 26 then 95765975 else 64586703)))))
  else 0

def schlafliAdj : Nat → Nat → Int := adjOfMask schlafliMask
def schlafliWitMask : Nat := 4225

theorem schlafli_isSRG : IsSRG 27 16 10 8 schlafliAdj :=
  isSRG_of_checkSRGMask (rfl : checkSRGMask 27 16 10 8 schlafliMask = true)

theorem schlafli_hoffman_upper {x : Nat → Int} (hind : IsIndepIndicator 27 schlafliAdj x) :
    cardNat 27 x ≤ 3 :=
  n_le_of_mul_le_lt
    (hoffman_srg_universal (r := 4) (s := 2) schlafli_isSRG (Nat.succ_pos 26) (Nat.succ_pos 5) rfl rfl rfl hind)
    (nat_lt_of_blt (rfl : Nat.blt 54 72 = true))

theorem schlafli_witness :
    IsIndepIndicator 27 schlafliAdj (fun i => bitAt schlafliWitMask i) ∧
    cardNat 27 (fun i => bitAt schlafliWitMask i) = 3 :=
  indepWitness_of_check (rfl : checkIndepWitness 27 3 schlafliMask schlafliWitMask = true)

theorem schlafli_tightness_regularity {x : Nat → Int} (hind : IsIndepIndicator 27 schlafliAdj x)
    (hcard : cardNat 27 x = 3) {i : Nat} (hi : i < 27) (hout : x i = 0) :
    sumN 27 (fun j => schlafliAdj i j * x j) = 2 :=
  hoffman_srg_tightness_outside (r := 4) (s := 2) schlafli_isSRG
    (Nat.succ_pos 26) (Nat.succ_pos 5) rfl rfl rfl hind (congrArg (18 * ·) hcard) hi hout

/-! ### 5. Schlafli Complement `srg(27, 10, 1, 5)` (`Hoffman ≤ 9`, exact `alpha = 6` via 3-level tower!) -/

def schlafliCompMask (i : Nat) : Nat :=
  if i < 27 then
    (if i < 13 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then 130944 else (if i < 2 then 1974080 else 14823104))
      else
        (if i < 4 then 52710848 else (if i < 5 then 88640448 else 110168000)))
    else
      (if i < 9 then
        (if i < 7 then 127038 else (if i < 8 then 1970237 else 14819387))
      else
        (if i < 11 then (if i < 10 then 52707383 else 88637487) else (if i < 12 then 110166047 else 132120771))))
  else
    (if i < 20 then
      (if i < 16 then
        (if i < 14 then 119275845 else (if i < 15 then 81396297 else 45483089))
      else
        (if i < 18 then (if i < 17 then 23988321 else 117555590) else (if i < 19 then 79798922 else 44131474)))
    else
      (if i < 23 then
        (if i < 21 then 23128226 else (if i < 22 then 68784908 else 34952468))
      else
        (if i < 25 then (if i < 24 then 17619236 else 9647640) else (if i < 26 then 4897320 else 2522160)))))
  else 0

def schlafliCompAdj : Nat → Nat → Int := adjOfMask schlafliCompMask
def schlafliCompWitMask : Nat := 63

theorem schlafliComp_isSRG : IsSRG 27 10 1 5 schlafliCompAdj :=
  isSRG_of_checkSRGMask (rfl : checkSRGMask 27 10 1 5 schlafliCompMask = true)

theorem schlafliComp_hoffman_upper {x : Nat → Int} (hind : IsIndepIndicator 27 schlafliCompAdj x) :
    cardNat 27 x ≤ 9 :=
  n_le_of_mul_le_lt
    (hoffman_srg_universal (r := 1) (s := 5) schlafliComp_isSRG (Nat.succ_pos 26) (Nat.succ_pos 5) rfl rfl rfl hind)
    (nat_lt_of_blt (rfl : Nat.blt 135 150 = true))

def schlafliCompG1 (i : Nat) : Nat :=
  if i < 27 then
    (if i < 13 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then 17 else (if i < 2 then 13 else 12))
      else
        (if i < 4 then 3 else (if i < 5 then 4 else 5)))
    else
      (if i < 9 then
        (if i < 7 then 6 else (if i < 8 then 7 else 8))
      else
        (if i < 11 then (if i < 10 then 26 else 25) else (if i < 12 then 24 else 2))))
  else
    (if i < 20 then
      (if i < 16 then
        (if i < 14 then 1 else (if i < 15 then 14 else 15))
      else
        (if i < 18 then (if i < 17 then 16 else 0) else (if i < 19 then 18 else 19)))
    else
      (if i < 23 then
        (if i < 21 then 20 else (if i < 22 then 21 else 22))
      else
        (if i < 25 then (if i < 24 then 23 else 11) else (if i < 26 then 10 else 9)))))
  else 0

def schlafliCompG1Inv (i : Nat) : Nat :=
  if i < 27 then
    (if i < 13 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then 17 else (if i < 2 then 13 else 12))
      else
        (if i < 4 then 3 else (if i < 5 then 4 else 5)))
    else
      (if i < 9 then
        (if i < 7 then 6 else (if i < 8 then 7 else 8))
      else
        (if i < 11 then (if i < 10 then 26 else 25) else (if i < 12 then 24 else 2))))
  else
    (if i < 20 then
      (if i < 16 then
        (if i < 14 then 1 else (if i < 15 then 14 else 15))
      else
        (if i < 18 then (if i < 17 then 16 else 0) else (if i < 19 then 18 else 19)))
    else
      (if i < 23 then
        (if i < 21 then 20 else (if i < 22 then 21 else 22))
      else
        (if i < 25 then (if i < 24 then 23 else 11) else (if i < 26 then 10 else 9)))))
  else 0

def schlafliCompG2 (i : Nat) : Nat :=
  if i < 27 then
    (if i < 13 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then 7 else (if i < 2 then 8 else 9))
      else
        (if i < 4 then 10 else (if i < 5 then 6 else 11)))
    else
      (if i < 9 then
        (if i < 7 then 1 else (if i < 8 then 2 else 3))
      else
        (if i < 11 then (if i < 10 then 4 else 0) else (if i < 12 then 5 else 17))))
  else
    (if i < 20 then
      (if i < 16 then
        (if i < 14 then 18 else (if i < 15 then 19 else 12))
      else
        (if i < 18 then (if i < 17 then 20 else 21) else (if i < 19 then 22 else 13)))
    else
      (if i < 23 then
        (if i < 21 then 23 else (if i < 22 then 24 else 14))
      else
        (if i < 25 then (if i < 24 then 25 else 15) else (if i < 26 then 26 else 16)))))
  else 0

def schlafliCompG2Inv (i : Nat) : Nat :=
  if i < 27 then
    (if i < 13 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then 10 else (if i < 2 then 6 else 7))
      else
        (if i < 4 then 8 else (if i < 5 then 9 else 11)))
    else
      (if i < 9 then
        (if i < 7 then 4 else (if i < 8 then 0 else 1))
      else
        (if i < 11 then (if i < 10 then 2 else 3) else (if i < 12 then 5 else 15))))
  else
    (if i < 20 then
      (if i < 16 then
        (if i < 14 then 19 else (if i < 15 then 22 else 24))
      else
        (if i < 18 then (if i < 17 then 26 else 12) else (if i < 19 then 13 else 14)))
    else
      (if i < 23 then
        (if i < 21 then 16 else (if i < 22 then 17 else 18))
      else
        (if i < 25 then (if i < 24 then 20 else 21) else (if i < 26 then 23 else 25)))))
  else 0

def schlafliCompStep (i : Nat) : Nat :=
  if i < 27 then
    (if i < 13 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 2 else 1))
      else
        (if i < 4 then 2 else (if i < 5 then 2 else 2)))
    else
      (if i < 9 then
        (if i < 7 then 2 else (if i < 8 then 2 else 2))
      else
        (if i < 11 then (if i < 10 then 1 else 2) else (if i < 12 then 1 else 2))))
  else
    (if i < 20 then
      (if i < 16 then
        (if i < 14 then 1 else (if i < 15 then 2 else 2))
      else
        (if i < 18 then (if i < 17 then 2 else 1) else (if i < 19 then 2 else 2)))
    else
      (if i < 23 then
        (if i < 21 then 2 else (if i < 22 then 2 else 2))
      else
        (if i < 25 then (if i < 24 then 2 else 2) else (if i < 26 then 1 else 2)))))
  else 0

def schlafliCompEmb0 (i : Nat) : Nat :=
  if i < 16 then
    (if i < 8 then
    (if i < 4 then
      (if i < 2 then (if i < 1 then 1 else 2) else (if i < 3 then 3 else 26))
    else
      (if i < 6 then (if i < 5 then 4 else 25) else (if i < 7 then 23 else 20)))
  else
    (if i < 12 then
      (if i < 10 then (if i < 9 then 5 else 24) else (if i < 11 then 22 else 19))
    else
      (if i < 14 then (if i < 13 then 21 else 18) else (if i < 15 then 17 else 6))))
  else 0

def schlafliCompInv0 (i : Nat) : Nat :=
  if i < 27 then
    (if i < 13 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 0 else 1))
      else
        (if i < 4 then 2 else (if i < 5 then 4 else 8)))
    else
      (if i < 9 then
        (if i < 7 then 15 else (if i < 8 then 0 else 0))
      else
        (if i < 11 then (if i < 10 then 0 else 0) else (if i < 12 then 0 else 0))))
  else
    (if i < 20 then
      (if i < 16 then
        (if i < 14 then 0 else (if i < 15 then 0 else 0))
      else
        (if i < 18 then (if i < 17 then 0 else 14) else (if i < 19 then 13 else 11)))
    else
      (if i < 23 then
        (if i < 21 then 7 else (if i < 22 then 12 else 10))
      else
        (if i < 25 then (if i < 24 then 6 else 9) else (if i < 26 then 5 else 3)))))
  else 0


theorem schlafliComp_sub0_eq_clebsch :
    ∀ a, a < 16 → ∀ b, b < 16 →
      schlafliCompAdj (schlafliCompEmb0 a) (schlafliCompEmb0 b) = clebschAdj a b :=
  fun a ha b hb =>
    bitAt_eq_of_bitAtB_eq (allN2_spec (rfl : allN 16 (fun i => allN 16 (fun j =>
      bitAtB (schlafliCompMask (schlafliCompEmb0 i)) (schlafliCompEmb0 j) == bitAtB (clebschMask i) j)) = true) a ha b hb)

theorem schlafliComp_exact_upper {x : Nat → Int} (hind : IsIndepIndicator 27 schlafliCompAdj x) :
    cardNat 27 x ≤ 6 := by
  have h1 : IsGraphAut 27 schlafliCompAdj schlafliCompG1 schlafliCompG1Inv :=
    isGraphAut_of_check (rfl : checkGraphAut 27 schlafliCompMask schlafliCompG1 schlafliCompG1Inv = true)
  have h2 : IsGraphAut 27 schlafliCompAdj schlafliCompG2 schlafliCompG2Inv :=
    isGraphAut_of_check (rfl : checkGraphAut 27 schlafliCompMask schlafliCompG2 schlafliCompG2Inv = true)
  have hw := walkToZero_of_check (rfl : checkWalkToZero 27 9 schlafliCompG1 schlafliCompG2 schlafliCompStep = true)
  have hlt : ∀ a, a < 16 → schlafliCompEmb0 a < 27 :=
    fun a ha => nat_lt_of_blt (allN_spec (rfl : allN 16 (fun i => Nat.blt (schlafliCompEmb0 i) 27) = true) a ha)
  have hinj : ∀ a, a < 16 → ∀ b, b < 16 → schlafliCompEmb0 a = schlafliCompEmb0 b → a = b := by
    have hchk := allN2_spec (rfl : allN 16 (fun a => allN 16 (fun b =>
      !(Nat.beq (schlafliCompEmb0 a) (schlafliCompEmb0 b)) || Nat.beq a b)) = true)
    intro a ha b hb heq
    have hc := hchk a ha b hb
    rw [heq, n_beq_refl] at hc
    exact Nat.eq_of_beq_eq_true hc
  have hinv : ∀ u, u < 27 → u ≠ 0 → schlafliCompAdj 0 u = 0 →
      schlafliCompInv0 u < 16 ∧ schlafliCompEmb0 (schlafliCompInv0 u) = u := by
    have hchk := allN_spec (rfl : allN 27 (fun u =>
      Nat.beq u 0 || bitAtB (schlafliCompMask 0) u ||
      (Nat.blt (schlafliCompInv0 u) 16 && Nat.beq (schlafliCompEmb0 (schlafliCompInv0 u)) u)) = true)
    intro u hu hne hA0
    have hc := hchk u hu
    have hu0 : Nat.beq u 0 = false := by
      cases hb : Nat.beq u 0 with
      | false => rfl
      | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    have hbit : bitAtB (schlafliCompMask 0) u = false := by
      cases hb : bitAtB (schlafliCompMask 0) u with
      | false => rfl
      | true =>
        have h10 : (1 : Int) = 0 := (bitAt_eq_one_of_true hb).symm.trans hA0
        exact False.elim (Nat.noConfusion (Int.ofNat.inj h10))
    rw [hu0, hbit] at hc
    exact ⟨nat_lt_of_blt (bool_and_left hc), Nat.eq_of_beq_eq_true (bool_and_right hc)⟩
  have hsub : ∀ z : Nat → Int,
      IsIndepIndicator 16 (fun a b => schlafliCompAdj (schlafliCompEmb0 a) (schlafliCompEmb0 b)) z → cardNat 16 z ≤ 5 := by
    intro z hz
    have hz' : IsIndepIndicator 16 clebschAdj z := by
      refine ⟨hz.1, fun a ha b hb hne => hz.2 a ha b hb (by
        change schlafliCompAdj (schlafliCompEmb0 a) (schlafliCompEmb0 b) ≠ 0
        rw [schlafliComp_sub0_eq_clebsch a ha b hb]; exact hne)⟩
    exact clebsch_exact_upper hz'
  exact vertex_transitive_sub_srg_lifting (Nat.succ_pos 26) h1 h2 hw schlafliCompEmb0 schlafliCompInv0 hlt hinj hinv hsub hind

theorem schlafliComp_witness :
    IsIndepIndicator 27 schlafliCompAdj (fun i => bitAt schlafliCompWitMask i) ∧
    cardNat 27 (fun i => bitAt schlafliCompWitMask i) = 6 :=
  indepWitness_of_check (rfl : checkIndepWitness 27 6 schlafliCompMask schlafliCompWitMask = true)

end HoffmanDelsarte
