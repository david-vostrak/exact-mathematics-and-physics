-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import MatusBishopNPW7
import MatusBishopRealW7
import MatusW11SlackBridgeW7

namespace MatusBishopGlueW7

open EntropyW10 LimitOrderW11 DecisionW11 TangentLawW11
open MatusTangentBandW7 MatusTangentGlueW7 MatusTangentSymW7 MatusIntegerFacetW7 MatusRobustFacetW7
open MatusBishopFacetW7 MatusRationalFacetW7 MatusW11BridgeW7 MatusBishopNPW7
open MatusBishopRealW7 MatusW11SlackBridgeW7

def activePart : List (ActiveRow ⊕ InactiveRow) → List ActiveRow
  | [] => []
  | Sum.inl x :: rest => x :: activePart rest
  | Sum.inr _ :: rest => activePart rest

def inactivePart : List (ActiveRow ⊕ InactiveRow) → List InactiveRow
  | [] => []
  | Sum.inl _ :: rest => inactivePart rest
  | Sum.inr x :: rest => x :: inactivePart rest

theorem mem_activePart {rows : List (ActiveRow ⊕ InactiveRow)} {x : ActiveRow}
    (h : Sum.inl x ∈ rows) : x ∈ activePart rows := by
  induction rows with
  | nil => cases h
  | cons y rest ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst he
      exact List.mem_cons_self ..
    · cases y with
      | inl z => exact List.mem_cons_of_mem z (ih hm)
      | inr _ => exact ih hm

theorem mem_inactivePart {rows : List (ActiveRow ⊕ InactiveRow)} {x : InactiveRow}
    (h : Sum.inr x ∈ rows) : x ∈ inactivePart rows := by
  induction rows with
  | nil => cases h
  | cons y rest ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst he
      exact List.mem_cons_self ..
    · cases y with
      | inl _ => exact ih hm
      | inr z => exact List.mem_cons_of_mem z (ih hm)

def rowOfSum : ActiveRow ⊕ InactiveRow → BRow
  | Sum.inl x => x.a
  | Sum.inr x => x.a

def slackOfSum : ActiveRow ⊕ InactiveRow → Nat
  | Sum.inl x => x.C + 8
  | Sum.inr _ => 47

theorem no_finite_bishop_description_sum (rows : List (ActiveRow ⊕ InactiveRow)) :
    ∃ q, 1 ≤ q ∧
      (∀ x, Sum.inl x ∈ rows → ∀ M, rayBand x.a q (x.C + 8) M) ∧
      (∀ x, Sum.inr x ∈ rows → ∀ M, rayBand x.a q 47 M) ∧
      ¬ rayNonneg 0 2 (-((q : Int) + 1)) q := by
  obtain ⟨q, hq, ha, hi, hfail⟩ := no_finite_bishop_description (activePart rows) (inactivePart rows)
  exact ⟨q, hq, fun x hx => ha x (mem_activePart hx), fun x hx => hi x (mem_inactivePart hx), hfail⟩

theorem no_finite_bishop_description_sum_unified (rows : List (ActiveRow ⊕ InactiveRow)) :
    ∃ q, 1 ≤ q ∧
      (∀ f, f ∈ rows → ∀ M, rayBand (rowOfSum f) q (slackOfSum f) M) ∧
      ¬ rayNonneg 0 2 (-((q : Int) + 1)) q := by
  obtain ⟨q, hq, ha, hi, hfail⟩ := no_finite_bishop_description_sum rows
  refine ⟨q, hq, fun f hf M => ?_, hfail⟩
  cases f with
  | inl x => exact ha x hf M
  | inr x => exact hi x hf M

structure W11ActiveFacet where
  vec : Nat → BishopReal
  C : Nat
  orth : ∀ M : Nat,
    LimLe (fun K => signedEnt (fun S => (vec S).approx M) K p0Law)
          (fun K => (K : Int) * ((32 * p0Law.pts.length : Nat) : Int))
          p0Law.pts.length
  nonneg : ∀ m : Nat, 1 ≤ m → ∀ M : Nat,
    LimLe (fun K => -(signedEnt (fun S => (vec S).approx M) K (tangentLaw m)))
          (fun K => (K : Int) * ((32 * (tangentLaw m).pts.length : Nat) : Int))
          (tangentLaw m).pts.length
  lower : ∀ M : Nat,
    LimLe (fun K => -(signedEnt (fun S => (vec S).approx M) K p0Law))
          (fun K => (K : Int) * ((C * p0Law.pts.length : Nat) : Int))
          p0Law.pts.length

structure W11InactiveFacet where
  vec : Nat → BishopReal
  p : Nat
  r : Nat
  hp : 1 ≤ p
  hr : 1 ≤ r
  wit : ∀ M : Nat,
    LimLe (fun K => (K : Int) * ((M * p : Nat) : Int) -
            (r : Int) * signedEnt (fun S => (vec S).approx M) K p0Law)
          (fun K => (K : Int) * ((96 * r : Nat) : Int))
          p0Law.pts.length

def W11ActiveFacet.ofObsList (vec : Nat → BishopReal) (C : Nat)
    (orth : ∀ M : Nat,
      LimLe (fun K => signedEnt (fun S => (vec S).approx M) K p0Law)
            (fun K => (K : Int) * ((32 * p0Law.pts.length : Nat) : Int))
            p0Law.pts.length)
    (nonnegObs : ∀ m : Nat, 1 ≤ m → ∀ M : Nat,
      LimLe (fun K => sumEnt (obsList ((toBRow vec).row.seq.an M) ms) K (tangentLaw m))
            (fun K => sumEnt (obsList ((toBRow vec).row.seq.ap M) ms) K (tangentLaw m) +
              (K : Int) * ((32 * (tangentLaw m).pts.length : Nat) : Int))
            (tangentLaw m).pts.length)
    (lower : ∀ M : Nat,
      LimLe (fun K => -(signedEnt (fun S => (vec S).approx M) K p0Law))
            (fun K => (K : Int) * ((C * p0Law.pts.length : Nat) : Int))
            p0Law.pts.length) : W11ActiveFacet where
  vec := vec
  C := C
  orth := orth
  nonneg := fun m hm =>
    (w11_signed_iff_nonnegOn (toBRow vec).row m).mpr
      ((w11_valid_iff_nonnegOn (toBRow vec).row m).mp (nonnegObs m hm))
  lower := lower

def W11ActiveFacet.toActiveRow (f : W11ActiveFacet) : ActiveRow where
  a := toBRow f.vec
  C := f.C
  orth := (w11_signed_iff_orthH0 (toBRow f.vec).row).mp f.orth
  nonneg := fun m hm => (w11_signed_iff_nonnegOn (toBRow f.vec).row m).mp (f.nonneg m hm)
  lower := fun M => (w11_signed_iff_h0Lower (toBRow f.vec) f.C M).mp (f.lower M)

def W11InactiveFacet.toInactiveRow (f : W11InactiveFacet) : InactiveRow where
  a := toBRow f.vec
  p := f.p
  r := f.r
  hp := f.hp
  hr := f.hr
  wit := fun M => (w11_signed_iff_posWit (toBRow f.vec) f.p f.r M).mp (f.wit M)

def toBishopSumRow : W11ActiveFacet ⊕ W11InactiveFacet → ActiveRow ⊕ InactiveRow
  | Sum.inl x => Sum.inl x.toActiveRow
  | Sum.inr x => Sum.inr x.toInactiveRow

def w11FacetVec : W11ActiveFacet ⊕ W11InactiveFacet → (Nat → BishopReal)
  | Sum.inl x => x.vec
  | Sum.inr x => x.vec

def w11FacetSlack : W11ActiveFacet ⊕ W11InactiveFacet → Nat
  | Sum.inl x => x.C + 8
  | Sum.inr _ => 47

theorem mem_map_toBishopSumRow {facets : List (W11ActiveFacet ⊕ W11InactiveFacet)}
    {f : W11ActiveFacet ⊕ W11InactiveFacet} (hf : f ∈ facets) :
    toBishopSumRow f ∈ facets.map toBishopSumRow :=
  List.mem_map_of_mem hf

theorem rowOfSum_toBishopSumRow (f : W11ActiveFacet ⊕ W11InactiveFacet) :
    rowOfSum (toBishopSumRow f) = toBRow (w11FacetVec f) := by
  cases f <;> rfl

theorem slackOfSum_toBishopSumRow (f : W11ActiveFacet ⊕ W11InactiveFacet) :
    slackOfSum (toBishopSumRow f) = w11FacetSlack f := by
  cases f <;> rfl

theorem no_finite_w11_bishop_description
    (facets : List (W11ActiveFacet ⊕ W11InactiveFacet)) :
    ∃ q, 1 ≤ q ∧
      (∀ f, f ∈ facets → ∀ M, rayBand (toBRow (w11FacetVec f)) q (w11FacetSlack f) M) ∧
      ¬ rayNonneg (eVal q MatusTangentCurveW7.uv) (eVal q MatusTangentCurveW7.wv)
        (eVal q MatusTangentCurveW7.lv) q := by
  obtain ⟨q, hq, hband, _⟩ := no_finite_bishop_description_sum_unified (facets.map toBishopSumRow)
  refine ⟨q, hq, fun f hf M => ?_, e_member_fails_E_data q⟩
  have hb := hband (toBishopSumRow f) (mem_map_toBishopSumRow hf) M
  rw [rowOfSum_toBishopSumRow, slackOfSum_toBishopSumRow] at hb
  exact hb

theorem no_finite_w11_bishop_description_split
    (facets : List (W11ActiveFacet ⊕ W11InactiveFacet)) :
    ∃ q, 1 ≤ q ∧
      (∀ x, Sum.inl x ∈ facets → ∀ M, rayBand (toBRow x.vec) q (x.C + 8) M) ∧
      (∀ x, Sum.inr x ∈ facets → ∀ M, rayBand (toBRow x.vec) q 47 M) ∧
      eVal q MatusTangentCurveW7.uv = 0 ∧
      eVal q MatusTangentCurveW7.wv = 2 ∧
      eVal q MatusTangentCurveW7.lv = -((q : Int) + 1) ∧
      ¬ rayNonneg (eVal q MatusTangentCurveW7.uv) (eVal q MatusTangentCurveW7.wv)
        (eVal q MatusTangentCurveW7.lv) q := by
  obtain ⟨q, hq, hband, hfail⟩ := no_finite_w11_bishop_description facets
  obtain ⟨he1, he2, he3⟩ := e_member_E_data q
  exact ⟨q, hq,
    fun x hx M => hband (Sum.inl x) hx M,
    fun x hx M => hband (Sum.inr x) hx M,
    he1, he2, he3, hfail⟩

def zeroVec : Nat → BishopReal := fun _ => BishopReal.ofInt 0

theorem zero_sum_zero (M : Nat) :
    (toBRow zeroVec).row.seq.sp M = 0 ∧ (toBRow zeroVec).row.seq.sn M = 0 ∧
    (toBRow zeroVec).row.seq.wp M = 0 ∧ (toBRow zeroVec).row.seq.wn M = 0 ∧
    (toBRow zeroVec).row.seq.ap M = (fun _ => 0) ∧ (toBRow zeroVec).row.seq.an M = (fun _ => 0) := by
  have hz : ∀ S, (toBRow zeroVec).row.z M S = 0 := fun _ => by
    show (M : Int) * 0 = 0
    rw [Int.mul_zero]
  have hap : (toBRow zeroVec).row.seq.ap M = fun _ => 0 := by
    funext S
    show ((toBRow zeroVec).row.z M S).toNat = 0
    rw [hz S]
    rfl
  have han : (toBRow zeroVec).row.seq.an M = fun _ => 0 := by
    funext S
    show (-(toBRow zeroVec).row.z M S).toNat = 0
    rw [hz S]
    rfl
  have hsp : (toBRow zeroVec).row.seq.sp M = 0 := by
    unfold RowSeq.sp
    rw [hap]
    decide
  have hsn : (toBRow zeroVec).row.seq.sn M = 0 := by
    unfold RowSeq.sn
    rw [han]
    decide
  have hwp : (toBRow zeroVec).row.seq.wp M = 0 := by
    unfold RowSeq.wp
    rw [hap]
    decide
  have hwn : (toBRow zeroVec).row.seq.wn M = 0 := by
    unfold RowSeq.wn
    rw [han]
    decide
  exact ⟨hsp, hsn, hwp, hwn, hap, han⟩

def sampleActiveZero : W11ActiveFacet where
  vec := zeroVec
  C := 0
  orth := (w11_signed_iff_orthH0 (toBRow zeroVec).row).mpr (fun M => by
    obtain ⟨hsp, hsn, hwp, hwn, _, _⟩ := zero_sum_zero M
    rw [hsp, hsn, hwp, hwn]
    decide)
  nonneg := fun m hm => (w11_signed_iff_nonnegOn (toBRow zeroVec).row m).mpr (fun M => by
    obtain ⟨_, hsn, _, _, hap, han⟩ := zero_sum_zero M
    obtain ⟨hsp, _, _, _, _, _⟩ := zero_sum_zero M
    rw [hsp, hsn, hap, han]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
    have hp1 : prodOver ms (fun _ => 1) = 1 := by decide
    rw [hp1, Nat.mul_one]
    exact ppos 2 _ (by decide))
  lower := fun M => (w11_signed_iff_h0Lower (toBRow zeroVec) 0 M).mpr (by
    unfold h0Lower
    obtain ⟨hsp, hsn, hwp, hwn, _, _⟩ := zero_sum_zero M
    rw [hsp, hsn, hwp, hwn]
    decide)

def unit7Vec : Nat → BishopReal := fun S => if S = 7 then BishopReal.ofInt 1 else BishopReal.ofInt 0

theorem unit7_data (M : Nat) :
    (toBRow unit7Vec).row.seq.sp M = M ∧ (toBRow unit7Vec).row.seq.sn M = 0 ∧
    (toBRow unit7Vec).row.seq.wp M = 0 ∧ (toBRow unit7Vec).row.seq.wn M = 0 := by
  have hz7 : (toBRow unit7Vec).row.z M 7 = (M : Int) := by
    show (BishopReal.ofInt 1).approx M = (M : Int)
    show (M : Int) * 1 = (M : Int)
    exact Int.mul_one _
  have hz_ne : ∀ S, S ≠ 7 → (toBRow unit7Vec).row.z M S = 0 := by
    intro S hS
    show (if S = 7 then BishopReal.ofInt 1 else BishopReal.ofInt 0).approx M = 0
    simp only [hS, ite_false]
    exact Int.mul_zero _
  have hap : ∀ S, (toBRow unit7Vec).row.seq.ap M S = if S = 7 then M else 0 := by
    intro S
    show ((toBRow unit7Vec).row.z M S).toNat = if S = 7 then M else 0
    by_cases hS : S = 7
    · subst hS; rw [hz7]; simp
    · rw [hz_ne S hS]; simp [hS]
  have han : ∀ S, (toBRow unit7Vec).row.seq.an M S = 0 := by
    intro S
    show (-(toBRow unit7Vec).row.z M S).toNat = 0
    by_cases hS : S = 7
    · subst hS; rw [hz7]; omega
    · rw [hz_ne S hS]; decide
  have hsp : (toBRow unit7Vec).row.seq.sp M = M := by
    unfold RowSeq.sp
    rw [sum_congr ms _ (fun S => if S = 7 then M else 0) (fun S _ => hap S)]
    simp (config := { decide := true }) [sumOver, ms]
  have hsn : (toBRow unit7Vec).row.seq.sn M = 0 := by
    unfold RowSeq.sn
    rw [sum_congr ms _ (fun _ => 0) (fun S _ => han S)]
    decide
  have hwp : (toBRow unit7Vec).row.seq.wp M = 0 := by
    unfold RowSeq.wp
    have hq7 : qInd 7 = 0 := by decide
    have hz : ∀ S, qInd S * (toBRow unit7Vec).row.seq.ap M S = 0 := by
      intro S
      rw [hap S]
      by_cases hS : S = 7
      · subst hS; rw [hq7, Nat.zero_mul]
      · simp [hS]
    rw [sum_congr ms _ (fun _ => 0) (fun S _ => hz S)]
    decide
  have hwn : (toBRow unit7Vec).row.seq.wn M = 0 := by
    unfold RowSeq.wn
    rw [sum_congr ms _ (fun _ => 0) (fun S _ => by rw [han S, Nat.mul_zero])]
    decide
  exact ⟨hsp, hsn, hwp, hwn⟩

theorem pow16_le_pow27 (M : Nat) : 16 ^ M ≤ 27 ^ M :=
  Nat.pow_le_pow_left (by decide) M

def sampleInactiveUnit7 : W11InactiveFacet where
  vec := unit7Vec
  p := 4
  r := 1
  hp := by decide
  hr := by decide
  wit := fun M => (w11_signed_iff_posWit (toBRow unit7Vec) 4 1 M).mpr (by
    unfold posWit
    obtain ⟨hsp, hsn, hwp, hwn⟩ := unit7_data M
    rw [hsp, hsn, hwp, hwn]
    simp only [Nat.mul_zero, Nat.one_mul, Nat.pow_zero]
    have h4 : 2 ^ (M * 4) = 16 ^ M := by
      rw [Nat.mul_comm M 4, Nat.pow_mul]
    rw [h4, Nat.mul_one 96, Nat.mul_one (27 ^ M)]
    calc 16 ^ M ≤ 27 ^ M := pow16_le_pow27 M
      _ ≤ 2 ^ 96 * 27 ^ M := Nat.le_mul_of_pos_left _ (ppos 2 96 (by decide)))

theorem sample_nonvacuous :
    ∃ q, 1 ≤ q ∧
      (∀ f, f ∈ ([Sum.inl sampleActiveZero, Sum.inr sampleInactiveUnit7] :
        List (W11ActiveFacet ⊕ W11InactiveFacet)) →
        ∀ M, rayBand (toBRow (w11FacetVec f)) q (w11FacetSlack f) M) ∧
      ¬ rayNonneg (eVal q MatusTangentCurveW7.uv) (eVal q MatusTangentCurveW7.wv)
        (eVal q MatusTangentCurveW7.lv) q :=
  no_finite_w11_bishop_description [Sum.inl sampleActiveZero, Sum.inr sampleInactiveUnit7]

end MatusBishopGlueW7
