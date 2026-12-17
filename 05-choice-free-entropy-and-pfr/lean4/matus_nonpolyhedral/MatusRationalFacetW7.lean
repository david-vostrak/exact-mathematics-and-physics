-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import MatusIntegerFacetW7
import MatusTangentCurveW7

namespace MatusRationalFacetW7

open MatusTangentBandW7 MatusTangentGlueW7 MatusTangentSymW7 MatusIntegerFacetW7

structure Row where
  ap : Nat → Nat
  an : Nat → Nat

def Row.sp (r : Row) : Nat := sumOver ms r.ap
def Row.sn (r : Row) : Nat := sumOver ms r.an
def Row.wp (r : Row) : Nat := sumOver ms (fun S => qInd S * r.ap S)
def Row.wn (r : Row) : Nat := sumOver ms (fun S => qInd S * r.an S)
def Row.lp (r : Row) : Nat := sumOver ms (fun S => lInd S * r.ap S)
def Row.ln (r : Row) : Nat := sumOver ms (fun S => lInd S * r.an S)

def Row.au (r : Row) : Int := 3 * ((r.sp : Int) - r.sn)
def Row.aw (r : Row) : Int := -2 * ((r.wp : Int) - r.wn)
def Row.aL (r : Row) : Int := (r.lp : Int) - r.ln

def h0Pos (au aw : Int) : Nat := 3 ^ au.toNat * 2 ^ aw.toNat
def h0Neg (au aw : Int) : Nat := 3 ^ (-au).toNat * 2 ^ (-aw).toNat

def h0Nonneg (au aw : Int) : Prop := h0Neg au aw ≤ h0Pos au aw

def rayNonneg (au aw aL : Int) (q : Nat) : Prop :=
  h0Neg au aw ^ q * 2 ^ (3 * (-aL).toNat) ≤ h0Pos au aw ^ q * 2 ^ (3 * aL.toNat)

def validAt (r : Row) (m : Nat) : Prop :=
  (3 * m + 1) ^ ((3 * m + 1) * r.sn) * prodOver ms (fun S => prodS S [m, m, m, 1] ^ r.ap S) ≤
    (3 * m + 1) ^ ((3 * m + 1) * r.sp) * prodOver ms (fun S => prodS S [m, m, m, 1] ^ r.an S)

theorem two_pow_mod_three (d : Nat) : 2 ^ d % 3 = 1 ∨ 2 ^ d % 3 = 2 := by
  induction d with
  | zero => left; rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

theorem three_not_dvd_two_pow (d : Nat) : ¬ (3 ∣ 2 ^ d) := by
  intro h
  have := Nat.mod_eq_zero_of_dvd h
  rcases two_pow_mod_three d with h1 | h1 <;> omega

theorem dvd_three_pow (a b : Nat) (ha : 0 < a) : 3 ∣ 3 ^ a * 2 ^ b := by
  apply Nat.dvd_mul_right_of_dvd
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [Nat.pow_succ]
  exact Nat.dvd_mul_left 3 _

theorem pow_two_lt (b d : Nat) (h : b < d) : 2 ^ b < 2 ^ d := by
  have h1 : 2 ^ (b + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) h
  have h2 : 0 < 2 ^ b := ppos 2 b (by decide)
  rw [Nat.pow_succ] at h1
  omega

theorem pow_two_inj (b d : Nat) (h : 2 ^ b = 2 ^ d) : b = d := by
  rcases Nat.lt_or_ge b d with hl | hg
  · have := pow_two_lt b d hl
    omega
  · rcases Nat.lt_or_ge d b with hl' | hg'
    · have := pow_two_lt d b hl'
      omega
    · omega

theorem h0_eq_zero (au aw : Int) (h : h0Neg au aw = h0Pos au aw) : au = 0 ∧ aw = 0 := by
  unfold h0Neg h0Pos at h
  have hau : au = 0 := by
    rcases Int.lt_or_le au 0 with hl | hge
    · exfalso
      have e1 : au.toNat = 0 := by omega
      have hpos : 0 < (-au).toNat := by omega
      rw [e1, Nat.pow_zero, Nat.one_mul] at h
      have := dvd_three_pow _ (-aw).toNat hpos
      rw [h] at this
      exact three_not_dvd_two_pow _ this
    · rcases Int.lt_or_le 0 au with hg | hle
      · exfalso
        have e1 : (-au).toNat = 0 := by omega
        have hpos : 0 < au.toNat := by omega
        rw [e1, Nat.pow_zero, Nat.one_mul] at h
        have := dvd_three_pow _ aw.toNat hpos
        rw [← h] at this
        exact three_not_dvd_two_pow _ this
      · omega
  refine ⟨hau, ?_⟩
  subst hau
  simp only [Int.neg_zero, Int.toNat_zero, Nat.pow_zero, Nat.one_mul] at h
  have := pow_two_inj _ _ h
  omega

theorem bernoulli (X Y : Nat) (h : Y < X) (q : Nat) : Y ^ q * (Y + q) ≤ X ^ q * Y := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hYX : Y ≤ X := Nat.le_of_lt h
    have h1 : Y ^ (k + 1) * (Y + (k + 1)) = Y * (Y ^ k * (Y + k)) + Y ^ k * Y := by
      rw [Nat.pow_succ]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      omega
    have h2 : Y * (Y ^ k * (Y + k)) ≤ Y * (X ^ k * Y) := Nat.mul_le_mul_left _ ih
    have h3 : Y ^ k * Y ≤ X ^ k * Y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hYX k)
    have h4 : X ^ k * Y * Y + X ^ k * Y ≤ X ^ k * Y * X := by
      rw [← Nat.mul_add_one]
      exact Nat.mul_le_mul_left _ h
    calc Y ^ (k + 1) * (Y + (k + 1)) = Y * (Y ^ k * (Y + k)) + Y ^ k * Y := h1
      _ ≤ Y * (X ^ k * Y) + X ^ k * Y := Nat.add_le_add h2 h3
      _ = X ^ k * Y * Y + X ^ k * Y := by rw [Nat.mul_comm Y (X ^ k * Y)]
      _ ≤ X ^ k * Y * X := h4
      _ = X ^ (k + 1) * Y := by rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem growth (X Y k q : Nat) (h : Y < X) (hY : 0 < Y) (hq : Y * 2 ^ k ≤ q) : 2 ^ k * Y ^ q ≤ X ^ q := by
  have b := bernoulli X Y h q
  have c : Y ^ q * (Y * 2 ^ k) ≤ X ^ q * Y := by
    calc Y ^ q * (Y * 2 ^ k) ≤ Y ^ q * (Y + q) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ X ^ q * Y := b
  have d : (2 ^ k * Y ^ q) * Y ≤ X ^ q * Y := by
    calc (2 ^ k * Y ^ q) * Y = Y ^ q * (Y * 2 ^ k) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ X ^ q * Y := c
  exact Nat.le_of_mul_le_mul_right d hY

theorem row_ok (r : Row) (h0 : h0Nonneg r.au r.aw) (hv : ∀ m, 1 ≤ m → validAt r m) (q : Nat)
    (hq : h0Neg r.au r.aw * 2 ^ (3 * (-r.aL).toNat) ≤ q) : rayNonneg r.au r.aw r.aL q := by
  unfold rayNonneg
  rcases Nat.lt_or_ge (h0Neg r.au r.aw) (h0Pos r.au r.aw) with hlt | hge
  · have hY : 0 < h0Neg r.au r.aw := by
      unfold h0Neg
      exact Nat.mul_pos (ppos _ _ (by decide)) (ppos _ _ (by decide))
    have g := growth _ _ (3 * (-r.aL).toNat) q hlt hY hq
    calc h0Neg r.au r.aw ^ q * 2 ^ (3 * (-r.aL).toNat) = 2 ^ (3 * (-r.aL).toNat) * h0Neg r.au r.aw ^ q :=
          Nat.mul_comm _ _
      _ ≤ h0Pos r.au r.aw ^ q := g
      _ = h0Pos r.au r.aw ^ q * 1 := (Nat.mul_one _).symm
      _ ≤ h0Pos r.au r.aw ^ q * 2 ^ (3 * r.aL.toNat) := Nat.mul_le_mul_left _ (ppos _ _ (by decide))
  · have heq : h0Neg r.au r.aw = h0Pos r.au r.aw := Nat.le_antisymm h0 hge
    obtain ⟨hu, hw⟩ := h0_eq_zero _ _ heq
    have hs : r.sp = r.sn := by unfold Row.au at hu; omega
    have hww : r.wp = r.wn := by unfold Row.aw at hw; omega
    have hL : r.ln ≤ r.lp := by
      apply Nat.le_of_not_lt
      intro hlt
      obtain ⟨m, hm, hviol⟩ := row_violated r.ap r.an hs hww (by unfold Row.lp Row.ln at hlt; omega)
      have hvm := hv m hm
      unfold validAt at hvm
      rw [hs] at hvm
      have hpos : 0 < (3 * m + 1) ^ ((3 * m + 1) * r.sn) := ppos _ _ (by omega)
      have := Nat.le_of_mul_le_mul_left hvm hpos
      omega
    have e : (-r.aL).toNat = 0 := by unfold Row.aL; omega
    rw [e, heq]
    exact Nat.mul_le_mul_left _ (ppos _ _ (by decide))

def threshold (r : Row) : Nat := h0Neg r.au r.aw * 2 ^ (3 * (-r.aL).toNat)

def qOf : List Row → Nat
  | [] => 1
  | r :: rest => threshold r + qOf rest

theorem qOf_ge (rows : List Row) (r : Row) (h : r ∈ rows) : threshold r ≤ qOf rows := by
  induction rows with
  | nil => cases h
  | cons x rest ih =>
    show threshold r ≤ threshold x + qOf rest
    rcases List.mem_cons.mp h with he | hm
    · subst he; omega
    · have := ih hm; omega

theorem qOf_pos (rows : List Row) : 1 ≤ qOf rows := by
  induction rows with
  | nil => exact Nat.le_refl 1
  | cons x rest ih => show 1 ≤ threshold x + qOf rest; omega

theorem e_member_data (s : Nat) :
    MatusTangentCurveW7.famV s MatusTangentCurveW7.uv = 0 ∧
    MatusTangentCurveW7.famV s MatusTangentCurveW7.wv = -2 ∧
    MatusTangentCurveW7.famV s MatusTangentCurveW7.lv = (s : Int) + 1 := by
  have h1 := MatusTangentCurveW7.famV_on_span s 1 0 0
  have h2 := MatusTangentCurveW7.famV_on_span s 0 1 0
  have h3 := MatusTangentCurveW7.famV_on_span s 0 0 1
  have f1 : (fun i => (1 : Int) * MatusTangentCurveW7.uv i + 0 * MatusTangentCurveW7.wv i + 0 * MatusTangentCurveW7.lv i) =
      MatusTangentCurveW7.uv := by funext i; simp
  have f2 : (fun i => (0 : Int) * MatusTangentCurveW7.uv i + 1 * MatusTangentCurveW7.wv i + 0 * MatusTangentCurveW7.lv i) =
      MatusTangentCurveW7.wv := by funext i; simp
  have f3 : (fun i => (0 : Int) * MatusTangentCurveW7.uv i + 0 * MatusTangentCurveW7.wv i + 1 * MatusTangentCurveW7.lv i) =
      MatusTangentCurveW7.lv := by funext i; simp
  rw [f1] at h1
  rw [f2] at h2
  rw [f3] at h3
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem e_member_fails (q : Nat) : ¬ rayNonneg 0 2 (-((q : Int) + 1)) q := by
  unfold rayNonneg h0Neg h0Pos
  intro h
  have e1 : (-(-((q : Int) + 1))).toNat = q + 1 := by omega
  have e2 : (-((q : Int) + 1)).toNat = 0 := by omega
  have e3 : (-(0 : Int)).toNat = 0 := by decide
  have e4 : (0 : Int).toNat = 0 := by decide
  have e5 : (-(2 : Int)).toNat = 0 := by decide
  have e6 : (2 : Int).toNat = 2 := by decide
  rw [e1, e2, e3, e4, e5, e6] at h
  simp only [Nat.pow_zero, Nat.one_mul, Nat.one_pow, Nat.mul_zero, Nat.mul_one] at h
  rw [← Nat.pow_mul] at h
  have := pow_two_lt (2 * q) (3 * (q + 1)) (by omega)
  omega

theorem no_finite_rational_description (rows : List Row)
    (hV0 : ∀ r, r ∈ rows → h0Nonneg r.au r.aw)
    (hV1 : ∀ r, r ∈ rows → ∀ m, 1 ≤ m → validAt r m) :
    ∃ q, 1 ≤ q ∧ (∀ r, r ∈ rows → rayNonneg r.au r.aw r.aL q) ∧ ¬ rayNonneg 0 2 (-((q : Int) + 1)) q :=
  ⟨qOf rows, qOf_pos rows, fun r h => row_ok r (hV0 r h) (hV1 r h) _ (qOf_ge rows r h), e_member_fails _⟩

theorem forms_match :
    ms.all (fun S => MatusTangentCurveW7.uv S == 3 && MatusTangentCurveW7.wv S == -2 * (qInd S : Int) &&
      MatusTangentCurveW7.lv S == (lInd S : Int)) = true := by decide

theorem forms_zero_mask : MatusTangentCurveW7.uv 0 = 0 ∧ MatusTangentCurveW7.wv 0 = 0 ∧ MatusTangentCurveW7.lv 0 = 0 := by
  decide

def ingRow : Row := ⟨ingAp, ingAn⟩

theorem ingleton_row_data : ingRow.au = 0 ∧ ingRow.aw = 0 ∧ ingRow.aL = -1 := by decide

theorem ingleton_not_valid_everywhere : ¬ (∀ m, 1 ≤ m → validAt ingRow m) := by
  intro hv
  obtain ⟨m, hm, hviol⟩ := ingleton_violated_on_some_law
  have h := hv m hm
  unfold validAt at h
  have hs : ingRow.sp = ingRow.sn := ingleton_hyps.1
  rw [hs] at h
  have hpos : 0 < (3 * m + 1) ^ ((3 * m + 1) * ingRow.sn) := ppos _ _ (by omega)
  have := Nat.le_of_mul_le_mul_left h hpos
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hviol this)

end MatusRationalFacetW7
