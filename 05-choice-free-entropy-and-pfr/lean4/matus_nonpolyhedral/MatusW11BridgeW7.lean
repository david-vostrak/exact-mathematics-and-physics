-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import TangentLawW11
import MatusTangentSymW7
import MatusRationalFacetW7

universe u

namespace MatusW11BridgeW7

open EntropyW10 LimitOrderW11 DecisionW11 TangentLawW11
open MatusTangentBandW7 MatusTangentGlueW7 MatusTangentSymW7 MatusIntegerFacetW7 MatusRationalFacetW7

def projS (S : Nat) (p : Nat × Nat × Nat × Nat) : List Nat :=
  [if S.testBit 0 then p.2.1 else 0, if S.testBit 1 then p.2.2.1 else 0,
   if S.testBit 2 then p.1 else 0, if S.testBit 3 then p.2.2.2 else 0]

def maskObs (S : Nat) : Obs (Nat × Nat × Nat × Nat) := ⟨List Nat, inferInstance, projS S⟩

theorem countEq_replicate {α β : Type} [DecidableEq β] (m : Nat) (p : α) (f : α → β) (b : β) :
    countEq (List.replicate m p) f b = if f p = b then m else 0 := by
  induction m with
  | zero => rw [List.replicate_zero, countEq_nil]; split <;> rfl
  | succ k ih =>
    rw [List.replicate_succ, countEq_cons, ih]
    split <;> omega

theorem prod_map_replicate {α : Type u} (m : Nat) (p : α) (g : α → Nat) :
    ((List.replicate m p).map g).prod = g p ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.prod_cons, ih, Nat.pow_succ, Nat.mul_comm]

theorem prod_map_append {α : Type u} (xs ys : List α) (g : α → Nat) :
    ((xs ++ ys).map g).prod = (xs.map g).prod * (ys.map g).prod := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.cons_append, List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, Nat.mul_assoc]

def c0 : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
def c1 : Nat × Nat × Nat × Nat := (0, 1, 1, 0)
def c2 : Nat × Nat × Nat × Nat := (1, 0, 0, 1)
def c3 : Nat × Nat × Nat × Nat := (0, 0, 1, 1)

theorem pts_eq (m : Nat) : (tangentLaw m).pts = rep m c0 ++ rep m c1 ++ rep m c2 ++ [c3] := rfl

theorem count_formula (S m : Nat) (v : List Nat) :
    countEq (tangentLaw m).pts (projS S) v =
      (if projS S c0 = v then m else 0) + (if projS S c1 = v then m else 0) +
      (if projS S c2 = v then m else 0) + (if projS S c3 = v then 1 else 0) := by
  rw [pts_eq, countEq_append, countEq_append, countEq_append]
  unfold rep
  rw [countEq_replicate, countEq_replicate, countEq_replicate, countEq_cons, countEq_nil, Nat.add_zero]

theorem cnt_formula (S m : Nat) :
    (maskObs S).cnt (tangentLaw m) =
      countEq (tangentLaw m).pts (projS S) (projS S c0) ^ m *
      countEq (tangentLaw m).pts (projS S) (projS S c1) ^ m *
      countEq (tangentLaw m).pts (projS S) (projS S c2) ^ m *
      countEq (tangentLaw m).pts (projS S) (projS S c3) := by
  show prodNat (tangentLaw m).pts (fun a => countEq (tangentLaw m).pts (projS S) (projS S a)) = _
  unfold prodNat
  generalize hg : (fun a => countEq (tangentLaw m).pts (projS S) (projS S a)) = g
  have e : (tangentLaw m).pts = rep m c0 ++ rep m c1 ++ rep m c2 ++ [c3] := rfl
  rw [e, prod_map_append, prod_map_append, prod_map_append]
  unfold rep
  rw [prod_map_replicate, prod_map_replicate, prod_map_replicate]
  subst hg
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
  rfl

theorem cnt_eq_prodS (S m : Nat) (hS : 1 ≤ S ∧ S ≤ 15) :
    (maskObs S).cnt (tangentLaw m) = prodS S [m, m, m, 1] := by
  rw [cnt_formula, count_formula, count_formula, count_formula, count_formula, prodS_expand]
  have h : S = 1 ∨ S = 2 ∨ S = 3 ∨ S = 4 ∨ S = 5 ∨ S = 6 ∨ S = 7 ∨ S = 8 ∨ S = 9 ∨ S = 10 ∨
      S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [ctotSym]

def obsList (k : Nat → Nat) (l : List Nat) : List (Obs (Nat × Nat × Nat × Nat)) :=
  l.flatMap (fun S => List.replicate (k S) (maskObs S))

theorem obsList_length (k : Nat → Nat) (l : List Nat) : (obsList k l).length = sumOver l k := by
  induction l with
  | nil => rfl
  | cons S rest ih =>
    show (List.replicate (k S) (maskObs S) ++ obsList k rest).length = k S + sumOver rest k
    rw [List.length_append, List.length_replicate, ih]

theorem obsList_prodCnt (k : Nat → Nat) (l : List Nat) (L : Law (Nat × Nat × Nat × Nat)) :
    prodCnt (obsList k l) L = prodOver l (fun S => (maskObs S).cnt L ^ k S) := by
  induction l with
  | nil => rfl
  | cons S rest ih =>
    show ((List.replicate (k S) (maskObs S) ++ obsList k rest).map (fun o => o.cnt L)).prod =
      (maskObs S).cnt L ^ k S * prodOver rest (fun S => (maskObs S).cnt L ^ k S)
    rw [prod_map_append, prod_map_replicate]
    rw [← ih]
    rfl

theorem tangent_length (m : Nat) : (tangentLaw m).pts.length = 3 * m + 1 := by
  show (rep m c0 ++ rep m c1 ++ rep m c2 ++ [c3]).length = 3 * m + 1
  unfold rep
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem w11_valid_iff_validAt (r : Row) (m : Nat) :
    LimLe (fun M => sumEnt (obsList r.an ms) M (tangentLaw m)) (fun M => sumEnt (obsList r.ap ms) M (tangentLaw m))
      (tangentLaw m).pts.length ↔ validAt r m := by
  rw [limLe_sums_iff]
  unfold lhsW rhsW validAt
  rw [obsList_length, obsList_length, obsList_prodCnt, obsList_prodCnt, tangent_length]
  have e1 : prodOver ms (fun S => (maskObs S).cnt (tangentLaw m) ^ r.ap S) =
      prodOver ms (fun S => prodS S [m, m, m, 1] ^ r.ap S) := by
    apply prod_congr
    intro S h
    rw [cnt_eq_prodS S m (ms_range S h)]
  have e2 : prodOver ms (fun S => (maskObs S).cnt (tangentLaw m) ^ r.an S) =
      prodOver ms (fun S => prodS S [m, m, m, 1] ^ r.an S) := by
    apply prod_congr
    intro S h
    rw [cnt_eq_prodS S m (ms_range S h)]
  rw [e1, e2]
  rfl

theorem no_finite_rational_description_W11 (rows : List Row)
    (hV0 : ∀ r, r ∈ rows → h0Nonneg r.au r.aw)
    (hV1 : ∀ r, r ∈ rows → ∀ m, 1 ≤ m →
      LimLe (fun M => sumEnt (obsList r.an ms) M (tangentLaw m)) (fun M => sumEnt (obsList r.ap ms) M (tangentLaw m))
        (tangentLaw m).pts.length) :
    ∃ q, 1 ≤ q ∧ (∀ r, r ∈ rows → rayNonneg r.au r.aw r.aL q) ∧ ¬ rayNonneg 0 2 (-((q : Int) + 1)) q :=
  no_finite_rational_description rows hV0 (fun r h m hm => (w11_valid_iff_validAt r m).mp (hV1 r h m hm))

theorem ingleton_not_W11_valid_everywhere :
    ¬ (∀ m, 1 ≤ m → LimLe (fun M => sumEnt (obsList ingRow.an ms) M (tangentLaw m))
      (fun M => sumEnt (obsList ingRow.ap ms) M (tangentLaw m)) (tangentLaw m).pts.length) :=
  fun h => ingleton_not_valid_everywhere (fun m hm => (w11_valid_iff_validAt ingRow m).mp (h m hm))

def p0Law : Law (Nat × Nat × Nat × Nat) := ⟨[c0, c1, c2], by decide⟩

theorem p0_cnt (S : Nat) (hS : S ∈ ms) : (maskObs S).cnt p0Law = 4 ^ qInd S := by
  simp only [ms, List.mem_cons, List.mem_nil_iff, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem prodOver_pow4 (l : List Nat) (k : Nat → Nat) (hl : ∀ S, S ∈ l → S ∈ ms) :
    prodOver l (fun S => (maskObs S).cnt p0Law ^ k S) = 4 ^ sumOver l (fun S => qInd S * k S) := by
  induction l with
  | nil => rfl
  | cons S rest ih =>
    show (maskObs S).cnt p0Law ^ k S * prodOver rest (fun S => (maskObs S).cnt p0Law ^ k S) =
      4 ^ (qInd S * k S + sumOver rest (fun S => qInd S * k S))
    rw [ih (fun T hT => hl T (List.mem_cons_of_mem _ hT)), p0_cnt S (hl S (List.mem_cons_self ..)),
      ← Nat.pow_mul, ← Nat.pow_add]

theorem p0_w11_iff (r : Row) :
    LimLe (fun M => sumEnt (obsList r.an ms) M p0Law) (fun M => sumEnt (obsList r.ap ms) M p0Law) p0Law.pts.length ↔
      27 ^ r.sn * 4 ^ r.wp ≤ 27 ^ r.sp * 4 ^ r.wn := by
  rw [limLe_sums_iff]
  unfold lhsW rhsW
  rw [obsList_length, obsList_length, obsList_prodCnt, obsList_prodCnt,
    prodOver_pow4 ms r.ap (fun S h => h), prodOver_pow4 ms r.an (fun S h => h)]
  show 3 ^ (3 * r.sn) * 4 ^ r.wp ≤ 3 ^ (3 * r.sp) * 4 ^ r.wn ↔ 27 ^ r.sn * 4 ^ r.wp ≤ 27 ^ r.sp * 4 ^ r.wn
  rw [Nat.pow_mul, Nat.pow_mul]

theorem cancel_left (a b c : Nat) (ha : 0 < a) (h : a * b ≤ a * c) : b ≤ c := Nat.le_of_mul_le_mul_left h ha

theorem h0_of_w11 (r : Row) (h : 27 ^ r.sn * 4 ^ r.wp ≤ 27 ^ r.sp * 4 ^ r.wn) : h0Nonneg r.au r.aw := by
  unfold h0Nonneg h0Neg h0Pos Row.au Row.aw
  generalize r.sp = sp at h
  generalize r.sn = sn at h
  generalize r.wp = wp at h
  generalize r.wn = wn at h
  have p27 : ∀ k, 27 ^ k = 3 ^ (3 * k) := fun k => by rw [Nat.pow_mul]
  have p4 : ∀ k, 4 ^ k = 2 ^ (2 * k) := fun k => by rw [Nat.pow_mul]
  rcases Nat.le_total sn sp with h1 | h1 <;> rcases Nat.le_total wp wn with h2 | h2
  · have e1 : (-(3 * ((sp : Int) - sn))).toNat = 0 := by omega
    have e2 : (-(-2 * ((wp : Int) - wn))).toNat = 0 := by omega
    rw [e1, e2]
    exact Nat.mul_le_mul (ppos _ _ (by decide)) (ppos _ _ (by decide))
  · have e1 : (-(3 * ((sp : Int) - sn))).toNat = 0 := by omega
    have e2 : (-(-2 * ((wp : Int) - wn))).toNat = 2 * (wp - wn) := by omega
    have e3 : (3 * ((sp : Int) - sn)).toNat = 3 * (sp - sn) := by omega
    have e4 : (-2 * ((wp : Int) - wn)).toNat = 0 := by omega
    rw [e1, e2, e3, e4]
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    have hs : sp = sn + (sp - sn) := by omega
    have hw : wp = wn + (wp - wn) := by omega
    rw [hs, hw, Nat.pow_add, Nat.pow_add] at h
    have h' : (27 ^ sn * 4 ^ wn) * 4 ^ (wp - wn) ≤ (27 ^ sn * 4 ^ wn) * 27 ^ (sp - sn) := by
      have e : 27 ^ sn * 27 ^ (sp - sn) * 4 ^ wn = (27 ^ sn * 4 ^ wn) * 27 ^ (sp - sn) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have e' : 27 ^ sn * (4 ^ wn * 4 ^ (wp - wn)) = (27 ^ sn * 4 ^ wn) * 4 ^ (wp - wn) := by
        simp only [Nat.mul_assoc]
      rw [← e, ← e']
      exact h
    have := cancel_left _ _ _ (Nat.mul_pos (ppos _ _ (by decide)) (ppos _ _ (by decide))) h'
    rw [p4, p27] at this
    exact this
  · have e1 : (-(3 * ((sp : Int) - sn))).toNat = 3 * (sn - sp) := by omega
    have e2 : (-(-2 * ((wp : Int) - wn))).toNat = 0 := by omega
    have e3 : (3 * ((sp : Int) - sn)).toNat = 0 := by omega
    have e4 : (-2 * ((wp : Int) - wn)).toNat = 2 * (wn - wp) := by omega
    rw [e1, e2, e3, e4]
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    have hs : sn = sp + (sn - sp) := by omega
    have hw : wn = wp + (wn - wp) := by omega
    rw [hs, hw, Nat.pow_add, Nat.pow_add] at h
    have h' : (27 ^ sp * 4 ^ wp) * 27 ^ (sn - sp) ≤ (27 ^ sp * 4 ^ wp) * 4 ^ (wn - wp) := by
      have e : 27 ^ sp * 27 ^ (sn - sp) * 4 ^ wp = (27 ^ sp * 4 ^ wp) * 27 ^ (sn - sp) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have e' : 27 ^ sp * (4 ^ wp * 4 ^ (wn - wp)) = (27 ^ sp * 4 ^ wp) * 4 ^ (wn - wp) := by
        simp only [Nat.mul_assoc]
      rw [← e, ← e']
      exact h
    have := cancel_left _ _ _ (Nat.mul_pos (ppos _ _ (by decide)) (ppos _ _ (by decide))) h'
    rw [p4, p27] at this
    exact this
  · have hs : sn = sp + (sn - sp) := by omega
    have hw : wp = wn + (wp - wn) := by omega
    rw [hs, hw, Nat.pow_add, Nat.pow_add] at h
    have h' : (27 ^ sp * 4 ^ wn) * (27 ^ (sn - sp) * 4 ^ (wp - wn)) ≤ (27 ^ sp * 4 ^ wn) * 1 := by
      have e : 27 ^ sp * 27 ^ (sn - sp) * (4 ^ wn * 4 ^ (wp - wn)) =
          (27 ^ sp * 4 ^ wn) * (27 ^ (sn - sp) * 4 ^ (wp - wn)) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [← e, Nat.mul_one]
      exact h
    have hle := cancel_left _ _ _ (Nat.mul_pos (ppos _ _ (by decide)) (ppos _ _ (by decide))) h'
    have z1 : 27 ^ (sn - sp) ≤ 1 := Nat.le_trans (Nat.le_mul_of_pos_right _ (ppos _ _ (by decide))) hle
    have z2 : 4 ^ (wp - wn) ≤ 1 := Nat.le_trans (Nat.le_mul_of_pos_left _ (ppos _ _ (by decide))) hle
    have d1 : sn - sp = 0 := by
      rcases Nat.eq_zero_or_pos (sn - sp) with hz | hz
      · exact hz
      · have : 27 ≤ 27 ^ (sn - sp) := by
          calc 27 = 27 ^ 1 := rfl
            _ ≤ 27 ^ (sn - sp) := Nat.pow_le_pow_right (by decide) hz
        omega
    have d2 : wp - wn = 0 := by
      rcases Nat.eq_zero_or_pos (wp - wn) with hz | hz
      · exact hz
      · have : 4 ≤ 4 ^ (wp - wn) := by
          calc 4 = 4 ^ 1 := rfl
            _ ≤ 4 ^ (wp - wn) := Nat.pow_le_pow_right (by decide) hz
        omega
    have e1 : (-(3 * ((sp : Int) - sn))).toNat = 0 := by omega
    have e2 : (-(-2 * ((wp : Int) - wn))).toNat = 0 := by omega
    rw [e1, e2]
    exact Nat.mul_le_mul (ppos _ _ (by decide)) (ppos _ _ (by decide))

theorem no_finite_rational_description_fully_W11 (rows : List Row)
    (hV0 : ∀ r, r ∈ rows →
      LimLe (fun M => sumEnt (obsList r.an ms) M p0Law) (fun M => sumEnt (obsList r.ap ms) M p0Law) p0Law.pts.length)
    (hV1 : ∀ r, r ∈ rows → ∀ m, 1 ≤ m →
      LimLe (fun M => sumEnt (obsList r.an ms) M (tangentLaw m)) (fun M => sumEnt (obsList r.ap ms) M (tangentLaw m))
        (tangentLaw m).pts.length) :
    ∃ q, 1 ≤ q ∧ (∀ r, r ∈ rows → rayNonneg r.au r.aw r.aL q) ∧ ¬ rayNonneg 0 2 (-((q : Int) + 1)) q :=
  no_finite_rational_description_W11 rows (fun r h => h0_of_w11 r ((p0_w11_iff r).mp (hV0 r h))) hV1

end MatusW11BridgeW7
