-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import MatusBishopNPW7
import LimitOrderW11

namespace MatusBishopRealW7

open MatusTangentBandW7 MatusTangentGlueW7 MatusTangentSymW7 MatusIntegerFacetW7 MatusRobustFacetW7
open MatusBishopFacetW7 MatusRationalFacetW7 MatusBishopNPW7 LimitOrderW11

structure BishopReal where
  approx : Nat → Int
  reg : ∀ M M' : Nat, ((M' : Int) * approx M - (M : Int) * approx M').natAbs ≤ M + M'

def BishopReal.coordBound (x : BishopReal) : Nat := (x.approx 1).natAbs + 1

theorem natAbs_le_sub_add (u v : Int) : u.natAbs ≤ (u - v).natAbs + v.natAbs := by omega

theorem natAbs_add_le (u v : Int) : (u + v).natAbs ≤ u.natAbs + v.natAbs := by omega

theorem natAbs_sub_le (u v : Int) : (u - v).natAbs ≤ u.natAbs + v.natAbs := by omega

theorem BishopReal.abs_le (x : BishopReal) (M : Nat) :
    (x.approx M).natAbs ≤ M * x.coordBound + 1 := by
  have h := x.reg M 1
  rw [Int.natCast_one, Int.one_mul] at h
  have htri := natAbs_le_sub_add (x.approx M) ((M : Int) * x.approx 1)
  have hmul : ((M : Int) * x.approx 1).natAbs = M * (x.approx 1).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [hmul] at htri
  have hcb : M * x.coordBound + 1 = M + 1 + M * (x.approx 1).natAbs := by
    unfold coordBound
    rw [Nat.mul_add, Nat.mul_one]
    omega
  omega

theorem sumOver_le (l : List Nat) (f g : Nat → Nat) (h : ∀ S, S ∈ l → f S ≤ g S) :
    sumOver l f ≤ sumOver l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons S rest ih =>
    show f S + sumOver rest f ≤ g S + sumOver rest g
    exact Nat.add_le_add (h S (List.mem_cons_self ..)) (ih (fun T hT => h T (List.mem_cons_of_mem _ hT)))

theorem sumOver_one_ms : sumOver ms (fun _ => 1) = 15 := by decide

def vecBound (v : Nat → BishopReal) : Nat := sumOver ms (fun S => (v S).coordBound)

theorem vec_bound (v : Nat → BishopReal) (M : Nat) :
    sumOver ms (fun S => ((v S).approx M).natAbs) ≤ M * vecBound v + 15 := by
  have h1 : sumOver ms (fun S => ((v S).approx M).natAbs) ≤
      sumOver ms (fun S => M * (v S).coordBound + 1) :=
    sumOver_le ms _ _ (fun S _ => (v S).abs_le M)
  have h2 : sumOver ms (fun S => M * (v S).coordBound + 1) = M * vecBound v + 15 := by
    rw [sum_add, sum_mul_const, sumOver_one_ms]
    rfl
  omega

def toBishopRow (v : Nat → BishopReal) : BishopRow :=
  ⟨fun M S => (v S).approx M, vecBound v, vec_bound v⟩

def toBRow (v : Nat → BishopReal) : BRow :=
  ⟨toBishopRow v, fun M M' S => (v S).reg M M'⟩

def toBishopRowWithBound (v : Nat → BishopReal) (A : Nat) (hA : vecBound v ≤ A) : BishopRow :=
  ⟨fun M S => (v S).approx M, A, fun M => by
    have h := vec_bound v M
    have hm := Nat.mul_le_mul_left M hA
    omega⟩

def toBRowWithBound (v : Nat → BishopReal) (A : Nat) (hA : vecBound v ≤ A) : BRow :=
  ⟨toBishopRowWithBound v A hA, fun M M' S => (v S).reg M M'⟩

def toBRowOfBound (v : Nat → BishopReal) (A : Nat)
    (hbound : ∀ M, sumOver ms (fun S => ((v S).approx M).natAbs) ≤ M * A + 15) : BRow :=
  ⟨⟨fun M S => (v S).approx M, A, hbound⟩, fun M M' S => (v S).reg M M'⟩

theorem toBRow_z (v : Nat → BishopReal) (M S : Nat) :
    (toBRow v).row.z M S = (v S).approx M := rfl

def BishopReal.ofInt (k : Int) : BishopReal where
  approx M := (M : Int) * k
  reg M M' := by
    have e : (M' : Int) * ((M : Int) * k) - (M : Int) * ((M' : Int) * k) = 0 := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (M' : Int) (M : Int), Int.sub_self]
    rw [e]
    exact Nat.zero_le _

def BishopReal.ofRat (num : Int) (den : Nat) (hden : 0 < den) : BishopReal where
  approx M := ((M : Int) * num).ediv (den : Int)
  reg M M' := by
    have hdI : (0 : Int) < (den : Int) := Int.ofNat_lt.mpr hden
    have hne : (den : Int) ≠ 0 := Int.ne_of_gt hdI
    let r : Int := ((M : Int) * num).emod (den : Int)
    let r' : Int := ((M' : Int) * num).emod (den : Int)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hne
    have hr1 : r < (den : Int) := Int.emod_lt_of_pos _ hdI
    have hr0' : 0 ≤ r' := Int.emod_nonneg _ hne
    have hr1' : r' < (den : Int) := Int.emod_lt_of_pos _ hdI
    have ed1 : (den : Int) * (((M : Int) * num).ediv (den : Int)) + r = (M : Int) * num :=
      Int.mul_ediv_add_emod _ _
    have ed2 : (den : Int) * (((M' : Int) * num).ediv (den : Int)) + r' = (M' : Int) * num :=
      Int.mul_ediv_add_emod _ _
    have hmul : (den : Int) * ((M' : Int) * (((M : Int) * num).ediv (den : Int)) -
        (M : Int) * (((M' : Int) * num).ediv (den : Int))) =
        (M : Int) * r' - (M' : Int) * r := by
      rw [Int.mul_sub, Int.mul_left_comm (den : Int) (M' : Int),
        Int.mul_left_comm (den : Int) (M : Int)]
      have e1 : (den : Int) * (((M : Int) * num).ediv (den : Int)) = (M : Int) * num - r := by omega
      have e2 : (den : Int) * (((M' : Int) * num).ediv (den : Int)) = (M' : Int) * num - r' := by omega
      rw [e1, e2, Int.mul_sub, Int.mul_sub, Int.mul_left_comm (M' : Int) (M : Int) num]
      omega
    have hlo : -((M' : Int) * (den : Int)) ≤ (M : Int) * r' - (M' : Int) * r := by
      have a1 : 0 ≤ (M : Int) * r' := Int.mul_nonneg (Int.natCast_nonneg M) hr0'
      have a2 : (M' : Int) * r ≤ (M' : Int) * (den : Int) :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hr1) (Int.natCast_nonneg M')
      omega
    have hhi : (M : Int) * r' - (M' : Int) * r ≤ (M : Int) * (den : Int) := by
      have a1 : 0 ≤ (M' : Int) * r := Int.mul_nonneg (Int.natCast_nonneg M') hr0
      have a2 : (M : Int) * r' ≤ (M : Int) * (den : Int) :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hr1') (Int.natCast_nonneg M)
      omega
    have hdenabs : ((den : Int) * ((M' : Int) * (((M : Int) * num).ediv (den : Int)) -
        (M : Int) * (((M' : Int) * num).ediv (den : Int)))).natAbs ≤ den * (M + M') := by
      rw [hmul]
      have hM : (M : Int) * (den : Int) ≤ ((den * (M + M') : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_add, Int.mul_add, Int.mul_comm (den : Int) (M : Int)]
        have : 0 ≤ (den : Int) * (M' : Int) := Int.mul_nonneg (Int.natCast_nonneg den) (Int.natCast_nonneg M')
        omega
      have hM' : (M' : Int) * (den : Int) ≤ ((den * (M + M') : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_add, Int.mul_add, Int.mul_comm (den : Int) (M' : Int)]
        have : 0 ≤ (den : Int) * (M : Int) := Int.mul_nonneg (Int.natCast_nonneg den) (Int.natCast_nonneg M)
        omega
      omega
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hdenabs
    exact Nat.le_of_mul_le_mul_left hdenabs hden

def BishopReal.neg (x : BishopReal) : BishopReal where
  approx M := -(x.approx M)
  reg M M' := by
    have e : (M' : Int) * (-(x.approx M)) - (M : Int) * (-(x.approx M')) =
        -((M' : Int) * x.approx M - (M : Int) * x.approx M') := by
      rw [Int.mul_neg, Int.mul_neg]
      omega
    rw [e, Int.natAbs_neg]
    exact x.reg M M'

theorem reg_scale4 (x : BishopReal) (M M' : Nat) :
    ((M' : Int) * x.approx (4 * M) - (M : Int) * x.approx (4 * M')).natAbs ≤ M + M' := by
  have h := x.reg (4 * M) (4 * M')
  have e : (((4 * M' : Nat) : Int) * x.approx (4 * M) - ((4 * M : Nat) : Int) * x.approx (4 * M')) =
      (4 : Int) * ((M' : Int) * x.approx (4 * M) - (M : Int) * x.approx (4 * M')) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    rfl
  rw [e, Int.natAbs_mul] at h
  have e4 : (4 : Int).natAbs = 4 := rfl
  have h4 : 4 * M + 4 * M' = 4 * (M + M') := by omega
  rw [e4, h4] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

def BishopReal.add (x y : BishopReal) : BishopReal where
  approx M := (x.approx (4 * M) + y.approx (4 * M) + 2).ediv 4
  reg M M' := by
    let sM : Int := x.approx (4 * M) + y.approx (4 * M)
    let sM' : Int := x.approx (4 * M') + y.approx (4 * M')
    let zM : Int := (sM + 2).ediv 4
    let zM' : Int := (sM' + 2).ediv 4
    have edM : 4 * zM + (sM + 2).emod 4 = sM + 2 := Int.mul_ediv_add_emod _ _
    have edM' : 4 * zM' + (sM' + 2).emod 4 = sM' + 2 := Int.mul_ediv_add_emod _ _
    have hr0 : 0 ≤ (sM + 2).emod 4 := Int.emod_nonneg _ (by decide)
    have hr1 : (sM + 2).emod 4 < 4 := Int.emod_lt_of_pos _ (by decide)
    have hr0' : 0 ≤ (sM' + 2).emod 4 := Int.emod_nonneg _ (by decide)
    have hr1' : (sM' + 2).emod 4 < 4 := Int.emod_lt_of_pos _ (by decide)
    have hdM : (4 * zM - sM).natAbs ≤ 2 := by omega
    have hdM' : (4 * zM' - sM').natAbs ≤ 2 := by omega
    have hs : ((M' : Int) * sM - (M : Int) * sM').natAbs ≤ 2 * (M + M') := by
      have es : (M' : Int) * sM - (M : Int) * sM' =
          ((M' : Int) * x.approx (4 * M) - (M : Int) * x.approx (4 * M')) +
          ((M' : Int) * y.approx (4 * M) - (M : Int) * y.approx (4 * M')) := by
        dsimp only [sM, sM']
        rw [Int.mul_add, Int.mul_add]
        omega
      rw [es]
      have hx := reg_scale4 x M M'
      have hy := reg_scale4 y M M'
      have htri := natAbs_add_le
        ((M' : Int) * x.approx (4 * M) - (M : Int) * x.approx (4 * M'))
        ((M' : Int) * y.approx (4 * M) - (M : Int) * y.approx (4 * M'))
      omega
    have e4 : ((4 : Int) * ((M' : Int) * zM - (M : Int) * zM')) =
        ((M' : Int) * sM - (M : Int) * sM') +
        ((M' : Int) * (4 * zM - sM) - (M : Int) * (4 * zM' - sM')) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_left_comm 4 (M' : Int),
        Int.mul_left_comm 4 (M : Int)]
      omega
    have hmul : (4 * ((M' : Int) * zM - (M : Int) * zM').natAbs) ≤ 4 * (M + M') := by
      have hLHS : 4 * ((M' : Int) * zM - (M : Int) * zM').natAbs =
          ((4 : Int) * ((M' : Int) * zM - (M : Int) * zM')).natAbs := by
        rw [Int.natAbs_mul]; rfl
      rw [hLHS, e4]
      have t1 := natAbs_add_le ((M' : Int) * sM - (M : Int) * sM')
        ((M' : Int) * (4 * zM - sM) - (M : Int) * (4 * zM' - sM'))
      have t2 := natAbs_sub_le ((M' : Int) * (4 * zM - sM)) ((M : Int) * (4 * zM' - sM'))
      have m1 : ((M' : Int) * (4 * zM - sM)).natAbs ≤ 2 * M' := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have := Nat.mul_le_mul_left M' hdM
        omega
      have m2 : ((M : Int) * (4 * zM' - sM')).natAbs ≤ 2 * M := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have := Nat.mul_le_mul_left M hdM'
        omega
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by decide)

def BishopReal.sub (x y : BishopReal) : BishopReal := x.add y.neg

def BishopReal.zsmul (c : Int) (x : BishopReal) : BishopReal where
  approx M := if c = 0 then 0 else if 0 ≤ c then x.approx (M * c.natAbs) else -(x.approx (M * c.natAbs))
  reg M M' := by
    by_cases hc : c = 0
    · simp [hc]
    · have hk : 0 < c.natAbs := Int.natAbs_pos.mpr hc
      simp only [hc, ite_false]
      have hcore : ((M' : Int) * x.approx (M * c.natAbs) - (M : Int) * x.approx (M' * c.natAbs)).natAbs ≤ M + M' := by
        have h := x.reg (M * c.natAbs) (M' * c.natAbs)
        have e : (((M' * c.natAbs : Nat) : Int) * x.approx (M * c.natAbs) -
            ((M * c.natAbs : Nat) : Int) * x.approx (M' * c.natAbs)) =
            (c.natAbs : Int) * ((M' : Int) * x.approx (M * c.natAbs) - (M : Int) * x.approx (M' * c.natAbs)) := by
          rw [Int.natCast_mul, Int.natCast_mul, Int.mul_sub]
          simp only [Int.mul_assoc, Int.mul_left_comm]
        rw [e, Int.natAbs_mul, Int.natAbs_natCast] at h
        have h2 : M * c.natAbs + M' * c.natAbs = c.natAbs * (M + M') := by
          rw [Nat.mul_add, Nat.mul_comm c.natAbs M, Nat.mul_comm c.natAbs M']
        rw [h2] at h
        exact Nat.le_of_mul_le_mul_left h hk
      by_cases hpos : 0 ≤ c
      · simp only [hpos, ite_true]
        exact hcore
      · simp only [hpos, ite_false]
        have e : (M' : Int) * (-(x.approx (M * c.natAbs))) - (M : Int) * (-(x.approx (M' * c.natAbs))) =
            -((M' : Int) * x.approx (M * c.natAbs) - (M : Int) * x.approx (M' * c.natAbs)) := by
          rw [Int.mul_neg, Int.mul_neg]
          omega
        rw [e, Int.natAbs_neg]
        exact hcore

def BishopReal.le (x y : BishopReal) : Prop := LimLe x.approx y.approx 1

theorem BishopReal.regular_sub (x y : BishopReal) :
    Regular (fun M => x.approx M - y.approx M) 2 1 := by
  intro M N _ _
  have hx := natAbs_le_left _ _ (x.reg M N)
  have hy := natAbs_le_left _ _ (y.reg N M)
  show (N : Int) * (x.approx M - y.approx M) - (M : Int) * (x.approx N - y.approx N) ≤
    ((2 : Nat) : Int) * ((1 : Nat) : Int) * ((M : Int) + (N : Int))
  rw [Int.mul_sub, Int.mul_sub]
  have e1 : ((2 : Nat) : Int) * ((1 : Nat) : Int) = 2 := rfl
  rw [e1]
  omega

theorem BishopReal.le_iff (x y : BishopReal) :
    x.le y ↔ ∀ M : Nat, 0 < M → x.approx M ≤ y.approx M + 2 := by
  unfold BishopReal.le LimLe
  rw [limNonpos_iff_bishop _ 2 1 (BishopReal.regular_sub x y)]
  constructor
  · intro h M hM
    have := h M hM
    have e : ((2 : Nat) : Int) * ((1 : Nat) : Int) = 2 := rfl
    rw [e] at this
    omega
  · intro h M hM
    have := h M hM
    have e : ((2 : Nat) : Int) * ((1 : Nat) : Int) = 2 := rfl
    rw [e]
    omega

theorem BishopReal.le_refl (x : BishopReal) : x.le x :=
  limLe_refl x.approx 1

theorem BishopReal.le_trans {x y z : BishopReal} (h1 : x.le y) (h2 : y.le z) : x.le z :=
  limLe_trans x.approx y.approx z.approx 1 h1 h2

end MatusBishopRealW7
