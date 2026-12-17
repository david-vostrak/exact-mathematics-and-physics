-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import GibbsW10
import EntropyW10
import LimitOrderW11
import ShannonLimitW11
import SemanticsW11
import DecisionW11

namespace WeightedDecisionW11

open FlogW10 GibbsW10 EntropyW10 LimitOrderW11 ShannonLimitW11 SemanticsW11 DecisionW11

structure WObs where
  α : Type
  L : Law α
  β : Type
  dec : DecidableEq β
  f : α → β
  w : Nat

def WObs.ent (o : WObs) (M : Nat) : Int := (o.w : Int) * @S o.α o.β o.dec M o.L o.f

def WObs.cnt (o : WObs) : Nat := prodNat o.L.pts (fun a => @countEq o.α o.β o.dec o.L.pts o.f (o.f a))

def sumW (os : List WObs) (M : Nat) : Int := sumInt (os.map (fun o => o.ent M))

def wsum (os : List WObs) : Nat := (os.map (fun o => o.w)).sum

def prodW (os : List WObs) : Nat := (os.map (fun o => o.cnt ^ o.w)).prod

def SameSize (os : List WObs) (W : Nat) : Prop := ∀ o, o ∈ os → o.L.pts.length = W

theorem cnt_pos (o : WObs) : 0 < o.cnt :=
  @prodNat_pos o.α o.L.pts _ (fun a ha => @countEq_pos_of_mem o.α o.β o.dec o.L.pts o.f a ha)

theorem prodW_pos (os : List WObs) : 0 < prodW os := by
  induction os with
  | nil => exact Nat.succ_pos 0
  | cons o rest ih =>
    show 0 < o.cnt ^ o.w * prodW rest
    exact Nat.mul_pos (Nat.pow_pos (cnt_pos o)) ih

theorem sumW_regular (os : List WObs) (W : Nat) (hs : SameSize os W) :
    Regular (fun M => sumW os M) (wsum os) W := by
  induction os with
  | nil =>
    intro M N _ _
    show (N : Int) * 0 - (M : Int) * 0 ≤ ((0 : Nat) : Int) * (W : Int) * ((M : Int) + (N : Int))
    rw [Int.mul_zero, Int.mul_zero, Int.sub_zero, Int.natCast_zero, Int.zero_mul, Int.zero_mul]
    exact Int.le_refl 0
  | cons o rest ih =>
    have ho : o.L.pts.length = W := hs o (List.mem_cons_self ..)
    have r0 := @S_regular_smul o.α o.β o.dec o.w o.L o.f
    rw [ho] at r0
    have r := regular_add _ _ _ _ W r0 (ih (fun o' h' => hs o' (List.mem_cons_of_mem o h')))
    intro M N hM hN
    exact r M N hM hN

theorem one_sandwich (o : WObs) (M : Nat) (hM : 0 < M) :
    ∃ s : Nat, o.ent M = (s : Int) ∧
      2 ^ s * (o.cnt ^ o.w) ^ M ≤ ((o.L.pts.length ^ M) ^ o.L.pts.length) ^ o.w ∧
      ((o.L.pts.length ^ M) ^ o.L.pts.length) ^ o.w ≤ 2 ^ (s + o.w * o.L.pts.length) * (o.cnt ^ o.w) ^ M := by
  obtain ⟨s0, hs0, h1, h2⟩ := @S_nat_form o.α o.β o.dec M o.L o.f hM
  refine ⟨o.w * s0, ?_, ?_, ?_⟩
  · show (o.w : Int) * @S o.α o.β o.dec M o.L o.f = ((o.w * s0 : Nat) : Int)
    rw [hs0, Int.natCast_mul]
  · have h := Nat.pow_le_pow_left h1 o.w
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (o.w) s0, Nat.mul_comm o.w M]
    exact h
  · show ((o.L.pts.length ^ M) ^ o.L.pts.length) ^ o.w ≤ 2 ^ (o.w * s0 + o.w * o.L.pts.length) *
        (prodNat o.L.pts (fun a => @countEq o.α o.β o.dec o.L.pts o.f (o.f a)) ^ o.w) ^ M
    generalize prodNat o.L.pts (fun a => @countEq o.α o.β o.dec o.L.pts o.f (o.f a)) = C at h2 ⊢
    generalize (o.L.pts.length ^ M) ^ o.L.pts.length = V at h2 ⊢
    have h := Nat.pow_le_pow_left (Nat.le_of_lt h2) o.w
    have eR : (2 ^ (s0 + o.L.pts.length) * C ^ M) ^ o.w =
        2 ^ (o.w * s0 + o.w * o.L.pts.length) * (C ^ o.w) ^ M := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm M o.w, Nat.add_mul,
        Nat.mul_comm s0, Nat.mul_comm o.L.pts.length]
    rw [eR] at h
    exact h

theorem sumW_sandwich (os : List WObs) (W M : Nat) (hs : SameSize os W) (hM : 0 < M) :
    ∃ s : Nat, sumW os M = (s : Int) ∧
      2 ^ s * prodW os ^ M ≤ ((W ^ M) ^ W) ^ wsum os ∧
      ((W ^ M) ^ W) ^ wsum os ≤ 2 ^ (s + wsum os * W) * prodW os ^ M := by
  induction os with
  | nil =>
    refine ⟨0, rfl, ?_, ?_⟩
    · show 2 ^ 0 * 1 ^ M ≤ _ ^ 0
      rw [Nat.one_pow, Nat.pow_zero, Nat.pow_zero]
      exact Nat.le_refl 1
    · show _ ^ 0 ≤ 2 ^ (0 + 0 * W) * 1 ^ M
      rw [Nat.one_pow, Nat.pow_zero, Nat.zero_mul, Nat.add_zero, Nat.pow_zero]
      exact Nat.le_refl 1
  | cons o rest ih =>
    have ho : o.L.pts.length = W := hs o (List.mem_cons_self ..)
    obtain ⟨sr, hsr, hr1, hr2⟩ := ih (fun o' h' => hs o' (List.mem_cons_of_mem o h'))
    obtain ⟨so, hso, ho1, ho2⟩ := one_sandwich o M hM
    rw [ho] at ho1 ho2
    refine ⟨so + sr, ?_, ?_, ?_⟩
    · show o.ent M + sumW rest M = ((so + sr : Nat) : Int)
      rw [Int.natCast_add, ← hso, ← hsr]
    · show 2 ^ (so + sr) * (o.cnt ^ o.w * prodW rest) ^ M ≤ ((W ^ M) ^ W) ^ (o.w + wsum rest)
      have h := Nat.mul_le_mul ho1 hr1
      rw [Nat.pow_add, Nat.mul_pow, Nat.pow_add]
      have e : 2 ^ so * 2 ^ sr * ((o.cnt ^ o.w) ^ M * prodW rest ^ M) =
          2 ^ so * (o.cnt ^ o.w) ^ M * (2 ^ sr * prodW rest ^ M) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [e]
      exact h
    · show ((W ^ M) ^ W) ^ (o.w + wsum rest) ≤ 2 ^ (so + sr + (o.w + wsum rest) * W) *
        (o.cnt ^ o.w * prodW rest) ^ M
      have h := Nat.mul_le_mul ho2 hr2
      have ex : so + sr + (o.w + wsum rest) * W = (so + o.w * W) + (sr + wsum rest * W) := by
        rw [Nat.add_mul]; omega
      rw [Nat.pow_add, ex, Nat.pow_add, Nat.mul_pow]
      have e : 2 ^ (so + o.w * W) * 2 ^ (sr + wsum rest * W) * ((o.cnt ^ o.w) ^ M * prodW rest ^ M) =
          2 ^ (so + o.w * W) * (o.cnt ^ o.w) ^ M * (2 ^ (sr + wsum rest * W) * prodW rest ^ M) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [e]
      exact h

def lhsC (P N : List WObs) (W : Nat) : Nat := W ^ (W * wsum P) * prodW N

def rhsC (P N : List WObs) (W : Nat) : Nat := W ^ (W * wsum N) * prodW P

theorem limLe_weighted_iff (P N : List WObs) (W : Nat) (hW : 0 < W) (hP : SameSize P W) (hN : SameSize N W) :
    LimLe (fun M => sumW P M) (fun M => sumW N M) W ↔ lhsC P N W ≤ rhsC P N W := by
  have hX : 0 < lhsC P N W := Nat.mul_pos (Nat.pow_pos hW) (prodW_pos N)
  have hY : 0 < rhsC P N W := Nat.mul_pos (Nat.pow_pos hW) (prodW_pos P)
  constructor
  · intro hL
    rcases Nat.lt_or_ge (rhsC P N W) (lhsC P N W) with hlt | hge
    · exfalso
      let g : Nat := (wsum P + wsum N) * W + wsum P * W + 1
      let M : Nat := rhsC P N W * g
      have hMpos : 0 < M := Nat.mul_pos hY (Nat.succ_pos _)
      have hreg : Regular (fun M => sumW P M - sumW N M) (wsum P + wsum N) W := by
        have r := regular_add _ _ _ _ _ (sumW_regular P W hP) (regular_neg _ _ _ (sumW_regular N W hN))
        intro M N' hM hN'
        have := r M N' hM hN'
        simp only [Int.sub_eq_add_neg] at this ⊢
        exact this
      apply not_limNonpos_of_witness _ (wsum P + wsum N) W M hreg hMpos _ hL
      obtain ⟨sp, hsp, _, hp2⟩ := sumW_sandwich P W M hP hMpos
      obtain ⟨sn, hsn, hn1, _⟩ := sumW_sandwich N W M hN hMpos
      have hgap := pow_gap_gen (rhsC P N W) (lhsC P N W) g hY hlt
      rw [vpow_eq] at hp2 hn1
      have hA : 2 ^ sn * lhsC P N W ^ M ≤ (W ^ (W * wsum P)) ^ M * (W ^ (W * wsum N)) ^ M := by
        unfold lhsC
        rw [Nat.mul_pow, Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ hn1
      have hB : (W ^ (W * wsum P)) ^ M * (W ^ (W * wsum N)) ^ M ≤ 2 ^ (sp + wsum P * W) * rhsC P N W ^ M := by
        unfold rhsC
        rw [Nat.mul_pow, Nat.mul_left_comm, Nat.mul_comm ((W ^ (W * wsum P)) ^ M)]
        exact Nat.mul_le_mul_left _ hp2
      have hC : 2 ^ sn * (2 ^ g * rhsC P N W ^ M) ≤ 2 ^ sn * lhsC P N W ^ M := Nat.mul_le_mul_left _ hgap
      have hD : 2 ^ (sn + g) * rhsC P N W ^ M ≤ 2 ^ (sp + wsum P * W) * rhsC P N W ^ M := by
        rw [Nat.pow_add, Nat.mul_assoc]
        exact Nat.le_trans hC (Nat.le_trans hA hB)
      have hE := le_of_two_pow_mul_le_cf (Nat.pow_pos hY) hD
      show ((wsum P + wsum N : Nat) : Int) * (W : Int) < sumW P M - sumW N M
      rw [hsp, hsn]
      have e1 : ((wsum P + wsum N : Nat) : Int) * (W : Int) = (((wsum P + wsum N) * W : Nat) : Int) := by
        rw [Int.natCast_mul]
      rw [e1]
      have e2 : g = (wsum P + wsum N) * W + wsum P * W + 1 := rfl
      omega
    · exact hge
  · intro hle
    apply limLe_of_band _ _ (wsum N) W
    intro M hM
    obtain ⟨sp, hsp, hp1, _⟩ := sumW_sandwich P W M hP hM
    obtain ⟨sn, hsn, _, hn2⟩ := sumW_sandwich N W M hN hM
    rw [vpow_eq] at hp1 hn2
    have hA : 2 ^ sp * rhsC P N W ^ M ≤ (W ^ (W * wsum P)) ^ M * (W ^ (W * wsum N)) ^ M := by
      unfold rhsC
      rw [Nat.mul_pow, Nat.mul_left_comm, Nat.mul_comm ((W ^ (W * wsum P)) ^ M)]
      exact Nat.mul_le_mul_left _ hp1
    have hB : (W ^ (W * wsum P)) ^ M * (W ^ (W * wsum N)) ^ M ≤ 2 ^ (sn + wsum N * W) * lhsC P N W ^ M := by
      unfold lhsC
      rw [Nat.mul_pow, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hn2
    have hC : 2 ^ (sn + wsum N * W) * lhsC P N W ^ M ≤ 2 ^ (sn + wsum N * W) * rhsC P N W ^ M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle M)
    have hD := le_of_two_pow_mul_le_cf (Nat.pow_pos hY) (Nat.le_trans hA (Nat.le_trans hB hC))
    rw [hsp, hsn]
    have e1 : ((wsum N : Nat) : Int) * (W : Int) = ((wsum N * W : Nat) : Int) := by rw [Int.natCast_mul]
    rw [e1]
    omega

def lawU : Law Nat := ⟨[0, 0, 4, 4, 5, 5, 5, 7, 7, 7], by decide⟩

def lawV : Law Nat := ⟨[1, 1, 1, 2, 2, 3, 3, 3, 6, 6], by decide⟩

def obsUU (w : Nat) : WObs := ⟨Nat × Nat, lawU.prod lawU, Nat, inferInstance, fun p => (p.1 + p.2) % 8, w⟩

def obsVV (w : Nat) : WObs := ⟨Nat × Nat, lawV.prod lawV, Nat, inferInstance, fun p => (p.1 + p.2) % 8, w⟩

def obsU (w : Nat) : WObs := ⟨Nat × Nat, lawU.prod lawV, Nat, inferInstance, fun p => p.1, w⟩

def obsV (w : Nat) : WObs := ⟨Nat × Nat, lawU.prod lawV, Nat, inferInstance, fun p => p.2, w⟩

def obsUV (w : Nat) : WObs := ⟨Nat × Nat, lawU.prod lawV, Nat, inferInstance, fun p => (p.1 + p.2) % 8, w⟩

def ratioP (c : Nat) : List WObs := [obsUU c, obsVV c, obsU (100 - c), obsV (100 - c)]

def ratioN : List WObs := [obsUV 200]

theorem ratio_sizes (c : Nat) : SameSize (ratioP c) 100 ∧ SameSize ratioN 100 := by
  constructor
  · intro o ho
    simp only [ratioP, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> rfl
  · intro o ho
    simp only [ratioN, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl
    rfl

theorem witness_c089_refuted :
    ¬ LimLe (fun M => sumW (ratioP 89) M) (fun M => sumW ratioN M) 100 := by
  rw [limLe_weighted_iff (ratioP 89) ratioN 100 (by decide) (ratio_sizes 89).1 (ratio_sizes 89).2]
  decide +kernel

theorem witness_c088_holds :
    LimLe (fun M => sumW (ratioP 88) M) (fun M => sumW ratioN M) 100 := by
  rw [limLe_weighted_iff (ratioP 88) ratioN 100 (by decide) (ratio_sizes 88).1 (ratio_sizes 88).2]
  decide +kernel

end WeightedDecisionW11
