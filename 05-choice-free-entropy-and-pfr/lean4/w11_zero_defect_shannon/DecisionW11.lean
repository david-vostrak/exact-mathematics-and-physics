-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import GibbsW10
import EntropyW10
import LimitOrderW11
import ShannonLimitW11
import SemanticsW11

namespace DecisionW11

open FlogW10 GibbsW10 EntropyW10 LimitOrderW11 ShannonLimitW11 SemanticsW11

structure Obs (α : Type) where
  β : Type
  dec : DecidableEq β
  f : α → β

def Obs.ent {α : Type} (o : Obs α) (M : Nat) (L : Law α) : Int :=
  @S α o.β o.dec M L o.f

def Obs.cnt {α : Type} (o : Obs α) (L : Law α) : Nat :=
  prodNat L.pts (fun a => @countEq α o.β o.dec L.pts o.f (o.f a))

def sumEnt {α : Type} (os : List (Obs α)) (M : Nat) (L : Law α) : Int :=
  sumInt (os.map (fun o => o.ent M L))

def prodCnt {α : Type} (os : List (Obs α)) (L : Law α) : Nat :=
  (os.map (fun o => o.cnt L)).prod

theorem cnt_pos {α : Type} (o : Obs α) (L : Law α) : 0 < o.cnt L :=
  @prodNat_pos α L.pts _ (fun a ha => @countEq_pos_of_mem α o.β o.dec L.pts o.f a ha)

theorem prodCnt_pos {α : Type} (os : List (Obs α)) (L : Law α) : 0 < prodCnt os L := by
  induction os with
  | nil => exact Nat.succ_pos 0
  | cons o rest ih =>
    show 0 < o.cnt L * prodCnt rest L
    exact Nat.mul_pos (cnt_pos o L) ih

theorem sumEnt_regular {α : Type} (os : List (Obs α)) (L : Law α) :
    Regular (fun M => sumEnt os M L) os.length L.pts.length := by
  induction os with
  | nil =>
    intro M N _ _
    show (N : Int) * 0 - (M : Int) * 0 ≤ ((0 : Nat) : Int) * (L.pts.length : Int) * ((M : Int) + (N : Int))
    rw [Int.mul_zero, Int.mul_zero, Int.sub_zero, Int.natCast_zero, Int.zero_mul, Int.zero_mul]
    exact Int.le_refl 0
  | cons o rest ih =>
    have r := regular_add _ _ 1 rest.length L.pts.length (@S_regular α o.β o.dec L o.f) ih
    intro M N hM hN
    have := r M N hM hN
    show (N : Int) * (o.ent M L + sumEnt rest M L) - (M : Int) * (o.ent N L + sumEnt rest N L) ≤
      (((rest.length + 1 : Nat)) : Int) * (L.pts.length : Int) * ((M : Int) + (N : Int))
    rw [Nat.add_comm rest.length 1]
    exact this

theorem sumEnt_sandwich {α : Type} (os : List (Obs α)) (M : Nat) (L : Law α) (hM : 0 < M) :
    ∃ s : Nat, sumEnt os M L = (s : Int) ∧
      2 ^ s * prodCnt os L ^ M ≤ ((L.pts.length ^ M) ^ L.pts.length) ^ os.length ∧
      ((L.pts.length ^ M) ^ L.pts.length) ^ os.length ≤
        2 ^ (s + os.length * L.pts.length) * prodCnt os L ^ M := by
  induction os with
  | nil =>
    refine ⟨0, rfl, ?_, ?_⟩
    · show 2 ^ 0 * 1 ^ M ≤ _ ^ 0
      rw [Nat.one_pow, Nat.pow_zero, Nat.pow_zero]
      exact Nat.le_refl 1
    · show _ ^ 0 ≤ 2 ^ (0 + 0 * L.pts.length) * 1 ^ M
      rw [Nat.one_pow, Nat.pow_zero, Nat.zero_mul, Nat.add_zero, Nat.pow_zero]
      exact Nat.le_refl 1
  | cons o rest ih =>
    obtain ⟨sr, hsr, hr1, hr2⟩ := ih
    obtain ⟨so, hso, ho1, ho2⟩ := @S_nat_form α o.β o.dec M L o.f hM
    refine ⟨so + sr, ?_, ?_, ?_⟩
    · show o.ent M L + sumEnt rest M L = ((so + sr : Nat) : Int)
      rw [Int.natCast_add, ← hso, ← hsr]
      rfl
    · show 2 ^ (so + sr) * (o.cnt L * prodCnt rest L) ^ M ≤ _ ^ (rest.length + 1)
      have h := Nat.mul_le_mul ho1 hr1
      have e : 2 ^ (so + sr) * (o.cnt L * prodCnt rest L) ^ M =
          2 ^ so * prodNat L.pts (fun a => @countEq α o.β o.dec L.pts o.f (o.f a)) ^ M *
            (2 ^ sr * prodCnt rest L ^ M) := by
        show 2 ^ (so + sr) * (prodNat L.pts (fun a => @countEq α o.β o.dec L.pts o.f (o.f a)) * prodCnt rest L) ^ M = _
        rw [Nat.pow_add, Nat.mul_pow]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [e, Nat.pow_succ, Nat.mul_comm (_ ^ rest.length)]
      exact h
    · show _ ^ (rest.length + 1) ≤ 2 ^ (so + sr + (rest.length + 1) * L.pts.length) *
        (o.cnt L * prodCnt rest L) ^ M
      have h := Nat.mul_le_mul (Nat.le_of_lt ho2) hr2
      have e : 2 ^ (so + sr + (rest.length + 1) * L.pts.length) * (o.cnt L * prodCnt rest L) ^ M =
          2 ^ (so + L.pts.length) * prodNat L.pts (fun a => @countEq α o.β o.dec L.pts o.f (o.f a)) ^ M *
            (2 ^ (sr + rest.length * L.pts.length) * prodCnt rest L ^ M) := by
        show 2 ^ (so + sr + (rest.length + 1) * L.pts.length) *
          (prodNat L.pts (fun a => @countEq α o.β o.dec L.pts o.f (o.f a)) * prodCnt rest L) ^ M = _
        have ex : so + sr + (rest.length + 1) * L.pts.length =
            (so + L.pts.length) + (sr + rest.length * L.pts.length) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [ex, Nat.pow_add, Nat.mul_pow]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [e, Nat.pow_succ, Nat.mul_comm (_ ^ rest.length)]
      exact h

theorem pow_gap_gen (Y X g : Nat) (hY : 0 < Y) (hlt : Y < X) :
    2 ^ g * Y ^ (Y * g) ≤ X ^ (Y * g) := by
  have hb := bernoulli_two Y hY
  have h1 : (2 * Y ^ Y) ^ g ≤ ((Y + 1) ^ Y) ^ g := Nat.pow_le_pow_left hb _
  have h2 : ((Y + 1) ^ Y) ^ g ≤ (X ^ Y) ^ g := Nat.pow_le_pow_left (Nat.pow_le_pow_left hlt Y) _
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
  exact Nat.le_trans h1 h2

theorem le_of_two_pow_mul_le_cf {a b Y : Nat} (hY : 0 < Y) (h : 2 ^ a * Y ≤ 2 ^ b * Y) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hba | hab
  · have h1 : 2 ^ b < 2 ^ a := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hba
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
      have hp : 0 < 2 ^ b := Nat.pow_pos (by decide)
      have hq : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
      calc 2 ^ b < 2 ^ b * 2 := by omega
        _ = 2 ^ b * 1 * 2 := by rw [Nat.mul_one]
        _ ≤ 2 ^ b * 2 ^ d * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left _ hq)
    have h2 : 2 ^ b * Y < 2 ^ a * Y := Nat.mul_lt_mul_of_pos_right h1 hY
    exact absurd (Nat.lt_of_lt_of_le h2 h) (Nat.lt_irrefl _)
  · exact hab

def lhsW {α : Type} (P N : List (Obs α)) (L : Law α) : Nat :=
  L.pts.length ^ (L.pts.length * P.length) * prodCnt N L

def rhsW {α : Type} (P N : List (Obs α)) (L : Law α) : Nat :=
  L.pts.length ^ (L.pts.length * N.length) * prodCnt P L

theorem vpow_eq (W M n : Nat) : ((W ^ M) ^ W) ^ n = (W ^ (W * n)) ^ M := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem limLe_sums_iff {α : Type} (P N : List (Obs α)) (L : Law α) :
    LimLe (fun M => sumEnt P M L) (fun M => sumEnt N M L) L.pts.length ↔ lhsW P N L ≤ rhsW P N L := by
  have hW := L.hpos
  have hPc := prodCnt_pos P L
  have hNc := prodCnt_pos N L
  have hX : 0 < lhsW P N L := Nat.mul_pos (Nat.pow_pos hW) hNc
  have hY : 0 < rhsW P N L := Nat.mul_pos (Nat.pow_pos hW) hPc
  constructor
  · intro hL
    rcases Nat.lt_or_ge (rhsW P N L) (lhsW P N L) with hlt | hge
    · exfalso
      let g : Nat := (P.length + N.length) * L.pts.length + P.length * L.pts.length + 1
      let M : Nat := rhsW P N L * g
      have hMpos : 0 < M := Nat.mul_pos hY (Nat.succ_pos _)
      have hreg : Regular (fun M => sumEnt P M L - sumEnt N M L) (P.length + N.length) L.pts.length := by
        have r := regular_add _ _ _ _ _ (sumEnt_regular P L) (regular_neg _ _ _ (sumEnt_regular N L))
        intro M N' hM hN
        have := r M N' hM hN
        simp only [Int.sub_eq_add_neg] at this ⊢
        exact this
      apply not_limNonpos_of_witness _ (P.length + N.length) L.pts.length M hreg hMpos _ hL
      obtain ⟨sp, hsp, _, hp2⟩ := sumEnt_sandwich P M L hMpos
      obtain ⟨sn, hsn, hn1, _⟩ := sumEnt_sandwich N M L hMpos
      have hgap := pow_gap_gen (rhsW P N L) (lhsW P N L) g hY hlt
      rw [vpow_eq] at hp2 hn1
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
      have hC : 2 ^ sn * (2 ^ g * rhsW P N L ^ M) ≤ 2 ^ sn * lhsW P N L ^ M := Nat.mul_le_mul_left _ hgap
      have hD : 2 ^ (sn + g) * rhsW P N L ^ M ≤ 2 ^ (sp + P.length * L.pts.length) * rhsW P N L ^ M := by
        rw [Nat.pow_add, Nat.mul_assoc]
        exact Nat.le_trans hC (Nat.le_trans hA hB)
      have hE := le_of_two_pow_mul_le_cf (Nat.pow_pos hY) hD
      show ((P.length + N.length : Nat) : Int) * (L.pts.length : Int) < sumEnt P M L - sumEnt N M L
      rw [hsp, hsn]
      have e1 : ((P.length + N.length : Nat) : Int) * (L.pts.length : Int) =
          (((P.length + N.length) * L.pts.length : Nat) : Int) := by rw [Int.natCast_mul]
      rw [e1]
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
    have hC : 2 ^ (sn + N.length * L.pts.length) * lhsW P N L ^ M ≤
        2 ^ (sn + N.length * L.pts.length) * rhsW P N L ^ M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle M)
    have hD := le_of_two_pow_mul_le_cf (Nat.pow_pos hY) (Nat.le_trans hA (Nat.le_trans hB hC))
    rw [hsp, hsn]
    have e1 : ((N.length : Nat) : Int) * (L.pts.length : Int) = ((N.length * L.pts.length : Nat) : Int) := by
      rw [Int.natCast_mul]
    rw [e1]
    omega

instance limLe_sums_decidable {α : Type} (P N : List (Obs α)) (L : Law α) :
    Decidable (LimLe (fun M => sumEnt P M L) (fun M => sumEnt N M L) L.pts.length) :=
  decidable_of_iff _ (limLe_sums_iff P N L).symm

def natObs {α : Type} (f : α → Nat) : Obs α := ⟨Nat, inferInstance, f⟩

def pairObs {α : Type} (f g : α → Nat) : Obs α := ⟨Nat × Nat, inferInstance, fun a => (f a, g a)⟩

def tripleObs {α : Type} (f g h : α → Nat) : Obs α := ⟨Nat × Nat × Nat, inferInstance, fun a => (f a, g a, h a)⟩

def xorLaw : Law (Nat × Nat) := ⟨[(0, 0), (0, 1), (1, 0), (1, 1)], by decide⟩

theorem xor_three_vs_pairs :
    LimLe (fun M => sumEnt [tripleObs (fun t => t.1) (fun t => t.2) (fun t => (t.1 + t.2) % 2),
        tripleObs (fun t => t.1) (fun t => t.2) (fun t => (t.1 + t.2) % 2)] M xorLaw)
      (fun M => sumEnt [pairObs (fun t => t.1) (fun t => t.2), pairObs (fun t => t.2) (fun t => (t.1 + t.2) % 2),
        pairObs (fun t => t.1) (fun t => (t.1 + t.2) % 2)] M xorLaw) 4 :=
  (limLe_sums_iff _ _ xorLaw).mpr (by decide)

theorem xor_triple_le_two_singletons :
    LimLe (fun M => sumEnt [tripleObs (fun t => t.1) (fun t => t.2) (fun t => (t.1 + t.2) % 2)] M xorLaw)
      (fun M => sumEnt [natObs (fun t => t.1), natObs (fun t => t.2)] M xorLaw) 4 :=
  (limLe_sums_iff _ _ xorLaw).mpr (by decide)

theorem xor_strict_gap :
    ¬ LimLe (fun M => sumEnt [natObs (fun t => t.1), natObs (fun t => t.2), natObs (fun t => (t.1 + t.2) % 2)] M xorLaw)
      (fun M => sumEnt [tripleObs (fun t => t.1) (fun t => t.2) (fun t => (t.1 + t.2) % 2)] M xorLaw) 4 :=
  fun h => absurd ((limLe_sums_iff _ _ xorLaw).mp h) (by decide)

end DecisionW11
