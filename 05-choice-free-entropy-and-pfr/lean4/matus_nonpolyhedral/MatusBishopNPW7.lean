-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import MatusBishopFacetW7
import MatusRationalFacetW7

namespace MatusBishopNPW7

open MatusTangentBandW7 MatusTangentGlueW7 MatusTangentSymW7 MatusIntegerFacetW7 MatusRobustFacetW7
open MatusBishopFacetW7 MatusRationalFacetW7

structure BRow where
  row : BishopRow
  regular : ∀ M M' S : Nat, ((M' : Int) * row.z M S - (M : Int) * row.z M' S).natAbs ≤ M + M'

theorem lsum_explicit (k : Nat → Nat) :
    sumOver ms (fun S => lInd S * k S) = k 3 + k 7 + k 10 + k 11 + k 12 + k 13 + k 14 + k 15 := by
  have l1 : lInd 1 = 0 := by decide
  have l2 : lInd 2 = 0 := by decide
  have l3 : lInd 3 = 1 := by decide
  have l4 : lInd 4 = 0 := by decide
  have l5 : lInd 5 = 0 := by decide
  have l6 : lInd 6 = 0 := by decide
  have l7 : lInd 7 = 1 := by decide
  have l8 : lInd 8 = 0 := by decide
  have l9 : lInd 9 = 0 := by decide
  have l10 : lInd 10 = 1 := by decide
  have l11 : lInd 11 = 1 := by decide
  have l12 : lInd 12 = 1 := by decide
  have l13 : lInd 13 = 1 := by decide
  have l14 : lInd 14 = 1 := by decide
  have l15 : lInd 15 = 1 := by decide
  simp only [sumOver, ms, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15,
    Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
  omega

theorem tn (x : Int) : ((x.toNat : Nat) : Int) - (((-x).toNat : Nat) : Int) = x := by omega

theorem lsum_le (k : Nat → Nat) : sumOver ms (fun S => lInd S * k S) ≤ sumOver ms k := by
  rw [lsum_explicit]
  simp only [sumOver, ms]
  omega

theorem natAbs_le_left (u : Int) (b : Nat) (h : u.natAbs ≤ b) : u ≤ (b : Int) := by omega

theorem L_arith (M M0 : Nat) (x3 x7 x10 x11 x12 x13 x14 x15 y3 y7 y10 y11 y12 y13 y14 y15 : Int)
    (h3 : (M0 : Int) * x3 - (M : Int) * y3 ≤ (M : Int) + M0)
    (h7 : (M0 : Int) * x7 - (M : Int) * y7 ≤ (M : Int) + M0)
    (h10 : (M0 : Int) * x10 - (M : Int) * y10 ≤ (M : Int) + M0)
    (h11 : (M0 : Int) * x11 - (M : Int) * y11 ≤ (M : Int) + M0)
    (h12 : (M0 : Int) * x12 - (M : Int) * y12 ≤ (M : Int) + M0)
    (h13 : (M0 : Int) * x13 - (M : Int) * y13 ≤ (M : Int) + M0)
    (h14 : (M0 : Int) * x14 - (M : Int) * y14 ≤ (M : Int) + M0)
    (h15 : (M0 : Int) * x15 - (M : Int) * y15 ≤ (M : Int) + M0)
    (hlt : y3.toNat + y7.toNat + y10.toNat + y11.toNat + y12.toNat + y13.toNat + y14.toNat + y15.toNat + 8 < (-y3).toNat + (-y7).toNat + (-y10).toNat + (-y11).toNat + (-y12).toNat + (-y13).toNat + (-y14).toNat + (-y15).toNat) :
    M * ((-y3).toNat + (-y7).toNat + (-y10).toNat + (-y11).toNat + (-y12).toNat + (-y13).toNat + (-y14).toNat + (-y15).toNat - (y3.toNat + y7.toNat + y10.toNat + y11.toNat + y12.toNat + y13.toNat + y14.toNat + y15.toNat) - 8) + M0 * (x3.toNat + x7.toNat + x10.toNat + x11.toNat + x12.toNat + x13.toNat + x14.toNat + x15.toNat) ≤ M0 * ((-x3).toNat + (-x7).toNat + (-x10).toNat + (-x11).toNat + (-x12).toNat + (-x13).toNat + (-x14).toNat + (-x15).toNat) + 8 * M0 := by
  have fx3 := tn x3
  have fx7 := tn x7
  have fx10 := tn x10
  have fx11 := tn x11
  have fx12 := tn x12
  have fx13 := tn x13
  have fx14 := tn x14
  have fx15 := tn x15
  have fy3 := tn y3
  have fy7 := tn y7
  have fy10 := tn y10
  have fy11 := tn y11
  have fy12 := tn y12
  have fy13 := tn y13
  have fy14 := tn y14
  have fy15 := tn y15
  generalize x3.toNat = Px3 at *
  generalize (-x3).toNat = Nx3 at *
  generalize x7.toNat = Px7 at *
  generalize (-x7).toNat = Nx7 at *
  generalize x10.toNat = Px10 at *
  generalize (-x10).toNat = Nx10 at *
  generalize x11.toNat = Px11 at *
  generalize (-x11).toNat = Nx11 at *
  generalize x12.toNat = Px12 at *
  generalize (-x12).toNat = Nx12 at *
  generalize x13.toNat = Px13 at *
  generalize (-x13).toNat = Nx13 at *
  generalize x14.toNat = Px14 at *
  generalize (-x14).toNat = Nx14 at *
  generalize x15.toNat = Px15 at *
  generalize (-x15).toNat = Nx15 at *
  generalize y3.toNat = Py3 at *
  generalize (-y3).toNat = Ny3 at *
  generalize y7.toNat = Py7 at *
  generalize (-y7).toNat = Ny7 at *
  generalize y10.toNat = Py10 at *
  generalize (-y10).toNat = Ny10 at *
  generalize y11.toNat = Py11 at *
  generalize (-y11).toNat = Ny11 at *
  generalize y12.toNat = Py12 at *
  generalize (-y12).toNat = Ny12 at *
  generalize y13.toNat = Py13 at *
  generalize (-y13).toNat = Ny13 at *
  generalize y14.toNat = Py14 at *
  generalize (-y14).toNat = Ny14 at *
  generalize y15.toNat = Py15 at *
  generalize (-y15).toNat = Ny15 at *
  have sx : (((Px3 + Px7 + Px10 + Px11 + Px12 + Px13 + Px14 + Px15) : Nat) : Int) - (((Nx3 + Nx7 + Nx10 + Nx11 + Nx12 + Nx13 + Nx14 + Nx15) : Nat) : Int) = x3 + x7 + x10 + x11 + x12 + x13 + x14 + x15 := by omega
  have sy : (((Py3 + Py7 + Py10 + Py11 + Py12 + Py13 + Py14 + Py15) : Nat) : Int) - (((Ny3 + Ny7 + Ny10 + Ny11 + Ny12 + Ny13 + Ny14 + Ny15) : Nat) : Int) = y3 + y7 + y10 + y11 + y12 + y13 + y14 + y15 := by omega
  generalize hp : (Ny3 + Ny7 + Ny10 + Ny11 + Ny12 + Ny13 + Ny14 + Ny15) - (Py3 + Py7 + Py10 + Py11 + Py12 + Py13 + Py14 + Py15) - 8 = p
  have hpI : (p : Int) = -(y3 + y7 + y10 + y11 + y12 + y13 + y14 + y15) - 8 := by omega
  have e1 : ((M * p : Nat) : Int) = -((M : Int) * y3 + (M : Int) * y7 + (M : Int) * y10 + (M : Int) * y11 + (M : Int) * y12 + (M : Int) * y13 + (M : Int) * y14 + (M : Int) * y15) - 8 * (M : Int) := by
    rw [Int.natCast_mul, hpI]
    simp only [Int.mul_sub, Int.mul_neg, Int.mul_add]
    omega
  have e2 : ((M0 * (Px3 + Px7 + Px10 + Px11 + Px12 + Px13 + Px14 + Px15) : Nat) : Int) - ((M0 * (Nx3 + Nx7 + Nx10 + Nx11 + Nx12 + Nx13 + Nx14 + Nx15) : Nat) : Int) = (M0 : Int) * x3 + (M0 : Int) * x7 + (M0 : Int) * x10 + (M0 : Int) * x11 + (M0 : Int) * x12 + (M0 : Int) * x13 + (M0 : Int) * x14 + (M0 : Int) * x15 := by
    rw [Int.natCast_mul, Int.natCast_mul, ← Int.mul_sub, sx]
    simp only [Int.mul_add]
  omega

theorem L_lower (a : BRow) (hnot : ¬ negOnL a.row) (M0 : Nat) :
    a.row.seq.ln M0 ≤ a.row.seq.lp M0 + 8 := by
  apply Nat.le_of_not_lt
  intro hlt
  apply hnot
  refine ⟨a.row.seq.ln M0 - a.row.seq.lp M0 - 8, M0, by omega, fun M => ?_⟩
  unfold RowSeq.lp RowSeq.ln BishopRow.seq at *
  dsimp only at *
  rw [lsum_explicit, lsum_explicit] at *
  rw [lsum_explicit, lsum_explicit]
  exact L_arith M M0 (a.row.z M 3) (a.row.z M 7) (a.row.z M 10) (a.row.z M 11) (a.row.z M 12) (a.row.z M 13) (a.row.z M 14) (a.row.z M 15) (a.row.z M0 3) (a.row.z M0 7) (a.row.z M0 10) (a.row.z M0 11) (a.row.z M0 12) (a.row.z M0 13) (a.row.z M0 14) (a.row.z M0 15)
    (natAbs_le_left _ _ (a.regular M M0 3)) (natAbs_le_left _ _ (a.regular M M0 7)) (natAbs_le_left _ _ (a.regular M M0 10)) (natAbs_le_left _ _ (a.regular M M0 11)) (natAbs_le_left _ _ (a.regular M M0 12)) (natAbs_le_left _ _ (a.regular M M0 13)) (natAbs_le_left _ _ (a.regular M M0 14)) (natAbs_le_left _ _ (a.regular M M0 15)) hlt

def h0Lower (a : BRow) (C M : Nat) : Prop :=
  27 ^ a.row.seq.sn M * 4 ^ a.row.seq.wp M ≤ 2 ^ (3 * C) * (27 ^ a.row.seq.sp M * 4 ^ a.row.seq.wn M)

def posWit (a : BRow) (p r M : Nat) : Prop :=
  27 ^ (r * a.row.seq.sn M) * 4 ^ (r * a.row.seq.wp M) * 2 ^ (M * p) ≤
    2 ^ (96 * r) * (27 ^ (r * a.row.seq.sp M) * 4 ^ (r * a.row.seq.wn M))

def rayBand (a : BRow) (q C M : Nat) : Prop :=
  27 ^ (q * a.row.seq.sn M) * 4 ^ (q * a.row.seq.wp M) * 8 ^ a.row.seq.ln M ≤
    2 ^ (3 * q * C) * (27 ^ (q * a.row.seq.sp M) * 4 ^ (q * a.row.seq.wn M) * 8 ^ a.row.seq.lp M)

theorem pow_band (X Y : Nat) (c q : Nat) (h : X ≤ 2 ^ c * Y) : X ^ q ≤ 2 ^ (c * q) * Y ^ q := by
  have := Nat.pow_le_pow_left h q
  rw [Nat.mul_pow, ← Nat.pow_mul] at this
  exact this

theorem active_band (a : BRow) (hnot : ¬ negOnL a.row) (C q M : Nat) (hq : 1 ≤ q) (h0 : h0Lower a C M) :
    rayBand a q (C + 8) M := by
  unfold h0Lower at h0
  unfold rayBand
  have hL := L_lower a hnot M
  generalize a.row.seq.sn M = sn at *
  generalize a.row.seq.sp M = sp at *
  generalize a.row.seq.wn M = wn at *
  generalize a.row.seq.wp M = wp at *
  generalize a.row.seq.ln M = ln at *
  generalize a.row.seq.lp M = lp at *
  have hq' := pow_band _ _ (3 * C) q h0
  simp only [Nat.mul_pow, ← Nat.pow_mul] at hq'
  have h8 : 8 ^ ln ≤ 2 ^ 24 * 8 ^ lp := by
    calc 8 ^ ln ≤ 8 ^ (lp + 8) := Nat.pow_le_pow_right (by decide) hL
      _ = 2 ^ 24 * 8 ^ lp := by rw [Nat.pow_add, Nat.mul_comm]
  have hc : 2 ^ (3 * C * q) * 2 ^ 24 ≤ 2 ^ (3 * q * (C + 8)) := by
    rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have : 3 * C * q = 3 * q * C := by
      rw [Nat.mul_assoc, Nat.mul_comm C q, ← Nat.mul_assoc]
    rw [this, Nat.mul_add]
    have : 24 ≤ 3 * q * 8 := by
      have := Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 3 hq)
      omega
    omega
  calc 27 ^ (q * sn) * 4 ^ (q * wp) * 8 ^ ln
      = 27 ^ (sn * q) * 4 ^ (wp * q) * 8 ^ ln := by rw [Nat.mul_comm q sn, Nat.mul_comm q wp]
    _ ≤ (2 ^ (3 * C * q) * (27 ^ (sp * q) * 4 ^ (wn * q))) * (2 ^ 24 * 8 ^ lp) := Nat.mul_le_mul hq' h8
    _ = (2 ^ (3 * C * q) * 2 ^ 24) * (27 ^ (sp * q) * 4 ^ (wn * q) * 8 ^ lp) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ 2 ^ (3 * q * (C + 8)) * (27 ^ (sp * q) * 4 ^ (wn * q) * 8 ^ lp) := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (3 * q * (C + 8)) * (27 ^ (q * sp) * 4 ^ (q * wn) * 8 ^ lp) := by
        rw [Nat.mul_comm sp q, Nat.mul_comm wn q]

theorem ln_bound (a : BRow) (M : Nat) : a.row.seq.ln M ≤ M * a.row.A + 15 := by
  have h1 : a.row.seq.ln M ≤ a.row.seq.sn M := lsum_le _
  have h2 := sum_parts a.row M
  have h3 := a.row.bound M
  omega

theorem inactive_band (a : BRow) (p r k M : Nat) (hp : 1 ≤ p) (hr : 1 ≤ r) (hk1 : 1 ≤ k)
    (hk : 3 * a.row.A ≤ k) (hw : posWit a p r M) : rayBand a (r * k) 47 M := by
  unfold posWit at hw
  unfold rayBand
  have hln := ln_bound a M
  generalize a.row.A = A at *
  generalize a.row.seq.sn M = sn at *
  generalize a.row.seq.sp M = sp at *
  generalize a.row.seq.wn M = wn at *
  generalize a.row.seq.wp M = wp at *
  generalize a.row.seq.ln M = ln at *
  generalize a.row.seq.lp M = lp at *
  have hk' := Nat.pow_le_pow_left hw k
  simp only [Nat.mul_pow, ← Nat.pow_mul] at hk'
  have e1 : ∀ x : Nat, r * x * k = r * k * x := fun x => by
    rw [Nat.mul_assoc, Nat.mul_comm x k, ← Nat.mul_assoc]
  rw [e1 sn, e1 wp, e1 sp, e1 wn] at hk'
  generalize hX : 27 ^ (r * k * sn) * 4 ^ (r * k * wp) = X at *
  generalize hY : 27 ^ (r * k * sp) * 4 ^ (r * k * wn) = Y at *
  have h8 : 8 ^ ln ≤ 2 ^ (3 * (M * A) + 45) * 8 ^ lp := by
    have : 8 ^ ln ≤ 8 ^ (M * A + 15) := Nat.pow_le_pow_right (by decide) hln
    have e : 8 ^ (M * A + 15) = 2 ^ (3 * (M * A) + 45) := by
      rw [show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.pow_mul]
      congr 1
    calc 8 ^ ln ≤ 2 ^ (3 * (M * A) + 45) := by rw [← e]; exact this
      _ = 2 ^ (3 * (M * A) + 45) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (3 * (M * A) + 45) * 8 ^ lp := Nat.mul_le_mul_left _ (ppos _ _ (by decide))
  have hMA : 3 * (M * A) ≤ M * p * k := by
    have h1 : 3 * (M * A) = M * (3 * A) := by
      rw [Nat.mul_left_comm]
    have h2 : M * (3 * A) ≤ M * k := Nat.mul_le_mul_left M hk
    have h3 : M * k ≤ M * p * k := by
      rw [Nat.mul_assoc, Nat.mul_comm p k, ← Nat.mul_assoc]
      calc M * k = M * k * 1 := (Nat.mul_one _).symm
        _ ≤ M * k * p := Nat.mul_le_mul_left _ hp
    omega
  have hrk : 1 ≤ r * k := Nat.mul_le_mul hr hk1
  have big : X * 8 ^ ln * 2 ^ (M * p * k) ≤ (2 ^ (3 * (r * k) * 47) * (Y * 8 ^ lp)) * 2 ^ (M * p * k) := by
    calc X * 8 ^ ln * 2 ^ (M * p * k) = (X * 2 ^ (M * p * k)) * 8 ^ ln := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (2 ^ (96 * r * k) * Y) * (2 ^ (3 * (M * A) + 45) * 8 ^ lp) := Nat.mul_le_mul hk' h8
      _ = (2 ^ (96 * r * k + 45) * (Y * 8 ^ lp)) * 2 ^ (3 * (M * A)) := by
          rw [Nat.pow_add, Nat.pow_add]
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (2 ^ (96 * r * k + 45) * (Y * 8 ^ lp)) * 2 ^ (M * p * k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hMA)
      _ ≤ (2 ^ (3 * (r * k) * 47) * (Y * 8 ^ lp)) * 2 ^ (M * p * k) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          apply Nat.pow_le_pow_right (by decide)
          have e2 : 96 * r * k = 96 * (r * k) := Nat.mul_assoc 96 r k
          have e3 : 3 * (r * k) * 47 = 141 * (r * k) := by
            rw [Nat.mul_comm (3 * (r * k)) 47, ← Nat.mul_assoc]
          omega
  have := Nat.le_of_mul_le_mul_right big (ppos _ _ (by decide))
  calc X * 8 ^ ln ≤ 2 ^ (3 * (r * k) * 47) * (Y * 8 ^ lp) := this
    _ = 2 ^ (3 * (r * k) * 47) * (Y * 8 ^ lp) := rfl

structure ActiveRow where
  a : BRow
  C : Nat
  orth : orthH0 a.row
  nonneg : ∀ m, 1 ≤ m → nonnegOn a.row m
  lower : ∀ M, h0Lower a C M

structure InactiveRow where
  a : BRow
  p : Nat
  r : Nat
  hp : 1 ≤ p
  hr : 1 ≤ r
  wit : ∀ M, posWit a p r M

def prodR : List InactiveRow → Nat
  | [] => 1
  | x :: xs => x.r * prodR xs

def sumA : List InactiveRow → Nat
  | [] => 0
  | x :: xs => x.a.row.A + sumA xs

theorem prodR_pos : ∀ l : List InactiveRow, 1 ≤ prodR l
  | [] => Nat.le_refl 1
  | x :: xs => Nat.mul_le_mul x.hr (prodR_pos xs)

theorem prodR_split : ∀ (l : List InactiveRow) (x : InactiveRow), x ∈ l →
    ∃ rest, prodR l = x.r * rest ∧ 1 ≤ rest
  | [], _, h => absurd h (List.not_mem_nil)
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with he | hm
    · subst he
      exact ⟨prodR ys, rfl, prodR_pos ys⟩
    · obtain ⟨rest, e, hpos⟩ := prodR_split ys x hm
      refine ⟨y.r * rest, ?_, Nat.mul_le_mul y.hr hpos⟩
      show y.r * prodR ys = x.r * (y.r * rest)
      rw [e, Nat.mul_left_comm]

theorem sumA_ge : ∀ (l : List InactiveRow) (x : InactiveRow), x ∈ l → x.a.row.A ≤ sumA l
  | [], _, h => absurd h (List.not_mem_nil)
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with he | hm
    · subst he
      show x.a.row.A ≤ x.a.row.A + sumA ys
      omega
    · have := sumA_ge ys x hm
      show x.a.row.A ≤ y.a.row.A + sumA ys
      omega

theorem one_le_mul (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have h := Nat.mul_le_mul ha hb
  rwa [Nat.one_mul] at h

theorem no_finite_bishop_description (act : List ActiveRow) (ina : List InactiveRow) :
    ∃ q, 1 ≤ q ∧ (∀ x, x ∈ act → ∀ M, rayBand x.a q (x.C + 8) M) ∧
      (∀ x, x ∈ ina → ∀ M, rayBand x.a q 47 M) ∧ ¬ rayNonneg 0 2 (-((q : Int) + 1)) q := by
  refine ⟨prodR ina * (3 * sumA ina + 1), ?_, ?_, ?_, e_member_fails _⟩
  · exact one_le_mul _ _ (prodR_pos ina) (Nat.le_add_left 1 _)
  · intro x _ M
    have hnot := bishop_corollary_R x.a.row x.orth x.nonneg
    exact active_band x.a hnot x.C _ M (one_le_mul _ _ (prodR_pos ina) (Nat.le_add_left 1 _)) (x.lower M)
  · intro x hx M
    obtain ⟨rest, e, hrest⟩ := prodR_split ina x hx
    have hA := sumA_ge ina x hx
    rw [e, Nat.mul_assoc]
    apply inactive_band x.a x.p x.r (rest * (3 * sumA ina + 1)) M x.hp x.hr
    · exact one_le_mul _ _ hrest (Nat.le_add_left 1 _)
    · calc 3 * x.a.row.A ≤ 3 * sumA ina + 1 := by omega
        _ = 1 * (3 * sumA ina + 1) := (Nat.one_mul _).symm
        _ ≤ rest * (3 * sumA ina + 1) := Nat.mul_le_mul_right _ hrest
    · exact x.wit M

def eVal (s : Nat) (v : Nat → Int) : Int := -(MatusTangentCurveW7.famV s v)

theorem e_member_E_data (s : Nat) :
    eVal s MatusTangentCurveW7.uv = 0 ∧ eVal s MatusTangentCurveW7.wv = 2 ∧
      eVal s MatusTangentCurveW7.lv = -((s : Int) + 1) := by
  obtain ⟨h1, h2, h3⟩ := e_member_data s
  unfold eVal
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem e_member_fails_E_data (q : Nat) :
    ¬ rayNonneg (eVal q MatusTangentCurveW7.uv) (eVal q MatusTangentCurveW7.wv) (eVal q MatusTangentCurveW7.lv) q := by
  obtain ⟨h1, h2, h3⟩ := e_member_E_data q
  rw [h1, h2, h3]
  exact e_member_fails q

end MatusBishopNPW7
