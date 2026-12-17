-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import LimitOrderW11
import ShannonCompilerW11
import ZhangYeungConcreteW11
import MatusFamilyW11
import MatusWitnessW11
import FamilyCompilerW11

namespace SecondFamilyW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 ShannonCompilerW11 ZhangYeungConcreteW11
open MatusFamilyW11 MatusWitnessW11 FamilyCompilerW11

def nING2 : LinRow := [⟨1, 1⟩, ⟨2, 1⟩, ⟨3, -1⟩, ⟨5, -1⟩, ⟨6, -1⟩, ⟨7, 1⟩, ⟨9, -1⟩, ⟨10, -1⟩, ⟨11, 1⟩, ⟨12, 1⟩]

def gq0Elems : List (Nat × ElemRow) := [(1, .submod 25 26), (1, .submod 20 24)]
def gq0Copy : List (Nat × Nat) := [(1, 0), (1, 2), (1, 5), (1, 7)]
def gq1Elems : List (Nat × ElemRow) :=
  [(1, .submod 15 30), (1, .submod 14 28), (1, .submod 7 19), (1, .submod 15 27), (1, .submod 9 17), (1, .submod 10 18)]
def gq1Copy : List (Nat × Nat) := [(1, 0), (1, 2), (2, 7), (2, 8)]
def gq2Elems : List (Nat × ElemRow) := [(1, .submod 5 17), (1, .submod 6 18), (2, .submod 15 23)]
def gq2Copy : List (Nat × Nat) := [(2, 8)]

theorem g0_cert : verifySlackedFarkas (gq0 nING2 nIBC) (stepRows gq0Elems gq0Copy) [] = true := by decide
theorem g1_cert : verifySlackedFarkas (gq1 nING2 nX) (stepRows gq1Elems gq1Copy) [] = true := by decide
theorem g2_cert : verifySlackedFarkas (gq2 nX) (stepRows gq2Elems gq2Copy) [] = true := by decide

theorem second_family (s : Nat) {α : Type} (L : Law α) (b c a d : α → Nat) :
    LimNonpos (fun M => famG nING2 nIBC nX s (entVec L (Yv b c a d) 4 M)) L.pts.length :=
  family_compiler nING2 nIBC nX (by decide) (by decide) (by decide)
    (fun L A B C D => shannon_compiler nIBC [(1, .submod 5 6)] (by decide) L (Yv A B C D) 4)
    gq0Elems gq1Elems gq2Elems gq0Copy gq1Copy gq2Copy g0_cert g1_cert g2_cert s L b c a d

def wP (m : Nat) : Int := [0, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 4, 4, 4, 4].getD m 0
def wQ (m : Nat) : Int := [0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1].getD m 0
def wG (m : Nat) : Int := [0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1].getD m 0

def comb2 (a b c : Int) (m : Nat) : Int := a * wP m + b * wQ m + c * wG m

theorem evalRow_comb2 (r : LinRow) (a b c : Int) :
    evalRow r (comb2 a b c) = a * evalRow r wP + b * evalRow r wQ + c * evalRow r wG := by
  induction r with
  | nil => show (0 : Int) = a * 0 + b * 0 + c * 0; simp only [Int.mul_zero, Int.add_zero]
  | cons t rest ih =>
    show t.coeff * (a * wP t.idx + b * wQ t.idx + c * wG t.idx) + evalRow rest (comb2 a b c) =
      a * (t.coeff * wP t.idx + evalRow rest wP) + b * (t.coeff * wQ t.idx + evalRow rest wQ) +
        c * (t.coeff * wG t.idx + evalRow rest wG)
    rw [ih]
    simp only [Int.mul_add]
    rw [Int.mul_left_comm t.coeff a, Int.mul_left_comm t.coeff b, Int.mul_left_comm t.coeff c]
    omega

theorem shannon_parts2 : (∀ e, e ∈ elems4 → evalRow e.row wP ≤ 0) ∧ (∀ e, e ∈ elems4 → evalRow e.row wQ ≤ 0) ∧
    (∀ e, e ∈ elems4 → evalRow e.row wG ≤ 0) := by decide

theorem comb2_poly (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : IsPoly (comb2 a b c) := by
  refine ⟨fun e he => ?_, ?_⟩
  · rw [evalRow_comb2]
    have h1 := Int.mul_nonpos_of_nonneg_of_nonpos ha (shannon_parts2.1 e he)
    have h2 := Int.mul_nonpos_of_nonneg_of_nonpos hb (shannon_parts2.2.1 e he)
    have h3 := Int.mul_nonpos_of_nonneg_of_nonpos hc (shannon_parts2.2.2 e he)
    omega
  · show a * 0 + b * 0 + c * 0 = 0
    simp only [Int.mul_zero, Int.add_zero]

theorem part_values2 : evalRow nING2 wP = 1 ∧ evalRow nING2 wQ = 0 ∧ evalRow nING2 wG = 0 ∧
    evalRow nIBC wP = 0 ∧ evalRow nIBC wQ = -1 ∧ evalRow nIBC wG = 0 ∧
    evalRow nX wP = 0 ∧ evalRow nX wQ = 0 ∧ evalRow nX wG = -1 := by decide

theorem famG_comb2 (s : Nat) (a b c : Int) :
    2 * famG nING2 nIBC nX s (comb2 a b c) = 2 * ((s : Int) * a) - 2 * b - c * ((s : Int) * (s : Int) + (s : Int)) := by
  unfold famG
  rw [evalRow_comb2, evalRow_comb2, evalRow_comb2]
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := part_values2
  rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, ← two_tri s]
  generalize (s : Int) = S
  generalize (tri s : Int) = T
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_neg, Int.mul_add]
  rw [Int.mul_comm c (2 * T), Int.mul_assoc 2 T c]
  omega

theorem second_finite_subfamilies_do_not_suffice (n : Nat) :
    ∃ v : Nat → Int, IsPoly v ∧ (∀ s, s ≤ n → famG nING2 nIBC nX s v ≤ 0) ∧ 0 < famG nING2 nIBC nX (n + 1) v := by
  refine ⟨comb2 1 (n : Int) 0, comb2_poly _ _ _ (by omega) (by omega) (by omega), fun s hs => ?_, ?_⟩
  · have h := famG_comb2 s 1 (n : Int) 0
    simp only [Int.zero_mul, Int.sub_zero, Int.mul_one] at h
    omega
  · have h := famG_comb2 (n + 1) 1 (n : Int) 0
    simp only [Int.zero_mul, Int.sub_zero, Int.mul_one] at h
    omega

theorem second_member_irredundant (n : Nat) (hn : 1 ≤ n) :
    ∃ v : Nat → Int, IsPoly v ∧ (∀ s, s ≠ n → famG nING2 nIBC nX s v ≤ 0) ∧ 0 < famG nING2 nIBC nX n v := by
  have h1 : (1 : Int) ≤ (n : Int) := by omega
  have h2 : 1 * (n : Int) ≤ (n : Int) * (n : Int) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have key : ∀ s : Nat, famG nING2 nIBC nX s (comb2 (2 * (n : Int) + 1) ((n : Int) * (n : Int) - 1) 2) =
      1 - ((s : Int) - (n : Int)) * ((s : Int) - (n : Int)) := by
    intro s
    have h := famG_comb2 s (2 * (n : Int) + 1) ((n : Int) * (n : Int) - 1) 2
    generalize famG nING2 nIBC nX s (comb2 (2 * (n : Int) + 1) ((n : Int) * (n : Int) - 1) 2) = F at h ⊢
    generalize (s : Int) = S at h ⊢
    generalize (n : Int) = N at h ⊢
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one] at h ⊢
    rw [Int.mul_left_comm S 2 N] at h
    rw [Int.mul_comm N S]
    omega
  refine ⟨comb2 (2 * (n : Int) + 1) ((n : Int) * (n : Int) - 1) 2, comb2_poly _ _ _ (by omega) (by omega) (by omega),
    fun s hs => ?_, ?_⟩
  · rw [key]
    have hd : (s : Int) - (n : Int) ≠ 0 := by omega
    have := sq_ge_one _ hd
    omega
  · rw [key, Int.sub_self, Int.mul_zero, Int.sub_zero]
    decide

end SecondFamilyW11
