-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import ShannonLimitW11
import FarkasLimitW11

namespace ShannonCompilerW11

open FlogW10 GibbsW10 EntropyW10 FarkasTransferW10 LimitOrderW11 ShannonLimitW11 FarkasLimitW11

def joint {α : Type} (X : Nat → α → Nat) (mask : Nat) (a : α) : Nat → List Nat
  | 0 => []
  | k + 1 => cond (mask.testBit k) (X k a) 0 :: joint X mask a k

theorem joint_eq_iff {α : Type} (X : Nat → α → Nat) (mask : Nat) (a b : α) (n : Nat) :
    joint X mask a n = joint X mask b n ↔ ∀ i, i < n → mask.testBit i = true → X i a = X i b := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
    · intro _; rfl
  | succ k ih =>
    show cond (mask.testBit k) (X k a) 0 :: joint X mask a k = cond (mask.testBit k) (X k b) 0 :: joint X mask b k ↔ _
    rw [List.cons.injEq]
    constructor
    · intro h i hi hb
      rcases Nat.lt_or_ge i k with hik | hik
      · exact (ih.mp h.2) i hik hb
      · have hik' : i = k := by omega
        subst hik'
        have h1 := h.1
        rw [hb] at h1
        exact h1
    · intro h
      refine ⟨?_, ih.mpr (fun i hi hb => h i (by omega) hb)⟩
      cases hb : mask.testBit k with
      | false => rfl
      | true => exact congrArg (fun x => cond true x 0) (h k (by omega) hb)

theorem joint_and_left {α : Type} (X : Nat → α → Nat) (A B : Nat) (a b : α) (n : Nat)
    (h : joint X A a n = joint X A b n) : joint X (A &&& B) a n = joint X (A &&& B) b n := by
  refine (joint_eq_iff X (A &&& B) a b n).mpr (fun i hi hb => ?_)
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  exact (joint_eq_iff X A a b n).mp h i hi hb.1

theorem joint_and_right {α : Type} (X : Nat → α → Nat) (A B : Nat) (a b : α) (n : Nat)
    (h : joint X B a n = joint X B b n) : joint X (A &&& B) a n = joint X (A &&& B) b n := by
  refine (joint_eq_iff X (A &&& B) a b n).mpr (fun i hi hb => ?_)
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  exact (joint_eq_iff X B a b n).mp h i hi hb.2

theorem joint_or_iff {α : Type} (X : Nat → α → Nat) (A B : Nat) (a b : α) (n : Nat) :
    (joint X A a n = joint X A b n ∧ joint X B a n = joint X B b n) ↔
      joint X (A ||| B) a n = joint X (A ||| B) b n := by
  constructor
  · intro h
    refine (joint_eq_iff X (A ||| B) a b n).mpr (fun i hi hb => ?_)
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hA | hB
    · exact (joint_eq_iff X A a b n).mp h.1 i hi hA
    · exact (joint_eq_iff X B a b n).mp h.2 i hi hB
  · intro h
    have hh := (joint_eq_iff X (A ||| B) a b n).mp h
    refine ⟨(joint_eq_iff X A a b n).mpr (fun i hi hA => hh i hi ?_),
      (joint_eq_iff X B a b n).mpr (fun i hi hB => hh i hi ?_)⟩
    · rw [Nat.testBit_or, hA]; rfl
    · rw [Nat.testBit_or, hB, Bool.or_true]

inductive ElemRow where
  | submod (A B : Nat)
  | mono (A B : Nat)
  | nonneg (A : Nat)

def ElemRow.row : ElemRow → LinRow
  | .submod A B => [⟨A ||| B, 1⟩, ⟨A &&& B, 1⟩, ⟨A, -1⟩, ⟨B, -1⟩]
  | .mono A B => [⟨A, 1⟩, ⟨A ||| B, -1⟩]
  | .nonneg A => [⟨A, -1⟩]

def entVec {α : Type} (L : Law α) (X : Nat → α → Nat) (n M : Nat) : Nat → Int :=
  fun mask => S M L (fun a => joint X mask a n)

theorem elem_band {α : Type} (e : ElemRow) (L : Law α) (X : Nat → α → Nat) (n M : Nat) (hM : 0 < M) :
    evalRow e.row (entVec L X n M) ≤ ((2 : Nat) : Int) * (L.pts.length : Int) := by
  have hW : 0 ≤ (L.pts.length : Int) := Int.natCast_nonneg _
  have e2 : ((2 : Nat) : Int) = 2 := rfl
  rw [e2]
  cases e with
  | submod A B =>
    show 1 * S M L (fun a => joint X (A ||| B) a n) + (1 * S M L (fun a => joint X (A &&& B) a n) +
      (-1 * S M L (fun a => joint X A a n) + (-1 * S M L (fun a => joint X B a n) + 0))) ≤ 2 * (L.pts.length : Int)
    have hs := submod_band M L (fun a => joint X A a n) (fun a => joint X (A &&& B) a n)
      (fun a => joint X B a n) hM
    have h1 : S M L (fun a => (joint X A a n, joint X (A &&& B) a n)) = S M L (fun a => joint X A a n) :=
      S_eq_of_iff M L _ _ (fun a b _ _ =>
        ⟨fun h => (Prod.mk.inj h).1, fun h => Prod.ext h (joint_and_left X A B b a n h)⟩)
    have h2 : S M L (fun a => (joint X (A &&& B) a n, joint X B a n)) = S M L (fun a => joint X B a n) :=
      S_eq_of_iff M L _ _ (fun a b _ _ =>
        ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (joint_and_right X A B b a n h) h⟩)
    have h3 : S M L (fun a => (joint X A a n, joint X (A &&& B) a n, joint X B a n)) =
        S M L (fun a => joint X (A ||| B) a n) :=
      S_eq_of_iff M L _ _ (fun a b _ _ =>
        ⟨fun h => (joint_or_iff X A B b a n).mp ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩,
         fun h => by
           have hab := (joint_or_iff X A B b a n).mpr h
           exact Prod.ext hab.1 (Prod.ext (joint_and_left X A B b a n hab.1) hab.2)⟩)
    rw [h1, h2, h3] at hs
    omega
  | mono A B =>
    show 1 * S M L (fun a => joint X A a n) + (-1 * S M L (fun a => joint X (A ||| B) a n) + 0) ≤
      2 * (L.pts.length : Int)
    have hm := S_mono_pair M L (fun a => joint X A a n) (fun a => joint X B a n) hM
    have h1 : S M L (fun a => (joint X A a n, joint X B a n)) = S M L (fun a => joint X (A ||| B) a n) :=
      S_eq_of_iff M L _ _ (fun a b _ _ =>
        ⟨fun h => (joint_or_iff X A B b a n).mp ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩,
         fun h => by
           have hab := (joint_or_iff X A B b a n).mpr h
           exact Prod.ext hab.1 hab.2⟩)
    rw [h1] at hm
    omega
  | nonneg A =>
    show -1 * S M L (fun a => joint X A a n) + 0 ≤ 2 * (L.pts.length : Int)
    have := S_nonneg M L (fun a => joint X A a n) hM
    omega

def certRows (elems : List (Int × ElemRow)) : List SlackedUbRow :=
  elems.map (fun p => ⟨p.1, 2, p.2.row⟩)

theorem shannon_compiler (target : LinRow) (elems : List (Int × ElemRow))
    (hcert : verifySlackedFarkas target (certRows elems) [] = true)
    {α : Type} (L : Law α) (X : Nat → α → Nat) (n : Nat) :
    LimNonpos (fun M => evalRow target (entVec L X n M)) L.pts.length :=
  farkas_limit_compiler target (certRows elems) [] (fun M => entVec L X n M) L.pts.length hcert
    (fun r hr => by
      rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
      exact limNonpos_of_band _ 2 L.pts.length (fun M hM => elem_band p.2 L X n M hM))
    (fun r hr => by cases hr)

theorem shannon_compiler_band (target : LinRow) (elems : List (Int × ElemRow))
    (hcert : verifySlackedFarkas target (certRows elems) [] = true)
    {α : Type} (L : Law α) (X : Nat → α → Nat) (n M : Nat) (hM : 0 < M) :
    evalRow target (entVec L X n M) ≤ totalWeightedSlack (certRows elems) * (L.pts.length : Int) :=
  farkas_transfer_general target (certRows elems) [] (entVec L X n M) (L.pts.length : Int) hcert
    (fun r hr => by
      rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
      exact elem_band p.2 L X n M hM)
    (fun r hr => by cases hr)

def han3Target : LinRow := [⟨7, 2⟩, ⟨3, -1⟩, ⟨5, -1⟩, ⟨6, -1⟩]

def han3Cert : List (Int × ElemRow) := [(1, .submod 5 6), (1, .submod 3 4), (1, .nonneg 0)]

theorem han3_cert_ok : verifySlackedFarkas han3Target (certRows han3Cert) [] = true := by decide

theorem limit_han3_generic {α : Type} (L : Law α) (X : Nat → α → Nat) :
    LimNonpos (fun M => evalRow han3Target (entVec L X 3 M)) L.pts.length :=
  shannon_compiler han3Target han3Cert han3_cert_ok L X 3

def han3TargetBad : LinRow := [⟨7, 3⟩, ⟨3, -1⟩, ⟨5, -1⟩, ⟨6, -1⟩]

theorem han3_bad_cert_rejected : verifySlackedFarkas han3TargetBad (certRows han3Cert) [] = false := by decide

def condMICert : List (Int × ElemRow) := [(1, .submod 5 6)]

theorem limit_cond_mutual_info_nonneg {α : Type} (L : Law α) (X : Nat → α → Nat) :
    LimNonpos (fun M => evalRow [⟨7, 1⟩, ⟨4, 1⟩, ⟨5, -1⟩, ⟨6, -1⟩] (entVec L X 3 M)) L.pts.length :=
  shannon_compiler _ condMICert (by decide) L X 3

end ShannonCompilerW11
