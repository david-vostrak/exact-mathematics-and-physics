-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import ShannonCompilerW11
import ZhangYeungW11
import ZhangYeungConcreteW11
import MatusFamilyW11

namespace RelativizationW11

open EntropyW10 GibbsW10 FarkasTransferW10 LimitOrderW11 ShannonCompilerW11 ZhangYeungW11 ZhangYeungConcreteW11
open MatusFamilyW11

def X5 {α : Type} (A B C D Z : α → Nat) (i : Nat) (a : α) : Nat :=
  match i with
  | 0 => A a
  | 1 => B a
  | 2 => C a
  | 3 => D a
  | 4 => Z a
  | _ => 0

def pz {α : Type} (K : Nat) (f Z : α → Nat) (a : α) : Nat := f a * K + Z a

def bndZ {α : Type} (L : Law α) (Z : α → Nat) : Nat := sumNat (L.pts.map Z) + 1

theorem rel_shape {α : Type} (K : Nat) (A B C D Z : α → Nat) (i : Nat) (hi : i < 4) :
    ∃ f : α → Nat, (∀ a, Yv (pz K A Z) (pz K B Z) (pz K C Z) (pz K D Z) i a = f a * K + Z a) ∧
      (∀ a, X5 A B C D Z i a = f a) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact ⟨A, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨B, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨C, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨D, fun _ => rfl, fun _ => rfl⟩

theorem joint_rel_iff {α : Type} (K : Nat) (A B C D Z : α → Nat) (m : Nat) (hm : m < 16) (hm0 : m ≠ 0)
    (a b : α) (ha : Z a < K) (hb : Z b < K) :
    joint (Yv (pz K A Z) (pz K B Z) (pz K C Z) (pz K D Z)) m a 4 =
        joint (Yv (pz K A Z) (pz K B Z) (pz K C Z) (pz K D Z)) m b 4 ↔
      joint (X5 A B C D Z) (m ||| 16) a 5 = joint (X5 A B C D Z) (m ||| 16) b 5 := by
  rw [joint_eq_iff, joint_eq_iff]
  constructor
  · intro H
    have hZ : Z a = Z b := by
      have hw : ∃ i, i < 4 ∧ m.testBit i = true := by
        rcases mask_ne_zero_bit m hm hm0 with h | h | h | h
        · exact ⟨0, by omega, h⟩
        · exact ⟨1, by omega, h⟩
        · exact ⟨2, by omega, h⟩
        · exact ⟨3, by omega, h⟩
      obtain ⟨i, hi, hbit⟩ := hw
      obtain ⟨f, hf1, _⟩ := rel_shape K A B C D Z i hi
      have e := H i hi hbit
      rw [hf1, hf1] at e
      exact (enc_inj _ _ _ _ K ha hb e).2
    intro j hj hbit
    rcases (by omega : j < 4 ∨ j = 4) with hj4 | hj4
    · rw [bit_or16_low m hm j hj4] at hbit
      obtain ⟨f, hf1, hf2⟩ := rel_shape K A B C D Z j hj4
      have e := H j hj4 hbit
      rw [hf1, hf1] at e
      rw [hf2, hf2]
      exact (enc_inj _ _ _ _ K ha hb e).1
    · subst hj4
      exact hZ
  · intro G
    have hZ : Z a = Z b := G 4 (by omega) (bit_or16_four m hm)
    intro i hi hbit
    obtain ⟨f, hf1, hf2⟩ := rel_shape K A B C D Z i hi
    have e := G i (by omega) (by rw [bit_or16_low m hm i hi]; exact hbit)
    rw [hf2, hf2] at e
    rw [hf1, hf1, e, hZ]

theorem entVec_rel {α : Type} (L : Law α) (A B C D Z : α → Nat) (M m : Nat) (hm : m < 16) (hm0 : m ≠ 0) :
    entVec L (Yv (pz (bndZ L Z) A Z) (pz (bndZ L Z) B Z) (pz (bndZ L Z) C Z) (pz (bndZ L Z) D Z)) 4 M m =
      entVec L (X5 A B C D Z) 5 M (m ||| 16) := by
  show S M _ (fun a => joint _ m a 4) = S M _ (fun a => joint _ (m ||| 16) a 5)
  apply S_eq_of_iff
  intro a b ha hb
  have hB : ∀ u, u ∈ L.pts → Z u < bndZ L Z := by
    intro u hu
    have := le_sumNat_of_mem _ Z u hu
    show Z u < sumNat _ + 1
    omega
  exact joint_rel_iff _ A B C D Z m hm hm0 b a (hB b hb) (hB a ha)

theorem relativize (r : LinRow) (hr : ∀ t, t ∈ r → t.idx < 16 ∧ t.idx ≠ 0)
    (hvalid : ∀ {β : Type} (L : Law β) (A B C D : β → Nat),
      LimNonpos (fun M => evalRow r (entVec L (Yv A B C D) 4 M)) L.pts.length)
    {α : Type} (L : Law α) (A B C D Z : α → Nat) :
    LimNonpos (fun M => evalRow (liftRow r) (entVec L (X5 A B C D Z) 5 M)) L.pts.length := by
  have h := hvalid L (pz (bndZ L Z) A Z) (pz (bndZ L Z) B Z) (pz (bndZ L Z) C Z) (pz (bndZ L Z) D Z)
  exact limNonpos_mono _ _ _ (fun M => Int.le_of_eq (by
    rw [evalRow_liftRow]
    exact evalRow_congr r _ _ (fun t ht => (entVec_rel L A B C D Z M t.idx (hr t ht).1 (hr t ht).2).symm))) h

theorem zy_rows_low : ∀ t, t ∈ zyTarget → t.idx < 16 ∧ t.idx ≠ 0 := by decide

theorem zhang_yeung_conditional {α : Type} (L : Law α) (A B C D Z : α → Nat) :
    LimNonpos (fun M => evalRow (liftRow zyTarget) (entVec L (X5 A B C D Z) 5 M)) L.pts.length :=
  relativize zyTarget zy_rows_low (fun L A B C D => zhang_yeung_zero_defect L A B C D) L A B C D Z

theorem matus_family_conditional (s : Nat) {α : Type} (L : Law α) (A B C D Z : α → Nat) :
    LimNonpos (fun M => famV s (fun i => entVec L (X5 A B C D Z) 5 M (i ||| 16))) L.pts.length := by
  have h := matus_family s L (pz (bndZ L Z) A Z) (pz (bndZ L Z) B Z) (pz (bndZ L Z) C Z) (pz (bndZ L Z) D Z)
  exact limNonpos_mono _ _ _
    (fun M => Int.le_of_eq (famV_congr s _ _ (fun i hi hi0 => entVec_rel L A B C D Z M i hi hi0)).symm) h

end RelativizationW11
