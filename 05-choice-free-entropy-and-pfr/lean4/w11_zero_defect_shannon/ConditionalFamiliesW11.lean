-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import ShannonCompilerW11
import ZhangYeungConcreteW11
import MatusFamilyW11
import RelativizationW11
import FamilyCompilerW11
import SecondFamilyW11

namespace ConditionalFamiliesW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 ShannonCompilerW11 ZhangYeungConcreteW11
open MatusFamilyW11 RelativizationW11 FamilyCompilerW11 SecondFamilyW11

theorem family_conditional (ra rb rc : LinRow) (ha : lowOk ra = true) (hb : lowOk rb = true) (hc : lowOk rc = true)
    (hfam : ∀ s : Nat, ∀ {β : Type} (L : Law β) (b c a d : β → Nat),
      LimNonpos (fun M => famG ra rb rc s (entVec L (Yv b c a d) 4 M)) L.pts.length)
    (s : Nat) {α : Type} (L : Law α) (A B C D Z : α → Nat) :
    LimNonpos (fun M => famG ra rb rc s (fun i => entVec L (X5 A B C D Z) 5 M (i ||| 16))) L.pts.length := by
  have h := hfam s L (pz (bndZ L Z) A Z) (pz (bndZ L Z) B Z) (pz (bndZ L Z) C Z) (pz (bndZ L Z) D Z)
  exact limNonpos_mono _ _ _
    (fun M => Int.le_of_eq (famG_congr ra rb rc ha hb hc s _ _ (fun i hi hi0 => entVec_rel L A B C D Z M i hi hi0)).symm) h

theorem second_family_conditional (s : Nat) {α : Type} (L : Law α) (A B C D Z : α → Nat) :
    LimNonpos (fun M => famG nING2 nIBC nX s (fun i => entVec L (X5 A B C D Z) 5 M (i ||| 16))) L.pts.length :=
  family_conditional nING2 nIBC nX (by decide) (by decide) (by decide)
    (fun s _ L b c a d => second_family s L b c a d) s L A B C D Z

theorem first_family_conditional (s : Nat) {α : Type} (L : Law α) (A B C D Z : α → Nat) :
    LimNonpos (fun M => famG nING nIBC nX s (fun i => entVec L (X5 A B C D Z) 5 M (i ||| 16))) L.pts.length :=
  family_conditional nING nIBC nX (by decide) (by decide) (by decide)
    (fun s _ L b c a d => matus_via_family_compiler s L b c a d) s L A B C D Z

end ConditionalFamiliesW11
