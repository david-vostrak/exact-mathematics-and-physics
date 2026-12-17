-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import ShannonCompilerW11
import ZhangYeungConcreteW11
import MatusFamilyW11
import FamilyCompilerW11
import SecondFamilyW11

namespace FamilyIdentitiesW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 ShannonCompilerW11 ZhangYeungConcreteW11
open MatusFamilyW11 FamilyCompilerW11 SecondFamilyW11

def dfz5W : LinRow := [⟨1, 5⟩, ⟨2, 3⟩, ⟨3, -8⟩, ⟨4, 3⟩, ⟨5, -6⟩, ⟨6, -6⟩, ⟨7, 9⟩, ⟨9, -2⟩, ⟨10, 2⟩, ⟨12, -2⟩, ⟨13, 2⟩]
def dfz2W : LinRow := [⟨1, 5⟩, ⟨2, 5⟩, ⟨3, -8⟩, ⟨4, 1⟩, ⟨5, -6⟩, ⟨6, -6⟩, ⟨7, 9⟩, ⟨9, -2⟩, ⟨10, -2⟩, ⟨11, 2⟩, ⟨12, 2⟩]
def zy2W : LinRow := [⟨1, 2⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨4, 1⟩, ⟨5, -3⟩, ⟨6, -3⟩, ⟨7, 4⟩, ⟨9, -1⟩, ⟨10, -1⟩, ⟨11, 1⟩, ⟨12, 1⟩]
def zyW : LinRow := [⟨1, 2⟩, ⟨2, 1⟩, ⟨3, -3⟩, ⟨4, 2⟩, ⟨5, -3⟩, ⟨6, -3⟩, ⟨7, 4⟩, ⟨9, -1⟩, ⟨10, 1⟩, ⟨12, -1⟩, ⟨13, 1⟩]

theorem tri_one : (tri 1 : Int) = 1 := rfl
theorem tri_two : (tri 2 : Int) = 3 := rfl

theorem first_member_is_zy (v : Nat → Int) : famV 1 v = evalRow zyW v := by
  unfold famV
  rw [tri_one]
  simp only [evalRow, nING, nIBC, nX, zyW]
  omega

theorem second_family_first_member_is_zy (v : Nat → Int) : famG nING2 nIBC nX 1 v = evalRow zy2W v := by
  unfold famG
  rw [tri_one]
  simp only [evalRow, nING2, nIBC, nX, zy2W]
  omega

theorem matus_two_is_dfz5 (v : Nat → Int) : famV 2 v = evalRow dfz5W v := by
  unfold famV
  rw [tri_two]
  simp only [evalRow, nING, nIBC, nX, dfz5W]
  omega

theorem second_two_is_dfz2 (v : Nat → Int) : famG nING2 nIBC nX 2 v = evalRow dfz2W v := by
  unfold famG
  rw [tri_two]
  simp only [evalRow, nING2, nIBC, nX, dfz2W]
  omega

theorem dfz5_from_family {α : Type} (L : Law α) (A B C D : α → Nat) :
    LimNonpos (fun M => evalRow dfz5W (entVec L (Yv B C A D) 4 M)) L.pts.length :=
  limNonpos_mono _ _ _ (fun _ => Int.le_of_eq (matus_two_is_dfz5 _).symm) (matus_family 2 L B C A D)

theorem dfz2_from_family {α : Type} (L : Law α) (A B C D : α → Nat) :
    LimNonpos (fun M => evalRow dfz2W (entVec L (Yv B C A D) 4 M)) L.pts.length :=
  limNonpos_mono _ _ _ (fun _ => Int.le_of_eq (second_two_is_dfz2 _).symm) (second_family 2 L B C A D)

end FamilyIdentitiesW11
