-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import DecisionW11
import ShannonCompilerW11
import ZhangYeungW11
import ZhangYeungConcreteW11
import ZhangYeungBandW11

namespace CountingFormsW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 DecisionW11 ShannonCompilerW11 ZhangYeungW11 ZhangYeungConcreteW11 ZhangYeungBandW11

theorem square_not_regular : ¬ Regular (fun M => (M : Int) * (M : Int)) 1 1 := by
  intro h
  have := h 3 1 (by decide) (by decide)
  revert this
  decide

theorem slope_defect_not_limLe : ¬ LimLe (fun M => 0 * (M : Int) * ((5 : Nat) : Int))
    (fun M => (-1) * (M : Int) * ((5 : Nat) : Int)) 5 := by
  rw [limLe_linear_iff 0 (-1) 5 (by decide)]
  decide

theorem zhang_yeung_counting_form {α : Type} (L : Law α) (A B C D : α → Nat) :
    lhsW (zyP (Yv A B C D)) (zyN (Yv A B C D)) L ≤ rhsW (zyP (Yv A B C D)) (zyN (Yv A B C D)) L := by
  have hz := zhang_yeung_zero_defect L A B C D
  have hL : LimLe (fun M => sumEnt (zyP (Yv A B C D)) M L) (fun M => sumEnt (zyN (Yv A B C D)) M L)
      L.pts.length :=
    limNonpos_mono _ _ _ (fun M => by
      have hp : sumEnt (zyP (Yv A B C D)) M L =
          entVec L (Yv A B C D) 4 M 1 + (entVec L (Yv A B C D) 4 M 1 + (entVec L (Yv A B C D) 4 M 2 +
          (entVec L (Yv A B C D) 4 M 2 + (entVec L (Yv A B C D) 4 M 4 + (entVec L (Yv A B C D) 4 M 7 +
          (entVec L (Yv A B C D) 4 M 7 + (entVec L (Yv A B C D) 4 M 7 + (entVec L (Yv A B C D) 4 M 7 +
          (entVec L (Yv A B C D) 4 M 11 + (entVec L (Yv A B C D) 4 M 12 + 0)))))))))) := rfl
      have hn : sumEnt (zyN (Yv A B C D)) M L =
          entVec L (Yv A B C D) 4 M 3 + (entVec L (Yv A B C D) 4 M 3 + (entVec L (Yv A B C D) 4 M 3 +
          (entVec L (Yv A B C D) 4 M 5 + (entVec L (Yv A B C D) 4 M 5 + (entVec L (Yv A B C D) 4 M 5 +
          (entVec L (Yv A B C D) 4 M 6 + (entVec L (Yv A B C D) 4 M 6 + (entVec L (Yv A B C D) 4 M 6 +
          (entVec L (Yv A B C D) 4 M 9 + (entVec L (Yv A B C D) 4 M 10 + 0)))))))))) := rfl
      have he : evalRow zyTarget (entVec L (Yv A B C D) 4 M) =
          2 * entVec L (Yv A B C D) 4 M 1 + (2 * entVec L (Yv A B C D) 4 M 2 +
          (-3 * entVec L (Yv A B C D) 4 M 3 + (1 * entVec L (Yv A B C D) 4 M 4 +
          (-3 * entVec L (Yv A B C D) 4 M 5 + (-3 * entVec L (Yv A B C D) 4 M 6 +
          (4 * entVec L (Yv A B C D) 4 M 7 + (-1 * entVec L (Yv A B C D) 4 M 9 +
          (-1 * entVec L (Yv A B C D) 4 M 10 + (1 * entVec L (Yv A B C D) 4 M 11 +
          (1 * entVec L (Yv A B C D) 4 M 12 + 0)))))))))) := rfl
      show sumEnt (zyP (Yv A B C D)) M L - sumEnt (zyN (Yv A B C D)) M L ≤
        evalRow zyTarget (entVec L (Yv A B C D) 4 M)
      rw [hp, hn, he]
      omega) hz
  exact (limLe_sums_iff _ _ L).mp hL

end CountingFormsW11
