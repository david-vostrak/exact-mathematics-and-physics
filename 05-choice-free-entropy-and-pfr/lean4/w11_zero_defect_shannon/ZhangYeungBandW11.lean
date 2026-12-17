-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import DecisionW11
import BandsW11
import ShannonCompilerW11
import ZhangYeungW11
import ZhangYeungConcreteW11

namespace ZhangYeungBandW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 DecisionW11 BandsW11 ShannonCompilerW11
open ZhangYeungW11 ZhangYeungConcreteW11

def mObs {α : Type} (Y : Nat → α → Nat) (m : Nat) : Obs α := ⟨List Nat, inferInstance, fun a => joint Y m a 4⟩

def zyP {α : Type} (Y : Nat → α → Nat) : List (Obs α) :=
  [mObs Y 1, mObs Y 1, mObs Y 2, mObs Y 2, mObs Y 4, mObs Y 7, mObs Y 7, mObs Y 7, mObs Y 7, mObs Y 11, mObs Y 12]

def zyN {α : Type} (Y : Nat → α → Nat) : List (Obs α) :=
  [mObs Y 3, mObs Y 3, mObs Y 3, mObs Y 5, mObs Y 5, mObs Y 5, mObs Y 6, mObs Y 6, mObs Y 6, mObs Y 9, mObs Y 10]

theorem zhang_yeung_uniform_band {α : Type} (L : Law α) (A B C D : α → Nat) (M : Nat) (hM : 0 < M) :
    sumEnt (zyP (Yv A B C D)) M L ≤ sumEnt (zyN (Yv A B C D)) M L + 11 * (L.pts.length : Int) := by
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
  have hb := sums_band_of_limLe _ _ L hL M hM
  have e : ((zyN (Yv A B C D)).length : Int) = 11 := rfl
  rw [e] at hb
  exact hb

end ZhangYeungBandW11
