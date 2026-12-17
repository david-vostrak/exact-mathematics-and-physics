-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import ShannonCompilerW11
import ZYNonShannonW11
import DFZTwoCopyW11

namespace DFZ2IndependenceW11

open FarkasTransferW10 ShannonCompilerW11 ZYNonShannonW11 DFZTwoCopyW11

def zyInstances : List LinRow :=
  [[⟨1, 2⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨4, 1⟩, ⟨5, -3⟩, ⟨6, -3⟩, ⟨7, 4⟩, ⟨9, -1⟩, ⟨10, -1⟩, ⟨11, 1⟩, ⟨12, 1⟩],
   [⟨1, 2⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨5, -1⟩, ⟨6, -1⟩, ⟨7, 1⟩, ⟨8, 1⟩, ⟨9, -3⟩, ⟨10, -3⟩, ⟨11, 4⟩, ⟨12, 1⟩],
   [⟨1, 2⟩, ⟨2, 1⟩, ⟨3, -3⟩, ⟨4, 2⟩, ⟨5, -3⟩, ⟨6, -3⟩, ⟨7, 4⟩, ⟨9, -1⟩, ⟨10, 1⟩, ⟨12, -1⟩, ⟨13, 1⟩],
   [⟨1, 2⟩, ⟨3, -1⟩, ⟨4, 2⟩, ⟨5, -3⟩, ⟨6, -1⟩, ⟨7, 1⟩, ⟨8, 1⟩, ⟨9, -3⟩, ⟨10, 1⟩, ⟨12, -3⟩, ⟨13, 4⟩],
   [⟨1, 2⟩, ⟨2, 1⟩, ⟨3, -3⟩, ⟨5, -1⟩, ⟨6, 1⟩, ⟨8, 2⟩, ⟨9, -3⟩, ⟨10, -3⟩, ⟨11, 4⟩, ⟨12, -1⟩, ⟨13, 1⟩],
   [⟨1, 2⟩, ⟨3, -1⟩, ⟨4, 1⟩, ⟨5, -3⟩, ⟨6, 1⟩, ⟨8, 2⟩, ⟨9, -3⟩, ⟨10, -1⟩, ⟨11, 1⟩, ⟨12, -3⟩, ⟨13, 4⟩],
   [⟨1, 2⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨4, 1⟩, ⟨5, -3⟩, ⟨6, -3⟩, ⟨7, 4⟩, ⟨9, -1⟩, ⟨10, -1⟩, ⟨11, 1⟩, ⟨12, 1⟩],
   [⟨1, 2⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨5, -1⟩, ⟨6, -1⟩, ⟨7, 1⟩, ⟨8, 1⟩, ⟨9, -3⟩, ⟨10, -3⟩, ⟨11, 4⟩, ⟨12, 1⟩],
   [⟨1, 1⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨4, 2⟩, ⟨5, -3⟩, ⟨6, -3⟩, ⟨7, 4⟩, ⟨9, 1⟩, ⟨10, -1⟩, ⟨12, -1⟩, ⟨14, 1⟩],
   [⟨2, 2⟩, ⟨3, -1⟩, ⟨4, 2⟩, ⟨5, -1⟩, ⟨6, -3⟩, ⟨7, 1⟩, ⟨8, 1⟩, ⟨9, 1⟩, ⟨10, -3⟩, ⟨12, -3⟩, ⟨14, 4⟩],
   [⟨1, 1⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨5, 1⟩, ⟨6, -1⟩, ⟨8, 2⟩, ⟨9, -3⟩, ⟨10, -3⟩, ⟨11, 4⟩, ⟨12, -1⟩, ⟨14, 1⟩],
   [⟨2, 2⟩, ⟨3, -1⟩, ⟨4, 1⟩, ⟨5, 1⟩, ⟨6, -3⟩, ⟨8, 2⟩, ⟨9, -1⟩, ⟨10, -3⟩, ⟨11, 1⟩, ⟨12, -3⟩, ⟨14, 4⟩],
   [⟨1, 2⟩, ⟨2, 1⟩, ⟨3, -3⟩, ⟨4, 2⟩, ⟨5, -3⟩, ⟨6, -3⟩, ⟨7, 4⟩, ⟨9, -1⟩, ⟨10, 1⟩, ⟨12, -1⟩, ⟨13, 1⟩],
   [⟨1, 2⟩, ⟨3, -1⟩, ⟨4, 2⟩, ⟨5, -3⟩, ⟨6, -1⟩, ⟨7, 1⟩, ⟨8, 1⟩, ⟨9, -3⟩, ⟨10, 1⟩, ⟨12, -3⟩, ⟨13, 4⟩],
   [⟨1, 1⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨4, 2⟩, ⟨5, -3⟩, ⟨6, -3⟩, ⟨7, 4⟩, ⟨9, 1⟩, ⟨10, -1⟩, ⟨12, -1⟩, ⟨14, 1⟩],
   [⟨2, 2⟩, ⟨3, -1⟩, ⟨4, 2⟩, ⟨5, -1⟩, ⟨6, -3⟩, ⟨7, 1⟩, ⟨8, 1⟩, ⟨9, 1⟩, ⟨10, -3⟩, ⟨12, -3⟩, ⟨14, 4⟩],
   [⟨1, 1⟩, ⟨3, 1⟩, ⟨4, 2⟩, ⟨5, -3⟩, ⟨6, -1⟩, ⟨8, 2⟩, ⟨9, -3⟩, ⟨10, -1⟩, ⟨12, -3⟩, ⟨13, 4⟩, ⟨14, 1⟩],
   [⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 2⟩, ⟨5, -1⟩, ⟨6, -3⟩, ⟨8, 2⟩, ⟨9, -1⟩, ⟨10, -3⟩, ⟨12, -3⟩, ⟨13, 1⟩, ⟨14, 4⟩],
   [⟨1, 2⟩, ⟨2, 1⟩, ⟨3, -3⟩, ⟨5, -1⟩, ⟨6, 1⟩, ⟨8, 2⟩, ⟨9, -3⟩, ⟨10, -3⟩, ⟨11, 4⟩, ⟨12, -1⟩, ⟨13, 1⟩],
   [⟨1, 2⟩, ⟨3, -1⟩, ⟨4, 1⟩, ⟨5, -3⟩, ⟨6, 1⟩, ⟨8, 2⟩, ⟨9, -3⟩, ⟨10, -1⟩, ⟨11, 1⟩, ⟨12, -3⟩, ⟨13, 4⟩],
   [⟨1, 1⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨5, 1⟩, ⟨6, -1⟩, ⟨8, 2⟩, ⟨9, -3⟩, ⟨10, -3⟩, ⟨11, 4⟩, ⟨12, -1⟩, ⟨14, 1⟩],
   [⟨2, 2⟩, ⟨3, -1⟩, ⟨4, 1⟩, ⟨5, 1⟩, ⟨6, -3⟩, ⟨8, 2⟩, ⟨9, -1⟩, ⟨10, -3⟩, ⟨11, 1⟩, ⟨12, -3⟩, ⟨14, 4⟩],
   [⟨1, 1⟩, ⟨3, 1⟩, ⟨4, 2⟩, ⟨5, -3⟩, ⟨6, -1⟩, ⟨8, 2⟩, ⟨9, -3⟩, ⟨10, -1⟩, ⟨12, -3⟩, ⟨13, 4⟩, ⟨14, 1⟩],
   [⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 2⟩, ⟨5, -1⟩, ⟨6, -3⟩, ⟨8, 2⟩, ⟨9, -1⟩, ⟨10, -3⟩, ⟨12, -3⟩, ⟨13, 1⟩, ⟨14, 4⟩]]

def hP2 (m : Nat) : Int := ([0, 4, 4, 5, 3, 5, 5, 6, 3, 5, 5, 6, 6, 6, 6, 6] : List Int).getD m 0

theorem hP2_shannon : elem4.all (fun e => decide (evalRow e.row hP2 ≤ 0)) = true := by decide

theorem hP2_zy : zyInstances.all (fun r => decide (evalRow r hP2 ≤ 0)) = true := by decide

theorem hP2_violates_two_copy_inequality : 0 < evalRow dfz2Target hP2 := by decide

theorem two_copy_inequality_not_implied_by_shannon_and_zy
    (ws : List (Nat × ElemRow)) (zs : List (Nat × LinRow))
    (hw : ∀ p, p ∈ ws → p.2 ∈ elem4) (hz : ∀ p, p ∈ zs → p.2 ∈ zyInstances) :
    verifySlackedFarkas dfz2Target
      (ws.map (fun p => (⟨(p.1 : Int), 2, p.2.row⟩ : SlackedUbRow)) ++
        zs.map (fun p => (⟨(p.1 : Int), 0, p.2⟩ : SlackedUbRow))) [] = false := by
  cases hv : verifySlackedFarkas dfz2Target
      (ws.map (fun p => (⟨(p.1 : Int), 2, p.2.row⟩ : SlackedUbRow)) ++
        zs.map (fun p => (⟨(p.1 : Int), 0, p.2⟩ : SlackedUbRow))) [] with
  | false => rfl
  | true =>
    exfalso
    have hs := List.all_eq_true.mp hP2_shannon
    have hzz := List.all_eq_true.mp hP2_zy
    have h := farkas_transfer_general dfz2Target _ [] hP2 0 hv
      (fun r hr => by
        rcases List.mem_append.mp hr with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
          have := of_decide_eq_true (hs p.2 (hw p hp))
          show evalRow p.2.row hP2 ≤ 2 * 0
          omega
        · rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
          have := of_decide_eq_true (hzz p.2 (hz p hp))
          show evalRow p.2 hP2 ≤ 0 * 0
          omega)
      (fun r hr => by cases hr)
    have h2 := hP2_violates_two_copy_inequality
    omega

end DFZ2IndependenceW11
