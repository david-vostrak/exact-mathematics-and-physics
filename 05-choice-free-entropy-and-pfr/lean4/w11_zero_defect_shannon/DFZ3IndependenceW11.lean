-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import ShannonCompilerW11
import ZYNonShannonW11
import DFZTwoCopyW11
import DFZ3ConcreteW11
import DFZ2IndependenceW11

namespace DFZ3IndependenceW11

open FarkasTransferW10 ShannonCompilerW11 ZYNonShannonW11 DFZTwoCopyW11 DFZ3ConcreteW11 DFZ2IndependenceW11

def hP3 (m : Nat) : Int := ([0, 2, 4, 5, 3, 4, 5, 6, 3, 4, 5, 6, 6, 6, 6, 6] : List Int).getD m 0

theorem hP3_shannon : elem4.all (fun e => decide (evalRow e.row hP3 ≤ 0)) = true := by decide

theorem hP3_zy : zyInstances.all (fun r => decide (evalRow r hP3 ≤ 0)) = true := by decide

theorem hP3_violates_third_two_copy_inequality : 0 < evalRow dfz3Target hP3 := by decide

theorem third_two_copy_inequality_not_implied_by_shannon_and_zy
    (ws : List (Nat × ElemRow)) (zs : List (Nat × LinRow))
    (hw : ∀ p, p ∈ ws → p.2 ∈ elem4) (hz : ∀ p, p ∈ zs → p.2 ∈ zyInstances) :
    verifySlackedFarkas dfz3Target
      (ws.map (fun p => (⟨(p.1 : Int), 2, p.2.row⟩ : SlackedUbRow)) ++
        zs.map (fun p => (⟨(p.1 : Int), 0, p.2⟩ : SlackedUbRow))) [] = false := by
  cases hv : verifySlackedFarkas dfz3Target
      (ws.map (fun p => (⟨(p.1 : Int), 2, p.2.row⟩ : SlackedUbRow)) ++
        zs.map (fun p => (⟨(p.1 : Int), 0, p.2⟩ : SlackedUbRow))) [] with
  | false => rfl
  | true =>
    exfalso
    have hs := List.all_eq_true.mp hP3_shannon
    have hzz := List.all_eq_true.mp hP3_zy
    have h := farkas_transfer_general dfz3Target _ [] hP3 0 hv
      (fun r hr => by
        rcases List.mem_append.mp hr with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
          have := of_decide_eq_true (hs p.2 (hw p hp))
          show evalRow p.2.row hP3 ≤ 2 * 0
          omega
        · rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
          have := of_decide_eq_true (hzz p.2 (hz p hp))
          show evalRow p.2 hP3 ≤ 0 * 0
          omega)
      (fun r hr => by cases hr)
    have h2 := hP3_violates_third_two_copy_inequality
    omega

end DFZ3IndependenceW11
