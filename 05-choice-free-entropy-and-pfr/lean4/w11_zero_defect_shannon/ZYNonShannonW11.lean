-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FarkasTransferW10
import ShannonCompilerW11
import ZhangYeungW11

namespace ZYNonShannonW11

open FarkasTransferW10 ShannonCompilerW11 ZhangYeungW11

def elem4 : List ElemRow :=
  [.submod 1 2, .submod 5 6, .submod 9 10, .submod 13 14, .submod 1 4, .submod 3 6,
   .submod 9 12, .submod 11 14, .submod 1 8, .submod 3 10, .submod 5 12, .submod 7 14,
   .submod 2 4, .submod 3 5, .submod 10 12, .submod 11 13, .submod 2 8, .submod 3 9,
   .submod 6 12, .submod 7 13, .submod 4 8, .submod 5 9, .submod 6 10, .submod 7 11,
   .mono 14 1, .mono 13 2, .mono 11 4, .mono 7 8]

def hPoly (m : Nat) : Int := ([0, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 4, 4, 4, 4]).getD m 0

theorem hPoly_is_polymatroid : elem4.all (fun e => decide (evalRow e.row hPoly ≤ 0)) = true := by decide

theorem hPoly_violates_zy : 0 < evalRow zyTarget hPoly := by decide

theorem zy_not_implied_by_shannon_rows (ws : List (Nat × ElemRow)) (hw : ∀ p, p ∈ ws → p.2 ∈ elem4) :
    verifySlackedFarkas zyTarget (ws.map (fun p => (⟨(p.1 : Int), 2, p.2.row⟩ : SlackedUbRow))) [] = false := by
  cases hv : verifySlackedFarkas zyTarget (ws.map (fun p => (⟨(p.1 : Int), 2, p.2.row⟩ : SlackedUbRow))) [] with
  | false => rfl
  | true =>
    exfalso
    have hall := List.all_eq_true.mp hPoly_is_polymatroid
    have h := farkas_transfer_general zyTarget _ [] hPoly 0 hv
      (fun r hr => by
        rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
        have := of_decide_eq_true (hall p.2 (hw p hp))
        show evalRow p.2.row hPoly ≤ 2 * 0
        omega)
      (fun r hr => by cases hr)
    have h2 := hPoly_violates_zy
    omega

end ZYNonShannonW11
