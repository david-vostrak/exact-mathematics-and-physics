-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.

set_option exponentiation.threshold 100000000

namespace MatusActiveWitnessW7

def nING : List (Nat × Int) := [(1, 1), (3, -1), (4, 1), (5, -1), (6, -1), (7, 1), (9, -1), (10, 1), (12, -1), (13, 1)]
def nIBC : List (Nat × Int) := [(4, 1), (5, -1), (6, -1), (7, 1)]
def nX : List (Nat × Int) := [(1, 1), (2, 1), (3, -2), (5, -1), (6, -1), (7, 2)]

def coefAt (r : List (Nat × Int)) (S : Nat) : Int :=
  (r.filter (fun t => t.1 == S)).foldl (fun acc t => acc + t.2) 0

def fCoef (a b c : Int) (S : Nat) : Int := a * coefAt nING S + b * coefAt nIBC S + c * coefAt nX S

def cells : List (List Nat) := [[0, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 1], [0, 1, 0, 1]]

def agreeOn (S : Nat) (x y : List Nat) : Bool :=
  (List.range 4).all (fun i => (S >>> i) % 2 == 0 || x.getD i 0 == y.getD i 0)

def classTot (counts : List Nat) (S : Nat) (x : List Nat) : Nat :=
  ((cells.zip counts).filter (fun p => agreeOn S x p.1)).foldl (fun acc p => acc + p.2) 0

def prodS (counts : List Nat) (S : Nat) : Nat :=
  ((cells.zip counts).map (fun p => classTot counts S p.1 ^ p.2)).foldl (· * ·) 1

def posProd (a b c : Int) (counts : List Nat) : Nat :=
  ((List.range 16).map (fun S => prodS counts S ^ (fCoef a b c S).toNat)).foldl (· * ·) 1

def negProd (a b c : Int) (counts : List Nat) : Nat :=
  ((List.range 16).map (fun S => prodS counts S ^ (-(fCoef a b c S)).toNat)).foldl (· * ·) 1

def coefSumZero (a b c : Int) : Bool := ((List.range 16).map (fun S => fCoef a b c S)).foldl (· + ·) 0 == 0

def ePositive (a b c : Int) (counts : List Nat) : Bool := Nat.blt (negProd a b c counts) (posProd a b c counts)

def eNegative (a b c : Int) (counts : List Nat) : Bool := Nat.blt (posProd a b c counts) (negProd a b c counts)

def activeAt (s m : Nat) : Bool :=
  coefSumZero 1 0 (s : Int) && coefSumZero 1 0 ((s : Int) + 1) &&
  eNegative 1 0 (s : Int) [m, m, m, 1] && ePositive 1 0 ((s : Int) + 1) [m, m, m, 1]

theorem active_member_1 : activeAt 1 3 = true := by decide
theorem active_member_2 : activeAt 2 7 = true := by decide
theorem active_member_3 : activeAt 3 15 = true := by decide
theorem active_member_4 : activeAt 4 32 = true := by decide
theorem active_member_5 : activeAt 5 65 = true := by decide
theorem active_member_6 : activeAt 6 131 = true := by decide
theorem active_member_7 : activeAt 7 264 = true := by decide
theorem active_member_8 : activeAt 8 530 = true := by decide

theorem base_point_e0_active : ePositive 1 0 1 [1, 1, 1, 1] = true := by decide

theorem wrong_member_rejected_2_at_3 : activeAt 2 3 = false := by decide
theorem wrong_member_rejected_1_at_7 : activeAt 1 7 = false := by decide

end MatusActiveWitnessW7
