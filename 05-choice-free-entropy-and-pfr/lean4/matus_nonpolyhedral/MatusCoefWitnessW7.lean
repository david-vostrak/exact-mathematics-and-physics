-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.

set_option exponentiation.threshold 100000000

namespace MatusCoefWitnessW7

def nING : List (Nat × Int) := [(1, 1), (3, -1), (4, 1), (5, -1), (6, -1), (7, 1), (9, -1), (10, 1), (12, -1), (13, 1)]
def nIBC : List (Nat × Int) := [(4, 1), (5, -1), (6, -1), (7, 1)]
def nX : List (Nat × Int) := [(1, 1), (2, 1), (3, -2), (5, -1), (6, -1), (7, 2)]

def coefAt (r : List (Nat × Int)) (S : Nat) : Int :=
  (r.filter (fun t => t.1 == S)).foldl (fun acc t => acc + t.2) 0

def fCoef (s c : Int) (S : Nat) : Int := s * coefAt nING S + coefAt nIBC S + c * coefAt nX S

def cells : List (List Nat) := [[0, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 1], [0, 1, 0, 1]]

def agreeOn (S : Nat) (x y : List Nat) : Bool :=
  (List.range 4).all (fun i => (S >>> i) % 2 == 0 || x.getD i 0 == y.getD i 0)

def classTot (counts : List Nat) (S : Nat) (x : List Nat) : Nat :=
  ((cells.zip counts).filter (fun p => agreeOn S x p.1)).foldl (fun acc p => acc + p.2) 0

def prodS (counts : List Nat) (S : Nat) : Nat :=
  ((cells.zip counts).map (fun p => classTot counts S p.1 ^ p.2)).foldl (· * ·) 1

def posProd (s c : Int) (counts : List Nat) : Nat :=
  ((List.range 16).map (fun S => prodS counts S ^ (fCoef s c S).toNat)).foldl (· * ·) 1

def negProd (s c : Int) (counts : List Nat) : Nat :=
  ((List.range 16).map (fun S => prodS counts S ^ (-(fCoef s c S)).toNat)).foldl (· * ·) 1

def coefSumZero (s c : Int) : Bool := ((List.range 16).map (fun S => fCoef s c S)).foldl (· + ·) 0 == 0

def violated (s c : Int) (counts : List Nat) : Bool := Nat.blt (posProd s c counts) (negProd s c counts)

theorem sum_zero_10 : coefSumZero 10 16 = true := by decide
theorem sum_zero_20 : coefSumZero 20 63 = true := by decide
theorem sum_zero_100 : coefSumZero 100 1538 = true := by decide

theorem coef_witness_10 : violated 10 16 [6, 8, 3, 1] = true := by decide
theorem coef_witness_20 : violated 20 63 [10, 15, 3, 1] = true := by decide
theorem coef_witness_100 : violated 100 1538 [52, 78, 3, 1] = true := by decide

theorem family_member_holds_10 : violated 10 55 [6, 8, 3, 1] = false := by decide
theorem family_member_holds_20 : violated 20 210 [10, 15, 3, 1] = false := by decide
theorem family_member_holds_100 : violated 100 5050 [52, 78, 3, 1] = false := by decide

theorem witness_sharp_10 : violated 10 17 [6, 8, 3, 1] = false := by decide
theorem witness_sharp_20 : violated 20 64 [10, 15, 3, 1] = false := by decide
theorem witness_sharp_100 : violated 100 1539 [52, 78, 3, 1] = false := by decide

end MatusCoefWitnessW7
