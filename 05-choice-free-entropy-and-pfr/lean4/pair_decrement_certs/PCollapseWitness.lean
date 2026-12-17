-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.

set_option exponentiation.threshold 4096

namespace PCollapseWitness

def ws : List (Nat × Nat × Nat × Nat) := [
  (3, 2, 1, 2),
  (5, 2, 29, 34),
  (7, 2, 29, 34),
  (11, 3, 43, 40),
  (13, 3, 43, 40),
  (101, 10, 52, 29),
  (1009, 32, 28, 11),
  (10007, 100, 97, 29),
  (100003, 316, 129, 31),
  (1000003, 985, 199, 40)
]

def lowerOk (w : Nat × Nat × Nat × Nat) : Bool :=
  match w with
  | (p, l, a, b) =>
    Nat.ble ((2 * l - 1) ^ (2 * a)) (l ^ (b + 2 * a)) &&
    Nat.ble (l ^ b * (2 * l - 1) ^ (2 * a)) (p ^ b * l ^ (2 * a)) &&
    Nat.ble 2 l && Nat.ble l p && Nat.ble 1 b

theorem lower_bounds_ok : ws.all lowerOk = true := by decide

def bit (m i : Nat) : Bool := (m >>> i) % 2 == 1

def closedUnder (p m : Nat) : Bool :=
  bit m 0 && (List.range p).all (fun x => (List.range p).all (fun y =>
    !(bit m x && bit m y) || bit m ((x + y) % p)))

def dichotomy (p : Nat) : Bool :=
  (List.range (2 ^ p)).all (fun m => !closedUnder p m || m == 1 || m == 2 ^ p - 1)

theorem dichotomy_3 : dichotomy 3 = true := by decide
theorem dichotomy_5 : dichotomy 5 = true := by decide
theorem dichotomy_7 : dichotomy 7 = true := by decide

end PCollapseWitness

#print axioms PCollapseWitness.lower_bounds_ok
#print axioms PCollapseWitness.dichotomy_3
#print axioms PCollapseWitness.dichotomy_5
#print axioms PCollapseWitness.dichotomy_7
