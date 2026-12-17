-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import LimitOrderW11
import DecisionW11
import NonShannonDemoW11

namespace TangentLawW11

open EntropyW10 LimitOrderW11 DecisionW11 NonShannonDemoW11

def rep (m : Nat) (p : Nat × Nat × Nat × Nat) : List (Nat × Nat × Nat × Nat) := List.replicate m p

def tangentPts (m : Nat) : List (Nat × Nat × Nat × Nat) :=
  rep m (0, 0, 0, 0) ++ rep m (0, 1, 1, 0) ++ rep m (1, 0, 0, 1) ++ [(0, 0, 1, 1)]

def tangentLaw (m : Nat) : Law (Nat × Nat × Nat × Nat) :=
  ⟨tangentPts m, by unfold tangentPts; simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩

theorem tangent_ingleton_fails_one :
    ¬ LimLe (fun M => sumEnt ingP M (tangentLaw 1)) (fun M => sumEnt ingN M (tangentLaw 1)) (tangentLaw 1).pts.length :=
  fun h => absurd ((limLe_sums_iff ingP ingN (tangentLaw 1)).mp h) (by decide)

theorem tangent_ingleton_fails_two :
    ¬ LimLe (fun M => sumEnt ingP M (tangentLaw 2)) (fun M => sumEnt ingN M (tangentLaw 2)) (tangentLaw 2).pts.length :=
  fun h => absurd ((limLe_sums_iff ingP ingN (tangentLaw 2)).mp h) (by decide)

theorem tangent_ingleton_fails_three :
    ¬ LimLe (fun M => sumEnt ingP M (tangentLaw 3)) (fun M => sumEnt ingN M (tangentLaw 3)) (tangentLaw 3).pts.length :=
  fun h => absurd ((limLe_sums_iff ingP ingN (tangentLaw 3)).mp h) (by decide)

end TangentLawW11
