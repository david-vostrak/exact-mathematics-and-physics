-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import H21ConcreteW10
import LimitOrderW11
import WeightedDecisionW11

namespace WitnessesW11

open EntropyW10 H21ConcreteW10 LimitOrderW11 WeightedDecisionW11

def lawX : Law Nat := ⟨[0, 1], by decide⟩

def lawJ : Law ((Nat × Nat) × (Nat × Nat)) := condJoin (lawX.prod lawX) (fun p => (p.1 + p.2) % 4)

def lawA : Law ((Nat × Nat) × (Nat × Nat)) := (lawX.prod lawX).prod (lawX.prod lawX)

def oS3 (w : Nat) : WObs := ⟨_, lawA, Nat, inferInstance, fun t => (t.1.1 + t.1.2 + t.2.1) % 4, w⟩

def oPiS3 (w : Nat) : WObs := ⟨_, lawA, Nat, inferInstance, fun t => (t.1.1 + t.1.2 + t.2.1) % 2, w⟩

def oS2 (w : Nat) : WObs := ⟨_, lawJ, Nat, inferInstance, fun t => (t.1.1 + t.1.2) % 4, w⟩

def oPiS2 (w : Nat) : WObs := ⟨_, lawJ, Nat, inferInstance, fun t => (t.1.1 + t.1.2) % 2, w⟩

def oY12S2 (w : Nat) : WObs := ⟨_, lawJ, Nat × Nat, inferInstance, fun t => ((t.1.1 + t.2.1) % 4, (t.1.1 + t.1.2) % 4), w⟩

def oPiY12S2 (w : Nat) : WObs := ⟨_, lawJ, Nat × Nat, inferInstance, fun t => ((t.1.1 + t.2.1) % 2, (t.1.1 + t.1.2) % 4), w⟩

def fibreP : List WObs := [oS3 2, oY12S2 1, oPiS2 3]

def fibreN : List WObs := [oS2 3, oPiS3 2, oPiY12S2 1]

theorem fibre_sizes : SameSize fibreP 16 ∧ SameSize fibreN 16 := by
  constructor
  · intro o ho
    simp only [fibreP, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide +kernel
  · intro o ho
    simp only [fibreN, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide +kernel

theorem z4_index2_fibre_negativity_refuted :
    ¬ LimLe (fun M => sumW fibreP M) (fun M => sumW fibreN M) 16 := by
  rw [limLe_weighted_iff fibreP fibreN 16 (by decide) fibre_sizes.1 fibre_sizes.2]
  decide +kernel

theorem z4_LO2_strictly_negative :
    ¬ LimLe (fun M => sumW [oS2 4] M) (fun M => sumW [oS3 2, oY12S2 1] M) 16 := by
  have hs1 : SameSize [oS2 4] 16 := by
    intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl
    decide +kernel
  have hs2 : SameSize [oS3 2, oY12S2 1] 16 := by
    intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> decide +kernel
  rw [limLe_weighted_iff _ _ 16 (by decide) hs1 hs2]
  decide +kernel

def constLaw (k : Nat) (hk : 0 < k) : Law Unit := ⟨List.replicate k (), by rw [List.length_replicate]; exact hk⟩

def law7 : Law Nat := ⟨[0, 2, 3, 4, 4, 4, 5], by decide⟩

def condPairs : List (Nat × Nat) :=
  law7.pts.flatMap (fun x => (law7.pts.filter (fun y => y % 2 == x % 2)).flatMap
    (fun y => List.replicate (if x % 2 = 0 then 2 else 5) (x, y)))

def condLaw : Law (Nat × Nat) := ⟨condPairs, by decide⟩

theorem condLaw_is_conditional_coupling :
    ∀ x, x < 6 → ∀ y, y < 6 →
      countEq condLaw.pts id (x, y) =
        (if x % 2 = y % 2 then
          countEq law7.pts id x * countEq law7.pts id y * (if x % 2 = 0 then 2 else 5) else 0) := by
  decide

def oRQ7 : WObs := ⟨_, condLaw.prod (constLaw 7 (by decide)), Nat × Nat, inferInstance,
  fun t => ((t.1.1 + t.1.2) % 6, t.1.1 % 2), 1⟩

def oPiS7 (w : Nat) : WObs := ⟨_, (law7.prod law7).prod (constLaw 10 (by decide)), Nat, inferInstance,
  fun t => ((t.1.1 + t.1.2) % 6) % 2, w⟩

def oS7 (w : Nat) : WObs := ⟨_, (law7.prod law7).prod (constLaw 10 (by decide)), Nat, inferInstance,
  fun t => (t.1.1 + t.1.2) % 6, w⟩

def oPiX7 (w : Nat) : WObs := ⟨_, law7.prod (constLaw 70 (by decide)), Nat, inferInstance, fun t => t.1 % 2, w⟩

def oX7 (w : Nat) : WObs := ⟨_, law7.prod (constLaw 70 (by decide)), Nat, inferInstance, fun t => t.1, w⟩

theorem h21_constant_one_refuted :
    ¬ LimLe (fun M => sumW [oRQ7, oPiS7 1] M) (fun M => sumW [oS7 1, oPiX7 1] M) 490 := by
  have hs1 : SameSize [oRQ7, oPiS7 1] 490 := by
    intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> decide +kernel
  have hs2 : SameSize [oS7 1, oPiX7 1] 490 := by
    intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> decide +kernel
  rw [limLe_weighted_iff _ _ 490 (by decide) hs1 hs2]
  decide +kernel

theorem h21_constant_two_holds_here :
    LimLe (fun M => sumW [oRQ7, oX7 1, oPiS7 2] M) (fun M => sumW [oS7 2, oPiX7 2] M) 490 := by
  have hs1 : SameSize [oRQ7, oX7 1, oPiS7 2] 490 := by
    intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide +kernel
  have hs2 : SameSize [oS7 2, oPiX7 2] 490 := by
    intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> decide +kernel
  rw [limLe_weighted_iff _ _ 490 (by decide) hs1 hs2]
  decide +kernel

def law8 : Law Nat := ⟨[0, 2, 3, 4, 4, 4, 4, 5], by decide⟩

def condPairs8 : List (Nat × Nat) :=
  law8.pts.flatMap (fun x => (law8.pts.filter (fun y => y % 2 == x % 2)).flatMap
    (fun y => List.replicate (if x % 2 = 0 then 2 else 6) (x, y)))

def condLaw8 : Law (Nat × Nat) := ⟨condPairs8, by decide⟩

theorem condLaw8_is_conditional_coupling :
    ∀ x, x < 6 → ∀ y, y < 6 →
      countEq condLaw8.pts id (x, y) =
        (if x % 2 = y % 2 then
          countEq law8.pts id x * countEq law8.pts id y * (if x % 2 = 0 then 2 else 6) else 0) := by
  decide

def oRQ8 (w : Nat) : WObs := ⟨_, condLaw8.prod (constLaw 8 (by decide)), Nat × Nat, inferInstance,
  fun t => ((t.1.1 + t.1.2) % 6, t.1.1 % 2), w⟩

def oPiS8 (w : Nat) : WObs := ⟨_, (law8.prod law8).prod (constLaw 12 (by decide)), Nat, inferInstance,
  fun t => ((t.1.1 + t.1.2) % 6) % 2, w⟩

def oS8 (w : Nat) : WObs := ⟨_, (law8.prod law8).prod (constLaw 12 (by decide)), Nat, inferInstance,
  fun t => (t.1.1 + t.1.2) % 6, w⟩

def oPiX8 (w : Nat) : WObs := ⟨_, law8.prod (constLaw 96 (by decide)), Nat, inferInstance, fun t => t.1 % 2, w⟩

def oX8 (w : Nat) : WObs := ⟨_, law8.prod (constLaw 96 (by decide)), Nat, inferInstance, fun t => t.1, w⟩

theorem h21_constant_102_refuted :
    ¬ LimLe (fun M => sumW [oRQ8 100, oX8 2, oPiS8 102] M) (fun M => sumW [oS8 102, oPiX8 102] M) 768 := by
  have hs1 : SameSize [oRQ8 100, oX8 2, oPiS8 102] 768 := by
    intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide +kernel
  have hs2 : SameSize [oS8 102, oPiX8 102] 768 := by
    intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> decide +kernel
  rw [limLe_weighted_iff _ _ 768 (by decide) hs1 hs2]
  decide +kernel

end WitnessesW11
