-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import H21ConcreteW10
import LimitOrderW11
import ShannonLimitW11

namespace NonVacuityW11

open FlogW10 GibbsW10 EntropyW10 FarkasTransferW10 H21ConcreteW10 LimitOrderW11 ShannonLimitW11

def coinLaw : Law Nat := ⟨[0, 1], by decide⟩

theorem coin_S_two : S 2 coinLaw id = 4 := by decide

theorem coin_entropy_not_nonpos : ¬ LimLe (fun M => S M coinLaw id) (fun _ => 0) 2 := by
  have hreg : Regular (fun M => S M coinLaw id - 0) 1 2 := by
    have r := S_regular coinLaw id
    intro M N hM hN
    have := r M N hM hN
    show (N : Int) * (S M coinLaw id - 0) - (M : Int) * (S N coinLaw id - 0) ≤ _
    rw [Int.sub_zero, Int.sub_zero]
    exact this
  exact not_limNonpos_of_witness _ 1 2 2 hreg (by decide) (by show ((1 : Nat) : Int) * ((2 : Nat) : Int) < S 2 coinLaw id - 0; rw [coin_S_two]; decide)

instance abFin4 : AbelianGroup (Fin 4) where
  add := fun a b => a + b
  zero := 0
  neg := fun a => -a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide

instance abFin2 : AbelianGroup (Fin 2) where
  add := fun a b => a + b
  zero := 0
  neg := fun a => -a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide

def piMod2 (x : Fin 4) : Fin 2 := ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩

theorem piMod2_hom : ∀ a b : Fin 4, piMod2 (abFin4.add a b) = abFin2.add (piMod2 a) (piMod2 b) := by
  decide

def lawA : Law (Fin 4) := ⟨[0, 1, 2], by decide⟩

def h21Lhs (M : Nat) : Int :=
  S M (h21Join lawA piMod2) (fun t => (abFin4.add t.1.1 t.1.2, piMod2 t.1.1)) -
    S M (h21Join lawA piMod2) (fun t => t.1.1)

def h21Rhs (M : Nat) : Int :=
  2 * ((S M (h21Join lawA piMod2) (fun t => abFin4.add t.1.1 t.2) -
      S M (h21Join lawA piMod2) (fun t => t.1.1)) -
    (S M (h21Join lawA piMod2) (fun t => piMod2 (abFin4.add t.1.1 t.2)) -
      S M (h21Join lawA piMod2) (fun t => piMod2 t.1.1)))

theorem h21_join_size : (h21Join lawA piMod2).pts.length = 36 := by decide

theorem h21_instance_holds : LimLe h21Lhs h21Rhs 36 := by
  have h := limit_H2_1 piMod2 piMod2_hom lawA
  rw [h21_join_size] at h
  exact h

theorem h21_gap_at_32 : h21Rhs 32 - h21Lhs 32 = 712 := by decide

theorem h21_reverse_fails : ¬ LimLe h21Rhs h21Lhs 36 := by
  have hreg : Regular (fun M => h21Rhs M - h21Lhs M) 8 36 := by
    have r : Regular
        (fun M => (- (S M (h21Join lawA piMod2) (fun t => (abFin4.add t.1.1 t.1.2, piMod2 t.1.1))) + - S M (h21Join lawA piMod2) (fun t => t.1.1)) +
          (((2 : Nat) : Int) * S M (h21Join lawA piMod2) (fun t => abFin4.add t.1.1 t.2) +
            (- (((2 : Nat) : Int) * S M (h21Join lawA piMod2) (fun t => piMod2 (abFin4.add t.1.1 t.2))) +
              ((2 : Nat) : Int) * S M (h21Join lawA piMod2) (fun t => piMod2 t.1.1))))
        ((1 + 1) + (2 + (2 + 2))) (h21Join lawA piMod2).pts.length :=
      regular_add _ _ _ _ _
        (regular_add _ _ _ _ _ (regular_neg _ _ _ (S_regular (h21Join lawA piMod2) _)) (regular_neg _ _ _ (S_regular (h21Join lawA piMod2) _)))
        (regular_add _ _ _ _ _ (S_regular_smul 2 (h21Join lawA piMod2) _)
          (regular_add _ _ _ _ _ (S_regular_negsmul 2 (h21Join lawA piMod2) _) (S_regular_smul 2 (h21Join lawA piMod2) _)))
    rw [h21_join_size] at r
    intro M N hM hN
    have := r M N hM hN
    have e2 : ((2 : Nat) : Int) = 2 := rfl
    rw [e2] at this
    show (N : Int) * (h21Rhs M - h21Lhs M) - (M : Int) * (h21Rhs N - h21Lhs N) ≤ _
    unfold h21Rhs h21Lhs
    have hc : (((1 + 1) + (2 + (2 + 2)) : Nat) : Int) = ((8 : Nat) : Int) := rfl
    rw [hc] at this
    have h2c : ∀ a x : Int, a * (2 * x) = 2 * (a * x) := fun a x => Int.mul_left_comm a 2 x
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, h2c] at this ⊢
    omega
  exact not_limNonpos_of_witness _ 8 36 32 hreg (by decide) (by rw [h21_gap_at_32]; decide)

end NonVacuityW11
