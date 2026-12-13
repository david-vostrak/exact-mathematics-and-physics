-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.RingNormalizer
import DiscreteMath.JetRingCore

namespace DiscreteMath.VariationalEulerLagrangeNoetherCert

open DiscreteMath.RingNormalizer
open DiscreteMath.JetRingCore

def jpow (x : Jet1) : Nat → Jet1
  | 0 => Jet1.one
  | k + 1 => Jet1.mul (jpow x k) x

def pd (a : Int) : Nat → Int
  | 0 => 0
  | k + 1 => ((k + 1 : Nat) : Int) * a ^ k

theorem jpow_re (a d : Int) (k : Nat) : (jpow ⟨a, d⟩ k).re = a ^ k := by
  induction k with
  | zero => simp only [jpow, Jet1.one]; int_ring
  | succ k ih => simp only [jpow, Jet1.mul]; rw [ih]; int_ring

theorem jpow_ep (a d : Int) (k : Nat) : (jpow ⟨a, d⟩ k).ep = pd a k * d := by
  induction k with
  | zero => simp only [jpow, Jet1.one, pd]; int_ring
  | succ k ih =>
    simp only [jpow, Jet1.mul]
    rw [ih, jpow_re]
    cases k with
    | zero => simp only [pd]; int_ring
    | succ j => simp only [pd]; int_ring

abbrev Lagrangian := List (Int × Nat × Nat)

def evalL : Lagrangian → Int → Int → Int
  | [], _, _ => 0
  | (c, i, j) :: t, a, b => c * a ^ i * b ^ j + evalL t a b

def d1L : Lagrangian → Int → Int → Int
  | [], _, _ => 0
  | (c, i, j) :: t, a, b => c * pd a i * b ^ j + d1L t a b

def d2L : Lagrangian → Int → Int → Int
  | [], _, _ => 0
  | (c, i, j) :: t, a, b => c * a ^ i * pd b j + d2L t a b

def evalLJ : Lagrangian → Jet1 → Jet1 → Jet1
  | [], _, _ => Jet1.zero
  | (c, i, j) :: t, X, Y => Jet1.add (Jet1.mul (Jet1.const c) (Jet1.mul (jpow X i) (jpow Y j))) (evalLJ t X Y)

theorem evalLJ_re (L : Lagrangian) (a da b db : Int) :
    (evalLJ L ⟨a, da⟩ ⟨b, db⟩).re = evalL L a b := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    obtain ⟨c, i, j⟩ := t
    simp only [evalLJ, evalL, Jet1.add, Jet1.mul, Jet1.const]
    rw [ih, jpow_re, jpow_re]
    int_ring

theorem evalLJ_ep (L : Lagrangian) (a da b db : Int) :
    (evalLJ L ⟨a, da⟩ ⟨b, db⟩).ep = d1L L a b * da + d2L L a b * db := by
  induction L with
  | nil => simp only [evalLJ, Jet1.zero, d1L, d2L]; int_ring
  | cons t L ih =>
    obtain ⟨c, i, j⟩ := t
    simp only [evalLJ, d1L, d2L, Jet1.add, Jet1.mul, Jet1.const]
    rw [ih, jpow_re, jpow_re, jpow_ep, jpow_ep]
    int_ring

theorem jet_evaluation_is_exact_first_variation (L : Lagrangian) (a da b db : Int) :
    evalLJ L ⟨a, da⟩ ⟨b, db⟩ = ⟨evalL L a b, d1L L a b * da + d2L L a b * db⟩ :=
  Jet1.ext' (evalLJ_re L a da b db) (evalLJ_ep L a da b db)

def actionJet (L : Lagrangian) (q0 q1 q2 δ : Int) : Jet1 :=
  Jet1.add (evalLJ L ⟨q0, 0⟩ ⟨q1, δ⟩) (evalLJ L ⟨q1, δ⟩ ⟨q2, 0⟩)

def delResidual (L : Lagrangian) (q0 q1 q2 : Int) : Int := d2L L q0 q1 + d1L L q1 q2

theorem action_value_unperturbed (L : Lagrangian) (q0 q1 q2 δ : Int) :
    (actionJet L q0 q1 q2 δ).re = evalL L q0 q1 + evalL L q1 q2 := by
  simp only [actionJet, Jet1.add]
  rw [evalLJ_re, evalLJ_re]

theorem action_first_variation (L : Lagrangian) (q0 q1 q2 δ : Int) :
    (actionJet L q0 q1 q2 δ).ep = δ * delResidual L q0 q1 q2 := by
  simp only [actionJet, Jet1.add, delResidual]
  rw [evalLJ_ep, evalLJ_ep]
  int_ring

theorem stationary_action_iff_discrete_euler_lagrange (L : Lagrangian) (q0 q1 q2 : Int) :
    (∀ δ : Int, (actionJet L q0 q1 q2 δ).ep = 0) ↔ delResidual L q0 q1 q2 = 0 := by
  constructor
  · intro h
    have h1 := h 1
    rw [action_first_variation, Int.one_mul] at h1
    exact h1
  · intro h δ
    rw [action_first_variation, h, Int.mul_zero]

def shiftInvariant (L : Lagrangian) : Prop := ∀ a b : Int, d1L L a b + d2L L a b = 0

theorem shift_invariance_is_infinitesimal_diagonal_translation (L : Lagrangian) :
    shiftInvariant L ↔ ∀ a b : Int, (evalLJ L ⟨a, 1⟩ ⟨b, 1⟩).ep = 0 := by
  constructor
  · intro h a b
    rw [evalLJ_ep, Int.mul_one, Int.mul_one]
    exact h a b
  · intro h a b
    have t := h a b
    rw [evalLJ_ep, Int.mul_one, Int.mul_one] at t
    exact t

def momentum (L : Lagrangian) (q : Nat → Int) (k : Nat) : Int := d2L L (q k) (q (k + 1))

def solvesDEL (L : Lagrangian) (q : Nat → Int) : Prop := ∀ k, delResidual L (q k) (q (k + 1)) (q (k + 1 + 1)) = 0

theorem discrete_noether_step (L : Lagrangian) (hL : shiftInvariant L) (q : Nat → Int) (hq : solvesDEL L q) (k : Nat) :
    momentum L q (k + 1) = momentum L q k := by
  have h1 := hL (q (k + 1)) (q (k + 1 + 1))
  have h2 := hq k
  simp only [delResidual] at h2
  simp only [momentum]
  omega

theorem discrete_noether_momentum_conservation (L : Lagrangian) (hL : shiftInvariant L) (q : Nat → Int)
    (hq : solvesDEL L q) (k : Nat) : momentum L q k = momentum L q 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [discrete_noether_step L hL q hq k, ih]

def freeLagrangian (m n : Int) : Lagrangian :=
  [(m, 2, 0), (-2 * m, 1, 1), (m, 0, 2), (-n, 1, 0), (n, 0, 1)]

theorem free_lagrangian_value (m n a b : Int) : evalL (freeLagrangian m n) a b = m * (b - a) ^ 2 + n * (b - a) := by
  simp only [freeLagrangian, evalL]
  int_ring

theorem free_lagrangian_shift_invariant (m n : Int) : shiftInvariant (freeLagrangian m n) := by
  intro a b
  simp only [freeLagrangian, d1L, d2L, pd]
  int_ring

theorem free_lagrangian_finite_translation_invariance (m n a b c : Int) :
    evalL (freeLagrangian m n) (a + c) (b + c) = evalL (freeLagrangian m n) a b := by
  rw [free_lagrangian_value, free_lagrangian_value]
  int_ring

theorem free_lagrangian_del_residual (m n q0 q1 q2 : Int) :
    delResidual (freeLagrangian m n) q0 q1 q2 = 2 * m * (2 * q1 - q0 - q2) := by
  simp only [delResidual, freeLagrangian, d1L, d2L, pd]
  int_ring

theorem free_lagrangian_momentum (m n : Int) (q : Nat → Int) (k : Nat) :
    momentum (freeLagrangian m n) q k = 2 * m * (q (k + 1) - q k) + n := by
  simp only [momentum, freeLagrangian, d2L, pd]
  int_ring

theorem free_particle_uniform_motion_conserves_momentum (m n q0 v : Int) (k : Nat) :
    momentum (freeLagrangian m n) (fun t => q0 + (t : Int) * v) k = 2 * m * v + n := by
  rw [free_lagrangian_momentum]
  int_ring

theorem free_particle_uniform_motion_solves_del (m n q0 v : Int) :
    solvesDEL (freeLagrangian m n) (fun t => q0 + (t : Int) * v) := by
  intro k
  rw [free_lagrangian_del_residual]
  int_ring

def harmonicLagrangian (m s : Int) : Lagrangian :=
  [(m, 2, 0), (-2 * m, 1, 1), (m, 0, 2), (-s, 2, 0)]

theorem harmonic_lagrangian_breaks_shift_invariance :
    d1L (harmonicLagrangian 1 1) 1 0 + d2L (harmonicLagrangian 1 1) 1 0 = -2 := by
  simp only [harmonicLagrangian, d1L, d2L, pd]
  decide

theorem harmonic_lagrangian_del_residual (m s q0 q1 q2 : Int) :
    delResidual (harmonicLagrangian m s) q0 q1 q2 = 2 * m * (2 * q1 - q0 - q2) - 2 * s * q1 := by
  simp only [delResidual, harmonicLagrangian, d1L, d2L, pd]
  int_ring

theorem discrete_variational_euler_lagrange_noether_synthesis :
    (∀ (L : Lagrangian) (a da b db : Int),
      evalLJ L ⟨a, da⟩ ⟨b, db⟩ = ⟨evalL L a b, d1L L a b * da + d2L L a b * db⟩) ∧
    (∀ (L : Lagrangian) (q0 q1 q2 δ : Int), (actionJet L q0 q1 q2 δ).ep = δ * delResidual L q0 q1 q2) ∧
    (∀ (L : Lagrangian) (q0 q1 q2 : Int),
      (∀ δ : Int, (actionJet L q0 q1 q2 δ).ep = 0) ↔ delResidual L q0 q1 q2 = 0) ∧
    (∀ (L : Lagrangian), shiftInvariant L → ∀ q, solvesDEL L q → ∀ k, momentum L q k = momentum L q 0) ∧
    (∀ m n, shiftInvariant (freeLagrangian m n)) ∧
    (∀ m n q0 q1 q2, delResidual (freeLagrangian m n) q0 q1 q2 = 2 * m * (2 * q1 - q0 - q2)) :=
  ⟨jet_evaluation_is_exact_first_variation, action_first_variation,
   stationary_action_iff_discrete_euler_lagrange, discrete_noether_momentum_conservation,
   free_lagrangian_shift_invariant, free_lagrangian_del_residual⟩

end DiscreteMath.VariationalEulerLagrangeNoetherCert
