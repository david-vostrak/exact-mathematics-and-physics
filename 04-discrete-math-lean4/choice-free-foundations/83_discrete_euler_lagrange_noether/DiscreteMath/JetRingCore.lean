-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.RingNormalizer

namespace DiscreteMath.JetRingCore

open DiscreteMath.RingNormalizer

structure Jet1 where
  re : Int
  ep : Int

namespace Jet1

def add (x y : Jet1) : Jet1 := ⟨x.re + y.re, x.ep + y.ep⟩
def mul (x y : Jet1) : Jet1 := ⟨x.re * y.re, x.re * y.ep + x.ep * y.re⟩
def neg (x : Jet1) : Jet1 := ⟨- x.re, - x.ep⟩
def zero : Jet1 := ⟨0, 0⟩
def one : Jet1 := ⟨1, 0⟩
def eps : Jet1 := ⟨0, 1⟩
def const (c : Int) : Jet1 := ⟨c, 0⟩

theorem ext' {x y : Jet1} (h1 : x.re = y.re) (h2 : x.ep = y.ep) : x = y := by
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      simp only at h1 h2
      subst h1
      subst h2
      rfl

theorem add_assoc (x y z : Jet1) : add (add x y) z = add x (add y z) :=
  ext' (by simp only [add]; int_ring) (by simp only [add]; int_ring)
theorem add_comm (x y : Jet1) : add x y = add y x :=
  ext' (by simp only [add]; int_ring) (by simp only [add]; int_ring)
theorem zero_add (x : Jet1) : add zero x = x :=
  ext' (by simp only [add, zero]; int_ring) (by simp only [add, zero]; int_ring)
theorem add_neg (x : Jet1) : add x (neg x) = zero :=
  ext' (by simp only [add, neg, zero]; int_ring) (by simp only [add, neg, zero]; int_ring)
theorem mul_assoc (x y z : Jet1) : mul (mul x y) z = mul x (mul y z) :=
  ext' (by simp only [mul]; int_ring) (by simp only [mul]; int_ring)
theorem mul_comm (x y : Jet1) : mul x y = mul y x :=
  ext' (by simp only [mul]; int_ring) (by simp only [mul]; int_ring)
theorem one_mul (x : Jet1) : mul one x = x :=
  ext' (by simp only [mul, one]; int_ring) (by simp only [mul, one]; int_ring)
theorem mul_add (x y z : Jet1) : mul x (add y z) = add (mul x y) (mul x z) :=
  ext' (by simp only [mul, add]; int_ring) (by simp only [mul, add]; int_ring)
theorem eps_sq_zero : mul eps eps = zero := rfl
theorem eps_ne_zero : eps ≠ zero := by
  intro h
  have h2 : eps.ep = zero.ep := by rw [h]
  simp only [eps, zero] at h2
  exact absurd h2 (by decide)

end Jet1

structure Jet2 where
  re : Int
  e1 : Int
  e2 : Int

namespace Jet2

def add (x y : Jet2) : Jet2 := ⟨x.re + y.re, x.e1 + y.e1, x.e2 + y.e2⟩
def mul (x y : Jet2) : Jet2 :=
  ⟨x.re * y.re, x.re * y.e1 + x.e1 * y.re, x.re * y.e2 + x.e1 * y.e1 + x.e2 * y.re⟩
def neg (x : Jet2) : Jet2 := ⟨- x.re, - x.e1, - x.e2⟩
def zero : Jet2 := ⟨0, 0, 0⟩
def one : Jet2 := ⟨1, 0, 0⟩
def eps : Jet2 := ⟨0, 1, 0⟩
def const (c : Int) : Jet2 := ⟨c, 0, 0⟩

theorem ext' {x y : Jet2} (h1 : x.re = y.re) (h2 : x.e1 = y.e1) (h3 : x.e2 = y.e2) : x = y := by
  cases x with
  | mk a b c =>
    cases y with
    | mk d e f =>
      simp only at h1 h2 h3
      subst h1
      subst h2
      subst h3
      rfl

theorem add_assoc (x y z : Jet2) : add (add x y) z = add x (add y z) :=
  ext' (by simp only [add]; int_ring) (by simp only [add]; int_ring) (by simp only [add]; int_ring)
theorem add_comm (x y : Jet2) : add x y = add y x :=
  ext' (by simp only [add]; int_ring) (by simp only [add]; int_ring) (by simp only [add]; int_ring)
theorem zero_add (x : Jet2) : add zero x = x :=
  ext' (by simp only [add, zero]; int_ring) (by simp only [add, zero]; int_ring)
    (by simp only [add, zero]; int_ring)
theorem add_neg (x : Jet2) : add x (neg x) = zero :=
  ext' (by simp only [add, neg, zero]; int_ring) (by simp only [add, neg, zero]; int_ring)
    (by simp only [add, neg, zero]; int_ring)
theorem mul_assoc (x y z : Jet2) : mul (mul x y) z = mul x (mul y z) :=
  ext' (by simp only [mul]; int_ring) (by simp only [mul]; int_ring) (by simp only [mul]; int_ring)
theorem mul_comm (x y : Jet2) : mul x y = mul y x :=
  ext' (by simp only [mul]; int_ring) (by simp only [mul]; int_ring) (by simp only [mul]; int_ring)
theorem one_mul (x : Jet2) : mul one x = x :=
  ext' (by simp only [mul, one]; int_ring) (by simp only [mul, one]; int_ring)
    (by simp only [mul, one]; int_ring)
theorem mul_add (x y z : Jet2) : mul x (add y z) = add (mul x y) (mul x z) :=
  ext' (by simp only [mul, add]; int_ring) (by simp only [mul, add]; int_ring)
    (by simp only [mul, add]; int_ring)
theorem eps_cubed_zero : mul eps (mul eps eps) = zero := rfl
theorem eps_sq_ne_zero : mul eps eps ≠ zero := by
  intro h
  have h2 : (mul eps eps).e2 = zero.e2 := by rw [h]
  simp only [mul, eps, zero] at h2
  exact absurd h2 (by decide)

end Jet2

def ladd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: ladd p q

def evalP : List Int → Int → Int
  | [], _ => 0
  | a :: q, x => a + x * evalP q x

def hs : Nat → List Int → List Int
  | 0, p => p
  | _ + 1, [] => []
  | k + 1, _ :: q => ladd (0 :: hs (k + 1) q) (hs k q)

def derivP (p : List Int) : List Int := hs 1 p

theorem hs_zero (p : List Int) : hs 0 p = p := by
  cases p <;> rfl

theorem evalP_ladd (p q : List Int) (x : Int) : evalP (ladd p q) x = evalP p x + evalP q x := by
  induction p generalizing q with
  | nil => simp only [ladd, evalP, Int.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [ladd, evalP, Int.add_zero]
    | cons b q => simp only [ladd, evalP, ih]; int_ring

theorem evalP_cons_zero (q : List Int) (x : Int) : evalP (0 :: q) x = x * evalP q x := by
  simp only [evalP, Int.zero_add]

theorem evalP_hs_succ_cons (k : Nat) (a : Int) (q : List Int) (x : Int) :
    evalP (hs (k + 1) (a :: q)) x = x * evalP (hs (k + 1) q) x + evalP (hs k q) x := by
  simp only [hs, evalP_ladd, evalP_cons_zero]

theorem evalP_derivP_cons (a : Int) (q : List Int) (x : Int) :
    evalP (derivP (a :: q)) x = evalP q x + x * evalP (derivP q) x := by
  unfold derivP
  rw [evalP_hs_succ_cons, hs_zero]
  exact Int.add_comm _ _

def evalJ1 : List Int → Jet1 → Jet1
  | [], _ => Jet1.zero
  | a :: q, X => Jet1.add (Jet1.const a) (Jet1.mul X (evalJ1 q X))

def evalJ2 : List Int → Jet2 → Jet2
  | [], _ => Jet2.zero
  | a :: q, X => Jet2.add (Jet2.const a) (Jet2.mul X (evalJ2 q X))

theorem jet1_deriv_proj (p : List Int) (x : Int) :
    evalJ1 p ⟨x, 1⟩ = ⟨evalP p x, evalP (derivP p) x⟩ := by
  induction p with
  | nil => rfl
  | cons a q ih =>
    simp only [evalJ1, ih]
    apply Jet1.ext'
    · simp only [Jet1.add, Jet1.mul, Jet1.const, evalP]
    · simp only [Jet1.add, Jet1.mul, Jet1.const, evalP_derivP_cons]
      int_ring

theorem jet1_tangent_linear (p : List Int) (x t : Int) :
    evalJ1 p ⟨x, t⟩ = ⟨evalP p x, t * evalP (derivP p) x⟩ := by
  induction p with
  | nil => apply Jet1.ext' <;> simp only [evalJ1, Jet1.zero, evalP, derivP, hs, Int.mul_zero]
  | cons a q ih =>
    simp only [evalJ1, ih]
    apply Jet1.ext'
    · simp only [Jet1.add, Jet1.mul, Jet1.const, evalP]
    · simp only [Jet1.add, Jet1.mul, Jet1.const, evalP_derivP_cons]
      int_ring

theorem jet2_hessian_proj (p : List Int) (x : Int) :
    evalJ2 p ⟨x, 1, 0⟩ = ⟨evalP p x, evalP (hs 1 p) x, evalP (hs 2 p) x⟩ := by
  induction p with
  | nil => rfl
  | cons a q ih =>
    simp only [evalJ2, ih]
    apply Jet2.ext'
    · simp only [Jet2.add, Jet2.mul, Jet2.const, evalP]
    · simp only [Jet2.add, Jet2.mul, Jet2.const]
      rw [evalP_hs_succ_cons, hs_zero]
      int_ring
    · simp only [Jet2.add, Jet2.mul, Jet2.const, evalP_hs_succ_cons]
      int_ring

theorem hessian_is_half_second_derivative (p : List Int) (x : Int) :
    evalP (derivP (derivP p)) x = 2 * evalP (hs 2 p) x := by
  induction p with
  | nil => rfl
  | cons a q ih =>
    have hq : derivP (a :: q) = ladd (0 :: derivP q) q := by
      unfold derivP
      simp only [hs]
    rw [hq]
    have hl2 : ∀ u v : List Int, evalP (derivP (ladd u v)) x = evalP (derivP u) x + evalP (derivP v) x := by
      intro u
      induction u with
      | nil => intro v; simp only [ladd, derivP, hs, evalP, Int.zero_add]
      | cons c u ihu =>
        intro v
        cases v with
        | nil => simp only [ladd, derivP, hs, evalP, Int.add_zero]
        | cons d v =>
          simp only [ladd]
          rw [evalP_derivP_cons, evalP_derivP_cons, evalP_derivP_cons, evalP_ladd]
          rw [ihu v]
          int_ring
    rw [hl2, evalP_derivP_cons, ih, evalP_hs_succ_cons]
    simp only [derivP]
    int_ring


end DiscreteMath.JetRingCore
