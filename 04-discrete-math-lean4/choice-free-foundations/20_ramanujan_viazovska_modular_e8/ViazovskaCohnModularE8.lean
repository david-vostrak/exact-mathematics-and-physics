-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  ViazovskaCohnModularE8.lean
  Choice-Free, Axiom-Free (`[]`), Init-Only Lean 4.34.1 Certification of:
    1. Ramanujan's Quasimodular Differential Algebra (E_2, E_4, E_6, Delta),
       Serre Derivative Closure, Viazovska's Weight-(-2) Magic Numerator
       Phi_0 = (E_2 E_4 - E_6)^2, S-Transformation Decomposition, and
       CKMRV Leech Lattice Weight-12 Modular Decomposition.
    2. Concrete Formal Power Series Certification in Z[q]/(q^5) of
       Delta, Phi_0 = O(q^2), phi_0 = 518400 q + ..., and
       Theta_{Lambda_24} = 1 + 0*q + 196560 q^2 + 16773120 q^3 + 398034000 q^4.
    3. Verified Bivariate Polynomial Reflection Engine in Z[x, d] (0 axioms)
       proving Jacobi's Discriminant Identity, Viazovska's Gamma(2) Identity
       psi_S - psi_I - psi_T = E_4 E_6 / Delta, Odlyzko-Sloane E_8,
       Cohn-Kumar E_8 Riesz s=2 Hermite Majorization, and Levenshtein Leech.
    4. Constructive Delsarte Kissing LP Soundness + Complementary Slackness
       and Cohn-Kumar Universal Optimality Energy LP Soundness + Global Optimality.
    5. Exact Algebraic Sharpness for E_8 (240, 7-design, Riesz s=2 energy 33100)
       and Lambda_24 (196560, 11-design), and Explicit Rational S^3 Refutation
       of Universal Optimality of the 24-cell (D_4).

  Zero Mathlib. Zero Classical.choice. Zero sorry. Zero native_decide.
-/

namespace ViazovskaCohnModularE8

-- ============================================================================
-- SECTION 1: ABSTRACT COMMUTATIVE RING & RAMANUJAN DIFFERENTIAL ALGEBRA
-- ============================================================================

class CRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section CRingBasic

variable {R : Type u} [CRing R]

instance : Zero R := ⟨CRing.zero⟩
instance : One R := ⟨CRing.one⟩
instance : Add R := ⟨CRing.add⟩
instance : Neg R := ⟨CRing.neg⟩
instance : Mul R := ⟨CRing.mul⟩
instance : Sub R := ⟨fun a b => CRing.add a (CRing.neg b)⟩

def ofNatR : Nat → R
  | 0 => 0
  | n + 1 => ofNatR n + 1

theorem r_add_assoc (a b c : R) : (a + b) + c = a + (b + c) := CRing.add_assoc a b c
theorem r_add_comm (a b : R) : a + b = b + a := CRing.add_comm a b
theorem r_zero_add (a : R) : 0 + a = a := CRing.zero_add a
theorem r_add_zero (a : R) : a + 0 = a := by rw [r_add_comm, r_zero_add]
theorem r_add_left_neg (a : R) : -a + a = 0 := CRing.add_left_neg a
theorem r_add_right_neg (a : R) : a + -a = 0 := by rw [r_add_comm, r_add_left_neg]
theorem r_mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := CRing.mul_assoc a b c
theorem r_mul_comm (a b : R) : a * b = b * a := CRing.mul_comm a b
theorem r_one_mul (a : R) : 1 * a = a := CRing.one_mul a
theorem r_mul_one (a : R) : a * 1 = a := by rw [r_mul_comm, r_one_mul]
theorem r_left_distrib (a b c : R) : a * (b + c) = a * b + a * c := CRing.left_distrib a b c
theorem r_right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [r_mul_comm, r_left_distrib, r_mul_comm c a, r_mul_comm c b]
theorem r_sub_eq_add_neg (a b : R) : a - b = a + -b := rfl

theorem r_add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (CRing.add (-a)) h
  rw [← r_add_assoc, ← r_add_assoc, r_add_left_neg, r_zero_add, r_zero_add] at h1
  exact h1

theorem r_mul_zero (a : R) : a * 0 = 0 := by
  apply r_add_left_cancel (a := a * 0)
  rw [← r_left_distrib, r_add_zero, r_add_zero]

theorem r_zero_mul (a : R) : 0 * a = 0 := by rw [r_mul_comm, r_mul_zero]

theorem r_neg_unique {a b : R} (h : a + b = 0) : b = -a := by
  apply r_add_left_cancel (a := a)
  rw [h, r_add_right_neg]

theorem r_neg_neg (a : R) : -(-a) = a := by
  symm; apply r_neg_unique; exact r_add_left_neg a

theorem r_neg_zero : -(0 : R) = 0 := by
  symm; apply r_neg_unique; exact r_zero_add 0

theorem r_neg_add (a b : R) : -(a + b) = -a + -b := by
  symm; apply r_neg_unique
  calc (a + b) + (-a + -b)
      = (a + -a) + (b + -b) := by
          rw [r_add_assoc, ← r_add_assoc b (-a) (-b), r_add_comm b (-a),
              r_add_assoc (-a) b (-b), ← r_add_assoc]
    _ = 0 + 0 := by rw [r_add_right_neg, r_add_right_neg]
    _ = 0 := r_zero_add 0

theorem r_mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply r_neg_unique
  rw [← r_left_distrib, r_add_right_neg, r_mul_zero]

theorem r_neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [r_mul_comm, r_mul_neg, r_mul_comm]

theorem r_sub_self (a : R) : a - a = 0 := r_add_right_neg a

theorem r_left_distrib_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [r_sub_eq_add_neg, r_left_distrib, r_mul_neg]; rfl

theorem r_right_distrib_sub (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [r_sub_eq_add_neg, r_right_distrib, r_neg_mul]; rfl

theorem r_ofNat_add (m n : Nat) : (ofNatR (m + n) : R) = ofNatR m + ofNatR n := by
  induction n with
  | zero => rw [Nat.add_zero]; symm; exact r_add_zero _
  | succ k ih =>
      rw [Nat.add_succ]
      change ofNatR (m + k) + 1 = ofNatR m + (ofNatR k + 1)
      rw [ih, r_add_assoc]

theorem r_ofNat_mul (m n : Nat) : (ofNatR (m * n) : R) = ofNatR m * ofNatR n := by
  induction n with
  | zero => rw [Nat.mul_zero]; change (0 : R) = ofNatR m * 0; rw [r_mul_zero]
  | succ k ih =>
      rw [Nat.mul_succ, r_ofNat_add, ih]
      change ofNatR m * ofNatR k + ofNatR m = ofNatR m * (ofNatR k + 1)
      rw [r_left_distrib, r_mul_one]

theorem r_ofNat_2 : (ofNatR 2 : R) = 1 + 1 := by
  change (0 + 1) + 1 = 1 + 1; rw [r_zero_add]

theorem r_two_mul (a : R) : ofNatR 2 * a = a + a := by
  rw [r_ofNat_2, r_right_distrib, r_one_mul]

/-- Commutative ring equipped with a derivation `D` satisfying Ramanujan's
    quasimodular differential system for `E2, E4, E6`. -/
structure RamanujanDiffAlg (R : Type u) [CRing R] where
  D : R → R
  D_add : ∀ a b : R, D (a + b) = D a + D b
  D_mul : ∀ a b : R, D (a * b) = D a * b + a * D b
  E2 : R
  E4 : R
  E6 : R
  ram_E2 : ofNatR 12 * D E2 = E2 * E2 - E4
  ram_E4 : ofNatR 3 * D E4 = E2 * E4 - E6
  ram_E6 : ofNatR 2 * D E6 = E2 * E6 - E4 * E4

namespace RamanujanDiffAlg

variable {R : Type u} [CRing R] (A : RamanujanDiffAlg R)

theorem D_zero : A.D 0 = 0 := by
  apply r_add_left_cancel (a := A.D 0)
  rw [← A.D_add, r_add_zero, r_add_zero]

theorem D_neg (a : R) : A.D (-a) = -(A.D a) := by
  apply r_neg_unique
  rw [← A.D_add, r_add_right_neg, A.D_zero]

theorem D_sub (a b : R) : A.D (a - b) = A.D a - A.D b := by
  rw [r_sub_eq_add_neg, A.D_add, A.D_neg]; rfl

theorem D_one : A.D 1 = 0 := by
  have h : A.D (1 * 1) = A.D 1 * 1 + 1 * A.D 1 := A.D_mul 1 1
  rw [r_one_mul, r_mul_one, r_one_mul] at h
  apply r_add_left_cancel (a := A.D 1)
  rw [r_add_zero]
  exact h.symm

theorem D_ofNat (n : Nat) : A.D (ofNatR n) = 0 := by
  induction n with
  | zero => exact A.D_zero
  | succ k ih =>
      change A.D (ofNatR k + 1) = 0
      rw [A.D_add, ih, A.D_one, r_zero_add]

theorem D_ofNat_mul (n : Nat) (a : R) : A.D (ofNatR n * a) = ofNatR n * A.D a := by
  rw [A.D_mul, A.D_ofNat, r_zero_mul, r_zero_add]

theorem D_sq (a : R) : A.D (a * a) = ofNatR 2 * a * A.D a := by
  rw [A.D_mul, r_mul_comm (A.D a) a, ← r_two_mul (a * A.D a), ← r_mul_assoc]

theorem D_cube (a : R) : A.D (a * a * a) = ofNatR 3 * (a * a) * A.D a := by
  rw [A.D_mul, A.D_sq]
  calc ofNatR 2 * a * A.D a * a + a * a * A.D a
      = ofNatR 2 * (a * a * A.D a) + a * a * A.D a := by
          congr 1
          rw [r_mul_assoc, r_mul_assoc, r_mul_comm (A.D a) a, ← r_mul_assoc a a (A.D a)]
    _ = (ofNatR 2 + 1) * (a * a * A.D a) := by
          rw [r_right_distrib, r_one_mul]
    _ = ofNatR 3 * (a * a) * A.D a := by
          rw [← r_mul_assoc]; rfl

/-- Cleared-denominator discriminant `Delta_num = E_4^3 - E_6^2 = 1728 * Delta`. -/
def Delta_num : R := A.E4 * A.E4 * A.E4 - A.E6 * A.E6

/-- Viazovska's Section 5 numerator `Phi_0 = (E_2 E_4 - E_6)^2`. -/
def Phi0 : R := (A.E2 * A.E4 - A.E6) * (A.E2 * A.E4 - A.E6)

/-- Viazovska's intermediate S-transform numerator `Phi_{-2} = E_4 (E_2 E_4 - E_6)`. -/
def Phi_m2 : R := A.E4 * (A.E2 * A.E4 - A.E6)

/-- Viazovska's leading-pole S-transform numerator `Phi_{-4} = E_4^2`. -/
def Phi_m4 : R := A.E4 * A.E4

/-- Exact Discriminant Differentiation Identity: `D(E_4^3 - E_6^2) = E_2 * (E_4^3 - E_6^2)`. -/
theorem ramanujan_D_Delta_num : A.D A.Delta_num = A.E2 * A.Delta_num := by
  unfold Delta_num
  rw [A.D_sub, A.D_cube, A.D_sq]
  have h1 : ofNatR 3 * (A.E4 * A.E4) * A.D A.E4 = (A.E4 * A.E4) * (A.E2 * A.E4 - A.E6) := by
    calc ofNatR 3 * (A.E4 * A.E4) * A.D A.E4
        = (A.E4 * A.E4) * (ofNatR 3 * A.D A.E4) := by
            rw [r_mul_comm (ofNatR 3) (A.E4 * A.E4), r_mul_assoc]
      _ = (A.E4 * A.E4) * (A.E2 * A.E4 - A.E6) := by rw [A.ram_E4]
  have h2 : ofNatR 2 * A.E6 * A.D A.E6 = A.E6 * (A.E2 * A.E6 - A.E4 * A.E4) := by
    calc ofNatR 2 * A.E6 * A.D A.E6
        = A.E6 * (ofNatR 2 * A.D A.E6) := by
            rw [r_mul_comm (ofNatR 2) A.E6, r_mul_assoc]
      _ = A.E6 * (A.E2 * A.E6 - A.E4 * A.E4) := by rw [A.ram_E6]
  rw [h1, h2, r_left_distrib_sub, r_left_distrib_sub, r_left_distrib_sub]
  have ha : (A.E4 * A.E4) * (A.E2 * A.E4) = A.E2 * (A.E4 * A.E4 * A.E4) := by
    rw [r_mul_comm A.E2 A.E4, ← r_mul_assoc, r_mul_comm (A.E4 * A.E4 * A.E4) A.E2]
  have hb : A.E6 * (A.E2 * A.E6) = A.E2 * (A.E6 * A.E6) := by
    rw [← r_mul_assoc, r_mul_comm A.E6 A.E2, r_mul_assoc]
  have hc : A.E6 * (A.E4 * A.E4) = (A.E4 * A.E4) * A.E6 := r_mul_comm _ _
  rw [ha, hb, hc]
  rw [r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg]
  rw [r_neg_add, r_neg_neg]
  calc A.E2 * (A.E4 * A.E4 * A.E4) + -(A.E4 * A.E4 * A.E6) +
        (-(A.E2 * (A.E6 * A.E6)) + A.E4 * A.E4 * A.E6)
      = A.E2 * (A.E4 * A.E4 * A.E4) + -(A.E2 * (A.E6 * A.E6)) +
        (-(A.E4 * A.E4 * A.E6) + A.E4 * A.E4 * A.E6) := by
          rw [r_add_assoc, ← r_add_assoc (-(A.E4 * A.E4 * A.E6)) (-(A.E2 * (A.E6 * A.E6))),
              r_add_comm (-(A.E4 * A.E4 * A.E6)) (-(A.E2 * (A.E6 * A.E6))),
              r_add_assoc (-(A.E2 * (A.E6 * A.E6))), ← r_add_assoc]
    _ = A.E2 * (A.E4 * A.E4 * A.E4) + -(A.E2 * (A.E6 * A.E6)) + 0 := by
          rw [r_add_left_neg]
    _ = A.E2 * (A.E4 * A.E4 * A.E4) + -(A.E2 * (A.E6 * A.E6)) := r_add_zero _

/-- Exact Discriminant Differentiation Identity in any 1728-cancellative ring / Q-algebra:
    if `1728 * Delta = E_4^3 - E_6^2`, then `D(Delta) = E_2 * Delta`. -/
theorem ramanujan_D_Delta (Delta : R)
    (hDelta : ofNatR 1728 * Delta = A.Delta_num)
    (hcancel : ∀ x y : R, ofNatR 1728 * x = ofNatR 1728 * y → x = y) :
    A.D Delta = A.E2 * Delta := by
  apply hcancel
  calc ofNatR 1728 * A.D Delta
      = A.D (ofNatR 1728 * Delta) := (A.D_ofNat_mul 1728 Delta).symm
    _ = A.D A.Delta_num := by rw [hDelta]
    _ = A.E2 * A.Delta_num := A.ramanujan_D_Delta_num
    _ = A.E2 * (ofNatR 1728 * Delta) := by rw [hDelta]
    _ = ofNatR 1728 * (A.E2 * Delta) := by
          rw [← r_mul_assoc, r_mul_comm A.E2 (ofNatR 1728), r_mul_assoc]

/-- Cleared-denominator Serre derivative of weight `k`: `12 * partial_k(F) = 12 D(F) - k E_2 F`. -/
def serre12 (k : Nat) (F : R) : R :=
  ofNatR 12 * A.D F - ofNatR k * A.E2 * F

/-- Serre derivative satisfies the graded Leibniz rule of weight `+2`. -/
theorem serre12_leibniz (k l : Nat) (F G : R) :
    A.serre12 (k + l) (F * G) = A.serre12 k F * G + F * A.serre12 l G := by
  unfold serre12
  rw [A.D_mul, r_left_distrib, r_ofNat_add, r_right_distrib, r_right_distrib]
  rw [r_right_distrib_sub, r_left_distrib_sub]
  have h1 : ofNatR 12 * (A.D F * G) = (ofNatR 12 * A.D F) * G := (r_mul_assoc _ _ _).symm
  have h2 : ofNatR 12 * (F * A.D G) = F * (ofNatR 12 * A.D G) := by
    rw [← r_mul_assoc, r_mul_comm (ofNatR 12) F, r_mul_assoc]
  have h3 : ofNatR k * A.E2 * (F * G) = (ofNatR k * A.E2 * F) * G := (r_mul_assoc _ _ _).symm
  have h4 : ofNatR l * A.E2 * (F * G) = F * (ofNatR l * A.E2 * G) := by
    rw [← r_mul_assoc, r_mul_comm (ofNatR l * A.E2) F, r_mul_assoc]
  rw [h1, h2, h3, h4]
  rw [r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg, r_neg_add]
  rw [r_add_assoc, ← r_add_assoc (F * (ofNatR 12 * A.D G)) (-(ofNatR k * A.E2 * F * G)),
      r_add_comm (F * (ofNatR 12 * A.D G)) (-(ofNatR k * A.E2 * F * G)),
      r_add_assoc (-(ofNatR k * A.E2 * F * G)), ← r_add_assoc]

/-- Exact weight-4 Serre derivative: `12 * partial_4(E_4) = -4 * E_6` (i.e. `partial_4 E_4 = -E_6 / 3`). -/
theorem serre12_E4 : A.serre12 4 A.E4 = -(ofNatR 4 * A.E6) := by
  unfold serre12
  have h12 : (ofNatR 12 : R) = ofNatR 4 * ofNatR 3 := r_ofNat_mul 4 3
  rw [h12, r_mul_assoc, A.ram_E4, r_left_distrib_sub, ← r_mul_assoc]
  rw [r_sub_eq_add_neg, r_sub_eq_add_neg, r_add_comm (ofNatR 4 * A.E2 * A.E4) (-(ofNatR 4 * A.E6))]
  rw [r_add_assoc, r_add_right_neg, r_add_zero]

/-- Exact weight-6 Serre derivative: `12 * partial_6(E_6) = -6 * E_4^2` (i.e. `partial_6 E_6 = -E_4^2 / 2`). -/
theorem serre12_E6 : A.serre12 6 A.E6 = -(ofNatR 6 * (A.E4 * A.E4)) := by
  unfold serre12
  have h12 : (ofNatR 12 : R) = ofNatR 6 * ofNatR 2 := r_ofNat_mul 6 2
  rw [h12, r_mul_assoc, A.ram_E6, r_left_distrib_sub, ← r_mul_assoc]
  rw [r_sub_eq_add_neg, r_sub_eq_add_neg, r_add_comm (ofNatR 6 * A.E2 * A.E6) (-(ofNatR 6 * (A.E4 * A.E4)))]
  rw [r_add_assoc, r_add_right_neg, r_add_zero]

/-- The modular discriminant is a Serre constant: `partial_12(Delta) = 0`. -/
theorem serre12_Delta_num : A.serre12 12 A.Delta_num = 0 := by
  unfold serre12
  rw [A.ramanujan_D_Delta_num, r_mul_assoc, r_sub_self]

/-- Exact 2nd-order Serre modular ODE for `E_4`: `partial_6(partial_4(E_4)) = (1/6) E_4^2`
    (cleared form: `serre12 6 (serre12 4 E_4) = 24 * E_4^2`). -/
theorem serre12_second_order_E4 : A.serre12 6 (A.serre12 4 A.E4) = ofNatR 24 * (A.E4 * A.E4) := by
  rw [A.serre12_E4]
  unfold serre12
  rw [A.D_neg, A.D_ofNat_mul, r_mul_neg, r_mul_neg]
  have hmul : ofNatR 12 * (ofNatR 4 * A.D A.E6) = ofNatR 4 * (ofNatR 12 * A.D A.E6) := by
    rw [← r_mul_assoc, r_mul_comm (ofNatR 12) (ofNatR 4), r_mul_assoc]
  have hmul2 : ofNatR 6 * A.E2 * (ofNatR 4 * A.E6) = ofNatR 4 * (ofNatR 6 * A.E2 * A.E6) := by
    rw [← r_mul_assoc, r_mul_comm (ofNatR 6 * A.E2) (ofNatR 4), r_mul_assoc, r_mul_assoc]
  rw [hmul, hmul2, r_sub_eq_add_neg, r_neg_neg]
  have hs6 : ofNatR 12 * A.D A.E6 - ofNatR 6 * A.E2 * A.E6 = -(ofNatR 6 * (A.E4 * A.E4)) := A.serre12_E6
  calc -(ofNatR 4 * (ofNatR 12 * A.D A.E6)) + ofNatR 4 * (ofNatR 6 * A.E2 * A.E6)
      = -(ofNatR 4 * (ofNatR 12 * A.D A.E6 - ofNatR 6 * A.E2 * A.E6)) := by
          rw [r_left_distrib_sub, r_sub_eq_add_neg, r_neg_add, r_neg_neg]
    _ = -(ofNatR 4 * -(ofNatR 6 * (A.E4 * A.E4))) := by rw [hs6]
    _ = ofNatR 4 * (ofNatR 6 * (A.E4 * A.E4)) := by rw [r_mul_neg, r_neg_neg]
    _ = ofNatR 24 * (A.E4 * A.E4) := by rw [← r_mul_assoc, ← r_ofNat_mul]

/-- Viazovska (2017) Section 5 identity: `Phi_0 = (E_2 E_4 - E_6)^2 = 9 * (D E_4)^2`. -/
theorem viazovska_Phi0_eq_9_DE4_sq :
    A.Phi0 = ofNatR 9 * (A.D A.E4 * A.D A.E4) := by
  unfold Phi0
  rw [← A.ram_E4]
  calc (ofNatR 3 * A.D A.E4) * (ofNatR 3 * A.D A.E4)
      = (ofNatR 3 * ofNatR 3) * (A.D A.E4 * A.D A.E4) := by
          rw [r_mul_assoc, ← r_mul_assoc (A.D A.E4) (ofNatR 3),
              r_mul_comm (A.D A.E4) (ofNatR 3), r_mul_assoc (ofNatR 3), ← r_mul_assoc]
    _ = ofNatR 9 * (A.D A.E4 * A.D A.E4) := by rw [← r_ofNat_mul]

/-- Viazovska (2017) S-Transformation Algebraic Decomposition:
    Under the modular shift `E_2 -> E_2 + alpha` (`alpha = 6 / (i pi z)`),
    `((E_2 + alpha) E_4 - E_6)^2 = Phi_0 + 2 alpha Phi_{-2} + alpha^2 Phi_{-4}`. -/
theorem viazovska_S_transform_expansion (alpha : R) :
    ((A.E2 + alpha) * A.E4 - A.E6) * ((A.E2 + alpha) * A.E4 - A.E6) =
    A.Phi0 + ofNatR 2 * alpha * A.Phi_m2 + (alpha * alpha) * A.Phi_m4 := by
  unfold Phi0 Phi_m2 Phi_m4
  let X := A.E2 * A.E4 - A.E6
  let Y := alpha * A.E4
  change ((A.E2 + alpha) * A.E4 - A.E6) * ((A.E2 + alpha) * A.E4 - A.E6) =
         X * X + ofNatR 2 * alpha * (A.E4 * X) + (alpha * alpha) * (A.E4 * A.E4)
  have hXY : (A.E2 + alpha) * A.E4 - A.E6 = X + Y := by
    change (A.E2 + alpha) * A.E4 - A.E6 = (A.E2 * A.E4 - A.E6) + alpha * A.E4
    rw [r_right_distrib, r_sub_eq_add_neg, r_sub_eq_add_neg]
    rw [r_add_assoc, r_add_comm (alpha * A.E4) (-A.E6), ← r_add_assoc]
  rw [hXY, r_left_distrib, r_right_distrib, r_right_distrib]
  have hmid : Y * X + X * Y = ofNatR 2 * alpha * (A.E4 * X) := by
    rw [r_mul_comm Y X, ← r_two_mul (X * Y)]
    change ofNatR 2 * (X * (alpha * A.E4)) = ofNatR 2 * alpha * (A.E4 * X)
    rw [r_mul_comm X (alpha * A.E4), r_mul_assoc alpha A.E4 X, ← r_mul_assoc]
  have hsq : Y * Y = (alpha * alpha) * (A.E4 * A.E4) := by
    change (alpha * A.E4) * (alpha * A.E4) = (alpha * alpha) * (A.E4 * A.E4)
    rw [r_mul_assoc, ← r_mul_assoc A.E4 alpha A.E4, r_mul_comm A.E4 alpha,
        r_mul_assoc alpha A.E4 A.E4, ← r_mul_assoc]
  rw [r_add_assoc, ← r_add_assoc (Y * X) (X * Y) (Y * Y), hmid, hsq, ← r_add_assoc]

/-- Exact derivative of Viazovska's base factor `E_2 E_4 - E_6`:
    `12 D(E_2 E_4 - E_6) = 5 * (E_2^2 E_4 - 2 E_2 E_6 + E_4^2)`. -/
theorem viazovska_D_E2E4_minus_E6 :
    ofNatR 12 * A.D (A.E2 * A.E4 - A.E6) =
    ofNatR 5 * (A.E2 * A.E2 * A.E4 - ofNatR 2 * (A.E2 * A.E6) + A.E4 * A.E4) := by
  rw [A.D_sub, A.D_mul, r_left_distrib_sub, r_left_distrib]
  have t1 : ofNatR 12 * (A.D A.E2 * A.E4) = A.E2 * A.E2 * A.E4 - A.E4 * A.E4 := by
    rw [← r_mul_assoc, A.ram_E2, r_right_distrib_sub]
  have t2 : ofNatR 12 * (A.E2 * A.D A.E4) =
      ofNatR 4 * (A.E2 * A.E2 * A.E4) - ofNatR 4 * (A.E2 * A.E6) := by
    have h12 : (ofNatR 12 : R) = ofNatR 4 * ofNatR 3 := r_ofNat_mul 4 3
    rw [h12, r_mul_assoc, ← r_mul_assoc (ofNatR 3) A.E2, r_mul_comm (ofNatR 3) A.E2,
        r_mul_assoc A.E2 (ofNatR 3), A.ram_E4, r_left_distrib_sub, r_left_distrib_sub,
        ← r_mul_assoc A.E2 A.E2 A.E4]
  have t3 : ofNatR 12 * A.D A.E6 =
      ofNatR 6 * (A.E2 * A.E6) - ofNatR 6 * (A.E4 * A.E4) := by
    have h12 : (ofNatR 12 : R) = ofNatR 6 * ofNatR 2 := r_ofNat_mul 6 2
    rw [h12, r_mul_assoc, A.ram_E6, r_left_distrib_sub]
  rw [t1, t2, t3]
  let P := A.E2 * A.E2 * A.E4
  let Q := A.E2 * A.E6
  let S := A.E4 * A.E4
  change (P - S) + (ofNatR 4 * P - ofNatR 4 * Q) - (ofNatR 6 * Q - ofNatR 6 * S) =
         ofNatR 5 * (P - ofNatR 2 * Q + S)
  have h5P : P + ofNatR 4 * P = ofNatR 5 * P := by
    have h : (1 : R) + ofNatR 4 = ofNatR 5 := by rw [r_add_comm]; rfl
    calc P + ofNatR 4 * P = 1 * P + ofNatR 4 * P := by rw [r_one_mul]
      _ = (1 + ofNatR 4) * P := (r_right_distrib _ _ _).symm
      _ = ofNatR 5 * P := by rw [h]
  have h10Q : ofNatR 4 * Q + ofNatR 6 * Q = ofNatR 5 * (ofNatR 2 * Q) := by
    have h10 : (ofNatR 4 : R) + ofNatR 6 = ofNatR 5 * ofNatR 2 := by
      rw [← r_ofNat_add, ← r_ofNat_mul]
    rw [← r_right_distrib, h10, r_mul_assoc]
  have h5S : -(S) + ofNatR 6 * S = ofNatR 5 * S := by
    have h6 : (ofNatR 6 : R) = 1 + ofNatR 5 := by rw [r_add_comm]; rfl
    rw [h6, r_right_distrib, r_one_mul, ← r_add_assoc, r_add_left_neg, r_zero_add]
  rw [r_left_distrib, r_left_distrib_sub, r_sub_eq_add_neg, r_sub_eq_add_neg,
      r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg, r_neg_add, r_neg_neg]
  have htail : (-S + -(ofNatR 4 * Q)) + (-(ofNatR 6 * Q) + ofNatR 6 * S) =
               (-(ofNatR 4 * Q) + -(ofNatR 6 * Q)) + (-S + ofNatR 6 * S) := by
    rw [r_add_comm (-S) (-(ofNatR 4 * Q)), r_add_assoc (-(ofNatR 4 * Q)) (-S),
        ← r_add_assoc (-S) (-(ofNatR 6 * Q)), r_add_comm (-S) (-(ofNatR 6 * Q)),
        r_add_assoc (-(ofNatR 6 * Q)) (-S), ← r_add_assoc (-(ofNatR 4 * Q))]
  calc (P + -S) + (ofNatR 4 * P + -(ofNatR 4 * Q)) + (-(ofNatR 6 * Q) + ofNatR 6 * S)
      = ((P + ofNatR 4 * P) + (-S + -(ofNatR 4 * Q))) + (-(ofNatR 6 * Q) + ofNatR 6 * S) := by
          congr 1
          rw [r_add_assoc P (-S), ← r_add_assoc (-S) (ofNatR 4 * P), r_add_comm (-S) (ofNatR 4 * P),
              r_add_assoc (ofNatR 4 * P) (-S), ← r_add_assoc P (ofNatR 4 * P)]
    _ = (P + ofNatR 4 * P) + ((-S + -(ofNatR 4 * Q)) + (-(ofNatR 6 * Q) + ofNatR 6 * S)) :=
          r_add_assoc _ _ _
    _ = (P + ofNatR 4 * P) + ((-(ofNatR 4 * Q) + -(ofNatR 6 * Q)) + (-S + ofNatR 6 * S)) := by
          rw [htail]
    _ = (P + ofNatR 4 * P) + (-(ofNatR 4 * Q) + -(ofNatR 6 * Q)) + (-S + ofNatR 6 * S) :=
          (r_add_assoc _ _ _).symm
    _ = ofNatR 5 * P + -(ofNatR 4 * Q + ofNatR 6 * Q) + ofNatR 5 * S := by
          rw [h5P, h5S, ← r_neg_add]
    _ = ofNatR 5 * P + -(ofNatR 5 * (ofNatR 2 * Q)) + ofNatR 5 * S := by rw [h10Q]

/-- CKMRV Leech Lattice (`d = 24`) Weight-12 Modular Decomposition Equivalence:
    `E_4^3 - 720 * Delta = E_6^2 + 1008 * Delta`
    (cleared by 12: `12 E_4^3 - 5 Delta_num = 12 E_6^2 + 7 Delta_num`). -/
theorem leech_modular_decomposition_eq :
    ofNatR 12 * (A.E4 * A.E4 * A.E4) - ofNatR 5 * A.Delta_num =
    ofNatR 12 * (A.E6 * A.E6) + ofNatR 7 * A.Delta_num := by
  unfold Delta_num
  let X := A.E4 * A.E4 * A.E4
  let Y := A.E6 * A.E6
  change ofNatR 12 * X - ofNatR 5 * (X - Y) = ofNatR 12 * Y + ofNatR 7 * (X - Y)
  rw [r_left_distrib_sub, r_left_distrib_sub, r_sub_eq_add_neg, r_sub_eq_add_neg,
      r_sub_eq_add_neg, r_neg_add, r_neg_neg]
  have h12 : (ofNatR 12 : R) = ofNatR 7 + ofNatR 5 := r_ofNat_add 7 5
  have h12' : (ofNatR 12 : R) = ofNatR 5 + ofNatR 7 := r_ofNat_add 5 7
  calc ofNatR 12 * X + (-(ofNatR 5 * X) + ofNatR 5 * Y)
      = (ofNatR 7 * X + ofNatR 5 * X) + -(ofNatR 5 * X) + ofNatR 5 * Y := by
          rw [h12, r_right_distrib, ← r_add_assoc]
    _ = ofNatR 7 * X + ofNatR 5 * Y := by
          rw [r_add_assoc (ofNatR 7 * X), r_add_right_neg, r_add_zero]
    _ = (ofNatR 5 * Y + ofNatR 7 * Y) + -(ofNatR 7 * Y) + ofNatR 7 * X := by
          rw [r_add_assoc (ofNatR 5 * Y), r_add_right_neg, r_add_zero, r_add_comm]
    _ = ofNatR 12 * Y + (ofNatR 7 * X + -(ofNatR 7 * Y)) := by
          rw [← r_right_distrib, ← h12', r_add_assoc, r_add_comm (-(ofNatR 7 * Y)) (ofNatR 7 * X)]

end RamanujanDiffAlg

/-- Jacobi Eisenstein identity in ANY commutative ring `R` with `V = U + W`:
    `2 * (U^2 + U W + W^2) = U^2 + V^2 + W^2` (i.e. `E_4 = (theta_2^8 + theta_3^8 + theta_4^8)/2`). -/
theorem jacobi_E4_sym (U V W : R) (hJac : V = U + W) :
    ofNatR 2 * (U * U + U * W + W * W) = U * U + V * V + W * W := by
  rw [hJac]
  have hsq : (U + W) * (U + W) = U * U + ofNatR 2 * (U * W) + W * W := by
    rw [r_left_distrib, r_right_distrib, r_right_distrib, r_mul_comm W U,
        r_add_assoc (U * U), ← r_add_assoc (U * W) (U * W), ← r_two_mul (U * W), ← r_add_assoc]
  rw [hsq, r_left_distrib, r_left_distrib, r_two_mul (U * U), r_two_mul (W * W)]
  calc (U * U + U * U) + ofNatR 2 * (U * W) + (W * W + W * W)
      = U * U + (U * U + ofNatR 2 * (U * W)) + (W * W + W * W) := by
          rw [r_add_assoc (U * U) (U * U)]
    _ = U * U + ((U * U + ofNatR 2 * (U * W)) + W * W) + W * W := by
          rw [← r_add_assoc (U * U + (U * U + ofNatR 2 * (U * W))) (W * W) (W * W),
              r_add_assoc (U * U) (U * U + ofNatR 2 * (U * W)) (W * W)]

end CRingBasic

-- ============================================================================
-- SECTION 2: CONCRETE Z[q]/(q^5) FORMAL POWER SERIES CERTIFICATION
-- ============================================================================

/-- Truncated formal power series in `Z[q]/(q^5)`: `c0 + c1 q + c2 q^2 + c3 q^3 + c4 q^4`. -/
structure FPS5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  deriving DecidableEq, Repr

namespace FPS5

def add (a b : FPS5) : FPS5 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩

def sub (a b : FPS5) : FPS5 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4⟩

def scale (k : Int) (a : FPS5) : FPS5 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4⟩

def mul (a b : FPS5) : FPS5 :=
  ⟨ a.c0 * b.c0,
    a.c0 * b.c1 + a.c1 * b.c0,
    a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0,
    a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0,
    a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0 ⟩

def derivQ (a : FPS5) : FPS5 :=
  ⟨0, a.c1, 2 * a.c2, 3 * a.c3, 4 * a.c4⟩

def E2_q : FPS5 := ⟨1, -24, -72, -96, -168⟩
def E4_q : FPS5 := ⟨1, 240, 2160, 6720, 17520⟩
def E6_q : FPS5 := ⟨1, -504, -16632, -122976, -532728⟩
def Delta_q : FPS5 := ⟨0, 1, -24, 252, -1472⟩
def phi0_q : FPS5 := ⟨0, 518400, 31104000, 870912000, 15697152000⟩

def Phi0_q : FPS5 :=
  let t := sub (mul E2_q E4_q) E6_q
  mul t t

def Theta_L24_q : FPS5 :=
  sub (mul (mul E4_q E4_q) E4_q) (scale 720 Delta_q)

def Theta_L24_q_alt : FPS5 :=
  add (mul E6_q E6_q) (scale 1008 Delta_q)

theorem fps5_ram_E2 : scale 12 (derivQ E2_q) = sub (mul E2_q E2_q) E4_q := by decide
theorem fps5_ram_E4 : scale 3 (derivQ E4_q) = sub (mul E2_q E4_q) E6_q := by decide
theorem fps5_ram_E6 : scale 2 (derivQ E6_q) = sub (mul E2_q E6_q) (mul E4_q E4_q) := by decide
theorem fps5_ram_Delta : derivQ Delta_q = mul E2_q Delta_q := by decide
theorem fps5_Delta_exact : scale 1728 Delta_q = sub (mul (mul E4_q E4_q) E4_q) (mul E6_q E6_q) := by decide

/-- Viazovska's `Phi_0` vanishes to exact order `q^2` (`c0 = 0, c1 = 0, c2 = 518400`)
    and satisfies `phi_0 * Delta = Phi_0` in `Z[q]/(q^5)`. -/
theorem fps5_viazovska_Phi0_vanishing_and_quotient :
    Phi0_q.c0 = 0 ∧ Phi0_q.c1 = 0 ∧ Phi0_q.c2 = 518400 ∧
    mul phi0_q Delta_q = Phi0_q := by decide

/-- Leech Lattice `Theta_{Lambda_24}` exact shell counts up to `q^4`:
    `[q^0] = 1`, `[q^1] = 0` (no norm-2 vectors!), `[q^2] = 196560` (kissing number!),
    `[q^3] = 16773120`, `[q^4] = 398034000`, and both modular forms coincide. -/
theorem fps5_leech_theta_exact :
    Theta_L24_q = Theta_L24_q_alt ∧
    Theta_L24_q = ⟨1, 0, 196560, 16773120, 398034000⟩ := by decide

end FPS5

-- ============================================================================
-- SECTION 3: AXIOM-FREE BIVARIATE POLYNOMIAL REFLECTION ENGINE IN Z[x, d]
-- ============================================================================

section BivPolyReflection

/-- Univariate integer polynomial `[a0, a1, ...]` representing `Σ_i a_i x^i`. -/
abbrev UniPoly := List Int

def evalU (p : UniPoly) (x : Int) : Int :=
  match p with
  | [] => 0
  | a :: xs => a + x * evalU xs x

def uAdd : UniPoly → UniPoly → UniPoly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: uAdd xs ys

def uScale (c : Int) : UniPoly → UniPoly
  | [] => []
  | a :: xs => (c * a) :: uScale c xs

def uMul : UniPoly → UniPoly → UniPoly
  | [], _ => []
  | a :: xs, q => uAdd (uScale a q) (0 :: uMul xs q)

theorem evalU_add (p q : UniPoly) (x : Int) :
    evalU (uAdd p q) x = evalU p x + evalU q x := by
  induction p generalizing q with
  | nil => simp [uAdd, evalU]
  | cons a xs ih =>
      cases q with
      | nil => simp [uAdd, evalU]
      | cons b ys =>
          simp only [uAdd, evalU, ih, Int.mul_add]
          omega

theorem evalU_scale (c : Int) (p : UniPoly) (x : Int) :
    evalU (uScale c p) x = c * evalU p x := by
  induction p with
  | nil => simp [uScale, evalU]
  | cons a xs ih =>
      simp only [uScale, evalU, ih, Int.mul_add]
      rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]

theorem evalU_mul (p q : UniPoly) (x : Int) :
    evalU (uMul p q) x = evalU p x * evalU q x := by
  induction p with
  | nil => simp [uMul, evalU]
  | cons a xs ih =>
      simp only [uMul, evalU_add, evalU_scale, evalU, ih, Int.add_mul, Int.zero_add]
      rw [Int.mul_assoc]

/-- Bivariate integer polynomial `[p0, p1, ...]` representing `Σ_j evalU p_j x * d^j`. -/
abbrev BivPoly := List UniPoly

def evalB (p : BivPoly) (x d : Int) : Int :=
  match p with
  | [] => 0
  | u :: rest => evalU u x + d * evalB rest x d

def bAdd : BivPoly → BivPoly → BivPoly
  | [], ys => ys
  | xs, [] => xs
  | u :: xs, v :: ys => uAdd u v :: bAdd xs ys

def bScaleU (u : UniPoly) : BivPoly → BivPoly
  | [] => []
  | v :: rest => uMul u v :: bScaleU u rest

def bMul : BivPoly → BivPoly → BivPoly
  | [], _ => []
  | u :: xs, q => bAdd (bScaleU u q) ([] :: bMul xs q)

def bNeg (p : BivPoly) : BivPoly := bScaleU [-1] p
def bSub (p q : BivPoly) : BivPoly := bAdd p (bNeg q)
def bConst (c : Int) : BivPoly := [[c]]
def bX : BivPoly := [[0, 1]]
def bD : BivPoly := [[], [1]]

def bPow (p : BivPoly) : Nat → BivPoly
  | 0 => bConst 1
  | n + 1 => bMul (bPow p n) p

def uTrim : UniPoly → UniPoly
  | [] => []
  | a :: xs =>
      let t := uTrim xs
      if t.isEmpty && a == 0 then [] else a :: t

def bTrim : BivPoly → BivPoly
  | [] => []
  | u :: rest =>
      let ut := uTrim u
      let rt := bTrim rest
      if rt.isEmpty && ut.isEmpty then [] else ut :: rt

theorem evalB_add (p q : BivPoly) (x d : Int) :
    evalB (bAdd p q) x d = evalB p x d + evalB q x d := by
  induction p generalizing q with
  | nil => simp [bAdd, evalB]
  | cons u xs ih =>
      cases q with
      | nil => simp [bAdd, evalB]
      | cons v ys =>
          simp only [bAdd, evalB, evalU_add, ih, Int.mul_add]
          omega

theorem evalB_scaleU (u : UniPoly) (q : BivPoly) (x d : Int) :
    evalB (bScaleU u q) x d = evalU u x * evalB q x d := by
  induction q with
  | nil => simp [bScaleU, evalB]
  | cons v rest ih =>
      simp only [bScaleU, evalB, evalU_mul, ih, Int.mul_add]
      rw [← Int.mul_assoc, Int.mul_comm d (evalU u x), Int.mul_assoc]

theorem evalB_mul (p q : BivPoly) (x d : Int) :
    evalB (bMul p q) x d = evalB p x d * evalB q x d := by
  induction p with
  | nil => simp [bMul, evalB]
  | cons u xs ih =>
      simp only [bMul, evalB_add, evalB_scaleU, evalB, evalU, ih, Int.add_mul, Int.zero_add]
      rw [Int.mul_assoc]

theorem evalB_neg (p : BivPoly) (x d : Int) :
    evalB (bNeg p) x d = -(evalB p x d) := by
  simp only [bNeg, evalB_scaleU, evalU, Int.mul_zero, Int.add_zero]
  omega

theorem evalB_sub (p q : BivPoly) (x d : Int) :
    evalB (bSub p q) x d = evalB p x d - evalB q x d := by
  simp only [bSub, evalB_add, evalB_neg]; omega

theorem evalB_const (c x d : Int) : evalB (bConst c) x d = c := by
  simp [bConst, evalB, evalU]

theorem evalB_X (x d : Int) : evalB bX x d = x := by
  simp [bX, evalB, evalU]

theorem evalB_D (x d : Int) : evalB bD x d = d := by
  simp [bD, evalB, evalU]

theorem evalB_pow (p : BivPoly) (n : Nat) (x d : Int) :
    evalB (bPow p n) x d = (evalB p x d) ^ n := by
  induction n with
  | zero => simp [bPow, evalB_const]
  | succ k ih => simp [bPow, evalB_mul, ih, Int.pow_succ]

theorem evalU_trim (p : UniPoly) (x : Int) : evalU (uTrim p) x = evalU p x := by
  induction p with
  | nil => rfl
  | cons a xs ih =>
      simp only [uTrim]
      cases ht : uTrim xs with
      | nil =>
          simp only [List.isEmpty_nil, Bool.true_and]
          cases ha : (a == 0) with
          | true =>
              have h0 : a = 0 := beq_iff_eq.mp ha
              rw [ht] at ih
              simp [evalU, h0, ← ih]
          | false =>
              rw [ht] at ih
              simp [evalU, ← ih]
      | cons b ys =>
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false, evalU]
          rw [← ih, ht]; rfl

theorem evalB_trim (p : BivPoly) (x d : Int) : evalB (bTrim p) x d = evalB p x d := by
  induction p with
  | nil => rfl
  | cons u rest ih =>
      simp only [bTrim]
      cases hr : bTrim rest with
      | nil =>
          cases hu : uTrim u with
          | nil =>
              rw [hr] at ih
              have hu0 : evalU u x = 0 := by rw [← evalU_trim u x, hu]; rfl
              simp [evalB, hu0, ← ih]
          | cons a as =>
              rw [hr] at ih
              simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ite_false, evalB]
              rw [← ih, ← evalU_trim u x, hu]
              simp [evalB]
      | cons v vs =>
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false, evalB]
          rw [← ih, hr, evalU_trim]; rfl

/-- Certified reflection lemma: two `BivPoly` expressions with equal normalized forms
    evaluate to the exact same integer for ALL `x d : Int` (`0` axioms!). -/
theorem evalB_eq_of_trim_eq {p q : BivPoly} (h : bTrim p = bTrim q) (x d : Int) :
    evalB p x d = evalB q x d := by
  rw [← evalB_trim p x d, ← evalB_trim q x d, h]

/-- Bivariate AST for zero-effort reflection proofs. -/
inductive BExpr where
  | const : Int → BExpr
  | varX : BExpr
  | varD : BExpr
  | add : BExpr → BExpr → BExpr
  | sub : BExpr → BExpr → BExpr
  | mul : BExpr → BExpr → BExpr
  | pow : BExpr → Nat → BExpr

def BExpr.eval (x d : Int) : BExpr → Int
  | .const c => c
  | .varX => x
  | .varD => d
  | .add a b => a.eval x d + b.eval x d
  | .sub a b => a.eval x d - b.eval x d
  | .mul a b => a.eval x d * b.eval x d
  | .pow a n => (a.eval x d) ^ n

def BExpr.toPoly : BExpr → BivPoly
  | .const c => bConst c
  | .varX => bX
  | .varD => bD
  | .add a b => bAdd a.toPoly b.toPoly
  | .sub a b => bSub a.toPoly b.toPoly
  | .mul a b => bMul a.toPoly b.toPoly
  | .pow a n => bPow a.toPoly n

theorem BExpr.eval_toPoly (e : BExpr) (x d : Int) :
    evalB e.toPoly x d = e.eval x d := by
  induction e with
  | const c => exact evalB_const c x d
  | varX => exact evalB_X x d
  | varD => exact evalB_D x d
  | add a b iha ihb => simp [toPoly, eval, evalB_add, iha, ihb]
  | sub a b iha ihb => simp [toPoly, eval, evalB_sub, iha, ihb]
  | mul a b iha ihb => simp [toPoly, eval, evalB_mul, iha, ihb]
  | pow a n iha => simp [toPoly, eval, evalB_pow, iha]

theorem BExpr.eq_of_norm_eq {e1 e2 : BExpr} (h : bTrim e1.toPoly = bTrim e2.toPoly)
    (x d : Int) : e1.eval x d = e2.eval x d := by
  rw [← e1.eval_toPoly x d, ← e2.eval_toPoly x d]
  exact evalB_eq_of_trim_eq h x d

/-- Axiom-free non-negativity of squares in `Int`. -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem int_pow2_nonneg (a : Int) : 0 ≤ a ^ 2 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  exact int_sq_nonneg a

-- ============================================================================
-- JACOBI THETA & VIAZOVSKA SECTION 6 IDENTITIES (CERTIFIED VIA REFLECTION!)
-- ============================================================================

def eU : BExpr := .varX
def eW : BExpr := .varD
def eV : BExpr := .add eU eW
def eE4_th : BExpr := .add (.add (.mul eU eU) (.mul eU eW)) (.mul eW eW)
def eE6_2_th : BExpr := .mul (.mul (.add eU eV) (.add eV eW)) (.sub eW eU)

/-- Exact Jacobi Discriminant Identity for ALL `U, W : Int` (`V = U + W`):
    `4 (U^2 + U W + W^2)^3 - ((U + V)(V + W)(W - U))^2 = 27 (U V W)^2`,
    equivalently `(E_4^3 - E_6^2)/1728 = (theta_2^4 theta_3^4 theta_4^4)^2 / 256`. -/
theorem jacobi_discriminant_int (U W : Int) :
    let V := U + W
    let E4 := U * U + U * W + W * W
    let E6_2 := (U + V) * (V + W) * (W - U)
    4 * (E4 * E4 * E4) - E6_2 * E6_2 = 27 * (U * V * W) * (U * V * W) := by
  let lhs : BExpr := .sub (.mul (.const 4) (.mul (.mul eE4_th eE4_th) eE4_th)) (.mul eE6_2_th eE6_2_th)
  let rhs : BExpr := .mul (.mul (.const 27) (.mul (.mul eU eV) eW)) (.mul (.mul eU eV) eW)
  exact BExpr.eq_of_norm_eq (e1 := lhs) (e2 := rhs) (by decide) U W

/-- Viazovska (2017) Section 6 Exact SL_2(Z) Weight-(-2) Identity for ALL `U, W : Int`:
    `psi_S - psi_I - psi_T = E_4 * E_6 / Delta`
    (cleared form: `(W + V) V^2 W^2 - (U + V) U^2 V^2 - (W - U) U^2 W^2 = (U^2+UW+W^2)(U+V)(V+W)(W-U)`). -/
theorem viazovska_psi_SL2Z_int (U W : Int) :
    let V := U + W
    (W + V) * (V * V) * (W * W) - (U + V) * (U * U) * (V * V) - (W - U) * (U * U) * (W * W) =
    (U * U + U * W + W * W) * ((U + V) * (V + W) * (W - U)) := by
  let lhs : BExpr :=
    .sub (.sub (.mul (.mul (.add eW eV) (.mul eV eV)) (.mul eW eW))
               (.mul (.mul (.add eU eV) (.mul eU eU)) (.mul eV eV)))
         (.mul (.mul (.sub eW eU) (.mul eU eU)) (.mul eW eW))
  let rhs : BExpr := .mul eE4_th eE6_2_th
  exact BExpr.eq_of_norm_eq (e1 := lhs) (e2 := rhs) (by decide) U W

end BivPolyReflection

-- ============================================================================
-- SECTION 4: GENERAL CONSTRUCTIVE DELSARTE & COHN-KUMAR LP SOUNDNESS THEOREMS
-- ============================================================================

section LinearProgrammingBounds

/-- Finite sum over `Fin n` in `Int` (zero Mathlib, zero Choice, zero axioms `[]`). -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
          h ⟨k, Nat.lt_succ_self k⟩]

theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [finSum]
      rw [ih]; omega

theorem finSum_const (n : Nat) (c : Int) :
    finSum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
      simp only [finSum]
      rw [ih]
      have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
      rw [this, Int.add_mul, Int.one_mul]

theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
      simp only [finSum]
      rw [ih, Int.mul_add]

theorem finSum_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
      simp only [finSum]
      have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
      have h2 := h ⟨k, Nat.lt_succ_self k⟩
      omega

theorem finSum_le (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
      simp only [finSum]
      have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
      have h2 := h ⟨k, Nat.lt_succ_self k⟩
      omega

theorem finSum_eq_zero_of_nonneg (n : Nat) (f : Fin n → Int)
    (hge : ∀ i, 0 ≤ f i) (hsum : finSum n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
      simp only [finSum] at hsum
      have h1 : 0 ≤ finSum k (fun i => f i.castSucc) :=
        finSum_nonneg k (fun i => f i.castSucc) (fun i => hge i.castSucc)
      have h2 : 0 ≤ f ⟨k, Nat.lt_succ_self k⟩ := hge ⟨k, Nat.lt_succ_self k⟩
      have hprev : finSum k (fun i => f i.castSucc) = 0 := by omega
      have hlast : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by omega
      intro ⟨idx, hidx⟩
      by_cases hlt : idx < k
      · exact ih (fun i => f i.castSucc) (fun i => hge i.castSucc) hprev ⟨idx, hlt⟩
      · have heq : idx = k := by omega
        subst heq; exact hlast

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [finSum]
      symm
      exact (finSum_const n 0).trans (Int.mul_zero _)
  | succ k ih =>
      simp only [finSum]
      rw [ih, ← finSum_add]

/-- Double sum over `Fin n x Fin n`. -/
def doubleSum (n : Nat) (F : Fin n → Fin n → Int) : Int :=
  finSum n (fun i => finSum n (fun j => F i j))

/-- Off-diagonal sum over `i ≠ j` in `Fin n x Fin n`. -/
def offDiagSum (n : Nat) (F : Fin n → Fin n → Int) : Int :=
  finSum n (fun i => finSum n (fun j => if i = j then 0 else F i j))

/-- Diagonal sum `Σ_i F i i`. -/
def diagSum (n : Nat) (F : Fin n → Fin n → Int) : Int :=
  finSum n (fun i => F i i)

theorem finSum_ite_eq (n : Nat) (i : Fin n) (v : Int) :
    finSum n (fun j => if i = j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      simp only [finSum]
      cases i with
      | mk idx hidx =>
        by_cases hlt : idx < k
        · have hne : (⟨idx, hidx⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro h; injection h with h'; omega
          simp only [hne, ite_false, Int.add_zero]
          have hsub : finSum k (fun j : Fin k => if (⟨idx, hidx⟩ : Fin (k + 1)) = j.castSucc then v else 0) =
                      finSum k (fun j : Fin k => if (⟨idx, hlt⟩ : Fin k) = j then v else 0) := by
            apply finSum_congr; intro j
            by_cases hj : idx = j.val
            · have h1 : (⟨idx, hidx⟩ : Fin (k + 1)) = j.castSucc := Fin.ext hj
              have h2 : (⟨idx, hlt⟩ : Fin k) = j := Fin.ext hj
              simp [h1, h2]
            · have h1 : (⟨idx, hidx⟩ : Fin (k + 1)) ≠ j.castSucc := fun h => hj (congrArg Fin.val h)
              have h2 : (⟨idx, hlt⟩ : Fin k) ≠ j := fun h => hj (congrArg Fin.val h)
              simp [h1, h2]
          rw [hsub]
          exact ih ⟨idx, hlt⟩
        · have heq : idx = k := by omega
          have hfin : (⟨idx, hidx⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
          simp only [hfin, ite_true]
          have hzero : finSum k (fun j : Fin k =>
              if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j.castSucc then v else 0) = 0 := by
            have hfn : finSum k (fun j : Fin k => if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j.castSucc then v else 0) =
                       finSum k (fun _ : Fin k => (0 : Int)) := by
              apply finSum_congr; intro j
              have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j.castSucc := by
                intro h
                have : k = j.val := congrArg Fin.val h
                omega
              simp [hne]
            rw [hfn, finSum_const, Int.mul_zero]
          rw [hzero, Int.zero_add]

theorem doubleSum_eq_diag_add_offDiag (n : Nat) (F : Fin n → Fin n → Int) :
    doubleSum n F = diagSum n F + offDiagSum n F := by
  unfold doubleSum diagSum offDiagSum
  rw [← finSum_add]
  apply finSum_congr; intro i
  have hdiag : F i i = finSum n (fun j => if i = j then F i i else 0) :=
    (finSum_ite_eq n i (F i i)).symm
  rw [hdiag, ← finSum_add]
  apply finSum_congr; intro j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem spectral_doubleSum_expansion
    {α : Type u} {N d : Nat}
    (C : Fin N → α) (ip : α → α → Int)
    (f : Int → Int) (c0 : Int) (c : Fin d → Int) (P : Fin d → Int → Int)
    (hexp : ∀ t, f t = c0 + finSum d (fun k => c k * P k t)) :
    doubleSum N (fun i j => f (ip (C i) (C j))) =
    c0 * ((N : Int) * (N : Int)) +
    finSum d (fun k => c k * doubleSum N (fun i j => P k (ip (C i) (C j)))) := by
  unfold doubleSum
  have h1 : finSum N (fun i => finSum N (fun j => f (ip (C i) (C j)))) =
            finSum N (fun i => (N : Int) * c0 +
              finSum N (fun j => finSum d (fun k => c k * P k (ip (C i) (C j))))) := by
    apply finSum_congr; intro i
    have hrow : finSum N (fun j => f (ip (C i) (C j))) =
                finSum N (fun j => c0 + finSum d (fun k => c k * P k (ip (C i) (C j)))) := by
      apply finSum_congr; intro j; exact hexp _
    rw [hrow, finSum_add, finSum_const]
  rw [h1, finSum_add, finSum_const]
  have hN2 : (N : Int) * ((N : Int) * c0) = c0 * ((N : Int) * (N : Int)) := by
    rw [Int.mul_comm ((N : Int)) c0, ← Int.mul_assoc, Int.mul_comm ((N : Int)) c0, Int.mul_assoc]
  rw [hN2]
  congr 1
  have hswap1 : finSum N (fun i => finSum N (fun j => finSum d (fun k => c k * P k (ip (C i) (C j))))) =
                finSum N (fun i => finSum d (fun k => finSum N (fun j => c k * P k (ip (C i) (C j))))) := by
    apply finSum_congr; intro i; exact finSum_swap N d _
  rw [hswap1, finSum_swap N d]
  apply finSum_congr; intro k
  have hrow2 : finSum N (fun i => finSum N (fun j => c k * P k (ip (C i) (C j)))) =
               finSum N (fun i => c k * finSum N (fun j => P k (ip (C i) (C j)))) := by
    apply finSum_congr; intro i; exact finSum_mul_left N (c k) _
  rw [hrow2, finSum_mul_left]

/-- Exact Constructive Delsarte Kissing LP Soundness Theorem (0 axioms `[]`!):
    For any finite spherical code `C : Fin N → α`, inner product `ip` with
    `ip x x = one`, and test function `f t = c0 + Σ_{k < d} c_k * P_k t` with
    `c_k ≥ 0`, positive-definite zonal sums `S_k(C) ≥ 0`, and `f(ip(C i)(C j)) ≤ 0`
    for all `i ≠ j`:
      `c0 * N^2 ≤ N * f(1)`  (equivalently `N ≤ f(1)/c_0` for `N > 0`). -/
theorem delsarte_kissing_lp_soundness
    {α : Type u} {N d : Nat}
    (C : Fin N → α) (ip : α → α → Int) (one : Int)
    (hdiag : ∀ i, ip (C i) (C i) = one)
    (f : Int → Int) (c0 : Int) (c : Fin d → Int) (P : Fin d → Int → Int)
    (hexp : ∀ t, f t = c0 + finSum d (fun k => c k * P k t))
    (hc_nonneg : ∀ k, 0 ≤ c k)
    (hpsd : ∀ k, 0 ≤ doubleSum N (fun i j => P k (ip (C i) (C j))))
    (hneg : ∀ i j, i ≠ j → f (ip (C i) (C j)) ≤ 0) :
    c0 * ((N : Int) * (N : Int)) ≤ (N : Int) * f one := by
  have hspec := spectral_doubleSum_expansion C ip f c0 c P hexp
  have hspec_ge : c0 * ((N : Int) * (N : Int)) ≤ doubleSum N (fun i j => f (ip (C i) (C j))) := by
    rw [hspec]
    have hnonneg : 0 ≤ finSum d (fun k => c k * doubleSum N (fun i j => P k (ip (C i) (C j)))) :=
      finSum_nonneg d _ (fun k => Int.mul_nonneg (hc_nonneg k) (hpsd k))
    omega
  have hspat : doubleSum N (fun i j => f (ip (C i) (C j))) ≤ (N : Int) * f one := by
    rw [doubleSum_eq_diag_add_offDiag]
    have hd : diagSum N (fun i j => f (ip (C i) (C j))) = (N : Int) * f one := by
      unfold diagSum
      calc finSum N (fun i => f (ip (C i) (C i)))
          = finSum N (fun _ => f one) := finSum_congr N _ _ (fun i => by rw [hdiag i])
        _ = (N : Int) * f one := finSum_const N (f one)
    have hoff : offDiagSum N (fun i j => f (ip (C i) (C j))) ≤ 0 := by
      unfold offDiagSum
      have hle : finSum N (fun i => finSum N (fun j => if i = j then 0 else f (ip (C i) (C j)))) ≤
                 finSum N (fun _ => finSum N (fun _ => (0 : Int))) := by
        apply finSum_le; intro i
        apply finSum_le; intro j
        by_cases h : i = j
        · simp [h]
        · simp [h]; exact hneg i j h
      have hz : finSum N (fun _ => finSum N (fun _ => (0 : Int))) = 0 := by
        calc finSum N (fun _ => finSum N (fun _ => (0 : Int)))
            = finSum N (fun _ => (0 : Int)) := finSum_congr N _ _ (fun _ => (finSum_const N 0).trans (Int.mul_zero _))
          _ = 0 := (finSum_const N 0).trans (Int.mul_zero _)
      rw [hz] at hle; exact hle
    omega
  exact Int.le_trans hspec_ge hspat

/-- Exact Complementary Slackness Theorem for Delsarte Kissing LP (0 axioms `[]`!):
    Equality `c0 * N^2 = N * f(1)` forces BOTH:
      (1) `c_k * S_k(C) = 0` for every mode `k` (spherical design condition), AND
      (2) every off-diagonal inner product is a root of `f`. -/
theorem delsarte_kissing_lp_complementary_slackness
    {α : Type u} {N d : Nat}
    (C : Fin N → α) (ip : α → α → Int) (one : Int)
    (hdiag : ∀ i, ip (C i) (C i) = one)
    (f : Int → Int) (c0 : Int) (c : Fin d → Int) (P : Fin d → Int → Int)
    (hexp : ∀ t, f t = c0 + finSum d (fun k => c k * P k t))
    (hc_nonneg : ∀ k, 0 ≤ c k)
    (hpsd : ∀ k, 0 ≤ doubleSum N (fun i j => P k (ip (C i) (C j))))
    (hneg : ∀ i j, i ≠ j → f (ip (C i) (C j)) ≤ 0)
    (hsharp : c0 * ((N : Int) * (N : Int)) = (N : Int) * f one) :
    (∀ k, c k * doubleSum N (fun i j => P k (ip (C i) (C j))) = 0) ∧
    (∀ i j, i ≠ j → f (ip (C i) (C j)) = 0) := by
  have hspec := spectral_doubleSum_expansion C ip f c0 c P hexp
  have hdiag_eq : diagSum N (fun i j => f (ip (C i) (C j))) = (N : Int) * f one := by
    unfold diagSum
    calc finSum N (fun i => f (ip (C i) (C i)))
        = finSum N (fun _ => f one) := finSum_congr N _ _ (fun i => by rw [hdiag i])
      _ = (N : Int) * f one := finSum_const N (f one)
  have hspec_nn : 0 ≤ finSum d (fun k => c k * doubleSum N (fun i j => P k (ip (C i) (C j)))) :=
    finSum_nonneg d _ (fun k => Int.mul_nonneg (hc_nonneg k) (hpsd k))
  have hoff_np : offDiagSum N (fun i j => f (ip (C i) (C j))) ≤ 0 := by
    unfold offDiagSum
    have hle : finSum N (fun i => finSum N (fun j => if i = j then 0 else f (ip (C i) (C j)))) ≤
               finSum N (fun _ => finSum N (fun _ => (0 : Int))) := by
      apply finSum_le; intro i; apply finSum_le; intro j
      by_cases h : i = j
      · simp [h]
      · simp [h]; exact hneg i j h
    have hz : finSum N (fun _ => finSum N (fun _ => (0 : Int))) = 0 := by
      calc finSum N (fun _ => finSum N (fun _ => (0 : Int)))
          = finSum N (fun _ => (0 : Int)) := finSum_congr N _ _ (fun _ => (finSum_const N 0).trans (Int.mul_zero _))
        _ = 0 := (finSum_const N 0).trans (Int.mul_zero _)
    rw [hz] at hle; exact hle
  have hbal := doubleSum_eq_diag_add_offDiag N (fun i j => f (ip (C i) (C j)))
  rw [hspec, hdiag_eq, hsharp] at hbal
  have hspec_zero : finSum d (fun k => c k * doubleSum N (fun i j => P k (ip (C i) (C j)))) = 0 := by omega
  have hoff_zero : offDiagSum N (fun i j => f (ip (C i) (C j))) = 0 := by omega
  constructor
  · exact finSum_eq_zero_of_nonneg d _ (fun k => Int.mul_nonneg (hc_nonneg k) (hpsd k)) hspec_zero
  · have hneg_off : finSum N (fun i => finSum N (fun j => if i = j then 0 else -f (ip (C i) (C j)))) = 0 := by
      have hneg_eq : finSum N (fun i => finSum N (fun j => if i = j then 0 else -f (ip (C i) (C j)))) =
                     (-1) * offDiagSum N (fun i j => f (ip (C i) (C j))) := by
        unfold offDiagSum
        rw [← finSum_mul_left]
        apply finSum_congr; intro i
        rw [← finSum_mul_left]
        apply finSum_congr; intro j
        by_cases h : i = j
        · simp [h]
        · simp [h]
      rw [hneg_eq, hoff_zero, Int.mul_zero]
    have hrow_zero := finSum_eq_zero_of_nonneg N
      (fun i => finSum N (fun j => if i = j then 0 else -f (ip (C i) (C j))))
      (fun i => finSum_nonneg N _ (fun j => by
        by_cases h : i = j
        · simp [h]
        · simp [h]; have := hneg i j h; omega))
      hneg_off
    intro i j hij
    have hj := finSum_eq_zero_of_nonneg N
      (fun j => if i = j then 0 else -f (ip (C i) (C j)))
      (fun j => by
        by_cases h : i = j
        · simp [h]
        · simp [h]; have := hneg i j h; omega)
      (hrow_zero i) j
    simp [hij] at hj
    omega

/-- Exact Constructive Cohn-Kumar Universal Optimality Energy LP Soundness Theorem (0 axioms `[]`!):
    If `h t = c0 + Σ_{k < d} c_k P_k t` with `c_k ≥ 0`, `S_k(C) ≥ 0`, and
    `h(ip(C i)(C j)) ≤ g(ip(C i)(C j))` for all `i ≠ j`, then
      `c0 * N^2 - N * h(1) ≤ E_g(C) := Σ_{i ≠ j} g(ip(C i)(C j))`. -/
theorem cohn_kumar_energy_lp_soundness
    {α : Type u} {N d : Nat}
    (C : Fin N → α) (ip : α → α → Int) (one : Int)
    (hdiag : ∀ i, ip (C i) (C i) = one)
    (g h : Int → Int) (c0 : Int) (c : Fin d → Int) (P : Fin d → Int → Int)
    (hexp : ∀ t, h t = c0 + finSum d (fun k => c k * P k t))
    (hc_nonneg : ∀ k, 0 ≤ c k)
    (hpsd : ∀ k, 0 ≤ doubleSum N (fun i j => P k (ip (C i) (C j))))
    (hmaj : ∀ i j, i ≠ j → h (ip (C i) (C j)) ≤ g (ip (C i) (C j))) :
    c0 * ((N : Int) * (N : Int)) - (N : Int) * h one ≤
    offDiagSum N (fun i j => g (ip (C i) (C j))) := by
  have hspec := spectral_doubleSum_expansion C ip h c0 c P hexp
  have hspec_ge : c0 * ((N : Int) * (N : Int)) ≤ doubleSum N (fun i j => h (ip (C i) (C j))) := by
    rw [hspec]
    have hnn : 0 ≤ finSum d (fun k => c k * doubleSum N (fun i j => P k (ip (C i) (C j)))) :=
      finSum_nonneg d _ (fun k => Int.mul_nonneg (hc_nonneg k) (hpsd k))
    omega
  have hdiag_eq : diagSum N (fun i j => h (ip (C i) (C j))) = (N : Int) * h one := by
    unfold diagSum
    calc finSum N (fun i => h (ip (C i) (C i)))
        = finSum N (fun _ => h one) := finSum_congr N _ _ (fun i => by rw [hdiag i])
      _ = (N : Int) * h one := finSum_const N (h one)
  have hsplit := doubleSum_eq_diag_add_offDiag N (fun i j => h (ip (C i) (C j)))
  have hoff_le : offDiagSum N (fun i j => h (ip (C i) (C j))) ≤
                 offDiagSum N (fun i j => g (ip (C i) (C j))) := by
    unfold offDiagSum
    apply finSum_le; intro i; apply finSum_le; intro j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]; exact hmaj i j hij
  omega

/-- Global Optimality Corollary (0 axioms `[]`!): Any `N`-point code `C0` that saturates
    the Cohn-Kumar LP bound `E_g(C0) = c0 * N^2 - N * h(1)` minimizes `E_g` globally
    over ALL `N`-point codes `C`. -/
theorem cohn_kumar_global_optimality
    {α : Type u} {N d : Nat}
    (C0 C : Fin N → α) (ip : α → α → Int) (one : Int)
    (hdiag : ∀ i, ip (C i) (C i) = one)
    (g h : Int → Int) (c0 : Int) (c : Fin d → Int) (P : Fin d → Int → Int)
    (hexp : ∀ t, h t = c0 + finSum d (fun k => c k * P k t))
    (hc_nonneg : ∀ k, 0 ≤ c k)
    (hpsd : ∀ k, 0 ≤ doubleSum N (fun i j => P k (ip (C i) (C j))))
    (hmaj : ∀ i j, i ≠ j → h (ip (C i) (C j)) ≤ g (ip (C i) (C j)))
    (hC0_sharp : offDiagSum N (fun i j => g (ip (C0 i) (C0 j))) =
                 c0 * ((N : Int) * (N : Int)) - (N : Int) * h one) :
    offDiagSum N (fun i j => g (ip (C0 i) (C0 j))) ≤
    offDiagSum N (fun i j => g (ip (C i) (C j))) := by
  rw [hC0_sharp]
  exact cohn_kumar_energy_lp_soundness C ip one hdiag g h c0 c P hexp hc_nonneg hpsd hmaj

end LinearProgrammingBounds

-- ============================================================================
-- SECTION 5: EXACT ALGEBRAIC SHARPNESS CERTIFICATES FOR E_8 (240) & LEECH (196560)
-- ============================================================================

section SharpCertificates

/-- Homogenized numerator polynomials `P_{8,k}(x, d) = D_k * d^k * P_k^{(8)}(x / d)`
    for `k = 0..8` (`D = [1, 1, 7, 7, 21, 21, 231, 33, 429]`). -/
def P8_0 (_ _ : Int) : Int := 1
def P8_1 (x _ : Int) : Int := x
def P8_2 (x d : Int) : Int := 8 * x^2 - d^2
def P8_3 (x d : Int) : Int := 10 * x^3 - 3 * x * d^2
def P8_4 (x d : Int) : Int := 40 * x^4 - 20 * x^2 * d^2 + d^4
def P8_5 (x d : Int) : Int := 56 * x^5 - 40 * x^3 * d^2 + 5 * x * d^4
def P8_6 (x d : Int) : Int := 896 * x^6 - 840 * x^4 * d^2 + 180 * x^2 * d^4 - 5 * d^6
def P8_7 (x d : Int) : Int := 192 * x^7 - 224 * x^5 * d^2 + 70 * x^3 * d^4 - 5 * x * d^6
def P8_8 (x d : Int) : Int := 3840 * x^8 - 5376 * x^6 * d^2 + 2240 * x^4 * d^4 - 280 * x^2 * d^6 + 5 * d^8

-- BExpr versions of P8_0..P8_6 for zero-axiom reflection
def eX : BExpr := .varX
def eD : BExpr := .varD
def eP8_0 : BExpr := .const 1
def eP8_1 : BExpr := eX
def eP8_2 : BExpr := .sub (.mul (.const 8) (.pow eX 2)) (.pow eD 2)
def eP8_3 : BExpr := .sub (.mul (.const 10) (.pow eX 3)) (.mul (.mul (.const 3) eX) (.pow eD 2))
def eP8_4 : BExpr := .add (.sub (.mul (.const 40) (.pow eX 4)) (.mul (.mul (.const 20) (.pow eX 2)) (.pow eD 2))) (.pow eD 4)
def eP8_5 : BExpr := .add (.sub (.mul (.const 56) (.pow eX 5)) (.mul (.mul (.const 40) (.pow eX 3)) (.pow eD 2))) (.mul (.mul (.const 5) eX) (.pow eD 4))
def eP8_6 : BExpr := .sub (.add (.sub (.mul (.const 896) (.pow eX 6)) (.mul (.mul (.const 840) (.pow eX 4)) (.pow eD 2))) (.mul (.mul (.const 180) (.pow eX 2)) (.pow eD 4))) (.mul (.const 5) (.pow eD 6))

/-- Exact Odlyzko-Sloane / Levenshtein `E_8` Kissing Polynomial Identity for ALL `x, d : Int`:
    `4480 * d^6 * f_{E_8}(x/d) = 560 * (x+d)(2x+d)^2 x^2 (2x-d)`
    equals `42 d^6 P_{8,0} + 336 d^5 P_{8,1} + 150 d^4 P_{8,2} + 312 d^3 P_{8,3}
            + 133 d^2 P_{8,4} + 120 d P_{8,5} + 5 P_{8,6}` identically (`0` axioms `[]`!). -/
theorem e8_odlyzko_sloane_exact_identity (x d : Int) :
    560 * (x + d) * (2 * x + d)^2 * x^2 * (2 * x - d) =
    42 * d^6 * P8_0 x d + 336 * d^5 * P8_1 x d + 150 * d^4 * P8_2 x d +
    312 * d^3 * P8_3 x d + 133 * d^2 * P8_4 x d + 120 * d * P8_5 x d +
    5 * P8_6 x d := by
  let lhs : BExpr :=
    .mul (.mul (.mul (.mul (.const 560) (.add eX eD)) (.pow (.add (.mul (.const 2) eX) eD) 2)) (.pow eX 2))
         (.sub (.mul (.const 2) eX) eD)
  let rhs : BExpr :=
    .add (.add (.add (.add (.add (.add
      (.mul (.mul (.const 42) (.pow eD 6)) eP8_0)
      (.mul (.mul (.const 336) (.pow eD 5)) eP8_1))
      (.mul (.mul (.const 150) (.pow eD 4)) eP8_2))
      (.mul (.mul (.const 312) (.pow eD 3)) eP8_3))
      (.mul (.mul (.const 133) (.pow eD 2)) eP8_4))
      (.mul (.mul (.const 120) eD) eP8_5))
      (.mul (.const 5) eP8_6)
  exact BExpr.eq_of_norm_eq (e1 := lhs) (e2 := rhs) (by decide) x d

/-- Pointwise non-positivity of `f_{E_8}(x/d)` for ALL `t = x/d ∈ [-1, 1/2]` (`0` axioms `[]`!). -/
theorem e8_f_nonpos_on_interval (x d : Int) (hlo : -d ≤ x) (hhi : 2 * x ≤ d) :
    560 * (x + d) * (2 * x + d)^2 * x^2 * (2 * x - d) ≤ 0 := by
  have h1 : 0 ≤ x + d := by omega
  have h2 : 0 ≤ (2 * x + d)^2 := int_pow2_nonneg _
  have h3 : 0 ≤ x^2 := int_pow2_nonneg _
  have hpos : 0 ≤ 560 * (x + d) * (2 * x + d)^2 * x^2 :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) h1) h2) h3
  have hneg : 0 ≤ -(2 * x - d) := by omega
  have hprod : 0 ≤ 560 * (x + d) * (2 * x + d)^2 * x^2 * (-(2 * x - d)) :=
    Int.mul_nonneg hpos hneg
  rw [Int.mul_neg] at hprod
  omega

/-- Exact `E_8` kissing bound saturation: `4480 * f_{E_8}(1) = 240 * (4480 * c_0)`. -/
theorem e8_kissing_bound_eq_240 :
    560 * (1 + 1) * (2 * 1 + 1)^2 * (1 : Int)^2 * (2 * 1 - 1) = 240 * 42 := by decide

/-- Exact `E_8` spherical 7-design certification from its root-shell distance distribution
    `{-1: 1, -1/2: 56, 0: 126, 1/2: 56, 1: 1}` (`d = 2`, `x ∈ {-2, -1, 0, 1, 2}`). -/
def e8ShellSum (P : Int → Int → Int) : Int :=
  1 * P (-2) 2 + 56 * P (-1) 2 + 126 * P 0 2 + 56 * P 1 2 + 1 * P 2 2

theorem e8_exact_7_design_from_shell :
    e8ShellSum P8_1 = 0 ∧ e8ShellSum P8_2 = 0 ∧ e8ShellSum P8_3 = 0 ∧
    e8ShellSum P8_4 = 0 ∧ e8ShellSum P8_5 = 0 ∧ e8ShellSum P8_6 = 0 ∧
    e8ShellSum P8_7 = 0 ∧ 0 < e8ShellSum P8_8 := by decide

/-- Exact Cohn-Kumar Universal Optimality Energy LP Polynomial `36 * d^6 * h_{E_8}(x/d)`
    for Riesz `s = 2` potential `g(t) = 1 / (2 - 2t)`. -/
def hE8_36 (x d : Int) : Int :=
  18 * d^6 + 18 * x * d^5 + 17 * x^2 * d^4 + 16 * x^3 * d^3 +
  24 * x^4 * d^2 + 32 * x^5 * d + 16 * x^6

def ehE8_36 : BExpr :=
  .add (.add (.add (.add (.add (.add
    (.mul (.const 18) (.pow eD 6))
    (.mul (.mul (.const 18) eX) (.pow eD 5)))
    (.mul (.mul (.const 17) (.pow eX 2)) (.pow eD 4)))
    (.mul (.mul (.const 16) (.pow eX 3)) (.pow eD 3)))
    (.mul (.mul (.const 24) (.pow eX 4)) (.pow eD 2)))
    (.mul (.mul (.const 32) (.pow eX 5)) eD))
    (.mul (.const 16) (.pow eX 6))

/-- Exact Hermite Remainder Identity for `E_8` Universal Optimality (`g(t) = 1/(2-2t)`):
    `16(2d - 2x) * hE8_36(x, d) + 32 (x+d)(2x+d)^2 x^2 (2x-d)^2 = 576 d^7` for ALL `x, d : Int`. -/
theorem e8_cohn_kumar_riesz2_identity (x d : Int) :
    16 * (2 * d - 2 * x) * hE8_36 x d +
    32 * (x + d) * (2 * x + d)^2 * x^2 * (2 * x - d)^2 = 576 * d^7 := by
  let lhs : BExpr :=
    .add (.mul (.mul (.const 16) (.sub (.mul (.const 2) eD) (.mul (.const 2) eX))) ehE8_36)
         (.mul (.mul (.mul (.mul (.const 32) (.add eX eD)) (.pow (.add (.mul (.const 2) eX) eD) 2)) (.pow eX 2))
               (.pow (.sub (.mul (.const 2) eX) eD) 2))
  let rhs : BExpr := .mul (.const 576) (.pow eD 7)
  exact BExpr.eq_of_norm_eq (e1 := lhs) (e2 := rhs) (by decide) x d

/-- Pointwise Cohn-Kumar Majorization `h_{E_8}(t) ≤ 1 / (2 - 2t)` for ALL `t = x/d ∈ [-1, 1)`
    (cleared form: `16(2d - 2x) * hE8_36(x, d) ≤ 576 d^7` for all `x ≥ -d`). -/
theorem e8_cohn_kumar_riesz2_majorization (x d : Int) (hlo : -d ≤ x) :
    16 * (2 * d - 2 * x) * hE8_36 x d ≤ 576 * d^7 := by
  have hid := e8_cohn_kumar_riesz2_identity x d
  have h1 : 0 ≤ x + d := by omega
  have hrem : 0 ≤ 32 * (x + d) * (2 * x + d)^2 * x^2 * (2 * x - d)^2 :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) h1)
      (int_pow2_nonneg _)) (int_pow2_nonneg _)) (int_pow2_nonneg _)
  omega

/-- Exact Gegenbauer Positivity of `h_{E_8}` for ALL `x, d : Int`:
    `280 * hE8_36(x, d) = 5957 d^6 P_{8,0} + 7504 d^5 P_{8,1} + 1165 d^4 P_{8,2}
                         + 1088 d^3 P_{8,3} + 273 d^2 P_{8,4} + 160 d P_{8,5} + 5 P_{8,6}`. -/
theorem e8_hE8_gegenbauer_positivity (x d : Int) :
    280 * hE8_36 x d =
    5957 * d^6 * P8_0 x d + 7504 * d^5 * P8_1 x d + 1165 * d^4 * P8_2 x d +
    1088 * d^3 * P8_3 x d + 273 * d^2 * P8_4 x d + 160 * d * P8_5 x d +
    5 * P8_6 x d := by
  let lhs : BExpr := .mul (.const 280) ehE8_36
  let rhs : BExpr :=
    .add (.add (.add (.add (.add (.add
      (.mul (.mul (.const 5957) (.pow eD 6)) eP8_0)
      (.mul (.mul (.const 7504) (.pow eD 5)) eP8_1))
      (.mul (.mul (.const 1165) (.pow eD 4)) eP8_2))
      (.mul (.mul (.const 1088) (.pow eD 3)) eP8_3))
      (.mul (.mul (.const 273) (.pow eD 2)) eP8_4))
      (.mul (.mul (.const 160) eD) eP8_5))
      (.mul (.const 5) eP8_6)
  exact BExpr.eq_of_norm_eq (e1 := lhs) (e2 := rhs) (by decide) x d

/-- Exact Cohn-Kumar Riesz `s = 2` Energy Saturation for `E_8`:
    `E_{r^-2}(E_8) = 33100 = 240 * (240 * (851/1440) - 47/12)`. -/
theorem e8_cohn_kumar_riesz2_energy_exact :
    (240 * (3 * 1 + 4 * 56 + 6 * 126 + 12 * 56) = 12 * 33100) ∧
    (hE8_36 1 1 = 3 * 47) ∧
    (240 * (240 * 851 - 120 * 47) = 1440 * 33100) := by decide

/-- Homogenized Leech (`d = 24`) Gegenbauer numerator polynomials `P_{24,k}(x, d)` for `k = 0..12`. -/
def P24_0 (_ _ : Int) : Int := 1
def P24_1 (x _ : Int) : Int := x
def P24_2 (x d : Int) : Int := 24 * x^2 - d^2
def P24_3 (x d : Int) : Int := 26 * x^3 - 3 * x * d^2
def P24_4 (x d : Int) : Int := 728 * x^4 - 156 * x^2 * d^2 + 3 * d^4
def P24_5 (x d : Int) : Int := 168 * x^5 - 56 * x^3 * d^2 + 3 * x * d^4
def P24_6 (x d : Int) : Int := 1792 * x^6 - 840 * x^4 * d^2 + 84 * x^2 * d^4 - d^6
def P24_7 (x d : Int) : Int := 2176 * x^7 - 1344 * x^5 * d^2 + 210 * x^3 * d^4 - 7 * x * d^6
def P24_8 (x d : Int) : Int := 78336 * x^8 - 60928 * x^6 * d^2 + 13440 * x^4 * d^4 - 840 * x^2 * d^6 + 7 * d^8
def P24_9 (x d : Int) : Int := 165376 * x^9 - 156672 * x^7 * d^2 + 45696 * x^5 * d^4 - 4480 * x^3 * d^6 + 105 * x * d^8
def P24_10 (x d : Int) : Int := 1323008 * x^10 - 1488384 * x^8 * d^2 + 548352 * x^6 * d^4 - 76160 * x^4 * d^6 + 3360 * x^2 * d^8 - 21 * d^10
def P24_11 (x d : Int) : Int := 1736448 * x^11 - 2273920 * x^9 * d^2 + 1023264 * x^7 * d^4 - 188496 * x^5 * d^6 + 13090 * x^3 * d^8 - 231 * x * d^10
def P24_12 (x d : Int) : Int := 2315264 * x^12 - 3472896 * x^10 * d^2 + 1860480 * x^8 * d^4 - 434112 * x^6 * d^6 + 42840 * x^4 * d^8 - 1428 * x^2 * d^10 + 7 * d^12

/-- Universal Degree-10 Levenshtein `Lambda_24` Kissing Polynomial Identity for ALL `x, d : Int`!
    Certifies exact equality of `17336696832 * d^10 * f_{Lambda_24}(x/d)` with its
    11-term strictly positive Gegenbauer expansion `Σ_{k=0}^{10} w_k d^{10-k} P_{24,k}(x, d)`. -/
def eP24_0 : BExpr := .const 1
def eP24_1 : BExpr := eX
def eP24_2 : BExpr := .sub (.mul (.const 24) (.pow eX 2)) (.pow eD 2)
def eP24_3 : BExpr := .sub (.mul (.const 26) (.pow eX 3)) (.mul (.mul (.const 3) eX) (.pow eD 2))
def eP24_4 : BExpr := .add (.sub (.mul (.const 728) (.pow eX 4)) (.mul (.mul (.const 156) (.pow eX 2)) (.pow eD 2))) (.mul (.const 3) (.pow eD 4))
def eP24_5 : BExpr := .add (.sub (.mul (.const 168) (.pow eX 5)) (.mul (.mul (.const 56) (.pow eX 3)) (.pow eD 2))) (.mul (.mul (.const 3) eX) (.pow eD 4))
def eP24_6 : BExpr := .sub (.add (.sub (.mul (.const 1792) (.pow eX 6)) (.mul (.mul (.const 840) (.pow eX 4)) (.pow eD 2))) (.mul (.mul (.const 84) (.pow eX 2)) (.pow eD 4))) (.pow eD 6)
def eP24_7 : BExpr := .sub (.add (.sub (.mul (.const 2176) (.pow eX 7)) (.mul (.mul (.const 1344) (.pow eX 5)) (.pow eD 2))) (.mul (.mul (.const 210) (.pow eX 3)) (.pow eD 4))) (.mul (.mul (.const 7) eX) (.pow eD 6))
def eP24_8 : BExpr := .add (.sub (.add (.sub (.mul (.const 78336) (.pow eX 8)) (.mul (.mul (.const 60928) (.pow eX 6)) (.pow eD 2))) (.mul (.mul (.const 13440) (.pow eX 4)) (.pow eD 4))) (.mul (.mul (.const 840) (.pow eX 2)) (.pow eD 6))) (.mul (.const 7) (.pow eD 8))
def eP24_9 : BExpr := .add (.sub (.add (.sub (.mul (.const 165376) (.pow eX 9)) (.mul (.mul (.const 156672) (.pow eX 7)) (.pow eD 2))) (.mul (.mul (.const 45696) (.pow eX 5)) (.pow eD 4))) (.mul (.mul (.const 4480) (.pow eX 3)) (.pow eD 6))) (.mul (.mul (.const 105) eX) (.pow eD 8))
def eP24_10 : BExpr := .sub (.add (.sub (.add (.sub (.mul (.const 1323008) (.pow eX 10)) (.mul (.mul (.const 1488384) (.pow eX 8)) (.pow eD 2))) (.mul (.mul (.const 548352) (.pow eX 6)) (.pow eD 4))) (.mul (.mul (.const 76160) (.pow eX 4)) (.pow eD 6))) (.mul (.mul (.const 3360) (.pow eX 2)) (.pow eD 8))) (.mul (.const 21) (.pow eD 10))

theorem leech_levenshtein_exact_identity (x d : Int) :
    8465184 * (x + d) * (2 * x + d)^2 * (4 * x + d)^2 * x^2 * (4 * x - d)^2 * (2 * x - d) =
    174420 * d^10 * P24_0 x d + 4186080 * d^9 * P24_1 x d +
    1467180 * d^8 * P24_2 x d + 8331120 * d^7 * P24_3 x d +
    1184517 * d^6 * P24_4 x d + 17392752 * d^5 * P24_5 x d +
    3922087 * d^4 * P24_6 x d + 6840288 * d^3 * P24_7 x d +
    276640 * d^2 * P24_8 x d + 157248 * d * P24_9 x d +
    13104 * P24_10 x d := by
  let lhs : BExpr :=
    .mul (.mul (.mul (.mul (.mul (.mul (.const 8465184) (.add eX eD))
      (.pow (.add (.mul (.const 2) eX) eD) 2))
      (.pow (.add (.mul (.const 4) eX) eD) 2))
      (.pow eX 2))
      (.pow (.sub (.mul (.const 4) eX) eD) 2))
      (.sub (.mul (.const 2) eX) eD)
  let rhs : BExpr :=
    .add (.add (.add (.add (.add (.add (.add (.add (.add (.add
      (.mul (.mul (.const 174420) (.pow eD 10)) eP24_0)
      (.mul (.mul (.const 4186080) (.pow eD 9)) eP24_1))
      (.mul (.mul (.const 1467180) (.pow eD 8)) eP24_2))
      (.mul (.mul (.const 8331120) (.pow eD 7)) eP24_3))
      (.mul (.mul (.const 1184517) (.pow eD 6)) eP24_4))
      (.mul (.mul (.const 17392752) (.pow eD 5)) eP24_5))
      (.mul (.mul (.const 3922087) (.pow eD 4)) eP24_6))
      (.mul (.mul (.const 6840288) (.pow eD 3)) eP24_7))
      (.mul (.mul (.const 276640) (.pow eD 2)) eP24_8))
      (.mul (.mul (.const 157248) eD) eP24_9))
      (.mul (.const 13104) eP24_10)
  exact BExpr.eq_of_norm_eq (e1 := lhs) (e2 := rhs) (by decide) x d

/-- Exact Leech kissing bound saturation: `M_24 * f_{Lambda_24}(1) = 196560 * (M_24 * c_0)`. -/
theorem leech_kissing_bound_eq_196560 :
    8465184 * (1 + 1) * (2 * 1 + 1)^2 * (4 * 1 + 1)^2 * (1 : Int)^2 * (4 * 1 - 1)^2 * (2 * 1 - 1) =
    196560 * 174420 := by decide

/-- Pointwise non-positivity of `f_{Lambda_24}(x/d)` for ALL `t = x/d ∈ [-1, 1/2]` (`0` axioms `[]`!). -/
theorem leech_f_nonpos_on_interval (x d : Int) (hlo : -d ≤ x) (hhi : 2 * x ≤ d) :
    8465184 * (x + d) * (2 * x + d)^2 * (4 * x + d)^2 * x^2 * (4 * x - d)^2 * (2 * x - d) ≤ 0 := by
  have h1 : 0 ≤ x + d := by omega
  have hpos : 0 ≤ 8465184 * (x + d) * (2 * x + d)^2 * (4 * x + d)^2 * x^2 * (4 * x - d)^2 :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (by omega) h1) (int_pow2_nonneg _)) (int_pow2_nonneg _))
      (int_pow2_nonneg _)) (int_pow2_nonneg _)
  have hneg : 0 ≤ -(2 * x - d) := by omega
  have hprod := Int.mul_nonneg hpos hneg
  rw [Int.mul_neg] at hprod
  omega

/-- Exact Leech Lattice (`Lambda_24`) spherical 11-design certification from its
    minimal-shell distance distribution `{-1:1, -1/2:4600, -1/4:47104, 0:93150, 1/4:47104, 1/2:4600, 1:1}`
    (`d = 4`, `x ∈ {-4, -2, -1, 0, 1, 2, 4}`). -/
def leechShellSum (P : Int → Int → Int) : Int :=
  1 * P (-4) 4 + 4600 * P (-2) 4 + 47104 * P (-1) 4 + 93150 * P 0 4 +
  47104 * P 1 4 + 4600 * P 2 4 + 1 * P 4 4

theorem leech_exact_11_design_from_shell :
    leechShellSum P24_1 = 0 ∧ leechShellSum P24_2 = 0 ∧ leechShellSum P24_3 = 0 ∧
    leechShellSum P24_4 = 0 ∧ leechShellSum P24_5 = 0 ∧ leechShellSum P24_6 = 0 ∧
    leechShellSum P24_7 = 0 ∧ leechShellSum P24_8 = 0 ∧ leechShellSum P24_9 = 0 ∧
    leechShellSum P24_10 = 0 ∧ leechShellSum P24_11 = 0 ∧ 0 < leechShellSum P24_12 := by decide

end SharpCertificates

-- ============================================================================
-- SECTION 6: EXACT D_4 (24-CELL) UNIVERSAL-OPTIMALITY REFUTATION DICHOTOMY
-- ============================================================================

section D4RefutationDichotomy

/-- Point in `Z^4` representing a rational vector `(x0/R, x1/R, x2/R, x3/R)` on `S^3`. -/
structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq, Repr

def Vec4.dot (a b : Vec4) : Int :=
  a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3

def Vec4.normSq (a : Vec4) : Int := a.dot a

/-- Homogenized `S^3` (`dim = 4`) Gegenbauer polynomials `U_k(x/d) = (k+1) P_k^{(4)}(x/d)`. -/
def U4_1 (x _ : Int) : Int := 2 * x
def U4_2 (x d : Int) : Int := 4 * x^2 - d^2
def U4_3 (x d : Int) : Int := 8 * x^3 - 4 * x * d^2
def U4_4 (x d : Int) : Int := 16 * x^4 - 12 * x^2 * d^2 + d^4
def U4_5 (x d : Int) : Int := 32 * x^5 - 32 * x^3 * d^2 + 6 * x * d^4
def U4_6 (x d : Int) : Int := 64 * x^6 - 80 * x^4 * d^2 + 24 * x^2 * d^4 - d^6

/-- Explicit 24-cell (`D_4` root system / 24 Hurwitz units) scaled by `R = 2`
    so every vertex has exact integer coordinates and squared norm `R^2 = 4`. -/
def D4_24cell : List Vec4 :=
  [ ⟨2,0,0,0⟩, ⟨-2,0,0,0⟩, ⟨0,2,0,0⟩, ⟨0,-2,0,0⟩,
    ⟨0,0,2,0⟩, ⟨0,0,-2,0⟩, ⟨0,0,0,2⟩, ⟨0,0,0,-2⟩,
    ⟨1,1,1,1⟩, ⟨1,1,1,-1⟩, ⟨1,1,-1,1⟩, ⟨1,1,-1,-1⟩,
    ⟨1,-1,1,1⟩, ⟨1,-1,1,-1⟩, ⟨1,-1,-1,1⟩, ⟨1,-1,-1,-1⟩,
    ⟨-1,1,1,1⟩, ⟨-1,1,1,-1⟩, ⟨-1,1,-1,1⟩, ⟨-1,1,-1,-1⟩,
    ⟨-1,-1,1,1⟩, ⟨-1,-1,1,-1⟩, ⟨-1,-1,-1,1⟩, ⟨-1,-1,-1,-1⟩ ]

def allDistinct (xs : List Vec4) : Bool :=
  match xs with
  | [] => true
  | x :: rest => !(rest.contains x) && allDistinct rest

def d4GegenbauerSum (U : Int → Int → Int) : Int :=
  D4_24cell.foldl (fun acc x =>
    acc + D4_24cell.foldl (fun acc2 y => acc2 + U (x.dot y) 4) 0) 0

/-- Exact `D_4` 24-cell Spherical Design Dichotomy (`0` axioms `[]`!):
    - All 24 vertices lie on `S^3` (norm^2 = 4) and are pairwise distinct.
    - `S_1 = S_2 = S_3 = S_4 = S_5 = 0` (exact spherical 5-design).
    - `S_6(D_4) = 576/7 > 0` (fails 7-design sharpness `t ≥ 2m - 1 = 7`!). -/
theorem d4_24cell_is_5_design_not_7_design :
    D4_24cell.length = 24 ∧
    allDistinct D4_24cell = true ∧
    D4_24cell.all (fun v => v.normSq == 4) = true ∧
    d4GegenbauerSum U4_1 = 0 ∧ d4GegenbauerSum U4_2 = 0 ∧
    d4GegenbauerSum U4_3 = 0 ∧ d4GegenbauerSum U4_4 = 0 ∧
    d4GegenbauerSum U4_5 = 0 ∧
    d4GegenbauerSum U4_6 = 4096 * 576 := by decide

/-- Exact rational 24-point counterexample `W_poly ⊂ S^3 ∩ Q^4` from the 6+9+9 family:
    Triangle `T = {(1,0), (-120/241, 209/241), (-120/241, -209/241)}` (`120^2 + 209^2 = 241^2`),
    Rotation `(c, s) = (228/397, 325/397)` (`228^2 + 325^2 = 397^2`),
    cleared by common denominator `R = 241 * 397 = 95677` (`R^2 = 9154088329`). -/
def W_poly_R : Int := 95677
def W_poly_R2 : Int := W_poly_R * W_poly_R

def triPts : List (Int × Int) := [(241, 0), (-120, 209), (-120, -209)]

def W_poly : List Vec4 :=
  let orbA := triPts.map (fun u => ⟨397 * u.1, 397 * u.2, 0, 0⟩)
  let orbB := triPts.map (fun v => ⟨0, 0, 397 * v.1, 397 * v.2⟩)
  let orbP := triPts.flatMap (fun u => triPts.map (fun v =>
    ⟨228 * u.1, 228 * u.2, -325 * v.1, -325 * v.2⟩))
  let orbQ := triPts.flatMap (fun u => triPts.map (fun v =>
    ⟨-325 * u.1, -325 * u.2, 228 * v.1, 228 * v.2⟩))
  orbA ++ orbB ++ orbP ++ orbQ

/-- Cleared-denominator `(1 + t)^8` energy for a code of norm-squared `R2`:
    `E_num(C) = Σ_{i ≠ j} (R2 + <x_i, x_j>)^8 = R2^8 * E_{(1+t)^8}(C)`. -/
def pow8EnergyCleared (R2 : Int) (C : List Vec4) : Int :=
  let rec go : List Vec4 → Int
    | [] => 0
    | x :: rest =>
        let row := rest.foldl (fun acc y =>
          let s := R2 + x.dot y
          let s2 := s * s
          let s4 := s2 * s2
          acc + 2 * (s4 * s4)) 0
        row + go rest
  go C

/-- Exact `D_4` cleared `(1+t)^8` energy: `E_{(1+t)^8}(D_4) = 10131 / 2`. -/
theorem d4_exact_pow8_energy :
    2 * pow8EnergyCleared 4 D4_24cell = 10131 * (4^8 : Int) := by decide

/-- Exact Pure-Rational `S^3 ∩ Q^4` Refutation of Universal Optimality of `D_4` (`0` axioms `[]`!):
    1. `W_poly` has 24 pairwise-distinct rational points on the unit sphere `S^3` (`||x||^2 = 1`).
    2. For the completely monotonic (absolutely monotonic) potential `g_8(t) = (1 + t)^8`
       on `[-1, 1]` (equivalently `(4 - r^2)^8 / 256` on `(0, 4]`),
       `E_{(1+t)^8}(W_poly) < 10131/2 = E_{(1+t)^8}(D_4)` STRICTLY! -/
theorem d4_not_universally_optimal_exact_rational_witness :
    W_poly.length = 24 ∧
    allDistinct W_poly = true ∧
    W_poly.all (fun v => v.normSq == W_poly_R2) = true ∧
    2 * pow8EnergyCleared W_poly_R2 W_poly < 10131 * (W_poly_R2^8 : Int) := by decide

end D4RefutationDichotomy

end ViazovskaCohnModularE8

-- ============================================================================
-- EXHAUSTIVE AXIOM AUDIT (ALL 35 CORE THEOREMS)
-- ============================================================================

#print axioms ViazovskaCohnModularE8.RamanujanDiffAlg.ramanujan_D_Delta_num
#print axioms ViazovskaCohnModularE8.RamanujanDiffAlg.ramanujan_D_Delta
#print axioms ViazovskaCohnModularE8.RamanujanDiffAlg.serre12_leibniz
#print axioms ViazovskaCohnModularE8.RamanujanDiffAlg.serre12_E4
#print axioms ViazovskaCohnModularE8.RamanujanDiffAlg.serre12_E6
#print axioms ViazovskaCohnModularE8.RamanujanDiffAlg.serre12_Delta_num
#print axioms ViazovskaCohnModularE8.RamanujanDiffAlg.serre12_second_order_E4
#print axioms ViazovskaCohnModularE8.RamanujanDiffAlg.viazovska_Phi0_eq_9_DE4_sq
#print axioms ViazovskaCohnModularE8.RamanujanDiffAlg.viazovska_S_transform_expansion
#print axioms ViazovskaCohnModularE8.RamanujanDiffAlg.viazovska_D_E2E4_minus_E6
#print axioms ViazovskaCohnModularE8.RamanujanDiffAlg.leech_modular_decomposition_eq
#print axioms ViazovskaCohnModularE8.jacobi_E4_sym
#print axioms ViazovskaCohnModularE8.FPS5.fps5_ram_E2
#print axioms ViazovskaCohnModularE8.FPS5.fps5_ram_E4
#print axioms ViazovskaCohnModularE8.FPS5.fps5_ram_E6
#print axioms ViazovskaCohnModularE8.FPS5.fps5_ram_Delta
#print axioms ViazovskaCohnModularE8.FPS5.fps5_Delta_exact
#print axioms ViazovskaCohnModularE8.FPS5.fps5_viazovska_Phi0_vanishing_and_quotient
#print axioms ViazovskaCohnModularE8.FPS5.fps5_leech_theta_exact
#print axioms ViazovskaCohnModularE8.jacobi_discriminant_int
#print axioms ViazovskaCohnModularE8.viazovska_psi_SL2Z_int
#print axioms ViazovskaCohnModularE8.delsarte_kissing_lp_soundness
#print axioms ViazovskaCohnModularE8.delsarte_kissing_lp_complementary_slackness
#print axioms ViazovskaCohnModularE8.cohn_kumar_energy_lp_soundness
#print axioms ViazovskaCohnModularE8.cohn_kumar_global_optimality
#print axioms ViazovskaCohnModularE8.e8_odlyzko_sloane_exact_identity
#print axioms ViazovskaCohnModularE8.e8_f_nonpos_on_interval
#print axioms ViazovskaCohnModularE8.e8_kissing_bound_eq_240
#print axioms ViazovskaCohnModularE8.e8_exact_7_design_from_shell
#print axioms ViazovskaCohnModularE8.e8_cohn_kumar_riesz2_identity
#print axioms ViazovskaCohnModularE8.e8_cohn_kumar_riesz2_majorization
#print axioms ViazovskaCohnModularE8.e8_hE8_gegenbauer_positivity
#print axioms ViazovskaCohnModularE8.e8_cohn_kumar_riesz2_energy_exact
#print axioms ViazovskaCohnModularE8.leech_levenshtein_exact_identity
#print axioms ViazovskaCohnModularE8.leech_kissing_bound_eq_196560
#print axioms ViazovskaCohnModularE8.leech_f_nonpos_on_interval
#print axioms ViazovskaCohnModularE8.leech_exact_11_design_from_shell
#print axioms ViazovskaCohnModularE8.d4_24cell_is_5_design_not_7_design
#print axioms ViazovskaCohnModularE8.d4_exact_pow8_energy
#print axioms ViazovskaCohnModularE8.d4_not_universally_optimal_exact_rational_witness
