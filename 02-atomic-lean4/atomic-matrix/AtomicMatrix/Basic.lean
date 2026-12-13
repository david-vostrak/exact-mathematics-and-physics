/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicMatrix.Basic
------------------
Exact finite rational vectors, rectangular and square matrices, quadratic forms,
traces, powers, and algebraic identities built strictly on `AtomicRat` (zero Mathlib,
literal empty axiom set `[]`).
-/

import AtomicRat

namespace AtomicMatrix

open AtomicRat
open AtomicRat.IntCore

abbrev Vec := Nat → Q
abbrev Mat := Nat → Nat → Q

def VecEq (n : Nat) (x y : Vec) : Prop := ∀ i, i < n → Q.Eq (x i) (y i)
def MatEq (m n : Nat) (A B : Mat) : Prop := ∀ i j, i < m → j < n → Q.Eq (A i j) (B i j)

def vecAdd (x y : Vec) : Vec := fun i => Q.add (x i) (y i)
def vecSub (x y : Vec) : Vec := fun i => Q.sub (x i) (y i)
def vecScale (c : Q) (x : Vec) : Vec := fun i => Q.mul c (x i)

def dot (n : Nat) (x y : Vec) : Q := sumRange n (fun i => Q.mul (x i) (y i))

def matVecRect (_m n : Nat) (A : Mat) (x : Vec) : Vec :=
  fun i => sumRange n (fun j => Q.mul (A i j) (x j))

def matVec (n : Nat) (A : Mat) (x : Vec) : Vec := matVecRect n n A x

def matMul (n : Nat) (A B : Mat) : Mat :=
  fun i j => sumRange n (fun k => Q.mul (A i k) (B k j))

def transpose (A : Mat) : Mat := fun i j => A j i

def matId : Mat := fun i j =>
  match natEqDec i j with
  | PSum.inl _ => Q.one
  | PSum.inr _ => Q.zero

def matAdd (A B : Mat) : Mat := fun i j => Q.add (A i j) (B i j)
def matSub (A B : Mat) : Mat := fun i j => Q.sub (A i j) (B i j)
def matScale (c : Q) (A : Mat) : Mat := fun i j => Q.mul c (A i j)

def matPow (n : Nat) (A : Mat) : Nat → Mat
  | 0 => matId
  | k + 1 => matMul n A (matPow n A k)

def quadForm (n : Nat) (A : Mat) (x : Vec) : Q := dot n x (matVec n A x)

def trace (n : Nat) (A : Mat) : Q := sumRange n (fun i => A i i)

def IsSymmetric (n : Nat) (A : Mat) : Prop :=
  ∀ i j, i < n → j < n → Q.Eq (A i j) (A j i)

def IsNonzeroVec (n : Nat) (x : Vec) : Prop :=
  ∃ i, i < n ∧ ¬ Q.Eq (x i) Q.zero

def IsNonnegVec (n : Nat) (x : Vec) : Prop :=
  ∀ i, i < n → Q.Le Q.zero (x i)

def IsPosVec (n : Nat) (x : Vec) : Prop :=
  ∀ i, i < n → Q.Lt Q.zero (x i)

def IsNonnegMat (n : Nat) (A : Mat) : Prop :=
  ∀ i j, i < n → j < n → Q.Le Q.zero (A i j)

def IsPosDef (n : Nat) (A : Mat) : Prop :=
  ∀ x, IsNonzeroVec n x → Q.Lt Q.zero (quadForm n A x)

def IsPosSemidef (n : Nat) (A : Mat) : Prop :=
  ∀ x, Q.Le Q.zero (quadForm n A x)

/-! ### Core Linear Algebra Identities (100% Literal `[]`) -/

theorem dot_comm (n : Nat) (x y : Vec) : Q.Eq (dot n x y) (dot n y x) :=
  sumRange_congr (fun i _ => Q.mul_comm (x i) (y i))

theorem dot_congr {n : Nat} {x1 x2 y1 y2 : Vec}
    (hx : VecEq n x1 x2) (hy : VecEq n y1 y2) :
    Q.Eq (dot n x1 y1) (dot n x2 y2) :=
  sumRange_congr (fun i hi => Q.mul_congr (hx i hi) (hy i hi))

theorem dot_add_left (n : Nat) (x y z : Vec) :
    Q.Eq (dot n (vecAdd x y) z) (Q.add (dot n x z) (dot n y z)) :=
  Q.eq_trans (sumRange_congr (fun i _ => Q.add_mul (x i) (y i) (z i)))
    (sumRange_add n _ _)

theorem dot_add_right (n : Nat) (x y z : Vec) :
    Q.Eq (dot n x (vecAdd y z)) (Q.add (dot n x y) (dot n x z)) :=
  Q.eq_trans (sumRange_congr (fun i _ => Q.mul_add (x i) (y i) (z i)))
    (sumRange_add n _ _)

theorem dot_sub_right (n : Nat) (x y z : Vec) :
    Q.Eq (dot n x (vecSub y z)) (Q.sub (dot n x y) (dot n x z)) :=
  Q.eq_trans (sumRange_congr (fun i _ => Q.mul_sub (x i) (y i) (z i)))
    (sumRange_sub n _ _)

theorem dot_scale_left (n : Nat) (c : Q) (x y : Vec) :
    Q.Eq (dot n (vecScale c x) y) (Q.mul c (dot n x y)) :=
  Q.eq_trans (sumRange_congr (fun i _ => Q.mul_assoc c (x i) (y i)))
    (sumRange_mul_left n c _)

theorem dot_scale_right (n : Nat) (c : Q) (x y : Vec) :
    Q.Eq (dot n x (vecScale c y)) (Q.mul c (dot n x y)) :=
  Q.eq_trans (dot_comm n x (vecScale c y))
    (Q.eq_trans (dot_scale_left n c y x) (Q.mul_congr (Q.eq_refl c) (dot_comm n y x)))

theorem dot_nonneg_self (n : Nat) (x : Vec) : Q.Le Q.zero (dot n x x) :=
  sumRange_nonneg (fun i _ => Q.sq_nonneg (x i))

theorem dot_pos_of_nonzero {n : Nat} {x : Vec} (hx : IsNonzeroVec n x) :
    Q.Lt Q.zero (dot n x x) := by
  obtain ⟨k, hk, hxk⟩ := hx
  exact sumRange_pos_of_nonneg_and_exists_pos
    (fun i _ => Q.sq_nonneg (x i))
    ⟨k, hk, Q.sq_pos_of_ne_zero hxk⟩

theorem dot_nonneg_of_nonneg {n : Nat} {x y : Vec}
    (hx : IsNonnegVec n x) (hy : IsNonnegVec n y) :
    Q.Le Q.zero (dot n x y) :=
  sumRange_nonneg (fun i hi => Q.mul_nonneg (hx i hi) (hy i hi))

theorem dot_pos_of_nonneg_nonzero_pos {n : Nat} {u v : Vec}
    (hu : IsNonnegVec n u) (hune : IsNonzeroVec n u) (hv : IsPosVec n v) :
    Q.Lt Q.zero (dot n u v) := by
  obtain ⟨k, hk, huk⟩ := hune
  have huk_pos : Q.Lt Q.zero (u k) := by
    cases Q.ltOrGe Q.zero (u k) with
    | inl hlt => exact hlt
    | inr hle => exact False.elim (huk (Q.le_antisymm hle (hu k hk)))
  exact sumRange_pos_of_nonneg_and_exists_pos
    (fun i hi => Q.mul_nonneg (hu i hi) (Q.le_of_lt (hv i hi)))
    ⟨k, hk, Q.mul_pos huk_pos (hv k hk)⟩

theorem dot_le_of_nonneg_left {n : Nat} {w x y : Vec}
    (hw : IsNonnegVec n w) (hxy : ∀ i, i < n → Q.Le (x i) (y i)) :
    Q.Le (dot n w x) (dot n w y) :=
  sumRange_le_sumRange (fun i hi => Q.mul_le_mul_of_nonneg_left (hxy i hi) (hw i hi))

theorem dot_le_of_nonneg_right {n : Nat} {w x y : Vec}
    (hw : IsNonnegVec n w) (hxy : ∀ i, i < n → Q.Le (x i) (y i)) :
    Q.Le (dot n x w) (dot n y w) :=
  sumRange_le_sumRange (fun i hi => Q.mul_le_mul_of_nonneg_right (hxy i hi) (hw i hi))

/-- Adjoint identity for rectangular matrices: `y^T (A x) = (A^T y)^T x`. -/
theorem dot_matVecRect_eq_dot_transpose (m n : Nat) (A : Mat) (y x : Vec) :
    Q.Eq (dot m y (matVecRect m n A x)) (dot n (matVecRect n m (transpose A) y) x) := by
  unfold dot matVecRect transpose
  have hL : Q.Eq (sumRange m (fun i => Q.mul (y i) (sumRange n (fun j => Q.mul (A i j) (x j)))))
                 (sumRange m (fun i => sumRange n (fun j => Q.mul (y i) (Q.mul (A i j) (x j))))) :=
    sumRange_congr (fun i _ => Q.eq_symm (sumRange_mul_left n (y i) (fun j => Q.mul (A i j) (x j))))
  have hSwap := sumRange_swap m n (fun i j => Q.mul (y i) (Q.mul (A i j) (x j)))
  have hReassoc :
      Q.Eq (sumRange n (fun j => sumRange m (fun i => Q.mul (y i) (Q.mul (A i j) (x j)))))
           (sumRange n (fun j => sumRange m (fun i => Q.mul (Q.mul (A i j) (y i)) (x j)))) :=
    sumRange_congr (fun j _ => sumRange_congr (fun i _ =>
      Q.eq_trans (Q.eq_symm (Q.mul_assoc (y i) (A i j) (x j)))
        (Q.mul_congr (Q.mul_comm (y i) (A i j)) (Q.eq_refl (x j)))))
  have hR :
      Q.Eq (sumRange n (fun j => sumRange m (fun i => Q.mul (Q.mul (A i j) (y i)) (x j))))
           (sumRange n (fun j => Q.mul (sumRange m (fun i => Q.mul (A i j) (y i))) (x j))) :=
    sumRange_congr (fun j _ => sumRange_mul_right m (x j) (fun i => Q.mul (A i j) (y i)))
  exact Q.eq_trans hL (Q.eq_trans hSwap (Q.eq_trans hReassoc hR))

theorem dot_matVec_eq_dot_transpose (n : Nat) (A : Mat) (y x : Vec) :
    Q.Eq (dot n y (matVec n A x)) (dot n (matVec n (transpose A) y) x) :=
  dot_matVecRect_eq_dot_transpose n n A y x

theorem matVec_congr {n : Nat} {A B : Mat} {x y : Vec}
    (hAB : MatEq n n A B) (hxy : VecEq n x y) :
    VecEq n (matVec n A x) (matVec n B y) :=
  fun i hi => sumRange_congr (fun j hj => Q.mul_congr (hAB i j hi hj) (hxy j hj))

theorem matId_matVec (n : Nat) (x : Vec) : VecEq n (matVec n matId x) x := by
  intro i hi
  unfold matVec matVecRect matId
  have hsingle := sumRange_single hi (fun j =>
    Q.mul (match natEqDec i j with | PSum.inl _ => Q.one | PSum.inr _ => Q.zero) (x j))
    (fun j _ hne => by
      cases natEqDec i j with
      | inl heq => exact False.elim (hne (_root_.Eq.symm heq))
      | inr _ => exact Q.zero_mul (x j))
  apply Q.eq_trans hsingle
  cases natEqDec i i with
  | inl _ => exact Q.one_mul (x i)
  | inr hne => exact False.elim (hne rfl)

theorem matMul_matVec (n : Nat) (A B : Mat) (x : Vec) :
    VecEq n (matVec n (matMul n A B) x) (matVec n A (matVec n B x)) := by
  intro i _
  unfold matVec matVecRect matMul
  have h1 :
      Q.Eq (sumRange n (fun j => Q.mul (sumRange n (fun k => Q.mul (A i k) (B k j))) (x j)))
           (sumRange n (fun j => sumRange n (fun k => Q.mul (Q.mul (A i k) (B k j)) (x j)))) :=
    sumRange_congr (fun j _ => Q.eq_symm (sumRange_mul_right n (x j) (fun k => Q.mul (A i k) (B k j))))
  have h2 := sumRange_swap n n (fun j k => Q.mul (Q.mul (A i k) (B k j)) (x j))
  have h3 :
      Q.Eq (sumRange n (fun k => sumRange n (fun j => Q.mul (Q.mul (A i k) (B k j)) (x j))))
           (sumRange n (fun k => sumRange n (fun j => Q.mul (A i k) (Q.mul (B k j) (x j))))) :=
    sumRange_congr (fun k _ => sumRange_congr (fun j _ => Q.mul_assoc (A i k) (B k j) (x j)))
  have h4 :
      Q.Eq (sumRange n (fun k => sumRange n (fun j => Q.mul (A i k) (Q.mul (B k j) (x j)))))
           (sumRange n (fun k => Q.mul (A i k) (sumRange n (fun j => Q.mul (B k j) (x j))))) :=
    sumRange_congr (fun k _ => sumRange_mul_left n (A i k) (fun j => Q.mul (B k j) (x j)))
  exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans h3 h4))

theorem matVec_nonneg {n : Nat} {A : Mat} {x : Vec}
    (hA : IsNonnegMat n A) (hx : IsNonnegVec n x) :
    IsNonnegVec n (matVec n A x) :=
  fun i hi => sumRange_nonneg (fun j hj => Q.mul_nonneg (hA i j hi hj) (hx j hj))

theorem matVec_le_of_nonneg {n : Nat} {A : Mat} {x y : Vec}
    (hA : IsNonnegMat n A) (hxy : ∀ j, j < n → Q.Le (x j) (y j)) :
    ∀ i, i < n → Q.Le (matVec n A x i) (matVec n A y i) :=
  fun i hi => sumRange_le_sumRange (fun j hj => Q.mul_le_mul_of_nonneg_left (hxy j hj) (hA i j hi hj))

theorem matVec_scale (n : Nat) (A : Mat) (c : Q) (x : Vec) :
    VecEq n (matVec n A (vecScale c x)) (vecScale c (matVec n A x)) := by
  intro i _
  unfold matVec matVecRect vecScale
  exact Q.eq_trans
    (sumRange_congr (fun j _ =>
      Q.eq_trans (Q.eq_symm (Q.mul_assoc (A i j) c (x j)))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm (A i j) c) (Q.eq_refl (x j)))
          (Q.mul_assoc c (A i j) (x j)))))
    (sumRange_mul_left n c (fun j => Q.mul (A i j) (x j)))

theorem matPow_succ_matVec (n : Nat) (A : Mat) (k : Nat) (x : Vec) :
    VecEq n (matVec n (matPow n A (k + 1)) x) (matVec n A (matVec n (matPow n A k) x)) :=
  matMul_matVec n A (matPow n A k) x

theorem quadForm_congr {n : Nat} {A B : Mat} {x y : Vec}
    (hAB : MatEq n n A B) (hxy : VecEq n x y) :
    Q.Eq (quadForm n A x) (quadForm n B y) :=
  dot_congr hxy (matVec_congr hAB hxy)

/-- Fundamental congruence identity: `x^T (R^T A R) x = (R x)^T A (R x)`. -/
theorem quadForm_congruence (n : Nat) (A R : Mat) (x : Vec) :
    Q.Eq (quadForm n (matMul n (transpose R) (matMul n A R)) x)
         (quadForm n A (matVec n R x)) := by
  unfold quadForm
  have h1 : VecEq n (matVec n (matMul n (transpose R) (matMul n A R)) x)
                    (matVec n (transpose R) (matVec n (matMul n A R) x)) :=
    matMul_matVec n (transpose R) (matMul n A R) x
  have h2 : VecEq n (matVec n (matMul n A R) x) (matVec n A (matVec n R x)) :=
    matMul_matVec n A R x
  have h3 : VecEq n (matVec n (transpose R) (matVec n (matMul n A R) x))
                    (matVec n (transpose R) (matVec n A (matVec n R x))) :=
    matVec_congr (fun _ _ _ _ => Q.eq_refl _) h2
  have h4 := dot_congr (fun i _ => Q.eq_refl (x i)) (fun i hi => Q.eq_trans (h1 i hi) (h3 i hi))
  have h5 := dot_matVec_eq_dot_transpose n (transpose R) x (matVec n A (matVec n R x))
  exact Q.eq_trans h4 h5

theorem quadForm_add (n : Nat) (A B : Mat) (x : Vec) :
    Q.Eq (quadForm n (matAdd A B) x) (Q.add (quadForm n A x) (quadForm n B x)) := by
  unfold quadForm
  have hv : VecEq n (matVec n (matAdd A B) x) (vecAdd (matVec n A x) (matVec n B x)) :=
    fun i _ => Q.eq_trans (sumRange_congr (fun j _ => Q.add_mul (A i j) (B i j) (x j))) (sumRange_add n _ _)
  exact Q.eq_trans (dot_congr (fun _ _ => Q.eq_refl _) hv) (dot_add_right n x _ _)

theorem quadForm_sub (n : Nat) (A B : Mat) (x : Vec) :
    Q.Eq (quadForm n (matSub A B) x) (Q.sub (quadForm n A x) (quadForm n B x)) := by
  unfold quadForm
  have hv : VecEq n (matVec n (matSub A B) x) (vecSub (matVec n A x) (matVec n B x)) :=
    fun i _ => Q.eq_trans (sumRange_congr (fun j _ => Q.sub_mul (A i j) (B i j) (x j))) (sumRange_sub n _ _)
  exact Q.eq_trans (dot_congr (fun _ _ => Q.eq_refl _) hv) (dot_sub_right n x _ _)

theorem quadForm_scale (n : Nat) (c : Q) (A : Mat) (x : Vec) :
    Q.Eq (quadForm n (matScale c A) x) (Q.mul c (quadForm n A x)) := by
  unfold quadForm
  have hv : VecEq n (matVec n (matScale c A) x) (vecScale c (matVec n A x)) :=
    fun i _ => Q.eq_trans (sumRange_congr (fun j _ => Q.mul_assoc c (A i j) (x j))) (sumRange_mul_left n c _)
  exact Q.eq_trans (dot_congr (fun _ _ => Q.eq_refl _) hv) (dot_scale_right n c x _)

theorem quadForm_matId (n : Nat) (x : Vec) : Q.Eq (quadForm n matId x) (dot n x x) :=
  dot_congr (fun _ _ => Q.eq_refl _) (matId_matVec n x)

theorem matMul_transpose_symm (n : Nat) (A : Mat) :
    IsSymmetric n (matMul n (transpose A) A) := by
  intro i j _ _
  unfold matMul transpose
  exact sumRange_congr (fun k _ => Q.mul_comm (A k i) (A k j))

theorem congruence_symm {n : Nat} {A : Mat} (hA : IsSymmetric n A) (R : Mat) :
    IsSymmetric n (matMul n (transpose R) (matMul n A R)) := by
  intro i j hi hj
  unfold matMul transpose
  have hL :
      Q.Eq (sumRange n (fun k => Q.mul (R k i) (sumRange n (fun l => Q.mul (A k l) (R l j)))))
           (sumRange n (fun k => sumRange n (fun l => Q.mul (R k i) (Q.mul (A k l) (R l j))))) :=
    sumRange_congr (fun k _ => Q.eq_symm (sumRange_mul_left n (R k i) (fun l => Q.mul (A k l) (R l j))))
  have hSwap := sumRange_swap n n (fun k l => Q.mul (R k i) (Q.mul (A k l) (R l j)))
  have hSym :
      Q.Eq (sumRange n (fun l => sumRange n (fun k => Q.mul (R k i) (Q.mul (A k l) (R l j)))))
           (sumRange n (fun l => sumRange n (fun k => Q.mul (R l j) (Q.mul (A l k) (R k i))))) :=
    sumRange_congr (fun l hl => sumRange_congr (fun k hk =>
      Q.eq_trans (Q.mul_comm (R k i) (Q.mul (A k l) (R l j)))
        (Q.eq_trans (Q.mul_assoc (A k l) (R l j) (R k i))
          (Q.eq_trans (Q.mul_comm (A k l) (Q.mul (R l j) (R k i)))
            (Q.eq_trans (Q.mul_assoc (R l j) (R k i) (A k l))
              (Q.mul_congr (Q.eq_refl (R l j))
                (Q.eq_trans (Q.mul_comm (R k i) (A k l))
                  (Q.mul_congr (hA k l hk hl) (Q.eq_refl (R k i))))))))))
  have hR :
      Q.Eq (sumRange n (fun l => sumRange n (fun k => Q.mul (R l j) (Q.mul (A l k) (R k i)))))
           (sumRange n (fun l => Q.mul (R l j) (sumRange n (fun k => Q.mul (A l k) (R k i))))) :=
    sumRange_congr (fun l _ => sumRange_mul_left n (R l j) (fun k => Q.mul (A l k) (R k i)))
  exact Q.eq_trans hL (Q.eq_trans hSwap (Q.eq_trans hSym hR))

theorem matMul_symm_comm_symm {n : Nat} {A B : Mat}
    (hA : IsSymmetric n A) (hB : IsSymmetric n B)
    (hcomm : MatEq n n (matMul n A B) (matMul n B A)) :
    IsSymmetric n (matMul n A B) := by
  intro i j hi hj
  have h1 : Q.Eq (matMul n A B i j) (matMul n B A j i) := by
    unfold matMul
    exact sumRange_congr (fun k hk =>
      Q.eq_trans (Q.mul_congr (hA i k hi hk) (hB k j hk hj)) (Q.mul_comm (A k i) (B j k)))
  exact Q.eq_trans h1 (Q.eq_symm (hcomm j i hj hi))

theorem matMul_assoc (n : Nat) (A B C : Mat) :
    MatEq n n (matMul n (matMul n A B) C) (matMul n A (matMul n B C)) := by
  intro i j _ _
  unfold matMul
  have h1 :
      Q.Eq (sumRange n (fun k => Q.mul (sumRange n (fun l => Q.mul (A i l) (B l k))) (C k j)))
           (sumRange n (fun k => sumRange n (fun l => Q.mul (Q.mul (A i l) (B l k)) (C k j)))) :=
    sumRange_congr (fun k _ => Q.eq_symm (sumRange_mul_right n (C k j) _))
  have h2 := sumRange_swap n n (fun k l => Q.mul (Q.mul (A i l) (B l k)) (C k j))
  have h3 :
      Q.Eq (sumRange n (fun l => sumRange n (fun k => Q.mul (Q.mul (A i l) (B l k)) (C k j))))
           (sumRange n (fun l => sumRange n (fun k => Q.mul (A i l) (Q.mul (B l k) (C k j))))) :=
    sumRange_congr (fun l _ => sumRange_congr (fun k _ => Q.mul_assoc (A i l) (B l k) (C k j)))
  have h4 :
      Q.Eq (sumRange n (fun l => sumRange n (fun k => Q.mul (A i l) (Q.mul (B l k) (C k j)))))
           (sumRange n (fun l => Q.mul (A i l) (sumRange n (fun k => Q.mul (B l k) (C k j))))) :=
    sumRange_congr (fun l _ => sumRange_mul_left n (A i l) _)
  exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans h3 h4))

theorem matId_mul (n : Nat) (A : Mat) : MatEq n n (matMul n matId A) A :=
  fun i j hi _ => matId_matVec n (fun k => A k j) i hi

theorem mul_matId (n : Nat) (A : Mat) : MatEq n n (matMul n A matId) A := by
  intro i j _ hj
  unfold matMul
  have h1 := sumRange_single hj (fun k => Q.mul (A i k) (matId k j))
    (fun k _ hne => by
      unfold matId
      cases natEqDec k j with
      | inl heq => exact False.elim (hne heq)
      | inr _ => exact Q.mul_zero (A i k))
  have h2 : Q.Eq (Q.mul (A i j) (matId j j)) (A i j) := by
    unfold matId
    cases natEqDec j j with
    | inl _ => exact Q.mul_one (A i j)
    | inr hne => exact False.elim (hne rfl)
  exact Q.eq_trans h1 h2

theorem matMul_congr {n : Nat} {A1 A2 B1 B2 : Mat}
    (hA : MatEq n n A1 A2) (hB : MatEq n n B1 B2) :
    MatEq n n (matMul n A1 B1) (matMul n A2 B2) :=
  fun i j hi hj => sumRange_congr (fun k hk => Q.mul_congr (hA i k hi hk) (hB k j hk hj))

theorem matPow_comm_self (n : Nat) (A : Mat) (k : Nat) :
    MatEq n n (matMul n A (matPow n A k)) (matMul n (matPow n A k) A) := by
  induction k with
  | zero =>
    intro i j hi hj
    exact Q.eq_trans (mul_matId n A i j hi hj) (Q.eq_symm (matId_mul n A i j hi hj))
  | succ m ih =>
    intro i j hi hj
    have h1 : MatEq n n (matMul n A (matMul n A (matPow n A m)))
                        (matMul n A (matMul n (matPow n A m) A)) :=
      matMul_congr (fun _ _ _ _ => Q.eq_refl _) ih
    have h2 : MatEq n n (matMul n A (matMul n (matPow n A m) A))
                        (matMul n (matMul n A (matPow n A m)) A) :=
      fun r c hr hc => Q.eq_symm (matMul_assoc n A (matPow n A m) A r c hr hc)
    exact Q.eq_trans (h1 i j hi hj) (h2 i j hi hj)

theorem matPow_symm {n : Nat} {A : Mat} (hA : IsSymmetric n A) (k : Nat) :
    IsSymmetric n (matPow n A k) := by
  induction k with
  | zero =>
    intro i j _ _
    unfold matPow matId
    cases natEqDec i j with
    | inl heq =>
      cases natEqDec j i with
      | inl _ => exact Q.eq_refl Q.one
      | inr hne => exact False.elim (hne (_root_.Eq.symm heq))
    | inr hne =>
      cases natEqDec j i with
      | inl heq => exact False.elim (hne (_root_.Eq.symm heq))
      | inr _ => exact Q.eq_refl Q.zero
  | succ m ih =>
    exact matMul_symm_comm_symm hA ih (matPow_comm_self n A m)

/-- Exact Frobenius trace identity: `Tr(A^T A) = ∑_i ∑_j A_{ij}^2`. -/
theorem trace_mul_transpose_eq_frobenius_sq (n : Nat) (A : Mat) :
    Q.Eq (trace n (matMul n (transpose A) A))
         (sumRange n (fun i => sumRange n (fun j => Q.sq (A i j)))) := by
  unfold trace matMul transpose Q.sq
  exact sumRange_swap n n (fun j i => Q.mul (A i j) (A i j))

end AtomicMatrix
