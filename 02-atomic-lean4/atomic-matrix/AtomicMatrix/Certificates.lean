/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicMatrix.Certificates
-------------------------
Choice-free, zero-axiom matrix positivity and spectral certificates:
1. Gershgorin / Strictly Diagonally Dominant (`SDD`) & Weakly DD positivity (`sdd_quadForm_pos`, `dd_quadForm_nonneg`)
2. Rump Congruence PD Certificate for lower-triangular and right-invertible factors (Pillars 3, 11)
3. Collatz–Wielandt Perron–Frobenius Rayleigh, iterate, and spectral lower bounds (Pillars 3, 13)
-/

import AtomicMatrix.Basic

namespace AtomicMatrix

open AtomicRat
open AtomicRat.IntCore

/-! ## Section 1: Gershgorin / Strictly Diagonally Dominant Positivity -/

/-- Row off-diagonal L1 norm `∑_{j < n, j ≠ i} |A_{ij}|`. -/
def offDiagAbsSum (n : Nat) (A : Mat) (i : Nat) : Q :=
  sumRange n (fun j =>
    match natEqDec i j with
    | PSum.inl _ => Q.zero
    | PSum.inr _ => Q.abs (A i j))

/-- Strictly diagonally dominant (`∀ i < n, ∑_{j ≠ i} |A_{ij}| < A_{ii}`). -/
def IsSDD (n : Nat) (A : Mat) : Prop :=
  ∀ i, i < n → Q.Lt (offDiagAbsSum n A i) (A i i)

/-- Weakly diagonally dominant (`∀ i < n, ∑_{j ≠ i} |A_{ij}| ≤ A_{ii}`). -/
def IsDD (n : Nat) (A : Mat) : Prop :=
  ∀ i, i < n → Q.Le (offDiagAbsSum n A i) (A i i)

private theorem abs_bound_two_mul (a x y : Q) :
    Q.Le (Q.neg (Q.mul (Q.abs a) (Q.add (Q.sq x) (Q.sq y))))
         (Q.mul Q.two (Q.mul a (Q.mul x y))) := by
  have h1 : Q.Le (Q.neg (Q.abs (Q.mul a (Q.mul x y)))) (Q.mul a (Q.mul x y)) :=
    Q.neg_abs_le (Q.mul a (Q.mul x y))
  have h2 : Q.Le (Q.neg (Q.mul Q.two (Q.abs (Q.mul a (Q.mul x y)))))
                 (Q.mul Q.two (Q.mul a (Q.mul x y))) := by
    have h2pos : Q.Le Q.zero Q.two := Q.le_of_lt (zofNat_pos (Nat.zero_lt_succ 1))
    have hm := Q.mul_le_mul_of_nonneg_left h1 h2pos
    exact Q.le_congr (Q.mul_neg Q.two _) (Q.eq_refl _) hm
  have habs : Q.Eq (Q.mul Q.two (Q.abs (Q.mul a (Q.mul x y))))
                   (Q.mul (Q.abs a) (Q.mul Q.two (Q.mul (Q.abs x) (Q.abs y)))) := by
    have ha1 := Q.abs_mul a (Q.mul x y)
    have ha2 := Q.abs_mul x y
    have h12 : Q.Eq (Q.abs (Q.mul a (Q.mul x y))) (Q.mul (Q.abs a) (Q.mul (Q.abs x) (Q.abs y))) :=
      Q.eq_trans ha1 (Q.mul_congr (Q.eq_refl _) ha2)
    exact Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) h12)
      (Q.eq_trans (Q.eq_symm (Q.mul_assoc Q.two (Q.abs a) _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm Q.two (Q.abs a)) (Q.eq_refl _))
          (Q.mul_assoc (Q.abs a) Q.two _)))
  have hamgm : Q.Le (Q.mul Q.two (Q.mul (Q.abs x) (Q.abs y))) (Q.add (Q.sq x) (Q.sq y)) := by
    have hraw := Q.two_mul_le_sq_add_sq (Q.abs x) (Q.abs y)
    have hsqx : Q.Eq (Q.sq (Q.abs x)) (Q.sq x) := by
      unfold Q.Eq Q.sq Q.abs Q.mul
      cases zltOrGe x.num 0 with
      | inl hlt => rw [zabs_of_nonpos (zle_of_lt hlt), zneg_mul_neg]
      | inr hge => rw [zabs_of_nonneg hge]
    have hsqy : Q.Eq (Q.sq (Q.abs y)) (Q.sq y) := by
      unfold Q.Eq Q.sq Q.abs Q.mul
      cases zltOrGe y.num 0 with
      | inl hlt => rw [zabs_of_nonpos (zle_of_lt hlt), zneg_mul_neg]
      | inr hge => rw [zabs_of_nonneg hge]
    exact Q.le_congr (Q.eq_refl _) (Q.add_congr hsqx hsqy) hraw
  have h3 : Q.Le (Q.mul Q.two (Q.abs (Q.mul a (Q.mul x y))))
                 (Q.mul (Q.abs a) (Q.add (Q.sq x) (Q.sq y))) :=
    Q.le_congr (Q.eq_symm habs) (Q.eq_refl _)
      (Q.mul_le_mul_of_nonneg_left hamgm (Q.abs_nonneg a))
  exact Q.le_trans (Q.neg_le_neg h3) h2

/-- Master Gershgorin / SDD quadratic-form lower bound for any symmetric matrix `A`:
    `∑_i (A_{ii} - ∑_{j ≠ i} |A_{ij}|) x_i^2 ≤ x^T A x`. -/
theorem quadForm_ge_sdd_margin {n : Nat} {A : Mat} (hSym : IsSymmetric n A) (x : Vec) :
    Q.Le (sumRange n (fun i => Q.mul (Q.sub (A i i) (offDiagAbsSum n A i)) (Q.sq (x i))))
         (quadForm n A x) := by
  have h2pos : Q.Lt Q.zero Q.two := zofNat_pos (Nat.zero_lt_succ 1)
  apply Q.le_of_mul_le_mul_right h2pos
  -- Show `2 * margin ≤ 2 * quadForm` term-by-term over `(i, j)`.
  let diagTerm : Nat → Nat → Q := fun i j =>
    match natEqDec i j with
    | PSum.inl _ => Q.mul Q.two (Q.mul (A i i) (Q.sq (x i)))
    | PSum.inr _ => Q.neg (Q.mul (Q.abs (A i j)) (Q.add (Q.sq (x i)) (Q.sq (x j))))
  let quadTerm : Nat → Nat → Q := fun i j =>
    Q.mul Q.two (Q.mul (A i j) (Q.mul (x i) (x j)))
  have hpoint : ∀ i j, i < n → j < n → Q.Le (diagTerm i j) (quadTerm i j) := by
    intro i j _ _
    dsimp only [diagTerm, quadTerm]
    cases natEqDec i j with
    | inl heq =>
      change Q.Le (Q.mul Q.two (Q.mul (A i i) (Q.sq (x i))))
                  (Q.mul Q.two (Q.mul (A i j) (Q.mul (x i) (x j))))
      rw [heq]; exact Q.le_refl _
    | inr _ =>
      exact abs_bound_two_mul (A i j) (x i) (x j)
  have hsum_le :
      Q.Le (sumRange n (fun i => sumRange n (fun j => diagTerm i j)))
           (sumRange n (fun i => sumRange n (fun j => quadTerm i j))) :=
    sumRange_le_sumRange (fun i hi => sumRange_le_sumRange (fun j hj => hpoint i j hi hj))
  -- RHS equals `quadForm n A x * 2`.
  have hRHS : Q.Eq (sumRange n (fun i => sumRange n (fun j => quadTerm i j)))
                   (Q.mul (quadForm n A x) Q.two) := by
    have h1 : Q.Eq (sumRange n (fun i => sumRange n (fun j => quadTerm i j)))
                   (Q.mul Q.two (sumRange n (fun i => sumRange n (fun j => Q.mul (A i j) (Q.mul (x i) (x j)))))) :=
      Q.eq_trans
        (sumRange_congr (fun i _ => sumRange_mul_left n Q.two (fun j => Q.mul (A i j) (Q.mul (x i) (x j)))))
        (sumRange_mul_left n Q.two _)
    have h2 : Q.Eq (sumRange n (fun i => sumRange n (fun j => Q.mul (A i j) (Q.mul (x i) (x j)))))
                   (quadForm n A x) := by
      unfold quadForm dot matVec matVecRect
      exact sumRange_congr (fun i _ =>
        Q.eq_trans
          (sumRange_congr (fun j _ =>
            Q.eq_trans (Q.eq_symm (Q.mul_assoc (A i j) (x i) (x j)))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm (A i j) (x i)) (Q.eq_refl (x j)))
                (Q.mul_assoc (x i) (A i j) (x j)))))
          (sumRange_mul_left n (x i) (fun j => Q.mul (A i j) (x j))))
    exact Q.eq_trans h1 (Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) h2) (Q.mul_comm Q.two _))
  -- LHS equals `margin * 2`.
  let offEntry : Nat → Nat → Q := fun i j =>
    match natEqDec i j with
    | PSum.inl _ => Q.zero
    | PSum.inr _ => Q.abs (A i j)
  have hSplit :
      Q.Eq (sumRange n (fun i => sumRange n (fun j => diagTerm i j)))
           (Q.sub (sumRange n (fun i => Q.mul Q.two (Q.mul (A i i) (Q.sq (x i)))))
                  (Q.add (sumRange n (fun i => sumRange n (fun j => Q.mul (offEntry i j) (Q.sq (x i)))))
                         (sumRange n (fun i => sumRange n (fun j => Q.mul (offEntry i j) (Q.sq (x j))))))) := by
    have hrow : ∀ i, i < n →
        Q.Eq (sumRange n (fun j => diagTerm i j))
             (Q.sub (Q.mul Q.two (Q.mul (A i i) (Q.sq (x i))))
                    (Q.add (sumRange n (fun j => Q.mul (offEntry i j) (Q.sq (x i))))
                           (sumRange n (fun j => Q.mul (offEntry i j) (Q.sq (x j)))))) := by
      intro i hi
      let fD : Nat → Q := fun j =>
        match natEqDec i j with
        | PSum.inl _ => Q.mul Q.two (Q.mul (A i i) (Q.sq (x i)))
        | PSum.inr _ => Q.zero
      let fO : Nat → Q := fun j =>
        Q.add (Q.mul (offEntry i j) (Q.sq (x i))) (Q.mul (offEntry i j) (Q.sq (x j)))
      have hterm : ∀ j, j < n → Q.Eq (diagTerm i j) (Q.sub (fD j) (fO j)) := by
        intro j _
        dsimp only [diagTerm, fD, fO, offEntry]
        cases natEqDec i j with
        | inl _ =>
          have hz1 : Q.Eq (Q.mul Q.zero (Q.sq (x i))) Q.zero := Q.zero_mul _
          have hz2 : Q.Eq (Q.mul Q.zero (Q.sq (x j))) Q.zero := Q.zero_mul _
          have hz3 : Q.Eq (Q.add (Q.mul Q.zero (Q.sq (x i))) (Q.mul Q.zero (Q.sq (x j)))) Q.zero :=
            Q.eq_trans (Q.add_congr hz1 hz2) (Q.zero_add Q.zero)
          exact Q.eq_symm (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.neg_congr hz3)) (Q.add_zero _))
        | inr _ =>
          have hd : Q.Eq (Q.mul (Q.abs (A i j)) (Q.add (Q.sq (x i)) (Q.sq (x j))))
                         (Q.add (Q.mul (Q.abs (A i j)) (Q.sq (x i))) (Q.mul (Q.abs (A i j)) (Q.sq (x j)))) :=
            Q.mul_add _ _ _
          exact Q.eq_trans (Q.neg_congr hd) (Q.eq_symm (Q.zero_add _))
      have hDsingle : Q.Eq (sumRange n fD) (Q.mul Q.two (Q.mul (A i i) (Q.sq (x i)))) := by
        have hs := sumRange_single hi fD (fun j _ hne => by
          dsimp only [fD]
          cases natEqDec i j with
          | inl heq => exact False.elim (hne (_root_.Eq.symm heq))
          | inr _ => exact Q.eq_refl Q.zero)
        apply Q.eq_trans hs
        dsimp only [fD]
        cases natEqDec i i with
        | inl _ => exact Q.eq_refl _
        | inr hne => exact False.elim (hne rfl)
      exact Q.eq_trans (sumRange_congr hterm)
        (Q.eq_trans (sumRange_sub n fD fO)
          (Q.sub_congr hDsingle (sumRange_add n _ _)))
    exact Q.eq_trans (sumRange_congr hrow)
      (Q.eq_trans (sumRange_sub n _ _)
        (Q.sub_congr (Q.eq_refl _) (sumRange_add n _ _)))
  -- By symmetry `|A_{ij}| = |A_{ji}|`, the two off-diagonal sums are identical!
  have hOffSym :
      Q.Eq (sumRange n (fun i => sumRange n (fun j => Q.mul (offEntry i j) (Q.sq (x j)))))
           (sumRange n (fun i => sumRange n (fun j => Q.mul (offEntry i j) (Q.sq (x i))))) := by
    apply Q.eq_trans (sumRange_swap n n (fun i j => Q.mul (offEntry i j) (Q.sq (x j))))
    refine sumRange_congr (fun j hj => sumRange_congr (fun i hi => ?_))
    apply Q.mul_congr _ (Q.eq_refl (Q.sq (x j)))
    dsimp only [offEntry]
    cases natEqDec i j with
    | inl heq =>
      cases natEqDec j i with
      | inl _ => exact Q.eq_refl Q.zero
      | inr hne => exact False.elim (hne (_root_.Eq.symm heq))
    | inr hne =>
      cases natEqDec j i with
      | inl heq => exact False.elim (hne (_root_.Eq.symm heq))
      | inr _ => exact Q.abs_congr (hSym i j hi hj)
  have hOffVal :
      Q.Eq (sumRange n (fun i => sumRange n (fun j => Q.mul (offEntry i j) (Q.sq (x i)))))
           (sumRange n (fun i => Q.mul (offDiagAbsSum n A i) (Q.sq (x i)))) :=
    sumRange_congr (fun i _ => sumRange_mul_right n (Q.sq (x i)) (fun j => offEntry i j))
  have hLHS :
      Q.Eq (Q.mul (sumRange n (fun i => Q.mul (Q.sub (A i i) (offDiagAbsSum n A i)) (Q.sq (x i)))) Q.two)
           (sumRange n (fun i => sumRange n (fun j => diagTerm i j))) := by
    have hA1 :
        Q.Eq (Q.mul (sumRange n (fun i => Q.mul (Q.sub (A i i) (offDiagAbsSum n A i)) (Q.sq (x i)))) Q.two)
             (Q.sub (sumRange n (fun i => Q.mul Q.two (Q.mul (A i i) (Q.sq (x i)))))
                    (Q.mul Q.two (sumRange n (fun i => Q.mul (offDiagAbsSum n A i) (Q.sq (x i)))))) := by
      have hm1 : Q.Eq (sumRange n (fun i => Q.mul (Q.sub (A i i) (offDiagAbsSum n A i)) (Q.sq (x i))))
                      (Q.sub (sumRange n (fun i => Q.mul (A i i) (Q.sq (x i))))
                             (sumRange n (fun i => Q.mul (offDiagAbsSum n A i) (Q.sq (x i))))) :=
        Q.eq_trans (sumRange_congr (fun i _ => Q.sub_mul (A i i) (offDiagAbsSum n A i) (Q.sq (x i))))
          (sumRange_sub n _ _)
      exact Q.eq_trans (Q.mul_comm _ Q.two)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) hm1)
          (Q.eq_trans (Q.mul_sub Q.two _ _)
            (Q.sub_congr (Q.eq_symm (sumRange_mul_left n Q.two _)) (Q.eq_refl _))))
    have hA2 :
        Q.Eq (Q.mul Q.two (sumRange n (fun i => Q.mul (offDiagAbsSum n A i) (Q.sq (x i)))))
             (Q.add (sumRange n (fun i => sumRange n (fun j => Q.mul (offEntry i j) (Q.sq (x i)))))
                    (sumRange n (fun i => sumRange n (fun j => Q.mul (offEntry i j) (Q.sq (x j)))))) :=
      Q.eq_trans (Q.two_mul_eq_add _)
        (Q.add_congr (Q.eq_symm hOffVal) (Q.eq_trans (Q.eq_symm hOffVal) (Q.eq_symm hOffSym)))
    exact Q.eq_trans hA1 (Q.eq_trans (Q.sub_congr (Q.eq_refl _) hA2) (Q.eq_symm hSplit))
  exact Q.le_congr (Q.eq_symm hLHS) hRHS hsum_le

/-- Weakly diagonally dominant symmetric matrices are positive semidefinite. -/
theorem dd_quadForm_nonneg {n : Nat} {A : Mat} (hSym : IsSymmetric n A) (hDD : IsDD n A) :
    IsPosSemidef n A := by
  intro x
  have hmargin : Q.Le Q.zero (sumRange n (fun i => Q.mul (Q.sub (A i i) (offDiagAbsSum n A i)) (Q.sq (x i)))) :=
    sumRange_nonneg (fun i hi => Q.mul_nonneg (Q.sub_nonneg_of_le (hDD i hi)) (Q.sq_nonneg (x i)))
  exact Q.le_trans hmargin (quadForm_ge_sdd_margin hSym x)

/-- Strictly diagonally dominant symmetric matrices are strictly positive definite (Gershgorin). -/
theorem sdd_quadForm_pos {n : Nat} {A : Mat} (hSym : IsSymmetric n A) (hSDD : IsSDD n A) :
    IsPosDef n A := by
  intro x hx
  obtain ⟨k, hk, hxk⟩ := hx
  have hmargin :
      Q.Lt Q.zero (sumRange n (fun i => Q.mul (Q.sub (A i i) (offDiagAbsSum n A i)) (Q.sq (x i)))) :=
    sumRange_pos_of_nonneg_and_exists_pos
      (fun i hi => Q.mul_nonneg (Q.sub_nonneg_of_le (Q.le_of_lt (hSDD i hi))) (Q.sq_nonneg (x i)))
      ⟨k, hk, Q.mul_pos (Q.sub_pos_of_lt (hSDD k hk)) (Q.sq_pos_of_ne_zero hxk)⟩
  exact Q.lt_of_lt_of_le hmargin (quadForm_ge_sdd_margin hSym x)

/-! ## Section 2: Rump Congruence PD Certificate (Pillars 3, 11) -/

/-- A square matrix `R` is nonsingular (injective) if `R x ≠ 0` for every nonzero `x`. -/
def IsNonsingular (n : Nat) (R : Mat) : Prop :=
  ∀ x, IsNonzeroVec n x → IsNonzeroVec n (matVec n R x)

/-- Lower-triangular matrix with strictly nonzero diagonal entries. -/
def IsLowerTriNonzeroDiag (n : Nat) (R : Mat) : Prop :=
  (∀ i j, i < j → j < n → Q.Eq (R i j) Q.zero) ∧
  (∀ i, i < n → ¬ Q.Eq (R i i) Q.zero)

/-- Constructive forward substitution solving `R y = x` for lower-triangular `R`
    with nonzero diagonal entries (pure recursion on row index `i`, zero axioms). -/
def fwdSolve (n : Nat) (R : Mat) (hDiag : ∀ i, i < n → ¬ Q.Eq (R i i) Q.zero) (x : Vec) : Vec :=
  let rec go : Nat → Vec
    | 0 => fun _ => Q.zero
    | k + 1 =>
      let prev := go k
      fun i =>
        match natLtOrGe i k with
        | PSum.inl _ => prev i
        | PSum.inr _ =>
          match natEqDec i k with
          | PSum.inr _ => Q.zero
          | PSum.inl _ =>
            match natLtOrGe k n with
            | PSum.inr _ => Q.zero
            | PSum.inl hkn =>
              let rhs := Q.sub (x k) (sumRange k (fun j => Q.mul (R k j) (prev j)))
              Q.divNeZero rhs (R k k) (hDiag k hkn)
  go n

private theorem fwdSolve_go_agree (n : Nat) (R : Mat)
    (hDiag : ∀ i, i < n → ¬ Q.Eq (R i i) Q.zero) (x : Vec) :
    ∀ m i, i < m → fwdSolve.go n R hDiag x (m + 1) i = fwdSolve.go n R hDiag x m i := by
  intro m i him
  dsimp only [fwdSolve.go]
  cases natLtOrGe i m with
  | inl _ => rfl
  | inr hge => exact False.elim (nat_not_lt_of_ge hge him)

private theorem fwdSolve_go_stable (n : Nat) (R : Mat)
    (hDiag : ∀ i, i < n → ¬ Q.Eq (R i i) Q.zero) (x : Vec) :
    ∀ k m i, i < k → k ≤ m → fwdSolve.go n R hDiag x m i = fwdSolve.go n R hDiag x k i := by
  intro k m i hik hkm
  induction m with
  | zero => exact False.elim (nat_not_lt_of_ge hkm (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) hik))
  | succ m' ih =>
    cases natEqDec k (m' + 1) with
    | inl heq => rw [heq]
    | inr hne =>
      have hk_le_m' : k ≤ m' := by
        cases natLtOrGe m' k with
        | inl hlt => exact False.elim (hne (nat_le_antisymm hkm hlt))
        | inr hle => exact hle
      have him' : i < m' := Nat.le_trans hik hk_le_m'
      rw [fwdSolve_go_agree n R hDiag x m' i him', ih hk_le_m']

private theorem fwdSolve_go_row (n : Nat) (R : Mat)
    (hLow : IsLowerTriNonzeroDiag n R) (x : Vec) :
    ∀ m i, i < m → m ≤ n →
      Q.Eq (sumRange n (fun j => Q.mul (R i j) (fwdSolve.go n R hLow.2 x m j))) (x i) := by
  intro m i him hmn
  have hin : i < n := Nat.le_trans him hmn
  let y := fwdSolve.go n R hLow.2 x m
  -- Split `sumRange n` at `i + 1`: terms with `j > i` vanish because `R i j = 0`.
  have htail : ∀ k, i + 1 ≤ k → k ≤ n →
      Q.Eq (sumRange k (fun j => Q.mul (R i j) (y j)))
           (sumRange (i + 1) (fun j => Q.mul (R i j) (y j))) := by
    intro k hik hkn
    induction k with
    | zero => exact nomatch hik
    | succ k' ih =>
      cases natEqDec (i + 1) (k' + 1) with
      | inl heq => rw [← heq]; exact Q.eq_refl _
      | inr hne =>
        have hik' : i + 1 ≤ k' := by
          cases natLtOrGe k' (i + 1) with
          | inl hlt => exact False.elim (hne (nat_le_antisymm hik hlt))
          | inr hle => exact hle
        have hprev := ih hik' (Nat.le_trans (Nat.le_succ k') hkn)
        have hzero : Q.Eq (Q.mul (R i k') (y k')) Q.zero :=
          Q.eq_trans (Q.mul_congr (hLow.1 i k' hik' hkn) (Q.eq_refl _)) (Q.zero_mul _)
        exact Q.eq_trans (Q.add_congr hprev hzero) (Q.add_zero _)
  have htrunc := htail n hin (Nat.le_refl n)
  apply Q.eq_trans htrunc
  -- Now evaluate `sumRange (i + 1)` = `sumRange i + R_{ii} * y_i`.
  change Q.Eq (Q.add (sumRange i (fun j => Q.mul (R i j) (y j))) (Q.mul (R i i) (y i))) (x i)
  have hyi : y i = fwdSolve.go n R hLow.2 x (i + 1) i :=
    fwdSolve_go_stable n R hLow.2 x (i + 1) m i (Nat.lt_succ_self i) him
  have hy_prev : ∀ j, j < i → y j = fwdSolve.go n R hLow.2 x i j :=
    fun j hj => fwdSolve_go_stable n R hLow.2 x i m j hj (nat_le_of_lt him)
  have hsum_prev :
      Q.Eq (sumRange i (fun j => Q.mul (R i j) (y j)))
           (sumRange i (fun j => Q.mul (R i j) (fwdSolve.go n R hLow.2 x i j))) :=
    sumRange_congr (fun j hj => by rw [hy_prev j hj]; exact Q.eq_refl _)
  have hyi_val :
      y i = Q.divNeZero (Q.sub (x i) (sumRange i (fun j => Q.mul (R i j) (fwdSolve.go n R hLow.2 x i j))))
              (R i i) (hLow.2 i hin) := by
    rw [hyi]
    dsimp only [fwdSolve.go]
    cases natLtOrGe i i with
    | inl hlt => exact False.elim (nat_lt_irrefl hlt)
    | inr _ =>
      cases natEqDec i i with
      | inr hne => exact False.elim (hne rfl)
      | inl _ =>
        cases natLtOrGe i n with
        | inr hge => exact False.elim (nat_not_lt_of_ge hge hin)
        | inl _ => rfl
  let S := sumRange i (fun j => Q.mul (R i j) (fwdSolve.go n R hLow.2 x i j))
  have hprod : Q.Eq (Q.mul (R i i) (y i)) (Q.sub (x i) S) := by
    rw [hyi_val]
    unfold Q.divNeZero
    exact Q.eq_trans (Q.eq_symm (Q.mul_assoc (R i i) (Q.sub (x i) S) _))
      (Q.eq_trans (Q.mul_congr (Q.mul_comm (R i i) (Q.sub (x i) S)) (Q.eq_refl _))
        (Q.eq_trans (Q.mul_assoc (Q.sub (x i) S) (R i i) _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_invNeZero (R i i) (hLow.2 i hin)))
            (Q.mul_one (Q.sub (x i) S)))))
  exact Q.eq_trans (Q.add_congr hsum_prev hprod)
    (Q.eq_trans (Q.add_comm S (Q.sub (x i) S))
      (Q.eq_trans (Q.add_assoc (x i) (Q.neg S) S)
        (Q.eq_trans (Q.add_congr (Q.eq_refl (x i)) (Q.add_left_neg S))
          (Q.add_zero (x i)))))

/-- Exact constructive soundness of forward substitution: `R * fwdSolve(R, x) = x`. -/
theorem matVec_fwdSolve {n : Nat} {R : Mat} (hLow : IsLowerTriNonzeroDiag n R) (x : Vec) :
    VecEq n (matVec n R (fwdSolve n R hLow.2 x)) x :=
  fun i hi => fwdSolve_go_row n R hLow x n i hi (Nat.le_refl n)

/-- Constructive check that if `R y = x` and `x ≠ 0`, then `y ≠ 0` (via finite search, zero choice). -/
theorem nonzero_of_matVec_nonzero {n : Nat} {R : Mat} {y x : Vec}
    (heq : VecEq n (matVec n R y) x) (hx : IsNonzeroVec n x) : IsNonzeroVec n y := by
  -- Constructively scan `0 .. n-1` to find a nonzero entry of `y` (or deduce `y ≡ 0`, contradicting `x ≠ 0`).
  have hscan : ∀ m, (∃ j, j < m ∧ ¬ Q.Eq (y j) Q.zero) ∨ (∀ j, j < m → Q.Eq (y j) Q.zero) := by
    intro m
    induction m with
    | zero => exact Or.inr (fun _ hj => nomatch hj)
    | succ k ih =>
      cases ih with
      | inl hfound =>
        obtain ⟨j, hj, hjne⟩ := hfound
        exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hjne⟩
      | inr hall0 =>
        cases Q.eqDec (y k) Q.zero with
        | inr hne => exact Or.inl ⟨k, Nat.lt_succ_self k, hne⟩
        | inl hk0 =>
          refine Or.inr (fun j hj => ?_)
          cases natEqDec j k with
          | inl hjk => rw [hjk]; exact hk0
          | inr hne =>
            have hlt : j < k := by
              cases natLtOrGe j k with
              | inl h => exact h
              | inr hge => exact False.elim (hne (nat_le_antisymm (Nat.le_of_succ_le_succ hj) hge))
            exact hall0 j hlt
  cases hscan n with
  | inl hy => exact hy
  | inr hy0 =>
    obtain ⟨i, hi, hxi⟩ := hx
    have hRy0 : Q.Eq (matVec n R y i) Q.zero :=
      sumRange_zero_terms (fun j hj =>
        Q.eq_trans (Q.mul_congr (Q.eq_refl (R i j)) (hy0 j hj)) (Q.mul_zero (R i j)))
    exact False.elim (hxi (Q.eq_trans (Q.eq_symm (heq i hi)) hRy0))

/-- Rump Congruence PD Certificate (Lower-Triangular Factor, Pillars 3 & 11):
    If `A` is symmetric, `R` is lower-triangular with nonzero diagonal, and `R^T A R` is SDD,
    then `A` is strictly positive definite. -/
theorem rump_congruence_lowerTri_pd {n : Nat} {A R : Mat}
    (hSym : IsSymmetric n A)
    (hLow : IsLowerTriNonzeroDiag n R)
    (hSDD : IsSDD n (matMul n (transpose R) (matMul n A R))) :
    IsPosDef n A := by
  have hCongPD : IsPosDef n (matMul n (transpose R) (matMul n A R)) :=
    sdd_quadForm_pos (congruence_symm hSym R) hSDD
  intro x hx
  let y := fwdSolve n R hLow.2 x
  have hRy : VecEq n (matVec n R y) x := matVec_fwdSolve hLow x
  have hyne : IsNonzeroVec n y := nonzero_of_matVec_nonzero hRy hx
  have hpos : Q.Lt Q.zero (quadForm n (matMul n (transpose R) (matMul n A R)) y) := hCongPD y hyne
  have heq1 : Q.Eq (quadForm n (matMul n (transpose R) (matMul n A R)) y) (quadForm n A (matVec n R y)) :=
    quadForm_congruence n A R y
  have heq2 : Q.Eq (quadForm n A (matVec n R y)) (quadForm n A x) :=
    quadForm_congr (fun _ _ _ _ => Q.eq_refl _) hRy
  exact Q.lt_congr (Q.eq_refl Q.zero) (Q.eq_trans heq1 heq2) hpos

/-- Rump Congruence PD Certificate (General Pivoted / Right-Inverse Witness, Pillars 3 & 11):
    If `A` is symmetric, `R * S = I`, and `R^T A R` is SDD, then `A` is strictly positive definite. -/
theorem rump_congruence_rightInv_pd {n : Nat} {A R S : Mat}
    (hSym : IsSymmetric n A)
    (hInv : MatEq n n (matMul n R S) matId)
    (hSDD : IsSDD n (matMul n (transpose R) (matMul n A R))) :
    IsPosDef n A := by
  have hCongPD : IsPosDef n (matMul n (transpose R) (matMul n A R)) :=
    sdd_quadForm_pos (congruence_symm hSym R) hSDD
  intro x hx
  let y := matVec n S x
  have hRy : VecEq n (matVec n R y) x := fun i hi =>
    Q.eq_trans (Q.eq_symm (matMul_matVec n R S x i hi))
      (Q.eq_trans (matVec_congr hInv (fun _ _ => Q.eq_refl _) i hi) (matId_matVec n x i hi))
  have hyne : IsNonzeroVec n y := nonzero_of_matVec_nonzero hRy hx
  have hpos := hCongPD y hyne
  have heq := Q.eq_trans (quadForm_congruence n A R y) (quadForm_congr (fun _ _ _ _ => Q.eq_refl _) hRy)
  exact Q.lt_congr (Q.eq_refl Q.zero) heq hpos

/-- Congruence preserves strict positive definiteness for any injective factor `R`. -/
theorem congruence_preserves_pd {n : Nat} {A R : Mat}
    (hPD : IsPosDef n A) (hNS : IsNonsingular n R) :
    IsPosDef n (matMul n (transpose R) (matMul n A R)) := by
  intro x hx
  exact Q.lt_congr (Q.eq_refl Q.zero) (Q.eq_symm (quadForm_congruence n A R x))
    (hPD (matVec n R x) (hNS x hx))

/-! ## Section 3: Collatz–Wielandt Perron–Frobenius Lower Bounds (Pillars 3, 13) -/

/-- Weighted Collatz–Wielandt bilinear lower bound:
    if `A v ≥ λ v` entrywise and `w ≥ 0`, then `w^T (A v) ≥ λ (w^T v)`. -/
theorem collatz_wielandt_weighted_lb {n : Nat} {A : Mat} {v w : Vec} {lam : Q}
    (hw : IsNonnegVec n w)
    (hsub : ∀ i, i < n → Q.Le (Q.mul lam (v i)) (matVec n A v i)) :
    Q.Le (Q.mul lam (dot n w v)) (dot n w (matVec n A v)) :=
  Q.le_congr (dot_scale_right n lam w v) (Q.eq_refl _)
    (dot_le_of_nonneg_left hw hsub)

/-- Collatz–Wielandt Rayleigh quotient lower bound:
    if `v ≥ 0` and `A v ≥ λ v`, then `v^T A v ≥ λ (v^T v)`. -/
theorem collatz_wielandt_rayleigh_lb {n : Nat} {A : Mat} {v : Vec} {lam : Q}
    (hv : IsNonnegVec n v)
    (hsub : ∀ i, i < n → Q.Le (Q.mul lam (v i)) (matVec n A v i)) :
    Q.Le (Q.mul lam (dot n v v)) (quadForm n A v) :=
  collatz_wielandt_weighted_lb hv hsub

/-- Collatz–Wielandt power-iteration lower bound:
    if `A ≥ 0`, `λ ≥ 0`, and `A v ≥ λ v`, then `(A^k v)_i ≥ λ^k v_i` for all `k : Nat`. -/
theorem collatz_wielandt_iter_lb {n : Nat} {A : Mat} {v : Vec} {lam : Q}
    (hA : IsNonnegMat n A) (hlam : Q.Le Q.zero lam)
    (hsub : ∀ i, i < n → Q.Le (Q.mul lam (v i)) (matVec n A v i)) :
    ∀ k i, i < n → Q.Le (Q.mul (Q.pow lam k) (v i)) (matVec n (matPow n A k) v i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact Q.le_congr (Q.eq_symm (Q.one_mul (v i))) (Q.eq_symm (matId_matVec n v i hi)) (Q.le_refl (v i))
  | succ m ih =>
    intro i hi
    have hstep1 : Q.Le (matVec n A (vecScale (Q.pow lam m) v) i) (matVec n A (matVec n (matPow n A m) v) i) :=
      matVec_le_of_nonneg hA ih i hi
    have hstep2 : Q.Le (Q.mul (Q.pow lam m) (Q.mul lam (v i))) (Q.mul (Q.pow lam m) (matVec n A v i)) :=
      Q.mul_le_mul_of_nonneg_left (hsub i hi) (Q.pow_nonneg hlam m)
    have hLHS : Q.Eq (Q.mul (Q.pow lam (m + 1)) (v i)) (Q.mul (Q.pow lam m) (Q.mul lam (v i))) :=
      Q.mul_assoc (Q.pow lam m) lam (v i)
    have hMid : Q.Eq (Q.mul (Q.pow lam m) (matVec n A v i)) (matVec n A (vecScale (Q.pow lam m) v) i) :=
      Q.eq_symm (matVec_scale n A (Q.pow lam m) v i hi)
    have hRHS : Q.Eq (matVec n A (matVec n (matPow n A m) v) i) (matVec n (matPow n A (m + 1)) v i) :=
      Q.eq_symm (matPow_succ_matVec n A m v i hi)
    exact Q.le_trans (Q.le_congr (Q.eq_symm hLHS) hMid hstep2)
      (Q.le_congr (Q.eq_refl _) hRHS hstep1)

/-- Classical Collatz–Wielandt spectral lower bound without reals or eigenvalues:
    if `v > 0` with `A v ≥ λ v`, and `u ≥ 0` is any nonzero left sub-eigenvector with
    `A^T u ≤ μ u`, then `λ ≤ μ`. -/
theorem collatz_wielandt_spectral_lb {n : Nat} {A : Mat} {v u : Vec} {lam mu : Q}
    (hv : IsPosVec n v)
    (hsub : ∀ i, i < n → Q.Le (Q.mul lam (v i)) (matVec n A v i))
    (hu : IsNonnegVec n u) (hune : IsNonzeroVec n u)
    (hsup : ∀ i, i < n → Q.Le (matVec n (transpose A) u i) (Q.mul mu (u i))) :
    Q.Le lam mu := by
  have huv_pos : Q.Lt Q.zero (dot n u v) := dot_pos_of_nonneg_nonzero_pos hu hune hv
  apply Q.le_of_mul_le_mul_right huv_pos
  have h1 : Q.Le (Q.mul lam (dot n u v)) (dot n u (matVec n A v)) :=
    collatz_wielandt_weighted_lb hu hsub
  have h2 : Q.Eq (dot n u (matVec n A v)) (dot n (matVec n (transpose A) u) v) :=
    dot_matVec_eq_dot_transpose n A u v
  have h3 : Q.Le (dot n (matVec n (transpose A) u) v) (dot n (vecScale mu u) v) :=
    dot_le_of_nonneg_right (fun i hi => Q.le_of_lt (hv i hi)) hsup
  have h4 : Q.Eq (dot n (vecScale mu u) v) (Q.mul mu (dot n u v)) :=
    dot_scale_left n mu u v
  exact Q.le_trans h1 (Q.le_congr (Q.eq_symm h2) h4 h3)

end AtomicMatrix
