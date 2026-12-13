/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicPoly.Certificates
-----------------------
Choice-free, zero-axiom polynomial positivity certificates:
1. Bernstein-basis positivity, partition of unity, lower/upper bounds on `[0, 1]` and `[a, b]`
   (Pillar 10 — Compactness without Heine–Borel / Tychonoff!)
2. Univariate rational Sum-of-Squares (`SOS`) global and Putinar-interval positivity certificates
   (Pillars 5, 10)
-/

import AtomicPoly.Basic

namespace AtomicPoly

open AtomicRat
open AtomicRat.IntCore

/-! ## Section 1: Bernstein-Basis Positivity Certificate (Pillar 10) -/

/-- Exact binomial coefficient `C(n, k)` via Pascal recursion (zero axioms). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m, choose m (m + 1) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ j ihj =>
        change choose j (j + 1) + choose j (j + 2) = 0
        have h2 : ∀ a b, a < b → choose a b = 0 := by
          intro a
          induction a with
          | zero =>
            intro b hb
            cases b with
            | zero => exact nomatch hb
            | succ _ => rfl
          | succ r ihr =>
            intro b hb
            cases b with
            | zero => exact nomatch hb
            | succ b' =>
              have hlt : r < b' := Nat.le_of_succ_le_succ hb
              change choose r b' + choose r (b' + 1) = 0
              rw [ihr b' hlt, ihr (b' + 1) (Nat.lt_succ_of_lt hlt)]
        rw [ihj, h2 j (j + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self j))]
    change choose k k + choose k (k + 1) = 1
    rw [ih, hgt k]

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, 0, h => nomatch h
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => nomatch h
  | n + 1, k + 1, h => by
    have hlt : n < k := Nat.le_of_succ_le_succ h
    change choose n k + choose n (k + 1) = 0
    rw [choose_eq_zero_of_lt hlt, choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]

/-- Degree-`d` Bernstein basis polynomial `B_{d,k}(x) = C(d,k) x^k (1 - x)^(d - k)`. -/
def bernsteinBasis (d k : Nat) (x : Q) : Q :=
  Q.mul (Q.ofNat (choose d k)) (Q.mul (Q.pow x k) (Q.pow (Q.sub Q.one x) (d - k)))

/-- Evaluation of a polynomial given by Bernstein coefficients `b : Nat → Q` of degree `d`. -/
def evalBernstein (d : Nat) (b : Nat → Q) (x : Q) : Q :=
  sumRange (d + 1) (fun k => Q.mul (b k) (bernsteinBasis d k x))

/-- Explicit conversion of a Bernstein basis polynomial to monomial `Poly` representation. -/
def bernsteinBasisPoly (d k : Nat) : Poly :=
  scale (Q.ofNat (choose d k)) (mul (pow varX k) (pow (sub (const Q.one) varX) (d - k)))

/-- Explicit conversion of a Bernstein expansion to monomial `Poly` representation. -/
def bernsteinToPoly : Nat → (Nat → Q) → Poly
  | 0, b => scale (b 0) (bernsteinBasisPoly 0 0)
  | d + 1, b =>
    let rec go : Nat → Poly
      | 0 => zero
      | m + 1 => add (go m) (scale (b m) (bernsteinBasisPoly (d + 1) m))
    go (d + 2)

theorem eval_bernsteinBasisPoly (d k : Nat) (x : Q) :
    Q.Eq (eval (bernsteinBasisPoly d k) x) (bernsteinBasis d k x) := by
  unfold bernsteinBasisPoly bernsteinBasis
  have h1 : Q.Eq (eval (pow varX k) x) (Q.pow x k) :=
    Q.eq_trans (eval_pow varX k x) (Q.pow_congr (eval_varX x) k)
  have h1mx : Q.Eq (eval (sub (const Q.one) varX) x) (Q.sub Q.one x) :=
    Q.eq_trans (eval_sub (const Q.one) varX x) (Q.sub_congr (eval_const Q.one x) (eval_varX x))
  have h2 : Q.Eq (eval (pow (sub (const Q.one) varX) (d - k)) x) (Q.pow (Q.sub Q.one x) (d - k)) :=
    Q.eq_trans (eval_pow _ (d - k) x) (Q.pow_congr h1mx (d - k))
  exact Q.eq_trans (eval_scale _ _ x)
    (Q.mul_congr (Q.eq_refl _) (Q.eq_trans (eval_mul _ _ x) (Q.mul_congr h1 h2)))

theorem eval_bernsteinToPoly (d : Nat) (b : Nat → Q) (x : Q) :
    Q.Eq (eval (bernsteinToPoly d b) x) (evalBernstein d b x) := by
  cases d with
  | zero =>
    unfold bernsteinToPoly evalBernstein
    change Q.Eq (eval (scale (b 0) (bernsteinBasisPoly 0 0)) x)
                (Q.add Q.zero (Q.mul (b 0) (bernsteinBasis 0 0 x)))
    exact Q.eq_trans (eval_scale (b 0) (bernsteinBasisPoly 0 0) x)
      (Q.eq_trans (Q.mul_congr (Q.eq_refl (b 0)) (eval_bernsteinBasisPoly 0 0 x))
        (Q.eq_symm (Q.zero_add _)))
  | succ d' =>
    unfold bernsteinToPoly evalBernstein
    have hgo : ∀ m, Q.Eq (eval (bernsteinToPoly.go d' b m) x)
                         (sumRange m (fun k => Q.mul (b k) (bernsteinBasis (d' + 1) k x))) := by
      intro m
      induction m with
      | zero => exact Q.eq_refl Q.zero
      | succ j ih =>
        dsimp only [bernsteinToPoly.go]
        exact Q.eq_trans (eval_add _ _ x)
          (Q.add_congr ih
            (Q.eq_trans (eval_scale (b j) (bernsteinBasisPoly (d' + 1) j) x)
              (Q.mul_congr (Q.eq_refl (b j)) (eval_bernsteinBasisPoly (d' + 1) j x))))
    exact hgo (d' + 2)

/-- Every Bernstein basis polynomial is nonnegative on `[0, 1]`. -/
theorem bernsteinBasis_nonneg (d k : Nat) {x : Q} (hx0 : Q.Le Q.zero x) (hx1 : Q.Le x Q.one) :
    Q.Le Q.zero (bernsteinBasis d k x) := by
  unfold bernsteinBasis
  have hc : Q.Le Q.zero (Q.ofNat (choose d k)) := Q.zero_le_iff.mpr (zofNat_nonneg (choose d k))
  have h1mx : Q.Le Q.zero (Q.sub Q.one x) := Q.sub_nonneg_of_le hx1
  exact Q.mul_nonneg hc (Q.mul_nonneg (Q.pow_nonneg hx0 k) (Q.pow_nonneg h1mx (d - k)))

/-- Exact Bernstein partition of unity: `∑_{k=0}^d B_{d,k}(x) = 1` for ALL `d : Nat` and ALL `x : Q`
    (proved constructively via Pascal's identity, zero axioms). -/
theorem bernstein_partition_of_unity (d : Nat) (x : Q) :
    Q.Eq (sumRange (d + 1) (fun k => bernsteinBasis d k x)) Q.one := by
  let y := Q.sub Q.one x
  have hxy : Q.Eq (Q.add x y) Q.one :=
    Q.eq_trans (Q.add_comm x (Q.sub Q.one x))
      (Q.eq_trans (Q.add_assoc Q.one (Q.neg x) x)
        (Q.eq_trans (Q.add_congr (Q.eq_refl Q.one) (Q.add_left_neg x)) (Q.add_zero Q.one)))
  induction d with
  | zero =>
    change Q.Eq (Q.add Q.zero (Q.mul (Q.ofNat 1) (Q.mul Q.one Q.one))) Q.one
    exact Q.eq_trans (Q.zero_add _) (Q.eq_trans (Q.mul_congr (Q.eq_refl Q.one) (Q.one_mul Q.one)) (Q.one_mul Q.one))
  | succ m ih =>
    -- Show `∑_{k=0}^{m+1} B_{m+1,k}(x) = (x + y) * ∑_{k=0}^m B_{m,k}(x) = 1 * 1 = 1`!
    let tA : Nat → Q := fun k =>
      match k with
      | 0 => Q.zero
      | j + 1 => Q.mul x (bernsteinBasis m j x)
    let tB : Nat → Q := fun k =>
      Q.mul y (bernsteinBasis m k x)
    have hsplit : ∀ k, k < m + 2 → Q.Eq (bernsteinBasis (m + 1) k x) (Q.add (tA k) (tB k)) := by
      intro k hk
      cases k with
      | zero =>
        dsimp only [tA, tB, bernsteinBasis]
        have h0m : choose m 0 = 1 := by cases m <;> rfl
        have hL : Q.Eq (Q.mul (Q.ofNat (choose (m + 1) 0)) (Q.mul (Q.pow x 0) (Q.pow y (m + 1 - 0))))
                       (Q.mul y (Q.pow y m)) :=
          Q.eq_trans (Q.one_mul _) (Q.eq_trans (Q.one_mul _) (Q.mul_comm (Q.pow y m) y))
        have hR : Q.Eq (Q.add Q.zero (Q.mul y (Q.mul (Q.ofNat (choose m 0)) (Q.mul (Q.pow x 0) (Q.pow y (m - 0))))))
                       (Q.mul y (Q.pow y m)) := by
          rw [h0m, nat_sub_zero]
          exact Q.eq_trans (Q.zero_add _)
            (Q.mul_congr (Q.eq_refl y) (Q.eq_trans (Q.one_mul _) (Q.one_mul _)))
        exact Q.eq_trans hL (Q.eq_symm hR)
      | succ j =>
        dsimp only [tA, tB, bernsteinBasis]
        have hjm : j ≤ m := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)
        have hpow_x : Q.Eq (Q.pow x (j + 1)) (Q.mul x (Q.pow x j)) := Q.mul_comm (Q.pow x j) x
        have hpas : Q.Eq (Q.ofNat (choose (m + 1) (j + 1)))
                         (Q.add (Q.ofNat (choose m j)) (Q.ofNat (choose m (j + 1)))) :=
          Q.ofInt_add (Int.ofNat (choose m j)) (Int.ofNat (choose m (j + 1)))
        have hsub1 : m + 1 - (j + 1) = m - j := nat_succ_sub_succ m j
        rw [hsub1]
        -- Expand `C(m+1, j+1) * x^{j+1} * y^{m-j} = C(m,j) * x^{j+1} * y^{m-j} + C(m,j+1) * x^{j+1} * y^{m-j}`
        have hdist :
            Q.Eq (Q.mul (Q.ofNat (choose (m + 1) (j + 1))) (Q.mul (Q.pow x (j + 1)) (Q.pow y (m - j))))
                 (Q.add (Q.mul (Q.ofNat (choose m j)) (Q.mul (Q.pow x (j + 1)) (Q.pow y (m - j))))
                        (Q.mul (Q.ofNat (choose m (j + 1))) (Q.mul (Q.pow x (j + 1)) (Q.pow y (m - j))))) :=
          Q.eq_trans (Q.mul_congr hpas (Q.eq_refl _)) (Q.add_mul _ _ _)
        apply Q.eq_trans hdist
        apply Q.add_congr
        · -- First term: `C(m,j) * ((x^j * x) * y^{m-j}) = x * (C(m,j) * (x^j * y^{m-j}))`
          exact Q.eq_trans
            (Q.mul_congr (Q.eq_refl _)
              (Q.eq_trans (Q.mul_congr hpow_x (Q.eq_refl _)) (Q.mul_assoc x (Q.pow x j) (Q.pow y (m - j)))))
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.ofNat (choose m j)) x _))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm (Q.ofNat (choose m j)) x) (Q.eq_refl _))
                (Q.mul_assoc x (Q.ofNat (choose m j)) _)))
        · -- Second term: either `j = m` (both sides 0 since `choose m (m+1) = 0`) or `j < m` so `m - j = (m - (j+1)) + 1`!
          cases natEqDec j m with
          | inl hjeq =>
            rw [hjeq]
            have hcz : choose m (m + 1) = 0 := choose_eq_zero_of_lt (Nat.lt_succ_self m)
            rw [hcz]
            exact Q.eq_trans (Q.zero_mul _) (Q.eq_symm (Q.eq_trans (Q.mul_congr (Q.eq_refl y) (Q.zero_mul _)) (Q.mul_zero y)))
          | inr hjne =>
            have hjlt : j < m := by
              cases natLtOrGe j m with
              | inl hlt => exact hlt
              | inr hge => exact False.elim (hjne (nat_le_antisymm hjm hge))
            have hsub2 : m - j = (m - (j + 1)) + 1 := by
              have h1 : (m - (j + 1)) + (j + 1) = m := nat_sub_add_cancel hjlt
              have h2 : ((m - (j + 1)) + 1) + j = m := by
                rw [nat_add_assoc, nat_add_comm 1 j]; exact h1
              have h3 : (m - j) + j = ((m - (j + 1)) + 1) + j := by
                rw [nat_sub_add_cancel hjm, h2]
              exact nat_add_right_cancel h3
            rw [hsub2]
            -- `C(m, j+1) * (x^{j+1} * (y^{m-(j+1)} * y)) = y * (C(m, j+1) * (x^{j+1} * y^{m-(j+1)}))`
            change Q.Eq (Q.mul (Q.ofNat (choose m (j + 1))) (Q.mul (Q.pow x (j + 1)) (Q.mul (Q.pow y (m - (j + 1))) y)))
                        (Q.mul y (Q.mul (Q.ofNat (choose m (j + 1))) (Q.mul (Q.pow x (j + 1)) (Q.pow y (m - (j + 1))))))
            exact Q.eq_trans
              (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc (Q.pow x (j + 1)) (Q.pow y (m - (j + 1))) y)))
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.ofNat (choose m (j + 1))) _ y)) (Q.mul_comm _ y))
    have hsumA : Q.Eq (sumRange (m + 2) tA) (Q.mul x (sumRange (m + 1) (fun j => bernsteinBasis m j x))) := by
      -- Prove `sumRange (k + 1) tA = sumRange k (fun j => x * B_{m,j}(x))` by induction on `k`.
      have hshift : ∀ k, Q.Eq (sumRange (k + 1) tA) (sumRange k (fun j => Q.mul x (bernsteinBasis m j x))) := by
        intro k
        induction k with
        | zero => exact Q.zero_add Q.zero
        | succ r ihr => exact Q.add_congr ihr (Q.eq_refl _)
      exact Q.eq_trans (hshift (m + 1)) (sumRange_mul_left (m + 1) x (fun j => bernsteinBasis m j x))
    have hsumB : Q.Eq (sumRange (m + 2) tB) (Q.mul y (sumRange (m + 1) (fun j => bernsteinBasis m j x))) := by
      have hlast : Q.Eq (tB (m + 1)) Q.zero := by
        dsimp only [tB, bernsteinBasis]
        rw [choose_eq_zero_of_lt (Nat.lt_succ_self m)]
        exact Q.eq_trans (Q.mul_congr (Q.eq_refl y) (Q.zero_mul _)) (Q.mul_zero y)
      exact Q.eq_trans (Q.add_congr (Q.eq_refl _) hlast)
        (Q.eq_trans (Q.add_zero _) (sumRange_mul_left (m + 1) y (fun j => bernsteinBasis m j x)))
    have htotal :
        Q.Eq (sumRange (m + 2) (fun k => bernsteinBasis (m + 1) k x))
             (Q.mul (Q.add x y) (sumRange (m + 1) (fun j => bernsteinBasis m j x))) :=
      Q.eq_trans (sumRange_congr hsplit)
        (Q.eq_trans (sumRange_add (m + 2) tA tB)
          (Q.eq_trans (Q.add_congr hsumA hsumB) (Q.eq_symm (Q.add_mul x y _))))
    exact Q.eq_trans htotal (Q.eq_trans (Q.mul_congr hxy ih) (Q.one_mul Q.one))

/-- Bernstein Positivity Certificate on `[0, 1]` (Pillar 10 — Choice-free Compactness):
    nonnegative Bernstein coefficients certify nonnegativity on `[0, 1]`. -/
theorem bernstein_positivity_cert (d : Nat) (b : Nat → Q)
    (hb : ∀ k, k ≤ d → Q.Le Q.zero (b k)) :
    ∀ x : Q, Q.Le Q.zero x → Q.Le x Q.one → Q.Le Q.zero (evalBernstein d b x) := by
  intro x hx0 hx1
  exact sumRange_nonneg (fun k hk =>
    Q.mul_nonneg (hb k (Nat.le_of_succ_le_succ hk)) (bernsteinBasis_nonneg d k hx0 hx1))

/-- Bernstein Lower-Bound Certificate on `[0, 1]`:
    if every Bernstein coefficient satisfies `m ≤ b_k`, then `m ≤ p(x)` for all `x ∈ [0, 1]`. -/
theorem bernstein_lower_bound_cert (d : Nat) (b : Nat → Q) (m : Q)
    (hb : ∀ k, k ≤ d → Q.Le m (b k)) :
    ∀ x : Q, Q.Le Q.zero x → Q.Le x Q.one → Q.Le m (evalBernstein d b x) := by
  intro x hx0 hx1
  have hm : Q.Eq m (sumRange (d + 1) (fun k => Q.mul m (bernsteinBasis d k x))) :=
    Q.eq_trans (Q.eq_symm (Q.mul_one m))
      (Q.eq_trans (Q.mul_congr (Q.eq_refl m) (Q.eq_symm (bernstein_partition_of_unity d x)))
        (Q.eq_symm (sumRange_mul_left (d + 1) m (fun k => bernsteinBasis d k x))))
  exact Q.le_congr (Q.eq_symm hm) (Q.eq_refl _)
    (sumRange_le_sumRange (fun k hk =>
      Q.mul_le_mul_of_nonneg_right (hb k (Nat.le_of_succ_le_succ hk)) (bernsteinBasis_nonneg d k hx0 hx1)))

/-- Bernstein Upper-Bound Certificate on `[0, 1]`:
    if every Bernstein coefficient satisfies `b_k ≤ M`, then `p(x) ≤ M` for all `x ∈ [0, 1]`. -/
theorem bernstein_upper_bound_cert (d : Nat) (b : Nat → Q) (M : Q)
    (hb : ∀ k, k ≤ d → Q.Le (b k) M) :
    ∀ x : Q, Q.Le Q.zero x → Q.Le x Q.one → Q.Le (evalBernstein d b x) M := by
  intro x hx0 hx1
  have hM : Q.Eq (sumRange (d + 1) (fun k => Q.mul M (bernsteinBasis d k x))) M :=
    Q.eq_trans (sumRange_mul_left (d + 1) M (fun k => bernsteinBasis d k x))
      (Q.eq_trans (Q.mul_congr (Q.eq_refl M) (bernstein_partition_of_unity d x)) (Q.mul_one M))
  exact Q.le_congr (Q.eq_refl _) hM
    (sumRange_le_sumRange (fun k hk =>
      Q.mul_le_mul_of_nonneg_right (hb k (Nat.le_of_succ_le_succ hk)) (bernsteinBasis_nonneg d k hx0 hx1)))

/-- Monomial-form polynomial positivity on `[0, 1]` via Bernstein conversion. -/
theorem poly_bernstein_positivity_cert (p : Poly) (d : Nat) (b : Nat → Q)
    (heq : PointwiseEq p (bernsteinToPoly d b))
    (hb : ∀ k, k ≤ d → Q.Le Q.zero (b k)) :
    ∀ x : Q, Q.Le Q.zero x → Q.Le x Q.one → Q.Le Q.zero (eval p x) := by
  intro x hx0 hx1
  exact Q.le_congr (Q.eq_refl Q.zero) (Q.eq_symm (Q.eq_trans (heq x) (eval_bernsteinToPoly d b x)))
    (bernstein_positivity_cert d b hb x hx0 hx1)

/-- Bernstein lower-bound certificate on an arbitrary compact rational interval `[a, b]` (`a < b`). -/
theorem bernstein_interval_lower_bound (d : Nat) (coeff : Nat → Q) (a b m : Q)
    (hab : Q.Lt a b) (hcoeff : ∀ k, k ≤ d → Q.Le m (coeff k)) :
    ∀ x : Q, Q.Le a x → Q.Le x b →
      Q.Le m (evalBernstein d coeff (Q.divPos (Q.sub x a) (Q.sub b a) (Q.sub_pos_of_lt hab))) := by
  intro x hax hxb
  let hpos := Q.sub_pos_of_lt hab
  let t := Q.divPos (Q.sub x a) (Q.sub b a) hpos
  have ht0 : Q.Le Q.zero t :=
    Q.mul_nonneg (Q.sub_nonneg_of_le hax) (Q.le_of_lt (Q.invPos_pos (Q.sub b a) hpos))
  have ht1 : Q.Le t Q.one := by
    have h1 : Q.Le (Q.sub x a) (Q.sub b a) := Q.add_le_add_right (Q.neg a) hxb
    exact Q.le_congr (Q.eq_refl t) (Q.mul_invPos (Q.sub b a) hpos)
      (Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt (Q.invPos_pos (Q.sub b a) hpos)))
  exact bernstein_lower_bound_cert d coeff m hcoeff t ht0 ht1

/-! ## Section 2: Univariate Rational Sum-of-Squares (`SOS`) Certificates (Pillars 5, 10) -/

/-- Weighted Sum-of-Squares witness `∑_i c_i * q_i(x)^2`. -/
abbrev SOSWitness := List (Q × Poly)

/-- Validity predicate: every weight `c_i` is nonnegative. -/
def IsValidSOS : SOSWitness → Prop
  | [] => True
  | (c, _) :: rest => Q.Le Q.zero c ∧ IsValidSOS rest

/-- Exact monomial polynomial represented by an SOS witness. -/
def sosToPoly : SOSWitness → Poly
  | [] => zero
  | (c, q) :: rest => add (scale c (sq q)) (sosToPoly rest)

/-- Direct evaluation of an SOS witness at `x`. -/
def evalSOS : SOSWitness → Q → Q
  | [], _ => Q.zero
  | (c, q) :: rest, x => Q.add (Q.mul c (Q.sq (eval q x))) (evalSOS rest x)

theorem eval_sosToPoly (w : SOSWitness) (x : Q) :
    Q.Eq (eval (sosToPoly w) x) (evalSOS w x) := by
  induction w with
  | nil => exact Q.eq_refl Q.zero
  | cons hd rest ih =>
    cases hd with
    | mk c q =>
      exact Q.eq_trans (eval_add (scale c (sq q)) (sosToPoly rest) x)
        (Q.add_congr
          (Q.eq_trans (eval_scale c (sq q) x) (Q.mul_congr (Q.eq_refl c) (eval_sq q x)))
          ih)

theorem evalSOS_nonneg {w : SOSWitness} (hw : IsValidSOS w) (x : Q) :
    Q.Le Q.zero (evalSOS w x) := by
  induction w with
  | nil => exact Q.le_refl Q.zero
  | cons hd rest ih =>
    cases hd with
    | mk c q =>
      exact Q.le_congr (Q.zero_add Q.zero) (Q.eq_refl _)
        (Q.add_le_add (Q.mul_nonneg hw.1 (Q.sq_nonneg (eval q x))) (ih hw.2))

/-- Global Univariate Rational SOS Positivity Certificate (Pillars 5, 10):
    `p = ∑ c_i q_i^2` with `c_i ≥ 0` certifies `∀ x ∈ ℚ, p(x) ≥ 0`. -/
theorem sos_positivity_cert (p : Poly) (w : SOSWitness)
    (hw : IsValidSOS w) (heq : PointwiseEq p (sosToPoly w)) :
    ∀ x : Q, Q.Le Q.zero (eval p x) := by
  intro x
  exact Q.le_congr (Q.eq_refl Q.zero) (Q.eq_symm (Q.eq_trans (heq x) (eval_sosToPoly w x)))
    (evalSOS_nonneg hw x)

/-- Global Univariate Rational SOS Lower-Bound Certificate:
    `p = m + ∑ c_i q_i^2` with `c_i ≥ 0` certifies `∀ x ∈ ℚ, p(x) ≥ m`. -/
theorem sos_lower_bound_cert (p : Poly) (m : Q) (w : SOSWitness)
    (hw : IsValidSOS w) (heq : PointwiseEq p (add (const m) (sosToPoly w))) :
    ∀ x : Q, Q.Le m (eval p x) := by
  intro x
  have hev : Q.Eq (eval p x) (Q.add m (evalSOS w x)) :=
    Q.eq_trans (heq x)
      (Q.eq_trans (eval_add (const m) (sosToPoly w) x)
        (Q.add_congr (eval_const m x) (eval_sosToPoly w x)))
  exact Q.le_congr (Q.add_zero m) (Q.eq_symm hev)
    (Q.add_le_add_left m (evalSOS_nonneg hw x))

/-- Univariate Putinar / Schmüdgen Interval SOS Certificate on `[a, b]`:
    `p(x) = s₀(x) + (x - a)(b - x) s₁(x)` with valid SOS witnesses `s₀, s₁` certifies
    `∀ x ∈ [a, b], p(x) ≥ 0`. -/
theorem sos_putinar_interval_cert (p : Poly) (a b : Q) (w0 w1 : SOSWitness)
    (hw0 : IsValidSOS w0) (hw1 : IsValidSOS w1)
    (heq : PointwiseEq p (add (sosToPoly w0)
            (mul (mul (sub varX (const a)) (sub (const b) varX)) (sosToPoly w1)))) :
    ∀ x : Q, Q.Le a x → Q.Le x b → Q.Le Q.zero (eval p x) := by
  intro x hax hxb
  have hxma : Q.Eq (eval (sub varX (const a)) x) (Q.sub x a) :=
    Q.eq_trans (eval_sub varX (const a) x) (Q.sub_congr (eval_varX x) (eval_const a x))
  have hbmx : Q.Eq (eval (sub (const b) varX) x) (Q.sub b x) :=
    Q.eq_trans (eval_sub (const b) varX x) (Q.sub_congr (eval_const b x) (eval_varX x))
  have hprod_ev :
      Q.Eq (eval (mul (mul (sub varX (const a)) (sub (const b) varX)) (sosToPoly w1)) x)
           (Q.mul (Q.mul (Q.sub x a) (Q.sub b x)) (evalSOS w1 x)) :=
    Q.eq_trans (eval_mul _ _ x)
      (Q.mul_congr (Q.eq_trans (eval_mul _ _ x) (Q.mul_congr hxma hbmx)) (eval_sosToPoly w1 x))
  have hfull : Q.Eq (eval p x)
                    (Q.add (evalSOS w0 x) (Q.mul (Q.mul (Q.sub x a) (Q.sub b x)) (evalSOS w1 x))) :=
    Q.eq_trans (heq x)
      (Q.eq_trans (eval_add _ _ x) (Q.add_congr (eval_sosToPoly w0 x) hprod_ev))
  have hnn : Q.Le Q.zero (Q.add (evalSOS w0 x) (Q.mul (Q.mul (Q.sub x a) (Q.sub b x)) (evalSOS w1 x))) :=
    Q.le_congr (Q.zero_add Q.zero) (Q.eq_refl _)
      (Q.add_le_add (evalSOS_nonneg hw0 x)
        (Q.mul_nonneg (Q.mul_nonneg (Q.sub_nonneg_of_le hax) (Q.sub_nonneg_of_le hxb))
          (evalSOS_nonneg hw1 x)))
  exact Q.le_congr (Q.eq_refl Q.zero) (Q.eq_symm hfull) hnn

end AtomicPoly
