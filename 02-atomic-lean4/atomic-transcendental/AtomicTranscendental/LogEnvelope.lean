/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicTranscendental.LogEnvelope
--------------------------------
Pillar 1 — Zero-Log Rational Envelope:
- Exact algebraic logarithm sandwich `1 - 1/x ≤ 2(x - 1)/(x + 1) ≤ x - 1` for all `x > 0`
- Monotonicity and antisymmetry `padeLog (1/x) = - padeLog x`
- Alternating rational Mercator-Taylor bracket `mercatorPartial (2m) u ≤ mercatorPartial (2m+1) u`
  shrinking monotonically with zero transcendental axioms or reals.
All proofs compile with literal empty axiom set `[]`.
-/

import AtomicRat

namespace AtomicTranscendental

open AtomicRat
open AtomicRat.IntCore

/-- Lower algebraic logarithm bound `1 - 1/x` for `x > 0`. -/
def logLower (x : Q) (hx : Q.Lt Q.zero x) : Q := Q.sub Q.one (Q.invPos x hx)

/-- Upper algebraic logarithm bound `x - 1`. -/
def logUpper (x : Q) : Q := Q.sub x Q.one

theorem add_one_pos {x : Q} (hx : Q.Lt Q.zero x) : Q.Lt Q.zero (Q.add x Q.one) :=
  Q.lt_congr (Q.zero_add Q.zero) (Q.eq_refl _)
    (Q.add_lt_of_lt_of_le hx (Q.le_of_lt (zofNat_pos (Nat.zero_lt_succ 0))))

/-- Padé `[1/1]` rational logarithm approximant `2(x - 1)/(x + 1)` for `x > 0`. -/
def padeLog (x : Q) (hx : Q.Lt Q.zero x) : Q :=
  Q.divPos (Q.mul Q.two (Q.sub x Q.one)) (Q.add x Q.one) (add_one_pos hx)

theorem logEnvelope_at_one :
    Q.Eq (logLower Q.one (zofNat_pos (Nat.zero_lt_succ 0))) Q.zero ∧
    Q.Eq (logUpper Q.one) Q.zero := by
  constructor
  · unfold logLower
    have hinv : Q.Eq (Q.invPos Q.one (zofNat_pos (Nat.zero_lt_succ 0))) Q.one :=
      Q.eq_trans (Q.eq_symm (Q.one_mul _)) (Q.mul_invPos Q.one _)
    exact Q.eq_trans (Q.sub_congr (Q.eq_refl Q.one) hinv) (Q.sub_self Q.one)
  · exact Q.sub_self Q.one

/-- Exact algebraic lower-to-Padé inequality: `1 - 1/x ≤ 2(x - 1)/(x + 1)` for all `x > 0`.
    Proof: clearing `x(x + 1) > 0` yields `0 ≤ (x - 1)^2`. -/
theorem logLower_le_padeLog (x : Q) (hx : Q.Lt Q.zero x) :
    Q.Le (logLower x hx) (padeLog x hx) := by
  have hx1 : Q.Lt Q.zero (Q.add x Q.one) := add_one_pos hx
  apply Q.le_of_mul_le_mul_right hx
  apply Q.le_of_mul_le_mul_right hx1
  -- LHS: `(1 - 1/x) * x * (x + 1) = (x - 1) * (x + 1)`
  have hL1 : Q.Eq (Q.mul (logLower x hx) x) (Q.sub x Q.one) := by
    unfold logLower
    exact Q.eq_trans (Q.sub_mul Q.one (Q.invPos x hx) x)
      (Q.sub_congr (Q.one_mul x) (Q.invPos_mul x hx))
  have hL : Q.Eq (Q.mul (Q.mul (logLower x hx) x) (Q.add x Q.one))
                 (Q.mul (Q.sub x Q.one) (Q.add x Q.one)) :=
    Q.mul_congr hL1 (Q.eq_refl _)
  -- RHS: `(2(x - 1)/(x + 1)) * x * (x + 1) = 2(x - 1) * x`
  have hR : Q.Eq (Q.mul (Q.mul (padeLog x hx) x) (Q.add x Q.one))
                 (Q.mul (Q.mul Q.two (Q.sub x Q.one)) x) := by
    unfold padeLog Q.divPos
    have hcancel : Q.Eq (Q.mul (Q.mul (Q.mul Q.two (Q.sub x Q.one)) (Q.invPos (Q.add x Q.one) hx1)) (Q.add x Q.one))
                        (Q.mul Q.two (Q.sub x Q.one)) :=
      Q.eq_trans (Q.mul_assoc _ _ _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.invPos_mul (Q.add x Q.one) hx1)) (Q.mul_one _))
    exact Q.eq_trans (Q.mul_assoc _ x (Q.add x Q.one))
      (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm x (Q.add x Q.one)))
        (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ (Q.add x Q.one) x))
          (Q.mul_congr hcancel (Q.eq_refl x))))
  -- Gap: `2(x - 1)*x - (x - 1)*(x + 1) = (x - 1) * (2x - (x + 1)) = (x - 1)^2 ≥ 0`!
  have hgap : Q.Eq (Q.sub (Q.mul (Q.mul Q.two (Q.sub x Q.one)) x)
                          (Q.mul (Q.sub x Q.one) (Q.add x Q.one)))
                   (Q.sq (Q.sub x Q.one)) := by
    have h2x : Q.Eq (Q.mul (Q.mul Q.two (Q.sub x Q.one)) x)
                    (Q.mul (Q.sub x Q.one) (Q.mul Q.two x)) :=
      Q.eq_trans (Q.mul_congr (Q.mul_comm Q.two (Q.sub x Q.one)) (Q.eq_refl x))
        (Q.mul_assoc (Q.sub x Q.one) Q.two x)
    have hfac : Q.Eq (Q.sub (Q.mul (Q.sub x Q.one) (Q.mul Q.two x))
                            (Q.mul (Q.sub x Q.one) (Q.add x Q.one)))
                     (Q.mul (Q.sub x Q.one) (Q.sub (Q.mul Q.two x) (Q.add x Q.one))) :=
      Q.eq_symm (Q.mul_sub (Q.sub x Q.one) (Q.mul Q.two x) (Q.add x Q.one))
    have hinner : Q.Eq (Q.sub (Q.mul Q.two x) (Q.add x Q.one)) (Q.sub x Q.one) := by
      unfold Q.sub
      exact Q.eq_trans (Q.add_congr (Q.two_mul_eq_add x) (Q.neg_add x Q.one))
        (Q.eq_trans (Q.add_assoc x x (Q.add (Q.neg x) (Q.neg Q.one)))
          (Q.add_congr (Q.eq_refl x)
            (Q.eq_trans (Q.eq_symm (Q.add_assoc x (Q.neg x) (Q.neg Q.one)))
              (Q.eq_trans (Q.add_congr (Q.add_right_neg x) (Q.eq_refl _)) (Q.zero_add _)))))
    exact Q.eq_trans (Q.sub_congr h2x (Q.eq_refl _))
      (Q.eq_trans hfac (Q.mul_congr (Q.eq_refl _) hinner))
  have hle_raw : Q.Le (Q.mul (Q.sub x Q.one) (Q.add x Q.one))
                      (Q.mul (Q.mul Q.two (Q.sub x Q.one)) x) :=
    Q.le_of_sub_nonneg (Q.le_congr (Q.eq_refl Q.zero) (Q.eq_symm hgap) (Q.sq_nonneg (Q.sub x Q.one)))
  exact Q.le_congr (Q.eq_symm hL) (Q.eq_symm hR) hle_raw

/-- Exact algebraic Padé-to-upper inequality: `2(x - 1)/(x + 1) ≤ x - 1` for all `x > 0`.
    Proof: clearing `x + 1 > 0` yields `0 ≤ (x - 1)^2`. -/
theorem padeLog_le_logUpper (x : Q) (hx : Q.Lt Q.zero x) :
    Q.Le (padeLog x hx) (logUpper x) := by
  have hx1 : Q.Lt Q.zero (Q.add x Q.one) := add_one_pos hx
  apply Q.le_of_mul_le_mul_right hx1
  have hL : Q.Eq (Q.mul (padeLog x hx) (Q.add x Q.one)) (Q.mul Q.two (Q.sub x Q.one)) := by
    unfold padeLog Q.divPos
    exact Q.eq_trans (Q.mul_assoc _ _ _)
      (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.invPos_mul (Q.add x Q.one) hx1)) (Q.mul_one _))
  -- `(x - 1)*(x + 1) - 2*(x - 1) = (x - 1)*((x + 1) - 2) = (x - 1)^2 ≥ 0`!
  have hgap : Q.Eq (Q.sub (Q.mul (Q.sub x Q.one) (Q.add x Q.one)) (Q.mul Q.two (Q.sub x Q.one)))
                   (Q.sq (Q.sub x Q.one)) := by
    have h2 : Q.Eq (Q.mul Q.two (Q.sub x Q.one)) (Q.mul (Q.sub x Q.one) Q.two) := Q.mul_comm _ _
    have hfac : Q.Eq (Q.sub (Q.mul (Q.sub x Q.one) (Q.add x Q.one)) (Q.mul (Q.sub x Q.one) Q.two))
                     (Q.mul (Q.sub x Q.one) (Q.sub (Q.add x Q.one) Q.two)) :=
      Q.eq_symm (Q.mul_sub (Q.sub x Q.one) (Q.add x Q.one) Q.two)
    have hinner : Q.Eq (Q.sub (Q.add x Q.one) Q.two) (Q.sub x Q.one) := by
      unfold Q.sub
      have h2eq : Q.Eq Q.two (Q.add Q.one Q.one) :=
        Q.eq_trans (Q.eq_symm (Q.mul_one Q.two)) (Q.two_mul_eq_add Q.one)
      exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q.neg_congr h2eq) (Q.neg_add Q.one Q.one)))
        (Q.eq_trans (Q.add_assoc x Q.one (Q.add (Q.neg Q.one) (Q.neg Q.one)))
          (Q.add_congr (Q.eq_refl x)
            (Q.eq_trans (Q.eq_symm (Q.add_assoc Q.one (Q.neg Q.one) (Q.neg Q.one)))
              (Q.eq_trans (Q.add_congr (Q.add_right_neg Q.one) (Q.eq_refl _)) (Q.zero_add _)))))
    exact Q.eq_trans (Q.sub_congr (Q.eq_refl _) h2)
      (Q.eq_trans hfac (Q.mul_congr (Q.eq_refl _) hinner))
  have hle_raw : Q.Le (Q.mul Q.two (Q.sub x Q.one)) (Q.mul (logUpper x) (Q.add x Q.one)) :=
    Q.le_of_sub_nonneg (Q.le_congr (Q.eq_refl Q.zero) (Q.eq_symm hgap) (Q.sq_nonneg (Q.sub x Q.one)))
  exact Q.le_congr (Q.eq_symm hL) (Q.eq_refl _) hle_raw

/-- Classic Zero-Log Envelope: `1 - 1/x ≤ x - 1` for all `x > 0`. -/
theorem logEnvelope_ordered (x : Q) (hx : Q.Lt Q.zero x) :
    Q.Le (logLower x hx) (logUpper x) :=
  Q.le_trans (logLower_le_padeLog x hx) (padeLog_le_logUpper x hx)

theorem logLower_monotone {x y : Q} (hx : Q.Lt Q.zero x) (hy : Q.Lt Q.zero y) (h : Q.Le x y) :
    Q.Le (logLower x hx) (logLower y hy) :=
  Q.add_le_add_left Q.one (Q.neg_le_neg (Q.invPos_le_invPos hx hy h))

theorem logUpper_monotone {x y : Q} (h : Q.Le x y) :
    Q.Le (logUpper x) (logUpper y) :=
  Q.add_le_add_right (Q.neg Q.one) h

/-- Exact logarithm reciprocal antisymmetry for Padé `[1/1]`: `padeLog (1/x) = - padeLog x`. -/
theorem padeLog_antisymm (x : Q) (hx : Q.Lt Q.zero x) :
    Q.Eq (padeLog (Q.invPos x hx) (Q.invPos_pos x hx)) (Q.neg (padeLog x hx)) := by
  have hinv_pos := Q.invPos_pos x hx
  have hd1 := add_one_pos hinv_pos
  have hd2 := add_one_pos hx
  have hprod_pos : Q.Lt Q.zero (Q.mul x (Q.mul (Q.add (Q.invPos x hx) Q.one) (Q.add x Q.one))) :=
    Q.mul_pos hx (Q.mul_pos hd1 hd2)
  -- Clear denominators using `le_antisymm` + `le_of_mul_le_mul_right` via direct equality!
  have hnum1 : Q.Eq (Q.mul x (Q.sub (Q.invPos x hx) Q.one)) (Q.neg (Q.sub x Q.one)) := by
    have h1 : Q.Eq (Q.mul x (Q.sub (Q.invPos x hx) Q.one)) (Q.sub Q.one x) :=
      Q.eq_trans (Q.mul_sub x (Q.invPos x hx) Q.one) (Q.sub_congr (Q.mul_invPos x hx) (Q.mul_one x))
    have h2 : Q.Eq (Q.neg (Q.sub x Q.one)) (Q.sub Q.one x) :=
      Q.eq_trans (Q.neg_add x (Q.neg Q.one))
        (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.neg_neg Q.one)) (Q.add_comm (Q.neg x) Q.one))
    exact Q.eq_trans h1 (Q.eq_symm h2)
  have hden1 : Q.Eq (Q.mul x (Q.add (Q.invPos x hx) Q.one)) (Q.add x Q.one) :=
    Q.eq_trans (Q.mul_add x (Q.invPos x hx) Q.one)
      (Q.eq_trans (Q.add_congr (Q.mul_invPos x hx) (Q.mul_one x)) (Q.add_comm Q.one x))
  have hcleared :
      Q.Eq (Q.mul (padeLog (Q.invPos x hx) hinv_pos) (Q.mul x (Q.mul (Q.add (Q.invPos x hx) Q.one) (Q.add x Q.one))))
           (Q.mul (Q.neg (padeLog x hx)) (Q.mul x (Q.mul (Q.add (Q.invPos x hx) Q.one) (Q.add x Q.one)))) := by
    unfold padeLog Q.divPos
    -- LHS simplifies to `2 * (1 - x) * (x + 1)`
    have hL :
        Q.Eq (Q.mul (Q.mul (Q.mul Q.two (Q.sub (Q.invPos x hx) Q.one)) (Q.invPos (Q.add (Q.invPos x hx) Q.one) hd1))
                    (Q.mul x (Q.mul (Q.add (Q.invPos x hx) Q.one) (Q.add x Q.one))))
             (Q.mul (Q.neg (Q.mul Q.two (Q.sub x Q.one))) (Q.add x Q.one)) := by
      have hcancel :
          Q.Eq (Q.mul (Q.invPos (Q.add (Q.invPos x hx) Q.one) hd1)
                      (Q.mul x (Q.mul (Q.add (Q.invPos x hx) Q.one) (Q.add x Q.one))))
               (Q.mul x (Q.add x Q.one)) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc _ x _))
          (Q.eq_trans (Q.mul_congr (Q.mul_comm _ x) (Q.eq_refl _))
            (Q.eq_trans (Q.mul_assoc x _ _)
              (Q.mul_congr (Q.eq_refl x)
                (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
                  (Q.eq_trans (Q.mul_congr (Q.invPos_mul _ hd1) (Q.eq_refl _)) (Q.one_mul _))))))
      exact Q.eq_trans (Q.mul_assoc _ _ _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _) hcancel)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ x (Q.add x Q.one)))
            (Q.mul_congr
              (Q.eq_trans (Q.mul_assoc Q.two _ x)
                (Q.eq_trans (Q.mul_congr (Q.eq_refl Q.two) (Q.eq_trans (Q.mul_comm _ x) hnum1))
                  (Q.mul_neg Q.two _)))
              (Q.eq_refl _))))
    -- RHS simplifies to `-(2 * (x - 1)) * (x + 1)`
    have hR :
        Q.Eq (Q.mul (Q.neg (Q.mul (Q.mul Q.two (Q.sub x Q.one)) (Q.invPos (Q.add x Q.one) hd2)))
                    (Q.mul x (Q.mul (Q.add (Q.invPos x hx) Q.one) (Q.add x Q.one))))
             (Q.mul (Q.neg (Q.mul Q.two (Q.sub x Q.one))) (Q.add x Q.one)) := by
      have hfactor :
          Q.Eq (Q.mul x (Q.mul (Q.add (Q.invPos x hx) Q.one) (Q.add x Q.one)))
               (Q.mul (Q.add x Q.one) (Q.add x Q.one)) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc x _ _)) (Q.mul_congr hden1 (Q.eq_refl _))
      exact Q.eq_trans (Q.mul_congr (Q.eq_symm (Q.neg_mul _ _)) hfactor)
        (Q.eq_trans (Q.mul_assoc _ _ _)
          (Q.mul_congr (Q.eq_refl _)
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
              (Q.eq_trans (Q.mul_congr (Q.invPos_mul _ hd2) (Q.eq_refl _)) (Q.one_mul _)))))
    exact Q.eq_trans hL (Q.eq_symm hR)
  exact Q.le_antisymm
    (Q.le_of_mul_le_mul_right hprod_pos (Q.le_of_eq hcleared))
    (Q.le_of_mul_le_mul_right hprod_pos (Q.le_of_eq (Q.eq_symm hcleared)))

/-! ### Alternating Mercator-Taylor Rational Brackets for `ln(1 + u)` on `0 ≤ u ≤ 1` -/

/-- Structural parity test on `Nat` (avoids `Nat.mod`, zero axioms). -/
def isEvenNat : Nat → Bool
  | 0 => true
  | 1 => false
  | k + 2 => isEvenNat k

/-- Exact rational Mercator term `(-1)^k * u^(k+1) / (k + 1)`. -/
def mercatorTerm (u : Q) (k : Nat) : Q :=
  let mag := Q.divPos (Q.pow u (k + 1)) (Q.ofNat (k + 1)) (Q.ofNat_pos (Nat.zero_lt_succ k))
  match isEvenNat k with
  | true => mag
  | false => Q.neg mag

/-- Partial Mercator sum `M_n(u) = ∑_{k=0}^{n-1} (-1)^k u^{k+1}/(k + 1)`. -/
def mercatorPartial (n : Nat) (u : Q) : Q :=
  sumRange n (mercatorTerm u)

private theorem isEvenNat_double (m : Nat) : isEvenNat (2 * m) = true := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := rfl
    rw [h1]; exact ih

private theorem isEvenNat_double_succ (m : Nat) : isEvenNat (2 * m + 1) = false := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := rfl
    rw [h1]; exact ih

private theorem mercatorMag_antitone {u : Q} (hu0 : Q.Le Q.zero u) (hu1 : Q.Le u Q.one) (k : Nat) :
    Q.Le (Q.divPos (Q.pow u (k + 2)) (Q.ofNat (k + 2)) (Q.ofNat_pos (Nat.zero_lt_succ (k + 1))))
         (Q.divPos (Q.pow u (k + 1)) (Q.ofNat (k + 1)) (Q.ofNat_pos (Nat.zero_lt_succ k))) := by
  have hpow : Q.Le (Q.pow u (k + 2)) (Q.pow u (k + 1)) :=
    Q.le_congr (Q.eq_refl _) (Q.mul_one _) (Q.mul_le_mul_of_nonneg_left hu1 (Q.pow_nonneg hu0 (k + 1)))
  have hden : Q.Le (Q.invPos (Q.ofNat (k + 2)) (Q.ofNat_pos (Nat.zero_lt_succ (k + 1))))
                   (Q.invPos (Q.ofNat (k + 1)) (Q.ofNat_pos (Nat.zero_lt_succ k))) :=
    Q.invPos_le_invPos (Q.ofNat_pos (Nat.zero_lt_succ k)) (Q.ofNat_pos (Nat.zero_lt_succ (k + 1)))
      (Q.ofNat_le_ofNat (Nat.le_succ (k + 1)))
  have hinv_nn : Q.Le Q.zero (Q.invPos (Q.ofNat (k + 2)) (Q.ofNat_pos (Nat.zero_lt_succ (k + 1)))) :=
    Q.le_of_lt (Q.invPos_pos _ _)
  exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hpow hinv_nn)
    (Q.mul_le_mul_of_nonneg_left hden (Q.pow_nonneg hu0 (k + 1)))

/-- Even Mercator partial sums are monotonically increasing lower bounds on `[0, 1]`. -/
theorem mercator_even_monotone {u : Q} (hu0 : Q.Le Q.zero u) (hu1 : Q.Le u Q.one) (m : Nat) :
    Q.Le (mercatorPartial (2 * m) u) (mercatorPartial (2 * m + 2) u) := by
  unfold mercatorPartial
  change Q.Le (sumRange (2 * m) (mercatorTerm u))
              (Q.add (Q.add (sumRange (2 * m) (mercatorTerm u)) (mercatorTerm u (2 * m)))
                     (mercatorTerm u (2 * m + 1)))
  have hpair : Q.Le Q.zero (Q.add (mercatorTerm u (2 * m)) (mercatorTerm u (2 * m + 1))) := by
    unfold mercatorTerm
    rw [isEvenNat_double m, isEvenNat_double_succ m]
    exact Q.sub_nonneg_of_le (mercatorMag_antitone hu0 hu1 (2 * m))
  exact Q.le_congr (Q.add_zero _) (Q.eq_symm (Q.add_assoc _ _ _))
    (Q.add_le_add_left (sumRange (2 * m) (mercatorTerm u)) hpair)

/-- Odd Mercator partial sums are monotonically decreasing upper bounds on `[0, 1]`. -/
theorem mercator_odd_antitone {u : Q} (hu0 : Q.Le Q.zero u) (hu1 : Q.Le u Q.one) (m : Nat) :
    Q.Le (mercatorPartial (2 * m + 3) u) (mercatorPartial (2 * m + 1) u) := by
  unfold mercatorPartial
  change Q.Le (Q.add (Q.add (sumRange (2 * m + 1) (mercatorTerm u)) (mercatorTerm u (2 * m + 1)))
                     (mercatorTerm u (2 * m + 2)))
              (sumRange (2 * m + 1) (mercatorTerm u))
  have hpair : Q.Le (Q.add (mercatorTerm u (2 * m + 1)) (mercatorTerm u (2 * m + 2))) Q.zero := by
    have h2e : isEvenNat (2 * m + 2) = true := isEvenNat_double (m + 1)
    dsimp only [mercatorTerm]
    rw [isEvenNat_double_succ m, h2e]
    let a := Q.divPos (Q.pow u (2 * m + 2)) (Q.ofNat (2 * m + 2)) (Q.ofNat_pos (Nat.zero_lt_succ (2 * m + 1)))
    let b := Q.divPos (Q.pow u (2 * m + 3)) (Q.ofNat (2 * m + 3)) (Q.ofNat_pos (Nat.zero_lt_succ (2 * m + 2)))
    have hanti : Q.Le b a := mercatorMag_antitone hu0 hu1 (2 * m + 1)
    have hneg : Q.Le (Q.neg (Q.sub a b)) Q.zero := Q.neg_le_neg (Q.sub_nonneg_of_le hanti)
    have hrew : Q.Eq (Q.neg (Q.sub a b)) (Q.add (Q.neg a) b) :=
      Q.eq_trans (Q.neg_add a (Q.neg b)) (Q.add_congr (Q.eq_refl (Q.neg a)) (Q.neg_neg b))
    exact Q.le_congr hrew (Q.eq_refl Q.zero) hneg
  exact Q.le_congr (Q.eq_symm (Q.add_assoc _ _ _)) (Q.add_zero _)
    (Q.add_le_add_left (sumRange (2 * m + 1) (mercatorTerm u)) hpair)

/-- Every even Mercator partial sum is bounded above by the next odd partial sum on `[0, 1]`. -/
theorem mercator_bracket_ordered {u : Q} (hu0 : Q.Le Q.zero u) (m : Nat) :
    Q.Le (mercatorPartial (2 * m) u) (mercatorPartial (2 * m + 1) u) := by
  unfold mercatorPartial
  change Q.Le (sumRange (2 * m) (mercatorTerm u))
              (Q.add (sumRange (2 * m) (mercatorTerm u)) (mercatorTerm u (2 * m)))
  have hterm : Q.Le Q.zero (mercatorTerm u (2 * m)) := by
    unfold mercatorTerm
    rw [isEvenNat_double m]
    exact Q.mul_nonneg (Q.pow_nonneg hu0 (2 * m + 1)) (Q.le_of_lt (Q.invPos_pos _ _))
  exact Q.le_congr (Q.add_zero _) (Q.eq_refl _)
    (Q.add_le_add_left (sumRange (2 * m) (mercatorTerm u)) hterm)

end AtomicTranscendental
