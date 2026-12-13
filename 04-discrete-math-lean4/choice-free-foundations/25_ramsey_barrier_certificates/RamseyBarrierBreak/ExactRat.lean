/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

Choice-free exact rational arithmetic (`Q`) and the general minimax
barrier-break convexity transfer theorem used in Paper 39, Theorem 3.4.

Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `axiom`,
zero `native_decide`. Uses Lean 4 core `Init` only.
-/

namespace RamseyBarrierBreak

/-- Exact rational numbers represented as `(num, den)` with `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace Q

/-- Construct a rational `n / d` when `0 < d`. -/
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q :=
  ⟨n, d, hd⟩

/-- Embed an integer as a rational. -/
def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩

/-- Embed a natural number as a rational. -/
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩

/-- Semantic equality of rationals via exact integer cross-multiplication. -/
def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Semantic non-strict order of rationals via exact integer cross-multiplication. -/
def le (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Semantic strict order of rationals via exact integer cross-multiplication. -/
def lt (a b : Q) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : Q) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance (a b : Q) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : Q) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

/-- Exact rational addition. -/
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational negation. -/
def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

/-- Exact rational subtraction. -/
def sub (a b : Q) : Q :=
  add a (neg b)

/-- Exact rational multiplication. -/
def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational division by a strictly positive rational. -/
def divPos (a b : Q) (hb : 0 < b.num) : Q :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat, by
    have hnat : 0 < b.num.toNat := by omega
    exact Nat.mul_pos a.den_pos hnat⟩

/-- Zero and one constants. -/
def zero : Q := ofNat 0
def one : Q := ofNat 1

theorem den_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have h := a.den_pos
  omega

theorem eqv_refl (a : Q) : eqv a a := rfl

theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Q} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := by
    have := b.den_pos
    omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_of_eqv {a b : Q} (h : eqv a b) : le a b := by
  unfold le eqv at *
  omega

theorem le_of_lt {a b : Q} (h : lt a b) : le a b := by
  unfold le lt at *
  omega

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have ha : (0 : Int) < (a.den : Int) := den_int_pos a
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have hc : (0 : Int) < (c.den : Int) := den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    have eq1 : (a.num * (c.den : Int)) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have eq3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
    omega
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_of_lt_of_le {a b c : Q} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold lt le at *
  have ha : (0 : Int) < (a.den : Int) := den_int_pos a
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have hc : (0 : Int) < (c.den : Int) := den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hc
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have eq1 : (a.num * (c.den : Int)) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have eq3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem lt_of_le_of_lt {a b c : Q} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold lt le at *
  have ha : (0 : Int) < (a.den : Int) := den_int_pos a
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have hc : (0 : Int) < (c.den : Int) := den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have eq1 : (a.num * (c.den : Int)) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have eq3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem add_num_pos_of_pos {a b : Q} (ha : 0 < a.num) (hb : 0 < b.num) :
    0 < (add a b).num := by
  dsimp only [add]
  have hda : (0 : Int) < (a.den : Int) := den_int_pos a
  have hdb : (0 : Int) < (b.den : Int) := den_int_pos b
  have h1 : 0 < a.num * (b.den : Int) := Int.mul_pos ha hdb
  have h2 : 0 < b.num * (a.den : Int) := Int.mul_pos hb hda
  omega

/--
Exact closed-form minimax rational value:
  `minimaxVal lam d21 cA = (cA * (lam + d21)) / (cA + d21)`
for strictly positive `cA` and `d21`.
-/
def minimaxVal (lam d21 cA : Q) (hcA : 0 < cA.num) (hd21 : 0 < d21.num) : Q :=
  divPos (mul cA (add lam d21)) (add cA d21) (add_num_pos_of_pos hcA hd21)

/--
Optimal threshold `alpha* = (lam + d21) / (cA + d21)` where the two linear branches
`cA * alpha` and `lam + d21 * (1 - alpha)` meet.
-/
def minimaxAlphaStar (lam d21 cA : Q) (hcA : 0 < cA.num) (hd21 : 0 < d21.num) : Q :=
  divPos (add lam d21) (add cA d21) (add_num_pos_of_pos hcA hd21)

/--
General Minimax Convexity Transfer Theorem (Paper 39, Theorem 3.4 core engine):
For any `cA > 0`, `d21 > 0`, `lam`, `alpha`, and `phi` in `Q`, if
  `cA * alpha ≤ phi`  and  `lam + d21 * (1 - alpha) ≤ phi`,
then unconditionally
  `(cA * (lam + d21)) / (cA + d21) ≤ phi`.
-/
theorem minimax_transfer_le
    (lam d21 cA alpha phi : Q)
    (hcA : 0 < cA.num) (hd21 : 0 < d21.num)
    (h1 : le (mul cA alpha) phi)
    (h2 : le (add lam (mul d21 (sub one alpha))) phi) :
    le (minimaxVal lam d21 cA hcA hd21) phi := by
  dsimp only [le, minimaxVal, divPos, mul, add, sub, neg, one, ofNat] at *
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one] at *
  have hsum_pos : 0 < cA.num * (d21.den : Int) + d21.num * (cA.den : Int) :=
    add_num_pos_of_pos hcA hd21
  have htoNat : ((cA.num * (d21.den : Int) + d21.num * (cA.den : Int)).toNat : Int) =
      cA.num * (d21.den : Int) + d21.num * (cA.den : Int) := by omega
  rw [htoNat]
  have hda : (0 : Int) < (alpha.den : Int) := den_int_pos alpha
  have hdcA : (0 : Int) < (cA.den : Int) := den_int_pos cA
  have hdd21 : (0 : Int) < (d21.den : Int) := den_int_pos d21
  have hdlam : (0 : Int) < (lam.den : Int) := den_int_pos lam
  -- Scale h1 by `d21.num * lam.den > 0`
  have hf1_pos : 0 < d21.num * (lam.den : Int) := Int.mul_pos hd21 hdlam
  have h1' :
      cA.num * alpha.num * (phi.den : Int) * (d21.num * (lam.den : Int)) ≤
      phi.num * ((cA.den : Int) * (alpha.den : Int)) * (d21.num * (lam.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hf1_pos)
  -- Scale h2 by `cA.num > 0`
  have h2' :
      (lam.num * ((d21.den : Int) * (alpha.den : Int)) +
        d21.num * ((alpha.den : Int) + -alpha.num) * (lam.den : Int)) *
        (phi.den : Int) * cA.num ≤
      phi.num * ((lam.den : Int) * ((d21.den : Int) * (alpha.den : Int))) * cA.num :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hcA)
  have hsum :
      cA.num * (lam.num * (d21.den : Int) + d21.num * (lam.den : Int)) *
        (phi.den : Int) * (alpha.den : Int) ≤
      phi.num * ((lam.den : Int) *
        (cA.num * (d21.den : Int) + d21.num * (cA.den : Int))) * (alpha.den : Int) := by
    have hadd := Int.add_le_add h1' h2'
    have hlhs :
        cA.num * alpha.num * (phi.den : Int) * (d21.num * (lam.den : Int)) +
        (lam.num * ((d21.den : Int) * (alpha.den : Int)) +
          d21.num * ((alpha.den : Int) + -alpha.num) * (lam.den : Int)) *
          (phi.den : Int) * cA.num =
        cA.num * (lam.num * (d21.den : Int) + d21.num * (lam.den : Int)) *
          (phi.den : Int) * (alpha.den : Int) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul]
      have eq0 : cA.num * alpha.num * (phi.den : Int) * (d21.num * (lam.den : Int)) =
          d21.num * alpha.num * (lam.den : Int) * (phi.den : Int) * cA.num := by ac_rfl
      have t1 :
          lam.num * ((d21.den : Int) * (alpha.den : Int)) * (phi.den : Int) * cA.num =
          cA.num * (lam.num * (d21.den : Int)) * (phi.den : Int) * (alpha.den : Int) := by ac_rfl
      have t2 :
          d21.num * (alpha.den : Int) * (lam.den : Int) * (phi.den : Int) * cA.num =
          cA.num * (d21.num * (lam.den : Int)) * (phi.den : Int) * (alpha.den : Int) := by ac_rfl
      omega
    have hrhs :
        phi.num * ((cA.den : Int) * (alpha.den : Int)) * (d21.num * (lam.den : Int)) +
        phi.num * ((lam.den : Int) * ((d21.den : Int) * (alpha.den : Int))) * cA.num =
        phi.num * ((lam.den : Int) *
          (cA.num * (d21.den : Int) + d21.num * (cA.den : Int))) * (alpha.den : Int) := by
      simp only [Int.mul_add, Int.add_mul]
      have r1 :
          phi.num * ((cA.den : Int) * (alpha.den : Int)) * (d21.num * (lam.den : Int)) =
          phi.num * ((lam.den : Int) * (d21.num * (cA.den : Int))) * (alpha.den : Int) := by ac_rfl
      have r2 :
          phi.num * ((lam.den : Int) * ((d21.den : Int) * (alpha.den : Int))) * cA.num =
          phi.num * ((lam.den : Int) * (cA.num * (d21.den : Int))) * (alpha.den : Int) := by ac_rfl
      omega
    rw [hlhs, hrhs] at hadd
    exact hadd
  have hcd_pos : (0 : Int) < (cA.den : Int) * (d21.den : Int) := Int.mul_pos hdcA hdd21
  have hmul := Int.mul_le_mul_of_nonneg_right hsum (Int.le_of_lt hcd_pos)
  have hcomb :
      cA.num * (lam.num * (d21.den : Int) + d21.num * (lam.den : Int)) *
        ((cA.den : Int) * (d21.den : Int)) * (phi.den : Int) * (alpha.den : Int) ≤
      phi.num *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) *
          (cA.num * (d21.den : Int) + d21.num * (cA.den : Int))) * (alpha.den : Int) := by
    have el :
        cA.num * (lam.num * (d21.den : Int) + d21.num * (lam.den : Int)) *
          (phi.den : Int) * (alpha.den : Int) * ((cA.den : Int) * (d21.den : Int)) =
        cA.num * (lam.num * (d21.den : Int) + d21.num * (lam.den : Int)) *
          ((cA.den : Int) * (d21.den : Int)) * (phi.den : Int) * (alpha.den : Int) := by ac_rfl
    have er :
        phi.num * ((lam.den : Int) *
          (cA.num * (d21.den : Int) + d21.num * (cA.den : Int))) * (alpha.den : Int) *
          ((cA.den : Int) * (d21.den : Int)) =
        phi.num *
          ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) *
            (cA.num * (d21.den : Int) + d21.num * (cA.den : Int))) * (alpha.den : Int) := by ac_rfl
    rw [el, er] at hmul
    exact hmul
  exact Int.le_of_mul_le_mul_right hcomb hda

/--
At `alpha* = (lam + d21) / (cA + d21)`, the first branch `cA * alpha*` equals `minimaxVal`.
-/
theorem minimax_branch1_eq_at_alphaStar
    (lam d21 cA : Q) (hcA : 0 < cA.num) (hd21 : 0 < d21.num) :
    eqv (mul cA (minimaxAlphaStar lam d21 cA hcA hd21))
        (minimaxVal lam d21 cA hcA hd21) := by
  dsimp only [eqv, mul, minimaxAlphaStar, minimaxVal, divPos, add]
  simp only [Int.natCast_mul]
  ac_rfl

/--
At `alpha* = (lam + d21) / (cA + d21)`, the second branch `lam + d21 * (1 - alpha*)`
also equals `minimaxVal`.
-/
theorem minimax_branch2_eq_at_alphaStar
    (lam d21 cA : Q) (hcA : 0 < cA.num) (hd21 : 0 < d21.num) :
    eqv (add lam (mul d21 (sub one (minimaxAlphaStar lam d21 cA hcA hd21))))
        (minimaxVal lam d21 cA hcA hd21) := by
  dsimp only [eqv, add, mul, sub, neg, one, ofNat, minimaxAlphaStar, minimaxVal, divPos]
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one]
  have hsum_pos : 0 < cA.num * (d21.den : Int) + d21.num * (cA.den : Int) :=
    add_num_pos_of_pos hcA hd21
  have htoNat : ((cA.num * (d21.den : Int) + d21.num * (cA.den : Int)).toNat : Int) =
      cA.num * (d21.den : Int) + d21.num * (cA.den : Int) := by omega
  rw [htoNat]
  simp only [Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul]
  have m1 :
      lam.num * ((d21.den : Int) * ((lam.den : Int) * (d21.den : Int) * (cA.num * (d21.den : Int)))) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (cA.num * (d21.den : Int))) =
      cA.num * (lam.num * (d21.den : Int)) * ((cA.den : Int) * (d21.den : Int)) *
        ((lam.den : Int) * ((d21.den : Int) * ((lam.den : Int) * (d21.den : Int) * (cA.num * (d21.den : Int))))) := by ac_rfl
  have m2 :
      lam.num * ((d21.den : Int) * ((lam.den : Int) * (d21.den : Int) * (cA.num * (d21.den : Int)))) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (d21.num * (cA.den : Int))) =
      cA.num * (lam.num * (d21.den : Int)) * ((cA.den : Int) * (d21.den : Int)) *
        ((lam.den : Int) * ((d21.den : Int) * ((lam.den : Int) * (d21.den : Int) * (d21.num * (cA.den : Int))))) := by ac_rfl
  have m3 :
      d21.num * ((lam.den : Int) * (d21.den : Int) * (cA.num * (d21.den : Int))) * (lam.den : Int) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (cA.num * (d21.den : Int))) =
      cA.num * (d21.num * (lam.den : Int)) * ((cA.den : Int) * (d21.den : Int)) *
        ((lam.den : Int) * ((d21.den : Int) * ((lam.den : Int) * (d21.den : Int) * (cA.num * (d21.den : Int))))) := by ac_rfl
  have m4 :
      d21.num * ((lam.den : Int) * (d21.den : Int) * (cA.num * (d21.den : Int))) * (lam.den : Int) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (d21.num * (cA.den : Int))) =
      cA.num * (d21.num * (lam.den : Int)) * ((cA.den : Int) * (d21.den : Int)) *
        ((lam.den : Int) * ((d21.den : Int) * ((lam.den : Int) * (d21.den : Int) * (d21.num * (cA.den : Int))))) := by ac_rfl
  have c1 :
      lam.num * ((d21.den : Int) * ((lam.den : Int) * (d21.den : Int) * (d21.num * (cA.den : Int)))) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (cA.num * (d21.den : Int))) =
      d21.num * (lam.num * (d21.den : Int) * ((cA.den : Int) * (d21.den : Int))) * (lam.den : Int) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (cA.num * (d21.den : Int))) := by ac_rfl
  have c2 :
      lam.num * ((d21.den : Int) * ((lam.den : Int) * (d21.den : Int) * (d21.num * (cA.den : Int)))) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (d21.num * (cA.den : Int))) =
      d21.num * (lam.num * (d21.den : Int) * ((cA.den : Int) * (d21.den : Int))) * (lam.den : Int) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (d21.num * (cA.den : Int))) := by ac_rfl
  have c3 :
      d21.num * ((lam.den : Int) * (d21.den : Int) * (d21.num * (cA.den : Int))) * (lam.den : Int) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (cA.num * (d21.den : Int))) =
      d21.num * (d21.num * (lam.den : Int) * ((cA.den : Int) * (d21.den : Int))) * (lam.den : Int) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (cA.num * (d21.den : Int))) := by ac_rfl
  have c4 :
      d21.num * ((lam.den : Int) * (d21.den : Int) * (d21.num * (cA.den : Int))) * (lam.den : Int) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (d21.num * (cA.den : Int))) =
      d21.num * (d21.num * (lam.den : Int) * ((cA.den : Int) * (d21.den : Int))) * (lam.den : Int) *
        ((cA.den : Int) * ((lam.den : Int) * (d21.den : Int)) * (d21.num * (cA.den : Int))) := by ac_rfl
  omega

/--
Dual-Slack Barrier-Lift Theorem:
Combines the dual slack inequality `lam + delta * q_out ≤ phi`,
the Case (B) non-F0 density lower bound `(1/21) * (1 - alpha) ≤ q_out`,
and the Case (A) density lower bound `cA * alpha ≤ phi`
into the unconditional bound `minimaxVal lam (delta * (1/21)) cA ≤ phi`.
-/
theorem dual_slack_barrier_lift
    (lam delta cA alpha q_out phi : Q)
    (hdelta : 0 < delta.num) (hcA : 0 < cA.num)
    (h_caseA : le (mul cA alpha) phi)
    (h_caseB : le (mul (mkQ 1 21) (sub one alpha)) q_out)
    (h_slack : le (add lam (mul delta q_out)) phi) :
    le (minimaxVal lam (mul delta (mkQ 1 21)) cA hcA (by
        dsimp only [mul, mkQ]
        omega)) phi := by
  have hd21 : 0 < (mul delta (mkQ 1 21)).num := by
    dsimp only [mul, mkQ]
    omega
  have h2 : le (add lam (mul (mul delta (mkQ 1 21)) (sub one alpha))) phi := by
    apply le_trans _ h_slack
    dsimp only [le, add, mul, mkQ, sub, neg, one, ofNat] at *
    simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one] at *
    have hdl : (0 : Int) < (lam.den : Int) := den_int_pos lam
    have hdd : (0 : Int) < (delta.den : Int) := den_int_pos delta
    have hmul := Int.mul_le_mul_of_nonneg_right h_caseB
      (Int.le_of_lt (Int.mul_pos hdelta (Int.mul_pos (Int.mul_pos hdl hdl) hdd)))
    have e1 :
        lam.num * ((delta.den : Int) * 21 * (alpha.den : Int)) *
          ((lam.den : Int) * ((delta.den : Int) * (q_out.den : Int))) =
        lam.num * ((delta.den : Int) * (q_out.den : Int)) *
          ((lam.den : Int) * ((delta.den : Int) * 21 * (alpha.den : Int))) := by ac_rfl
    have e2 :
        delta.num * ((alpha.den : Int) + -alpha.num) * (lam.den : Int) *
          ((lam.den : Int) * ((delta.den : Int) * (q_out.den : Int))) =
        ((alpha.den : Int) + -alpha.num) * (q_out.den : Int) *
          (delta.num * ((lam.den : Int) * (lam.den : Int) * (delta.den : Int))) := by ac_rfl
    have e3 :
        delta.num * q_out.num * (lam.den : Int) *
          ((lam.den : Int) * ((delta.den : Int) * ((21 : Nat) : Int) * (alpha.den : Int))) =
        q_out.num * (((21 : Nat) : Int) * (alpha.den : Int)) *
          (delta.num * ((lam.den : Int) * (lam.den : Int) * (delta.den : Int))) := by ac_rfl
    have e1' :
        lam.num * ((delta.den : Int) * ((21 : Nat) : Int) * (alpha.den : Int)) *
          ((lam.den : Int) * ((delta.den : Int) * (q_out.den : Int))) =
        lam.num * ((delta.den : Int) * (q_out.den : Int)) *
          ((lam.den : Int) * ((delta.den : Int) * ((21 : Nat) : Int) * (alpha.den : Int))) := by ac_rfl
    simp only [Int.add_mul]
    rw [e1', e2, e3]
    omega
  exact minimax_transfer_le lam (mul delta (mkQ 1 21)) cA alpha phi hcA hd21 h_caseA h2

end Q
end RamseyBarrierBreak
