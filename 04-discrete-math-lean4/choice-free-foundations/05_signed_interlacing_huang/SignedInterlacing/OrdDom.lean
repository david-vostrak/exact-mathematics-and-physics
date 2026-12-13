-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  SignedInterlacing/OrdDom.lean

  Constructive totally ordered commutative integral domains (`OrdDom`)
  and exact quadratic integer rings `Z[sqrt(D)]` (`QuadInt D`) with:
    - ZERO Mathlib
    - ZERO Classical.choice
    - ZERO real numbers / floating-point arithmetic
    - ZERO `sorry` / `native_decide`

  Includes Dedekind-Estermann infinite descent proving `QuadInt D` is a
  constructively ordered integral domain for every non-square `D : Nat`.
-/

namespace SignedInterlacing

/-- Totally ordered commutative integral domain with decidable equality and order. -/
class OrdDom (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  decEq : DecidableEq R
  decLe : ∀ a b : R, Decidable (le a b)
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_eq_zero : ∀ a b : R, mul a b = zero → a = zero ∨ b = zero
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)

instance instDecidableEqOfOrdDom {R : Type} [h : OrdDom R] : DecidableEq R := h.decEq
instance instDecidableLeOfOrdDom {R : Type} [h : OrdDom R] (a b : R) : Decidable (OrdDom.le a b) := h.decLe a b

namespace OrdDom

section Basic
variable {R : Type} [OrdDom R]

def sub (a b : R) : R := add a (neg b)
def lt (a b : R) : Prop := le a b ∧ a ≠ b
def abs (a : R) : R := if le zero a then a else neg a

instance (a b : R) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (le a b ∧ a ≠ b))

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add c a = add c b) : a = b := by
  have h1 : add (neg c) (add c a) = add (neg c) (add c b) := congrArg (add (neg c)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_zero : neg (zero : R) = zero := by
  apply add_right_cancel (c := zero)
  rw [add_left_neg, zero_add]

theorem neg_neg (a : R) : neg (neg a) = a := by
  apply add_right_cancel (c := neg a)
  rw [add_left_neg, add_right_neg]

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply add_right_cancel (c := add a b)
  rw [add_left_neg]
  symm
  calc
    add (add (neg a) (neg b)) (add a b)
      = add (add (neg a) a) (add (neg b) b) := by
        rw [add_assoc, ← add_assoc (neg b) a b, add_comm (neg b) a, add_assoc a (neg b) b, ← add_assoc]
    _ = add zero zero := by rw [add_left_neg, add_left_neg]
    _ = zero := zero_add zero

theorem mul_zero (a : R) : mul a zero = zero := by
  apply add_left_cancel (c := mul a zero)
  rw [← left_distrib, zero_add, add_zero]

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  apply add_right_cancel (c := mul a b)
  rw [← left_distrib, add_left_neg, mul_zero, add_left_neg]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : R) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : sub a a = zero := add_right_neg a

theorem sub_zero (a : R) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : R) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem mul_sub (a b c : R) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub; rw [left_distrib, mul_neg]

theorem sub_mul (a b c : R) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

theorem sub_eq_zero {a b : R} (h : sub a b = zero) : a = b := by
  apply add_right_cancel (c := neg b)
  rw [add_right_neg]
  exact h

theorem add_le_add_right {a b : R} (h : le a b) (c : R) : le (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) :=
  le_trans _ _ _ (add_le_add_right h1 c) (add_le_add_left c d b h2)

theorem le_iff_sub_nonneg (a b : R) : le a b ↔ le zero (sub b a) := by
  constructor
  · intro h
    have h1 := add_le_add_right h (neg a)
    rw [add_right_neg] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h a
    rw [zero_add] at h1
    unfold sub at h1
    rw [add_assoc, add_left_neg, add_zero] at h1
    exact h1

theorem neg_le_neg {a b : R} (h : le a b) : le (neg b) (neg a) := by
  have h1 := (le_iff_sub_nonneg a b).mp h
  apply (le_iff_sub_nonneg (neg b) (neg a)).mpr
  unfold sub at h1 ⊢
  rw [neg_neg, add_comm]
  exact h1

theorem nonneg_neg_iff {a : R} : le zero (neg a) ↔ le a zero := by
  constructor
  · intro h
    have h1 := neg_le_neg h
    rw [neg_neg, neg_zero] at h1
    exact h1
  · intro h
    have h1 := neg_le_neg h
    rw [neg_zero] at h1
    exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : le a b) (hc : le zero c) :
    le (mul c a) (mul c b) := by
  apply (le_iff_sub_nonneg _ _).mpr
  rw [← mul_sub]
  exact mul_nonneg c (sub b a) hc ((le_iff_sub_nonneg a b).mp h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem sq_nonneg (a : R) : le zero (mul a a) := by
  rcases le_total zero a with h | h
  · exact mul_nonneg a a h h
  · have hn : le zero (neg a) := nonneg_neg_iff.mpr h
    rw [← neg_mul_neg]
    exact mul_nonneg (neg a) (neg a) hn hn

theorem sq_pos_of_ne_zero {a : R} (ha : a ≠ zero) : lt zero (mul a a) := by
  refine ⟨sq_nonneg a, ?_⟩
  intro h
  rcases mul_eq_zero a a h.symm with h0 | h0 <;> exact ha h0

theorem zero_le_one : le (zero : R) one := by
  have h := sq_nonneg (one : R)
  rw [one_mul] at h
  exact h

theorem zero_lt_one : lt (zero : R) one :=
  ⟨zero_le_one, zero_ne_one⟩

theorem mul_pos {a b : R} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  refine ⟨mul_nonneg a b ha.1 hb.1, ?_⟩
  intro h
  rcases mul_eq_zero a b h.symm with h0 | h0
  · exact ha.2 h0.symm
  · exact hb.2 h0.symm

theorem le_of_mul_le_mul_right {a b c : R} (h : le (mul a c) (mul b c)) (hc : lt zero c) :
    le a b := by
  rcases le_total a b with hab | hba
  · exact hab
  · have hmul : le (mul b c) (mul a c) := mul_le_mul_of_nonneg_right hba hc.1
    have heq : mul a c = mul b c := le_antisymm _ _ h hmul
    have hsub : mul (sub a b) c = zero := by
      rw [sub_mul, heq, sub_self]
    rcases mul_eq_zero (sub a b) c hsub with hs | hc0
    · have habEq : a = b := sub_eq_zero hs
      rw [habEq]
      exact le_refl b
    · exact absurd hc0.symm hc.2

theorem abs_nonneg (a : R) : le zero (abs a) := by
  unfold abs
  split
  · assumption
  · rename_i h
    rcases le_total zero a with h1 | h2
    · exact absurd h1 h
    · exact nonneg_neg_iff.mpr h2

theorem abs_of_nonneg {a : R} (h : le zero a) : abs a = a := by
  unfold abs; simp [h]

theorem abs_of_nonpos {a : R} (h : le a zero) : abs a = neg a := by
  unfold abs
  split
  · rename_i h0
    have ha : a = zero := le_antisymm a zero h h0
    rw [ha, neg_zero]
  · rfl

theorem abs_zero : abs (zero : R) = zero := abs_of_nonneg (le_refl zero)

theorem abs_one : abs (one : R) = one := abs_of_nonneg zero_le_one

theorem abs_neg (a : R) : abs (neg a) = abs a := by
  rcases le_total zero a with h | h
  · rw [abs_of_nonneg h, abs_of_nonpos (by
      have h1 := neg_le_neg h; rw [neg_zero] at h1; exact h1), neg_neg]
  · rw [abs_of_nonpos h, abs_of_nonneg (nonneg_neg_iff.mpr h)]

theorem le_abs_self (a : R) : le a (abs a) := by
  rcases le_total zero a with h | h
  · rw [abs_of_nonneg h]; exact le_refl a
  · rw [abs_of_nonpos h]
    exact le_trans a zero (neg a) h (nonneg_neg_iff.mpr h)

theorem neg_le_abs_self (a : R) : le (neg a) (abs a) := by
  have h := le_abs_self (neg a)
  rw [abs_neg] at h
  exact h

theorem abs_le_iff {a b : R} : le (abs a) b ↔ le a b ∧ le (neg a) b := by
  constructor
  · intro h
    exact ⟨le_trans _ _ _ (le_abs_self a) h, le_trans _ _ _ (neg_le_abs_self a) h⟩
  · rintro ⟨h1, h2⟩
    unfold abs
    split
    · exact h1
    · exact h2

theorem abs_add_le (a b : R) : le (abs (add a b)) (add (abs a) (abs b)) := by
  apply abs_le_iff.mpr
  constructor
  · exact add_le_add (le_abs_self a) (le_abs_self b)
  · rw [neg_add]
    exact add_le_add (neg_le_abs_self a) (neg_le_abs_self b)

theorem abs_mul (a b : R) : abs (mul a b) = mul (abs a) (abs b) := by
  rcases le_total zero a with ha | ha <;> rcases le_total zero b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg a b ha hb)]
  · have hnb : le zero (neg b) := nonneg_neg_iff.mpr hb
    have hprod : le (mul a b) zero := by
      apply nonneg_neg_iff.mp
      rw [← mul_neg]
      exact mul_nonneg a (neg b) ha hnb
    rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos hprod, mul_neg]
  · have hna : le zero (neg a) := nonneg_neg_iff.mpr ha
    have hprod : le (mul a b) zero := by
      apply nonneg_neg_iff.mp
      rw [← neg_mul]
      exact mul_nonneg (neg a) b hna hb
    rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos hprod, neg_mul]
  · have hna : le zero (neg a) := nonneg_neg_iff.mpr ha
    have hnb : le zero (neg b) := nonneg_neg_iff.mpr hb
    have hprod : le zero (mul a b) := by
      rw [← neg_mul_neg]
      exact mul_nonneg (neg a) (neg b) hna hnb
    rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonneg hprod, neg_mul_neg]

theorem abs_eq_zero_iff {a : R} : abs a = zero ↔ a = zero := by
  constructor
  · intro h
    unfold abs at h
    split at h
    · exact h
    · have h1 := congrArg neg h
      rw [neg_neg, neg_zero] at h1
      exact h1
  · intro h; rw [h]; exact abs_zero

theorem abs_pos_of_ne_zero {a : R} (ha : a ≠ zero) : lt zero (abs a) :=
  ⟨abs_nonneg a, fun h => ha (abs_eq_zero_iff.mp h.symm)⟩

/-- AM-GM in any ordered ring: `2 * a * b <= a^2 + b^2`. -/
theorem two_mul_le_sq_add_sq (a b : R) :
    le (add (mul a b) (mul a b)) (add (mul a a) (mul b b)) := by
  have hsq : le zero (mul (sub a b) (sub a b)) := sq_nonneg (sub a b)
  apply (le_iff_sub_nonneg _ _).mpr
  have hid : mul (sub a b) (sub a b) =
      sub (add (mul a a) (mul b b)) (add (mul a b) (mul a b)) := by
    rw [sub_mul, mul_sub, mul_sub, mul_comm b a]
    unfold sub
    rw [neg_add, neg_add, neg_neg]
    calc
      add (add (mul a a) (neg (mul a b))) (add (neg (mul a b)) (mul b b))
        = add (mul a a) (add (neg (mul a b)) (add (neg (mul a b)) (mul b b))) := by
          rw [add_assoc]
      _ = add (mul a a) (add (mul b b) (add (neg (mul a b)) (neg (mul a b)))) := by
          rw [← add_assoc (neg (mul a b)) (neg (mul a b)) (mul b b),
              add_comm (add (neg (mul a b)) (neg (mul a b))) (mul b b)]
      _ = add (add (mul a a) (mul b b)) (add (neg (mul a b)) (neg (mul a b))) := by
          rw [← add_assoc]
  rw [← hid]
  exact hsq

/-- Embedding `Nat` into `R`. -/
def ofNat : Nat → R
  | 0 => zero
  | n + 1 => add (ofNat n) one

/-- Embedding `Int` into `R`. -/
def ofInt : Int → R
  | Int.ofNat n => ofNat n
  | Int.negSucc n => neg (ofNat (n + 1))

theorem ofNat_zero : ofNat (R := R) 0 = zero := rfl
theorem ofNat_one : ofNat (R := R) 1 = one := zero_add one

theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = add (ofNat m) (ofNat n) := by
  induction n with
  | zero => rw [Nat.add_zero, ofNat_zero, add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [ofNat, ih, add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat (R := R) (m * n) = mul (ofNat m) (ofNat n) := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNat_zero, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    simp only [ofNat, left_distrib, mul_one]

theorem ofNat_nonneg (n : Nat) : le (zero : R) (ofNat n) := by
  induction n with
  | zero => exact le_refl zero
  | succ n ih =>
    simp only [ofNat]
    have h := add_le_add ih zero_le_one
    rw [zero_add] at h
    exact h

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : le (ofNat (R := R) m) (ofNat n) := by
  have hk : ∃ k, n = m + k := ⟨n - m, (Nat.add_sub_of_le h).symm⟩
  rcases hk with ⟨k, rfl⟩
  rw [ofNat_add]
  have h1 := add_le_add_left zero (ofNat (R := R) k) (ofNat m) (ofNat_nonneg k)
  rw [add_zero] at h1
  exact h1

theorem ofNat_pos {n : Nat} (hn : 0 < n) : lt (zero : R) (ofNat n) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    refine ⟨ofNat_nonneg (k + 1), ?_⟩
    intro h0
    have hle : le (one : R) (ofNat (k + 1)) := by
      have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have h2 := ofNat_le_ofNat (R := R) h1
      rw [ofNat_one] at h2
      exact h2
    rw [← h0] at hle
    exact zero_ne_one (le_antisymm zero one zero_le_one hle)

theorem le_of_ofNat_le_ofNat {m n : Nat} (h : le (ofNat (R := R) m) (ofNat n)) : m ≤ n := by
  by_cases hmn : m ≤ n
  · exact hmn
  · have hgt : n < m := Nat.lt_of_not_le hmn
    have hk : ∃ k, 0 < k ∧ m = n + k :=
      ⟨m - n, Nat.sub_pos_of_lt hgt, (Nat.add_sub_of_le (Nat.le_of_lt hgt)).symm⟩
    rcases hk with ⟨k, hkpos, rfl⟩
    rw [ofNat_add] at h
    have h1 := add_le_add_left (add (ofNat n) (ofNat k)) (ofNat n) (neg (ofNat n)) h
    rw [← add_assoc, add_left_neg, zero_add] at h1
    have hkposR := ofNat_pos (R := R) hkpos
    exact absurd (le_antisymm zero (ofNat k) hkposR.1 h1) hkposR.2

theorem ofInt_ofNat (n : Nat) : ofInt (R := R) (n : Int) = ofNat n := rfl

theorem ofInt_zero : ofInt (R := R) 0 = zero := rfl
theorem ofInt_one : ofInt (R := R) 1 = one := zero_add one

theorem ofInt_neg (z : Int) : ofInt (R := R) (-z) = neg (ofInt z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change ofInt (R := R) 0 = neg (ofInt 0)
      rw [ofInt_zero, neg_zero]
    | succ k =>
      change neg (ofNat (k + 1)) = neg (ofNat (k + 1))
      rfl
  | negSucc n =>
    change ofNat (n + 1) = neg (neg (ofNat (n + 1)))
    rw [neg_neg]

theorem ofInt_add (a b : Int) : ofInt (R := R) (a + b) = add (ofInt a) (ofInt b) := by
  have sub_nat : ∀ m n : Nat, ofInt (R := R) ((m : Int) - (n : Int)) = sub (ofNat m) (ofNat n) := by
    intro m n
    by_cases h : n ≤ m
    · have hmn : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [hmn, ofInt_ofNat]
      apply add_right_cancel (c := ofNat n)
      unfold sub
      rw [add_assoc, add_left_neg, add_zero, ← ofNat_add, Nat.sub_add_cancel h]
    · have hlt : m < n := Nat.lt_of_not_le h
      have hmn : (m : Int) - (n : Int) = -(((n - m : Nat) : Int)) := by omega
      rw [hmn, ofInt_neg, ofInt_ofNat]
      apply add_right_cancel (c := ofNat n)
      unfold sub
      rw [add_assoc, add_left_neg, add_zero]
      have hn : n = (n - m) + m := by omega
      have hstep : add (neg (ofNat (R := R) (n - m))) (ofNat n) = ofNat m := by
        calc
          add (neg (ofNat (R := R) (n - m))) (ofNat n)
            = add (neg (ofNat (R := R) (n - m))) (ofNat ((n - m) + m)) := by rw [← hn]
          _ = add (neg (ofNat (R := R) (n - m))) (add (ofNat (n - m)) (ofNat m)) := by rw [ofNat_add]
          _ = add (add (neg (ofNat (R := R) (n - m))) (ofNat (n - m))) (ofNat m) := by rw [← add_assoc]
          _ = ofNat m := by rw [add_left_neg, zero_add]
      exact hstep
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact ofNat_add m n
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + (-((n + 1 : Nat) : Int)) = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [heq, sub_nat m (n + 1)]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change (-((m + 1 : Nat) : Int)) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [heq, sub_nat n (m + 1)]
      unfold sub
      rw [add_comm]
      rfl
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = -(((m + 1) + (n + 1) : Nat) : Int) := by
        change (-((m + 1 : Nat) : Int)) + (-((n + 1 : Nat) : Int)) = -(((m + 1) + (n + 1) : Nat) : Int)
        omega
      rw [heq, ofInt_neg, ofInt_ofNat, ofNat_add, neg_add]
      rfl

theorem ofInt_sub (a b : Int) : ofInt (R := R) (a - b) = sub (ofInt a) (ofInt b) := by
  have h : a - b = a + (-b) := by omega
  rw [h, ofInt_add, ofInt_neg]
  rfl

theorem ofInt_mul (a b : Int) : ofInt (R := R) (a * b) = mul (ofInt a) (ofInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact ofNat_mul m n
    | negSucc n =>
      have heq : Int.ofNat m * Int.negSucc n = -(((m * (n + 1) : Nat) : Int)) := by
        change (m : Int) * (-((n + 1 : Nat) : Int)) = -(((m * (n + 1) : Nat) : Int))
        rw [Int.mul_neg]
        rfl
      rw [heq, ofInt_neg, ofInt_ofNat, ofNat_mul]
      change neg (mul (ofNat m) (ofNat (n + 1))) = mul (ofNat m) (neg (ofNat (n + 1)))
      rw [mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m * Int.ofNat n = -((((m + 1) * n : Nat) : Int)) := by
        change (-((m + 1 : Nat) : Int)) * (n : Int) = -((((m + 1) * n : Nat) : Int))
        rw [Int.neg_mul]
        rfl
      rw [heq, ofInt_neg, ofInt_ofNat, ofNat_mul]
      change neg (mul (ofNat (m + 1)) (ofNat n)) = mul (neg (ofNat (m + 1))) (ofNat n)
      rw [neg_mul]
    | negSucc n =>
      have heq : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
        change (-((m + 1 : Nat) : Int)) * (-((n + 1 : Nat) : Int)) = (((m + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg]
        rfl
      rw [heq, ofInt_ofNat, ofNat_mul]
      change mul (ofNat (m + 1)) (ofNat (n + 1)) = mul (neg (ofNat (m + 1))) (neg (ofNat (n + 1)))
      rw [neg_mul_neg]

theorem ofInt_le_ofInt {a b : Int} (h : a ≤ b) : le (ofInt (R := R) a) (ofInt b) := by
  apply (le_iff_sub_nonneg _ _).mpr
  rw [← ofInt_sub]
  have hd : ∃ k : Nat, b - a = (k : Int) := ⟨(b - a).toNat, by omega⟩
  rcases hd with ⟨k, hk⟩
  rw [hk, ofInt_ofNat]
  exact ofNat_nonneg k

theorem le_of_ofInt_le_ofInt {a b : Int} (h : le (ofInt (R := R) a) (ofInt b)) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hgt : b < a := by omega
    have hk : ∃ k : Nat, 0 < k ∧ a - b = (k : Int) := ⟨(a - b).toNat, by omega, by omega⟩
    rcases hk with ⟨k, hkpos, hk⟩
    have hsub : le (ofInt (R := R) (a - b)) zero := by
      rw [ofInt_sub]
      have h1 := add_le_add_right h (neg (ofInt b))
      rw [add_right_neg] at h1
      exact h1
    rw [hk, ofInt_ofNat] at hsub
    have hpos := ofNat_pos (R := R) hkpos
    exact absurd (le_antisymm zero (ofNat k) hpos.1 hsub) hpos.2

theorem abs_ofInt_le_one {a : Int} (h1 : -1 ≤ a) (h2 : a ≤ 1) :
    le (abs (ofInt (R := R) a)) one := by
  apply abs_le_iff.mpr
  constructor
  · have := ofInt_le_ofInt (R := R) h2
    rw [ofInt_one] at this; exact this
  · rw [← ofInt_neg]
    have h3 : -a ≤ 1 := by omega
    have := ofInt_le_ofInt (R := R) h3
    rw [ofInt_one] at this; exact this

/-! ### Finite sums over `Fin n` -/

def sumFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => zero
  | n + 1, f => add (sumFin n (fun i => f i.castSucc)) (f (Fin.last n))

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (zero : R)) = zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih, zero_add]

theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_add (n : Nat) (f g : Fin n → R) :
    sumFin n (fun i => add (f i) (g i)) = add (sumFin n f) (sumFin n g) := by
  induction n with
  | zero => simp only [sumFin, zero_add]
  | succ n ih =>
    simp only [sumFin, ih]
    rw [add_assoc, ← add_assoc (sumFin n (fun i => g i.castSucc)),
        add_comm (sumFin n (fun i => g i.castSucc)) (f (Fin.last n)),
        add_assoc (f (Fin.last n)), ← add_assoc]

theorem sumFin_neg (n : Nat) (f : Fin n → R) :
    sumFin n (fun i => neg (f i)) = neg (sumFin n f) := by
  induction n with
  | zero => simp only [sumFin, neg_zero]
  | succ n ih => simp only [sumFin, ih, neg_add]

theorem sumFin_mul_left (n : Nat) (c : R) (f : Fin n → R) :
    sumFin n (fun i => mul c (f i)) = mul c (sumFin n f) := by
  induction n with
  | zero => simp only [sumFin, mul_zero]
  | succ n ih => simp only [sumFin, ih, left_distrib]

theorem sumFin_mul_right (n : Nat) (f : Fin n → R) (c : R) :
    sumFin n (fun i => mul (f i) c) = mul (sumFin n f) c := by
  induction n with
  | zero => simp only [sumFin, zero_mul]
  | succ n ih => simp only [sumFin, ih, right_distrib]

theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → R) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumFin, sumFin_zero]
  | succ m ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → R} (h : ∀ i, le (f i) (g i)) :
    le (sumFin n f) (sumFin n g) := by
  induction n with
  | zero => exact le_refl zero
  | succ n ih =>
    simp only [sumFin]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, le zero (f i)) :
    le zero (sumFin n f) := by
  rw [← sumFin_zero n]
  exact sumFin_le_sumFin h

theorem abs_sumFin_le (n : Nat) (f : Fin n → R) :
    le (abs (sumFin n f)) (sumFin n (fun i => abs (f i))) := by
  induction n with
  | zero => simp only [sumFin, abs_zero]; exact le_refl zero
  | succ n ih =>
    simp only [sumFin]
    exact le_trans _ _ _ (abs_add_le _ _) (add_le_add (ih (fun i => f i.castSucc)) (le_refl _))

theorem sumFin_single (n : Nat) (k : Fin n) (v : R) :
    sumFin n (fun i => if i = k then v else zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k = Fin.last n
    · subst hk
      have hleft : sumFin n (fun i : Fin n => if i.castSucc = Fin.last n then v else zero) = zero := by
        calc
          sumFin n (fun i : Fin n => if i.castSucc = Fin.last n then v else zero)
            = sumFin n (fun _ => (zero : R)) := by
              apply sumFin_congr
              intro i
              have hne : i.castSucc ≠ Fin.last n := by
                intro h
                have hv := congrArg Fin.val h
                simp only [Fin.val_castSucc, Fin.val_last] at hv
                omega
              simp [hne]
          _ = zero := sumFin_zero n
      rw [hleft, zero_add]
      simp
    · have hklt : k.val < n := by
        have := k.isLt
        have hne : k.val ≠ n := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hlast : (if Fin.last n = k then v else zero) = zero := by
        have : Fin.last n ≠ k := fun h => hk h.symm
        simp [this]
      rw [hlast, add_zero]
      have hcongr : sumFin n (fun i : Fin n => if i.castSucc = k then v else zero) =
          sumFin n (fun i : Fin n => if i = k' then v else zero) := by
        apply sumFin_congr
        intro i
        have hiff : i.castSucc = k ↔ i = k' := by
          constructor
          · intro h
            have hv : i.val = k.val := congrArg Fin.val h
            exact Fin.ext hv
          · intro h
            have hv : i.val = k'.val := congrArg Fin.val h
            exact Fin.ext hv
        by_cases hi : i = k'
        · have hi2 : i.castSucc = k := hiff.mpr hi
          split <;> simp_all
        · have hi2 : i.castSucc ≠ k := fun h => hi (hiff.mp h)
          split <;> simp_all
      rw [hcongr, ih k']

theorem sumFin_single_left (n : Nat) (k : Fin n) (v : R) :
    sumFin n (fun i => if k = i then v else zero) = v := by
  have h : sumFin n (fun i => if k = i then v else zero) =
           sumFin n (fun i => if i = k then v else zero) := by
    apply sumFin_congr
    intro i
    by_cases h : k = i
    · subst h; simp
    · have h2 : i ≠ k := fun e => h e.symm
      simp [h, h2]
  rw [h, sumFin_single n k v]

theorem sumFin_const (n : Nat) (c : R) :
    sumFin n (fun _ => c) = mul (ofNat n) c := by
  induction n with
  | zero => simp only [sumFin, ofNat_zero, zero_mul]
  | succ n ih =>
    simp only [sumFin, ih, ofNat, right_distrib, one_mul]

/-- Index skipping `p : Fin (k + 1)` cleanly without relying on external lemmas. -/
def skipIdx {k : Nat} (p : Fin (k + 1)) (j : Fin k) : Fin (k + 1) :=
  if j.val < p.val then ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem skipIdx_ne {k : Nat} (p : Fin (k + 1)) (j : Fin k) : skipIdx p j ≠ p := by
  unfold skipIdx
  split
  · rename_i h
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega
  · rename_i h
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega

theorem skipIdx_inj {k : Nat} (p : Fin (k + 1)) {j1 j2 : Fin k}
    (h : skipIdx p j1 = skipIdx p j2) : j1 = j2 := by
  unfold skipIdx at h
  have hv := congrArg Fin.val h
  split at hv <;> split at hv <;> simp at hv <;> exact Fin.ext (by omega)

theorem sumFin_split {k : Nat} (p : Fin (k + 1)) (f : Fin (k + 1) → R) :
    sumFin (k + 1) f = add (f p) (sumFin k (fun j => f (skipIdx p j))) := by
  induction k with
  | zero =>
    have hp : p = Fin.last 0 := Fin.ext (by omega)
    subst hp
    simp only [sumFin, zero_add, add_zero]
  | succ k ih =>
    by_cases hp : p = Fin.last (k + 1)
    · subst hp
      change add (sumFin (k + 1) (fun i => f i.castSucc)) (f (Fin.last (k + 1))) =
        add (f (Fin.last (k + 1))) (sumFin (k + 1) (fun j => f (skipIdx (Fin.last (k + 1)) j)))
      rw [add_comm]
      congr 1
      apply sumFin_congr
      intro j
      have hj : j.val < (Fin.last (k + 1)).val := j.isLt
      have hs : skipIdx (Fin.last (k + 1)) j = j.castSucc := by
        unfold skipIdx; simp only [hj, ↓reduceIte]; rfl
      rw [hs]
    · have hplt : p.val < k + 1 := by
        have := p.isLt
        have hne : p.val ≠ k + 1 := fun hv => hp (Fin.ext hv)
        omega
      let p' : Fin (k + 1) := ⟨p.val, hplt⟩
      have hpcast : p = p'.castSucc := Fin.ext rfl
      rw [hpcast]
      change add (sumFin (k + 1) (fun i => f i.castSucc)) (f (Fin.last (k + 1))) =
        add (f p'.castSucc) (add (sumFin k (fun j => f (skipIdx p'.castSucc j.castSucc)))
          (f (skipIdx p'.castSucc (Fin.last k))))
      rw [ih p' (fun i => f i.castSucc), add_assoc]
      congr 1
      have hlast : skipIdx p'.castSucc (Fin.last k) = Fin.last (k + 1) := by
        unfold skipIdx
        have hnot : ¬ (Fin.last k).val < p'.castSucc.val := by
          simp [p']; omega
        simp only [hnot, ↓reduceIte]
        exact Fin.ext rfl
      rw [hlast]
      congr 1
      apply sumFin_congr
      intro j
      have hskip : (skipIdx p' j).castSucc = skipIdx p'.castSucc j.castSucc := by
        unfold skipIdx
        by_cases hj : j.val < p'.val
        · have hj2 : j.castSucc.val < p'.castSucc.val := hj
          simp only [hj, hj2, ↓reduceIte]; rfl
        · have hj2 : ¬ j.castSucc.val < p'.castSucc.val := hj
          simp only [hj, hj2, ↓reduceIte]; rfl
      rw [hskip]

theorem sumFin_split_bool (n : Nat) (p : Fin n → Bool) (f : Fin n → R) :
    sumFin n f = add
      (sumFin n (fun i => if p i = true then f i else zero))
      (sumFin n (fun i => if p i = false then f i else zero)) := by
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  cases p i <;> simp [zero_add, add_zero]

/-- Product-index sum over `Fin m × Fin n` via `Fin (m * n)`. -/
def pairIdx {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

theorem sumFin_cast {m n : Nat} (h : m = n) (f : Fin m → R) :
    sumFin m f = sumFin n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h
  apply sumFin_congr
  intro i; rfl

theorem sumFin_add_split (a b : Nat) (g : Fin (a + b) → R) :
    sumFin (a + b) g =
    add (sumFin a (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
        (sumFin b (fun j => g ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  induction b with
  | zero =>
    have h1 := sumFin_cast (R := R) (Nat.add_zero a) g
    rw [h1]
    simp only [sumFin, add_zero]
  | succ b ih =>
    have hstep : a + (b + 1) = (a + b) + 1 := (Nat.add_assoc a b 1).symm
    rw [sumFin_cast hstep g]
    change add (sumFin (a + b) (fun i => g ⟨i.val, by omega⟩)) (g ⟨a + b, by omega⟩) =
      add (sumFin a (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b + 1))⟩))
          (add (sumFin b (fun j => g ⟨a + j.val, by omega⟩)) (g ⟨a + b, by omega⟩))
    rw [ih (fun i => g ⟨i.val, by omega⟩), add_assoc]

theorem sumFin_prod (m n : Nat) (f : Fin (m * n) → R) :
    sumFin (m * n) f = sumFin m (fun i => sumFin n (fun j => f (pairIdx i j))) := by
  induction m with
  | zero =>
    rw [sumFin_cast (Nat.zero_mul n) f]
    rfl
  | succ m ih =>
    have heq : (m + 1) * n = m * n + n := by rw [Nat.add_mul, Nat.one_mul]
    rw [sumFin_cast heq f, sumFin_add_split (m * n) n]
    simp only [sumFin]
    rw [ih]
    rfl

/-- Cardinality of a boolean predicate on `Fin n`. -/
def cardBool : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => cardBool n (fun i => p i.castSucc) + (if p (Fin.last n) then 1 else 0)

theorem cardBool_sum_eq (n : Nat) (p : Fin n → Bool) :
    ofNat (R := R) (cardBool n p) = sumFin n (fun i => if p i then one else zero) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cardBool, sumFin, ofNat_add, ih]
    cases p (Fin.last n) <;> simp [ofNat_zero, ofNat_one]

theorem cardBool_add_compl (n : Nat) (p : Fin n → Bool) :
    cardBool n p + cardBool n (fun i => !(p i)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cardBool]
    have h1 := ih (fun i => p i.castSucc)
    by_cases hp : p (Fin.last n) = true
    · simp only [hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; omega
    · have hpf : p (Fin.last n) = false := by cases h : p (Fin.last n) <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]; omega

theorem cardBool_le (n : Nat) (p : Fin n → Bool) : cardBool n p ≤ n := by
  have := cardBool_add_compl n p; omega

theorem cardBool_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    cardBool n p = cardBool n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cardBool]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem cardBool_mono {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = true → q i = true) :
    cardBool n p ≤ cardBool n q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [cardBool]
    have h1 := ih (fun i hi => h i.castSucc hi)
    cases hp : p (Fin.last n)
    · simp; omega
    · have hq := h (Fin.last n) hp
      simp [hq]; omega

theorem exists_true_of_cardBool_pos {n : Nat} {p : Fin n → Bool} (h : 0 < cardBool n p) :
    ∃ i : Fin n, p i = true := by
  induction n with
  | zero => simp [cardBool] at h
  | succ n ih =>
    simp only [cardBool] at h
    cases hp : p (Fin.last n)
    · simp [hp] at h
      rcases ih h with ⟨i, hi⟩
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last n, hp⟩

/-- Constructive enumeration of all `i : Fin n` with `p i = true`. -/
def enumTrue : (n : Nat) → (p : Fin n → Bool) → Fin (cardBool n p) → Fin n
  | 0, _, idx => Fin.elim0 idx
  | n + 1, p, idx =>
    let c := cardBool n (fun i => p i.castSucc)
    if h : idx.val < c then
      (enumTrue n (fun i => p i.castSucc) ⟨idx.val, h⟩).castSucc
    else
      Fin.last n

theorem enumTrue_prop (n : Nat) (p : Fin n → Bool) (idx : Fin (cardBool n p)) :
    p (enumTrue n p idx) = true := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ n ih =>
    simp only [enumTrue]
    split
    · rename_i h
      exact ih (fun i => p i.castSucc) ⟨idx.val, h⟩
    · rename_i h
      have hlt := idx.isLt
      simp only [cardBool] at hlt
      cases hp : p (Fin.last n)
      · simp [hp] at hlt; omega
      · exact rfl

theorem enumTrue_surj (n : Nat) (p : Fin n → Bool) (u : Fin n) (hu : p u = true) :
    ∃ idx : Fin (cardBool n p), enumTrue n p idx = u := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    by_cases hlast : u = Fin.last n
    · subst hlast
      let c := cardBool n (fun i => p i.castSucc)
      have hlt : c < cardBool (n + 1) p := by
        show c < c + (if p (Fin.last n) = true then 1 else 0)
        simp [hu]
      refine ⟨⟨c, hlt⟩, ?_⟩
      simp only [enumTrue]
      have hnot : ¬ c < c := Nat.lt_irrefl c
      simp [c, hnot]
    · have hult : u.val < n := by
        have := u.isLt
        have hne : u.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let u' : Fin n := ⟨u.val, hult⟩
      have hu' : p u'.castSucc = true := hu
      rcases ih (fun i => p i.castSucc) u' hu' with ⟨idx, hidx⟩
      have hlt : idx.val < cardBool (n + 1) p := by
        simp only [cardBool]; have := idx.isLt; omega
      refine ⟨⟨idx.val, hlt⟩, ?_⟩
      simp only [enumTrue]
      have h1 : idx.val < cardBool n (fun i => p i.castSucc) := idx.isLt
      simp only [h1, dite_true]
      have : enumTrue n (fun i => p i.castSucc) idx = u' := hidx
      rw [this]
      exact Fin.ext rfl

theorem enumTrue_inj (n : Nat) (p : Fin n → Bool) {i1 i2 : Fin (cardBool n p)}
    (h : enumTrue n p i1 = enumTrue n p i2) : i1 = i2 := by
  induction n with
  | zero => exact Fin.elim0 i1
  | succ n ih =>
    simp only [enumTrue] at h
    split at h <;> split at h
    · rename_i h1 h2
      have hval : (enumTrue n (fun i => p i.castSucc) ⟨i1.val, h1⟩).val =
                  (enumTrue n (fun i => p i.castSucc) ⟨i2.val, h2⟩).val :=
        congrArg (fun x : Fin (n + 1) => x.val) h
      have hcast : enumTrue n (fun i => p i.castSucc) ⟨i1.val, h1⟩ =
                   enumTrue n (fun i => p i.castSucc) ⟨i2.val, h2⟩ := Fin.ext hval
      have heq := ih (fun i => p i.castSucc) hcast
      have hival : i1.val = i2.val :=
        congrArg (fun x : Fin (cardBool n (fun i => p i.castSucc)) => x.val) heq
      exact Fin.ext hival
    · rename_i h1 h2
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      have := (enumTrue n (fun i => p i.castSucc) ⟨i1.val, h1⟩).isLt
      omega
    · rename_i h1 h2
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      have := (enumTrue n (fun i => p i.castSucc) ⟨i2.val, h2⟩).isLt
      omega
    · rename_i h1 h2
      have hlt1 := i1.isLt
      have hlt2 := i2.isLt
      simp only [cardBool] at hlt1 hlt2
      cases hp : p (Fin.last n) <;> simp [hp] at hlt1 hlt2 <;> exact Fin.ext (by omega)

/-- Sum of `f` restricted to `{i | p i = true}` equals sum over `enumTrue`. -/
theorem sumFin_enumTrue (n : Nat) (p : Fin n → Bool) (f : Fin n → R) :
    sumFin (cardBool n p) (fun idx => f (enumTrue n p idx)) =
    sumFin n (fun i => if p i then f i else zero) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    cases hp : p (Fin.last n)
    · have hcard : cardBool (n + 1) p = cardBool n (fun i => p i.castSucc) := by
        simp [cardBool, hp]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [← ih (fun i => p i.castSucc) (fun i => f i.castSucc)]
      rw [sumFin_cast hcard]
      apply sumFin_congr
      intro j
      have hj : j.val < cardBool n (fun i => p i.castSucc) := j.isLt
      simp [enumTrue, hj]
    · have hcard : cardBool (n + 1) p = cardBool n (fun i => p i.castSucc) + 1 := by
        simp [cardBool, hp]
      simp only [↓reduceIte]
      rw [← ih (fun i => p i.castSucc) (fun i => f i.castSucc)]
      rw [sumFin_cast hcard]
      change add
        (sumFin (cardBool n (fun i => p i.castSucc))
          (fun j => f (enumTrue (n + 1) p ⟨j.val, by omega⟩)))
        (f (enumTrue (n + 1) p ⟨cardBool n (fun i => p i.castSucc), by omega⟩)) = _
      congr 1
      · apply sumFin_congr
        intro j
        have hj : j.val < cardBool n (fun i => p i.castSucc) := j.isLt
        simp [enumTrue, hj]
      · have hnot : ¬ cardBool n (fun i => p i.castSucc) < cardBool n (fun i => p i.castSucc) :=
          Nat.lt_irrefl _
        simp [enumTrue, hnot]

/-- Constructive maximum element of a nonempty finite sequence over `OrdDom R`. -/
def argMaxFin : (n : Nat) → (0 < n) → (Fin n → R) → Fin n
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | 1, _, _ => ⟨0, Nat.zero_lt_one⟩
  | n + 2, _, f =>
    let best := argMaxFin (n + 1) (Nat.succ_pos n) (fun i => f i.castSucc)
    if le (f best.castSucc) (f (Fin.last (n + 1))) then Fin.last (n + 1) else best.castSucc

theorem le_argMaxFin (n : Nat) (hn : 0 < n) (f : Fin n → R) (i : Fin n) :
    le (f i) (f (argMaxFin n hn f)) := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    cases n with
    | zero =>
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hi]; exact le_refl _
    | succ k =>
      simp only [argMaxFin]
      let best := argMaxFin (k + 1) (Nat.succ_pos k) (fun j => f j.castSucc)
      by_cases hlast : i = Fin.last (k + 1)
      · subst hlast
        split
        · exact le_refl _
        · rename_i hnot
          rcases le_total (f best.castSucc) (f (Fin.last (k + 1))) with hle | hge
          · exact absurd hle hnot
          · exact hge
      · have hilt : i.val < k + 1 := by
          have := i.isLt
          have hne : i.val ≠ k + 1 := fun hv => hlast (Fin.ext hv)
          omega
        let i' : Fin (k + 1) := ⟨i.val, hilt⟩
        have hicast : i = i'.castSucc := Fin.ext rfl
        have hih : le (f i'.castSucc) (f best.castSucc) :=
          ih (Nat.succ_pos k) (fun j => f j.castSucc) i'
        rw [hicast]
        split
        · rename_i hle
          exact le_trans _ _ _ hih hle
        · exact hih

end Basic
end OrdDom

/-! ### Instance 1: `OrdDom Int` -/

instance instOrdDomInt : OrdDom Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  le := (· ≤ ·)
  decEq := inferInstance
  decLe := inferInstance
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  zero_ne_one := by decide
  mul_eq_zero := fun a b h => Int.mul_eq_zero.mp h
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  le_antisymm := fun _ _ => Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left := fun _ _ c h => Int.add_le_add_left h c
  mul_nonneg := fun _ _ => Int.mul_nonneg

/-! ### Elementary `Int` Algebraic Helpers (Zero Mathlib) -/

private theorem int_mul_sq (u v : Int) : (u * v) * (u * v) = (u * u) * (v * v) := by
  rw [Int.mul_assoc, ← Int.mul_assoc v u v, Int.mul_comm v u, Int.mul_assoc u v v, ← Int.mul_assoc]

private theorem int_sq_sub (u v : Int) : (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
  omega

private theorem int_sq_add (u v : Int) : (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]
  omega

private theorem int_mul_sq_n (n b d : Int) :
    (n * (b * d)) * (n * (b * d)) = (n * (b * b)) * (n * (d * d)) := by
  rw [int_mul_sq n (b * d), int_mul_sq b d]
  rw [Int.mul_assoc n n _, ← Int.mul_assoc n (b * b) (d * d), Int.mul_comm n (b * b),
      Int.mul_assoc (b * b) n (d * d), ← Int.mul_assoc, Int.mul_comm n (b * b)]

/-! ### Constructive Choice-Free `Nat` Helpers (Zero `Classical.choice`) -/

theorem nat_div_lt_of_lt_mul {a b c : Nat} (h : a < b * c) : a / b < c := by
  match Nat.lt_or_ge (a / b) c with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have h1 : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hge
    have h2 : b * (a / b) ≤ a := Nat.le.intro (Nat.div_add_mod a b)
    exact absurd (Nat.lt_of_lt_of_le h (Nat.le_trans h1 h2)) (Nat.lt_irrefl a)

theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : a * b < a * c) : b < c := by
  match Nat.lt_or_ge b c with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left a hge)) (Nat.lt_irrefl _)

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  match Nat.lt_or_ge a b with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right c hge)) (Nat.lt_irrefl _)

theorem nat_beq_self (a : Nat) : (a == a) = true := decide_eq_true rfl

theorem nat_eq_of_beq_true {a b : Nat} (h : (a == b) = true) : a = b :=
  of_decide_eq_true h

theorem nat_beq_eq_false {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  decide_eq_false h

theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  match Nat.decEq a b with
  | isTrue h => subst h; rfl
  | isFalse h =>
    rw [nat_beq_eq_false h, nat_beq_eq_false (fun e => h e.symm)]

theorem fin_beq_self {n : Nat} (a : Fin n) : (a == a) = true :=
  decide_eq_true rfl

theorem fin_beq_eq_false {n : Nat} {a b : Fin n} (h : a ≠ b) : (a == b) = false :=
  decide_eq_false h

/-! ### Dedekind-Estermann Infinite Descent for Irrationality of `sqrt(D)` -/

/-- Constructive integer square root search on `[0, bound]`. -/
def isqrtAux (D : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ D then k + 1 else isqrtAux D k

def isqrt (D : Nat) : Nat := isqrtAux D D

theorem isqrtAux_spec (D bound : Nat) (h : D < (bound + 1) * (bound + 1)) :
    isqrtAux D bound * isqrtAux D bound ≤ D ∧
    D < (isqrtAux D bound + 1) * (isqrtAux D bound + 1) := by
  induction bound with
  | zero =>
    simp only [isqrtAux]
    exact ⟨Nat.zero_le D, h⟩
  | succ k ih =>
    simp only [isqrtAux]
    split
    · rename_i hle
      exact ⟨hle, h⟩
    · rename_i hgt
      exact ih (Nat.lt_of_not_le hgt)

theorem isqrt_spec (D : Nat) :
    isqrt D * isqrt D ≤ D ∧ D < (isqrt D + 1) * (isqrt D + 1) := by
  apply isqrtAux_spec
  have h1 : D + 1 ≤ (D + 1) * (D + 1) := Nat.le_mul_self (D + 1)
  omega

/-- Decidable check whether `D : Nat` is a perfect square. -/
theorem isSquare_iff (D : Nat) : (∃ m : Nat, m * m = D) ↔ isqrt D * isqrt D = D := by
  constructor
  · rintro ⟨m, rfl⟩
    have ⟨h1, h2⟩ := isqrt_spec (m * m)
    have hm1 : isqrt (m * m) ≤ m := by
      by_cases h : isqrt (m * m) ≤ m
      · exact h
      · have hgt : m + 1 ≤ isqrt (m * m) := by omega
        have hsq : (m + 1) * (m + 1) ≤ isqrt (m * m) * isqrt (m * m) := Nat.mul_le_mul hgt hgt
        have hlt : m * m < (m + 1) * (m + 1) := by
          have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
        omega
    have hm2 : m ≤ isqrt (m * m) := by
      by_cases h : m ≤ isqrt (m * m)
      · exact h
      · have hgt : isqrt (m * m) + 1 ≤ m := by omega
        have hsq := Nat.mul_le_mul hgt hgt
        omega
    have heq : isqrt (m * m) = m := Nat.le_antisymm hm1 hm2
    rw [heq]
  · intro h
    exact ⟨isqrt D, h⟩

/-- Dedekind-Estermann infinite descent: for non-square `D`, `a^2 = D * b^2` has no `b > 0` solution in `Nat`. -/
theorem no_nat_sq_ratio {D : Nat} (hns : ∀ m : Nat, m * m ≠ D) :
    ∀ b a : Nat, 0 < b → a * a ≠ D * (b * b) := by
  have ⟨hk1, hk2⟩ := isqrt_spec D
  let k := isqrt D
  have hklt : k * k < D := Nat.lt_of_le_of_ne hk1 (hns k)
  intro b
  refine Nat.strongRecOn b (fun b ih a hb heq => ?_)
  have hkb_lt_a : k * b < a := by
    by_cases h : k * b < a
    · exact h
    · have hle : a ≤ k * b := Nat.le_of_not_lt h
      have hsq : a * a ≤ (k * b) * (k * b) := Nat.mul_le_mul hle hle
      have hre : (k * b) * (k * b) = (k * k) * (b * b) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc b k b, Nat.mul_comm b k, Nat.mul_assoc k b b, ← Nat.mul_assoc]
      have hlt : (k * k) * (b * b) < D * (b * b) :=
        Nat.mul_lt_mul_of_pos_right hklt (Nat.mul_pos hb hb)
      omega
  have ha_lt_k1b : a < (k + 1) * b := by
    by_cases h : a < (k + 1) * b
    · exact h
    · have hle : (k + 1) * b ≤ a := Nat.le_of_not_lt h
      have hsq : ((k + 1) * b) * ((k + 1) * b) ≤ a * a := Nat.mul_le_mul hle hle
      have hre : ((k + 1) * b) * ((k + 1) * b) = ((k + 1) * (k + 1)) * (b * b) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc b (k + 1) b, Nat.mul_comm b (k + 1),
            Nat.mul_assoc (k + 1) b b, ← Nat.mul_assoc]
      have hlt : D * (b * b) < ((k + 1) * (k + 1)) * (b * b) :=
        Nat.mul_lt_mul_of_pos_right hk2 (Nat.mul_pos hb hb)
      omega
  have hka_lt_Db : k * a < D * b := by
    have h1 : (k * a) * b < (D * b) * b := by
      have hl : (k * a) * b = (k * b) * a := by
        rw [Nat.mul_assoc, Nat.mul_comm a b, ← Nat.mul_assoc]
      have hr : (D * b) * b = D * (b * b) := Nat.mul_assoc D b b
      rw [hl, hr, ← heq]
      have ha_pos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) hkb_lt_a
      exact Nat.mul_lt_mul_of_pos_right hkb_lt_a ha_pos
    exact nat_lt_of_mul_lt_mul_right h1
  let b' := a - k * b
  let a' := D * b - k * a
  have hb'_pos : 0 < b' := Nat.sub_pos_of_lt hkb_lt_a
  have hb'_lt : b' < b := by
    have : (k + 1) * b = k * b + b := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have heq_int : ((a' : Int) * (a' : Int)) = (D : Int) * ((b' : Int) * (b' : Int)) := by
    have ha'_eq : (a' : Int) = (D : Int) * (b : Int) - (k : Int) * (a : Int) := by
      have : k * a ≤ D * b := Nat.le_of_lt hka_lt_Db
      omega
    have hb'_eq : (b' : Int) = (a : Int) - (k : Int) * (b : Int) := by
      have : k * b ≤ a := Nat.le_of_lt hkb_lt_a
      omega
    have haa : (a : Int) * (a : Int) = (D : Int) * ((b : Int) * (b : Int)) := by
      have h := congrArg Int.ofNat heq
      simpa [Int.natCast_mul] using h
    rw [ha'_eq, hb'_eq, int_sq_sub, int_sq_sub]
    rw [int_mul_sq (D : Int) (b : Int), int_mul_sq (k : Int) (a : Int), int_mul_sq (k : Int) (b : Int)]
    have t1 : ((D : Int) * (b : Int)) * ((k : Int) * (a : Int)) =
        (D : Int) * ((a : Int) * ((k : Int) * (b : Int))) := by
      rw [Int.mul_assoc (D : Int) (b : Int) ((k : Int) * (a : Int))]
      congr 1
      rw [Int.mul_comm (b : Int) ((k : Int) * (a : Int)), Int.mul_assoc (k : Int) (a : Int) (b : Int),
          Int.mul_comm (k : Int) ((a : Int) * (b : Int)), Int.mul_assoc (a : Int) (b : Int) (k : Int),
          Int.mul_comm (b : Int) (k : Int)]
    have t2 : ((D : Int) * (D : Int)) * ((b : Int) * (b : Int)) =
        (D : Int) * ((D : Int) * ((b : Int) * (b : Int))) := Int.mul_assoc _ _ _
    have t3 : (D : Int) * (2 * ((a : Int) * ((k : Int) * (b : Int)))) =
        2 * ((D : Int) * ((a : Int) * ((k : Int) * (b : Int)))) := by
      rw [← Int.mul_assoc, Int.mul_comm (D : Int) 2, Int.mul_assoc]
    have t4 : (D : Int) * (((k : Int) * (k : Int)) * ((b : Int) * (b : Int))) =
        ((k : Int) * (k : Int)) * ((D : Int) * ((b : Int) * (b : Int))) := by
      rw [← Int.mul_assoc, Int.mul_comm (D : Int) ((k : Int) * (k : Int)), Int.mul_assoc]
    rw [t1, t2, Int.mul_add, Int.mul_sub, t3, t4, ← haa]
  have heq' : a' * a' = D * (b' * b') := by
    apply Int.ofNat.inj
    simpa [Int.natCast_mul] using heq_int
  exact ih b' hb'_lt a' hb'_pos heq'

theorem no_int_sq_ratio {D : Nat} (hns : ∀ m : Nat, m * m ≠ D)
    {a b : Int} (h : a * a = (D : Int) * (b * b)) : a = 0 ∧ b = 0 := by
  have ha : a.natAbs * a.natAbs = D * (b.natAbs * b.natAbs) := by
    apply Int.ofNat.inj
    change ((a.natAbs * a.natAbs : Nat) : Int) = ((D * (b.natAbs * b.natAbs) : Nat) : Int)
    have h1 : ((a.natAbs * a.natAbs : Nat) : Int) = a * a := Int.natAbs_mul_self
    have h2 : ((b.natAbs * b.natAbs : Nat) : Int) = b * b := Int.natAbs_mul_self
    rw [h1, Int.natCast_mul, h2]
    exact h
  by_cases hb : b.natAbs = 0
  · have hb0 : b = 0 := Int.natAbs_eq_zero.mp hb
    rw [hb] at ha
    have ha' : a.natAbs * a.natAbs = 0 := by simpa using ha
    have ha0 : a.natAbs = 0 := by
      rcases Nat.mul_eq_zero.mp ha' with h0 | h0 <;> exact h0
    exact ⟨Int.natAbs_eq_zero.mp ha0, hb0⟩
  · exact absurd ha (no_nat_sq_ratio hns b.natAbs a.natAbs (Nat.pos_of_ne_zero hb))

/-! ### Exact Quadratic Integer Ring `QuadInt D` = `Z[sqrt(D)]` -/

/-- Exact element `re + im * sqrt(D)` of `Z[sqrt(D)]`. -/
structure QuadInt (D : Nat) where
  re : Int
  im : Int
  deriving DecidableEq

namespace QuadInt

variable {D : Nat}

def zero : QuadInt D := ⟨0, 0⟩
def one : QuadInt D := ⟨1, 0⟩
def sqrtD : QuadInt D := ⟨0, 1⟩
def add (x y : QuadInt D) : QuadInt D := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : QuadInt D) : QuadInt D := ⟨-x.re, -x.im⟩
def mul (x y : QuadInt D) : QuadInt D :=
  ⟨x.re * y.re + (D : Int) * (x.im * y.im), x.re * y.im + x.im * y.re⟩
def norm (x : QuadInt D) : Int := x.re * x.re - (D : Int) * (x.im * x.im)

theorem ext {x y : QuadInt D} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp at h1 h2; subst h1; subst h2; rfl

theorem sqrtD_sq : mul (sqrtD (D := D)) sqrtD = ⟨(D : Int), 0⟩ := by
  apply ext <;> simp [mul, sqrtD]

theorem norm_mul (x y : QuadInt D) : norm (mul x y) = norm x * norm y := by
  unfold norm mul
  dsimp only
  rw [int_sq_add, int_sq_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [int_mul_sq x.re y.re, int_mul_sq_n (D : Int) x.im y.im,
      int_mul_sq x.re y.im, int_mul_sq x.im y.re]
  have e3 : (D : Int) * ((x.re * x.re) * (y.im * y.im)) =
      (x.re * x.re) * ((D : Int) * (y.im * y.im)) := by
    rw [← Int.mul_assoc, Int.mul_comm (D : Int) (x.re * x.re), Int.mul_assoc]
  have e4 : (D : Int) * ((x.im * x.im) * (y.re * y.re)) =
      ((D : Int) * (x.im * x.im)) * (y.re * y.re) := by
    rw [← Int.mul_assoc]
  have e5 : (x.re * y.re) * ((D : Int) * (x.im * y.im)) =
      (D : Int) * ((x.re * y.im) * (x.im * y.re)) := by
    rw [Int.mul_comm (x.re * y.re) ((D : Int) * (x.im * y.im)),
        Int.mul_assoc (D : Int) (x.im * y.im) (x.re * y.re)]
    congr 1
    rw [Int.mul_assoc x.im y.im (x.re * y.re), ← Int.mul_assoc y.im x.re y.re,
        Int.mul_comm y.im x.re, Int.mul_assoc x.re y.im y.re,
        ← Int.mul_assoc x.im x.re (y.im * y.re), Int.mul_comm x.im x.re,
        Int.mul_assoc x.re x.im (y.im * y.re), ← Int.mul_assoc x.im y.im y.re,
        Int.mul_comm x.im y.im, Int.mul_assoc y.im x.im y.re, ← Int.mul_assoc]
  rw [Int.mul_add, Int.mul_add, e3, e4, e5]
  have e6 : (D : Int) * (2 * ((x.re * y.im) * (x.im * y.re))) =
      2 * ((D : Int) * ((x.re * y.im) * (x.im * y.re))) := by
    rw [← Int.mul_assoc, Int.mul_comm (D : Int) 2, Int.mul_assoc]
  rw [e6]
  omega

/-- Constructive nonnegativity predicate `0 <= x.re + x.im * sqrt(D)`. -/
def nonneg (x : QuadInt D) : Prop :=
  (0 ≤ x.re ∧ 0 ≤ x.im) ∨
  (0 ≤ x.re ∧ x.im < 0 ∧ (D : Int) * (x.im * x.im) ≤ x.re * x.re) ∨
  (x.re < 0 ∧ 0 ≤ x.im ∧ x.re * x.re ≤ (D : Int) * (x.im * x.im))

instance (x : QuadInt D) : Decidable (nonneg x) := by
  unfold nonneg; infer_instance

private theorem int_le_of_sq_le_sq {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x ≤ y * y) :
    x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : y < x := by omega
    have h1 : y * y ≤ y * x := Int.mul_le_mul_of_nonneg_left (by omega) hy
    have h2 : y * x < x * x := Int.mul_lt_mul_of_pos_right hlt (by omega)
    omega

private theorem int_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha)
    (Int.mul_le_mul_of_nonneg_right hab (by omega))

private theorem int_cross_le_1 {n a b c d : Int} (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : n * (b * b) ≤ a * a) (h2 : n * (d * d) ≤ c * c) :
    n * (b * d) ≤ a * c := by
  apply int_le_of_sq_le_sq (Int.mul_nonneg (by omega) (Int.mul_nonneg hb hd)) (Int.mul_nonneg ha hc)
  have hmul : (n * (b * b)) * (n * (d * d)) ≤ (a * a) * (c * c) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega) (Int.mul_nonneg hd hd)))
      (Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg ha ha))
  rw [int_mul_sq_n n b d, int_mul_sq a c]
  exact hmul

private theorem int_cross_le_2 {n a b c d : Int} (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : a * a ≤ n * (b * b)) (h2 : c * c ≤ n * (d * d)) :
    a * c ≤ n * (b * d) := by
  apply int_le_of_sq_le_sq (Int.mul_nonneg ha hc) (Int.mul_nonneg (by omega) (Int.mul_nonneg hb hd))
  have hmul : (a * a) * (c * c) ≤ (n * (b * b)) * (n * (d * d)) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc hc))
      (Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg (by omega) (Int.mul_nonneg hb hb)))
  rw [int_mul_sq a c, int_mul_sq_n n b d]
  exact hmul

private theorem int_cross_le_mixed {n A B C E : Int} (hn : 0 < n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (h1 : n * (B * B) ≤ A * A) (h2 : C * C ≤ n * (E * E)) :
    B * C ≤ A * E := by
  apply int_le_of_sq_le_sq (Int.mul_nonneg hB hC) (Int.mul_nonneg hA hE)
  have hmul : (n * (B * B)) * (C * C) ≤ (A * A) * (n * (E * E)) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hC hC))
      (Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hA hA))
  have hl : (n * (B * B)) * (C * C) = n * ((B * C) * (B * C)) := by
    rw [int_mul_sq B C, Int.mul_assoc]
  have hr : (A * A) * (n * (E * E)) = n * ((A * E) * (A * E)) := by
    rw [int_mul_sq A E, ← Int.mul_assoc, Int.mul_comm (A * A) n, Int.mul_assoc]
  rw [hl, hr] at hmul
  exact Int.le_of_mul_le_mul_left hmul hn

theorem nonsquare_pos {D : Nat} (hns : ∀ m : Nat, m * m ≠ D) : 0 < (D : Int) := by
  have h0 : D ≠ 0 := fun h => hns 0 (by omega)
  omega

theorem nonneg_total (x : QuadInt D) : nonneg x ∨ nonneg (neg x) := by
  unfold nonneg neg; dsimp only
  by_cases ha : 0 ≤ x.re <;> by_cases hb : 0 ≤ x.im
  · exact Or.inl (Or.inl ⟨ha, hb⟩)
  · by_cases h : (D : Int) * (x.im * x.im) ≤ x.re * x.re
    · exact Or.inl (Or.inr (Or.inl ⟨ha, by omega, h⟩))
    · by_cases ha0 : x.re = 0
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by
          rw [Int.neg_mul_neg, Int.neg_mul_neg]; omega⟩))
  · by_cases h : x.re * x.re ≤ (D : Int) * (x.im * x.im)
    · exact Or.inl (Or.inr (Or.inr ⟨by omega, hb, h⟩))
    · by_cases hb0 : x.im = 0
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by
          rw [Int.neg_mul_neg, Int.neg_mul_neg]; omega⟩))
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

theorem nonneg_antisymm (hns : ∀ m : Nat, m * m ≠ D) {x : QuadInt D}
    (h1 : nonneg x) (h2 : nonneg (neg x)) : x = zero := by
  have hD : 0 < (D : Int) := nonsquare_pos hns
  unfold nonneg at h1 h2
  unfold neg at h2
  dsimp only at h1 h2
  rw [Int.neg_mul_neg, Int.neg_mul_neg] at h2
  have hzero : ∀ (_ : x.re * x.re = (D : Int) * (x.im * x.im)), x = zero := fun heq => by
    have ⟨ha, hb⟩ := no_int_sq_ratio hns heq
    exact ext ha hb
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1, hs1⟩ | ⟨ha1, hb1, hs1⟩ <;>
  rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2, hs2⟩ | ⟨ha2, hb2, hs2⟩
  · exact ext (by simp [zero]; omega) (by simp [zero]; omega)
  · have hre0 : x.re = 0 := by omega
    have hpos : 0 < (D : Int) * (x.im * x.im) := Int.mul_pos hD (Int.mul_pos (by omega) (by omega))
    rw [hre0] at hs2; omega
  · have him0 : x.im = 0 := by omega
    have hpos : 0 < x.re * x.re := Int.mul_pos (by omega) (by omega)
    rw [him0] at hs2; omega
  · have hre0 : x.re = 0 := by omega
    have hpos : 0 < (D : Int) * (x.im * x.im) := Int.mul_pos hD (Int.mul_pos_of_neg_of_neg hb1 hb1)
    rw [hre0] at hs1; omega
  · omega
  · exact hzero (Int.le_antisymm hs2 hs1)
  · have him0 : x.im = 0 := by omega
    have hpos : 0 < x.re * x.re := Int.mul_pos_of_neg_of_neg ha1 ha1
    rw [him0] at hs1; omega
  · exact hzero (Int.le_antisymm hs1 hs2)
  · omega

theorem nonneg_add (hns : ∀ m : Nat, m * m ≠ D) {x y : QuadInt D}
    (hx : nonneg x) (hy : nonneg y) : nonneg (add x y) := by
  have hD : 0 < (D : Int) := nonsquare_pos hns
  have case12 : ∀ (a b c d : Int), 0 ≤ a → 0 ≤ b → 0 ≤ c → d < 0 →
      (D : Int) * (d * d) ≤ c * c → nonneg (D := D) ⟨a + c, b + d⟩ := by
    intro a b c d ha hb hc hd hcd
    unfold nonneg; dsimp only
    by_cases hbd : 0 ≤ b + d
    · exact Or.inl ⟨by omega, hbd⟩
    · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
      have h1 : (b + d) * (b + d) ≤ d * d := by
        have := int_sq_le_sq (a := -(b + d)) (b := -d) (by omega) (by omega)
        rw [Int.neg_mul_neg, Int.neg_mul_neg] at this; exact this
      have h2 : c * c ≤ (a + c) * (a + c) := int_sq_le_sq hc (by omega)
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 (by omega)) (Int.le_trans hcd h2)
  have case13 : ∀ (a b c d : Int), 0 ≤ a → 0 ≤ b → c < 0 → 0 ≤ d →
      c * c ≤ (D : Int) * (d * d) → nonneg (D := D) ⟨a + c, b + d⟩ := by
    intro a b c d ha hb hc hd hcd
    unfold nonneg; dsimp only
    by_cases hac : 0 ≤ a + c
    · exact Or.inl ⟨hac, by omega⟩
    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      have h1 : (a + c) * (a + c) ≤ c * c := by
        have := int_sq_le_sq (a := -(a + c)) (b := -c) (by omega) (by omega)
        rw [Int.neg_mul_neg, Int.neg_mul_neg] at this; exact this
      have h2 : d * d ≤ (b + d) * (b + d) := int_sq_le_sq hd (by omega)
      exact Int.le_trans h1 (Int.le_trans hcd (Int.mul_le_mul_of_nonneg_left h2 (by omega)))
  have case23 : ∀ (a b c d : Int), 0 ≤ a → b < 0 → (D : Int) * (b * b) ≤ a * a →
      c < 0 → 0 ≤ d → c * c ≤ (D : Int) * (d * d) → nonneg (D := D) ⟨a + c, b + d⟩ := by
    intro a b c d ha hb hab hc hd hcd
    unfold nonneg; dsimp only
    let A := a; let B := -b; let C := -c; let E := d
    have hA : 0 ≤ A := ha
    have hB : 0 < B := by omega
    have hC : 0 < C := by omega
    have hE : 0 ≤ E := hd
    have h1 : (D : Int) * (B * B) ≤ A * A := by
      dsimp only [A, B]; rw [Int.neg_mul_neg]; exact hab
    have h2 : C * C ≤ (D : Int) * (E * E) := by
      dsimp only [C, E]; rw [Int.neg_mul_neg]; exact hcd
    have hcross : B * C ≤ A * E := int_cross_le_mixed hD hA (by omega) (by omega) hE h1 h2
    by_cases hac : 0 ≤ a + c <;> by_cases hbd : 0 ≤ b + d
    · exact Or.inl ⟨hac, hbd⟩
    · refine Or.inr (Or.inl ⟨hac, by omega, ?_⟩)
      have hBE : 0 < B - E := by omega
      have hAC : 0 ≤ A - C := by omega
      have hlin : A * (B - E) ≤ B * (A - C) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_comm B A]; omega
      have hsq : (A * (B - E)) * (A * (B - E)) ≤ (B * (A - C)) * (B * (A - C)) :=
        int_sq_le_sq (Int.mul_nonneg hA (by omega)) hlin
      rw [int_mul_sq A (B - E), int_mul_sq B (A - C)] at hsq
      have hchain : (D : Int) * (B * B) * ((B - E) * (B - E)) ≤ (B * B) * ((A - C) * (A - C)) :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega) (by omega))) hsq
      have hre : (D : Int) * (B * B) * ((B - E) * (B - E)) =
          (B * B) * ((D : Int) * ((B - E) * (B - E))) := by
        rw [Int.mul_comm (D : Int) (B * B), Int.mul_assoc]
      rw [hre] at hchain
      have hfin := Int.le_of_mul_le_mul_left hchain (Int.mul_pos hB hB)
      have hbd_eq : (b + d) * (b + d) = (B - E) * (B - E) := by
        have : -(b + d) = B - E := by omega
        rw [← this, Int.neg_mul_neg]
      have hac_eq : a + c = A - C := by omega
      rw [hbd_eq, hac_eq]; exact hfin
    · refine Or.inr (Or.inr ⟨by omega, hbd, ?_⟩)
      have hEpos : 0 < E := by
        have hCC : 0 < C * C := Int.mul_pos hC hC
        by_cases hE0 : E = 0
        · rw [hE0] at h2; omega
        · omega
      have hCA : 0 < C - A := by omega
      have hEB : 0 ≤ E - B := by omega
      have hlin : E * (C - A) ≤ C * (E - B) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_comm E C, Int.mul_comm E A, Int.mul_comm C B]; omega
      have hsq : (E * (C - A)) * (E * (C - A)) ≤ (C * (E - B)) * (C * (E - B)) :=
        int_sq_le_sq (Int.mul_nonneg (by omega) (by omega)) hlin
      rw [int_mul_sq E (C - A), int_mul_sq C (E - B)] at hsq
      have hchain : (E * E) * ((C - A) * (C - A)) ≤ (D : Int) * (E * E) * ((E - B) * (E - B)) :=
        Int.le_trans hsq (Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg hEB hEB))
      have hre : (D : Int) * (E * E) * ((E - B) * (E - B)) =
          (E * E) * ((D : Int) * ((E - B) * (E - B))) := by
        rw [Int.mul_comm (D : Int) (E * E), Int.mul_assoc]
      rw [hre] at hchain
      have hfin := Int.le_of_mul_le_mul_left hchain (Int.mul_pos hEpos hEpos)
      have hac_eq : (a + c) * (a + c) = (C - A) * (C - A) := by
        have : -(a + c) = C - A := by omega
        rw [← this, Int.neg_mul_neg]
      have hbd_eq : b + d = E - B := by omega
      rw [hac_eq, hbd_eq]; exact hfin
    · have hAC : A < C := by omega
      have hEB : E < B := by omega
      have hlt : A * E < B * C := by
        have h1' : A * E ≤ A * B := Int.mul_le_mul_of_nonneg_left (by omega) hA
        have h2' : A * B < C * B := Int.mul_lt_mul_of_pos_right hAC hB
        rw [Int.mul_comm C B] at h2'
        omega
      omega
  unfold nonneg at hx hy
  unfold add
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩ <;>
  rcases hy with ⟨hc, hd⟩ | ⟨hc, hd, hcd⟩ | ⟨hc, hd, hcd⟩
  · exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩
  · exact case12 x.re x.im y.re y.im ha hb hc hd hcd
  · exact case13 x.re x.im y.re y.im ha hb hc hd hcd
  · rw [Int.add_comm x.re y.re, Int.add_comm x.im y.im]
    exact case12 y.re y.im x.re x.im hc hd ha hb hab
  · refine Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩)
    dsimp only
    have hcross : (D : Int) * ((-x.im) * (-y.im)) ≤ x.re * y.re :=
      int_cross_le_1 hD ha (by omega) hc (by omega)
        (by rw [Int.neg_mul_neg]; exact hab) (by rw [Int.neg_mul_neg]; exact hcd)
    rw [Int.neg_mul_neg] at hcross
    rw [int_sq_add x.im y.im, int_sq_add x.re y.re, Int.mul_add, Int.mul_add]
    have h2 : (D : Int) * (2 * (x.im * y.im)) = 2 * ((D : Int) * (x.im * y.im)) := by
      rw [← Int.mul_assoc, Int.mul_comm (D : Int) 2, Int.mul_assoc]
    rw [h2]; omega
  · exact case23 x.re x.im y.re y.im ha hb hab hc hd hcd
  · rw [Int.add_comm x.re y.re, Int.add_comm x.im y.im]
    exact case13 y.re y.im x.re x.im hc hd ha hb hab
  · rw [Int.add_comm x.re y.re, Int.add_comm x.im y.im]
    exact case23 y.re y.im x.re x.im hc hd hcd ha hb hab
  · refine Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, ?_⟩)
    dsimp only
    have hcross : (-x.re) * (-y.re) ≤ (D : Int) * (x.im * y.im) :=
      int_cross_le_2 hD (by omega) hb (by omega) hd
        (by rw [Int.neg_mul_neg]; exact hab) (by rw [Int.neg_mul_neg]; exact hcd)
    rw [Int.neg_mul_neg] at hcross
    rw [int_sq_add x.re y.re, int_sq_add x.im y.im, Int.mul_add, Int.mul_add]
    have h2 : (D : Int) * (2 * (x.im * y.im)) = 2 * ((D : Int) * (x.im * y.im)) := by
      rw [← Int.mul_assoc, Int.mul_comm (D : Int) 2, Int.mul_assoc]
    rw [h2]; omega

private theorem pos_of_nonneg_of_sq_pos {a : Int} (ha : 0 ≤ a) (hsq : 0 < a * a) : 0 < a := by
  by_cases h0 : a = 0
  · rw [h0] at hsq; omega
  · omega

theorem nonneg_mul (hns : ∀ m : Nat, m * m ≠ D) {x y : QuadInt D}
    (hx : nonneg x) (hy : nonneg y) : nonneg (mul x y) := by
  have hD : 0 < (D : Int) := nonsquare_pos hns
  have hnorm : (mul x y).re * (mul x y).re - (D : Int) * ((mul x y).im * (mul x y).im) =
      (x.re * x.re - (D : Int) * (x.im * x.im)) * (y.re * y.re - (D : Int) * (y.im * y.im)) :=
    norm_mul x y
  have case12 : ∀ (p q : QuadInt D), 0 ≤ p.re → 0 ≤ p.im → 0 ≤ q.re → q.im < 0 →
      (D : Int) * (q.im * q.im) ≤ q.re * q.re → nonneg (mul p q) := by
    intro p q ha hb hc hd hcd
    have hn : (mul p q).re * (mul p q).re - (D : Int) * ((mul p q).im * (mul p q).im) =
        (p.re * p.re - (D : Int) * (p.im * p.im)) * (q.re * q.re - (D : Int) * (q.im * q.im)) :=
      norm_mul p q
    have hq_pos : 0 < q.re * q.re - (D : Int) * (q.im * q.im) := by
      by_cases h0 : q.re * q.re = (D : Int) * (q.im * q.im)
      · have ⟨_, hqim⟩ := no_int_sq_ratio hns h0; omega
      · omega
    have hqre_pos : 0 < q.re * q.re := by
      have : 0 < (D : Int) * (q.im * q.im) := Int.mul_pos hD (Int.mul_pos_of_neg_of_neg hd hd)
      omega
    by_cases hre : 0 ≤ (mul p q).re <;> by_cases him : 0 ≤ (mul p q).im
    · exact Or.inl ⟨hre, him⟩
    · refine Or.inr (Or.inl ⟨hre, by omega, ?_⟩)
      have hbc_lt : p.im * q.re < p.re * (-q.im) := by
        unfold mul at him; dsimp only at him
        have : p.re * q.im = -(p.re * (-q.im)) := by rw [Int.mul_neg, Int.neg_neg]
        omega
      have hsq : (p.im * q.re) * (p.im * q.re) ≤ (p.re * (-q.im)) * (p.re * (-q.im)) :=
        int_sq_le_sq (Int.mul_nonneg hb hc) (by omega)
      rw [int_mul_sq p.im q.re, int_mul_sq p.re (-q.im), Int.neg_mul_neg] at hsq
      have h1 : ((D : Int) * (p.im * p.im)) * (q.re * q.re) ≤ (p.re * p.re) * (q.re * q.re) := by
        have hstep1 := Int.mul_le_mul_of_nonneg_left hsq (by omega : 0 ≤ (D : Int))
        have hstep2 : (D : Int) * ((p.re * p.re) * (q.im * q.im)) =
            (p.re * p.re) * ((D : Int) * (q.im * q.im)) := by
          rw [← Int.mul_assoc, Int.mul_comm (D : Int) (p.re * p.re), Int.mul_assoc]
        have hstep3 := Int.mul_le_mul_of_nonneg_left hcd (Int.mul_nonneg ha ha)
        rw [Int.mul_assoc]; omega
      have h2 := Int.le_of_mul_le_mul_right h1 hqre_pos
      have hmul_nn := Int.mul_nonneg (by omega : 0 ≤ p.re * p.re - (D : Int) * (p.im * p.im))
        (by omega : 0 ≤ q.re * q.re - (D : Int) * (q.im * q.im))
      omega
    · refine Or.inr (Or.inr ⟨by omega, him, ?_⟩)
      have hac_lt : p.re * q.re < (D : Int) * (p.im * (-q.im)) := by
        unfold mul at hre; dsimp only at hre
        have : p.im * q.im = -(p.im * (-q.im)) := by rw [Int.mul_neg, Int.neg_neg]
        have : (D : Int) * (p.im * q.im) = -((D : Int) * (p.im * (-q.im))) := by
          rw [this, Int.mul_neg]
        omega
      have hsq : (p.re * q.re) * (p.re * q.re) ≤
          ((D : Int) * (p.im * (-q.im))) * ((D : Int) * (p.im * (-q.im))) :=
        int_sq_le_sq (Int.mul_nonneg ha hc) (by omega)
      rw [int_mul_sq p.re q.re, int_mul_sq_n (D : Int) p.im (-q.im), Int.neg_mul_neg] at hsq
      have h1 : (p.re * p.re) * (q.re * q.re) ≤ ((D : Int) * (p.im * p.im)) * (q.re * q.re) :=
        Int.le_trans hsq (Int.mul_le_mul_of_nonneg_left hcd
          (Int.mul_nonneg (by omega) (Int.mul_nonneg hb hb)))
      have h2 := Int.le_of_mul_le_mul_right h1 hqre_pos
      have hmul_np : (p.re * p.re - (D : Int) * (p.im * p.im)) *
          (q.re * q.re - (D : Int) * (q.im * q.im)) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ -(p.re * p.re - (D : Int) * (p.im * p.im)))
          (by omega : 0 ≤ q.re * q.re - (D : Int) * (q.im * q.im))
        rw [Int.neg_mul] at this; omega
      omega
    · have hcomb : q.re * (mul p q).re - (D : Int) * (q.im * (mul p q).im) =
          p.re * (q.re * q.re - (D : Int) * (q.im * q.im)) := by
        unfold mul; dsimp only
        rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_sub]
        have t1 : q.re * (p.re * q.re) = p.re * (q.re * q.re) := by
          rw [← Int.mul_assoc, Int.mul_comm q.re p.re, Int.mul_assoc]
        have t2 : q.re * ((D : Int) * (p.im * q.im)) = (D : Int) * (q.im * (p.im * q.re)) := by
          rw [← Int.mul_assoc, Int.mul_comm q.re D, Int.mul_assoc D q.re (p.im * q.im),
              Int.mul_comm q.re (p.im * q.im), Int.mul_assoc p.im q.im q.re,
              Int.mul_comm p.im (q.im * q.re), Int.mul_assoc q.im q.re p.im, Int.mul_comm q.re p.im]
        have t3 : (D : Int) * (q.im * (p.re * q.im)) = p.re * ((D : Int) * (q.im * q.im)) := by
          rw [← Int.mul_assoc q.im p.re q.im, Int.mul_comm q.im p.re, Int.mul_assoc p.re q.im q.im,
              ← Int.mul_assoc, Int.mul_comm (D : Int) p.re, Int.mul_assoc]
        rw [t1, t2, t3]; omega
      have hneg1 : q.re * (mul p q).re ≤ 0 := by
        have := Int.mul_nonneg hc (by omega : 0 ≤ -(mul p q).re)
        rw [Int.mul_neg] at this; omega
      have hneg2 : 0 < (D : Int) * (q.im * (mul p q).im) :=
        Int.mul_pos hD (Int.mul_pos_of_neg_of_neg hd (by omega))
      have hpos : 0 ≤ p.re * (q.re * q.re - (D : Int) * (q.im * q.im)) :=
        Int.mul_nonneg ha (by omega)
      omega
  have case13 : ∀ (p q : QuadInt D), 0 ≤ p.re → 0 ≤ p.im → q.re < 0 → 0 ≤ q.im →
      q.re * q.re ≤ (D : Int) * (q.im * q.im) → nonneg (mul p q) := by
    intro p q ha hb hc hd hcd
    have hn : (mul p q).re * (mul p q).re - (D : Int) * ((mul p q).im * (mul p q).im) =
        (p.re * p.re - (D : Int) * (p.im * p.im)) * (q.re * q.re - (D : Int) * (q.im * q.im)) :=
      norm_mul p q
    have hq_neg : q.re * q.re - (D : Int) * (q.im * q.im) < 0 := by
      by_cases h0 : q.re * q.re = (D : Int) * (q.im * q.im)
      · have ⟨hqre, _⟩ := no_int_sq_ratio hns h0; omega
      · omega
    have hqd_pos : 0 < q.im * q.im := by
      have h1 : 0 < q.re * q.re := Int.mul_pos_of_neg_of_neg hc hc
      have h2 : 0 < (D : Int) * (q.im * q.im) := by omega
      have hqim_pos : 0 < q.im := by
        by_cases h0 : q.im = 0
        · rw [h0] at h2; omega
        · omega
      exact Int.mul_pos hqim_pos hqim_pos
    by_cases hre : 0 ≤ (mul p q).re <;> by_cases him : 0 ≤ (mul p q).im
    · exact Or.inl ⟨hre, him⟩
    · refine Or.inr (Or.inl ⟨hre, by omega, ?_⟩)
      have had_lt : p.re * q.im < p.im * (-q.re) := by
        unfold mul at him; dsimp only at him
        have : p.im * q.re = -(p.im * (-q.re)) := by rw [Int.mul_neg, Int.neg_neg]
        omega
      have hsq : (p.re * q.im) * (p.re * q.im) ≤ (p.im * (-q.re)) * (p.im * (-q.re)) :=
        int_sq_le_sq (Int.mul_nonneg ha hd) (by omega)
      rw [int_mul_sq p.re q.im, int_mul_sq p.im (-q.re), Int.neg_mul_neg] at hsq
      have h1 : (p.re * p.re) * (q.im * q.im) ≤ ((D : Int) * (p.im * p.im)) * (q.im * q.im) := by
        have hstep := Int.mul_le_mul_of_nonneg_left hcd (Int.mul_nonneg hb hb)
        have hre1 : (p.im * p.im) * ((D : Int) * (q.im * q.im)) =
            ((D : Int) * (p.im * p.im)) * (q.im * q.im) := by
          rw [← Int.mul_assoc, Int.mul_comm (p.im * p.im) D, Int.mul_assoc]
        omega
      have h2 := Int.le_of_mul_le_mul_right h1 hqd_pos
      have hmul_nn : 0 ≤ (p.re * p.re - (D : Int) * (p.im * p.im)) *
          (q.re * q.re - (D : Int) * (q.im * q.im)) := by
        have := Int.mul_nonneg (by omega : 0 ≤ -(p.re * p.re - (D : Int) * (p.im * p.im)))
          (by omega : 0 ≤ -(q.re * q.re - (D : Int) * (q.im * q.im)))
        rw [Int.neg_mul_neg] at this; exact this
      omega
    · refine Or.inr (Or.inr ⟨by omega, him, ?_⟩)
      have hbd_lt : (D : Int) * (p.im * q.im) < p.re * (-q.re) := by
        unfold mul at hre; dsimp only at hre
        have : p.re * q.re = -(p.re * (-q.re)) := by rw [Int.mul_neg, Int.neg_neg]
        omega
      have hsq : ((D : Int) * (p.im * q.im)) * ((D : Int) * (p.im * q.im)) ≤
          (p.re * (-q.re)) * (p.re * (-q.re)) :=
        int_sq_le_sq (Int.mul_nonneg (by omega) (Int.mul_nonneg hb hd)) (by omega)
      rw [int_mul_sq_n (D : Int) p.im q.im, int_mul_sq p.re (-q.re), Int.neg_mul_neg] at hsq
      have h1 : ((D : Int) * (p.im * p.im)) * ((D : Int) * (q.im * q.im)) ≤
          (p.re * p.re) * ((D : Int) * (q.im * q.im)) :=
        Int.le_trans hsq (Int.mul_le_mul_of_nonneg_left hcd (Int.mul_nonneg ha ha))
      have h2 := Int.le_of_mul_le_mul_right h1 (Int.mul_pos hD hqd_pos)
      have hmul_np : (p.re * p.re - (D : Int) * (p.im * p.im)) *
          (q.re * q.re - (D : Int) * (q.im * q.im)) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ p.re * p.re - (D : Int) * (p.im * p.im))
          (by omega : 0 ≤ -(q.re * q.re - (D : Int) * (q.im * q.im)))
        rw [Int.mul_neg] at this; omega
      omega
    · have hcomb : q.im * (mul p q).re - q.re * (mul p q).im =
          p.im * ((D : Int) * (q.im * q.im) - q.re * q.re) := by
        unfold mul; dsimp only
        rw [Int.mul_add, Int.mul_add, Int.mul_sub]
        have t1 : q.im * (p.re * q.re) = q.re * (p.re * q.im) := by
          rw [← Int.mul_assoc, Int.mul_comm q.im p.re, Int.mul_assoc p.re q.im q.re,
              Int.mul_comm q.im q.re, ← Int.mul_assoc, Int.mul_comm p.re q.re, Int.mul_assoc]
        have t2 : q.im * ((D : Int) * (p.im * q.im)) = p.im * ((D : Int) * (q.im * q.im)) := by
          rw [← Int.mul_assoc, Int.mul_comm q.im D, Int.mul_assoc D q.im (p.im * q.im),
              ← Int.mul_assoc q.im p.im q.im, Int.mul_comm q.im p.im, Int.mul_assoc p.im q.im q.im,
              ← Int.mul_assoc, Int.mul_comm (D : Int) p.im, Int.mul_assoc]
        have t3 : q.re * (p.im * q.re) = p.im * (q.re * q.re) := by
          rw [← Int.mul_assoc, Int.mul_comm q.re p.im, Int.mul_assoc]
        rw [t1, t2, t3]; omega
      have hneg1 : q.im * (mul p q).re ≤ 0 := by
        have := Int.mul_nonneg hd (by omega : 0 ≤ -(mul p q).re)
        rw [Int.mul_neg] at this; omega
      have hneg2 : 0 < q.re * (mul p q).im := Int.mul_pos_of_neg_of_neg hc (by omega)
      have hpos : 0 ≤ p.im * ((D : Int) * (q.im * q.im) - q.re * q.re) :=
        Int.mul_nonneg hb (by omega)
      omega
  have mul_comm' : mul x y = mul y x := by
    apply ext <;> simp [mul, Int.mul_comm, Int.add_comm]
  unfold nonneg at hx hy
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩ <;>
  rcases hy with ⟨hc, hd⟩ | ⟨hc, hd, hcd⟩ | ⟨hc, hd, hcd⟩
  · exact Or.inl ⟨Int.add_nonneg (Int.mul_nonneg ha hc) (Int.mul_nonneg (by omega) (Int.mul_nonneg hb hd)),
      Int.add_nonneg (Int.mul_nonneg ha hd) (Int.mul_nonneg hb hc)⟩
  · exact case12 x y ha hb hc hd hcd
  · exact case13 x y ha hb hc hd hcd
  · rw [mul_comm']; exact case12 y x hc hd ha hb hab
  · have hre : 0 ≤ (mul x y).re :=
      Int.add_nonneg (Int.mul_nonneg ha hc)
        (Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos_of_neg_of_neg hb hd)))
    have ha_pos : 0 < x.re := pos_of_nonneg_of_sq_pos ha
      (Int.lt_of_lt_of_le (Int.mul_pos hD (Int.mul_pos_of_neg_of_neg hb hb)) hab)
    have hc_pos : 0 < y.re := pos_of_nonneg_of_sq_pos hc
      (Int.lt_of_lt_of_le (Int.mul_pos hD (Int.mul_pos_of_neg_of_neg hd hd)) hcd)
    have him : (mul x y).im < 0 := by
      unfold mul; dsimp only
      have t1 : x.re * y.im < 0 := Int.mul_neg_of_pos_of_neg ha_pos hd
      have t2 : x.im * y.re < 0 := Int.mul_neg_of_neg_of_pos hb hc_pos
      omega
    have hnn := Int.mul_nonneg (by omega : 0 ≤ x.re * x.re - (D : Int) * (x.im * x.im))
      (by omega : 0 ≤ y.re * y.re - (D : Int) * (y.im * y.im))
    exact Or.inr (Or.inl ⟨hre, him, by omega⟩)
  · have ha_pos : 0 < x.re := pos_of_nonneg_of_sq_pos ha
      (Int.lt_of_lt_of_le (Int.mul_pos hD (Int.mul_pos_of_neg_of_neg hb hb)) hab)
    have hd_pos : 0 < y.im := by
      have h1 : 0 < y.re * y.re := Int.mul_pos_of_neg_of_neg hc hc
      have h2 : 0 < (D : Int) * (y.im * y.im) := by omega
      have hsq : 0 < y.im * y.im := by
        by_cases h0 : y.im = 0; · rw [h0] at h2; omega
        · exact Int.mul_pos (by omega) (by omega)
      exact pos_of_nonneg_of_sq_pos hd hsq
    have hre : (mul x y).re < 0 := by
      unfold mul; dsimp only
      have t1 : x.re * y.re < 0 := Int.mul_neg_of_pos_of_neg ha_pos hc
      have t2 : (D : Int) * (x.im * y.im) < 0 := Int.mul_neg_of_pos_of_neg hD (Int.mul_neg_of_neg_of_pos hb hd_pos)
      omega
    have him : 0 ≤ (mul x y).im := by
      unfold mul; dsimp only
      exact Int.add_nonneg (Int.mul_nonneg ha hd) (Int.le_of_lt (Int.mul_pos_of_neg_of_neg hb hc))
    have hnp : (x.re * x.re - (D : Int) * (x.im * x.im)) *
        (y.re * y.re - (D : Int) * (y.im * y.im)) ≤ 0 := by
      have := Int.mul_nonneg (by omega : 0 ≤ x.re * x.re - (D : Int) * (x.im * x.im))
        (by omega : 0 ≤ -(y.re * y.re - (D : Int) * (y.im * y.im)))
      rw [Int.mul_neg] at this; omega
    exact Or.inr (Or.inr ⟨hre, him, by omega⟩)
  · rw [mul_comm']; exact case13 y x hc hd ha hb hab
  · rw [mul_comm']
    have hc_pos : 0 < y.re := pos_of_nonneg_of_sq_pos hc
      (Int.lt_of_lt_of_le (Int.mul_pos hD (Int.mul_pos_of_neg_of_neg hd hd)) hcd)
    have hb_pos : 0 < x.im := by
      have h1 : 0 < x.re * x.re := Int.mul_pos_of_neg_of_neg ha ha
      have h2 : 0 < (D : Int) * (x.im * x.im) := by omega
      have hsq : 0 < x.im * x.im := by
        by_cases h0 : x.im = 0; · rw [h0] at h2; omega
        · exact Int.mul_pos (by omega) (by omega)
      exact pos_of_nonneg_of_sq_pos hb hsq
    have hre : (mul y x).re < 0 := by
      unfold mul; dsimp only
      have t1 : y.re * x.re < 0 := Int.mul_neg_of_pos_of_neg hc_pos ha
      have t2 : (D : Int) * (y.im * x.im) < 0 := Int.mul_neg_of_pos_of_neg hD (Int.mul_neg_of_neg_of_pos hd hb_pos)
      omega
    have him : 0 ≤ (mul y x).im := by
      unfold mul; dsimp only
      exact Int.add_nonneg (Int.mul_nonneg hc hb) (Int.le_of_lt (Int.mul_pos_of_neg_of_neg hd ha))
    have hnorm' : (mul y x).re * (mul y x).re - (D : Int) * ((mul y x).im * (mul y x).im) =
        (y.re * y.re - (D : Int) * (y.im * y.im)) * (x.re * x.re - (D : Int) * (x.im * x.im)) :=
      norm_mul y x
    have hnp : (y.re * y.re - (D : Int) * (y.im * y.im)) *
        (x.re * x.re - (D : Int) * (x.im * x.im)) ≤ 0 := by
      have := Int.mul_nonneg (by omega : 0 ≤ y.re * y.re - (D : Int) * (y.im * y.im))
        (by omega : 0 ≤ -(x.re * x.re - (D : Int) * (x.im * x.im)))
      rw [Int.mul_neg] at this; omega
    exact Or.inr (Or.inr ⟨hre, him, by omega⟩)
  · have hb_pos : 0 < x.im := by
      have h1 : 0 < x.re * x.re := Int.mul_pos_of_neg_of_neg ha ha
      have h2 : 0 < (D : Int) * (x.im * x.im) := by omega
      have hsq : 0 < x.im * x.im := by
        by_cases h0 : x.im = 0; · rw [h0] at h2; omega
        · exact Int.mul_pos (by omega) (by omega)
      exact pos_of_nonneg_of_sq_pos hb hsq
    have hd_pos : 0 < y.im := by
      have h1 : 0 < y.re * y.re := Int.mul_pos_of_neg_of_neg hc hc
      have h2 : 0 < (D : Int) * (y.im * y.im) := by omega
      have hsq : 0 < y.im * y.im := by
        by_cases h0 : y.im = 0; · rw [h0] at h2; omega
        · exact Int.mul_pos (by omega) (by omega)
      exact pos_of_nonneg_of_sq_pos hd hsq
    have hre : 0 ≤ (mul x y).re :=
      Int.add_nonneg (Int.le_of_lt (Int.mul_pos_of_neg_of_neg ha hc))
        (Int.mul_nonneg (by omega) (Int.mul_nonneg hb hd))
    have him : (mul x y).im < 0 := by
      unfold mul; dsimp only
      have t1 : x.re * y.im < 0 := Int.mul_neg_of_neg_of_pos ha hd_pos
      have t2 : x.im * y.re < 0 := Int.mul_neg_of_pos_of_neg hb_pos hc
      omega
    have hnn : 0 ≤ (x.re * x.re - (D : Int) * (x.im * x.im)) *
        (y.re * y.re - (D : Int) * (y.im * y.im)) := by
      have := Int.mul_nonneg (by omega : 0 ≤ -(x.re * x.re - (D : Int) * (x.im * x.im)))
        (by omega : 0 ≤ -(y.re * y.re - (D : Int) * (y.im * y.im)))
      rw [Int.neg_mul_neg] at this; exact this
    exact Or.inr (Or.inl ⟨hre, him, by omega⟩)

/-- Full constructive `OrdDom (QuadInt D)` instance for every non-square `D : Nat`. -/
@[instance_reducible]
def instOrdDom (hns : ∀ m : Nat, m * m ≠ D) : OrdDom (QuadInt D) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  le := fun x y => nonneg (add y (neg x))
  decEq := inferInstance
  decLe := fun x y => inferInstanceAs (Decidable (nonneg (add y (neg x))))
  add_assoc := fun a b c => ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm := fun a b => ext (Int.add_comm _ _) (Int.add_comm _ _)
  zero_add := fun a => ext (Int.zero_add _) (Int.zero_add _)
  add_left_neg := fun a => ext (Int.add_left_neg _) (Int.add_left_neg _)
  mul_assoc := fun a b c => by
    apply ext <;> simp only [mul]
    · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      have t2 : (D : Int) * (a.re * (b.im * c.im)) = a.re * ((D : Int) * (b.im * c.im)) := by
        rw [← Int.mul_assoc, Int.mul_comm (D : Int) a.re, Int.mul_assoc]
      rw [t2]; omega
    · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add,
          Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      have t1 : (D : Int) * (a.im * (b.im * c.im)) = a.im * ((D : Int) * (b.im * c.im)) := by
        rw [← Int.mul_assoc, Int.mul_comm (D : Int) a.im, Int.mul_assoc]
      rw [t1]; omega
  mul_comm := fun a b => by
    apply ext <;> simp only [mul]
    · rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]
    · rw [Int.mul_comm a.re b.im, Int.mul_comm a.im b.re, Int.add_comm]
  one_mul := fun a => by
    apply ext <;> simp [one, mul]
  left_distrib := fun a b c => by
    apply ext <;> simp only [mul, add]
    · rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
    · rw [Int.mul_add, Int.mul_add]; omega
  zero_ne_one := by
    intro h
    have := congrArg QuadInt.re h
    simp [zero, one] at this
  mul_eq_zero := fun a b h => by
    have hn : norm a * norm b = 0 := by
      rw [← norm_mul, h]; simp [norm, zero]
    rcases Int.mul_eq_zero.mp hn with ha | hb
    · have ha' : a.re * a.re = (D : Int) * (a.im * a.im) := by unfold norm at ha; omega
      have ⟨h1, h2⟩ := no_int_sq_ratio hns ha'
      exact Or.inl (ext h1 h2)
    · have hb' : b.re * b.re = (D : Int) * (b.im * b.im) := by unfold norm at hb; omega
      have ⟨h1, h2⟩ := no_int_sq_ratio hns hb'
      exact Or.inr (ext h1 h2)
  le_refl := fun a => by
    have h : add a (neg a) = zero := ext (Int.add_right_neg _) (Int.add_right_neg _)
    rw [h]; exact Or.inl ⟨Int.le_refl 0, Int.le_refl 0⟩
  le_trans := fun a b c h1 h2 => by
    have hadd := nonneg_add hns h1 h2
    have heq : add (add b (neg a)) (add c (neg b)) = add c (neg a) := by
      apply ext <;> simp [add, neg] <;> omega
    rw [heq] at hadd
    exact hadd
  le_antisymm := fun a b h1 h2 => by
    have h2' : nonneg (neg (add b (neg a))) := by
      have heq : neg (add b (neg a)) = add a (neg b) := by
        apply ext <;> simp [add, neg] <;> omega
      rw [heq]; exact h2
    have h0 := nonneg_antisymm hns h1 h2'
    have hre := congrArg QuadInt.re h0
    have him := congrArg QuadInt.im h0
    simp [add, neg, zero] at hre him
    exact ext (by omega) (by omega)
  le_total := fun a b => by
    rcases nonneg_total (add b (neg a)) with h | h
    · exact Or.inl h
    · have heq : neg (add b (neg a)) = add a (neg b) := by
        apply ext <;> simp [add, neg] <;> omega
      rw [heq] at h
      exact Or.inr h
  add_le_add_left := fun a b c h => by
    have heq : add (add c b) (neg (add c a)) = add b (neg a) := by
      apply ext <;> simp [add, neg] <;> omega
    rw [heq]; exact h
  mul_nonneg := fun a b ha hb => by
    have ha' : nonneg a := by
      have heq : add a (neg zero) = a := by apply ext <;> simp [add, neg, zero]
      rw [heq] at ha; exact ha
    have hb' : nonneg b := by
      have heq : add b (neg zero) = b := by apply ext <;> simp [add, neg, zero]
      rw [heq] at hb; exact hb
    have hprod := nonneg_mul hns ha' hb'
    have heq : add (mul a b) (neg zero) = mul a b := by apply ext <;> simp [add, neg, zero]
    rw [heq]; exact hprod

theorem ofNat_eq (hns : ∀ m : Nat, m * m ≠ D) (n : Nat) :
    @OrdDom.ofNat (QuadInt D) (instOrdDom hns) n = ⟨(n : Int), 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change add (@OrdDom.ofNat (QuadInt D) (instOrdDom hns) n) one = ⟨((n + 1 : Nat) : Int), 0⟩
    rw [ih]
    apply ext <;> simp [add, one] <;> omega

theorem sqrtD_nonneg (hns : ∀ m : Nat, m * m ≠ D) :
    @OrdDom.le (QuadInt D) (instOrdDom hns) zero sqrtD := by
  show nonneg (add (D := D) sqrtD (neg zero))
  have heq : add (D := D) sqrtD (neg zero) = sqrtD := by apply ext <;> simp [add, neg, zero]
  rw [heq]
  exact Or.inl ⟨Int.le_refl 0, by simp [sqrtD]⟩

theorem sqrtD_pos (hns : ∀ m : Nat, m * m ≠ D) :
    @OrdDom.lt (QuadInt D) (instOrdDom hns) zero sqrtD := by
  refine ⟨sqrtD_nonneg hns, ?_⟩
  intro h
  have := congrArg QuadInt.im h
  simp [zero, sqrtD] at this

end QuadInt

/-- Uniform constructive square-root elimination:
    To prove a proposition `P` from the existence of an `OrdDom R` containing
    a nonnegative `lam : R` with `lam * lam = ofNat D` (and `0 < lam` when `0 < D`),
    it suffices to prove `P` polymorphically over any `(R : Type) [OrdDom R]`. -/
theorem with_ordDom_sqrt (D : Nat) (P : Prop)
    (h : ∀ (R : Type) [OrdDom R] (lam : R),
      OrdDom.le OrdDom.zero lam →
      OrdDom.mul lam lam = OrdDom.ofNat D →
      (0 < D → OrdDom.lt OrdDom.zero lam) → P) : P := by
  by_cases hsq : isqrt D * isqrt D = D
  · let m := isqrt D
    refine h Int (m : Int) (Int.natCast_nonneg m) ?_ ?_
    · change (m : Int) * (m : Int) = @OrdDom.ofNat Int instOrdDomInt D
      have hofNat : ∀ k : Nat, @OrdDom.ofNat Int instOrdDomInt k = (k : Int) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          change @OrdDom.ofNat Int instOrdDomInt k + 1 = ((k + 1 : Nat) : Int)
          rw [ih]; omega
      rw [hofNat D, ← hsq]; rfl
    · intro hD
      refine ⟨Int.natCast_nonneg m, ?_⟩
      intro hm0
      have hm0' : (0 : Int) = (isqrt D : Int) := hm0
      have hm : isqrt D = 0 := by omega
      rw [hm, Nat.zero_mul] at hsq
      omega
  · have hns : ∀ m : Nat, m * m ≠ D := by
      intro m hm
      exact hsq ((isSquare_iff D).mp ⟨m, hm⟩)
    letI : OrdDom (QuadInt D) := QuadInt.instOrdDom hns
    refine h (QuadInt D) QuadInt.sqrtD (QuadInt.sqrtD_nonneg hns) ?_ ?_
    · rw [QuadInt.ofNat_eq hns D]
      exact QuadInt.sqrtD_sq
    · intro _
      exact QuadInt.sqrtD_pos hns

end SignedInterlacing
