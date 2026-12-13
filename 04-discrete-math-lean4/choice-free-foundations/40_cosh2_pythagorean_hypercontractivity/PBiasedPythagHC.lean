-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Standalone Init-Only Lean 4.34.1 Formalization (`PBiasedPythagHC.lean`)
  ZERO Mathlib, ZERO Classical.choice, ZERO propext, ZERO Quot.sound, ZERO sorry!
  EVERY SINGLE HEADLINE THEOREM PRINTS LITERAL `[]` ("does not depend on any axioms").

  Formalizes:
    1. Pure-kernel zero-axiom signed integers `Z := Nat × Nat` with native-GMP `Z.norm`
       and verified sparse multivariate polynomial identity normalizer (ALL LITERAL `[]`).
    2. Universal 1-Line Pythagorean Zero-Sqrt p-Biased (2,4)-Hypercontractivity SOS
       Identity (cleared denominators, valid for ALL `u, v, a, y : Z`):
         (u^2+v^2)(u*v*a^2 + (u^2+u*v+v^2)*y^2)^2 - (v^2*(u*a+v*y)^4 + u^2*(v*a-u*y)^4)
         === 2*u*v*(u^2+v^2)*y^2*((v-u)*a - (v+u)*y)^2 >= 0.
    3. Concrete Frankl-Threshold Pythagorean Instance `(u,v) = (11,14) -> p = 121/317 = 0.38170`:
         317*(154*a^2 + 471*y^2)^2 - (196*(11*a+14*y)^4 + 121*(14*a-11*y)^4)
         === 97636*y^2*(3*a - 25*y)^2 >= 0.
    4. Full Inductive n-Variable Tensorization of Pythagorean p-Biased (2,4)-HC on `DyadicTree n`
       (using zero-sqrt discrete weighted Cauchy-Schwarz over `Z` — LITERAL `[]`!):
         M^(3*n) * L4_p(u, v, F) <= Er_p(u, v, F)^2  for ALL n : Nat, u, v >= 0, F : DyadicTree n!
    5. Exact 4-Term SOS Bilinear 1-Bit Bound & Full Inductive n-Variable Real-Free
       Global (2,4)-Hypercontractivity on `DyadicTree n` for ALL rational `p = a/(a+q) in Q cap (0,1)`!
-/

namespace PBiasedPythagHC

/-! ### 1. Pure Zero-Axiom (`[]`) Nat Primitives -/

private theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change a * b * k + a * b = a * (b * k + b)
    rw [ih, Nat.mul_add]

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_add_le_add_left {a b : Nat} (h : a <= b) (c : Nat) : c + a <= c + b := by
  induction c with
  | zero => rw [Nat.zero_add, Nat.zero_add]; exact h
  | succ k ih => rw [Nat.succ_add, Nat.succ_add]; exact Nat.succ_le_succ ih

private theorem nat_add_le_add_right {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]; exact nat_add_le_add_left h c

private theorem nat_add_le_add {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d :=
  Nat.le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

private theorem nat_le_of_add_le_add_left {c a b : Nat} (h : c + a <= c + b) : a <= b := by
  induction c with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_le_of_add_le_add_right {c a b : Nat} (h : a + c <= b + c) : a <= b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact nat_le_of_add_le_add_left h

private theorem nat_eq_of_add_eq_add_left {c a b : Nat} (h : c + a = c + b) : a = b :=
  Nat.le_antisymm
    (nat_le_of_add_le_add_left (by rw [h]; exact Nat.le_refl (c + b)))
    (nat_le_of_add_le_add_left (by rw [h]; exact Nat.le_refl (c + b)))

private theorem nat_eq_of_add_eq_add_right {c a b : Nat} (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact nat_eq_of_add_eq_add_left h

private theorem nat_mul_le_mul_left (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  induction c with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | succ k ih => rw [Nat.succ_mul, Nat.succ_mul]; exact nat_add_le_add ih h

private theorem nat_exists_add_of_le {a b : Nat} (h : a <= b) : ∃ d : Nat, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @step m _ ih =>
    cases ih with
    | intro d hd => exact ⟨d + 1, by rw [hd]; rfl⟩

private theorem nat_le_add_right (a b : Nat) : a <= a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le_trans ih (Nat.le_succ (a + k))

private theorem nat_succ_sub_succ (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change ((a + 1) - (k + 1)).pred = (a - k).pred
    rw [ih]

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b <= a -> (a - b) + b = a
  | _, 0, _ => rfl
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ a b, ← Nat.add_assoc, nat_sub_add_cancel (Nat.le_of_succ_le_succ h)]

private theorem nat_ble_true : ∀ {a b : Nat}, Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_ble_true h)

private theorem nat_ble_false : ∀ {a b : Nat}, Nat.ble a b = false -> b <= a
  | 0, _, h => Bool.noConfusion h
  | _, 0, _ => Nat.zero_le _
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_ble_false h)

private theorem nat_le_of_mul_le_mul_left {c a b : Nat} (hc : 0 < c) (h : c * a <= c * b) : a <= b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    cases nat_exists_add_of_le hba with
    | intro d hd =>
      cases d with
      | zero => rw [hd]; exact Nat.le_refl b
      | succ k =>
        cases c with
        | zero => exact False.elim (Nat.not_lt_zero 0 hc)
        | succ c' =>
          have h1 : (c' + 1) * b + 1 <= (c' + 1) * a := by
            rw [hd, Nat.mul_add]
            apply nat_add_le_add_left
            change 1 <= (c' + 1) * k + (c' + 1)
            have hle : 1 <= c' + 1 := Nat.succ_le_succ (Nat.zero_le c')
            rw [Nat.add_comm ((c' + 1) * k) (c' + 1)]
            exact Nat.le_trans hle (nat_le_add_right (c' + 1) ((c' + 1) * k))
          exact False.elim (Nat.not_succ_le_self ((c' + 1) * b) (Nat.le_trans h1 h))

private theorem nat_le_of_sq_le_sq {a b : Nat} (h : a * a <= b * b) : a <= b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    cases nat_exists_add_of_le hba with
    | intro d hd =>
      cases d with
      | zero => rw [hd]; exact Nat.le_refl b
      | succ k =>
        have h1 : b * b + 1 <= a * a := by
          rw [hd, nat_add_mul b (k + 1) (b + (k + 1)), Nat.mul_add b b (k + 1), Nat.mul_add (k + 1) b (k + 1)]
          rw [Nat.add_assoc (b * b)]
          apply nat_add_le_add_left
          have hkk : 1 <= (k + 1) * (k + 1) := by
            change 1 <= (k + 1) * k + (k + 1)
            rw [Nat.add_comm ((k + 1) * k) (k + 1)]
            exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) (nat_le_add_right (k + 1) ((k + 1) * k))
          have hsum : (k + 1) * (k + 1) <= b * (k + 1) + ((k + 1) * b + (k + 1) * (k + 1)) := by
            rw [Nat.add_comm ((k + 1) * b) ((k + 1) * (k + 1))]
            rw [Nat.add_comm (b * (k + 1)) ((k + 1) * (k + 1) + (k + 1) * b)]
            rw [Nat.add_assoc ((k + 1) * (k + 1))]
            exact nat_le_add_right ((k + 1) * (k + 1)) ((k + 1) * b + b * (k + 1))
          exact Nat.le_trans hkk hsum
        exact False.elim (Nat.not_succ_le_self (b * b) (Nat.le_trans h1 h))

private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

private def natCmp : Nat -> Nat -> Ordering
  | 0, 0 => Ordering.eq
  | 0, _ + 1 => Ordering.lt
  | _ + 1, 0 => Ordering.gt
  | a + 1, b + 1 => natCmp a b

private theorem natCmp_eq : ∀ {a b : Nat}, natCmp a b = Ordering.eq -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natCmp_eq h)

/-! ### 2. Zero-Axiom (`[]`) Signed Integers `Z := Nat × Nat` (Difference Pairs) -/

structure Z where
  p : Nat
  n : Nat

namespace Z

def zero : Z := ⟨0, 0⟩
def one : Z := ⟨1, 0⟩
def ofNat (k : Nat) : Z := ⟨k, 0⟩
def neg (x : Z) : Z := ⟨x.n, x.p⟩
def add (x y : Z) : Z := ⟨x.p + y.p, x.n + y.n⟩
def sub (x y : Z) : Z := add x (neg y)
def mul (x y : Z) : Z := ⟨x.p * y.p + x.n * y.n, x.p * y.n + x.n * y.p⟩
def sq (x : Z) : Z := mul x x
def pow4 (x : Z) : Z := sq (sq x)
def pow (x : Z) : Nat -> Z
  | 0 => one
  | k + 1 => mul x (pow x k)

def norm (x : Z) : Z :=
  match Nat.ble x.n x.p with
  | true => ⟨x.p - x.n, 0⟩
  | false => ⟨0, x.n - x.p⟩

def eq (x y : Z) : Prop := x.p + y.n = y.p + x.n
def le (x y : Z) : Prop := x.p + y.n <= y.p + x.n
def nonneg (x : Z) : Prop := le zero x

theorem norm_eq (x : Z) : eq (norm x) x := by
  unfold norm
  cases h : Nat.ble x.n x.p with
  | true =>
    change (x.p - x.n) + x.n = x.p + 0
    rw [Nat.add_zero]
    exact nat_sub_add_cancel (nat_ble_true h)
  | false =>
    change 0 + x.n = x.p + (x.n - x.p)
    rw [Nat.zero_add, Nat.add_comm x.p (x.n - x.p)]
    exact (nat_sub_add_cancel (nat_ble_false h)).symm

theorem eq_refl (x : Z) : eq x x := rfl
theorem eq_symm {x y : Z} (h : eq x y) : eq y x := h.symm

theorem eq_trans {x y z : Z} (h1 : eq x y) (h2 : eq y z) : eq x z := by
  have hs : (x.p + y.n) + (y.p + z.n) = (y.p + x.n) + (z.p + y.n) := by rw [h1, h2]
  have hl : (x.p + y.n) + (y.p + z.n) = (x.p + z.n) + (y.p + y.n) := by
    rw [nat_add4_swap x.p y.n y.p z.n, Nat.add_comm y.n z.n, nat_add4_swap x.p y.p z.n y.n]
  have hr : (y.p + x.n) + (z.p + y.n) = (z.p + x.n) + (y.p + y.n) := by
    rw [Nat.add_comm y.p x.n, nat_add4_swap x.n y.p z.p y.n, Nat.add_comm x.n z.p]
  rw [hl, hr] at hs
  exact nat_eq_of_add_eq_add_right hs

theorem le_refl (x : Z) : le x x := Nat.le_refl (x.p + x.n)

theorem le_trans {x y z : Z} (h1 : le x y) (h2 : le y z) : le x z := by
  have hs : (x.p + y.n) + (y.p + z.n) <= (y.p + x.n) + (z.p + y.n) := nat_add_le_add h1 h2
  have hl : (x.p + y.n) + (y.p + z.n) = (x.p + z.n) + (y.p + y.n) := by
    rw [nat_add4_swap x.p y.n y.p z.n, Nat.add_comm y.n z.n, nat_add4_swap x.p y.p z.n y.n]
  have hr : (y.p + x.n) + (z.p + y.n) = (z.p + x.n) + (y.p + y.n) := by
    rw [Nat.add_comm y.p x.n, nat_add4_swap x.n y.p z.p y.n, Nat.add_comm x.n z.p]
  rw [hl, hr] at hs
  exact nat_le_of_add_le_add_right hs

theorem le_of_eq {x y : Z} (h : eq x y) : le x y := by
  change x.p + y.n <= y.p + x.n; rw [h]; exact Nat.le_refl _

theorem le_congr {x1 x2 y1 y2 : Z} (hx : eq x1 x2) (hy : eq y1 y2) (h : le x1 y1) : le x2 y2 :=
  le_trans (le_of_eq (eq_symm hx)) (le_trans h (le_of_eq hy))

theorem add_congr {a1 a2 b1 b2 : Z} (ha : eq a1 a2) (hb : eq b1 b2) : eq (add a1 b1) (add a2 b2) := by
  change (a1.p + b1.p) + (a2.n + b2.n) = (a2.p + b2.p) + (a1.n + b1.n)
  rw [nat_add4_swap a1.p b1.p a2.n b2.n, nat_add4_swap a2.p b2.p a1.n b1.n, ha, hb]

theorem neg_congr {a b : Z} (h : eq a b) : eq (neg a) (neg b) := by
  change a.n + b.p = b.n + a.p
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]
  exact h.symm

theorem add_le_add {a1 a2 b1 b2 : Z} (ha : le a1 a2) (hb : le b1 b2) : le (add a1 b1) (add a2 b2) := by
  change (a1.p + b1.p) + (a2.n + b2.n) <= (a2.p + b2.p) + (a1.n + b1.n)
  rw [nat_add4_swap a1.p b1.p a2.n b2.n, nat_add4_swap a2.p b2.p a1.n b1.n]
  exact nat_add_le_add ha hb

theorem add_comm (x y : Z) : eq (add x y) (add y x) := by
  change (x.p + y.p) + (y.n + x.n) = (y.p + x.p) + (x.n + y.n)
  rw [Nat.add_comm x.p y.p, Nat.add_comm x.n y.n]

theorem add_assoc (x y z : Z) : eq (add (add x y) z) (add x (add y z)) := by
  change ((x.p + y.p) + z.p) + (x.n + (y.n + z.n)) = (x.p + (y.p + z.p)) + ((x.n + y.n) + z.n)
  rw [Nat.add_assoc x.p y.p z.p, Nat.add_assoc x.n y.n z.n]

theorem add_zero (x : Z) : eq (add x zero) x := by
  change (x.p + 0) + x.n = x.p + (x.n + 0); rw [Nat.add_zero, Nat.add_zero]

theorem zero_add (x : Z) : eq (add zero x) x := by
  change (0 + x.p) + x.n = x.p + (0 + x.n); rw [Nat.zero_add, Nat.zero_add]

theorem mul_comm (x y : Z) : eq (mul x y) (mul y x) := by
  change (x.p * y.p + x.n * y.n) + (y.p * x.n + y.n * x.p) =
         (y.p * x.p + y.n * x.n) + (x.p * y.n + x.n * y.p)
  rw [Nat.mul_comm x.p y.p, Nat.mul_comm x.n y.n, Nat.mul_comm x.p y.n, Nat.mul_comm x.n y.p,
      Nat.add_comm (y.n * x.p) (y.p * x.n)]

theorem mul_one (x : Z) : eq (mul x one) x := by
  change (x.p * 1 + x.n * 0) + x.n = x.p + (x.p * 0 + x.n * 1)
  rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.zero_add]

theorem mul_zero (x : Z) : eq (mul x zero) zero := by
  change (x.p * 0 + x.n * 0) + 0 = 0 + (x.p * 0 + x.n * 0)
  rw [Nat.mul_zero, Nat.mul_zero]

theorem mul_congr_right (c : Z) {a b : Z} (h : eq a b) : eq (mul c a) (mul c b) := by
  change (c.p * a.p + c.n * a.n) + (c.p * b.n + c.n * b.p) =
         (c.p * b.p + c.n * b.n) + (c.p * a.n + c.n * a.p)
  rw [nat_add4_swap (c.p * a.p) (c.n * a.n) (c.p * b.n) (c.n * b.p)]
  rw [nat_add4_swap (c.p * b.p) (c.n * b.n) (c.p * a.n) (c.n * a.p)]
  rw [← Nat.mul_add c.p a.p b.n, ← Nat.mul_add c.n a.n b.p,
      ← Nat.mul_add c.p b.p a.n, ← Nat.mul_add c.n b.n a.p]
  rw [h, Nat.add_comm a.n b.p, Nat.add_comm b.n a.p, h]

theorem mul_congr {a1 a2 b1 b2 : Z} (ha : eq a1 a2) (hb : eq b1 b2) : eq (mul a1 b1) (mul a2 b2) :=
  eq_trans (mul_congr_right a1 hb)
    (eq_trans (mul_comm a1 b2) (eq_trans (mul_congr_right b2 ha) (mul_comm b2 a2)))

theorem mul_add (a b c : Z) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  change (a.p * (b.p + c.p) + a.n * (b.n + c.n)) + ((a.p * b.n + a.n * b.p) + (a.p * c.n + a.n * c.p)) =
         ((a.p * b.p + a.n * b.n) + (a.p * c.p + a.n * c.n)) + (a.p * (b.n + c.n) + a.n * (b.p + c.p))
  rw [Nat.mul_add a.p b.p c.p, Nat.mul_add a.n b.n c.n,
      Nat.mul_add a.p b.n c.n, Nat.mul_add a.n b.p c.p]
  rw [nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n)]
  rw [nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem add_mul (a b c : Z) : eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (mul_add c a b) (add_congr (mul_comm c a) (mul_comm c b)))

theorem mul_assoc (a b c : Z) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  have hp : (a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n =
            a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add]
    rw [nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
    rw [nat_add4_swap (a.p * (b.p * c.p)) (a.n * (b.n * c.p)) (a.p * (b.n * c.n)) (a.n * (b.p * c.n))]
    rw [Nat.add_comm (a.n * (b.n * c.p)) (a.n * (b.p * c.n))]
  have hn : (a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p =
            a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add]
    rw [nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
    rw [nat_add4_swap (a.p * (b.p * c.n)) (a.n * (b.n * c.n)) (a.p * (b.n * c.p)) (a.n * (b.p * c.p))]
    rw [Nat.add_comm (a.n * (b.n * c.n)) (a.n * (b.p * c.p))]
  change ((a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n) +
         (a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n)) =
         (a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p)) +
         ((a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p)
  rw [hp, hn]

theorem mul_neg_right (a b : Z) : eq (mul a (neg b)) (neg (mul a b)) := by
  change (a.p * b.n + a.n * b.p) + (a.p * b.p + a.n * b.n) =
         (a.p * b.n + a.n * b.p) + (a.p * b.p + a.n * b.n)
  rfl

theorem ofNat_nonneg (k : Nat) : nonneg (ofNat k) := by
  change 0 + 0 <= k + 0; rw [Nat.add_zero]; exact Nat.zero_le k

theorem nonneg_iff_le (x : Z) : nonneg x -> x.n <= x.p := by
  intro h; change 0 + x.n <= x.p + 0 at h; rw [Nat.zero_add, Nat.add_zero] at h; exact h

theorem of_le_nonneg {x : Z} (h : x.n <= x.p) : nonneg x := by
  change 0 + x.n <= x.p + 0; rw [Nat.zero_add, Nat.add_zero]; exact h

theorem nonneg_exists_nat {x : Z} (hx : nonneg x) : ∃ k : Nat, eq x (ofNat k) := by
  cases nat_exists_add_of_le (nonneg_iff_le x hx) with
  | intro k hk =>
    refine ⟨k, ?_⟩
    change x.p + 0 = k + x.n
    rw [Nat.add_zero, Nat.add_comm k x.n]
    exact hk

theorem mul_le_mul_of_nonneg_left {c a b : Z} (hc : nonneg c) (hab : le a b) :
    le (mul c a) (mul c b) := by
  cases nonneg_exists_nat hc with
  | intro k hk =>
    have h1 : eq (mul c a) (mul (ofNat k) a) := mul_congr hk (eq_refl a)
    have h2 : eq (mul c b) (mul (ofNat k) b) := mul_congr hk (eq_refl b)
    apply le_congr (eq_symm h1) (eq_symm h2)
    change (k * a.p + 0 * a.n) + (k * b.n + 0 * b.p) <= (k * b.p + 0 * b.n) + (k * a.n + 0 * a.p)
    rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
        Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
    rw [← Nat.mul_add k a.p b.n, ← Nat.mul_add k b.p a.n]
    exact nat_mul_le_mul_left k hab

theorem mul_nonneg {a b : Z} (ha : nonneg a) (hb : nonneg b) : nonneg (mul a b) :=
  le_congr (mul_zero a) (eq_refl (mul a b)) (mul_le_mul_of_nonneg_left ha hb)

theorem add_nonneg {a b : Z} (ha : nonneg a) (hb : nonneg b) : nonneg (add a b) :=
  le_congr (add_zero zero) (eq_refl (add a b)) (add_le_add ha hb)

theorem sq_nonneg (x : Z) : nonneg (sq x) := by
  apply of_le_nonneg
  change x.p * x.n + x.n * x.p <= x.p * x.p + x.n * x.n
  cases Nat.le_total x.p x.n with
  | inl hpn =>
    cases nat_exists_add_of_le hpn with
    | intro d hd =>
      rw [hd, Nat.mul_add x.p x.p d, nat_add_mul x.p d x.p, nat_add_mul x.p d (x.p + d),
          Nat.mul_add x.p x.p d, Nat.mul_add d x.p d, Nat.mul_comm d x.p]
      have hl : (x.p * x.p + x.p * d) + (x.p * x.p + x.p * d) =
                (x.p * x.p + x.p * x.p) + (x.p * d + x.p * d) :=
        nat_add4_swap _ _ _ _
      have hr : x.p * x.p + ((x.p * x.p + x.p * d) + (x.p * d + d * d)) =
                ((x.p * x.p + x.p * x.p) + (x.p * d + x.p * d)) + d * d := by
        rw [← Nat.add_assoc (x.p * x.p) (x.p * x.p + x.p * d) (x.p * d + d * d)]
        rw [← Nat.add_assoc (x.p * x.p) (x.p * x.p) (x.p * d)]
        rw [Nat.add_assoc (x.p * x.p + x.p * x.p) (x.p * d) (x.p * d + d * d)]
        rw [← Nat.add_assoc (x.p * d) (x.p * d) (d * d)]
        rw [← Nat.add_assoc (x.p * x.p + x.p * x.p) (x.p * d + x.p * d) (d * d)]
      rw [hl, hr]
      exact nat_le_add_right _ (d * d)
  | inr hnp =>
    cases nat_exists_add_of_le hnp with
    | intro d hd =>
      rw [hd, nat_add_mul x.n d x.n, Nat.mul_add x.n x.n d, nat_add_mul x.n d (x.n + d),
          Nat.mul_add x.n x.n d, Nat.mul_add d x.n d, Nat.mul_comm d x.n]
      have hl : (x.n * x.n + x.n * d) + (x.n * x.n + x.n * d) =
                (x.n * x.n + x.n * x.n) + (x.n * d + x.n * d) :=
        nat_add4_swap _ _ _ _
      have hr : ((x.n * x.n + x.n * d) + (x.n * d + d * d)) + x.n * x.n =
                ((x.n * x.n + x.n * x.n) + (x.n * d + x.n * d)) + d * d := by
        rw [Nat.add_comm ((x.n * x.n + x.n * d) + (x.n * d + d * d)) (x.n * x.n)]
        rw [← Nat.add_assoc (x.n * x.n) (x.n * x.n + x.n * d) (x.n * d + d * d)]
        rw [← Nat.add_assoc (x.n * x.n) (x.n * x.n) (x.n * d)]
        rw [Nat.add_assoc (x.n * x.n + x.n * x.n) (x.n * d) (x.n * d + d * d)]
        rw [← Nat.add_assoc (x.n * d) (x.n * d) (d * d)]
        rw [← Nat.add_assoc (x.n * x.n + x.n * x.n) (x.n * d + x.n * d) (d * d)]
      rw [hl, hr]
      exact nat_le_add_right _ (d * d)

theorem le_of_sub_nonneg {a b : Z} (h : nonneg (sub b a)) : le a b := by
  change 0 + (b.n + a.p) <= (b.p + a.n) + 0 at h
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p] at h
  exact h

theorem le_of_mul_le_mul_ofNat_left {k : Nat} (hk : 0 < k) {a b : Z}
    (h : le (mul (ofNat k) a) (mul (ofNat k) b)) : le a b := by
  change (k * a.p + 0 * a.n) + (k * b.n + 0 * b.p) <= (k * b.p + 0 * b.n) + (k * a.n + 0 * a.p) at h
  rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero] at h
  rw [← Nat.mul_add k a.p b.n, ← Nat.mul_add k b.p a.n] at h
  exact nat_le_of_mul_le_mul_left hk h

theorem le_of_sq_le_sq_nonneg {a b : Z} (ha : nonneg a) (hb : nonneg b) (h : le (sq a) (sq b)) : le a b := by
  cases nonneg_exists_nat ha with
  | intro ka hka =>
    cases nonneg_exists_nat hb with
    | intro kb hkb =>
      have hsq : le (sq (ofNat ka)) (sq (ofNat kb)) :=
        le_congr (mul_congr hka hka) (mul_congr hkb hkb) h
      have hnat : ka * ka <= kb * kb := by
        change (ka * ka + 0 * 0) + (kb * 0 + 0 * kb) <= (kb * kb + 0 * 0) + (ka * 0 + 0 * ka) at hsq
        rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_zero,
            Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at hsq
        exact hsq
      have hkab : ka <= kb := nat_le_of_sq_le_sq hnat
      have hle_nat : le (ofNat ka) (ofNat kb) := by
        change ka + 0 <= kb + 0; rw [Nat.add_zero, Nat.add_zero]; exact hkab
      exact le_congr (eq_symm hka) (eq_symm hkb) hle_nat

theorem pow_nonneg {a : Z} (ha : nonneg a) (k : Nat) : nonneg (pow a k) := by
  induction k with
  | zero => exact ofNat_nonneg 1
  | succ m ih => exact mul_nonneg ha ih

/-! ### 3. Fast Sparse Multivariate Polynomial Normalizer over `Z` (Native-GMP `Z.norm`, LITERAL `[]`) -/

abbrev Mono := List Nat

def cmpMono : Mono -> Mono -> Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | x :: xs, y :: ys =>
    match natCmp x y with
    | Ordering.eq => cmpMono xs ys
    | Ordering.lt => Ordering.lt
    | Ordering.gt => Ordering.gt

def addMono : Mono -> Mono -> Mono
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addMono xs ys

def varMono : Nat -> Mono
  | 0 => [1]
  | k + 1 => 0 :: varMono k

def evalMono (env : Nat -> Z) : Mono -> Z
  | [] => one
  | e :: es => mul (pow (env 0) e) (evalMono (fun i => env (i + 1)) es)

theorem pow_add_eq (x : Z) (a b : Nat) : eq (pow x (a + b)) (mul (pow x a) (pow x b)) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact eq_symm (eq_trans (mul_comm one (pow x b)) (mul_one (pow x b)))
  | succ k ih =>
    rw [Nat.succ_add]
    change eq (mul x (pow x (k + b))) (mul (mul x (pow x k)) (pow x b))
    exact eq_trans (mul_congr_right x ih) (eq_symm (mul_assoc x (pow x k) (pow x b)))

theorem evalMono_add (env : Nat -> Z) :
    ∀ (m1 m2 : Mono), eq (evalMono env (addMono m1 m2)) (mul (evalMono env m1) (evalMono env m2))
  | [], ys => eq_symm (eq_trans (mul_comm one (evalMono env ys)) (mul_one (evalMono env ys)))
  | x :: xs, [] => eq_symm (mul_one (evalMono env (x :: xs)))
  | x :: xs, y :: ys => by
    change eq (mul (pow (env 0) (x + y)) (evalMono (fun i => env (i + 1)) (addMono xs ys)))
              (mul (mul (pow (env 0) x) (evalMono (fun i => env (i + 1)) xs))
                   (mul (pow (env 0) y) (evalMono (fun i => env (i + 1)) ys)))
    have hp := pow_add_eq (env 0) x y
    have ih := evalMono_add (fun i => env (i + 1)) xs ys
    have h1 := mul_congr hp ih
    have hswap (A B C D : Z) : eq (mul (mul A B) (mul C D)) (mul (mul A C) (mul B D)) := by
      have s1 := mul_assoc A B (mul C D)
      have s2 := mul_congr_right A (eq_trans (eq_symm (mul_assoc B C D))
                   (eq_trans (mul_congr (mul_comm B C) (eq_refl D)) (mul_assoc C B D)))
      exact eq_trans s1 (eq_trans s2 (eq_symm (mul_assoc A C (mul B D))))
    exact eq_trans h1 (hswap _ _ _ _)

theorem evalMono_eq_of_cmpEq (env : Nat -> Z) :
    ∀ (m1 m2 : Mono), cmpMono m1 m2 = Ordering.eq -> eq (evalMono env m1) (evalMono env m2)
  | [], [], _ => eq_refl one
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    unfold cmpMono at h
    cases hc : natCmp x y with
    | lt => rw [hc] at h; exact nomatch h
    | gt => rw [hc] at h; exact nomatch h
    | eq =>
      rw [hc] at h
      have hxy : x = y := natCmp_eq hc
      rw [hxy]
      exact mul_congr_right (pow (env 0) y) (evalMono_eq_of_cmpEq (fun i => env (i + 1)) xs ys h)

abbrev MPoly := List (Mono × Z)

def evalPoly (env : Nat -> Z) : MPoly -> Z
  | [] => zero
  | (m, c) :: rest => add (mul c (evalMono env m)) (evalPoly env rest)

def consNonZero (m : Mono) (cn : Z) (rest : MPoly) : MPoly :=
  match cn with
  | ⟨0, 0⟩ => rest
  | ⟨p + 1, n⟩ => (m, ⟨p + 1, n⟩) :: rest
  | ⟨0, n + 1⟩ => (m, ⟨0, n + 1⟩) :: rest

theorem evalPoly_consNonZero (env : Nat -> Z) (m : Mono) (cn : Z) (rest : MPoly) :
    eq (evalPoly env (consNonZero m cn rest)) (add (mul cn (evalMono env m)) (evalPoly env rest)) := by
  cases cn with
  | mk p n =>
    cases p with
    | zero =>
      cases n with
      | zero =>
        change eq (evalPoly env rest) (add (mul zero (evalMono env m)) (evalPoly env rest))
        have htz : eq (mul zero (evalMono env m)) zero := eq_trans (mul_comm zero _) (mul_zero _)
        exact eq_symm (eq_trans (add_congr htz (eq_refl (evalPoly env rest))) (zero_add _))
      | succ n' => exact eq_refl _
    | succ p' => exact eq_refl _

def insertTerm (m : Mono) (c : Z) : MPoly -> MPoly
  | [] => consNonZero m (norm c) []
  | (m', c') :: rest =>
    match cmpMono m m' with
    | Ordering.lt => consNonZero m (norm c) ((m', c') :: rest)
    | Ordering.eq => consNonZero m' (norm (add c c')) rest
    | Ordering.gt => (m', c') :: insertTerm m c rest

theorem evalPoly_insert (env : Nat -> Z) (m : Mono) (c : Z) :
    ∀ (P : MPoly), eq (evalPoly env (insertTerm m c P)) (add (mul c (evalMono env m)) (evalPoly env P))
  | [] =>
    eq_trans (evalPoly_consNonZero env m (norm c) [])
      (add_congr (mul_congr (norm_eq c) (eq_refl _)) (eq_refl zero))
  | (m', c') :: rest => by
    unfold insertTerm
    cases hcmp : cmpMono m m' with
    | lt =>
      exact eq_trans (evalPoly_consNonZero env m (norm c) ((m', c') :: rest))
        (add_congr (mul_congr (norm_eq c) (eq_refl _)) (eq_refl (evalPoly env ((m', c') :: rest))))
    | eq =>
      have hm := evalMono_eq_of_cmpEq env m m' hcmp
      have s0 := evalPoly_consNonZero env m' (norm (add c c')) rest
      have s1 := add_congr (mul_congr (norm_eq (add c c')) (eq_refl (evalMono env m'))) (eq_refl (evalPoly env rest))
      have s2 := add_congr (add_mul c c' (evalMono env m')) (eq_refl (evalPoly env rest))
      have s3 := add_assoc (mul c (evalMono env m')) (mul c' (evalMono env m')) (evalPoly env rest)
      have s4 := add_congr (mul_congr_right c (eq_symm hm)) (eq_refl (add (mul c' (evalMono env m')) (evalPoly env rest)))
      exact eq_trans s0 (eq_trans s1 (eq_trans s2 (eq_trans s3 s4)))
    | gt =>
      change eq (add (mul c' (evalMono env m')) (evalPoly env (insertTerm m c rest)))
                (add (mul c (evalMono env m)) (add (mul c' (evalMono env m')) (evalPoly env rest)))
      have ih := evalPoly_insert env m c rest
      have s1 := add_congr (eq_refl (mul c' (evalMono env m'))) ih
      have s2 := eq_symm (add_assoc (mul c' (evalMono env m')) (mul c (evalMono env m)) (evalPoly env rest))
      have s3 := add_congr (add_comm (mul c' (evalMono env m')) (mul c (evalMono env m))) (eq_refl (evalPoly env rest))
      have s4 := add_assoc (mul c (evalMono env m)) (mul c' (evalMono env m')) (evalPoly env rest)
      exact eq_trans s1 (eq_trans s2 (eq_trans s3 s4))

def addPoly : MPoly -> MPoly -> MPoly
  | [], Q => Q
  | (m, c) :: rest, Q => insertTerm m c (addPoly rest Q)

theorem evalPoly_add (env : Nat -> Z) :
    ∀ (P Q : MPoly), eq (evalPoly env (addPoly P Q)) (add (evalPoly env P) (evalPoly env Q))
  | [], Q => eq_symm (zero_add (evalPoly env Q))
  | (m, c) :: rest, Q => by
    change eq (evalPoly env (insertTerm m c (addPoly rest Q)))
              (add (add (mul c (evalMono env m)) (evalPoly env rest)) (evalPoly env Q))
    have s1 := evalPoly_insert env m c (addPoly rest Q)
    have s2 := add_congr (eq_refl (mul c (evalMono env m))) (evalPoly_add env rest Q)
    have s3 := eq_symm (add_assoc (mul c (evalMono env m)) (evalPoly env rest) (evalPoly env Q))
    exact eq_trans s1 (eq_trans s2 s3)

def negPoly : MPoly -> MPoly
  | [] => []
  | (m, c) :: rest => (m, neg c) :: negPoly rest

theorem evalPoly_neg (env : Nat -> Z) :
    ∀ (P : MPoly), eq (evalPoly env (negPoly P)) (neg (evalPoly env P))
  | [] => eq_refl zero
  | (m, c) :: rest => by
    change eq (add (mul (neg c) (evalMono env m)) (evalPoly env (negPoly rest)))
              (neg (add (mul c (evalMono env m)) (evalPoly env rest)))
    have hneg_mul : eq (mul (neg c) (evalMono env m)) (neg (mul c (evalMono env m))) :=
      eq_trans (mul_comm (neg c) (evalMono env m))
        (eq_trans (mul_neg_right (evalMono env m) c) (neg_congr (mul_comm (evalMono env m) c)))
    exact add_congr hneg_mul (evalPoly_neg env rest)

def mulTermPoly (m : Mono) (c : Z) : MPoly -> MPoly
  | [] => []
  | (m', c') :: rest => insertTerm (addMono m m') (norm (mul c c')) (mulTermPoly m c rest)

theorem evalPoly_mulTerm (env : Nat -> Z) (m : Mono) (c : Z) :
    ∀ (Q : MPoly), eq (evalPoly env (mulTermPoly m c Q)) (mul (mul c (evalMono env m)) (evalPoly env Q))
  | [] => eq_symm (mul_zero _)
  | (m', c') :: rest => by
    change eq (evalPoly env (insertTerm (addMono m m') (norm (mul c c')) (mulTermPoly m c rest)))
              (mul (mul c (evalMono env m)) (add (mul c' (evalMono env m')) (evalPoly env rest)))
    have s1 := evalPoly_insert env (addMono m m') (norm (mul c c')) (mulTermPoly m c rest)
    have hm0 := mul_congr (norm_eq (mul c c')) (evalMono_add env m m')
    have hswap (A B C D : Z) : eq (mul (mul A B) (mul C D)) (mul (mul A C) (mul B D)) := by
      have t1 := mul_assoc A B (mul C D)
      have t2 := mul_congr_right A (eq_trans (eq_symm (mul_assoc B C D))
                   (eq_trans (mul_congr (mul_comm B C) (eq_refl D)) (mul_assoc C B D)))
      exact eq_trans t1 (eq_trans t2 (eq_symm (mul_assoc A C (mul B D))))
    have hm := eq_trans hm0 (hswap c c' (evalMono env m) (evalMono env m'))
    have s2 := add_congr hm (evalPoly_mulTerm env m c rest)
    have s3 := eq_symm (mul_add (mul c (evalMono env m)) (mul c' (evalMono env m')) (evalPoly env rest))
    exact eq_trans s1 (eq_trans s2 s3)

def mulPoly : MPoly -> MPoly -> MPoly
  | [], _ => []
  | (m, c) :: rest, Q => addPoly (mulTermPoly m c Q) (mulPoly rest Q)

theorem evalPoly_mul (env : Nat -> Z) :
    ∀ (P Q : MPoly), eq (evalPoly env (mulPoly P Q)) (mul (evalPoly env P) (evalPoly env Q))
  | [], Q => eq_symm (eq_trans (mul_comm zero (evalPoly env Q)) (mul_zero (evalPoly env Q)))
  | (m, c) :: rest, Q => by
    change eq (evalPoly env (addPoly (mulTermPoly m c Q) (mulPoly rest Q)))
              (mul (add (mul c (evalMono env m)) (evalPoly env rest)) (evalPoly env Q))
    have s1 := evalPoly_add env (mulTermPoly m c Q) (mulPoly rest Q)
    have s2 := add_congr (evalPoly_mulTerm env m c Q) (evalPoly_mul env rest Q)
    have s3 := eq_symm (add_mul (mul c (evalMono env m)) (evalPoly env rest) (evalPoly env Q))
    exact eq_trans s1 (eq_trans s2 s3)

inductive PExpr where
  | const : Nat -> PExpr
  | var : Nat -> PExpr
  | add : PExpr -> PExpr -> PExpr
  | neg : PExpr -> PExpr
  | mul : PExpr -> PExpr -> PExpr
  | sq : PExpr -> PExpr
  | pow4 : PExpr -> PExpr

def PExpr.sub (e1 e2 : PExpr) : PExpr := PExpr.add e1 (PExpr.neg e2)

def evalExpr (env : Nat -> Z) : PExpr -> Z
  | PExpr.const k => ofNat k
  | PExpr.var i => env i
  | PExpr.add a b => add (evalExpr env a) (evalExpr env b)
  | PExpr.neg a => neg (evalExpr env a)
  | PExpr.mul a b => mul (evalExpr env a) (evalExpr env b)
  | PExpr.sq a => sq (evalExpr env a)
  | PExpr.pow4 a => pow4 (evalExpr env a)

def toPoly : PExpr -> MPoly
  | PExpr.const 0 => []
  | PExpr.const (k + 1) => [([], ofNat (k + 1))]
  | PExpr.var i => [(varMono i, one)]
  | PExpr.add a b => addPoly (toPoly a) (toPoly b)
  | PExpr.neg a => negPoly (toPoly a)
  | PExpr.mul a b => mulPoly (toPoly a) (toPoly b)
  | PExpr.sq a => let p := toPoly a; mulPoly p p
  | PExpr.pow4 a => let p := toPoly a; let p2 := mulPoly p p; mulPoly p2 p2

theorem evalMono_varMono : ∀ (i : Nat) (env : Nat -> Z), eq (evalMono env (varMono i)) (env i)
  | 0, env => by
    change eq (mul (mul (env 0) one) one) (env 0)
    exact eq_trans (mul_one _) (mul_one _)
  | k + 1, env => by
    change eq (mul one (evalMono (fun j => env (j + 1)) (varMono k))) (env (k + 1))
    exact eq_trans (mul_comm one _) (eq_trans (mul_one _) (evalMono_varMono k (fun j => env (j + 1))))

theorem evalPoly_toPoly (env : Nat -> Z) :
    ∀ (e : PExpr), eq (evalPoly env (toPoly e)) (evalExpr env e)
  | PExpr.const 0 => eq_refl zero
  | PExpr.const (k + 1) => by
    change eq (add (mul (ofNat (k + 1)) one) zero) (ofNat (k + 1))
    exact eq_trans (add_zero _) (mul_one _)
  | PExpr.var i => by
    change eq (add (mul one (evalMono env (varMono i))) zero) (env i)
    exact eq_trans (add_zero _) (eq_trans (mul_comm one _) (eq_trans (mul_one _) (evalMono_varMono i env)))
  | PExpr.add a b =>
    eq_trans (evalPoly_add env (toPoly a) (toPoly b)) (add_congr (evalPoly_toPoly env a) (evalPoly_toPoly env b))
  | PExpr.neg a =>
    eq_trans (evalPoly_neg env (toPoly a)) (neg_congr (evalPoly_toPoly env a))
  | PExpr.mul a b =>
    eq_trans (evalPoly_mul env (toPoly a) (toPoly b)) (mul_congr (evalPoly_toPoly env a) (evalPoly_toPoly env b))
  | PExpr.sq a => by
    have ih := evalPoly_toPoly env a
    exact eq_trans (evalPoly_mul env (toPoly a) (toPoly a)) (mul_congr ih ih)
  | PExpr.pow4 a => by
    have ih := evalPoly_toPoly env a
    have h2 := eq_trans (evalPoly_mul env (toPoly a) (toPoly a)) (mul_congr ih ih)
    exact eq_trans (evalPoly_mul env (mulPoly (toPoly a) (toPoly a)) (mulPoly (toPoly a) (toPoly a))) (mul_congr h2 h2)

theorem poly_identity (e1 e2 : PExpr) (h : toPoly (PExpr.sub e1 e2) = [])
    (env : Nat -> Z) : eq (evalExpr env e1) (evalExpr env e2) := by
  have hz : eq (evalPoly env (toPoly (PExpr.sub e1 e2))) zero := by
    rw [h]; exact eq_refl zero
  have hsub : eq (sub (evalExpr env e1) (evalExpr env e2)) zero :=
    eq_trans (eq_symm (evalPoly_toPoly env (PExpr.sub e1 e2))) hz
  change ((evalExpr env e1).p + (evalExpr env e2).n) + 0 = 0 + ((evalExpr env e1).n + (evalExpr env e2).p) at hsub
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm (evalExpr env e1).n (evalExpr env e2).p] at hsub
  exact hsub

theorem ofNat_add_eq (a b : Nat) : eq (ofNat (a + b)) (add (ofNat a) (ofNat b)) := rfl

theorem ofNat_mul_eq (a b : Nat) : eq (ofNat (a * b)) (mul (ofNat a) (ofNat b)) := by
  change (a * b) + (a * 0 + 0 * b) = (a * b + 0 * 0) + 0
  rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]

end Z

/-! ### 4. Universal 1-Line Pythagorean Zero-Sqrt p-Biased (2,4)-HC SOS (Literal `[]`) -/

open PBiasedPythagHC.Z

private def e_pythag_1bit_lhs : PExpr :=
  let eu := PExpr.var 0; let ev := PExpr.var 1; let ea := PExpr.var 2; let ey := PExpr.var 3
  let eu2 := PExpr.sq eu; let ev2 := PExpr.sq ev; let euv := PExpr.mul eu ev
  let eM := PExpr.add eu2 ev2; let eK := PExpr.add (PExpr.add eu2 euv) ev2
  let elhs := PExpr.mul eM (PExpr.sq (PExpr.add (PExpr.mul euv (PExpr.sq ea)) (PExpr.mul eK (PExpr.sq ey))))
  let erhs := PExpr.add (PExpr.mul ev2 (PExpr.pow4 (PExpr.add (PExpr.mul eu ea) (PExpr.mul ev ey))))
                        (PExpr.mul eu2 (PExpr.pow4 (PExpr.sub (PExpr.mul ev ea) (PExpr.mul eu ey))))
  PExpr.sub elhs erhs

private def e_pythag_1bit_sos : PExpr :=
  let eu := PExpr.var 0; let ev := PExpr.var 1; let ea := PExpr.var 2; let ey := PExpr.var 3
  let euv := PExpr.mul eu ev; let eM := PExpr.add (PExpr.sq eu) (PExpr.sq ev)
  PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 2) euv) eM)
            (PExpr.mul (PExpr.sq ey) (PExpr.sq (PExpr.sub (PExpr.mul (PExpr.sub ev eu) ea) (PExpr.mul (PExpr.add ev eu) ey))))

private theorem h_pythag_1bit_zero : toPoly (PExpr.sub e_pythag_1bit_lhs e_pythag_1bit_sos) = [] := rfl

/-- Theorem 1 (Literal `[]`): Universal 1-Line Pythagorean Zero-Sqrt p-Biased (2,4)-HC SOS
    Identity for ALL `u, v, a, y : Z` (`p = u^2/(u^2+v^2)`, `r^2 = u*v/(u^2+u*v+v^2)`). -/
theorem pythag_1bit_hc_sos_universal (u v a y : Z) :
    let u2 := sq u
    let v2 := sq v
    let uv := mul u v
    let M := add u2 v2
    let K := add (add u2 uv) v2
    let lhs := mul M (sq (add (mul uv (sq a)) (mul K (sq y))))
    let rhs := add (mul v2 (pow4 (add (mul u a) (mul v y))))
                   (mul u2 (pow4 (sub (mul v a) (mul u y))))
    let sos := mul (mul (mul (ofNat 2) uv) M)
                   (mul (sq y) (sq (sub (mul (sub v u) a) (mul (add v u) y))))
    Z.eq (sub lhs rhs) sos :=
  poly_identity e_pythag_1bit_lhs e_pythag_1bit_sos h_pythag_1bit_zero
    (fun | 0 => u | 1 => v | 2 => a | _ => y)

/-- Theorem 2 (Literal `[]`): Universal 1-Bit Pythagorean Zero-Sqrt p-Biased (2,4)-HC Inequality
    for ALL nonnegative `u, v` and ALL `a, y : Z`. -/
theorem pythag_1bit_hc_ineq (u v a y : Z) (hu : nonneg u) (hv : nonneg v) :
    let u2 := sq u
    let v2 := sq v
    let uv := mul u v
    let M := add u2 v2
    let K := add (add u2 uv) v2
    Z.le (add (mul v2 (pow4 (add (mul u a) (mul v y))))
              (mul u2 (pow4 (sub (mul v a) (mul u y)))))
         (mul M (sq (add (mul uv (sq a)) (mul K (sq y))))) := by
  apply le_of_sub_nonneg
  have hid := pythag_1bit_hc_sos_universal u v a y
  have hsos : nonneg (mul (mul (mul (ofNat 2) (mul u v)) (add (sq u) (sq v)))
                          (mul (sq y) (sq (sub (mul (sub v u) a) (mul (add v u) y))))) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (ofNat_nonneg 2) (mul_nonneg hu hv)) (add_nonneg (sq_nonneg u) (sq_nonneg v)))
      (mul_nonneg (sq_nonneg y) (sq_nonneg _))
  exact le_congr (eq_refl zero) (eq_symm hid) hsos

private def e_frankl_lhs : PExpr :=
  let ea := PExpr.var 0; let ey := PExpr.var 1
  let elhs := PExpr.mul (PExpr.const 317) (PExpr.sq (PExpr.add (PExpr.mul (PExpr.const 154) (PExpr.sq ea)) (PExpr.mul (PExpr.const 471) (PExpr.sq ey))))
  let erhs := PExpr.add (PExpr.mul (PExpr.const 196) (PExpr.pow4 (PExpr.add (PExpr.mul (PExpr.const 11) ea) (PExpr.mul (PExpr.const 14) ey))))
                        (PExpr.mul (PExpr.const 121) (PExpr.pow4 (PExpr.sub (PExpr.mul (PExpr.const 14) ea) (PExpr.mul (PExpr.const 11) ey))))
  PExpr.sub elhs erhs

private def e_frankl_sos : PExpr :=
  let ea := PExpr.var 0; let ey := PExpr.var 1
  PExpr.mul (PExpr.const 97636) (PExpr.mul (PExpr.sq ey) (PExpr.sq (PExpr.sub (PExpr.mul (PExpr.const 3) ea) (PExpr.mul (PExpr.const 25) ey))))

private theorem h_frankl_zero : toPoly (PExpr.sub e_frankl_lhs e_frankl_sos) = [] := rfl

/-- Theorem 3 (Literal `[]`): Concrete Frankl-Threshold Pythagorean Instance `(u, v) = (11, 14)`
    (`p = 121/317 = 0.381703...`, `r^2 = 154/471`). -/
theorem frankl_11_14_hc_sos (a y : Z) :
    let lhs := mul (ofNat 317) (sq (add (mul (ofNat 154) (sq a)) (mul (ofNat 471) (sq y))))
    let rhs := add (mul (ofNat 196) (pow4 (add (mul (ofNat 11) a) (mul (ofNat 14) y))))
                   (mul (ofNat 121) (pow4 (sub (mul (ofNat 14) a) (mul (ofNat 11) y))))
    let sos := mul (ofNat 97636) (mul (sq y) (sq (sub (mul (ofNat 3) a) (mul (ofNat 25) y))))
    Z.eq (sub lhs rhs) sos ∧ Z.le rhs lhs := by
  have hid : Z.eq (sub (mul (ofNat 317) (sq (add (mul (ofNat 154) (sq a)) (mul (ofNat 471) (sq y)))))
                       (add (mul (ofNat 196) (pow4 (add (mul (ofNat 11) a) (mul (ofNat 14) y))))
                            (mul (ofNat 121) (pow4 (sub (mul (ofNat 14) a) (mul (ofNat 11) y))))))
                  (mul (ofNat 97636) (mul (sq y) (sq (sub (mul (ofNat 3) a) (mul (ofNat 25) y))))) :=
    poly_identity e_frankl_lhs e_frankl_sos h_frankl_zero (fun | 0 => a | _ => y)
  have hle : Z.le (add (mul (ofNat 196) (pow4 (add (mul (ofNat 11) a) (mul (ofNat 14) y))))
                       (mul (ofNat 121) (pow4 (sub (mul (ofNat 14) a) (mul (ofNat 11) y)))))
                  (mul (ofNat 317) (sq (add (mul (ofNat 154) (sq a)) (mul (ofNat 471) (sq y))))) := by
    apply le_of_sub_nonneg
    exact le_congr (eq_refl zero) (eq_symm hid)
      (mul_nonneg (ofNat_nonneg 97636) (mul_nonneg (sq_nonneg y) (sq_nonneg _)))
  exact And.intro hid hle

/-! ### 5. Inductive `n`-Variable Pythagorean `DyadicTree` Tensorization (Literal `[]`!) -/

def DyadicTree : Nat -> Type
  | 0 => Z
  | n + 1 => DyadicTree n × DyadicTree n

def DyadicTree.map2 (op : Z -> Z -> Z) : {n : Nat} -> DyadicTree n -> DyadicTree n -> DyadicTree n
  | 0, x, y => op x y
  | _ + 1, (h1, l1), (h2, l2) => (DyadicTree.map2 op h1 h2, DyadicTree.map2 op l1 l2)

def DyadicTree.scale (c : Z) : {n : Nat} -> DyadicTree n -> DyadicTree n
  | 0, x => mul c x
  | _ + 1, (h, l) => (DyadicTree.scale c h, DyadicTree.scale c l)

def treeSumW (w1 w0 : Z) (f : Z -> Z) : {n : Nat} -> DyadicTree n -> Z
  | 0, c => f c
  | _ + 1, (hi, lo) => add (mul w1 (treeSumW w1 w0 f hi)) (mul w0 (treeSumW w1 w0 f lo))

def treeSumW2 (w1 w0 : Z) (f : Z -> Z -> Z) : {n : Nat} -> DyadicTree n -> DyadicTree n -> Z
  | 0, x, y => f x y
  | _ + 1, (h1, l1), (h2, l2) =>
    add (mul w1 (treeSumW2 w1 w0 f h1 h2)) (mul w0 (treeSumW2 w1 w0 f l1 l2))

private def e_pythag_GH_lhs : PExpr :=
  let eu := PExpr.var 0; let ev := PExpr.var 1; let eG := PExpr.var 2; let eH := PExpr.var 3
  let eu2 := PExpr.sq eu; let ev2 := PExpr.sq ev; let euv := PExpr.mul eu ev
  let eM := PExpr.add eu2 ev2; let eK := PExpr.add (PExpr.add eu2 euv) ev2; let ec := PExpr.mul euv eK
  let elhs := PExpr.mul eM (PExpr.sq (PExpr.add (PExpr.sq eG) (PExpr.mul ec (PExpr.sq eH))))
  let erhs := PExpr.add (PExpr.mul eu2 (PExpr.pow4 (PExpr.add eG (PExpr.mul ev2 eH))))
                        (PExpr.mul ev2 (PExpr.pow4 (PExpr.sub eG (PExpr.mul eu2 eH))))
  PExpr.sub elhs erhs

private def e_pythag_GH_sos : PExpr :=
  let eu := PExpr.var 0; let ev := PExpr.var 1; let eG := PExpr.var 2; let eH := PExpr.var 3
  let euv := PExpr.mul eu ev; let eM := PExpr.add (PExpr.sq eu) (PExpr.sq ev)
  PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 2) euv) eM)
            (PExpr.mul (PExpr.sq eH) (PExpr.sq (PExpr.sub (PExpr.mul (PExpr.sub ev eu) eG)
                                                          (PExpr.mul (PExpr.mul euv (PExpr.add ev eu)) eH))))

private theorem h_pythag_GH_zero : toPoly (PExpr.sub e_pythag_GH_lhs e_pythag_GH_sos) = [] := rfl

/-- Theorem 4 (Literal `[]`): Leaf `(G, H)` form of the Pythagorean 1-bit SOS identity. -/
theorem pythag_GH_leaf_sos (u v G H : Z) :
    let u2 := sq u
    let v2 := sq v
    let uv := mul u v
    let M := add u2 v2
    let K := add (add u2 uv) v2
    let c := mul uv K
    let lhs := mul M (sq (add (sq G) (mul c (sq H))))
    let rhs := add (mul u2 (pow4 (add G (mul v2 H))))
                   (mul v2 (pow4 (sub G (mul u2 H))))
    let sos := mul (mul (mul (ofNat 2) uv) M)
                   (mul (sq H) (sq (sub (mul (sub v u) G) (mul (mul uv (add v u)) H))))
    Z.eq (sub lhs rhs) sos :=
  poly_identity e_pythag_GH_lhs e_pythag_GH_sos h_pythag_GH_zero
    (fun | 0 => u | 1 => v | 2 => G | _ => H)

/-- Theorem 5 (Literal `[]`): Exact tree-level weighted Cauchy-Schwarz over `Z`. -/
theorem tree_cauchy_schwarz_sq {n : Nat} (w1 w0 : Z) (hw1 : nonneg w1) (hw0 : nonneg w0)
    (G H : DyadicTree n) :
    Z.le (sq (treeSumW2 w1 w0 (fun g h => mul (sq g) (sq h)) G H))
         (mul (treeSumW w1 w0 pow4 G) (treeSumW w1 w0 pow4 H)) := by
  induction n with
  | zero =>
    change Z.le (sq (mul (sq G) (sq H))) (mul (pow4 G) (pow4 H))
    let env : Nat -> Z := fun | 0 => G | _ => H
    exact le_of_eq (poly_identity (PExpr.sq (PExpr.mul (PExpr.sq (PExpr.var 0)) (PExpr.sq (PExpr.var 1))))
                                  (PExpr.mul (PExpr.pow4 (PExpr.var 0)) (PExpr.pow4 (PExpr.var 1))) rfl env)
  | succ k ih =>
    cases G with | mk g1 g0 => cases H with | mk h1 h0 =>
    let A1 := treeSumW w1 w0 pow4 g1
    let A0 := treeSumW w1 w0 pow4 g0
    let B1 := treeSumW w1 w0 pow4 h1
    let B0 := treeSumW w1 w0 pow4 h0
    let C1 := treeSumW2 w1 w0 (fun g h => mul (sq g) (sq h)) g1 h1
    let C0 := treeSumW2 w1 w0 (fun g h => mul (sq g) (sq h)) g0 h0
    have hnn_sum4 : ∀ {m : Nat} (T : DyadicTree m), nonneg (treeSumW w1 w0 pow4 T) := by
      intro m; induction m with
      | zero => intro x; exact sq_nonneg (sq x)
      | succ r ihr => intro T; cases T with | mk t1 t0 => exact add_nonneg (mul_nonneg hw1 (ihr t1)) (mul_nonneg hw0 (ihr t0))
    have hnn_sum22 : ∀ {m : Nat} (T1 T2 : DyadicTree m),
        nonneg (treeSumW2 w1 w0 (fun g h => mul (sq g) (sq h)) T1 T2) := by
      intro m; induction m with
      | zero => intro x y; exact mul_nonneg (sq_nonneg x) (sq_nonneg y)
      | succ r ihr =>
        intro T1 T2; cases T1 with | mk a1 a0 => cases T2 with | mk b1 b0 =>
          exact add_nonneg (mul_nonneg hw1 (ihr a1 b1)) (mul_nonneg hw0 (ihr a0 b0))
    have hA1 : nonneg A1 := hnn_sum4 g1
    have hA0 : nonneg A0 := hnn_sum4 g0
    have hB1 : nonneg B1 := hnn_sum4 h1
    have hB0 : nonneg B0 := hnn_sum4 h0
    have hC1 : nonneg C1 := hnn_sum22 g1 h1
    have hC0 : nonneg C0 := hnn_sum22 g0 h0
    have ih1 : Z.le (sq C1) (mul A1 B1) := ih g1 h1
    have ih0 : Z.le (sq C0) (mul A0 B0) := ih g0 h0
    have hcross_sq : Z.le (sq (mul (ofNat 2) (mul C1 C0))) (sq (add (mul A1 B0) (mul A0 B1))) := by
      have hl_eq : Z.eq (sq (mul (ofNat 2) (mul C1 C0))) (mul (ofNat 4) (mul (sq C1) (sq C0))) := by
        let env : Nat -> Z := fun | 0 => C1 | _ => C0
        exact poly_identity (PExpr.sq (PExpr.mul (PExpr.const 2) (PExpr.mul (PExpr.var 0) (PExpr.var 1))))
                            (PExpr.mul (PExpr.const 4) (PExpr.mul (PExpr.sq (PExpr.var 0)) (PExpr.sq (PExpr.var 1)))) rfl env
      have hmid : Z.le (mul (ofNat 4) (mul (sq C1) (sq C0))) (mul (ofNat 4) (mul (mul A1 B1) (mul A0 B0))) := by
        apply mul_le_mul_of_nonneg_left (ofNat_nonneg 4)
        have t1 := mul_le_mul_of_nonneg_left (sq_nonneg C1) ih0
        have t2 : Z.le (mul (sq C1) (mul A0 B0)) (mul (mul A1 B1) (mul A0 B0)) :=
          le_congr (mul_comm (mul A0 B0) (sq C1)) (mul_comm (mul A0 B0) (mul A1 B1))
                   (mul_le_mul_of_nonneg_left (mul_nonneg hA0 hB0) ih1)
        exact le_trans t1 t2
      have ham : Z.le (mul (ofNat 4) (mul (mul A1 B1) (mul A0 B0))) (sq (add (mul A1 B0) (mul A0 B1))) := by
        apply le_of_sub_nonneg
        let env : Nat -> Z := fun | 0 => A1 | 1 => A0 | 2 => B1 | _ => B0
        have hid : Z.eq (sub (sq (add (mul A1 B0) (mul A0 B1))) (mul (ofNat 4) (mul (mul A1 B1) (mul A0 B0))))
                        (sq (sub (mul A1 B0) (mul A0 B1))) :=
          poly_identity
            (PExpr.sub (PExpr.sq (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2))))
                       (PExpr.mul (PExpr.const 4) (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))))
            (PExpr.sq (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))) rfl env
        exact le_congr (eq_refl zero) (eq_symm hid) (sq_nonneg _)
      exact le_trans (le_of_eq hl_eq) (le_trans hmid ham)
    have hcross : Z.le (mul (ofNat 2) (mul C1 C0)) (add (mul A1 B0) (mul A0 B1)) :=
      le_of_sq_le_sq_nonneg (mul_nonneg (ofNat_nonneg 2) (mul_nonneg hC1 hC0))
                             (add_nonneg (mul_nonneg hA1 hB0) (mul_nonneg hA0 hB1))
                             hcross_sq
    change Z.le (sq (add (mul w1 C1) (mul w0 C0))) (mul (add (mul w1 A1) (mul w0 A0)) (add (mul w1 B1) (mul w0 B0)))
    have hL : Z.eq (sq (add (mul w1 C1) (mul w0 C0)))
                   (add (add (mul (sq w1) (sq C1)) (mul (sq w0) (sq C0))) (mul (mul w1 w0) (mul (ofNat 2) (mul C1 C0)))) := by
      let env : Nat -> Z := fun | 0 => w1 | 1 => w0 | 2 => C1 | _ => C0
      exact poly_identity
        (PExpr.sq (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
        (PExpr.add (PExpr.add (PExpr.mul (PExpr.sq (PExpr.var 0)) (PExpr.sq (PExpr.var 2)))
                              (PExpr.mul (PExpr.sq (PExpr.var 1)) (PExpr.sq (PExpr.var 3))))
                   (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.const 2) (PExpr.mul (PExpr.var 2) (PExpr.var 3))))) rfl env
    have hR : Z.eq (mul (add (mul w1 A1) (mul w0 A0)) (add (mul w1 B1) (mul w0 B0)))
                   (add (add (mul (sq w1) (mul A1 B1)) (mul (sq w0) (mul A0 B0))) (mul (mul w1 w0) (add (mul A1 B0) (mul A0 B1)))) := by
      let env : Nat -> Z := fun | 0 => w1 | 1 => w0 | 2 => A1 | 3 => A0 | 4 => B1 | _ => B0
      exact poly_identity
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
                   (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 5))))
        (PExpr.add (PExpr.add (PExpr.mul (PExpr.sq (PExpr.var 0)) (PExpr.mul (PExpr.var 2) (PExpr.var 4)))
                              (PExpr.mul (PExpr.sq (PExpr.var 1)) (PExpr.mul (PExpr.var 3) (PExpr.var 5))))
                   (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1))
                              (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))) rfl env
    exact le_congr (eq_symm hL) (eq_symm hR)
      (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (sq_nonneg w1) ih1)
                    (mul_le_mul_of_nonneg_left (sq_nonneg w0) ih0))
        (mul_le_mul_of_nonneg_left (mul_nonneg hw1 hw0) hcross))

def L4_p (u v : Nat) {n : Nat} (F : DyadicTree n) : Z :=
  treeSumW (ofNat (u * u)) (ofNat (v * v)) pow4 F

def Er_p (u v : Nat) : {n : Nat} -> DyadicTree n -> Z
  | 0, c => sq c
  | _ + 1, (hi, lo) =>
    let u2 := ofNat (u * u)
    let v2 := ofNat (v * v)
    let c := ofNat (u * v * (u * u + u * v + v * v))
    let G := DyadicTree.map2 (fun h l => add (mul u2 h) (mul v2 l)) hi lo
    let H := DyadicTree.map2 sub hi lo
    add (Er_p u v G) (mul c (Er_p u v H))

private theorem Er_p_nonneg (u v : Nat) : ∀ {n : Nat} (F : DyadicTree n), nonneg (Er_p u v F)
  | 0, c => sq_nonneg c
  | _ + 1, (_hi, _lo) =>
    add_nonneg (Er_p_nonneg u v _) (mul_nonneg (ofNat_nonneg _) (Er_p_nonneg u v _))

private theorem treeSumW_scale4 (w1 w0 s : Z) :
    ∀ {n : Nat} (T : DyadicTree n),
      Z.eq (treeSumW w1 w0 pow4 (DyadicTree.scale s T)) (mul (pow4 s) (treeSumW w1 w0 pow4 T))
  | 0, x =>
    poly_identity (PExpr.pow4 (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
                  (PExpr.mul (PExpr.pow4 (PExpr.var 0)) (PExpr.pow4 (PExpr.var 1))) rfl (fun | 0 => s | _ => x)
  | _ + 1, (h, l) => by
    change Z.eq (add (mul w1 (treeSumW w1 w0 pow4 (DyadicTree.scale s h)))
                     (mul w0 (treeSumW w1 w0 pow4 (DyadicTree.scale s l))))
                (mul (pow4 s) (add (mul w1 (treeSumW w1 w0 pow4 h))
                                   (mul w0 (treeSumW w1 w0 pow4 l))))
    have s1 := add_congr (mul_congr_right w1 (treeSumW_scale4 w1 w0 s h)) (mul_congr_right w0 (treeSumW_scale4 w1 w0 s l))
    have hsw (a b c : Z) : Z.eq (mul a (mul b c)) (mul b (mul a c)) :=
      eq_trans (eq_symm (mul_assoc a b c)) (eq_trans (mul_congr (mul_comm a b) (eq_refl c)) (mul_assoc b a c))
    have s2 := add_congr (hsw w1 (pow4 s) (treeSumW w1 w0 pow4 h)) (hsw w0 (pow4 s) (treeSumW w1 w0 pow4 l))
    exact eq_trans s1 (eq_trans s2 (eq_symm (mul_add (pow4 s) _ _)))

private theorem treeSumW_leaf_pointwise_le {n : Nat} (u v : Nat) (hi lo : DyadicTree n) :
    let u2 := ofNat (u * u)
    let v2 := ofNat (v * v)
    let M := ofNat (u * u + v * v)
    let c := ofNat (u * v * (u * u + u * v + v * v))
    let G := DyadicTree.map2 (fun h l => add (mul u2 h) (mul v2 l)) hi lo
    let H := DyadicTree.map2 sub hi lo
    Z.le (add (mul u2 (treeSumW u2 v2 pow4 (DyadicTree.scale M hi)))
              (mul v2 (treeSumW u2 v2 pow4 (DyadicTree.scale M lo))))
         (mul M (add (add (treeSumW u2 v2 pow4 G)
                          (mul (mul (ofNat 2) c) (treeSumW2 u2 v2 (fun g h => mul (sq g) (sq h)) G H)))
                     (mul (sq c) (treeSumW u2 v2 pow4 H)))) := by
  induction n with
  | zero =>
    let h := hi
    let l := lo
    let eu := ofNat u
    let ev := ofNat v
    let u2 := ofNat (u * u)
    let v2 := ofNat (v * v)
    let M := ofNat (u * u + v * v)
    let c := ofNat (u * v * (u * u + u * v + v * v))
    let G := add (mul u2 h) (mul v2 l)
    let H := sub h l
    have hu2 : Z.eq u2 (sq eu) := ofNat_mul_eq u u
    have hv2 : Z.eq v2 (sq ev) := ofNat_mul_eq v v
    have hM : Z.eq M (add (sq eu) (sq ev)) := eq_trans (ofNat_add_eq (u * u) (v * v)) (add_congr hu2 hv2)
    have hG : Z.eq G (add (mul (sq eu) h) (mul (sq ev) l)) :=
      add_congr (mul_congr hu2 (eq_refl h)) (mul_congr hv2 (eq_refl l))
    have hMh : Z.eq (mul M h) (add G (mul (sq ev) H)) := by
      let env : Nat -> Z := fun | 0 => eu | 1 => ev | 2 => h | _ => l
      have pid := poly_identity
        (PExpr.mul (PExpr.add (PExpr.sq (PExpr.var 0)) (PExpr.sq (PExpr.var 1))) (PExpr.var 2))
        (PExpr.add (PExpr.add (PExpr.mul (PExpr.sq (PExpr.var 0)) (PExpr.var 2)) (PExpr.mul (PExpr.sq (PExpr.var 1)) (PExpr.var 3)))
                   (PExpr.mul (PExpr.sq (PExpr.var 1)) (PExpr.sub (PExpr.var 2) (PExpr.var 3)))) rfl env
      exact eq_trans (mul_congr hM (eq_refl h)) (eq_trans pid (add_congr (eq_symm hG) (eq_refl _)))
    have hMl : Z.eq (mul M l) (sub G (mul (sq eu) H)) := by
      let env : Nat -> Z := fun | 0 => eu | 1 => ev | 2 => h | _ => l
      have pid := poly_identity
        (PExpr.mul (PExpr.add (PExpr.sq (PExpr.var 0)) (PExpr.sq (PExpr.var 1))) (PExpr.var 3))
        (PExpr.sub (PExpr.add (PExpr.mul (PExpr.sq (PExpr.var 0)) (PExpr.var 2)) (PExpr.mul (PExpr.sq (PExpr.var 1)) (PExpr.var 3)))
                   (PExpr.mul (PExpr.sq (PExpr.var 0)) (PExpr.sub (PExpr.var 2) (PExpr.var 3)))) rfl env
      exact eq_trans (mul_congr hM (eq_refl l)) (eq_trans pid (add_congr (eq_symm hG) (eq_refl _)))
    have hc_eq : Z.eq (mul (mul eu ev) (add (add (sq eu) (mul eu ev)) (sq ev))) c :=
      eq_symm (eq_trans (ofNat_mul_eq (u * v) (u * u + u * v + v * v))
        (mul_congr (ofNat_mul_eq u v)
          (eq_trans (ofNat_add_eq (u * u + u * v) (v * v))
            (add_congr (eq_trans (ofNat_add_eq (u * u) (u * v)) (add_congr hu2 (ofNat_mul_eq u v))) hv2))))
    have hexp : Z.eq (sq (add (sq G) (mul c (sq H))))
                     (add (add (pow4 G) (mul (mul (ofNat 2) c) (mul (sq G) (sq H)))) (mul (sq c) (pow4 H))) := by
      let env : Nat -> Z := fun | 0 => G | 1 => H | _ => c
      exact poly_identity
        (PExpr.sq (PExpr.add (PExpr.sq (PExpr.var 0)) (PExpr.mul (PExpr.var 2) (PExpr.sq (PExpr.var 1)))))
        (PExpr.add (PExpr.add (PExpr.pow4 (PExpr.var 0))
                              (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 2)) (PExpr.mul (PExpr.sq (PExpr.var 0)) (PExpr.sq (PExpr.var 1)))))
                   (PExpr.mul (PExpr.sq (PExpr.var 2)) (PExpr.pow4 (PExpr.var 1)))) rfl env
    have hleaf : Z.le (add (mul (sq eu) (pow4 (add G (mul (sq ev) H))))
                           (mul (sq ev) (pow4 (sub G (mul (sq eu) H)))))
                      (mul (add (sq eu) (sq ev)) (sq (add (sq G) (mul (mul (mul eu ev) (add (add (sq eu) (mul eu ev)) (sq ev))) (sq H))))) := by
      apply le_of_sub_nonneg
      exact le_congr (eq_refl zero) (eq_symm (pythag_GH_leaf_sos eu ev G H))
        (mul_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg 2) (mul_nonneg (ofNat_nonneg u) (ofNat_nonneg v)))
                                (add_nonneg (sq_nonneg eu) (sq_nonneg ev)))
                    (mul_nonneg (sq_nonneg H) (sq_nonneg _)))
    have hL_eq : Z.eq (add (mul u2 (pow4 (mul M h))) (mul v2 (pow4 (mul M l))))
                      (add (mul (sq eu) (pow4 (add G (mul (sq ev) H))))
                           (mul (sq ev) (pow4 (sub G (mul (sq eu) H))))) :=
      add_congr (mul_congr hu2 (mul_congr (mul_congr hMh hMh) (mul_congr hMh hMh)))
                (mul_congr hv2 (mul_congr (mul_congr hMl hMl) (mul_congr hMl hMl)))
    have hR_eq : Z.eq (mul (add (sq eu) (sq ev)) (sq (add (sq G) (mul (mul (mul eu ev) (add (add (sq eu) (mul eu ev)) (sq ev))) (sq H)))))
                      (mul M (add (add (pow4 G) (mul (mul (ofNat 2) c) (mul (sq G) (sq H)))) (mul (sq c) (pow4 H)))) :=
      mul_congr (eq_symm hM)
        (eq_trans (mul_congr (add_congr (eq_refl (sq G)) (mul_congr hc_eq (eq_refl (sq H))))
                             (add_congr (eq_refl (sq G)) (mul_congr hc_eq (eq_refl (sq H)))))
                  hexp)
    exact le_congr (eq_symm hL_eq) hR_eq hleaf
  | succ k ih =>
    cases hi with | mk hi1 hi0 => cases lo with | mk lo1 lo0 =>
    let u2 := ofNat (u * u)
    let v2 := ofNat (v * v)
    let M := ofNat (u * u + v * v)
    let c := ofNat (u * v * (u * u + u * v + v * v))
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (ofNat_nonneg (u * u)) (ih hi1 lo1))
                             (mul_le_mul_of_nonneg_left (ofNat_nonneg (v * v)) (ih hi0 lo0))
    let A1 := treeSumW u2 v2 pow4 (DyadicTree.scale M hi1)
    let A0 := treeSumW u2 v2 pow4 (DyadicTree.scale M hi0)
    let B1 := treeSumW u2 v2 pow4 (DyadicTree.scale M lo1)
    let B0 := treeSumW u2 v2 pow4 (DyadicTree.scale M lo0)
    let G1 := DyadicTree.map2 (fun h l => add (mul u2 h) (mul v2 l)) hi1 lo1
    let G0 := DyadicTree.map2 (fun h l => add (mul u2 h) (mul v2 l)) hi0 lo0
    let H1 := DyadicTree.map2 sub hi1 lo1
    let H0 := DyadicTree.map2 sub hi0 lo0
    let X1 := treeSumW u2 v2 pow4 G1
    let X0 := treeSumW u2 v2 pow4 G0
    let Y1 := treeSumW2 u2 v2 (fun g h => mul (sq g) (sq h)) G1 H1
    let Y0 := treeSumW2 u2 v2 (fun g h => mul (sq g) (sq h)) G0 H0
    let Z1 := treeSumW u2 v2 pow4 H1
    let Z0 := treeSumW u2 v2 pow4 H0
    have hL_eq : Z.eq (add (mul u2 (add (mul u2 A1) (mul v2 B1))) (mul v2 (add (mul u2 A0) (mul v2 B0))))
                      (add (mul u2 (add (mul u2 A1) (mul v2 A0))) (mul v2 (add (mul u2 B1) (mul v2 B0)))) := by
      let env : Nat -> Z := fun | 0 => u2 | 1 => v2 | 2 => A1 | 3 => A0 | 4 => B1 | _ => B0
      exact poly_identity
        (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 4))))
                   (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 5)))))
        (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
                   (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 5))))) rfl env
    have hR_eq : Z.eq (add (mul u2 (mul M (add (add X1 (mul (mul (ofNat 2) c) Y1)) (mul (sq c) Z1))))
                           (mul v2 (mul M (add (add X0 (mul (mul (ofNat 2) c) Y0)) (mul (sq c) Z0)))))
                      (mul M (add (add (add (mul u2 X1) (mul v2 X0))
                                       (mul (mul (ofNat 2) c) (add (mul u2 Y1) (mul v2 Y0))))
                                  (mul (sq c) (add (mul u2 Z1) (mul v2 Z0))))) := by
      let env : Nat -> Z := fun | 0 => u2 | 1 => v2 | 2 => M | 3 => c | 4 => X1 | 5 => X0 | 6 => Y1 | 7 => Y0 | 8 => Z1 | _ => Z0
      exact poly_identity
        (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 2) (PExpr.add (PExpr.add (PExpr.var 4) (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 3)) (PExpr.var 6))) (PExpr.mul (PExpr.sq (PExpr.var 3)) (PExpr.var 8)))))
                   (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 2) (PExpr.add (PExpr.add (PExpr.var 5) (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 3)) (PExpr.var 7))) (PExpr.mul (PExpr.sq (PExpr.var 3)) (PExpr.var 9))))))
        (PExpr.mul (PExpr.var 2) (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 5)))
                                                       (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 3)) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 6)) (PExpr.mul (PExpr.var 1) (PExpr.var 7)))))
                                            (PExpr.mul (PExpr.sq (PExpr.var 3)) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 8)) (PExpr.mul (PExpr.var 1) (PExpr.var 9)))))) rfl env
    exact le_congr hL_eq hR_eq hcomb

/-- Theorem 6 (Literal `[]`): FULL INDUCTIVE `n`-VARIABLE PYTHAGOREAN `p`-BIASED
    `(2,4)`-HYPERCONTRACTIVITY ON `DyadicTree n`! -/
theorem pythag_nvar_dyadic_tree_hc (u v : Nat) (hMpos : 0 < u * u + v * v) :
    ∀ {n : Nat} (F : DyadicTree n),
      Z.le (mul (pow (ofNat (u * u + v * v)) (3 * n)) (L4_p u v F))
           (sq (Er_p u v F))
  | 0, c =>
    le_of_eq (eq_trans (mul_comm one (pow4 c)) (mul_one (pow4 c)))
  | n + 1, (hi, lo) => by
    let u2 := ofNat (u * u)
    let v2 := ofNat (v * v)
    let M := ofNat (u * u + v * v)
    let c := ofNat (u * v * (u * u + u * v + v * v))
    let G := DyadicTree.map2 (fun h l => add (mul u2 h) (mul v2 l)) hi lo
    let H := DyadicTree.map2 sub hi lo
    let P3n := pow M (3 * n)
    have hP3n_nn : nonneg P3n := pow_nonneg (ofNat_nonneg _) (3 * n)
    have ihG : Z.le (mul P3n (treeSumW u2 v2 pow4 G)) (sq (Er_p u v G)) :=
      pythag_nvar_dyadic_tree_hc u v hMpos G
    have ihH : Z.le (mul P3n (treeSumW u2 v2 pow4 H)) (sq (Er_p u v H)) :=
      pythag_nvar_dyadic_tree_hc u v hMpos H
    have hcs := tree_cauchy_schwarz_sq u2 v2 (ofNat_nonneg _) (ofNat_nonneg _) G H
    have hcs_sc : Z.le (sq (mul P3n (treeSumW2 u2 v2 (fun g h => mul (sq g) (sq h)) G H)))
                       (sq (mul (Er_p u v G) (Er_p u v H))) := by
      let S22 := treeSumW2 u2 v2 (fun g h => mul (sq g) (sq h)) G H
      let SG4 := treeSumW u2 v2 pow4 G
      let SH4 := treeSumW u2 v2 pow4 H
      have h1 : Z.eq (sq (mul P3n S22)) (mul (sq P3n) (sq S22)) := by
        let env : Nat -> Z := fun | 0 => P3n | _ => S22
        exact poly_identity (PExpr.sq (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
                            (PExpr.mul (PExpr.sq (PExpr.var 0)) (PExpr.sq (PExpr.var 1))) rfl env
      have h2 := mul_le_mul_of_nonneg_left (sq_nonneg P3n) hcs
      have h3 : Z.eq (mul (sq P3n) (mul SG4 SH4)) (mul (mul P3n SG4) (mul P3n SH4)) := by
        let env : Nat -> Z := fun | 0 => P3n | 1 => SG4 | _ => SH4
        exact poly_identity (PExpr.mul (PExpr.sq (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
                            (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 2))) rfl env
      have hSG4_nn : nonneg (mul P3n SG4) := by
        have hnn : ∀ {m : Nat} (T : DyadicTree m), nonneg (treeSumW u2 v2 pow4 T) := by
          intro m; induction m with
          | zero => intro x; exact sq_nonneg (sq x)
          | succ r ihr => intro T; cases T with | mk a b => exact add_nonneg (mul_nonneg (ofNat_nonneg _) (ihr a)) (mul_nonneg (ofNat_nonneg _) (ihr b))
        exact mul_nonneg hP3n_nn (hnn G)
      have h4 : Z.le (mul (mul P3n SG4) (mul P3n SH4)) (mul (sq (Er_p u v G)) (sq (Er_p u v H))) := by
        have t1 := mul_le_mul_of_nonneg_left hSG4_nn ihH
        have t2 : Z.le (mul (mul P3n SG4) (sq (Er_p u v H))) (mul (sq (Er_p u v G)) (sq (Er_p u v H))) :=
          le_congr (mul_comm (sq (Er_p u v H)) (mul P3n SG4))
                   (mul_comm (sq (Er_p u v H)) (sq (Er_p u v G)))
                   (mul_le_mul_of_nonneg_left (sq_nonneg (Er_p u v H)) ihG)
        exact le_trans t1 t2
      have h5 : Z.eq (mul (sq (Er_p u v G)) (sq (Er_p u v H))) (sq (mul (Er_p u v G) (Er_p u v H))) := by
        let env : Nat -> Z := fun | 0 => Er_p u v G | _ => Er_p u v H
        exact poly_identity (PExpr.mul (PExpr.sq (PExpr.var 0)) (PExpr.sq (PExpr.var 1)))
                            (PExpr.sq (PExpr.mul (PExpr.var 0) (PExpr.var 1))) rfl env
      exact le_trans (le_of_eq h1) (le_trans h2 (le_trans (le_of_eq h3) (le_trans h4 (le_of_eq h5))))
    have hS22_nn : nonneg (mul P3n (treeSumW2 u2 v2 (fun g h => mul (sq g) (sq h)) G H)) := by
      have hnn : ∀ {m : Nat} (T1 T2 : DyadicTree m), nonneg (treeSumW2 u2 v2 (fun g h => mul (sq g) (sq h)) T1 T2) := by
        intro m; induction m with
        | zero => intro x y; exact mul_nonneg (sq_nonneg x) (sq_nonneg y)
        | succ r ihr => intro T1 T2; cases T1 with | mk a1 a0 => cases T2 with | mk b1 b0 =>
            exact add_nonneg (mul_nonneg (ofNat_nonneg _) (ihr a1 b1)) (mul_nonneg (ofNat_nonneg _) (ihr a0 b0))
      exact mul_nonneg hP3n_nn (hnn G H)
    have hcross : Z.le (mul P3n (treeSumW2 u2 v2 (fun g h => mul (sq g) (sq h)) G H))
                       (mul (Er_p u v G) (Er_p u v H)) :=
      le_of_sq_le_sq_nonneg hS22_nn (mul_nonneg (Er_p_nonneg u v G) (Er_p_nonneg u v H)) hcs_sc
    apply le_of_mul_le_mul_ofNat_left hMpos
    have hpt := mul_le_mul_of_nonneg_left hP3n_nn (treeSumW_leaf_pointwise_le u v hi lo)
    have hMpow : Z.eq (mul M (pow M (3 * (n + 1)))) (mul P3n (pow4 M)) := by
      have h3 : 3 * (n + 1) = 3 * n + 3 := rfl
      rw [h3]
      have hsplit := pow_add_eq M (3 * n) 3
      have hm4 : Z.eq (mul M (pow M 3)) (pow4 M) := by
        let env : Nat -> Z := fun _ => M
        exact poly_identity
          (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 0) (PExpr.const 1)))))
          (PExpr.pow4 (PExpr.var 0)) rfl env
      exact eq_trans (mul_congr_right M hsplit)
        (eq_trans (eq_symm (mul_assoc M P3n (pow M 3)))
          (eq_trans (mul_congr (mul_comm M P3n) (eq_refl (pow M 3)))
            (eq_trans (mul_assoc P3n M (pow M 3)) (mul_congr_right P3n hm4))))
    have hL_rel : Z.eq (mul M (mul (pow M (3 * (n + 1))) (L4_p u v (n := n + 1) (hi, lo))))
                       (mul P3n (add (mul u2 (treeSumW u2 v2 pow4 (DyadicTree.scale M hi)))
                                     (mul v2 (treeSumW u2 v2 pow4 (DyadicTree.scale M lo))))) := by
      have s1 := eq_symm (mul_assoc M (pow M (3 * (n + 1))) (L4_p u v (n := n + 1) (hi, lo)))
      have s2 := mul_congr hMpow (eq_refl (L4_p u v (n := n + 1) (hi, lo)))
      have s3 := mul_assoc P3n (pow4 M) (L4_p u v (n := n + 1) (hi, lo))
      have s4 : Z.eq (mul (pow4 M) (add (mul u2 (treeSumW u2 v2 pow4 hi)) (mul v2 (treeSumW u2 v2 pow4 lo))))
                     (add (mul u2 (treeSumW u2 v2 pow4 (DyadicTree.scale M hi)))
                          (mul v2 (treeSumW u2 v2 pow4 (DyadicTree.scale M lo)))) := by
        have d1 := mul_add (pow4 M) (mul u2 (treeSumW u2 v2 pow4 hi)) (mul v2 (treeSumW u2 v2 pow4 lo))
        have hsw (a b c : Z) : Z.eq (mul a (mul b c)) (mul b (mul a c)) :=
          eq_trans (eq_symm (mul_assoc a b c)) (eq_trans (mul_congr (mul_comm a b) (eq_refl c)) (mul_assoc b a c))
        exact eq_trans d1 (add_congr (eq_trans (hsw (pow4 M) u2 _) (mul_congr_right u2 (eq_symm (treeSumW_scale4 u2 v2 M hi))))
                                     (eq_trans (hsw (pow4 M) v2 _) (mul_congr_right v2 (eq_symm (treeSumW_scale4 u2 v2 M lo)))))
      exact eq_trans s1 (eq_trans s2 (eq_trans s3 (mul_congr_right P3n s4)))
    let SG4 := treeSumW u2 v2 pow4 G
    let S22 := treeSumW2 u2 v2 (fun g h => mul (sq g) (sq h)) G H
    let SH4 := treeSumW u2 v2 pow4 H
    have hR1 : Z.eq (mul P3n (mul M (add (add SG4 (mul (mul (ofNat 2) c) S22)) (mul (sq c) SH4))))
                    (mul M (add (add (mul P3n SG4) (mul (mul (ofNat 2) c) (mul P3n S22))) (mul (sq c) (mul P3n SH4)))) := by
      let env : Nat -> Z := fun | 0 => P3n | 1 => M | 2 => c | 3 => SG4 | 4 => S22 | _ => SH4
      exact poly_identity
        (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.add (PExpr.var 3) (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 2)) (PExpr.var 4))) (PExpr.mul (PExpr.sq (PExpr.var 2)) (PExpr.var 5)))))
        (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 4)))) (PExpr.mul (PExpr.sq (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 5))))) rfl env
    have hR2 : Z.le (mul M (add (add (mul P3n SG4) (mul (mul (ofNat 2) c) (mul P3n S22))) (mul (sq c) (mul P3n SH4))))
                    (mul M (add (add (sq (Er_p u v G)) (mul (mul (ofNat 2) c) (mul (Er_p u v G) (Er_p u v H)))) (mul (sq c) (sq (Er_p u v H))))) :=
      mul_le_mul_of_nonneg_left (ofNat_nonneg _)
        (add_le_add (add_le_add ihG (mul_le_mul_of_nonneg_left (mul_nonneg (ofNat_nonneg 2) (ofNat_nonneg _)) hcross))
                    (mul_le_mul_of_nonneg_left (sq_nonneg c) ihH))
    have hR3 : Z.eq (add (add (sq (Er_p u v G)) (mul (mul (ofNat 2) c) (mul (Er_p u v G) (Er_p u v H)))) (mul (sq c) (sq (Er_p u v H))))
                    (sq (add (Er_p u v G) (mul c (Er_p u v H)))) := by
      let env : Nat -> Z := fun | 0 => Er_p u v G | 1 => Er_p u v H | _ => c
      exact poly_identity
        (PExpr.add (PExpr.add (PExpr.sq (PExpr.var 0)) (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 1))))
                   (PExpr.mul (PExpr.sq (PExpr.var 2)) (PExpr.sq (PExpr.var 1))))
        (PExpr.sq (PExpr.add (PExpr.var 0) (PExpr.mul (PExpr.var 2) (PExpr.var 1)))) rfl env
    exact le_trans (le_of_eq hL_rel) (le_trans hpt (le_trans (le_of_eq hR1) (le_trans hR2 (le_of_eq (mul_congr_right M hR3)))))

/-! ### 6. Bilinear Real-Free Global `(2,4)`-HC for ALL Rational `p = a/(a+q)` (Literal `[]`) -/

private def e_bilinear_diff : PExpr :=
  let ea := PExpr.var 0; let eq_ := PExpr.var 1; let eG1 := PExpr.var 2; let eH1 := PExpr.var 3; let eG2 := PExpr.var 4; let eH2 := PExpr.var 5
  let eb := PExpr.add ea eq_; let eb3 := PExpr.mul eb (PExpr.sq eb); let eaq := PExpr.mul ea eq_
  let elhs := PExpr.add (PExpr.mul ea (PExpr.mul (PExpr.sq (PExpr.add (PExpr.mul (PExpr.const 2) eG1) (PExpr.mul eq_ eH1)))
                                                 (PExpr.sq (PExpr.add (PExpr.mul (PExpr.const 2) eG2) (PExpr.mul eq_ eH2)))))
                        (PExpr.mul eq_ (PExpr.mul (PExpr.sq (PExpr.sub (PExpr.mul (PExpr.const 2) eG1) (PExpr.mul ea eH1)))
                                                  (PExpr.sq (PExpr.sub (PExpr.mul (PExpr.const 2) eG2) (PExpr.mul ea eH2)))))
  let erhs := PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (PExpr.const 16) eb) (PExpr.mul (PExpr.sq eG1) (PExpr.sq eG2)))
                                   (PExpr.mul (PExpr.mul (PExpr.const 16) (PExpr.mul eaq eb))
                                              (PExpr.add (PExpr.mul (PExpr.sq eG1) (PExpr.sq eH2)) (PExpr.mul (PExpr.sq eG2) (PExpr.sq eH1)))))
                        (PExpr.mul (PExpr.mul (PExpr.const 3) (PExpr.mul eaq eb3)) (PExpr.mul (PExpr.sq eH1) (PExpr.sq eH2)))
  PExpr.sub erhs elhs

private def e_bilinear_sos : PExpr :=
  let ea := PExpr.var 0; let eq_ := PExpr.var 1; let eG1 := PExpr.var 2; let eH1 := PExpr.var 3; let eG2 := PExpr.var 4; let eH2 := PExpr.var 5
  let eb := PExpr.add ea eq_; let eaq := PExpr.mul ea eq_
  let es1 := PExpr.mul (PExpr.mul (PExpr.const 8) (PExpr.mul eaq eb)) (PExpr.sq (PExpr.sub (PExpr.mul eG1 eH2) (PExpr.mul eG2 eH1)))
  let es2 := PExpr.mul (PExpr.mul eaq eb) (PExpr.sq (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.mul eG1 eH2)) (PExpr.mul (PExpr.sub eq_ ea) (PExpr.mul eH1 eH2))))
  let es3 := PExpr.mul (PExpr.mul eaq eb) (PExpr.sq (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.mul eG2 eH1)) (PExpr.mul (PExpr.sub eq_ ea) (PExpr.mul eH1 eH2))))
  let es4 := PExpr.mul (PExpr.mul (PExpr.const 11) (PExpr.mul (PExpr.sq eaq) eb)) (PExpr.mul (PExpr.sq eH1) (PExpr.sq eH2))
  PExpr.add (PExpr.add (PExpr.add es1 es2) es3) es4

private theorem h_bilinear_zero : toPoly (PExpr.sub e_bilinear_diff e_bilinear_sos) = [] := rfl

/-- Theorem 7 (Literal `[]`): Exact 4-Term SOS Bilinear 1-Bit Global `(2,4)`-HC Identity
    for ALL `a, q, G1, H1, G2, H2 : Z` (`b = a + q`, `p = a/b`, `rho = 1/2`, `G_i` at scale `b`). -/
theorem bilinear_1bit_sos (a q G1 H1 G2 H2 : Z) :
    let b := add a q
    let b3 := mul b (sq b)
    let aq := mul a q
    let lhs := add (mul a (mul (sq (add (mul (ofNat 2) G1) (mul q H1)))
                               (sq (add (mul (ofNat 2) G2) (mul q H2)))))
                   (mul q (mul (sq (sub (mul (ofNat 2) G1) (mul a H1)))
                               (sq (sub (mul (ofNat 2) G2) (mul a H2)))))
    let rhs := add (add (mul (mul (ofNat 16) b) (mul (sq G1) (sq G2)))
                        (mul (mul (ofNat 16) (mul aq b)) (add (mul (sq G1) (sq H2)) (mul (sq G2) (sq H1)))))
                   (mul (mul (ofNat 3) (mul aq b3)) (mul (sq H1) (sq H2)))
    let s1 := mul (mul (ofNat 8) (mul aq b)) (sq (sub (mul G1 H2) (mul G2 H1)))
    let s2 := mul (mul aq b) (sq (sub (mul (ofNat 2) (mul G1 H2)) (mul (sub q a) (mul H1 H2))))
    let s3 := mul (mul aq b) (sq (sub (mul (ofNat 2) (mul G2 H1)) (mul (sub q a) (mul H1 H2))))
    let s4 := mul (mul (ofNat 11) (mul (sq aq) b)) (mul (sq H1) (sq H2))
    Z.eq (sub rhs lhs) (add (add (add s1 s2) s3) s4) :=
  poly_identity e_bilinear_diff e_bilinear_sos h_bilinear_zero
    (fun | 0 => a | 1 => q | 2 => G1 | 3 => H1 | 4 => G2 | _ => H2)

def exp4_Tp_scaled (a q : Nat) : {n : Nat} -> DyadicTree n -> DyadicTree n -> Z
  | 0, x1, x2 => mul (sq x1) (sq x2)
  | _ + 1, (h1, l1), (h2, l2) =>
    let za := ofNat a
    let zq := ofNat q
    let G1 := DyadicTree.map2 (fun x y => add (mul za x) (mul zq y)) h1 l1
    let H1 := DyadicTree.map2 sub h1 l1
    let G2 := DyadicTree.map2 (fun x y => add (mul za x) (mul zq y)) h2 l2
    let H2 := DyadicTree.map2 sub h2 l2
    let F1_hi := DyadicTree.map2 (fun g h => add (mul (ofNat 2) g) (mul zq h)) G1 H1
    let F1_lo := DyadicTree.map2 (fun g h => sub (mul (ofNat 2) g) (mul za h)) G1 H1
    let F2_hi := DyadicTree.map2 (fun g h => add (mul (ofNat 2) g) (mul zq h)) G2 H2
    let F2_lo := DyadicTree.map2 (fun g h => sub (mul (ofNat 2) g) (mul za h)) G2 H2
    add (mul za (exp4_Tp_scaled a q F1_hi F2_hi))
        (mul zq (exp4_Tp_scaled a q F1_lo F2_lo))

def B_half_scaled (a q : Nat) : {n : Nat} -> DyadicTree n -> DyadicTree n -> Z
  | 0, x1, x2 => mul (sq x1) (sq x2)
  | _ + 1, (h1, l1), (h2, l2) =>
    let za := ofNat a
    let zq := ofNat q
    let b := a + q
    let aq := a * q
    let G1 := DyadicTree.map2 (fun x y => add (mul za x) (mul zq y)) h1 l1
    let H1 := DyadicTree.map2 sub h1 l1
    let G2 := DyadicTree.map2 (fun x y => add (mul za x) (mul zq y)) h2 l2
    let H2 := DyadicTree.map2 sub h2 l2
    let cGG := ofNat (16 * b)
    let cGH := ofNat (24 * aq * b)
    let cHH := ofNat (4 * aq * b * b * b + 32 * aq * aq * b)
    add (add (mul cGG (B_half_scaled a q G1 G2))
             (mul cGH (add (B_half_scaled a q G1 H2) (B_half_scaled a q H1 G2))))
        (mul cHH (B_half_scaled a q H1 H2))

theorem bilinear_scaled_1bit (a q : Nat) (G1 H1 G2 H2 : Z) :
    Z.le (add (mul (ofNat a) (mul (sq (add (mul (ofNat 2) G1) (mul (ofNat q) H1)))
                                  (sq (add (mul (ofNat 2) G2) (mul (ofNat q) H2)))))
              (mul (ofNat q) (mul (sq (sub (mul (ofNat 2) G1) (mul (ofNat a) H1)))
                                  (sq (sub (mul (ofNat 2) G2) (mul (ofNat a) H2))))))
         (add (add (mul (ofNat (16 * (a + q))) (mul (sq G1) (sq G2)))
                   (mul (ofNat (24 * (a * q) * (a + q))) (add (mul (sq G1) (sq H2)) (mul (sq G2) (sq H1)))))
              (mul (ofNat (4 * (a * q) * (a + q) * (a + q) * (a + q) + 32 * (a * q) * (a * q) * (a + q)))
                   (mul (sq H1) (sq H2)))) := by
  let za := ofNat a
  let zq := ofNat q
  let zb := add za zq
  let zaq := mul za zq
  let zb3 := mul zb (sq zb)
  have h1 := bilinear_1bit_sos za zq G1 H1 G2 H2
  have hle_tight :
      Z.le (add (mul za (mul (sq (add (mul (ofNat 2) G1) (mul zq H1))) (sq (add (mul (ofNat 2) G2) (mul zq H2)))))
                (mul zq (mul (sq (sub (mul (ofNat 2) G1) (mul za H1))) (sq (sub (mul (ofNat 2) G2) (mul za H2))))))
           (add (add (mul (mul (ofNat 16) zb) (mul (sq G1) (sq G2)))
                     (mul (mul (ofNat 16) (mul zaq zb)) (add (mul (sq G1) (sq H2)) (mul (sq G2) (sq H1)))))
                (mul (mul (ofNat 3) (mul zaq zb3)) (mul (sq H1) (sq H2)))) := by
    apply le_of_sub_nonneg
    have hnn_aqb : nonneg (mul zaq zb) := mul_nonneg (mul_nonneg (ofNat_nonneg a) (ofNat_nonneg q)) (add_nonneg (ofNat_nonneg a) (ofNat_nonneg q))
    have hsos : nonneg (add (add (add (mul (mul (ofNat 8) (mul zaq zb)) (sq (sub (mul G1 H2) (mul G2 H1))))
                                      (mul (mul zaq zb) (sq (sub (mul (ofNat 2) (mul G1 H2)) (mul (sub zq za) (mul H1 H2))))))
                                 (mul (mul zaq zb) (sq (sub (mul (ofNat 2) (mul G2 H1)) (mul (sub zq za) (mul H1 H2))))))
                            (mul (mul (ofNat 11) (mul (sq zaq) zb)) (mul (sq H1) (sq H2)))) :=
      add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg 8) hnn_aqb) (sq_nonneg _))
                      (mul_nonneg hnn_aqb (sq_nonneg _)))
          (mul_nonneg hnn_aqb (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (ofNat_nonneg 11) (mul_nonneg (sq_nonneg zaq) (add_nonneg (ofNat_nonneg a) (ofNat_nonneg q))))
                    (mul_nonneg (sq_nonneg H1) (sq_nonneg H2)))
    exact le_congr (eq_refl zero) (eq_symm h1) hsos
  -- Now compare tight coefficients (16*b, 16*aq*b, 3*aq*b^3) <= (16*b, 24*aq*b, 4*aq*b^3 + 32*aq^2*b)!
  have hnat_le {x y : Nat} (h : x <= y) : Z.le (ofNat x) (ofNat y) := by
    change x + 0 <= y + 0; rw [Nat.add_zero, Nat.add_zero]; exact h
  have hc1 : Z.eq (mul (ofNat 16) zb) (ofNat (16 * (a + q))) :=
    eq_symm (eq_trans (ofNat_mul_eq 16 (a + q)) (mul_congr_right (ofNat 16) (ofNat_add_eq a q)))
  have hc2 : Z.eq (mul (ofNat 16) (mul zaq zb)) (ofNat (16 * (a * q) * (a + q))) := by
    have t := eq_trans (ofNat_mul_eq (16 * (a * q)) (a + q))
                       (mul_congr (eq_trans (ofNat_mul_eq 16 (a * q)) (mul_congr_right (ofNat 16) (ofNat_mul_eq a q)))
                                  (ofNat_add_eq a q))
    exact eq_symm (eq_trans t (mul_assoc (ofNat 16) zaq zb))
  have hc3 : Z.eq (mul (ofNat 3) (mul zaq zb3)) (ofNat (3 * (a * q) * (a + q) * (a + q) * (a + q))) := by
    have hb2 : Z.eq (ofNat ((a + q) * (a + q))) (sq zb) :=
      eq_trans (ofNat_mul_eq (a + q) (a + q)) (mul_congr (ofNat_add_eq a q) (ofNat_add_eq a q))
    have hb3 : Z.eq (ofNat ((a + q) * ((a + q) * (a + q)))) zb3 :=
      eq_trans (ofNat_mul_eq (a + q) ((a + q) * (a + q))) (mul_congr (ofNat_add_eq a q) hb2)
    have hr : 3 * (a * q) * (a + q) * (a + q) * (a + q) = 3 * ((a * q) * ((a + q) * ((a + q) * (a + q)))) := by
      rw [nat_mul_assoc 3 (a * q) (a + q), nat_mul_assoc 3 ((a * q) * (a + q)) (a + q),
          nat_mul_assoc 3 ((a * q) * (a + q) * (a + q)) (a + q),
          nat_mul_assoc (a * q) (a + q) (a + q), nat_mul_assoc (a * q) ((a + q) * (a + q)) (a + q),
          nat_mul_assoc (a + q) (a + q) (a + q)]
    rw [hr]
    exact eq_symm (eq_trans (ofNat_mul_eq 3 _) (mul_congr_right (ofNat 3) (eq_trans (ofNat_mul_eq (a * q) _) (mul_congr (ofNat_mul_eq a q) hb3))))
  have hle_c2 : Z.le (ofNat (16 * (a * q) * (a + q))) (ofNat (24 * (a * q) * (a + q))) := by
    apply hnat_le
    rw [nat_mul_assoc 16 (a * q) (a + q), nat_mul_assoc 24 (a * q) (a + q),
        Nat.mul_comm 16, Nat.mul_comm 24]
    exact nat_mul_le_mul_left ((a * q) * (a + q)) (by decide)
  have hle_c3 : Z.le (ofNat (3 * (a * q) * (a + q) * (a + q) * (a + q)))
                     (ofNat (4 * (a * q) * (a + q) * (a + q) * (a + q) + 32 * (a * q) * (a * q) * (a + q))) := by
    apply hnat_le
    have h34 : 3 * (a * q) * (a + q) * (a + q) * (a + q) <= 4 * (a * q) * (a + q) * (a + q) * (a + q) := by
      rw [nat_mul_assoc 3 (a * q), nat_mul_assoc 3, nat_mul_assoc 3,
          nat_mul_assoc 4 (a * q), nat_mul_assoc 4, nat_mul_assoc 4,
          Nat.mul_comm 3, Nat.mul_comm 4]
      exact nat_mul_le_mul_left _ (by decide)
    exact Nat.le_trans h34 (nat_le_add_right _ _)
  have hstep2 : Z.le (add (add (mul (mul (ofNat 16) zb) (mul (sq G1) (sq G2)))
                               (mul (mul (ofNat 16) (mul zaq zb)) (add (mul (sq G1) (sq H2)) (mul (sq G2) (sq H1)))))
                          (mul (mul (ofNat 3) (mul zaq zb3)) (mul (sq H1) (sq H2))))
                     (add (add (mul (ofNat (16 * (a + q))) (mul (sq G1) (sq G2)))
                               (mul (ofNat (24 * (a * q) * (a + q))) (add (mul (sq G1) (sq H2)) (mul (sq G2) (sq H1)))))
                          (mul (ofNat (4 * (a * q) * (a + q) * (a + q) * (a + q) + 32 * (a * q) * (a * q) * (a + q)))
                               (mul (sq H1) (sq H2)))) :=
    add_le_add
      (add_le_add (le_of_eq (mul_congr hc1 (eq_refl _)))
        (le_congr (mul_congr (eq_symm hc2) (eq_refl _)) (eq_refl _)
          (le_congr (mul_comm _ _) (mul_comm _ _)
            (mul_le_mul_of_nonneg_left (add_nonneg (mul_nonneg (sq_nonneg G1) (sq_nonneg H2)) (mul_nonneg (sq_nonneg G2) (sq_nonneg H1))) hle_c2))))
      (le_congr (mul_congr (eq_symm hc3) (eq_refl _)) (eq_refl _)
        (le_congr (mul_comm _ _) (mul_comm _ _)
          (mul_le_mul_of_nonneg_left (mul_nonneg (sq_nonneg H1) (sq_nonneg H2)) hle_c3)))
  exact le_trans hle_tight hstep2

def treeEq : {n : Nat} -> DyadicTree n -> DyadicTree n -> Prop
  | 0, x, y => Z.eq x y
  | _ + 1, (h1, l1), (h2, l2) => treeEq h1 h2 ∧ treeEq l1 l2

private theorem treeEq_trans : ∀ {m : Nat} {x y z : DyadicTree m}, treeEq x y -> treeEq y z -> treeEq x z
  | 0, _, _, _, h1, h2 => eq_trans h1 h2
  | _ + 1, (_, _), (_, _), (_, _), h1, h2 =>
    And.intro (treeEq_trans h1.1 h2.1) (treeEq_trans h1.2 h2.2)

private theorem treeEq_map2 (op : Z -> Z -> Z)
    (hop : ∀ {x1 x2 y1 y2}, Z.eq x1 x2 -> Z.eq y1 y2 -> Z.eq (op x1 y1) (op x2 y2)) :
    ∀ {n : Nat} {t1 t2 u1 u2 : DyadicTree n}, treeEq t1 t2 -> treeEq u1 u2 ->
      treeEq (DyadicTree.map2 op t1 u1) (DyadicTree.map2 op t2 u2)
  | 0, _, _, _, _, ht, hu => hop ht hu
  | _ + 1, (_, _), (_, _), (_, _), (_, _), ht, hu =>
    And.intro (treeEq_map2 op hop ht.1 hu.1) (treeEq_map2 op hop ht.2 hu.2)

private theorem exp4_Tp_scaled_congr (a q : Nat) :
    ∀ {n : Nat} {f1 f1' f2 f2' : DyadicTree n},
      treeEq f1 f1' -> treeEq f2 f2' ->
      Z.eq (exp4_Tp_scaled a q f1 f2) (exp4_Tp_scaled a q f1' f2')
  | 0, _, _, _, _, h1, h2 =>
    mul_congr (mul_congr h1 h1) (mul_congr h2 h2)
  | _ + 1, (_, _), (_, _), (_, _), (_, _), h1, h2 => by
    have hG : ∀ {m : Nat} {a1 a2 b1 b2 : DyadicTree m}, treeEq a1 a2 -> treeEq b1 b2 ->
        treeEq (DyadicTree.map2 (fun x y => add (mul (ofNat a) x) (mul (ofNat q) y)) a1 b1)
               (DyadicTree.map2 (fun x y => add (mul (ofNat a) x) (mul (ofNat q) y)) a2 b2) :=
      fun ha hb => treeEq_map2 _ (fun hx hy => add_congr (mul_congr_right _ hx) (mul_congr_right _ hy)) ha hb
    have hH : ∀ {m : Nat} {a1 a2 b1 b2 : DyadicTree m}, treeEq a1 a2 -> treeEq b1 b2 ->
        treeEq (DyadicTree.map2 sub a1 b1) (DyadicTree.map2 sub a2 b2) :=
      fun ha hb => treeEq_map2 _ (fun hx hy => add_congr hx (neg_congr hy)) ha hb
    have hFhi : ∀ {m : Nat} {a1 a2 b1 b2 : DyadicTree m}, treeEq a1 a2 -> treeEq b1 b2 ->
        treeEq (DyadicTree.map2 (fun g h => add (mul (ofNat 2) g) (mul (ofNat q) h)) a1 b1)
               (DyadicTree.map2 (fun g h => add (mul (ofNat 2) g) (mul (ofNat q) h)) a2 b2) :=
      fun ha hb => treeEq_map2 _ (fun hx hy => add_congr (mul_congr_right _ hx) (mul_congr_right _ hy)) ha hb
    have hFlo : ∀ {m : Nat} {a1 a2 b1 b2 : DyadicTree m}, treeEq a1 a2 -> treeEq b1 b2 ->
        treeEq (DyadicTree.map2 (fun g h => sub (mul (ofNat 2) g) (mul (ofNat a) h)) a1 b1)
               (DyadicTree.map2 (fun g h => sub (mul (ofNat 2) g) (mul (ofNat a) h)) a2 b2) :=
      fun ha hb => treeEq_map2 _ (fun hx hy => add_congr (mul_congr_right _ hx) (neg_congr (mul_congr_right _ hy))) ha hb
    exact add_congr
      (mul_congr_right (ofNat a) (exp4_Tp_scaled_congr a q (hFhi (hG h1.1 h1.2) (hH h1.1 h1.2)) (hFhi (hG h2.1 h2.2) (hH h2.1 h2.2))))
      (mul_congr_right (ofNat q) (exp4_Tp_scaled_congr a q (hFlo (hG h1.1 h1.2) (hH h1.1 h1.2)) (hFlo (hG h2.1 h2.2) (hH h2.1 h2.2))))

private theorem treeEq_comm_lin (c1 c2 d1 d2 : Z) :
    ∀ {n : Nat} (gH gL hH hL : DyadicTree n),
      treeEq
        (DyadicTree.map2 (fun x y => add (mul d1 x) (mul d2 y))
          (DyadicTree.map2 (fun x y => add (mul c1 x) (mul c2 y)) gH hH)
          (DyadicTree.map2 (fun x y => add (mul c1 x) (mul c2 y)) gL hL))
        (DyadicTree.map2 (fun x y => add (mul c1 x) (mul c2 y))
          (DyadicTree.map2 (fun x y => add (mul d1 x) (mul d2 y)) gH gL)
          (DyadicTree.map2 (fun x y => add (mul d1 x) (mul d2 y)) hH hL))
  | 0, gh, gl, hh, hl => by
    let env : Nat -> Z := fun | 0 => c1 | 1 => c2 | 2 => d1 | 3 => d2 | 4 => gh | 5 => gl | 6 => hh | _ => hl
    exact poly_identity
      (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 6))))
                 (PExpr.mul (PExpr.var 3) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 5)) (PExpr.mul (PExpr.var 1) (PExpr.var 7)))))
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 5))))
                 (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 6)) (PExpr.mul (PExpr.var 3) (PExpr.var 7))))) rfl env
  | _ + 1, (gh1, gh0), (gl1, gl0), (hh1, hh0), (hl1, hl0) =>
    And.intro (treeEq_comm_lin c1 c2 d1 d2 gh1 gl1 hh1 hl1) (treeEq_comm_lin c1 c2 d1 d2 gh0 gl0 hh0 hl0)

private theorem treeEq_comm_sub_add (c1 c2 : Z) :
    ∀ {n : Nat} (gH gL hH hL : DyadicTree n),
      treeEq
        (DyadicTree.map2 sub
          (DyadicTree.map2 (fun x y => add (mul c1 x) (mul c2 y)) gH hH)
          (DyadicTree.map2 (fun x y => add (mul c1 x) (mul c2 y)) gL hL))
        (DyadicTree.map2 (fun x y => add (mul c1 x) (mul c2 y))
          (DyadicTree.map2 sub gH gL)
          (DyadicTree.map2 sub hH hL))
  | 0, gh, gl, hh, hl => by
    let env : Nat -> Z := fun | 0 => c1 | 1 => c2 | 2 => gh | 3 => gl | 4 => hh | _ => hl
    exact poly_identity
      (PExpr.sub (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 4)))
                 (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 5))))
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 2) (PExpr.var 3)))
                 (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.var 4) (PExpr.var 5)))) rfl env
  | _ + 1, (gh1, gh0), (gl1, gl0), (hh1, hh0), (hl1, hl0) =>
    And.intro (treeEq_comm_sub_add c1 c2 gh1 gl1 hh1 hl1) (treeEq_comm_sub_add c1 c2 gh0 gl0 hh0 hl0)

private theorem treeEq_comm_lin_sub (d1 d2 c1 c2 : Z) :
    ∀ {n : Nat} (gH gL hH hL : DyadicTree n),
      treeEq
        (DyadicTree.map2 (fun x y => add (mul d1 x) (mul d2 y))
          (DyadicTree.map2 (fun x y => sub (mul c1 x) (mul c2 y)) gH hH)
          (DyadicTree.map2 (fun x y => sub (mul c1 x) (mul c2 y)) gL hL))
        (DyadicTree.map2 (fun x y => sub (mul c1 x) (mul c2 y))
          (DyadicTree.map2 (fun x y => add (mul d1 x) (mul d2 y)) gH gL)
          (DyadicTree.map2 (fun x y => add (mul d1 x) (mul d2 y)) hH hL))
  | 0, gh, gl, hh, hl => by
    let env : Nat -> Z := fun | 0 => c1 | 1 => c2 | 2 => d1 | 3 => d2 | 4 => gh | 5 => gl | 6 => hh | _ => hl
    exact poly_identity
      (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 6))))
                 (PExpr.mul (PExpr.var 3) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 5)) (PExpr.mul (PExpr.var 1) (PExpr.var 7)))))
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 5))))
                 (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 6)) (PExpr.mul (PExpr.var 3) (PExpr.var 7))))) rfl env
  | _ + 1, (gh1, gh0), (gl1, gl0), (hh1, hh0), (hl1, hl0) =>
    And.intro (treeEq_comm_lin_sub d1 d2 c1 c2 gh1 gl1 hh1 hl1) (treeEq_comm_lin_sub d1 d2 c1 c2 gh0 gl0 hh0 hl0)

private theorem treeEq_comm_sub_sub (c1 c2 : Z) :
    ∀ {n : Nat} (gH gL hH hL : DyadicTree n),
      treeEq
        (DyadicTree.map2 sub
          (DyadicTree.map2 (fun x y => sub (mul c1 x) (mul c2 y)) gH hH)
          (DyadicTree.map2 (fun x y => sub (mul c1 x) (mul c2 y)) gL hL))
        (DyadicTree.map2 (fun x y => sub (mul c1 x) (mul c2 y))
          (DyadicTree.map2 sub gH gL)
          (DyadicTree.map2 sub hH hL))
  | 0, gh, gl, hh, hl => by
    let env : Nat -> Z := fun | 0 => c1 | 1 => c2 | 2 => gh | 3 => gl | 4 => hh | _ => hl
    exact poly_identity
      (PExpr.sub (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 4)))
                 (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 5))))
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 2) (PExpr.var 3)))
                 (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.var 4) (PExpr.var 5)))) rfl env
  | _ + 1, (gh1, gh0), (gl1, gl0), (hh1, hh0), (hl1, hl0) =>
    And.intro (treeEq_comm_sub_sub c1 c2 gh1 gl1 hh1 hl1) (treeEq_comm_sub_sub c1 c2 gh0 gl0 hh0 hl0)

private theorem treeEq_comm_flo_fhi (za zq : Z) :
    ∀ {m : Nat} (a1 a2 b1 b2 : DyadicTree m),
      treeEq
        (DyadicTree.map2 (fun x y => sub (mul (ofNat 2) x) (mul za y))
          (DyadicTree.map2 (fun x y => add (mul (ofNat 2) x) (mul zq y)) a1 b1)
          (DyadicTree.map2 (fun x y => add (mul (ofNat 2) x) (mul zq y)) a2 b2))
        (DyadicTree.map2 (fun x y => add (mul (ofNat 2) x) (mul zq y))
          (DyadicTree.map2 (fun x y => sub (mul (ofNat 2) x) (mul za y)) a1 a2)
          (DyadicTree.map2 (fun x y => sub (mul (ofNat 2) x) (mul za y)) b1 b2))
  | 0, a1, a2, b1, b2 => by
    let env : Nat -> Z := fun | 0 => za | 1 => zq | 2 => a1 | 3 => a2 | 4 => b1 | _ => b2
    exact poly_identity
      (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.add (PExpr.mul (PExpr.const 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 4))))
                 (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.mul (PExpr.const 2) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 5)))))
      (PExpr.add (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 3))))
                 (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 0) (PExpr.var 5))))) rfl env
  | _ + 1, (_, _), (_, _), (_, _), (_, _) =>
    And.intro (treeEq_comm_flo_fhi za zq _ _ _ _) (treeEq_comm_flo_fhi za zq _ _ _ _)

private theorem treeEq_comm_flo_flo (za : Z) :
    ∀ {m : Nat} (a1 a2 b1 b2 : DyadicTree m),
      treeEq
        (DyadicTree.map2 (fun x y => sub (mul (ofNat 2) x) (mul za y))
          (DyadicTree.map2 (fun x y => sub (mul (ofNat 2) x) (mul za y)) a1 b1)
          (DyadicTree.map2 (fun x y => sub (mul (ofNat 2) x) (mul za y)) a2 b2))
        (DyadicTree.map2 (fun x y => sub (mul (ofNat 2) x) (mul za y))
          (DyadicTree.map2 (fun x y => sub (mul (ofNat 2) x) (mul za y)) a1 a2)
          (DyadicTree.map2 (fun x y => sub (mul (ofNat 2) x) (mul za y)) b1 b2))
  | 0, a1, a2, b1, b2 => by
    let env : Nat -> Z := fun | 0 => za | 1 => a1 | 2 => a2 | 3 => b1 | _ => b2
    exact poly_identity
      (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 3))))
                 (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 4)))))
      (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 2))))
                 (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.const 2) (PExpr.var 3)) (PExpr.mul (PExpr.var 0) (PExpr.var 4))))) rfl env
  | _ + 1, (_, _), (_, _), (_, _), (_, _) =>
    And.intro (treeEq_comm_flo_flo za _ _ _ _) (treeEq_comm_flo_flo za _ _ _ _)

private theorem bilinear_step (a q : Nat) :
    ∀ {n : Nat} (G1 H1 G2 H2 : DyadicTree n),
      Z.le (add (mul (ofNat a) (exp4_Tp_scaled a q
                  (DyadicTree.map2 (fun g h => add (mul (ofNat 2) g) (mul (ofNat q) h)) G1 H1)
                  (DyadicTree.map2 (fun g h => add (mul (ofNat 2) g) (mul (ofNat q) h)) G2 H2)))
                (mul (ofNat q) (exp4_Tp_scaled a q
                  (DyadicTree.map2 (fun g h => sub (mul (ofNat 2) g) (mul (ofNat a) h)) G1 H1)
                  (DyadicTree.map2 (fun g h => sub (mul (ofNat 2) g) (mul (ofNat a) h)) G2 H2))))
           (add (add (mul (ofNat (16 * (a + q))) (exp4_Tp_scaled a q G1 G2))
                     (mul (ofNat (24 * (a * q) * (a + q))) (add (exp4_Tp_scaled a q G1 H2) (exp4_Tp_scaled a q H1 G2))))
                (mul (ofNat (4 * (a * q) * (a + q) * (a + q) * (a + q) + 32 * (a * q) * (a * q) * (a + q))) (exp4_Tp_scaled a q H1 H2)))
  | 0, g1, h1, g2, h2 =>
    le_congr (eq_refl _)
      (add_congr (add_congr (eq_refl _) (mul_congr_right _ (add_congr (eq_refl _) (mul_comm (sq g2) (sq h1))))) (eq_refl _))
      (bilinear_scaled_1bit a q g1 h1 g2 h2)
  | n' + 1, (g1h, g1l), (h1h, h1l), (g2h, g2l), (h2h, h2l) => by
    let za := ofNat a
    let zq := ofNat q
    let cGG := ofNat (16 * (a + q))
    let cGH := ofNat (24 * (a * q) * (a + q))
    let cHH := ofNat (4 * (a * q) * (a + q) * (a + q) * (a + q) + 32 * (a * q) * (a * q) * (a + q))
    let mkG {m : Nat} (hi lo : DyadicTree m) := DyadicTree.map2 (fun x y => add (mul za x) (mul zq y)) hi lo
    let mkH {m : Nat} (hi lo : DyadicTree m) := DyadicTree.map2 sub hi lo
    let mkFhi {m : Nat} (g h : DyadicTree m) := DyadicTree.map2 (fun x y => add (mul (ofNat 2) x) (mul zq y)) g h
    let mkFlo {m : Nat} (g h : DyadicTree m) := DyadicTree.map2 (fun x y => sub (mul (ofNat 2) x) (mul za y)) g h
    let G1_hi := mkFhi (mkG g1h g1l) (mkH g1h g1l)
    let G1_lo := mkFlo (mkG g1h g1l) (mkH g1h g1l)
    let H1_hi := mkFhi (mkG h1h h1l) (mkH h1h h1l)
    let H1_lo := mkFlo (mkG h1h h1l) (mkH h1h h1l)
    let G2_hi := mkFhi (mkG g2h g2l) (mkH g2h g2l)
    let G2_lo := mkFlo (mkG g2h g2l) (mkH g2h g2l)
    let H2_hi := mkFhi (mkG h2h h2l) (mkH h2h h2l)
    let H2_lo := mkFlo (mkG h2h h2l) (mkH h2h h2l)
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left (ofNat_nonneg a) (bilinear_step a q G1_hi H1_hi G2_hi H2_hi))
      (mul_le_mul_of_nonneg_left (ofNat_nonneg q) (bilinear_step a q G1_lo H1_lo G2_lo H2_lo))
    have comm_hh (gh gl hh hl : DyadicTree n') :
        treeEq (mkFhi (mkG (mkFhi gh hh) (mkFhi gl hl)) (mkH (mkFhi gh hh) (mkFhi gl hl)))
               (mkFhi (mkFhi (mkG gh gl) (mkH gh gl)) (mkFhi (mkG hh hl) (mkH hh hl))) :=
      treeEq_trans
        (treeEq_map2 (fun x y => add (mul (ofNat 2) x) (mul zq y))
          (fun hx hy => add_congr (mul_congr_right (ofNat 2) hx) (mul_congr_right zq hy))
          (treeEq_comm_lin (ofNat 2) zq za zq gh gl hh hl) (treeEq_comm_sub_add (ofNat 2) zq gh gl hh hl))
        (treeEq_comm_lin (ofNat 2) zq (ofNat 2) zq (mkG gh gl) (mkH gh gl) (mkG hh hl) (mkH hh hl))
    have comm_hl (gh gl hh hl : DyadicTree n') :
        treeEq (mkFlo (mkG (mkFhi gh hh) (mkFhi gl hl)) (mkH (mkFhi gh hh) (mkFhi gl hl)))
               (mkFhi (mkFlo (mkG gh gl) (mkH gh gl)) (mkFlo (mkG hh hl) (mkH hh hl))) :=
      treeEq_trans
        (treeEq_map2 (fun x y => sub (mul (ofNat 2) x) (mul za y))
          (fun hx hy => add_congr (mul_congr_right (ofNat 2) hx) (neg_congr (mul_congr_right za hy)))
          (treeEq_comm_lin (ofNat 2) zq za zq gh gl hh hl) (treeEq_comm_sub_add (ofNat 2) zq gh gl hh hl))
        (treeEq_comm_flo_fhi za zq (mkG gh gl) (mkH gh gl) (mkG hh hl) (mkH hh hl))
    have comm_lh (gh gl hh hl : DyadicTree n') :
        treeEq (mkFhi (mkG (mkFlo gh hh) (mkFlo gl hl)) (mkH (mkFlo gh hh) (mkFlo gl hl)))
               (mkFlo (mkFhi (mkG gh gl) (mkH gh gl)) (mkFhi (mkG hh hl) (mkH hh hl))) :=
      treeEq_trans
        (treeEq_map2 (fun x y => add (mul (ofNat 2) x) (mul zq y))
          (fun hx hy => add_congr (mul_congr_right (ofNat 2) hx) (mul_congr_right zq hy))
          (treeEq_comm_lin_sub za zq (ofNat 2) za gh gl hh hl) (treeEq_comm_sub_sub (ofNat 2) za gh gl hh hl))
        (treeEq_comm_lin_sub (ofNat 2) zq (ofNat 2) za (mkG gh gl) (mkH gh gl) (mkG hh hl) (mkH hh hl))
    have comm_ll (gh gl hh hl : DyadicTree n') :
        treeEq (mkFlo (mkG (mkFlo gh hh) (mkFlo gl hl)) (mkH (mkFlo gh hh) (mkFlo gl hl)))
               (mkFlo (mkFlo (mkG gh gl) (mkH gh gl)) (mkFlo (mkG hh hl) (mkH hh hl))) :=
      treeEq_trans
        (treeEq_map2 (fun x y => sub (mul (ofNat 2) x) (mul za y))
          (fun hx hy => add_congr (mul_congr_right (ofNat 2) hx) (neg_congr (mul_congr_right za hy)))
          (treeEq_comm_lin_sub za zq (ofNat 2) za gh gl hh hl) (treeEq_comm_sub_sub (ofNat 2) za gh gl hh hl))
        (treeEq_comm_flo_flo za (mkG gh gl) (mkH gh gl) (mkG hh hl) (mkH hh hl))
    let E_hh := exp4_Tp_scaled a q (mkFhi G1_hi H1_hi) (mkFhi G2_hi H2_hi)
    let E_hl := exp4_Tp_scaled a q (mkFhi G1_lo H1_lo) (mkFhi G2_lo H2_lo)
    let E_lh := exp4_Tp_scaled a q (mkFlo G1_hi H1_hi) (mkFlo G2_hi H2_hi)
    let E_ll := exp4_Tp_scaled a q (mkFlo G1_lo H1_lo) (mkFlo G2_lo H2_lo)
    have hL_sw : Z.eq (add (mul za (add (mul za E_hh) (mul zq E_lh))) (mul zq (add (mul za E_hl) (mul zq E_ll))))
                      (add (mul za (add (mul za E_hh) (mul zq E_hl))) (mul zq (add (mul za E_lh) (mul zq E_ll)))) := by
      let env : Nat -> Z := fun | 0 => za | 1 => zq | 2 => E_hh | 3 => E_hl | 4 => E_lh | _ => E_ll
      exact poly_identity
        (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 4))))
                   (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 5)))))
        (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
                   (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 5))))) rfl env
    have hL_full : Z.eq
        (add (mul za (exp4_Tp_scaled a q (n := n' + 1) (mkFhi g1h h1h, mkFhi g1l h1l) (mkFhi g2h h2h, mkFhi g2l h2l)))
             (mul zq (exp4_Tp_scaled a q (n := n' + 1) (mkFlo g1h h1h, mkFlo g1l h1l) (mkFlo g2h h2h, mkFlo g2l h2l))))
        (add (mul za (add (mul za E_hh) (mul zq E_lh))) (mul zq (add (mul za E_hl) (mul zq E_ll)))) :=
      eq_trans
        (add_congr (mul_congr_right za (add_congr (mul_congr_right za (exp4_Tp_scaled_congr a q (comm_hh g1h g1l h1h h1l) (comm_hh g2h g2l h2h h2l)))
                                                  (mul_congr_right zq (exp4_Tp_scaled_congr a q (comm_hl g1h g1l h1h h1l) (comm_hl g2h g2l h2h h2l)))))
                   (mul_congr_right zq (add_congr (mul_congr_right za (exp4_Tp_scaled_congr a q (comm_lh g1h g1l h1h h1l) (comm_lh g2h g2l h2h h2l)))
                                                  (mul_congr_right zq (exp4_Tp_scaled_congr a q (comm_ll g1h g1l h1h h1l) (comm_ll g2h g2l h2h h2l))))))
        (eq_symm hL_sw)
    let R_GG_h := exp4_Tp_scaled a q G1_hi G2_hi; let R_GG_l := exp4_Tp_scaled a q G1_lo G2_lo
    let R_GH_h := exp4_Tp_scaled a q G1_hi H2_hi; let R_GH_l := exp4_Tp_scaled a q G1_lo H2_lo
    let R_HG_h := exp4_Tp_scaled a q H1_hi G2_hi; let R_HG_l := exp4_Tp_scaled a q H1_lo G2_lo
    let R_HH_h := exp4_Tp_scaled a q H1_hi H2_hi; let R_HH_l := exp4_Tp_scaled a q H1_lo H2_lo
    have hR_sw : Z.eq
        (add (mul za (add (add (mul cGG R_GG_h) (mul cGH (add R_GH_h R_HG_h))) (mul cHH R_HH_h)))
             (mul zq (add (add (mul cGG R_GG_l) (mul cGH (add R_GH_l R_HG_l))) (mul cHH R_HH_l))))
        (add (add (mul cGG (add (mul za R_GG_h) (mul zq R_GG_l)))
                  (mul cGH (add (add (mul za R_GH_h) (mul zq R_GH_l)) (add (mul za R_HG_h) (mul zq R_HG_l)))))
             (mul cHH (add (mul za R_HH_h) (mul zq R_HH_l)))) := by
      let env : Nat -> Z := fun
        | 0 => za | 1 => zq | 2 => cGG | 3 => cGH | 4 => cHH
        | 5 => R_GG_h | 6 => R_GG_l | 7 => R_GH_h | 8 => R_GH_l
        | 9 => R_HG_h | 10 => R_HG_l | 11 => R_HH_h | _ => R_HH_l
      exact poly_identity
        (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.add (PExpr.var 7) (PExpr.var 9)))) (PExpr.mul (PExpr.var 4) (PExpr.var 11))))
                   (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 6)) (PExpr.mul (PExpr.var 3) (PExpr.add (PExpr.var 8) (PExpr.var 10)))) (PExpr.mul (PExpr.var 4) (PExpr.var 12)))))
        (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 5)) (PExpr.mul (PExpr.var 1) (PExpr.var 6))))
                              (PExpr.mul (PExpr.var 3) (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 7)) (PExpr.mul (PExpr.var 1) (PExpr.var 8)))
                                                                  (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 9)) (PExpr.mul (PExpr.var 1) (PExpr.var 10))))))
                   (PExpr.mul (PExpr.var 4) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 11)) (PExpr.mul (PExpr.var 1) (PExpr.var 12))))) rfl env
    exact le_congr (eq_symm hL_full) hR_sw hcomb

/-- Theorem 8 (Literal `[]`): FULL `n`-VARIABLE BILINEAR REAL-FREE GLOBAL `(2,4)`-HC
    ON `DyadicTree n` FOR EVERY RATIONAL `p = a/(a+q) ∈ Q ∩ (0,1)` (`rho = 1/2, c = 1/2`)! -/
theorem bilinear_global_hc_nvar (a q : Nat) :
    ∀ {n : Nat} (f1 f2 : DyadicTree n),
      Z.le (exp4_Tp_scaled a q f1 f2) (B_half_scaled a q f1 f2)
  | 0, x1, x2 => le_refl (mul (sq x1) (sq x2))
  | _ + 1, (h1, l1), (h2, l2) => by
    let za := ofNat a
    let zq := ofNat q
    let G1 := DyadicTree.map2 (fun x y => add (mul za x) (mul zq y)) h1 l1
    let H1 := DyadicTree.map2 sub h1 l1
    let G2 := DyadicTree.map2 (fun x y => add (mul za x) (mul zq y)) h2 l2
    let H2 := DyadicTree.map2 sub h2 l2
    have hstep := bilinear_step a q G1 H1 G2 H2
    have ihGG := bilinear_global_hc_nvar a q G1 G2
    have ihGH := bilinear_global_hc_nvar a q G1 H2
    have ihHG := bilinear_global_hc_nvar a q H1 G2
    have ihHH := bilinear_global_hc_nvar a q H1 H2
    have hbound := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (ofNat_nonneg (16 * (a + q))) ihGG)
                  (mul_le_mul_of_nonneg_left (ofNat_nonneg (24 * (a * q) * (a + q))) (add_le_add ihGH ihHG)))
      (mul_le_mul_of_nonneg_left (ofNat_nonneg (4 * (a * q) * (a + q) * (a + q) * (a + q) + 32 * (a * q) * (a * q) * (a + q))) ihHH)
    exact le_trans hstep hbound

end PBiasedPythagHC
