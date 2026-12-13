/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

Choice-free linearly ordered field abstraction, constructive exact rational field RatQ,
purely algebraic AM-GM inequality, Cauchy-Schwarz with equality characterization,
Lemmens-Seidel relative bound + rank-deficient exclusion, and polynomial evaluation/splitting
bridge (Lean 4 core Init only, zero Mathlib, zero Classical.choice).
-/
import EquiangularParity.IntPoly

namespace EquiangularParity
open IntPoly

/-! ## 1. Choice-Free Linearly Ordered Field Class -/

class LinOrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  decEq : DecidableEq K
  decLe : ∀ a b : K, Decidable (le a b)
  add_comm : ∀ a b : K, add a b = add b a
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_neg_cancel : ∀ a : K, add a (neg a) = zero
  mul_comm : ∀ a b : K, mul a b = mul b a
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a : K, le a a
  le_trans : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm : ∀ a b : K, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  add_le_add_left : ∀ a b c : K, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : K, le zero a → le zero b → le zero (mul a b)

namespace LOF

variable {K : Type} [F : LinOrderedField K]

scoped instance : Zero K := ⟨F.zero⟩
scoped instance : One K := ⟨F.one⟩
scoped instance : Add K := ⟨F.add⟩
scoped instance : Neg K := ⟨F.neg⟩
scoped instance : Sub K := ⟨fun a b => F.add a (F.neg b)⟩
scoped instance : Mul K := ⟨F.mul⟩
scoped instance : LE K := ⟨F.le⟩
scoped instance : LT K := ⟨fun a b => F.le a b ∧ a ≠ b⟩
scoped instance : DecidableEq K := F.decEq
scoped instance (a b : K) : Decidable (a ≤ b) := F.decLe a b

def invK (a : K) : K := F.inv a
def divK (a b : K) : K := F.mul a (F.inv b)

def powK (x : K) : Nat → K
  | 0 => 1
  | n + 1 => powK x n * x

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

def absK (x : K) : K := if 0 ≤ x then x else -x

/-! ### Core Field & Order Lemmas -/

theorem add_comm (a b : K) : a + b = b + a := F.add_comm a b
theorem add_assoc (a b c : K) : (a + b) + c = a + (b + c) := F.add_assoc a b c
theorem zero_add (a : K) : 0 + a = a := F.zero_add a
theorem add_neg_cancel (a : K) : a + -a = 0 := F.add_neg_cancel a
theorem mul_comm (a b : K) : a * b = b * a := F.mul_comm a b
theorem mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := F.mul_assoc a b c
theorem one_mul (a : K) : 1 * a = a := F.one_mul a
theorem left_distrib (a b c : K) : a * (b + c) = a * b + a * c := F.left_distrib a b c
theorem mul_inv_cancel (a : K) (ha : a ≠ 0) : a * invK a = 1 := F.mul_inv_cancel a ha
theorem zero_ne_one : (0 : K) ≠ 1 := F.zero_ne_one
theorem le_refl (a : K) : a ≤ a := F.le_refl a
theorem le_trans (a b c : K) : a ≤ b → b ≤ c → a ≤ c := F.le_trans a b c
theorem le_antisymm (a b : K) : a ≤ b → b ≤ a → a = b := F.le_antisymm a b
theorem le_total (a b : K) : a ≤ b ∨ b ≤ a := F.le_total a b
theorem add_le_add_left (a b c : K) : a ≤ b → c + a ≤ c + b := F.add_le_add_left a b c
theorem mul_nonneg (a b : K) : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := F.mul_nonneg a b

theorem add_zero (a : K) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : K) : -a + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (a : K) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  have h1 : (a + c) + -c = (b + c) + -c := congrArg (fun x => x + -c) h
  rw [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at h1
  exact h1

theorem add_left_cancel {a b c : K} (h : c + a = c + b) : a = b := by
  rw [add_comm c a, add_comm c b] at h
  exact add_right_cancel h

theorem neg_zero : -(0 : K) = 0 := by
  apply add_left_cancel (c := (0 : K))
  rw [add_neg_cancel, add_zero]

theorem neg_neg (a : K) : -(-a) = a := by
  apply add_left_cancel (c := -a)
  rw [add_neg_cancel, neg_add_cancel]

theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  apply add_left_cancel (c := a + b)
  rw [add_neg_cancel]
  symm
  calc (a + b) + (-a + -b)
      = a + (b + (-a + -b)) := add_assoc _ _ _
    _ = a + (b + (-b + -a)) := by rw [add_comm (-a) (-b)]
    _ = a + ((b + -b) + -a) := by rw [← add_assoc b (-b) (-a)]
    _ = a + (0 + -a) := by rw [add_neg_cancel]
    _ = a + -a := by rw [zero_add]
    _ = 0 := add_neg_cancel a

theorem mul_zero (a : K) : a * 0 = 0 := by
  apply add_left_cancel (c := a * 0)
  rw [← left_distrib, add_zero, add_zero]

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  apply add_left_cancel (c := a * b)
  rw [← left_distrib, add_neg_cancel, mul_zero, add_neg_cancel]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem sub_self (a : K) : a - a = 0 := add_neg_cancel a

theorem sub_eq_zero {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b) + b = 0 + b := congrArg (fun x => x + b) h
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : invK a * (a * b) = invK a * 0 := congrArg (fun x => invK a * x) h
    rw [← mul_assoc, mul_comm (invK a) a, mul_inv_cancel a ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_left_cancel {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero h1 with h0 | hbc
  · exact absurd h0 ha
  · exact sub_eq_zero.mp hbc

theorem add_le_add_right {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left a b c h

theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans _ _ _ (add_le_add_right h1 c) (add_le_add_left c d b h2)

theorem sub_nonneg {a b : K} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_right h a
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-a)
    rw [add_neg_cancel] at h1
    exact h1

theorem neg_le_neg {a b : K} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left a b (-a + -b) h
  have hL : (-a + -b) + a = -b := by
    rw [add_comm (-a) (-b), add_assoc, neg_add_cancel, add_zero]
  have hR : (-a + -b) + b = -a := by
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [hL, hR] at h1
  exact h1

theorem neg_nonneg {a : K} (h : a ≤ 0) : 0 ≤ -a := by
  rw [← neg_zero]; exact neg_le_neg h

theorem neg_nonpos {a : K} (h : 0 ≤ a) : -a ≤ 0 := by
  rw [← neg_zero]; exact neg_le_neg h

theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg a a h h
  · rw [← neg_mul_neg]
    exact mul_nonneg (-a) (-a) (neg_nonneg h) (neg_nonneg h)

theorem zero_le_one : (0 : K) ≤ 1 := by
  have h := sq_nonneg (1 : K)
  rw [one_mul] at h
  exact h

theorem zero_lt_one : (0 : K) < 1 := ⟨zero_le_one, zero_ne_one⟩

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨le_trans a b c h1 h2.1, fun heq => h2.2 (le_antisymm b c h2.1 (heq ▸ h1))⟩

theorem lt_of_lt_of_le {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨le_trans a b c h1.1 h2, fun heq => h1.2 (le_antisymm a b h1.1 (heq ▸ h2))⟩

theorem lt_trans {a b c : K} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt h1.1 h2

theorem not_lt_of_le {a b : K} (h : b ≤ a) : ¬ a < b :=
  fun hlt => hlt.2 (le_antisymm a b hlt.1 h)

theorem lt_of_not_le {a b : K} (h : ¬ b ≤ a) : a < b := by
  rcases le_total a b with hab | hba
  · exact ⟨hab, fun heq => h (heq ▸ le_refl a)⟩
  · exact absurd hba h

theorem add_lt_add_left {a b : K} (h : a < b) (c : K) : c + a < c + b :=
  ⟨add_le_add_left a b c h.1, fun heq => h.2 (add_left_cancel heq)⟩

theorem add_lt_add_right {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← sub_nonneg, ← mul_sub]
  exact mul_nonneg c (b - a) hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans _ _ _ (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  ⟨mul_nonneg a b ha.1 hb.1, fun heq => by
    rcases mul_eq_zero heq.symm with h0 | h0
    · exact ha.2 h0.symm
    · exact hb.2 h0.symm⟩

theorem mul_lt_mul_of_pos_left {a b c : K} (h : a < b) (hc : 0 < c) : c * a < c * b :=
  ⟨mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => h.2 (mul_left_cancel (fun h0 => hc.2 h0.symm) heq)⟩

theorem mul_lt_mul_of_pos_right {a b c : K} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem le_of_mul_le_mul_left {a b c : K} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := lt_of_not_le hab
    exact absurd (mul_lt_mul_of_pos_left hlt hc) (not_lt_of_le h)

theorem inv_pos {a : K} (ha : 0 < a) : 0 < invK a := by
  by_cases hle : invK a ≤ 0
  · have hne : a ≠ 0 := fun h0 => ha.2 h0.symm
    have hmul : a * invK a ≤ a * 0 := mul_le_mul_of_nonneg_left hle ha.1
    rw [mul_inv_cancel a hne, mul_zero] at hmul
    exact absurd zero_lt_one (not_lt_of_le hmul)
  · exact lt_of_not_le hle

theorem powK_zero (x : K) : powK x 0 = 1 := rfl
theorem powK_succ (x : K) (n : Nat) : powK x (n + 1) = powK x n * x := rfl

theorem powK_one (x : K) : powK x 1 = x := one_mul x

theorem powK_add (x : K) (m n : Nat) : powK x (m + n) = powK x m * powK x n := by
  induction n with
  | zero => rw [Nat.add_zero, powK_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, powK_succ, powK_succ, ih, mul_assoc]

theorem mul_powK (x y : K) (n : Nat) : powK (x * y) n = powK x n * powK y n := by
  induction n with
  | zero => rw [powK_zero, powK_zero, powK_zero, mul_one]
  | succ n ih =>
    rw [powK_succ, powK_succ, powK_succ, ih]
    rw [mul_assoc, ← mul_assoc (powK y n) x y, mul_comm (powK y n) x,
        mul_assoc, ← mul_assoc]

theorem powK_nonneg {x : K} (hx : 0 ≤ x) (n : Nat) : 0 ≤ powK x n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg _ _ ih hx

theorem powK_pos {x : K} (hx : 0 < x) (n : Nat) : 0 < powK x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hx

theorem powK_le_powK_left {x y : K} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    powK x n ≤ powK y n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    have hy : 0 ≤ y := le_trans _ _ _ hx hxy
    exact mul_le_mul ih hxy hx (powK_nonneg hy n)

theorem powK_lt_powK_left {x y : K} (hx : 0 ≤ x) (hxy : x < y) {n : Nat} (hn : 1 ≤ n) :
    powK x n < powK y n := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m =>
    clear hn
    induction m with
    | zero => simpa [powK_one] using hxy
    | succ m ih =>
      have hy : 0 < y := lt_of_le_of_lt hx hxy
      have h1 : powK x (m + 1) * x ≤ powK y (m + 1) * x :=
        mul_le_mul_of_nonneg_right ih.1 hx
      have h2 : powK y (m + 1) * x < powK y (m + 1) * y :=
        mul_lt_mul_of_pos_left hxy (powK_pos hy (m + 1))
      exact lt_of_le_of_lt h1 h2

/-! ### Integer & Natural Embedding into `K` -/

theorem ofNatK_zero : ofNatK (K := K) 0 = 0 := rfl
theorem ofNatK_one : ofNatK (K := K) 1 = 1 := zero_add 1

theorem ofNatK_add (m n : Nat) : ofNatK (K := K) (m + n) = ofNatK m + ofNatK n := by
  induction n with
  | zero => rw [Nat.add_zero, ofNatK_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, ofNatK, ih, ofNatK, add_assoc]

theorem ofNatK_mul (m n : Nat) : ofNatK (K := K) (m * n) = ofNatK m * ofNatK n := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNatK_zero, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ofNatK_add, ih, ofNatK, left_distrib, mul_one]

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [ofNatK]
    have h := add_le_add ih zero_le_one
    rw [zero_add] at h
    exact h

theorem ofNatK_pos {n : Nat} (hn : 1 ≤ n) : (0 : K) < ofNatK n := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m =>
    rw [ofNatK]
    exact lt_of_le_of_lt (ofNatK_nonneg m) (by
      have h := add_lt_add_left (zero_lt_one (K := K)) (ofNatK m)
      rw [add_zero] at h
      exact h)

theorem ofNatK_lt_ofNatK {m n : Nat} (h : m < n) : ofNatK (K := K) m < ofNatK n := by
  have hk : n = m + (n - m) := by omega
  rw [hk, ofNatK_add]
  have hpos : (0 : K) < ofNatK (n - m) := ofNatK_pos (by omega)
  have hlt := add_lt_add_left hpos (ofNatK (K := K) m)
  rw [add_zero] at hlt
  exact hlt

theorem ofNatK_le_ofNatK {m n : Nat} (h : m ≤ n) : ofNatK (K := K) m ≤ ofNatK n := by
  cases Nat.eq_or_lt_of_le h with
  | inl heq => subst heq; exact le_refl _
  | inr hlt => exact (ofNatK_lt_ofNatK hlt).1

theorem ofIntK_zero : ofIntK (K := K) 0 = 0 := rfl
theorem ofIntK_one : ofIntK (K := K) 1 = 1 := zero_add 1

theorem ofIntK_ofNat (n : Nat) : ofIntK (K := K) (n : Int) = ofNatK n := rfl

theorem ofIntK_neg (a : Int) : ofIntK (K := K) (-a) = -(ofIntK a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ m => rfl
  | negSucc n =>
    show ofNatK (n + 1) = -(-(ofNatK (n + 1)))
    exact (neg_neg _).symm

theorem ofIntK_sub_nat (m n : Nat) :
    ofIntK (K := K) ((m : Int) - (n : Int)) = ofNatK m - ofNatK n := by
  by_cases h : n ≤ m
  · have heq : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
    rw [heq, ofIntK_ofNat]
    apply add_right_cancel (c := ofNatK n)
    rw [← ofNatK_add, Nat.sub_add_cancel h, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  · have hlt : m < n := by omega
    have heq : (m : Int) - (n : Int) = -(((n - m : Nat) : Int)) := by omega
    rw [heq, ofIntK_neg, ofIntK_ofNat]
    apply add_right_cancel (c := ofNatK n)
    have hn : n = (n - m) + m := by omega
    conv => lhs; rhs; rw [hn, ofNatK_add]
    rw [← add_assoc, neg_add_cancel, zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem ofIntK_add (a b : Int) : ofIntK (K := K) (a + b) = ofIntK a + ofIntK b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatK_add m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [show Int.ofNat m = (m : Int) from rfl]; omega
      rw [h, ofIntK_sub_nat]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [show Int.ofNat n = (n : Int) from rfl]; omega
      rw [h, ofIntK_sub_nat, sub_eq_add_neg, add_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = -(((m + 1 + (n + 1) : Nat) : Int)) := by omega
      rw [h, ofIntK_neg, ofIntK_ofNat, ofNatK_add, neg_add]; rfl

theorem ofIntK_sub (a b : Int) : ofIntK (K := K) (a - b) = ofIntK a - ofIntK b := by
  rw [Int.sub_eq_add_neg, ofIntK_add, ofIntK_neg]; rfl

theorem ofIntK_mul (a b : Int) : ofIntK (K := K) (a * b) = ofIntK a * ofIntK b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatK_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(((m * (n + 1) : Nat) : Int)) := by
        rw [show Int.ofNat m = (m : Int) from rfl, Int.negSucc_eq, Int.mul_neg, Int.natCast_mul, Int.natCast_add]; rfl
      rw [h, ofIntK_neg, ofIntK_ofNat, ofNatK_mul, ← mul_neg]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -((((m + 1) * n : Nat) : Int)) := by
        rw [show Int.ofNat n = (n : Int) from rfl, Int.negSucc_eq, Int.neg_mul, Int.natCast_mul, Int.natCast_add]; rfl
      rw [h, ofIntK_neg, ofIntK_ofNat, ofNatK_mul, ← neg_mul]; rfl
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_add]; rfl
      rw [h, ofIntK_ofNat, ofNatK_mul, ← neg_mul_neg]; rfl

theorem ofIntK_pow (a : Int) (n : Nat) : ofIntK (K := K) (a ^ n) = powK (ofIntK (K := K) a) n := by
  induction n with
  | zero => rw [Int.pow_zero, powK_zero]; exact ofIntK_one (K := K)
  | succ n ih => rw [Int.pow_succ, ofIntK_mul, ih, powK_succ]

theorem ofIntK_lt_ofIntK {a b : Int} (h : a < b) : ofIntK (K := K) a < ofIntK b := by
  have hd : 0 < (b - a).toNat := by omega
  have heq : b = a + ((b - a).toNat : Int) := by omega
  rw [heq, ofIntK_add, ofIntK_ofNat]
  have hpos : (0 : K) < ofNatK (b - a).toNat := ofNatK_pos (by omega)
  have hlt := add_lt_add_left hpos (ofIntK (K := K) a)
  rw [add_zero] at hlt
  exact hlt

theorem ofIntK_le_ofIntK {a b : Int} (h : a ≤ b) : ofIntK (K := K) a ≤ ofIntK b := by
  by_cases heq : a = b
  · subst heq; exact le_refl _
  · exact (ofIntK_lt_ofIntK (by omega)).1

theorem ofIntK_injective {a b : Int} (h : ofIntK (K := K) a = ofIntK b) : a = b := by
  by_cases hlt : a < b
  · exact absurd h (ofIntK_lt_ofIntK hlt).2
  · by_cases hgt : b < a
    · exact absurd h.symm (ofIntK_lt_ofIntK hgt).2
    · omega

theorem two_pos : (0 : K) < ofIntK 2 := ofIntK_lt_ofIntK (a := 0) (b := 2) (by omega)
theorem two_ne_zero : ofIntK (K := K) 2 ≠ 0 := fun h => two_pos.2 h.symm
theorem four_pos : (0 : K) < ofIntK 4 := ofIntK_lt_ofIntK (a := 0) (b := 4) (by omega)

/-! ## 2. Purely Algebraic AM-GM Inequality -/

/-- Homogeneous Bernoulli identity: `(k - 1) x^k + y^k ≥ k x^(k-1) y` for `x, y ≥ 0, k ≥ 1`. -/
theorem homogeneous_bernoulli {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ k : Nat, 1 ≤ k →
      ofNatK k * powK x (k - 1) * y ≤ ofNatK (k - 1) * powK x k + powK y k := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      simp only [Nat.sub_self, ofNatK_zero, powK_zero, zero_mul, zero_add]
      rw [show (0 + 1 : Nat) = 1 from rfl, ofNatK_one, powK_one, one_mul, one_mul]
      exact le_refl y
    | succ m =>
      have ihm := ih (by omega)
      -- Identity: (m+1) x^(m+2) + y^(m+2) - (m+2) x^(m+1) y
      --         = x * (m x^(m+1) + y^(m+1) - (m+1) x^m y) + (x^(m+1) - y^(m+1)) * (x - y)
      have hterm1 : 0 ≤ x * (ofNatK m * powK x (m + 1) + powK y (m + 1) -
          ofNatK (m + 1) * powK x m * y) :=
        mul_nonneg x _ hx (sub_nonneg.mpr (by simpa using ihm))
      have hterm2 : 0 ≤ (powK x (m + 1) - powK y (m + 1)) * (x - y) := by
        rcases le_total x y with hxy | hyx
        · have hp : powK x (m + 1) ≤ powK y (m + 1) := powK_le_powK_left hx hxy (m + 1)
          have h1 : 0 ≤ -(powK x (m + 1) - powK y (m + 1)) := by
            have : -(powK x (m + 1) - powK y (m + 1)) = powK y (m + 1) - powK x (m + 1) := by
              rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl
            rw [this]; exact sub_nonneg.mpr hp
          have h2 : 0 ≤ -(x - y) := by
            have : -(x - y) = y - x := by
              rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl
            rw [this]; exact sub_nonneg.mpr hxy
          rw [← neg_mul_neg]
          exact mul_nonneg _ _ h1 h2
        · have hp : powK y (m + 1) ≤ powK x (m + 1) := powK_le_powK_left hy hyx (m + 1)
          exact mul_nonneg _ _ (sub_nonneg.mpr hp) (sub_nonneg.mpr hyx)
      have hsum := add_le_add hterm1 hterm2
      rw [zero_add] at hsum
      -- Verify the algebraic identity
      have hid :
          x * (ofNatK m * powK x (m + 1) + powK y (m + 1) - ofNatK (m + 1) * powK x m * y) +
          (powK x (m + 1) - powK y (m + 1)) * (x - y) =
          ofNatK (m + 1) * powK x (m + 2) + powK y (m + 2) - ofNatK (m + 2) * powK x (m + 1) * y := by
        -- Expand both sides completely cleanly
        have h1 : x * (ofNatK m * powK x (m + 1) + powK y (m + 1) - ofNatK (m + 1) * powK x m * y) =
            ofNatK m * powK x (m + 2) + x * powK y (m + 1) - ofNatK (m + 1) * powK x (m + 1) * y := by
          rw [mul_sub, left_distrib]
          congr 1
          · congr 1
            rw [powK_succ x (m + 1), mul_comm x (ofNatK m * powK x (m + 1)), mul_assoc]
          · rw [powK_succ x m]
            calc x * (ofNatK (m + 1) * powK x m * y)
                = x * (ofNatK (m + 1) * (powK x m * y)) := by rw [mul_assoc]
              _ = ofNatK (m + 1) * (x * (powK x m * y)) := by
                  rw [← mul_assoc, mul_comm x (ofNatK (m + 1)), mul_assoc]
              _ = ofNatK (m + 1) * ((powK x m * x) * y) := by
                  congr 1; rw [← mul_assoc, mul_comm x (powK x m)]
              _ = ofNatK (m + 1) * (powK x m * x) * y := (mul_assoc _ _ _).symm
        have h2 : (powK x (m + 1) - powK y (m + 1)) * (x - y) =
            powK x (m + 2) - powK x (m + 1) * y - x * powK y (m + 1) + powK y (m + 2) := by
          rw [sub_mul, mul_sub, mul_sub, powK_succ x (m + 1), powK_succ y (m + 1),
              mul_comm (powK y (m + 1)) x]
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
        rw [h1, h2]
        have hm1 : ofNatK (K := K) (m + 1) = ofNatK m + 1 := rfl
        have hm2 : ofNatK (K := K) (m + 2) = ofNatK (m + 1) + 1 := rfl
        -- Simplify LHS + ofNatK(m+2)*x^(m+1)*y = ofNatK(m+1)*x^(m+2) + y^(m+2)
        apply add_right_cancel (c := ofNatK (m + 2) * powK x (m + 1) * y)
        conv => rhs; rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
        have hLHS_exp : ofNatK (K := K) (m + 2) * powK x (m + 1) * y =
            ofNatK (m + 1) * powK x (m + 1) * y + powK x (m + 1) * y := by
          rw [hm2, right_distrib, one_mul, right_distrib]
        have hRHS_exp : ofNatK (K := K) (m + 1) * powK x (m + 2) =
            ofNatK m * powK x (m + 2) + powK x (m + 2) := by
          rw [hm1, right_distrib, one_mul]
        rw [hLHS_exp, hRHS_exp]
        simp only [sub_eq_add_neg]
        -- Cancel x*y^(m+1) with -(x*y^(m+1)) and -(m+1)*x^(m+1)*y, -x^(m+1)*y with +(m+1)*x^(m+1)*y + x^(m+1)*y
        let A := ofNatK (K := K) m * powK x (m + 2)
        let B := x * powK y (m + 1)
        let C := ofNatK (K := K) (m + 1) * powK x (m + 1) * y
        let D := powK x (m + 2)
        let E := powK x (m + 1) * y
        let G := powK y (m + 2)
        show ((A + B + -C) + (D + -E + -B + G)) + (C + E) = (A + D) + G
        have hstep1 : (A + B + -C) + (D + -E + -B + G) = (A + D + G) + (-C + -E) := by
          have hswap : ∀ x y z : K, x + (y + z) = y + (x + z) := fun x y z => by
            rw [← add_assoc, add_comm x y, add_assoc]
          have hre1 : (A + B + -C) + (D + -E + -B + G) =
              ((A + -C) + (B + -B)) + (D + -E + G) := by
            simp only [add_assoc]
            congr 1
            rw [hswap B (-C)]
            congr 1
            rw [hswap D (-E), hswap D (-B), hswap (-E) (-B)]
            congr 1; congr 1
            rw [hswap (-E) D]
          rw [hre1, add_neg_cancel, add_zero]
          simp only [add_assoc]
          congr 1
          rw [hswap (-C) D]
          congr 1
          rw [add_comm (-C) (-E + G), add_comm (-E) G, add_assoc]
          congr 1
          rw [add_comm (-E) (-C)]
        rw [hstep1, add_assoc]
        have hcancel : (-C + -E) + (C + E) = 0 := by
          rw [← neg_add, neg_add_cancel]
        rw [hcancel, add_zero]
      rw [hid] at hsum
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub]
      exact sub_nonneg.mp hsum

/-- Division-free AM-GM induction step:
    `(n + 1)^(n + 1) * S^n * v ≤ n^n * (S + v)^(n + 1)` for `S, v ≥ 0, n ≥ 1`. -/
theorem am_gm_step {n : Nat} (hn : 1 ≤ n) {S v : K} (hS : 0 ≤ S) (hv : 0 ≤ v) :
    powK (ofNatK (n + 1)) (n + 1) * powK S n * v ≤
    powK (ofNatK n) n * powK (S + v) (n + 1) := by
  let A : K := ofNatK n * (S + v)
  let B : K := ofNatK (n + 1) * S
  have hA : 0 ≤ A := mul_nonneg _ _ (ofNatK_nonneg n) (by
    have h := add_le_add hS hv; rw [zero_add] at h; exact h)
  have hB : 0 ≤ B := mul_nonneg _ _ (ofNatK_nonneg (n + 1)) hS
  have hbern := homogeneous_bernoulli hB hA (n + 1) (by omega)
  rw [Nat.add_sub_cancel] at hbern
  -- Subtract n * B^(n+1): B^n * ((n+1)*A - n*B) ≤ A^(n+1)
  have hdiff : powK B n * (ofNatK (n + 1) * A - ofNatK n * B) ≤ powK A (n + 1) := by
    have hL : powK B n * (ofNatK (n + 1) * A - ofNatK n * B) =
        ofNatK (n + 1) * powK B n * A - ofNatK n * powK B (n + 1) := by
      rw [mul_sub]
      congr 1
      · rw [← mul_assoc, mul_comm (powK B n) (ofNatK (n + 1))]
      · rw [← mul_assoc, mul_comm (powK B n) (ofNatK n), mul_assoc, ← powK_succ B n]
    rw [hL]
    have h1 := add_le_add_right hbern (-(ofNatK n * powK B (n + 1)))
    have hR : ofNatK n * powK B (n + 1) + powK A (n + 1) + -(ofNatK n * powK B (n + 1)) =
        powK A (n + 1) := by
      rw [add_comm (ofNatK n * powK B (n + 1)), add_assoc, add_neg_cancel, add_zero]
    rw [hR] at h1
    exact h1
  -- Compute (n+1)*A - n*B = n * (n+1) * v
  have hAB : ofNatK (n + 1) * A - ofNatK n * B = ofNatK n * (ofNatK (n + 1) * v) := by
    simp only [A, B]
    rw [left_distrib, left_distrib, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        mul_comm (ofNatK (n + 1)) (ofNatK n)]
    rw [sub_eq_add_neg, add_comm (ofNatK n * ofNatK (n + 1) * S), add_assoc,
        add_neg_cancel, add_zero, mul_assoc]
  rw [hAB] at hdiff
  -- Expand B^n and A^(n+1)
  have hBn : powK B n = powK (ofNatK (n + 1)) n * powK S n := mul_powK _ _ n
  have hAn : powK A (n + 1) = powK (ofNatK n) (n + 1) * powK (S + v) (n + 1) := mul_powK _ _ (n + 1)
  rw [hBn, hAn] at hdiff
  -- Pull out factor ofNatK n > 0 on both sides and cancel!
  have hLHS : powK (ofNatK (n + 1)) n * powK S n * (ofNatK n * (ofNatK (n + 1) * v)) =
      ofNatK n * (powK (ofNatK (n + 1)) (n + 1) * powK S n * v) := by
    rw [powK_succ (ofNatK (n + 1)) n]
    calc powK (ofNatK (n + 1)) n * powK S n * (ofNatK n * (ofNatK (n + 1) * v))
        = ofNatK n * (powK (ofNatK (n + 1)) n * powK S n * (ofNatK (n + 1) * v)) := by
            rw [← mul_assoc, mul_comm (powK (ofNatK (n + 1)) n * powK S n) (ofNatK n), mul_assoc]
      _ = ofNatK n * (powK (ofNatK (n + 1)) n * ofNatK (n + 1) * powK S n * v) := by
            congr 1
            rw [← mul_assoc]
            congr 1
            rw [mul_assoc, mul_comm (powK S n) (ofNatK (n + 1)), ← mul_assoc]
  have hRHS : powK (ofNatK n) (n + 1) * powK (S + v) (n + 1) =
      ofNatK n * (powK (ofNatK n) n * powK (S + v) (n + 1)) := by
    rw [powK_succ, mul_comm (powK (ofNatK n) n) (ofNatK n), mul_assoc]
  rw [hLHS, hRHS] at hdiff
  exact le_of_mul_le_mul_left (ofNatK_pos hn) hdiff

def listSumK : List K → K
  | [] => 0
  | x :: xs => x + listSumK xs

def listProdK : List K → K
  | [] => 1
  | x :: xs => x * listProdK xs

def listSumSqK (xs : List K) : K := listSumK (xs.map (fun x => x * x))

theorem listSumK_nonneg {xs : List K} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ listSumK xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    simp only [listSumK]
    have hx : 0 ≤ x := h x (List.mem_cons_self ..)
    have hxs : 0 ≤ listSumK xs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hadd := add_le_add hx hxs
    rw [zero_add] at hadd
    exact hadd

theorem listProdK_nonneg {xs : List K} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ listProdK xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons x xs ih =>
    exact mul_nonneg x (listProdK xs) (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- Purely Algebraic AM-GM Inequality over ANY Linearly Ordered Field `K`:
    `m^m * ∏ x_i ≤ (∑ x_i)^m` for all `m ≥ 1` and `x_i ≥ 0`. -/
theorem am_gm_pow (xs : List K) (hlen : 1 ≤ xs.length) (hnn : ∀ x ∈ xs, 0 ≤ x) :
    powK (ofNatK xs.length) xs.length * listProdK xs ≤ powK (listSumK xs) xs.length := by
  induction xs with
  | nil => simp at hlen
  | cons v rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, ofNatK_one, powK_one,
                 listProdK, listSumK, mul_one, add_zero, one_mul]
      exact le_refl v
    | cons u us =>
      let ys := u :: us
      have hylen : 1 ≤ ys.length := by simp [ys]
      have hv : 0 ≤ v := hnn v (List.mem_cons_self ..)
      have hynn : ∀ y ∈ ys, 0 ≤ y := fun y hy => hnn y (List.mem_cons_of_mem v hy)
      have hS : 0 ≤ listSumK ys := listSumK_nonneg hynn
      have hIH := ih hylen hynn
      -- Multiply IH by (n+1)^(n+1) * v ≥ 0
      let n := ys.length
      have hc : 0 ≤ powK (ofNatK (n + 1)) (n + 1) * v :=
        mul_nonneg _ _ (powK_nonneg (ofNatK_nonneg _) _) hv
      have h1 : powK (ofNatK (n + 1)) (n + 1) * v * (powK (ofNatK n) n * listProdK ys) ≤
          powK (ofNatK (n + 1)) (n + 1) * v * powK (listSumK ys) n :=
        mul_le_mul_of_nonneg_left hIH hc
      have hstep := am_gm_step hylen hS hv
      -- Reorder factors cleanly
      have hL : powK (ofNatK (n + 1)) (n + 1) * v * (powK (ofNatK n) n * listProdK ys) =
          powK (ofNatK n) n * (powK (ofNatK (n + 1)) (n + 1) * (v * listProdK ys)) := by
        calc powK (ofNatK (n + 1)) (n + 1) * v * (powK (ofNatK n) n * listProdK ys)
            = powK (ofNatK n) n * (powK (ofNatK (n + 1)) (n + 1) * v * listProdK ys) := by
                rw [← mul_assoc, mul_comm (powK (ofNatK (n + 1)) (n + 1) * v) (powK (ofNatK n) n),
                    mul_assoc]
          _ = powK (ofNatK n) n * (powK (ofNatK (n + 1)) (n + 1) * (v * listProdK ys)) := by
                rw [mul_assoc]
      have hM : powK (ofNatK (n + 1)) (n + 1) * v * powK (listSumK ys) n =
          powK (ofNatK (n + 1)) (n + 1) * powK (listSumK ys) n * v := by
        rw [mul_assoc, mul_comm v (powK (listSumK ys) n), ← mul_assoc]
      rw [hL, hM] at h1
      have hcomb := le_trans _ _ _ h1 hstep
      have hfinal := le_of_mul_le_mul_left (powK_pos (ofNatK_pos hylen) n) hcomb
      simpa [ys, n, listSumK, listProdK, add_comm] using hfinal

/-- AM-GM Corollary: if `m ≥ 1`, `x_i ≥ 0`, and `∏ x_i ≥ 1`, then `∑ x_i ≥ m`. -/
theorem am_gm_prod_ge_one (xs : List K) (hlen : 1 ≤ xs.length) (hnn : ∀ x ∈ xs, 0 ≤ x)
    (hprod : 1 ≤ listProdK xs) :
    ofNatK xs.length ≤ listSumK xs := by
  have h1 := am_gm_pow xs hlen hnn
  have h2 : powK (ofNatK xs.length) xs.length ≤ powK (ofNatK xs.length) xs.length * listProdK xs := by
    have h := mul_le_mul_of_nonneg_left hprod (powK_nonneg (ofNatK_nonneg xs.length) xs.length)
    rw [mul_one] at h
    exact h
  have h3 := le_trans _ _ _ h2 h1
  by_cases hle : ofNatK xs.length ≤ listSumK xs
  · exact hle
  · have hlt : listSumK xs < ofNatK xs.length := lt_of_not_le hle
    have hpow_lt := powK_lt_powK_left (listSumK_nonneg hnn) hlt hlen
    exact absurd hpow_lt (not_lt_of_le h3)

/-! ## 3. Algebraic Cauchy-Schwarz & Equality Characterization -/

theorem listSumK_add (xs : List K) (f g : K → K) :
    listSumK (xs.map (fun x => f x + g x)) = listSumK (xs.map f) + listSumK (xs.map g) := by
  induction xs with
  | nil => simp [listSumK, zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, listSumK, ih]
    calc (f x + g x) + (listSumK (xs.map f) + listSumK (xs.map g))
        = f x + (g x + (listSumK (xs.map f) + listSumK (xs.map g))) := add_assoc _ _ _
      _ = f x + (listSumK (xs.map f) + (g x + listSumK (xs.map g))) := by
            congr 1; rw [← add_assoc, add_comm (g x), add_assoc]
      _ = (f x + listSumK (xs.map f)) + (g x + listSumK (xs.map g)) := (add_assoc _ _ _).symm

theorem listSumK_sub (xs : List K) (f g : K → K) :
    listSumK (xs.map (fun x => f x - g x)) = listSumK (xs.map f) - listSumK (xs.map g) := by
  induction xs with
  | nil => simp [listSumK, sub_eq_add_neg, neg_zero, zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, listSumK]
    rw [ih]
    simp only [sub_eq_add_neg, neg_add]
    calc (f x + -g x) + (listSumK (xs.map f) + -listSumK (xs.map g))
        = f x + (-g x + (listSumK (xs.map f) + -listSumK (xs.map g))) := add_assoc _ _ _
      _ = f x + (listSumK (xs.map f) + (-g x + -listSumK (xs.map g))) := by
            congr 1; rw [← add_assoc, add_comm (-g x), add_assoc]
      _ = (f x + listSumK (xs.map f)) + (-g x + -listSumK (xs.map g)) := (add_assoc _ _ _).symm

theorem listSumK_const (xs : List K) (c : K) :
    listSumK (xs.map (fun _ => c)) = ofNatK xs.length * c := by
  induction xs with
  | nil => simp [listSumK, ofNatK_zero, zero_mul]
  | cons _ xs ih =>
    simp only [List.map_cons, listSumK, ih, List.length_cons, ofNatK, right_distrib,
               one_mul, add_comm]

theorem listSumK_mul_left (c : K) (xs : List K) (f : K → K) :
    listSumK (xs.map (fun x => c * f x)) = c * listSumK (xs.map f) := by
  induction xs with
  | nil => simp [listSumK, mul_zero]
  | cons x xs ih => simp only [List.map_cons, listSumK, ih, left_distrib]

theorem listSumK_mul_right (xs : List K) (f : K → K) (c : K) :
    listSumK (xs.map (fun x => f x * c)) = listSumK (xs.map f) * c := by
  induction xs with
  | nil => simp [listSumK, zero_mul]
  | cons x xs ih => simp only [List.map_cons, listSumK, ih, right_distrib]

theorem listSumK_id (xs : List K) : listSumK (xs.map (fun x => x)) = listSumK xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSumK, ih]

theorem listSumK_eq_zero_of_nonneg {xs : List K} (hnn : ∀ x ∈ xs, 0 ≤ x)
    (hsum : listSumK xs = 0) : ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    have ha : 0 ≤ a := hnn a (List.mem_cons_self ..)
    have hrnn : ∀ y ∈ rest, 0 ≤ y := fun y hy => hnn y (List.mem_cons_of_mem a hy)
    have hr : 0 ≤ listSumK rest := listSumK_nonneg hrnn
    simp only [listSumK] at hsum
    have ha0 : a = 0 := by
      apply le_antisymm _ _ _ ha
      have h1 := add_le_add_left 0 (listSumK rest) a hr
      rw [add_zero, hsum] at h1
      exact h1
    have hr0 : listSumK rest = 0 := by rw [ha0, zero_add] at hsum; exact hsum
    intro x hx
    cases hx with
    | head => exact ha0
    | tail _ hmem => exact ih hrnn hr0 x hmem

/-- Exact Lagrange identity:
    `2 * (d * ∑ x_i^2 - (∑ x_i)^2) = ∑_i ∑_j (x_i - x_j)^2`. -/
theorem lagrange_sum_sq_diff (xs : List K) :
    listSumK (xs.map (fun x => listSumK (xs.map (fun y => (x - y) * (x - y))))) =
    ofIntK 2 * (ofNatK xs.length * listSumSqK xs - listSumK xs * listSumK xs) := by
  have hinner : ∀ x : K,
      listSumK (xs.map (fun y => (x - y) * (x - y))) =
      ofNatK xs.length * (x * x) - ofIntK 2 * (x * listSumK xs) + listSumSqK xs := by
    intro x
    have hfun : (fun y => (x - y) * (x - y)) = (fun y => (x * x - ofIntK 2 * (x * y)) + y * y) := by
      funext y
      have h2 : ofIntK (K := K) 2 = 1 + 1 := by
        show ofNatK 2 = 1 + 1; simp [ofNatK, zero_add]
      rw [sub_mul, mul_sub, mul_sub, h2, right_distrib, one_mul, mul_comm y x]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    rw [hfun, listSumK_add, listSumK_sub, listSumK_const, listSumK_mul_left,
        listSumK_mul_left, listSumK_id, listSumSqK]
  have houter :
      listSumK (xs.map (fun x => listSumK (xs.map (fun y => (x - y) * (x - y))))) =
      listSumK (xs.map (fun x =>
        (ofNatK xs.length * (x * x) - ofIntK 2 * (x * listSumK xs)) + listSumSqK xs)) := by
    congr 1; exact List.map_congr_left (fun x _ => hinner x)
  rw [houter, listSumK_add, listSumK_sub, listSumK_mul_left, listSumK_mul_left,
      listSumK_mul_right, listSumK_id, listSumK_const]
  have h2 : ofIntK (K := K) 2 = 1 + 1 := by
    show ofNatK 2 = 1 + 1; simp [ofNatK, zero_add]
  rw [h2, mul_sub, right_distrib, one_mul, right_distrib, one_mul]
  let A := ofNatK (K := K) xs.length * listSumSqK xs
  let B := listSumK xs * listSumK xs
  show A - (B + B) + A = (A + A) - (B + B)
  simp only [sub_eq_add_neg]
  rw [add_comm A (-(B + B)), add_assoc, add_comm (-(B + B)) (A + A)]

/-- Algebraic Cauchy-Schwarz inequality over ANY linearly ordered field `K`. -/
theorem cauchy_schwarz_list (xs : List K) :
    listSumK xs * listSumK xs ≤ ofNatK xs.length * listSumSqK xs := by
  have hnn : 0 ≤ listSumK (xs.map (fun x => listSumK (xs.map (fun y => (x - y) * (x - y))))) := by
    apply listSumK_nonneg
    intro s hs
    rcases List.mem_map.mp hs with ⟨x, _, rfl⟩
    apply listSumK_nonneg
    intro t ht
    rcases List.mem_map.mp ht with ⟨y, _, rfl⟩
    exact sq_nonneg (x - y)
  rw [lagrange_sum_sq_diff] at hnn
  have hmul : ofIntK (K := K) 2 * 0 ≤
      ofIntK 2 * (ofNatK xs.length * listSumSqK xs - listSumK xs * listSumK xs) := by
    rw [mul_zero]; exact hnn
  exact sub_nonneg.mp (le_of_mul_le_mul_left two_pos hmul)

/-- Cauchy-Schwarz Equality Characterization:
    If `d * ∑ x_i^2 = (∑ x_i)^2`, then EVERY `x ∈ xs` equals the mean (`d * x = ∑ x_i`). -/
theorem cauchy_schwarz_eq_iff_const (xs : List K)
    (heq : ofNatK xs.length * listSumSqK xs = listSumK xs * listSumK xs) :
    ∀ x ∈ xs, ofNatK xs.length * x = listSumK xs := by
  have h0 : listSumK (xs.map (fun x => listSumK (xs.map (fun y => (x - y) * (x - y))))) = 0 := by
    rw [lagrange_sum_sq_diff, heq, sub_self, mul_zero]
  have hall_outer := listSumK_eq_zero_of_nonneg (fun s hs => by
    rcases List.mem_map.mp hs with ⟨x, _, rfl⟩
    apply listSumK_nonneg
    intro t ht
    rcases List.mem_map.mp ht with ⟨y, _, rfl⟩
    exact sq_nonneg (x - y)) h0
  intro x hx
  have hx0 : listSumK (xs.map (fun y => (x - y) * (x - y))) = 0 :=
    hall_outer _ (List.mem_map_of_mem hx)
  have hall_inner := listSumK_eq_zero_of_nonneg (fun t ht => by
    rcases List.mem_map.mp ht with ⟨y, _, rfl⟩
    exact sq_nonneg (x - y)) hx0
  have hconst : ∀ y ∈ xs, y = x := by
    intro y hy
    have hsq : (x - y) * (x - y) = 0 := hall_inner _ (List.mem_map_of_mem hy)
    rcases mul_eq_zero hsq with hxy | hxy
    · exact (sub_eq_zero.mp hxy).symm
    · exact (sub_eq_zero.mp hxy).symm
  have hmap : xs.map (fun _ => x) = xs := by
    have : ∀ l : List K, (∀ y ∈ l, y = x) → l.map (fun _ => x) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a t iht =>
        simp [hl a (List.mem_cons_self ..), iht (fun y hy => hl y (List.mem_cons_of_mem a hy))]
    exact this xs hconst
  calc ofNatK xs.length * x
      = listSumK (xs.map (fun _ => x)) := (listSumK_const xs x).symm
    _ = listSumK xs := by rw [hmap]

/-! ## 4. Lemmens-Seidel Relative Bound & Rank-Deficient Exclusion -/

/-- Exact Lemmens-Seidel / Neumann Relative Bound derived directly from Cauchy-Schwarz:
    If `d` eigenvalues in `K` satisfy `∑ λ_i = a(N - d)` and `∑ λ_i^2 = N(N - 1) - a^2(N - d)`
    with `1 ≤ d < N` and `d < a^2`, then `N * (a^2 - d) ≤ d * (a^2 - 1)`. -/
theorem lemmens_seidel_relative_bound {a d N : Nat} (hd : 1 ≤ d) (hdN : d < N) (hda : d < a * a)
    (eigs : List K) (hlen : eigs.length = d)
    (hTrace : listSumK eigs = ofIntK ((a : Int) * ((N : Int) - (d : Int))))
    (hFrob : listSumSqK eigs = ofIntK ((N : Int) * ((N : Int) - 1) -
      ((a : Int) * (a : Int)) * ((N : Int) - (d : Int)))) :
    N * (a * a - d) ≤ d * (a * a - 1) := by
  have hcs := cauchy_schwarz_list eigs
  rw [hlen, hTrace, hFrob, ← ofIntK_ofNat, ← ofIntK_mul, ← ofIntK_mul] at hcs
  -- Convert back to Int inequality via ofIntK_lt_ofIntK
  have hint : ((a : Int) * ((N : Int) - (d : Int))) * ((a : Int) * ((N : Int) - (d : Int))) ≤
      (d : Int) * ((N : Int) * ((N : Int) - 1) - ((a : Int) * (a : Int)) * ((N : Int) - (d : Int))) := by
    by_cases h : ((a : Int) * ((N : Int) - (d : Int))) * ((a : Int) * ((N : Int) - (d : Int))) ≤
        (d : Int) * ((N : Int) * ((N : Int) - 1) - ((a : Int) * (a : Int)) * ((N : Int) - (d : Int)))
    · exact h
    · exact absurd (ofIntK_lt_ofIntK (K := K) (by omega)) (not_lt_of_le hcs)
  -- Factor: d*S2 - S1^2 = N * (d*(a^2 - 1) - N*(a^2 - d)) ≥ 0
  have hfac :
      (d : Int) * ((N : Int) * ((N : Int) - 1) - ((a : Int) * (a : Int)) * ((N : Int) - (d : Int))) -
      ((a : Int) * ((N : Int) - (d : Int))) * ((a : Int) * ((N : Int) - (d : Int))) =
      (N : Int) * ((d : Int) * ((a : Int) * (a : Int) - 1) -
                   (N : Int) * ((a : Int) * (a : Int) - (d : Int))) := by
    have h1 : ((a : Int) * ((N : Int) - (d : Int))) * ((a : Int) * ((N : Int) - (d : Int))) =
        ((a : Int) * (a : Int)) * (((N : Int) - (d : Int)) * ((N : Int) - (d : Int))) := by
      rw [Int.mul_assoc, ← Int.mul_assoc ((N : Int) - (d : Int)) (a : Int),
          Int.mul_comm ((N : Int) - (d : Int)) (a : Int), Int.mul_assoc, ← Int.mul_assoc]
    rw [h1, Int.mul_sub, ← Int.mul_assoc (d : Int) ((a : Int) * (a : Int)),
        Int.mul_comm (d : Int) ((a : Int) * (a : Int)), Int.mul_assoc ((a : Int) * (a : Int))]
    have h2 : (d : Int) * ((N : Int) * ((N : Int) - 1)) -
        ((a : Int) * (a : Int)) * ((d : Int) * ((N : Int) - (d : Int))) -
        ((a : Int) * (a : Int)) * (((N : Int) - (d : Int)) * ((N : Int) - (d : Int))) =
        (d : Int) * ((N : Int) * ((N : Int) - 1)) -
        ((a : Int) * (a : Int)) * ((N : Int) * ((N : Int) - (d : Int))) := by
      have hsub : (d : Int) * ((N : Int) - (d : Int)) +
          ((N : Int) - (d : Int)) * ((N : Int) - (d : Int)) =
          (N : Int) * ((N : Int) - (d : Int)) := by
        rw [← Int.add_mul]
        congr 1; omega
      rw [Int.sub_sub, ← Int.mul_add, hsub]
    rw [h2]
    have hL : (d : Int) * ((N : Int) * ((N : Int) - 1)) -
        ((a : Int) * (a : Int)) * ((N : Int) * ((N : Int) - (d : Int))) =
        (N : Int) * ((d : Int) * ((N : Int) - 1) - ((a : Int) * (a : Int)) * ((N : Int) - (d : Int))) := by
      have ht1 : (d : Int) * ((N : Int) * ((N : Int) - 1)) = (N : Int) * ((d : Int) * ((N : Int) - 1)) := by ac_rfl
      have ht2 : ((a : Int) * (a : Int)) * ((N : Int) * ((N : Int) - (d : Int))) =
          (N : Int) * (((a : Int) * (a : Int)) * ((N : Int) - (d : Int))) := by ac_rfl
      rw [ht1, ht2, ← Int.mul_sub]
    rw [hL]
    congr 1
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_comm (N : Int) ((a : Int) * (a : Int))]
    have hcomm : ((a : Int) * (a : Int)) * (d : Int) = (d : Int) * ((a : Int) * (a : Int)) := Int.mul_comm _ _
    have hcomm2 : (N : Int) * (d : Int) = (d : Int) * (N : Int) := Int.mul_comm _ _
    rw [hcomm, hcomm2]
    omega
  have hprod_nn : 0 ≤ (N : Int) * ((d : Int) * ((a : Int) * (a : Int) - 1) -
      (N : Int) * ((a : Int) * (a : Int) - (d : Int))) := by
    rw [← hfac]; omega
  have hNpos : (0 : Int) < (N : Int) := by omega
  have hbrack : 0 ≤ (d : Int) * ((a : Int) * (a : Int) - 1) -
      (N : Int) * ((a : Int) * (a : Int) - (d : Int)) := by
    by_cases h : 0 ≤ (d : Int) * ((a : Int) * (a : Int) - 1) -
        (N : Int) * ((a : Int) * (a : Int) - (d : Int))
    · exact h
    · have hneg : (d : Int) * ((a : Int) * (a : Int) - 1) -
          (N : Int) * ((a : Int) * (a : Int) - (d : Int)) ≤ -1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ (N : Int))
      omega
  have ha1 : 1 ≤ a * a := by omega
  have hcast : ((N * (a * a - d) : Nat) : Int) ≤ ((d * (a * a - 1) : Nat) : Int) := by
    have h1 : ((N * (a * a - d) : Nat) : Int) = (N : Int) * ((a : Int) * (a : Int) - (d : Int)) := by
      rw [Int.natCast_mul, Int.natCast_sub (by omega), Int.natCast_mul]
    have h2 : ((d * (a * a - 1) : Nat) : Int) = (d : Int) * ((a : Int) * (a : Int) - 1) := by
      rw [Int.natCast_mul, Int.natCast_sub ha1, Int.natCast_mul]; rfl
    rw [h1, h2]; omega
  exact Int.ofNat_le.mp hcast

/-- Rank-Deficient Exclusion Theorem:
    If `rel(d - 1) = ⌊(a^2 - 1)(d - 1) / (a^2 - (d - 1))⌋ < N`, then NO proper subspace
    dimension `1 ≤ d' < d` can satisfy the Lemmens-Seidel relative bound `N * (a^2 - d') ≤ d' * (a^2 - 1)`! -/
theorem rank_deficient_impossible {a d d' N : Nat} (hd : 2 ≤ d) (hda : d < a * a)
    (hd'_lt : d' < d) (hrel : ((a * a - 1) * (d - 1)) / (a * a - (d - 1)) < N)
    (hbound : N * (a * a - d') ≤ d' * (a * a - 1)) : False := by
  have hd'_le : d' ≤ d - 1 := by omega
  have hden_pos : 0 < a * a - (d - 1) := by omega
  have hden_le : a * a - (d - 1) ≤ a * a - d' := by omega
  have hmono1 : N * (a * a - (d - 1)) ≤ N * (a * a - d') := Nat.mul_le_mul_left N hden_le
  have hmono2 : d' * (a * a - 1) ≤ (d - 1) * (a * a - 1) := Nat.mul_le_mul_right (a * a - 1) hd'_le
  have hcomb : N * (a * a - (d - 1)) ≤ (a * a - 1) * (d - 1) := by
    rw [Nat.mul_comm (a * a - 1) (d - 1)]
    exact Nat.le_trans hmono1 (Nat.le_trans hbound hmono2)
  have hdiv : N ≤ ((a * a - 1) * (d - 1)) / (a * a - (d - 1)) :=
    (Nat.le_div_iff_mul_le hden_pos).mpr hcomb
  omega

/-! ## 5. Polynomial Evaluation into `K`, Continuity, and Root Splitting -/

def evalK (p : IntPoly) (x : K) : K :=
  let rec go : Nat → K
    | 0 => 0
    | n + 1 => go n + ofIntK (p.coeff n) * powK x n
  go p.coeffs.length

def sumK : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => sumK n f + f n

theorem sumK_zero (f : Nat → K) : sumK 0 f = 0 := rfl
theorem sumK_succ (n : Nat) (f : Nat → K) : sumK (n + 1) f = sumK n f + f n := rfl

theorem sumK_congr {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) :
    sumK n f = sumK n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumK_succ, sumK_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumK_eq_zero {n : Nat} {f : Nat → K} (h : ∀ i, i < n → f i = 0) : sumK n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumK_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), add_zero]

theorem sumK_add (n : Nat) (f g : Nat → K) :
    sumK n (fun i => f i + g i) = sumK n f + sumK n g := by
  induction n with
  | zero => simp [sumK, zero_add]
  | succ n ih =>
    rw [sumK_succ, sumK_succ, sumK_succ, ih]
    calc (sumK n f + sumK n g) + (f n + g n)
        = sumK n f + (sumK n g + (f n + g n)) := add_assoc _ _ _
      _ = sumK n f + (f n + (sumK n g + g n)) := by
            congr 1; rw [← add_assoc, add_comm (sumK n g), add_assoc]
      _ = (sumK n f + f n) + (sumK n g + g n) := (add_assoc _ _ _).symm

theorem sumK_neg (n : Nat) (f : Nat → K) : sumK n (fun i => -f i) = -sumK n f := by
  induction n with
  | zero => exact neg_zero.symm
  | succ n ih => rw [sumK_succ, sumK_succ, ih, neg_add]

theorem sumK_mul_left (c : K) (n : Nat) (f : Nat → K) :
    sumK n (fun i => c * f i) = c * sumK n f := by
  induction n with
  | zero => simp [sumK, mul_zero]
  | succ n ih => rw [sumK_succ, sumK_succ, ih, left_distrib]

theorem sumK_mul_right (n : Nat) (f : Nat → K) (c : K) :
    sumK n (fun i => f i * c) = sumK n f * c := by
  induction n with
  | zero => simp [sumK, zero_mul]
  | succ n ih => rw [sumK_succ, sumK_succ, ih, right_distrib]

theorem sumK_extend {n m : Nat} {f : Nat → K} (hnm : n ≤ m)
    (hzero : ∀ i, n ≤ i → i < m → f i = 0) :
    sumK m f = sumK n f := by
  induction m with
  | zero => have hn : n = 0 := Nat.le_zero.mp hnm; subst hn; rfl
  | succ m ih =>
    cases Nat.eq_or_lt_of_le hnm with
    | inl heq => subst heq; rfl
    | inr hlt =>
      have hle : n ≤ m := Nat.le_of_lt_succ hlt
      rw [sumK_succ, hzero m hle (Nat.lt_succ_self m), add_zero]
      exact ih hle (fun i h1 h2 => hzero i h1 (Nat.lt_succ_of_lt h2))

theorem sumK_ofInt (n : Nat) (f : Nat → Int) :
    ofIntK (K := K) (sumInt n f) = sumK n (fun i => ofIntK (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumInt_succ, ofIntK_add, ih, sumK_succ]

theorem sumK_swap (m n : Nat) (f : Nat → Nat → K) :
    sumK m (fun i => sumK n (fun j => f i j)) =
    sumK n (fun j => sumK m (fun i => f i j)) := by
  induction m with
  | zero => symm; exact sumK_eq_zero (fun _ _ => rfl)
  | succ m ih => rw [sumK_succ, ih, ← sumK_add]; rfl

theorem evalK_eq_sumK (p : IntPoly) (x : K) :
    evalK p x = sumK p.coeffs.length (fun i => ofIntK (p.coeff i) * powK x i) := by
  unfold evalK
  suffices ∀ n : Nat, evalK.go p x n = sumK n (fun i => ofIntK (p.coeff i) * powK x i) from this _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [evalK.go, sumK_succ, ih]

theorem evalK_eq_sumK_of_bound (p : IntPoly) (x : K) {N : Nat}
    (hN : ∀ i, N ≤ i → p.coeff i = 0) :
    evalK p x = sumK N (fun i => ofIntK (p.coeff i) * powK x i) := by
  rw [evalK_eq_sumK]
  by_cases hle : p.coeffs.length ≤ N
  · symm
    exact sumK_extend hle (fun i hi _ => by rw [p.coeff_eq_zero_of_ge hi, ofIntK_zero, zero_mul])
  · exact sumK_extend (by omega) (fun i hi _ => by rw [hN i hi, ofIntK_zero, zero_mul])

theorem evalK_zero (x : K) : evalK (0 : IntPoly) x = 0 := rfl

theorem evalK_const (c : Int) (x : K) : evalK (const c) x = ofIntK c := by
  rw [evalK_eq_sumK_of_bound (const c) x (N := 1) (fun i hi => by
    have hne : i ≠ 0 := by omega
    rw [coeff_const]; simp [hne])]
  simp [sumK, coeff_const, powK_zero, zero_add, mul_one]

theorem evalK_one (x : K) : evalK (1 : IntPoly) x = 1 := by
  rw [← const_one, evalK_const, ofIntK_one]

theorem evalK_X (x : K) : evalK X x = x := by
  rw [evalK_eq_sumK_of_bound X x (N := 2) (fun i hi => by
    have hne : i ≠ 1 := by omega
    rw [coeff_X]; simp [hne])]
  simp [sumK, coeff_X, powK_one, ofIntK_zero, ofIntK_one, zero_mul, one_mul, zero_add]

theorem evalK_add (p q : IntPoly) (x : K) : evalK (p + q) x = evalK p x + evalK q x := by
  let N := max p.coeffs.length q.coeffs.length
  have hp : ∀ i, N ≤ i → p.coeff i = 0 := fun i hi => p.coeff_eq_zero_of_ge (by omega)
  have hq : ∀ i, N ≤ i → q.coeff i = 0 := fun i hi => q.coeff_eq_zero_of_ge (by omega)
  have hpq : ∀ i, N ≤ i → (p + q).coeff i = 0 := fun i hi => by
    rw [coeff_add, hp i hi, hq i hi]; rfl
  rw [evalK_eq_sumK_of_bound (p + q) x hpq, evalK_eq_sumK_of_bound p x hp,
      evalK_eq_sumK_of_bound q x hq, ← sumK_add]
  apply sumK_congr
  intro i _
  rw [coeff_add, ofIntK_add, right_distrib]

theorem evalK_neg (p : IntPoly) (x : K) : evalK (-p) x = -(evalK p x) := by
  have h := evalK_add p (-p) x
  rw [IntPoly.add_neg_cancel, evalK_zero] at h
  apply add_left_cancel (c := evalK p x)
  rw [add_neg_cancel, ← h]

theorem evalK_sub (p q : IntPoly) (x : K) : evalK (p - q) x = evalK p x - evalK q x := by
  rw [IntPoly.sub_eq_add_neg, evalK_add, evalK_neg]; rfl

theorem evalK_scale (c : Int) (p : IntPoly) (x : K) :
    evalK (scale c p) x = ofIntK c * evalK p x := by
  have h : ∀ i, p.coeffs.length ≤ i → (scale c p).coeff i = 0 := fun i hi => by
    rw [coeff_scale, p.coeff_eq_zero_of_ge hi, Int.mul_zero]
  rw [evalK_eq_sumK_of_bound (scale c p) x h, evalK_eq_sumK p x, ← sumK_mul_left]
  apply sumK_congr
  intro i _
  rw [coeff_scale, ofIntK_mul, mul_assoc]

theorem evalK_mul (p q : IntPoly) (x : K) : evalK (p * q) x = evalK p x * evalK q x := by
  let M := p.coeffs.length
  let N := q.coeffs.length
  have hpq : ∀ k, M + N ≤ k → (p * q).coeff k = 0 := fun k hk => by
    rw [coeff_mul]
    apply sumInt_eq_zero
    intro i hi
    by_cases hpi : M ≤ i
    · rw [p.coeff_eq_zero_of_ge hpi, Int.zero_mul]
    · rw [q.coeff_eq_zero_of_ge (by omega), Int.mul_zero]
  rw [evalK_eq_sumK_of_bound (p * q) x hpq, evalK_eq_sumK p x, evalK_eq_sumK q x]
  have hRHS :
      sumK M (fun i => ofIntK (p.coeff i) * powK x i) *
      sumK N (fun j => ofIntK (q.coeff j) * powK x j) =
      sumK M (fun i => sumK N (fun j => ofIntK (p.coeff i * q.coeff j) * powK x (i + j))) := by
    rw [← sumK_mul_right]
    apply sumK_congr
    intro i _
    rw [← sumK_mul_left]
    apply sumK_congr
    intro j _
    rw [ofIntK_mul, powK_add]
    calc (ofIntK (p.coeff i) * powK x i) * (ofIntK (q.coeff j) * powK x j)
        = ofIntK (p.coeff i) * (powK x i * (ofIntK (q.coeff j) * powK x j)) := mul_assoc _ _ _
      _ = ofIntK (p.coeff i) * (ofIntK (q.coeff j) * (powK x i * powK x j)) := by
            congr 1; rw [← mul_assoc, mul_comm (powK x i), mul_assoc]
      _ = (ofIntK (p.coeff i) * ofIntK (q.coeff j)) * (powK x i * powK x j) := (mul_assoc _ _ _).symm
  rw [hRHS]
  have hLHS :
      sumK (M + N) (fun k => ofIntK ((p * q).coeff k) * powK x k) =
      sumK (M + N) (fun k => sumK M (fun i =>
        if i ≤ k then ofIntK (p.coeff i * q.coeff (k - i)) * powK x k else 0)) := by
    apply sumK_congr
    intro k hk
    rw [coeff_mul, sumK_ofInt, ← sumK_mul_right]
    by_cases hkm : k + 1 ≤ M
    · symm
      rw [sumK_extend hkm]
      · apply sumK_congr
        intro i hi
        have hle : i ≤ k := by omega
        simp [hle]
      · intro i hi _
        have hnot : ¬ i ≤ k := by omega
        simp [hnot]
    · rw [sumK_extend (n := M) (by omega)]
      · apply sumK_congr
        intro i hi
        have hle : i ≤ k := by omega
        simp [hle]
      · intro i hi _
        rw [p.coeff_eq_zero_of_ge hi, Int.zero_mul, ofIntK_zero, zero_mul]
  rw [hLHS, sumK_swap]
  apply sumK_congr
  intro i hi
  have hinner : ∀ n : Nat, i + n ≤ M + N →
      sumK (i + n) (fun k => if i ≤ k then ofIntK (p.coeff i * q.coeff (k - i)) * powK x k else 0) =
      sumK n (fun j => ofIntK (p.coeff i * q.coeff j) * powK x (i + j)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.add_zero, sumK_zero]
      apply sumK_eq_zero
      intro k hk
      have hnot : ¬ i ≤ k := by omega
      simp [hnot]
    | succ n ihn =>
      intro hin
      have hadd : i + (n + 1) = (i + n) + 1 := by omega
      rw [hadd, sumK_succ, sumK_succ, ihn (by omega)]
      have hle : i ≤ i + n := by omega
      have hsub : i + n - i = n := by omega
      simp [hle, hsub]
  have h1 : sumK (M + N) (fun k => if i ≤ k then ofIntK (p.coeff i * q.coeff (k - i)) * powK x k else 0) =
      sumK (i + N) (fun k => if i ≤ k then ofIntK (p.coeff i * q.coeff (k - i)) * powK x k else 0) := by
    apply sumK_extend (by omega)
    intro k hk _
    have hle : i ≤ k := by omega
    have hge : N ≤ k - i := by omega
    simp [hle, q.coeff_eq_zero_of_ge hge, ofIntK_zero, zero_mul]
  rw [h1]
  exact hinner N (by omega)

theorem evalK_pow (p : IntPoly) (n : Nat) (x : K) :
    evalK (p ^ n) x = powK (evalK p x) n := by
  induction n with
  | zero => exact evalK_one x
  | succ n ih => rw [IntPoly.pow_succ, evalK_mul, ih, powK_succ]

theorem evalK_sumPoly (n : Nat) (f : Nat → IntPoly) (x : K) :
    evalK (sumPoly n f) x = sumK n (fun i => evalK (f i) x) := by
  induction n with
  | zero => exact evalK_zero x
  | succ n ih => rw [sumPoly_succ, evalK_add, ih, sumK_succ]

theorem evalK_compose (p q : IntPoly) (x : K) :
    evalK (compose p q) x = evalK p (evalK q x) := by
  unfold compose
  rw [evalK_sumPoly, evalK_eq_sumK]
  apply sumK_congr
  intro i _
  rw [evalK_scale, evalK_pow]

theorem evalK_half_scaled {p : IntPoly} {m : Nat} (hdeg : ∀ i, m < i → p.coeff i = 0) :
    ofIntK (K := K) (evalHalfScaled p m) =
    powK (ofIntK 2) m * evalK p (invK (ofIntK 2)) := by
  unfold evalHalfScaled
  rw [sumK_ofInt, evalK_eq_sumK_of_bound p _ (N := m + 1) (fun i hi => hdeg i (by omega)),
      ← sumK_mul_left]
  apply sumK_congr
  intro i hi
  rw [ofIntK_mul, ofIntK_pow]
  have h2m : powK (ofIntK (K := K) 2) m =
      powK (ofIntK 2) (m - i) * powK (ofIntK 2) i := by
    rw [← powK_add]; congr 1; omega
  have hcancel : powK (ofIntK (K := K) 2) i * powK (invK (ofIntK 2)) i = 1 := by
    rw [← mul_powK, mul_inv_cancel (ofIntK 2) two_ne_zero]
    clear h2m hi
    induction i with
    | zero => rfl
    | succ k ihk => rw [powK_succ, ihk, one_mul]
  calc ofIntK (p.coeff i) * powK (ofIntK 2) (m - i)
      = ofIntK (p.coeff i) * powK (ofIntK 2) (m - i) * 1 := (mul_one _).symm
    _ = ofIntK (p.coeff i) * powK (ofIntK 2) (m - i) *
          (powK (ofIntK 2) i * powK (invK (ofIntK 2)) i) := by rw [hcancel]
    _ = powK (ofIntK 2) (m - i) * powK (ofIntK 2) i *
          (ofIntK (p.coeff i) * powK (invK (ofIntK 2)) i) := by
            rw [mul_assoc, ← mul_assoc (powK (ofIntK 2) (m - i)),
                mul_comm (ofIntK (p.coeff i)) (powK (ofIntK 2) (m - i) * powK (ofIntK 2) i * _)]
            -- Direct clean rearrangement:
            rw [mul_comm (powK (ofIntK 2) (m - i) * powK (ofIntK 2) i * powK (invK (ofIntK 2)) i)]
            rw [← mul_assoc, mul_comm (ofIntK (p.coeff i)) (powK (ofIntK 2) (m - i) * powK (ofIntK 2) i),
                mul_assoc]
    _ = powK (ofIntK 2) m * (ofIntK (p.coeff i) * powK (invK (ofIntK 2)) i) := by rw [← h2m]

/-! ### Polynomial Continuity in Any `LinOrderedField K` (for Cancelling `(2x - 1)` at `x = 1/2`) -/

def ContAt (f : K → K) (x₀ : K) : Prop :=
  ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧ ∀ x : K, absK (x - x₀) < δ → absK (f x - f x₀) < ε

theorem absK_nonneg (x : K) : 0 ≤ absK x := by
  unfold absK
  by_cases h : 0 ≤ x
  · simp [h]
  · simp [h]; exact neg_nonneg (lt_of_not_le h).1

theorem absK_neg (x : K) : absK (-x) = absK x := by
  unfold absK
  by_cases h : 0 ≤ x
  · by_cases hneg : 0 ≤ -x
    · have h0 : x = 0 := le_antisymm x 0 (by
        have := neg_le_neg hneg; rw [neg_neg, neg_zero] at this; exact this) h
      subst h0; simp [neg_zero]
    · simp [h, hneg, neg_neg]
  · have hneg : 0 ≤ -x := neg_nonneg (lt_of_not_le h).1
    simp [h, hneg]

theorem le_absK (x : K) : x ≤ absK x := by
  unfold absK
  by_cases h : 0 ≤ x
  · simp [h, le_refl]
  · simp [h]; exact le_trans x 0 (-x) (lt_of_not_le h).1 (neg_nonneg (lt_of_not_le h).1)

theorem neg_le_absK (x : K) : -x ≤ absK x := by
  rw [← absK_neg]; exact le_absK (-x)

theorem absK_le_iff {x b : K} : absK x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  constructor
  · intro h
    refine ⟨?_, le_trans _ _ _ (le_absK x) h⟩
    have h1 := neg_le_neg (le_trans _ _ _ (neg_le_absK x) h)
    rw [neg_neg] at h1; exact h1
  · rintro ⟨h1, h2⟩
    unfold absK
    by_cases h : 0 ≤ x
    · simp [h, h2]
    · simp [h]; have := neg_le_neg h1; rw [neg_neg] at this; exact this

theorem absK_add_le (a b : K) : absK (a + b) ≤ absK a + absK b := by
  rw [absK_le_iff]
  constructor
  · rw [neg_add]
    exact add_le_add (by have := neg_le_neg (neg_le_absK a); rw [neg_neg] at this; exact this)
      (by have := neg_le_neg (neg_le_absK b); rw [neg_neg] at this; exact this)
  · exact add_le_add (le_absK a) (le_absK b)

theorem absK_mul (a b : K) : absK (a * b) = absK a * absK b := by
  unfold absK
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := mul_nonneg a b ha hb
    simp [ha, hb, hab]
  · have hbn : 0 ≤ -b := neg_nonneg (lt_of_not_le hb).1
    have hmul : 0 ≤ a * (-b) := mul_nonneg a (-b) ha hbn
    rw [mul_neg] at hmul
    by_cases hab : 0 ≤ a * b
    · have h0 : a * b = 0 := le_antisymm _ _ (by
        have := neg_le_neg hmul; rw [neg_neg, neg_zero] at this; exact this) hab
      simp only [ha, hb, ↓reduceIte, mul_neg, h0, neg_zero]
      split <;> rfl
    · simp [ha, hb, hab, mul_neg]
  · have han : 0 ≤ -a := neg_nonneg (lt_of_not_le ha).1
    have hmul : 0 ≤ (-a) * b := mul_nonneg (-a) b han hb
    rw [neg_mul] at hmul
    by_cases hab : 0 ≤ a * b
    · have h0 : a * b = 0 := le_antisymm _ _ (by
        have := neg_le_neg hmul; rw [neg_neg, neg_zero] at this; exact this) hab
      simp only [ha, hb, ↓reduceIte, neg_mul, h0, neg_zero]
      split <;> rfl
    · simp [ha, hb, hab, neg_mul]
  · have han : 0 ≤ -a := neg_nonneg (lt_of_not_le ha).1
    have hbn : 0 ≤ -b := neg_nonneg (lt_of_not_le hb).1
    have hab : 0 ≤ a * b := by rw [← neg_mul_neg]; exact mul_nonneg (-a) (-b) han hbn
    simp [ha, hb, hab, neg_mul_neg]

theorem absK_pos_of_ne_zero {x : K} (hx : x ≠ 0) : 0 < absK x := by
  refine ⟨absK_nonneg x, fun heq => hx ?_⟩
  unfold absK at heq
  by_cases h : 0 ≤ x
  · simp [h] at heq; exact heq.symm
  · simp [h] at heq
    have := congrArg (fun t => -t) heq
    rw [neg_zero, neg_neg] at this
    exact this.symm

def minK (a b : K) : K := if a ≤ b then a else b

theorem minK_le_left (a b : K) : minK a b ≤ a := by
  unfold minK; by_cases h : a ≤ b
  · simp [h, le_refl]
  · simp [h]; exact (lt_of_not_le h).1

theorem minK_le_right (a b : K) : minK a b ≤ b := by
  unfold minK; by_cases h : a ≤ b
  · simp [h]
  · simp [h, le_refl]

theorem minK_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < minK a b := by
  unfold minK; by_cases h : a ≤ b <;> simp [h, ha, hb]

theorem contAt_const (c x₀ : K) : ContAt (fun _ => c) x₀ := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun _ _ => ?_⟩
  rw [sub_self]
  unfold absK
  simp [le_refl, hε]

theorem contAt_id (x₀ : K) : ContAt (fun x => x) x₀ :=
  fun ε hε => ⟨ε, hε, fun _ hx => hx⟩

theorem contAt_add {f g : K → K} {x₀ : K} (hf : ContAt f x₀) (hg : ContAt g x₀) :
    ContAt (fun x => f x + g x) x₀ := by
  intro ε hε
  have hhalf : 0 < ε * invK (ofIntK 2) := mul_pos hε (inv_pos two_pos)
  rcases hf _ hhalf with ⟨δ₁, hδ₁, hf1⟩
  rcases hg _ hhalf with ⟨δ₂, hδ₂, hg2⟩
  refine ⟨minK δ₁ δ₂, minK_pos hδ₁ hδ₂, fun x hx => ?_⟩
  have h1 := hf1 x (lt_of_lt_of_le hx (minK_le_left δ₁ δ₂))
  have h2 := hg2 x (lt_of_lt_of_le hx (minK_le_right δ₁ δ₂))
  have htri : absK ((f x + g x) - (f x₀ + g x₀)) ≤ absK (f x - f x₀) + absK (g x - g x₀) := by
    have heq : (f x + g x) - (f x₀ + g x₀) = (f x - f x₀) + (g x - g x₀) := by
      simp only [sub_eq_add_neg, neg_add]
      calc f x + g x + (-f x₀ + -g x₀)
          = f x + (g x + (-f x₀ + -g x₀)) := add_assoc _ _ _
        _ = f x + (-f x₀ + (g x + -g x₀)) := by
              congr 1; rw [← add_assoc, add_comm (g x) (-f x₀), add_assoc]
        _ = (f x + -f x₀) + (g x + -g x₀) := (add_assoc _ _ _).symm
    rw [heq]
    exact absK_add_le _ _
  have hsum : absK (f x - f x₀) + absK (g x - g x₀) < ε := by
    have hlt := add_lt_add h1 h2
    have h2e : ε * invK (ofIntK 2) + ε * invK (ofIntK 2) = ε := by
      have h2eq : ofIntK (K := K) 2 = 1 + 1 := by show ofNatK 2 = 1 + 1; simp [ofNatK, zero_add]
      rw [← left_distrib, ← one_mul (invK (ofIntK 2)), ← right_distrib, ← h2eq,
          mul_inv_cancel (ofIntK 2) two_ne_zero, mul_one]
    rw [h2e] at hlt
    exact hlt
  exact lt_of_le_of_lt htri hsum

theorem contAt_mul {f g : K → K} {x₀ : K} (hf : ContAt f x₀) (hg : ContAt g x₀) :
    ContAt (fun x => f x * g x) x₀ := by
  intro ε hε
  let Mf : K := absK (f x₀) + 1
  let Mg : K := absK (g x₀) + 1
  have hMf : 0 < Mf := lt_of_le_of_lt (absK_nonneg _) (by
    have h := add_lt_add_left (zero_lt_one (K := K)) (absK (f x₀)); rw [add_zero] at h; exact h)
  have hMg : 0 < Mg := lt_of_le_of_lt (absK_nonneg _) (by
    have h := add_lt_add_left (zero_lt_one (K := K)) (absK (g x₀)); rw [add_zero] at h; exact h)
  have h2Mf : 0 < ofIntK 2 * Mf := mul_pos two_pos hMf
  have h2Mg : 0 < ofIntK 2 * Mg := mul_pos two_pos hMg
  have he1 : 0 < minK 1 (ε * invK (ofIntK 2 * Mg)) :=
    minK_pos zero_lt_one (mul_pos hε (inv_pos h2Mg))
  have he2 : 0 < minK 1 (ε * invK (ofIntK 2 * Mf)) :=
    minK_pos zero_lt_one (mul_pos hε (inv_pos h2Mf))
  rcases hf _ he1 with ⟨δ₁, hδ₁, hf1⟩
  rcases hg _ he2 with ⟨δ₂, hδ₂, hg2⟩
  refine ⟨minK δ₁ δ₂, minK_pos hδ₁ hδ₂, fun x hx => ?_⟩
  have hfx := hf1 x (lt_of_lt_of_le hx (minK_le_left δ₁ δ₂))
  have hgx := hg2 x (lt_of_lt_of_le hx (minK_le_right δ₁ δ₂))
  have hgx_bound : absK (g x) ≤ Mg := by
    have htri : absK (g x) ≤ absK (g x₀) + absK (g x - g x₀) := by
      have heq : g x = g x₀ + (g x - g x₀) := by
        rw [sub_eq_add_neg, add_comm (g x), ← add_assoc, add_neg_cancel, zero_add]
      conv => lhs; rw [heq]
      exact absK_add_le _ _
    exact le_trans _ _ _ htri (add_le_add_left _ _ _
      (le_trans _ _ _ hgx.1 (minK_le_left _ _)))
  have hsplit : f x * g x - f x₀ * g x₀ = (f x - f x₀) * g x + f x₀ * (g x - g x₀) := by
    rw [sub_mul, mul_sub]
    simp only [sub_eq_add_neg, add_assoc]
    congr 1
    rw [← add_assoc, neg_add_cancel, zero_add]
  have htri : absK (f x * g x - f x₀ * g x₀) ≤
      absK (f x - f x₀) * absK (g x) + absK (f x₀) * absK (g x - g x₀) := by
    rw [hsplit, ← absK_mul, ← absK_mul]
    exact absK_add_le _ _
  have h1 : absK (f x - f x₀) * absK (g x) < ε * invK (ofIntK 2) := by
    have hlt1 : absK (f x - f x₀) < ε * invK (ofIntK 2 * Mg) :=
      lt_of_lt_of_le hfx (minK_le_right _ _)
    have hmul1 : absK (f x - f x₀) * absK (g x) ≤ absK (f x - f x₀) * Mg :=
      mul_le_mul_of_nonneg_left hgx_bound (absK_nonneg _)
    have hmul2 : absK (f x - f x₀) * Mg < (ε * invK (ofIntK 2 * Mg)) * Mg :=
      mul_lt_mul_of_pos_right hlt1 hMg
    have hsimp : (ε * invK (ofIntK 2 * Mg)) * Mg = ε * invK (ofIntK 2) := by
      apply mul_left_cancel (a := ofIntK 2 * Mg) (fun h0 => h2Mg.2 h0.symm)
      let X := ofIntK (K := K) 2 * Mg
      calc X * ((ε * invK X) * Mg)
          = X * (invK X * (ε * Mg)) := by
              congr 1; rw [mul_assoc ε, mul_comm (invK X) Mg, ← mul_assoc ε, mul_comm (ε * Mg) (invK X)]
        _ = (X * invK X) * (ε * Mg) := (mul_assoc _ _ _).symm
        _ = ε * Mg := by rw [mul_inv_cancel X (fun h0 => h2Mg.2 h0.symm), one_mul]
        _ = (ofIntK 2 * invK (ofIntK 2)) * (ε * Mg) := by
              rw [mul_inv_cancel (ofIntK 2) two_ne_zero, one_mul]
        _ = (ofIntK 2 * Mg) * (ε * invK (ofIntK 2)) := by
              rw [mul_assoc, ← mul_assoc (invK (ofIntK 2)), mul_comm (invK (ofIntK 2)) ε,
                  mul_assoc ε, mul_comm (invK (ofIntK 2)) Mg, ← mul_assoc ε,
                  mul_comm ε Mg, mul_assoc Mg, ← mul_assoc]
    rw [hsimp] at hmul2
    exact lt_of_le_of_lt hmul1 hmul2
  have h2 : absK (f x₀) * absK (g x - g x₀) < ε * invK (ofIntK 2) := by
    have hlt2 : absK (g x - g x₀) < ε * invK (ofIntK 2 * Mf) :=
      lt_of_lt_of_le hgx (minK_le_right _ _)
    have hMf_ge : absK (f x₀) ≤ Mf := by
      have h := add_le_add_right (zero_le_one (K := K)) (absK (f x₀))
      rw [zero_add, add_comm] at h; exact h
    have hmul1 : absK (f x₀) * absK (g x - g x₀) ≤ Mf * absK (g x - g x₀) :=
      mul_le_mul_of_nonneg_right hMf_ge (absK_nonneg _)
    have hmul2 : Mf * absK (g x - g x₀) < Mf * (ε * invK (ofIntK 2 * Mf)) :=
      mul_lt_mul_of_pos_left hlt2 hMf
    have hsimp : Mf * (ε * invK (ofIntK 2 * Mf)) = ε * invK (ofIntK 2) := by
      apply mul_left_cancel (a := ofIntK 2 * Mf) (fun h0 => h2Mf.2 h0.symm)
      let X := ofIntK (K := K) 2 * Mf
      calc X * (Mf * (ε * invK X))
          = X * (invK X * (ε * Mf)) := by
              congr 1; rw [mul_comm Mf, mul_assoc ε, mul_comm (invK X) Mf,
                           ← mul_assoc ε, mul_comm (ε * Mf) (invK X)]
        _ = (X * invK X) * (ε * Mf) := (mul_assoc _ _ _).symm
        _ = ε * Mf := by rw [mul_inv_cancel X (fun h0 => h2Mf.2 h0.symm), one_mul]
        _ = (ofIntK 2 * invK (ofIntK 2)) * (ε * Mf) := by
              rw [mul_inv_cancel (ofIntK 2) two_ne_zero, one_mul]
        _ = (ofIntK 2 * Mf) * (ε * invK (ofIntK 2)) := by
              rw [mul_assoc, ← mul_assoc (invK (ofIntK 2)), mul_comm (invK (ofIntK 2)) ε,
                  mul_assoc ε, mul_comm (invK (ofIntK 2)) Mf, ← mul_assoc ε,
                  mul_comm ε Mf, mul_assoc Mf, ← mul_assoc]
    rw [hsimp] at hmul2
    exact lt_of_le_of_lt hmul1 hmul2
  have hsum : absK (f x - f x₀) * absK (g x) + absK (f x₀) * absK (g x - g x₀) < ε := by
    have hlt := add_lt_add h1 h2
    have h2e : ε * invK (ofIntK 2) + ε * invK (ofIntK 2) = ε := by
      have h2eq : ofIntK (K := K) 2 = 1 + 1 := by show ofNatK 2 = 1 + 1; simp [ofNatK, zero_add]
      rw [← left_distrib, ← one_mul (invK (ofIntK 2)), ← right_distrib, ← h2eq,
          mul_inv_cancel (ofIntK 2) two_ne_zero, mul_one]
    rw [h2e] at hlt
    exact hlt
  exact lt_of_le_of_lt htri hsum

theorem contAt_pow (n : Nat) (x₀ : K) : ContAt (fun x => powK x n) x₀ := by
  induction n with
  | zero => exact contAt_const 1 x₀
  | succ n ih => exact contAt_mul ih (contAt_id x₀)

theorem contAt_evalK (p : IntPoly) (x₀ : K) : ContAt (fun x : K => evalK p x) x₀ := by
  have heq : (fun x : K => evalK p x) = (fun x : K => sumK p.coeffs.length (fun i => ofIntK (p.coeff i) * powK x i)) :=
    funext (fun x => evalK_eq_sumK p x)
  rw [heq]
  suffices ∀ n : Nat, ContAt (fun x : K => sumK n (fun i => ofIntK (p.coeff i) * powK x i)) x₀ from this _
  intro n
  induction n with
  | zero => exact contAt_const 0 x₀
  | succ n ih => exact contAt_add ih (contAt_mul (contAt_const (K := K) (ofIntK (K := K) (p.coeff n)) x₀) (contAt_pow (K := K) n x₀))

theorem contAt_rootProd (rs : List K) (x₀ : K) :
    ContAt (fun x => listProdK (rs.map (fun r => x - r))) x₀ := by
  induction rs with
  | nil => exact contAt_const 1 x₀
  | cons r rs ih =>
    exact contAt_mul (contAt_add (contAt_id x₀) (contAt_const (-r) x₀)) ih

/-- Two continuous functions agreeing for all `x ≠ x₀` must also agree at `x₀`! -/
theorem eq_at_of_contAt_of_eq_ne {f g : K → K} {x₀ : K}
    (hf : ContAt f x₀) (hg : ContAt g x₀) (heq : ∀ x : K, x ≠ x₀ → f x = g x) :
    f x₀ = g x₀ := by
  by_cases h : f x₀ = g x₀
  · exact h
  · have hne : f x₀ - g x₀ ≠ 0 := fun h0 => h (sub_eq_zero.mp h0)
    have hε : 0 < absK (f x₀ - g x₀) * invK (ofIntK 2) :=
      mul_pos (absK_pos_of_ne_zero hne) (inv_pos two_pos)
    rcases hf _ hε with ⟨δ₁, hδ₁, hf1⟩
    rcases hg _ hε with ⟨δ₂, hδ₂, hg2⟩
    let δ := minK δ₁ δ₂
    have hδ : 0 < δ := minK_pos hδ₁ hδ₂
    let x := x₀ + δ * invK (ofIntK 2)
    have hstep_pos : 0 < δ * invK (ofIntK 2) := mul_pos hδ (inv_pos two_pos)
    have hx_ne : x ≠ x₀ := by
      intro hxeq
      have h0 : δ * invK (ofIntK 2) = 0 := add_left_cancel (c := x₀) (by rw [add_zero]; exact hxeq)
      exact hstep_pos.2 h0.symm
    have hx_dist : absK (x - x₀) < δ := by
      have hsub : x - x₀ = δ * invK (ofIntK 2) := by
        simp only [x, sub_eq_add_neg]; rw [add_comm x₀, add_assoc, add_neg_cancel, add_zero]
      rw [hsub]
      have habs : absK (δ * invK (ofIntK 2)) = δ * invK (ofIntK 2) := by
        unfold absK
        have hnn : 0 ≤ δ * invK (ofIntK 2) := hstep_pos.1
        simp only [hnn, ↓reduceIte]
      rw [habs]
      have h2gt1 : (1 : K) < ofIntK 2 := by
        have h := ofIntK_lt_ofIntK (K := K) (a := 1) (b := 2) (by omega)
        rw [ofIntK_one] at h; exact h
      have hmul := mul_lt_mul_of_pos_left h2gt1 hstep_pos
      rw [mul_one, mul_assoc, mul_comm (invK (ofIntK 2)) (ofIntK 2),
          mul_inv_cancel (ofIntK 2) two_ne_zero, mul_one] at hmul
      exact hmul
    have hfx := hf1 x (lt_of_lt_of_le hx_dist (minK_le_left δ₁ δ₂))
    have hgx := hg2 x (lt_of_lt_of_le hx_dist (minK_le_right δ₁ δ₂))
    have htri : absK (f x₀ - g x₀) ≤ absK (f x - f x₀) + absK (g x - g x₀) := by
      have hrew : f x₀ - g x₀ = -(f x - f x₀) + (g x - g x₀) := by
        rw [heq x hx_ne]
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        rw [add_comm (-g x) (f x₀), add_assoc, ← add_assoc (-g x) (g x),
            neg_add_cancel, zero_add]
      rw [hrew, ← absK_neg (f x - f x₀)]
      exact absK_add_le _ _
    have hsum : absK (f x - f x₀) + absK (g x - g x₀) < absK (f x₀ - g x₀) := by
      have hlt := add_lt_add hfx hgx
      have h2a : absK (f x₀ - g x₀) * invK (ofIntK 2) + absK (f x₀ - g x₀) * invK (ofIntK 2) =
          absK (f x₀ - g x₀) := by
        have h2eq : ofIntK (K := K) 2 = 1 + 1 := by show ofNatK 2 = 1 + 1; simp [ofNatK, zero_add]
        rw [← left_distrib, ← one_mul (invK (ofIntK 2)), ← right_distrib, ← h2eq,
            mul_inv_cancel (ofIntK 2) two_ne_zero, mul_one]
      rw [h2a] at hlt
      exact hlt
    exact absurd (lt_of_le_of_lt htri hsum) (not_lt_of_le (le_refl _))

/-! ### Splitting Predicate & Root Removal -/

def SplitsAs (p : IntPoly) (c : Int) (rs : List K) : Prop :=
  ∀ x : K, evalK p x = ofIntK c * listProdK (rs.map (fun r => x - r))

theorem listProdK_eq_zero_iff {xs : List K} : listProdK xs = 0 ↔ (0 : K) ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; exact absurd h.symm zero_ne_one
    · intro h; cases h
  | cons x xs ih =>
    simp only [listProdK]
    constructor
    · intro h
      rcases mul_eq_zero h with hx | hxs
      · subst hx; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (ih.mp hxs)
    · intro h
      cases h with
      | head => exact zero_mul _
      | tail _ hmem => rw [ih.mpr hmem, mul_zero]

theorem remove_root_from_list {rs : List K} {a : K} (hmem : a ∈ rs) :
    ∃ rs' : List K,
      rs'.length + 1 = rs.length ∧
      (∀ x : K, listProdK (rs.map (fun r => x - r)) =
        (x - a) * listProdK (rs'.map (fun r => x - r))) ∧
      listSumK rs = a + listSumK rs' ∧
      listSumSqK rs = a * a + listSumSqK rs' := by
  induction rs with
  | nil => cases hmem
  | cons r rest ih =>
    by_cases hra : r = a
    · subst hra
      refine ⟨rest, rfl, fun _ => rfl, rfl, rfl⟩
    · have hmem' : a ∈ rest := by
        cases hmem with
        | head => exact absurd rfl hra
        | tail _ hm => exact hm
      rcases ih hmem' with ⟨rest', hlen', hprod', hsum', hsq'⟩
      refine ⟨r :: rest', by simp [hlen'], fun x => ?_, ?_, ?_⟩
      · simp only [List.map_cons, listProdK, hprod' x]
        rw [← mul_assoc, mul_comm (x - r) (x - a), mul_assoc]
      · simp only [listSumK, hsum']
        rw [← add_assoc, add_comm r a, add_assoc]
      · simp only [listSumSqK, List.map_cons, listSumK] at hsq' ⊢
        rw [hsq', ← add_assoc, add_comm (r * r) (a * a), add_assoc]

/-- Factoring `F = (2X - 1) * G` preserves splitting onto the remaining `d - 1` roots (including at `1/2`). -/
theorem splitsAs_factor_twoX_sub_one {F G : IntPoly} {ws : List K}
    (hFG : F = (scale 2 X - 1) * G) (hFsplit : SplitsAs F 2 ws) :
    ∃ ws' : List K,
      ws'.length + 1 = ws.length ∧
      SplitsAs G 1 ws' ∧
      listSumK ws = invK (ofIntK 2) + listSumK ws' ∧
      listSumSqK ws = invK (ofIntK 2) * invK (ofIntK 2) + listSumSqK ws' := by
  let half : K := invK (ofIntK 2)
  have h2half : ofIntK (K := K) 2 * half = 1 := mul_inv_cancel (ofIntK 2) two_ne_zero
  have hFhalf : evalK F half = 0 := by
    rw [hFG, evalK_mul, evalK_sub, evalK_scale, evalK_X, evalK_one, h2half, sub_self, zero_mul]
  have hprod0 : listProdK (ws.map (fun r => half - r)) = 0 := by
    have h := hFsplit half
    rw [hFhalf] at h
    rcases mul_eq_zero h.symm with h20 | hp0
    · exact absurd h20 two_ne_zero
    · exact hp0
  have hmem0 : (0 : K) ∈ ws.map (fun r => half - r) := listProdK_eq_zero_iff.mp hprod0
  rcases List.mem_map.mp hmem0 with ⟨r0, hr0_mem, hr0_eq⟩
  have hr0_half : half = r0 := sub_eq_zero.mp hr0_eq
  subst hr0_half
  rcases remove_root_from_list hr0_mem with ⟨ws', hlen', hprod', hsum', hsq'⟩
  refine ⟨ws', hlen', ?_, hsum', hsq'⟩
  -- Prove SplitsAs G 1 ws' for ALL x (first for x ≠ half, then at half by continuity!)
  have hne : ∀ x : K, x ≠ half → evalK G x = ofIntK 1 * listProdK (ws'.map (fun r => x - r)) := by
    intro x hx
    have h1 := hFsplit x
    rw [hFG, evalK_mul, evalK_sub, evalK_scale, evalK_X, evalK_one, hprod' x] at h1
    have hlin : ofIntK 2 * (x - half) = ofIntK 2 * x - 1 := by
      rw [mul_sub, h2half]
    rw [← mul_assoc, hlin] at h1
    have hlin_ne : ofIntK 2 * x - 1 ≠ 0 := by
      intro h0
      rw [← hlin] at h0
      rcases mul_eq_zero h0 with h20 | hx0
      · exact two_ne_zero h20
      · exact hx (sub_eq_zero.mp hx0)
    have hG := mul_left_cancel hlin_ne h1
    rw [ofIntK_one, one_mul]
    exact hG
  intro x
  by_cases hx : x = half
  · subst hx
    have hcont1 := contAt_evalK G half
    have hcont2 := contAt_mul (contAt_const (ofIntK (K := K) 1) half) (contAt_rootProd ws' half)
    exact eq_at_of_contAt_of_eq_ne hcont1 hcont2 hne
  · exact hne x hx

/-- Squared product identity for `(evalHalfScaled p m)^2` in `K`. -/
theorem listProdK_sq_two_sub_one (rs : List K) :
    powK (ofIntK 2) rs.length * listProdK (rs.map (fun r => invK (ofIntK 2) - r)) *
    (powK (ofIntK 2) rs.length * listProdK (rs.map (fun r => invK (ofIntK 2) - r))) =
    listProdK (rs.map (fun r => (ofIntK 2 * r - 1) * (ofIntK 2 * r - 1))) := by
  have h2half : ofIntK (K := K) 2 * invK (ofIntK 2) = 1 :=
    mul_inv_cancel (ofIntK 2) two_ne_zero
  have hlin : powK (ofIntK 2) rs.length * listProdK (rs.map (fun r => invK (ofIntK 2) - r)) =
      listProdK (rs.map (fun r => 1 - ofIntK 2 * r)) := by
    induction rs with
    | nil => simp [powK_zero, listProdK, one_mul]
    | cons r rest ih =>
      simp only [List.length_cons, powK_succ, List.map_cons, listProdK]
      calc (powK (ofIntK 2) rest.length * ofIntK 2) * ((invK (ofIntK 2) - r) *
              listProdK (rest.map (fun r => invK (ofIntK 2) - r)))
          = (ofIntK 2 * (invK (ofIntK 2) - r)) *
              (powK (ofIntK 2) rest.length * listProdK (rest.map (fun r => invK (ofIntK 2) - r))) := by
              rw [mul_assoc, ← mul_assoc (ofIntK 2),
                  mul_comm (powK (ofIntK 2) rest.length) (ofIntK 2 * (invK (ofIntK 2) - r) * _)]
              -- Clean direct reassociation:
              let A := powK (ofIntK (K := K) 2) rest.length
              let B := ofIntK (K := K) 2 * (invK (ofIntK 2) - r)
              let C := listProdK (rest.map (fun r => invK (ofIntK 2) - r))
              show B * C * A = B * (A * C)
              rw [mul_assoc, mul_comm C A]
        _ = (1 - ofIntK 2 * r) * listProdK (rest.map (fun r => 1 - ofIntK 2 * r)) := by
              rw [mul_sub, h2half, ih]
  rw [hlin]
  clear hlin h2half
  induction rs with
  | nil => simp [listProdK, one_mul]
  | cons r rest ih =>
    simp only [List.map_cons, listProdK]
    have hsq : (1 - ofIntK 2 * r) * (1 - ofIntK 2 * r) =
        (ofIntK 2 * r - 1) * (ofIntK 2 * r - 1) := by
      have hneg : 1 - ofIntK 2 * r = -(ofIntK 2 * r - 1) := by
        simp only [sub_eq_add_neg, neg_add, neg_neg, add_comm]
      rw [hneg, neg_mul_neg]
    calc ((1 - ofIntK 2 * r) * listProdK (rest.map (fun r => 1 - ofIntK 2 * r))) *
         ((1 - ofIntK 2 * r) * listProdK (rest.map (fun r => 1 - ofIntK 2 * r)))
        = ((1 - ofIntK 2 * r) * (1 - ofIntK 2 * r)) *
          (listProdK (rest.map (fun r => 1 - ofIntK 2 * r)) *
           listProdK (rest.map (fun r => 1 - ofIntK 2 * r))) := by
            let A := (1 : K) - ofIntK 2 * r
            let B := listProdK (rest.map (fun r => 1 - ofIntK 2 * r))
            show (A * B) * (A * B) = (A * A) * (B * B)
            rw [mul_assoc, ← mul_assoc B A B, mul_comm B A, mul_assoc, ← mul_assoc]
      _ = ((ofIntK 2 * r - 1) * (ofIntK 2 * r - 1)) *
          listProdK (rest.map (fun r => (ofIntK 2 * r - 1) * (ofIntK 2 * r - 1))) := by
            rw [hsq, ih]

end LOF

/-! ## 6. Constructive Exact Rational Field `RatQ` (Non-Vacuity Instance of `LinOrderedField`) -/

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  coprime : Nat.gcd num.natAbs den = 1
  deriving DecidableEq

namespace RatQ

def mkNorm (n : Int) (d : Nat) (hd : 0 < d) : RatQ :=
  let g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hdg : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hng : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  let d' := d / g
  have hd'_pos : 0 < d' := by
    have hmul : g * d' = d := Nat.mul_div_cancel' hdg
    cases hd0 : d' with
    | zero => rw [hd0, Nat.mul_zero] at hmul; omega
    | succ _ => omega
  let n' : Int := n / (g : Int)
  have hn'_abs : n'.natAbs = n.natAbs / g := by
    show (n / (g : Int)).natAbs = n.natAbs / g
    have hg_dvd_n : (g : Int) ∣ n := by
      rcases hng with ⟨k, hk⟩
      by_cases hn0 : 0 ≤ n
      · refine ⟨(k : Int), ?_⟩
        have habs : (n.natAbs : Int) = n := Int.natAbs_of_nonneg hn0
        rw [← habs, hk, Int.natCast_mul]
      · refine ⟨-(k : Int), ?_⟩
        have habs : (n.natAbs : Int) = -n := Int.ofNat_natAbs_of_nonpos (by omega)
        have hm : (g : Int) * (k : Int) = -n := by rw [← Int.natCast_mul, ← hk, habs]
        rw [Int.mul_neg, hm, Int.neg_neg]
    have hmul : (g : Int) * (n / (g : Int)) = n := Int.mul_ediv_cancel' hg_dvd_n
    have habs := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hcancel : g * (n / (g : Int)).natAbs = g * (n.natAbs / g) := by
      rw [habs, Nat.mul_div_cancel' hng]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hcancel
  have hcop : Nat.gcd n'.natAbs d' = 1 := by
    rw [hn'_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  ⟨n', d', hd'_pos, hcop⟩

theorem mkNorm_cross (n : Int) (d : Nat) (hd : 0 < d) :
    (mkNorm n d hd).num * (d : Int) = n * ((mkNorm n d hd).den : Int) := by
  unfold mkNorm
  dsimp only
  let g := Nat.gcd n.natAbs d
  have hdg : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hng : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hg_dvd_n : (g : Int) ∣ n := by
    rcases hng with ⟨k, hk⟩
    by_cases hn0 : 0 ≤ n
    · refine ⟨(k : Int), ?_⟩
      have habs : (n.natAbs : Int) = n := Int.natAbs_of_nonneg hn0
      rw [← habs, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have habs : (n.natAbs : Int) = -n := Int.ofNat_natAbs_of_nonpos (by omega)
      have hm : (g : Int) * (k : Int) = -n := by rw [← Int.natCast_mul, ← hk, habs]
      rw [Int.mul_neg, hm, Int.neg_neg]
  have hd_eq : (d : Int) = (g : Int) * ((d / g : Nat) : Int) := by
    rw [← Int.natCast_mul, Nat.mul_div_cancel' hdg]
  have hn_eq : n = (g : Int) * (n / (g : Int)) := (Int.mul_ediv_cancel' hg_dvd_n).symm
  conv => lhs; rhs; rw [hd_eq]
  conv => rhs; lhs; rw [hn_eq]
  rw [← Int.mul_assoc, Int.mul_comm (n / (g : Int)) (g : Int), Int.mul_assoc]

theorem ext_cross {a b : RatQ} (h : a.num * (b.den : Int) = b.num * (a.den : Int)) : a = b := by
  have habs := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs
  have ha_dvd_b : a.den ∣ b.den := by
    have h1 : a.den ∣ a.num.natAbs * b.den := ⟨b.num.natAbs, by rw [habs, Nat.mul_comm]⟩
    exact (Nat.coprime_comm.mp a.coprime).dvd_of_dvd_mul_left h1
  have hb_dvd_a : b.den ∣ a.den := by
    have h1 : b.den ∣ b.num.natAbs * a.den := ⟨a.num.natAbs, by rw [← habs, Nat.mul_comm]⟩
    exact (Nat.coprime_comm.mp b.coprime).dvd_of_dvd_mul_left h1
  have hden : a.den = b.den := Nat.dvd_antisymm ha_dvd_b hb_dvd_a
  have hden_ne : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  rw [hden] at h
  have hnum : a.num = b.num := Int.eq_of_mul_eq_mul_right hden_ne h
  cases a; cases b; simp only at hnum hden; subst hnum; subst hden; rfl

def zeroQ : RatQ := ⟨0, 1, by omega, rfl⟩
def oneQ : RatQ := ⟨1, 1, by omega, rfl⟩
def addQ (a b : RatQ) : RatQ :=
  mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
def negQ (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos, by rw [Int.natAbs_neg]; exact a.coprime⟩
def mulQ (a b : RatQ) : RatQ :=
  mkNorm (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
def invQ (a : RatQ) : RatQ :=
  if h : a.num = 0 then zeroQ
  else
    let s : Int := if 0 < a.num then (a.den : Int) else -(a.den : Int)
    mkNorm s a.num.natAbs (by omega)
def leQ (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem addQ_cross (a b : RatQ) :
    (addQ a b).num * ((a.den * b.den : Nat) : Int) =
    (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((addQ a b).den : Int) :=
  mkNorm_cross _ _ _

theorem mulQ_cross (a b : RatQ) :
    (mulQ a b).num * ((a.den * b.den : Nat) : Int) =
    (a.num * b.num) * ((mulQ a b).den : Int) :=
  mkNorm_cross _ _ _

theorem cross_eq_of_scaled {a b : RatQ} {c : Int} (hc : c ≠ 0)
    (h : a.num * (b.den : Int) * c = b.num * (a.den : Int) * c) : a = b :=
  ext_cross (Int.eq_of_mul_eq_mul_right hc h)

instance : LinOrderedField RatQ where
  zero := zeroQ
  one := oneQ
  add := addQ
  neg := negQ
  mul := mulQ
  inv := invQ
  le := leQ
  decEq := inferInstance
  decLe := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
  add_comm := fun a b => by
    apply ext_cross
    have h1 := addQ_cross a b
    have h2 := addQ_cross b a
    have hdn : ((a.den * b.den : Nat) : Int) ≠ 0 := by have := Nat.mul_pos a.den_pos b.den_pos; omega
    apply Int.eq_of_mul_eq_mul_right hdn
    calc (addQ a b).num * ((addQ b a).den : Int) * ((a.den * b.den : Nat) : Int)
        = (addQ a b).num * ((a.den * b.den : Nat) : Int) * ((addQ b a).den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((addQ b a).den : Int), ← Int.mul_assoc]
      _ = (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((addQ a b).den : Int) * ((addQ b a).den : Int) := by
            rw [h1]
      _ = (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((addQ b a).den : Int) * ((addQ a b).den : Int) := by
            rw [Int.add_comm, Int.mul_assoc, Int.mul_comm ((addQ a b).den : Int), ← Int.mul_assoc]
      _ = (addQ b a).num * ((b.den * a.den : Nat) : Int) * ((addQ a b).den : Int) := by rw [← h2]
      _ = (addQ b a).num * ((addQ a b).den : Int) * ((a.den * b.den : Nat) : Int) := by
            rw [Nat.mul_comm b.den a.den, Int.mul_assoc, Int.mul_comm ((a.den * b.den : Nat) : Int), ← Int.mul_assoc]
  add_assoc := fun a b c => by
    let ab := addQ a b
    let bc := addQ b c
    let L := addQ ab c
    let R := addQ a bc
    have hab := addQ_cross a b
    have hbc := addQ_cross b c
    have hL := addQ_cross ab c
    have hR := addQ_cross a bc
    have hM_ne : (a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int) ≠ 0 := by
      have h1 : 0 < a.den * b.den * c.den * ab.den * bc.den :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos) ab.den_pos) bc.den_pos
      have hcast : (((a.den * b.den * c.den * ab.den * bc.den : Nat) : Int)) =
          (a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int) := by
        simp only [Int.natCast_mul]
      omega
    rw [Int.natCast_mul] at hab hbc hL hR
    apply ext_cross
    apply Int.eq_of_mul_eq_mul_right hM_ne
    -- Express both L.num * R.den * M and R.num * L.den * M in terms of a, b, c
    have hLHS : L.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int)) =
        (a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) +
         c.num * (a.den : Int) * (b.den : Int)) * (L.den : Int) * (ab.den : Int) := by
      have h1 : L.num * ((ab.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) =
          (ab.num * (c.den : Int) + c.num * (ab.den : Int)) * (L.den : Int) * ((a.den : Int) * (b.den : Int)) :=
        congrArg (fun t => t * ((a.den : Int) * (b.den : Int))) hL
      have h2 : (ab.num * (c.den : Int) + c.num * (ab.den : Int)) * ((a.den : Int) * (b.den : Int)) =
          (a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) +
           c.num * (a.den : Int) * (b.den : Int)) * (ab.den : Int) := by
        rw [Int.add_mul]
        have h2a : ab.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
            (ab.num * ((a.den : Int) * (b.den : Int))) * (c.den : Int) := by ac_rfl
        rw [h2a, hab, Int.add_mul, Int.add_mul]
        have h2b : a.num * (b.den : Int) * (ab.den : Int) * (c.den : Int) =
            a.num * (b.den : Int) * (c.den : Int) * (ab.den : Int) := by ac_rfl
        have h2c : b.num * (a.den : Int) * (ab.den : Int) * (c.den : Int) =
            b.num * (a.den : Int) * (c.den : Int) * (ab.den : Int) := by ac_rfl
        have h2d : c.num * (ab.den : Int) * ((a.den : Int) * (b.den : Int)) =
            c.num * (a.den : Int) * (b.den : Int) * (ab.den : Int) := by ac_rfl
        rw [h2b, h2c, h2d, ← Int.add_mul, ← Int.add_mul]
      have hL1 : L.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int)) =
          L.num * ((ab.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
      rw [hL1, h1, Int.mul_assoc, Int.mul_comm (L.den : Int), ← Int.mul_assoc, h2]
      ac_rfl
    have hRHS : R.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (bc.den : Int)) =
        (a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) +
         c.num * (a.den : Int) * (b.den : Int)) * (R.den : Int) * (bc.den : Int) := by
      have h1 : R.num * ((a.den : Int) * (bc.den : Int)) * ((b.den : Int) * (c.den : Int)) =
          (a.num * (bc.den : Int) + bc.num * (a.den : Int)) * (R.den : Int) * ((b.den : Int) * (c.den : Int)) :=
        congrArg (fun t => t * ((b.den : Int) * (c.den : Int))) hR
      have h2 : (a.num * (bc.den : Int) + bc.num * (a.den : Int)) * ((b.den : Int) * (c.den : Int)) =
          (a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) +
           c.num * (a.den : Int) * (b.den : Int)) * (bc.den : Int) := by
        rw [Int.add_mul]
        have h2a : bc.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) =
            (bc.num * ((b.den : Int) * (c.den : Int))) * (a.den : Int) := by ac_rfl
        rw [h2a, hbc, Int.add_mul, Int.add_mul]
        have h2b : a.num * (bc.den : Int) * ((b.den : Int) * (c.den : Int)) =
            a.num * (b.den : Int) * (c.den : Int) * (bc.den : Int) := by ac_rfl
        have h2c : b.num * (c.den : Int) * (bc.den : Int) * (a.den : Int) =
            b.num * (a.den : Int) * (c.den : Int) * (bc.den : Int) := by ac_rfl
        have h2d : c.num * (b.den : Int) * (bc.den : Int) * (a.den : Int) =
            c.num * (a.den : Int) * (b.den : Int) * (bc.den : Int) := by ac_rfl
        rw [h2b, h2c, h2d, ← Int.add_mul, ← Int.add_mul, Int.add_assoc]
      have hR1 : R.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (bc.den : Int)) =
          R.num * ((a.den : Int) * (bc.den : Int)) * ((b.den : Int) * (c.den : Int)) := by ac_rfl
      rw [hR1, h1, Int.mul_assoc, Int.mul_comm (R.den : Int), ← Int.mul_assoc, h2]
      ac_rfl
    -- Combine hLHS and hRHS cleanly
    let S := a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) +
      c.num * (a.den : Int) * (b.den : Int)
    have hL' : L.num * (R.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int)) =
        S * (L.den : Int) * (R.den : Int) * (ab.den : Int) * (bc.den : Int) := by
      have hstep : L.num * (R.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int)) =
          (L.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int))) * ((R.den : Int) * (bc.den : Int)) := by ac_rfl
      rw [hstep, hLHS]; show S * (L.den : Int) * (ab.den : Int) * ((R.den : Int) * (bc.den : Int)) = _; ac_rfl
    have hR' : R.num * (L.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int)) =
        S * (L.den : Int) * (R.den : Int) * (ab.den : Int) * (bc.den : Int) := by
      have hstep : R.num * (L.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int)) =
          (R.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (bc.den : Int))) * ((L.den : Int) * (ab.den : Int)) := by ac_rfl
      rw [hstep, hRHS]; show S * (R.den : Int) * (bc.den : Int) * ((L.den : Int) * (ab.den : Int)) = _; ac_rfl
    rw [hL', hR']
  zero_add := fun a => by
    apply ext_cross
    have h := addQ_cross zeroQ a
    simp only [zeroQ, Nat.one_mul, Int.zero_mul, Int.zero_add] at h
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.mul_one] at h
    exact h
  add_neg_cancel := fun a => by
    apply ext_cross
    have h := addQ_cross a (negQ a)
    simp only [negQ, Int.neg_mul, Int.add_right_neg, Int.zero_mul] at h
    have hd_ne : ((a.den * a.den : Nat) : Int) ≠ 0 := by have := Nat.mul_pos a.den_pos a.den_pos; omega
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    show (addQ a (negQ a)).num * ((1 : Nat) : Int) = 0 * ((addQ a (negQ a)).den : Int)
    rw [h1, Int.mul_one, Int.zero_mul]
    exact Int.eq_of_mul_eq_mul_right hd_ne (by rw [Int.zero_mul]; exact h)
  mul_comm := fun a b => by
    apply ext_cross
    have h1 := mulQ_cross a b
    have h2 := mulQ_cross b a
    have hdn : ((a.den * b.den : Nat) : Int) ≠ 0 := by have := Nat.mul_pos a.den_pos b.den_pos; omega
    apply Int.eq_of_mul_eq_mul_right hdn
    calc (mulQ a b).num * ((mulQ b a).den : Int) * ((a.den * b.den : Nat) : Int)
        = (mulQ a b).num * ((a.den * b.den : Nat) : Int) * ((mulQ b a).den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((mulQ b a).den : Int), ← Int.mul_assoc]
      _ = (a.num * b.num) * ((mulQ a b).den : Int) * ((mulQ b a).den : Int) := by rw [h1]
      _ = (b.num * a.num) * ((mulQ b a).den : Int) * ((mulQ a b).den : Int) := by
            rw [Int.mul_comm a.num b.num, Int.mul_assoc, Int.mul_comm ((mulQ a b).den : Int), ← Int.mul_assoc]
      _ = (mulQ b a).num * ((b.den * a.den : Nat) : Int) * ((mulQ a b).den : Int) := by rw [← h2]
      _ = (mulQ b a).num * ((mulQ a b).den : Int) * ((a.den * b.den : Nat) : Int) := by
            rw [Nat.mul_comm b.den a.den, Int.mul_assoc, Int.mul_comm ((a.den * b.den : Nat) : Int), ← Int.mul_assoc]
  mul_assoc := fun a b c => by
    let ab := mulQ a b
    let bc := mulQ b c
    let L := mulQ ab c
    let R := mulQ a bc
    have hab := mulQ_cross a b
    have hbc := mulQ_cross b c
    have hL := mulQ_cross ab c
    have hR := mulQ_cross a bc
    rw [Int.natCast_mul] at hab hbc hL hR
    have hM_ne : (a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int) ≠ 0 := by
      have h1 : 0 < a.den * b.den * c.den * ab.den * bc.den :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos) ab.den_pos) bc.den_pos
      have hcast : (((a.den * b.den * c.den * ab.den * bc.den : Nat) : Int)) =
          (a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int) := by
        simp only [Int.natCast_mul]
      omega
    apply ext_cross
    apply Int.eq_of_mul_eq_mul_right hM_ne
    have hL1 : L.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int)) =
        a.num * b.num * c.num * (L.den : Int) * (ab.den : Int) := by
      have h1 : L.num * ((ab.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) =
          ab.num * c.num * (L.den : Int) * ((a.den : Int) * (b.den : Int)) :=
        congrArg (fun t => t * ((a.den : Int) * (b.den : Int))) hL
      have h2 : ab.num * c.num * (L.den : Int) * ((a.den : Int) * (b.den : Int)) =
          (ab.num * ((a.den : Int) * (b.den : Int))) * (c.num * (L.den : Int)) := by ac_rfl
      rw [h2, hab] at h1
      have hL0 : L.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int)) =
          L.num * ((ab.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
      rw [hL0, h1]; change a.num * b.num * (ab.den : Int) * (c.num * (L.den : Int)) = _; ac_rfl
    have hR1 : R.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (bc.den : Int)) =
        a.num * b.num * c.num * (R.den : Int) * (bc.den : Int) := by
      have h1 : R.num * ((a.den : Int) * (bc.den : Int)) * ((b.den : Int) * (c.den : Int)) =
          a.num * bc.num * (R.den : Int) * ((b.den : Int) * (c.den : Int)) :=
        congrArg (fun t => t * ((b.den : Int) * (c.den : Int))) hR
      have h2 : a.num * bc.num * (R.den : Int) * ((b.den : Int) * (c.den : Int)) =
          (bc.num * ((b.den : Int) * (c.den : Int))) * (a.num * (R.den : Int)) := by ac_rfl
      rw [h2, hbc] at h1
      have hR0 : R.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (bc.den : Int)) =
          R.num * ((a.den : Int) * (bc.den : Int)) * ((b.den : Int) * (c.den : Int)) := by ac_rfl
      rw [hR0, h1]; change b.num * c.num * (bc.den : Int) * (a.num * (R.den : Int)) = _; ac_rfl
    let P := a.num * b.num * c.num
    have hL' : L.num * (R.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int)) =
        P * (L.den : Int) * (R.den : Int) * (ab.den : Int) * (bc.den : Int) := by
      have hs : L.num * (R.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int)) =
          (L.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int))) * ((R.den : Int) * (bc.den : Int)) := by ac_rfl
      rw [hs, hL1]; show P * (L.den : Int) * (ab.den : Int) * ((R.den : Int) * (bc.den : Int)) = _; ac_rfl
    have hR' : R.num * (L.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int)) =
        P * (L.den : Int) * (R.den : Int) * (ab.den : Int) * (bc.den : Int) := by
      have hs : R.num * (L.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (bc.den : Int)) =
          (R.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (bc.den : Int))) * ((L.den : Int) * (ab.den : Int)) := by ac_rfl
      rw [hs, hR1]; show P * (R.den : Int) * (bc.den : Int) * ((L.den : Int) * (ab.den : Int)) = _; ac_rfl
    rw [hL', hR']
  one_mul := fun a => by
    apply ext_cross
    have h := mulQ_cross oneQ a
    simp only [oneQ, Nat.one_mul, Int.one_mul] at h
    exact h
  left_distrib := fun a b c => by
    let bc := addQ b c
    let L := mulQ a bc
    let ab := mulQ a b
    let ac := mulQ a c
    let R := addQ ab ac
    have hbc := addQ_cross b c
    have hL := mulQ_cross a bc
    have hab := mulQ_cross a b
    have hac := mulQ_cross a c
    have hR := addQ_cross ab ac
    rw [Int.natCast_mul] at hbc hL hab hac hR
    have hM_ne : (a.den : Int) * (b.den : Int) * (c.den : Int) * (bc.den : Int) *
        (ab.den : Int) * (ac.den : Int) ≠ 0 := by
      have h1 : 0 < a.den * b.den * c.den * bc.den * ab.den * ac.den :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos) bc.den_pos) ab.den_pos) ac.den_pos
      have hcast : (((a.den * b.den * c.den * bc.den * ab.den * ac.den : Nat) : Int)) =
          (a.den : Int) * (b.den : Int) * (c.den : Int) * (bc.den : Int) * (ab.den : Int) * (ac.den : Int) := by
        simp only [Int.natCast_mul]
      omega
    let S := a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))
    have hL1 : L.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (bc.den : Int)) =
        S * (L.den : Int) * (bc.den : Int) := by
      have h1 : L.num * ((a.den : Int) * (bc.den : Int)) * ((b.den : Int) * (c.den : Int)) =
          a.num * bc.num * (L.den : Int) * ((b.den : Int) * (c.den : Int)) :=
        congrArg (fun t => t * ((b.den : Int) * (c.den : Int))) hL
      have h2 : a.num * bc.num * (L.den : Int) * ((b.den : Int) * (c.den : Int)) =
          a.num * (bc.num * ((b.den : Int) * (c.den : Int))) * (L.den : Int) := by ac_rfl
      rw [h2, hbc] at h1
      have hL0 : L.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (bc.den : Int)) =
          L.num * ((a.den : Int) * (bc.den : Int)) * ((b.den : Int) * (c.den : Int)) := by ac_rfl
      rw [hL0, h1]
      change a.num * ((b.num * (c.den : Int) + c.num * (b.den : Int)) * (bc.den : Int)) * (L.den : Int) =
             (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) * (L.den : Int) * (bc.den : Int)
      ac_rfl
    have hR1 : R.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (ac.den : Int)) =
        S * (R.den : Int) * (ab.den : Int) * (ac.den : Int) := by
      have h1 : R.num * ((ab.den : Int) * (ac.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) =
          (ab.num * (ac.den : Int) + ac.num * (ab.den : Int)) * (R.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) :=
        congrArg (fun t => t * ((a.den : Int) * (b.den : Int) * (c.den : Int))) hR
      have h2 : (ab.num * (ac.den : Int) + ac.num * (ab.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) =
          S * (ab.den : Int) * (ac.den : Int) := by
        rw [Int.add_mul]
        have h2a : ab.num * (ac.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) =
            (ab.num * ((a.den : Int) * (b.den : Int))) * ((c.den : Int) * (ac.den : Int)) := by ac_rfl
        have h2b : ac.num * (ab.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) =
            (ac.num * ((a.den : Int) * (c.den : Int))) * ((b.den : Int) * (ab.den : Int)) := by ac_rfl
        rw [h2a, h2b, hab, hac]
        have h3a : a.num * b.num * (ab.den : Int) * ((c.den : Int) * (ac.den : Int)) =
            a.num * (b.num * (c.den : Int)) * (ab.den : Int) * (ac.den : Int) := by ac_rfl
        have h3b : a.num * c.num * (ac.den : Int) * ((b.den : Int) * (ab.den : Int)) =
            a.num * (c.num * (b.den : Int)) * (ab.den : Int) * (ac.den : Int) := by ac_rfl
        rw [h3a, h3b, ← Int.add_mul, ← Int.add_mul, ← Int.mul_add]
      have hR0 : R.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (ac.den : Int)) =
          R.num * ((ab.den : Int) * (ac.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
      rw [hR0, h1, Int.mul_assoc, Int.mul_comm (R.den : Int), ← Int.mul_assoc, h2]; ac_rfl
    apply ext_cross
    apply Int.eq_of_mul_eq_mul_right hM_ne
    have hL' : L.num * (R.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) *
        (bc.den : Int) * (ab.den : Int) * (ac.den : Int)) =
        S * (L.den : Int) * (R.den : Int) * (bc.den : Int) * (ab.den : Int) * (ac.den : Int) := by
      have hs : L.num * (R.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) *
          (bc.den : Int) * (ab.den : Int) * (ac.den : Int)) =
          (L.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (bc.den : Int))) *
          ((R.den : Int) * (ab.den : Int) * (ac.den : Int)) := by ac_rfl
      rw [hs, hL1]; ac_rfl
    have hR' : R.num * (L.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) *
        (bc.den : Int) * (ab.den : Int) * (ac.den : Int)) =
        S * (L.den : Int) * (R.den : Int) * (bc.den : Int) * (ab.den : Int) * (ac.den : Int) := by
      have hs : R.num * (L.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) *
          (bc.den : Int) * (ab.den : Int) * (ac.den : Int)) =
          (R.num * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (ab.den : Int) * (ac.den : Int))) *
          ((L.den : Int) * (bc.den : Int)) := by ac_rfl
      rw [hs, hR1]; ac_rfl
    rw [hL', hR']
  mul_inv_cancel := fun a ha => by
    have hanum : a.num ≠ 0 := by
      intro h0
      apply ha
      apply ext_cross
      simp [zeroQ, h0]
    have hinv_eq : invQ a = mkNorm (if 0 < a.num then (a.den : Int) else -(a.den : Int))
        a.num.natAbs (by omega) := by
      unfold invQ; simp [hanum]
    have hi := mkNorm_cross (if 0 < a.num then (a.den : Int) else -(a.den : Int))
        a.num.natAbs (by omega)
    rw [← hinv_eq] at hi
    have hm := mulQ_cross a (invQ a)
    rw [Int.natCast_mul] at hm
    have hsign : a.num * (if 0 < a.num then (a.den : Int) else -(a.den : Int)) =
        (a.num.natAbs : Int) * (a.den : Int) := by
      by_cases hpos : 0 < a.num
      · simp only [hpos, ↓reduceIte]
        rw [Int.natAbs_of_nonneg (by omega)]
      · simp only [hpos, ↓reduceIte, Int.mul_neg]
        have habs : (a.num.natAbs : Int) = -a.num := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [habs, Int.neg_mul]
    have hd_ne : (a.den : Int) * ((invQ a).den : Int) * (a.num.natAbs : Int) ≠ 0 := by
      have := a.den_pos; have := (invQ a).den_pos
      have h1 : 0 < a.den * (invQ a).den * a.num.natAbs :=
        Nat.mul_pos (Nat.mul_pos a.den_pos (invQ a).den_pos) (by omega)
      have hcast : ((a.den * (invQ a).den * a.num.natAbs : Nat) : Int) =
          (a.den : Int) * ((invQ a).den : Int) * (a.num.natAbs : Int) := by
        simp only [Int.natCast_mul]
      omega
    apply ext_cross
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    simp only [oneQ, Int.one_mul, h1, Int.mul_one]
    apply Int.eq_of_mul_eq_mul_right hd_ne
    calc (mulQ a (invQ a)).num * ((a.den : Int) * ((invQ a).den : Int) * (a.num.natAbs : Int))
        = (mulQ a (invQ a)).num * ((a.den : Int) * ((invQ a).den : Int)) * (a.num.natAbs : Int) := by ac_rfl
      _ = (a.num * (invQ a).num) * ((mulQ a (invQ a)).den : Int) * (a.num.natAbs : Int) := by
            rw [hm]
      _ = a.num * ((invQ a).num * (a.num.natAbs : Int)) * ((mulQ a (invQ a)).den : Int) := by ac_rfl
      _ = (a.num * (if 0 < a.num then (a.den : Int) else -(a.den : Int))) * ((invQ a).den : Int) *
            ((mulQ a (invQ a)).den : Int) := by rw [hi]; ac_rfl
      _ = ((a.num.natAbs : Int) * (a.den : Int)) * ((invQ a).den : Int) *
            ((mulQ a (invQ a)).den : Int) := by rw [hsign]
      _ = ((mulQ a (invQ a)).den : Int) * ((a.den : Int) * ((invQ a).den : Int) * (a.num.natAbs : Int)) := by ac_rfl
  zero_ne_one := by
    intro h
    have hv := congrArg RatQ.num h
    simp [zeroQ, oneQ] at hv
  le_refl := fun a => Int.le_refl _
  le_trans := fun a b c hab hbc => by
    unfold leQ at hab hbc ⊢
    have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
    have h1 := Int.mul_le_mul_of_nonneg_right hab (by have := c.den_pos; omega : (0 : Int) ≤ (c.den : Int))
    have h2 := Int.mul_le_mul_of_nonneg_right hbc (by have := a.den_pos; omega : (0 : Int) ≤ (a.den : Int))
    have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
    rw [hmid] at h1
    have h3 := Int.le_trans h1 h2
    have hL : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
    have hR : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
    rw [hL, hR] at h3
    by_cases hle : a.num * (c.den : Int) ≤ c.num * (a.den : Int)
    · exact hle
    · have hgt : c.num * (a.den : Int) + 1 ≤ a.num * (c.den : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hgt (by omega : (0 : Int) ≤ (b.den : Int))
      rw [Int.add_mul, Int.one_mul] at hmul
      omega
  le_antisymm := fun a b hab hba => ext_cross (Int.le_antisymm hab hba)
  le_total := fun a b => by
    unfold leQ; by_cases h : a.num * (b.den : Int) ≤ b.num * (a.den : Int)
    · exact Or.inl h
    · exact Or.inr (by omega)
  add_le_add_left := fun a b c hab => by
    unfold leQ at hab ⊢
    have h1 := addQ_cross c a
    have h2 := addQ_cross c b
    rw [Int.natCast_mul] at h1 h2
    have hpos : (0 : Int) < (c.den : Int) * (a.den : Int) * (b.den : Int) := by
      have h := Nat.mul_pos (Nat.mul_pos c.den_pos a.den_pos) b.den_pos
      have hc : ((c.den * a.den * b.den : Nat) : Int) = (c.den : Int) * (a.den : Int) * (b.den : Int) := by
        simp only [Int.natCast_mul]
      omega
    have hL : (addQ c a).num * ((addQ c b).den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int)) =
        (c.num * (a.den : Int) * (b.den : Int) + a.num * (b.den : Int) * (c.den : Int)) *
        ((addQ c a).den : Int) * ((addQ c b).den : Int) := by
      have hs : (addQ c a).num * ((addQ c b).den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int)) =
          ((addQ c a).num * ((c.den : Int) * (a.den : Int))) * ((b.den : Int) * ((addQ c b).den : Int)) := by
        rw [← Int.mul_assoc, Int.mul_assoc (addQ c a).num, Int.mul_comm ((addQ c b).den : Int),
            ← Int.mul_assoc (addQ c a).num, Int.mul_assoc, Int.mul_comm ((addQ c b).den : Int)]
      rw [hs, h1]
      rw [Int.mul_assoc, Int.mul_comm ((addQ c a).den : Int) ((b.den : Int) * ((addQ c b).den : Int)),
          ← Int.mul_assoc, ← Int.mul_assoc, Int.add_mul]
      have ha1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      rw [ha1, Int.mul_assoc _ ((addQ c b).den : Int), Int.mul_comm ((addQ c b).den : Int), ← Int.mul_assoc]
    have hR : (addQ c b).num * ((addQ c a).den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int)) =
        (c.num * (a.den : Int) * (b.den : Int) + b.num * (a.den : Int) * (c.den : Int)) *
        ((addQ c a).den : Int) * ((addQ c b).den : Int) := by
      have hs : (addQ c b).num * ((addQ c a).den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int)) =
          ((addQ c b).num * ((c.den : Int) * (b.den : Int))) * ((a.den : Int) * ((addQ c a).den : Int)) := by
        have hx : (c.den : Int) * (a.den : Int) * (b.den : Int) = (c.den : Int) * (b.den : Int) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
        rw [hx, ← Int.mul_assoc, Int.mul_assoc (addQ c b).num, Int.mul_comm ((addQ c a).den : Int),
            ← Int.mul_assoc (addQ c b).num, Int.mul_assoc, Int.mul_comm ((addQ c a).den : Int)]
      rw [hs, h2]
      rw [Int.mul_assoc, Int.mul_comm ((addQ c b).den : Int) ((a.den : Int) * ((addQ c a).den : Int)),
          ← Int.mul_assoc, ← Int.mul_assoc, Int.add_mul]
      have hc1 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
      have hb1 : b.num * (c.den : Int) * (a.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      rw [hc1, hb1]
    have hcore : c.num * (a.den : Int) * (b.den : Int) + a.num * (b.den : Int) * (c.den : Int) ≤
        c.num * (a.den : Int) * (b.den : Int) + b.num * (a.den : Int) * (c.den : Int) := by
      have hmul := Int.mul_le_mul_of_nonneg_right hab (by have := c.den_pos; omega : (0 : Int) ≤ (c.den : Int))
      omega
    have hdd : (0 : Int) ≤ ((addQ c a).den : Int) * ((addQ c b).den : Int) := by
      have := (addQ c a).den_pos; have := (addQ c b).den_pos
      exact Int.mul_nonneg (by omega) (by omega)
    have hscaled : (addQ c a).num * ((addQ c b).den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int)) ≤
        (addQ c b).num * ((addQ c a).den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int)) := by
      rw [hL, hR, Int.mul_assoc _ ((addQ c a).den : Int), Int.mul_assoc _ ((addQ c a).den : Int)]
      exact Int.mul_le_mul_of_nonneg_right hcore hdd
    by_cases hle : (addQ c a).num * ((addQ c b).den : Int) ≤ (addQ c b).num * ((addQ c a).den : Int)
    · exact hle
    · have hgt : (addQ c b).num * ((addQ c a).den : Int) + 1 ≤ (addQ c a).num * ((addQ c b).den : Int) := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hgt (by omega : (0 : Int) ≤ (c.den : Int) * (a.den : Int) * (b.den : Int))
      rw [Int.add_mul, Int.one_mul] at hm
      omega
  mul_nonneg := fun a b ha hb => by
    unfold leQ at ha hb ⊢
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    simp only [zeroQ, Int.zero_mul, h1, Int.mul_one] at ha hb ⊢
    have hm := mulQ_cross a b
    have hab_nn : 0 ≤ a.num * b.num := Int.mul_nonneg ha hb
    have hmul_nn : 0 ≤ (mulQ a b).num * ((a.den * b.den : Nat) : Int) := by
      rw [hm]
      exact Int.mul_nonneg hab_nn (by have := (mulQ a b).den_pos; omega)
    have hd_pos : (0 : Int) < ((a.den * b.den : Nat) : Int) := by
      have := Nat.mul_pos a.den_pos b.den_pos; omega
    by_cases h0 : 0 ≤ (mulQ a b).num
    · exact h0
    · have hneg : (mulQ a b).num ≤ -1 := by omega
      have h1 := Int.mul_le_mul_of_nonneg_right hneg (by omega : (0 : Int) ≤ ((a.den * b.den : Nat) : Int))
      omega

end RatQ

end EquiangularParity
