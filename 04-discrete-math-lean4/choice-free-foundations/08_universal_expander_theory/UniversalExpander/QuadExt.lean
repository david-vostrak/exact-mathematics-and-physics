-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import UniversalExpander.Rat

/-!
# Exact Choice-Free Quadratic Ring `Z[√q]` (`QuadExt q`)

Exact representation of `a + b * √q` with integer coordinates `(a, b)` for any `q : Nat`.
Provides exact decidable ordering (`nonneg`, `le`), full ring and ordered-ring proofs,
finite sums over `Fin n`, and the Constructive Quadratic Extension Transfer Lemma
lifting rational spectral bounds to `QuadExt q` without real numbers or `Classical.choice`.
-/

namespace UniversalExpander

/-- Element `a + b * √q` in the exact quadratic ring `Z[√q]`. -/
structure QuadExt (q : Nat) where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace QuadExt

variable {q : Nat}

@[inline] def ofInt (z : Int) : QuadExt q := ⟨z, 0⟩
@[inline] def ofNat (n : Nat) : QuadExt q := ⟨(n : Int), 0⟩
@[inline] def sqrtQ : QuadExt q := ⟨0, 1⟩
@[inline] def zero : QuadExt q := ⟨0, 0⟩
@[inline] def one : QuadExt q := ⟨1, 0⟩

@[inline] def add (x y : QuadExt q) : QuadExt q := ⟨x.a + y.a, x.b + y.b⟩
@[inline] def neg (x : QuadExt q) : QuadExt q := ⟨-x.a, -x.b⟩
@[inline] def sub (x y : QuadExt q) : QuadExt q := ⟨x.a - y.a, x.b - y.b⟩
@[inline] def mul (x y : QuadExt q) : QuadExt q :=
  ⟨x.a * y.a + (q : Int) * (x.b * y.b), x.a * y.b + x.b * y.a⟩

/-- Algebraic norm `N(a + b√q) = a^2 - q * b^2`. -/
@[inline] def norm (x : QuadExt q) : Int :=
  x.a * x.a - (q : Int) * (x.b * x.b)

/-- Power `x^k` in `Z[√q]`. -/
def pow (x : QuadExt q) : Nat → QuadExt q
  | 0 => one
  | k + 1 => mul (pow x k) x

instance : Zero (QuadExt q) := ⟨zero⟩
instance : One (QuadExt q) := ⟨one⟩
instance : Add (QuadExt q) := ⟨add⟩
instance : Neg (QuadExt q) := ⟨neg⟩
instance : Sub (QuadExt q) := ⟨sub⟩
instance : Mul (QuadExt q) := ⟨mul⟩
instance : OfNat (QuadExt q) n := ⟨ofNat n⟩

@[simp] theorem zero_a : (0 : QuadExt q).a = 0 := rfl
@[simp] theorem zero_b : (0 : QuadExt q).b = 0 := rfl
@[simp] theorem one_a : (1 : QuadExt q).a = 1 := rfl
@[simp] theorem one_b : (1 : QuadExt q).b = 0 := rfl
@[simp] theorem ofInt_a (z : Int) : (ofInt (q := q) z).a = z := rfl
@[simp] theorem ofInt_b (z : Int) : (ofInt (q := q) z).b = 0 := rfl
@[simp] theorem ofNat_a (n : Nat) : (ofNat (q := q) n).a = (n : Int) := rfl
@[simp] theorem ofNat_b (n : Nat) : (ofNat (q := q) n).b = 0 := rfl
@[simp] theorem sqrtQ_a : (sqrtQ (q := q)).a = 0 := rfl
@[simp] theorem sqrtQ_b : (sqrtQ (q := q)).b = 1 := rfl
@[simp] theorem add_a (x y : QuadExt q) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : QuadExt q) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : QuadExt q) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : QuadExt q) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : QuadExt q) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : QuadExt q) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : QuadExt q) : (x * y).a = x.a * y.a + (q : Int) * (x.b * y.b) := rfl
@[simp] theorem mul_b (x y : QuadExt q) : (x * y).b = x.a * y.b + x.b * y.a := rfl

@[ext]
theorem ext {x y : QuadExt q} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

/-! ### Exact Ring Axioms -/

theorem add_comm (x y : QuadExt q) : x + y = y + x := by
  apply ext <;> simp only [add_a, add_b] <;> omega

theorem add_assoc (x y z : QuadExt q) : (x + y) + z = x + (y + z) := by
  apply ext <;> simp only [add_a, add_b] <;> omega

theorem add_zero (x : QuadExt q) : x + 0 = x := by
  apply ext <;> simp only [add_a, add_b, zero_a, zero_b] <;> omega

theorem zero_add (x : QuadExt q) : 0 + x = x := by
  rw [add_comm, add_zero]

theorem add_neg (x : QuadExt q) : x + (-x) = 0 := by
  apply ext <;> simp only [add_a, add_b, neg_a, neg_b, zero_a, zero_b] <;> omega

theorem neg_neg (x : QuadExt q) : -(-x) = x := by
  apply ext <;> simp only [neg_a, neg_b, Int.neg_neg]

theorem neg_add (x y : QuadExt q) : -(x + y) = (-x) + (-y) := by
  apply ext <;> simp only [neg_a, neg_b, add_a, add_b] <;> omega

theorem sub_eq_add_neg (x y : QuadExt q) : x - y = x + (-y) := by
  apply ext <;> simp only [sub_a, sub_b, add_a, add_b, neg_a, neg_b] <;> omega

theorem sub_self (x : QuadExt q) : x - x = 0 := by
  rw [sub_eq_add_neg, add_neg]

theorem mul_comm (x y : QuadExt q) : x * y = y * x := by
  apply ext <;> simp only [mul_a, mul_b]
  · rw [Int.mul_comm x.a y.a, Int.mul_comm x.b y.b]
  · rw [Int.mul_comm x.a y.b, Int.mul_comm x.b y.a, Int.add_comm]

theorem mul_assoc (x y z : QuadExt q) : (x * y) * z = x * (y * z) := by
  apply ext <;> simp only [mul_a, mul_b]
  · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : x.a * y.a * z.a = x.a * (y.a * z.a) := by ac_rfl
    have t2 : (q : Int) * (x.b * y.b) * z.a = (q : Int) * (x.b * (y.b * z.a)) := by ac_rfl
    have t3 : (q : Int) * (x.a * y.b * z.b) = x.a * ((q : Int) * (y.b * z.b)) := by ac_rfl
    have t4 : (q : Int) * (x.b * y.a * z.b) = (q : Int) * (x.b * (y.a * z.b)) := by ac_rfl
    rw [t1, t2, t3, t4]; omega
  · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : x.a * y.a * z.b = x.a * (y.a * z.b) := by ac_rfl
    have t2 : (q : Int) * (x.b * y.b) * z.b = x.b * ((q : Int) * (y.b * z.b)) := by ac_rfl
    have t3 : x.a * y.b * z.a = x.a * (y.b * z.a) := by ac_rfl
    have t4 : x.b * y.a * z.a = x.b * (y.a * z.a) := by ac_rfl
    rw [t1, t2, t3, t4]; omega

theorem mul_one (x : QuadExt q) : x * 1 = x := by
  apply ext <;> simp only [mul_a, mul_b, one_a, one_b, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

theorem one_mul (x : QuadExt q) : 1 * x = x := by
  rw [mul_comm, mul_one]

theorem mul_zero (x : QuadExt q) : x * 0 = 0 := by
  apply ext <;> simp only [mul_a, mul_b, zero_a, zero_b, Int.mul_zero, Int.add_zero]

theorem zero_mul (x : QuadExt q) : 0 * x = 0 := by
  rw [mul_comm, mul_zero]

theorem left_distrib (x y z : QuadExt q) : x * (y + z) = x * y + x * z := by
  apply ext <;> simp only [mul_a, mul_b, add_a, add_b]
  · rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
  · rw [Int.mul_add, Int.mul_add]; omega

theorem right_distrib (x y z : QuadExt q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : QuadExt q) : (-x) * y = -(x * y) := by
  apply ext <;> simp only [mul_a, mul_b, neg_a, neg_b]
  · rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_add]
  · rw [Int.neg_mul, Int.neg_mul, Int.neg_add]

theorem mul_neg (x y : QuadExt q) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem left_distrib_sub (x y z : QuadExt q) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]

theorem right_distrib_sub (x y z : QuadExt q) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, neg_mul]

theorem ofInt_add (m n : Int) : (ofInt (q := q) (m + n)) = ofInt m + ofInt n := by
  apply ext <;> simp only [ofInt_a, ofInt_b, add_a, add_b, Int.add_zero]

theorem ofInt_mul (m n : Int) : (ofInt (q := q) (m * n)) = ofInt m * ofInt n := by
  apply ext <;> simp only [ofInt_a, ofInt_b, mul_a, mul_b, Int.mul_zero, Int.zero_mul, Int.add_zero]

theorem ofInt_sub (m n : Int) : (ofInt (q := q) (m - n)) = ofInt m - ofInt n := by
  apply ext <;> simp only [ofInt_a, ofInt_b, sub_a, sub_b, Int.sub_zero]

theorem sqrtQ_sq : (sqrtQ (q := q)) * sqrtQ = ofNat q := by
  apply ext <;> simp only [mul_a, mul_b, sqrtQ_a, sqrtQ_b, ofNat_a, ofNat_b,
                           Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero]

/-- Brahmagupta–Fibonacci norm multiplicativity: `N(x * y) = N(x) * N(y)`. -/
theorem norm_mul (x y : QuadExt q) : norm (x * y) = norm x * norm y := by
  unfold norm
  simp only [mul_a, mul_b]
  let Q : Int := (q : Int)
  let a := x.a; let b := x.b; let c := y.a; let d := y.b
  change (a * c + Q * (b * d)) * (a * c + Q * (b * d)) - Q * ((a * d + b * c) * (a * d + b * c)) =
         (a * a - Q * (b * b)) * (c * c - Q * (d * d))
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
  rw [Int.mul_add, Int.mul_add, Int.mul_add]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have e1 : a * c * (a * c) = a * a * (c * c) := by ac_rfl
  have e2 : Q * (b * d) * (Q * (b * d)) = Q * (b * b) * (Q * (d * d)) := by ac_rfl
  have e3 : a * c * (Q * (b * d)) = Q * (a * d * (b * c)) := by ac_rfl
  have e4 : Q * (b * d) * (a * c) = Q * (a * d * (b * c)) := by ac_rfl
  have e5 : Q * (a * d * (a * d)) = a * a * (Q * (d * d)) := by ac_rfl
  have e6 : Q * (b * c * (b * c)) = Q * (b * b) * (c * c) := by ac_rfl
  have e7 : Q * (b * c * (a * d)) = Q * (a * d * (b * c)) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6, e7]; omega

/-- Exact square of `(√q - 1)`. -/
theorem sq_sqrtQ_sub_one : (sqrtQ (q := q) - 1) * (sqrtQ - 1) = ⟨(q : Int) + 1, -2⟩ := by
  apply ext <;> simp only [mul_a, mul_b, sub_a, sub_b, sqrtQ_a, sqrtQ_b, one_a, one_b] <;> omega

/-- Exact square of `(√q)^m` is the pure integer `q^m`. -/
theorem pow_sqrtQ_sq (m : Nat) :
    pow (sqrtQ (q := q)) m * pow (sqrtQ (q := q)) m = ofNat (q ^ m) := by
  induction m with
  | zero =>
    apply ext <;> simp only [pow, one, ofNat_a, ofNat_b, mul_a, mul_b, Nat.pow_zero] <;> simp
  | succ k ih =>
    have h1 : pow (sqrtQ (q := q)) (k + 1) = pow sqrtQ k * sqrtQ := rfl
    rw [h1]
    calc (pow sqrtQ k * sqrtQ) * (pow sqrtQ k * sqrtQ)
        = (pow sqrtQ k * pow sqrtQ k) * (sqrtQ * sqrtQ) := by
            rw [mul_assoc, ← mul_assoc sqrtQ (pow sqrtQ k) sqrtQ,
                mul_comm sqrtQ (pow sqrtQ k), mul_assoc (pow sqrtQ k) sqrtQ sqrtQ,
                ← mul_assoc (pow sqrtQ k) (pow sqrtQ k)]
      _ = ofNat (q ^ k) * ofNat q := by rw [ih, sqrtQ_sq]
      _ = ofNat (q ^ (k + 1)) := by
            apply ext <;> simp only [mul_a, mul_b, ofNat_a, ofNat_b, Nat.pow_succ, Int.natCast_mul,
                                     Int.mul_zero, Int.zero_mul, Int.add_zero]

/-- Exact coordinates of `(√q)^m` are always non-negative. -/
theorem pow_sqrtQ_coords_nonneg (m : Nat) :
    0 ≤ (pow (sqrtQ (q := q)) m).a ∧ 0 ≤ (pow (sqrtQ (q := q)) m).b := by
  induction m with
  | zero => simp [pow, one]
  | succ k ih =>
    have h1 : pow (sqrtQ (q := q)) (k + 1) = pow sqrtQ k * sqrtQ := rfl
    rw [h1]
    simp only [mul_a, mul_b, sqrtQ_a, sqrtQ_b, Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero]
    exact ⟨Int.mul_nonneg (by omega) ih.2, ih.1⟩

/-! ### Exact Decidable Ordering on `QuadExt q` -/

/-- Exact constructive predicate `a + b * √q ≥ 0` with ZERO real numbers. -/
def nonneg (x : QuadExt q) : Prop :=
  (0 ≤ x.a ∧ (0 ≤ x.b ∨ (q : Int) * (x.b * x.b) ≤ x.a * x.a)) ∨
  (x.a < 0 ∧ 0 ≤ x.b ∧ x.a * x.a ≤ (q : Int) * (x.b * x.b))

/-- Exact order `x ≤ y` in `Z[√q]` defined by `nonneg (y - x)`. -/
def le (x y : QuadExt q) : Prop := nonneg (y - x)

infix:50 " ≤e " => QuadExt.le

instance instDecidableNonneg (x : QuadExt q) : Decidable (nonneg x) := by
  unfold nonneg; infer_instance

instance instDecidableLe (x y : QuadExt q) : Decidable (x ≤e y) := by
  unfold le; infer_instance

/-- Totality of `nonneg`: for every `x`, either `nonneg x` or `nonneg (-x)`. -/
theorem nonneg_or_neg_nonneg (x : QuadExt q) : nonneg x ∨ nonneg (-x) := by
  by_cases ha : 0 ≤ x.a
  · by_cases hb : 0 ≤ x.b
    · left; exact Or.inl ⟨ha, Or.inl hb⟩
    · by_cases hq : (q : Int) * (x.b * x.b) ≤ x.a * x.a
      · left; exact Or.inl ⟨ha, Or.inr hq⟩
      · right
        by_cases ha0 : x.a = 0
        · left; refine ⟨by simp only [neg_a, ha0]; omega, Or.inl (by simp only [neg_b]; omega)⟩
        · right
          refine ⟨by simp only [neg_a]; omega, by simp only [neg_b]; omega, ?_⟩
          simp only [neg_a, neg_b, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
  · by_cases hb : 0 ≤ x.b
    · by_cases hq : x.a * x.a ≤ (q : Int) * (x.b * x.b)
      · left; exact Or.inr ⟨by omega, hb, hq⟩
      · right
        left
        refine ⟨by simp only [neg_a]; omega, Or.inr ?_⟩
        simp only [neg_a, neg_b, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
    · right
      left
      exact ⟨by simp only [neg_a]; omega, Or.inl (by simp only [neg_b]; omega)⟩

/-! ### Elementary Integer Square Lemmas -/

private theorem int_le_of_sq_le_sq {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x ≤ y * y) :
    x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : y < x := by omega
    have h1 : y * y ≤ y * x := Int.mul_le_mul_of_nonneg_left (by omega) hy
    have h2 : y * x < x * x := Int.mul_lt_mul_of_pos_right hlt (by omega)
    omega

private theorem int_neg_sq (z : Int) : (-z) * (-z) = z * z := by
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem int_mul_neg_sq (u v : Int) : (u * (-v)) * (u * (-v)) = (u * u) * (v * v) := by
  rw [Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]; ac_rfl

private theorem sub_sq_ge_q_sub_sq {K x y z w : Int}
    (hQ : 0 < K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h1 : K * (y * y) ≤ x * x) (h2 : z * z ≤ K * (w * w)) (hwy : w ≤ y) :
    z ≤ x ∧ K * ((y - w) * (y - w)) ≤ (x - z) * (x - z) := by
  have hw2 : w * w ≤ y * y :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hwy hw) (Int.mul_le_mul_of_nonneg_right hwy hy)
  have hzx2 : z * z ≤ x * x :=
    Int.le_trans h2 (Int.le_trans (Int.mul_le_mul_of_nonneg_left hw2 (by omega)) h1)
  have hzx : z ≤ x := int_le_of_sq_le_sq hz hx hzx2
  refine ⟨hzx, ?_⟩
  by_cases hy0 : y = 0
  · have hw0 : w = 0 := by omega
    subst hy0; subst hw0
    simp only [Int.sub_self, Int.mul_zero]
    exact Q.int_sq_nonneg (x - z)
  · have hypos : 0 < y := by omega
    have hy2pos : 0 < y * y := Int.mul_pos hypos hypos
    have hyz_xw_sq : (y * z) * (y * z) ≤ (x * w) * (x * w) := by
      calc (y * z) * (y * z)
          = (y * y) * (z * z) := by ac_rfl
        _ ≤ (y * y) * (K * (w * w)) := Int.mul_le_mul_of_nonneg_left h2 (by omega)
        _ = (K * (y * y)) * (w * w) := by ac_rfl
        _ ≤ (x * x) * (w * w) := Int.mul_le_mul_of_nonneg_right h1 (Q.int_sq_nonneg w)
        _ = (x * w) * (x * w) := by ac_rfl
    have hyz_xw : y * z ≤ x * w :=
      int_le_of_sq_le_sq (Int.mul_nonneg hy hz) (Int.mul_nonneg hx hw) hyz_xw_sq
    have hlin : x * (y - w) ≤ y * (x - z) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
    have hx_yw_nn : 0 ≤ x * (y - w) := Int.mul_nonneg hx (by omega)
    have hy_xz_nn : 0 ≤ y * (x - z) := Int.mul_nonneg hy (by omega)
    have hsq_lin : (x * (y - w)) * (x * (y - w)) ≤ (y * (x - z)) * (y * (x - z)) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hlin hx_yw_nn)
                   (Int.mul_le_mul_of_nonneg_right hlin hy_xz_nn)
    have hmul : (y * y) * (K * ((y - w) * (y - w))) ≤ (y * y) * ((x - z) * (x - z)) := by
      calc (y * y) * (K * ((y - w) * (y - w)))
          = (K * (y * y)) * ((y - w) * (y - w)) := by ac_rfl
        _ ≤ (x * x) * ((y - w) * (y - w)) := Int.mul_le_mul_of_nonneg_right h1 (Q.int_sq_nonneg _)
        _ = (x * (y - w)) * (x * (y - w)) := by ac_rfl
        _ ≤ (y * (x - z)) * (y * (x - z)) := hsq_lin
        _ = (y * y) * ((x - z) * (x - z)) := by ac_rfl
    exact Q.int_le_of_mul_le_mul_left hmul hy2pos

private theorem sub_sq_le_q_sub_sq {K x y z w : Int}
    (hQ : 0 < K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h1 : K * (y * y) ≤ x * x) (h2 : z * z ≤ K * (w * w)) (hxz : x ≤ z) :
    y ≤ w ∧ (z - x) * (z - x) ≤ K * ((w - y) * (w - y)) := by
  have hx2 : x * x ≤ z * z :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hxz hx) (Int.mul_le_mul_of_nonneg_right hxz hz)
  have hyw2 : y * y ≤ w * w :=
    Q.int_le_of_mul_le_mul_left (Int.le_trans h1 (Int.le_trans hx2 h2)) hQ
  have hyw : y ≤ w := int_le_of_sq_le_sq hy hw hyw2
  refine ⟨hyw, ?_⟩
  by_cases hw0 : w = 0
  · have hy0 : y = 0 := by omega
    have hz2 : z * z ≤ 0 := by rw [hw0] at h2; simpa using h2
    have hz0 : z = 0 := by
      by_cases h : z = 0
      · exact h
      · have := Q.int_sq_pos_of_ne_zero h; omega
    have hx0 : x = 0 := by omega
    subst hw0; subst hy0; subst hz0; subst hx0; simp
  · have hwpos : 0 < w := by omega
    have hw2pos : 0 < w * w := Int.mul_pos hwpos hwpos
    have hyz_xw_sq : (y * z) * (y * z) ≤ (x * w) * (x * w) := by
      calc (y * z) * (y * z)
          = (y * y) * (z * z) := by ac_rfl
        _ ≤ (y * y) * (K * (w * w)) := Int.mul_le_mul_of_nonneg_left h2 (Q.int_sq_nonneg y)
        _ = (K * (y * y)) * (w * w) := by ac_rfl
        _ ≤ (x * x) * (w * w) := Int.mul_le_mul_of_nonneg_right h1 (Q.int_sq_nonneg w)
        _ = (x * w) * (x * w) := by ac_rfl
    have hyz_xw : y * z ≤ x * w :=
      int_le_of_sq_le_sq (Int.mul_nonneg hy hz) (Int.mul_nonneg hx hw) hyz_xw_sq
    have hlin : w * (z - x) ≤ z * (w - y) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_comm w z, Int.mul_comm w x, Int.mul_comm z y]; omega
    have hw_zx_nn : 0 ≤ w * (z - x) := Int.mul_nonneg hw (by omega)
    have hz_wy_nn : 0 ≤ z * (w - y) := Int.mul_nonneg hz (by omega)
    have hsq_lin : (w * (z - x)) * (w * (z - x)) ≤ (z * (w - y)) * (z * (w - y)) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hlin hw_zx_nn)
                   (Int.mul_le_mul_of_nonneg_right hlin hz_wy_nn)
    have hmul : (w * w) * ((z - x) * (z - x)) ≤ (w * w) * (K * ((w - y) * (w - y))) := by
      calc (w * w) * ((z - x) * (z - x))
          = (w * (z - x)) * (w * (z - x)) := by ac_rfl
        _ ≤ (z * (w - y)) * (z * (w - y)) := hsq_lin
        _ = (z * z) * ((w - y) * (w - y)) := by ac_rfl
        _ ≤ (K * (w * w)) * ((w - y) * (w - y)) := Int.mul_le_mul_of_nonneg_right h2 (Q.int_sq_nonneg _)
        _ = (w * w) * (K * ((w - y) * (w - y))) := by ac_rfl
    exact Q.int_le_of_mul_le_mul_left hmul hw2pos

private theorem add_sq_ge_q_add_sq {K x y z w : Int}
    (hQ : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h1 : K * (y * y) ≤ x * x) (h2 : K * (w * w) ≤ z * z) :
    K * ((y + w) * (y + w)) ≤ (x + z) * (x + z) := by
  have hxyzw_sq : (K * (y * w)) * (K * (y * w)) ≤ (x * z) * (x * z) := by
    calc (K * (y * w)) * (K * (y * w))
        = (K * (y * y)) * (K * (w * w)) := by ac_rfl
      _ ≤ (x * x) * (K * (w * w)) := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hQ (Q.int_sq_nonneg w))
      _ ≤ (x * x) * (z * z) := Int.mul_le_mul_of_nonneg_left h2 (Q.int_sq_nonneg x)
      _ = (x * z) * (x * z) := by ac_rfl
  have hcross : K * (y * w) ≤ x * z :=
    int_le_of_sq_le_sq (Int.mul_nonneg hQ (Int.mul_nonneg hy hw)) (Int.mul_nonneg hx hz) hxyzw_sq
  have hl : K * ((y + w) * (y + w)) = K * (y * y) + K * (w * w) + 2 * (K * (y * w)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : K * (w * y) = K * (y * w) := by ac_rfl
    rw [t1]; omega
  have hr : (x + z) * (x + z) = x * x + z * z + 2 * (x * z) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : z * x = x * z := by ac_rfl
    rw [t1]; omega
  rw [hl, hr]; omega

private theorem add_sq_le_q_add_sq {K x y z w : Int}
    (hQ : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h1 : x * x ≤ K * (y * y)) (h2 : z * z ≤ K * (w * w)) :
    (x + z) * (x + z) ≤ K * ((y + w) * (y + w)) := by
  have hxyzw_sq : (x * z) * (x * z) ≤ (K * (y * w)) * (K * (y * w)) := by
    calc (x * z) * (x * z)
        = (x * x) * (z * z) := by ac_rfl
      _ ≤ (K * (y * y)) * (z * z) := Int.mul_le_mul_of_nonneg_right h1 (Q.int_sq_nonneg z)
      _ ≤ (K * (y * y)) * (K * (w * w)) := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hQ (Q.int_sq_nonneg y))
      _ = (K * (y * w)) * (K * (y * w)) := by ac_rfl
  have hcross : x * z ≤ K * (y * w) :=
    int_le_of_sq_le_sq (Int.mul_nonneg hx hz) (Int.mul_nonneg hQ (Int.mul_nonneg hy hw)) hxyzw_sq
  have hl : (x + z) * (x + z) = x * x + z * z + 2 * (x * z) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : z * x = x * z := by ac_rfl
    rw [t1]; omega
  have hr : K * ((y + w) * (y + w)) = K * (y * y) + K * (w * w) + 2 * (K * (y * w)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : K * (w * y) = K * (y * w) := by ac_rfl
    rw [t1]; omega
  rw [hl, hr]; omega

/-! ### Ordered-Ring Properties of `QuadExt q` -/

theorem nonneg_ofInt {z : Int} (hz : 0 ≤ z) : nonneg (ofInt (q := q) z) :=
  Or.inl ⟨hz, Or.inl (Int.le_refl 0)⟩

theorem nonneg_ofNat (n : Nat) : nonneg (ofNat (q := q) n) :=
  nonneg_ofInt (by omega)

theorem nonneg_zero : nonneg (0 : QuadExt q) := nonneg_ofNat 0

private theorem nonneg_add_pp_pn {x y : QuadExt q}
    (hxa : 0 ≤ x.a) (hxb : 0 ≤ x.b)
    (hya : 0 ≤ y.a) (hyb : y.b < 0) (hyq : (q : Int) * (y.b * y.b) ≤ y.a * y.a) :
    nonneg (x + y) := by
  left
  refine ⟨by simp only [add_a]; omega, ?_⟩
  by_cases hsum_b : 0 ≤ x.b + y.b
  · left; exact hsum_b
  · right
    simp only [add_a, add_b]
    have hb1 : (x.b + y.b) * (x.b + y.b) ≤ (-y.b) * (-y.b) := by
      have h1 : -(x.b + y.b) ≤ -y.b := by omega
      have h2 : 0 ≤ -(x.b + y.b) := by omega
      have h3 : (-(x.b + y.b)) * (-(x.b + y.b)) = (x.b + y.b) * (x.b + y.b) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [← h3]
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 h2) (Int.mul_le_mul_of_nonneg_right h1 (by omega))
    have hny : (-y.b) * (-y.b) = y.b * y.b := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have ha1 : y.a * y.a ≤ (x.a + y.a) * (x.a + y.a) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) hya)
                   (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
    rw [hny] at hb1
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hb1 (by omega)) (Int.le_trans hyq ha1)

private theorem nonneg_add_pp_np {x y : QuadExt q}
    (hxa : 0 ≤ x.a) (hxb : 0 ≤ x.b)
    (hya : y.a < 0) (hyb : 0 ≤ y.b) (hyq : y.a * y.a ≤ (q : Int) * (y.b * y.b)) :
    nonneg (x + y) := by
  by_cases hsum_a : 0 ≤ x.a + y.a
  · left; exact ⟨hsum_a, Or.inl (by simp only [add_b]; omega)⟩
  · right
    refine ⟨by simp only [add_a]; omega, by simp only [add_b]; omega, ?_⟩
    simp only [add_a, add_b]
    have ha1 : (x.a + y.a) * (x.a + y.a) ≤ y.a * y.a := by
      have h1 : -(x.a + y.a) ≤ -y.a := by omega
      have h2 : 0 ≤ -(x.a + y.a) := by omega
      have h3 : (-(x.a + y.a)) * (-(x.a + y.a)) = (x.a + y.a) * (x.a + y.a) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have h4 : (-y.a) * (-y.a) = y.a * y.a := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [← h3, ← h4]
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 h2) (Int.mul_le_mul_of_nonneg_right h1 (by omega))
    have hb1 : y.b * y.b ≤ (x.b + y.b) * (x.b + y.b) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) hyb)
                   (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
    exact Int.le_trans ha1 (Int.le_trans hyq (Int.mul_le_mul_of_nonneg_left hb1 (by omega)))

private theorem nonneg_add_pn_np (hq : 0 < q) {x y : QuadExt q}
    (hxa : 0 ≤ x.a) (hxb : x.b < 0) (hxq : (q : Int) * (x.b * x.b) ≤ x.a * x.a)
    (hya : y.a < 0) (hyb : 0 ≤ y.b) (hyq : y.a * y.a ≤ (q : Int) * (y.b * y.b)) :
    nonneg (x + y) := by
  have hQ : (0 : Int) < (q : Int) := by omega
  have hxsq : (q : Int) * ((-x.b) * (-x.b)) ≤ x.a * x.a := by
    rw [int_neg_sq]; exact hxq
  have hysq : (-y.a) * (-y.a) ≤ (q : Int) * (y.b * y.b) := by
    rw [int_neg_sq]; exact hyq
  by_cases hsum_a : 0 ≤ x.a + y.a
  · left
    refine ⟨hsum_a, ?_⟩
    by_cases hsum_b : 0 ≤ x.b + y.b
    · left; exact hsum_b
    · right
      simp only [add_a, add_b]
      have hwy : y.b ≤ -x.b := by omega
      have ⟨_, hres⟩ := sub_sq_ge_q_sub_sq hQ hxa (by omega) (by omega) hyb hxsq hysq hwy
      have e1 : (-x.b - y.b) * (-x.b - y.b) = (x.b + y.b) * (x.b + y.b) := by
        have : -x.b - y.b = -(x.b + y.b) := by omega
        rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have e2 : x.a - (-y.a) = x.a + y.a := by omega
      rw [e1, e2] at hres; exact hres
  · right
    have hxz : x.a ≤ -y.a := by omega
    have ⟨hyw, hres⟩ := sub_sq_le_q_sub_sq hQ hxa (by omega) (by omega) hyb hxsq hysq hxz
    refine ⟨by simp only [add_a]; omega, by simp only [add_b]; omega, ?_⟩
    simp only [add_a, add_b]
    have e1 : (-y.a - x.a) * (-y.a - x.a) = (x.a + y.a) * (x.a + y.a) := by
      have : -y.a - x.a = -(x.a + y.a) := by omega
      rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have e2 : y.b - (-x.b) = x.b + y.b := by omega
    rw [e1, e2] at hres; exact hres

/-- Closure of `nonneg` under addition (for all `q > 0`). -/
theorem add_nonneg (hq : 0 < q) {x y : QuadExt q} (hx : nonneg x) (hy : nonneg y) :
    nonneg (x + y) := by
  rcases hx with ⟨hxa, hxb | hxq⟩ | ⟨hxa, hxb, hxq⟩
  · rcases hy with ⟨hya, hyb | hyq⟩ | ⟨hya, hyb, hyq⟩
    · left; exact ⟨by simp only [add_a]; omega, Or.inl (by simp only [add_b]; omega)⟩
    · by_cases h : 0 ≤ y.b
      · left; exact ⟨by simp only [add_a]; omega, Or.inl (by simp only [add_b]; omega)⟩
      · exact nonneg_add_pp_pn hxa hxb hya (by omega) hyq
    · exact nonneg_add_pp_np hxa hxb hya hyb hyq
  · by_cases hxb : 0 ≤ x.b
    · rcases hy with ⟨hya, hyb | hyq⟩ | ⟨hya, hyb, hyq⟩
      · left; exact ⟨by simp only [add_a]; omega, Or.inl (by simp only [add_b]; omega)⟩
      · by_cases h : 0 ≤ y.b
        · left; exact ⟨by simp only [add_a]; omega, Or.inl (by simp only [add_b]; omega)⟩
        · exact nonneg_add_pp_pn hxa hxb hya (by omega) hyq
      · exact nonneg_add_pp_np hxa hxb hya hyb hyq
    · rcases hy with ⟨hya, hyb | hyq⟩ | ⟨hya, hyb, hyq⟩
      · rw [add_comm]; exact nonneg_add_pp_pn hya hyb hxa (by omega) hxq
      · by_cases h : 0 ≤ y.b
        · rw [add_comm]; exact nonneg_add_pp_pn hya h hxa (by omega) hxq
        · left
          refine ⟨by simp only [add_a]; omega, Or.inr ?_⟩
          simp only [add_a, add_b]
          have h1 : (q : Int) * ((-x.b) * (-x.b)) ≤ x.a * x.a := by
            rw [int_neg_sq]; exact hxq
          have h2 : (q : Int) * ((-y.b) * (-y.b)) ≤ y.a * y.a := by
            rw [int_neg_sq]; exact hyq
          have hres := add_sq_ge_q_add_sq (by omega) hxa (by omega) hya (by omega) h1 h2
          have e1 : (-x.b + -y.b) * (-x.b + -y.b) = (x.b + y.b) * (x.b + y.b) := by
            have : -x.b + -y.b = -(x.b + y.b) := by omega
            rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
          rwa [e1] at hres
      · exact nonneg_add_pn_np hq hxa (by omega) hxq hya hyb hyq
  · rcases hy with ⟨hya, hyb | hyq⟩ | ⟨hya, hyb, hyq⟩
    · rw [add_comm]; exact nonneg_add_pp_np hya hyb hxa hxb hxq
    · by_cases h : 0 ≤ y.b
      · rw [add_comm]; exact nonneg_add_pp_np hya h hxa hxb hxq
      · rw [add_comm]; exact nonneg_add_pn_np hq hya (by omega) hyq hxa hxb hxq
    · right
      refine ⟨by simp only [add_a]; omega, by simp only [add_b]; omega, ?_⟩
      simp only [add_a, add_b]
      have h1 : (-x.a) * (-x.a) ≤ (q : Int) * (x.b * x.b) := by
        rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have h2 : (-y.a) * (-y.a) ≤ (q : Int) * (y.b * y.b) := by
        rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have hres := add_sq_le_q_add_sq (by omega) (by omega) hxb (by omega) hyb h1 h2
      have e1 : (-x.a + -y.a) * (-x.a + -y.a) = (x.a + y.a) * (x.a + y.a) := by
        have : -x.a + -y.a = -(x.a + y.a) := by omega
        rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rwa [e1] at hres

/-- Closure of `nonneg` under multiplication (via Brahmagupta's norm identity). -/
theorem mul_nonneg (hq : 0 < q) {x y : QuadExt q} (hx : nonneg x) (hy : nonneg y) :
    nonneg (x * y) := by
  have hQ : (0 : Int) < (q : Int) := by omega
  have hnm : (x * y).a * (x * y).a - (q : Int) * ((x * y).b * (x * y).b) =
      (x.a * x.a - (q : Int) * (x.b * x.b)) * (y.a * y.a - (q : Int) * (y.b * y.b)) :=
    norm_mul x y
  have mul_pp_pn : ∀ u v : QuadExt q, 0 ≤ u.a → 0 ≤ u.b → 0 ≤ v.a → v.b < 0 →
      (q : Int) * (v.b * v.b) ≤ v.a * v.a → nonneg (u * v) := by
    intro u v hua hub hva hvb hvq
    have hnm_uv : (u * v).a * (u * v).a - (q : Int) * ((u * v).b * (u * v).b) =
        (u.a * u.a - (q : Int) * (u.b * u.b)) * (v.a * v.a - (q : Int) * (v.b * v.b)) :=
      norm_mul u v
    by_cases hfirst : 0 ≤ (u * v).a
    · left
      refine ⟨hfirst, ?_⟩
      by_cases hsec : 0 ≤ (u * v).b
      · left; exact hsec
      · right
        have hlt : u.b * v.a < u.a * (-v.b) := by
          simp only [mul_b] at hsec
          rw [Int.mul_neg]; omega
        have hsq : (u.b * v.a) * (u.b * v.a) ≤ (u.a * (-v.b)) * (u.a * (-v.b)) :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg hub hva))
                       (Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg hua (by omega)))
        have hvb_pos : 0 < (-v.b) * (-v.b) := Int.mul_pos (by omega) (by omega)
        have hnu : (q : Int) * (u.b * u.b) ≤ u.a * u.a := by
          have hstep : ((q : Int) * (u.b * u.b)) * ((-v.b) * (-v.b)) ≤
              (u.a * u.a) * ((-v.b) * (-v.b)) := by
            calc ((q : Int) * (u.b * u.b)) * ((-v.b) * (-v.b))
                = (u.b * u.b) * ((q : Int) * (v.b * v.b)) := by rw [int_neg_sq]; ac_rfl
              _ ≤ (u.b * u.b) * (v.a * v.a) := Int.mul_le_mul_of_nonneg_left hvq (Q.int_sq_nonneg u.b)
              _ = (u.b * v.a) * (u.b * v.a) := by ac_rfl
              _ ≤ (u.a * (-v.b)) * (u.a * (-v.b)) := hsq
              _ = (u.a * u.a) * ((-v.b) * (-v.b)) := by rw [int_mul_neg_sq, int_neg_sq]
          exact Q.int_le_of_mul_le_mul_right hstep hvb_pos
        have hprod : 0 ≤ (u.a * u.a - (q : Int) * (u.b * u.b)) *
                         (v.a * v.a - (q : Int) * (v.b * v.b)) :=
          Int.mul_nonneg (by omega) (by omega)
        omega
    · right
      have hfirst_lt : (u * v).a < 0 := by omega
      have hlt : u.a * v.a < (q : Int) * (u.b * (-v.b)) := by
        simp only [mul_a] at hfirst_lt
        rw [Int.mul_neg, Int.mul_neg]; omega
      have hsq : (u.a * v.a) * (u.a * v.a) ≤ ((q : Int) * (u.b * (-v.b))) * ((q : Int) * (u.b * (-v.b))) :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg hua hva))
                     (Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg (by omega) (Int.mul_nonneg hub (by omega))))
      have hva_pos : 0 < v.a * v.a := by
        have h1 : 0 < (q : Int) * (v.b * v.b) := Int.mul_pos hQ (Q.int_sq_pos_of_ne_zero (by omega))
        omega
      have hnu : u.a * u.a ≤ (q : Int) * (u.b * u.b) := by
        have hstep : (u.a * u.a) * (v.a * v.a) ≤ ((q : Int) * (u.b * u.b)) * (v.a * v.a) := by
          calc (u.a * u.a) * (v.a * v.a)
              = (u.a * v.a) * (u.a * v.a) := by ac_rfl
            _ ≤ ((q : Int) * (u.b * (-v.b))) * ((q : Int) * (u.b * (-v.b))) := hsq
            _ = ((q : Int) * (u.b * u.b)) * ((q : Int) * (v.b * v.b)) := by
                have e1 : ((q : Int) * (u.b * (-v.b))) * ((q : Int) * (u.b * (-v.b))) =
                    ((q : Int) * (q : Int)) * ((u.b * (-v.b)) * (u.b * (-v.b))) := by ac_rfl
                rw [e1, int_mul_neg_sq]; ac_rfl
            _ ≤ ((q : Int) * (u.b * u.b)) * (v.a * v.a) :=
                Int.mul_le_mul_of_nonneg_left hvq (Int.mul_nonneg (by omega) (Q.int_sq_nonneg u.b))
        exact Q.int_le_of_mul_le_mul_right hstep hva_pos
      have hsec_sq : (u.a * (-v.b)) * (u.a * (-v.b)) ≤ (u.b * v.a) * (u.b * v.a) := by
        calc (u.a * (-v.b)) * (u.a * (-v.b))
            = (u.a * u.a) * (v.b * v.b) := int_mul_neg_sq u.a v.b
          _ ≤ ((q : Int) * (u.b * u.b)) * (v.b * v.b) :=
              Int.mul_le_mul_of_nonneg_right hnu (Q.int_sq_nonneg v.b)
          _ = (u.b * u.b) * ((q : Int) * (v.b * v.b)) := by ac_rfl
          _ ≤ (u.b * u.b) * (v.a * v.a) := Int.mul_le_mul_of_nonneg_left hvq (Q.int_sq_nonneg u.b)
          _ = (u.b * v.a) * (u.b * v.a) := by ac_rfl
      have hsec : 0 ≤ (u * v).b := by
        have hle := int_le_of_sq_le_sq (Int.mul_nonneg hua (by omega)) (Int.mul_nonneg hub hva) hsec_sq
        simp only [mul_b]
        have : u.a * v.b = -(u.a * (-v.b)) := by rw [Int.mul_neg, Int.neg_neg]
        omega
      have hprod : (u.a * u.a - (q : Int) * (u.b * u.b)) *
                   (v.a * v.a - (q : Int) * (v.b * v.b)) ≤ 0 := by
        have h1 : 0 ≤ -(u.a * u.a - (q : Int) * (u.b * u.b)) := by omega
        have h2 : 0 ≤ v.a * v.a - (q : Int) * (v.b * v.b) := by omega
        have h3 := Int.mul_nonneg h1 h2
        rw [Int.neg_mul] at h3; omega
      exact ⟨hfirst_lt, hsec, by omega⟩
  have mul_pp_np : ∀ u v : QuadExt q, 0 ≤ u.a → 0 ≤ u.b → v.a < 0 → 0 ≤ v.b →
      v.a * v.a ≤ (q : Int) * (v.b * v.b) → nonneg (u * v) := by
    intro u v hua hub hva hvb hvq
    have hnm_uv : (u * v).a * (u * v).a - (q : Int) * ((u * v).b * (u * v).b) =
        (u.a * u.a - (q : Int) * (u.b * u.b)) * (v.a * v.a - (q : Int) * (v.b * v.b)) :=
      norm_mul u v
    by_cases hfirst : 0 ≤ (u * v).a
    · left
      refine ⟨hfirst, ?_⟩
      by_cases hsec : 0 ≤ (u * v).b
      · left; exact hsec
      · right
        have hlt : u.a * v.b < u.b * (-v.a) := by
          simp only [mul_b] at hsec
          have : u.b * v.a = -(u.b * (-v.a)) := by rw [Int.mul_neg, Int.neg_neg]
          omega
        have hsq : (u.a * v.b) * (u.a * v.b) ≤ (u.b * (-v.a)) * (u.b * (-v.a)) :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg hua hvb))
                       (Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg hub (by omega)))
        have hvb_pos : 0 < v.b * v.b := by
          have h1 : 0 < v.a * v.a := Q.int_sq_pos_of_ne_zero (by omega)
          have h2 : 0 < (q : Int) * (v.b * v.b) := by omega
          by_cases hb0 : v.b = 0
          · rw [hb0] at h2; simp at h2
          · exact Q.int_sq_pos_of_ne_zero hb0
        have hnu : u.a * u.a ≤ (q : Int) * (u.b * u.b) := by
          have hstep : (u.a * u.a) * (v.b * v.b) ≤ ((q : Int) * (u.b * u.b)) * (v.b * v.b) := by
            calc (u.a * u.a) * (v.b * v.b)
                = (u.a * v.b) * (u.a * v.b) := by ac_rfl
              _ ≤ (u.b * (-v.a)) * (u.b * (-v.a)) := hsq
              _ = (u.b * u.b) * (v.a * v.a) := int_mul_neg_sq u.b v.a
              _ ≤ (u.b * u.b) * ((q : Int) * (v.b * v.b)) := Int.mul_le_mul_of_nonneg_left hvq (Q.int_sq_nonneg u.b)
              _ = ((q : Int) * (u.b * u.b)) * (v.b * v.b) := by ac_rfl
          exact Q.int_le_of_mul_le_mul_right hstep hvb_pos
        have hprod : 0 ≤ (u.a * u.a - (q : Int) * (u.b * u.b)) *
                         (v.a * v.a - (q : Int) * (v.b * v.b)) := by
          have h1 : 0 ≤ -(u.a * u.a - (q : Int) * (u.b * u.b)) := by omega
          have h2 : 0 ≤ -(v.a * v.a - (q : Int) * (v.b * v.b)) := by omega
          have h3 := Int.mul_nonneg h1 h2
          rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
        omega
    · right
      have hfirst_lt : (u * v).a < 0 := by omega
      have hlt : (q : Int) * (u.b * v.b) < u.a * (-v.a) := by
        simp only [mul_a] at hfirst_lt
        have : u.a * v.a = -(u.a * (-v.a)) := by rw [Int.mul_neg, Int.neg_neg]
        omega
      have hsq : ((q : Int) * (u.b * v.b)) * ((q : Int) * (u.b * v.b)) ≤
                 (u.a * (-v.a)) * (u.a * (-v.a)) :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (by omega) (Int.mul_nonneg hub hvb)))
                     (Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg hua (by omega)))
      have hva_pos : 0 < v.a * v.a := Q.int_sq_pos_of_ne_zero (by omega)
      have hnu : (q : Int) * (u.b * u.b) ≤ u.a * u.a := by
        have hstep : ((q : Int) * (u.b * u.b)) * (v.a * v.a) ≤ (u.a * u.a) * (v.a * v.a) := by
          calc ((q : Int) * (u.b * u.b)) * (v.a * v.a)
              ≤ ((q : Int) * (u.b * u.b)) * ((q : Int) * (v.b * v.b)) :=
                Int.mul_le_mul_of_nonneg_left hvq (Int.mul_nonneg (by omega) (Q.int_sq_nonneg u.b))
            _ = ((q : Int) * (u.b * v.b)) * ((q : Int) * (u.b * v.b)) := by ac_rfl
            _ ≤ (u.a * (-v.a)) * (u.a * (-v.a)) := hsq
            _ = (u.a * u.a) * (v.a * v.a) := int_mul_neg_sq u.a v.a
        exact Q.int_le_of_mul_le_mul_right hstep hva_pos
      have hsec_sq : (u.b * (-v.a)) * (u.b * (-v.a)) ≤ (u.a * v.b) * (u.a * v.b) := by
        calc (u.b * (-v.a)) * (u.b * (-v.a))
            = (u.b * u.b) * (v.a * v.a) := int_mul_neg_sq u.b v.a
          _ ≤ (u.b * u.b) * ((q : Int) * (v.b * v.b)) := Int.mul_le_mul_of_nonneg_left hvq (Q.int_sq_nonneg u.b)
          _ = ((q : Int) * (u.b * u.b)) * (v.b * v.b) := by ac_rfl
          _ ≤ (u.a * u.a) * (v.b * v.b) := Int.mul_le_mul_of_nonneg_right hnu (Q.int_sq_nonneg v.b)
          _ = (u.a * v.b) * (u.a * v.b) := by ac_rfl
      have hsec : 0 ≤ (u * v).b := by
        have hle := int_le_of_sq_le_sq (Int.mul_nonneg hub (by omega)) (Int.mul_nonneg hua hvb) hsec_sq
        simp only [mul_b]
        have : u.b * v.a = -(u.b * (-v.a)) := by rw [Int.mul_neg, Int.neg_neg]
        omega
      have hprod : (u.a * u.a - (q : Int) * (u.b * u.b)) *
                   (v.a * v.a - (q : Int) * (v.b * v.b)) ≤ 0 := by
        have h1 : 0 ≤ u.a * u.a - (q : Int) * (u.b * u.b) := by omega
        have h2 : 0 ≤ -(v.a * v.a - (q : Int) * (v.b * v.b)) := by omega
        have h3 := Int.mul_nonneg h1 h2
        rw [Int.mul_neg] at h3; omega
      exact ⟨hfirst_lt, hsec, by omega⟩
  rcases hx with ⟨hxa, hxb | hxq⟩ | ⟨hxa, hxb, hxq⟩
  · rcases hy with ⟨hya, hyb | hyq⟩ | ⟨hya, hyb, hyq⟩
    · left
      exact ⟨Int.add_nonneg (Int.mul_nonneg hxa hya) (Int.mul_nonneg (by omega) (Int.mul_nonneg hxb hyb)),
             Or.inl (Int.add_nonneg (Int.mul_nonneg hxa hyb) (Int.mul_nonneg hxb hya))⟩
    · by_cases hyb : 0 ≤ y.b
      · left
        exact ⟨Int.add_nonneg (Int.mul_nonneg hxa hya) (Int.mul_nonneg (by omega) (Int.mul_nonneg hxb hyb)),
               Or.inl (Int.add_nonneg (Int.mul_nonneg hxa hyb) (Int.mul_nonneg hxb hya))⟩
      · exact mul_pp_pn x y hxa hxb hya (by omega) hyq
    · exact mul_pp_np x y hxa hxb hya hyb hyq
  · by_cases hxb : 0 ≤ x.b
    · rcases hy with ⟨hya, hyb | hyq⟩ | ⟨hya, hyb, hyq⟩
      · left
        exact ⟨Int.add_nonneg (Int.mul_nonneg hxa hya) (Int.mul_nonneg (by omega) (Int.mul_nonneg hxb hyb)),
               Or.inl (Int.add_nonneg (Int.mul_nonneg hxa hyb) (Int.mul_nonneg hxb hya))⟩
      · by_cases hyb : 0 ≤ y.b
        · left
          exact ⟨Int.add_nonneg (Int.mul_nonneg hxa hya) (Int.mul_nonneg (by omega) (Int.mul_nonneg hxb hyb)),
                 Or.inl (Int.add_nonneg (Int.mul_nonneg hxa hyb) (Int.mul_nonneg hxb hya))⟩
        · exact mul_pp_pn x y hxa hxb hya (by omega) hyq
      · exact mul_pp_np x y hxa hxb hya hyb hyq
    · rcases hy with ⟨hya, hyb | hyq⟩ | ⟨hya, hyb, hyq⟩
      · rw [mul_comm]; exact mul_pp_pn y x hya hyb hxa (by omega) hxq
      · by_cases hyb : 0 ≤ y.b
        · rw [mul_comm]; exact mul_pp_pn y x hya hyb hxa (by omega) hxq
        · have hfirst : 0 ≤ (x * y).a := by
            simp only [mul_a]
            have hbd : 0 ≤ x.b * y.b := by
              have : x.b * y.b = (-x.b) * (-y.b) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
              rw [this]; exact Int.mul_nonneg (by omega) (by omega)
            exact Int.add_nonneg (Int.mul_nonneg hxa hya) (Int.mul_nonneg (by omega) hbd)
          have hprod : 0 ≤ (x.a * x.a - (q : Int) * (x.b * x.b)) *
                           (y.a * y.a - (q : Int) * (y.b * y.b)) :=
            Int.mul_nonneg (by omega) (by omega)
          left; exact ⟨hfirst, Or.inr (by omega)⟩
      · have hsec : 0 ≤ (x * y).b := by
          simp only [mul_b]
          have hbc : 0 ≤ x.b * y.a := by
            have : x.b * y.a = (-x.b) * (-y.a) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
            rw [this]; exact Int.mul_nonneg (by omega) (by omega)
          exact Int.add_nonneg (Int.mul_nonneg hxa hyb) hbc
        have hprod : (x.a * x.a - (q : Int) * (x.b * x.b)) *
                     (y.a * y.a - (q : Int) * (y.b * y.b)) ≤ 0 := by
          have h1 : 0 ≤ x.a * x.a - (q : Int) * (x.b * x.b) := by omega
          have h2 : 0 ≤ -(y.a * y.a - (q : Int) * (y.b * y.b)) := by omega
          have h3 := Int.mul_nonneg h1 h2
          rw [Int.mul_neg] at h3; omega
        by_cases hfirst : 0 ≤ (x * y).a
        · left; exact ⟨hfirst, Or.inl hsec⟩
        · right; exact ⟨by omega, hsec, by omega⟩
  · rcases hy with ⟨hya, hyb | hyq⟩ | ⟨hya, hyb, hyq⟩
    · rw [mul_comm]; exact mul_pp_np y x hya hyb hxa hxb hxq
    · by_cases hyb : 0 ≤ y.b
      · rw [mul_comm]; exact mul_pp_np y x hya hyb hxa hxb hxq
      · rw [mul_comm]
        have hsec : 0 ≤ (y * x).b := by
          simp only [mul_b]
          have hbc : 0 ≤ y.b * x.a := by
            have : y.b * x.a = (-y.b) * (-x.a) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
            rw [this]; exact Int.mul_nonneg (by omega) (by omega)
          exact Int.add_nonneg (Int.mul_nonneg hya hxb) hbc
        have hnm_yx : (y * x).a * (y * x).a - (q : Int) * ((y * x).b * (y * x).b) =
            (y.a * y.a - (q : Int) * (y.b * y.b)) * (x.a * x.a - (q : Int) * (x.b * x.b)) :=
          norm_mul y x
        have hprod : (y.a * y.a - (q : Int) * (y.b * y.b)) *
                     (x.a * x.a - (q : Int) * (x.b * x.b)) ≤ 0 := by
          have h1 : 0 ≤ y.a * y.a - (q : Int) * (y.b * y.b) := by omega
          have h2 : 0 ≤ -(x.a * x.a - (q : Int) * (x.b * x.b)) := by omega
          have h3 := Int.mul_nonneg h1 h2
          rw [Int.mul_neg] at h3; omega
        by_cases hfirst : 0 ≤ (y * x).a
        · left; exact ⟨hfirst, Or.inl hsec⟩
        · right; exact ⟨by omega, hsec, by omega⟩
    · have hfirst : 0 ≤ (x * y).a := by
        simp only [mul_a]
        have hac : 0 ≤ x.a * y.a := by
          have : x.a * y.a = (-x.a) * (-y.a) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          rw [this]; exact Int.mul_nonneg (by omega) (by omega)
        exact Int.add_nonneg hac (Int.mul_nonneg (by omega) (Int.mul_nonneg hxb hyb))
      have hprod : 0 ≤ (x.a * x.a - (q : Int) * (x.b * x.b)) *
                       (y.a * y.a - (q : Int) * (y.b * y.b)) := by
        have h1 : 0 ≤ -(x.a * x.a - (q : Int) * (x.b * x.b)) := by omega
        have h2 : 0 ≤ -(y.a * y.a - (q : Int) * (y.b * y.b)) := by omega
        have h3 := Int.mul_nonneg h1 h2
        rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
      left; exact ⟨hfirst, Or.inr (by omega)⟩

/-- Every square in `QuadExt q` is non-negative. -/
theorem sq_nonneg (x : QuadExt q) : nonneg (x * x) := by
  have hfirst : 0 ≤ (x * x).a := by
    simp only [mul_a]
    exact Int.add_nonneg (Q.int_sq_nonneg x.a) (Int.mul_nonneg (by omega) (Q.int_sq_nonneg x.b))
  have hnm : (x * x).a * (x * x).a - (q : Int) * ((x * x).b * (x * x).b) =
      (x.a * x.a - (q : Int) * (x.b * x.b)) * (x.a * x.a - (q : Int) * (x.b * x.b)) :=
    norm_mul x x
  have hsq := Q.int_sq_nonneg (x.a * x.a - (q : Int) * (x.b * x.b))
  left; exact ⟨hfirst, Or.inr (by omega)⟩

theorem le_refl (x : QuadExt q) : x ≤e x := by
  unfold le; rw [sub_self]; exact nonneg_zero

theorem le_trans (hq : 0 < q) {x y z : QuadExt q} (h1 : x ≤e y) (h2 : y ≤e z) : x ≤e z := by
  unfold le at *
  have heq : z - x = (y - x) + (z - y) := by
    apply ext <;> simp only [sub_a, sub_b, add_a, add_b] <;> omega
  rw [heq]; exact add_nonneg hq h1 h2

theorem add_le_add (hq : 0 < q) {a b c d : QuadExt q} (h1 : a ≤e b) (h2 : c ≤e d) :
    a + c ≤e b + d := by
  unfold le at *
  have heq : (b + d) - (a + c) = (b - a) + (d - c) := by
    apply ext <;> simp only [sub_a, sub_b, add_a, add_b] <;> omega
  rw [heq]; exact add_nonneg hq h1 h2

theorem mul_le_mul_of_nonneg_left (hq : 0 < q) {a b c : QuadExt q} (h : a ≤e b) (hc : nonneg c) :
    c * a ≤e c * b := by
  unfold le at *; rw [← left_distrib_sub]; exact mul_nonneg hq hc h

theorem mul_le_mul_of_nonneg_right (hq : 0 < q) {a b c : QuadExt q} (h : a ≤e b) (hc : nonneg c) :
    a * c ≤e b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hq h hc

theorem ofInt_le_ofInt {m n : Int} (h : m ≤ n) : ofInt (q := q) m ≤e ofInt n := by
  unfold le; rw [← ofInt_sub]; exact nonneg_ofInt (by omega)

theorem sub_le_sub_left {a b c : QuadExt q} (h : a ≤e b) : c - b ≤e c - a := by
  unfold le at *
  have heq : (c - a) - (c - b) = b - a := by
    apply ext <;> simp only [sub_a, sub_b] <;> omega
  rw [heq]; exact h

/-- Positive integer cancellation for `QuadExt.nonneg`. -/
theorem nonneg_of_pos_int_mul {c : Int} (hc : 0 < c) {x : QuadExt q}
    (h : nonneg (ofInt c * x)) : nonneg x := by
  have hmul : ofInt (q := q) c * x = ⟨c * x.a, c * x.b⟩ := by
    apply ext <;> simp only [mul_a, mul_b, ofInt_a, ofInt_b, Int.zero_mul, Int.mul_zero, Int.add_zero]
  rw [hmul] at h
  have hc2 : 0 < c * c := Int.mul_pos hc hc
  rcases h with ⟨ha, hb | hq⟩ | ⟨ha, hb, hq⟩
  · have hxa : 0 ≤ x.a := Q.int_le_of_mul_le_mul_left (by simpa using ha) hc
    left; exact ⟨hxa, Or.inl (Q.int_le_of_mul_le_mul_left (by simpa using hb) hc)⟩
  · have hxa : 0 ≤ x.a := Q.int_le_of_mul_le_mul_left (by simpa using ha) hc
    left
    refine ⟨hxa, Or.inr ?_⟩
    have h1 : (c * c) * ((q : Int) * (x.b * x.b)) ≤ (c * c) * (x.a * x.a) := by
      have e1 : (c * c) * ((q : Int) * (x.b * x.b)) = (q : Int) * ((c * x.b) * (c * x.b)) := by ac_rfl
      have e2 : (c * c) * (x.a * x.a) = (c * x.a) * (c * x.a) := by ac_rfl
      rw [e1, e2]; exact hq
    exact Q.int_le_of_mul_le_mul_left h1 hc2
  · have hxa : x.a < 0 := by
      by_cases h1 : 0 ≤ x.a
      · have h2 := Int.mul_nonneg (by omega : 0 ≤ c) h1
        change c * x.a < 0 at ha; omega
      · omega
    have hxb : 0 ≤ x.b := Q.int_le_of_mul_le_mul_left (by simpa using hb) hc
    right
    refine ⟨hxa, hxb, ?_⟩
    have h1 : (c * c) * (x.a * x.a) ≤ (c * c) * ((q : Int) * (x.b * x.b)) := by
      have e1 : (c * c) * (x.a * x.a) = (c * x.a) * (c * x.a) := by ac_rfl
      have e2 : (c * c) * ((q : Int) * (x.b * x.b)) = (q : Int) * ((c * x.b) * (c * x.b)) := by ac_rfl
      rw [e1, e2]; exact hq
    exact Q.int_le_of_mul_le_mul_left h1 hc2

/-- Strictly positive cancellation: for any `s = ⟨a, b⟩` with `0 < a` and `0 ≤ b`,
`nonneg (s * x) → nonneg x` (holds for ALL `q > 0`, whether or not `q` is a perfect square!). -/
theorem nonneg_of_mul_strict_pos (hq : 0 < q) {s x : QuadExt q}
    (hsa : 0 < s.a) (hsb : 0 ≤ s.b) (h : nonneg (s * x)) : nonneg x := by
  by_cases hx : nonneg x
  · exact hx
  · exfalso
    have hny : nonneg (-x) := by
      cases nonneg_or_neg_nonneg x with
      | inl h1 => exact False.elim (hx h1)
      | inr h2 => exact h2
    have htail_nn : nonneg (⟨0, s.b⟩ * (-x)) :=
      mul_nonneg hq (Or.inl ⟨Int.le_refl 0, Or.inl hsb⟩) hny
    have hhead_eq : ofInt s.a * x = s * x + ⟨0, s.b⟩ * (-x) := by
      apply ext <;> simp only [mul_a, mul_b, ofInt_a, ofInt_b, add_a, add_b, neg_a, neg_b,
                               Int.zero_mul, Int.mul_zero, Int.add_zero, Int.mul_neg] <;> omega
    have hax : nonneg (ofInt s.a * x) := by
      rw [hhead_eq]; exact add_nonneg hq h htail_nn
    exact hx (nonneg_of_pos_int_mul hsa hax)

/-- Cancellation of `s` with `0 < s.a, 0 ≤ s.b` on `≤e`. -/
theorem le_of_mul_le_mul_strict_pos (hq : 0 < q) {s x y : QuadExt q}
    (hsa : 0 < s.a) (hsb : 0 ≤ s.b) (h : s * x ≤e s * y) : x ≤e y := by
  unfold le at *
  rw [← left_distrib_sub] at h
  exact nonneg_of_mul_strict_pos hq hsa hsb h

/-- Constructive Quadratic Form Transfer Lemma:
If `a0 + 2 * b0 * t + c0 * t^2 ≥ 0` for all rational `t`, then
`a0 ≥ 0`, `c0 ≥ 0`, `b0^2 ≤ a0 * c0`, and `(a0 + q * c0) + (2 * b0) * √q ≥ 0` in `QuadExt q`! -/
theorem nonneg_of_rat_quadratic {a0 b0 c0 : Int}
    (hquad : ∀ t : Q, (0 : Q) ≤q Q.ofInt a0 + (Q.ofInt 2) * Q.ofInt b0 * t + Q.ofInt c0 * (t * t)) :
    nonneg (q := q) ⟨a0 + (q : Int) * c0, 2 * b0⟩ := by
  have ha0 : 0 ≤ a0 := by
    have h0 := hquad 0
    have heq : Q.ofInt a0 + (Q.ofInt 2) * Q.ofInt b0 * 0 + Q.ofInt c0 * (0 * 0) ≈ Q.ofInt a0 := by
      have t1 := Q.mul_zero ((Q.ofInt 2) * Q.ofInt b0)
      have t2 := Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_zero 0)) (Q.mul_zero (Q.ofInt c0))
      exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_refl _) t1) (Q.add_zero _)) t2) (Q.add_zero _)
    exact Q.ofInt_le.1 (Q.le_congr (Q.eq_refl 0) heq h0)
  have hint : ∀ z : Int, 0 ≤ a0 + 2 * b0 * z + c0 * (z * z) := by
    intro z
    have hz := hquad (Q.ofInt z)
    have heq : Q.ofInt a0 + (Q.ofInt 2) * Q.ofInt b0 * Q.ofInt z + Q.ofInt c0 * (Q.ofInt z * Q.ofInt z)
        ≈ Q.ofInt (a0 + 2 * b0 * z + c0 * (z * z)) := by
      have m1 : (Q.ofInt 2) * Q.ofInt b0 * Q.ofInt z ≈ Q.ofInt (2 * b0 * z) :=
        Q.eq_trans (Q.mul_congr (Q.eq_symm (Q.ofInt_mul 2 b0)) (Q.eq_refl _)) (Q.eq_symm (Q.ofInt_mul (2 * b0) z))
      have m2 : Q.ofInt c0 * (Q.ofInt z * Q.ofInt z) ≈ Q.ofInt (c0 * (z * z)) :=
        Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.ofInt_mul z z))) (Q.eq_symm (Q.ofInt_mul c0 (z * z)))
      exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_refl _) m1) (Q.eq_symm (Q.ofInt_add _ _))) m2)
        (Q.eq_symm (Q.ofInt_add _ _))
    exact Q.ofInt_le.1 (Q.le_congr (Q.eq_refl 0) heq hz)
  have hc0 : 0 ≤ c0 := by
    by_cases hc : 0 ≤ c0
    · exact hc
    · exfalso
      have hneg : c0 ≤ -1 := by omega
      let M : Int := a0 + 2 * (b0.natAbs : Int) + 1
      have hM : 1 ≤ M := by omega
      have hval := hint M
      have hbound_b : 2 * b0 * M ≤ 2 * (b0.natAbs : Int) * M := by
        have hb : b0 ≤ (b0.natAbs : Int) := by omega
        exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hbound_c : c0 * (M * M) ≤ -(M * M) := by
        have h1 : c0 * (M * M) ≤ (-1) * (M * M) :=
          Int.mul_le_mul_of_nonneg_right hneg (Q.int_sq_nonneg M)
        rw [Int.neg_mul, Int.one_mul] at h1; exact h1
      have hM2 : M * M = a0 * M + 2 * (b0.natAbs : Int) * M + M := by
        have hdef : M * M = (a0 + 2 * (b0.natAbs : Int) + 1) * M := rfl
        rw [hdef, Int.add_mul, Int.add_mul, Int.one_mul]
      have haM : a0 ≤ a0 * M := by
        have := Int.mul_le_mul_of_nonneg_left hM ha0
        simpa using this
      omega
  have hdisc : b0 * b0 ≤ a0 * c0 := by
    by_cases hc_zero : c0 = 0
    · have hb_zero : b0 = 0 := by
        by_cases hb : b0 = 0
        · exact hb
        · exfalso
          by_cases hbpos : 0 < b0
          · have h1 := hint (-(a0 + 1))
            rw [hc_zero] at h1; simp only [Int.zero_mul, Int.add_zero] at h1
            have hmul : 2 * b0 * (-(a0 + 1)) = -(2 * b0 * (a0 + 1)) := Int.mul_neg _ _
            have h2 : 2 * (a0 + 1) ≤ 2 * b0 * (a0 + 1) :=
              Int.mul_le_mul_of_nonneg_right (by omega : 2 ≤ 2 * b0) (by omega : 0 ≤ a0 + 1)
            omega
          · have hbneg : b0 ≤ -1 := by omega
            have h1 := hint (a0 + 1)
            rw [hc_zero] at h1; simp only [Int.zero_mul, Int.add_zero] at h1
            have h2 : 2 * b0 * (a0 + 1) ≤ (-2) * (a0 + 1) :=
              Int.mul_le_mul_of_nonneg_right (by omega : 2 * b0 ≤ -2) (by omega : 0 ≤ a0 + 1)
            omega
      rw [hb_zero, hc_zero]; simp
    · have hcpos : 0 < c0 := by omega
      have hcden_pos : 0 < c0.natAbs := by omega
      have hc_eq : (c0.natAbs : Int) = c0 := by omega
      let t : Q := ⟨-b0, c0.natAbs, hcden_pos⟩
      have ht := hquad t
      have ht_num : t.num = -b0 := rfl
      have ht_den : t.denI = c0 := hc_eq
      unfold Q.le at ht
      simp only [Q.zero_num, Q.zero_denI, Q.add_num, Q.add_denI, Q.mul_num, Q.mul_denI,
                 Q.ofInt_num, Q.ofInt_denI, ht_num, ht_den,
                 Int.zero_mul, Int.mul_one, Int.one_mul] at ht
      have hsimp :
          (a0 * c0 + 2 * b0 * -b0) * (c0 * c0) + c0 * (-b0 * -b0) * c0 =
          (c0 * c0) * (a0 * c0 - b0 * b0) := by
        rw [int_neg_sq, Int.mul_neg, Int.add_mul, Int.mul_sub]
        have e1 : a0 * c0 * (c0 * c0) = c0 * c0 * (a0 * c0) := by ac_rfl
        have e2 : -(2 * b0 * b0) * (c0 * c0) = -(2 * (c0 * c0 * (b0 * b0))) := by
          rw [Int.neg_mul]; congr 1; ac_rfl
        have e3 : c0 * (b0 * b0) * c0 = c0 * c0 * (b0 * b0) := by ac_rfl
        rw [e1, e2, e3]; omega
      rw [hsimp] at ht
      have hc2pos : 0 < c0 * c0 := Int.mul_pos hcpos hcpos
      have hdiff : 0 ≤ a0 * c0 - b0 * b0 := Q.int_le_of_mul_le_mul_left (by simpa using ht) hc2pos
      omega
  left
  refine ⟨Int.add_nonneg ha0 (Int.mul_nonneg (by omega) hc0), Or.inr ?_⟩
  have hsq : (q : Int) * ((2 * b0) * (2 * b0)) ≤ (a0 + (q : Int) * c0) * (a0 + (q : Int) * c0) := by
    have h1 : (q : Int) * ((2 * b0) * (2 * b0)) = 4 * (q : Int) * (b0 * b0) := by ac_rfl
    have h2 : 4 * (q : Int) * (b0 * b0) ≤ 4 * (q : Int) * (a0 * c0) :=
      Int.mul_le_mul_of_nonneg_left hdisc (by omega)
    have h3 : (a0 + (q : Int) * c0) * (a0 + (q : Int) * c0) - 4 * (q : Int) * (a0 * c0) =
              (a0 - (q : Int) * c0) * (a0 - (q : Int) * c0) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : (q : Int) * c0 * a0 = (q : Int) * (a0 * c0) := by ac_rfl
      have e2 : a0 * ((q : Int) * c0) = (q : Int) * (a0 * c0) := by ac_rfl
      have e3 : 4 * (q : Int) * (a0 * c0) = 4 * ((q : Int) * (a0 * c0)) := by ac_rfl
      rw [e1, e2, e3]; omega
    have h4 := Q.int_sq_nonneg (a0 - (q : Int) * c0)
    omega
  exact hsq

end QuadExt

/-! ### Finite Sums over `QuadExt q` -/

/-- Exact finite sum over `Fin n` in `QuadExt q`. -/
def sumFinQuad {q : Nat} : (n : Nat) → (Fin n → QuadExt q) → QuadExt q
  | 0, _ => 0
  | n + 1, f => sumFinQuad n (fun i => f i.castSucc) + f (Fin.last n)

namespace SumFinQuad

variable {q : Nat}

theorem ext {n : Nat} {f g : Fin n → QuadExt q} (h : ∀ i, f i = g i) :
    sumFinQuad n f = sumFinQuad n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFinQuad, ih (fun i => h i.castSucc), h (Fin.last m)]

theorem zero (n : Nat) : sumFinQuad (q := q) n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFinQuad, ih, QuadExt.add_zero]

theorem add {n : Nat} (f g : Fin n → QuadExt q) :
    sumFinQuad n (fun i => f i + g i) = sumFinQuad n f + sumFinQuad n g := by
  induction n with
  | zero => simp only [sumFinQuad, QuadExt.add_zero]
  | succ m ih =>
    simp only [sumFinQuad, ih]
    apply QuadExt.ext <;> simp only [QuadExt.add_a, QuadExt.add_b] <;> omega

theorem neg {n : Nat} (f : Fin n → QuadExt q) :
    sumFinQuad n (fun i => -f i) = -sumFinQuad n f := by
  induction n with
  | zero => apply QuadExt.ext <;> simp only [sumFinQuad, QuadExt.neg_a, QuadExt.neg_b, QuadExt.zero_a, QuadExt.zero_b, Int.neg_zero]
  | succ m ih => simp only [sumFinQuad, ih, QuadExt.neg_add]

theorem sub {n : Nat} (f g : Fin n → QuadExt q) :
    sumFinQuad n (fun i => f i - g i) = sumFinQuad n f - sumFinQuad n g := by
  have h1 : (fun i => f i - g i) = (fun i => f i + (-g i)) := by
    funext i; exact QuadExt.sub_eq_add_neg _ _
  rw [h1, add, neg, ← QuadExt.sub_eq_add_neg]

theorem mul_left {n : Nat} (c : QuadExt q) (f : Fin n → QuadExt q) :
    sumFinQuad n (fun i => c * f i) = c * sumFinQuad n f := by
  induction n with
  | zero => simp only [sumFinQuad, QuadExt.mul_zero]
  | succ m ih => simp only [sumFinQuad, ih, QuadExt.left_distrib]

theorem mul_right {n : Nat} (f : Fin n → QuadExt q) (c : QuadExt q) :
    sumFinQuad n (fun i => f i * c) = sumFinQuad n f * c := by
  induction n with
  | zero => simp only [sumFinQuad, QuadExt.zero_mul]
  | succ m ih => simp only [sumFinQuad, ih, QuadExt.right_distrib]

theorem comm {n m : Nat} (f : Fin n → Fin m → QuadExt q) :
    sumFinQuad n (fun i => sumFinQuad m (fun j => f i j)) =
    sumFinQuad m (fun j => sumFinQuad n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumFinQuad]; symm; exact zero m
  | succ k ih => simp only [sumFinQuad, ih, ← add]

theorem ofInt_sum {n : Nat} (f : Fin n → Int) :
    QuadExt.ofInt (q := q) (sumFinInt n f) = sumFinQuad n (fun i => QuadExt.ofInt (f i)) := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFinInt, sumFinQuad, QuadExt.ofInt_add, ih]

theorem nonneg (hq : 0 < q) {n : Nat} {f : Fin n → QuadExt q}
    (h : ∀ i, QuadExt.nonneg (f i)) :
    QuadExt.nonneg (sumFinQuad n f) := by
  induction n with
  | zero => exact QuadExt.nonneg_zero
  | succ m ih =>
    simp only [sumFinQuad]
    exact QuadExt.add_nonneg hq (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem le (hq : 0 < q) {n : Nat} {f g : Fin n → QuadExt q}
    (h : ∀ i, f i ≤e g i) :
    sumFinQuad n f ≤e sumFinQuad n g := by
  induction n with
  | zero => exact QuadExt.le_refl 0
  | succ m ih =>
    simp only [sumFinQuad]
    exact QuadExt.add_le_add hq (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem fst_eq {n : Nat} (f : Fin n → QuadExt q) :
    (sumFinQuad n f).a = sumFinInt n (fun i => (f i).a) := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFinQuad, sumFinInt, QuadExt.add_a, ih]

theorem snd_eq {n : Nat} (f : Fin n → QuadExt q) :
    (sumFinQuad n f).b = sumFinInt n (fun i => (f i).b) := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFinQuad, sumFinInt, QuadExt.add_b, ih]

end SumFinQuad
end UniversalExpander
