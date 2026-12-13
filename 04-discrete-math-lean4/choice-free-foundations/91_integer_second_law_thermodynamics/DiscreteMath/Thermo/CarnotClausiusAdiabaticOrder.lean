-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Carnot, Clausius and a Finite-Grid Analogue of Lieb–Yngvason over Exact Rationals

Core Lean 4 (`Init` only). Temperatures, heats and entropies are exact rationals built
from `Nat` and `Int` (`PosQ`, `RatQ`).

1. `PosQ` and `RatQ` with cleared-denominator arithmetic, a constructive total order and
   an Archimedean property.
2. Two-reservoir cycles with first-law work `W = Q_H - Q_C`: reversible Carnot engine and
   refrigerator, constructive super-Carnot refutation by explicit integer cycle counts
   (yielding a Kelvin–Planck violator and a zero-work Clausius violator), and the
   equivalence of the Carnot efficiency ceiling, the refrigerator COP ceiling and the
   two-reservoir Clausius inequality.
3. Multi-reservoir Clausius inequality `∑_k Q_k / T_k ≤ 0` in cleared form, the
   auxiliary-reservoir reduction, equality for reversible cycles, and, for every
   Carnot-closed theory and its admissible cycles, the four-way equivalence
   Kelvin–Planck ↔ two-reservoir Clausius ↔ Carnot ceiling ↔ multi-reservoir Clausius
   inequality.
4. Thermal contact: `ΔS_tot = ΔQ * (1/T_C - 1/T_H)`, its sign characterisation and the
   exclusion of spontaneous cold-to-hot flow.
5. A finite-grid analogue of the Lieb–Yngvason (1999) framework: axioms A1–A6 and the
   comparison hypothesis stated over `PosQ`, the cancellation law (Lemma 2.1), and rational
   entropy coordinates relative to a reference pair `X0 ≪ X1` (uniqueness, additivity,
   scaling, order representation, lever uniqueness, affine change of reference).
6. Witnesses at `T_H = 400`, `T_C = 300`; a 2D rational grid model satisfying A1–A6 and
   the comparison hypothesis; the ideal-gas adiabat preorder `U_1^3 V_1^2 ≤ U_2^3 V_2^2`;
   and the boundary theorem `2^p ≠ 3^q`, which shows that entropy ratios such as
   `log_2 3` are irrational and therefore not represented by the rational coordinates used here.

Scope: the Lieb–Yngvason part is an analogue on a rational grid. It does not reconstruct
the real-valued entropy function of the original theory or its continuity assumptions.
-/

namespace DiscreteMath.Thermo.CarnotClausiusAdiabaticOrder

/-! ## Section 1: Constructive Positive Rationals (`PosQ`) and Rationals (`RatQ`) -/

/-- Strictly positive rational number `num / den` with `num > 0` and `den > 0`. -/
structure PosQ where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

/-- Exact rational number `num / den` with `den > 0` over `Int` and `Nat`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PosQ

def one : PosQ := ⟨1, 1, by omega, by omega⟩

def two : PosQ := ⟨2, 1, by omega, by omega⟩

def half : PosQ := ⟨1, 2, by omega, by omega⟩

def ofNatPos (n : Nat) (hn : 0 < n) : PosQ := ⟨n, 1, hn, by omega⟩

def invNat (n : Nat) (hn : 0 < n) : PosQ := ⟨1, n, by omega, hn⟩

def add (a b : PosQ) : PosQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den,
   Nat.add_pos_left (Nat.mul_pos a.num_pos b.den_pos) _,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : PosQ) : PosQ :=
  ⟨a.num * b.num, a.den * b.den,
   Nat.mul_pos a.num_pos b.num_pos,
   Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : PosQ) : PosQ := ⟨a.den, a.num, a.den_pos, a.num_pos⟩

def div (a b : PosQ) : PosQ := mul a (inv b)

def eqv (a b : PosQ) : Prop := a.num * b.den = b.num * a.den

def le (a b : PosQ) : Prop := a.num * b.den ≤ b.num * a.den

def lt (a b : PosQ) : Prop := a.num * b.den < b.num * a.den

def subPos (a b : PosQ) (h : lt b a) : PosQ :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den,
   Nat.sub_pos_of_lt h,
   Nat.mul_pos a.den_pos b.den_pos⟩

def toRatQ (a : PosQ) : RatQ := ⟨(a.num : Int), a.den, a.den_pos⟩

theorem eqv_refl (a : PosQ) : eqv a a := rfl

theorem eqv_symm {a b : PosQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : PosQ} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at *
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc
      a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right b.den_pos hmul

theorem half_mul_lt (a : PosQ) : lt (mul half a) a := by
  unfold lt mul half
  simp only [Nat.one_mul]
  have hp : 0 < a.num * a.den := Nat.mul_pos a.num_pos a.den_pos
  have h2 : a.num * (2 * a.den) = 2 * (a.num * a.den) := by ac_rfl
  omega

theorem add_comm_eqv (a b : PosQ) : eqv (add a b) (add b a) := by
  unfold eqv add; simp only
  have h1 : a.num * b.den + b.num * a.den = b.num * a.den + a.num * b.den := by ac_rfl
  have h2 : a.den * b.den = b.den * a.den := by ac_rfl
  rw [h1, h2]

theorem add_assoc_eqv (a b c : PosQ) : eqv (add (add a b) c) (add a (add b c)) := by
  unfold eqv add; simp only
  have hL : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
      a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    rw [Nat.add_mul, Nat.add_mul]
    have t1 : a.num * b.den * c.den = a.num * (b.den * c.den) := by ac_rfl
    have t2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have t3 : c.num * (a.den * b.den) = c.num * b.den * a.den := by ac_rfl
    rw [t1, t2, t3]; ac_rfl
  have hD : a.den * b.den * c.den = a.den * (b.den * c.den) := by ac_rfl
  rw [hL, hD]

theorem add_congr_eqv {a a' b b' : PosQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (add a b) (add a' b') := by
  unfold eqv add at *; simp only
  rw [Nat.add_mul, Nat.add_mul]
  congr 1
  · calc
      a.num * b.den * (a'.den * b'.den) = (a.num * a'.den) * (b.den * b'.den) := by ac_rfl
      _ = (a'.num * a.den) * (b.den * b'.den) := by rw [ha]
      _ = a'.num * b'.den * (a.den * b.den) := by ac_rfl
  · calc
      b.num * a.den * (a'.den * b'.den) = (b.num * b'.den) * (a.den * a'.den) := by ac_rfl
      _ = (b'.num * b.den) * (a.den * a'.den) := by rw [hb]
      _ = b'.num * a'.den * (a.den * b.den) := by ac_rfl

theorem mul_comm_eqv (a b : PosQ) : eqv (mul a b) (mul b a) := by
  unfold eqv mul; simp only; ac_rfl

theorem mul_assoc_eqv (a b c : PosQ) : eqv (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eqv mul; simp only; ac_rfl

theorem mul_add_eqv (t a b : PosQ) : eqv (mul t (add a b)) (add (mul t a) (mul t b)) := by
  unfold eqv mul add; simp only
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  congr 1 <;> ac_rfl

theorem mul_inv_eqv_one (a : PosQ) : eqv (mul a (inv a)) one := by
  unfold eqv mul inv one; simp only [Nat.mul_one, Nat.one_mul]; ac_rfl

theorem inv_mul_eqv_one (a : PosQ) : eqv (mul (inv a) a) one :=
  eqv_trans (mul_comm_eqv (inv a) a) (mul_inv_eqv_one a)

theorem ofNatPos_succ_eqv (k : Nat) :
    eqv (ofNatPos (k + 2) (by omega)) (add (ofNatPos (k + 1) (by omega)) one) := by
  unfold eqv ofNatPos add one; simp only [Nat.mul_one]

theorem invNat_mul_ofNatPos_eqv_one (n : Nat) (hn : 0 < n) :
    eqv (mul (invNat n hn) (ofNatPos n hn)) one := by
  unfold eqv mul invNat ofNatPos one; simp only [Nat.mul_one, Nat.one_mul]

theorem subPos_add_eqv {a b : PosQ} (h : lt b a) : eqv (add b (subPos a b h)) a := by
  unfold eqv add subPos lt at *; simp only
  have hle : b.num * a.den ≤ a.num * b.den := Nat.le_of_lt h
  have h1 : b.num * (a.den * b.den) + (a.num * b.den - b.num * a.den) * b.den =
      a.num * b.den * b.den := by
    calc
      b.num * (a.den * b.den) + (a.num * b.den - b.num * a.den) * b.den
          = (b.num * a.den) * b.den + (a.num * b.den - b.num * a.den) * b.den := by rw [Nat.mul_assoc]
      _ = (b.num * a.den + (a.num * b.den - b.num * a.den)) * b.den := by rw [Nat.add_mul]
      _ = (a.num * b.den) * b.den := by rw [Nat.add_sub_of_le hle]
  rw [h1]; ac_rfl

theorem toRatQ_num_pos (a : PosQ) : 0 < a.toRatQ.num := by
  dsimp only [toRatQ]; have := a.num_pos; omega

theorem toRatQ_den_pos_int (a : PosQ) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem eqv_iff_toRatQ_eqv (a b : PosQ) : eqv a b ↔
    a.toRatQ.num * (b.toRatQ.den : Int) = b.toRatQ.num * (a.toRatQ.den : Int) := by
  unfold eqv toRatQ
  constructor
  · intro h
    have := congrArg (fun n : Nat => (n : Int)) h
    simpa [Int.natCast_mul] using this
  · intro h
    have : ((a.num * b.den : Nat) : Int) = ((b.num * a.den : Nat) : Int) := by
      simpa [Int.natCast_mul] using h
    exact Int.ofNat.inj this

theorem lt_iff_toRatQ_lt (a b : PosQ) : lt a b ↔
    a.toRatQ.num * (b.toRatQ.den : Int) < b.toRatQ.num * (a.toRatQ.den : Int) := by
  unfold lt toRatQ
  constructor
  · intro h
    have := Int.ofNat_lt.mpr h
    simpa [Int.natCast_mul] using this
  · intro h
    have : ((a.num * b.den : Nat) : Int) < ((b.num * a.den : Nat) : Int) := by
      simpa [Int.natCast_mul] using h
    exact Int.ofNat_lt.mp this

theorem trichotomy (a b : PosQ) : lt a b ∨ eqv a b ∨ lt b a := by
  unfold lt eqv
  by_cases h1 : a.num * b.den < b.num * a.den
  · exact Or.inl h1
  · by_cases h2 : a.num * b.den = b.num * a.den
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by omega))

end PosQ

namespace RatQ

def zero : RatQ := ⟨0, 1, by omega⟩

def one : RatQ := ⟨1, 1, by omega⟩

def ofInt (z : Int) : RatQ := ⟨z, 1, by omega⟩

def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, by omega⟩

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mulPos (a : RatQ) (t : PosQ) : RatQ :=
  ⟨a.num * (t.num : Int), a.den * t.den, Nat.mul_pos a.den_pos t.den_pos⟩

def divPos (a : RatQ) (t : PosQ) : RatQ :=
  ⟨a.num * (t.den : Int), a.den * t.num, Nat.mul_pos a.den_pos t.num_pos⟩

def eqv (a b : RatQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

theorem den_pos_int (a : RatQ) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem eqv_refl (a : RatQ) : eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : RatQ} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := Int.ne_of_gt (den_pos_int b)
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_trans {a b c : RatQ} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have ha : (0 : Int) < (a.den : Int) := den_pos_int a
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have hc : (0 : Int) < (c.den : Int) := den_pos_int c
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have hcomb : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := h1'
      _ = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := h2'
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.le_of_mul_le_mul_right hcomb hb

theorem le_antisymm_eqv {a b : RatQ} (h1 : le a b) (h2 : le b a) : eqv a b :=
  Int.le_antisymm h1 h2

theorem le_of_eqv {a b : RatQ} (h : eqv a b) : le a b := Int.le_of_eq h

theorem le_of_lt {a b : RatQ} (h : lt a b) : le a b := Int.le_of_lt h

theorem lt_irrefl (a : RatQ) : ¬ lt a a := Int.lt_irrefl _

theorem not_lt_of_le {a b : RatQ} (h : le a b) : ¬ lt b a := Int.not_lt.mpr h

theorem not_le_of_lt {a b : RatQ} (h : lt a b) : ¬ le b a := Int.not_le.mpr h

theorem le_total (a b : RatQ) : le a b ∨ le b a := Int.le_total _ _

theorem lt_or_ge (a b : RatQ) : lt a b ∨ le b a := by
  unfold lt le; omega

theorem eqv_iff_num_zero (a : RatQ) : eqv a zero ↔ a.num = 0 := by
  unfold eqv zero; simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]

theorem lt_zero_iff (a : RatQ) : lt a zero ↔ a.num < 0 := by
  unfold lt zero; simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]

theorem zero_lt_iff (a : RatQ) : lt zero a ↔ 0 < a.num := by
  unfold lt zero; simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]

theorem le_zero_iff (a : RatQ) : le a zero ↔ a.num ≤ 0 := by
  unfold le zero; simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]

theorem zero_le_iff (a : RatQ) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero; simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]

theorem eqv_sub_zero_iff (a b : RatQ) : eqv (sub a b) zero ↔ eqv a b := by
  unfold eqv sub add neg zero
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
  constructor <;> intro h <;> omega

theorem le_iff_sub_nonneg (a b : RatQ) : le a b ↔ le zero (sub b a) := by
  unfold le sub add neg zero
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
  constructor <;> intro h <;> omega

theorem lt_iff_sub_pos (a b : RatQ) : lt a b ↔ lt zero (sub b a) := by
  unfold lt sub add neg zero
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
  constructor <;> intro h <;> omega

theorem add_comm_eqv (a b : RatQ) : eqv (add a b) (add b a) := by
  unfold eqv add; simp only [Int.natCast_mul]
  have h1 : a.num * (b.den : Int) + b.num * (a.den : Int) =
      b.num * (a.den : Int) + a.num * (b.den : Int) := by ac_rfl
  have h2 : (a.den : Int) * (b.den : Int) = (b.den : Int) * (a.den : Int) := by ac_rfl
  rw [h1, h2]

theorem add_zero_eqv (a : RatQ) : eqv (add a zero) a := by
  unfold eqv add zero
  simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.add_zero]

theorem zero_add_eqv (a : RatQ) : eqv (add zero a) a :=
  eqv_trans (add_comm_eqv zero a) (add_zero_eqv a)

theorem add_neg_eqv (a : RatQ) : eqv (add a (neg a)) zero := by
  unfold eqv add neg zero
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
  omega

theorem neg_congr_eqv {a b : RatQ} (h : eqv a b) : eqv (neg a) (neg b) := by
  unfold eqv neg at *; simp only [Int.neg_mul]; rw [h]

theorem add_congr_eqv {a a' b b' : RatQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (add a b) (add a' b') := by
  unfold eqv add at *; simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  congr 1
  · calc
      a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
          = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by ac_rfl
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  · calc
      b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
          = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by ac_rfl
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl

theorem sub_congr_eqv {a a' b b' : RatQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (sub a b) (sub a' b') :=
  add_congr_eqv ha (neg_congr_eqv hb)

theorem add_le_add {a a' b b' : RatQ} (ha : le a a') (hb : le b b') :
    le (add a b) (add a' b') := by
  unfold le add at *; simp only [Int.natCast_mul]
  have h1 : (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) ≤
      (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right ha
      (Int.mul_nonneg (Int.le_of_lt (den_pos_int b)) (Int.le_of_lt (den_pos_int b')))
  have h2 : (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) ≤
      (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hb
      (Int.mul_nonneg (Int.le_of_lt (den_pos_int a)) (Int.le_of_lt (den_pos_int a')))
  have hlhs :
      (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
      (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
      (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  have hrhs :
      (a'.num * (b'.den : Int) + b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
      (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
      (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  rw [hlhs, hrhs]
  exact Int.add_le_add h1 h2

theorem add_assoc_eqv (a b c : RatQ) : eqv (add (add a b) c) (add a (add b c)) := by
  unfold eqv add; simp only [Int.natCast_mul]
  have hL :
      ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
          c.num * ((a.den : Int) * (b.den : Int))) =
      a.num * ((b.den : Int) * (c.den : Int)) +
      (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) := by
    rw [Int.add_mul, Int.add_mul]
    have t1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) := by ac_rfl
    have t2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have t3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
    rw [t1, t2, t3]; ac_rfl
  have hD : (a.den : Int) * (b.den : Int) * (c.den : Int) =
      (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by ac_rfl
  rw [hL, hD]

theorem mul_comm_eqv (a b : RatQ) : eqv (mul a b) (mul b a) := by
  unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl

theorem mul_congr_eqv {a a' b b' : RatQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (mul a b) (mul a' b') := by
  unfold eqv mul at *; simp only [Int.natCast_mul]
  calc
    a.num * b.num * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by ac_rfl
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by ac_rfl

theorem mulPos_le_mulPos_iff {a b : RatQ} (t : PosQ) :
    le (mulPos a t) (mulPos b t) ↔ le a b := by
  unfold le mulPos; simp only [Int.natCast_mul]
  have htp : (0 : Int) < (t.num : Int) * (t.den : Int) :=
    Int.mul_pos (PosQ.toRatQ_num_pos t) (PosQ.toRatQ_den_pos_int t)
  have hL : a.num * (t.num : Int) * ((b.den : Int) * (t.den : Int)) =
      (a.num * (b.den : Int)) * ((t.num : Int) * (t.den : Int)) := by ac_rfl
  have hR : b.num * (t.num : Int) * ((a.den : Int) * (t.den : Int)) =
      (b.num * (a.den : Int)) * ((t.num : Int) * (t.den : Int)) := by ac_rfl
  rw [hL, hR]
  constructor
  · intro h; exact Int.le_of_mul_le_mul_right h htp
  · intro h; exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt htp)

theorem mulPos_lt_mulPos_iff {a b : RatQ} (t : PosQ) :
    lt (mulPos a t) (mulPos b t) ↔ lt a b := by
  unfold lt mulPos; simp only [Int.natCast_mul]
  have htp : (0 : Int) < (t.num : Int) * (t.den : Int) :=
    Int.mul_pos (PosQ.toRatQ_num_pos t) (PosQ.toRatQ_den_pos_int t)
  have hL : a.num * (t.num : Int) * ((b.den : Int) * (t.den : Int)) =
      (a.num * (b.den : Int)) * ((t.num : Int) * (t.den : Int)) := by ac_rfl
  have hR : b.num * (t.num : Int) * ((a.den : Int) * (t.den : Int)) =
      (b.num * (a.den : Int)) * ((t.num : Int) * (t.den : Int)) := by ac_rfl
  rw [hL, hR]
  constructor
  · intro h; exact Int.lt_of_mul_lt_mul_right h (Int.le_of_lt htp)
  · intro h; exact Int.mul_lt_mul_of_pos_right h htp

theorem divPos_mulPos_eqv (a : RatQ) (t : PosQ) : eqv (mulPos (divPos a t) t) a := by
  unfold eqv mulPos divPos; simp only [Int.natCast_mul]; ac_rfl

theorem mulPos_divPos_eqv (a : RatQ) (t : PosQ) : eqv (divPos (mulPos a t) t) a := by
  unfold eqv mulPos divPos; simp only [Int.natCast_mul]; ac_rfl

theorem add_mulPos_eqv (a b : RatQ) (t : PosQ) :
    eqv (mulPos (add a b) t) (add (mulPos a t) (mulPos b t)) := by
  unfold eqv mulPos add; simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem neg_mulPos_eqv (a : RatQ) (t : PosQ) :
    eqv (mulPos (neg a) t) (neg (mulPos a t)) := by
  unfold eqv mulPos neg; simp only [Int.neg_mul]

theorem neg_divPos_eqv (a : RatQ) (t : PosQ) :
    eqv (divPos (neg a) t) (neg (divPos a t)) := by
  unfold eqv divPos neg; simp only [Int.neg_mul]

theorem le_of_eqv_left {a a' b : RatQ} (h : eqv a a') (hle : le a' b) : le a b :=
  le_trans (le_of_eqv h) hle

theorem le_of_eqv_right {a b b' : RatQ} (h : eqv b b') (hle : le a b') : le a b :=
  le_trans hle (le_of_eqv (eqv_symm h))

theorem lt_of_eqv_left {a a' b : RatQ} (h : eqv a a') (hlt : lt a' b) : lt a b := by
  have ha' : (0 : Int) < (a'.den : Int) := den_pos_int a'
  have ha : (0 : Int) < (a.den : Int) := den_pos_int a
  unfold eqv lt at *
  have h1 : a'.num * (b.den : Int) * (a.den : Int) < b.num * (a'.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hlt ha
  have hL : a.num * (b.den : Int) * (a'.den : Int) = a'.num * (b.den : Int) * (a.den : Int) := by
    calc
      a.num * (b.den : Int) * (a'.den : Int) = (a.num * (a'.den : Int)) * (b.den : Int) := by ac_rfl
      _ = (a'.num * (a.den : Int)) * (b.den : Int) := by rw [h]
      _ = a'.num * (b.den : Int) * (a.den : Int) := by ac_rfl
  have hR : b.num * (a.den : Int) * (a'.den : Int) = b.num * (a'.den : Int) * (a.den : Int) := by ac_rfl
  have h2 : a.num * (b.den : Int) * (a'.den : Int) < b.num * (a.den : Int) * (a'.den : Int) := by
    rw [hL, hR]; exact h1
  exact Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt ha')

theorem lt_of_eqv_right {a b b' : RatQ} (h : eqv b b') (hlt : lt a b') : lt a b := by
  have hb' : (0 : Int) < (b'.den : Int) := den_pos_int b'
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  unfold eqv lt at *
  have h1 : a.num * (b'.den : Int) * (b.den : Int) < b'.num * (a.den : Int) * (b.den : Int) :=
    Int.mul_lt_mul_of_pos_right hlt hb
  have hL : a.num * (b.den : Int) * (b'.den : Int) = a.num * (b'.den : Int) * (b.den : Int) := by ac_rfl
  have hR : b.num * (a.den : Int) * (b'.den : Int) = b'.num * (a.den : Int) * (b.den : Int) := by
    calc
      b.num * (a.den : Int) * (b'.den : Int) = (b.num * (b'.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (b'.num * (b.den : Int)) * (a.den : Int) := by rw [h]
      _ = b'.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have h2 : a.num * (b.den : Int) * (b'.den : Int) < b.num * (a.den : Int) * (b'.den : Int) := by
    rw [hL, hR]; exact h1
  exact Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt hb')

theorem toRatQ_add_eqv (a b : PosQ) : eqv (PosQ.add a b).toRatQ (add a.toRatQ b.toRatQ) := by
  unfold eqv PosQ.add PosQ.toRatQ add; simp only [Int.natCast_add, Int.natCast_mul]

theorem toRatQ_mul_eqv (a b : PosQ) : eqv (PosQ.mul a b).toRatQ (mul a.toRatQ b.toRatQ) := by
  unfold eqv PosQ.mul PosQ.toRatQ mul; simp only [Int.natCast_mul]

/-- Constructive Archimedean property over `RatQ`: if `a <= b + c / n` for all `n >= 1`,
then `a <= b`. -/
theorem le_of_forall_invNat_bound {a b c : RatQ}
    (h : ∀ (n : Nat) (hn : 0 < n), le a (add b (divPos c (PosQ.ofNatPos n hn)))) :
    le a b := by
  cases lt_or_ge b a with
  | inr hle => exact hle
  | inl hlt =>
    unfold lt at hlt
    let d : Int := a.num * (b.den : Int) - b.num * (a.den : Int)
    have hd : 1 ≤ d := by omega
    let N : Nat := (c.num.natAbs + 1) * a.den * b.den + 1
    have hN : 0 < N := by omega
    have hspec := h N hN
    unfold le add divPos PosQ.ofNatPos at hspec
    simp only [Int.ofNat_one, Int.mul_one, Int.natCast_mul] at hspec
    have hrearr : d * ((c.den : Int) * (N : Int)) ≤ c.num * (b.den : Int) * (a.den : Int) := by
      have hL : a.num * ((b.den : Int) * ((c.den : Int) * (N : Int))) -
          b.num * ((c.den : Int) * (N : Int)) * (a.den : Int) =
          d * ((c.den : Int) * (N : Int)) := by
        show a.num * ((b.den : Int) * ((c.den : Int) * (N : Int))) -
            b.num * ((c.den : Int) * (N : Int)) * (a.den : Int) =
            (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((c.den : Int) * (N : Int))
        rw [Int.sub_mul]
        congr 1 <;> ac_rfl
      have hR : (b.num * ((c.den : Int) * (N : Int)) + c.num * (b.den : Int)) * (a.den : Int) =
          b.num * ((c.den : Int) * (N : Int)) * (a.den : Int) +
          c.num * (b.den : Int) * (a.den : Int) := Int.add_mul _ _ _
      rw [hR] at hspec
      omega
    have hc_le : c.num ≤ (c.num.natAbs : Int) := Int.le_natAbs
    have hab_nonneg : (0 : Int) ≤ (b.den : Int) * (a.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt (den_pos_int b)) (Int.le_of_lt (den_pos_int a))
    have hc_prod : c.num * (b.den : Int) * (a.den : Int) ≤
        (c.num.natAbs : Int) * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right hc_le hab_nonneg
    have hcden : (1 : Int) ≤ (c.den : Int) := Int.ofNat_le.mpr c.den_pos
    have hN_pos : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
    have h1 : (N : Int) ≤ (c.den : Int) * (N : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hcden hN_pos
      simpa [Int.one_mul] using this
    have h2 : (c.den : Int) * (N : Int) ≤ d * ((c.den : Int) * (N : Int)) := by
      have hcn_nonneg : (0 : Int) ≤ (c.den : Int) * (N : Int) :=
        Int.mul_nonneg (Int.le_of_lt (den_pos_int c)) hN_pos
      have := Int.mul_le_mul_of_nonneg_right hd hcn_nonneg
      simpa [Int.one_mul] using this
    have hN_gt : (c.num.natAbs : Int) * (b.den : Int) * (a.den : Int) < (N : Int) := by
      have hnat : c.num.natAbs * b.den * a.den < N := by
        have hstep : c.num.natAbs * a.den * b.den < (c.num.natAbs + 1) * a.den * b.den + 1 := by
          have : c.num.natAbs * a.den * b.den ≤ (c.num.natAbs + 1) * a.den * b.den := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
          omega
        have hcomm : c.num.natAbs * b.den * a.den = c.num.natAbs * a.den * b.den := by ac_rfl
        rw [hcomm]; exact hstep
      have := Int.ofNat_lt.mpr hnat
      simpa [Int.natCast_mul] using this
    exact False.elim (by omega)

end RatQ

/-! ## Section 2: Exact Rational Carnot Theorem, Kelvin-Planck & Clausius Equivalence -/

/-- A cyclic thermodynamic device exchanging heat with a hot reservoir at `T_H`
and a cold reservoir at `T_C` (`qH` absorbed from hot, `qC` rejected to cold).
By the First Law over a cycle (`Delta U = 0`), net work output is `work = qH - qC`. -/
structure TwoResCycle where
  qH : RatQ
  qC : RatQ

namespace TwoResCycle

def work (c : TwoResCycle) : RatQ := RatQ.sub c.qH c.qC

def compose (c1 c2 : TwoResCycle) : TwoResCycle :=
  ⟨RatQ.add c1.qH c2.qH, RatQ.add c1.qC c2.qC⟩

def reverse (c : TwoResCycle) : TwoResCycle :=
  ⟨RatQ.neg c.qH, RatQ.neg c.qC⟩

def scalePos (s : PosQ) (c : TwoResCycle) : TwoResCycle :=
  ⟨RatQ.mulPos c.qH s, RatQ.mulPos c.qC s⟩

def scaleRat (alpha : RatQ) (c : TwoResCycle) : TwoResCycle :=
  ⟨RatQ.mul alpha c.qH, RatQ.mul alpha c.qC⟩

def unitCarnotEngine (tH tC : PosQ) : TwoResCycle :=
  ⟨tH.toRatQ, tC.toRatQ⟩

def unitCarnotRefrig (tH tC : PosQ) : TwoResCycle :=
  reverse (unitCarnotEngine tH tC)

theorem compose_work_eqv (c1 c2 : TwoResCycle) :
    RatQ.eqv (compose c1 c2).work (RatQ.add c1.work c2.work) := by
  unfold compose work RatQ.eqv RatQ.sub RatQ.add RatQ.neg
  dsimp only
  simp only [Int.natCast_mul, Int.neg_mul]
  have h1 :
      (c1.qH.num * (c2.qH.den : Int) + c2.qH.num * (c1.qH.den : Int)) *
          ((c1.qC.den : Int) * (c2.qC.den : Int)) +
        -((c1.qC.num * (c2.qC.den : Int) + c2.qC.num * (c1.qC.den : Int)) *
          ((c1.qH.den : Int) * (c2.qH.den : Int))) =
      (c1.qH.num * (c1.qC.den : Int) + -(c1.qC.num * (c1.qH.den : Int))) *
          ((c2.qH.den : Int) * (c2.qC.den : Int)) +
        (c2.qH.num * (c2.qC.den : Int) + -(c2.qC.num * (c2.qH.den : Int))) *
          ((c1.qH.den : Int) * (c1.qC.den : Int)) := by
    rw [Int.add_mul, Int.add_mul, Int.neg_add, Int.add_mul, Int.add_mul]
    simp only [Int.neg_mul]
    have t1 : c1.qH.num * (c2.qH.den : Int) * ((c1.qC.den : Int) * (c2.qC.den : Int)) =
        c1.qH.num * (c1.qC.den : Int) * ((c2.qH.den : Int) * (c2.qC.den : Int)) := by ac_rfl
    have t2 : c2.qH.num * (c1.qH.den : Int) * ((c1.qC.den : Int) * (c2.qC.den : Int)) =
        c2.qH.num * (c2.qC.den : Int) * ((c1.qH.den : Int) * (c1.qC.den : Int)) := by ac_rfl
    have t3 : c1.qC.num * (c2.qC.den : Int) * ((c1.qH.den : Int) * (c2.qH.den : Int)) =
        c1.qC.num * (c1.qH.den : Int) * ((c2.qH.den : Int) * (c2.qC.den : Int)) := by ac_rfl
    have t4 : c2.qC.num * (c1.qC.den : Int) * ((c1.qH.den : Int) * (c2.qH.den : Int)) =
        c2.qC.num * (c2.qH.den : Int) * ((c1.qH.den : Int) * (c1.qC.den : Int)) := by ac_rfl
    rw [t1, t2, t3, t4]; omega
  have h2 :
      (c1.qH.den : Int) * (c2.qH.den : Int) * ((c1.qC.den : Int) * (c2.qC.den : Int)) =
      (c1.qH.den : Int) * (c1.qC.den : Int) * ((c2.qH.den : Int) * (c2.qC.den : Int)) := by ac_rfl
  rw [h1, h2]

def SatisfiesCarnotCeiling (tH tC : PosQ) (c : TwoResCycle) : Prop :=
  RatQ.le (RatQ.mulPos c.qH tC) (RatQ.mulPos c.qC tH)

def ViolatesCarnotCeiling (tH tC : PosQ) (c : TwoResCycle) : Prop :=
  RatQ.lt (RatQ.mulPos c.qC tH) (RatQ.mulPos c.qH tC)

def IsStrictHotKPViolator (c : TwoResCycle) : Prop :=
  RatQ.eqv c.qC RatQ.zero ∧ RatQ.lt RatQ.zero c.work

def IsStrictColdKPViolator (c : TwoResCycle) : Prop :=
  RatQ.eqv c.qH RatQ.zero ∧ RatQ.lt RatQ.zero c.work

def IsStrictClausiusViolator (c : TwoResCycle) : Prop :=
  RatQ.eqv c.work RatQ.zero ∧ RatQ.lt c.qH RatQ.zero

/-- Equivalence between cleared Carnot ceiling `Q_H * T_C <= Q_C * T_H` and
Carnot efficiency ceiling `W * T_H <= Q_H * (T_H - T_C)`. -/
theorem carnot_ceiling_iff_work_efficiency (tH tC : PosQ) (c : TwoResCycle) :
    SatisfiesCarnotCeiling tH tC c ↔
      RatQ.le (RatQ.mulPos c.work tH) (RatQ.mul c.qH (RatQ.sub tH.toRatQ tC.toRatQ)) := by
  unfold SatisfiesCarnotCeiling work PosQ.toRatQ RatQ.le RatQ.mulPos RatQ.mul RatQ.sub RatQ.add RatQ.neg
  dsimp only
  simp only [Int.natCast_mul, Int.neg_mul]
  have hpos : (0 : Int) < (c.qH.den : Int) * (tH.den : Int) :=
    Int.mul_pos (RatQ.den_pos_int c.qH) (PosQ.toRatQ_den_pos_int tH)
  have hL :
      (c.qH.num * (c.qC.den : Int) + -(c.qC.num * (c.qH.den : Int))) * (tH.num : Int) *
        ((c.qH.den : Int) * ((tH.den : Int) * (tC.den : Int))) =
      c.qH.num * (tH.num : Int) * (c.qC.den : Int) * (c.qH.den : Int) * ((tH.den : Int) * (tC.den : Int)) -
      (c.qC.num * (tH.num : Int) * ((c.qH.den : Int) * (tC.den : Int))) * ((c.qH.den : Int) * (tH.den : Int)) := by
    rw [Int.add_mul, Int.add_mul]
    simp only [Int.neg_mul]
    rw [← Int.sub_eq_add_neg]
    congr 1 <;> ac_rfl
  have hR :
      c.qH.num * ((tH.num : Int) * (tC.den : Int) + -((tC.num : Int) * (tH.den : Int))) *
        ((c.qH.den : Int) * (c.qC.den : Int) * (tH.den : Int)) =
      c.qH.num * (tH.num : Int) * (c.qC.den : Int) * (c.qH.den : Int) * ((tH.den : Int) * (tC.den : Int)) -
      (c.qH.num * (tC.num : Int) * ((c.qC.den : Int) * (tH.den : Int))) * ((c.qH.den : Int) * (tH.den : Int)) := by
    rw [Int.mul_add, Int.add_mul]
    simp only [Int.mul_neg, Int.neg_mul]
    rw [← Int.sub_eq_add_neg]
    congr 1 <;> ac_rfl
  rw [hL, hR]
  have hdiff :
      c.qH.num * (tH.num : Int) * (c.qC.den : Int) * (c.qH.den : Int) * ((tH.den : Int) * (tC.den : Int)) -
        (c.qC.num * (tH.num : Int) * ((c.qH.den : Int) * (tC.den : Int))) * ((c.qH.den : Int) * (tH.den : Int)) ≤
      c.qH.num * (tH.num : Int) * (c.qC.den : Int) * (c.qH.den : Int) * ((tH.den : Int) * (tC.den : Int)) -
        (c.qH.num * (tC.num : Int) * ((c.qC.den : Int) * (tH.den : Int))) * ((c.qH.den : Int) * (tH.den : Int))
      ↔
      (c.qH.num * (tC.num : Int) * ((c.qC.den : Int) * (tH.den : Int))) * ((c.qH.den : Int) * (tH.den : Int)) ≤
      (c.qC.num * (tH.num : Int) * ((c.qH.den : Int) * (tC.den : Int))) * ((c.qH.den : Int) * (tH.den : Int)) := by
    constructor <;> intro h <;> omega
  rw [hdiff]
  constructor
  · intro h; exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos)
  · intro h; exact Int.le_of_mul_le_mul_right h hpos

/-- Equivalence between cleared Carnot ceiling and two-reservoir Clausius inequality. -/
theorem carnot_ceiling_iff_two_res_clausius (tH tC : PosQ) (c : TwoResCycle) :
    SatisfiesCarnotCeiling tH tC c ↔
      RatQ.le (RatQ.add (RatQ.divPos c.qH tH) (RatQ.divPos (RatQ.neg c.qC) tC)) RatQ.zero := by
  unfold SatisfiesCarnotCeiling RatQ.le RatQ.mulPos RatQ.add RatQ.divPos RatQ.neg RatQ.zero
  dsimp only
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.natCast_mul, Int.neg_mul]
  have hL :
      c.qH.num * (tH.den : Int) * ((c.qC.den : Int) * (tC.num : Int)) +
        -(c.qC.num * (tC.den : Int) * ((c.qH.den : Int) * (tH.num : Int))) =
      c.qH.num * (tC.num : Int) * ((c.qC.den : Int) * (tH.den : Int)) -
        c.qC.num * (tH.num : Int) * ((c.qH.den : Int) * (tC.den : Int)) := by
    rw [← Int.sub_eq_add_neg]; congr 1 <;> ac_rfl
  rw [hL]
  constructor <;> intro h <;> omega

/-- Equivalence between cleared Carnot ceiling and refrigerator COP ceiling:
`Q_ext * (T_H - T_C) <= W_in * T_C` where `Q_ext = -Q_C`, `W_in = -W`. -/
theorem carnot_ceiling_iff_refrigerator_cop (tH tC : PosQ) (c : TwoResCycle) :
    SatisfiesCarnotCeiling tH tC c ↔
      RatQ.le (RatQ.mul (RatQ.neg c.qC) (RatQ.sub tH.toRatQ tC.toRatQ))
        (RatQ.mulPos (RatQ.neg c.work) tC) := by
  unfold SatisfiesCarnotCeiling work PosQ.toRatQ RatQ.le RatQ.mulPos RatQ.mul RatQ.sub RatQ.add RatQ.neg
  dsimp only
  simp only [Int.natCast_mul, Int.neg_mul]
  have hpos : (0 : Int) < (c.qC.den : Int) * (tC.den : Int) :=
    Int.mul_pos (RatQ.den_pos_int c.qC) (PosQ.toRatQ_den_pos_int tC)
  have hL :
      -(c.qC.num * ((tH.num : Int) * (tC.den : Int) + -((tC.num : Int) * (tH.den : Int))) *
        ((c.qH.den : Int) * (c.qC.den : Int) * (tC.den : Int))) =
      (c.qC.num * (tC.num : Int) * (c.qH.den : Int) * (tH.den : Int) * ((c.qC.den : Int) * (tC.den : Int))) -
      (c.qC.num * (tH.num : Int) * ((c.qH.den : Int) * (tC.den : Int))) * ((c.qC.den : Int) * (tC.den : Int)) := by
    rw [Int.mul_add, Int.add_mul, Int.neg_add]
    simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
    rw [Int.add_comm, ← Int.sub_eq_add_neg]
    congr 1 <;> ac_rfl
  have hR :
      -((c.qH.num * (c.qC.den : Int) + -(c.qC.num * (c.qH.den : Int))) * (tC.num : Int) *
        ((c.qC.den : Int) * ((tH.den : Int) * (tC.den : Int)))) =
      (c.qC.num * (tC.num : Int) * (c.qH.den : Int) * (tH.den : Int) * ((c.qC.den : Int) * (tC.den : Int))) -
      (c.qH.num * (tC.num : Int) * ((c.qC.den : Int) * (tH.den : Int))) * ((c.qC.den : Int) * (tC.den : Int)) := by
    rw [Int.add_mul, Int.add_mul, Int.neg_add]
    simp only [Int.neg_mul, Int.neg_neg]
    rw [Int.add_comm, ← Int.sub_eq_add_neg]
    congr 1 <;> ac_rfl
  rw [hL, hR]
  have hstep :
      (c.qC.num * (tC.num : Int) * (c.qH.den : Int) * (tH.den : Int) * ((c.qC.den : Int) * (tC.den : Int))) -
        (c.qC.num * (tH.num : Int) * ((c.qH.den : Int) * (tC.den : Int))) * ((c.qC.den : Int) * (tC.den : Int)) ≤
      (c.qC.num * (tC.num : Int) * (c.qH.den : Int) * (tH.den : Int) * ((c.qC.den : Int) * (tC.den : Int))) -
        (c.qH.num * (tC.num : Int) * ((c.qC.den : Int) * (tH.den : Int))) * ((c.qC.den : Int) * (tC.den : Int))
      ↔
      (c.qH.num * (tC.num : Int) * ((c.qC.den : Int) * (tH.den : Int))) * ((c.qC.den : Int) * (tC.den : Int)) ≤
      (c.qC.num * (tH.num : Int) * ((c.qH.den : Int) * (tC.den : Int))) * ((c.qC.den : Int) * (tC.den : Int)) := by
    constructor <;> intro h <;> omega
  rw [hstep]
  constructor
  · intro h; exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos)
  · intro h; exact Int.le_of_mul_le_mul_right h hpos

theorem unit_carnot_saturates_ceiling (tH tC : PosQ) :
    RatQ.eqv (RatQ.mulPos (unitCarnotEngine tH tC).qH tC)
      (RatQ.mulPos (unitCarnotEngine tH tC).qC tH) := by
  unfold unitCarnotEngine PosQ.toRatQ RatQ.eqv RatQ.mulPos
  simp only [Int.natCast_mul]; ac_rfl

theorem unit_carnot_satisfies_ceiling (tH tC : PosQ) :
    SatisfiesCarnotCeiling tH tC (unitCarnotEngine tH tC) :=
  RatQ.le_of_eqv (unit_carnot_saturates_ceiling tH tC)

/-- **Pure Integer-Cycle Super-Carnot Refutation (Kelvin-Planck PMM2)**. -/
theorem integer_super_carnot_to_kp_violator
    (tH tC qH qC : Int)
    (hsuper : (qH - qC) * tH > qH * (tH - tC)) :
    let qH_net := tC * qH + qC * (-tH)
    let qC_net := tC * qC + qC * (-tC)
    let w_net := qH_net - qC_net
    qC_net = 0 ∧ 0 < qH_net ∧ w_net = qH_net ∧ 0 < w_net := by
  dsimp only
  have h1 : tC * qC + qC * (-tC) = 0 := by rw [Int.mul_neg, Int.mul_comm tC qC]; omega
  have h2 : qH * tC - qC * tH > 0 := by
    rw [Int.sub_mul, Int.mul_sub] at hsuper; omega
  have h3 : tC * qH + qC * (-tH) = qH * tC - qC * tH := by rw [Int.mul_comm tC qH, Int.mul_neg]; omega
  refine ⟨h1, by omega, by omega, by omega⟩

/-- **Pure Integer-Cycle Super-Carnot Refutation (Clausius Violator)**. -/
theorem integer_super_carnot_to_clausius_violator
    (tH tC qH qC : Int)
    (hsuper : (qH - qC) * tH > qH * (tH - tC)) :
    let w := qH - qC
    let qH_net := (tH - tC) * qH + w * (-tH)
    let qC_net := (tH - tC) * qC + w * (-tC)
    let w_net := qH_net - qC_net
    w_net = 0 ∧ qH_net = qC_net ∧ qH_net < 0 := by
  dsimp only
  have hqH_net : (tH - tC) * qH + (qH - qC) * (-tH) = qC * tH - qH * tC := by
    rw [Int.sub_mul, Int.mul_neg, Int.sub_mul, Int.mul_comm tH qH, Int.mul_comm tC qH]; omega
  have hqC_net : (tH - tC) * qC + (qH - qC) * (-tC) = qC * tH - qH * tC := by
    rw [Int.sub_mul, Int.mul_neg, Int.sub_mul, Int.mul_comm tH qC, Int.mul_comm tC qC]; omega
  have hneg : qC * tH - qH * tC < 0 := by
    rw [Int.sub_mul, Int.mul_sub] at hsuper; omega
  rw [hqH_net, hqC_net]
  refine ⟨by omega, rfl, hneg⟩

/-- **General Exact-Rational Super-Carnot Coupling -> Strict Hot-Only Kelvin-Planck Violator**. -/
theorem rational_super_carnot_to_kp_violator (tH tC : PosQ) (c : TwoResCycle)
    (hviol : ViolatesCarnotCeiling tH tC c) :
    let alpha := RatQ.neg (RatQ.divPos c.qC tC)
    let coupled := compose c (scaleRat alpha (unitCarnotEngine tH tC))
    IsStrictHotKPViolator coupled := by
  dsimp only
  unfold IsStrictHotKPViolator
  have hqC0 : RatQ.eqv (compose c (scaleRat (RatQ.neg (RatQ.divPos c.qC tC))
      (unitCarnotEngine tH tC))).qC RatQ.zero := by
    unfold compose scaleRat unitCarnotEngine PosQ.toRatQ RatQ.eqv RatQ.add RatQ.mul RatQ.neg RatQ.divPos RatQ.zero
    simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.natCast_mul, Int.neg_mul]
    have hterm : c.qC.num * ((c.qC.den : Int) * (tC.num : Int) * (tC.den : Int)) =
        c.qC.num * (tC.den : Int) * (tC.num : Int) * (c.qC.den : Int) := by ac_rfl
    rw [hterm]; omega
  have hqH_pos : RatQ.lt RatQ.zero (compose c (scaleRat (RatQ.neg (RatQ.divPos c.qC tC))
      (unitCarnotEngine tH tC))).qH := by
    unfold ViolatesCarnotCeiling RatQ.lt RatQ.mulPos at hviol
    dsimp only at hviol
    simp only [Int.natCast_mul] at hviol
    unfold compose scaleRat unitCarnotEngine PosQ.toRatQ RatQ.lt RatQ.add RatQ.mul RatQ.neg RatQ.divPos RatQ.zero
    dsimp only
    simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.natCast_mul, Int.neg_mul]
    have hfact :
        c.qH.num * ((c.qC.den : Int) * (tC.num : Int) * (tH.den : Int)) +
          -(c.qC.num * (tC.den : Int) * (tH.num : Int) * (c.qH.den : Int)) =
        c.qH.num * (tC.num : Int) * ((c.qC.den : Int) * (tH.den : Int)) -
          c.qC.num * (tH.num : Int) * ((c.qH.den : Int) * (tC.den : Int)) := by
      rw [← Int.sub_eq_add_neg]; congr 1 <;> ac_rfl
    rw [hfact]; omega
  constructor
  · exact hqC0
  · let M := compose c (scaleRat (RatQ.neg (RatQ.divPos c.qC tC)) (unitCarnotEngine tH tC))
    have hwork_eq : RatQ.eqv M.work M.qH := by
      unfold work
      have hsub : RatQ.eqv (RatQ.sub M.qH M.qC) (RatQ.add M.qH (RatQ.neg RatQ.zero)) :=
        RatQ.add_congr_eqv (RatQ.eqv_refl M.qH) (RatQ.neg_congr_eqv hqC0)
      have hneg0 : RatQ.neg RatQ.zero = RatQ.zero := rfl
      rw [hneg0] at hsub
      exact RatQ.eqv_trans hsub (RatQ.add_zero_eqv M.qH)
    exact RatQ.lt_of_eqv_right hwork_eq hqH_pos

/-- **General Exact-Rational Super-Carnot Coupling -> Strict Clausius Violator**. -/
theorem rational_super_carnot_to_clausius_violator (tH tC : PosQ)
    (ht : PosQ.lt tC tH) (c : TwoResCycle)
    (hviol : ViolatesCarnotCeiling tH tC c) :
    let dT := PosQ.subPos tH tC ht
    let alpha := RatQ.neg (RatQ.divPos c.work dT)
    let coupled := compose c (scaleRat alpha (unitCarnotEngine tH tC))
    IsStrictClausiusViolator coupled := by
  dsimp only
  let dT := PosQ.subPos tH tC ht
  let alpha := RatQ.neg (RatQ.divPos c.work dT)
  let coupled := compose c (scaleRat alpha (unitCarnotEngine tH tC))
  unfold IsStrictClausiusViolator
  have hdT_eq : RatQ.eqv dT.toRatQ (RatQ.sub tH.toRatQ tC.toRatQ) := by
    unfold dT PosQ.subPos PosQ.toRatQ RatQ.eqv RatQ.sub RatQ.add RatQ.neg
    simp only [Int.natCast_mul, Int.neg_mul]
    rw [Int.ofNat_sub (Nat.le_of_lt ht), Int.natCast_mul, Int.natCast_mul, Int.sub_eq_add_neg]
  have hwork0 : RatQ.eqv coupled.work RatQ.zero := by
    have h1 := compose_work_eqv c (scaleRat alpha (unitCarnotEngine tH tC))
    have hcarnot_w : RatQ.eqv (scaleRat alpha (unitCarnotEngine tH tC)).work (RatQ.neg c.work) := by
      have h2 : RatQ.eqv (scaleRat alpha (unitCarnotEngine tH tC)).work
          (RatQ.mul alpha (RatQ.sub tH.toRatQ tC.toRatQ)) := by
        unfold scaleRat unitCarnotEngine work RatQ.eqv RatQ.sub RatQ.add RatQ.neg RatQ.mul
        dsimp only
        simp only [Int.natCast_mul, Int.neg_mul]
        rw [Int.mul_add, Int.add_mul, Int.add_mul]
        simp only [Int.mul_neg, Int.neg_mul]
        congr 1
        · ac_rfl
        · congr 1; ac_rfl
      have h3 := RatQ.mul_congr_eqv (RatQ.eqv_refl alpha) (RatQ.eqv_symm hdT_eq)
      have h4 : RatQ.eqv (RatQ.mul alpha dT.toRatQ) (RatQ.neg c.work) := by
        change RatQ.eqv (RatQ.mulPos alpha dT) (RatQ.neg c.work)
        exact RatQ.eqv_trans (RatQ.neg_mulPos_eqv (RatQ.divPos c.work dT) dT)
          (RatQ.neg_congr_eqv (RatQ.divPos_mulPos_eqv c.work dT))
      exact RatQ.eqv_trans (RatQ.eqv_trans h2 h3) h4
    exact RatQ.eqv_trans h1
      (RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.eqv_refl c.work) hcarnot_w)
        (RatQ.add_neg_eqv c.work))
  have hqH_neg : RatQ.lt coupled.qH RatQ.zero := by
    rw [← RatQ.mulPos_lt_mulPos_iff dT]
    have hzero_mul : RatQ.eqv (RatQ.mulPos RatQ.zero dT) RatQ.zero := by
      unfold RatQ.eqv RatQ.mulPos RatQ.zero; simp only [Int.zero_mul]
    apply RatQ.lt_of_eqv_right hzero_mul
    have hdist : RatQ.eqv (RatQ.mulPos coupled.qH dT)
        (RatQ.add (RatQ.mulPos c.qH dT) (RatQ.mulPos (RatQ.mul alpha tH.toRatQ) dT)) :=
      RatQ.add_mulPos_eqv c.qH (RatQ.mul alpha tH.toRatQ) dT
    have hterm1 : RatQ.eqv (RatQ.mulPos c.qH dT)
        (RatQ.mul c.qH (RatQ.sub tH.toRatQ tC.toRatQ)) :=
      RatQ.mul_congr_eqv (RatQ.eqv_refl c.qH) hdT_eq
    have hterm2 : RatQ.eqv (RatQ.mulPos (RatQ.mul alpha tH.toRatQ) dT)
        (RatQ.neg (RatQ.mulPos c.work tH)) := by
      unfold alpha PosQ.toRatQ RatQ.eqv RatQ.mulPos RatQ.mul RatQ.neg RatQ.divPos
      simp only [Int.natCast_mul, Int.neg_mul]
      congr 1; ac_rfl
    have hsum_eqv : RatQ.eqv (RatQ.mulPos coupled.qH dT)
        (RatQ.sub (RatQ.mul c.qH (RatQ.sub tH.toRatQ tC.toRatQ)) (RatQ.mulPos c.work tH)) :=
      RatQ.eqv_trans hdist (RatQ.add_congr_eqv hterm1 hterm2)
    apply RatQ.lt_of_eqv_left hsum_eqv
    have hnot_le : ¬ RatQ.le (RatQ.mulPos c.work tH) (RatQ.mul c.qH (RatQ.sub tH.toRatQ tC.toRatQ)) := by
      intro hle
      exact RatQ.not_le_of_lt hviol ((carnot_ceiling_iff_work_efficiency tH tC c).mpr hle)
    have hlt_eff : RatQ.lt (RatQ.mul c.qH (RatQ.sub tH.toRatQ tC.toRatQ)) (RatQ.mulPos c.work tH) := by
      cases RatQ.lt_or_ge (RatQ.mul c.qH (RatQ.sub tH.toRatQ tC.toRatQ)) (RatQ.mulPos c.work tH) with
      | inl h => exact h
      | inr h => exact False.elim (hnot_le h)
    unfold RatQ.lt RatQ.sub RatQ.add RatQ.neg RatQ.zero at *
    simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.neg_mul] at *
    omega
  exact ⟨hwork0, hqH_neg⟩

theorem hot_kp_violator_violates_carnot (tH tC : PosQ) (c : TwoResCycle)
    (hkp : IsStrictHotKPViolator c) : ViolatesCarnotCeiling tH tC c := by
  unfold IsStrictHotKPViolator at hkp
  unfold ViolatesCarnotCeiling
  have hqC0 : c.qC.num = 0 := (RatQ.eqv_iff_num_zero c.qC).mp hkp.1
  have hwork_pos : 0 < c.work.num := (RatQ.zero_lt_iff c.work).mp hkp.2
  unfold work RatQ.sub RatQ.add RatQ.neg at hwork_pos
  simp only [hqC0, Int.neg_zero, Int.zero_mul, Int.add_zero] at hwork_pos
  have hqH_pos : 0 < c.qH.num := by
    have hc : (0 : Int) < (c.qC.den : Int) := RatQ.den_pos_int c.qC
    by_cases h : 0 < c.qH.num
    · exact h
    · have hle : c.qH.num ≤ 0 := by omega
      have hprod : c.qH.num * (c.qC.den : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hc)
      omega
  unfold RatQ.lt RatQ.mulPos
  simp only [hqC0, Int.zero_mul, Int.natCast_mul]
  exact Int.mul_pos (Int.mul_pos hqH_pos (PosQ.toRatQ_num_pos tC))
    (Int.mul_pos (RatQ.den_pos_int c.qC) (PosQ.toRatQ_den_pos_int tH))

theorem cold_kp_violator_violates_carnot (tH tC : PosQ) (c : TwoResCycle)
    (hkp : IsStrictColdKPViolator c) : ViolatesCarnotCeiling tH tC c := by
  unfold IsStrictColdKPViolator at hkp
  unfold ViolatesCarnotCeiling
  have hqH0 : c.qH.num = 0 := (RatQ.eqv_iff_num_zero c.qH).mp hkp.1
  have hwork_pos : 0 < c.work.num := (RatQ.zero_lt_iff c.work).mp hkp.2
  unfold work RatQ.sub RatQ.add RatQ.neg at hwork_pos
  simp only [hqH0, Int.zero_mul, Int.zero_add, Int.neg_mul] at hwork_pos
  have hqC_neg : c.qC.num < 0 := by
    have hh : (0 : Int) < (c.qH.den : Int) := RatQ.den_pos_int c.qH
    by_cases h : c.qC.num < 0
    · exact h
    · have hge : 0 ≤ c.qC.num := by omega
      have hprod : 0 ≤ c.qC.num * (c.qH.den : Int) :=
        Int.mul_nonneg hge (Int.le_of_lt hh)
      omega
  unfold RatQ.lt RatQ.mulPos
  simp only [hqH0, Int.zero_mul, Int.natCast_mul]
  have hneg : c.qC.num * (tH.num : Int) < 0 :=
    Int.mul_neg_of_neg_of_pos hqC_neg (PosQ.toRatQ_num_pos tH)
  exact Int.mul_neg_of_neg_of_pos hneg
    (Int.mul_pos (RatQ.den_pos_int c.qH) (PosQ.toRatQ_den_pos_int tC))

theorem clausius_violator_violates_carnot (tH tC : PosQ) (ht : PosQ.lt tC tH)
    (c : TwoResCycle) (hcl : IsStrictClausiusViolator c) :
    ViolatesCarnotCeiling tH tC c := by
  unfold IsStrictClausiusViolator at hcl
  have hqH_eq_qC : RatQ.eqv c.qH c.qC := (RatQ.eqv_sub_zero_iff c.qH c.qC).mp hcl.1
  have hqH_neg : c.qH.num < 0 := (RatQ.lt_zero_iff c.qH).mp hcl.2
  unfold ViolatesCarnotCeiling RatQ.lt RatQ.mulPos
  simp only [Int.natCast_mul]
  have hL : c.qC.num * (tH.num : Int) * ((c.qH.den : Int) * (tC.den : Int)) =
      c.qH.num * ((c.qC.den : Int) * ((tH.num : Int) * (tC.den : Int))) := by
    calc
      c.qC.num * (tH.num : Int) * ((c.qH.den : Int) * (tC.den : Int))
          = (c.qC.num * (c.qH.den : Int)) * ((tH.num : Int) * (tC.den : Int)) := by ac_rfl
      _ = (c.qH.num * (c.qC.den : Int)) * ((tH.num : Int) * (tC.den : Int)) := by rw [hqH_eq_qC.symm]
      _ = c.qH.num * ((c.qC.den : Int) * ((tH.num : Int) * (tC.den : Int))) := by ac_rfl
  have hR : c.qH.num * (tC.num : Int) * ((c.qC.den : Int) * (tH.den : Int)) =
      c.qH.num * ((c.qC.den : Int) * ((tC.num : Int) * (tH.den : Int))) := by ac_rfl
  rw [hL, hR]
  have ht_int : (tC.num : Int) * (tH.den : Int) < (tH.num : Int) * (tC.den : Int) := by
    have := Int.ofNat_lt.mpr ht
    simpa [Int.natCast_mul] using this
  have hdiff : (c.qC.den : Int) * ((tC.num : Int) * (tH.den : Int)) <
      (c.qC.den : Int) * ((tH.num : Int) * (tC.den : Int)) :=
    Int.mul_lt_mul_of_pos_left ht_int (RatQ.den_pos_int c.qC)
  have hneg_lt : 0 < -c.qH.num := by omega
  have hmul := Int.mul_lt_mul_of_pos_left hdiff hneg_lt
  simp only [Int.neg_mul] at hmul
  omega

theorem direct_clausius_violator_to_kp_violator (tH tC : PosQ) (ht : PosQ.lt tC tH)
    (c : TwoResCycle) (hcl : IsStrictClausiusViolator c) :
    let alpha := RatQ.neg (RatQ.divPos c.qC tC)
    let coupled := compose c (scaleRat alpha (unitCarnotEngine tH tC))
    IsStrictHotKPViolator coupled :=
  rational_super_carnot_to_kp_violator tH tC c (clausius_violator_violates_carnot tH tC ht c hcl)

theorem direct_kp_violator_to_clausius_violator (tH tC : PosQ) (ht : PosQ.lt tC tH)
    (c : TwoResCycle) (hkp : IsStrictHotKPViolator c) :
    let dT := PosQ.subPos tH tC ht
    let alpha := RatQ.neg (RatQ.divPos c.work dT)
    let coupled := compose c (scaleRat alpha (unitCarnotEngine tH tC))
    IsStrictClausiusViolator coupled :=
  rational_super_carnot_to_clausius_violator tH tC ht c (hot_kp_violator_violates_carnot tH tC c hkp)

end TwoResCycle

/-! ## Section 3: Multi-Reservoir Clausius Cyclic Inequality & Four-Way Equivalence -/

structure ResExchange where
  q : RatQ
  temp : PosQ

abbrev MultiResCycle := List ResExchange

namespace MultiResCycle

def totalWork : MultiResCycle → RatQ
  | [] => RatQ.zero
  | e :: es => RatQ.add e.q (totalWork es)

def clausiusSum : MultiResCycle → RatQ
  | [] => RatQ.zero
  | e :: es => RatQ.add (RatQ.divPos e.q e.temp) (clausiusSum es)

def reverse : MultiResCycle → MultiResCycle
  | [] => []
  | e :: es => ⟨RatQ.neg e.q, e.temp⟩ :: reverse es

def compose (m1 m2 : MultiResCycle) : MultiResCycle := m1 ++ m2

def ofTwoRes (tH tC : PosQ) (c : TwoResCycle) : MultiResCycle :=
  [⟨c.qH, tH⟩, ⟨RatQ.neg c.qC, tC⟩]

def singleRes (t0 : PosQ) (q0 : RatQ) : MultiResCycle := [⟨q0, t0⟩]

def auxCarnotLink (t0 : PosQ) (e : ResExchange) : MultiResCycle :=
  [⟨RatQ.mulPos (RatQ.divPos e.q e.temp) t0, t0⟩, ⟨RatQ.neg e.q, e.temp⟩]

def auxCarnotBank (t0 : PosQ) : MultiResCycle → MultiResCycle
  | [] => []
  | e :: es => auxCarnotLink t0 e ++ auxCarnotBank t0 es

def auxHeatFromT0 (t0 : PosQ) : MultiResCycle → RatQ
  | [] => RatQ.zero
  | e :: es => RatQ.add (RatQ.mulPos (RatQ.divPos e.q e.temp) t0) (auxHeatFromT0 t0 es)

theorem totalWork_append (m1 m2 : MultiResCycle) :
    RatQ.eqv (totalWork (m1 ++ m2)) (RatQ.add (totalWork m1) (totalWork m2)) := by
  induction m1 with
  | nil =>
    simp only [List.nil_append, totalWork]
    exact RatQ.eqv_symm (RatQ.zero_add_eqv (totalWork m2))
  | cons e es ih =>
    simp only [List.cons_append, totalWork]
    exact RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.eqv_refl e.q) ih)
      (RatQ.eqv_symm (RatQ.add_assoc_eqv e.q (totalWork es) (totalWork m2)))

theorem clausiusSum_append (m1 m2 : MultiResCycle) :
    RatQ.eqv (clausiusSum (m1 ++ m2)) (RatQ.add (clausiusSum m1) (clausiusSum m2)) := by
  induction m1 with
  | nil =>
    simp only [List.nil_append, clausiusSum]
    exact RatQ.eqv_symm (RatQ.zero_add_eqv (clausiusSum m2))
  | cons e es ih =>
    simp only [List.cons_append, clausiusSum]
    exact RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.eqv_refl (RatQ.divPos e.q e.temp)) ih)
      (RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.divPos e.q e.temp) (clausiusSum es) (clausiusSum m2)))

theorem auxCarnotLink_clausius_zero (t0 : PosQ) (e : ResExchange) :
    RatQ.eqv (clausiusSum (auxCarnotLink t0 e)) RatQ.zero := by
  unfold auxCarnotLink clausiusSum
  have h1 := RatQ.mulPos_divPos_eqv (RatQ.divPos e.q e.temp) t0
  have h2 := RatQ.neg_divPos_eqv e.q e.temp
  have h3 := RatQ.eqv_trans (RatQ.add_zero_eqv _) h2
  exact RatQ.eqv_trans (RatQ.add_congr_eqv h1 h3) (RatQ.add_neg_eqv _)

theorem auxHeatFromT0_eq_mul_clausiusSum (t0 : PosQ) (m : MultiResCycle) :
    RatQ.eqv (auxHeatFromT0 t0 m) (RatQ.mulPos (clausiusSum m) t0) := by
  induction m with
  | nil =>
    unfold auxHeatFromT0 clausiusSum RatQ.eqv RatQ.mulPos RatQ.zero
    simp only [Int.zero_mul]
  | cons e es ih =>
    unfold auxHeatFromT0 clausiusSum
    exact RatQ.eqv_trans
      (RatQ.add_congr_eqv (RatQ.eqv_refl (RatQ.mulPos (RatQ.divPos e.q e.temp) t0)) ih)
      (RatQ.eqv_symm (RatQ.add_mulPos_eqv (RatQ.divPos e.q e.temp) (clausiusSum es) t0))

/-- **Constructive Fermi-Planck Auxiliary Reservoir Theorem**:
Coupling ANY `m`-reservoir cycle `m` with `auxCarnotBank t0 m` yields total net work
equal to `T_0 * sum_k Q_k / T_k`. -/
theorem multi_res_coupled_work_eq_aux_heat (t0 : PosQ) (m : MultiResCycle) :
    RatQ.eqv (totalWork (compose m (auxCarnotBank t0 m))) (RatQ.mulPos (clausiusSum m) t0) := by
  induction m with
  | nil =>
    unfold compose auxCarnotBank totalWork clausiusSum RatQ.eqv RatQ.mulPos RatQ.zero
    simp only [List.nil_append, Int.zero_mul]
  | cons e es ih =>
    have hwork_lhs :
        RatQ.eqv (totalWork (compose (e :: es) (auxCarnotBank t0 (e :: es))))
          (RatQ.add (RatQ.add e.q (totalWork es))
            (RatQ.add (totalWork (auxCarnotLink t0 e)) (totalWork (auxCarnotBank t0 es)))) := by
      simp only [compose, auxCarnotBank]
      exact RatQ.eqv_trans (totalWork_append (e :: es) (auxCarnotLink t0 e ++ auxCarnotBank t0 es))
        (RatQ.add_congr_eqv (RatQ.eqv_refl _) (totalWork_append (auxCarnotLink t0 e) (auxCarnotBank t0 es)))
    have hlink_w :
        RatQ.eqv (totalWork (auxCarnotLink t0 e))
          (RatQ.add (RatQ.mulPos (RatQ.divPos e.q e.temp) t0) (RatQ.neg e.q)) := by
      unfold auxCarnotLink totalWork
      exact RatQ.add_congr_eqv (RatQ.eqv_refl _) (RatQ.add_zero_eqv (RatQ.neg e.q))
    have hcomb_es :
        RatQ.eqv (RatQ.add (totalWork es) (totalWork (auxCarnotBank t0 es)))
          (RatQ.mulPos (clausiusSum es) t0) :=
      RatQ.eqv_trans (RatQ.eqv_symm (totalWork_append es (auxCarnotBank t0 es))) ih
    let q0e := RatQ.mulPos (RatQ.divPos e.q e.temp) t0
    let wes := totalWork es
    let wbank := totalWork (auxCarnotBank t0 es)
    have hrearr :
        RatQ.eqv (RatQ.add (RatQ.add e.q wes) (RatQ.add (RatQ.add q0e (RatQ.neg e.q)) wbank))
          (RatQ.add q0e (RatQ.add wes wbank)) := by
      have s1 := RatQ.eqv_trans
        (RatQ.add_congr_eqv (RatQ.add_comm_eqv q0e (RatQ.neg e.q)) (RatQ.eqv_refl wbank))
        (RatQ.add_assoc_eqv (RatQ.neg e.q) q0e wbank)
      have s2 : RatQ.eqv (RatQ.add (RatQ.add e.q wes) (RatQ.add (RatQ.neg e.q) (RatQ.add q0e wbank)))
          (RatQ.add (RatQ.add e.q (RatQ.neg e.q)) (RatQ.add wes (RatQ.add q0e wbank))) := by
        have p1 := RatQ.add_assoc_eqv e.q wes (RatQ.add (RatQ.neg e.q) (RatQ.add q0e wbank))
        have p2 : RatQ.eqv (RatQ.add wes (RatQ.add (RatQ.neg e.q) (RatQ.add q0e wbank)))
            (RatQ.add (RatQ.neg e.q) (RatQ.add wes (RatQ.add q0e wbank))) :=
          RatQ.eqv_trans
            (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc_eqv wes (RatQ.neg e.q) (RatQ.add q0e wbank)))
              (RatQ.add_congr_eqv (RatQ.add_comm_eqv wes (RatQ.neg e.q)) (RatQ.eqv_refl _)))
            (RatQ.add_assoc_eqv (RatQ.neg e.q) wes (RatQ.add q0e wbank))
        exact RatQ.eqv_trans (RatQ.eqv_trans p1 (RatQ.add_congr_eqv (RatQ.eqv_refl e.q) p2))
          (RatQ.eqv_symm (RatQ.add_assoc_eqv e.q (RatQ.neg e.q) (RatQ.add wes (RatQ.add q0e wbank))))
      have s3 := RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.add_neg_eqv e.q) (RatQ.eqv_refl (RatQ.add wes (RatQ.add q0e wbank))))
        (RatQ.zero_add_eqv _)
      have s4 := RatQ.eqv_trans
        (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc_eqv wes q0e wbank))
          (RatQ.add_congr_eqv (RatQ.add_comm_eqv wes q0e) (RatQ.eqv_refl wbank)))
        (RatQ.add_assoc_eqv q0e wes wbank)
      exact RatQ.eqv_trans (RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.eqv_refl _) s1) s2)
        (RatQ.eqv_trans s3 s4)
    have hstep1 := RatQ.eqv_trans hwork_lhs
      (RatQ.add_congr_eqv (RatQ.eqv_refl _) (RatQ.add_congr_eqv hlink_w (RatQ.eqv_refl _)))
    have hstep2 := RatQ.eqv_trans hstep1 hrearr
    have hstep3 := RatQ.eqv_trans hstep2 (RatQ.add_congr_eqv (RatQ.eqv_refl q0e) hcomb_es)
    exact RatQ.eqv_trans hstep3
      (RatQ.eqv_symm (RatQ.add_mulPos_eqv (RatQ.divPos e.q e.temp) (clausiusSum es) t0))

theorem multi_res_clausius_violator_yields_positive_total_work
    (t0 : PosQ) (m : MultiResCycle)
    (hviol : RatQ.lt RatQ.zero (clausiusSum m)) :
    RatQ.lt RatQ.zero (totalWork (compose m (auxCarnotBank t0 m))) := by
  have hmul_pos : RatQ.lt RatQ.zero (RatQ.mulPos (clausiusSum m) t0) := by
    have h0 : RatQ.eqv (RatQ.mulPos RatQ.zero t0) RatQ.zero := by
      unfold RatQ.eqv RatQ.mulPos RatQ.zero; simp only [Int.zero_mul]
    exact RatQ.lt_of_eqv_left (RatQ.eqv_symm h0) ((RatQ.mulPos_lt_mulPos_iff t0).mpr hviol)
  exact RatQ.lt_of_eqv_right (multi_res_coupled_work_eq_aux_heat t0 m) hmul_pos

theorem clausiusSum_reverse (m : MultiResCycle) :
    RatQ.eqv (clausiusSum (reverse m)) (RatQ.neg (clausiusSum m)) := by
  induction m with
  | nil =>
    unfold reverse clausiusSum RatQ.eqv RatQ.neg RatQ.zero; simp only [Int.neg_zero]
  | cons e es ih =>
    unfold reverse clausiusSum
    have h2 := RatQ.add_congr_eqv (RatQ.neg_divPos_eqv e.q e.temp) ih
    have h3 : RatQ.eqv (RatQ.add (RatQ.neg (RatQ.divPos e.q e.temp)) (RatQ.neg (clausiusSum es)))
        (RatQ.neg (RatQ.add (RatQ.divPos e.q e.temp) (clausiusSum es))) := by
      unfold RatQ.eqv RatQ.add RatQ.neg
      dsimp only
      simp only [Int.neg_mul, Int.neg_add]
    exact RatQ.eqv_trans h2 h3

theorem reversible_clausius_equality (m : MultiResCycle)
    (hfwd : RatQ.le (clausiusSum m) RatQ.zero)
    (hrev : RatQ.le (clausiusSum (reverse m)) RatQ.zero) :
    RatQ.eqv (clausiusSum m) RatQ.zero := by
  have hneg_le : RatQ.le (RatQ.neg (clausiusSum m)) RatQ.zero :=
    RatQ.le_of_eqv_left (RatQ.eqv_symm (clausiusSum_reverse m)) hrev
  have hge : RatQ.le RatQ.zero (clausiusSum m) := by
    unfold RatQ.le RatQ.neg RatQ.zero at *
    simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul] at *
    omega
  exact RatQ.le_antisymm_eqv hfwd hge

/-- Cleared common-denominator integer multi-reservoir Clausius sum `sum_k q_k * (prod_{j!=k} t_j)`. -/
def clearedIntClausiusSum.go (pref : Nat) : List (Int × Nat) → Int
  | [] => 0
  | (q, t) :: rest =>
      let suff := rest.foldl (fun acc p => acc * p.2) 1
      q * (pref * suff : Nat) + clearedIntClausiusSum.go (pref * t) rest

def clearedIntClausiusSum (xs : List (Int × Nat)) : Int :=
  clearedIntClausiusSum.go 1 xs

def intTempProd : List (Int × Nat) → Nat
  | [] => 1
  | (_, t) :: rest => t * intTempProd rest

theorem foldl_mul_eq (acc : Nat) (xs : List (Int × Nat)) :
    xs.foldl (fun a p => a * p.2) acc = acc * intTempProd xs := by
  induction xs generalizing acc with
  | nil => simp [intTempProd]
  | cons p xs ih =>
    simp only [List.foldl, intTempProd]
    rw [ih (acc * p.2), Nat.mul_assoc]

def ofIntExchanges (xs : List (Int × Nat)) (hpos : ∀ p ∈ xs, 0 < p.2) : MultiResCycle :=
  match xs with
  | [] => []
  | (q, t) :: rest =>
      ⟨RatQ.ofInt q, PosQ.ofNatPos t (hpos (q, t) (List.Mem.head _))⟩ ::
        ofIntExchanges rest (fun p hp => hpos p (List.Mem.tail _ hp))

theorem intTempProd_pos (xs : List (Int × Nat)) (hpos : ∀ p ∈ xs, 0 < p.2) :
    0 < intTempProd xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons p rest ih =>
    unfold intTempProd
    exact Nat.mul_pos (hpos p (List.Mem.head _)) (ih (fun q hq => hpos q (List.Mem.tail _ hq)))

theorem cleared_go_scale (a b : Nat) (xs : List (Int × Nat)) :
    clearedIntClausiusSum.go (a * b) xs = (a : Int) * clearedIntClausiusSum.go b xs := by
  induction xs generalizing b with
  | nil => unfold clearedIntClausiusSum.go; simp only [Int.mul_zero]
  | cons p rest ih =>
    rcases p with ⟨q, t⟩
    unfold clearedIntClausiusSum.go
    rw [Nat.mul_assoc a b t, ih (b * t), Int.mul_add]
    congr 1
    simp only [Int.natCast_mul]; ac_rfl

theorem clearedIntClausiusSum_cons (q : Int) (t : Nat) (rest : List (Int × Nat)) :
    clearedIntClausiusSum ((q, t) :: rest) =
      q * (intTempProd rest : Int) + (t : Int) * clearedIntClausiusSum rest := by
  simp only [clearedIntClausiusSum, clearedIntClausiusSum.go, foldl_mul_eq 1 rest, Nat.one_mul]
  have h := cleared_go_scale t 1 rest
  rw [Nat.mul_one] at h
  rw [h]

theorem clearedIntClausiusSum_eq_mul_clausiusSum (xs : List (Int × Nat))
    (hpos : ∀ p ∈ xs, 0 < p.2) :
    RatQ.eqv (RatQ.ofInt (clearedIntClausiusSum xs))
      (RatQ.mulPos (clausiusSum (ofIntExchanges xs hpos))
        (PosQ.ofNatPos (intTempProd xs) (intTempProd_pos xs hpos))) := by
  induction xs with
  | nil =>
    unfold clearedIntClausiusSum clearedIntClausiusSum.go ofIntExchanges clausiusSum
      intTempProd RatQ.eqv RatQ.ofInt RatQ.mulPos RatQ.zero PosQ.ofNatPos
    simp only [Int.zero_mul]
  | cons p rest ih =>
    rcases p with ⟨q, t⟩
    have ht : 0 < t := hpos (q, t) (List.Mem.head _)
    have hrest : ∀ r ∈ rest, 0 < r.2 := fun r hr => hpos r (List.Mem.tail _ hr)
    have hih := ih hrest
    rw [clearedIntClausiusSum_cons q t rest]
    have hrhs_expand :
        RatQ.eqv
          (RatQ.mulPos (clausiusSum (ofIntExchanges ((q, t) :: rest) hpos))
            (PosQ.ofNatPos (intTempProd ((q, t) :: rest)) (intTempProd_pos ((q, t) :: rest) hpos)))
          (RatQ.add
            (RatQ.ofInt (q * (intTempProd rest : Int)))
            (RatQ.mulPos (RatQ.mulPos (clausiusSum (ofIntExchanges rest hrest))
              (PosQ.ofNatPos (intTempProd rest) (intTempProd_pos rest hrest)))
              (PosQ.ofNatPos t ht))) := by
      simp only [ofIntExchanges, clausiusSum, intTempProd]
      let S := clausiusSum (ofIntExchanges rest hrest)
      let P := intTempProd rest
      have hP : 0 < P := intTempProd_pos rest hrest
      have hdist := RatQ.add_mulPos_eqv (RatQ.divPos (RatQ.ofInt q) (PosQ.ofNatPos t ht)) S
        (PosQ.ofNatPos (t * P) (Nat.mul_pos ht hP))
      have h1 : RatQ.eqv
          (RatQ.mulPos (RatQ.divPos (RatQ.ofInt q) (PosQ.ofNatPos t ht))
            (PosQ.ofNatPos (t * P) (Nat.mul_pos ht hP)))
          (RatQ.ofInt (q * (P : Int))) := by
        unfold RatQ.eqv RatQ.mulPos RatQ.divPos RatQ.ofInt PosQ.ofNatPos
        simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]; ac_rfl
      have h2 : RatQ.eqv
          (RatQ.mulPos S (PosQ.ofNatPos (t * P) (Nat.mul_pos ht hP)))
          (RatQ.mulPos (RatQ.mulPos S (PosQ.ofNatPos P hP)) (PosQ.ofNatPos t ht)) := by
        unfold RatQ.eqv RatQ.mulPos PosQ.ofNatPos
        simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one]; ac_rfl
      exact RatQ.eqv_trans hdist (RatQ.add_congr_eqv h1 h2)
    have h2nd :
        RatQ.eqv
          (RatQ.ofInt ((t : Int) * clearedIntClausiusSum rest))
          (RatQ.mulPos (RatQ.mulPos (clausiusSum (ofIntExchanges rest hrest))
            (PosQ.ofNatPos (intTempProd rest) (intTempProd_pos rest hrest)))
            (PosQ.ofNatPos t ht)) := by
      have hm : RatQ.eqv (RatQ.mulPos (RatQ.ofInt (clearedIntClausiusSum rest)) (PosQ.ofNatPos t ht))
          (RatQ.mulPos (RatQ.mulPos (clausiusSum (ofIntExchanges rest hrest))
            (PosQ.ofNatPos (intTempProd rest) (intTempProd_pos rest hrest)))
            (PosQ.ofNatPos t ht)) :=
        RatQ.mul_congr_eqv hih (RatQ.eqv_refl (PosQ.ofNatPos t ht).toRatQ)
      have hcomm : RatQ.eqv (RatQ.ofInt ((t : Int) * clearedIntClausiusSum rest))
          (RatQ.mulPos (RatQ.ofInt (clearedIntClausiusSum rest)) (PosQ.ofNatPos t ht)) := by
        unfold RatQ.eqv RatQ.ofInt RatQ.mulPos PosQ.ofNatPos
        simp only [Int.ofNat_one, Int.mul_one]; ac_rfl
      exact RatQ.eqv_trans hcomm hm
    have hsum_ofInt : RatQ.eqv
        (RatQ.ofInt (q * (intTempProd rest : Int) + (t : Int) * clearedIntClausiusSum rest))
        (RatQ.add (RatQ.ofInt (q * (intTempProd rest : Int)))
          (RatQ.ofInt ((t : Int) * clearedIntClausiusSum rest))) := by
      unfold RatQ.eqv RatQ.ofInt RatQ.add
      simp only [Nat.mul_one, Int.ofNat_one, Int.mul_one]
    exact RatQ.eqv_trans
      (RatQ.eqv_trans hsum_ofInt (RatQ.add_congr_eqv (RatQ.eqv_refl _) h2nd))
      (RatQ.eqv_symm hrhs_expand)

/-- **Cleared-Denominator Integer Clausius Sign Equivalence**. -/
theorem cleared_int_clausius_le_zero_iff (xs : List (Int × Nat)) (hpos : ∀ p ∈ xs, 0 < p.2) :
    clearedIntClausiusSum xs ≤ 0 ↔
      RatQ.le (clausiusSum (ofIntExchanges xs hpos)) RatQ.zero := by
  let P := PosQ.ofNatPos (intTempProd xs) (intTempProd_pos xs hpos)
  have heqv := clearedIntClausiusSum_eq_mul_clausiusSum xs hpos
  have h1 : clearedIntClausiusSum xs ≤ 0 ↔ RatQ.le (RatQ.ofInt (clearedIntClausiusSum xs)) RatQ.zero := by
    unfold RatQ.le RatQ.ofInt RatQ.zero; simp only [Int.ofNat_one, Int.mul_one]
  have h2 : RatQ.le (RatQ.ofInt (clearedIntClausiusSum xs)) RatQ.zero ↔
      RatQ.le (RatQ.mulPos (clausiusSum (ofIntExchanges xs hpos)) P) RatQ.zero :=
    ⟨fun h => RatQ.le_of_eqv_left (RatQ.eqv_symm heqv) h, fun h => RatQ.le_of_eqv_left heqv h⟩
  have h3 : RatQ.le (RatQ.mulPos (clausiusSum (ofIntExchanges xs hpos)) P) RatQ.zero ↔
      RatQ.le (clausiusSum (ofIntExchanges xs hpos)) RatQ.zero := by
    have h0 : RatQ.eqv (RatQ.mulPos RatQ.zero P) RatQ.zero := by
      unfold RatQ.eqv RatQ.mulPos RatQ.zero; simp only [Int.zero_mul]
    exact ⟨fun h => (RatQ.mulPos_le_mulPos_iff P).mp (RatQ.le_of_eqv_right h0 h),
           fun h => RatQ.le_of_eqv_right (RatQ.eqv_symm h0) ((RatQ.mulPos_le_mulPos_iff P).mpr h)⟩
  exact Iff.trans h1 (Iff.trans h2 h3)

/-- **Carnot-Closed Thermodynamic Theory**. -/
structure CarnotClosedTheory where
  Admissible : MultiResCycle → Prop
  compose_adm : ∀ m1 m2, Admissible m1 → Admissible m2 → Admissible (compose m1 m2)
  carnot_two_res_adm : ∀ tH tC alpha,
    Admissible (ofTwoRes tH tC (TwoResCycle.scaleRat alpha (TwoResCycle.unitCarnotEngine tH tC)))
  aux_bank_collapse_adm : ∀ t0 m, Admissible m →
    Admissible (singleRes t0 (totalWork (compose m (auxCarnotBank t0 m))))
  two_res_compose_adm : ∀ tH tC c1 c2,
    Admissible (ofTwoRes tH tC c1) → Admissible (ofTwoRes tH tC c2) →
    Admissible (ofTwoRes tH tC (TwoResCycle.compose c1 c2))
  single_to_two_res_adm : ∀ tH tC q0,
    Admissible (singleRes tH q0) → Admissible (ofTwoRes tH tC ⟨q0, RatQ.zero⟩)

def KelvinPlanckAxiom (T : CarnotClosedTheory) : Prop :=
  ∀ t0 q0, T.Admissible (singleRes t0 q0) → ¬ RatQ.lt RatQ.zero q0

def ClausiusAxiom (T : CarnotClosedTheory) : Prop :=
  ∀ tH tC c, PosQ.lt tC tH → T.Admissible (ofTwoRes tH tC c) →
    ¬ TwoResCycle.IsStrictClausiusViolator c

def CarnotCeilingAxiom (T : CarnotClosedTheory) : Prop :=
  ∀ tH tC c, PosQ.lt tC tH → T.Admissible (ofTwoRes tH tC c) →
    TwoResCycle.SatisfiesCarnotCeiling tH tC c

def MultiResClausiusAxiom (T : CarnotClosedTheory) : Prop :=
  ∀ m, T.Admissible m → RatQ.le (clausiusSum m) RatQ.zero

/-- **Constructive four-way equivalence of the macroscopic second law**: for every
Carnot-closed theory `T`, quantified over the admissible cycles of `T`,
`KelvinPlanckAxiom <-> ClausiusAxiom <-> CarnotCeilingAxiom <-> MultiResClausiusAxiom`, where
(1) `KelvinPlanckAxiom`: no admissible single-reservoir cycle absorbs strictly positive heat;
(2) `ClausiusAxiom`: no admissible two-reservoir cycle with `T_C < T_H` is a strict Clausius
violator (zero work, heat drawn from the cold reservoir into the hot one);
(3) `CarnotCeilingAxiom`: every admissible two-reservoir cycle with `T_C < T_H` satisfies the
cleared Carnot ceiling `Q_H * T_C <= Q_C * T_H`;
(4) `MultiResClausiusAxiom`: every admissible multi-reservoir cycle satisfies the
multi-reservoir Clausius inequality `sum_k Q_k / T_k <= 0`. -/
theorem second_law_four_way_equivalence (T : CarnotClosedTheory) :
    (KelvinPlanckAxiom T ↔ ClausiusAxiom T) ∧
    (ClausiusAxiom T ↔ CarnotCeilingAxiom T) ∧
    (CarnotCeilingAxiom T ↔ MultiResClausiusAxiom T) := by
  have kp_to_multi : KelvinPlanckAxiom T → MultiResClausiusAxiom T := by
    intro hkp m hadm
    cases RatQ.lt_or_ge RatQ.zero (clausiusSum m) with
    | inr hle => exact hle
    | inl hlt =>
      have hsing := T.aux_bank_collapse_adm PosQ.one m hadm
      have hpos := multi_res_clausius_violator_yields_positive_total_work PosQ.one m hlt
      exact False.elim (hkp PosQ.one _ hsing hpos)
  have multi_to_carnot : MultiResClausiusAxiom T → CarnotCeilingAxiom T := by
    intro hmc tH tC c _ht hadm
    have hcl := hmc (ofTwoRes tH tC c) hadm
    have hsum : RatQ.eqv (clausiusSum (ofTwoRes tH tC c))
        (RatQ.add (RatQ.divPos c.qH tH) (RatQ.divPos (RatQ.neg c.qC) tC)) := by
      unfold ofTwoRes clausiusSum
      exact RatQ.add_congr_eqv (RatQ.eqv_refl _) (RatQ.add_zero_eqv _)
    have hle := RatQ.le_of_eqv_left (RatQ.eqv_symm hsum) hcl
    exact (TwoResCycle.carnot_ceiling_iff_two_res_clausius tH tC c).mpr hle
  have carnot_to_clausius : CarnotCeilingAxiom T → ClausiusAxiom T := by
    intro hcar tH tC c ht hadm hviol
    have hceil := hcar tH tC c ht hadm
    have hv := TwoResCycle.clausius_violator_violates_carnot tH tC ht c hviol
    exact RatQ.not_le_of_lt hv hceil
  have clausius_to_carnot : ClausiusAxiom T → CarnotCeilingAxiom T := by
    intro hcl tH tC c ht hadm
    cases RatQ.lt_or_ge (RatQ.mulPos c.qC tH) (RatQ.mulPos c.qH tC) with
    | inr hle => exact hle
    | inl hviol =>
      let dT := PosQ.subPos tH tC ht
      let alpha := RatQ.neg (RatQ.divPos c.work dT)
      have hcar_adm := T.carnot_two_res_adm tH tC alpha
      have hcomp_adm := T.two_res_compose_adm tH tC c _ hadm hcar_adm
      have hcl_viol := TwoResCycle.rational_super_carnot_to_clausius_violator tH tC ht c hviol
      exact False.elim (hcl tH tC _ ht hcomp_adm hcl_viol)
  have carnot_to_kp : CarnotCeilingAxiom T → KelvinPlanckAxiom T := by
    intro hcar t0 q0 hadm hpos
    let tC := PosQ.mul PosQ.half t0
    have ht : PosQ.lt tC t0 := PosQ.half_mul_lt t0
    have htwo := T.single_to_two_res_adm t0 tC q0 hadm
    have hceil := hcar t0 tC ⟨q0, RatQ.zero⟩ ht htwo
    have hkp : TwoResCycle.IsStrictHotKPViolator ⟨q0, RatQ.zero⟩ := by
      unfold TwoResCycle.IsStrictHotKPViolator TwoResCycle.work
      refine ⟨RatQ.eqv_refl RatQ.zero, ?_⟩
      have hsub : RatQ.eqv (RatQ.sub q0 RatQ.zero) q0 := RatQ.add_zero_eqv q0
      exact RatQ.lt_of_eqv_right hsub hpos
    have hviol := TwoResCycle.hot_kp_violator_violates_carnot t0 tC ⟨q0, RatQ.zero⟩ hkp
    exact RatQ.not_le_of_lt hviol hceil
  refine ⟨⟨fun h => carnot_to_clausius (multi_to_carnot (kp_to_multi h)),
           fun h => carnot_to_kp (clausius_to_carnot h)⟩,
          ⟨clausius_to_carnot, carnot_to_clausius⟩,
          ⟨fun h => kp_to_multi (carnot_to_kp h), multi_to_carnot⟩⟩

private theorem divPos_congr_eqv {a b : RatQ} (h : RatQ.eqv a b) (t : PosQ) :
    RatQ.eqv (RatQ.divPos a t) (RatQ.divPos b t) := by
  unfold RatQ.eqv RatQ.divPos at *
  simp only [Int.natCast_mul]
  calc
    a.num * (t.den : Int) * ((b.den : Int) * (t.num : Int))
        = (a.num * (b.den : Int)) * ((t.den : Int) * (t.num : Int)) := by ac_rfl
    _ = (b.num * (a.den : Int)) * ((t.den : Int) * (t.num : Int)) := by rw [h]
    _ = b.num * (t.den : Int) * ((a.den : Int) * (t.num : Int)) := by ac_rfl

private theorem divPos_add_eqv (a b : RatQ) (t : PosQ) :
    RatQ.eqv (RatQ.divPos (RatQ.add a b) t) (RatQ.add (RatQ.divPos a t) (RatQ.divPos b t)) := by
  unfold RatQ.eqv RatQ.divPos RatQ.add
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

private theorem neg_add_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
  unfold RatQ.eqv RatQ.neg RatQ.add
  simp only [Int.neg_add, Int.neg_mul]

private theorem add_four_swap_eqv (a b c d : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) (RatQ.add c d)) (RatQ.add (RatQ.add a c) (RatQ.add b d)) := by
  have h1 := RatQ.add_assoc_eqv a b (RatQ.add c d)
  have h2 : RatQ.eqv (RatQ.add b (RatQ.add c d)) (RatQ.add c (RatQ.add b d)) :=
    RatQ.eqv_trans
      (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc_eqv b c d))
        (RatQ.add_congr_eqv (RatQ.add_comm_eqv b c) (RatQ.eqv_refl d)))
      (RatQ.add_assoc_eqv c b d)
  exact RatQ.eqv_trans (RatQ.eqv_trans h1 (RatQ.add_congr_eqv (RatQ.eqv_refl a) h2))
    (RatQ.eqv_symm (RatQ.add_assoc_eqv a c (RatQ.add b d)))

/-- **Concrete Closed Inhabitant of `CarnotClosedTheory` (`clausiusClosedTheory`)**:
the family of all multi-reservoir cycles obeying the Clausius inequality `clausiusSum m <= 0`. -/
def clausiusClosedTheory : CarnotClosedTheory where
  Admissible := fun m => RatQ.le (clausiusSum m) RatQ.zero
  compose_adm := fun m1 m2 h1 h2 => by
    have hsum := RatQ.add_le_add h1 h2
    have hle1 := RatQ.le_of_eqv_left (clausiusSum_append m1 m2) hsum
    exact RatQ.le_of_eqv_right (RatQ.eqv_symm (RatQ.add_zero_eqv RatQ.zero)) hle1
  carnot_two_res_adm := fun tH tC alpha => by
    unfold ofTwoRes clausiusSum TwoResCycle.scaleRat TwoResCycle.unitCarnotEngine
    have h1 : RatQ.eqv (RatQ.divPos (RatQ.mul alpha tH.toRatQ) tH) alpha := by
      unfold RatQ.eqv RatQ.divPos RatQ.mul PosQ.toRatQ
      simp only [Int.natCast_mul]; ac_rfl
    have h2 : RatQ.eqv (RatQ.divPos (RatQ.neg (RatQ.mul alpha tC.toRatQ)) tC) (RatQ.neg alpha) := by
      unfold RatQ.eqv RatQ.divPos RatQ.neg RatQ.mul PosQ.toRatQ
      simp only [Int.natCast_mul, Int.neg_mul]; ac_rfl
    have hzero : RatQ.eqv
        (RatQ.add (RatQ.divPos (RatQ.mul alpha tH.toRatQ) tH)
          (RatQ.add (RatQ.divPos (RatQ.neg (RatQ.mul alpha tC.toRatQ)) tC) RatQ.zero))
        RatQ.zero :=
      RatQ.eqv_trans (RatQ.add_congr_eqv h1 (RatQ.eqv_trans (RatQ.add_zero_eqv _) h2))
        (RatQ.add_neg_eqv alpha)
    exact RatQ.le_of_eqv hzero
  aux_bank_collapse_adm := fun t0 m hm => by
    unfold singleRes clausiusSum
    have hw := multi_res_coupled_work_eq_aux_heat t0 m
    have hdiv := RatQ.eqv_trans (divPos_congr_eqv hw t0) (RatQ.mulPos_divPos_eqv (clausiusSum m) t0)
    have heqv := RatQ.eqv_trans (RatQ.add_zero_eqv _) hdiv
    exact RatQ.le_of_eqv_left heqv hm
  two_res_compose_adm := fun tH tC c1 c2 h1 h2 => by
    have hof : ∀ c : TwoResCycle,
        RatQ.eqv (clausiusSum (ofTwoRes tH tC c))
          (RatQ.add (RatQ.divPos c.qH tH) (RatQ.divPos (RatQ.neg c.qC) tC)) := by
      intro c
      unfold ofTwoRes clausiusSum
      exact RatQ.add_congr_eqv (RatQ.eqv_refl _) (RatQ.add_zero_eqv _)
    have hcH : RatQ.eqv (RatQ.divPos (TwoResCycle.compose c1 c2).qH tH)
        (RatQ.add (RatQ.divPos c1.qH tH) (RatQ.divPos c2.qH tH)) :=
      divPos_add_eqv c1.qH c2.qH tH
    have hcC : RatQ.eqv (RatQ.divPos (RatQ.neg (TwoResCycle.compose c1 c2).qC) tC)
        (RatQ.add (RatQ.divPos (RatQ.neg c1.qC) tC) (RatQ.divPos (RatQ.neg c2.qC) tC)) :=
      RatQ.eqv_trans (divPos_congr_eqv (neg_add_eqv c1.qC c2.qC) tC)
        (divPos_add_eqv (RatQ.neg c1.qC) (RatQ.neg c2.qC) tC)
    have hcomp_eqv : RatQ.eqv
        (clausiusSum (ofTwoRes tH tC (TwoResCycle.compose c1 c2)))
        (RatQ.add (clausiusSum (ofTwoRes tH tC c1)) (clausiusSum (ofTwoRes tH tC c2))) :=
      RatQ.eqv_trans (hof (TwoResCycle.compose c1 c2))
        (RatQ.eqv_trans (RatQ.add_congr_eqv hcH hcC)
          (RatQ.eqv_trans (add_four_swap_eqv _ _ _ _)
            (RatQ.add_congr_eqv (RatQ.eqv_symm (hof c1)) (RatQ.eqv_symm (hof c2)))))
    have hsum := RatQ.add_le_add h1 h2
    have hle1 := RatQ.le_of_eqv_left hcomp_eqv hsum
    exact RatQ.le_of_eqv_right (RatQ.eqv_symm (RatQ.add_zero_eqv RatQ.zero)) hle1
  single_to_two_res_adm := fun tH tC q0 h => by
    have hsing : RatQ.eqv (clausiusSum (singleRes tH q0)) (RatQ.divPos q0 tH) := by
      unfold singleRes clausiusSum
      exact RatQ.add_zero_eqv _
    have hz : RatQ.eqv (RatQ.divPos (RatQ.neg RatQ.zero) tC) RatQ.zero := by
      unfold RatQ.eqv RatQ.divPos RatQ.neg RatQ.zero
      simp only [Int.neg_zero, Int.zero_mul]
    have htwo : RatQ.eqv (clausiusSum (ofTwoRes tH tC ⟨q0, RatQ.zero⟩)) (RatQ.divPos q0 tH) := by
      unfold ofTwoRes clausiusSum
      exact RatQ.eqv_trans
        (RatQ.add_congr_eqv (RatQ.eqv_refl _) (RatQ.eqv_trans (RatQ.add_zero_eqv _) hz))
        (RatQ.add_zero_eqv _)
    exact RatQ.le_of_eqv_left (RatQ.eqv_trans htwo (RatQ.eqv_symm hsing)) h

/-- `clausiusClosedTheory` satisfies the Kelvin-Planck axiom via `second_law_four_way_equivalence`. -/
theorem clausiusClosedTheory_kp : KelvinPlanckAxiom clausiusClosedTheory := by
  have h4 := second_law_four_way_equivalence clausiusClosedTheory
  exact h4.1.mpr (h4.2.1.mpr (h4.2.2.mpr (fun _ hm => hm)))

/-- **Unrestricted Inhabitant (`fullTheory`)**: every multi-reservoir cycle is admissible.
Serves as the negative control showing that `CarnotClosedTheory` does not vacuously imply
the Second Law. -/
def fullTheory : CarnotClosedTheory where
  Admissible := fun _ => True
  compose_adm := fun _ _ _ _ => trivial
  carnot_two_res_adm := fun _ _ _ => trivial
  aux_bank_collapse_adm := fun _ _ _ => trivial
  two_res_compose_adm := fun _ _ _ _ _ _ => trivial
  single_to_two_res_adm := fun _ _ _ _ => trivial

/-- Negative control: `fullTheory` violates the Kelvin-Planck axiom. -/
theorem fullTheory_not_kp : ¬ KelvinPlanckAxiom fullTheory := by
  intro hkp
  exact hkp PosQ.one RatQ.one trivial (by dsimp only [RatQ.lt, RatQ.zero, RatQ.one]; decide)

end MultiResCycle

/-! ## Section 4: Spontaneous Thermal Contact (Hot-to-Cold Directionality) -/

namespace ThermalContact

def totalEntropyProduction (tH tC : PosQ) (dq : RatQ) : RatQ :=
  RatQ.add (RatQ.divPos dq tC) (RatQ.divPos (RatQ.neg dq) tH)

theorem totalEntropyProduction_eq_cleared (tH tC : PosQ) (dq : RatQ) :
    RatQ.eqv (totalEntropyProduction tH tC dq)
      (RatQ.divPos (RatQ.mul dq (RatQ.sub tH.toRatQ tC.toRatQ)) (PosQ.mul tH tC)) := by
  unfold totalEntropyProduction PosQ.toRatQ PosQ.mul RatQ.eqv RatQ.sub RatQ.add RatQ.divPos RatQ.mul RatQ.neg
  dsimp only
  simp only [Int.natCast_mul, Int.neg_mul]
  rw [Int.add_mul, Int.mul_add, Int.add_mul, Int.add_mul]
  simp only [Int.mul_neg, Int.neg_mul]
  congr 1
  · ac_rfl
  · congr 1; ac_rfl

/-- **Spontaneous Hot-to-Cold Directionality Theorem**:
For `T_H > T_C > 0`, `DeltaS_tot >= 0 <-> DeltaQ >= 0`. -/
theorem spontaneous_heat_flow_iff_nonneg (tH tC : PosQ) (ht : PosQ.lt tC tH) (dq : RatQ) :
    RatQ.le RatQ.zero (totalEntropyProduction tH tC dq) ↔ RatQ.le RatQ.zero dq := by
  unfold totalEntropyProduction RatQ.le RatQ.add RatQ.divPos RatQ.neg RatQ.zero
  dsimp only
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.natCast_mul, Int.neg_mul]
  have hfact :
      dq.num * (tC.den : Int) * ((dq.den : Int) * (tH.num : Int)) +
        -(dq.num * (tH.den : Int) * ((dq.den : Int) * (tC.num : Int))) =
      dq.num * ((dq.den : Int) * ((tH.num : Int) * (tC.den : Int) - (tC.num : Int) * (tH.den : Int))) := by
    rw [Int.mul_sub, Int.mul_sub, ← Int.sub_eq_add_neg]; congr 1 <;> ac_rfl
  rw [hfact]
  have ht_pos : (0 : Int) < (tH.num : Int) * (tC.den : Int) - (tC.num : Int) * (tH.den : Int) := by
    have := Int.ofNat_lt.mpr ht; simp only [Int.natCast_mul] at this; omega
  have hK : (0 : Int) < (dq.den : Int) * ((tH.num : Int) * (tC.den : Int) - (tC.num : Int) * (tH.den : Int)) :=
    Int.mul_pos (RatQ.den_pos_int dq) ht_pos
  constructor
  · intro h
    by_cases hq : 0 ≤ dq.num
    · exact hq
    · have hneg : dq.num < 0 := by omega
      have hprod := Int.mul_neg_of_neg_of_pos hneg hK
      omega
  · intro h; exact Int.mul_nonneg h (Int.le_of_lt hK)

/-- **Strict Entropy Production**: for `T_H > T_C > 0`, `DeltaS_tot > 0 <-> DeltaQ > 0`. -/
theorem strict_entropy_production_iff_pos_flow (tH tC : PosQ) (ht : PosQ.lt tC tH) (dq : RatQ) :
    RatQ.lt RatQ.zero (totalEntropyProduction tH tC dq) ↔ RatQ.lt RatQ.zero dq := by
  unfold totalEntropyProduction RatQ.lt RatQ.add RatQ.divPos RatQ.neg RatQ.zero
  dsimp only
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.natCast_mul, Int.neg_mul]
  have hfact :
      dq.num * (tC.den : Int) * ((dq.den : Int) * (tH.num : Int)) +
        -(dq.num * (tH.den : Int) * ((dq.den : Int) * (tC.num : Int))) =
      dq.num * ((dq.den : Int) * ((tH.num : Int) * (tC.den : Int) - (tC.num : Int) * (tH.den : Int))) := by
    rw [Int.mul_sub, Int.mul_sub, ← Int.sub_eq_add_neg]; congr 1 <;> ac_rfl
  rw [hfact]
  have ht_pos : (0 : Int) < (tH.num : Int) * (tC.den : Int) - (tC.num : Int) * (tH.den : Int) := by
    have := Int.ofNat_lt.mpr ht; simp only [Int.natCast_mul] at this; omega
  have hK : (0 : Int) < (dq.den : Int) * ((tH.num : Int) * (tC.den : Int) - (tC.num : Int) * (tH.den : Int)) :=
    Int.mul_pos (RatQ.den_pos_int dq) ht_pos
  constructor
  · intro h
    by_cases hq : 0 < dq.num
    · exact hq
    · have hle : dq.num ≤ 0 := by omega
      have hprod := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hK)
      omega
  · intro h; exact Int.mul_pos h hK

/-- **No Spontaneous Cold-to-Hot Heat Flow**. -/
theorem no_spontaneous_cold_to_hot (tH tC : PosQ) (ht : PosQ.lt tC tH) (dq : RatQ)
    (hcold : RatQ.lt dq RatQ.zero) :
    RatQ.lt (totalEntropyProduction tH tC dq) RatQ.zero := by
  have hnotS : ¬ RatQ.le RatQ.zero (totalEntropyProduction tH tC dq) := fun h =>
    RatQ.not_le_of_lt hcold ((spontaneous_heat_flow_iff_nonneg tH tC ht dq).mp h)
  cases RatQ.lt_or_ge (totalEntropyProduction tH tC dq) RatQ.zero with
  | inl h => exact h
  | inr h => exact False.elim (hnotS h)

/-- **Reversible Heat Exchange Implies Isothermal Equilibrium**. -/
theorem reversible_heat_exchange_iff_isothermal (tH tC : PosQ) (dq : RatQ)
    (hdq : RatQ.lt RatQ.zero dq) :
    RatQ.eqv (totalEntropyProduction tH tC dq) RatQ.zero ↔ PosQ.eqv tH tC := by
  unfold totalEntropyProduction PosQ.eqv RatQ.eqv RatQ.add RatQ.divPos RatQ.neg RatQ.zero
  dsimp only
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.natCast_mul, Int.neg_mul]
  have hfact :
      dq.num * (tC.den : Int) * ((dq.den : Int) * (tH.num : Int)) +
        -(dq.num * (tH.den : Int) * ((dq.den : Int) * (tC.num : Int))) =
      dq.num * ((dq.den : Int) * ((tH.num : Int) * (tC.den : Int) - (tC.num : Int) * (tH.den : Int))) := by
    rw [Int.mul_sub, Int.mul_sub, ← Int.sub_eq_add_neg]; congr 1 <;> ac_rfl
  rw [hfact]
  have hq : 0 < dq.num := (RatQ.zero_lt_iff dq).mp hdq
  have hq_ne : dq.num ≠ 0 := Int.ne_of_gt hq
  have hd_ne : (dq.den : Int) ≠ 0 := Int.ne_of_gt (RatQ.den_pos_int dq)
  constructor
  · intro h
    have h1 : (dq.den : Int) * ((tH.num : Int) * (tC.den : Int) - (tC.num : Int) * (tH.den : Int)) = 0 := by
      rcases Int.mul_eq_zero.mp h with h0 | h0
      · exact False.elim (hq_ne h0)
      · exact h0
    have h2 : (tH.num : Int) * (tC.den : Int) - (tC.num : Int) * (tH.den : Int) = 0 := by
      rcases Int.mul_eq_zero.mp h1 with h0 | h0
      · exact False.elim (hd_ne h0)
      · exact h0
    have h3 : ((tH.num * tC.den : Nat) : Int) = ((tC.num * tH.den : Nat) : Int) := by
      simp only [Int.natCast_mul]; omega
    exact Int.ofNat.inj h3
  · intro h
    have h3 : (tH.num : Int) * (tC.den : Int) = (tC.num : Int) * (tH.den : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) h
      simpa [Int.natCast_mul] using this
    rw [h3, Int.sub_self, Int.mul_zero, Int.mul_zero]

/-- Cleared-denominator integer hot-to-cold directionality. -/
theorem integer_spontaneous_contact_iff (tH tC dq : Int) (ht : tC < tH) :
    0 ≤ dq * (tH - tC) ↔ 0 ≤ dq := by
  have hd : 0 < tH - tC := by omega
  constructor
  · intro h
    by_cases hq : 0 ≤ dq
    · exact hq
    · have hneg : dq < 0 := by omega
      have hprod := Int.mul_neg_of_neg_of_pos hneg hd
      omega
  · intro h; exact Int.mul_nonneg h (Int.le_of_lt hd)

end ThermalContact

/-! ## Section 5: Finite-Grid Analogue of Lieb–Yngvason (1999) Adiabatic Accessibility & Exact Rational Entropy -/

/-- **Finite-grid analogue of the Lieb–Yngvason (1999) state space over exact rationals (`PosQ`)**:
axioms A1-A6 plus the Comparison Hypothesis (CH), stated over `PosQ`. -/
structure LYSystem where
  State : Type
  comp : State → State → State
  scale : PosQ → State → State
  scaleOf : State → PosQ
  prec : State → State → Prop
  scaleOf_comp : ∀ X Y, PosQ.eqv (scaleOf (comp X Y)) (PosQ.add (scaleOf X) (scaleOf Y))
  scaleOf_scale : ∀ t X, PosQ.eqv (scaleOf (scale t X)) (PosQ.mul t (scaleOf X))
  A1_refl : ∀ X, prec X X
  A2_trans : ∀ X Y Z, prec X Y → prec Y Z → prec X Z
  A3_comp : ∀ X X' Y Y', prec X X' → prec Y Y' → prec (comp X Y) (comp X' Y')
  A4_scale : ∀ t X Y, prec X Y → prec (scale t X) (scale t Y)
  comp_comm : ∀ X Y, prec (comp X Y) (comp Y X) ∧ prec (comp Y X) (comp X Y)
  comp_assoc : ∀ X Y Z,
    prec (comp (comp X Y) Z) (comp X (comp Y Z)) ∧
    prec (comp X (comp Y Z)) (comp (comp X Y) Z)
  scale_one : ∀ X, prec (scale PosQ.one X) X ∧ prec X (scale PosQ.one X)
  scale_congr : ∀ t₁ t₂ X, PosQ.eqv t₁ t₂ →
    prec (scale t₁ X) (scale t₂ X) ∧ prec (scale t₂ X) (scale t₁ X)
  scale_mul : ∀ t s X,
    prec (scale (PosQ.mul t s) X) (scale t (scale s X)) ∧
    prec (scale t (scale s X)) (scale (PosQ.mul t s) X)
  scale_comp : ∀ t X Y,
    prec (scale t (comp X Y)) (comp (scale t X) (scale t Y)) ∧
    prec (comp (scale t X) (scale t Y)) (scale t (comp X Y))
  A5_split : ∀ t s X,
    prec (scale (PosQ.add t s) X) (comp (scale t X) (scale s X)) ∧
    prec (comp (scale t X) (scale s X)) (scale (PosQ.add t s) X)
  A6_stab : ∀ X Y Z₀ Z₁,
    (∀ (n : Nat) (hn : 0 < n),
      prec (comp X (scale (PosQ.invNat n hn) Z₀)) (comp Y (scale (PosQ.invNat n hn) Z₁))) →
    prec X Y
  CH : ∀ X Y, PosQ.eqv (scaleOf X) (scaleOf Y) → prec X Y ∨ prec Y X

namespace LYSystem

def equiv (S : LYSystem) (X Y : S.State) : Prop := S.prec X Y ∧ S.prec Y X

def strictPrec (S : LYSystem) (X Y : S.State) : Prop := S.prec X Y ∧ ¬ S.prec Y X

theorem equiv_refl (S : LYSystem) (X : S.State) : S.equiv X X :=
  ⟨S.A1_refl X, S.A1_refl X⟩

theorem equiv_symm (S : LYSystem) {X Y : S.State} (h : S.equiv X Y) : S.equiv Y X :=
  ⟨h.2, h.1⟩

theorem equiv_trans (S : LYSystem) {X Y Z : S.State}
    (h1 : S.equiv X Y) (h2 : S.equiv Y Z) : S.equiv X Z :=
  ⟨S.A2_trans X Y Z h1.1 h2.1, S.A2_trans Z Y X h2.2 h1.2⟩

theorem equiv_comp (S : LYSystem) {X X' Y Y' : S.State}
    (h1 : S.equiv X X') (h2 : S.equiv Y Y') : S.equiv (S.comp X Y) (S.comp X' Y') :=
  ⟨S.A3_comp X X' Y Y' h1.1 h2.1, S.A3_comp X' X Y' Y h1.2 h2.2⟩

theorem equiv_scale (S : LYSystem) (t : PosQ) {X Y : S.State} (h : S.equiv X Y) :
    S.equiv (S.scale t X) (S.scale t Y) :=
  ⟨S.A4_scale t X Y h.1, S.A4_scale t Y X h.2⟩

/-- Textbook form of A5 (Splitting & Recombination for `0 < lambda < 1`). -/
theorem ly_split_unit_interval (S : LYSystem) (lam : PosQ) (hlam : PosQ.lt lam PosQ.one) (X : S.State) :
    S.equiv X (S.comp (S.scale (PosQ.subPos PosQ.one lam hlam) X) (S.scale lam X)) := by
  have hsum : PosQ.eqv (PosQ.add (PosQ.subPos PosQ.one lam hlam) lam) PosQ.one :=
    PosQ.eqv_trans (PosQ.add_comm_eqv _ lam) (PosQ.subPos_add_eqv hlam)
  exact S.equiv_trans (S.equiv_symm (S.scale_one X))
    (S.equiv_trans (S.scale_congr PosQ.one _ X (PosQ.eqv_symm hsum))
      (S.A5_split (PosQ.subPos PosQ.one lam hlam) lam X))

theorem ly_iter_cancel_step (S : LYSystem) {X Y Z : S.State}
    (h : S.prec (S.comp X Z) (S.comp Y Z)) :
    ∀ k : Nat,
      S.prec
        (S.comp (S.scale (PosQ.ofNatPos (k + 1) (by omega)) X) Z)
        (S.comp (S.scale (PosQ.ofNatPos (k + 1) (by omega)) Y) Z) := by
  intro k
  induction k with
  | zero =>
    have h1 := S.A3_comp _ _ _ _ (S.scale_one X).1 (S.A1_refl Z)
    have h2 := S.A3_comp _ _ _ _ (S.scale_one Y).2 (S.A1_refl Z)
    exact S.A2_trans _ _ _ h1 (S.A2_trans _ _ _ h h2)
  | succ k ih =>
    let n1 := PosQ.ofNatPos (k + 1) (by omega)
    let n2 := PosQ.ofNatPos (k + 2) (by omega)
    have heqv_n : PosQ.eqv n2 (PosQ.add n1 PosQ.one) := PosQ.ofNatPos_succ_eqv k
    have s1 : S.prec (S.comp (S.scale n2 X) Z) (S.comp (S.comp (S.scale n1 X) X) Z) :=
      S.A3_comp _ _ _ _
        (S.A2_trans _ _ _ (S.scale_congr n2 (PosQ.add n1 PosQ.one) X heqv_n).1
          (S.A2_trans _ _ _ (S.A5_split n1 PosQ.one X).1
            (S.A3_comp _ _ _ _ (S.A1_refl (S.scale n1 X)) (S.scale_one X).1)))
        (S.A1_refl Z)
    have s2 := (S.comp_assoc (S.scale n1 X) X Z).1
    have s3 := S.A3_comp _ _ _ _ (S.A1_refl (S.scale n1 X)) h
    have s4 := S.A2_trans _ _ _
      (S.A3_comp _ _ _ _ (S.A1_refl (S.scale n1 X)) (S.comp_comm Y Z).1)
      (S.comp_assoc (S.scale n1 X) Z Y).2
    have s5 := S.A3_comp _ _ _ _ ih (S.A1_refl Y)
    have s6 := S.A2_trans _ _ _ (S.comp_assoc (S.scale n1 Y) Z Y).1
      (S.A2_trans _ _ _ (S.A3_comp _ _ _ _ (S.A1_refl (S.scale n1 Y)) (S.comp_comm Z Y).1)
        (S.comp_assoc (S.scale n1 Y) Y Z).2)
    have s7 : S.prec (S.comp (S.comp (S.scale n1 Y) Y) Z) (S.comp (S.scale n2 Y) Z) :=
      S.A3_comp _ _ _ _
        (S.A2_trans _ _ _ (S.A3_comp _ _ _ _ (S.A1_refl (S.scale n1 Y)) (S.scale_one Y).2)
          (S.A2_trans _ _ _ (S.A5_split n1 PosQ.one Y).2
            (S.scale_congr n2 (PosQ.add n1 PosQ.one) Y heqv_n).2))
        (S.A1_refl Z)
    exact S.A2_trans _ _ _ s1 (S.A2_trans _ _ _ s2 (S.A2_trans _ _ _ s3
      (S.A2_trans _ _ _ s4 (S.A2_trans _ _ _ s5 (S.A2_trans _ _ _ s6 s7)))))

/-- **Cancellation law, finite-grid analogue of Lieb–Yngvason Lemma 2.1 (over `PosQ`)**:
From A1-A6 alone, `X + Z <= Y + Z -> X <= Y`. -/
theorem ly_cancellation (S : LYSystem) {X Y Z : S.State}
    (h : S.prec (S.comp X Z) (S.comp Y Z)) : S.prec X Y := by
  apply S.A6_stab X Y Z Z
  intro n hn
  let k := n - 1
  have hiter : S.prec
      (S.comp (S.scale (PosQ.ofNatPos n hn) X) Z)
      (S.comp (S.scale (PosQ.ofNatPos n hn) Y) Z) := by
    have hraw := S.ly_iter_cancel_step h k
    have heqv_k : PosQ.eqv (PosQ.ofNatPos n hn) (PosQ.ofNatPos (k + 1) (by omega)) := by
      dsimp only [PosQ.eqv, PosQ.ofNatPos]; omega
    exact S.A2_trans _ _ _ (S.A3_comp _ _ _ _ (S.scale_congr _ _ X heqv_k).1 (S.A1_refl Z))
      (S.A2_trans _ _ _ hraw (S.A3_comp _ _ _ _ (S.scale_congr _ _ Y heqv_k).2 (S.A1_refl Z)))
  have hscaled := S.A4_scale (PosQ.invNat n hn) _ _ hiter
  have hinv_one := PosQ.invNat_mul_ofNatPos_eqv_one n hn
  have hleft : S.prec
      (S.comp X (S.scale (PosQ.invNat n hn) Z))
      (S.scale (PosQ.invNat n hn) (S.comp (S.scale (PosQ.ofNatPos n hn) X) Z)) := by
    have ha := S.A2_trans _ _ _ (S.scale_one X).2
      (S.A2_trans _ _ _ (S.scale_congr _ _ X hinv_one).2
        (S.scale_mul (PosQ.invNat n hn) (PosQ.ofNatPos n hn) X).1)
    exact S.A2_trans _ _ _ (S.A3_comp _ _ _ _ ha (S.A1_refl _)) (S.scale_comp (PosQ.invNat n hn) _ Z).2
  have hright : S.prec
      (S.scale (PosQ.invNat n hn) (S.comp (S.scale (PosQ.ofNatPos n hn) Y) Z))
      (S.comp Y (S.scale (PosQ.invNat n hn) Z)) := by
    have hb := S.A2_trans _ _ _ (S.scale_mul (PosQ.invNat n hn) (PosQ.ofNatPos n hn) Y).2
      (S.A2_trans _ _ _ (S.scale_congr _ _ Y hinv_one).1 (S.scale_one Y).1)
    exact S.A2_trans _ _ _ (S.scale_comp (PosQ.invNat n hn) _ Z).1 (S.A3_comp _ _ _ _ hb (S.A1_refl _))
  exact S.A2_trans _ _ _ hleft (S.A2_trans _ _ _ hscaled hright)

/-- Scaling cancellation: `t * X <= t * Y -> X <= Y` for `t > 0`. -/
theorem ly_scale_cancel (S : LYSystem) (t : PosQ) {X Y : S.State}
    (h : S.prec (S.scale t X) (S.scale t Y)) : S.prec X Y := by
  have h1 := S.A4_scale (PosQ.inv t) _ _ h
  have hinv := PosQ.inv_mul_eqv_one t
  have hL := S.A2_trans _ _ _ (S.scale_one X).2
    (S.A2_trans _ _ _ (S.scale_congr _ _ X hinv).2 (S.scale_mul (PosQ.inv t) t X).1)
  have hR := S.A2_trans _ _ _ (S.scale_mul (PosQ.inv t) t Y).2
    (S.A2_trans _ _ _ (S.scale_congr _ _ Y hinv).1 (S.scale_one Y).1)
  exact S.A2_trans _ _ _ hL (S.A2_trans _ _ _ h1 hR)

/-- **Key Reference Comparison Lemma**:
Given `X0 << X1` and `a1 + b1 == a2 + b2`,
`(a1 * X1 + b1 * X0) <= (a2 * X1 + b2 * X0) <-> a1 <= a2`. -/
theorem ly_ref_combination_le_iff (S : LYSystem) {X0 X1 : S.State}
    (href : S.strictPrec X0 X1)
    (a1 b1 a2 b2 : PosQ)
    (hmass : PosQ.eqv (PosQ.add a1 b1) (PosQ.add a2 b2)) :
    S.prec (S.comp (S.scale a1 X1) (S.scale b1 X0))
           (S.comp (S.scale a2 X1) (S.scale b2 X0)) ↔ PosQ.le a1 a2 := by
  have hdiff_bal : ∀ (p1 q1 p2 q2 : PosQ),
      PosQ.eqv (PosQ.add p1 q1) (PosQ.add p2 q2) →
      (h : PosQ.lt p1 p2) →
      ∃ (hb : PosQ.lt q2 q1), PosQ.eqv (PosQ.subPos p2 p1 h) (PosQ.subPos q1 q2 hb) := by
    intro p1 q1 p2 q2 hm hlt
    have hrat : RatQ.eqv (RatQ.add p1.toRatQ q1.toRatQ) (RatQ.add p2.toRatQ q2.toRatQ) :=
      RatQ.eqv_trans (RatQ.eqv_symm (RatQ.toRatQ_add_eqv p1 q1))
        (RatQ.eqv_trans ((PosQ.eqv_iff_toRatQ_eqv _ _).mp hm) (RatQ.toRatQ_add_eqv p2 q2))
    have hsub_eq : RatQ.eqv (RatQ.sub p2.toRatQ p1.toRatQ) (RatQ.sub q1.toRatQ q2.toRatQ) := by
      unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg at *
      dsimp only at *
      simp only [Int.natCast_mul, Int.neg_mul] at *
      have hL :
          (p2.toRatQ.num * (p1.toRatQ.den : Int) + -(p1.toRatQ.num * (p2.toRatQ.den : Int))) *
            ((q1.toRatQ.den : Int) * (q2.toRatQ.den : Int)) =
          (p2.toRatQ.num * (q2.toRatQ.den : Int)) * ((p1.toRatQ.den : Int) * (q1.toRatQ.den : Int)) -
            (p1.toRatQ.num * (q1.toRatQ.den : Int)) * ((p2.toRatQ.den : Int) * (q2.toRatQ.den : Int)) := by
        rw [Int.add_mul, Int.neg_mul, ← Int.sub_eq_add_neg]; congr 1 <;> ac_rfl
      have hR :
          (q1.toRatQ.num * (q2.toRatQ.den : Int) + -(q2.toRatQ.num * (q1.toRatQ.den : Int))) *
            ((p2.toRatQ.den : Int) * (p1.toRatQ.den : Int)) =
          (q1.toRatQ.num * (p1.toRatQ.den : Int)) * ((p2.toRatQ.den : Int) * (q2.toRatQ.den : Int)) -
            (q2.toRatQ.num * (p2.toRatQ.den : Int)) * ((p1.toRatQ.den : Int) * (q1.toRatQ.den : Int)) := by
        rw [Int.add_mul, Int.neg_mul, ← Int.sub_eq_add_neg]; congr 1 <;> ac_rfl
      rw [Int.add_mul, Int.add_mul] at hrat
      rw [hL, hR]; omega
    have hsub_pos2 : RatQ.lt RatQ.zero (RatQ.sub q1.toRatQ q2.toRatQ) :=
      RatQ.lt_of_eqv_right (RatQ.eqv_symm hsub_eq)
        ((RatQ.lt_iff_sub_pos p1.toRatQ p2.toRatQ).mp ((PosQ.lt_iff_toRatQ_lt p1 p2).mp hlt))
    have hq_lt : PosQ.lt q2 q1 :=
      (PosQ.lt_iff_toRatQ_lt q2 q1).mpr ((RatQ.lt_iff_sub_pos q2.toRatQ q1.toRatQ).mpr hsub_pos2)
    refine ⟨hq_lt, ?_⟩
    have he1 : RatQ.eqv (PosQ.subPos p2 p1 hlt).toRatQ (RatQ.sub p2.toRatQ p1.toRatQ) := by
      unfold PosQ.subPos PosQ.toRatQ RatQ.eqv RatQ.sub RatQ.add RatQ.neg
      simp only [Int.natCast_mul, Int.neg_mul]
      rw [Int.ofNat_sub (Nat.le_of_lt hlt), Int.natCast_mul, Int.natCast_mul, Int.sub_eq_add_neg]
    have he2 : RatQ.eqv (PosQ.subPos q1 q2 hq_lt).toRatQ (RatQ.sub q1.toRatQ q2.toRatQ) := by
      unfold PosQ.subPos PosQ.toRatQ RatQ.eqv RatQ.sub RatQ.add RatQ.neg
      simp only [Int.natCast_mul, Int.neg_mul]
      rw [Int.ofNat_sub (Nat.le_of_lt hq_lt), Int.natCast_mul, Int.natCast_mul, Int.sub_eq_add_neg]
    exact (PosQ.eqv_iff_toRatQ_eqv _ _).mpr
      (RatQ.eqv_trans he1 (RatQ.eqv_trans hsub_eq (RatQ.eqv_symm he2)))
  constructor
  · intro hprec
    cases PosQ.trichotomy a1 a2 with
    | inl hlt => exact Nat.le_of_lt hlt
    | inr hrest =>
      cases hrest with
      | inl heq => exact Nat.le_of_eq heq
      | inr hgt =>
        rcases hdiff_bal a2 b2 a1 b1 (PosQ.eqv_symm hmass) hgt with ⟨hb, hd_eq⟩
        let d := PosQ.subPos a1 a2 hgt
        have ha1 : PosQ.eqv (PosQ.add a2 d) a1 := PosQ.subPos_add_eqv hgt
        have hb2 : PosQ.eqv (PosQ.add b1 d) b2 :=
          PosQ.eqv_trans (PosQ.add_congr_eqv (PosQ.eqv_refl b1) hd_eq) (PosQ.subPos_add_eqv hb)
        let C := S.comp (S.scale a2 X1) (S.scale b1 X0)
        have hL : S.prec (S.comp (S.scale d X1) C) (S.comp (S.scale a1 X1) (S.scale b1 X0)) :=
          S.A2_trans _ _ _ (S.comp_assoc (S.scale d X1) (S.scale a2 X1) (S.scale b1 X0)).2
            (S.A2_trans _ _ _ (S.A3_comp _ _ _ _ (S.comp_comm (S.scale d X1) (S.scale a2 X1)).1 (S.A1_refl _))
              (S.A2_trans _ _ _ (S.A3_comp _ _ _ _ (S.A5_split a2 d X1).2 (S.A1_refl _))
                (S.A3_comp _ _ _ _ (S.scale_congr _ _ X1 ha1).1 (S.A1_refl _))))
        have hR : S.prec (S.comp (S.scale a2 X1) (S.scale b2 X0)) (S.comp (S.scale d X0) C) :=
          S.A2_trans _ _ _ (S.A3_comp _ _ _ _ (S.A1_refl _) (S.scale_congr _ _ X0 hb2).2)
            (S.A2_trans _ _ _ (S.A3_comp _ _ _ _ (S.A1_refl _) (S.A5_split b1 d X0).1)
              (S.A2_trans _ _ _ (S.comp_assoc (S.scale a2 X1) (S.scale b1 X0) (S.scale d X0)).2
                (S.comp_comm C (S.scale d X0)).1))
        have hd_prec := S.ly_cancellation (S.A2_trans _ _ _ hL (S.A2_trans _ _ _ hprec hR))
        exact False.elim (href.2 (S.ly_scale_cancel d hd_prec))
  · intro hle
    cases PosQ.trichotomy a1 a2 with
    | inr hrest =>
      cases hrest with
      | inl heq =>
        have hb_eq : PosQ.eqv b1 b2 := by
          have hm' : RatQ.eqv (RatQ.add a1.toRatQ b1.toRatQ) (RatQ.add a2.toRatQ b2.toRatQ) :=
            RatQ.eqv_trans (RatQ.eqv_symm (RatQ.toRatQ_add_eqv a1 b1))
              (RatQ.eqv_trans ((PosQ.eqv_iff_toRatQ_eqv _ _).mp hmass) (RatQ.toRatQ_add_eqv a2 b2))
          have ha' : RatQ.eqv a1.toRatQ a2.toRatQ := (PosQ.eqv_iff_toRatQ_eqv a1 a2).mp heq
          have hb_rat : RatQ.eqv b1.toRatQ b2.toRatQ := by
            unfold RatQ.eqv RatQ.add at *; simp only [Int.natCast_mul] at *
            have h1 : (a1.toRatQ.num * (b1.toRatQ.den : Int) + b1.toRatQ.num * (a1.toRatQ.den : Int)) *
                ((a2.toRatQ.den : Int) * (b2.toRatQ.den : Int)) =
                (a1.toRatQ.num * (a2.toRatQ.den : Int)) * ((b1.toRatQ.den : Int) * (b2.toRatQ.den : Int)) +
                (b1.toRatQ.num * (b2.toRatQ.den : Int)) * ((a1.toRatQ.den : Int) * (a2.toRatQ.den : Int)) := by
              rw [Int.add_mul]; congr 1 <;> ac_rfl
            have h2 : (a2.toRatQ.num * (b2.toRatQ.den : Int) + b2.toRatQ.num * (a2.toRatQ.den : Int)) *
                ((a1.toRatQ.den : Int) * (b1.toRatQ.den : Int)) =
                (a2.toRatQ.num * (a1.toRatQ.den : Int)) * ((b1.toRatQ.den : Int) * (b2.toRatQ.den : Int)) +
                (b2.toRatQ.num * (b1.toRatQ.den : Int)) * ((a1.toRatQ.den : Int) * (a2.toRatQ.den : Int)) := by
              rw [Int.add_mul]; congr 1 <;> ac_rfl
            rw [h1, h2, ha'] at hm'
            have hcan : (b1.toRatQ.num * (b2.toRatQ.den : Int)) * ((a1.toRatQ.den : Int) * (a2.toRatQ.den : Int)) =
                (b2.toRatQ.num * (b1.toRatQ.den : Int)) * ((a1.toRatQ.den : Int) * (a2.toRatQ.den : Int)) := by omega
            have hpos : (a1.toRatQ.den : Int) * (a2.toRatQ.den : Int) ≠ 0 :=
              Int.ne_of_gt (Int.mul_pos (PosQ.toRatQ_den_pos_int a1) (PosQ.toRatQ_den_pos_int a2))
            exact Int.eq_of_mul_eq_mul_right hpos hcan
          exact (PosQ.eqv_iff_toRatQ_eqv b1 b2).mpr hb_rat
        exact S.A3_comp _ _ _ _ (S.scale_congr a1 a2 X1 heq).1 (S.scale_congr b1 b2 X0 hb_eq).1
      | inr hgt => exact False.elim (by unfold PosQ.le PosQ.lt at *; omega)
    | inl hlt =>
      rcases hdiff_bal a1 b1 a2 b2 hmass hlt with ⟨hb, hd_eq⟩
      let d := PosQ.subPos a2 a1 hlt
      have ha2 : PosQ.eqv (PosQ.add a1 d) a2 := PosQ.subPos_add_eqv hlt
      have hb1 : PosQ.eqv (PosQ.add b2 d) b1 :=
        PosQ.eqv_trans (PosQ.add_congr_eqv (PosQ.eqv_refl b2) hd_eq) (PosQ.subPos_add_eqv hb)
      let C := S.comp (S.scale a1 X1) (S.scale b2 X0)
      have hL := S.A2_trans _ _ _ (S.A3_comp _ _ _ _ (S.A1_refl _) (S.scale_congr _ _ X0 hb1).2)
        (S.A2_trans _ _ _ (S.A3_comp _ _ _ _ (S.A1_refl _) (S.A5_split b2 d X0).1)
          (S.comp_assoc (S.scale a1 X1) (S.scale b2 X0) (S.scale d X0)).2)
      have hmid := S.A3_comp _ _ _ _ (S.A1_refl C) (S.A4_scale d X0 X1 href.1)
      have hR := S.A2_trans _ _ _ (S.comp_assoc (S.scale a1 X1) (S.scale b2 X0) (S.scale d X1)).1
        (S.A2_trans _ _ _ (S.A3_comp _ _ _ _ (S.A1_refl _) (S.comp_comm (S.scale b2 X0) (S.scale d X1)).1)
          (S.A2_trans _ _ _ (S.comp_assoc (S.scale a1 X1) (S.scale d X1) (S.scale b2 X0)).2
            (S.A2_trans _ _ _ (S.A3_comp _ _ _ _ (S.A5_split a1 d X1).2 (S.A1_refl _))
              (S.A3_comp _ _ _ _ (S.scale_congr _ _ X1 ha2).1 (S.A1_refl _)))))
      exact S.A2_trans _ _ _ hL (S.A2_trans _ _ _ hmid hR)

/-- **Exact Rational Entropy Witness relative to a calibrated reference pair `(X0, X1)`**. -/
structure EntropyWitness (S : LYSystem) (X0 X1 X : S.State) (s : RatQ) where
  a : PosQ
  b : PosQ
  c : PosQ
  d : PosQ
  mass_bal : PosQ.eqv (PosQ.add (S.scaleOf X) (PosQ.add a b)) (PosQ.add c d)
  val_eq : RatQ.eqv s (RatQ.sub c.toRatQ a.toRatQ)
  adiab_eq : S.equiv (S.comp X (S.comp (S.scale a X1) (S.scale b X0)))
                     (S.comp (S.scale c X1) (S.scale d X0))

/-- **Strict Order Representation Theorem (finite-grid analogue of the Lieb–Yngvason entropy theorem over `Q`)**:
For any two equal-scale states `X, Y` with rational entropy witnesses `sX, sY` relative to
`X0 << X1`: `X <= Y <-> sX <= sY`. -/
theorem ly_entropy_represents_order (S : LYSystem) {X0 X1 X Y : S.State}
    (href : S.strictPrec X0 X1)
    (hm : PosQ.eqv (S.scaleOf X) (S.scaleOf Y))
    {sX sY : RatQ}
    (wX : S.EntropyWitness X0 X1 X sX)
    (wY : S.EntropyWitness X0 X1 Y sY) :
    S.prec X Y ↔ RatQ.le sX sY := by
  let a1 := wX.a; let b1 := wX.b; let c1 := wX.c; let d1 := wX.d
  let a2 := wY.a; let b2 := wY.b; let c2 := wY.c; let d2 := wY.d
  let A1 := PosQ.add c1 a2; let B1 := PosQ.add d1 b2
  let A2 := PosQ.add c2 a1; let B2 := PosQ.add d2 b1
  let Z := S.comp (S.comp (S.scale a1 X1) (S.scale b1 X0))
                  (S.comp (S.scale a2 X1) (S.scale b2 X0))
  have hXZ : S.equiv (S.comp X Z) (S.comp (S.scale A1 X1) (S.scale B1 X0)) := by
    have p1 := S.equiv_symm (S.comp_assoc X (S.comp (S.scale a1 X1) (S.scale b1 X0))
                                            (S.comp (S.scale a2 X1) (S.scale b2 X0)))
    have p2 := S.equiv_comp wX.adiab_eq (S.equiv_refl (S.comp (S.scale a2 X1) (S.scale b2 X0)))
    have p3 : S.equiv
        (S.comp (S.comp (S.scale c1 X1) (S.scale d1 X0)) (S.comp (S.scale a2 X1) (S.scale b2 X0)))
        (S.comp (S.scale A1 X1) (S.scale B1 X0)) := by
      have q1 := S.comp_assoc (S.scale c1 X1) (S.scale d1 X0) (S.comp (S.scale a2 X1) (S.scale b2 X0))
      have q2 := S.equiv_trans (S.equiv_symm (S.comp_assoc (S.scale d1 X0) (S.scale a2 X1) (S.scale b2 X0)))
        (S.equiv_trans (S.equiv_comp (S.comp_comm _ _) (S.equiv_refl _)) (S.comp_assoc _ _ _))
      have q4 := S.equiv_trans (S.equiv_trans q1 (S.equiv_comp (S.equiv_refl _) q2))
        (S.equiv_symm (S.comp_assoc (S.scale c1 X1) (S.scale a2 X1) _))
      exact S.equiv_trans q4 (S.equiv_comp (S.equiv_symm (S.A5_split c1 a2 X1))
                                           (S.equiv_symm (S.A5_split d1 b2 X0)))
    exact S.equiv_trans p1 (S.equiv_trans p2 p3)
  have hYZ : S.equiv (S.comp Y Z) (S.comp (S.scale A2 X1) (S.scale B2 X0)) := by
    have p0 := S.equiv_comp (S.equiv_refl Y) (S.comp_comm (S.comp (S.scale a1 X1) (S.scale b1 X0))
                                                          (S.comp (S.scale a2 X1) (S.scale b2 X0)))
    have p1 := S.equiv_symm (S.comp_assoc Y (S.comp (S.scale a2 X1) (S.scale b2 X0))
                                            (S.comp (S.scale a1 X1) (S.scale b1 X0)))
    have p2 := S.equiv_comp wY.adiab_eq (S.equiv_refl (S.comp (S.scale a1 X1) (S.scale b1 X0)))
    have p3 : S.equiv
        (S.comp (S.comp (S.scale c2 X1) (S.scale d2 X0)) (S.comp (S.scale a1 X1) (S.scale b1 X0)))
        (S.comp (S.scale A2 X1) (S.scale B2 X0)) := by
      have q1 := S.comp_assoc (S.scale c2 X1) (S.scale d2 X0) (S.comp (S.scale a1 X1) (S.scale b1 X0))
      have q2 := S.equiv_trans (S.equiv_symm (S.comp_assoc (S.scale d2 X0) (S.scale a1 X1) (S.scale b1 X0)))
        (S.equiv_trans (S.equiv_comp (S.comp_comm _ _) (S.equiv_refl _)) (S.comp_assoc _ _ _))
      have q4 := S.equiv_trans (S.equiv_trans q1 (S.equiv_comp (S.equiv_refl _) q2))
        (S.equiv_symm (S.comp_assoc (S.scale c2 X1) (S.scale a1 X1) _))
      exact S.equiv_trans q4 (S.equiv_comp (S.equiv_symm (S.A5_split c2 a1 X1))
                                           (S.equiv_symm (S.A5_split d2 b1 X0)))
    exact S.equiv_trans p0 (S.equiv_trans p1 (S.equiv_trans p2 p3))
  have hmass_AB : PosQ.eqv (PosQ.add A1 B1) (PosQ.add A2 B2) := by
    have hL : PosQ.eqv (PosQ.add A1 B1) (PosQ.add (PosQ.add c1 d1) (PosQ.add a2 b2)) :=
      PosQ.eqv_trans
        (PosQ.eqv_trans (PosQ.add_assoc_eqv c1 a2 (PosQ.add d1 b2))
          (PosQ.add_congr_eqv (PosQ.eqv_refl c1)
            (PosQ.eqv_trans (PosQ.eqv_symm (PosQ.add_assoc_eqv a2 d1 b2))
              (PosQ.eqv_trans (PosQ.add_congr_eqv (PosQ.add_comm_eqv a2 d1) (PosQ.eqv_refl b2))
                (PosQ.add_assoc_eqv d1 a2 b2)))))
        (PosQ.eqv_symm (PosQ.add_assoc_eqv c1 d1 (PosQ.add a2 b2)))
    have hR : PosQ.eqv (PosQ.add A2 B2) (PosQ.add (PosQ.add c2 d2) (PosQ.add a1 b1)) :=
      PosQ.eqv_trans
        (PosQ.eqv_trans (PosQ.add_assoc_eqv c2 a1 (PosQ.add d2 b1))
          (PosQ.add_congr_eqv (PosQ.eqv_refl c2)
            (PosQ.eqv_trans (PosQ.eqv_symm (PosQ.add_assoc_eqv a1 d2 b1))
              (PosQ.eqv_trans (PosQ.add_congr_eqv (PosQ.add_comm_eqv a1 d2) (PosQ.eqv_refl b1))
                (PosQ.add_assoc_eqv d2 a1 b1)))))
        (PosQ.eqv_symm (PosQ.add_assoc_eqv c2 d2 (PosQ.add a1 b1)))
    have hmid1 := PosQ.add_congr_eqv (PosQ.eqv_symm wX.mass_bal) (PosQ.eqv_refl (PosQ.add a2 b2))
    have hmid2 : PosQ.eqv (PosQ.add (PosQ.add (S.scaleOf X) (PosQ.add a1 b1)) (PosQ.add a2 b2))
        (PosQ.add (PosQ.add (S.scaleOf Y) (PosQ.add a2 b2)) (PosQ.add a1 b1)) :=
      PosQ.eqv_trans (PosQ.add_assoc_eqv (S.scaleOf X) (PosQ.add a1 b1) (PosQ.add a2 b2))
        (PosQ.eqv_trans (PosQ.add_congr_eqv hm (PosQ.add_comm_eqv (PosQ.add a1 b1) (PosQ.add a2 b2)))
          (PosQ.eqv_symm (PosQ.add_assoc_eqv (S.scaleOf Y) (PosQ.add a2 b2) (PosQ.add a1 b1))))
    have hmid3 := PosQ.add_congr_eqv wY.mass_bal (PosQ.eqv_refl (PosQ.add a1 b1))
    exact PosQ.eqv_trans hL (PosQ.eqv_trans hmid1 (PosQ.eqv_trans hmid2 (PosQ.eqv_trans hmid3 (PosQ.eqv_symm hR))))
  have hA_iff : PosQ.le A1 A2 ↔ RatQ.le sX sY := by
    have hA_rat : PosQ.le A1 A2 ↔ RatQ.le (RatQ.add c1.toRatQ a2.toRatQ) (RatQ.add c2.toRatQ a1.toRatQ) := by
      have h1 := RatQ.toRatQ_add_eqv c1 a2
      have h2 := RatQ.toRatQ_add_eqv c2 a1
      have hpos_iff : PosQ.le A1 A2 ↔ RatQ.le A1.toRatQ A2.toRatQ := by
        unfold PosQ.le PosQ.toRatQ RatQ.le
        constructor
        · intro h; have := Int.ofNat_le.mpr h; simpa [Int.natCast_mul] using this
        · intro h
          have : ((A1.num * A2.den : Nat) : Int) ≤ ((A2.num * A1.den : Nat) : Int) := by
            simpa [Int.natCast_mul] using h
          exact Int.ofNat_le.mp this
      rw [hpos_iff]
      exact ⟨fun h => RatQ.le_of_eqv_right (RatQ.eqv_symm h2) (RatQ.le_of_eqv_left (RatQ.eqv_symm h1) h),
             fun h => RatQ.le_of_eqv_right h2 (RatQ.le_of_eqv_left h1 h)⟩
    have hsub_iff : RatQ.le (RatQ.add c1.toRatQ a2.toRatQ) (RatQ.add c2.toRatQ a1.toRatQ) ↔
        RatQ.le (RatQ.sub c1.toRatQ a1.toRatQ) (RatQ.sub c2.toRatQ a2.toRatQ) := by
      unfold RatQ.le RatQ.sub RatQ.add RatQ.neg
      dsimp only
      simp only [Int.natCast_mul, Int.neg_mul]
      have hL1 :
          (c1.toRatQ.num * (a2.toRatQ.den : Int) + a2.toRatQ.num * (c1.toRatQ.den : Int)) *
            ((c2.toRatQ.den : Int) * (a1.toRatQ.den : Int)) -
          (c2.toRatQ.num * (a1.toRatQ.den : Int) + a1.toRatQ.num * (c2.toRatQ.den : Int)) *
            ((c1.toRatQ.den : Int) * (a2.toRatQ.den : Int)) =
          (c1.toRatQ.num * (a1.toRatQ.den : Int) + -(a1.toRatQ.num * (c1.toRatQ.den : Int))) *
            ((c2.toRatQ.den : Int) * (a2.toRatQ.den : Int)) -
          (c2.toRatQ.num * (a2.toRatQ.den : Int) + -(a2.toRatQ.num * (c2.toRatQ.den : Int))) *
            ((c1.toRatQ.den : Int) * (a1.toRatQ.den : Int)) := by
        rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
        simp only [Int.neg_mul]
        have t1 : c1.toRatQ.num * (a2.toRatQ.den : Int) * ((c2.toRatQ.den : Int) * (a1.toRatQ.den : Int)) =
            c1.toRatQ.num * (a1.toRatQ.den : Int) * ((c2.toRatQ.den : Int) * (a2.toRatQ.den : Int)) := by ac_rfl
        have t2 : a2.toRatQ.num * (c1.toRatQ.den : Int) * ((c2.toRatQ.den : Int) * (a1.toRatQ.den : Int)) =
            a2.toRatQ.num * (c2.toRatQ.den : Int) * ((c1.toRatQ.den : Int) * (a1.toRatQ.den : Int)) := by ac_rfl
        have t3 : c2.toRatQ.num * (a1.toRatQ.den : Int) * ((c1.toRatQ.den : Int) * (a2.toRatQ.den : Int)) =
            c2.toRatQ.num * (a2.toRatQ.den : Int) * ((c1.toRatQ.den : Int) * (a1.toRatQ.den : Int)) := by ac_rfl
        have t4 : a1.toRatQ.num * (c2.toRatQ.den : Int) * ((c1.toRatQ.den : Int) * (a2.toRatQ.den : Int)) =
            a1.toRatQ.num * (c1.toRatQ.den : Int) * ((c2.toRatQ.den : Int) * (a2.toRatQ.den : Int)) := by ac_rfl
        rw [t1, t2, t3, t4]; omega
      constructor <;> intro h <;> omega
    have hval_iff : RatQ.le (RatQ.sub c1.toRatQ a1.toRatQ) (RatQ.sub c2.toRatQ a2.toRatQ) ↔
        RatQ.le sX sY :=
      ⟨fun h => RatQ.le_of_eqv_right wY.val_eq (RatQ.le_of_eqv_left wX.val_eq h),
       fun h => RatQ.le_of_eqv_right (RatQ.eqv_symm wY.val_eq) (RatQ.le_of_eqv_left (RatQ.eqv_symm wX.val_eq) h)⟩
    exact Iff.trans hA_rat (Iff.trans hsub_iff hval_iff)
  have hXY_iff_Z : S.prec X Y ↔ S.prec (S.comp X Z) (S.comp Y Z) :=
    ⟨fun h => S.A3_comp X Y Z Z h (S.A1_refl Z), fun h => S.ly_cancellation h⟩
  have hZ_iff_AB : S.prec (S.comp X Z) (S.comp Y Z) ↔
      S.prec (S.comp (S.scale A1 X1) (S.scale B1 X0)) (S.comp (S.scale A2 X1) (S.scale B2 X0)) :=
    ⟨fun h => S.A2_trans _ _ _ hXZ.2 (S.A2_trans _ _ _ h hYZ.1),
     fun h => S.A2_trans _ _ _ hXZ.1 (S.A2_trans _ _ _ h hYZ.2)⟩
  exact Iff.trans hXY_iff_Z
    (Iff.trans hZ_iff_AB
      (Iff.trans (S.ly_ref_combination_le_iff href A1 B1 A2 B2 hmass_AB) hA_iff))

/-- **Uniqueness of Exact Rational Entropy**. -/
theorem ly_entropy_unique (S : LYSystem) {X0 X1 X : S.State}
    (href : S.strictPrec X0 X1)
    {s1 s2 : RatQ}
    (w1 : S.EntropyWitness X0 X1 X s1)
    (w2 : S.EntropyWitness X0 X1 X s2) :
    RatQ.eqv s1 s2 :=
  RatQ.le_antisymm_eqv
    ((S.ly_entropy_represents_order href (PosQ.eqv_refl _) w1 w2).mp (S.A1_refl X))
    ((S.ly_entropy_represents_order href (PosQ.eqv_refl _) w2 w1).mp (S.A1_refl X))

/-- **Strict Accessibility Representation**: `X << Y <-> sX < sY`. -/
theorem ly_entropy_represents_strict_order (S : LYSystem) {X0 X1 X Y : S.State}
    (href : S.strictPrec X0 X1)
    (hm : PosQ.eqv (S.scaleOf X) (S.scaleOf Y))
    {sX sY : RatQ}
    (wX : S.EntropyWitness X0 X1 X sX)
    (wY : S.EntropyWitness X0 X1 Y sY) :
    S.strictPrec X Y ↔ RatQ.lt sX sY := by
  unfold strictPrec
  rw [S.ly_entropy_represents_order href hm wX wY,
      S.ly_entropy_represents_order href (PosQ.eqv_symm hm) wY wX]
  constructor
  · intro ⟨_, hnot⟩
    cases RatQ.lt_or_ge sX sY with
    | inl h => exact h
    | inr h => exact False.elim (hnot h)
  · intro hlt; exact ⟨RatQ.le_of_lt hlt, RatQ.not_le_of_lt hlt⟩

/-- **Exact Additivity of Rational Entropy**: `S(X + Y) = S(X) + S(Y)`. -/
def ly_entropy_add (S : LYSystem) {X0 X1 X Y : S.State} {sX sY : RatQ}
    (wX : S.EntropyWitness X0 X1 X sX)
    (wY : S.EntropyWitness X0 X1 Y sY) :
    S.EntropyWitness X0 X1 (S.comp X Y) (RatQ.add sX sY) where
  a := PosQ.add wX.a wY.a
  b := PosQ.add wX.b wY.b
  c := PosQ.add wX.c wY.c
  d := PosQ.add wX.d wY.d
  mass_bal := by
    have h1 := PosQ.add_congr_eqv (S.scaleOf_comp X Y) (PosQ.eqv_refl (PosQ.add (PosQ.add wX.a wY.a) (PosQ.add wX.b wY.b)))
    have hswap : ∀ p q r u : PosQ,
        PosQ.eqv (PosQ.add (PosQ.add p q) (PosQ.add r u)) (PosQ.add (PosQ.add p r) (PosQ.add q u)) := by
      intro p q r u
      exact PosQ.eqv_trans
        (PosQ.eqv_trans (PosQ.add_assoc_eqv p q (PosQ.add r u))
          (PosQ.add_congr_eqv (PosQ.eqv_refl p)
            (PosQ.eqv_trans (PosQ.eqv_symm (PosQ.add_assoc_eqv q r u))
              (PosQ.eqv_trans (PosQ.add_congr_eqv (PosQ.add_comm_eqv q r) (PosQ.eqv_refl u))
                (PosQ.add_assoc_eqv r q u)))))
        (PosQ.eqv_symm (PosQ.add_assoc_eqv p r (PosQ.add q u)))
    exact PosQ.eqv_trans h1
      (PosQ.eqv_trans (PosQ.add_congr_eqv (PosQ.eqv_refl _) (hswap wX.a wY.a wX.b wY.b))
        (PosQ.eqv_trans (hswap (S.scaleOf X) (S.scaleOf Y) (PosQ.add wX.a wX.b) (PosQ.add wY.a wY.b))
          (PosQ.eqv_trans (PosQ.add_congr_eqv wX.mass_bal wY.mass_bal)
            (hswap wX.c wX.d wY.c wY.d))))
  val_eq := by
    have h1 := RatQ.add_congr_eqv wX.val_eq wY.val_eq
    have h2 : RatQ.eqv
        (RatQ.add (RatQ.sub wX.c.toRatQ wX.a.toRatQ) (RatQ.sub wY.c.toRatQ wY.a.toRatQ))
        (RatQ.sub (RatQ.add wX.c.toRatQ wY.c.toRatQ) (RatQ.add wX.a.toRatQ wY.a.toRatQ)) := by
      unfold RatQ.sub
      have p1 := RatQ.add_assoc_eqv wX.c.toRatQ (RatQ.neg wX.a.toRatQ) (RatQ.add wY.c.toRatQ (RatQ.neg wY.a.toRatQ))
      have p2 := RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.neg wX.a.toRatQ) wY.c.toRatQ (RatQ.neg wY.a.toRatQ)))
        (RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.add_comm_eqv _ _) (RatQ.eqv_refl _)) (RatQ.add_assoc_eqv _ _ _))
      have p3 : RatQ.eqv (RatQ.add (RatQ.neg wX.a.toRatQ) (RatQ.neg wY.a.toRatQ))
          (RatQ.neg (RatQ.add wX.a.toRatQ wY.a.toRatQ)) := by
        unfold RatQ.eqv RatQ.add RatQ.neg; dsimp only; simp only [Int.neg_mul, Int.neg_add]
      exact RatQ.eqv_trans
        (RatQ.eqv_trans p1 (RatQ.add_congr_eqv (RatQ.eqv_refl _) (RatQ.eqv_trans p2 (RatQ.add_congr_eqv (RatQ.eqv_refl _) p3))))
        (RatQ.eqv_symm (RatQ.add_assoc_eqv _ _ _))
    have h3 := RatQ.sub_congr_eqv (RatQ.eqv_symm (RatQ.toRatQ_add_eqv wX.c wY.c))
                                  (RatQ.eqv_symm (RatQ.toRatQ_add_eqv wX.a wY.a))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)
  adiab_eq := by
    have cswap : ∀ P Q R U : S.State,
        S.equiv (S.comp (S.comp P Q) (S.comp R U)) (S.comp (S.comp P R) (S.comp Q U)) := by
      intro P Q R U
      exact S.equiv_trans
        (S.equiv_trans (S.comp_assoc P Q (S.comp R U))
          (S.equiv_comp (S.equiv_refl P)
            (S.equiv_trans (S.equiv_symm (S.comp_assoc Q R U))
              (S.equiv_trans (S.equiv_comp (S.comp_comm Q R) (S.equiv_refl U)) (S.comp_assoc R Q U)))))
        (S.equiv_symm (S.comp_assoc P R (S.comp Q U)))
    have split_ab := S.equiv_trans (S.equiv_comp (S.A5_split wX.a wY.a X1) (S.A5_split wX.b wY.b X0))
      (cswap (S.scale wX.a X1) (S.scale wY.a X1) (S.scale wX.b X0) (S.scale wY.b X0))
    have swap_XY := cswap X Y (S.comp (S.scale wX.a X1) (S.scale wX.b X0))
                              (S.comp (S.scale wY.a X1) (S.scale wY.b X0))
    have join_cd := S.equiv_trans
      (cswap (S.scale wX.c X1) (S.scale wX.d X0) (S.scale wY.c X1) (S.scale wY.d X0))
      (S.equiv_comp (S.equiv_symm (S.A5_split wX.c wY.c X1)) (S.equiv_symm (S.A5_split wX.d wY.d X0)))
    exact S.equiv_trans (S.equiv_comp (S.equiv_refl _) split_ab)
      (S.equiv_trans swap_XY (S.equiv_trans (S.equiv_comp wX.adiab_eq wY.adiab_eq) join_cd))

/-- **Exact Scaling Covariance of Rational Entropy**: `S(t * X) = t * S(X)`. -/
def ly_entropy_scale (S : LYSystem) (t : PosQ) {X0 X1 X : S.State} {sX : RatQ}
    (wX : S.EntropyWitness X0 X1 X sX) :
    S.EntropyWitness X0 X1 (S.scale t X) (RatQ.mulPos sX t) where
  a := PosQ.mul t wX.a
  b := PosQ.mul t wX.b
  c := PosQ.mul t wX.c
  d := PosQ.mul t wX.d
  mass_bal := by
    have h1 := PosQ.add_congr_eqv (S.scaleOf_scale t X) (PosQ.eqv_symm (PosQ.mul_add_eqv t wX.a wX.b))
    have h2 := PosQ.eqv_symm (PosQ.mul_add_eqv t (S.scaleOf X) (PosQ.add wX.a wX.b))
    have h3 : PosQ.eqv (PosQ.mul t (PosQ.add (S.scaleOf X) (PosQ.add wX.a wX.b)))
        (PosQ.mul t (PosQ.add wX.c wX.d)) := by
      have hm := wX.mass_bal
      unfold PosQ.eqv PosQ.mul at *
      calc
        t.num * (PosQ.add (S.scaleOf X) (PosQ.add wX.a wX.b)).num * (t.den * (PosQ.add wX.c wX.d).den)
            = (t.num * t.den) * ((PosQ.add (S.scaleOf X) (PosQ.add wX.a wX.b)).num * (PosQ.add wX.c wX.d).den) := by ac_rfl
        _ = (t.num * t.den) * ((PosQ.add wX.c wX.d).num * (PosQ.add (S.scaleOf X) (PosQ.add wX.a wX.b)).den) := by rw [hm]
        _ = t.num * (PosQ.add wX.c wX.d).num * (t.den * (PosQ.add (S.scaleOf X) (PosQ.add wX.a wX.b)).den) := by ac_rfl
    exact PosQ.eqv_trans h1 (PosQ.eqv_trans h2 (PosQ.eqv_trans h3 (PosQ.mul_add_eqv t wX.c wX.d)))
  val_eq := by
    have h1 : RatQ.eqv (RatQ.mulPos sX t) (RatQ.mulPos (RatQ.sub wX.c.toRatQ wX.a.toRatQ) t) :=
      RatQ.mul_congr_eqv wX.val_eq (RatQ.eqv_refl t.toRatQ)
    have h2 : RatQ.eqv (RatQ.mulPos (RatQ.sub wX.c.toRatQ wX.a.toRatQ) t)
        (RatQ.sub (RatQ.mulPos wX.c.toRatQ t) (RatQ.mulPos wX.a.toRatQ t)) :=
      RatQ.eqv_trans (RatQ.add_mulPos_eqv wX.c.toRatQ (RatQ.neg wX.a.toRatQ) t)
        (RatQ.add_congr_eqv (RatQ.eqv_refl _) (RatQ.neg_mulPos_eqv wX.a.toRatQ t))
    have h3 := RatQ.eqv_trans (RatQ.mul_comm_eqv wX.c.toRatQ t.toRatQ) (RatQ.eqv_symm (RatQ.toRatQ_mul_eqv t wX.c))
    have h4 := RatQ.eqv_trans (RatQ.mul_comm_eqv wX.a.toRatQ t.toRatQ) (RatQ.eqv_symm (RatQ.toRatQ_mul_eqv t wX.a))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.sub_congr_eqv h3 h4))
  adiab_eq := by
    have hsc := S.equiv_scale t wX.adiab_eq
    have hL := S.equiv_trans
      (S.equiv_comp (S.equiv_refl (S.scale t X))
        (S.equiv_trans (S.equiv_comp (S.scale_mul t wX.a X1) (S.scale_mul t wX.b X0))
          (S.equiv_symm (S.scale_comp t (S.scale wX.a X1) (S.scale wX.b X0)))))
      (S.equiv_symm (S.scale_comp t X _))
    have hR := S.equiv_trans (S.scale_comp t (S.scale wX.c X1) (S.scale wX.d X0))
      (S.equiv_comp (S.equiv_symm (S.scale_mul t wX.c X1)) (S.equiv_symm (S.scale_mul t wX.d X0)))
    exact S.equiv_trans hL (S.equiv_trans hsc hR)

/-- Reference normalization: `S(X0) = 0`. -/
def ly_entropy_ref_zero (S : LYSystem) (X0 X1 : S.State)
    (hm0 : PosQ.eqv (S.scaleOf X0) PosQ.one) :
    S.EntropyWitness X0 X1 X0 RatQ.zero where
  a := PosQ.one
  b := PosQ.one
  c := PosQ.one
  d := PosQ.two
  mass_bal := PosQ.eqv_trans (PosQ.add_congr_eqv hm0 (PosQ.eqv_refl _))
    (by unfold PosQ.eqv PosQ.add PosQ.one PosQ.two; rfl)
  val_eq := by unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg RatQ.zero PosQ.one PosQ.toRatQ; rfl
  adiab_eq := by
    have p1 := S.equiv_symm (S.comp_assoc X0 (S.scale PosQ.one X1) (S.scale PosQ.one X0))
    have p2 := S.equiv_comp (S.comp_comm X0 (S.scale PosQ.one X1)) (S.equiv_refl (S.scale PosQ.one X0))
    have p3 := S.comp_assoc (S.scale PosQ.one X1) X0 (S.scale PosQ.one X0)
    have p4 := S.equiv_comp (S.equiv_refl (S.scale PosQ.one X1))
      (S.equiv_trans (S.equiv_comp (S.equiv_symm (S.scale_one X0)) (S.equiv_refl (S.scale PosQ.one X0)))
        (S.equiv_trans (S.equiv_symm (S.A5_split PosQ.one PosQ.one X0))
          (S.scale_congr (PosQ.add PosQ.one PosQ.one) PosQ.two X0 (by unfold PosQ.eqv PosQ.add PosQ.one PosQ.two; rfl))))
    exact S.equiv_trans p1 (S.equiv_trans p2 (S.equiv_trans p3 p4))

/-- Reference normalization: `S(X1) = 1`. -/
def ly_entropy_ref_one (S : LYSystem) (X0 X1 : S.State)
    (hm1 : PosQ.eqv (S.scaleOf X1) PosQ.one) :
    S.EntropyWitness X0 X1 X1 RatQ.one where
  a := PosQ.one
  b := PosQ.one
  c := PosQ.two
  d := PosQ.one
  mass_bal := PosQ.eqv_trans (PosQ.add_congr_eqv hm1 (PosQ.eqv_refl _))
    (by unfold PosQ.eqv PosQ.add PosQ.one PosQ.two; rfl)
  val_eq := by unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg RatQ.one PosQ.one PosQ.two PosQ.toRatQ; rfl
  adiab_eq := by
    have p1 := S.equiv_symm (S.comp_assoc X1 (S.scale PosQ.one X1) (S.scale PosQ.one X0))
    have p2 := S.equiv_comp
      (S.equiv_trans (S.equiv_comp (S.equiv_symm (S.scale_one X1)) (S.equiv_refl (S.scale PosQ.one X1)))
        (S.equiv_trans (S.equiv_symm (S.A5_split PosQ.one PosQ.one X1))
          (S.scale_congr (PosQ.add PosQ.one PosQ.one) PosQ.two X1 (by unfold PosQ.eqv PosQ.add PosQ.one PosQ.two; rfl))))
      (S.equiv_refl (S.scale PosQ.one X0))
    exact S.equiv_trans p1 p2

/-- **Canonical Lever Embedding (`0 < lambda < 1`)**. -/
def ly_lever_to_entropy_witness (S : LYSystem) {X0 X1 X : S.State}
    (hmX : PosQ.eqv (S.scaleOf X) PosQ.one)
    (lam : PosQ) (hlam : PosQ.lt lam PosQ.one)
    (hlev : S.equiv (S.comp (S.scale (PosQ.subPos PosQ.one lam hlam) X0) (S.scale lam X1)) X) :
    S.EntropyWitness X0 X1 X lam.toRatQ where
  a := PosQ.one
  b := PosQ.one
  c := PosQ.add PosQ.one lam
  d := PosQ.add PosQ.one (PosQ.subPos PosQ.one lam hlam)
  mass_bal := by
    have hsum1 := PosQ.subPos_add_eqv hlam
    have hR : PosQ.eqv
        (PosQ.add (PosQ.add PosQ.one lam) (PosQ.add PosQ.one (PosQ.subPos PosQ.one lam hlam)))
        (PosQ.add (PosQ.add PosQ.one PosQ.one) (PosQ.add lam (PosQ.subPos PosQ.one lam hlam))) :=
      PosQ.eqv_trans
        (PosQ.eqv_trans (PosQ.add_assoc_eqv PosQ.one lam _)
          (PosQ.add_congr_eqv (PosQ.eqv_refl PosQ.one)
            (PosQ.eqv_trans (PosQ.eqv_symm (PosQ.add_assoc_eqv lam PosQ.one _))
              (PosQ.eqv_trans (PosQ.add_congr_eqv (PosQ.add_comm_eqv lam PosQ.one) (PosQ.eqv_refl _))
                (PosQ.add_assoc_eqv PosQ.one lam _)))))
        (PosQ.eqv_symm (PosQ.add_assoc_eqv PosQ.one PosQ.one _))
    have hR2 := PosQ.eqv_trans (PosQ.add_congr_eqv (PosQ.eqv_refl _) hsum1)
      (PosQ.add_comm_eqv (PosQ.add PosQ.one PosQ.one) PosQ.one)
    exact PosQ.eqv_trans (PosQ.add_congr_eqv hmX (PosQ.eqv_refl _))
      (PosQ.eqv_symm (PosQ.eqv_trans hR hR2))
  val_eq := by
    unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg PosQ.add PosQ.one PosQ.toRatQ
    dsimp only
    simp only [Int.natCast_add, Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.neg_mul]
    rw [Int.add_mul, Int.add_mul]
    simp only [Int.neg_mul]
    omega
  adiab_eq := by
    let oml := PosQ.subPos PosQ.one lam hlam
    have p1 := S.equiv_comp (S.equiv_symm hlev) (S.equiv_refl (S.comp (S.scale PosQ.one X1) (S.scale PosQ.one X0)))
    have p2 := S.equiv_comp (S.comp_comm (S.scale oml X0) (S.scale lam X1))
      (S.equiv_refl (S.comp (S.scale PosQ.one X1) (S.scale PosQ.one X0)))
    have p3 := S.comp_comm (S.comp (S.scale lam X1) (S.scale oml X0))
      (S.comp (S.scale PosQ.one X1) (S.scale PosQ.one X0))
    have p4 : S.equiv
        (S.comp (S.comp (S.scale PosQ.one X1) (S.scale PosQ.one X0))
                (S.comp (S.scale lam X1) (S.scale oml X0)))
        (S.comp (S.scale (PosQ.add PosQ.one lam) X1) (S.scale (PosQ.add PosQ.one oml) X0)) := by
      have q1 := S.comp_assoc (S.scale PosQ.one X1) (S.scale PosQ.one X0) (S.comp (S.scale lam X1) (S.scale oml X0))
      have q2 := S.equiv_trans (S.equiv_symm (S.comp_assoc (S.scale PosQ.one X0) (S.scale lam X1) (S.scale oml X0)))
        (S.equiv_trans (S.equiv_comp (S.comp_comm _ _) (S.equiv_refl _)) (S.comp_assoc _ _ _))
      exact S.equiv_trans
        (S.equiv_trans (S.equiv_trans q1 (S.equiv_comp (S.equiv_refl _) q2))
          (S.equiv_symm (S.comp_assoc _ _ _)))
        (S.equiv_comp (S.equiv_symm (S.A5_split PosQ.one lam X1))
                      (S.equiv_symm (S.A5_split PosQ.one oml X0)))
    exact S.equiv_trans p1 (S.equiv_trans p2 (S.equiv_trans p3 p4))

/-- **Uniqueness of the Canonical Lever Coordinate `lambda in (0, 1) cap Q`**. -/
theorem ly_canonical_lever_unique (S : LYSystem) {X0 X1 X : S.State}
    (href : S.strictPrec X0 X1)
    (hmX : PosQ.eqv (S.scaleOf X) PosQ.one)
    (lam1 lam2 : PosQ) (h1 : PosQ.lt lam1 PosQ.one) (h2 : PosQ.lt lam2 PosQ.one)
    (hlev1 : S.equiv (S.comp (S.scale (PosQ.subPos PosQ.one lam1 h1) X0) (S.scale lam1 X1)) X)
    (hlev2 : S.equiv (S.comp (S.scale (PosQ.subPos PosQ.one lam2 h2) X0) (S.scale lam2 X1)) X) :
    PosQ.eqv lam1 lam2 :=
  (PosQ.eqv_iff_toRatQ_eqv lam1 lam2).mpr
    (S.ly_entropy_unique href
      (S.ly_lever_to_entropy_witness hmX lam1 h1 hlev1)
      (S.ly_lever_to_entropy_witness hmX lam2 h2 hlev2))

/-- **Exact Affine Uniqueness under Change of Reference Pair `(X0, X1) -> (Y0, Y1)`**:
`s == (s1 - s0) * s' + m * s0`. -/
theorem ly_affine_uniqueness_under_ref_change (S : LYSystem) {X0 X1 Y0 Y1 X : S.State}
    (hrefX : S.strictPrec X0 X1)
    (hmY0 : PosQ.eqv (S.scaleOf Y0) PosQ.one)
    (hmY1 : PosQ.eqv (S.scaleOf Y1) PosQ.one)
    {s0 s1 s s' : RatQ}
    (wY0 : S.EntropyWitness X0 X1 Y0 s0)
    (wY1 : S.EntropyWitness X0 X1 Y1 s1)
    (wX_in_X : S.EntropyWitness X0 X1 X s)
    (wX_in_Y : S.EntropyWitness Y0 Y1 X s') :
    RatQ.eqv s (RatQ.add (RatQ.mul (RatQ.sub s1 s0) s') (RatQ.mulPos s0 (S.scaleOf X))) := by
  let a := wX_in_Y.a; let b := wX_in_Y.b; let c := wX_in_Y.c; let d := wX_in_Y.d
  let m := S.scaleOf X
  have wLHS := S.ly_entropy_add wX_in_X (S.ly_entropy_add (S.ly_entropy_scale a wY1) (S.ly_entropy_scale b wY0))
  have wRHS := S.ly_entropy_add (S.ly_entropy_scale c wY1) (S.ly_entropy_scale d wY0)
  have hmul_unit : ∀ (u : PosQ) (Y : S.State), PosQ.eqv (S.scaleOf Y) PosQ.one →
      PosQ.eqv (S.scaleOf (S.scale u Y)) u := by
    intro u Y hmY
    have hsc := S.scaleOf_scale u Y
    have h1 : PosQ.eqv (PosQ.mul u (S.scaleOf Y)) u := by
      dsimp only [PosQ.eqv, PosQ.mul, PosQ.one] at *
      have hY : (S.scaleOf Y).num = (S.scaleOf Y).den := by simpa [Nat.mul_one, Nat.one_mul] using hmY
      rw [hY]; ac_rfl
    exact PosQ.eqv_trans hsc h1
  have hscale_eq : PosQ.eqv
      (S.scaleOf (S.comp X (S.comp (S.scale a Y1) (S.scale b Y0))))
      (S.scaleOf (S.comp (S.scale c Y1) (S.scale d Y0))) := by
    have hL := PosQ.eqv_trans (S.scaleOf_comp X _)
      (PosQ.add_congr_eqv (PosQ.eqv_refl m)
        (PosQ.eqv_trans (S.scaleOf_comp _ _) (PosQ.add_congr_eqv (hmul_unit a Y1 hmY1) (hmul_unit b Y0 hmY0))))
    have hR := PosQ.eqv_trans (S.scaleOf_comp _ _)
      (PosQ.add_congr_eqv (hmul_unit c Y1 hmY1) (hmul_unit d Y0 hmY0))
    exact PosQ.eqv_trans hL (PosQ.eqv_trans wX_in_Y.mass_bal (PosQ.eqv_symm hR))
  have hent_eq : RatQ.eqv (RatQ.add s (RatQ.add (RatQ.mulPos s1 a) (RatQ.mulPos s0 b)))
                          (RatQ.add (RatQ.mulPos s1 c) (RatQ.mulPos s0 d)) :=
    RatQ.le_antisymm_eqv
      ((S.ly_entropy_represents_order hrefX hscale_eq wLHS wRHS).mp wX_in_Y.adiab_eq.1)
      ((S.ly_entropy_represents_order hrefX (PosQ.eqv_symm hscale_eq) wRHS wLHS).mp wX_in_Y.adiab_eq.2)
  have hadd_cancel : ∀ x y z : RatQ, RatQ.eqv (RatQ.add x z) (RatQ.add y z) → RatQ.eqv x y := by
    intro x y z h
    unfold RatQ.eqv RatQ.add at h; simp only [Int.natCast_mul] at h
    have hL : (x.num * (z.den : Int) + z.num * (x.den : Int)) * ((y.den : Int) * (z.den : Int)) =
        (x.num * (y.den : Int)) * ((z.den : Int) * (z.den : Int)) +
        (z.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int)) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    have hR : (y.num * (z.den : Int) + z.num * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) =
        (y.num * (x.den : Int)) * ((z.den : Int) * (z.den : Int)) +
        (z.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int)) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    rw [hL, hR] at h
    have hcan : (x.num * (y.den : Int)) * ((z.den : Int) * (z.den : Int)) =
        (y.num * (x.den : Int)) * ((z.den : Int) * (z.den : Int)) := by omega
    have hzp : (z.den : Int) * (z.den : Int) ≠ 0 :=
      Int.ne_of_gt (Int.mul_pos (RatQ.den_pos_int z) (RatQ.den_pos_int z))
    exact Int.eq_of_mul_eq_mul_right hzp hcan
  have hrepl_s' := RatQ.add_congr_eqv (RatQ.mul_congr_eqv (RatQ.eqv_refl (RatQ.sub s1 s0)) wX_in_Y.val_eq) (RatQ.eqv_refl (RatQ.mulPos s0 m))
  have mul_sub_r : ∀ x u v : RatQ,
      RatQ.eqv (RatQ.mul x (RatQ.sub u v)) (RatQ.sub (RatQ.mul x u) (RatQ.mul x v)) := by
    intro x u v
    unfold RatQ.eqv RatQ.mul RatQ.sub RatQ.add RatQ.neg
    dsimp only
    simp only [Int.natCast_mul, Int.neg_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    simp only [Int.mul_neg, Int.neg_mul]
    congr 1
    · ac_rfl
    · congr 1; ac_rfl
  have mul_sub_l : ∀ x y u : RatQ,
      RatQ.eqv (RatQ.mul (RatQ.sub x y) u) (RatQ.sub (RatQ.mul x u) (RatQ.mul y u)) := fun x y u =>
    RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.sub x y) u)
      (RatQ.eqv_trans (mul_sub_r u x y)
        (RatQ.sub_congr_eqv (RatQ.mul_comm_eqv u x) (RatQ.mul_comm_eqv u y)))
  have hpart_s1 : RatQ.eqv
      (RatQ.add (RatQ.mul s1 (RatQ.sub c.toRatQ a.toRatQ)) (RatQ.mulPos s1 a))
      (RatQ.mulPos s1 c) := by
    have p1 := RatQ.add_congr_eqv (mul_sub_r s1 c.toRatQ a.toRatQ) (RatQ.eqv_refl (RatQ.mulPos s1 a))
    have p2 : RatQ.eqv (RatQ.add (RatQ.sub (RatQ.mul s1 c.toRatQ) (RatQ.mul s1 a.toRatQ)) (RatQ.mul s1 a.toRatQ))
        (RatQ.mul s1 c.toRatQ) :=
      RatQ.eqv_trans (RatQ.add_assoc_eqv _ _ _)
        (RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.eqv_refl _)
          (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (RatQ.add_neg_eqv _)))
          (RatQ.add_zero_eqv _))
    exact RatQ.eqv_trans p1 p2
  have hmb_sub : RatQ.eqv
      (RatQ.add (RatQ.neg (RatQ.sub c.toRatQ a.toRatQ)) (RatQ.add m.toRatQ b.toRatQ))
      d.toRatQ := by
    apply hadd_cancel _ _ c.toRatQ
    have h1 : RatQ.eqv (RatQ.add (RatQ.neg (RatQ.sub c.toRatQ a.toRatQ)) c.toRatQ) a.toRatQ := by
      have hneg_sub : RatQ.eqv (RatQ.neg (RatQ.sub c.toRatQ a.toRatQ)) (RatQ.sub a.toRatQ c.toRatQ) := by
        unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg
        dsimp only
        simp only [Int.natCast_mul, Int.neg_mul, Int.neg_add, Int.neg_neg]
        rw [Int.add_comm (-(c.toRatQ.num * (a.toRatQ.den : Int))) (a.toRatQ.num * (c.toRatQ.den : Int))]
        rw [Int.mul_comm (a.toRatQ.den : Int) (c.toRatQ.den : Int)]
      have p1 := RatQ.add_congr_eqv hneg_sub (RatQ.eqv_refl c.toRatQ)
      have p2 : RatQ.eqv (RatQ.add (RatQ.sub a.toRatQ c.toRatQ) c.toRatQ) a.toRatQ :=
        RatQ.eqv_trans (RatQ.add_assoc_eqv _ _ _)
          (RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.eqv_refl _)
            (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (RatQ.add_neg_eqv _)))
            (RatQ.add_zero_eqv _))
      exact RatQ.eqv_trans p1 p2
    have h2 : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.neg (RatQ.sub c.toRatQ a.toRatQ)) (RatQ.add m.toRatQ b.toRatQ)) c.toRatQ)
        (RatQ.add m.toRatQ (RatQ.add a.toRatQ b.toRatQ)) := by
      have p1 := RatQ.add_assoc_eqv (RatQ.neg (RatQ.sub c.toRatQ a.toRatQ)) (RatQ.add m.toRatQ b.toRatQ) c.toRatQ
      have p2 := RatQ.add_congr_eqv (RatQ.eqv_refl (RatQ.neg (RatQ.sub c.toRatQ a.toRatQ)))
        (RatQ.add_comm_eqv (RatQ.add m.toRatQ b.toRatQ) c.toRatQ)
      have p3 := RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.neg (RatQ.sub c.toRatQ a.toRatQ)) c.toRatQ (RatQ.add m.toRatQ b.toRatQ))
      have p4 := RatQ.add_congr_eqv h1 (RatQ.eqv_refl (RatQ.add m.toRatQ b.toRatQ))
      have p5 := RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc_eqv a.toRatQ m.toRatQ b.toRatQ))
        (RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.add_comm_eqv a.toRatQ m.toRatQ) (RatQ.eqv_refl b.toRatQ))
          (RatQ.add_assoc_eqv m.toRatQ a.toRatQ b.toRatQ))
      exact RatQ.eqv_trans p1 (RatQ.eqv_trans p2 (RatQ.eqv_trans p3 (RatQ.eqv_trans p4 p5)))
    have h3 : RatQ.eqv (RatQ.add m.toRatQ (RatQ.add a.toRatQ b.toRatQ)) (RatQ.add d.toRatQ c.toRatQ) :=
      RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.eqv_refl m.toRatQ) (RatQ.eqv_symm (RatQ.toRatQ_add_eqv a b)))
        (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.toRatQ_add_eqv m (PosQ.add a b)))
          (RatQ.eqv_trans ((PosQ.eqv_iff_toRatQ_eqv _ _).mp wX_in_Y.mass_bal)
            (RatQ.eqv_trans (RatQ.toRatQ_add_eqv c d) (RatQ.add_comm_eqv c.toRatQ d.toRatQ))))
    exact RatQ.eqv_trans h2 h3
  have hpart_s0 : RatQ.eqv
      (RatQ.add (RatQ.add (RatQ.neg (RatQ.mul s0 (RatQ.sub c.toRatQ a.toRatQ))) (RatQ.mulPos s0 m))
                (RatQ.mulPos s0 b))
      (RatQ.mulPos s0 d) := by
    have mul_add_r : ∀ x u v : RatQ,
        RatQ.eqv (RatQ.mul x (RatQ.add u v)) (RatQ.add (RatQ.mul x u) (RatQ.mul x v)) := by
      intro x u v
      have h1 : RatQ.eqv (RatQ.mul x (RatQ.add u v)) (RatQ.mul x (RatQ.sub u (RatQ.neg v))) :=
        RatQ.mul_congr_eqv (RatQ.eqv_refl x)
          (by unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg; simp only [Int.neg_neg])
      have h3 : RatQ.eqv (RatQ.sub (RatQ.mul x u) (RatQ.mul x (RatQ.neg v)))
          (RatQ.add (RatQ.mul x u) (RatQ.mul x v)) := by
        unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg RatQ.mul; simp only [Int.mul_neg, Int.neg_neg]
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans (mul_sub_r x u (RatQ.neg v)) h3)
    have hneg_mul : RatQ.eqv (RatQ.neg (RatQ.mul s0 (RatQ.sub c.toRatQ a.toRatQ)))
        (RatQ.mul s0 (RatQ.neg (RatQ.sub c.toRatQ a.toRatQ))) := by
      unfold RatQ.eqv RatQ.neg RatQ.mul; simp only [Int.mul_neg]
    exact RatQ.eqv_trans (RatQ.add_assoc_eqv _ (RatQ.mulPos s0 m) (RatQ.mulPos s0 b))
      (RatQ.eqv_trans (RatQ.add_congr_eqv hneg_mul (RatQ.eqv_symm (mul_add_r s0 m.toRatQ b.toRatQ)))
        (RatQ.eqv_trans (RatQ.eqv_symm (mul_add_r s0 _ _))
          (RatQ.mul_congr_eqv (RatQ.eqv_refl s0) hmb_sub)))
  have hRHS_plus : RatQ.eqv
      (RatQ.add (RatQ.add (RatQ.mul (RatQ.sub s1 s0) (RatQ.sub c.toRatQ a.toRatQ)) (RatQ.mulPos s0 m))
                (RatQ.add (RatQ.mulPos s1 a) (RatQ.mulPos s0 b)))
      (RatQ.add (RatQ.mulPos s1 c) (RatQ.mulPos s0 d)) := by
    let u1 := RatQ.mul s1 (RatQ.sub c.toRatQ a.toRatQ)
    let u2 := RatQ.neg (RatQ.mul s0 (RatQ.sub c.toRatQ a.toRatQ))
    let u3 := RatQ.mulPos s0 m
    let u4 := RatQ.mulPos s1 a
    let u5 := RatQ.mulPos s0 b
    have hsplit := RatQ.add_congr_eqv
      (RatQ.add_congr_eqv (mul_sub_l s1 s0 (RatQ.sub c.toRatQ a.toRatQ)) (RatQ.eqv_refl u3))
      (RatQ.eqv_refl (RatQ.add u4 u5))
    have hrearr : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.add u1 u2) u3) (RatQ.add u4 u5))
        (RatQ.add (RatQ.add u1 u4) (RatQ.add (RatQ.add u2 u3) u5)) :=
      RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.add_assoc_eqv u1 u2 u3) (RatQ.eqv_refl (RatQ.add u4 u5)))
        (RatQ.eqv_trans (RatQ.add_assoc_eqv u1 (RatQ.add u2 u3) (RatQ.add u4 u5))
          (RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.eqv_refl u1)
            (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.add u2 u3) u4 u5))
              (RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.add_comm_eqv (RatQ.add u2 u3) u4) (RatQ.eqv_refl u5))
                (RatQ.add_assoc_eqv u4 (RatQ.add u2 u3) u5))))
            (RatQ.eqv_symm (RatQ.add_assoc_eqv u1 u4 (RatQ.add (RatQ.add u2 u3) u5)))))
    exact RatQ.eqv_trans hsplit (RatQ.eqv_trans hrearr (RatQ.add_congr_eqv hpart_s1 hpart_s0))
  apply hadd_cancel _ _ (RatQ.add (RatQ.mulPos s1 a) (RatQ.mulPos s0 b))
  exact RatQ.eqv_trans hent_eq (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.add_congr_eqv hrepl_s' (RatQ.eqv_refl _)) hRHS_plus))

end LYSystem

/-! ## Section 6: Concrete Verified Witnesses & Honest Boundary -/

namespace Witnesses

def tH400 : PosQ := PosQ.ofNatPos 400 (by omega)
def tC300 : PosQ := PosQ.ofNatPos 300 (by omega)

theorem tC300_lt_tH400 : PosQ.lt tC300 tH400 := by
  dsimp only [PosQ.lt, tC300, tH400, PosQ.ofNatPos]; omega

/-- Exact Carnot efficiency at `(T_H = 400, T_C = 300)` equals `1/4`. -/
theorem carnot_400_300_efficiency_one_quarter :
    let e := TwoResCycle.unitCarnotEngine tH400 tC300
    RatQ.eqv (RatQ.divPos e.work tH400) ⟨1, 4, by omega⟩ := by
  unfold TwoResCycle.unitCarnotEngine TwoResCycle.work tH400 tC300 PosQ.ofNatPos PosQ.toRatQ
    RatQ.eqv RatQ.divPos RatQ.sub RatQ.add RatQ.neg
  rfl

def superCarnotEngine : TwoResCycle := ⟨RatQ.ofInt 400, RatQ.ofInt 280⟩

theorem superCarnot_violates_ceiling :
    TwoResCycle.ViolatesCarnotCeiling tH400 tC300 superCarnotEngine := by
  dsimp only [TwoResCycle.ViolatesCarnotCeiling, superCarnotEngine, tH400, tC300,
    PosQ.ofNatPos, RatQ.lt, RatQ.mulPos, RatQ.ofInt]
  omega

/-- Explicit reduced integer-cycle Kelvin-Planck PMM2 witness:
`15` cycles of `(400, 280)` composed with `14` cycles of Carnot refrigerator `(-400, -300)`
satisfies `TwoResCycle.IsStrictHotKPViolator` (`Q_C_net = 0`, `W_net = 400 > 0`). -/
theorem superCarnot_15_14_kp_witness :
    TwoResCycle.IsStrictHotKPViolator
      (TwoResCycle.compose
        (TwoResCycle.scalePos (PosQ.ofNatPos 15 (by omega)) superCarnotEngine)
        (TwoResCycle.scalePos (PosQ.ofNatPos 14 (by omega)) (TwoResCycle.unitCarnotRefrig tH400 tC300))) := by
  unfold TwoResCycle.IsStrictHotKPViolator TwoResCycle.compose TwoResCycle.scalePos
    TwoResCycle.unitCarnotRefrig TwoResCycle.reverse TwoResCycle.unitCarnotEngine
    TwoResCycle.work superCarnotEngine tH400 tC300 PosQ.ofNatPos PosQ.toRatQ
    RatQ.eqv RatQ.lt RatQ.sub RatQ.add RatQ.mulPos RatQ.neg RatQ.ofInt RatQ.zero
  exact ⟨by decide, by decide⟩

/-- Explicit reduced integer-cycle Clausius violator witness:
`5` cycles of `(400, 280)` composed with `6` cycles of Carnot refrigerator `(-400, -300)`
satisfies `TwoResCycle.IsStrictClausiusViolator` (`W_net = 0`, `Q_H_net = -400 < 0`). -/
theorem superCarnot_5_6_clausius_witness :
    TwoResCycle.IsStrictClausiusViolator
      (TwoResCycle.compose
        (TwoResCycle.scalePos (PosQ.ofNatPos 5 (by omega)) superCarnotEngine)
        (TwoResCycle.scalePos (PosQ.ofNatPos 6 (by omega)) (TwoResCycle.unitCarnotRefrig tH400 tC300))) := by
  unfold TwoResCycle.IsStrictClausiusViolator TwoResCycle.compose TwoResCycle.scalePos
    TwoResCycle.unitCarnotRefrig TwoResCycle.reverse TwoResCycle.unitCarnotEngine
    TwoResCycle.work superCarnotEngine tH400 tC300 PosQ.ofNatPos PosQ.toRatQ
    RatQ.eqv RatQ.lt RatQ.sub RatQ.add RatQ.mulPos RatQ.neg RatQ.ofInt RatQ.zero
  exact ⟨by decide, by decide⟩

theorem three_reservoir_cycle_witnesses :
    MultiResCycle.clearedIntClausiusSum [(600, 600), (-150, 300), (-100, 200)] = 0 ∧
    MultiResCycle.clearedIntClausiusSum [(600, 600), (-150, 300), (-200, 200)] < 0 ∧
    0 < MultiResCycle.clearedIntClausiusSum [(600, 600), (0, 300), (-100, 200)] := by
  decide

theorem three_reservoir_violator_kp_work_200 :
    let m : MultiResCycle :=
      [⟨RatQ.ofInt 600, PosQ.ofNatPos 600 (by omega)⟩,
       ⟨RatQ.ofInt 0, PosQ.ofNatPos 300 (by omega)⟩,
       ⟨RatQ.ofInt (-100), PosQ.ofNatPos 200 (by omega)⟩]
    RatQ.eqv (MultiResCycle.totalWork (MultiResCycle.compose m (MultiResCycle.auxCarnotBank tH400 m)))
      (RatQ.ofInt 200) := by
  let m : MultiResCycle :=
    [⟨RatQ.ofInt 600, PosQ.ofNatPos 600 (by omega)⟩,
     ⟨RatQ.ofInt 0, PosQ.ofNatPos 300 (by omega)⟩,
     ⟨RatQ.ofInt (-100), PosQ.ofNatPos 200 (by omega)⟩]
  have h1 := MultiResCycle.multi_res_coupled_work_eq_aux_heat tH400 m
  have h2 : RatQ.eqv (MultiResCycle.clausiusSum m) ⟨1, 2, by omega⟩ := by
    dsimp only [m, MultiResCycle.clausiusSum, PosQ.ofNatPos, RatQ.eqv, RatQ.add, RatQ.divPos,
      RatQ.ofInt, RatQ.zero]
    decide
  have h3 : RatQ.eqv (RatQ.mulPos (MultiResCycle.clausiusSum m) tH400)
      (RatQ.mulPos ⟨1, 2, by omega⟩ tH400) :=
    RatQ.mul_congr_eqv h2 (RatQ.eqv_refl tH400.toRatQ)
  have h4 : RatQ.eqv (RatQ.mulPos ⟨1, 2, by omega⟩ tH400) (RatQ.ofInt 200) := by
    dsimp only [tH400, PosQ.ofNatPos, RatQ.eqv, RatQ.mulPos, RatQ.ofInt]
    decide
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h3 h4)

theorem spontaneous_contact_400_300_witness :
    RatQ.eqv (ThermalContact.totalEntropyProduction tH400 tC300 (RatQ.ofInt 1200)) RatQ.one ∧
    RatQ.eqv (ThermalContact.totalEntropyProduction tH400 tC300 (RatQ.ofInt (-1200))) (RatQ.neg RatQ.one) := by
  unfold ThermalContact.totalEntropyProduction tH400 tC300 PosQ.ofNatPos
    RatQ.eqv RatQ.add RatQ.divPos RatQ.neg RatQ.ofInt RatQ.one
  exact ⟨rfl, rfl⟩

/-- **Concrete 2D Rational Thermodynamic Grid Model (`RatGrid2DState`)**. -/
structure RatGrid2DState where
  scale : PosQ
  energy : RatQ
  vol : RatQ

def RatGrid2DState.ent (X : RatGrid2DState) : RatQ := RatQ.add X.energy X.vol

def RatGrid2DState.comp (X Y : RatGrid2DState) : RatGrid2DState :=
  ⟨PosQ.add X.scale Y.scale, RatQ.add X.energy Y.energy, RatQ.add X.vol Y.vol⟩

def RatGrid2DState.sc (t : PosQ) (X : RatGrid2DState) : RatGrid2DState :=
  ⟨PosQ.mul t X.scale, RatQ.mulPos X.energy t, RatQ.mulPos X.vol t⟩

def RatGrid2DState.prec (X Y : RatGrid2DState) : Prop :=
  PosQ.eqv X.scale Y.scale ∧ RatQ.le X.ent Y.ent

theorem RatGrid2DState.ent_comp_eqv (X Y : RatGrid2DState) :
    RatQ.eqv (comp X Y).ent (RatQ.add X.ent Y.ent) := by
  unfold comp ent
  exact RatQ.eqv_trans
    (RatQ.eqv_trans (RatQ.add_assoc_eqv X.energy Y.energy (RatQ.add X.vol Y.vol))
      (RatQ.add_congr_eqv (RatQ.eqv_refl X.energy)
        (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc_eqv Y.energy X.vol Y.vol))
          (RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.add_comm_eqv Y.energy X.vol) (RatQ.eqv_refl Y.vol))
            (RatQ.add_assoc_eqv X.vol Y.energy Y.vol)))))
    (RatQ.eqv_symm (RatQ.add_assoc_eqv X.energy X.vol (RatQ.add Y.energy Y.vol)))

theorem RatGrid2DState.ent_sc_eqv (t : PosQ) (X : RatGrid2DState) :
    RatQ.eqv (sc t X).ent (RatQ.mulPos X.ent t) :=
  RatQ.eqv_symm (RatQ.add_mulPos_eqv X.energy X.vol t)

/-- Verified instance of `LYSystem` (all 7 axioms A1-A6 + CH) on the 2D rational grid. -/
abbrev ratGrid2D_LYSystem : LYSystem where
  State := RatGrid2DState
  comp := RatGrid2DState.comp
  scale := RatGrid2DState.sc
  scaleOf := RatGrid2DState.scale
  prec := RatGrid2DState.prec
  scaleOf_comp := fun X Y => PosQ.eqv_refl (PosQ.add X.scale Y.scale)
  scaleOf_scale := fun t X => PosQ.eqv_refl (PosQ.mul t X.scale)
  A1_refl := fun X => ⟨PosQ.eqv_refl X.scale, RatQ.le_refl X.ent⟩
  A2_trans := fun _ _ _ h1 h2 => ⟨PosQ.eqv_trans h1.1 h2.1, RatQ.le_trans h1.2 h2.2⟩
  A3_comp := fun X X' Y Y' h1 h2 =>
    ⟨PosQ.add_congr_eqv h1.1 h2.1,
     RatQ.le_of_eqv_left (RatGrid2DState.ent_comp_eqv X Y)
       (RatQ.le_of_eqv_right (RatGrid2DState.ent_comp_eqv X' Y') (RatQ.add_le_add h1.2 h2.2))⟩
  A4_scale := fun t X Y h => by
    refine ⟨?_, ?_⟩
    · have hm := h.1
      unfold RatGrid2DState.sc PosQ.eqv PosQ.mul at *
      calc
        t.num * X.scale.num * (t.den * Y.scale.den)
            = (t.num * t.den) * (X.scale.num * Y.scale.den) := by ac_rfl
        _ = (t.num * t.den) * (Y.scale.num * X.scale.den) := by rw [hm]
        _ = t.num * Y.scale.num * (t.den * X.scale.den) := by ac_rfl
    · exact RatQ.le_of_eqv_left (RatGrid2DState.ent_sc_eqv t X)
        (RatQ.le_of_eqv_right (RatGrid2DState.ent_sc_eqv t Y) ((RatQ.mulPos_le_mulPos_iff t).mpr h.2))
  comp_comm := fun X Y => by
    have hcomm := RatQ.eqv_trans (RatGrid2DState.ent_comp_eqv X Y)
      (RatQ.eqv_trans (RatQ.add_comm_eqv X.ent Y.ent) (RatQ.eqv_symm (RatGrid2DState.ent_comp_eqv Y X)))
    exact ⟨⟨PosQ.add_comm_eqv X.scale Y.scale, RatQ.le_of_eqv hcomm⟩,
           ⟨PosQ.add_comm_eqv Y.scale X.scale, RatQ.le_of_eqv (RatQ.eqv_symm hcomm)⟩⟩
  comp_assoc := fun X Y Z => by
    have hL := RatQ.eqv_trans (RatGrid2DState.ent_comp_eqv (RatGrid2DState.comp X Y) Z)
      (RatQ.add_congr_eqv (RatGrid2DState.ent_comp_eqv X Y) (RatQ.eqv_refl Z.ent))
    have hR := RatQ.eqv_trans (RatGrid2DState.ent_comp_eqv X (RatGrid2DState.comp Y Z))
      (RatQ.add_congr_eqv (RatQ.eqv_refl X.ent) (RatGrid2DState.ent_comp_eqv Y Z))
    have hass := RatQ.eqv_trans hL (RatQ.eqv_trans (RatQ.add_assoc_eqv X.ent Y.ent Z.ent) (RatQ.eqv_symm hR))
    exact ⟨⟨PosQ.add_assoc_eqv X.scale Y.scale Z.scale, RatQ.le_of_eqv hass⟩,
           ⟨PosQ.eqv_symm (PosQ.add_assoc_eqv X.scale Y.scale Z.scale), RatQ.le_of_eqv (RatQ.eqv_symm hass)⟩⟩
  scale_one := fun X => by
    have hs : PosQ.eqv (PosQ.mul PosQ.one X.scale) X.scale := by
      unfold PosQ.eqv PosQ.mul PosQ.one; simp only [Nat.one_mul]
    have he : RatQ.eqv (RatGrid2DState.sc PosQ.one X).ent X.ent :=
      RatQ.eqv_trans (RatGrid2DState.ent_sc_eqv PosQ.one X)
        (by unfold RatQ.eqv RatQ.mulPos PosQ.one; simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one])
    exact ⟨⟨hs, RatQ.le_of_eqv he⟩, ⟨PosQ.eqv_symm hs, RatQ.le_of_eqv (RatQ.eqv_symm he)⟩⟩
  scale_congr := fun t1 t2 X ht => by
    have hs : PosQ.eqv (PosQ.mul t1 X.scale) (PosQ.mul t2 X.scale) := by
      unfold PosQ.eqv PosQ.mul at *
      calc
        t1.num * X.scale.num * (t2.den * X.scale.den)
            = (t1.num * t2.den) * (X.scale.num * X.scale.den) := by ac_rfl
        _ = (t2.num * t1.den) * (X.scale.num * X.scale.den) := by rw [ht]
        _ = t2.num * X.scale.num * (t1.den * X.scale.den) := by ac_rfl
    have he : RatQ.eqv (RatGrid2DState.sc t1 X).ent (RatGrid2DState.sc t2 X).ent :=
      RatQ.eqv_trans (RatGrid2DState.ent_sc_eqv t1 X)
        (RatQ.eqv_trans (RatQ.mul_congr_eqv (RatQ.eqv_refl X.ent) ((PosQ.eqv_iff_toRatQ_eqv t1 t2).mp ht))
          (RatQ.eqv_symm (RatGrid2DState.ent_sc_eqv t2 X)))
    exact ⟨⟨hs, RatQ.le_of_eqv he⟩, ⟨PosQ.eqv_symm hs, RatQ.le_of_eqv (RatQ.eqv_symm he)⟩⟩
  scale_mul := fun t s X => by
    have hs := PosQ.mul_assoc_eqv t s X.scale
    have he : RatQ.eqv (RatGrid2DState.sc (PosQ.mul t s) X).ent
        (RatGrid2DState.sc t (RatGrid2DState.sc s X)).ent := by
      have h3 := RatQ.mul_congr_eqv (RatGrid2DState.ent_sc_eqv s X) (RatQ.eqv_refl t.toRatQ)
      have h4 : RatQ.eqv (RatQ.mulPos X.ent (PosQ.mul t s)) (RatQ.mulPos (RatQ.mulPos X.ent s) t) := by
        unfold RatQ.eqv RatQ.mulPos PosQ.mul; simp only [Int.natCast_mul]; ac_rfl
      exact RatQ.eqv_trans (RatGrid2DState.ent_sc_eqv (PosQ.mul t s) X)
        (RatQ.eqv_trans h4 (RatQ.eqv_trans (RatQ.eqv_symm h3) (RatQ.eqv_symm (RatGrid2DState.ent_sc_eqv t _))))
    exact ⟨⟨hs, RatQ.le_of_eqv he⟩, ⟨PosQ.eqv_symm hs, RatQ.le_of_eqv (RatQ.eqv_symm he)⟩⟩
  scale_comp := fun t X Y => by
    have hs := PosQ.mul_add_eqv t X.scale Y.scale
    have he : RatQ.eqv (RatGrid2DState.sc t (RatGrid2DState.comp X Y)).ent
        (RatGrid2DState.comp (RatGrid2DState.sc t X) (RatGrid2DState.sc t Y)).ent :=
      RatQ.eqv_trans (RatGrid2DState.ent_sc_eqv t (RatGrid2DState.comp X Y))
        (RatQ.eqv_trans (RatQ.mul_congr_eqv (RatGrid2DState.ent_comp_eqv X Y) (RatQ.eqv_refl t.toRatQ))
          (RatQ.eqv_trans (RatQ.add_mulPos_eqv X.ent Y.ent t)
            (RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.eqv_symm (RatGrid2DState.ent_sc_eqv t X))
                                                (RatQ.eqv_symm (RatGrid2DState.ent_sc_eqv t Y)))
              (RatQ.eqv_symm (RatGrid2DState.ent_comp_eqv _ _)))))
    exact ⟨⟨hs, RatQ.le_of_eqv he⟩, ⟨PosQ.eqv_symm hs, RatQ.le_of_eqv (RatQ.eqv_symm he)⟩⟩
  A5_split := fun t s X => by
    have hs : PosQ.eqv (PosQ.mul (PosQ.add t s) X.scale)
        (PosQ.add (PosQ.mul t X.scale) (PosQ.mul s X.scale)) :=
      PosQ.eqv_trans (PosQ.mul_comm_eqv (PosQ.add t s) X.scale)
        (PosQ.eqv_trans (PosQ.mul_add_eqv X.scale t s)
          (PosQ.add_congr_eqv (PosQ.mul_comm_eqv X.scale t) (PosQ.mul_comm_eqv X.scale s)))
    have he : RatQ.eqv (RatGrid2DState.sc (PosQ.add t s) X).ent
        (RatGrid2DState.comp (RatGrid2DState.sc t X) (RatGrid2DState.sc s X)).ent := by
      have h2 : RatQ.eqv (RatQ.mulPos X.ent (PosQ.add t s))
          (RatQ.add (RatQ.mulPos X.ent t) (RatQ.mulPos X.ent s)) := by
        unfold RatQ.eqv RatQ.mulPos PosQ.add RatQ.add
        simp only [Int.natCast_add, Int.natCast_mul]
        rw [Int.mul_add, Int.add_mul, Int.add_mul]
        congr 1 <;> ac_rfl
      exact RatQ.eqv_trans (RatGrid2DState.ent_sc_eqv (PosQ.add t s) X)
        (RatQ.eqv_trans h2
          (RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.eqv_symm (RatGrid2DState.ent_sc_eqv t X))
                                              (RatQ.eqv_symm (RatGrid2DState.ent_sc_eqv s X)))
            (RatQ.eqv_symm (RatGrid2DState.ent_comp_eqv _ _))))
    exact ⟨⟨hs, RatQ.le_of_eqv he⟩, ⟨PosQ.eqv_symm hs, RatQ.le_of_eqv (RatQ.eqv_symm he)⟩⟩
  A6_stab := fun X Y Z0 Z1 h => by
    have h1 := (h 1 (by omega)).1
    have h2 := (h 2 (by omega)).1
    have hscale : PosQ.eqv X.scale Y.scale := by
      have hr1 : RatQ.eqv (RatQ.add X.scale.toRatQ Z0.scale.toRatQ) (RatQ.add Y.scale.toRatQ Z1.scale.toRatQ) := by
        have hm1 := (PosQ.eqv_iff_toRatQ_eqv _ _).mp h1
        have hi0 : RatQ.eqv (PosQ.mul (PosQ.invNat 1 (by omega)) Z0.scale).toRatQ Z0.scale.toRatQ := by
          unfold PosQ.mul PosQ.invNat PosQ.toRatQ RatQ.eqv; simp only [Nat.one_mul]
        have hi1 : RatQ.eqv (PosQ.mul (PosQ.invNat 1 (by omega)) Z1.scale).toRatQ Z1.scale.toRatQ := by
          unfold PosQ.mul PosQ.invNat PosQ.toRatQ RatQ.eqv; simp only [Nat.one_mul]
        exact RatQ.eqv_trans (RatQ.add_congr_eqv (RatQ.eqv_refl _) (RatQ.eqv_symm hi0))
          (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.toRatQ_add_eqv _ _))
            (RatQ.eqv_trans hm1 (RatQ.eqv_trans (RatQ.toRatQ_add_eqv _ _)
              (RatQ.add_congr_eqv (RatQ.eqv_refl _) hi1))))
      have hr2 : RatQ.eqv (RatQ.add (RatQ.mulPos X.scale.toRatQ PosQ.two) Z0.scale.toRatQ)
                          (RatQ.add (RatQ.mulPos Y.scale.toRatQ PosQ.two) Z1.scale.toRatQ) := by
        have hm2 := (PosQ.eqv_iff_toRatQ_eqv _ _).mp h2
        have hmul2 := RatQ.mul_congr_eqv hm2 (RatQ.eqv_refl PosQ.two.toRatQ)
        have hhalf2 : ∀ (Z : RatGrid2DState),
            RatQ.eqv (RatQ.mulPos (PosQ.mul (PosQ.invNat 2 (by omega)) Z.scale).toRatQ PosQ.two) Z.scale.toRatQ := by
          intro Z
          unfold PosQ.mul PosQ.invNat PosQ.two PosQ.toRatQ RatQ.eqv RatQ.mulPos
          simp only [Nat.one_mul, Int.natCast_mul, Int.ofNat_one, Int.mul_one]; ac_rfl
        have hL := RatQ.eqv_trans (RatQ.mul_congr_eqv (RatQ.toRatQ_add_eqv X.scale _) (RatQ.eqv_refl PosQ.two.toRatQ))
          (RatQ.eqv_trans (RatQ.add_mulPos_eqv X.scale.toRatQ _ PosQ.two)
            (RatQ.add_congr_eqv (RatQ.eqv_refl _) (hhalf2 Z0)))
        have hR := RatQ.eqv_trans (RatQ.mul_congr_eqv (RatQ.toRatQ_add_eqv Y.scale _) (RatQ.eqv_refl PosQ.two.toRatQ))
          (RatQ.eqv_trans (RatQ.add_mulPos_eqv Y.scale.toRatQ _ PosQ.two)
            (RatQ.add_congr_eqv (RatQ.eqv_refl _) (hhalf2 Z1)))
        exact RatQ.eqv_trans (RatQ.eqv_symm hL) (RatQ.eqv_trans hmul2 hR)
      have hdiff := RatQ.sub_congr_eqv hr2 hr1
      have hsimp : ∀ u v : RatQ,
          RatQ.eqv (RatQ.sub (RatQ.add (RatQ.mulPos u PosQ.two) v) (RatQ.add u v)) u := by
        intro u v
        unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg RatQ.mulPos PosQ.two
        dsimp only
        simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.neg_mul]
        have hL :
            (u.num * (2 : Nat) * (v.den : Int) + v.num * (u.den : Int)) * ((u.den : Int) * (v.den : Int)) +
              -((u.num * (v.den : Int) + v.num * (u.den : Int)) * ((u.den : Int) * (v.den : Int))) =
            u.num * ((u.den : Int) * ((v.den : Int) * (v.den : Int))) := by
          rw [Int.add_mul, Int.add_mul, Int.neg_add]
          have t1 : u.num * (2 : Nat) * (v.den : Int) * ((u.den : Int) * (v.den : Int)) =
              2 * (u.num * ((u.den : Int) * ((v.den : Int) * (v.den : Int)))) := by ac_rfl
          have t2 : u.num * (v.den : Int) * ((u.den : Int) * (v.den : Int)) =
              u.num * ((u.den : Int) * ((v.den : Int) * (v.den : Int))) := by ac_rfl
          rw [t1, t2]; omega
        rw [hL]; ac_rfl
      exact (PosQ.eqv_iff_toRatQ_eqv X.scale Y.scale).mpr
        (RatQ.eqv_trans (RatQ.eqv_symm (hsimp X.scale.toRatQ Z0.scale.toRatQ))
          (RatQ.eqv_trans hdiff (hsimp Y.scale.toRatQ Z1.scale.toRatQ)))
    have hent : RatQ.le X.ent Y.ent := by
      apply RatQ.le_of_forall_invNat_bound (c := RatQ.sub Z1.ent Z0.ent)
      intro n hn
      have hn_le := (h n hn).2
      have hL := RatQ.eqv_trans (RatGrid2DState.ent_comp_eqv X (RatGrid2DState.sc (PosQ.invNat n hn) Z0))
        (RatQ.add_congr_eqv (RatQ.eqv_refl X.ent) (RatGrid2DState.ent_sc_eqv (PosQ.invNat n hn) Z0))
      have hR := RatQ.eqv_trans (RatGrid2DState.ent_comp_eqv Y (RatGrid2DState.sc (PosQ.invNat n hn) Z1))
        (RatQ.add_congr_eqv (RatQ.eqv_refl Y.ent) (RatGrid2DState.ent_sc_eqv (PosQ.invNat n hn) Z1))
      have hle1 := RatQ.le_of_eqv_left (RatQ.eqv_symm hL) (RatQ.le_of_eqv_right (RatQ.eqv_symm hR) hn_le)
      have hsub_both := RatQ.add_le_add hle1 (RatQ.le_refl (RatQ.neg (RatQ.mulPos Z0.ent (PosQ.invNat n hn))))
      have hleft_cancel : RatQ.eqv
          (RatQ.add (RatQ.add X.ent (RatQ.mulPos Z0.ent (PosQ.invNat n hn)))
                    (RatQ.neg (RatQ.mulPos Z0.ent (PosQ.invNat n hn)))) X.ent :=
        RatQ.eqv_trans
          (RatQ.add_assoc_eqv X.ent (RatQ.mulPos Z0.ent (PosQ.invNat n hn))
            (RatQ.neg (RatQ.mulPos Z0.ent (PosQ.invNat n hn))))
          (RatQ.eqv_trans
            (RatQ.add_congr_eqv (RatQ.eqv_refl X.ent)
              (RatQ.add_neg_eqv (RatQ.mulPos Z0.ent (PosQ.invNat n hn))))
            (RatQ.add_zero_eqv X.ent))
      have hright_comb : RatQ.eqv
          (RatQ.add (RatQ.add Y.ent (RatQ.mulPos Z1.ent (PosQ.invNat n hn)))
                    (RatQ.neg (RatQ.mulPos Z0.ent (PosQ.invNat n hn))))
          (RatQ.add Y.ent (RatQ.divPos (RatQ.sub Z1.ent Z0.ent) (PosQ.ofNatPos n hn))) := by
        have p2 := RatQ.eqv_trans
          (RatQ.add_congr_eqv (RatQ.eqv_refl _) (RatQ.eqv_symm (RatQ.neg_mulPos_eqv Z0.ent (PosQ.invNat n hn))))
          (RatQ.eqv_symm (RatQ.add_mulPos_eqv Z1.ent (RatQ.neg Z0.ent) (PosQ.invNat n hn)))
        have p3 : RatQ.eqv
            (RatQ.mulPos (RatQ.sub Z1.ent Z0.ent) (PosQ.invNat n hn))
            (RatQ.divPos (RatQ.sub Z1.ent Z0.ent) (PosQ.ofNatPos n hn)) := by
          unfold RatQ.eqv RatQ.mulPos RatQ.divPos PosQ.invNat PosQ.ofNatPos
          simp only [Int.ofNat_one, Int.mul_one]
        exact RatQ.eqv_trans (RatQ.add_assoc_eqv Y.ent _ _)
          (RatQ.add_congr_eqv (RatQ.eqv_refl Y.ent) (RatQ.eqv_trans p2 p3))
      exact RatQ.le_of_eqv_left (RatQ.eqv_symm hleft_cancel)
        (RatQ.le_of_eqv_right (RatQ.eqv_symm hright_comb) hsub_both)
    exact ⟨hscale, hent⟩
  CH := fun X Y hscale => by
    cases RatQ.le_total X.ent Y.ent with
    | inl h => exact Or.inl ⟨hscale, h⟩
    | inr h => exact Or.inr ⟨PosQ.eqv_symm hscale, h⟩

def gridX0 : RatGrid2DState := ⟨PosQ.one, RatQ.one, RatQ.one⟩
def gridX1 : RatGrid2DState := ⟨PosQ.one, RatQ.ofInt 2, RatQ.one⟩
def gridMidA : RatGrid2DState := ⟨PosQ.one, ⟨3, 2, by omega⟩, RatQ.one⟩
def gridMidB : RatGrid2DState := ⟨PosQ.one, RatQ.one, ⟨3, 2, by omega⟩⟩

theorem grid_ref_strict : ratGrid2D_LYSystem.strictPrec gridX0 gridX1 := by
  dsimp only [LYSystem.strictPrec, ratGrid2D_LYSystem, RatGrid2DState.prec, RatGrid2DState.ent,
    gridX0, gridX1, PosQ.eqv, PosQ.one, RatQ.le, RatQ.add, RatQ.one, RatQ.ofInt]
  constructor
  · exact ⟨rfl, by omega⟩
  · intro ⟨_, hle⟩; omega

theorem grid_nontrivial_2d_adiabat :
    gridMidA ≠ gridMidB ∧
    ratGrid2D_LYSystem.equiv gridMidA gridMidB ∧
    ratGrid2D_LYSystem.equiv
      (ratGrid2D_LYSystem.comp
        (ratGrid2D_LYSystem.scale (PosQ.subPos PosQ.one PosQ.half (by dsimp only [PosQ.lt, PosQ.one, PosQ.half]; omega)) gridX0)
        (ratGrid2D_LYSystem.scale PosQ.half gridX1))
      gridMidB := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hU := congrArg RatGrid2DState.energy h
    dsimp only [gridMidA, gridMidB, RatQ.one] at hU
    injection hU with hnum
    omega
  · dsimp only [LYSystem.equiv, ratGrid2D_LYSystem, RatGrid2DState.prec, RatGrid2DState.ent,
      gridMidA, gridMidB, PosQ.eqv, PosQ.one, RatQ.le, RatQ.add, RatQ.one]
    exact ⟨⟨rfl, by omega⟩, ⟨rfl, by omega⟩⟩
  · dsimp only [LYSystem.equiv, ratGrid2D_LYSystem, RatGrid2DState.prec, RatGrid2DState.ent,
      RatGrid2DState.comp, RatGrid2DState.sc, gridX0, gridX1, gridMidB,
      PosQ.subPos, PosQ.add, PosQ.mul, PosQ.eqv, PosQ.one, PosQ.half,
      RatQ.le, RatQ.add, RatQ.mulPos, RatQ.one, RatQ.ofInt]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Concrete Lieb-Yngvason entropy witness on `ratGrid2D_LYSystem` for `gridMidB` at `S = 1/2`. -/
def gridMidB_entropy : ratGrid2D_LYSystem.EntropyWitness gridX0 gridX1 gridMidB PosQ.half.toRatQ :=
  ratGrid2D_LYSystem.ly_lever_to_entropy_witness (PosQ.eqv_refl _) PosQ.half
    (by dsimp only [PosQ.lt, PosQ.one, PosQ.half]; omega) grid_nontrivial_2d_adiabat.2.2

/-- Order representation instantiated on `gridMidB_entropy`: `1/2 <= 1` implies `gridMidB <= gridX1`. -/
theorem gridMidB_prec_X1 : ratGrid2D_LYSystem.prec gridMidB gridX1 :=
  (ratGrid2D_LYSystem.ly_entropy_represents_order (X := gridMidB) (Y := gridX1)
    grid_ref_strict (PosQ.eqv_refl PosQ.one)
    gridMidB_entropy (ratGrid2D_LYSystem.ly_entropy_ref_one gridX0 gridX1 (PosQ.eqv_refl PosQ.one))).mpr
    (by dsimp only [RatQ.le, PosQ.toRatQ, PosQ.half, RatQ.one]; decide)

/-- **Exact Polynomial Monatomic Ideal-Gas Adiabat Preorder Over `PosQ`**. -/
structure MonatomicGasState where
  U : PosQ
  V : PosQ

def MonatomicGasState.adiabatInvariant (X : MonatomicGasState) : PosQ :=
  PosQ.mul (PosQ.mul X.U (PosQ.mul X.U X.U)) (PosQ.mul X.V X.V)

def MonatomicGasState.prec (X Y : MonatomicGasState) : Prop :=
  PosQ.le X.adiabatInvariant Y.adiabatInvariant

theorem monatomic_gas_preorder_refl (X : MonatomicGasState) : X.prec X := Nat.le_refl _

theorem monatomic_gas_preorder_trans (X Y Z : MonatomicGasState)
    (h1 : X.prec Y) (h2 : Y.prec Z) : X.prec Z := by
  unfold MonatomicGasState.prec PosQ.le at *
  have h1' := Nat.mul_le_mul_right Z.adiabatInvariant.den h1
  have h2' := Nat.mul_le_mul_right X.adiabatInvariant.den h2
  have hcomb : X.adiabatInvariant.num * Z.adiabatInvariant.den * Y.adiabatInvariant.den ≤
      Z.adiabatInvariant.num * X.adiabatInvariant.den * Y.adiabatInvariant.den := by
    calc
      X.adiabatInvariant.num * Z.adiabatInvariant.den * Y.adiabatInvariant.den
          = X.adiabatInvariant.num * Y.adiabatInvariant.den * Z.adiabatInvariant.den := by ac_rfl
      _ ≤ Y.adiabatInvariant.num * X.adiabatInvariant.den * Z.adiabatInvariant.den := h1'
      _ = Y.adiabatInvariant.num * Z.adiabatInvariant.den * X.adiabatInvariant.den := by ac_rfl
      _ ≤ Z.adiabatInvariant.num * Y.adiabatInvariant.den * X.adiabatInvariant.den := h2'
      _ = Z.adiabatInvariant.num * X.adiabatInvariant.den * Y.adiabatInvariant.den := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hcomb Y.adiabatInvariant.den_pos

theorem monatomic_gas_preorder_total (X Y : MonatomicGasState) : X.prec Y ∨ Y.prec X :=
  Nat.le_total _ _

/-- **Boundary theorem (irrationality of `log_2 3`)**:
`2^p != 3^q` for all `p, q : Nat` with `q > 0`. -/
theorem pow_three_odd (q : Nat) : 3 ^ q % 2 = 1 := by
  induction q with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pow_three_ge_three {q : Nat} (hq : 0 < q) : 3 ≤ 3 ^ q := by
  cases q with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    omega

theorem two_pow_ne_three_pow (p q : Nat) (hq : 0 < q) :
    2 ^ p ≠ 3 ^ q := by
  intro heq
  cases p with
  | zero =>
    have h3 := pow_three_ge_three hq
    simp only [Nat.pow_zero] at heq; omega
  | succ k =>
    have hodd := pow_three_odd q
    have heven : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    rw [heq] at heven; omega

end Witnesses

/-! ## Section 7: Master Synthesis Theorem -/

/-- **Synthesis**: packages the four-way macroscopic Second Law
equivalence, spontaneous hot-to-cold heat flow, the finite-grid Lieb–Yngvason cancellation law,
the concrete 2D rational grid model, and the exact `2^p != 3^q`
parity obstruction into a single theorem. -/
theorem thermo_pillar3_synthesis :
    (∀ T : MultiResCycle.CarnotClosedTheory,
      (MultiResCycle.KelvinPlanckAxiom T ↔ MultiResCycle.ClausiusAxiom T) ∧
      (MultiResCycle.ClausiusAxiom T ↔ MultiResCycle.CarnotCeilingAxiom T) ∧
      (MultiResCycle.CarnotCeilingAxiom T ↔ MultiResCycle.MultiResClausiusAxiom T)) ∧
    (∀ tH tC : PosQ, PosQ.lt tC tH → ∀ dq : RatQ,
      RatQ.le RatQ.zero (ThermalContact.totalEntropyProduction tH tC dq) ↔ RatQ.le RatQ.zero dq) ∧
    (∀ (S : LYSystem) {X Y Z : S.State}, S.prec (S.comp X Z) (S.comp Y Z) → S.prec X Y) ∧
    Witnesses.ratGrid2D_LYSystem.strictPrec Witnesses.gridX0 Witnesses.gridX1 ∧
    (∀ p q : Nat, 0 < q → 2 ^ p ≠ 3 ^ q) :=
  ⟨MultiResCycle.second_law_four_way_equivalence,
   ThermalContact.spontaneous_heat_flow_iff_nonneg,
   fun S {_ _ _} h => S.ly_cancellation h,
   Witnesses.grid_ref_strict,
   Witnesses.two_pow_ne_three_pow⟩

end DiscreteMath.Thermo.CarnotClausiusAdiabaticOrder
