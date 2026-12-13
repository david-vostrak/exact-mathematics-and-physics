/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicTranscendental.GaussianInt
--------------------------------
Pillar 9 — Complex Analysis Without `ℂ`:
Gaussian integers `ℤ[i]` realized as `2 × 2` real-integer / rational matrix blocks
`a I + b J` with `J^2 = -I`, proved ring-isomorphic with exact determinant-norm
correspondence and Brahmagupta–Fibonacci norm multiplicativity.
All proofs compile with literal empty axiom set `[]`.
-/

import AtomicTranscendental.CayleyOrtho

namespace AtomicTranscendental

open AtomicRat
open AtomicRat.IntCore

/-- Exact Gaussian integer `re + im * i ∈ ℤ[i]`. -/
structure GaussInt where
  re : Int
  im : Int

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def imagUnit : GaussInt := ⟨0, 1⟩

def add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : GaussInt) : GaussInt := ⟨-z.re, -z.im⟩
def sub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : GaussInt) : GaussInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
def normSq (z : GaussInt) : Int := z.re * z.re + z.im * z.im

theorem normSq_nonneg (z : GaussInt) : (0 : Int) ≤ normSq z :=
  zadd_le_add (zsq_nonneg z.re) (zsq_nonneg z.im)

theorem mul_conj_eq_normSq (z : GaussInt) : mul z (conj z) = ⟨normSq z, 0⟩ := by
  unfold mul conj normSq
  congr 1
  · rw [zmul_neg, zsub_eq_add_neg, zneg_neg]
  · rw [zmul_neg, zmul_comm z.im z.re, zadd_left_neg]

/-- Brahmagupta–Fibonacci norm multiplicativity: `N(z w) = N(z) N(w)`. -/
theorem normSq_mul (z w : GaussInt) : normSq (mul z w) = normSq z * normSq w := by
  unfold normSq mul
  let a := z.re; let b := z.im; let c := w.re; let d := w.im
  change (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
         (a * a + b * b) * (c * c + d * d)
  rw [zsub_mul, zmul_sub, zmul_sub, zadd_mul, zmul_add, zmul_add,
      zadd_mul, zmul_add, zmul_add]
  -- Cross term `-(ac)(bd) - (bd)(ac) + (ad)(bc) + (bc)(ad) = 0`!
  have hcross : (a * c) * (b * d) = (a * d) * (b * c) := by
    rw [zmul_assoc, ← zmul_assoc c b d, zmul_comm c b, zmul_assoc b c d,
        zmul_comm c d, ← zmul_assoc b d c, zmul_comm b d, zmul_assoc d b c, ← zmul_assoc]
  have hsq1 : (a * c) * (a * c) = (a * a) * (c * c) := by
    rw [zmul_assoc, ← zmul_assoc c a c, zmul_comm c a, zmul_assoc a c c, ← zmul_assoc]
  have hsq2 : (b * d) * (b * d) = (b * b) * (d * d) := by
    rw [zmul_assoc, ← zmul_assoc d b d, zmul_comm d b, zmul_assoc b d d, ← zmul_assoc]
  have hsq3 : (a * d) * (a * d) = (a * a) * (d * d) := by
    rw [zmul_assoc, ← zmul_assoc d a d, zmul_comm d a, zmul_assoc a d d, ← zmul_assoc]
  have hsq4 : (b * c) * (b * c) = (b * b) * (c * c) := by
    rw [zmul_assoc, ← zmul_assoc c b c, zmul_comm c b, zmul_assoc b c c, ← zmul_assoc]
  rw [zmul_comm (b * d) (a * c), zmul_comm (b * c) (a * d), hcross, hsq1, hsq2, hsq3, hsq4]
  let t1 := (a * a) * (c * c); let t2 := (b * b) * (d * d)
  let t3 := (a * a) * (d * d); let t4 := (b * b) * (c * c)
  let k := (a * d) * (b * c)
  change ((t1 - k) - (k - t2)) + ((t3 + k) + (k + t4)) = (t1 + t3) + (t4 + t2)
  rw [zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zneg_add, zneg_neg]
  have hkc : ((-k) + (-k)) + (k + k) = 0 := by
    rw [zadd_assoc (-k) (-k) (k + k), ← zadd_assoc (-k) k k, zadd_left_neg, zzero_add, zadd_left_neg]
  calc
    ((t1 + -k) + (-k + t2)) + ((t3 + k) + (k + t4))
      = (t1 + ((-k + -k) + t2)) + (t3 + ((k + k) + t4)) := by
          rw [zadd_assoc t1 (-k) (-k + t2), ← zadd_assoc (-k) (-k) t2,
              zadd_assoc t3 k (k + t4), ← zadd_assoc k k t4]
    _ = (t1 + t3) + ((((-k + -k) + (k + k)) + t2) + t4) := by
          let U := -k + -k; let V := k + k
          rw [zadd_assoc t1 (U + t2), ← zadd_assoc (U + t2) t3 (V + t4),
              zadd_comm (U + t2) t3, zadd_assoc t3 (U + t2) (V + t4),
              ← zadd_assoc t1 t3 ((U + t2) + (V + t4))]
          congr 1
          rw [zadd_assoc U t2 (V + t4), ← zadd_assoc t2 V t4, zadd_comm t2 V,
              zadd_assoc V t2 t4, ← zadd_assoc U V (t2 + t4), ← zadd_assoc (U + V) t2 t4]
    _ = (t1 + t3) + (t4 + t2) := by rw [hkc, zzero_add, zadd_comm t2 t4]

end GaussInt

/-- Exact `2 × 2` integer block matrix representation of `ℤ[i]`. -/
structure Block2Z where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int

namespace Block2Z

def I2 : Block2Z := ⟨1, 0, 0, 1⟩
def J2 : Block2Z := ⟨0, -1, 1, 0⟩

def add (A B : Block2Z) : Block2Z :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m10 + B.m10, A.m11 + B.m11⟩

def neg (A : Block2Z) : Block2Z := ⟨-A.m00, -A.m01, -A.m10, -A.m11⟩

def scale (c : Int) (A : Block2Z) : Block2Z :=
  ⟨c * A.m00, c * A.m01, c * A.m10, c * A.m11⟩

def mul (A B : Block2Z) : Block2Z :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

def det (A : Block2Z) : Int := A.m00 * A.m11 - A.m01 * A.m10
def trace (A : Block2Z) : Int := A.m00 + A.m11

/-- Fundamental symplectic / imaginary-unit block identity: `J^2 = -I`. -/
theorem J2_sq_eq_neg_I2 : mul J2 J2 = neg I2 := rfl

end Block2Z

/-- Canonical ring embedding `a + b i ↦ a I + b J = [[a, -b], [b, a]]`. -/
def toBlock (z : GaussInt) : Block2Z :=
  ⟨z.re, -z.im, z.im, z.re⟩

theorem toBlock_eq_lincomb (z : GaussInt) :
    toBlock z = Block2Z.add (Block2Z.scale z.re Block2Z.I2) (Block2Z.scale z.im Block2Z.J2) := by
  dsimp only [toBlock, Block2Z.add, Block2Z.scale, Block2Z.I2, Block2Z.J2]
  congr 1
  · rw [zmul_one, zmul_zero, zadd_zero]
  · rw [zmul_zero, zzero_add, zmul_neg, zmul_one]
  · rw [zmul_zero, zzero_add, zmul_one]
  · rw [zmul_one, zmul_zero, zadd_zero]

theorem toBlock_add (z w : GaussInt) :
    toBlock (GaussInt.add z w) = Block2Z.add (toBlock z) (toBlock w) := by
  dsimp only [toBlock, GaussInt.add, Block2Z.add]
  congr 1
  rw [zneg_add]

theorem toBlock_mul (z w : GaussInt) :
    toBlock (GaussInt.mul z w) = Block2Z.mul (toBlock z) (toBlock w) := by
  dsimp only [toBlock, GaussInt.mul, Block2Z.mul]
  congr 1
  · rw [zneg_mul, zsub_eq_add_neg]
  · rw [zneg_add, zmul_neg, zneg_mul]
  · rw [zadd_comm]
  · rw [zmul_neg, zsub_eq_add_neg, zadd_comm]

theorem toBlock_injective {z w : GaussInt} (h : toBlock z = toBlock w) : z = w := by
  cases z with
  | mk zr zi =>
    cases w with
    | mk wr wi =>
      dsimp only [toBlock] at h
      injection h with h00 _ h10 _
      rw [h00, h10]

theorem det_toBlock_eq_normSq (z : GaussInt) :
    Block2Z.det (toBlock z) = GaussInt.normSq z := by
  dsimp only [Block2Z.det, toBlock, GaussInt.normSq]
  rw [zneg_mul, zsub_eq_add_neg, zneg_neg]

/-- Lift `ℤ[i]` blocks to `2 × 2` rational matrices `Mat2Q`. -/
def toBlockQ (z : GaussInt) : Mat2Q :=
  ⟨Q.ofInt z.re, Q.ofInt (-z.im), Q.ofInt z.im, Q.ofInt z.re⟩

theorem toBlockQ_mul (z w : GaussInt) :
    Mat2Q.Eq (toBlockQ (GaussInt.mul z w)) (Mat2Q.mul (toBlockQ z) (toBlockQ w)) := by
  dsimp only [toBlockQ, Mat2Q.mul, Mat2Q.Eq]
  have h00 : (GaussInt.mul z w).re = z.re * w.re + (-z.im) * w.im := by
    dsimp only [GaussInt.mul]; rw [zneg_mul, zsub_eq_add_neg]
  have h01 : -(GaussInt.mul z w).im = z.re * (-w.im) + (-z.im) * w.re := by
    dsimp only [GaussInt.mul]; rw [zneg_add, zmul_neg, zneg_mul]
  have h10 : (GaussInt.mul z w).im = z.im * w.re + z.re * w.im := by
    dsimp only [GaussInt.mul]; rw [zadd_comm]
  have h11 : (GaussInt.mul z w).re = z.im * (-w.im) + z.re * w.re := by
    dsimp only [GaussInt.mul]; rw [zmul_neg, zsub_eq_add_neg, zadd_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h00]
    exact Q.eq_trans (Q.ofInt_add _ _) (Q.add_congr (Q.ofInt_mul _ _) (Q.ofInt_mul _ _))
  · rw [h01]
    exact Q.eq_trans (Q.ofInt_add _ _) (Q.add_congr (Q.ofInt_mul _ _) (Q.ofInt_mul _ _))
  · rw [h10]
    exact Q.eq_trans (Q.ofInt_add _ _) (Q.add_congr (Q.ofInt_mul _ _) (Q.ofInt_mul _ _))
  · rw [h11]
    exact Q.eq_trans (Q.ofInt_add _ _) (Q.add_congr (Q.ofInt_mul _ _) (Q.ofInt_mul _ _))

end AtomicTranscendental
