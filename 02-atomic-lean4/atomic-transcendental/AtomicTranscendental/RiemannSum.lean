/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicTranscendental.RiemannSum
-------------------------------
Pillar 4 — Monotone Finite Riemann Sum Enclosure (Integrals without Measure/Choice):
- Uniform `N`-subinterval partition of `[a, b]`
- Exact left, right, and arbitrary-tag Riemann sums over `Q`
- Sandwich inequalities for monotone increasing and monotone decreasing functions
- Exact telescoping error gap `((b - a)/N) * |f(b) - f(a)|`!
All proofs compile with literal empty axiom set `[]`.
-/

import AtomicRat

namespace AtomicTranscendental

open AtomicRat
open AtomicRat.IntCore

/-- Step size `h = (b - a) / N` for `N > 0`. -/
def stepSize (a b : Q) (N : Nat) (hN : 0 < N) : Q :=
  Q.divPos (Q.sub b a) (Q.ofNat N) (Q.ofNat_pos hN)

/-- `k`-th uniform grid point `x_k = a + k * ((b - a) / N)`. -/
def gridPt (a b : Q) (N : Nat) (hN : 0 < N) (k : Nat) : Q :=
  Q.add a (Q.mul (Q.ofNat k) (stepSize a b N hN))

def leftRiemannSum (f : Q → Q) (a b : Q) (N : Nat) (hN : 0 < N) : Q :=
  Q.mul (stepSize a b N hN) (sumRange N (fun k => f (gridPt a b N hN k)))

def rightRiemannSum (f : Q → Q) (a b : Q) (N : Nat) (hN : 0 < N) : Q :=
  Q.mul (stepSize a b N hN) (sumRange N (fun k => f (gridPt a b N hN (k + 1))))

def taggedRiemannSum (f : Q → Q) (xi : Nat → Q) (a b : Q) (N : Nat) (hN : 0 < N) : Q :=
  Q.mul (stepSize a b N hN) (sumRange N (fun k => f (xi k)))

def MonotoneIncOn (f : Q → Q) (a b : Q) : Prop :=
  ∀ x y : Q, Q.Le a x → Q.Le x y → Q.Le y b → Q.Le (f x) (f y)

def MonotoneDecOn (f : Q → Q) (a b : Q) : Prop :=
  ∀ x y : Q, Q.Le a x → Q.Le x y → Q.Le y b → Q.Le (f y) (f x)

def ValidTags (xi : Nat → Q) (a b : Q) (N : Nat) (hN : 0 < N) : Prop :=
  ∀ k, k < N → Q.Le (gridPt a b N hN k) (xi k) ∧ Q.Le (xi k) (gridPt a b N hN (k + 1))

theorem stepSize_nonneg {a b : Q} (hab : Q.Le a b) (N : Nat) (hN : 0 < N) :
    Q.Le Q.zero (stepSize a b N hN) :=
  Q.mul_nonneg (Q.sub_nonneg_of_le hab) (Q.le_of_lt (Q.invPos_pos _ (Q.ofNat_pos hN)))

theorem gridPt_zero (a b : Q) (N : Nat) (hN : 0 < N) :
    Q.Eq (gridPt a b N hN 0) a :=
  Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.zero_mul _)) (Q.add_zero a)

theorem gridPt_end (a b : Q) (N : Nat) (hN : 0 < N) :
    Q.Eq (gridPt a b N hN N) b := by
  unfold gridPt stepSize Q.divPos
  have hmul : Q.Eq (Q.mul (Q.ofNat N) (Q.mul (Q.sub b a) (Q.invPos (Q.ofNat N) (Q.ofNat_pos hN))))
                   (Q.sub b a) :=
    Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
      (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _))
        (Q.eq_trans (Q.mul_assoc _ _ _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_invPos _ _)) (Q.mul_one _))))
  exact Q.eq_trans (Q.add_congr (Q.eq_refl a) hmul)
    (Q.eq_trans (Q.add_comm a (Q.sub b a))
      (Q.eq_trans (Q.add_assoc b (Q.neg a) a)
        (Q.eq_trans (Q.add_congr (Q.eq_refl b) (Q.add_left_neg a)) (Q.add_zero b))))

theorem gridPt_le_gridPt {a b : Q} (hab : Q.Le a b) (N : Nat) (hN : 0 < N) {k m : Nat} (hkm : k ≤ m) :
    Q.Le (gridPt a b N hN k) (gridPt a b N hN m) :=
  Q.add_le_add_left a (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le_ofNat hkm) (stepSize_nonneg hab N hN))

theorem gridPt_in_interval {a b : Q} (hab : Q.Le a b) (N : Nat) (hN : 0 < N) {k : Nat} (hk : k ≤ N) :
    Q.Le a (gridPt a b N hN k) ∧ Q.Le (gridPt a b N hN k) b :=
  ⟨Q.le_congr (gridPt_zero a b N hN) (Q.eq_refl _) (gridPt_le_gridPt hab N hN (Nat.zero_le k)),
   Q.le_congr (Q.eq_refl _) (gridPt_end a b N hN) (gridPt_le_gridPt hab N hN hk)⟩

/-- Monotone increasing finite Riemann sum enclosure:
    `leftRiemannSum ≤ taggedRiemannSum ≤ rightRiemannSum` for ANY valid tags `ξ_k ∈ [x_k, x_{k+1}]`. -/
theorem riemann_inc_sandwich {f : Q → Q} {xi : Nat → Q} {a b : Q}
    (hab : Q.Le a b) (N : Nat) (hN : 0 < N)
    (hinc : MonotoneIncOn f a b)
    (htags : ValidTags xi a b N hN) :
    Q.Le (leftRiemannSum f a b N hN) (taggedRiemannSum f xi a b N hN) ∧
    Q.Le (taggedRiemannSum f xi a b N hN) (rightRiemannSum f a b N hN) := by
  have hh := stepSize_nonneg hab N hN
  constructor
  · apply Q.mul_le_mul_of_nonneg_left _ hh
    apply sumRange_le_sumRange
    intro k hk
    have hlo := (gridPt_in_interval hab N hN (nat_le_of_lt hk)).1
    have hhi := (gridPt_in_interval hab N hN hk).2
    have ht := htags k hk
    exact hinc _ _ hlo ht.1 (Q.le_trans ht.2 hhi)
  · apply Q.mul_le_mul_of_nonneg_left _ hh
    apply sumRange_le_sumRange
    intro k hk
    have hlo := (gridPt_in_interval hab N hN (nat_le_of_lt hk)).1
    have hhi := (gridPt_in_interval hab N hN hk).2
    have ht := htags k hk
    exact hinc _ _ (Q.le_trans hlo ht.1) ht.2 hhi

/-- Monotone decreasing finite Riemann sum enclosure:
    `rightRiemannSum ≤ taggedRiemannSum ≤ leftRiemannSum` for ANY valid tags `ξ_k ∈ [x_k, x_{k+1}]`. -/
theorem riemann_dec_sandwich {f : Q → Q} {xi : Nat → Q} {a b : Q}
    (hab : Q.Le a b) (N : Nat) (hN : 0 < N)
    (hdec : MonotoneDecOn f a b)
    (htags : ValidTags xi a b N hN) :
    Q.Le (rightRiemannSum f a b N hN) (taggedRiemannSum f xi a b N hN) ∧
    Q.Le (taggedRiemannSum f xi a b N hN) (leftRiemannSum f a b N hN) := by
  have hh := stepSize_nonneg hab N hN
  constructor
  · apply Q.mul_le_mul_of_nonneg_left _ hh
    apply sumRange_le_sumRange
    intro k hk
    have hlo := (gridPt_in_interval hab N hN (nat_le_of_lt hk)).1
    have hhi := (gridPt_in_interval hab N hN hk).2
    have ht := htags k hk
    exact hdec _ _ (Q.le_trans hlo ht.1) ht.2 hhi
  · apply Q.mul_le_mul_of_nonneg_left _ hh
    apply sumRange_le_sumRange
    intro k hk
    have hlo := (gridPt_in_interval hab N hN (nat_le_of_lt hk)).1
    have hhi := (gridPt_in_interval hab N hN hk).2
    have ht := htags k hk
    exact hdec _ _ hlo ht.1 (Q.le_trans ht.2 hhi)

/-- Exact telescoping Riemann gap:
    `rightRiemannSum - leftRiemannSum = ((b - a) / N) * (f(x_N) - f(x_0))`. -/
theorem riemann_telescoping_gap (f : Q → Q) (a b : Q) (N : Nat) (hN : 0 < N) :
    Q.Eq (Q.sub (rightRiemannSum f a b N hN) (leftRiemannSum f a b N hN))
         (Q.mul (stepSize a b N hN) (Q.sub (f (gridPt a b N hN N)) (f (gridPt a b N hN 0)))) := by
  unfold rightRiemannSum leftRiemannSum
  exact Q.eq_trans (Q.eq_symm (Q.mul_sub (stepSize a b N hN) _ _))
    (Q.mul_congr (Q.eq_refl _)
      (Q.eq_trans (Q.eq_symm (sumRange_sub N (fun k => f (gridPt a b N hN (k + 1))) (fun k => f (gridPt a b N hN k))))
        (sumRange_telescope N (fun k => f (gridPt a b N hN k)))))

/-- Exact telescoping Riemann gap with endpoints `(f b - f a)` when `f` respects `Q.Eq`. -/
theorem riemann_endpoint_gap {f : Q → Q}
    (hf : ∀ x y : Q, Q.Eq x y → Q.Eq (f x) (f y))
    (a b : Q) (N : Nat) (hN : 0 < N) :
    Q.Eq (Q.sub (rightRiemannSum f a b N hN) (leftRiemannSum f a b N hN))
         (Q.mul (stepSize a b N hN) (Q.sub (f b) (f a))) :=
  Q.eq_trans (riemann_telescoping_gap f a b N hN)
    (Q.mul_congr (Q.eq_refl _)
      (Q.sub_congr (hf _ _ (gridPt_end a b N hN)) (hf _ _ (gridPt_zero a b N hN))))

end AtomicTranscendental
