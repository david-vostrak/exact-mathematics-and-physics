/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicDynamics.SimonLieb
------------------------
Pillars 7 & 18 — Simon–Lieb `M`-Matrix / Geometric Contraction Certificate:
- Exact finite geometric series identity `(1 - α) ∑_{k=0}^{K-1} α^k = 1 - α^K`
- Nonnegative matrix contraction: `0 ≤ A, v ≥ 0, A v ≤ α v → (A^k v)_i ≤ α^k v_i`
- Uniform Neumann partial-sum bound `∑_{k=0}^{K-1} (A^k v)_i ≤ (1 / (1 - α)) v_i`
  for ALL `K : Nat` (zero infinite limits, zero reals, zero Choice!).
All proofs compile with literal empty axiom set `[]`.
-/

import AtomicRat
import AtomicMatrix

namespace AtomicDynamics

open AtomicRat
open AtomicMatrix

/-- Finite Neumann series partial sum `∑_{k=0}^{K-1} (A^k v)_i`. -/
def neumannPartial (n : Nat) (A : Mat) (K : Nat) (v : Vec) (i : Nat) : Q :=
  sumRange K (fun k => matVec n (matPow n A k) v i)

/-- Exact algebraic geometric-series telescoping identity:
    `(1 - α) * ∑_{k=0}^{K-1} α^k = 1 - α^K`. -/
theorem geomSeries_mul_one_sub (alpha : Q) (K : Nat) :
    Q.Eq (Q.mul (Q.sub Q.one alpha) (sumRange K (fun k => Q.pow alpha k)))
         (Q.sub Q.one (Q.pow alpha K)) := by
  have h1 :
      Q.Eq (Q.mul (Q.sub Q.one alpha) (sumRange K (fun k => Q.pow alpha k)))
           (sumRange K (fun k => Q.sub (Q.pow alpha k) (Q.pow alpha (k + 1)))) :=
    Q.eq_trans (Q.eq_symm (sumRange_mul_left K (Q.sub Q.one alpha) (fun k => Q.pow alpha k)))
      (sumRange_congr (fun k _ =>
        Q.eq_trans (Q.sub_mul Q.one alpha (Q.pow alpha k))
          (Q.sub_congr (Q.one_mul (Q.pow alpha k)) (Q.mul_comm alpha (Q.pow alpha k)))))
  have h2 :
      Q.Eq (sumRange K (fun k => Q.sub (Q.pow alpha k) (Q.pow alpha (k + 1))))
           (Q.neg (sumRange K (fun k => Q.sub (Q.pow alpha (k + 1)) (Q.pow alpha k)))) := by
    have hneg_term : ∀ k, k < K →
        Q.Eq (Q.sub (Q.pow alpha k) (Q.pow alpha (k + 1)))
             (Q.neg (Q.sub (Q.pow alpha (k + 1)) (Q.pow alpha k))) := fun k _ => by
      unfold Q.sub
      exact Q.eq_symm (Q.eq_trans (Q.neg_add _ _)
        (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.neg_neg _)) (Q.add_comm _ _)))
    exact Q.eq_trans (sumRange_congr hneg_term) (sumRange_neg K _)
  have h3 : Q.Eq (Q.neg (Q.sub (Q.pow alpha K) Q.one)) (Q.sub Q.one (Q.pow alpha K)) := by
    unfold Q.sub
    exact Q.eq_trans (Q.neg_add _ _)
      (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.neg_neg Q.one)) (Q.add_comm _ Q.one))
  exact Q.eq_trans h1
    (Q.eq_trans h2
      (Q.eq_trans (Q.neg_congr (sumRange_telescope K (fun k => Q.pow alpha k))) h3))

/-- Exact finite geometric upper bound: for `0 ≤ α < 1`, `∑_{k=0}^{K-1} α^k ≤ 1 / (1 - α)`
    for EVERY `K : Nat`. -/
theorem geomSeries_le_inv {alpha : Q} (h0 : Q.Le Q.zero alpha) (h1 : Q.Lt alpha Q.one) (K : Nat) :
    Q.Le (sumRange K (fun k => Q.pow alpha k))
         (Q.invPos (Q.sub Q.one alpha) (Q.sub_pos_of_lt h1)) := by
  have hpos : Q.Lt Q.zero (Q.sub Q.one alpha) := Q.sub_pos_of_lt h1
  apply Q.le_of_mul_le_mul_right hpos
  have hL : Q.Eq (Q.mul (sumRange K (fun k => Q.pow alpha k)) (Q.sub Q.one alpha))
                 (Q.sub Q.one (Q.pow alpha K)) :=
    Q.eq_trans (Q.mul_comm _ _) (geomSeries_mul_one_sub alpha K)
  have hR : Q.Eq (Q.mul (Q.invPos (Q.sub Q.one alpha) hpos) (Q.sub Q.one alpha)) Q.one :=
    Q.invPos_mul (Q.sub Q.one alpha) hpos
  have hsub_le : Q.Le (Q.sub Q.one (Q.pow alpha K)) Q.one := by
    have hnn : Q.Le (Q.neg (Q.pow alpha K)) Q.zero := Q.neg_le_neg (Q.pow_nonneg h0 K)
    exact Q.le_congr (Q.eq_refl _) (Q.add_zero Q.one) (Q.add_le_add_left Q.one hnn)
  exact Q.le_congr (Q.eq_symm hL) (Q.eq_symm hR) hsub_le

/-- Simon–Lieb iterative contraction bound:
    if `A ≥ 0`, `α ≥ 0`, and `A v ≤ α v`, then `(A^k v)_i ≤ α^k v_i` for all `k : Nat`. -/
theorem simon_lieb_iter_decay {n : Nat} {A : Mat} {v : Vec} {alpha : Q}
    (hA : IsNonnegMat n A) (halpha : Q.Le Q.zero alpha)
    (hcontr : ∀ i, i < n → Q.Le (matVec n A v i) (Q.mul alpha (v i))) :
    ∀ k i, i < n → Q.Le (matVec n (matPow n A k) v i) (Q.mul (Q.pow alpha k) (v i)) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact Q.le_congr (Q.eq_symm (matId_matVec n v i hi)) (Q.eq_symm (Q.one_mul (v i))) (Q.le_refl (v i))
  | succ m ih =>
    intro i hi
    have h1 : Q.Le (matVec n A (matVec n (matPow n A m) v) i)
                   (matVec n A (vecScale (Q.pow alpha m) v) i) :=
      matVec_le_of_nonneg hA ih i hi
    have h2 : Q.Le (Q.mul (Q.pow alpha m) (matVec n A v i))
                   (Q.mul (Q.pow alpha m) (Q.mul alpha (v i))) :=
      Q.mul_le_mul_of_nonneg_left (hcontr i hi) (Q.pow_nonneg halpha m)
    have hL : Q.Eq (matVec n (matPow n A (m + 1)) v i) (matVec n A (matVec n (matPow n A m) v) i) :=
      matPow_succ_matVec n A m v i hi
    have hMid : Q.Eq (matVec n A (vecScale (Q.pow alpha m) v) i)
                     (Q.mul (Q.pow alpha m) (matVec n A v i)) :=
      matVec_scale n A (Q.pow alpha m) v i hi
    have hR : Q.Eq (Q.mul (Q.pow alpha m) (Q.mul alpha (v i)))
                   (Q.mul (Q.pow alpha (m + 1)) (v i)) :=
      Q.eq_symm (Q.mul_assoc (Q.pow alpha m) alpha (v i))
    exact Q.le_trans (Q.le_congr (Q.eq_symm hL) hMid h1) (Q.le_congr (Q.eq_refl _) hR h2)

/-- Simon–Lieb `M`-Matrix Neumann Series Certificate (Pillars 7, 18):
    if `A ≥ 0`, `v ≥ 0`, `0 ≤ α < 1`, and `A v ≤ α v`, then EVERY finite Neumann
    partial sum satisfies `∑_{k=0}^{K-1} (A^k v)_i ≤ (1 / (1 - α)) v_i`. -/
theorem simon_lieb_neumann_bound {n : Nat} {A : Mat} {v : Vec} {alpha : Q}
    (hA : IsNonnegMat n A) (hv : IsNonnegVec n v)
    (h0 : Q.Le Q.zero alpha) (h1 : Q.Lt alpha Q.one)
    (hcontr : ∀ i, i < n → Q.Le (matVec n A v i) (Q.mul alpha (v i)))
    (K i : Nat) (hi : i < n) :
    Q.Le (neumannPartial n A K v i)
         (Q.mul (Q.invPos (Q.sub Q.one alpha) (Q.sub_pos_of_lt h1)) (v i)) := by
  unfold neumannPartial
  have hsum :
      Q.Le (sumRange K (fun k => matVec n (matPow n A k) v i))
           (sumRange K (fun k => Q.mul (Q.pow alpha k) (v i))) :=
    sumRange_le_sumRange (fun k _ => simon_lieb_iter_decay hA h0 hcontr k i hi)
  have hfac :
      Q.Eq (sumRange K (fun k => Q.mul (Q.pow alpha k) (v i)))
           (Q.mul (sumRange K (fun k => Q.pow alpha k)) (v i)) :=
    sumRange_mul_right K (v i) (fun k => Q.pow alpha k)
  have hgeom :
      Q.Le (Q.mul (sumRange K (fun k => Q.pow alpha k)) (v i))
           (Q.mul (Q.invPos (Q.sub Q.one alpha) (Q.sub_pos_of_lt h1)) (v i)) :=
    Q.mul_le_mul_of_nonneg_right (geomSeries_le_inv h0 h1 K) (hv i hi)
  exact Q.le_trans (Q.le_congr (Q.eq_refl _) hfac hsum) hgeom

/-- Propagated source bound for `(I - A)^{-1} b`:
    if `b ≤ C v` (`C ≥ 0`) under a Simon–Lieb contraction `A v ≤ α v`, then for all `K`,
    `∑_{k=0}^{K-1} (A^k b)_i ≤ (C / (1 - α)) v_i`. -/
theorem simon_lieb_source_bound {n : Nat} {A : Mat} {v b : Vec} {alpha C : Q}
    (hA : IsNonnegMat n A) (hv : IsNonnegVec n v) (hC : Q.Le Q.zero C)
    (h0 : Q.Le Q.zero alpha) (h1 : Q.Lt alpha Q.one)
    (hcontr : ∀ i, i < n → Q.Le (matVec n A v i) (Q.mul alpha (v i)))
    (hb : ∀ i, i < n → Q.Le (b i) (Q.mul C (v i)))
    (K i : Nat) (hi : i < n) :
    Q.Le (neumannPartial n A K b i)
         (Q.mul C (Q.mul (Q.invPos (Q.sub Q.one alpha) (Q.sub_pos_of_lt h1)) (v i))) := by
  have hpow_le : ∀ k j, j < n →
      Q.Le (matVec n (matPow n A k) b j) (Q.mul C (matVec n (matPow n A k) v j)) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      exact Q.le_congr (Q.eq_symm (matId_matVec n b j hj))
        (Q.mul_congr (Q.eq_refl C) (Q.eq_symm (matId_matVec n v j hj))) (hb j hj)
    | succ m ih =>
      intro j hj
      have hm1 := matVec_le_of_nonneg hA ih j hj
      have hm2 : Q.Eq (matVec n A (vecScale C (matVec n (matPow n A m) v)) j)
                      (Q.mul C (matVec n (matPow n A (m + 1)) v j)) :=
        Q.eq_trans (matVec_scale n A C (matVec n (matPow n A m) v) j hj)
          (Q.mul_congr (Q.eq_refl C) (Q.eq_symm (matPow_succ_matVec n A m v j hj)))
      exact Q.le_congr (Q.eq_symm (matPow_succ_matVec n A m b j hj)) hm2 hm1
  have hstep1 : Q.Le (neumannPartial n A K b i) (Q.mul C (neumannPartial n A K v i)) :=
    Q.le_congr (Q.eq_refl _) (sumRange_mul_left K C _)
      (sumRange_le_sumRange (fun k _ => hpow_le k i hi))
  exact Q.le_trans hstep1
    (Q.mul_le_mul_of_nonneg_left (simon_lieb_neumann_bound hA hv h0 h1 hcontr K i hi) hC)

end AtomicDynamics
