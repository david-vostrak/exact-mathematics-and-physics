/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicDynamics.AndersonCluster
------------------------------
Pillars 5 & 18 — Finite-Cluster Anderson Superadditivity Bound (Limits & Phase
Transitions via Exact Algebraic Sum-of-Clusters):
- Exact finite cluster decomposition `H_L = ∑_{c=0}^{m-1} w_c H_c` (`w_c ≥ 0`)
- Exact quadratic-form linearity `x^T H_L x = ∑_c w_c (x^T H_c x)`
- Universal ground-state energy lower bound `x^T H_L x ≥ (∑_c w_c E_c) ‖x‖^2` for ALL `n`
- Direct integration with `AtomicMatrix.dd_quadForm_nonneg` for local DD cluster certificates.
All proofs compile with literal empty axiom set `[]`.
-/

import AtomicRat
import AtomicMatrix

namespace AtomicDynamics

open AtomicRat
open AtomicMatrix

/-- Exact weighted sum of `m` local cluster Hamiltonians `∑_{c=0}^{m-1} w_c H_c`. -/
def clusterSum (m : Nat) (w : Nat → Q) (Hc : Nat → Mat) : Mat :=
  fun i j => sumRange m (fun c => Q.mul (w c) (Hc c i j))

/-- Exact Anderson quadratic-form decomposition:
    if `H_L = ∑_{c=0}^{m-1} w_c H_c`, then `x^T H_L x = ∑_{c=0}^{m-1} w_c (x^T H_c x)`. -/
theorem anderson_quadForm_decomp {n m : Nat} {H_L : Mat} {w : Nat → Q} {Hc : Nat → Mat}
    (hdecomp : MatEq n n H_L (clusterSum m w Hc)) (x : Vec) :
    Q.Eq (quadForm n H_L x) (sumRange m (fun c => Q.mul (w c) (quadForm n (Hc c) x))) := by
  have h0 : Q.Eq (quadForm n H_L x) (quadForm n (clusterSum m w Hc) x) :=
    quadForm_congr hdecomp (fun _ _ => Q.eq_refl _)
  apply Q.eq_trans h0
  clear h0 hdecomp H_L
  induction m with
  | zero =>
    unfold quadForm dot matVec matVecRect clusterSum
    exact sumRange_zero_terms (fun i _ =>
      Q.eq_trans (Q.mul_congr (Q.eq_refl (x i))
        (sumRange_zero_terms (fun j _ => Q.zero_mul (x j))))
        (Q.mul_zero (x i)))
  | succ k ih =>
    have hsplit : MatEq n n (clusterSum (k + 1) w Hc)
                            (matAdd (clusterSum k w Hc) (matScale (w k) (Hc k))) :=
      fun _ _ _ _ => Q.eq_refl _
    exact Q.eq_trans (quadForm_congr hsplit (fun _ _ => Q.eq_refl _))
      (Q.eq_trans (quadForm_add n (clusterSum k w Hc) (matScale (w k) (Hc k)) x)
        (Q.add_congr ih (quadForm_scale n (w k) (Hc k) x)))

/-- Anderson Superadditivity Ground-State Lower Bound (Pillars 5, 18):
    if `H_L = ∑_{c=0}^{m-1} w_c H_c` with `w_c ≥ 0` and each cluster `H_c` has
    certified variational floor `x^T H_c x ≥ E_c ‖x‖^2`, then for ALL system sizes `n`
    and ALL states `x`, `x^T H_L x ≥ (∑_{c=0}^{m-1} w_c E_c) ‖x‖^2`. -/
theorem anderson_ground_energy_lb {n m : Nat} {H_L : Mat} {w Ec : Nat → Q} {Hc : Nat → Mat}
    (hdecomp : MatEq n n H_L (clusterSum m w Hc))
    (hw : ∀ c, c < m → Q.Le Q.zero (w c))
    (hcluster : ∀ c, c < m → ∀ x : Vec, Q.Le (Q.mul (Ec c) (dot n x x)) (quadForm n (Hc c) x))
    (x : Vec) :
    Q.Le (Q.mul (sumRange m (fun c => Q.mul (w c) (Ec c))) (dot n x x)) (quadForm n H_L x) := by
  have hLHS :
      Q.Eq (Q.mul (sumRange m (fun c => Q.mul (w c) (Ec c))) (dot n x x))
           (sumRange m (fun c => Q.mul (w c) (Q.mul (Ec c) (dot n x x)))) :=
    Q.eq_trans (Q.eq_symm (sumRange_mul_right m (dot n x x) (fun c => Q.mul (w c) (Ec c))))
      (sumRange_congr (fun c _ => Q.mul_assoc (w c) (Ec c) (dot n x x)))
  have hsum :
      Q.Le (sumRange m (fun c => Q.mul (w c) (Q.mul (Ec c) (dot n x x))))
           (sumRange m (fun c => Q.mul (w c) (quadForm n (Hc c) x))) :=
    sumRange_le_sumRange (fun c hc => Q.mul_le_mul_of_nonneg_left (hcluster c hc x) (hw c hc))
  exact Q.le_congr (Q.eq_symm hLHS) (Q.eq_symm (anderson_quadForm_decomp hdecomp x)) hsum

/-- Direct DD-certified Anderson Cluster Bound:
    if each shifted local cluster `H_c - E_c I` is symmetric weakly diagonally dominant,
    then `H_L = ∑ w_c H_c` automatically satisfies the global ground-state lower bound
    `x^T H_L x ≥ (∑ w_c E_c) ‖x‖^2` for all `x`! -/
theorem anderson_dd_cluster_lb {n m : Nat} {H_L : Mat} {w Ec : Nat → Q} {Hc : Nat → Mat}
    (hdecomp : MatEq n n H_L (clusterSum m w Hc))
    (hw : ∀ c, c < m → Q.Le Q.zero (w c))
    (hsym : ∀ c, c < m → IsSymmetric n (matSub (Hc c) (matScale (Ec c) matId)))
    (hdd : ∀ c, c < m → IsDD n (matSub (Hc c) (matScale (Ec c) matId)))
    (x : Vec) :
    Q.Le (Q.mul (sumRange m (fun c => Q.mul (w c) (Ec c))) (dot n x x)) (quadForm n H_L x) := by
  apply anderson_ground_energy_lb hdecomp hw _ x
  intro c hc y
  have hpsd : Q.Le Q.zero (quadForm n (matSub (Hc c) (matScale (Ec c) matId)) y) :=
    dd_quadForm_nonneg (hsym c hc) (hdd c hc) y
  have heq : Q.Eq (quadForm n (matSub (Hc c) (matScale (Ec c) matId)) y)
                  (Q.sub (quadForm n (Hc c) y) (Q.mul (Ec c) (dot n y y))) :=
    Q.eq_trans (quadForm_sub n (Hc c) (matScale (Ec c) matId) y)
      (Q.sub_congr (Q.eq_refl _)
        (Q.eq_trans (quadForm_scale n (Ec c) matId y)
          (Q.mul_congr (Q.eq_refl (Ec c)) (quadForm_matId n y))))
  exact Q.le_of_sub_nonneg (Q.le_congr (Q.eq_refl Q.zero) heq hpsd)

end AtomicDynamics
