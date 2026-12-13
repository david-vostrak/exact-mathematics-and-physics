/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicDynamics.Lyapunov
-----------------------
Pillar 6 — Static Algebraic Lyapunov Certificates (ODEs, Flows, & Discrete Maps
without Picard–Lindelöf or Choice):
- Sublevel forward-invariance under non-positive algebraic drift `ΔV(x) ≤ 0`
- Quadratic Lyapunov invariance via `AtomicMatrix` SDD / DD certificates
- Geometric contraction / exponential decay certificate `V(x_t) ≤ α^t V(x_0)`.
All proofs compile with literal empty axiom set `[]`.
-/

import AtomicRat
import AtomicMatrix

namespace AtomicDynamics

open AtomicRat
open AtomicMatrix

/-- Exact discrete-time orbit `x_0, step(x_0), step(step(x_0)), …`. -/
def orbit (step : Vec → Vec) (x0 : Vec) : Nat → Vec
  | 0 => x0
  | t + 1 => step (orbit step x0 t)

/-- Static Algebraic Lyapunov Sublevel Invariance Certificate (Pillar 6):
    If `x₀ ∈ R`, the algebraic drift satisfies `V(step x) ≤ V(x)` on `R`, and
    the sublevel `{x | V(x) ≤ V(x₀)}` lies inside `R`, then the entire forward
    orbit remains inside `{x | V(x) ≤ V(x₀)} ∩ R` for all `t : Nat`. -/
theorem lyapunov_invariant_sublevel {step : Vec → Vec} {V : Vec → Q} {R : Vec → Prop} {x0 : Vec}
    (hx0 : R x0)
    (hdrift : ∀ x, R x → Q.Le (V (step x)) (V x))
    (hsub : ∀ x, Q.Le (V x) (V x0) → R x) :
    ∀ t : Nat, Q.Le (V (orbit step x0 t)) (V x0) ∧ R (orbit step x0 t) := by
  intro t
  induction t with
  | zero => exact ⟨Q.le_refl (V x0), hx0⟩
  | succ k ih =>
    have hV : Q.Le (V (step (orbit step x0 k))) (V x0) :=
      Q.le_trans (hdrift (orbit step x0 k) ih.2) ih.1
    exact ⟨hV, hsub _ hV⟩

/-- Discrete quadratic Lyapunov drift inequality via `AtomicMatrix`:
    if `P - A^T P A` is positive semidefinite, then `V(A x) ≤ V(x)` for all `x`. -/
theorem quadLyapunov_drift_nonpos {n : Nat} {P A : Mat}
    (hPSD : IsPosSemidef n (matSub P (matMul n (transpose A) (matMul n P A)))) (x : Vec) :
    Q.Le (quadForm n P (matVec n A x)) (quadForm n P x) := by
  have h1 : Q.Le Q.zero (quadForm n (matSub P (matMul n (transpose A) (matMul n P A))) x) := hPSD x
  have h2 : Q.Eq (quadForm n (matSub P (matMul n (transpose A) (matMul n P A))) x)
                 (Q.sub (quadForm n P x) (quadForm n P (matVec n A x))) :=
    Q.eq_trans (quadForm_sub n P (matMul n (transpose A) (matMul n P A)) x)
      (Q.sub_congr (Q.eq_refl _) (quadForm_congruence n P A x))
  exact Q.le_of_sub_nonneg (Q.le_congr (Q.eq_refl Q.zero) h2 h1)

/-- Certified Quadratic Lyapunov Invariance via SDD / Weak-DD Certificates:
    if `P` is symmetric SDD (hence `IsPosDef`) and `P - A^T P A` is symmetric weakly DD,
    then every linear orbit `x_{t+1} = A x_t` satisfies `0 ≤ x_t^T P x_t ≤ x_0^T P x_0`
    for all `t : Nat` (and `0 < x_t^T P x_t` whenever `x_t ≠ 0`). -/
theorem lyapunov_quadratic_sdd_invariant {n : Nat} {P A : Mat}
    (hPsym : IsSymmetric n P) (hPsdd : IsSDD n P)
    (hDsym : IsSymmetric n (matSub P (matMul n (transpose A) (matMul n P A))))
    (hDdd : IsDD n (matSub P (matMul n (transpose A) (matMul n P A))))
    (x0 : Vec) :
    (∀ t : Nat, Q.Le (quadForm n P (orbit (matVec n A) x0 t)) (quadForm n P x0)) ∧
    (∀ t : Nat, IsNonzeroVec n (orbit (matVec n A) x0 t) → Q.Lt Q.zero (quadForm n P (orbit (matVec n A) x0 t))) := by
  have hPD : IsPosDef n P := sdd_quadForm_pos hPsym hPsdd
  have hPSD : IsPosSemidef n (matSub P (matMul n (transpose A) (matMul n P A))) :=
    dd_quadForm_nonneg hDsym hDdd
  constructor
  · intro t
    exact (lyapunov_invariant_sublevel (R := fun _ => True) trivial
      (fun x _ => quadLyapunov_drift_nonpos hPSD x)
      (fun _ _ => trivial) t).1
  · intro t hne
    exact hPD (orbit (matVec n A) x0 t) hne

/-- Geometric Lyapunov Decay Certificate:
    if `R` is forward-invariant and `V(step x) ≤ α V(x)` with `α ≥ 0` on `R`,
    then `V(orbit step x0 t) ≤ α^t V(x0)` for all `t : Nat`. -/
theorem lyapunov_geometric_decay {step : Vec → Vec} {V : Vec → Q} {R : Vec → Prop}
    {x0 : Vec} {alpha : Q}
    (halpha : Q.Le Q.zero alpha)
    (hx0 : R x0)
    (hinv : ∀ x, R x → R (step x))
    (hcontr : ∀ x, R x → Q.Le (V (step x)) (Q.mul alpha (V x))) :
    ∀ t : Nat, R (orbit step x0 t) ∧ Q.Le (V (orbit step x0 t)) (Q.mul (Q.pow alpha t) (V x0)) := by
  intro t
  induction t with
  | zero =>
    exact ⟨hx0, Q.le_of_eq (Q.eq_symm (Q.one_mul (V x0)))⟩
  | succ k ih =>
    refine ⟨hinv _ ih.1, ?_⟩
    have h1 : Q.Le (V (step (orbit step x0 k))) (Q.mul alpha (V (orbit step x0 k))) :=
      hcontr _ ih.1
    have h2 : Q.Le (Q.mul alpha (V (orbit step x0 k)))
                   (Q.mul alpha (Q.mul (Q.pow alpha k) (V x0))) :=
      Q.mul_le_mul_of_nonneg_left ih.2 halpha
    have h3 : Q.Eq (Q.mul alpha (Q.mul (Q.pow alpha k) (V x0)))
                   (Q.mul (Q.pow alpha (k + 1)) (V x0)) :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc alpha (Q.pow alpha k) (V x0)))
        (Q.mul_congr (Q.mul_comm alpha (Q.pow alpha k)) (Q.eq_refl (V x0)))
    exact Q.le_trans h1 (Q.le_congr (Q.eq_refl _) h3 h2)

end AtomicDynamics
