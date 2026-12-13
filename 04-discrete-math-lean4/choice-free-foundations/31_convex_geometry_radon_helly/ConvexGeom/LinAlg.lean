/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ConvexGeom/LinAlg.lean
  Constructive vector space Q^d, finite linear combinations, and choice-free
  Gaussian elimination proving universal kernel existence (`m < n`) and
  universal affine dependence of `d + 2` points in `Q^d` for all `d : Nat`.
  Init-only Lean 4.34.1: zero Mathlib, zero Real, zero Classical.choice, zero sorry.
-/
import ConvexGeom.QField

namespace ConvexGeom

/-- `d`-dimensional vector over the exact rational field `Q`. -/
abbrev Vec (d : Nat) : Type := Fin d → Q

namespace Vec

def vZero {d : Nat} : Vec d := fun _ => 0

def vAdd {d : Nat} (u v : Vec d) : Vec d := fun k => u k + v k

def vNeg {d : Nat} (u : Vec d) : Vec d := fun k => -u k

def vSub {d : Nat} (u v : Vec d) : Vec d := fun k => u k - v k

def vSmul {d : Nat} (c : Q) (u : Vec d) : Vec d := fun k => c * u k

def vDot {d : Nat} (u v : Vec d) : Q := Q.sumFin (fun k => u k * v k)

/-- Weighted linear combination `∑_{i : Fin m} w i • p i` in `Q^d`. -/
def vSum {m d : Nat} (w : Fin m → Q) (p : Fin m → Vec d) : Vec d :=
  fun k => Q.sumFin (fun i => w i * p i k)

theorem vDot_comm {d : Nat} (u v : Vec d) : vDot u v = vDot v u := by
  unfold vDot
  exact Q.sumFin_congr (fun k => Q.mul_comm (u k) (v k))

theorem vDot_add_left {d : Nat} (u v w : Vec d) :
    vDot (vAdd u v) w = vDot u w + vDot v w := by
  unfold vDot vAdd
  rw [← Q.sumFin_add]
  exact Q.sumFin_congr (fun k => Q.right_distrib (u k) (v k) (w k))

theorem vDot_add_right {d : Nat} (u v w : Vec d) :
    vDot u (vAdd v w) = vDot u v + vDot u w := by
  rw [vDot_comm, vDot_add_left, vDot_comm v u, vDot_comm w u]

theorem vDot_smul_left {d : Nat} (c : Q) (u v : Vec d) :
    vDot (vSmul c u) v = c * vDot u v := by
  unfold vDot vSmul
  rw [← Q.sumFin_const_mul]
  exact Q.sumFin_congr (fun k => Q.mul_assoc c (u k) (v k))

theorem vDot_smul_right {d : Nat} (c : Q) (u v : Vec d) :
    vDot u (vSmul c v) = c * vDot u v := by
  rw [vDot_comm, vDot_smul_left, vDot_comm]

theorem vDot_vSum_right {m d : Nat} (a : Vec d) (w : Fin m → Q) (p : Fin m → Vec d) :
    vDot a (vSum w p) = Q.sumFin (fun i => w i * vDot a (p i)) := by
  unfold vDot vSum
  have h1 : Q.sumFin (fun k => a k * Q.sumFin (fun i => w i * p i k)) =
            Q.sumFin (fun k => Q.sumFin (fun i => a k * (w i * p i k))) := by
    exact Q.sumFin_congr (fun k => (Q.sumFin_const_mul (a k) (fun i => w i * p i k)).symm)
  rw [h1, Q.sumFin_comm]
  apply Q.sumFin_congr
  intro i
  rw [← Q.sumFin_const_mul]
  apply Q.sumFin_congr
  intro k
  rw [← Q.mul_assoc, Q.mul_comm (a k) (w i), Q.mul_assoc]

theorem vSum_congr_weights {m d : Nat} {w1 w2 : Fin m → Q} (h : ∀ i, w1 i = w2 i)
    (p : Fin m → Vec d) : vSum w1 p = vSum w2 p := by
  funext k
  exact Q.sumFin_congr (fun i => by rw [h i])

theorem vSum_zero_weights {m d : Nat} (p : Fin m → Vec d) :
    vSum (fun _ : Fin m => (0 : Q)) p = vZero := by
  funext k
  unfold vSum vZero
  have h : Q.sumFin (fun i : Fin m => (0 : Q) * p i k) = Q.sumFin (fun _ : Fin m => (0 : Q)) :=
    Q.sumFin_congr (fun i => Q.zero_mul (p i k))
  rw [h, Q.sumFin_zero]

theorem vSum_add_weights {m d : Nat} (w1 w2 : Fin m → Q) (p : Fin m → Vec d) :
    vSum (fun i => w1 i + w2 i) p = vAdd (vSum w1 p) (vSum w2 p) := by
  funext k
  unfold vSum vAdd
  rw [← Q.sumFin_add]
  exact Q.sumFin_congr (fun i => Q.right_distrib (w1 i) (w2 i) (p i k))

theorem vSum_sub_weights {m d : Nat} (w1 w2 : Fin m → Q) (p : Fin m → Vec d) :
    vSum (fun i => w1 i - w2 i) p = vSub (vSum w1 p) (vSum w2 p) := by
  funext k
  unfold vSum vSub
  rw [← Q.sumFin_sub]
  exact Q.sumFin_congr (fun i => Q.sub_mul (w1 i) (w2 i) (p i k))

theorem vSum_smul_weights {m d : Nat} (c : Q) (w : Fin m → Q) (p : Fin m → Vec d) :
    vSum (fun i => c * w i) p = vSmul c (vSum w p) := by
  funext k
  unfold vSum vSmul
  rw [← Q.sumFin_const_mul]
  exact Q.sumFin_congr (fun i => Q.mul_assoc c (w i) (p i k))

theorem vSum_div_weights {m d : Nat} (w : Fin m → Q) (c : Q) (p : Fin m → Vec d) :
    vSum (fun i => w i / c) p = vSmul (Q.inv c) (vSum w p) := by
  have h : (fun i => w i / c) = (fun i => Q.inv c * w i) := by
    funext i
    rw [Q.div_eq_mul_inv, Q.mul_comm]
  rw [h, vSum_smul_weights]

theorem vSum_succ_last {m d : Nat} (w : Fin (m + 1) → Q) (p : Fin (m + 1) → Vec d) :
    vSum w p = vAdd (vSum (fun i : Fin m => w i.castSucc) (fun i : Fin m => p i.castSucc))
                    (vSmul (w (Fin.last m)) (p (Fin.last m))) := by
  funext k
  exact Q.sumFin_succ_last (fun i => w i * p i k)

theorem vSum_finSkip {m d : Nat} (j : Fin (m + 1)) (w : Fin (m + 1) → Q) (p : Fin (m + 1) → Vec d) :
    vSum w p = vAdd (vSmul (w j) (p j))
                    (vSum (fun i : Fin m => w (Q.finSkip j i)) (fun i : Fin m => p (Q.finSkip j i))) := by
  funext k
  exact Q.sumFin_finSkip j (fun i => w i * p i k)

theorem vSum_finSkip_of_zero {m d : Nat} (j : Fin (m + 1)) (w : Fin (m + 1) → Q)
    (p : Fin (m + 1) → Vec d) (hw : w j = 0) :
    vSum w p = vSum (fun i : Fin m => w (Q.finSkip j i)) (fun i : Fin m => p (Q.finSkip j i)) := by
  rw [vSum_finSkip j w p]
  funext k
  unfold vAdd vSmul
  rw [hw, Q.zero_mul, Q.zero_add]

theorem vSub_eq_vZero_iff {d : Nat} (u v : Vec d) : vSub u v = vZero ↔ u = v := by
  constructor
  · intro h
    funext k
    have hk : u k - v k = 0 := congrFun h k
    have h1 := congrArg (· + v k) hk
    simpa only [Q.sub_add_cancel, Q.zero_add] using h1
  · intro h
    subst h
    funext k
    exact Q.sub_self (u k)

theorem vAdd_zero_left {d : Nat} (u : Vec d) : vAdd vZero u = u := by
  funext k
  exact Q.zero_add (u k)

theorem vAdd_zero_right {d : Nat} (u : Vec d) : vAdd u vZero = u := by
  funext k
  exact Q.add_zero (u k)

theorem vSub_zero_right {d : Nat} (u : Vec d) : vSub u vZero = u := by
  funext k
  exact Q.sub_zero (u k)

theorem vSmul_zero {d : Nat} (c : Q) : vSmul c (@vZero d) = vZero := by
  funext k
  exact Q.mul_zero c

theorem vSmul_one {d : Nat} (u : Vec d) : vSmul 1 u = u := by
  funext k
  exact Q.one_mul (u k)

theorem vSmul_vSmul {d : Nat} (a b : Q) (u : Vec d) : vSmul a (vSmul b u) = vSmul (a * b) u := by
  funext k
  exact (Q.mul_assoc a b (u k)).symm

-- ============================================================================
-- PILLAR 1: Constructive Gaussian Elimination over Q (all m < n)
-- ============================================================================

private theorem finUnskip_finSkip {n : Nat} (p : Fin (n + 1)) (j : Fin n) :
    Q.finUnskip p (Q.finSkip p j) (Q.finSkip_ne p j) = j := by
  apply Q.finSkip_inj p
  exact Q.finSkip_finUnskip p (Q.finSkip p j) (Q.finSkip_ne p j)

/-- **Constructive Homogeneous Linear System Theorem (all `m < n`)**:
    Any `m × n` rational matrix with `m < n` has a constructive nonzero kernel vector.
    Proved by structural induction on `m` with choice-free pivot elimination. -/
theorem exists_nonzero_kernel_all_mn :
    ∀ (m n : Nat), m < n → ∀ (A : Fin m → Fin n → Q),
      ∃ x : Fin n → Q, (∃ j : Fin n, x j ≠ 0) ∧
        ∀ i : Fin m, Q.sumFin (fun j => A i j * x j) = 0 := by
  intro m
  induction m with
  | zero =>
    intro n hmn _A
    let j0 : Fin n := ⟨0, hmn⟩
    refine ⟨fun j => if j = j0 then 1 else 0, ⟨j0, ?_⟩, fun i => i.elim0⟩
    simp only [ite_true]
    exact Q.zero_ne_one.symm
  | succ m ih =>
    intro n hmn A
    -- Inspect the last row r = A (Fin.last m)
    let r : Fin n → Q := A (Fin.last m)
    rcases Q.fin_exists_ne_zero_or_all_zero r with ⟨p, hp⟩ | hzero
    · -- Nonzero pivot p in last row; since m + 1 < n we have n = n' + 1 with m < n'
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ hmn)
      | succ n' =>
        have hmn' : m < n' := Nat.lt_of_succ_lt_succ hmn
        -- Eliminate variable p from rows 0 .. m-1
        let B : Fin m → Fin n' → Q := fun i j =>
          A i.castSucc (Q.finSkip p j) - (A i.castSucc p / r p) * r (Q.finSkip p j)
        rcases ih n' hmn' B with ⟨y, ⟨j0, hj0⟩, hBy⟩
        -- Back-substitute x_p = -(∑ j, r (finSkip p j) * y j) / r p
        let s : Q := Q.sumFin (fun j : Fin n' => r (Q.finSkip p j) * y j)
        let x : Fin (n' + 1) → Q := fun k =>
          if hkp : k = p then -s / r p else y (Q.finUnskip p k hkp)
        have hx_p : x p = -s / r p := by
          simp only [x, dite_true]
        have hx_skip : ∀ j : Fin n', x (Q.finSkip p j) = y j := by
          intro j
          have hne : Q.finSkip p j ≠ p := Q.finSkip_ne p j
          simp only [x, hne, dite_false]
          rw [finUnskip_finSkip]
        refine ⟨x, ⟨Q.finSkip p j0, ?_⟩, ?_⟩
        · rw [hx_skip j0]
          exact hj0
        · intro i
          refine Q.finLastCases ?_ (fun i' => ?_) i
          · -- Last row: r · x = r p * (-s / r p) + s = -s + s = 0
            change Q.sumFin (fun k => r k * x k) = 0
            rw [Q.sumFin_finSkip p]
            rw [hx_p]
            have hrest : Q.sumFin (fun j : Fin n' => r (Q.finSkip p j) * x (Q.finSkip p j)) = s :=
              Q.sumFin_congr (fun j => by rw [hx_skip j])
            rw [hrest, Q.mul_comm (r p), Q.div_mul_cancel (-s) hp, Q.neg_add_cancel]
          · -- Row i'.castSucc: splits via finSkip p into B i' · y = 0
            rw [Q.sumFin_finSkip p]
            rw [hx_p]
            have hterm : A i'.castSucc p * (-s / r p) =
                -Q.sumFin (fun j : Fin n' => ((A i'.castSucc p / r p) * r (Q.finSkip p j)) * y j) := by
              have h1 : A i'.castSucc p * (-s / r p) = -((A i'.castSucc p / r p) * s) := by
                rw [Q.neg_div, Q.mul_neg, Q.div_eq_mul_inv, Q.div_eq_mul_inv,
                    Q.mul_comm s (Q.inv (r p)), ← Q.mul_assoc]
              rw [h1]
              congr 1
              unfold s
              rw [← Q.sumFin_const_mul]
              exact Q.sumFin_congr (fun j => (Q.mul_assoc _ _ _).symm)
            have hrest : Q.sumFin (fun j : Fin n' => A i'.castSucc (Q.finSkip p j) * x (Q.finSkip p j)) =
                Q.sumFin (fun j : Fin n' => A i'.castSucc (Q.finSkip p j) * y j) :=
              Q.sumFin_congr (fun j => by rw [hx_skip j])
            rw [hterm, hrest, Q.add_comm, ← Q.sub_eq_add_neg, ← Q.sumFin_sub]
            have hB : Q.sumFin (fun j : Fin n' =>
                A i'.castSucc (Q.finSkip p j) * y j -
                (A i'.castSucc p / r p) * r (Q.finSkip p j) * y j) =
                Q.sumFin (fun j : Fin n' => B i' j * y j) :=
              Q.sumFin_congr (fun j => (Q.sub_mul _ _ _).symm)
            rw [hB]
            exact hBy i'
    · -- Last row is identically zero: solve the first m rows directly
      have hmn' : m < n := Nat.lt_of_succ_lt hmn
      rcases ih n hmn' (fun i => A i.castSucc) with ⟨x, hne, hAx⟩
      refine ⟨x, hne, ?_⟩
      intro i
      refine Q.finLastCases ?_ (fun i' => hAx i') i
      have h0 : Q.sumFin (fun j => A (Fin.last m) j * x j) =
                Q.sumFin (fun _ : Fin n => (0 : Q)) :=
        Q.sumFin_congr (fun j => by
          have hrj : A (Fin.last m) j = 0 := hzero j
          rw [hrj, Q.zero_mul])
      rw [h0, Q.sumFin_zero]

/-- **Universal Affine Dependence (any `n ≥ d + 2` points in `Q^d`)**:
    Constructively produces `α : Fin n → Q` with `∑ α_i = 0`, `∑ α_i p_i = 0`,
    and both strictly positive and strictly negative entries. -/
theorem exists_nonzero_affine_dep_ge (d n : Nat) (h : d + 1 < n) (p : Fin n → Vec d) :
    ∃ α : Fin n → Q,
      (∃ i : Fin n, 0 < α i) ∧
      (∃ j : Fin n, α j < 0) ∧
      Q.sumFin α = 0 ∧
      vSum α p = vZero := by
  let A : Fin (d + 1) → Fin n → Q := fun row j =>
    Q.finLastCases (1 : Q) (fun k : Fin d => p j k) row
  rcases exists_nonzero_kernel_all_mn (d + 1) n h A with ⟨α, hne, hAα⟩
  have hsum : Q.sumFin α = 0 := by
    have hlast := hAα (Fin.last d)
    have h1 : Q.sumFin (fun j => A (Fin.last d) j * α j) = Q.sumFin α := by
      apply Q.sumFin_congr
      intro j
      change Q.finLastCases (1 : Q) (fun k : Fin d => p j k) (Fin.last d) * α j = α j
      rw [Q.finLastCases_last, Q.one_mul]
    rwa [h1] at hlast
  have hvsum : vSum α p = vZero := by
    funext k
    have hk := hAα k.castSucc
    have h1 : Q.sumFin (fun j => A k.castSucc j * α j) = Q.sumFin (fun j => α j * p j k) := by
      apply Q.sumFin_congr
      intro j
      change Q.finLastCases (1 : Q) (fun r : Fin d => p j r) k.castSucc * α j = α j * p j k
      rw [Q.finLastCases_castSucc, Q.mul_comm]
    rwa [h1] at hk
  rcases Q.exists_pos_and_neg_of_sum_zero_ne_zero hsum hne with ⟨hpos, hneg⟩
  exact ⟨α, hpos, hneg, hsum, hvsum⟩

/-- **Universal Affine Dependence (`d + 2` points in `Q^d`, all `d : Nat`)**. -/
theorem exists_nonzero_affine_dep_all_d (d : Nat) (p : Fin (d + 2) → Vec d) :
    ∃ α : Fin (d + 2) → Q,
      (∃ i : Fin (d + 2), 0 < α i) ∧
      (∃ j : Fin (d + 2), α j < 0) ∧
      Q.sumFin α = 0 ∧
      vSum α p = vZero :=
  exists_nonzero_affine_dep_ge d (d + 2) (Nat.le_refl (d + 2)) p

end Vec

end ConvexGeom
