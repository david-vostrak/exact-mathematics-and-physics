-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  SignedInterlacing/LinearAlgebra.lean

  Constructive fraction-free linear algebra over any `OrdDom R`:
    - Constructive nonzero kernel vector theorem (`exists_nonzero_ker_of_lt`)
      via fraction-free Gaussian elimination (ZERO division, ZERO Classical.choice)
    - Exact matrix-vector, inner-product, squared-norm, and quadratic-form primitives
    - Both l_infinity eigenvector degree bound and l_2 Rayleigh degree bound
-/
import SignedInterlacing.OrdDom

namespace SignedInterlacing

open OrdDom

section LinearAlgebra
variable {R : Type} [OrdDom R]

/-- Constructive search for a nonzero entry in `row : Fin k → R`. -/
def findNonzeroFin : (k : Nat) → (Fin k → R) → Option (Fin k)
  | 0, _ => none
  | k + 1, row =>
    if row (Fin.last k) ≠ zero then some (Fin.last k)
    else (findNonzeroFin k (fun i => row i.castSucc)).map Fin.castSucc

theorem findNonzeroFin_some {k : Nat} {row : Fin k → R} {p : Fin k}
    (h : findNonzeroFin k row = some p) : row p ≠ zero := by
  induction k with
  | zero => simp [findNonzeroFin] at h
  | succ k ih =>
    unfold findNonzeroFin at h
    split at h
    · rename_i hne
      have hp : p = Fin.last k := Option.some.inj h.symm
      rw [hp]; exact hne
    · cases hf : findNonzeroFin k (fun i => row i.castSucc) with
      | none => simp [hf] at h
      | some p' =>
        simp [hf] at h
        rw [← h]
        exact ih hf

theorem findNonzeroFin_none {k : Nat} {row : Fin k → R}
    (h : findNonzeroFin k row = none) (j : Fin k) : row j = zero := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold findNonzeroFin at h
    split at h
    · simp at h
    · rename_i heq
      have hlast : row (Fin.last k) = zero := by
        by_cases h0 : row (Fin.last k) = zero
        · exact h0
        · exact absurd h0 heq
      have hnone : findNonzeroFin k (fun i => row i.castSucc) = none := by
        cases hf : findNonzeroFin k (fun i => row i.castSucc) with
        | none => rfl
        | some p' => simp [hf] at h
      by_cases hj : j = Fin.last k
      · rw [hj]; exact hlast
      · have hjlt : j.val < k := by
          have := j.isLt
          have hne : j.val ≠ k := fun hv => hj (Fin.ext hv)
          omega
        exact ih hnone ⟨j.val, hjlt⟩

/-- Constructive fraction-free Gaussian elimination over any integral domain `OrdDom R`:
    Any `m × k` matrix with `m < k` has a nonzero kernel vector. -/
theorem exists_nonzero_ker_of_lt :
    ∀ (m k : Nat), m < k → ∀ (M : Fin m → Fin k → R),
      ∃ x : Fin k → R, (∃ j : Fin k, x j ≠ zero) ∧
        (∀ i : Fin m, sumFin k (fun j => mul (M i j) (x j)) = zero)
  | 0, k, hk, _ => by
    refine ⟨fun j => if j.val = 0 then one else zero, ⟨⟨0, hk⟩, ?_⟩, fun i => Fin.elim0 i⟩
    simp only [↓reduceIte]
    exact fun h => zero_ne_one h.symm
  | m + 1, k, hmk, M => by
    cases hfind : findNonzeroFin k (fun j => M ⟨0, Nat.succ_pos m⟩ j) with
    | none =>
      have hrow0 : ∀ j : Fin k, M ⟨0, Nat.succ_pos m⟩ j = zero := findNonzeroFin_none hfind
      let M' : Fin m → Fin k → R := fun i j => M i.succ j
      have hm_lt_k : m < k := Nat.lt_trans (Nat.lt_succ_self m) hmk
      rcases exists_nonzero_ker_of_lt m k hm_lt_k M' with ⟨x, hnz, hker⟩
      refine ⟨x, hnz, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        calc
          sumFin k (fun j => mul (M 0 j) (x j))
            = sumFin k (fun _ => (zero : R)) := by
              apply sumFin_congr; intro j
              have h0 : M 0 j = zero := hrow0 j
              rw [h0, zero_mul]
          _ = zero := sumFin_zero k
      | succ i' =>
        exact hker i'
    | some p =>
      have hpiv : M ⟨0, Nat.succ_pos m⟩ p ≠ zero := findNonzeroFin_some hfind
      cases k with
      | zero => exact absurd hmk (Nat.not_lt_zero _)
      | succ k' =>
        have hmk' : m < k' := Nat.lt_of_succ_lt_succ hmk
        let piv : R := M ⟨0, Nat.succ_pos m⟩ p
        let M' : Fin m → Fin k' → R := fun i j' =>
          sub (mul piv (M i.succ (skipIdx p j')))
              (mul (M i.succ p) (M ⟨0, Nat.succ_pos m⟩ (skipIdx p j')))
        rcases exists_nonzero_ker_of_lt m k' hmk' M' with ⟨y, ⟨j0, hj0⟩, hker'⟩
        -- Lift `y : Fin k' → R` to `x : Fin (k' + 1) → R`
        let xp : R := neg (sumFin k' (fun j' => mul (M ⟨0, Nat.succ_pos m⟩ (skipIdx p j')) (y j')))
        let x : Fin (k' + 1) → R := fun j =>
          if hlt : j.val < p.val then mul piv (y ⟨j.val, by omega⟩)
          else if heq : j.val = p.val then xp
          else mul piv (y ⟨j.val - 1, by omega⟩)
        have hx_p : x p = xp := by
          dsimp only [x]
          have h1 : ¬ p.val < p.val := Nat.lt_irrefl _
          simp only [h1, ↓reduceDIte]
        have hx_skip : ∀ j' : Fin k', x (skipIdx p j') = mul piv (y j') := by
          intro j'
          dsimp only [x, skipIdx]
          by_cases hlt : j'.val < p.val
          · simp only [hlt, ↓reduceIte, ↓reduceDIte]
          · simp only [hlt, ↓reduceIte]
            have h1 : ¬ (j'.val + 1) < p.val := by omega
            have h2 : ¬ (j'.val + 1) = p.val := by omega
            simp only [h1, h2, ↓reduceDIte]
            have hidx : (⟨j'.val + 1 - 1, by omega⟩ : Fin k') = j' := Fin.ext rfl
            rw [hidx]
        refine ⟨x, ⟨skipIdx p j0, ?_⟩, ?_⟩
        · rw [hx_skip j0]
          intro h0
          rcases mul_eq_zero piv (y j0) h0 with h1 | h2
          · exact hpiv h1
          · exact hj0 h2
        · intro i
          cases i using Fin.cases with
          | zero =>
            rw [sumFin_split p]
            change add (mul piv (x p))
              (sumFin k' (fun j' => mul (M ⟨0, Nat.succ_pos m⟩ (skipIdx p j')) (x (skipIdx p j')))) = zero
            rw [hx_p]
            have hsum : sumFin k' (fun j' => mul (M ⟨0, Nat.succ_pos m⟩ (skipIdx p j')) (x (skipIdx p j'))) =
                mul piv (sumFin k' (fun j' => mul (M ⟨0, Nat.succ_pos m⟩ (skipIdx p j')) (y j'))) := by
              rw [← sumFin_mul_left]
              apply sumFin_congr; intro j'
              rw [hx_skip j', ← mul_assoc, mul_comm (M ⟨0, Nat.succ_pos m⟩ (skipIdx p j')) piv, mul_assoc]
            rw [hsum]
            dsimp only [xp]
            rw [mul_neg, add_left_neg]
          | succ i' =>
            rw [sumFin_split p]
            rw [hx_p]
            have hsum1 : sumFin k' (fun j' => mul (M i'.succ (skipIdx p j')) (x (skipIdx p j'))) =
                sumFin k' (fun j' => mul (mul piv (M i'.succ (skipIdx p j'))) (y j')) := by
              apply sumFin_congr; intro j'
              rw [hx_skip j', ← mul_assoc, mul_comm (M i'.succ (skipIdx p j')) piv]
            have hsum2 : mul (M i'.succ p) xp =
                sumFin k' (fun j' => neg (mul (mul (M i'.succ p) (M ⟨0, Nat.succ_pos m⟩ (skipIdx p j'))) (y j'))) := by
              dsimp only [xp]
              rw [mul_neg, ← sumFin_mul_left, ← sumFin_neg]
              apply sumFin_congr; intro j'
              rw [mul_assoc]
            rw [hsum1, hsum2, add_comm, ← sumFin_add]
            have hcongr : sumFin k' (fun j' =>
                add (mul (mul piv (M i'.succ (skipIdx p j'))) (y j'))
                    (neg (mul (mul (M i'.succ p) (M ⟨0, Nat.succ_pos m⟩ (skipIdx p j'))) (y j')))) =
                sumFin k' (fun j' => mul (M' i' j') (y j')) := by
              apply sumFin_congr; intro j'
              dsimp only [M']
              rw [sub_mul]; rfl
            rw [hcongr]
            exact hker' i'

/-! ### Matrix-vector operations, norms, and quadratic forms -/

def matVec {m n : Nat} (A : Fin m → Fin n → R) (x : Fin n → R) : Fin m → R :=
  fun i => sumFin n (fun j => mul (A i j) (x j))

def dotFin (n : Nat) (x y : Fin n → R) : R :=
  sumFin n (fun i => mul (x i) (y i))

def sumSq (n : Nat) (x : Fin n → R) : R :=
  dotFin n x x

def quadForm (n : Nat) (A : Fin n → Fin n → R) (x : Fin n → R) : R :=
  dotFin n x (matVec A x)

theorem sumSq_nonneg (n : Nat) (x : Fin n → R) : le zero (sumSq n x) :=
  sumFin_nonneg (fun i => sq_nonneg (x i))

theorem sumSq_pos_of_nonzero {n : Nat} {x : Fin n → R} (hnz : ∃ i : Fin n, x i ≠ zero) :
    lt zero (sumSq n x) := by
  rcases hnz with ⟨i0, hi0⟩
  cases n with
  | zero => exact Fin.elim0 i0
  | succ n' =>
    unfold sumSq dotFin
    rw [sumFin_split i0]
    have h1 : lt zero (mul (x i0) (x i0)) := sq_pos_of_ne_zero hi0
    have h2 : le zero (sumFin n' (fun j => mul (x (skipIdx i0 j)) (x (skipIdx i0 j)))) :=
      sumFin_nonneg (fun j => sq_nonneg _)
    refine ⟨by have := add_le_add h1.1 h2; rw [zero_add] at this; exact this, ?_⟩
    intro h0
    have hle : le (mul (x i0) (x i0)) zero := by
      have ha := add_le_add_left zero _ (mul (x i0) (x i0)) h2
      rw [add_zero, ← h0] at ha
      exact ha
    exact h1.2 (le_antisymm zero _ h1.1 hle)

theorem le_of_double_le {a b : R} (h : le (add a a) (add b b)) : le a b := by
  have h2 : ∀ x : R, add x x = mul x (ofNat 2) := by
    intro x
    change add x x = mul x (add (add zero one) one)
    rw [zero_add, left_distrib, mul_one]
  rw [h2 a, h2 b] at h
  exact le_of_mul_le_mul_right h (ofNat_pos (by decide))

/-! ### Graph degrees and constructive degree-extraction bounds -/

/-- Induced degree of vertex `u` inside subset `S : Fin N → Bool`. -/
def degIn (N : Nat) (adj : Fin N → Fin N → Bool) (S : Fin N → Bool) (u : Fin N) : Nat :=
  cardBool N (fun w => S w && adj u w)

/-- l_infinity eigenvector degree extraction:
    If nonzero `v` is supported on `S`, `A` is supported on `adj` with `|A u w| <= W`,
    and `A v = lam * v` (`0 <= lam`), then some `u in S` satisfies `lam <= W * deg_S(u)`. -/
theorem eig_le_maxDeg_of_supported
    {N : Nat} (adj : Fin N → Fin N → Bool) (S : Fin N → Bool)
    (A : Fin N → Fin N → R) (W lam : R) (v : Fin N → R)
    (hlam : le zero lam)
    (hsuppA : ∀ u w, adj u w = false → A u w = zero)
    (hboundA : ∀ u w, le (abs (A u w)) W)
    (hsuppV : ∀ u, S u = false → v u = zero)
    (hnz : ∃ u0 : Fin N, v u0 ≠ zero)
    (heig : ∀ u : Fin N, matVec A v u = mul lam (v u)) :
    ∃ u : Fin N, S u = true ∧ le lam (mul W (ofNat (degIn N adj S u))) := by
  rcases hnz with ⟨u0, hu0⟩
  have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le u0.val) u0.isLt
  let uMax : Fin N := argMaxFin N hNpos (fun u => abs (v u))
  have hmax : ∀ w : Fin N, le (abs (v w)) (abs (v uMax)) :=
    le_argMaxFin N hNpos (fun u => abs (v u))
  have hvpos : lt zero (abs (v uMax)) := by
    have h0pos : lt zero (abs (v u0)) := abs_pos_of_ne_zero hu0
    have hle := hmax u0
    refine ⟨le_trans _ _ _ h0pos.1 hle, ?_⟩
    intro heq
    rw [← heq] at hle
    exact h0pos.2 (le_antisymm zero _ h0pos.1 hle)
  have hSuMax : S uMax = true := by
    cases hS : S uMax
    · have hv0 : v uMax = zero := hsuppV uMax hS
      rw [hv0, abs_zero] at hvpos
      exact absurd rfl hvpos.2
    · rfl
  refine ⟨uMax, hSuMax, ?_⟩
  -- lam * |v uMax| = |lam * v uMax| = |(A v) uMax| <= sum_w |A uMax w| * |v w| <= W * deg_S(uMax) * |v uMax|
  have hstep1 : mul lam (abs (v uMax)) = abs (matVec A v uMax) := by
    rw [heig uMax, abs_mul, abs_of_nonneg hlam]
  have hstep2 : le (abs (matVec A v uMax))
      (sumFin N (fun w => mul (if S w && adj uMax w then W else zero) (abs (v uMax)))) := by
    refine le_trans _ _ _ (abs_sumFin_le N _) ?_
    apply sumFin_le_sumFin
    intro w
    rw [abs_mul]
    cases hSw : S w
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul]
      rw [hsuppV w hSw, abs_zero, mul_zero]; exact le_refl zero
    · cases hadj : adj uMax w
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_mul]
        rw [hsuppA uMax w hadj, abs_zero, zero_mul]; exact le_refl zero
      · simp only [Bool.and_self, ↓reduceIte]
        have h1 : le (mul (abs (A uMax w)) (abs (v w))) (mul W (abs (v w))) :=
          mul_le_mul_of_nonneg_right (hboundA uMax w) (abs_nonneg (v w))
        have hWnn : le zero W := le_trans _ _ _ (abs_nonneg (A uMax w)) (hboundA uMax w)
        have h2 : le (mul W (abs (v w))) (mul W (abs (v uMax))) :=
          mul_le_mul_of_nonneg_left (hmax w) hWnn
        exact le_trans _ _ _ h1 h2
  have hstep3 : sumFin N (fun w => mul (if S w && adj uMax w then W else zero) (abs (v uMax))) =
      mul (mul W (ofNat (degIn N adj S uMax))) (abs (v uMax)) := by
    rw [sumFin_mul_right]
    congr 1
    unfold degIn
    rw [cardBool_sum_eq (R := R), ← sumFin_mul_left]
    apply sumFin_congr; intro w
    cases (S w && adj uMax w) <;> simp [mul_one, mul_zero]
  have hineq : le (mul lam (abs (v uMax))) (mul (mul W (ofNat (degIn N adj S uMax))) (abs (v uMax))) := by
    rw [hstep1, ← hstep3]
    exact hstep2
  exact le_of_mul_le_mul_right hineq hvpos

/-- l_2 Rayleigh quadratic-form upper bound by induced max-degree:
    For any undirected graph `adj`, bounded operator `A` (`|A u w| <= W`),
    and vector `v` supported on `S`,
    `quadForm N A v <= W * D * sumSq N v` whenever `forall u in S, deg_S(u) <= D`. -/
theorem quadForm_le_maxDeg_mul_sumSq
    {N : Nat} (adj : Fin N → Fin N → Bool) (S : Fin N → Bool)
    (A : Fin N → Fin N → R) (W : R) (v : Fin N → R) (D : Nat)
    (hadjSym : ∀ u w, adj u w = adj w u)
    (hW : le zero W)
    (hsuppA : ∀ u w, adj u w = false → A u w = zero)
    (hboundA : ∀ u w, le (abs (A u w)) W)
    (hsuppV : ∀ u, S u = false → v u = zero)
    (hdeg : ∀ u, S u = true → degIn N adj S u ≤ D) :
    le (quadForm N A v) (mul (mul W (ofNat D)) (sumSq N v)) := by
  apply le_of_double_le
  -- LHS: 2 * v^T A v = sum_u sum_w (2 * v_u * A_{uw} * v_w)
  have h2lhs : add (quadForm N A v) (quadForm N A v) =
      sumFin N (fun u => sumFin N (fun w =>
        add (mul (v u) (mul (A u w) (v w))) (mul (v u) (mul (A u w) (v w))))) := by
    unfold quadForm dotFin matVec
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_mul_left, ← sumFin_add]
  -- Pointwise bound: 2 * v_u * A_{uw} * v_w <= (if S u && S w && adj u w then W * (v_u^2 + v_w^2) else 0)
  have hpt : ∀ u w : Fin N,
      le (add (mul (v u) (mul (A u w) (v w))) (mul (v u) (mul (A u w) (v w))))
         (if S u && S w && adj u w then
            mul W (add (mul (v u) (v u)) (mul (v w) (v w)))
          else zero) := by
    intro u w
    cases hSu : S u
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hsuppV u hSu, zero_mul, add_zero]; exact le_refl zero
    · cases hSw : S w
      · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hsuppV w hSw, mul_zero, mul_zero, add_zero]; exact le_refl zero
      · cases hadj : adj u w
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hsuppA u w hadj, zero_mul, mul_zero, add_zero]; exact le_refl zero
        · simp only [Bool.and_self, ↓reduceIte]
          have h1 : le (mul (v u) (mul (A u w) (v w)))
                       (mul W (mul (abs (v u)) (abs (v w)))) := by
            have hle1 : le (mul (v u) (mul (A u w) (v w)))
                           (abs (mul (v u) (mul (A u w) (v w)))) := le_abs_self _
            rw [abs_mul, abs_mul] at hle1
            have hre : mul (abs (v u)) (mul (abs (A u w)) (abs (v w))) =
                       mul (abs (A u w)) (mul (abs (v u)) (abs (v w))) := by
              rw [← mul_assoc, mul_comm (abs (v u)) (abs (A u w)), mul_assoc]
            rw [hre] at hle1
            exact le_trans _ _ _ hle1 (mul_le_mul_of_nonneg_right (hboundA u w)
              (mul_nonneg _ _ (abs_nonneg _) (abs_nonneg _)))
          have h2 : le (add (mul (v u) (mul (A u w) (v w))) (mul (v u) (mul (A u w) (v w))))
                       (mul W (add (mul (abs (v u)) (abs (v w))) (mul (abs (v u)) (abs (v w))))) := by
            rw [left_distrib]
            exact add_le_add h1 h1
          have hamgm := two_mul_le_sq_add_sq (abs (v u)) (abs (v w))
          have hsqAbs : ∀ z : R, mul (abs z) (abs z) = mul z z := by
            intro z; rw [← abs_mul, abs_of_nonneg (sq_nonneg z)]
          rw [hsqAbs (v u), hsqAbs (v w)] at hamgm
          exact le_trans _ _ _ h2 (mul_le_mul_of_nonneg_left hamgm hW)
  have hbound1 : le (add (quadForm N A v) (quadForm N A v))
      (sumFin N (fun u => sumFin N (fun w =>
        if S u && S w && adj u w then
          mul W (add (mul (v u) (v u)) (mul (v w) (v w)))
        else zero))) := by
    rw [h2lhs]
    exact sumFin_le_sumFin (fun u => sumFin_le_sumFin (fun w => hpt u w))
  -- Split RHS into two identical sums using symmetry of `adj`
  have hsplit : sumFin N (fun u => sumFin N (fun w =>
        if S u && S w && adj u w then
          mul W (add (mul (v u) (v u)) (mul (v w) (v w)))
        else zero)) =
      add (sumFin N (fun u => mul (mul W (ofNat (degIn N adj S u))) (mul (v u) (v u))))
          (sumFin N (fun u => mul (mul W (ofNat (degIn N adj S u))) (mul (v u) (v u)))) := by
    have hterm : ∀ u w : Fin N,
        (if S u && S w && adj u w then mul W (add (mul (v u) (v u)) (mul (v w) (v w))) else zero) =
        add (if S u && S w && adj u w then mul W (mul (v u) (v u)) else zero)
            (if S u && S w && adj u w then mul W (mul (v w) (v w)) else zero) := by
      intro u w
      cases (S u && S w && adj u w) <;> simp [left_distrib, add_zero]
    have hA : sumFin N (fun u => sumFin N (fun w =>
        if S u && S w && adj u w then mul W (add (mul (v u) (v u)) (mul (v w) (v w))) else zero)) =
      add (sumFin N (fun u => sumFin N (fun w =>
            if S u && S w && adj u w then mul W (mul (v u) (v u)) else zero)))
          (sumFin N (fun u => sumFin N (fun w =>
            if S u && S w && adj u w then mul W (mul (v w) (v w)) else zero))) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro u
      rw [← sumFin_add]
      apply sumFin_congr; intro w
      exact hterm u w
    rw [hA]
    have hside1 : sumFin N (fun u => sumFin N (fun w =>
        if S u && S w && adj u w then mul W (mul (v u) (v u)) else zero)) =
        sumFin N (fun u => mul (mul W (ofNat (degIn N adj S u))) (mul (v u) (v u))) := by
      apply sumFin_congr; intro u
      cases hSu : S u
      · rw [hsuppV u hSu, mul_zero, mul_zero]
        calc
          sumFin N (fun w => if false && S w && adj u w then mul W zero else zero)
            = sumFin N (fun _ => (zero : R)) := by apply sumFin_congr; intro w; simp
          _ = zero := sumFin_zero N
          _ = mul (mul W (ofNat (degIn N adj S u))) zero := (mul_zero _).symm
      · unfold degIn
        rw [cardBool_sum_eq (R := R), ← sumFin_mul_left, ← sumFin_mul_right]
        apply sumFin_congr; intro w
        cases hSw : S w <;> cases hadj : adj u w <;> simp [mul_one, mul_zero, zero_mul]
    have hside2 : sumFin N (fun u => sumFin N (fun w =>
        if S u && S w && adj u w then mul W (mul (v w) (v w)) else zero)) =
        sumFin N (fun w => sumFin N (fun u =>
          if S w && S u && adj w u then mul W (mul (v w) (v w)) else zero)) := by
      rw [sumFin_comm]
      apply sumFin_congr; intro w
      apply sumFin_congr; intro u
      have hcond : (S u && S w && adj u w) = (S w && S u && adj w u) := by
        rw [hadjSym u w, Bool.and_comm (S u) (S w)]
      rw [hcond]
    rw [hside1, hside2, hside1]
  -- Bound each term `W * deg_S(u) * v_u^2 <= W * D * v_u^2`
  have hdegBound : le (sumFin N (fun u => mul (mul W (ofNat (degIn N adj S u))) (mul (v u) (v u))))
      (mul (mul W (ofNat D)) (sumSq N v)) := by
    unfold sumSq dotFin
    rw [← sumFin_mul_left]
    apply sumFin_le_sumFin; intro u
    cases hSu : S u
    · rw [hsuppV u hSu, mul_zero, mul_zero, mul_zero]; exact le_refl zero
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ofNat_le_ofNat (hdeg u hSu)) hW) (sq_nonneg (v u))
  rw [hsplit] at hbound1
  exact le_trans _ _ _ hbound1 (add_le_add hdegBound hdegBound)

end LinearAlgebra

end SignedInterlacing
