-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  CombinatorialDuality.BirkhoffVonNeumann
  Choice-free universal proofs of the Birkhoff-von Neumann Doubly Stochastic
  Decomposition Theorem for all `n ≥ 1`, both for scaled non-negative integer
  matrices and for exact non-negative rational (`QNN`) doubly stochastic matrices.
-/

import CombinatorialDuality.HallMarriage

namespace CombinatorialDuality

/-! ### Part A: Scaled Non-Negative Integer Birkhoff-von Neumann Theorem -/

/-- Number of strictly positive entries in an `n × n` `Nat` matrix. -/
def matNnz {n : Nat} (M : Fin n → Fin n → Nat) : Nat :=
  finSum n (fun i => finSum n (fun j => if 0 < M i j then 1 else 0))

/-- Weighted sum of permutation matrices evaluated at `(i, j)`. -/
def permMatrixSum {n : Nat} (decomp : List (Nat × Perm n)) (i j : Fin n) : Nat :=
  (decomp.map (fun p => if p.2.fn i = j then p.1 else 0)).sum

/-- Total weight of a permutation decomposition. -/
def decompWeightSum {n : Nat} (decomp : List (Nat × Perm n)) : Nat :=
  (decomp.map Prod.fst).sum

/-- Constructive Birkhoff-von Neumann induction on the support size `matNnz M`. -/
theorem birkhoff_nat_induction (n' : Nat) (fuel : Nat) :
    ∀ (M : Fin (n' + 1) → Fin (n' + 1) → Nat) (S : Nat),
      matNnz M ≤ fuel →
      (∀ i, finSum (n' + 1) (fun j => M i j) = S) →
      (∀ j, finSum (n' + 1) (fun i => M i j) = S) →
      ∃ decomp : List (Nat × Perm (n' + 1)),
        (∀ p ∈ decomp, 0 < p.1) ∧
        decompWeightSum decomp = S ∧
        decomp.length ≤ matNnz M ∧
        (∀ i j, M i j = permMatrixSum decomp i j) := by
  induction fuel with
  | zero =>
    intro M S hfuel hRow _
    have hnnz0 : matNnz M = 0 := Nat.eq_zero_of_le_zero hfuel
    have hM0 : ∀ i j, M i j = 0 := by
      intro i j
      have h1 := finSum_eq_zero_iff.mp hnnz0 i
      have h2 := finSum_eq_zero_iff.mp h1 j
      by_cases hpos : 0 < M i j
      · simp [hpos] at h2
      · omega
    have hS0 : S = 0 := by
      have hi := hRow ⟨0, Nat.zero_lt_succ n'⟩
      rw [finSum_congr (fun j => hM0 ⟨0, Nat.zero_lt_succ n'⟩ j), finSum_zero] at hi
      exact hi.symm
    refine ⟨[], (fun _ h => nomatch h), by simp [decompWeightSum, hS0], Nat.zero_le _, ?_⟩
    intro i j
    simp [permMatrixSum, hM0 i j]
  | succ fuel ih =>
    intro M S hfuel hRow hCol
    cases S with
    | zero =>
      have hM0 : ∀ i j, M i j = 0 := by
        intro i j
        have hle : M i j ≤ finSum (n' + 1) (fun k => M i k) := finSum_le_of_mem (fun k => M i k) j
        rw [hRow i] at hle
        omega
      refine ⟨[], (fun _ h => nomatch h), rfl, Nat.zero_le _, ?_⟩
      intro i j
      simp [permMatrixSum, hM0 i j]
    | succ S' =>
      let S := S' + 1
      have hSpos : 0 < S := Nat.zero_lt_succ S'
      let πw := doublyStochasticSupportPerm M S hSpos hRow hCol
      let π : Perm (n' + 1) := πw.1
      have hπPos : ∀ i, 0 < M i (π.fn i) := πw.2
      let i₀ : Fin (n' + 1) := finArgmin n' (fun i => M i (π.fn i))
      let c : Nat := M i₀ (π.fn i₀)
      have hcPos : 0 < c := hπPos i₀
      have hcLe : ∀ i, c ≤ M i (π.fn i) := fun i => finArgmin_le (fun k => M k (π.fn k)) i
      have hcLeS : c ≤ S := by
        have hle := finSum_le_of_mem (fun j => M i₀ j) (π.fn i₀)
        rw [hRow i₀] at hle
        exact hle
      -- Subtract `c * P_π` from `M`.
      let M' : Fin (n' + 1) → Fin (n' + 1) → Nat :=
        fun i j => if π.fn i = j then M i j - c else M i j
      have hRow' : ∀ i, finSum (n' + 1) (fun j => M' i j) = S - c := by
        intro i
        have hu := finSum_update_eq (fun j => M i j) (π.fn i) (M i (π.fn i) - c)
        have hconv : finSum (n' + 1) (fun j => if j = π.fn i then M i (π.fn i) - c else M i j) =
            finSum (n' + 1) (fun j => M' i j) := by
          apply finSum_congr
          intro j
          dsimp only [M']
          by_cases h : j = π.fn i
          · subst h; simp
          · have h' : π.fn i ≠ j := fun heq => h heq.symm
            simp [h, h']
        rw [hconv, hRow i] at hu
        have hci := hcLe i
        omega
      have hCol' : ∀ j, finSum (n' + 1) (fun i => M' i j) = S - c := by
        intro j
        have hu := finSum_update_eq (fun i => M i j) (π.inv j) (M (π.inv j) j - c)
        have hconv : finSum (n' + 1) (fun i => if i = π.inv j then M (π.inv j) j - c else M i j) =
            finSum (n' + 1) (fun i => M' i j) := by
          apply finSum_congr
          intro i
          dsimp only [M']
          by_cases h : i = π.inv j
          · subst h; simp [π.right_inv]
          · have h' : π.fn i ≠ j := by
              intro heq
              apply h
              have := congrArg π.inv heq
              rw [π.left_inv] at this
              exact this
            simp [h, h']
        rw [hconv, hCol j] at hu
        have hcj : c ≤ M (π.inv j) j := by
          have h := hcLe (π.inv j)
          rw [π.right_inv] at h
          exact h
        omega
      have hNnzLt : matNnz M' < matNnz M := by
        unfold matNnz
        apply finSum_lt_of_le_of_lt _ i₀
        · apply finSum_lt_of_le_of_lt _ (π.fn i₀)
          · have h0 : M' i₀ (π.fn i₀) = 0 := by simp [M', c]
            simp [h0, hπPos i₀]
          · intro j
            dsimp only [M']
            by_cases h : π.fn i₀ = j
            · subst h
              by_cases h1 : 0 < M i₀ (π.fn i₀) - c <;> by_cases h2 : 0 < M i₀ (π.fn i₀) <;> simp [h1, h2]
              omega
            · simp [h]
        · intro i
          apply finSum_mono
          intro j
          dsimp only [M']
          by_cases h : π.fn i = j
          · subst h
            by_cases h1 : 0 < M i (π.fn i) - c <;> by_cases h2 : 0 < M i (π.fn i) <;> simp [h1, h2]
            omega
          · simp [h]
      rcases ih M' (S - c) (by omega) hRow' hCol' with
        ⟨rest, hPosRest, hSumRest, hLenRest, hEqRest⟩
      refine ⟨(c, π) :: rest, ?_, ?_, ?_, ?_⟩
      · intro p hp
        cases hp with
        | head => exact hcPos
        | tail _ hmem => exact hPosRest p hmem
      · simp only [decompWeightSum, List.map_cons, List.sum_cons]
        change c + decompWeightSum rest = S
        rw [hSumRest]
        omega
      · simp only [List.length_cons]
        omega
      · intro i j
        simp only [permMatrixSum, List.map_cons, List.sum_cons]
        change M i j = (if π.fn i = j then c else 0) + permMatrixSum rest i j
        rw [← hEqRest i j]
        dsimp only [M']
        by_cases h : π.fn i = j
        · subst h
          have hci := hcLe i
          simp only [↓reduceIte]
          omega
        · simp [h]

/-- **THEOREM 4A — Universal Exact Integer Birkhoff-von Neumann Theorem (all `n ≥ 1`, all `S : Nat`).**
    Every `n × n` non-negative integer matrix with all row sums and all column sums equal to `S`
    decomposes into a sum of positively weighted permutation matrices whose weights sum to `S`,
    with at most `matNnz M` (hence at most `n^2`) terms. -/
theorem birkhoff_von_neumann_nat_all_n (n : Nat) (hn : 0 < n)
    (M : Fin n → Fin n → Nat) (S : Nat)
    (hRow : ∀ i, finSum n (fun j => M i j) = S)
    (hCol : ∀ j, finSum n (fun i => M i j) = S) :
    ∃ decomp : List (Nat × Perm n),
      (∀ p ∈ decomp, 0 < p.1) ∧
      decompWeightSum decomp = S ∧
      decomp.length ≤ matNnz M ∧
      (∀ i j, M i j = permMatrixSum decomp i j) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n' =>
    exact birkhoff_nat_induction n' (matNnz M) M S (Nat.le_refl _) hRow hCol

/-! ### Part B: Choice-Free Exact Non-Negative Rationals (`QNN`) and Rational Birkhoff-von Neumann -/

/-- Exact non-negative rational number `num / den` (`den > 0`), choice-free. -/
structure QNN where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- Exact rational equality `a.num / a.den = b.num / b.den`. -/
def QNN.eqv (a b : QNN) : Prop :=
  a.num * b.den = b.num * a.den

theorem QNN.eqv_refl (a : QNN) : QNN.eqv a a := rfl

theorem QNN.eqv_symm {a b : QNN} (h : QNN.eqv a b) : QNN.eqv b a := h.symm

theorem QNN.eqv_trans {a b c : QNN} (h1 : QNN.eqv a b) (h2 : QNN.eqv b c) :
    QNN.eqv a c := by
  unfold QNN.eqv at *
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by
          rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by
          rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by
          rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.den_pos hmul

def QNN.zero : QNN := ⟨0, 1, Nat.zero_lt_one⟩
def QNN.one  : QNN := ⟨1, 1, Nat.zero_lt_one⟩

def QNN.add (a b : QNN) : QNN :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QNN.pos (a : QNN) : Prop := 0 < a.num

/-- Exact rational finite sum over `Fin n`. -/
def qFinSum : (n : Nat) → (Fin n → QNN) → QNN
  | 0, _ => QNN.zero
  | n + 1, f => QNN.add (qFinSum n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Exact rational sum of a list. -/
def qListSum : List QNN → QNN
  | [] => QNN.zero
  | x :: xs => QNN.add x (qListSum xs)

/-- Exact rational weighted sum of permutation matrices evaluated at `(i, j)`. -/
def qPermMatrixSum {n : Nat} (decomp : List (QNN × Perm n)) (i j : Fin n) : QNN :=
  qListSum (decomp.map (fun p => if p.2.fn i = j then p.1 else QNN.zero))

/-- Finite product over `Fin n`. -/
def finProd : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => finProd n (fun i => f i.castSucc) * f (Fin.last n)

theorem finProd_pos {n : Nat} {f : Fin n → Nat} (h : ∀ i, 0 < f i) :
    0 < finProd n f := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    simp only [finProd]
    exact Nat.mul_pos (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem dvd_finProd {n : Nat} (f : Fin n → Nat) (j : Fin n) :
    f j ∣ finProd n f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finProd]
    refine Fin.lastCases ?_ ?_ j
    · exact Nat.dvd_mul_left (f (Fin.last n)) _
    · intro k
      exact Nat.dvd_trans (ih (fun i => f i.castSucc) k) (Nat.dvd_mul_right _ _)

/-- Exact scaling compatibility for `qFinSum` with a common denominator `D`. -/
theorem qFinSum_eqv_scaled {n : Nat} (D : Nat) (hD : 0 < D)
    (a : Fin n → Nat) (f : Fin n → QNN)
    (hscale : ∀ i, QNN.eqv ⟨a i, D, hD⟩ (f i)) :
    QNN.eqv ⟨finSum n a, D, hD⟩ (qFinSum n f) := by
  induction n with
  | zero =>
    simp [finSum, qFinSum, QNN.eqv, QNN.zero]
  | succ n ih =>
    have h1 : finSum n (fun i => a i.castSucc) * (qFinSum n (fun i => f i.castSucc)).den =
        (qFinSum n (fun i => f i.castSucc)).num * D :=
      ih (fun i => a i.castSucc) (fun i => f i.castSucc) (fun i => hscale i.castSucc)
    have h2 : a (Fin.last n) * (f (Fin.last n)).den = (f (Fin.last n)).num * D :=
      hscale (Fin.last n)
    simp only [finSum, qFinSum, QNN.eqv, QNN.add]
    let q1 := qFinSum n (fun i => f i.castSucc)
    let q2 := f (Fin.last n)
    let s1 := finSum n (fun i => a i.castSucc)
    let s2 := a (Fin.last n)
    change (s1 + s2) * (q1.den * q2.den) = (q1.num * q2.den + q2.num * q1.den) * D
    calc (s1 + s2) * (q1.den * q2.den)
        = s1 * (q1.den * q2.den) + s2 * (q1.den * q2.den) := Nat.add_mul _ _ _
      _ = (s1 * q1.den) * q2.den + (s2 * q2.den) * q1.den := by
          rw [← Nat.mul_assoc, Nat.mul_comm q1.den q2.den, ← Nat.mul_assoc]
      _ = (q1.num * D) * q2.den + (q2.num * D) * q1.den := by rw [h1, h2]
      _ = (q1.num * q2.den) * D + (q2.num * q1.den) * D := by
          rw [Nat.mul_right_comm q1.num D q2.den, Nat.mul_right_comm q2.num D q1.den]
      _ = (q1.num * q2.den + q2.num * q1.den) * D := (Nat.add_mul _ _ _).symm

/-- Exact scaling compatibility for `qListSum` with a common denominator `D`. -/
theorem qListSum_eqv_scaled (D : Nat) (hD : 0 < D) (xs : List Nat) (qs : List QNN)
    (hlen : xs.length = qs.length)
    (hmatch : ∀ (k : Nat) (h1 : k < xs.length) (h2 : k < qs.length),
      QNN.eqv ⟨xs[k], D, hD⟩ qs[k]) :
    QNN.eqv ⟨xs.sum, D, hD⟩ (qListSum qs) := by
  induction xs generalizing qs with
  | nil =>
    cases qs with
    | nil => simp only [List.sum_nil, qListSum, QNN.eqv, QNN.zero, Nat.zero_mul]
    | cons _ _ =>
      simp only [List.length_nil, List.length_cons] at hlen
      exact False.elim (Nat.noConfusion hlen)
  | cons x xs ih =>
    cases qs with
    | nil =>
      simp only [List.length_nil, List.length_cons] at hlen
      exact False.elim (Nat.noConfusion hlen)
    | cons q qs =>
      have hlen' : xs.length = qs.length := by
        simp only [List.length_cons] at hlen
        exact Nat.succ.inj hlen
      have hhead : x * q.den = q.num * D :=
        hmatch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have htail : xs.sum * (qListSum qs).den = (qListSum qs).num * D :=
        ih qs hlen' (fun k h1 h2 => hmatch (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      simp only [List.sum_cons, qListSum, QNN.eqv, QNN.add]
      let qt := qListSum qs
      change (x + xs.sum) * (q.den * qt.den) = (q.num * qt.den + qt.num * q.den) * D
      calc (x + xs.sum) * (q.den * qt.den)
          = x * (q.den * qt.den) + xs.sum * (q.den * qt.den) := Nat.add_mul _ _ _
        _ = (x * q.den) * qt.den + (xs.sum * qt.den) * q.den := by
            rw [← Nat.mul_assoc, Nat.mul_comm q.den qt.den, ← Nat.mul_assoc]
        _ = (q.num * D) * qt.den + (qt.num * D) * q.den := by rw [hhead, htail]
        _ = (q.num * qt.den) * D + (qt.num * q.den) * D := by
            rw [Nat.mul_right_comm q.num D qt.den, Nat.mul_right_comm qt.num D q.den]
        _ = (q.num * qt.den + qt.num * q.den) * D := (Nat.add_mul _ _ _).symm

/-- **THEOREM 4B — Universal Exact Rational Birkhoff-von Neumann Theorem (all `n ≥ 1`).**
    Every `n × n` exact non-negative rational doubly stochastic matrix `M`
    (all row sums and all column sums equal to `1`) is an exact convex combination
    of permutation matrices `M = ∑ r, w_r P_{π_r}` with `w_r > 0`, `∑ w_r = 1`,
    and at most `n^2` terms. Zero `Real`, zero `Classical.choice`, `Init`-only. -/
theorem birkhoff_von_neumann_exact_all_n (n : Nat) (hn : 0 < n)
    (M : Fin n → Fin n → QNN)
    (hRow : ∀ i, QNN.eqv (qFinSum n (fun j => M i j)) QNN.one)
    (hCol : ∀ j, QNN.eqv (qFinSum n (fun i => M i j)) QNN.one) :
    ∃ decomp : List (QNN × Perm n),
      (∀ p ∈ decomp, QNN.pos p.1) ∧
      QNN.eqv (qListSum (decomp.map Prod.fst)) QNN.one ∧
      decomp.length ≤ n * n ∧
      (∀ i j, QNN.eqv (M i j) (qPermMatrixSum decomp i j)) := by
  let D : Nat := finProd n (fun i => finProd n (fun j => (M i j).den))
  have hDpos : 0 < D := finProd_pos (fun i => finProd_pos (fun j => (M i j).den_pos))
  have hDvd : ∀ i j, (M i j).den ∣ D := fun i j =>
    Nat.dvd_trans (dvd_finProd (fun k => (M i k).den) j)
      (dvd_finProd (fun r => finProd n (fun k => (M r k).den)) i)
  let A : Fin n → Fin n → Nat := fun i j => (M i j).num * (D / (M i j).den)
  have hScale : ∀ i j, QNN.eqv ⟨A i j, D, hDpos⟩ (M i j) := by
    intro i j
    unfold QNN.eqv
    dsimp only [A]
    rw [Nat.mul_assoc, Nat.div_mul_cancel (hDvd i j)]
  have hARow : ∀ i, finSum n (fun j => A i j) = D := by
    intro i
    have h1 := qFinSum_eqv_scaled D hDpos (fun j => A i j) (fun j => M i j) (fun j => hScale i j)
    have h2 := QNN.eqv_trans h1 (hRow i)
    unfold QNN.eqv QNN.one at h2
    simpa using h2
  have hACol : ∀ j, finSum n (fun i => A i j) = D := by
    intro j
    have h1 := qFinSum_eqv_scaled D hDpos (fun i => A i j) (fun i => M i j) (fun i => hScale i j)
    have h2 := QNN.eqv_trans h1 (hCol j)
    unfold QNN.eqv QNN.one at h2
    simpa using h2
  rcases birkhoff_von_neumann_nat_all_n n hn A D hARow hACol with
    ⟨ndecomp, hNpos, hNsum, hNlen, hNeq⟩
  let qdecomp : List (QNN × Perm n) := ndecomp.map (fun p => (⟨p.1, D, hDpos⟩, p.2))
  have hnnz_le : matNnz A ≤ n * n := by
    unfold matNnz
    have h1 : finSum n (fun i => finSum n (fun j => if 0 < A i j then 1 else 0)) ≤
        finSum n (fun _ => n) := by
      apply finSum_mono
      intro i
      have h2 := finSum_mono (n := n) (f := fun j => if 0 < A i j then 1 else 0) (g := fun _ => 1)
        (fun j => by by_cases h : 0 < A i j <;> simp [h])
      rw [finSum_const, Nat.mul_one] at h2
      exact h2
    rw [finSum_const] at h1
    exact h1
  refine ⟨qdecomp, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨np, hnp, rfl⟩
    exact hNpos np hnp
  · have hEqv : QNN.eqv ⟨decompWeightSum ndecomp, D, hDpos⟩
        (qListSum (qdecomp.map Prod.fst)) := by
      unfold decompWeightSum
      apply qListSum_eqv_scaled D hDpos (ndecomp.map Prod.fst) (qdecomp.map Prod.fst)
      · simp [qdecomp]
      · intro k h1 h2
        simp [qdecomp, QNN.eqv]
    have hOne : QNN.eqv ⟨decompWeightSum ndecomp, D, hDpos⟩ QNN.one := by
      unfold QNN.eqv QNN.one
      simp [hNsum]
    exact QNN.eqv_trans (QNN.eqv_symm hEqv) hOne
  · simp only [qdecomp, List.length_map]
    exact Nat.le_trans hNlen hnnz_le
  · intro i j
    have hListEq : QNN.eqv ⟨permMatrixSum ndecomp i j, D, hDpos⟩
        (qPermMatrixSum qdecomp i j) := by
      unfold permMatrixSum qPermMatrixSum
      apply qListSum_eqv_scaled D hDpos
      · simp [qdecomp]
      · intro k h1 h2
        simp only [qdecomp, List.map_map, List.getElem_map]
        by_cases h : (ndecomp[k]'(by simp at h1; exact h1)).2.fn i = j
        · simp [h, QNN.eqv]
        · simp [h, QNN.eqv, QNN.zero]
    have hAij : QNN.eqv ⟨permMatrixSum ndecomp i j, D, hDpos⟩ (M i j) := by
      rw [← hNeq i j]
      exact hScale i j
    exact QNN.eqv_trans (QNN.eqv_symm hAij) hListEq

end CombinatorialDuality
