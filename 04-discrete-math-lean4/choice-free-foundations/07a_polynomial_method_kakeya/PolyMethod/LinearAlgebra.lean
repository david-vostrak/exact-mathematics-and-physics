-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import PolyMethod.Algebra

/-!
# Constructive Linear Algebra (Choice-Free Gaussian Elimination)

Proves `exists_nonzero_ker_of_lt`: over ANY field `K` with `[DecidableEq K]`,
every homogeneous linear system with `m` equations in `k` unknowns (`m < k`)
constructively admits a nonzero solution `v : Fin k → K` with ZERO `Classical.choice`.
-/

namespace PolyMethod

section LinearAlgebra

variable {K : Type u} [Field K] [DecidableEq K]

/-- Constructive Gaussian elimination: any `m × k` homogeneous linear system with `m < k`
over any field `K` admits a nonzero kernel vector. -/
theorem exists_nonzero_ker_of_lt :
    ∀ {m k : Nat}, m < k → (M : Fin m → Fin k → K) →
      ∃ v : Fin k → K, (∃ j : Fin k, v j ≠ 0) ∧
        ∀ i : Fin m, sumFin (fun j : Fin k => M i j * v j) = 0 := by
  intro m
  induction m with
  | zero =>
    intro k hk _
    let j0 : Fin k := ⟨0, hk⟩
    let v : Fin k → K := fun j => if j = j0 then 1 else 0
    refine ⟨v, ⟨j0, ?_⟩, fun i => Fin.elim0 i⟩
    simp only [v, ↓reduceIte]
    exact fun h => Field.zero_ne_one h.symm
  | succ m ih =>
    intro k hk M
    -- Search constructively for a nonzero entry in row 0.
    if hall0 : ∀ j ∈ finList k, M 0 j = 0 then
      -- Row 0 is identically zero; solve the remaining `m` equations!
      obtain ⟨v, hv_ne, hv_ker⟩ := ih (Nat.lt_of_succ_lt hk) (fun i : Fin m => M i.succ)
      refine ⟨v, hv_ne, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        apply sumFin_eq_zero
        intro j
        rw [hall0 j (mem_finList j), CommRing.zero_mul]
      | succ i' =>
        exact hv_ker i'
    else
      obtain ⟨p, _, hp_ne⟩ := exists_of_not_forall_mem hall0
      cases k with
      | zero => exact absurd hk (Nat.not_lt_zero _)
      | succ k' =>
        -- Eliminate column `p` from rows `1 .. m` using pivot `M 0 p ≠ 0`.
        let invP : K := Field.inv (M 0 p)
        let M' : Fin m → Fin k' → K :=
          fun i j => M i.succ (finSuccAbove p j) - M i.succ p * invP * M 0 (finSuccAbove p j)
        obtain ⟨v', ⟨j0, hj0⟩, hv'_ker⟩ := ih (Nat.lt_of_succ_lt_succ hk) M'
        let vp : K := -(invP * sumFin (fun j : Fin k' => M 0 (finSuccAbove p j) * v' j))
        -- Lift `v' : Fin k' → K` and `vp : K` to `v : Fin (k' + 1) → K`.
        let v : Fin (k' + 1) → K := fun q =>
          if hq : q = p then vp
          else if hlt : q.val < p.val then v' ⟨q.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.isLt)⟩
          else v' ⟨q.val - 1, by
            have hne : q.val ≠ p.val := fun h => hq (Fin.ext h)
            have hge : p.val ≤ q.val := Nat.le_of_not_lt hlt
            have hgt : p.val < q.val := Nat.lt_of_le_of_ne hge (Ne.symm hne)
            have hpos : 0 < q.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
            exact Nat.lt_of_succ_lt_succ (by rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]; exact q.isLt)⟩
        have hv_p : v p = vp := by simp [v]
        have hv_above : ∀ j : Fin k', v (finSuccAbove p j) = v' j := by
          intro j
          have hne : finSuccAbove p j ≠ p := finSuccAbove_ne p j
          simp only [v, hne, ↓reduceDIte]
          simp only [finSuccAbove]
          if hlt : j.val < p.val then
            simp only [hlt, ↓reduceIte, ↓reduceDIte]
          else
            have hnot : ¬ (j.val + 1 < p.val) := fun h => hlt (Nat.lt_of_succ_lt h)
            simp only [hlt, ↓reduceIte, hnot, ↓reduceDIte]
            congr 1
        refine ⟨v, ⟨finSuccAbove p j0, ?_⟩, ?_⟩
        · rw [hv_above j0]; exact hj0
        · intro i
          rw [sumFin_succAbove p]
          rw [hv_p]
          have htail_eq : sumFin (fun j : Fin k' => M i (finSuccAbove p j) * v (finSuccAbove p j)) =
                          sumFin (fun j : Fin k' => M i (finSuccAbove p j) * v' j) := by
            apply sumFin_congr
            intro j
            rw [hv_above j]
          rw [htail_eq]
          cases i using Fin.cases with
          | zero =>
            simp only [vp]
            rw [CommRing.mul_neg, ← CommRing.mul_assoc, Field.mul_inv_cancel (M 0 p) hp_ne,
                CommRing.one_mul, CommRing.neg_add_cancel]
          | succ i' =>
            have hker := hv'_ker i'
            have hM'_expand :
                sumFin (fun j : Fin k' => M' i' j * v' j) =
                sumFin (fun j : Fin k' => M i'.succ (finSuccAbove p j) * v' j) -
                (M i'.succ p * invP) * sumFin (fun j : Fin k' => M 0 (finSuccAbove p j) * v' j) := by
              have h1 : (fun j : Fin k' => M' i' j * v' j) =
                        (fun j : Fin k' => M i'.succ (finSuccAbove p j) * v' j -
                          (M i'.succ p * invP) * (M 0 (finSuccAbove p j) * v' j)) := by
                funext j
                simp only [M', CommRing.sub_mul, CommRing.mul_assoc]
              rw [h1, sumFin_sub, sumFin_mul_left]
            rw [hM'_expand] at hker
            have hterm : M i'.succ p * vp =
                -((M i'.succ p * invP) * sumFin (fun j : Fin k' => M 0 (finSuccAbove p j) * v' j)) := by
              simp only [vp]
              rw [CommRing.mul_neg, CommRing.mul_assoc]
            rw [hterm, CommRing.add_comm]
            exact hker

/-- List-indexed wrapper for `exists_nonzero_ker_of_lt`: given `rows : List α`, `cols : List β`
with `rows.length < cols.length` and `entry : α → β → K`, there exists a nonzero vector
`c : β → K` supported on `cols` (`∃ b ∈ cols, c b ≠ 0`) with `∀ a ∈ rows, ∑_{b ∈ cols} entry a b * c b = 0`. -/
theorem exists_nonzero_list_ker_of_lt {α : Type u1} {β : Type u2} [DecidableEq β]
    (rows : List α) (cols : List β) (hcols_nd : cols.Nodup)
    (hlt : rows.length < cols.length) (entry : α → β → K) :
    ∃ c : β → K, (∃ b ∈ cols, c b ≠ 0) ∧
      ∀ a ∈ rows, listSum (cols.map (fun b => entry a b * c b)) = 0 := by
  let M : Fin rows.length → Fin cols.length → K :=
    fun i j => entry rows[i] cols[j]
  obtain ⟨v, ⟨j0, hj0⟩, hv_ker⟩ := exists_nonzero_ker_of_lt hlt M
  -- Build `c : β → K` by looking up `b` in `cols` via `idxOf`.
  let c : β → K := fun b =>
    if h : cols.idxOf b < cols.length then v ⟨cols.idxOf b, h⟩ else 0
  have hc_get : ∀ j : Fin cols.length, c cols[j] = v j := by
    intro j
    have hidx : cols.idxOf cols[j] = j.val := List.Nodup.idxOf_getElem hcols_nd j.val j.isLt
    simp only [c, hidx, j.isLt, ↓reduceDIte]
  have hsum_eq : ∀ (l : List β) (f : β → K),
      listSum (l.map f) = sumFin (fun j : Fin l.length => f l[j.val]) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro f
      rw [List.map_cons, listSum_cons, sumFin_succ]
      congr 1
      exact ih f
  refine ⟨c, ⟨cols[j0], List.getElem_mem j0.isLt, ?_⟩, ?_⟩
  · rw [hc_get j0]; exact hj0
  · intro a ha
    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem ha
    rw [hsum_eq cols]
    have hcongr : sumFin (fun j : Fin cols.length => entry a cols[j.val] * c cols[j.val]) =
                  sumFin (fun j : Fin cols.length => M ⟨i, hi_lt⟩ j * v j) := by
      apply sumFin_congr
      intro j
      change entry a cols[j] * c cols[j] = entry rows[i] cols[j] * v j
      rw [hi_eq, hc_get j]
    rw [hcongr]
    exact hv_ker ⟨i, hi_lt⟩

end LinearAlgebra

end PolyMethod
