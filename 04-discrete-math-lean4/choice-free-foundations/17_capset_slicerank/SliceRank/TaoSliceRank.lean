-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import SliceRank.ZMod3
import SliceRank.FinSum
import SliceRank.LinearAlgebraF3

namespace SliceRank

/-- Constructive enumeration of the support of a vector `c : Fin n → F3`. -/
def suppIdx : {n : Nat} → (c : Fin n → F3) → Fin (suppCount c) → Fin n
  | 0, _, a => Fin.elim0 a
  | m + 1, c, a =>
    if h0 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ F3.z0 then
      if ha : a.val = 0 then
        ⟨0, Nat.zero_lt_succ m⟩
      else
        (suppIdx (fun i : Fin m => c i.succ)
          ⟨a.val - 1, by
            have hlt := a.isLt
            simp only [suppCount, ite_of_true h0] at hlt
            omega⟩).succ
    else
      (suppIdx (fun i : Fin m => c i.succ)
        ⟨a.val, by
          have hlt := a.isLt
          simp only [suppCount, ite_of_false h0] at hlt
          omega⟩).succ

theorem suppIdx_nonzero :
    ∀ {n : Nat} (c : Fin n → F3) (a : Fin (suppCount c)),
      c (suppIdx c a) ≠ F3.z0
  | 0, _, a => Fin.elim0 a
  | m + 1, c, a => by
    unfold suppIdx
    split
    · rename_i h0
      split
      · exact h0
      · exact suppIdx_nonzero (fun i : Fin m => c i.succ) _
    · exact suppIdx_nonzero (fun i : Fin m => c i.succ) _

theorem suppIdx_inj :
    ∀ {n : Nat} (c : Fin n → F3) (a b : Fin (suppCount c)),
      suppIdx c a = suppIdx c b → a = b
  | 0, _, a, _, _ => Fin.elim0 a
  | m + 1, c, a, b, heq => by
    unfold suppIdx at heq
    by_cases h0 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ F3.z0
    · simp only [dite_of_true h0] at heq
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · apply Fin.ext; omega
      · simp only [dite_of_true ha, dite_of_false hb] at heq
        have hv : 0 = (suppIdx (fun i : Fin m => c i.succ) _).val + 1 := congrArg Fin.val heq
        omega
      · simp only [dite_of_false ha, dite_of_true hb] at heq
        have hv : (suppIdx (fun i : Fin m => c i.succ) _).val + 1 = 0 := congrArg Fin.val heq
        omega
      · simp only [dite_of_false ha, dite_of_false hb] at heq
        have hsub : suppIdx (fun i : Fin m => c i.succ)
            ⟨a.val - 1, by
              have hlt := a.isLt; simp only [suppCount, ite_of_true h0] at hlt; omega⟩ =
            suppIdx (fun i : Fin m => c i.succ)
            ⟨b.val - 1, by
              have hlt := b.isLt; simp only [suppCount, ite_of_true h0] at hlt; omega⟩ := by
          apply Fin.ext
          have hv := congrArg Fin.val heq
          show _ = _
          exact Nat.succ.inj hv
        have hab := suppIdx_inj (fun i : Fin m => c i.succ) _ _ hsub
        apply Fin.ext
        have hv : a.val - 1 = b.val - 1 := congrArg Fin.val hab
        omega
    · simp only [dite_of_false h0] at heq
      have hsub : suppIdx (fun i : Fin m => c i.succ)
          ⟨a.val, by
            have hlt := a.isLt; simp only [suppCount, ite_of_false h0] at hlt; omega⟩ =
          suppIdx (fun i : Fin m => c i.succ)
          ⟨b.val, by
            have hlt := b.isLt; simp only [suppCount, ite_of_false h0] at hlt; omega⟩ := by
        apply Fin.ext
        exact Nat.succ.inj (congrArg Fin.val heq)
      have hab := suppIdx_inj (fun i : Fin m => c i.succ) _ _ hsub
      apply Fin.ext
      exact congrArg (fun x : Fin (suppCount (fun i : Fin m => c i.succ)) => x.val) hab

/-- The diagonal 3-tensor `δ(x, y, z) = 1` iff `x = y = z`, `0` otherwise. -/
def diagTensor (n : Nat) (x y z : Fin n) : F3 :=
  if x = y ∧ y = z then F3.z1 else F3.z0

/-- **Tao's Slice-Rank Lemma over F_3** (Terence Tao, 2016 — 100% choice-free, Init-only):
    If the `n × n × n` diagonal 3-tensor over `F_3` is expressed as a sum of
    `r1` x-slices, `r2` y-slices, and `r3` z-slices, then `n ≤ r1 + r2 + r3`. -/
theorem tao_slice_rank_diag_bound
    (n r1 r2 r3 : Nat)
    (f : Fin r1 → Fin n → F3) (g : Fin r1 → Fin n → Fin n → F3)
    (u : Fin r2 → Fin n → F3) (v : Fin r2 → Fin n → Fin n → F3)
    (p : Fin r3 → Fin n → F3) (q : Fin r3 → Fin n → Fin n → F3)
    (hdecomp : ∀ x y z : Fin n,
      diagTensor n x y z =
        finSum (fun i : Fin r1 => f i x * g i y z) +
        finSum (fun j : Fin r2 => u j y * v j x z) +
        finSum (fun k : Fin r3 => p k z * q k x y)) :
    n ≤ r1 + r2 + r3 := by
  by_cases hle : n ≤ r1 + r2 + r3
  · exact hle
  · exfalso
    have hgt : r1 + r2 + r3 < n := Nat.lt_of_not_le hle
    -- Step 1: Find `c : Fin n → F3` annihilating all `r1` slices `f i` with `|supp(c)| ≥ n - r1`.
    obtain ⟨c, hker_c, hsupp_c⟩ := exists_ker_with_large_supp r1 n f
    let s : Nat := suppCount c
    have hs_gt : r2 + r3 < s := by omega
    let supp : Fin s → Fin n := suppIdx c
    -- Step 2: Build the `(r2 + r3) × s` matrix `B` on the support of `c`:
    --   row `j < r2`:       `z' ↦ ∑_x c x * v j x (supp z')`
    --   row `r2 + k`:       `z' ↦ p k (supp z')`
    let B : Fin (r2 + r3) → Fin s → F3 := fun row z' =>
      if h : row.val < r2 then
        finSum (fun x : Fin n => c x * v ⟨row.val, h⟩ x (supp z'))
      else
        p ⟨row.val - r2, by omega⟩ (supp z')
    obtain ⟨w, hker_w, a0, hwa0⟩ := exists_nonzero_ker_of_lt hs_gt B
    have hker_v : ∀ j : Fin r2,
        finSum (fun z' : Fin s => finSum (fun x : Fin n => c x * v j x (supp z')) * w z') = F3.z0 := by
      intro j
      have h := hker_w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right r2 r3)⟩
      rw [← h]
      apply finSum_ext
      intro z'
      show _ = B ⟨j.val, _⟩ z' * w z'
      simp only [B, dite_of_true j.isLt]
    have hker_p : ∀ k : Fin r3,
        finSum (fun z' : Fin s => p k (supp z') * w z') = F3.z0 := by
      intro k
      have h := hker_w ⟨r2 + k.val, Nat.add_lt_add_left k.isLt r2⟩
      rw [← h]
      apply finSum_ext
      intro z'
      show _ = B ⟨r2 + k.val, _⟩ z' * w z'
      have hnot : ¬ (r2 + k.val < r2) := by omega
      simp only [B, dite_of_false hnot]
      have hsub : r2 + k.val - r2 = k.val := by omega
      congr 2
      apply Fin.ext
      exact hsub.symm
    -- Step 3: Evaluate `E = ∑_{z'} (∑_x c x * diagTensor n x (supp a0) (supp z')) * w z'` two ways.
    -- Way A (direct from diagTensor): `E = c (supp a0) * w a0 ≠ 0`.
    have hLHS :
        finSum (fun z' : Fin s =>
          finSum (fun x : Fin n => c x * diagTensor n x (supp a0) (supp z')) * w z') =
        c (supp a0) * w a0 := by
      have hinner : ∀ z' : Fin s,
          finSum (fun x : Fin n => c x * diagTensor n x (supp a0) (supp z')) * w z' =
          if z' = a0 then c (supp a0) * w z' else F3.z0 := by
        intro z'
        by_cases hz : z' = a0
        · subst hz
          rw [ite_of_true rfl]
          have hd : finSum (fun x : Fin n => c x * diagTensor n x (supp z') (supp z')) = c (supp z') := by
            have h1 : finSum (fun x : Fin n => c x * diagTensor n x (supp z') (supp z')) =
                finSum (fun x : Fin n => if x = supp z' then c x else F3.z0) := by
              apply finSum_ext
              intro x
              unfold diagTensor
              by_cases hx : x = supp z'
              · rw [ite_of_true ⟨hx, rfl⟩, ite_of_true hx, F3.mul_one]
              · rw [ite_of_false (fun h => hx h.1), ite_of_false hx, F3.mul_zero]
            rw [h1, finSum_delta]
          rw [hd]
        · rw [ite_of_false hz]
          have hne_s : supp a0 ≠ supp z' := fun heq => hz (suppIdx_inj c a0 z' heq).symm
          have hz0 : finSum (fun x : Fin n => c x * diagTensor n x (supp a0) (supp z')) = F3.z0 := by
            rw [finSum_ext (g := fun _ => F3.z0)]
            · exact finSum_zero
            · intro x
              unfold diagTensor
              rw [ite_of_false (fun h => hne_s h.2), F3.mul_zero]
          rw [hz0, F3.zero_mul]
      rw [finSum_ext hinner]
      exact finSum_delta a0 (fun z' => c (supp a0) * w z')
    -- Way B (from slice decomposition): `E = 0`.
    have hRHS :
        finSum (fun z' : Fin s =>
          finSum (fun x : Fin n => c x * diagTensor n x (supp a0) (supp z')) * w z') = F3.z0 := by
      -- First prove each contracted slice term:
      have hcontract : ∀ z' : Fin s,
          finSum (fun x : Fin n => c x * diagTensor n x (supp a0) (supp z')) =
          finSum (fun j : Fin r2 => u j (supp a0) * finSum (fun x : Fin n => c x * v j x (supp z'))) +
          finSum (fun k : Fin r3 => p k (supp z') * finSum (fun x : Fin n => c x * q k x (supp a0))) := by
        intro z'
        have hstep1 :
            finSum (fun x : Fin n => c x * diagTensor n x (supp a0) (supp z')) =
            finSum (fun x : Fin n =>
              c x * finSum (fun i : Fin r1 => f i x * g i (supp a0) (supp z')) +
              c x * finSum (fun j : Fin r2 => u j (supp a0) * v j x (supp z')) +
              c x * finSum (fun k : Fin r3 => p k (supp z') * q k x (supp a0))) := by
          apply finSum_ext
          intro x
          rw [hdecomp x (supp a0) (supp z'), F3.left_distrib, F3.left_distrib]
        rw [hstep1, finSum_add, finSum_add]
        -- Term 1 vanishes because `c` is in the kernel of `f`:
        have hT1 :
            finSum (fun x : Fin n => c x * finSum (fun i : Fin r1 => f i x * g i (supp a0) (supp z'))) = F3.z0 := by
          have ha :
              finSum (fun x : Fin n => c x * finSum (fun i : Fin r1 => f i x * g i (supp a0) (supp z'))) =
              finSum (fun i : Fin r1 => finSum (fun x : Fin n => f i x * c x) * g i (supp a0) (supp z')) := by
            calc
              finSum (fun x : Fin n => c x * finSum (fun i : Fin r1 => f i x * g i (supp a0) (supp z')))
                  = finSum (fun x : Fin n => finSum (fun i : Fin r1 => (f i x * c x) * g i (supp a0) (supp z'))) := by
                    apply finSum_ext; intro x
                    rw [← finSum_mul_left]
                    apply finSum_ext; intro i
                    rw [← F3.mul_assoc, F3.mul_comm (c x)]
              _ = finSum (fun i : Fin r1 => finSum (fun x : Fin n => f i x * c x) * g i (supp a0) (supp z')) := by
                    rw [finSum_comm]
                    apply finSum_ext; intro i
                    rw [finSum_mul_right]
          rw [ha, finSum_ext (g := fun _ => F3.z0)]
          · exact finSum_zero
          · intro i; rw [hker_c i, F3.zero_mul]
        -- Term 2 rearranges to `∑_j u j (supp a0) * ∑_x c x * v j x (supp z')`:
        have hT2 :
            finSum (fun x : Fin n => c x * finSum (fun j : Fin r2 => u j (supp a0) * v j x (supp z'))) =
            finSum (fun j : Fin r2 => u j (supp a0) * finSum (fun x : Fin n => c x * v j x (supp z'))) := by
          calc
            finSum (fun x : Fin n => c x * finSum (fun j : Fin r2 => u j (supp a0) * v j x (supp z')))
                = finSum (fun x : Fin n => finSum (fun j : Fin r2 => u j (supp a0) * (c x * v j x (supp z')))) := by
                  apply finSum_ext; intro x
                  rw [← finSum_mul_left]
                  apply finSum_ext; intro j
                  rw [← F3.mul_assoc, F3.mul_comm (c x), F3.mul_assoc]
            _ = finSum (fun j : Fin r2 => u j (supp a0) * finSum (fun x : Fin n => c x * v j x (supp z'))) := by
                  rw [finSum_comm]
                  apply finSum_ext; intro j
                  rw [finSum_mul_left]
        -- Term 3 rearranges to `∑_k p k (supp z') * ∑_x c x * q k x (supp a0)`:
        have hT3 :
            finSum (fun x : Fin n => c x * finSum (fun k : Fin r3 => p k (supp z') * q k x (supp a0))) =
            finSum (fun k : Fin r3 => p k (supp z') * finSum (fun x : Fin n => c x * q k x (supp a0))) := by
          calc
            finSum (fun x : Fin n => c x * finSum (fun k : Fin r3 => p k (supp z') * q k x (supp a0)))
                = finSum (fun x : Fin n => finSum (fun k : Fin r3 => p k (supp z') * (c x * q k x (supp a0)))) := by
                  apply finSum_ext; intro x
                  rw [← finSum_mul_left]
                  apply finSum_ext; intro k
                  rw [← F3.mul_assoc, F3.mul_comm (c x), F3.mul_assoc]
            _ = finSum (fun k : Fin r3 => p k (supp z') * finSum (fun x : Fin n => c x * q k x (supp a0))) := by
                  rw [finSum_comm]
                  apply finSum_ext; intro k
                  rw [finSum_mul_left]
        rw [hT1, F3.zero_add, hT2, hT3]
      -- Now multiply by `w z'` and sum over `z' : Fin s`:
      have hsum :
          finSum (fun z' : Fin s =>
            finSum (fun x : Fin n => c x * diagTensor n x (supp a0) (supp z')) * w z') =
          finSum (fun z' : Fin s =>
            finSum (fun j : Fin r2 => u j (supp a0) * finSum (fun x : Fin n => c x * v j x (supp z'))) * w z' +
            finSum (fun k : Fin r3 => p k (supp z') * finSum (fun x : Fin n => c x * q k x (supp a0))) * w z') := by
        apply finSum_ext; intro z'
        rw [hcontract z', F3.right_distrib]
      rw [hsum, finSum_add]
      have hPart1 :
          finSum (fun z' : Fin s =>
            finSum (fun j : Fin r2 => u j (supp a0) * finSum (fun x : Fin n => c x * v j x (supp z'))) * w z') = F3.z0 := by
        calc
          finSum (fun z' : Fin s =>
              finSum (fun j : Fin r2 => u j (supp a0) * finSum (fun x : Fin n => c x * v j x (supp z'))) * w z')
              = finSum (fun z' : Fin s =>
                  finSum (fun j : Fin r2 => u j (supp a0) * (finSum (fun x : Fin n => c x * v j x (supp z')) * w z'))) := by
                apply finSum_ext; intro z'
                rw [← finSum_mul_right]
                apply finSum_ext; intro j
                rw [F3.mul_assoc]
          _ = finSum (fun j : Fin r2 =>
                u j (supp a0) * finSum (fun z' : Fin s => finSum (fun x : Fin n => c x * v j x (supp z')) * w z')) := by
                rw [finSum_comm]
                apply finSum_ext; intro j
                rw [finSum_mul_left]
          _ = F3.z0 := by
                rw [finSum_ext (g := fun _ => F3.z0)]
                · exact finSum_zero
                · intro j; rw [hker_v j, F3.mul_zero]
      have hPart2 :
          finSum (fun z' : Fin s =>
            finSum (fun k : Fin r3 => p k (supp z') * finSum (fun x : Fin n => c x * q k x (supp a0))) * w z') = F3.z0 := by
        calc
          finSum (fun z' : Fin s =>
              finSum (fun k : Fin r3 => p k (supp z') * finSum (fun x : Fin n => c x * q k x (supp a0))) * w z')
              = finSum (fun z' : Fin s =>
                  finSum (fun k : Fin r3 => finSum (fun x : Fin n => c x * q k x (supp a0)) * (p k (supp z') * w z'))) := by
                apply finSum_ext; intro z'
                rw [← finSum_mul_right]
                apply finSum_ext; intro k
                rw [F3.mul_comm (p k (supp z')), F3.mul_assoc]
          _ = finSum (fun k : Fin r3 =>
                finSum (fun x : Fin n => c x * q k x (supp a0)) * finSum (fun z' : Fin s => p k (supp z') * w z')) := by
                rw [finSum_comm]
                apply finSum_ext; intro k
                rw [finSum_mul_left]
          _ = F3.z0 := by
                rw [finSum_ext (g := fun _ => F3.z0)]
                · exact finSum_zero
                · intro k; rw [hker_p k, F3.mul_zero]
      rw [hPart1, hPart2, F3.add_zero]
    -- Step 4: Contradiction: `c (supp a0) * w a0 = 0` with both factors nonzero in `F3`.
    have hzero : c (supp a0) * w a0 = F3.z0 := hLHS.symm.trans hRHS
    have hca0 : c (supp a0) ≠ F3.z0 := suppIdx_nonzero c a0
    exact F3.mul_ne_zero hca0 hwa0 hzero

end SliceRank
