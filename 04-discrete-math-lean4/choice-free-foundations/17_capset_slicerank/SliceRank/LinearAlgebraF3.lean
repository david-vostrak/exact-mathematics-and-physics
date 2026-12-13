-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import SliceRank.ZMod3
import SliceRank.FinSum

namespace SliceRank

/-- Constructive Gaussian-elimination proof of the Max-Support Kernel Theorem over F_3:
    Every `r × n` matrix `M` over `F_3` admits a kernel vector `c : Fin n → F3`
    with at least `n - r` nonzero coordinates (100% choice-free, Init-only). -/
theorem exists_ker_with_large_supp :
    ∀ (r n : Nat) (M : Fin r → Fin n → F3),
      ∃ c : Fin n → F3,
        (∀ i : Fin r, finSum (fun j : Fin n => M i j * c j) = F3.z0) ∧
        n - r ≤ suppCount c
  | 0, n, _ => by
    refine ⟨fun _ => F3.z1, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · rw [suppCount_const_one]; omega
  | r + 1, n, M => by
    let row0 : Fin n → F3 := M ⟨0, Nat.zero_lt_succ r⟩
    cases hfind : findNonzero row0 with
    | none =>
      -- Row 0 is identically zero; apply IH to the remaining `r` rows.
      have hrow0 : ∀ j : Fin n, row0 j = F3.z0 := findNonzero_none hfind
      obtain ⟨c, hker, hsupp⟩ :=
        exists_ker_with_large_supp r n (fun i : Fin r => M i.succ)
      refine ⟨c, ?_, ?_⟩
      · intro i
        cases i with
        | mk val hlt =>
          cases val with
          | zero =>
            rw [finSum_ext (g := fun _ => F3.z0)]
            · exact finSum_zero
            · intro j
              change row0 j * c j = F3.z0
              rw [hrow0 j, F3.zero_mul]
          | succ k =>
            exact hker ⟨k, Nat.lt_of_succ_lt_succ hlt⟩
      · omega
    | some p =>
      -- Row 0 has a nonzero pivot `a = M 0 p ≠ 0`. In F_3, `a * a = 1`.
      cases n with
      | zero => exact Fin.elim0 p
      | succ m =>
        have hp_ne : row0 p ≠ F3.z0 := findNonzero_some hfind
        let a : F3 := row0 p
        have haa : a * a = F3.z1 := F3.mul_self_eq_one hp_ne
        -- Construct the eliminated `r × m` matrix `M'` on columns `Fin m` (omitting `p`).
        let M' : Fin r → Fin m → F3 := fun i j =>
          M i.succ (skipCol p j) - (M i.succ p * a) * row0 (skipCol p j)
        obtain ⟨c', hker', hsupp'⟩ := exists_ker_with_large_supp r m M'
        -- Solve row 0 for coordinate `p`: `c_p = - (a * ∑_{j} row0 (skipCol p j) * c' j)`.
        let S : F3 := finSum (fun j : Fin m => row0 (skipCol p j) * c' j)
        let cp : F3 := -(a * S)
        let c : Fin (m + 1) → F3 := insertAt p cp c'
        have hc_p : c p = cp := insertAt_self p cp c'
        have hc_skip : ∀ j : Fin m, c (skipCol p j) = c' j := insertAt_skipCol p cp c'
        refine ⟨c, ?_, ?_⟩
        · intro i
          cases i with
          | mk val hlt =>
            cases val with
            | zero =>
              rw [finSum_skipCol p (fun k => M ⟨0, hlt⟩ k * c k)]
              change a * c p + finSum (fun j : Fin m => row0 (skipCol p j) * c (skipCol p j)) = F3.z0
              rw [hc_p]
              have hsum_eq :
                  finSum (fun j : Fin m => row0 (skipCol p j) * c (skipCol p j)) = S := by
                apply finSum_ext
                intro j
                rw [hc_skip j]
              rw [hsum_eq]
              show a * (-(a * S)) + S = F3.z0
              rw [F3.mul_neg, ← F3.mul_assoc, haa, F3.one_mul, F3.add_left_neg]
            | succ k =>
              let i' : Fin r := ⟨k, Nat.lt_of_succ_lt_succ hlt⟩
              change finSum (fun col => M i'.succ col * c col) = F3.z0
              rw [finSum_skipCol p (fun col => M i'.succ col * c col)]
              rw [hc_p]
              have hrest :
                  finSum (fun j : Fin m => M i'.succ (skipCol p j) * c (skipCol p j)) =
                  finSum (fun j : Fin m => M i'.succ (skipCol p j) * c' j) := by
                apply finSum_ext; intro j; rw [hc_skip j]
              rw [hrest]
              -- Expand `0 = ∑_j M' i' j * c' j`
              have hElim := hker' i'
              have hExpand :
                  finSum (fun j : Fin m => M' i' j * c' j) =
                  finSum (fun j : Fin m => M i'.succ (skipCol p j) * c' j) +
                  (-(M i'.succ p * a)) * S := by
                have h1 :
                    finSum (fun j : Fin m => M' i' j * c' j) =
                    finSum (fun j : Fin m =>
                      M i'.succ (skipCol p j) * c' j +
                      (-(M i'.succ p * a)) * (row0 (skipCol p j) * c' j)) := by
                  apply finSum_ext
                  intro j
                  show (M i'.succ (skipCol p j) - (M i'.succ p * a) * row0 (skipCol p j)) * c' j = _
                  rw [F3.right_sub_distrib, F3.sub_eq_add_neg, F3.mul_assoc, F3.neg_mul]
                rw [h1, finSum_add, finSum_mul_left]
              rw [hExpand] at hElim
              -- Now `M i'.succ p * (-(a * S)) = (-(M i'.succ p * a)) * S`
              have hterm : M i'.succ p * cp = (-(M i'.succ p * a)) * S := by
                show M i'.succ p * (-(a * S)) = (-(M i'.succ p * a)) * S
                rw [F3.mul_neg, F3.neg_mul, F3.mul_assoc]
              rw [hterm, F3.add_comm]
              exact hElim
        · rw [suppCount_skipCol p c]
          have hsupp_eq :
              suppCount (fun j : Fin m => c (skipCol p j)) = suppCount c' := by
            have hfun : (fun j : Fin m => c (skipCol p j)) = c' := funext hc_skip
            rw [hfun]
          rw [hsupp_eq]
          omega

/-- Constructive Underdetermined Homogeneous Kernel Corollary:
    If `r < n`, every `r × n` matrix over `F_3` has a nonzero kernel vector. -/
theorem exists_nonzero_ker_of_lt {r n : Nat} (hlt : r < n) (M : Fin r → Fin n → F3) :
    ∃ v : Fin n → F3,
      (∀ i : Fin r, finSum (fun j : Fin n => M i j * v j) = F3.z0) ∧
      ∃ j : Fin n, v j ≠ F3.z0 := by
  obtain ⟨v, hker, hsupp⟩ := exists_ker_with_large_supp r n M
  have hpos : 0 < suppCount v := by omega
  obtain ⟨j, hj⟩ := exists_nonzero_of_suppCount_pos hpos
  exact ⟨v, hker, j, hj⟩

end SliceRank
