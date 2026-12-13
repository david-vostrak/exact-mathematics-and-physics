-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Spectrum.DiscreteField
import Spectrum.FinSumField

/-!
# Constructive Gaussian Elimination Over Arbitrary Discrete Fields

Proves the Max-Support Kernel Theorem `exists_ker_with_large_supp` and
its underdetermined corollary `exists_nonzero_ker_of_lt` for EVERY
`[DiscreteField F]`, with zero `Classical.choice` and zero Mathlib.
-/

namespace Spectrum

open DiscreteField

variable {F : Type} [DiscreteField F]

/-- **Constructive Max-Support Kernel Theorem Over Any Discrete Field `F`:**
    Every `r × n` matrix `M` over `F` admits a kernel vector `c : Fin n → F`
    with at least `n - r` nonzero coordinates (100% choice-free, `Init`-only). -/
theorem exists_ker_with_large_supp :
    ∀ (r n : Nat) (M : Fin r → Fin n → F),
      ∃ c : Fin n → F,
        (∀ i : Fin r, finSum (fun j : Fin n => mul (M i j) (c j)) = zero) ∧
        n - r ≤ suppCount c
  | 0, n, _ => by
    refine ⟨fun _ => one, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · rw [suppCount_const_one]; omega
  | r + 1, n, M => by
    let row0 : Fin n → F := M ⟨0, Nat.zero_lt_succ r⟩
    cases hfind : findNonzero row0 with
    | none =>
      have hrow0 : ∀ j : Fin n, row0 j = zero := findNonzero_none hfind
      obtain ⟨c, hker, hsupp⟩ :=
        exists_ker_with_large_supp r n (fun i : Fin r => M i.succ)
      refine ⟨c, ?_, ?_⟩
      · intro i
        cases i with
        | mk val hlt =>
          cases val with
          | zero =>
            rw [finSum_ext (g := fun _ => zero)]
            · exact finSum_zero
            · intro j
              change mul (row0 j) (c j) = zero
              rw [hrow0 j, zero_mul]
          | succ k =>
            exact hker ⟨k, Nat.lt_of_succ_lt_succ hlt⟩
      · omega
    | some p =>
      cases n with
      | zero => exact Fin.elim0 p
      | succ m =>
        have hp_ne : row0 p ≠ zero := findNonzero_some hfind
        let a : F := row0 p
        let aInv : F := inv a
        have haa : mul a aInv = one := mul_inv_cancel a hp_ne
        let M' : Fin r → Fin m → F := fun i j =>
          sub (M i.succ (skipCol p j))
              (mul (mul (M i.succ p) aInv) (row0 (skipCol p j)))
        obtain ⟨c', hker', hsupp'⟩ := exists_ker_with_large_supp r m M'
        let S : F := finSum (fun j : Fin m => mul (row0 (skipCol p j)) (c' j))
        let cp : F := neg (mul aInv S)
        let c : Fin (m + 1) → F := insertAt p cp c'
        have hc_p : c p = cp := insertAt_self p cp c'
        have hc_skip : ∀ j : Fin m, c (skipCol p j) = c' j := insertAt_skipCol p cp c'
        refine ⟨c, ?_, ?_⟩
        · intro i
          cases i with
          | mk val hlt =>
            cases val with
            | zero =>
              rw [finSum_skipCol p (fun k => mul (M ⟨0, hlt⟩ k) (c k))]
              change add (mul a (c p)) (finSum (fun j : Fin m => mul (row0 (skipCol p j)) (c (skipCol p j)))) = zero
              rw [hc_p]
              have hsum_eq :
                  finSum (fun j : Fin m => mul (row0 (skipCol p j)) (c (skipCol p j))) = S := by
                apply finSum_ext
                intro j
                rw [hc_skip j]
              rw [hsum_eq]
              show add (mul a (neg (mul aInv S))) S = zero
              rw [mul_neg, ← mul_assoc, haa, one_mul, add_left_neg]
            | succ k =>
              let i' : Fin r := ⟨k, Nat.lt_of_succ_lt_succ hlt⟩
              change finSum (fun col => mul (M i'.succ col) (c col)) = zero
              rw [finSum_skipCol p (fun col => mul (M i'.succ col) (c col))]
              rw [hc_p]
              have hrest :
                  finSum (fun j : Fin m => mul (M i'.succ (skipCol p j)) (c (skipCol p j))) =
                  finSum (fun j : Fin m => mul (M i'.succ (skipCol p j)) (c' j)) := by
                apply finSum_ext; intro j; rw [hc_skip j]
              rw [hrest]
              have hElim := hker' i'
              have hExpand :
                  finSum (fun j : Fin m => mul (M' i' j) (c' j)) =
                  add (finSum (fun j : Fin m => mul (M i'.succ (skipCol p j)) (c' j)))
                      (mul (neg (mul (M i'.succ p) aInv)) S) := by
                have h1 :
                    finSum (fun j : Fin m => mul (M' i' j) (c' j)) =
                    finSum (fun j : Fin m =>
                      add (mul (M i'.succ (skipCol p j)) (c' j))
                          (mul (neg (mul (M i'.succ p) aInv)) (mul (row0 (skipCol p j)) (c' j)))) := by
                  apply finSum_ext
                  intro j
                  show mul (sub (M i'.succ (skipCol p j))
                                (mul (mul (M i'.succ p) aInv) (row0 (skipCol p j)))) (c' j) = _
                  rw [right_sub_distrib]
                  unfold sub
                  rw [mul_assoc, neg_mul]
                rw [h1, finSum_add, finSum_mul_left]
              rw [hExpand] at hElim
              have hterm : mul (M i'.succ p) cp = mul (neg (mul (M i'.succ p) aInv)) S := by
                show mul (M i'.succ p) (neg (mul aInv S)) = _
                rw [mul_neg, neg_mul, mul_assoc]
              rw [hterm, add_comm]
              exact hElim
        · rw [suppCount_skipCol p c]
          have hsupp_eq :
              suppCount (fun j : Fin m => c (skipCol p j)) = suppCount c' := by
            have hfun : (fun j : Fin m => c (skipCol p j)) = c' := funext hc_skip
            rw [hfun]
          rw [hsupp_eq]
          omega

/-- **Underdetermined Homogeneous Kernel Corollary Over Any Discrete Field `F`:**
    If `r < n`, every `r × n` matrix over `F` admits a nonzero kernel vector. -/
theorem exists_nonzero_ker_of_lt {r n : Nat} (hlt : r < n) (M : Fin r → Fin n → F) :
    ∃ v : Fin n → F,
      (∀ i : Fin r, finSum (fun j : Fin n => mul (M i j) (v j)) = zero) ∧
      ∃ j : Fin n, v j ≠ zero := by
  obtain ⟨v, hker, hsupp⟩ := exists_ker_with_large_supp r n M
  have hpos : 0 < suppCount v := by omega
  obtain ⟨j, hj⟩ := exists_nonzero_of_suppCount_pos hpos
  exact ⟨v, hker, j, hj⟩

end Spectrum
