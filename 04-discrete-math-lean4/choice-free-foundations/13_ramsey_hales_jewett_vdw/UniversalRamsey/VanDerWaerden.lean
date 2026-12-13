-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  UniversalRamsey.VanDerWaerden
  Pillar 5: Choice-free Init-only proof of Full Van der Waerden's Theorem (1927)
  for ALL arithmetic progression lengths k >= 1 and ALL color counts c >= 1,
  deduced directly from Shelah's Hales-Jewett Theorem (`hales_jewett_shelah_all_kc`)
  via the coordinate-sum projection `[k]^N -> {0, ..., (k - 1) * N}`.
-/
import UniversalRamsey.HalesJewett

namespace UniversalRamsey

/-- Primitive-recursive Van der Waerden bound `W(k, c) = (k - 1) * HJ(k, c) + 1`. -/
def vdwBound (k c : Nat) : Nat := (k - 1) * HJ k c + 1

/-- Sum of coordinate values of a word `w : Fin n -> Fin k`. -/
def coordSum {k : Nat} : ∀ {n : Nat}, Word k n → Nat
  | 0, _ => 0
  | _ + 1, w => (w ⟨0, Nat.zero_lt_succ _⟩).val + coordSum (fun i => w i.succ)

/-- Sum of fixed-coordinate values of a pattern `pat : Pattern k n`. -/
def fixedSum {k : Nat} : ∀ {n : Nat}, Pattern k n → Nat
  | 0, _ => 0
  | _ + 1, pat =>
      (match pat ⟨0, Nat.zero_lt_succ _⟩ with | none => 0 | some a => a.val) +
      fixedSum (fun i => pat i.succ)

/-- Number of wildcard coordinates (`none`) in a pattern `pat : Pattern k n`. -/
def wildcardCount {k : Nat} : ∀ {n : Nat}, Pattern k n → Nat
  | 0, _ => 0
  | _ + 1, pat =>
      (match pat ⟨0, Nat.zero_lt_succ _⟩ with | none => 1 | some _ => 0) +
      wildcardCount (fun i => pat i.succ)

/-- Upper bound: every word in `[k]^n` has `coordSum w <= (k - 1) * n`. -/
theorem coordSum_le {k : Nat} (hk : 1 ≤ k) :
    ∀ {n : Nat} (w : Word k n), coordSum w ≤ (k - 1) * n
  | 0, _ => Nat.le_refl 0
  | n + 1, w => by
      simp only [coordSum]
      have h0 : (w ⟨0, Nat.zero_lt_succ n⟩).val ≤ k - 1 := by
        have hlt := (w ⟨0, Nat.zero_lt_succ n⟩).isLt
        omega
      have ih := coordSum_le hk (fun i : Fin n => w i.succ)
      have hmul : (k - 1) * (n + 1) = (k - 1) + (k - 1) * n := by
        rw [Nat.mul_succ, Nat.add_comm]
      omega

/-- Exact arithmetic progression projection identity:
    `coordSum (evalLine pat x) = fixedSum pat + wildcardCount pat * x.val`. -/
theorem coordSum_evalLine {k : Nat} :
    ∀ {n : Nat} (pat : Pattern k n) (x : Fin k),
      coordSum (evalLine pat x) = fixedSum pat + wildcardCount pat * x.val
  | 0, _, _ => by simp only [coordSum, fixedSum, wildcardCount, Nat.zero_mul, Nat.add_zero]
  | n + 1, pat, x => by
      simp only [coordSum, fixedSum, wildcardCount]
      have ih := coordSum_evalLine (fun i : Fin n => pat i.succ) x
      have htail : (fun i : Fin n => evalLine pat x i.succ) =
          evalLine (fun i : Fin n => pat i.succ) x := rfl
      rw [htail, ih]
      change (match pat ⟨0, Nat.zero_lt_succ n⟩ with | none => x | some a => a).val + _ = _
      cases pat ⟨0, Nat.zero_lt_succ n⟩ with
      | none =>
          dsimp only
          rw [Nat.add_mul, Nat.one_mul]
          omega
      | some a =>
          dsimp only
          rw [Nat.add_mul, Nat.zero_mul, Nat.zero_add]
          omega

/-- Non-degeneracy of a pattern guarantees a strictly positive common difference
    `1 <= wildcardCount pat`. -/
theorem wildcardCount_pos_of_nondeg {k : Nat} :
    ∀ {n : Nat} {pat : Pattern k n}, IsNonDegenerate pat → 1 ≤ wildcardCount pat
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, pat, ⟨i, hi⟩ => by
      simp only [wildcardCount]
      cases i using Fin.cases with
      | zero =>
          change 1 ≤ (match pat 0 with | none => 1 | some _ => 0) + _
          rw [hi]
          dsimp only
          omega
      | succ j =>
          have ih := wildcardCount_pos_of_nondeg (pat := fun t : Fin n => pat t.succ) ⟨j, hi⟩
          omega

/-- **THEOREM 5A — Universal Full Van der Waerden's Theorem (`van_der_waerden_all_kc`):**
    For EVERY progression length `k >= 1` and EVERY color count `c >= 1`, every `c`-coloring
    `f` of `{0, 1, ..., vdwBound k c - 1}` contains a monochromatic `k`-term arithmetic
    progression `a, a + d, ..., a + (k - 1) * d` with strictly positive step `d >= 1`. -/
theorem van_der_waerden_all_kc (k c : Nat) (hk : 1 ≤ k) (hc : 1 ≤ c)
    (f : Nat → Nat) (hf : ∀ n : Nat, n < vdwBound k c → f n < c) :
    ∃ a d j : Nat, 1 ≤ d ∧ j < c ∧
      ∀ t : Nat, t < k → a + d * t < vdwBound k c ∧ f (a + d * t) = j := by
  let col : Word k (HJ k c) → Fin c := fun w =>
    ⟨f (coordSum w), hf (coordSum w) (by
      have hle := coordSum_le hk w
      dsimp only [vdwBound]
      omega)⟩
  rcases hales_jewett_shelah_all_kc k c hk hc col with ⟨pat, j, hnd, hmono⟩
  refine ⟨fixedSum pat, wildcardCount pat, j.val,
    wildcardCount_pos_of_nondeg hnd, j.isLt, ?_⟩
  intro t ht
  let x : Fin k := ⟨t, ht⟩
  have hsum : coordSum (evalLine pat x) = fixedSum pat + wildcardCount pat * t :=
    coordSum_evalLine pat x
  have hbound : fixedSum pat + wildcardCount pat * t < vdwBound k c := by
    rw [← hsum]
    have hle := coordSum_le hk (evalLine pat x)
    dsimp only [vdwBound]
    omega
  have hcolEq : f (fixedSum pat + wildcardCount pat * t) = j.val := by
    rw [← hsum]
    exact congrArg Fin.val (hmono x)
  exact ⟨hbound, hcolEq⟩

/-- **THEOREM 5B — Classic 1-Indexed Van der Waerden's Theorem (`van_der_waerden_one_indexed`):**
    For EVERY `k >= 1` and EVERY `c >= 1`, every `c`-coloring of `{1, ..., vdwBound k c}`
    contains a monochromatic `k`-term arithmetic progression `a + d * t` (`0 <= t < k`)
    with `1 <= a`, `1 <= d`, and `a + d * t <= vdwBound k c`. -/
theorem van_der_waerden_one_indexed (k c : Nat) (hk : 1 ≤ k) (hc : 1 ≤ c)
    (f : Nat → Nat) (hf : ∀ n : Nat, 1 ≤ n → n ≤ vdwBound k c → f n < c) :
    ∃ a d j : Nat, 1 ≤ a ∧ 1 ≤ d ∧ j < c ∧
      ∀ t : Nat, t < k → 1 ≤ a + d * t ∧ a + d * t ≤ vdwBound k c ∧ f (a + d * t) = j := by
  let f0 : Nat → Nat := fun n => f (n + 1)
  have hf0 : ∀ n : Nat, n < vdwBound k c → f0 n < c := fun n hn =>
    hf (n + 1) (by omega) (by omega)
  rcases van_der_waerden_all_kc k c hk hc f0 hf0 with ⟨a0, d, j, hd, hj, hap⟩
  refine ⟨a0 + 1, d, j, by omega, hd, hj, ?_⟩
  intro t ht
  rcases hap t ht with ⟨hlt, heq⟩
  have hshift : a0 + 1 + d * t = a0 + d * t + 1 := by omega
  rw [hshift]
  exact ⟨by omega, by omega, heq⟩

end UniversalRamsey
