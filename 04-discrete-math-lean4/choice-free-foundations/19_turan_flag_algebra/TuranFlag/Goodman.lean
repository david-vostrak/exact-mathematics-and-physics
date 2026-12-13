-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  TuranFlag/Goodman.lean
  Pillar 3: Universal Goodman's Theorem & Exact K_3 Ramsey Multiplicity for ALL n : Nat,
  proving BOTH the exact degree-sum identity:
    2 * T(G) + ∑_v d(v) * (n - 1 - d(v)) = 2 * choose n 3
  AND the universal exact Int inequality:
    n * (n - 1) * (n - 5) <= 24 * T(G)
  (proving c(K_3) >= 1/4 universally, plus exact R(3, 3) = 6 via T(G) >= 2 for n = 6
   and T(C_5) = 0 for n = 5).
-/
import TuranFlag.Basic

namespace TuranFlag

/-- Pointwise Boolean identity underlying Goodman's double-counting theorem. -/
theorem bool_goodman_triple (a b c : Bool) :
    2 * (if (a && b && c) || (!a && !b && !c) then 1 else 0) +
    (if a != c then 1 else 0) +
    (if a != b then 1 else 0) +
    (if b != c then 1 else 0) = 2 := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Ordered distinct-triple count of monochromatic triangles equals `6 * numMonoTriangles G`. -/
theorem sum_distinct_mono_eq {n : Nat} (G : SimpleGraph n) :
    finSum (fun u => finSum (fun v => finSum (fun w =>
      if u ≠ v ∧ v ≠ w ∧ u ≠ w then
        if (G.adj u v && G.adj v w && G.adj u w) ||
           (!G.adj u v && !G.adj v w && !G.adj u w) then 1 else 0
      else 0))) = 6 * G.numMonoTriangles := by
  have hpt : ∀ u v w : Fin n,
      (if u ≠ v ∧ v ≠ w ∧ u ≠ w then
        if (G.adj u v && G.adj v w && G.adj u w) ||
           (!G.adj u v && !G.adj v w && !G.adj u w) then 1 else 0
      else 0) =
      (if G.adj u v && G.adj v w && G.adj u w then 1 else 0) +
      (if G.compl.adj u v && G.compl.adj v w && G.compl.adj u w then 1 else 0) := by
    intro u v w
    by_cases hdist : u ≠ v ∧ v ≠ w ∧ u ≠ w
    · obtain ⟨huv, hvw, huw⟩ := hdist
      simp only [SimpleGraph.compl, huv, hvw, huw, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
      cases G.adj u v <;> cases G.adj v w <;> cases G.adj u w <;> rfl
    · simp only [hdist, ↓reduceIte]
      have htri1 : (G.adj u v && G.adj v w && G.adj u w) = false := by
        by_cases huv : u = v
        · subst huv; simp [G.loopless]
        · by_cases hvw : v = w
          · subst hvw; simp [G.loopless]
          · by_cases huw : u = w
            · subst huw; simp [G.loopless]
            · exact absurd ⟨huv, hvw, huw⟩ hdist
      have htri2 : (G.compl.adj u v && G.compl.adj v w && G.compl.adj u w) = false := by
        by_cases huv : u = v
        · subst huv; simp [G.compl.loopless]
        · by_cases hvw : v = w
          · subst hvw; simp [G.compl.loopless]
          · by_cases huw : u = w
            · subst huw; simp [G.compl.loopless]
            · exact absurd ⟨huv, hvw, huw⟩ hdist
      simp [htri1, htri2]
  rw [finSum_congr (fun u => finSum_congr (fun v => finSum_congr (fun w => hpt u v w)))]
  rw [finSum_congr (fun u => finSum_congr (fun v => finSum_add _ _))]
  rw [finSum_congr (fun u => finSum_add _ _), finSum_add]
  have h1 : finSum (fun u => finSum (fun v => finSum (fun w =>
      if G.adj u v && G.adj v w && G.adj u w then 1 else 0))) = 6 * G.numTriangles :=
    G.six_mul_numTriangles.symm
  have h2 : finSum (fun u => finSum (fun v => finSum (fun w =>
      if G.compl.adj u v && G.compl.adj v w && G.compl.adj u w then 1 else 0))) =
      6 * G.compl.numTriangles :=
    G.compl.six_mul_numTriangles.symm
  rw [h1, h2]
  unfold SimpleGraph.numMonoTriangles
  rw [Nat.mul_add]

/-- Mixed-wedge count centered at `u` equals `2 * deg(u) * (n - 1 - deg(u))`. -/
theorem sum_mixed_at_first {n : Nat} (G : SimpleGraph n) :
    finSum (fun u => finSum (fun v => finSum (fun w =>
      if u ≠ v ∧ v ≠ w ∧ u ≠ w then
        if G.adj u v != G.adj u w then 1 else 0
      else 0))) =
      2 * finSum (fun u => G.deg u * (n - 1 - G.deg u)) := by
  have hinner : ∀ u : Fin n,
      finSum (fun v => finSum (fun w =>
        if u ≠ v ∧ v ≠ w ∧ u ≠ w then
          if G.adj u v != G.adj u w then 1 else 0
        else 0)) = 2 * (G.deg u * G.compl.deg u) := by
    intro u
    have hpt : ∀ v w : Fin n,
        (if u ≠ v ∧ v ≠ w ∧ u ≠ w then
          if G.adj u v != G.adj u w then 1 else 0
        else 0) =
        (if G.adj u v then 1 else 0) * (if G.compl.adj u w then 1 else 0) +
        (if G.compl.adj u v then 1 else 0) * (if G.adj u w then 1 else 0) := by
      intro v w
      by_cases huv : u = v
      · subst huv; simp [G.loopless, G.compl.loopless]
      · by_cases huw : u = w
        · subst huw; simp [G.loopless, G.compl.loopless]
        · by_cases hvw : v = w
          · subst hvw
            simp only [SimpleGraph.compl, huv, ↓reduceIte, ne_eq, not_true_eq_false, false_and,
                       and_false]
            cases G.adj u v <;> rfl
          · simp only [SimpleGraph.compl, huv, hvw, huw, ↓reduceIte, ne_eq, not_false_eq_true,
                       and_self]
            cases G.adj u v <;> cases G.adj u w <;> rfl
    rw [finSum_congr (fun v => finSum_congr (fun w => hpt v w))]
    rw [finSum_congr (fun v => finSum_add _ _), finSum_add]
    have hA : finSum (fun v => finSum (fun w =>
        (if G.adj u v then 1 else 0) * (if G.compl.adj u w then 1 else 0))) =
        G.deg u * G.compl.deg u := by
      have h1 : ∀ v : Fin n, finSum (fun w =>
          (if G.adj u v then 1 else 0) * (if G.compl.adj u w then 1 else 0)) =
          (if G.adj u v then 1 else 0) * G.compl.deg u := fun v => finSum_mul_left _ _
      rw [finSum_congr h1, finSum_mul_right]; rfl
    have hB : finSum (fun v => finSum (fun w =>
        (if G.compl.adj u v then 1 else 0) * (if G.adj u w then 1 else 0))) =
        G.compl.deg u * G.deg u := by
      have h1 : ∀ v : Fin n, finSum (fun w =>
          (if G.compl.adj u v then 1 else 0) * (if G.adj u w then 1 else 0)) =
          (if G.compl.adj u v then 1 else 0) * G.deg u := fun v => finSum_mul_left _ _
      rw [finSum_congr h1, finSum_mul_right]; rfl
    rw [hA, hB, Nat.mul_comm (G.compl.deg u) (G.deg u)]
    omega
  rw [finSum_congr hinner, finSum_mul_left]
  congr 1
  apply finSum_congr; intro u
  rw [G.deg_compl u]

/--
  EXACT GOODMAN IDENTITY (Pure `Nat`, ALL `n : Nat`):
    `6 * T(G) + 3 * ∑_v d(v) * (n - 1 - d(v)) = n * (n - 1) * (n - 2)`.
-/
theorem goodman_exact_identity_nat (n : Nat) (G : SimpleGraph n) :
    6 * G.numMonoTriangles + 3 * finSum (fun v => G.deg v * (n - 1 - G.deg v)) =
      n * (n - 1) * (n - 2) := by
  let D (u v w : Fin n) : Prop := u ≠ v ∧ v ≠ w ∧ u ≠ w
  let S_mono := finSum (fun u => finSum (fun v => finSum (fun w =>
    if D u v w then
      if (G.adj u v && G.adj v w && G.adj u w) ||
         (!G.adj u v && !G.adj v w && !G.adj u w) then 1 else 0
    else 0)))
  let S_ac := finSum (fun u => finSum (fun v => finSum (fun w =>
    if D u v w then if G.adj u v != G.adj u w then 1 else 0 else 0)))
  let S_ab := finSum (fun u => finSum (fun v => finSum (fun w =>
    if D u v w then if G.adj u v != G.adj v w then 1 else 0 else 0)))
  let S_bc := finSum (fun u => finSum (fun v => finSum (fun w =>
    if D u v w then if G.adj v w != G.adj u w then 1 else 0 else 0)))
  have hpt : ∀ u v w : Fin n,
      (if D u v w then
        2 * (if (G.adj u v && G.adj v w && G.adj u w) ||
                (!G.adj u v && !G.adj v w && !G.adj u w) then 1 else 0)
      else 0) +
      (if D u v w then if G.adj u v != G.adj u w then 1 else 0 else 0) +
      (if D u v w then if G.adj u v != G.adj v w then 1 else 0 else 0) +
      (if D u v w then if G.adj v w != G.adj u w then 1 else 0 else 0) =
      2 * (if D u v w then 1 else 0) := by
    intro u v w
    by_cases hd : D u v w
    · simp only [hd, ↓reduceIte, Nat.mul_one]
      exact bool_goodman_triple (G.adj u v) (G.adj v w) (G.adj u w)
    · simp [hd]
  have hsum : 2 * S_mono + S_ac + S_ab + S_bc = 2 * (n * (n - 1) * (n - 2)) := by
    have h0 := finSum_congr (fun u => finSum_congr (fun v => finSum_congr (fun w => hpt u v w)))
    have hleft :
        finSum (fun u => finSum (fun v => finSum (fun w =>
          (if D u v w then
            2 * (if (G.adj u v && G.adj v w && G.adj u w) ||
                    (!G.adj u v && !G.adj v w && !G.adj u w) then 1 else 0)
          else 0)))) = 2 * S_mono := by
      unfold S_mono
      rw [← finSum_mul_left, ← finSum_congr (fun u => finSum_mul_left _ _),
          ← finSum_congr (fun u => finSum_congr (fun v => finSum_mul_left _ _))]
      apply finSum_congr; intro u
      apply finSum_congr; intro v
      apply finSum_congr; intro w
      by_cases hd : D u v w <;> simp [hd]
    have hright :
        finSum (fun u => finSum (fun v => finSum (fun w =>
          2 * (if D u v w then 1 else 0)))) = 2 * (n * (n - 1) * (n - 2)) := by
      rw [finSum_congr (fun u => finSum_congr (fun v => finSum_mul_left 2 _)),
          finSum_congr (fun u => finSum_mul_left 2 _),
          finSum_mul_left 2 _]
      exact congrArg (2 * ·) (ordered_distinct_triples_count n)
    simp only [finSum_add] at h0
    rw [hleft, hright] at h0
    exact h0
  have hSab : S_ab = S_ac := by
    unfold S_ab S_ac
    rw [finSum_comm]
    apply finSum_congr; intro v
    apply finSum_congr; intro u
    apply finSum_congr; intro w
    have hD : D u v w ↔ D v u w := by
      unfold D
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    rw [G.symm u v]
    by_cases hd : D v u w
    · have hd' : D u v w := hD.mpr hd
      simp only [hd, hd', ↓reduceIte]
    · have hd' : ¬D u v w := fun h => hd (hD.mp h)
      simp only [hd, hd', ↓reduceIte]
  have hSbc : S_bc = S_ac := by
    unfold S_bc S_ac
    have h1 : finSum (fun u => finSum (fun v => finSum (fun w =>
        if D u v w then if G.adj v w != G.adj u w then 1 else 0 else 0))) =
      finSum (fun u => finSum (fun w => finSum (fun v =>
        if D u v w then if G.adj v w != G.adj u w then 1 else 0 else 0))) := by
      apply finSum_congr; intro u; exact finSum_comm _
    rw [h1, finSum_comm]
    apply finSum_congr; intro w
    apply finSum_congr; intro u
    apply finSum_congr; intro v
    have hD : D u v w ↔ D w u v := by
      unfold D
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3.symm, h1, h2.symm⟩,
             fun ⟨h1, h2, h3⟩ => ⟨h2, h3.symm, h1.symm⟩⟩
    rw [G.symm v w, G.symm u w]
    by_cases hd : D w u v
    · have hd' : D u v w := hD.mpr hd
      simp only [hd, hd', ↓reduceIte]
      cases G.adj w u <;> cases G.adj w v <;> rfl
    · have hd' : ¬D u v w := fun h => hd (hD.mp h)
      simp only [hd, hd', ↓reduceIte]
  have hSmono : S_mono = 6 * G.numMonoTriangles := sum_distinct_mono_eq G
  have hSac : S_ac = 2 * finSum (fun u => G.deg u * (n - 1 - G.deg u)) := sum_mixed_at_first G
  rw [hSab, hSbc, hSmono, hSac] at hsum
  omega

/-- Exact binomial form of Goodman's identity: `2 * T(G) + ∑ d(v)(n-1-d(v)) = 2 * C(n, 3)`. -/
theorem goodman_exact_choose3_identity (n : Nat) (G : SimpleGraph n) :
    2 * G.numMonoTriangles + finSum (fun v => G.deg v * (n - 1 - G.deg v)) =
      2 * choose n 3 := by
  have h := goodman_exact_identity_nat n G
  have hc := six_mul_choose_three n
  omega

/-- Exact integer division form: `T(G) + (∑ d(v)(n-1-d(v))) / 2 = C(n, 3)`. -/
theorem goodman_exact_div2_identity (n : Nat) (G : SimpleGraph n) :
    G.numMonoTriangles + finSum (fun v => G.deg v * (n - 1 - G.deg v)) / 2 = choose n 3 := by
  have h := goodman_exact_choose3_identity n G
  omega

/-- Exact `Int` form of Goodman's identity for ALL `n : Nat`. -/
theorem goodman_exact_identity_int (n : Nat) (G : SimpleGraph n) :
    2 * (G.numMonoTriangles : Int) =
      2 * (choose n 3 : Int) -
      finSumZ (fun v => (G.deg v : Int) * ((n : Int) - 1 - (G.deg v : Int))) := by
  have hnat := goodman_exact_choose3_identity n G
  have hcast :
      finSumZ (fun v => (G.deg v : Int) * ((n : Int) - 1 - (G.deg v : Int))) =
      (finSum (fun v => G.deg v * (n - 1 - G.deg v)) : Int) := by
    rw [← finSumZ_ofNat_eq]
    apply finSumZ_congr; intro v
    have hle : G.deg v ≤ n - 1 := G.deg_le v
    have hn1 : 1 ≤ n := by have := v.isLt; omega
    have hsub : ((n - 1 - G.deg v : Nat) : Int) = (n : Int) - 1 - (G.deg v : Int) := by omega
    rw [Int.natCast_mul, hsub]
  rw [hcast]
  omega

/--
  THEOREM 3 (Universal Goodman's Theorem & Exact K_3 Ramsey Multiplicity, ALL `n : Nat`):
  For EVERY finite simple graph `G` on `Fin n`:
    `n * (n - 1) * (n - 5) <= 24 * T(G)` (exact `Int` inequality for ALL `n : Nat`),
  establishing the universal Ramsey multiplicity lower bound `c(K_3) >= 1/4`.
-/
theorem goodman_ramsey_multiplicity_all_n (n : Nat) (G : SimpleGraph n) :
    (n : Int) * ((n : Int) - 1) * ((n : Int) - 5) ≤ 24 * (G.numMonoTriangles : Int) := by
  match n with
  | 0 => simp; omega
  | 1 => simp; omega
  | m + 2 =>
    have hdeg_bd : ∀ v : Fin (m + 2),
        4 * (G.deg v * (m + 1 - G.deg v)) ≤ (m + 1) * (m + 1) := by
      intro v
      have hle : G.deg v ≤ m + 1 := G.deg_le v
      have h4 := four_mul_le_add_sq (G.deg v) (m + 1 - G.deg v)
      have hsum : G.deg v + (m + 1 - G.deg v) = m + 1 := by omega
      rw [hsum, Nat.mul_assoc] at h4
      exact h4
    have hW_bd : 4 * finSum (fun v => G.deg v * (m + 1 - G.deg v)) ≤
        (m + 2) * ((m + 1) * (m + 1)) := by
      rw [← finSum_mul_left]
      have h := finSum_le_finSum hdeg_bd
      rw [finSum_const] at h
      exact h
    have hid := goodman_exact_identity_nat (m + 2) G
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : m + 2 - 2 = m := by omega
    rw [hsub1, hsub2] at hid
    have hmul4 :
        24 * G.numMonoTriangles +
        3 * (4 * finSum (fun v => G.deg v * (m + 1 - G.deg v))) =
        4 * ((m + 2) * (m + 1) * m) := by omega
    have hnat_ineq :
        4 * ((m + 2) * (m + 1) * m) ≤
        24 * G.numMonoTriangles + 3 * ((m + 2) * ((m + 1) * (m + 1))) := by omega
    have hint :
        ((4 * ((m + 2) * (m + 1) * m) : Nat) : Int) ≤
        ((24 * G.numMonoTriangles + 3 * ((m + 2) * ((m + 1) * (m + 1))) : Nat) : Int) :=
      Int.ofNat_le.mpr hnat_ineq
    simp only [Int.natCast_add, Int.natCast_mul] at hint
    have hcast2 : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
    have hcast1 : ((1 : Nat) : Int) = 1 := rfl
    have hcast2n : ((2 : Nat) : Int) = 2 := rfl
    have hcast3 : ((3 : Nat) : Int) = 3 := rfl
    have hcast4 : ((4 : Nat) : Int) = 4 := rfl
    have hcast24 : ((24 : Nat) : Int) = 24 := rfl
    rw [hcast1, hcast2n, hcast3, hcast4, hcast24] at hint
    rw [hcast2]
    have halg :
        ((m : Int) + 2) * (((m : Int) + 2) - 1) * (((m : Int) + 2) - 5) =
        4 * (((m : Int) + 2) * ((m : Int) + 1) * (m : Int)) -
        3 * (((m : Int) + 2) * (((m : Int) + 1) * ((m : Int) + 1))) := by
      have hA : (((m : Int) + 2) - 1) = (m : Int) + 1 := by omega
      have hB : (((m : Int) + 2) - 5) = (m : Int) - 3 := by omega
      rw [hA, hB]
      have h1 : 4 * (((m : Int) + 2) * ((m : Int) + 1) * (m : Int)) =
          ((m : Int) + 2) * ((m : Int) + 1) * (4 * (m : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm 4 (((m : Int) + 2) * ((m : Int) + 1)), Int.mul_assoc]
      have h2 : 3 * (((m : Int) + 2) * (((m : Int) + 1) * ((m : Int) + 1))) =
          ((m : Int) + 2) * ((m : Int) + 1) * (3 * ((m : Int) + 1)) := by
        rw [← Int.mul_assoc ((m : Int) + 2), ← Int.mul_assoc,
            Int.mul_comm 3 (((m : Int) + 2) * ((m : Int) + 1)), Int.mul_assoc]
      rw [h1, h2, ← Int.mul_sub]
      congr 1
      omega
    rw [halg]
    omega

/-! ### Bonus Corollaries: Exact Ramsey Number `R(3, 3) = 6` and Multiplicity at `n = 6` -/

/-- Every 2-coloring of `K_6` contains at least 2 monochromatic triangles (proving `R(3, 3) <= 6`). -/
theorem ramsey_3_3_at_least_two_triangles (G : SimpleGraph 6) :
    2 ≤ G.numMonoTriangles := by
  have h := goodman_ramsey_multiplicity_all_n 6 G
  omega

/-- The 5-cycle `C_5` on `Fin 5`, proving `R(3, 3) > 5` and sharpness of Goodman at `n = 5`. -/
def cycle5 : SimpleGraph 5 where
  adj u v := decide ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)
  loopless v := by
    have hlt := v.isLt
    have hne : (v.val + 1) % 5 ≠ v.val := by omega
    simp [hne]
  symm u v := by
    by_cases h : (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
    · have h' : (v.val + 1) % 5 = u.val ∨ (u.val + 1) % 5 = v.val := Or.symm h
      simp [h, h']
    · have h' : ¬((v.val + 1) % 5 = u.val ∨ (u.val + 1) % 5 = v.val) :=
        fun hor => h (Or.symm hor)
      simp [h, h']

theorem c5_zero_mono_triangles : cycle5.numMonoTriangles = 0 := by
  decide

end TuranFlag
