-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.Hypergraph3
import DiscreteMath.HypergraphTuran.FanoTuranLowerBound

namespace DiscreteMath.HypergraphTuran

/-!
# Fano Plane Turán Density `π(F_7) = 3/4` (de Caen & Füredi 2000)

Elementary, zero-Mathlib, choice-free Lean 4 formalization of the proof of de Caen and Füredi (2000) of Vera T. Sós's conjecture:
for every `n : Nat` and every `F_7`-free 3-uniform hypergraph `H` on `Fin n`,

  `4 * H.edgeCount ≤ 3 * choose3 n + 2 * n * n`,

combined with the balanced complete bipartite lower bound `3 * choose3 n ≤ 4 * e(B_n)`
to establish `π(F_7) = 3/4` in exact cleared-denominator integer arithmetic.

Proof architecture:
1. `matrix4x3_no_matching_sum_le_8`: Every `4 × 3` Boolean matrix without a 3-matching
   has at most 8 `true` entries (elementary pigeonhole proof).
2. `four_link_quad_weight_le_20`: If `H` is `F_7`-free and `{x0,x1,x2,x3}` spans a `K_4^3`,
   then on any 4 distinct vertices `{y0,y1,y2,y3}` disjoint from `X`, the 4-link weight
   `w_X` sums to at most `20` across the 6 pairs of `Q`.
3. `weighted_graph_bound`: If a symmetric integer weight `a(u,v) ≤ 1` (`a(u,u) = 0`)
   satisfies `∑_{pairs in Q} a ≤ 2` on every 4-set `Q`, then `∑_{u,v} a(u,v) ≤ 2 * m`
   (3-case strong induction deleting a good cherry `{x,y,z}` or a positive edge `{u,v}`).
4. `fano_free_upper_bound`: Strong induction on `n` deleting a `K_4^3` (or applying
   4-set averaging when `K_4^3`-free).
-/

private def b2n (b : Bool) : Nat := if b then 1 else 0

private theorem pair_le_one_add_and (a b : Bool) :
    b2n a + b2n b ≤ 1 + b2n (a && b) := by
  cases a <;> cases b <;> decide

/-- Helper: count of `true` entries in a column of height 4. -/
private def colSum4 (M : Fin 4 → Bool) : Nat :=
  b2n (M 0) + b2n (M 1) + b2n (M 2) + b2n (M 3)

private theorem colSum4_le_4 (M : Fin 4 → Bool) : colSum4 M ≤ 4 := by
  unfold colSum4 b2n
  cases M 0 <;> cases M 1 <;> cases M 2 <;> cases M 3 <;> decide

private theorem exists_one_of_colSum4_ge_1 (M : Fin 4 → Bool) (h : 1 ≤ colSum4 M) :
    ∃ r : Fin 4, M r = true := by
  unfold colSum4 b2n at h
  cases h0 : M 0
  · cases h1 : M 1
    · cases h2 : M 2
      · cases h3 : M 3
        · simp_all
        · exact ⟨3, h3⟩
      · exact ⟨2, h2⟩
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

private theorem exists_ne_of_colSum4_ge_2 (M : Fin 4 → Bool) (h : 2 ≤ colSum4 M) (r0 : Fin 4) :
    ∃ r : Fin 4, r ≠ r0 ∧ M r = true := by
  unfold colSum4 b2n at h
  by_cases h0 : (0 : Fin 4) ≠ r0 ∧ M 0 = true
  · exact ⟨0, h0⟩
  by_cases h1 : (1 : Fin 4) ≠ r0 ∧ M 1 = true
  · exact ⟨1, h1⟩
  by_cases h2 : (2 : Fin 4) ≠ r0 ∧ M 2 = true
  · exact ⟨2, h2⟩
  by_cases h3 : (3 : Fin 4) ≠ r0 ∧ M 3 = true
  · exact ⟨3, h3⟩
  exfalso
  match r0 with
  | ⟨a, ha⟩ =>
    have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha4 with rfl | rfl | rfl | rfl <;>
      cases hM0 : M 0 <;> cases hM1 : M 1 <;> cases hM2 : M 2 <;> cases hM3 : M 3 <;>
      simp_all <;> omega

private theorem exists_ne2_of_colSum4_ge_3 (M : Fin 4 → Bool) (h : 3 ≤ colSum4 M) (r0 r1 : Fin 4) :
    ∃ r : Fin 4, r ≠ r0 ∧ r ≠ r1 ∧ M r = true := by
  unfold colSum4 b2n at h
  by_cases h0 : (0 : Fin 4) ≠ r0 ∧ (0 : Fin 4) ≠ r1 ∧ M 0 = true
  · exact ⟨0, h0⟩
  by_cases h1 : (1 : Fin 4) ≠ r0 ∧ (1 : Fin 4) ≠ r1 ∧ M 1 = true
  · exact ⟨1, h1⟩
  by_cases h2 : (2 : Fin 4) ≠ r0 ∧ (2 : Fin 4) ≠ r1 ∧ M 2 = true
  · exact ⟨2, h2⟩
  by_cases h3 : (3 : Fin 4) ≠ r0 ∧ (3 : Fin 4) ≠ r1 ∧ M 3 = true
  · exact ⟨3, h3⟩
  exfalso
  match r0, r1 with
  | ⟨a, ha⟩, ⟨b, hb⟩ =>
    have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    have hb4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases ha4 with rfl | rfl | rfl | rfl <;> rcases hb4 with rfl | rfl | rfl | rfl <;>
      cases hM0 : M 0 <;> cases hM1 : M 1 <;> cases hM2 : M 2 <;> cases hM3 : M 3 <;>
      simp_all <;> omega

/-- Elementary `4 × 3` Hall bound: a `4 × 3` Boolean matrix with no matching of size 3
    has at most 8 `true` entries. -/
theorem matrix4x3_no_matching_sum_le_8 (M0 M1 M2 : Fin 4 → Bool)
    (hno : ∀ c0 c1 c2 : Fin 4, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      ¬ (M0 c0 = true ∧ M1 c1 = true ∧ M2 c2 = true)) :
    colSum4 M0 + colSum4 M1 + colSum4 M2 ≤ 8 := by
  have hb0 := colSum4_le_4 M0
  have hb1 := colSum4_le_4 M1
  have hb2 := colSum4_le_4 M2
  by_cases hsum : colSum4 M0 + colSum4 M1 + colSum4 M2 ≤ 8
  · exact hsum
  · exfalso
    have hs : 9 ≤ colSum4 M0 + colSum4 M1 + colSum4 M2 := by omega
    have hge1_0 : 1 ≤ colSum4 M0 := by omega
    have hge1_1 : 1 ≤ colSum4 M1 := by omega
    have hge1_2 : 1 ≤ colSum4 M2 := by omega
    -- At least one column has ≥ 3 ones, and of the remaining two at least one has ≥ 2 ones.
    by_cases h0_3 : 3 ≤ colSum4 M0
    · by_cases h1_2 : 2 ≤ colSum4 M1
      · obtain ⟨c2, hc2⟩ := exists_one_of_colSum4_ge_1 M2 hge1_2
        obtain ⟨c1, h12, hc1⟩ := exists_ne_of_colSum4_ge_2 M1 h1_2 c2
        obtain ⟨c0, h01, h02, hc0⟩ := exists_ne2_of_colSum4_ge_3 M0 h0_3 c1 c2
        exact hno c0 c1 c2 h01 h02 h12 ⟨hc0, hc1, hc2⟩
      · have h2_2 : 2 ≤ colSum4 M2 := by omega
        obtain ⟨c1, hc1⟩ := exists_one_of_colSum4_ge_1 M1 hge1_1
        obtain ⟨c2, h21, hc2⟩ := exists_ne_of_colSum4_ge_2 M2 h2_2 c1
        obtain ⟨c0, h01, h02, hc0⟩ := exists_ne2_of_colSum4_ge_3 M0 h0_3 c1 c2
        exact hno c0 c1 c2 h01 h02 (Ne.symm h21) ⟨hc0, hc1, hc2⟩
    · by_cases h1_3 : 3 ≤ colSum4 M1
      · by_cases h0_2 : 2 ≤ colSum4 M0
        · obtain ⟨c2, hc2⟩ := exists_one_of_colSum4_ge_1 M2 hge1_2
          obtain ⟨c0, h02, hc0⟩ := exists_ne_of_colSum4_ge_2 M0 h0_2 c2
          obtain ⟨c1, h10, h12, hc1⟩ := exists_ne2_of_colSum4_ge_3 M1 h1_3 c0 c2
          exact hno c0 c1 c2 (Ne.symm h10) h02 h12 ⟨hc0, hc1, hc2⟩
        · have h2_2 : 2 ≤ colSum4 M2 := by omega
          obtain ⟨c0, hc0⟩ := exists_one_of_colSum4_ge_1 M0 hge1_0
          obtain ⟨c2, h20, hc2⟩ := exists_ne_of_colSum4_ge_2 M2 h2_2 c0
          obtain ⟨c1, h10, h12, hc1⟩ := exists_ne2_of_colSum4_ge_3 M1 h1_3 c0 c2
          exact hno c0 c1 c2 (Ne.symm h10) (Ne.symm h20) h12 ⟨hc0, hc1, hc2⟩
      · have h2_3 : 3 ≤ colSum4 M2 := by omega
        by_cases h0_2 : 2 ≤ colSum4 M0
        · obtain ⟨c1, hc1⟩ := exists_one_of_colSum4_ge_1 M1 hge1_1
          obtain ⟨c0, h01, hc0⟩ := exists_ne_of_colSum4_ge_2 M0 h0_2 c1
          obtain ⟨c2, h20, h21, hc2⟩ := exists_ne2_of_colSum4_ge_3 M2 h2_3 c0 c1
          exact hno c0 c1 c2 h01 (Ne.symm h20) (Ne.symm h21) ⟨hc0, hc1, hc2⟩
        · have h1_2 : 2 ≤ colSum4 M1 := by omega
          obtain ⟨c0, hc0⟩ := exists_one_of_colSum4_ge_1 M0 hge1_0
          obtain ⟨c1, h10, hc1⟩ := exists_ne_of_colSum4_ge_2 M1 h1_2 c0
          obtain ⟨c2, h20, h21, hc2⟩ := exists_ne2_of_colSum4_ge_3 M2 h2_3 c0 c1
          exact hno c0 c1 c2 (Ne.symm h10) (Ne.symm h20) (Ne.symm h21) ⟨hc0, hc1, hc2⟩

/-- 4-link weight of a pair `(u, v)` with respect to 4 vertices `x : Fin 4 → Fin n`. -/
def fourLinkWeight {n : Nat} (H : Hypergraph3 n) (x : Fin 4 → Fin n) (u v : Fin n) : Nat :=
  b2n (H.edge (x 0) u v) + b2n (H.edge (x 1) u v) + b2n (H.edge (x 2) u v) + b2n (H.edge (x 3) u v)

/-- **Lemma A1 (4-Link Fano Forcing Bound `w_X(Q) ≤ 20`)**:
    If `H` is `F_7`-free and `x : Fin 4 → Fin n` is an injective `K_4^3`, then for any
    4 distinct vertices `y0, y1, y2, y3` disjoint from `{x 0, x 1, x 2, x 3}`, the sum of
    `fourLinkWeight H x` over the 6 pairs of `{y0, y1, y2, y3}` is at most `20`. -/
theorem four_link_quad_weight_le_20 {n : Nat} (H : Hypergraph3 n) (hF : H.IsFanoFree)
    (x : Fin 4 → Fin n)
    (hx_inj : Function.Injective x)
    (hx_k4 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → H.edge (x i) (x j) (x k) = true)
    (y0 y1 y2 y3 : Fin n)
    (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy03 : y0 ≠ y3)
    (hy12 : y1 ≠ y2) (hy13 : y1 ≠ y3) (hy23 : y2 ≠ y3)
    (hdisj : ∀ i : Fin 4, x i ≠ y0 ∧ x i ≠ y1 ∧ x i ≠ y2 ∧ x i ≠ y3) :
    fourLinkWeight H x y0 y1 + fourLinkWeight H x y0 y2 + fourLinkWeight H x y0 y3 +
    fourLinkWeight H x y1 y2 + fourLinkWeight H x y1 y3 + fourLinkWeight H x y2 y3 ≤ 20 := by
  let M0 : Fin 4 → Bool := fun i => H.edge (x i) y0 y1 && H.edge (x i) y2 y3
  let M1 : Fin 4 → Bool := fun i => H.edge (x i) y0 y2 && H.edge (x i) y1 y3
  let M2 : Fin 4 → Bool := fun i => H.edge (x i) y0 y3 && H.edge (x i) y1 y2
  have hno : ∀ c0 c1 c2 : Fin 4, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      ¬ (M0 c0 = true ∧ M1 c1 = true ∧ M2 c2 = true) := by
    intro c0 c1 c2 h01 h02 h12 ⟨hm0, hm1, hm2⟩
    simp only [M0, M1, M2, Bool.and_eq_true] at hm0 hm1 hm2
    have hline : H.edge (x c0) (x c1) (x c2) = true := hx_k4 c0 c1 c2 h01 h02 h12
    have hd0 := hdisj c0
    have hd1 := hdisj c1
    have hd2 := hdisj c2
    exact hF (x c0) (x c1) (x c2) y0 y1 y2 y3
      (hx_inj.ne h01) (hx_inj.ne h02) hd0.1 hd0.2.1 hd0.2.2.1 hd0.2.2.2
      (hx_inj.ne h12) hd1.1 hd1.2.1 hd1.2.2.1 hd1.2.2.2
      hd2.1 hd2.2.1 hd2.2.2.1 hd2.2.2.2
      hy01 hy02 hy03 hy12 hy13 hy23
      ⟨hline, hm0.1, hm0.2, hm1.1, hm1.2, hm2.1, hm2.2⟩
  have hhall := matrix4x3_no_matching_sum_le_8 M0 M1 M2 hno
  have hcolor : ∀ i : Fin 4,
      b2n (H.edge (x i) y0 y1) + b2n (H.edge (x i) y0 y2) + b2n (H.edge (x i) y0 y3) +
      b2n (H.edge (x i) y1 y2) + b2n (H.edge (x i) y1 y3) + b2n (H.edge (x i) y2 y3) ≤
      3 + b2n (M0 i) + b2n (M1 i) + b2n (M2 i) := by
    intro i
    have p0 := pair_le_one_add_and (H.edge (x i) y0 y1) (H.edge (x i) y2 y3)
    have p1 := pair_le_one_add_and (H.edge (x i) y0 y2) (H.edge (x i) y1 y3)
    have p2 := pair_le_one_add_and (H.edge (x i) y0 y3) (H.edge (x i) y1 y2)
    dsimp only [M0, M1, M2]
    omega
  have hc0 := hcolor 0
  have hc1 := hcolor 1
  have hc2 := hcolor 2
  have hc3 := hcolor 3
  unfold fourLinkWeight colSum4 at *
  omega

/-! ### Lemma A2: Constructive 3-Case Strong Induction on Weighted Graphs -/

/-- Ordered weight sum `∑_{u, v : Fin m} a u v`. -/
def orderedWeightSum (m : Nat) (a : Fin m → Fin m → Int) : Int :=
  sumFinInt m fun u => sumFinInt m fun v => a u v

private theorem orderedWeightSum_deleteVertex {m : Nat} (a : Fin (m + 1) → Fin (m + 1) → Int)
    (hsym : ∀ u v, a u v = a v u) (hdiag : ∀ u, a u u = 0) (v : Fin (m + 1)) :
    orderedWeightSum (m + 1) a =
      orderedWeightSum m (fun i j => a (skipFin v i) (skipFin v j)) +
      2 * sumFinInt m (fun i => a v (skipFin v i)) := by
  unfold orderedWeightSum
  rw [sumFinInt_split v]
  have hrow : sumFinInt (m + 1) (fun j => a v j) = sumFinInt m (fun j => a v (skipFin v j)) := by
    rw [sumFinInt_split v, hdiag v, Int.zero_add]
  have hrest :
      sumFinInt m (fun i => sumFinInt (m + 1) (fun j => a (skipFin v i) j)) =
      sumFinInt m (fun i => a v (skipFin v i)) +
      sumFinInt m (fun i => sumFinInt m (fun j => a (skipFin v i) (skipFin v j))) := by
    rw [← sumFinInt_add]
    apply sumFinInt_congr; intro i
    rw [sumFinInt_split v, hsym (skipFin v i) v]
  rw [hrow, hrest]
  dsimp only
  omega

/-- Constructive search over `Fin m` (choice-free). -/
private def findFin (m : Nat) (p : Fin m → Bool) : Option (Fin m) :=
  match m with
  | 0 => none
  | m + 1 =>
    if p (Fin.last m) then some (Fin.last m)
    else match findFin m (fun i => p i.castSucc) with
      | some i => some i.castSucc
      | none => none

private theorem findFin_some {m : Nat} {p : Fin m → Bool} {i : Fin m}
    (h : findFin m p = some i) : p i = true := by
  induction m with
  | zero => simp [findFin] at h
  | succ m ih =>
    unfold findFin at h
    split at h
    · rename_i hp
      injection h with hi
      subst hi; exact hp
    · cases hf : findFin m (fun k => p k.castSucc) with
      | none => rw [hf] at h; simp at h
      | some j =>
        rw [hf] at h
        injection h with hi
        subst hi
        exact ih hf

private theorem findFin_none {m : Nat} {p : Fin m → Bool}
    (h : findFin m p = none) (i : Fin m) : p i = false := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold findFin at h
    split at h
    · simp at h
    · rename_i hlast
      cases hf : findFin m (fun k => p k.castSucc) with
      | some j => rw [hf] at h; simp at h
      | none =>
        by_cases hi : i.val < m
        · let i' : Fin m := ⟨i.val, hi⟩
          have heq : i = i'.castSucc := Fin.ext rfl
          rw [heq]
          exact ih hf i'
        · have heq : i = Fin.last m := Fin.ext (by change i.val = m; omega)
          rw [heq]
          cases hpl : p (Fin.last m) <;> simp_all

/-- Constructive search for a pair `(u, v)` satisfying `p u v`. -/
private def findPair (m : Nat) (p : Fin m → Fin m → Bool) : Option (Fin m × Fin m) :=
  match findFin m (fun u => (findFin m (fun v => p u v)).isSome) with
  | none => none
  | some u =>
    match findFin m (fun v => p u v) with
    | none => none
    | some v => some (u, v)

private theorem findPair_some {m : Nat} {p : Fin m → Fin m → Bool} {u v : Fin m}
    (h : findPair m p = some (u, v)) : p u v = true := by
  unfold findPair at h
  cases h1 : findFin m (fun x => (findFin m (fun y => p x y)).isSome) with
  | none => rw [h1] at h; simp at h
  | some x =>
    rw [h1] at h
    dsimp only at h
    cases h2 : findFin m (fun y => p x y) with
    | none => rw [h2] at h; simp at h
    | some y =>
      rw [h2] at h
      injection h with hpair
      cases hpair
      exact findFin_some h2

private theorem findPair_none {m : Nat} {p : Fin m → Fin m → Bool}
    (h : findPair m p = none) (u v : Fin m) : p u v = false := by
  unfold findPair at h
  cases h1 : findFin m (fun x => (findFin m (fun y => p x y)).isSome) with
  | none =>
    have hf := findFin_none h1 u
    cases h2 : findFin m (fun y => p u y) with
    | some y => rw [h2] at hf; simp at hf
    | none => exact findFin_none h2 v
  | some x =>
    have hs := findFin_some h1
    rw [h1] at h
    dsimp only at h
    cases h2 : findFin m (fun y => p x y) with
    | none => rw [h2] at hs; simp at hs
    | some y => rw [h2] at h; simp at h

/-- Constructive search for a triple `(x, y, z)` satisfying `p x y z`. -/
private def findTriple (m : Nat) (p : Fin m → Fin m → Fin m → Bool) :
    Option (Fin m × Fin m × Fin m) :=
  match findFin m (fun x => (findPair m (fun y z => p x y z)).isSome) with
  | none => none
  | some x =>
    match findPair m (fun y z => p x y z) with
    | none => none
    | some (y, z) => some (x, y, z)

private theorem findTriple_some {m : Nat} {p : Fin m → Fin m → Fin m → Bool} {x y z : Fin m}
    (h : findTriple m p = some (x, y, z)) : p x y z = true := by
  unfold findTriple at h
  cases h1 : findFin m (fun a => (findPair m (fun b c => p a b c)).isSome) with
  | none => rw [h1] at h; simp at h
  | some a =>
    rw [h1] at h
    dsimp only at h
    cases h2 : findPair m (fun b c => p a b c) with
    | none => rw [h2] at h; simp at h
    | some bc =>
      rw [h2] at h
      rcases bc with ⟨b, c⟩
      injection h with heq
      cases heq
      exact findPair_some h2

private theorem findTriple_none {m : Nat} {p : Fin m → Fin m → Fin m → Bool}
    (h : findTriple m p = none) (x y z : Fin m) : p x y z = false := by
  unfold findTriple at h
  cases h1 : findFin m (fun a => (findPair m (fun b c => p a b c)).isSome) with
  | none =>
    have hf := findFin_none h1 x
    cases h2 : findPair m (fun b c => p x b c) with
    | some bc => rw [h2] at hf; simp at hf
    | none => exact findPair_none h2 y z
  | some a =>
    have hs := findFin_some h1
    rw [h1] at h
    dsimp only at h
    cases h2 : findPair m (fun b c => p a b c) with
    | none => rw [h2] at hs; simp at hs
    | some bc => rw [h2] at h; simp at h

/-- **Lemma A2 (Inductive Weighted-Graph Bound)**:
    If `a : Fin m → Fin m → Int` is symmetric, zero on the diagonal, bounded above by `1`,
    and sums to at most `2` over the 6 pairs of every 4-set, then
    `∑_{u, v : Fin m} a u v ≤ 2 * m`. -/
theorem weighted_graph_bound (m : Nat) (a : Fin m → Fin m → Int)
    (hsym : ∀ u v, a u v = a v u)
    (hdiag : ∀ u, a u u = 0)
    (hle1 : ∀ u v, a u v ≤ 1)
    (hquad : ∀ x y z t : Fin m,
      x ≠ y → x ≠ z → x ≠ t → y ≠ z → y ≠ t → z ≠ t →
      a x y + a x z + a x t + a y z + a y t + a z t ≤ 2) :
    orderedWeightSum m a ≤ 2 * (m : Int) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [orderedWeightSum, sumFinInt]
    | 1 =>
      simp only [orderedWeightSum, sumFinInt]
      have h0 : a (Fin.last 0) (Fin.last 0) = 0 := hdiag (Fin.last 0)
      omega
    | 2 =>
      unfold orderedWeightSum
      have hrow : ∀ u : Fin 2, sumFinInt 2 (fun v => a u v) ≤ 1 := by
        intro u
        rw [sumFinInt_split u, hdiag u, Int.zero_add]
        have hle : sumFinInt 1 (fun i => a u (skipFin u i)) ≤ sumFinInt 1 (fun _ => (1 : Int)) :=
          sumFinInt_le_sumFinInt (fun i => hle1 u (skipFin u i))
        rw [sumFinInt_const] at hle; omega
      have hall := sumFinInt_le_sumFinInt hrow
      rw [sumFinInt_const] at hall; omega
    | 3 =>
      unfold orderedWeightSum
      have hrow : ∀ u : Fin 3, sumFinInt 3 (fun v => a u v) ≤ 2 := by
        intro u
        rw [sumFinInt_split u, hdiag u, Int.zero_add]
        have hle : sumFinInt 2 (fun i => a u (skipFin u i)) ≤ sumFinInt 2 (fun _ => (1 : Int)) :=
          sumFinInt_le_sumFinInt (fun i => hle1 u (skipFin u i))
        rw [sumFinInt_const] at hle; omega
      have hall := sumFinInt_le_sumFinInt hrow
      rw [sumFinInt_const] at hall; omega
    | r + 4 =>
      let pCherry : Fin (r + 4) → Fin (r + 4) → Fin (r + 4) → Bool := fun x y z =>
        decide (x ≠ y) && decide (x ≠ z) && decide (y ≠ z) &&
        decide (a x y = 1) && decide (a x z = 1) && decide (0 ≤ a y z)
      cases hch : findTriple (r + 4) pCherry with
      | some xyz =>
        rcases xyz with ⟨x, y, z⟩
        have hcp := findTriple_some hch
        simp only [pCherry, Bool.and_eq_true, decide_eq_true_eq] at hcp
        rcases hcp with ⟨⟨⟨⟨⟨hxy, hxz⟩, hyz⟩, haxy⟩, haxz⟩, hayz⟩
        let a1 : Fin (r + 3) → Fin (r + 3) → Int := fun i j => a (skipFin x i) (skipFin x j)
        have hd1 := orderedWeightSum_deleteVertex a hsym hdiag x
        let y1 : Fin (r + 3) := unskipFin x y (Ne.symm hxy)
        let z1 : Fin (r + 3) := unskipFin x z (Ne.symm hxz)
        have hy1 : skipFin x y1 = y := skipFin_unskipFin x y (Ne.symm hxy)
        have hz1 : skipFin x z1 = z := skipFin_unskipFin x z (Ne.symm hxz)
        have hyz1 : y1 ≠ z1 := fun heq => hyz (by rw [← hy1, ← hz1, heq])
        let a2 : Fin (r + 2) → Fin (r + 2) → Int := fun i j => a1 (skipFin y1 i) (skipFin y1 j)
        have hsym1 : ∀ u v, a1 u v = a1 v u := fun u v => hsym _ _
        have hdiag1 : ∀ u, a1 u u = 0 := fun u => hdiag _
        have hd2 := orderedWeightSum_deleteVertex a1 hsym1 hdiag1 y1
        let z2 : Fin (r + 2) := unskipFin y1 z1 (Ne.symm hyz1)
        have hz2 : skipFin y1 z2 = z1 := skipFin_unskipFin y1 z1 (Ne.symm hyz1)
        let a3 : Fin (r + 1) → Fin (r + 1) → Int := fun i j => a2 (skipFin z2 i) (skipFin z2 j)
        have hsym2 : ∀ u v, a2 u v = a2 v u := fun u v => hsym1 _ _
        have hdiag2 : ∀ u, a2 u u = 0 := fun u => hdiag1 _
        have hd3 := orderedWeightSum_deleteVertex a2 hsym2 hdiag2 z2
        let emb : Fin (r + 1) → Fin (r + 4) := fun i => skipFin x (skipFin y1 (skipFin z2 i))
        have hemb_inj : Function.Injective emb := by
          intro i j hij
          exact skipFin_injective z2 (skipFin_injective y1 (skipFin_injective x hij))
        have hih : orderedWeightSum (r + 1) a3 ≤ 2 * ((r + 1 : Nat) : Int) := by
          apply ih (r + 1) (by omega) a3
          · intro u v; exact hsym (emb u) (emb v)
          · intro u; exact hdiag (emb u)
          · intro u v; exact hle1 (emb u) (emb v)
          · intro p q r' s hpq hpr hps hqr hqs hrs
            exact hquad (emb p) (emb q) (emb r') (emb s)
              (hemb_inj.ne hpq) (hemb_inj.ne hpr) (hemb_inj.ne hps)
              (hemb_inj.ne hqr) (hemb_inj.ne hqs) (hemb_inj.ne hrs)
        have hs1 : sumFinInt (r + 3) (fun i => a x (skipFin x i)) =
            a x y + a x z + sumFinInt (r + 1) (fun i => a x (emb i)) := by
          rw [sumFinInt_split y1, hy1, sumFinInt_split z2]
          simp only [hz2, hz1]
          change a x y + (a x z + sumFinInt (r + 1) (fun i => a x (emb i))) = _
          omega
        have hs2 : sumFinInt (r + 2) (fun i => a1 y1 (skipFin y1 i)) =
            a y z + sumFinInt (r + 1) (fun i => a y (emb i)) := by
          rw [sumFinInt_split z2]
          simp only [a1, hy1, hz2, hz1]
          rfl
        have hs3 : sumFinInt (r + 1) (fun i => a2 z2 (skipFin z2 i)) =
            sumFinInt (r + 1) (fun i => a z (emb i)) := by
          apply sumFinInt_congr; intro i
          simp only [a2, a1, hz2, hz1, emb]
        have hcross : ∀ i : Fin (r + 1), a x (emb i) + a y (emb i) + a z (emb i) ≤ -a y z := by
          intro i
          have hx_ne : x ≠ emb i := Ne.symm (skipFin_ne x _)
          have hy_ne : y ≠ emb i := by
            rw [← hy1]; intro heq
            exact skipFin_ne y1 _ (skipFin_injective x heq.symm)
          have hz_ne : z ≠ emb i := by
            rw [← hz1, ← hz2]; intro heq
            exact skipFin_ne z2 _ (skipFin_injective y1 (skipFin_injective x heq.symm))
          have hq := hquad x y z (emb i) hxy hxz hx_ne hyz hy_ne hz_ne
          omega
        have hcross_sum :
            sumFinInt (r + 1) (fun i => a x (emb i)) +
            sumFinInt (r + 1) (fun i => a y (emb i)) +
            sumFinInt (r + 1) (fun i => a z (emb i)) ≤ ((r + 1 : Nat) : Int) * (-a y z) := by
          rw [← sumFinInt_add, ← sumFinInt_add]
          have hle := sumFinInt_le_sumFinInt hcross
          rw [sumFinInt_const] at hle
          exact hle
        have hayz_le1 : a y z ≤ 1 := hle1 y z
        have hmargin : 2 * (a x y + a x z + a y z) + 2 * (((r + 1 : Nat) : Int) * (-a y z)) ≤ 4 := by
          have hcases : a y z = 0 ∨ a y z = 1 := by omega
          rcases hcases with h0 | h1
          · rw [h0]; omega
          · rw [h1]; omega
        have ha3_eq : orderedWeightSum (r + 1) (fun i j => a2 (skipFin z2 i) (skipFin z2 j)) =
            orderedWeightSum (r + 1) a3 := rfl
        have ha2_eq : orderedWeightSum (r + 2) (fun i j => a1 (skipFin y1 i) (skipFin y1 j)) =
            orderedWeightSum (r + 2) a2 := rfl
        have ha1_eq : orderedWeightSum (r + 3) (fun i j => a (skipFin x i) (skipFin x j)) =
            orderedWeightSum (r + 3) a1 := rfl
        rw [ha1_eq] at hd1
        rw [ha2_eq] at hd2
        rw [ha3_eq] at hd3
        rw [hd1, hd2, hd3, hs1, hs2, hs3] at *
        omega
      | none =>
        let pPos : Fin (r + 4) → Fin (r + 4) → Bool := fun u v => decide (u ≠ v) && decide (a u v = 1)
        cases hp : findPair (r + 4) pPos with
        | none =>
          have hall0 : ∀ u v : Fin (r + 4), a u v ≤ 0 := by
            intro u v
            by_cases huv : u = v
            · subst huv; rw [hdiag u]; exact Int.le_refl 0
            · have hf := findPair_none hp u v
              have hle := hle1 u v
              simp only [pPos, huv, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
                decide_eq_false_iff_not] at hf
              omega
          have hsum0 : orderedWeightSum (r + 4) a ≤ 0 := by
            unfold orderedWeightSum
            have hrow : ∀ u : Fin (r + 4), sumFinInt (r + 4) (fun v => a u v) ≤ 0 := by
              intro u
              have h := sumFinInt_le_sumFinInt (fun v => hall0 u v)
              rw [sumFinInt_const, Int.mul_zero] at h
              exact h
            have h := sumFinInt_le_sumFinInt hrow
            rw [sumFinInt_const, Int.mul_zero] at h
            exact h
          omega
        | some uv =>
          rcases uv with ⟨u, v⟩
          have hpv := findPair_some hp
          simp only [pPos, Bool.and_eq_true, decide_eq_true_eq] at hpv
          rcases hpv with ⟨huv, hauv⟩
          let a1 : Fin (r + 3) → Fin (r + 3) → Int := fun i j => a (skipFin u i) (skipFin u j)
          have hd1 := orderedWeightSum_deleteVertex a hsym hdiag u
          let v1 : Fin (r + 3) := unskipFin u v (Ne.symm huv)
          have hv1 : skipFin u v1 = v := skipFin_unskipFin u v (Ne.symm huv)
          let a2 : Fin (r + 2) → Fin (r + 2) → Int := fun i j => a1 (skipFin v1 i) (skipFin v1 j)
          have hsym1 : ∀ p q, a1 p q = a1 q p := fun p q => hsym _ _
          have hdiag1 : ∀ p, a1 p p = 0 := fun p => hdiag _
          have hd2 := orderedWeightSum_deleteVertex a1 hsym1 hdiag1 v1
          let emb : Fin (r + 2) → Fin (r + 4) := fun i => skipFin u (skipFin v1 i)
          have hemb_inj : Function.Injective emb := by
            intro i j hij
            exact skipFin_injective v1 (skipFin_injective u hij)
          have hih : orderedWeightSum (r + 2) a2 ≤ 2 * ((r + 2 : Nat) : Int) := by
            apply ih (r + 2) (by omega) a2
            · intro p q; exact hsym (emb p) (emb q)
            · intro p; exact hdiag (emb p)
            · intro p q; exact hle1 (emb p) (emb q)
            · intro p q r' s hpq hpr hps hqr hqs hrs
              exact hquad (emb p) (emb q) (emb r') (emb s)
                (hemb_inj.ne hpq) (hemb_inj.ne hpr) (hemb_inj.ne hps)
                (hemb_inj.ne hqr) (hemb_inj.ne hqs) (hemb_inj.ne hrs)
          have hs1 : sumFinInt (r + 3) (fun i => a u (skipFin u i)) =
              a u v + sumFinInt (r + 2) (fun i => a u (emb i)) := by
            rw [sumFinInt_split v1, hv1]
          have hs2 : sumFinInt (r + 2) (fun i => a1 v1 (skipFin v1 i)) =
              sumFinInt (r + 2) (fun i => a v (emb i)) := by
            apply sumFinInt_congr; intro i; simp only [a1, hv1, emb]
          have hpair_le0 : ∀ i : Fin (r + 2), a u (emb i) + a v (emb i) ≤ 0 := by
            intro i
            have hu_ne : u ≠ emb i := Ne.symm (skipFin_ne u _)
            have hv_ne : v ≠ emb i := by
              rw [← hv1]; intro heq
              exact skipFin_ne v1 _ (skipFin_injective u heq.symm)
            have hle_u := hle1 u (emb i)
            have hle_v := hle1 v (emb i)
            by_cases h1 : a u (emb i) = 1
            · have hno := findTriple_none hch u v (emb i)
              simp only [pCherry, huv, hu_ne, hv_ne, hauv, h1, ne_eq, not_false_eq_true,
                decide_true, Bool.true_and, decide_eq_false_iff_not] at hno
              omega
            · by_cases h2 : a v (emb i) = 1
              · have hvu : a v u = 1 := by rw [hsym v u]; exact hauv
                have hno := findTriple_none hch v u (emb i)
                simp only [pCherry, Ne.symm huv, hv_ne, hu_ne, hvu, h2, ne_eq, not_false_eq_true,
                  decide_true, Bool.true_and, decide_eq_false_iff_not] at hno
                omega
              · omega
          have hcross_sum :
              sumFinInt (r + 2) (fun i => a u (emb i)) + sumFinInt (r + 2) (fun i => a v (emb i)) ≤ 0 := by
            rw [← sumFinInt_add]
            have h := sumFinInt_le_sumFinInt hpair_le0
            rw [sumFinInt_const, Int.mul_zero] at h
            exact h
          have ha2_eq : orderedWeightSum (r + 2) (fun i j => a1 (skipFin v1 i) (skipFin v1 j)) =
              orderedWeightSum (r + 2) a2 := rfl
          have ha1_eq : orderedWeightSum (r + 3) (fun i j => a (skipFin u i) (skipFin u j)) =
              orderedWeightSum (r + 3) a1 := rfl
          rw [ha1_eq] at hd1
          rw [ha2_eq] at hd2
          rw [hd1, hd2, hs1, hs2] at *
          omega

/-! ### Lemma A3: Global Induction for `4 * e(H) ≤ 3 * choose3 n + 2 * n^2` -/

private def isK4Pred {n : Nat} (H : Hypergraph3 n) (a b c d : Fin n) : Bool :=
  decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ d) &&
  decide (b ≠ c) && decide (b ≠ d) && decide (c ≠ d) &&
  H.edge a b c && H.edge a b d && H.edge a c d && H.edge b c d

/-- Constructive search for a `K_4^3` in `H` (choice-free). -/
private def findK4 {n : Nat} (H : Hypergraph3 n) :
    Option (Fin n × Fin n × Fin n × Fin n) :=
  match findFin n (fun a => (findTriple n (isK4Pred H a)).isSome) with
  | none => none
  | some a =>
    match findTriple n (isK4Pred H a) with
    | none => none
    | some (b, c, d) => some (a, b, c, d)

private theorem findK4_some {n : Nat} {H : Hypergraph3 n} {a b c d : Fin n}
    (h : findK4 H = some (a, b, c, d)) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    H.edge a b c = true ∧ H.edge a b d = true ∧ H.edge a c d = true ∧ H.edge b c d = true := by
  unfold findK4 at h
  cases h1 : findFin n (fun x => (findTriple n (isK4Pred H x)).isSome) with
  | none => rw [h1] at h; simp at h
  | some a' =>
    rw [h1] at h
    dsimp only at h
    cases h2 : findTriple n (isK4Pred H a') with
    | none => rw [h2] at h; simp at h
    | some bcd =>
      rw [h2] at h
      rcases bcd with ⟨b', c', d'⟩
      injection h with heq
      cases heq
      have hp := findTriple_some h2
      simp only [isK4Pred, Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem findK4_none {n : Nat} {H : Hypergraph3 n} (h : findK4 H = none) :
    H.IsK4Free := by
  intro a b c d hab hac had hbc hbd hcd ⟨e1, e2, e3, e4⟩
  unfold findK4 at h
  cases h1 : findFin n (fun x => (findTriple n (isK4Pred H x)).isSome) with
  | none =>
    have hf := findFin_none h1 a
    cases h2 : findTriple n (isK4Pred H a) with
    | some _ => rw [h2] at hf; simp at hf
    | none =>
      have ht := findTriple_none h2 b c d
      simp [isK4Pred, hab, hac, had, hbc, hbd, hcd, e1, e2, e3, e4] at ht
  | some a' =>
    have hs := findFin_some h1
    rw [h1] at h
    dsimp only at h
    cases h2 : findTriple n (isK4Pred H a') with
    | none => rw [h2] at hs; simp at hs
    | some _ => rw [h2] at h; simp at h

/-- Helper: number of vertices in `Fin n` distinct from 3 pairwise distinct vertices `a, b, c` is `n - 3`. -/
private theorem sumFin_ne3 {n : Nat} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (sumFin n fun d => if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then 1 else 0) = n - 3 := by
  have h1 : (sumFin n fun d => if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then 1 else 0) +
      (sumFin n fun d => if d = a then 1 else 0) +
      (sumFin n fun d => if d = b then 1 else 0) +
      (sumFin n fun d => if d = c then 1 else 0) = n := by
    simp only [← sumFin_add]
    have hc : (sumFin n fun d =>
        (if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then 1 else 0) +
        (if d = a then 1 else 0) +
        (if d = b then 1 else 0) +
        (if d = c then 1 else 0)) = sumFin n (fun _ => 1) := by
      apply sumFin_congr; intro d
      by_cases hda : d = a
      · subst hda; simp [hab, hac]
      · by_cases hdb : d = b
        · subst hdb; simp [Ne.symm hab, hbc]
        · by_cases hdc : d = c
          · subst hdc; simp [Ne.symm hac, Ne.symm hbc]
          · simp [Ne.symm hda, Ne.symm hdb, Ne.symm hdc, hda, hdb, hdc]
    rw [hc, sumFin_const, Nat.mul_one]
  rw [sumFin_ite_eq a (fun _ => 1), sumFin_ite_eq b (fun _ => 1), sumFin_ite_eq c (fun _ => 1)] at h1
  omega

/-- Helper: number of ordered distinct 4-tuples `(a, b, c, d)` in `Fin n` is
    `n * (n - 1) * (n - 2) * (n - 3)`. -/
private theorem sumFin_distinct4 (n : Nat) :
    (sumFin n fun a => sumFin n fun b => sumFin n fun c => sumFin n fun d =>
      if decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ d) &&
         decide (b ≠ c) && decide (b ≠ d) && decide (c ≠ d) then 1 else 0) =
    n * (n - 1) * (n - 2) * (n - 3) := by
  have hstep1 :
      (sumFin n fun a => sumFin n fun b => sumFin n fun c => sumFin n fun d =>
        if decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ d) &&
           decide (b ≠ c) && decide (b ≠ d) && decide (c ≠ d) then 1 else 0) =
      (sumFin n fun a => sumFin n fun b => sumFin n fun c =>
        if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then n - 3 else 0) := by
    apply sumFin_congr; intro a
    apply sumFin_congr; intro b
    apply sumFin_congr; intro c
    by_cases hab : a = b
    · subst hab
      have hz : (sumFin n fun d =>
          if decide (a ≠ a) && decide (a ≠ c) && decide (a ≠ d) &&
             decide (a ≠ c) && decide (a ≠ d) && decide (c ≠ d) then 1 else 0) =
          sumFin n (fun _ => 0) := by apply sumFin_congr; intro d; simp
      rw [hz, sumFin_const, Nat.mul_zero]; simp
    · by_cases hac : a = c
      · subst hac
        have hz : (sumFin n fun d =>
            if decide (a ≠ b) && decide (a ≠ a) && decide (a ≠ d) &&
               decide (b ≠ a) && decide (b ≠ d) && decide (a ≠ d) then 1 else 0) =
            sumFin n (fun _ => 0) := by apply sumFin_congr; intro d; simp
        rw [hz, sumFin_const, Nat.mul_zero]; simp
      · by_cases hbc : b = c
        · subst hbc
          have hz : (sumFin n fun d =>
              if decide (a ≠ b) && decide (a ≠ b) && decide (a ≠ d) &&
                 decide (b ≠ b) && decide (b ≠ d) && decide (b ≠ d) then 1 else 0) =
              sumFin n (fun _ => 0) := by apply sumFin_congr; intro d; simp
          rw [hz, sumFin_const, Nat.mul_zero]; simp
        · have hc : (sumFin n fun d =>
              if decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ d) &&
                 decide (b ≠ c) && decide (b ≠ d) && decide (c ≠ d) then 1 else 0) =
              (sumFin n fun d => if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then 1 else 0) := by
            apply sumFin_congr; intro d; simp [hab, hac, hbc]
          rw [hc, sumFin_ne3 a b c hab hac hbc]
          simp [hab, hac, hbc]
  have hstep2 :
      (sumFin n fun a => sumFin n fun b => sumFin n fun c =>
        if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then n - 3 else 0) =
      (sumFin n fun a => sumFin n fun b => sumFin n fun c =>
        if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then 1 else 0) * (n - 3) := by
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro a
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro b
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro c
    split <;> simp
  have hK : (sumFin n fun a => sumFin n fun b => sumFin n fun c =>
      if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then 1 else 0) =
      n * (n - 1) * (n - 2) := by
    have hcount : ∀ a : Fin n,
        (sumFin n fun b => sumFin n fun c =>
          if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then 1 else 0) =
        (n - 1) * (n - 2) := by
      intro a
      cases n with
      | zero => exact Fin.elim0 a
      | succ m =>
        rw [sumFin_split a]
        have h0 : (sumFin (m + 1) fun c => if decide (a ≠ a) && decide (a ≠ c) && decide (a ≠ c) then 1 else 0) = 0 := by
          have hc : (sumFin (m + 1) fun c => if decide (a ≠ a) && decide (a ≠ c) && decide (a ≠ c) then 1 else 0) =
              sumFin (m + 1) (fun _ => 0) := by apply sumFin_congr; intro c; simp
          rw [hc, sumFin_const, Nat.mul_zero]
        rw [h0, Nat.zero_add]
        have hinner : ∀ b : Fin m,
            (sumFin (m + 1) fun c =>
              if decide (a ≠ skipFin a b) && decide (a ≠ c) && decide (skipFin a b ≠ c) then 1 else 0) =
            m - 1 := by
          intro b
          rw [sumFin_split a]
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          cases m with
          | zero => exact Fin.elim0 b
          | succ r =>
            rw [sumFin_split b]
            simp only [not_true_eq_false, decide_false, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hc : (sumFin r fun c =>
                if decide (a ≠ skipFin a b) && decide (a ≠ skipFin a (skipFin b c)) &&
                   decide (skipFin a b ≠ skipFin a (skipFin b c)) then 1 else 0) =
                sumFin r (fun _ => 1) := by
              apply sumFin_congr; intro c
              have h1 : a ≠ skipFin a b := Ne.symm (skipFin_ne a b)
              have h2 : a ≠ skipFin a (skipFin b c) := Ne.symm (skipFin_ne a _)
              have h3 : skipFin a b ≠ skipFin a (skipFin b c) := fun heq =>
                skipFin_ne b c (skipFin_injective a heq.symm)
              simp [h1, h2, h3]
            rw [hc, sumFin_const, Nat.mul_one]
            omega
        rw [sumFin_congr hinner, sumFin_const]
        have hm1 : m + 1 - 1 = m := by omega
        have hm2 : m + 1 - 2 = m - 1 := by omega
        rw [hm1, hm2]
    rw [sumFin_congr hcount, sumFin_const, Nat.mul_assoc]
  rw [hstep1, hstep2, hK]

/-- Elementary 4-set averaging: every `K_4^3`-free 3-graph on `n ≥ 4` vertices satisfies
    `4 * e(H) ≤ 3 * choose3 n`. -/
theorem k4_free_edgeCount_le_three_quarters {n : Nat} (hn : 4 ≤ n)
    (H : Hypergraph3 n) (hK4 : H.IsK4Free) :
    4 * H.edgeCount ≤ 3 * choose3 n := by
  let dist4 (a b c d : Fin n) : Bool :=
    decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ d) &&
    decide (b ≠ c) && decide (b ≠ d) && decide (c ≠ d)
  let sumEdge4 (p : Fin n → Fin n → Fin n → Fin n → Bool) : Nat :=
    sumFin n fun a => sumFin n fun b => sumFin n fun c => sumFin n fun d =>
      if dist4 a b c d && p a b c d then 1 else 0
  have hterm : ∀ a b c d : Fin n,
      (if dist4 a b c d && H.edge a b c then 1 else 0) +
      (if dist4 a b c d && H.edge a b d then 1 else 0) +
      (if dist4 a b c d && H.edge a c d then 1 else 0) +
      (if dist4 a b c d && H.edge b c d then 1 else 0) ≤
      if dist4 a b c d then 3 else 0 := by
    intro a b c d
    by_cases hd : dist4 a b c d = true
    · simp only [hd, Bool.true_and, ↓reduceIte]
      simp only [dist4, Bool.and_eq_true, decide_eq_true_eq] at hd
      rcases hd with ⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩
      cases h1 : H.edge a b c <;> cases h2 : H.edge a b d <;>
        cases h3 : H.edge a c d <;> cases h4 : H.edge b c d <;> try decide
      exfalso
      exact hK4 a b c d hab hac had hbc hbd hcd ⟨h1, h2, h3, h4⟩
    · have hf : dist4 a b c d = false := by cases h : dist4 a b c d <;> simp_all
      simp [hf]
  have hsum_le :
      sumEdge4 (fun a b c _ => H.edge a b c) +
      sumEdge4 (fun a b _ d => H.edge a b d) +
      sumEdge4 (fun a _ c d => H.edge a c d) +
      sumEdge4 (fun _ b c d => H.edge b c d) ≤
      3 * (n * (n - 1) * (n - 2) * (n - 3)) := by
    have hrhs : (sumFin n fun a => sumFin n fun b => sumFin n fun c => sumFin n fun d =>
        if dist4 a b c d then 3 else 0) = 3 * (n * (n - 1) * (n - 2) * (n - 3)) := by
      rw [← sumFin_distinct4 n]
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro a
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro b
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro c
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro d
      dsimp only [dist4]
      split <;> simp
    rw [← hrhs]
    unfold sumEdge4
    simp only [← sumFin_add]
    apply sumFin_le_sumFin; intro a
    apply sumFin_le_sumFin; intro b
    apply sumFin_le_sumFin; intro c
    apply sumFin_le_sumFin; intro d
    exact hterm a b c d
  have h1 : sumEdge4 (fun a b c _ => H.edge a b c) = H.orderedEdgeCount * (n - 3) := by
    unfold sumEdge4 Hypergraph3.orderedEdgeCount
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro a
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro b
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro c
    by_cases he : H.edge a b c = true
    · have hab : a ≠ b := fun h => by subst h; rw [H.irrefl12] at he; contradiction
      have hac : a ≠ c := fun h => by subst h; rw [H.irrefl13] at he; contradiction
      have hbc : b ≠ c := fun h => by subst h; rw [H.irrefl23] at he; contradiction
      have hc : (sumFin n fun d => if dist4 a b c d && H.edge a b c then 1 else 0) =
          (sumFin n fun d => if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then 1 else 0) := by
        apply sumFin_congr; intro d; simp [dist4, hab, hac, hbc, he]
      rw [hc, sumFin_ne3 a b c hab hac hbc, he]
      simp
    · have hf : H.edge a b c = false := by cases h : H.edge a b c <;> simp_all
      have hz : (sumFin n fun d => if dist4 a b c d && H.edge a b c then 1 else 0) =
          sumFin n (fun _ => 0) := by apply sumFin_congr; intro d; simp [hf]
      rw [hz, sumFin_const, Nat.mul_zero, hf]; simp
  have hdist_swap34 : ∀ a b c d : Fin n, dist4 a b d c = dist4 a b c d := by
    intro a b c d
    unfold dist4
    by_cases h1 : a = b; · subst h1; simp
    by_cases h2 : a = c; · subst h2; simp
    by_cases h3 : a = d; · subst h3; simp
    by_cases h4 : b = c; · subst h4; simp
    by_cases h5 : b = d; · subst h5; simp
    by_cases h6 : c = d; · subst h6; simp
    simp [h1, h2, h3, h4, h5, h6, Ne.symm h6]
  have hdist_swap23 : ∀ a b c d : Fin n, dist4 a c b d = dist4 a b c d := by
    intro a b c d
    unfold dist4
    by_cases h1 : a = b; · subst h1; simp
    by_cases h2 : a = c; · subst h2; simp
    by_cases h3 : a = d; · subst h3; simp
    by_cases h4 : b = c; · subst h4; simp
    by_cases h5 : b = d; · subst h5; simp
    by_cases h6 : c = d; · subst h6; simp
    simp [h1, h2, h3, h4, h5, h6, Ne.symm h4]
  have hdist_swap12 : ∀ a b c d : Fin n, dist4 b a c d = dist4 a b c d := by
    intro a b c d
    unfold dist4
    by_cases h1 : a = b; · subst h1; simp
    by_cases h2 : a = c; · subst h2; simp
    by_cases h3 : a = d; · subst h3; simp
    by_cases h4 : b = c; · subst h4; simp
    by_cases h5 : b = d; · subst h5; simp
    by_cases h6 : c = d; · subst h6; simp
    simp [h1, h2, h3, h4, h5, h6, Ne.symm h1]
  have h2 : sumEdge4 (fun a b _ d => H.edge a b d) = sumEdge4 (fun a b c _ => H.edge a b c) := by
    unfold sumEdge4
    apply sumFin_congr; intro a
    apply sumFin_congr; intro b
    rw [sumFin_swap]
    apply sumFin_congr; intro c
    apply sumFin_congr; intro d
    rw [hdist_swap34]
  have h3 : sumEdge4 (fun a _ c d => H.edge a c d) = sumEdge4 (fun a b c _ => H.edge a b c) := by
    unfold sumEdge4
    apply sumFin_congr; intro a
    rw [sumFin_swap]
    rw [sumFin_congr (fun c => sumFin_swap (fun b d =>
      if (dist4 a b c d && H.edge a c d) = true then 1 else 0))]
    apply sumFin_congr; intro b
    apply sumFin_congr; intro c
    apply sumFin_congr; intro d
    rw [hdist_swap23, hdist_swap34]
  have h4 : sumEdge4 (fun _ b c d => H.edge b c d) = sumEdge4 (fun a b c _ => H.edge a b c) := by
    unfold sumEdge4
    rw [sumFin_swap]
    rw [sumFin_congr (fun b => sumFin_swap (fun a c =>
      sumFin n fun d => if (dist4 a b c d && H.edge b c d) = true then 1 else 0))]
    rw [sumFin_congr (fun b => sumFin_congr (fun c => sumFin_swap (fun a d =>
      if (dist4 a b c d && H.edge b c d) = true then 1 else 0)))]
    apply sumFin_congr; intro a
    apply sumFin_congr; intro b
    apply sumFin_congr; intro c
    apply sumFin_congr; intro d
    rw [hdist_swap12, hdist_swap23, hdist_swap34]
  rw [h2, h3, h4, h1] at hsum_le
  have hpos : 0 < n - 3 := by omega
  have hcancel : 4 * H.orderedEdgeCount ≤ 3 * (n * (n - 1) * (n - 2)) := by
    have hmul : (4 * H.orderedEdgeCount) * (n - 3) ≤ (3 * (n * (n - 1) * (n - 2))) * (n - 3) := by
      have hl : (4 * H.orderedEdgeCount) * (n - 3) =
          H.orderedEdgeCount * (n - 3) + H.orderedEdgeCount * (n - 3) +
          H.orderedEdgeCount * (n - 3) + H.orderedEdgeCount * (n - 3) := by
        rw [Nat.mul_assoc]; omega
      have hr : (3 * (n * (n - 1) * (n - 2))) * (n - 3) =
          3 * (n * (n - 1) * (n - 2) * (n - 3)) := Nat.mul_assoc _ _ _
      rw [hl, hr]
      exact hsum_le
    exact Nat.le_of_mul_le_mul_right hmul hpos
  have h6e := H.orderedEdgeCount_eq_six_mul_edgeCount
  have h6c := six_mul_choose3 n
  omega

/-- **Theorem A (Upper Bound — de Caen & Füredi 2000)**:
    For every `n : Nat` and every `F_7`-free 3-uniform hypergraph `H` on `Fin n`,
    `4 * H.edgeCount ≤ 3 * choose3 n + 2 * n * n`. -/
theorem fano_free_upper_bound (n : Nat) (H : Hypergraph3 n) (hF : H.IsFanoFree) :
    4 * H.edgeCount ≤ 3 * choose3 n + 2 * n * n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      have he := H.edgeCount_le_choose3
      simp [choose3] at he ⊢; omega
    | 1 =>
      have he := H.edgeCount_le_choose3
      simp [choose3] at he ⊢; omega
    | 2 =>
      have he := H.edgeCount_le_choose3
      simp [choose3] at he ⊢; omega
    | 3 =>
      have he := H.edgeCount_le_choose3
      simp [choose3] at he ⊢; omega
    | m + 4 =>
      have hn4 : 4 ≤ m + 4 := by omega
      cases hk : findK4 H with
      | none =>
        have hK4 := findK4_none hk
        have hb := k4_free_edgeCount_le_three_quarters hn4 H hK4
        omega
      | some abcd =>
        rcases abcd with ⟨x0, x1, x2, x3⟩
        have hkx := findK4_some hk
        rcases hkx with ⟨h01, h02, h03, h12, h13, h23, he012, he013, he023, he123⟩
        let H1 := H.deleteVertex x0
        have hd0 := H.orderedEdgeCount_deleteVertex x0
        let x1_1 : Fin (m + 3) := unskipFin x0 x1 (Ne.symm h01)
        let x2_1 : Fin (m + 3) := unskipFin x0 x2 (Ne.symm h02)
        let x3_1 : Fin (m + 3) := unskipFin x0 x3 (Ne.symm h03)
        have hx1_1 : skipFin x0 x1_1 = x1 := skipFin_unskipFin x0 x1 (Ne.symm h01)
        have hx2_1 : skipFin x0 x2_1 = x2 := skipFin_unskipFin x0 x2 (Ne.symm h02)
        have hx3_1 : skipFin x0 x3_1 = x3 := skipFin_unskipFin x0 x3 (Ne.symm h03)
        have h12_1 : x1_1 ≠ x2_1 := fun h => h12 (by rw [← hx1_1, ← hx2_1, h])
        have h13_1 : x1_1 ≠ x3_1 := fun h => h13 (by rw [← hx1_1, ← hx3_1, h])
        have h23_1 : x2_1 ≠ x3_1 := fun h => h23 (by rw [← hx2_1, ← hx3_1, h])
        let H2 := H1.deleteVertex x1_1
        have hd1 := H1.orderedEdgeCount_deleteVertex x1_1
        let x2_2 : Fin (m + 2) := unskipFin x1_1 x2_1 (Ne.symm h12_1)
        let x3_2 : Fin (m + 2) := unskipFin x1_1 x3_1 (Ne.symm h13_1)
        have hx2_2 : skipFin x1_1 x2_2 = x2_1 := skipFin_unskipFin x1_1 x2_1 (Ne.symm h12_1)
        have hx3_2 : skipFin x1_1 x3_2 = x3_1 := skipFin_unskipFin x1_1 x3_1 (Ne.symm h13_1)
        have h23_2 : x2_2 ≠ x3_2 := fun h => h23_1 (by rw [← hx2_2, ← hx3_2, h])
        let H3 := H2.deleteVertex x2_2
        have hd2 := H2.orderedEdgeCount_deleteVertex x2_2
        let x3_3 : Fin (m + 1) := unskipFin x2_2 x3_2 (Ne.symm h23_2)
        have hx3_3 : skipFin x2_2 x3_3 = x3_2 := skipFin_unskipFin x2_2 x3_2 (Ne.symm h23_2)
        let H4 := H3.deleteVertex x3_3
        have hd3 := H3.orderedEdgeCount_deleteVertex x3_3
        let emb : Fin m → Fin (m + 4) := fun i =>
          skipFin x0 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i)))
        have hemb_inj : Function.Injective emb := by
          intro i j hij
          exact skipFin_injective x3_3 (skipFin_injective x2_2
            (skipFin_injective x1_1 (skipFin_injective x0 hij)))
        have hF4 : H4.IsFanoFree :=
          (((hF.deleteVertex x0).deleteVertex x1_1).deleteVertex x2_2).deleteVertex x3_3
        have hIH : 4 * H4.edgeCount ≤ 3 * choose3 m + 2 * m * m :=
          ih m (by omega) H4 hF4
        -- Bound each of the 4 ordered link counts from hd0, hd1, hd2, hd3!
        -- Link of x3_3 in H3 (already on Y):
        have hL3 :
            (sumFin m fun i => sumFin m fun j =>
              if H3.edge x3_3 (skipFin x3_3 i) (skipFin x3_3 j) then 1 else 0) =
            (sumFin m fun i => sumFin m fun j => b2n (H.edge x3 (emb i) (emb j))) := by
          apply sumFin_congr; intro i; apply sumFin_congr; intro j
          simp only [H3, H2, H1, Hypergraph3.deleteVertex, Hypergraph3.pull,
            hx3_3, hx3_2, hx3_1, emb, b2n]
        -- Link of x2_2 in H2 (splits off x3_3, contributing ≤ 2*m):
        have hL2 :
            (sumFin (m + 1) fun i => sumFin (m + 1) fun j =>
              if H2.edge x2_2 (skipFin x2_2 i) (skipFin x2_2 j) then 1 else 0) ≤
            (sumFin m fun i => sumFin m fun j => b2n (H.edge x2 (emb i) (emb j))) + 2 * m := by
          rw [sumFin_split x3_3]
          have hrow : (sumFin (m + 1) fun j =>
              if H2.edge x2_2 (skipFin x2_2 x3_3) (skipFin x2_2 j) then 1 else 0) ≤ m := by
            rw [sumFin_split x3_3]
            simp only [H2.irrefl23, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hl : (sumFin m fun j =>
                if H2.edge x2_2 (skipFin x2_2 x3_3) (skipFin x2_2 (skipFin x3_3 j)) then 1 else 0) ≤
                sumFin m (fun _ => 1) := by apply sumFin_le_sumFin; intro j; split <;> omega
            rw [sumFin_const, Nat.mul_one] at hl; exact hl
          have hrest : (sumFin m fun i => sumFin (m + 1) fun j =>
              if H2.edge x2_2 (skipFin x2_2 (skipFin x3_3 i)) (skipFin x2_2 j) then 1 else 0) ≤
              m + (sumFin m fun i => sumFin m fun j => b2n (H.edge x2 (emb i) (emb j))) := by
            have hinner : ∀ i : Fin m,
                (sumFin (m + 1) fun j =>
                  if H2.edge x2_2 (skipFin x2_2 (skipFin x3_3 i)) (skipFin x2_2 j) then 1 else 0) ≤
                1 + (sumFin m fun j => b2n (H.edge x2 (emb i) (emb j))) := by
              intro i
              rw [sumFin_split x3_3]
              have h1 : (if H2.edge x2_2 (skipFin x2_2 (skipFin x3_3 i)) (skipFin x2_2 x3_3) then 1 else 0) ≤ 1 := by
                split <;> omega
              have h2 : (sumFin m fun j =>
                  if H2.edge x2_2 (skipFin x2_2 (skipFin x3_3 i)) (skipFin x2_2 (skipFin x3_3 j)) then 1 else 0) =
                  (sumFin m fun j => b2n (H.edge x2 (emb i) (emb j))) := by
                apply sumFin_congr; intro j
                simp only [H2, H1, Hypergraph3.deleteVertex, Hypergraph3.pull, hx2_2, hx2_1, emb, b2n]
              omega
            have hs := sumFin_le_sumFin hinner
            rw [sumFin_add, sumFin_const, Nat.mul_one] at hs
            exact hs
          omega
        -- Link of x1_1 in H1 (splits off x2_2 and x3_3, contributing ≤ 2 + 4*m):
        have hL1 :
            (sumFin (m + 2) fun i => sumFin (m + 2) fun j =>
              if H1.edge x1_1 (skipFin x1_1 i) (skipFin x1_1 j) then 1 else 0) ≤
            (sumFin m fun i => sumFin m fun j => b2n (H.edge x1 (emb i) (emb j))) + 4 * m + 2 := by
          rw [sumFin_split x2_2]
          have hrow1 : (sumFin (m + 2) fun j =>
              if H1.edge x1_1 (skipFin x1_1 x2_2) (skipFin x1_1 j) then 1 else 0) ≤ m + 1 := by
            rw [sumFin_split x2_2]
            simp only [H1.irrefl23, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hl : (sumFin (m + 1) fun j =>
                if H1.edge x1_1 (skipFin x1_1 x2_2) (skipFin x1_1 (skipFin x2_2 j)) then 1 else 0) ≤
                sumFin (m + 1) (fun _ => 1) := by apply sumFin_le_sumFin; intro j; split <;> omega
            rw [sumFin_const, Nat.mul_one] at hl; exact hl
          rw [sumFin_split x3_3]
          have hrow2 : (sumFin (m + 2) fun j =>
              if H1.edge x1_1 (skipFin x1_1 (skipFin x2_2 x3_3)) (skipFin x1_1 j) then 1 else 0) ≤ m + 1 := by
            rw [sumFin_split x2_2]
            have ha : (if H1.edge x1_1 (skipFin x1_1 (skipFin x2_2 x3_3)) (skipFin x1_1 x2_2) then 1 else 0) ≤ 1 := by
              split <;> omega
            rw [sumFin_split x3_3]
            simp only [H1.irrefl23, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hb : (sumFin m fun j =>
                if H1.edge x1_1 (skipFin x1_1 (skipFin x2_2 x3_3)) (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 j))) then 1 else 0) ≤
                sumFin m (fun _ => 1) := by apply sumFin_le_sumFin; intro j; split <;> omega
            rw [sumFin_const, Nat.mul_one] at hb; omega
          have hrest : (sumFin m fun i => sumFin (m + 2) fun j =>
              if H1.edge x1_1 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i))) (skipFin x1_1 j) then 1 else 0) ≤
              2 * m + (sumFin m fun i => sumFin m fun j => b2n (H.edge x1 (emb i) (emb j))) := by
            have hinner : ∀ i : Fin m,
                (sumFin (m + 2) fun j =>
                  if H1.edge x1_1 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i))) (skipFin x1_1 j) then 1 else 0) ≤
                2 + (sumFin m fun j => b2n (H.edge x1 (emb i) (emb j))) := by
              intro i
              rw [sumFin_split x2_2, sumFin_split x3_3]
              have h1 : (if H1.edge x1_1 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i))) (skipFin x1_1 x2_2) then 1 else 0) ≤ 1 := by
                split <;> omega
              have h2 : (if H1.edge x1_1 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i))) (skipFin x1_1 (skipFin x2_2 x3_3)) then 1 else 0) ≤ 1 := by
                split <;> omega
              have h3 : (sumFin m fun j =>
                  if H1.edge x1_1 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i))) (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 j))) then 1 else 0) =
                  (sumFin m fun j => b2n (H.edge x1 (emb i) (emb j))) := by
                apply sumFin_congr; intro j
                simp only [H1, Hypergraph3.deleteVertex, Hypergraph3.pull, hx1_1, emb, b2n]
              omega
            have hs := sumFin_le_sumFin hinner
            rw [sumFin_add, sumFin_const] at hs
            omega
          omega
        -- Link of x0 in H (splits off x1_1, x2_2, x3_3, contributing ≤ 6 + 6*m):
        have hL0 :
            (sumFin (m + 3) fun i => sumFin (m + 3) fun j =>
              if H.edge x0 (skipFin x0 i) (skipFin x0 j) then 1 else 0) ≤
            (sumFin m fun i => sumFin m fun j => b2n (H.edge x0 (emb i) (emb j))) + 6 * m + 6 := by
          rw [sumFin_split x1_1]
          have hrow1 : (sumFin (m + 3) fun j =>
              if H.edge x0 (skipFin x0 x1_1) (skipFin x0 j) then 1 else 0) ≤ m + 2 := by
            rw [sumFin_split x1_1]
            simp only [H.irrefl23, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hl : (sumFin (m + 2) fun j =>
                if H.edge x0 (skipFin x0 x1_1) (skipFin x0 (skipFin x1_1 j)) then 1 else 0) ≤
                sumFin (m + 2) (fun _ => 1) := by apply sumFin_le_sumFin; intro j; split <;> omega
            rw [sumFin_const, Nat.mul_one] at hl; exact hl
          rw [sumFin_split x2_2]
          have hrow2 : (sumFin (m + 3) fun j =>
              if H.edge x0 (skipFin x0 (skipFin x1_1 x2_2)) (skipFin x0 j) then 1 else 0) ≤ m + 2 := by
            rw [sumFin_split x1_1]
            have ha : (if H.edge x0 (skipFin x0 (skipFin x1_1 x2_2)) (skipFin x0 x1_1) then 1 else 0) ≤ 1 := by
              split <;> omega
            rw [sumFin_split x2_2]
            simp only [H.irrefl23, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hb : (sumFin (m + 1) fun j =>
                if H.edge x0 (skipFin x0 (skipFin x1_1 x2_2)) (skipFin x0 (skipFin x1_1 (skipFin x2_2 j))) then 1 else 0) ≤
                sumFin (m + 1) (fun _ => 1) := by apply sumFin_le_sumFin; intro j; split <;> omega
            rw [sumFin_const, Nat.mul_one] at hb; omega
          rw [sumFin_split x3_3]
          have hrow3 : (sumFin (m + 3) fun j =>
              if H.edge x0 (skipFin x0 (skipFin x1_1 (skipFin x2_2 x3_3))) (skipFin x0 j) then 1 else 0) ≤ m + 2 := by
            rw [sumFin_split x1_1]
            have ha : (if H.edge x0 (skipFin x0 (skipFin x1_1 (skipFin x2_2 x3_3))) (skipFin x0 x1_1) then 1 else 0) ≤ 1 := by
              split <;> omega
            rw [sumFin_split x2_2]
            have hb : (if H.edge x0 (skipFin x0 (skipFin x1_1 (skipFin x2_2 x3_3))) (skipFin x0 (skipFin x1_1 x2_2)) then 1 else 0) ≤ 1 := by
              split <;> omega
            rw [sumFin_split x3_3]
            simp only [H.irrefl23, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hc : (sumFin m fun j =>
                if H.edge x0 (skipFin x0 (skipFin x1_1 (skipFin x2_2 x3_3))) (skipFin x0 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 j)))) then 1 else 0) ≤
                sumFin m (fun _ => 1) := by apply sumFin_le_sumFin; intro j; split <;> omega
            rw [sumFin_const, Nat.mul_one] at hc; omega
          have hrest : (sumFin m fun i => sumFin (m + 3) fun j =>
              if H.edge x0 (skipFin x0 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i)))) (skipFin x0 j) then 1 else 0) ≤
              3 * m + (sumFin m fun i => sumFin m fun j => b2n (H.edge x0 (emb i) (emb j))) := by
            have hinner : ∀ i : Fin m,
                (sumFin (m + 3) fun j =>
                  if H.edge x0 (skipFin x0 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i)))) (skipFin x0 j) then 1 else 0) ≤
                3 + (sumFin m fun j => b2n (H.edge x0 (emb i) (emb j))) := by
              intro i
              rw [sumFin_split x1_1, sumFin_split x2_2, sumFin_split x3_3]
              have h1 : (if H.edge x0 (skipFin x0 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i)))) (skipFin x0 x1_1) then 1 else 0) ≤ 1 := by
                split <;> omega
              have h2 : (if H.edge x0 (skipFin x0 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i)))) (skipFin x0 (skipFin x1_1 x2_2)) then 1 else 0) ≤ 1 := by
                split <;> omega
              have h3 : (if H.edge x0 (skipFin x0 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i)))) (skipFin x0 (skipFin x1_1 (skipFin x2_2 x3_3))) then 1 else 0) ≤ 1 := by
                split <;> omega
              have h4 : (sumFin m fun j =>
                  if H.edge x0 (skipFin x0 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 i)))) (skipFin x0 (skipFin x1_1 (skipFin x2_2 (skipFin x3_3 j)))) then 1 else 0) =
                  (sumFin m fun j => b2n (H.edge x0 (emb i) (emb j))) := by
                apply sumFin_congr; intro j; simp only [emb, b2n]
              omega
            have hs := sumFin_le_sumFin hinner
            rw [sumFin_add, sumFin_const] at hs
            omega
          omega
        -- Now bound the combined 4-link weight sum over Y via Lemmas A1 + A2!
        let xFun : Fin 4 → Fin (m + 4) := fun
          | ⟨0, _⟩ => x0
          | ⟨1, _⟩ => x1
          | ⟨2, _⟩ => x2
          | ⟨3, _⟩ => x3
        have hx_inj : Function.Injective xFun := by
          intro i j hij
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => rfl
          | ⟨1, _⟩, ⟨1, _⟩ => rfl
          | ⟨2, _⟩, ⟨2, _⟩ => rfl
          | ⟨3, _⟩, ⟨3, _⟩ => rfl
          | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hij h01
          | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hij h02
          | ⟨0, _⟩, ⟨3, _⟩ => exact absurd hij h03
          | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij.symm h01
          | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hij h12
          | ⟨1, _⟩, ⟨3, _⟩ => exact absurd hij h13
          | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hij.symm h02
          | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hij.symm h12
          | ⟨2, _⟩, ⟨3, _⟩ => exact absurd hij h23
          | ⟨3, _⟩, ⟨0, _⟩ => exact absurd hij.symm h03
          | ⟨3, _⟩, ⟨1, _⟩ => exact absurd hij.symm h13
          | ⟨3, _⟩, ⟨2, _⟩ => exact absurd hij.symm h23
        have hx_k4 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
            H.edge (xFun i) (xFun j) (xFun k) = true := by
          intro i j k hij hik hjk
          match i, j, k with
          | ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩ =>
            have hab : a ≠ b := fun h => hij (Fin.ext h)
            have hac : a ≠ c := fun h => hik (Fin.ext h)
            have hbc : b ≠ c := fun h => hjk (Fin.ext h)
            have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
            have hb4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
            have hc4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
            rcases ha4 with rfl | rfl | rfl | rfl <;>
              rcases hb4 with rfl | rfl | rfl | rfl <;>
              rcases hc4 with rfl | rfl | rfl | rfl <;>
              first
              | omega
              | exact he012
              | (rw [H.sym23]; exact he012)
              | (rw [H.sym12]; exact he012)
              | (rw [H.sym_cyc, H.sym_cyc]; exact he012)
              | (rw [H.sym_cyc]; exact he012)
              | (rw [H.sym13]; exact he012)
              | exact he013
              | (rw [H.sym23]; exact he013)
              | (rw [H.sym12]; exact he013)
              | (rw [H.sym_cyc, H.sym_cyc]; exact he013)
              | (rw [H.sym_cyc]; exact he013)
              | (rw [H.sym13]; exact he013)
              | exact he023
              | (rw [H.sym23]; exact he023)
              | (rw [H.sym12]; exact he023)
              | (rw [H.sym_cyc, H.sym_cyc]; exact he023)
              | (rw [H.sym_cyc]; exact he023)
              | (rw [H.sym13]; exact he023)
              | exact he123
              | (rw [H.sym23]; exact he123)
              | (rw [H.sym12]; exact he123)
              | (rw [H.sym_cyc, H.sym_cyc]; exact he123)
              | (rw [H.sym_cyc]; exact he123)
              | (rw [H.sym13]; exact he123)
        have hdisj_emb : ∀ (r : Fin 4) (u : Fin m), xFun r ≠ emb u := by
          intro r u
          match r with
          | ⟨0, _⟩ => exact Ne.symm (skipFin_ne x0 _)
          | ⟨1, _⟩ =>
            change x1 ≠ emb u
            rw [← hx1_1]; intro heq
            exact skipFin_ne x1_1 _ (skipFin_injective x0 heq.symm)
          | ⟨2, _⟩ =>
            change x2 ≠ emb u
            rw [← hx2_1, ← hx2_2]; intro heq
            exact skipFin_ne x2_2 _ (skipFin_injective x1_1 (skipFin_injective x0 heq.symm))
          | ⟨3, _⟩ =>
            change x3 ≠ emb u
            rw [← hx3_1, ← hx3_2, ← hx3_3]; intro heq
            exact skipFin_ne x3_3 _ (skipFin_injective x2_2
              (skipFin_injective x1_1 (skipFin_injective x0 heq.symm)))
        let aW : Fin m → Fin m → Int := fun u v =>
          if u = v then 0 else (fourLinkWeight H xFun (emb u) (emb v) : Int) - 3
        have ha_bound : orderedWeightSum m aW ≤ 2 * (m : Int) := by
          apply weighted_graph_bound m aW
          · intro u v
            dsimp only [aW]
            by_cases huv : u = v
            · subst huv; simp
            · have hvu : v ≠ u := Ne.symm huv
              simp only [huv, hvu, ↓reduceIte]
              unfold fourLinkWeight
              rw [H.sym23 (xFun 0), H.sym23 (xFun 1), H.sym23 (xFun 2), H.sym23 (xFun 3)]
          · intro u; simp [aW]
          · intro u v
            dsimp only [aW]
            by_cases huv : u = v
            · simp [huv]
            · simp only [huv, ↓reduceIte]
              unfold fourLinkWeight b2n
              cases H.edge (xFun 0) (emb u) (emb v) <;>
                cases H.edge (xFun 1) (emb u) (emb v) <;>
                cases H.edge (xFun 2) (emb u) (emb v) <;>
                cases H.edge (xFun 3) (emb u) (emb v) <;> decide
          · intro p q r s hpq hpr hps hqr hqs hrs
            have h20 := four_link_quad_weight_le_20 H hF xFun hx_inj hx_k4
              (emb p) (emb q) (emb r) (emb s)
              (hemb_inj.ne hpq) (hemb_inj.ne hpr) (hemb_inj.ne hps)
              (hemb_inj.ne hqr) (hemb_inj.ne hqs) (hemb_inj.ne hrs)
              (fun i => ⟨hdisj_emb i p, hdisj_emb i q, hdisj_emb i r, hdisj_emb i s⟩)
            simp only [aW, hpq, hpr, hps, hqr, hqs, hrs, ↓reduceIte]
            omega
        -- Convert orderedWeightSum m aW ≤ 2*m back to Nat sum of fourLinkWeight.
        have hW_sum :
            (sumFin m fun u => sumFin m fun v => fourLinkWeight H xFun (emb u) (emb v)) ≤
            3 * m * (m - 1) + 2 * m := by
          have hdiag_w : ∀ u : Fin m, fourLinkWeight H xFun (emb u) (emb u) = 0 := by
            intro u; simp [fourLinkWeight, H.irrefl23, b2n]
          have hrel : (sumFin m fun u => sumFin m fun v =>
              fourLinkWeight H xFun (emb u) (emb v) : Int) =
              orderedWeightSum m aW + 3 * ((m : Int) * ((m : Int) - 1)) := by
            have hshift :
                orderedWeightSum m aW =
                (sumFin m fun u => sumFin m fun v => fourLinkWeight H xFun (emb u) (emb v) : Int) -
                sumFinInt m (fun u => sumFinInt m (fun v => if u = v then (0 : Int) else 3)) := by
              unfold orderedWeightSum
              rw [← sumFinInt_ofNat]
              have hc1 : sumFinInt m (fun u => ((sumFin m fun v => fourLinkWeight H xFun (emb u) (emb v)) : Int)) =
                  sumFinInt m (fun u => sumFinInt m (fun v => (fourLinkWeight H xFun (emb u) (emb v) : Int))) := by
                apply sumFinInt_congr; intro u; rw [sumFinInt_ofNat]
              rw [hc1, ← sumFinInt_sub]
              apply sumFinInt_congr; intro u
              rw [← sumFinInt_sub]
              apply sumFinInt_congr; intro v
              dsimp only [aW]
              by_cases huv : u = v
              · subst huv; simp [hdiag_w u]
              · simp [huv]
            have h3count : sumFinInt m (fun u => sumFinInt m (fun v => if u = v then (0 : Int) else 3)) =
                3 * ((m : Int) * ((m : Int) - 1)) := by
              have hrow : ∀ u : Fin m,
                  sumFinInt m (fun v => if u = v then (0 : Int) else 3) = 3 * ((m : Int) - 1) := by
                intro u
                cases m with
                | zero => exact Fin.elim0 u
                | succ k =>
                  rw [sumFinInt_split u]
                  simp only [↓reduceIte, Int.zero_add]
                  have hc : sumFinInt k (fun i => if u = skipFin u i then (0 : Int) else 3) =
                      sumFinInt k (fun _ => (3 : Int)) := by
                    apply sumFinInt_congr; intro i
                    have hne : u ≠ skipFin u i := Ne.symm (skipFin_ne u i)
                    simp [hne]
                  rw [hc, sumFinInt_const]
                  omega
              rw [sumFinInt_congr hrow, sumFinInt_const, Int.mul_left_comm]
            rw [h3count] at hshift
            omega
          have hmul_int : ((m : Int) * ((m : Int) - 1)) = ((m * (m - 1) : Nat) : Int) := by
            cases m with
            | zero => decide
            | succ k =>
              have hsub : k + 1 - 1 = k := by omega
              rw [hsub]
              have h1 : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
              rw [h1]
              exact (Int.natCast_mul (k + 1) k).symm
          have h3assoc : 3 * m * (m - 1) = 3 * (m * (m - 1)) := Nat.mul_assoc 3 m (m - 1)
          rw [h3assoc]
          omega
        have hW_eq :
            (sumFin m fun i => sumFin m fun j => b2n (H.edge x0 (emb i) (emb j))) +
            (sumFin m fun i => sumFin m fun j => b2n (H.edge x1 (emb i) (emb j))) +
            (sumFin m fun i => sumFin m fun j => b2n (H.edge x2 (emb i) (emb j))) +
            (sumFin m fun i => sumFin m fun j => b2n (H.edge x3 (emb i) (emb j))) =
            (sumFin m fun u => sumFin m fun v => fourLinkWeight H xFun (emb u) (emb v)) := by
          simp only [← sumFin_add]
          apply sumFin_congr; intro u
          apply sumFin_congr; intro v
          rfl
        -- Combine everything into exact edgeCount inequality.
        have h6H := H.orderedEdgeCount_eq_six_mul_edgeCount
        have h6H4 := H4.orderedEdgeCount_eq_six_mul_edgeCount
        have hc2 := two_mul_choose2 m
        have hc3_4 := choose3_add4 m
        have hsq : 2 * (m + 4) * (m + 4) = 2 * m * m + 16 * m + 32 := by
          rw [Nat.mul_add 2 m 4, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        have h3m : 3 * m * (m - 1) = 6 * choose2 m := by
          have : 3 * m * (m - 1) = 3 * (m * (m - 1)) := Nat.mul_assoc 3 m (m - 1)
          omega
        have hd0' : H.orderedEdgeCount = H1.orderedEdgeCount +
            3 * (sumFin (m + 3) fun i => sumFin (m + 3) fun j =>
              if H.edge x0 (skipFin x0 i) (skipFin x0 j) then 1 else 0) := hd0
        have hd1' : H1.orderedEdgeCount = H2.orderedEdgeCount +
            3 * (sumFin (m + 2) fun i => sumFin (m + 2) fun j =>
              if H1.edge x1_1 (skipFin x1_1 i) (skipFin x1_1 j) then 1 else 0) := hd1
        have hd2' : H2.orderedEdgeCount = H3.orderedEdgeCount +
            3 * (sumFin (m + 1) fun i => sumFin (m + 1) fun j =>
              if H2.edge x2_2 (skipFin x2_2 i) (skipFin x2_2 j) then 1 else 0) := hd2
        have hd3' : H3.orderedEdgeCount = H4.orderedEdgeCount +
            3 * (sumFin m fun i => sumFin m fun j =>
              if H3.edge x3_3 (skipFin x3_3 i) (skipFin x3_3 j) then 1 else 0) := hd3
        omega

/-- **Theorem A Capstone (Vera T. Sós Conjecture / de Caen & Füredi 2000)**:
    The Turán density of the Fano plane `F_7 = S(2, 3, 7)` is exactly `3/4`,
    expressed in exact cleared-denominator integer inequalities for all `n : Nat`:
    1. Upper bound: every `F_7`-free 3-graph `H` on `n` vertices satisfies
       `4 * e(H) ≤ 3 * choose3 n + 2 * n^2`.
    2. Lower bound: the explicit balanced complete bipartite 3-graph `B_n` is `F_7`-free
       and satisfies `3 * choose3 n ≤ 4 * e(B_n)`. -/
theorem fano_plane_turan_density_three_quarters :
    (∀ (n : Nat) (H : Hypergraph3 n), H.IsFanoFree →
      4 * H.edgeCount ≤ 3 * choose3 n + 2 * n * n) ∧
    (∀ (n : Nat),
      (completeBipartite3Graph n).IsFanoFree ∧
      3 * choose3 n ≤ 4 * (completeBipartite3Graph n).edgeCount) :=
  ⟨fano_free_upper_bound, fun n =>
    ⟨completeBipartite3Graph_isFanoFree n, completeBipartite3Graph_edgeCount_lower_bound n⟩⟩

end DiscreteMath.HypergraphTuran

