-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.Hypergraph3

namespace DiscreteMath.HypergraphTuran

/-!
# Fano Plane Turán Lower Bound: `3 * choose3 n ≤ 4 * e(B_n)`

Constructs the balanced complete bipartite 3-uniform hypergraph `B_n` on `Fin n`
(all triples not monochromatic under the balanced 2-coloring `i < n / 2`), proves
that `B_n` is `F_7`-free via the non-2-colorability of the Fano plane `S(2, 3, 7)`,
and establishes the exact edge count `e(B_n) + choose3 (n / 2) + choose3 (n - n / 2) = choose3 n`,
yielding `3 * choose3 n ≤ 4 * e(B_n)` for every `n : Nat`.
-/

/-- Balanced 2-coloring of `Fin n`: vertices `< n / 2` receive `true`, the rest `false`. -/
def balancedColor (n : Nat) (i : Fin n) : Bool :=
  decide (i.val < n / 2)

/-- Balanced complete bipartite 3-uniform hypergraph `B_n`: a triple of 3 distinct
    vertices is an edge iff it is not monochromatic under `balancedColor n`. -/
def completeBipartite3Graph (n : Nat) : Hypergraph3 n where
  edge a b c :=
    decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) &&
      !(balancedColor n a == balancedColor n b && balancedColor n b == balancedColor n c)
  sym12 a b c := by
    by_cases h1 : a = b
    · subst h1; simp
    · by_cases h2 : a = c
      · subst h2; simp
      · by_cases h3 : b = c
        · subst h3; simp
        · have h1' : b ≠ a := Ne.symm h1
          cases ha : balancedColor n a <;> cases hb : balancedColor n b <;> cases hc : balancedColor n c <;>
            simp [h1, h1', h2, h3]
  sym23 a b c := by
    by_cases h1 : a = b
    · subst h1; simp
    · by_cases h2 : a = c
      · subst h2; simp
      · by_cases h3 : b = c
        · subst h3; simp
        · have h3' : c ≠ b := Ne.symm h3
          cases ha : balancedColor n a <;> cases hb : balancedColor n b <;> cases hc : balancedColor n c <;>
            simp [h1, h2, h3, h3']
  irrefl12 a b := by simp

/-- Every 2-coloring of the 7 vertices of the Fano plane `S(2, 3, 7)` contains a
    monochromatic line (checked exhaustively over all `2^7 = 128` colorings). -/
theorem fano_plane_not_two_colorable :
    ∀ c0 c1 c2 c3 c4 c5 c6 : Bool,
      ((c0 == c1 && c1 == c2) ||
       (c0 == c3 && c3 == c4) ||
       (c0 == c5 && c5 == c6) ||
       (c1 == c3 && c3 == c5) ||
       (c1 == c4 && c4 == c6) ||
       (c2 == c3 && c3 == c6) ||
       (c2 == c4 && c4 == c5)) = true := by
  decide

/-- The balanced complete bipartite 3-graph `B_n` is `F_7`-free for every `n`. -/
theorem completeBipartite3Graph_isFanoFree (n : Nat) :
    (completeBipartite3Graph n).IsFanoFree := by
  intro v0 v1 v2 v3 v4 v5 v6
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨h012, h034, h056, h135, h146, h236, h245⟩
  have hmono := fano_plane_not_two_colorable
    (balancedColor n v0) (balancedColor n v1) (balancedColor n v2)
    (balancedColor n v3) (balancedColor n v4) (balancedColor n v5) (balancedColor n v6)
  have hb : ∀ {x y z : Fin n}, (completeBipartite3Graph n).edge x y z = true →
      (balancedColor n x == balancedColor n y && balancedColor n y == balancedColor n z) = false := by
    intro x y z he
    simp only [completeBipartite3Graph, Bool.and_eq_true, Bool.not_eq_true'] at he
    exact he.2
  rw [hb h012, hb h034, hb h056, hb h135, hb h146, hb h236, hb h245] at hmono
  contradiction

/-- Helper: number of ordered distinct triples inside a subset `p : Fin n → Bool` of size `k`
    equals `k * (k - 1) * (k - 2)`. -/
private theorem sumFin_count_sub (n : Nat) (p : Fin n → Bool) :
    (sumFin n fun i => sumFin n fun j => sumFin n fun k =>
      if p i && p j && p k && decide (i ≠ j) && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) =
    let s := sumFin n (fun i => if p i then 1 else 0)
    s * (s - 1) * (s - 2) := by
  let s := sumFin n (fun i => if p i then 1 else 0)
  have h1 : ∀ i : Fin n,
      (sumFin n fun j => if p j && decide (i ≠ j) then 1 else 0) =
      if p i then s - 1 else s := by
    intro i
    have hsplit : s = (sumFin n fun j => if p j && decide (i ≠ j) then 1 else 0) +
        (if p i then 1 else 0) := by
      have hite := sumFin_ite_eq i (fun j => if p j then 1 else 0)
      have hadd : sumFin n (fun j => if p j then 1 else 0) =
          (sumFin n fun j => if p j && decide (i ≠ j) then 1 else 0) +
          (sumFin n fun j => if j = i then (if p j then 1 else 0) else 0) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro j
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji
          simp [hji, hij]
      dsimp only [s]
      rw [hadd, hite]
    cases hpi : p i <;> simp_all <;> omega
  have h2 : ∀ i j : Fin n, i ≠ j →
      (sumFin n fun k => if p k && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) =
      if p i && p j then s - 2 else (if p i || p j then s - 1 else s) := by
    intro i j hij
    have hsplit : (sumFin n fun k => if p k && decide (i ≠ k) then 1 else 0) =
        (sumFin n fun k => if p k && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) +
        (if p j then 1 else 0) := by
      have hite := sumFin_ite_eq j (fun k => if p k && decide (i ≠ k) then 1 else 0)
      have hadd : (sumFin n fun k => if p k && decide (i ≠ k) then 1 else 0) =
          (sumFin n fun k => if p k && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) +
          (sumFin n fun k => if k = j then (if p k && decide (i ≠ k) then 1 else 0) else 0) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro k
        by_cases hkj : k = j
        · subst hkj; simp
        · have hjk : j ≠ k := Ne.symm hkj
          simp [hkj, hjk]
      rw [hadd, hite]
      simp [hij]
    have hi := h1 i
    cases hpi : p i <;> cases hpj : p j <;> simp_all <;> omega
  have hstep1 :
      (sumFin n fun i => sumFin n fun j => sumFin n fun k =>
        if p i && p j && p k && decide (i ≠ j) && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) =
      sumFin n fun i => sumFin n fun j =>
        if p i && p j && decide (i ≠ j) then s - 2 else 0 := by
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    by_cases hij : i = j
    · subst hij
      have hz : (sumFin n fun k =>
          if p i && p i && p k && decide (i ≠ i) && decide (i ≠ k) && decide (i ≠ k) then 1 else 0) =
          sumFin n (fun _ => 0) := by
        apply sumFin_congr; intro k; simp
      rw [hz, sumFin_const, Nat.mul_zero]
      simp
    · cases hpi : p i <;> cases hpj : p j
      · have hz : (sumFin n fun k =>
            if false && false && p k && decide (i ≠ j) && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) =
            sumFin n (fun _ => 0) := by apply sumFin_congr; intro k; simp
        rw [hz, sumFin_const, Nat.mul_zero]; simp
      · have hz : (sumFin n fun k =>
            if false && true && p k && decide (i ≠ j) && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) =
            sumFin n (fun _ => 0) := by apply sumFin_congr; intro k; simp
        rw [hz, sumFin_const, Nat.mul_zero]; simp
      · have hz : (sumFin n fun k =>
            if true && false && p k && decide (i ≠ j) && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) =
            sumFin n (fun _ => 0) := by apply sumFin_congr; intro k; simp
        rw [hz, sumFin_const, Nat.mul_zero]; simp
      · have hc : (sumFin n fun k =>
            if true && true && p k && decide (i ≠ j) && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) =
            (sumFin n fun k => if p k && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) := by
          apply sumFin_congr; intro k; simp [hij]
        rw [hc, h2 i j hij]
        simp [hpi, hpj, hij]
  have hstep2 :
      (sumFin n fun i => sumFin n fun j => if p i && p j && decide (i ≠ j) then s - 2 else 0) =
      (sumFin n fun i => if p i then (s - 1) * (s - 2) else 0) := by
    apply sumFin_congr; intro i
    cases hpi : p i
    · have hz : (sumFin n fun j => if false && p j && decide (i ≠ j) then s - 2 else 0) =
          sumFin n (fun _ => 0) := by apply sumFin_congr; intro j; simp
      rw [hz, sumFin_const, Nat.mul_zero]; simp
    · have hc : (sumFin n fun j => if true && p j && decide (i ≠ j) then s - 2 else 0) =
          (sumFin n fun j => (if p j && decide (i ≠ j) then 1 else 0) * (s - 2)) := by
        apply sumFin_congr; intro j
        cases p j <;> by_cases hij : i = j <;> simp [hij]
      rw [hc, sumFin_mul_right, h1 i, hpi]
      simp
  have hstep3 :
      (sumFin n fun i => if p i then (s - 1) * (s - 2) else 0) = s * (s - 1) * (s - 2) := by
    have hc : (sumFin n fun i => if p i then (s - 1) * (s - 2) else 0) =
        (sumFin n fun i => (if p i then 1 else 0) * ((s - 1) * (s - 2))) := by
      apply sumFin_congr; intro i; cases p i <;> simp
    rw [hc, sumFin_mul_right, Nat.mul_assoc]
  rw [hstep1, hstep2, hstep3]

private theorem sumFin_lt_count (n k : Nat) (hk : k ≤ n) :
    (sumFin n fun i => if decide (i.val < k) then 1 else 0) = k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    simp only [sumFin]
    by_cases hkn : k ≤ n
    · have hnot : ¬ (n < k) := by omega
      have hlast : (Fin.last n).val = n := rfl
      simp only [hlast, hnot, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      have hlt : (Fin.last n).val < n + 1 := Nat.lt_succ_self n
      simp only [hlt, decide_true, ↓reduceIte]
      have hcongr : (sumFin n fun i => if decide (i.castSucc.val < n + 1) then 1 else 0) =
          sumFin n (fun _ => 1) := by
        apply sumFin_congr; intro i
        have hi : i.val < n + 1 := Nat.lt_trans i.isLt (Nat.lt_succ_self n)
        simp [hi]
      rw [hcongr, sumFin_const, Nat.mul_one]

/-- Exact edge-count identity for `B_n`:
    `e(B_n) + choose3 (n / 2) + choose3 (n - n / 2) = choose3 n`. -/
theorem completeBipartite3Graph_edgeCount_identity (n : Nat) :
    (completeBipartite3Graph n).edgeCount + choose3 (n / 2) + choose3 (n - n / 2) = choose3 n := by
  have hall := sumFin_count_sub n (fun _ => true)
  dsimp only at hall
  have hs_all : sumFin n (fun _ => if (true : Bool) then 1 else 0) = n := by
    simp [sumFin_const]
  rw [hs_all] at hall
  have ht := sumFin_count_sub n (balancedColor n)
  dsimp only at ht
  have hs_t : sumFin n (fun i => if balancedColor n i then 1 else 0) = n / 2 :=
    sumFin_lt_count n (n / 2) (Nat.div_le_self n 2)
  rw [hs_t] at ht
  have hf := sumFin_count_sub n (fun i => !balancedColor n i)
  dsimp only at hf
  have hs_f : sumFin n (fun i => if !balancedColor n i then 1 else 0) = n - n / 2 := by
    have hsum : (sumFin n fun i => if balancedColor n i then 1 else 0) +
        (sumFin n fun i => if !balancedColor n i then 1 else 0) = n := by
      rw [← sumFin_add]
      have hc : (sumFin n fun i => (if balancedColor n i then 1 else 0) +
          (if !balancedColor n i then 1 else 0)) = sumFin n (fun _ => 1) := by
        apply sumFin_congr; intro i; cases balancedColor n i <;> simp
      rw [hc, sumFin_const, Nat.mul_one]
    omega
  rw [hs_f] at hf
  have hpart :
      (completeBipartite3Graph n).orderedEdgeCount +
      (sumFin n fun i => sumFin n fun j => sumFin n fun k =>
        if balancedColor n i && balancedColor n j && balancedColor n k &&
          decide (i ≠ j) && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) +
      (sumFin n fun i => sumFin n fun j => sumFin n fun k =>
        if !balancedColor n i && !balancedColor n j && !balancedColor n k &&
          decide (i ≠ j) && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) =
      (sumFin n fun i => sumFin n fun j => sumFin n fun k =>
        if true && true && true && decide (i ≠ j) && decide (i ≠ k) && decide (j ≠ k) then 1 else 0) := by
    unfold Hypergraph3.orderedEdgeCount completeBipartite3Graph
    simp only [← sumFin_add]
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    apply sumFin_congr; intro k
    by_cases h1 : i = j <;> by_cases h2 : i = k <;> by_cases h3 : j = k
    · subst h1; subst h2; simp
    · subst h1; subst h2; simp
    · subst h1; simp [h2]
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · subst h2; simp [h1]
    · subst h3; simp [h1]
    · simp only [h1, h2, h3, ne_eq, not_false_eq_true, decide_true, Bool.true_and, Bool.and_true]
      cases balancedColor n i <;> cases balancedColor n j <;> cases balancedColor n k <;> decide
  rw [ht, hf, hall, (completeBipartite3Graph n).orderedEdgeCount_eq_six_mul_edgeCount] at hpart
  have hc1 := six_mul_choose3 (n / 2)
  have hc2 := six_mul_choose3 (n - n / 2)
  have hc3 := six_mul_choose3 n
  omega

/-- Exact cleared-denominator lower bound for every `n : Nat`:
    `3 * choose3 n ≤ 4 * e(B_n)`. -/
theorem completeBipartite3Graph_edgeCount_lower_bound (n : Nat) :
    3 * choose3 n ≤ 4 * (completeBipartite3Graph n).edgeCount := by
  have hid := completeBipartite3Graph_edgeCount_identity n
  have h6n := six_mul_choose3 n
  have h6a := six_mul_choose3 (n / 2)
  have h6b := six_mul_choose3 (n - n / 2)
  have hmod : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hmod with heven | hodd
  · generalize ha_eq : n / 2 = a at hid h6a h6b heven
    have hb : n - a = a := by omega
    rw [hb] at hid h6b
    have hpoly : 4 * (a * (a - 1) * (a - 2) + a * (a - 1) * (a - 2)) ≤
        (2 * a) * (2 * a - 1) * (2 * a - 2) := by
      match a with
      | 0 => decide
      | 1 => decide
      | k + 2 =>
        have h1 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
        have h2 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
        have h3 : k + 2 - 1 = k + 1 := by omega
        have h4 : k + 2 - 2 = k := by omega
        rw [h1, h2, h3, h4]
        have hfact : 4 * ((k + 2) * (k + 1) * k + (k + 2) * (k + 1) * k) =
            (k + 2) * (k + 1) * (8 * k) := by
          have : (k + 2) * (k + 1) * k + (k + 2) * (k + 1) * k = (k + 2) * (k + 1) * (2 * k) := by
            rw [← Nat.mul_add]; congr 1; omega
          rw [this]
          have : 4 * ((k + 2) * (k + 1) * (2 * k)) = (k + 2) * (k + 1) * (4 * (2 * k)) := by
            rw [Nat.mul_comm 4, Nat.mul_assoc]; congr 1; rw [Nat.mul_comm]
          rw [this]; congr 1; omega
        have hrhs : 2 * (k + 2) * (2 * k + 3) * (2 * k + 2) =
            (k + 2) * (k + 1) * (8 * k + 12) := by
          have ha : 2 * (k + 2) = (k + 2) * 2 := Nat.mul_comm _ _
          have hb' : 2 * k + 2 = (k + 1) * 2 := by omega
          rw [ha, hb']
          calc
            (k + 2) * 2 * (2 * k + 3) * ((k + 1) * 2)
                = (k + 2) * (k + 1) * (2 * (2 * k + 3) * 2) := by
                  simp only [Nat.mul_assoc]
                  congr 1
                  rw [Nat.mul_left_comm (2 * k + 3) (k + 1) 2]
                  rw [Nat.mul_left_comm 2 (k + 1)]
            _ = (k + 2) * (k + 1) * (8 * k + 12) := by congr 1; omega
        rw [hfact, hrhs]
        exact Nat.mul_le_mul_left _ (by omega)
    rw [heven] at h6n hid ⊢
    omega
  · generalize ha_eq : n / 2 = a at hid h6a h6b hodd
    have hb : n - a = a + 1 := by omega
    rw [hb] at hid h6b
    have hpoly : 4 * (a * (a - 1) * (a - 2) + (a + 1) * (a + 1 - 1) * (a + 1 - 2)) ≤
        (2 * a + 1) * (2 * a + 1 - 1) * (2 * a + 1 - 2) := by
      match a with
      | 0 => decide
      | 1 => decide
      | k + 2 =>
        have h1 : 2 * (k + 2) + 1 - 1 = 2 * k + 4 := by omega
        have h2 : 2 * (k + 2) + 1 - 2 = 2 * k + 3 := by omega
        have h3 : k + 2 - 1 = k + 1 := by omega
        have h4 : k + 2 - 2 = k := by omega
        have h5 : k + 2 + 1 - 1 = k + 2 := by omega
        have h6 : k + 2 + 1 - 2 = k + 1 := by omega
        rw [h1, h2, h3, h4, h5, h6]
        have hfact : 4 * ((k + 2) * (k + 1) * k + (k + 2 + 1) * (k + 2) * (k + 1)) =
            (k + 2) * (k + 1) * (8 * k + 12) := by
          have ht : (k + 2 + 1) * (k + 2) * (k + 1) = (k + 2) * (k + 1) * (k + 3) := by
            rw [show k + 2 + 1 = k + 3 from rfl, Nat.mul_comm (k + 3) (k + 2), Nat.mul_assoc,
                Nat.mul_comm (k + 3) (k + 1), ← Nat.mul_assoc]
          rw [ht, ← Nat.mul_add]
          calc
            4 * ((k + 2) * (k + 1) * (k + (k + 3)))
                = (k + 2) * (k + 1) * (4 * (k + (k + 3))) := by
                  rw [Nat.mul_comm 4, Nat.mul_assoc]; congr 1; rw [Nat.mul_comm]
            _ = (k + 2) * (k + 1) * (8 * k + 12) := by congr 1; omega
        have hrhs : (2 * (k + 2) + 1) * (2 * k + 4) * (2 * k + 3) =
            (k + 2) * (2 * (2 * k + 5) * (2 * k + 3)) := by
          have h2k4 : 2 * k + 4 = (k + 2) * 2 := by omega
          have h2k5 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
          rw [h2k4, h2k5, Nat.mul_left_comm (2 * k + 5) (k + 2) 2, Nat.mul_assoc]
          congr 1
          rw [Nat.mul_comm (2 * k + 5) 2]
        rw [hfact, hrhs]
        have hstep : (k + 1) * (8 * k + 12) ≤ 2 * (2 * k + 5) * (2 * k + 3) := by
          have hl : (k + 1) * (8 * k + 12) = 8 * (k * k) + 20 * k + 12 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
            have : k * (8 * k) = 8 * (k * k) := by rw [Nat.mul_left_comm]
            rw [this]; omega
          have hr : 2 * (2 * k + 5) * (2 * k + 3) = 8 * (k * k) + 32 * k + 30 := by
            have h0 : 2 * (2 * k + 5) = 4 * k + 10 := by omega
            rw [h0, Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have : 4 * k * (2 * k) = 8 * (k * k) := by
              calc
                4 * k * (2 * k) = 4 * 2 * (k * k) := by
                  rw [Nat.mul_assoc 4 k, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc 4 2]
                _ = 8 * (k * k) := rfl
            rw [this]; omega
          rw [hl, hr]; omega
        have hfinal : (k + 2) * (k + 1) * (8 * k + 12) ≤ (k + 2) * (2 * (2 * k + 5) * (2 * k + 3)) := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ hstep
        exact hfinal
    rw [hodd] at h6n hid ⊢
    omega

end DiscreteMath.HypergraphTuran
