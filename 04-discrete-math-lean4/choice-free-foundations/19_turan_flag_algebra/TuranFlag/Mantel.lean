-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  TuranFlag/Mantel.lean
  Pillar 1: Universal Mantel's Theorem for all n : Nat (via constructive
  Cauchy-Schwarz in Nat), exact sharpness via K_{floor(n/2), ceil(n/2)},
  and Moon-Moser (1962) exact triangle supersaturation.
-/
import TuranFlag.Basic

namespace TuranFlag

/-- Sum of `deg u + deg v` over all ordered adjacent pairs equals `2 * ∑ deg(u)^2`. -/
theorem sum_edge_deg_add_deg {n : Nat} (G : SimpleGraph n) :
    finSum (fun u => finSum (fun v => if G.adj u v then G.deg u + G.deg v else 0)) =
      2 * finSum (fun u => G.deg u * G.deg u) := by
  have hsplit : ∀ u v : Fin n,
      (if G.adj u v then G.deg u + G.deg v else 0) =
      (if G.adj u v then G.deg u else 0) + (if G.adj u v then G.deg v else 0) := by
    intro u v
    cases G.adj u v <;> rfl
  rw [finSum_congr (fun u => finSum_congr (fun v => hsplit u v))]
  rw [finSum_congr (fun u => finSum_add
    (fun v => if G.adj u v then G.deg u else 0)
    (fun v => if G.adj u v then G.deg v else 0))]
  rw [finSum_add]
  have h1 : finSum (fun u => finSum (fun v => if G.adj u v then G.deg u else 0)) =
            finSum (fun u => G.deg u * G.deg u) := by
    apply finSum_congr; intro u
    have hpt : ∀ v : Fin n, (if G.adj u v then G.deg u else 0) =
        G.deg u * (if G.adj u v then 1 else 0) := by
      intro v; cases G.adj u v <;> simp
    rw [finSum_congr hpt, finSum_mul_left]
    rfl
  have h2 : finSum (fun u => finSum (fun v => if G.adj u v then G.deg v else 0)) =
            finSum (fun v => G.deg v * G.deg v) := by
    rw [finSum_comm]
    apply finSum_congr; intro v
    have hpt : ∀ u : Fin n, (if G.adj u v then G.deg v else 0) =
        G.deg v * (if G.adj v u then 1 else 0) := by
      intro u; rw [G.symm u v]; cases G.adj v u <;> simp
    rw [finSum_congr hpt, finSum_mul_left]
    rfl
  rw [h1, h2]
  omega

/-- For any triangle-free graph, adjacent vertices satisfy `deg u + deg v ≤ n`. -/
theorem adj_deg_add_le_of_triangleFree {n : Nat} (G : SimpleGraph n)
    (htf : G.TriangleFree) {u v : Fin n} (huv : G.adj u v = true) :
    G.deg u + G.deg v ≤ n := by
  have hiff := (G.triangleFree_iff).mp htf
  have hpt : ∀ w : Fin n,
      (if G.adj u w then 1 else 0) + (if G.adj v w then 1 else 0) ≤ 1 := by
    intro w
    cases huw : G.adj u w
    · cases hvw : G.adj v w <;> simp
    · cases hvw : G.adj v w
      · simp
      · have hcontra := hiff u v w huv hvw
        rw [huw] at hcontra
        cases hcontra
  have hsum := finSum_le_finSum hpt
  rw [finSum_add, finSum_const] at hsum
  simpa [SimpleGraph.deg] using hsum

/-- Double-counting upper bound on sum of squared degrees for triangle-free graphs. -/
theorem two_mul_sum_deg_sq_le_of_triangleFree {n : Nat} (G : SimpleGraph n)
    (htf : G.TriangleFree) :
    2 * finSum (fun u => G.deg u * G.deg u) ≤ n * G.twoE := by
  rw [← sum_edge_deg_add_deg G]
  have hle : finSum (fun u => finSum (fun v => if G.adj u v then G.deg u + G.deg v else 0)) ≤
      finSum (fun u => finSum (fun v => if G.adj u v then n else 0)) := by
    apply finSum_le_finSum; intro u
    apply finSum_le_finSum; intro v
    cases huv : G.adj u v
    · exact Nat.le_refl 0
    · exact adj_deg_add_le_of_triangleFree G htf huv
  have hrhs : finSum (fun u => finSum (fun v => if G.adj u v then n else 0)) = n * G.twoE := by
    have h1 : ∀ u : Fin n,
        finSum (fun v => if G.adj u v then n else 0) = n * G.deg u := by
      intro u
      have hpt : ∀ v : Fin n, (if G.adj u v then n else 0) =
          n * (if G.adj u v then 1 else 0) := by
        intro v; cases G.adj u v <;> simp
      rw [finSum_congr hpt, finSum_mul_left]
      rfl
    rw [finSum_congr h1, finSum_mul_left]
    rfl
  rw [← hrhs]
  exact hle

/--
  THEOREM 1 (Universal Mantel's Theorem, ALL `n : Nat`):
  Every finite simple triangle-free graph `G` on `Fin n` satisfies `4 * |E(G)| ≤ n^2`.
-/
theorem mantel_theorem_all_n (n : Nat) (G : SimpleGraph n) (htf : G.TriangleFree) :
    4 * G.numEdges ≤ n * n := by
  have hcs : G.twoE * G.twoE ≤ n * finSum (fun u => G.deg u * G.deg u) :=
    finSum_sq_le (fun u => G.deg u)
  have hdeg : 2 * finSum (fun u => G.deg u * G.deg u) ≤ n * G.twoE :=
    two_mul_sum_deg_sq_le_of_triangleFree G htf
  have hmul : 2 * (G.twoE * G.twoE) ≤ n * n * G.twoE := by
    calc 2 * (G.twoE * G.twoE)
        ≤ 2 * (n * finSum (fun u => G.deg u * G.deg u)) := Nat.mul_le_mul_left 2 hcs
      _ = n * (2 * finSum (fun u => G.deg u * G.deg u)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc]
      _ ≤ n * (n * G.twoE) := Nat.mul_le_mul_left n hdeg
      _ = n * n * G.twoE := by rw [← Nat.mul_assoc]
  have hhand := G.two_mul_numEdges
  cases hE : G.twoE with
  | zero =>
    have : G.numEdges = 0 := by omega
    rw [this]; exact Nat.zero_le _
  | succ k =>
    have hpos : 0 < G.twoE := by omega
    have hstep : (2 * G.twoE) * G.twoE ≤ (n * n) * G.twoE := by
      rw [Nat.mul_assoc]; exact hmul
    have h2E : 2 * G.twoE ≤ n * n := Nat.le_of_mul_le_mul_right hstep hpos
    omega

/-- Exact integer floor form of Mantel's Theorem for ALL `n : Nat`. -/
theorem mantel_exact_floor_all_n (n : Nat) (G : SimpleGraph n) (htf : G.TriangleFree) :
    G.numEdges ≤ n * n / 4 := by
  have h := mantel_theorem_all_n n G htf
  omega

/-! ### Exact Sharpness Witness: Complete Balanced Bipartite Graph `K_{⌊n/2⌋, ⌈n/2⌉}` -/

def completeBalancedBipartite (n : Nat) : SimpleGraph n where
  adj u v :=
    (decide (u.val < n / 2) && decide (n / 2 ≤ v.val)) ||
    (decide (n / 2 ≤ u.val) && decide (v.val < n / 2))
  loopless v := by
    by_cases h : v.val < n / 2
    · have h2 : ¬(n / 2 ≤ v.val) := by omega
      simp [h, h2]
    · have h2 : n / 2 ≤ v.val := by omega
      simp [h, h2]
  symm u v := by
    by_cases hu : u.val < n / 2 <;> by_cases hv : v.val < n / 2
    · have hu2 : ¬(n / 2 ≤ u.val) := by omega
      have hv2 : ¬(n / 2 ≤ v.val) := by omega
      simp [hu, hv, hu2, hv2]
    · have hu2 : ¬(n / 2 ≤ u.val) := by omega
      have hv2 : n / 2 ≤ v.val := by omega
      simp [hu, hv, hu2, hv2]
    · have hu2 : n / 2 ≤ u.val := by omega
      have hv2 : ¬(n / 2 ≤ v.val) := by omega
      simp [hu, hv, hu2, hv2]
    · have hu2 : n / 2 ≤ u.val := by omega
      have hv2 : n / 2 ≤ v.val := by omega
      simp [hu, hv, hu2, hv2]

theorem completeBalancedBipartite_triangleFree (n : Nat) :
    (completeBalancedBipartite n).TriangleFree := by
  rw [SimpleGraph.triangleFree_iff]
  intro u v w huv hvw
  unfold completeBalancedBipartite at huv hvw ⊢
  dsimp only at huv hvw ⊢
  by_cases hu : u.val < n / 2 <;> by_cases hv : v.val < n / 2 <;> by_cases hw : w.val < n / 2
  · have hu2 : ¬(n / 2 ≤ u.val) := by omega
    have hv2 : ¬(n / 2 ≤ v.val) := by omega
    simp [hu, hv, hu2, hv2] at huv
  · have hu2 : ¬(n / 2 ≤ u.val) := by omega
    have hv2 : ¬(n / 2 ≤ v.val) := by omega
    simp [hu, hv, hu2, hv2] at huv
  · have hu2 : ¬(n / 2 ≤ u.val) := by omega
    have hw2 : ¬(n / 2 ≤ w.val) := by omega
    simp [hu, hw, hu2, hw2]
  · have hv2 : n / 2 ≤ v.val := by omega
    have hw2 : n / 2 ≤ w.val := by omega
    simp [hv, hw, hv2, hw2] at hvw
  · have hv2 : ¬(n / 2 ≤ v.val) := by omega
    have hw2 : ¬(n / 2 ≤ w.val) := by omega
    simp [hv, hw, hv2, hw2] at hvw
  · have hu2 : n / 2 ≤ u.val := by omega
    have hw2 : n / 2 ≤ w.val := by omega
    simp [hu, hw, hu2, hw2]
  · have hu2 : n / 2 ≤ u.val := by omega
    have hv2 : n / 2 ≤ v.val := by omega
    simp [hu, hv, hu2, hv2] at huv
  · have hu2 : n / 2 ≤ u.val := by omega
    have hv2 : n / 2 ≤ v.val := by omega
    simp [hu, hv, hu2, hv2] at huv

/-- Count of indices `< k` in `Fin n` equals `min k n`. -/
theorem finSum_count_lt (n k : Nat) :
    finSum (fun u : Fin n => if u.val < k then 1 else 0) = min k n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hk : n < k
    · simp only [hk, ↓reduceIte]
      omega
    · simp only [hk, ↓reduceIte]
      omega

/-- Count of indices `≥ k` in `Fin n` equals `n - k`. -/
theorem finSum_count_ge (n k : Nat) :
    finSum (fun u : Fin n => if k ≤ u.val then 1 else 0) = n - k := by
  have hpt : ∀ u : Fin n, (if u.val < k then 1 else 0) + (if k ≤ u.val then 1 else 0) = 1 := by
    intro u
    by_cases h : u.val < k
    · have h2 : ¬(k ≤ u.val) := by omega
      simp [h, h2]
    · have h2 : k ≤ u.val := by omega
      simp [h, h2]
  have hsum : finSum (fun u : Fin n =>
      (if u.val < k then 1 else 0) + (if k ≤ u.val then 1 else 0)) = n := by
    rw [finSum_congr hpt, finSum_const]; omega
  rw [finSum_add, finSum_count_lt] at hsum
  omega

/-- Exact edge count of `K_{⌊n/2⌋, ⌈n/2⌉}` equals `⌊n/2⌋ * ⌈n/2⌉ = ⌊n^2 / 4⌋` for ALL `n : Nat`. -/
theorem completeBalancedBipartite_numEdges (n : Nat) :
    (completeBalancedBipartite n).numEdges = (n / 2) * (n - n / 2) := by
  unfold SimpleGraph.numEdges completeBalancedBipartite
  dsimp only
  have hpt : ∀ u v : Fin n,
      (if (decide (u.val < v.val) &&
           ((decide (u.val < n / 2) && decide (n / 2 ≤ v.val)) ||
            (decide (n / 2 ≤ u.val) && decide (v.val < n / 2)))) = true then 1 else 0) =
      (if u.val < n / 2 then 1 else 0) * (if n / 2 ≤ v.val then 1 else 0) := by
    intro u v
    by_cases hu : u.val < n / 2 <;> by_cases hv : n / 2 ≤ v.val
    · have hlt : u.val < v.val := by omega
      simp [hu, hv, hlt]
    · have hu2 : ¬(n / 2 ≤ u.val) := by omega
      simp [hu, hv, hu2]
    · have hv2 : ¬(v.val < n / 2) := by omega
      simp [hu, hv, hv2]
    · have hlt : ¬(u.val < v.val) := by omega
      simp [hu, hv, hlt]
  rw [finSum_congr (fun u => finSum_congr (fun v => hpt u v))]
  have hfactor :
      finSum (fun u : Fin n => finSum (fun v : Fin n =>
        (if u.val < n / 2 then 1 else 0) * (if n / 2 ≤ v.val then 1 else 0))) =
      finSum (fun u : Fin n => if u.val < n / 2 then 1 else 0) *
      finSum (fun v : Fin n => if n / 2 ≤ v.val then 1 else 0) := by
    have h1 : ∀ u : Fin n,
        finSum (fun v : Fin n =>
          (if u.val < n / 2 then 1 else 0) * (if n / 2 ≤ v.val then 1 else 0)) =
        (if u.val < n / 2 then 1 else 0) *
        finSum (fun v : Fin n => if n / 2 ≤ v.val then 1 else 0) := by
      intro u; exact finSum_mul_left _ _
    rw [finSum_congr h1, finSum_mul_right]
  rw [hfactor, finSum_count_lt, finSum_count_ge]
  have hmin : min (n / 2) n = n / 2 := by omega
  rw [hmin]

theorem completeBalancedBipartite_exact_sharpness (n : Nat) :
    (completeBalancedBipartite n).numEdges = n * n / 4 := by
  rw [completeBalancedBipartite_numEdges]
  have hq : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
  let q := n / 2
  change q * (n - q) = n * n / 4
  rcases hr with h0 | h1
  · have hn : n = 2 * q := by omega
    have hsub : n - q = q := by omega
    rw [hsub]
    have hsq : n * n = 4 * (q * q) := by
      rw [hn]
      have : (2 * q) * (2 * q) = 4 * (q * q) := by
        simp only [Nat.mul_assoc]
        have hswap : q * (2 * q) = 2 * (q * q) := by
          rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
        rw [hswap, ← Nat.mul_assoc]
      exact this
    omega
  · have hn : n = 2 * q + 1 := by omega
    have hsub : n - q = q + 1 := by omega
    rw [hsub]
    have hsq : n * n = 4 * (q * (q + 1)) + 1 := by
      rw [hn]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have h4 : (2 * q) * (2 * q) = 4 * (q * q) := by
        simp only [Nat.mul_assoc]
        have hswap : q * (2 * q) = 2 * (q * q) := by
          rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
        rw [hswap, ← Nat.mul_assoc]
      rw [h4]
      omega
    omega

/-! ### Bonus Theorem: Exact Moon-Moser (1962) Triangle Supersaturation for ALL `n : Nat` -/

/-- For every adjacent pair `(u, v)`, `deg u + deg v ≤ n + commonNeighbors(u, v)`. -/
theorem deg_add_deg_le_n_add_common {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    G.deg u + G.deg v ≤ n + finSum (fun w => if G.adj u w && G.adj v w then 1 else 0) := by
  have hpt : ∀ w : Fin n,
      (if G.adj u w then 1 else 0) + (if G.adj v w then 1 else 0) ≤
      1 + (if G.adj u w && G.adj v w then 1 else 0) := by
    intro w
    cases G.adj u w <;> cases G.adj v w <;> decide
  have hsum := finSum_le_finSum hpt
  rw [finSum_add, finSum_add, finSum_const] at hsum
  simpa [SimpleGraph.deg] using hsum

/--
  Exact Moon-Moser (1962) Triangle Supersaturation for ALL finite graphs `G` on `Fin n`:
    `3 * n * numTriangles G ≥ numEdges G * (4 * numEdges G - n^2)` (exact `Int` inequality).
  Immediately implies Mantel's Theorem when `numTriangles G = 0`, and achieves exact
  equality on `K_{n/2, n/2}`, `K_{n/3, n/3, n/3}`, and `K_n`.
-/
theorem moon_moser_supersaturation_all_n (n : Nat) (G : SimpleGraph n) :
    (G.numEdges : Int) * (4 * (G.numEdges : Int) - (n : Int) * (n : Int)) ≤
      3 * (n : Int) * (G.numTriangles : Int) := by
  have hsum_le :
      finSum (fun u => finSum (fun v => if G.adj u v then G.deg u + G.deg v else 0)) ≤
      finSum (fun u => finSum (fun v => if G.adj u v then
        n + finSum (fun w => if G.adj u w && G.adj v w then 1 else 0) else 0)) := by
    apply finSum_le_finSum; intro u
    apply finSum_le_finSum; intro v
    cases G.adj u v
    · exact Nat.le_refl 0
    · exact deg_add_deg_le_n_add_common G u v
  have hrhs_split :
      finSum (fun u => finSum (fun v => if G.adj u v then
        n + finSum (fun w => if G.adj u w && G.adj v w then 1 else 0) else 0)) =
      n * G.twoE + G.orderedTriangles := by
    have h1 : ∀ u v : Fin n,
        (if G.adj u v then n + finSum (fun w => if G.adj u w && G.adj v w then 1 else 0) else 0) =
        (if G.adj u v then n else 0) +
        finSum (fun w => if G.adj u v && G.adj v w && G.adj u w then 1 else 0) := by
      intro u v
      cases huv : G.adj u v
      · simp [finSum_zero]
      · simp only [↓reduceIte, Bool.true_and]
        congr 1
        apply finSum_congr; intro w
        cases G.adj u w <;> cases G.adj v w <;> rfl
    rw [finSum_congr (fun u => finSum_congr (fun v => h1 u v))]
    rw [finSum_congr (fun u => finSum_add _ _), finSum_add]
    have hnE : finSum (fun u => finSum (fun v => if G.adj u v then n else 0)) = n * G.twoE := by
      have h2 : ∀ u : Fin n,
          finSum (fun v => if G.adj u v then n else 0) = n * G.deg u := by
        intro u
        have hpt : ∀ v : Fin n, (if G.adj u v then n else 0) =
            n * (if G.adj u v then 1 else 0) := by
          intro v; cases G.adj u v <;> simp
        rw [finSum_congr hpt, finSum_mul_left]; rfl
      rw [finSum_congr h2, finSum_mul_left]; rfl
    rw [hnE]
    rfl
  rw [sum_edge_deg_add_deg, hrhs_split] at hsum_le
  have hcs : G.twoE * G.twoE ≤ n * finSum (fun u => G.deg u * G.deg u) :=
    finSum_sq_le (fun u => G.deg u)
  have hnat : 2 * (G.twoE * G.twoE) ≤ n * (n * G.twoE) + n * G.orderedTriangles := by
    calc 2 * (G.twoE * G.twoE)
        ≤ 2 * (n * finSum (fun u => G.deg u * G.deg u)) := Nat.mul_le_mul_left 2 hcs
      _ = n * (2 * finSum (fun u => G.deg u * G.deg u)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc]
      _ ≤ n * (n * G.twoE + G.orderedTriangles) := Nat.mul_le_mul_left n hsum_le
      _ = n * (n * G.twoE) + n * G.orderedTriangles := Nat.mul_add _ _ _
  have hhand : G.twoE = 2 * G.numEdges := G.two_mul_numEdges.symm
  have htri : G.orderedTriangles = 6 * G.numTriangles := G.six_mul_numTriangles.symm
  rw [hhand, htri] at hnat
  have hclean : 4 * (G.numEdges * G.numEdges) ≤
      n * n * G.numEdges + 3 * n * G.numTriangles := by
    have h1 : 2 * ((2 * G.numEdges) * (2 * G.numEdges)) = 8 * (G.numEdges * G.numEdges) := by
      have : (2 * G.numEdges) * (2 * G.numEdges) = 4 * (G.numEdges * G.numEdges) := by
        simp only [Nat.mul_assoc]
        have hs : G.numEdges * (2 * G.numEdges) = 2 * (G.numEdges * G.numEdges) := by
          rw [← Nat.mul_assoc, Nat.mul_comm G.numEdges 2, Nat.mul_assoc]
        rw [hs, ← Nat.mul_assoc]
      rw [this, ← Nat.mul_assoc]
    have h2 : n * (n * (2 * G.numEdges)) = 2 * (n * n * G.numEdges) := by
      simp only [Nat.mul_assoc]
      have hs : n * (2 * G.numEdges) = 2 * (n * G.numEdges) := by
        rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
      rw [hs, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
    have h3 : n * (6 * G.numTriangles) = 2 * (3 * n * G.numTriangles) := by
      have : n * (6 * G.numTriangles) = 6 * (n * G.numTriangles) := by
        rw [← Nat.mul_assoc, Nat.mul_comm n 6, Nat.mul_assoc]
      rw [this]
      have : 2 * (3 * n * G.numTriangles) = 6 * (n * G.numTriangles) := by
        simp only [Nat.mul_assoc]
        rw [← Nat.mul_assoc 2 3]
      rw [this]
    rw [h1, h2, h3] at hnat
    omega
  have hint : ((4 * (G.numEdges * G.numEdges) : Nat) : Int) ≤
      ((n * n * G.numEdges + 3 * n * G.numTriangles : Nat) : Int) :=
    Int.ofNat_le.mpr hclean
  simp only [Int.natCast_add, Int.natCast_mul] at hint
  have hexp :
      (G.numEdges : Int) * (4 * (G.numEdges : Int) - (n : Int) * (n : Int)) =
      4 * ((G.numEdges : Int) * (G.numEdges : Int)) -
      (n : Int) * (n : Int) * (G.numEdges : Int) := by
    rw [Int.mul_sub]
    have h1 : (G.numEdges : Int) * (4 * (G.numEdges : Int)) =
        4 * ((G.numEdges : Int) * (G.numEdges : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (G.numEdges : Int) 4, Int.mul_assoc]
    have h2 : (G.numEdges : Int) * ((n : Int) * (n : Int)) =
        (n : Int) * (n : Int) * (G.numEdges : Int) := Int.mul_comm _ _
    rw [h1, h2]
  rw [hexp]
  have hcast3 : ((3 : Nat) : Int) = 3 := rfl
  have hcast4 : ((4 : Nat) : Int) = 4 := rfl
  rw [hcast3, hcast4] at hint
  omega

end TuranFlag
