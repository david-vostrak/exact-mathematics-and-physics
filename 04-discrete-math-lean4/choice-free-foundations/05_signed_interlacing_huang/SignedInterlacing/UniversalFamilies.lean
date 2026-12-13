-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  SignedInterlacing/UniversalFamilies.lean

  NEW UNIVERSAL SIGNED-INTERLACING & SPECTRAL THEOREMS BEYOND Q_n
  (100% CHOICE-FREE `Init`-ONLY LEAN 4.34.1, ZERO MATHLIB, ZERO REALS):
    1. Universal Balanced Bipartite Block Lift (`bipartiteBlockGraph`):
       Constructs balanced `2m`-vertex `BipartiteSignedGraph` from ANY `m x m`
       matrix `B` with `B^T B >= c I` and `B B^T >= c I` (including Hadamard,
       Conference, Skew-Conference, and Symmetric `(M, k, lam)`-Design blocks!).
    2. FAMILY 1 — Sylvester-Hadamard Bipartite Powers `K_{2^k, 2^k}^{square n}`
       AND Hamming Graphs `H(n, 2^{k+1})` (`forall k, forall n >= 1`):
         `|S| > (2^{k+1})^n / 2  ==>  exists u in S, deg_S(u)^2 >= 2^k * n`.
    3. FAMILY 2 — Symmetric `(M, k, lam)`-Design & Projective Plane Incidence Powers
       `Inc(D)^{square n}` (`forall D, forall n >= 1`):
         `|S| > (2M)^n / 2  ==>  exists u in S, deg_S(u)^2 >= (k - lam) * n`,
       with concrete verified instantiations `C_6^{square n}` (`c = 1`) and
       Fano/Heawood `Inc(PG(2, 2))^{square n}` (`c = 2`).
    4. FAMILY 3 — Conference & Skew-Conference Crown Graph Powers `(S_q^0)^{square n}`
       (`forall C_q, forall n >= 1`):
         `|S| > (2q)^n / 2  ==>  exists u in S, deg_S(u)^2 >= (q - 1) * n`,
       with concrete verified instantiations `(S_6^0)^{square n}` (`c = 5`) and
       `(S_8^0)^{square n}` (`c = 7`).
    5. FAMILY 4 — Universal Hamming Graph `H(n, q)` Hoffman-Delsarte Theorem
       (`forall n >= 1, forall q >= 2`):
         `|S| * (n * q * |S| - n * q^n) <= q^n * sum_{u in S} deg_S(u)`
       and exact tight independence bound `q * |S| <= q^n` (`|S| <= q^{n-1}`).
-/
import SignedInterlacing.BipartiteClifford

namespace SignedInterlacing

open OrdDom

/-! ### Part 0: General Balanced Bipartite Block Construction (`2m` vertices) -/

/-- Build a balanced `2m`-vertex `BipartiteSignedGraph` with adjacency
    `[[0, adjB], [adjB^T, 0]]` and signed matrix `[[0, B], [B^T, 0]]`. -/
def bipartiteBlockGraph (m c : Nat)
    (adjB : Fin m → Fin m → Bool)
    (B : Fin m → Fin m → Int)
    (hSupp : ∀ i j, adjB i j = false → B i j = 0)
    (hBound : ∀ i j, -1 ≤ B i j ∧ B i j ≤ 1)
    (hEnergyL : ∀ (R : Type) [OrdDom R] (y : Fin m → R),
      le (mul (ofNat c) (sumSq m y))
         (sumSq m (matVec (fun i j => ofInt (B i j)) y)))
    (hEnergyR : ∀ (R : Type) [OrdDom R] (y : Fin m → R),
      le (mul (ofNat c) (sumSq m y))
         (sumSq m (matVec (fun i j => ofInt (B j i)) y))) :
    BipartiteSignedGraph where
  N := m + m
  adj := fun u w =>
    if hu : u.val < m then
      if hw : w.val < m then false
      else adjB ⟨u.val, hu⟩ ⟨w.val - m, by have := w.isLt; omega⟩
    else
      if hw : w.val < m then adjB ⟨w.val, hw⟩ ⟨u.val - m, by have := u.isLt; omega⟩
      else false
  side := fun u => u.val < m
  mat := fun u w =>
    if hu : u.val < m then
      if hw : w.val < m then 0
      else B ⟨u.val, hu⟩ ⟨w.val - m, by have := w.isLt; omega⟩
    else
      if hw : w.val < m then B ⟨w.val, hw⟩ ⟨u.val - m, by have := u.isLt; omega⟩
      else 0
  c := c
  adj_sym := fun u w => by
    by_cases hu : u.val < m <;> by_cases hw : w.val < m <;> simp [hu, hw]
  bipartite := fun u w h => by
    by_cases hu : u.val < m <;> by_cases hw : w.val < m <;> simp [hu, hw] at h ⊢
  mat_sym := fun u w => by
    by_cases hu : u.val < m <;> by_cases hw : w.val < m <;> simp [hu, hw]
  mat_supp := fun u w h => by
    by_cases hu : u.val < m <;> by_cases hw : w.val < m <;> simp [hu, hw] at h ⊢
    · exact hSupp _ _ h
    · exact hSupp _ _ h
  mat_bound := fun u w => by
    by_cases hu : u.val < m <;> by_cases hw : w.val < m <;> simp [hu, hw]
    · exact hBound _ _
    · exact hBound _ _
  energy := fun R instR y => by
    let y0 : Fin m → R := fun i => y ⟨i.val, by omega⟩
    let y1 : Fin m → R := fun i => y ⟨m + i.val, by omega⟩
    have hsumY : sumSq (m + m) y = add (sumSq m y0) (sumSq m y1) := by
      unfold sumSq dotFin
      rw [sumFin_add_split m m]
    let M : Fin (m + m) → Fin (m + m) → R := fun u w =>
      ofInt (if hu : u.val < m then
        if hw : w.val < m then 0 else B ⟨u.val, hu⟩ ⟨w.val - m, by have := w.isLt; omega⟩
      else if hw : w.val < m then B ⟨w.val, hw⟩ ⟨u.val - m, by have := u.isLt; omega⟩ else 0)
    have hsumAy : sumSq (m + m) (matVec M y) =
        add (sumSq m (matVec (fun i j => ofInt (B i j)) y1))
            (sumSq m (matVec (fun i j => ofInt (B j i)) y0)) := by
      unfold sumSq dotFin
      rw [sumFin_add_split m m]
      congr 1
      · apply sumFin_congr; intro i
        have hi : i.val < m := i.isLt
        have hmv : matVec M y ⟨i.val, by omega⟩ = matVec (fun a b => ofInt (B a b)) y1 i := by
          unfold matVec M
          rw [sumFin_add_split m m]
          have hleft : sumFin m (fun j => mul (ofInt (R := R) (if hu : i.val < m then
              if hw : j.val < m then 0 else B ⟨i.val, hu⟩ ⟨j.val - m, by omega⟩
              else if hw : j.val < m then B ⟨j.val, hw⟩ ⟨i.val - m, by omega⟩ else 0)) (y ⟨j.val, by omega⟩)) = zero := by
            calc
              _ = sumFin m (fun _ => (zero : R)) := by
                apply sumFin_congr; intro j
                simp only [hi, j.isLt, ↓reduceDIte, ofInt_zero, zero_mul]
              _ = zero := sumFin_zero m
          have hright : sumFin m (fun j => mul (ofInt (R := R) (if hu : i.val < m then
              if hw : m + j.val < m then 0 else B ⟨i.val, hu⟩ ⟨m + j.val - m, by omega⟩
              else if hw : m + j.val < m then B ⟨m + j.val, hw⟩ ⟨i.val - m, by omega⟩ else 0)) (y ⟨m + j.val, by omega⟩)) =
              sumFin m (fun j => mul (ofInt (B i j)) (y1 j)) := by
            apply sumFin_congr; intro j
            have hnot : ¬ (m + j.val) < m := by omega
            simp only [hi, hnot, ↓reduceDIte]
            have hsub : (⟨m + j.val - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
            rw [hsub]
          rw [hleft, zero_add, hright]
        rw [hmv]
      · apply sumFin_congr; intro i
        have hni : ¬ (m + i.val) < m := by omega
        have hmv : matVec M y ⟨m + i.val, by omega⟩ = matVec (fun a b => ofInt (B b a)) y0 i := by
          unfold matVec M
          rw [sumFin_add_split m m]
          have hleft : sumFin m (fun j => mul (ofInt (R := R) (if hu : m + i.val < m then
              if hw : j.val < m then 0 else B ⟨m + i.val, hu⟩ ⟨j.val - m, by omega⟩
              else if hw : j.val < m then B ⟨j.val, hw⟩ ⟨m + i.val - m, by omega⟩ else 0)) (y ⟨j.val, by omega⟩)) =
              sumFin m (fun j => mul (ofInt (B j i)) (y0 j)) := by
            apply sumFin_congr; intro j
            simp only [hni, j.isLt, ↓reduceDIte]
            have hsub : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            rw [hsub]
          have hright : sumFin m (fun j => mul (ofInt (R := R) (if hu : m + i.val < m then
              if hw : m + j.val < m then 0 else B ⟨m + i.val, hu⟩ ⟨m + j.val - m, by omega⟩
              else if hw : m + j.val < m then B ⟨m + j.val, hw⟩ ⟨m + i.val - m, by omega⟩ else 0)) (y ⟨m + j.val, by omega⟩)) = zero := by
            calc
              _ = sumFin m (fun _ => (zero : R)) := by
                apply sumFin_congr; intro j
                have hnj : ¬ (m + j.val) < m := by omega
                simp only [hni, hnj, ↓reduceDIte, ofInt_zero, zero_mul]
              _ = zero := sumFin_zero m
          rw [hleft, hright, add_zero]
        rw [hmv]
    rw [hsumY, left_distrib, add_comm (mul (ofNat c) (sumSq m y0))]
    change le _ (sumSq (m + m) (matVec M y))
    rw [hsumAy]
    exact add_le_add (hEnergyL R y1) (hEnergyR R y0)

theorem bipartiteBlockGraph_balanced {m c : Nat} {adjB : Fin m → Fin m → Bool}
    {B : Fin m → Fin m → Int} {h1 h2 h3 h4} :
    2 * cardBool (bipartiteBlockGraph m c adjB B h1 h2 h3 h4).N
                 (bipartiteBlockGraph m c adjB B h1 h2 h3 h4).side =
    (bipartiteBlockGraph m c adjB B h1 h2 h3 h4).N := by
  have hcard : (cardBool (m + m) (fun u : Fin (m + m) => decide (u.val < m)) : Int) = (m : Int) := by
    rw [← cardBool_sumInt, sumFin_add_split (R := Int) m m]
    have hL : sumFin (R := Int) m (fun i => if decide (i.val < m) = true then (1 : Int) else 0) = (m : Int) := by
      have hc : sumFin (R := Int) m (fun i => if decide (i.val < m) = true then (1 : Int) else 0) =
          sumFin (R := Int) m (fun _ => (1 : Int)) := by
        apply sumFin_congr; intro i; simp [i.isLt]
      rw [hc, sumFinInt_const, Int.mul_one]
    have hR : sumFin (R := Int) m (fun i => if decide (m + i.val < m) = true then (1 : Int) else 0) = 0 := by
      have hc : sumFin (R := Int) m (fun i => if decide (m + i.val < m) = true then (1 : Int) else 0) =
          sumFin (R := Int) m (fun _ => (0 : Int)) := by
        apply sumFin_congr; intro i
        have hnot : ¬ (m + i.val) < m := by omega
        simp [hnot]
      rw [hc]; exact sumFin_zero (R := Int) m
    change sumFin (R := Int) m _ + sumFin (R := Int) m _ = (m : Int)
    rw [hL, hR, Int.add_zero]
  dsimp only [bipartiteBlockGraph]
  omega

/-- Generic block-Gram energy certificate: if `sum_t B_{ti} B_{tj} = c * delta_{ij} + lam`
    (with `lam : Nat`), then `||B y||^2 = c * ||y||^2 + lam * (sum y)^2 >= c * ||y||^2` over EVERY `OrdDom R`! -/
theorem block_energy_of_gram {m c lam : Nat} (B : Fin m → Fin m → Int)
    (hGram : ∀ i j : Fin m,
      sumFin (R := Int) m (fun t => B t i * B t j) = (if i = j then (c : Int) else 0) + (lam : Int))
    (R : Type) [OrdDom R] (y : Fin m → R) :
    le (mul (ofNat c) (sumSq m y))
       (sumSq m (matVec (fun i j => ofInt (B i j)) y)) := by
  have hgramR : ∀ i j : Fin m,
      sumFin (R := R) m (fun t => mul (ofInt (B t i)) (ofInt (B t j))) =
      add (if i = j then ofNat c else zero) (ofNat lam) := by
    intro i j
    have hmap : ∀ (k : Nat) (f : Fin k → Int),
        sumFin (R := R) k (fun a => ofInt (f a)) = ofInt (sumFin (R := Int) k f) := by
      intro k f
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [sumFin]; rw [ih (fun a => f a.castSucc)]; exact (ofInt_add _ _).symm
    calc
      sumFin (R := R) m (fun t => mul (ofInt (B t i)) (ofInt (B t j)))
        = sumFin (R := R) m (fun t => ofInt (B t i * B t j)) := by
          apply sumFin_congr; intro t; exact (ofInt_mul _ _).symm
      _ = ofInt (sumFin (R := Int) m (fun t => B t i * B t j)) := hmap m _
      _ = ofInt ((if i = j then (c : Int) else 0) + (lam : Int)) := by rw [hGram i j]
      _ = add (if i = j then ofNat c else zero) (ofNat lam) := by
          rw [ofInt_add, ofInt_ofNat]
          congr 1; by_cases h : i = j <;> simp [h, ofInt_ofNat, ofInt_zero]
  have hid : sumSq m (matVec (fun i j => ofInt (B i j)) y) =
      add (mul (ofNat c) (sumSq m y))
          (mul (ofNat lam) (mul (sumFin m y) (sumFin m y))) := by
    unfold sumSq dotFin matVec
    calc
      sumFin m (fun t => mul (sumFin m (fun i => mul (ofInt (B t i)) (y i)))
                             (sumFin m (fun j => mul (ofInt (B t j)) (y j))))
        = sumFin m (fun t => sumFin m (fun i => sumFin m (fun j =>
            mul (mul (ofInt (B t i)) (y i)) (mul (ofInt (B t j)) (y j))))) := by
          apply sumFin_congr; intro t
          rw [← sumFin_mul_right]; apply sumFin_congr; intro i; rw [← sumFin_mul_left]
      _ = sumFin m (fun i => sumFin m (fun j =>
            mul (mul (y i) (y j)) (sumFin m (fun t => mul (ofInt (B t i)) (ofInt (B t j)))))) := by
          rw [sumFin_comm]; apply sumFin_congr; intro i
          rw [sumFin_comm]; apply sumFin_congr; intro j
          rw [← sumFin_mul_left]; apply sumFin_congr; intro t
          rw [mul_assoc (ofInt (B t i)) (y i) _, ← mul_assoc (y i) (ofInt (B t j)) (y j),
              mul_comm (y i) (ofInt (B t j)), mul_assoc (ofInt (B t j)) (y i) (y j),
              ← mul_assoc (ofInt (B t i)) (ofInt (B t j)) _,
              mul_comm (mul (ofInt (B t i)) (ofInt (B t j))) (mul (y i) (y j))]
      _ = sumFin m (fun i => sumFin m (fun j =>
            add (mul (mul (y i) (y j)) (if i = j then ofNat c else zero))
                (mul (mul (y i) (y j)) (ofNat lam)))) := by
          apply sumFin_congr; intro i; apply sumFin_congr; intro j
          rw [hgramR i j, left_distrib]
      _ = add (sumFin m (fun i => sumFin m (fun j => mul (mul (y i) (y j)) (if i = j then ofNat c else zero))))
              (sumFin m (fun i => sumFin m (fun j => mul (mul (y i) (y j)) (ofNat lam)))) := by
          rw [← sumFin_add]; apply sumFin_congr; intro i; rw [← sumFin_add]
      _ = add (mul (ofNat c) (sumFin m (fun i => mul (y i) (y i))))
              (mul (ofNat lam) (mul (sumFin m y) (sumFin m y))) := by
          congr 1
          · rw [← sumFin_mul_left]
            apply sumFin_congr; intro i
            have hcongr : sumFin m (fun j => mul (mul (y i) (y j)) (if i = j then ofNat c else zero)) =
                sumFin m (fun j => if i = j then mul (ofNat c) (mul (y i) (y i)) else zero) := by
              apply sumFin_congr; intro j
              by_cases h : i = j
              · subst h; simp [mul_comm]
              · simp [h, mul_zero]
            rw [hcongr, sumFin_single_left]
          · have hprod : mul (sumFin m y) (sumFin m y) =
                sumFin m (fun i => sumFin m (fun j => mul (y i) (y j))) := by
              rw [← sumFin_mul_right]; apply sumFin_congr; intro i; rw [← sumFin_mul_left]
            rw [hprod, ← sumFin_mul_left]
            apply sumFin_congr; intro i
            rw [← sumFin_mul_left]
            apply sumFin_congr; intro j; exact mul_comm _ _
  rw [hid]
  have hnn : le zero (mul (ofNat (R := R) lam) (mul (sumFin m y) (sumFin m y))) :=
    mul_nonneg _ _ (ofNat_nonneg lam) (sq_nonneg _)
  have h1 := add_le_add_left zero _ (mul (ofNat c) (sumSq m y)) hnn
  rw [add_zero] at h1
  exact h1

/-- Spanning-subgraph monotonicity: adding edges never decreases induced degrees. -/
theorem degIn_mono_adj {N : Nat} {adj1 adj2 : Fin N → Fin N → Bool}
    (hSub : ∀ u w, adj1 u w = true → adj2 u w = true)
    (S : Fin N → Bool) (u : Fin N) :
    degIn N adj1 S u ≤ degIn N adj2 S u := by
  unfold degIn
  apply cardBool_mono; intro w hw
  cases hSw : S w <;> cases h1 : adj1 u w <;> simp_all

/-! ### FAMILY 1: Sylvester-Hadamard Bipartite Powers `K_{2^k, 2^k}^{square n}` & Hamming `H(n, 2^{k+1})` -/

private theorem sub_pow_lt' {k : Nat} (u : Fin (2 ^ (k + 1))) (hu : ¬ u.val < 2 ^ k) :
    u.val - 2 ^ k < 2 ^ k := by
  have h1 := u.isLt; have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k; omega

/-- Inductive Sylvester-Hadamard matrix `H_k` of order `2^k`:
    `H_0 = (1)`, `H_{k+1} = [[H_k, H_k], [H_k, -H_k]]`. -/
def sylvesterH : (k : Nat) → Fin (2 ^ k) → Fin (2 ^ k) → Int
  | 0, _, _ => 1
  | k + 1, u, w =>
    if hu : u.val < 2 ^ k then
      if hw : w.val < 2 ^ k then sylvesterH k ⟨u.val, hu⟩ ⟨w.val, hw⟩
      else sylvesterH k ⟨u.val, hu⟩ ⟨w.val - 2 ^ k, sub_pow_lt' w hw⟩
    else
      if hw : w.val < 2 ^ k then sylvesterH k ⟨u.val - 2 ^ k, sub_pow_lt' u hu⟩ ⟨w.val, hw⟩
      else -(sylvesterH k ⟨u.val - 2 ^ k, sub_pow_lt' u hu⟩ ⟨w.val - 2 ^ k, sub_pow_lt' w hw⟩)

theorem sylvesterH_sym (k : Nat) (u w : Fin (2 ^ k)) : sylvesterH k u w = sylvesterH k w u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sylvesterH
    by_cases hu : u.val < 2 ^ k <;> by_cases hw : w.val < 2 ^ k <;> simp [hu, hw, ih]

theorem sylvesterH_bound (k : Nat) (u w : Fin (2 ^ k)) :
    -1 ≤ sylvesterH k u w ∧ sylvesterH k u w ≤ 1 := by
  induction k with
  | zero => unfold sylvesterH; exact ⟨by decide, by decide⟩
  | succ k ih =>
    unfold sylvesterH
    by_cases hu : u.val < 2 ^ k <;> by_cases hw : w.val < 2 ^ k
    · simp only [hu, hw, ↓reduceDIte]; exact ih _ _
    · simp only [hu, hw, ↓reduceDIte]; exact ih _ _
    · simp only [hu, hw, ↓reduceDIte]; exact ih _ _
    · simp only [hu, hw, ↓reduceDIte]
      have ⟨h1, h2⟩ := ih ⟨u.val - 2 ^ k, sub_pow_lt' u hu⟩ ⟨w.val - 2 ^ k, sub_pow_lt' w hw⟩
      exact ⟨by omega, by omega⟩

/-- Sylvester-Hadamard Orthogonality for ALL `k : Nat`: `H_k^T * H_k = 2^k * I_{2^k}`! -/
theorem sylvesterH_sq (k : Nat) (u w : Fin (2 ^ k)) :
    sumFin (R := Int) (2 ^ k) (fun t => sylvesterH k t u * sylvesterH k t w) =
    if u = w then ((2 ^ k : Nat) : Int) else 0 := by
  induction k with
  | zero =>
    have hu : u = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hw : w = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hu; subst hw; rfl
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [sumFin_cast h2, sumFin_add_split (2 ^ k) (2 ^ k)]
    change sumFin (R := Int) (2 ^ k) (fun t => sylvesterH (k + 1) ⟨t.val, by omega⟩ u * sylvesterH (k + 1) ⟨t.val, by omega⟩ w) +
      sumFin (R := Int) (2 ^ k) (fun t => sylvesterH (k + 1) ⟨2 ^ k + t.val, by omega⟩ u * sylvesterH (k + 1) ⟨2 ^ k + t.val, by omega⟩ w) = _
    by_cases hu : u.val < 2 ^ k <;> by_cases hw : w.val < 2 ^ k
    · let u' : Fin (2 ^ k) := ⟨u.val, hu⟩
      let w' : Fin (2 ^ k) := ⟨w.val, hw⟩
      have hL : sumFin (R := Int) (2 ^ k) (fun t => sylvesterH (k + 1) ⟨t.val, by omega⟩ u * sylvesterH (k + 1) ⟨t.val, by omega⟩ w) =
          if u' = w' then ((2 ^ k : Nat) : Int) else 0 := by
        rw [← ih u' w']; apply sumFin_congr; intro t
        simp only [sylvesterH, t.isLt, hu, hw, ↓reduceDIte]; rfl
      have hR : sumFin (R := Int) (2 ^ k) (fun t => sylvesterH (k + 1) ⟨2 ^ k + t.val, by omega⟩ u * sylvesterH (k + 1) ⟨2 ^ k + t.val, by omega⟩ w) =
          if u' = w' then ((2 ^ k : Nat) : Int) else 0 := by
        rw [← ih u' w']; apply sumFin_congr; intro t
        have hnot : ¬ (2 ^ k + t.val) < 2 ^ k := by omega
        simp only [sylvesterH, hnot, hu, hw, ↓reduceDIte]
        have hsub : (⟨2 ^ k + t.val - 2 ^ k, sub_pow_lt' ⟨2 ^ k + t.val, by omega⟩ hnot⟩ : Fin (2 ^ k)) = t :=
          Fin.ext (by dsimp; omega)
        rw [hsub]
      rw [hL, hR]
      by_cases h : u = w
      · have h' : u' = w' := Fin.ext (congrArg (fun x : Fin (2 ^ (k + 1)) => x.val) h)
        simp only [eq_true h', ↓reduceIte, Nat.pow_succ, Int.natCast_mul]; omega
      · have h' : u' ≠ w' := fun e => h (Fin.ext (congrArg (fun x : Fin (2 ^ k) => x.val) e))
        simp [h, h']
    · let u' : Fin (2 ^ k) := ⟨u.val, hu⟩
      let w' : Fin (2 ^ k) := ⟨w.val - 2 ^ k, sub_pow_lt' w hw⟩
      have hL : sumFin (R := Int) (2 ^ k) (fun t => sylvesterH (k + 1) ⟨t.val, by omega⟩ u * sylvesterH (k + 1) ⟨t.val, by omega⟩ w) =
          if u' = w' then ((2 ^ k : Nat) : Int) else 0 := by
        rw [← ih u' w']; apply sumFin_congr; intro t
        simp only [sylvesterH, t.isLt, hu, hw, ↓reduceDIte]; rfl
      have hR : sumFin (R := Int) (2 ^ k) (fun t => sylvesterH (k + 1) ⟨2 ^ k + t.val, by omega⟩ u * sylvesterH (k + 1) ⟨2 ^ k + t.val, by omega⟩ w) =
          -(if u' = w' then ((2 ^ k : Nat) : Int) else 0) := by
        rw [← ih u' w', ← sumFinInt_neg]; apply sumFin_congr; intro t
        have hnot : ¬ (2 ^ k + t.val) < 2 ^ k := by omega
        simp only [sylvesterH, hnot, hu, hw, ↓reduceDIte, Int.mul_neg]
        have hsub : (⟨2 ^ k + t.val - 2 ^ k, sub_pow_lt' ⟨2 ^ k + t.val, by omega⟩ hnot⟩ : Fin (2 ^ k)) = t :=
          Fin.ext (by dsimp; omega)
        rw [hsub]
      have hne : u ≠ w := fun e => hw (e ▸ hu)
      rw [hL, hR, ite_eq_right (fun h => absurd h hne)]; omega
    · let u' : Fin (2 ^ k) := ⟨u.val - 2 ^ k, sub_pow_lt' u hu⟩
      let w' : Fin (2 ^ k) := ⟨w.val, hw⟩
      have hL : sumFin (R := Int) (2 ^ k) (fun t => sylvesterH (k + 1) ⟨t.val, by omega⟩ u * sylvesterH (k + 1) ⟨t.val, by omega⟩ w) =
          if u' = w' then ((2 ^ k : Nat) : Int) else 0 := by
        rw [← ih u' w']; apply sumFin_congr; intro t
        simp only [sylvesterH, t.isLt, hu, hw, ↓reduceDIte]; rfl
      have hR : sumFin (R := Int) (2 ^ k) (fun t => sylvesterH (k + 1) ⟨2 ^ k + t.val, by omega⟩ u * sylvesterH (k + 1) ⟨2 ^ k + t.val, by omega⟩ w) =
          -(if u' = w' then ((2 ^ k : Nat) : Int) else 0) := by
        rw [← ih u' w', ← sumFinInt_neg]; apply sumFin_congr; intro t
        have hnot : ¬ (2 ^ k + t.val) < 2 ^ k := by omega
        simp only [sylvesterH, hnot, hu, hw, ↓reduceDIte, Int.neg_mul]
        have hsub : (⟨2 ^ k + t.val - 2 ^ k, sub_pow_lt' ⟨2 ^ k + t.val, by omega⟩ hnot⟩ : Fin (2 ^ k)) = t :=
          Fin.ext (by dsimp; omega)
        rw [hsub]
      have hne : u ≠ w := fun e => hu (e ▸ hw)
      rw [hL, hR, ite_eq_right (fun h => absurd h hne)]; omega
    · let u' : Fin (2 ^ k) := ⟨u.val - 2 ^ k, sub_pow_lt' u hu⟩
      let w' : Fin (2 ^ k) := ⟨w.val - 2 ^ k, sub_pow_lt' w hw⟩
      have hL : sumFin (R := Int) (2 ^ k) (fun t => sylvesterH (k + 1) ⟨t.val, by omega⟩ u * sylvesterH (k + 1) ⟨t.val, by omega⟩ w) =
          if u' = w' then ((2 ^ k : Nat) : Int) else 0 := by
        rw [← ih u' w']; apply sumFin_congr; intro t
        simp only [sylvesterH, t.isLt, hu, hw, ↓reduceDIte]; rfl
      have hR : sumFin (R := Int) (2 ^ k) (fun t => sylvesterH (k + 1) ⟨2 ^ k + t.val, by omega⟩ u * sylvesterH (k + 1) ⟨2 ^ k + t.val, by omega⟩ w) =
          if u' = w' then ((2 ^ k : Nat) : Int) else 0 := by
        rw [← ih u' w']; apply sumFin_congr; intro t
        have hnot : ¬ (2 ^ k + t.val) < 2 ^ k := by omega
        simp only [sylvesterH, hnot, hu, hw, ↓reduceDIte, Int.neg_mul_neg]
        have hsub : (⟨2 ^ k + t.val - 2 ^ k, sub_pow_lt' ⟨2 ^ k + t.val, by omega⟩ hnot⟩ : Fin (2 ^ k)) = t :=
          Fin.ext (by dsimp; omega)
        rw [hsub]
      rw [hL, hR]
      by_cases h : u = w
      · have h' : u' = w' := Fin.ext (by
          have := congrArg (fun x : Fin (2 ^ (k + 1)) => x.val) h; dsimp [u', w']; omega)
        simp only [eq_true h', ↓reduceIte, Nat.pow_succ, Int.natCast_mul]; omega
      · have h' : u' ≠ w' := fun e => h (Fin.ext (by
          have := congrArg (fun x : Fin (2 ^ k) => x.val) e; dsimp [u', w'] at this; omega))
        simp [h, h']

/-- Complete bipartite graph `K_{2^k, 2^k}` with Sylvester-Hadamard signing (`c = 2^k`). -/
def sylvesterBipGraph (k : Nat) : BipartiteSignedGraph :=
  bipartiteBlockGraph (2 ^ k) (2 ^ k) (fun _ _ => true) (sylvesterH k)
    (fun _ _ h => absurd h.symm Bool.false_ne_true)
    (sylvesterH_bound k)
    (fun R instR y => block_energy_of_gram (lam := 0) (sylvesterH k)
      (fun i j => by rw [sylvesterH_sq k i j]; omega) R y)
    (fun R instR y => block_energy_of_gram (lam := 0) (fun i j => sylvesterH k j i)
      (fun i j => by
        have hcongr : sumFin (R := Int) (2 ^ k) (fun t => sylvesterH k i t * sylvesterH k j t) =
            sumFin (R := Int) (2 ^ k) (fun t => sylvesterH k t i * sylvesterH k t j) := by
          apply sumFin_congr; intro t; rw [sylvesterH_sym k i t, sylvesterH_sym k j t]
        rw [hcongr, sylvesterH_sq k i j]; omega) R y)

/-- UNIVERSAL THEOREM (FAMILY 1 — SYLVESTER-HADAMARD BIPARTITE POWERS, ALL `k`, ALL `n`):
    For EVERY `k : Nat`, EVERY `n >= 1`, and EVERY subset `S subseteq V(K_{2^k, 2^k}^{square n})`
    containing strictly more than half of the `(2^{k+1})^n` vertices, there exists `u in S` with:
      `deg_{K_{2^k, 2^k}^{square n}[S]}(u)^2 >= 2^k * n`! -/
theorem sylvester_bipartite_power_interlacing (k n : Nat) (hn : 0 < n)
    (S : Fin ((sylvesterBipGraph k).pow n).N → Bool)
    (hHalf : ((sylvesterBipGraph k).pow n).N < 2 * cardBool ((sylvesterBipGraph k).pow n).N S) :
    ∃ u : Fin ((sylvesterBipGraph k).pow n).N,
      S u = true ∧ 2 ^ k * n ≤
        degIn ((sylvesterBipGraph k).pow n).N ((sylvesterBipGraph k).pow n).adj S u *
        degIn ((sylvesterBipGraph k).pow n).N ((sylvesterBipGraph k).pow n).adj S u :=
  BipartiteSignedGraph.bipartite_clifford_power_interlacing
    (sylvesterBipGraph k) bipartiteBlockGraph_balanced n hn S hHalf

/-! ### FAMILY 2: Symmetric `(M, k, lam)`-Design & Projective Plane Incidence Powers `Inc(D)^{square n}` -/

/-- Incidence graph of ANY symmetric `(M, k, lam)`-design with `0-1` incidence matrix `B`
    satisfying `B^T B = (k - lam) I + lam J` and `B B^T = (k - lam) I + lam J`. -/
def symmetricDesignGraph (M k lam : Nat) (B : Fin M → Fin M → Bool)
    (hCol : ∀ i j : Fin M,
      sumFin (R := Int) M (fun t => (if B t i then (1 : Int) else 0) * (if B t j then 1 else 0)) =
      (if i = j then ((k - lam : Nat) : Int) else 0) + (lam : Int))
    (hRow : ∀ i j : Fin M,
      sumFin (R := Int) M (fun t => (if B i t then (1 : Int) else 0) * (if B j t then 1 else 0)) =
      (if i = j then ((k - lam : Nat) : Int) else 0) + (lam : Int)) :
    BipartiteSignedGraph :=
  bipartiteBlockGraph M (k - lam) B (fun i j => if B i j then 1 else 0)
    (fun i j h => by simp [h])
    (fun i j => by cases B i j <;> simp)
    (fun R instR y => block_energy_of_gram (lam := lam) (fun i j => if B i j then 1 else 0) hCol R y)
    (fun R instR y => block_energy_of_gram (lam := lam) (fun i j => if B j i then 1 else 0) hRow R y)

/-- UNIVERSAL THEOREM (FAMILY 2 — SYMMETRIC DESIGN & PROJECTIVE PLANE POWERS, ALL `n >= 1`):
    For ANY symmetric `(M, k, lam)`-design `D` (including EVERY projective plane `PG(2, q)`
    with `M = q^2 + q + 1, k = q + 1, lam = 1, k - lam = q`!) and ALL `n >= 1`,
    every subset `S subseteq V(Inc(D)^{square n})` with `|S| > (2M)^n / 2` satisfies:
      `exists u in S, deg_{Inc(D)^{square n}[S]}(u)^2 >= (k - lam) * n`! -/
theorem symmetric_design_power_interlacing (M k lam : Nat) (B : Fin M → Fin M → Bool)
    (hCol hRow) (n : Nat) (hn : 0 < n)
    (S : Fin ((symmetricDesignGraph M k lam B hCol hRow).pow n).N → Bool)
    (hHalf : ((symmetricDesignGraph M k lam B hCol hRow).pow n).N <
      2 * cardBool ((symmetricDesignGraph M k lam B hCol hRow).pow n).N S) :
    ∃ u : Fin ((symmetricDesignGraph M k lam B hCol hRow).pow n).N,
      S u = true ∧ (k - lam) * n ≤
        degIn ((symmetricDesignGraph M k lam B hCol hRow).pow n).N
              ((symmetricDesignGraph M k lam B hCol hRow).pow n).adj S u *
        degIn ((symmetricDesignGraph M k lam B hCol hRow).pow n).N
              ((symmetricDesignGraph M k lam B hCol hRow).pow n).adj S u :=
  BipartiteSignedGraph.bipartite_clifford_power_interlacing
    (symmetricDesignGraph M k lam B hCol hRow) bipartiteBlockGraph_balanced n hn S hHalf

/-- Concrete instantiation 2A: `C_6 = Inc(PG(2, 1))`, the `(3, 2, 1)`-design (`c = 1`, `6` vertices). -/
def c6DesignB (i j : Fin 3) : Bool := i.val != j.val

theorem c6Design_col (i j : Fin 3) :
    sumFin (R := Int) 3 (fun t => (if c6DesignB t i then (1 : Int) else 0) * (if c6DesignB t j then 1 else 0)) =
    (if i = j then ((2 - 1 : Nat) : Int) else 0) + (1 : Int) := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl

theorem c6Design_row (i j : Fin 3) :
    sumFin (R := Int) 3 (fun t => (if c6DesignB i t then (1 : Int) else 0) * (if c6DesignB j t then 1 else 0)) =
    (if i = j then ((2 - 1 : Nat) : Int) else 0) + (1 : Int) := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl

def C6Graph : BipartiteSignedGraph := symmetricDesignGraph 3 2 1 c6DesignB c6Design_col c6Design_row

/-- COROLLARY 2A (`C_6^{square n}` for ALL `n >= 1`):
    Every `S subseteq V(C_6^{square n})` with `|S| > 6^n / 2` has `Delta(C_6^{square n}[S])^2 >= n`! -/
theorem C6_power_interlacing (n : Nat) (hn : 0 < n) (S : Fin (C6Graph.pow n).N → Bool)
    (hHalf : (C6Graph.pow n).N < 2 * cardBool (C6Graph.pow n).N S) :
    ∃ u : Fin (C6Graph.pow n).N,
      S u = true ∧ n ≤ degIn (C6Graph.pow n).N (C6Graph.pow n).adj S u *
                       degIn (C6Graph.pow n).N (C6Graph.pow n).adj S u := by
  unfold C6Graph at S hHalf ⊢
  rcases symmetric_design_power_interlacing 3 2 1 c6DesignB c6Design_col c6Design_row n hn S hHalf
    with ⟨u, hu, hdeg⟩
  exact ⟨u, hu, by simpa using hdeg⟩

/-- Concrete instantiation 2B: Fano plane `PG(2, 2)` / Heawood graph (`(7, 3, 1)`-design, `c = 2`, `14` vertices).
    Circulant difference set `{0, 1, 3} mod 7`. -/
def fanoDesignB (i j : Fin 7) : Bool :=
  let d := (j.val + 7 - i.val) % 7
  d == 0 || d == 1 || d == 3

private theorem checkAllFin {m : Nat} (P : Fin m → Fin m → Prop) [∀ i j, Decidable (P i j)] :
    (∀ i j : Fin m, P i j) ↔
      (cardBool (m * m) (fun idx =>
        if h : 0 < m then
          let i : Fin m := ⟨idx.val / m, nat_div_lt_of_lt_mul idx.isLt⟩
          let j : Fin m := ⟨idx.val % m, Nat.mod_lt idx.val h⟩
          !(decide (P i j))
        else false) = 0) := by
  constructor
  · intro hAll
    have hcongr : cardBool (m * m) (fun idx =>
        if h : 0 < m then
          let i : Fin m := ⟨idx.val / m, nat_div_lt_of_lt_mul idx.isLt⟩
          let j : Fin m := ⟨idx.val % m, Nat.mod_lt idx.val h⟩
          !(decide (P i j))
        else false) = cardBool (m * m) (fun _ => false) := by
      apply cardBool_congr; intro idx
      by_cases hm : 0 < m
      · simp only [hm, ↓reduceDIte]
        have hp := hAll ⟨idx.val / m, nat_div_lt_of_lt_mul idx.isLt⟩
                        ⟨idx.val % m, Nat.mod_lt idx.val hm⟩
        simp [hp]
      · simp [hm]
    rw [hcongr]
    clear hcongr hAll
    induction (m * m) with
    | zero => rfl
    | succ k ih => simp [cardBool, ih]
  · intro h0 i j
    let p : Fin (m * m) → Bool := fun idx =>
      if h : 0 < m then
        let i' : Fin m := ⟨idx.val / m, nat_div_lt_of_lt_mul idx.isLt⟩
        let j' : Fin m := ⟨idx.val % m, Nat.mod_lt idx.val h⟩
        !(decide (P i' j'))
      else false
    have hp0 : cardBool (m * m) p = 0 := h0
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    by_cases hp : P i j
    · exact hp
    · let idx := pairIdx i j
      have htrue : p idx = true := by
        dsimp only [p]
        simp only [hm, ↓reduceDIte]
        have hi' : (⟨idx.val / m, nat_div_lt_of_lt_mul idx.isLt⟩ : Fin m) = i :=
          Fin.ext (BipartiteSignedGraph.pairIdx_div i j)
        have hj' : (⟨idx.val % m, Nat.mod_lt idx.val hm⟩ : Fin m) = j :=
          Fin.ext (BipartiteSignedGraph.pairIdx_mod i j)
        rw [hi', hj']; simp [hp]
      rcases enumTrue_surj (m * m) p idx htrue with ⟨k, _⟩
      have := k.isLt; omega

theorem fanoDesign_col (i j : Fin 7) :
    sumFin (R := Int) 7 (fun t => (if fanoDesignB t i then (1 : Int) else 0) * (if fanoDesignB t j then 1 else 0)) =
    (if i = j then ((3 - 1 : Nat) : Int) else 0) + (1 : Int) := by
  revert i j
  rw [checkAllFin]
  decide

theorem fanoDesign_row (i j : Fin 7) :
    sumFin (R := Int) 7 (fun t => (if fanoDesignB i t then (1 : Int) else 0) * (if fanoDesignB j t then 1 else 0)) =
    (if i = j then ((3 - 1 : Nat) : Int) else 0) + (1 : Int) := by
  revert i j
  rw [checkAllFin]
  decide

def HeawoodGraph : BipartiteSignedGraph :=
  symmetricDesignGraph 7 3 1 fanoDesignB fanoDesign_col fanoDesign_row

/-- COROLLARY 2B (Fano/Heawood Powers `Inc(PG(2, 2))^{square n}` for ALL `n >= 1`):
    Every `S subseteq V(Inc(PG(2, 2))^{square n})` with `|S| > 14^n / 2` satisfies
    `Delta(Inc(PG(2, 2))^{square n}[S])^2 >= 2 * n`! -/
theorem fano_heawood_power_interlacing (n : Nat) (hn : 0 < n) (S : Fin (HeawoodGraph.pow n).N → Bool)
    (hHalf : (HeawoodGraph.pow n).N < 2 * cardBool (HeawoodGraph.pow n).N S) :
    ∃ u : Fin (HeawoodGraph.pow n).N,
      S u = true ∧ 2 * n ≤ degIn (HeawoodGraph.pow n).N (HeawoodGraph.pow n).adj S u *
                           degIn (HeawoodGraph.pow n).N (HeawoodGraph.pow n).adj S u :=
  symmetric_design_power_interlacing 7 3 1 fanoDesignB fanoDesign_col fanoDesign_row n hn S hHalf

/-! ### FAMILY 3: Conference & Skew-Conference Crown Graph Powers `(S_q^0)^{square n}` -/

/-- Crown graph `S_q^0 = K_{q, q} \ M_q` (`2q` vertices, `(q - 1)`-regular bipartite)
    equipped with ANY order-`q` conference OR skew-conference matrix `C`
    (`diag = 0`, off-diag in `{-1, +1}`, `C^T C = C C^T = (q - 1) I_q`)! -/
def conferenceCrownGraph (q : Nat) (C : Fin q → Fin q → Int)
    (hDiag : ∀ i, C i i = 0)
    (hBound : ∀ i j, -1 ≤ C i j ∧ C i j ≤ 1)
    (hCol : ∀ i j : Fin q,
      sumFin (R := Int) q (fun t => C t i * C t j) = if i = j then ((q - 1 : Nat) : Int) else 0)
    (hRow : ∀ i j : Fin q,
      sumFin (R := Int) q (fun t => C i t * C j t) = if i = j then ((q - 1 : Nat) : Int) else 0) :
    BipartiteSignedGraph :=
  bipartiteBlockGraph q (q - 1) (fun i j => i.val != j.val) C
    (fun i j h => by
      have heq : i = j := Fin.ext (by
        by_cases e : i.val = j.val
        · exact e
        · simp [bne, beq_eq_false_iff_ne.mpr e] at h)
      rw [heq]; exact hDiag j)
    hBound
    (fun R instR y => block_energy_of_gram (lam := 0) C (fun i j => by rw [hCol i j]; omega) R y)
    (fun R instR y => block_energy_of_gram (lam := 0) (fun i j => C j i) (fun i j => by rw [hRow i j]; omega) R y)

/-- UNIVERSAL THEOREM (FAMILY 3 — CONFERENCE & SKEW-CONFERENCE CROWN POWERS, ALL `n >= 1`):
    For ANY order-`q` conference (symmetric, `q = 2 mod 4`) OR skew-conference
    (skew-symmetric, `q = 0 mod 4`) matrix `C` and ALL `n >= 1`,
    every subset `S subseteq V((S_q^0)^{square n})` with `|S| > (2q)^n / 2` satisfies:
      `exists u in S, deg_{(S_q^0)^{square n}[S]}(u)^2 >= (q - 1) * n`! -/
theorem conference_crown_power_interlacing (q : Nat) (C : Fin q → Fin q → Int)
    (hDiag hBound hCol hRow) (n : Nat) (hn : 0 < n)
    (S : Fin ((conferenceCrownGraph q C hDiag hBound hCol hRow).pow n).N → Bool)
    (hHalf : ((conferenceCrownGraph q C hDiag hBound hCol hRow).pow n).N <
      2 * cardBool ((conferenceCrownGraph q C hDiag hBound hCol hRow).pow n).N S) :
    ∃ u : Fin ((conferenceCrownGraph q C hDiag hBound hCol hRow).pow n).N,
      S u = true ∧ (q - 1) * n ≤
        degIn ((conferenceCrownGraph q C hDiag hBound hCol hRow).pow n).N
              ((conferenceCrownGraph q C hDiag hBound hCol hRow).pow n).adj S u *
        degIn ((conferenceCrownGraph q C hDiag hBound hCol hRow).pow n).N
              ((conferenceCrownGraph q C hDiag hBound hCol hRow).pow n).adj S u :=
  BipartiteSignedGraph.bipartite_clifford_power_interlacing
    (conferenceCrownGraph q C hDiag hBound hCol hRow) bipartiteBlockGraph_balanced n hn S hHalf

/-- Concrete instantiation 3A: Symmetric Paley conference matrix `C_6` (`C_6^2 = 5 I_6`),
    giving Crown graph `S_6^0` (12 vertices, 5-regular, `c = 5`). -/
def confMat6 (i j : Fin 6) : Int :=
  if i.val = j.val then 0
  else if i.val = 0 || j.val = 0 then 1
  else
    let d := (j.val - 1 + 5 - (i.val - 1)) % 5
    if d = 1 || d = 4 then 1 else -1

theorem confMat6_diag (i : Fin 6) : confMat6 i i = 0 := by unfold confMat6; simp
theorem confMat6_bound (i j : Fin 6) : -1 ≤ confMat6 i j ∧ confMat6 i j ≤ 1 := by
  revert i j; rw [checkAllFin]; decide
theorem confMat6_col (i j : Fin 6) :
    sumFin (R := Int) 6 (fun t => confMat6 t i * confMat6 t j) = if i = j then ((6 - 1 : Nat) : Int) else 0 := by
  revert i j; rw [checkAllFin]; decide
theorem confMat6_row (i j : Fin 6) :
    sumFin (R := Int) 6 (fun t => confMat6 i t * confMat6 j t) = if i = j then ((6 - 1 : Nat) : Int) else 0 := by
  revert i j; rw [checkAllFin]; decide

def Crown6Graph : BipartiteSignedGraph :=
  conferenceCrownGraph 6 confMat6 confMat6_diag confMat6_bound confMat6_col confMat6_row

/-- COROLLARY 3A (`(S_6^0)^{square n}` for ALL `n >= 1`):
    Every `S subseteq V((S_6^0)^{square n})` with `|S| > 12^n / 2` has `Delta^2 >= 5 * n`! -/
theorem crown6_power_interlacing (n : Nat) (hn : 0 < n) (S : Fin (Crown6Graph.pow n).N → Bool)
    (hHalf : (Crown6Graph.pow n).N < 2 * cardBool (Crown6Graph.pow n).N S) :
    ∃ u : Fin (Crown6Graph.pow n).N,
      S u = true ∧ 5 * n ≤ degIn (Crown6Graph.pow n).N (Crown6Graph.pow n).adj S u *
                           degIn (Crown6Graph.pow n).N (Crown6Graph.pow n).adj S u :=
  conference_crown_power_interlacing 6 confMat6 confMat6_diag confMat6_bound confMat6_col confMat6_row n hn S hHalf

/-- Concrete instantiation 3B: Skew-conference Paley matrix `S_8` (`S_8^T S_8 = 7 I_8`),
    giving Crown graph `S_8^0` (16 vertices, 7-regular, `c = 7`). -/
def skewConfMat8 (i j : Fin 8) : Int :=
  if i.val = j.val then 0
  else if i.val = 0 then 1
  else if j.val = 0 then -1
  else
    let d := (j.val - 1 + 7 - (i.val - 1)) % 7
    if d = 1 || d = 2 || d = 4 then 1 else -1

theorem skewConfMat8_diag (i : Fin 8) : skewConfMat8 i i = 0 := by unfold skewConfMat8; simp
theorem skewConfMat8_bound (i j : Fin 8) : -1 ≤ skewConfMat8 i j ∧ skewConfMat8 i j ≤ 1 := by
  revert i j; rw [checkAllFin]; decide
theorem skewConfMat8_col (i j : Fin 8) :
    sumFin (R := Int) 8 (fun t => skewConfMat8 t i * skewConfMat8 t j) = if i = j then ((8 - 1 : Nat) : Int) else 0 := by
  revert i j; rw [checkAllFin]; decide
theorem skewConfMat8_row (i j : Fin 8) :
    sumFin (R := Int) 8 (fun t => skewConfMat8 i t * skewConfMat8 j t) = if i = j then ((8 - 1 : Nat) : Int) else 0 := by
  revert i j; rw [checkAllFin]; decide

def Crown8Graph : BipartiteSignedGraph :=
  conferenceCrownGraph 8 skewConfMat8 skewConfMat8_diag skewConfMat8_bound skewConfMat8_col skewConfMat8_row

/-- COROLLARY 3B (`(S_8^0)^{square n}` for ALL `n >= 1`):
    Every `S subseteq V((S_8^0)^{square n})` with `|S| > 16^n / 2` has `Delta^2 >= 7 * n`! -/
theorem crown8_power_interlacing (n : Nat) (hn : 0 < n) (S : Fin (Crown8Graph.pow n).N → Bool)
    (hHalf : (Crown8Graph.pow n).N < 2 * cardBool (Crown8Graph.pow n).N S) :
    ∃ u : Fin (Crown8Graph.pow n).N,
      S u = true ∧ 7 * n ≤ degIn (Crown8Graph.pow n).N (Crown8Graph.pow n).adj S u *
                           degIn (Crown8Graph.pow n).N (Crown8Graph.pow n).adj S u :=
  conference_crown_power_interlacing 8 skewConfMat8 skewConfMat8_diag skewConfMat8_bound
    skewConfMat8_col skewConfMat8_row n hn S hHalf

/-! ### FAMILY 4: Universal Hamming Graph `H(n, q)` Hoffman-Delsarte Theorem (`forall n, forall q >= 2`) -/

/-- Adjacency of complete graph `K_q`. -/
def completeAdj (q : Nat) (u w : Fin q) : Bool := u.val != w.val

/-- Inductive adjacency of the Hamming graph `H(n, q) = K_q^{square n}` on `Fin (q^n)`. -/
def hammingGraphAdj : (n q : Nat) → Fin (q ^ n) → Fin (q ^ n) → Bool
  | 0, _, _, _ => false
  | n + 1, q, u, w =>
    BipartiteSignedGraph.prodAdj (hammingGraphAdj n q) (completeAdj q)
      ⟨u.val, Nat.pow_succ q n ▸ u.isLt⟩ ⟨w.val, Nat.pow_succ q n ▸ w.isLt⟩

theorem hammingGraphAdj_sym (n q : Nat) (u w : Fin (q ^ n)) :
    hammingGraphAdj n q u w = hammingGraphAdj n q w u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold hammingGraphAdj BipartiteSignedGraph.prodAdj
    split
    · rename_i hq
      have hcomp : ∀ a b : Fin q, completeAdj q a b = completeAdj q b a := fun a b => by
        unfold completeAdj bne; rw [nat_beq_comm]
      rw [ih, hcomp, nat_beq_comm (u.val % q), nat_beq_comm (u.val / q)]
    · rfl

theorem hammingGraphAdj_reg (n q : Nat) (hq : 0 < q) (u : Fin (q ^ n)) :
    cardBool (q ^ n) (fun w => hammingGraphAdj n q u w) = n * (q - 1) := by
  induction n with
  | zero => simp [hammingGraphAdj, cardBool]
  | succ n ih =>
    apply Int.ofNat.inj
    change (cardBool (q ^ (n + 1)) (fun w => hammingGraphAdj (n + 1) q u w) : Int) = (((n + 1) * (q - 1) : Nat) : Int)
    rw [← cardBool_sumInt, sumFin_cast (Nat.pow_succ q n), sumFin_prod (R := Int) (q ^ n) q]
    have hu_lt : u.val < q ^ n * q := Nat.pow_succ q n ▸ u.isLt
    have hu_lt' : u.val < q * q ^ n := Nat.mul_comm (q ^ n) q ▸ hu_lt
    let u1 : Fin (q ^ n) := ⟨u.val / q, nat_div_lt_of_lt_mul hu_lt'⟩
    let u2 : Fin q := ⟨u.val % q, Nat.mod_lt u.val hq⟩
    have hsplit : sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
        if hammingGraphAdj (n + 1) q u ⟨(pairIdx w1 w2).val, (Nat.pow_succ q n).symm ▸ (pairIdx w1 w2).isLt⟩
        then (1 : Int) else 0)) =
        sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
          (if hammingGraphAdj n q u1 w1 && (u2 == w2) then (1 : Int) else 0) +
          (if (u1 == w1) && completeAdj q u2 w2 then (1 : Int) else 0))) := by
      apply sumFin_congr; intro w1; apply sumFin_congr; intro w2
      have hterm : hammingGraphAdj (n + 1) q u
          ⟨(pairIdx w1 w2).val, (Nat.pow_succ q n).symm ▸ (pairIdx w1 w2).isLt⟩ =
          ((hammingGraphAdj n q u1 w1 && (u2 == w2)) || ((u1 == w1) && completeAdj q u2 w2)) := by
        have hu_eq : (⟨u.val, hu_lt⟩ : Fin (q ^ n * q)) = pairIdx u1 u2 := by
          apply Fin.ext; unfold pairIdx; dsimp only [u1, u2]
          have := Nat.div_add_mod u.val q; rw [Nat.mul_comm] at this; omega
        have hw_eq : (⟨(pairIdx w1 w2).val, (pairIdx w1 w2).isLt⟩ : Fin (q ^ n * q)) =
            pairIdx w1 w2 := Fin.ext rfl
        change BipartiteSignedGraph.prodAdj (hammingGraphAdj n q) (completeAdj q)
          ⟨u.val, hu_lt⟩ ⟨(pairIdx w1 w2).val, (pairIdx w1 w2).isLt⟩ = _
        rw [hu_eq, hw_eq, BipartiteSignedGraph.prodAdj_pairIdx]
        have hb1 : (u2.val == w2.val) = (u2 == w2) := by
          by_cases h : u2 = w2
          · subst h; rw [nat_beq_self, fin_beq_self]
          · have hne : u2.val ≠ w2.val := fun e => h (Fin.ext e)
            rw [nat_beq_eq_false hne, fin_beq_eq_false h]
        have hb2 : (u1.val == w1.val) = (u1 == w1) := by
          by_cases h : u1 = w1
          · subst h; rw [nat_beq_self, fin_beq_self]
          · have hne : u1.val ≠ w1.val := fun e => h (Fin.ext e)
            rw [nat_beq_eq_false hne, fin_beq_eq_false h]
        rw [hb1, hb2]
      rw [hterm]
      -- Note hammingGraphAdj n q is loopless (never u1 = w1 and adj u1 w1 = true)!
      have hloopless : ∀ (k : Nat) (x : Fin (q ^ k)), hammingGraphAdj k q x x = false := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro x
          unfold hammingGraphAdj BipartiteSignedGraph.prodAdj
          simp only [hq, ↓reduceDIte, ihk, Bool.false_and, Bool.false_or]
          unfold completeAdj bne; rw [nat_beq_self, nat_beq_self]; rfl
      by_cases h1 : u1 = w1
      · subst h1; rw [hloopless n u1, fin_beq_self]; simp
      · rw [fin_beq_eq_false h1]; simp
    have hsplit2 : sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
          (if hammingGraphAdj n q u1 w1 && (u2 == w2) then (1 : Int) else 0) +
          (if (u1 == w1) && completeAdj q u2 w2 then (1 : Int) else 0))) =
        sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
          if hammingGraphAdj n q u1 w1 && (u2 == w2) then (1 : Int) else 0)) +
        sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
          if (u1 == w1) && completeAdj q u2 w2 then (1 : Int) else 0)) := by
      rw [← sumFinInt_add]; apply sumFin_congr; intro w1; exact sumFinInt_add q _ _
    rw [hsplit, hsplit2]
    have hA : sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
        if hammingGraphAdj n q u1 w1 && (u2 == w2) then (1 : Int) else 0)) = ((n * (q - 1) : Nat) : Int) := by
      have h1 : ∀ w1 : Fin (q ^ n), sumFin (R := Int) q (fun w2 =>
          if hammingGraphAdj n q u1 w1 && (u2 == w2) then (1 : Int) else 0) =
          if hammingGraphAdj n q u1 w1 then (1 : Int) else 0 := by
        intro w1
        have hc : sumFin (R := Int) q (fun w2 =>
            if hammingGraphAdj n q u1 w1 && (u2 == w2) then (1 : Int) else 0) =
            sumFin (R := Int) q (fun w2 => if u2 = w2 then (if hammingGraphAdj n q u1 w1 then (1 : Int) else 0) else 0) := by
          apply sumFin_congr; intro w2
          by_cases h : u2 = w2
          · subst h; rw [fin_beq_self]; simp
          · rw [fin_beq_eq_false h]; simp [h]
        rw [hc, sumFinInt_single_fn q u2]
      rw [sumFin_congr h1, cardBool_sumInt, ih u1]
    have hB : sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
        if (u1 == w1) && completeAdj q u2 w2 then (1 : Int) else 0)) = ((q - 1 : Nat) : Int) := by
      have h1 : sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
          if (u1 == w1) && completeAdj q u2 w2 then (1 : Int) else 0)) =
          sumFin (R := Int) (q ^ n) (fun w1 =>
            if u1 = w1 then sumFin (R := Int) q (fun w2 => if completeAdj q u2 w2 then (1 : Int) else 0) else 0) := by
        apply sumFin_congr; intro w1
        by_cases h : u1 = w1
        · subst h; rw [fin_beq_self]; simp
        · rw [fin_beq_eq_false h]; simp [h]; exact sumFin_zero (R := Int) q
      rw [h1, sumFinInt_single_fn (q ^ n) u1]
      have hqdeg : sumFin (R := Int) q (fun w2 => if completeAdj q u2 w2 then (1 : Int) else 0) =
          (q : Int) - 1 := by
        have hsum : sumFin (R := Int) q (fun w2 => if completeAdj q u2 w2 then (1 : Int) else 0) +
            sumFin (R := Int) q (fun w2 => if u2 = w2 then (1 : Int) else 0) = (q : Int) := by
          rw [← sumFinInt_add]
          have hc : sumFin (R := Int) q (fun w2 =>
              (if completeAdj q u2 w2 then (1 : Int) else 0) + (if u2 = w2 then (1 : Int) else 0)) =
              sumFin (R := Int) q (fun _ => (1 : Int)) := by
            apply sumFin_congr; intro w2
            unfold completeAdj bne
            by_cases h : u2 = w2
            · subst h; rw [nat_beq_self]; simp
            · have hne : u2.val ≠ w2.val := fun e => h (Fin.ext e)
              rw [nat_beq_eq_false hne]; simp [h]
          rw [hc, sumFinInt_const, Int.mul_one]
        rw [sumFinInt_single_fn q u2] at hsum; omega
      rw [hqdeg]; omega
    rw [hA, hB, Nat.add_mul, Nat.one_mul, Int.natCast_add]

/-- Universal Exact Spectral Gap of Hamming Graphs `H(n, q)` over `Int`:
    `x^T A(H(n, q)) x >= -n * ||x||_2^2` for ALL `n`, ALL `q >= 1`, and ALL `x : Fin (q^n) → Int`!
    Proved purely by induction using `(sum y)^2 >= 0` on `K_q` (ZERO eigenvalues, ZERO reals!). -/
theorem hammingGraph_spectral_gap (n q : Nat) (hq : 0 < q) (x : Fin (q ^ n) → Int) :
    -((n : Int) * sumSq (R := Int) (q ^ n) x) ≤
    quadForm (R := Int) (q ^ n) (adjMatInt (hammingGraphAdj n q)) x := by
  induction n with
  | zero =>
    have hq0 : quadForm (R := Int) (q ^ 0) (adjMatInt (hammingGraphAdj 0 q)) x = 0 := by
      change (0 : Int) + x 0 * ((0 : Int) + 0 * x 0) = 0
      omega
    rw [hq0]
    omega
  | succ n ih =>
    -- Split x into q^n blocks of size q via pairIdx
    have hsq : sumSq (R := Int) (q ^ (n + 1)) x =
        sumFin (R := Int) (q ^ n) (fun u1 => sumFin (R := Int) q (fun u2 =>
          x ⟨(pairIdx u1 u2).val, (Nat.pow_succ q n).symm ▸ (pairIdx u1 u2).isLt⟩ *
          x ⟨(pairIdx u1 u2).val, (Nat.pow_succ q n).symm ▸ (pairIdx u1 u2).isLt⟩)) := by
      rw [sumSqInt_eq, sumFin_cast (Nat.pow_succ q n), sumFin_prod (R := Int) (q ^ n) q]
    -- On K_q: for any y : Fin q → Int, sum_{a != b} y_a y_b = (sum y)^2 - sum y^2 >= -sum y^2!
    have hKq : ∀ y : Fin q → Int,
        -(sumSq (R := Int) q y) ≤
        sumFin (R := Int) q (fun a => y a * sumFin (R := Int) q (fun b => (if completeAdj q a b then (1 : Int) else 0) * y b)) := by
      intro y
      have hid : sumFin (R := Int) q (fun a => y a * sumFin (R := Int) q (fun b => (if completeAdj q a b then (1 : Int) else 0) * y b)) +
          sumSq (R := Int) q y = sumFin (R := Int) q y * sumFin (R := Int) q y := by
        rw [sumSqInt_eq, ← sumFinInt_add]
        have hprod : sumFin (R := Int) q y * sumFin (R := Int) q y =
            sumFin (R := Int) q (fun a => y a * sumFin (R := Int) q y) := by
          rw [← sumFinInt_mul_right]
        rw [hprod]
        apply sumFin_congr; intro a
        have hinner : sumFin (R := Int) q (fun b => (if completeAdj q a b then (1 : Int) else 0) * y b) + y a =
            sumFin (R := Int) q y := by
          have h1 : y a = sumFin (R := Int) q (fun b => if a = b then y b else 0) :=
            (sumFinInt_single_fn q a y).symm
          rw [h1, ← sumFinInt_add]
          apply sumFin_congr; intro b
          unfold completeAdj bne
          by_cases h : a = b
          · subst h; rw [nat_beq_self]; simp
          · have hne : a.val ≠ b.val := fun e => h (Fin.ext e)
            rw [nat_beq_eq_false hne]; simp [h]
        rw [← hinner, Int.mul_add]
      have hsqnn : 0 ≤ sumFin (R := Int) q y * sumFin (R := Int) q y := sq_nonneg (R := Int) _
      omega
    -- Decompose quadForm on H(n+1, q) = sum_{u2} quadForm(H(n, q), x(., u2)) + sum_{u1} quadForm(K_q, x(u1, .))
    let X : Fin (q ^ n) → Fin q → Int := fun u1 u2 =>
      x ⟨(pairIdx u1 u2).val, (Nat.pow_succ q n).symm ▸ (pairIdx u1 u2).isLt⟩
    have hdecomp : quadForm (R := Int) (q ^ (n + 1)) (adjMatInt (hammingGraphAdj (n + 1) q)) x =
        sumFin (R := Int) q (fun u2 => quadForm (R := Int) (q ^ n) (adjMatInt (hammingGraphAdj n q)) (fun u1 => X u1 u2)) +
        sumFin (R := Int) (q ^ n) (fun u1 =>
          sumFin (R := Int) q (fun u2 => X u1 u2 * sumFin (R := Int) q (fun w2 => (if completeAdj q u2 w2 then (1 : Int) else 0) * X u1 w2))) := by
      rw [quadFormInt_eq, sumFin_cast (Nat.pow_succ q n), sumFin_prod (R := Int) (q ^ n) q]
      have hloopless : ∀ (k : Nat) (z : Fin (q ^ k)), hammingGraphAdj k q z z = false := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro z; unfold hammingGraphAdj BipartiteSignedGraph.prodAdj
          simp only [hq, ↓reduceDIte, ihk, Bool.false_and, Bool.false_or]
          unfold completeAdj bne; rw [nat_beq_self, nat_beq_self]; rfl
      have hmv : ∀ (u1 : Fin (q ^ n)) (u2 : Fin q),
          matVec (R := Int) (adjMatInt (hammingGraphAdj (n + 1) q)) x
            ⟨(pairIdx u1 u2).val, (Nat.pow_succ q n).symm ▸ (pairIdx u1 u2).isLt⟩ =
          matVec (R := Int) (adjMatInt (hammingGraphAdj n q)) (fun w1 => X w1 u2) u1 +
          sumFin (R := Int) q (fun w2 => (if completeAdj q u2 w2 then (1 : Int) else 0) * X u1 w2) := by
        intro u1 u2
        rw [matVecInt_eq, sumFin_cast (Nat.pow_succ q n), sumFin_prod (R := Int) (q ^ n) q]
        have hcongr : sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
            adjMatInt (hammingGraphAdj (n + 1) q)
              ⟨(pairIdx u1 u2).val, (Nat.pow_succ q n).symm ▸ (pairIdx u1 u2).isLt⟩
              ⟨(pairIdx w1 w2).val, (Nat.pow_succ q n).symm ▸ (pairIdx w1 w2).isLt⟩ * X w1 w2)) =
            sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
              (if u2 = w2 then adjMatInt (hammingGraphAdj n q) u1 w1 * X w1 u2 else 0) +
              (if u1 = w1 then (if completeAdj q u2 w2 then (1 : Int) else 0) * X u1 w2 else 0))) := by
          apply sumFin_congr; intro w1; apply sumFin_congr; intro w2
          have hstep : hammingGraphAdj (n + 1) q
              ⟨(pairIdx u1 u2).val, (Nat.pow_succ q n).symm ▸ (pairIdx u1 u2).isLt⟩
              ⟨(pairIdx w1 w2).val, (Nat.pow_succ q n).symm ▸ (pairIdx w1 w2).isLt⟩ =
              ((hammingGraphAdj n q u1 w1 && (u2 == w2)) || ((u1 == w1) && completeAdj q u2 w2)) := by
            change BipartiteSignedGraph.prodAdj (hammingGraphAdj n q) (completeAdj q)
              (pairIdx u1 u2) (pairIdx w1 w2) = _
            rw [BipartiteSignedGraph.prodAdj_pairIdx]
            have hb1 : (u2.val == w2.val) = (u2 == w2) := by
              by_cases h : u2 = w2
              · subst h; rw [nat_beq_self, fin_beq_self]
              · have hne : u2.val ≠ w2.val := fun e => h (Fin.ext e)
                rw [nat_beq_eq_false hne, fin_beq_eq_false h]
            have hb2 : (u1.val == w1.val) = (u1 == w1) := by
              by_cases h : u1 = w1
              · subst h; rw [nat_beq_self, fin_beq_self]
              · have hne : u1.val ≠ w1.val := fun e => h (Fin.ext e)
                rw [nat_beq_eq_false hne, fin_beq_eq_false h]
            rw [hb1, hb2]
          unfold adjMatInt
          rw [hstep]
          by_cases h1 : u1 = w1
          · subst h1; rw [hloopless n u1, fin_beq_self]; simp
          · have hb1 : (u1 == w1) = false := fin_beq_eq_false h1
            by_cases h2 : u2 = w2
            · subst h2; rw [hb1, fin_beq_self]; simp [h1]
            · have hb2 : (u2 == w2) = false := fin_beq_eq_false h2
              rw [hb1, hb2]; simp [h1, h2]
        rw [hcongr]
        have hsplit2 : sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
              (if u2 = w2 then adjMatInt (hammingGraphAdj n q) u1 w1 * X w1 u2 else 0) +
              (if u1 = w1 then (if completeAdj q u2 w2 then (1 : Int) else 0) * X u1 w2 else 0))) =
            sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
              if u2 = w2 then adjMatInt (hammingGraphAdj n q) u1 w1 * X w1 u2 else 0)) +
            sumFin (R := Int) (q ^ n) (fun w1 => sumFin (R := Int) q (fun w2 =>
              if u1 = w1 then (if completeAdj q u2 w2 then (1 : Int) else 0) * X u1 w2 else 0)) := by
          rw [← sumFinInt_add]; apply sumFin_congr; intro w1; exact sumFinInt_add q _ _
        rw [hsplit2]
        congr 1
        · rw [matVecInt_eq]; apply sumFin_congr; intro w1
          exact sumFinInt_single_fn q u2 (fun _ => adjMatInt (hammingGraphAdj n q) u1 w1 * X w1 u2)
        · rw [sumFin_comm (R := Int)]; apply sumFin_congr; intro w2
          exact sumFinInt_single_fn (q ^ n) u1 (fun _ => (if completeAdj q u2 w2 then (1 : Int) else 0) * X u1 w2)
      have hcongr2 : sumFin (R := Int) (q ^ n) (fun u1 => sumFin (R := Int) q (fun u2 =>
            X u1 u2 * matVec (R := Int) (adjMatInt (hammingGraphAdj (n + 1) q)) x
              ⟨(pairIdx u1 u2).val, (Nat.pow_succ q n).symm ▸ (pairIdx u1 u2).isLt⟩)) =
          sumFin (R := Int) (q ^ n) (fun u1 => sumFin (R := Int) q (fun u2 =>
            X u1 u2 * matVec (R := Int) (adjMatInt (hammingGraphAdj n q)) (fun w1 => X w1 u2) u1)) +
          sumFin (R := Int) (q ^ n) (fun u1 => sumFin (R := Int) q (fun u2 =>
            X u1 u2 * sumFin (R := Int) q (fun w2 => (if completeAdj q u2 w2 then (1 : Int) else 0) * X u1 w2))) := by
        rw [← sumFinInt_add]; apply sumFin_congr; intro u1
        rw [← sumFinInt_add]; apply sumFin_congr; intro u2
        rw [hmv u1 u2, Int.mul_add]
      rw [hcongr2, sumFin_comm (R := Int) (q ^ n) q]
      rfl
    -- Apply IH to first sum and hKq to second sum!
    have h1 : -((n : Int) * sumSq (R := Int) (q ^ (n + 1)) x) ≤
        sumFin (R := Int) q (fun u2 => quadForm (R := Int) (q ^ n) (adjMatInt (hammingGraphAdj n q)) (fun u1 => X u1 u2)) := by
      have hsq' : -((n : Int) * sumSq (R := Int) (q ^ (n + 1)) x) =
          sumFin (R := Int) q (fun u2 => -((n : Int) * sumSq (R := Int) (q ^ n) (fun u1 => X u1 u2))) := by
        rw [hsq, sumFin_comm (R := Int) (q ^ n) q, sumFinInt_neg, sumFinInt_mul_left]; rfl
      rw [hsq']
      exact sumFin_le_sumFin (R := Int) (fun u2 => ih (fun u1 => X u1 u2))
    have h2 : -(sumSq (R := Int) (q ^ (n + 1)) x) ≤
        sumFin (R := Int) (q ^ n) (fun u1 =>
          sumFin (R := Int) q (fun u2 => X u1 u2 * sumFin (R := Int) q (fun w2 => (if completeAdj q u2 w2 then (1 : Int) else 0) * X u1 w2))) := by
      have hsq' : -(sumSq (R := Int) (q ^ (n + 1)) x) =
          sumFin (R := Int) (q ^ n) (fun u1 => -(sumSq (R := Int) q (fun u2 => X u1 u2))) := by
        rw [hsq, sumFinInt_neg]; rfl
      rw [hsq']
      exact sumFin_le_sumFin (R := Int) (fun u1 => hKq (fun u2 => X u1 u2))
    rw [hdecomp]
    have hadd := Int.add_le_add h1 h2
    have hcast : ((n + 1 : Nat) : Int) * sumSq (R := Int) (q ^ (n + 1)) x =
        (n : Int) * sumSq (R := Int) (q ^ (n + 1)) x + sumSq (R := Int) (q ^ (n + 1)) x := by
      rw [Int.natCast_add, Int.add_mul]
      change (n : Int) * _ + 1 * _ = _
      rw [Int.one_mul]
    omega

/-- UNIVERSAL THEOREM (FAMILY 4A — HAMMING GRAPH `H(n, q)` HOFFMAN-DELSARTE INDUCED DEGREE, ALL `n, q`):
    For EVERY `n >= 1`, EVERY `q >= 1`, and EVERY subset `S subseteq V(H(n, q))`:
      `|S| * (n * q * |S| - n * q^n) <= q^n * sum_{u in S} deg_{H(n, q)[S]}(u)`! -/
theorem hamming_hoffman_delsarte_all_n_q (n q : Nat) (hq : 0 < q) (S : Fin (q ^ n) → Bool) :
    let s : Int := (cardBool (q ^ n) S : Int)
    let twoE : Int := sumFin (R := Int) (q ^ n) (fun u => if S u then (degIn (q ^ n) (hammingGraphAdj n q) S u : Int) else 0)
    s * (((n * q : Nat) : Int) * s - (n : Int) * ((q ^ n : Nat) : Int)) ≤ ((q ^ n : Nat) : Int) * twoE := by
  have h := hoffman_delsarte_induced_degree (d := n * (q - 1)) (mu := n)
    (hammingGraphAdj n q) S
    (hammingGraphAdj_reg n q hq)
    (hammingGraphAdj_sym n q)
    (fun x _ => hammingGraph_spectral_gap n q hq x)
  have hdmu : ((n * (q - 1) : Nat) : Int) + (n : Int) = ((n * q : Nat) : Int) := by
    have hnat : n * (q - 1) + n = n * q := by
      cases q with
      | zero => omega
      | succ q' => simp [Nat.mul_succ]
    rw [← Int.natCast_add, hnat]
  dsimp only at h ⊢
  rw [hdmu] at h
  exact h

/-- UNIVERSAL THEOREM (FAMILY 4B — SHARP HAMMING INDEPENDENCE BOUND, ALL `n >= 1, q >= 1`):
    Every independent set `S` in the Hamming graph `H(n, q)` satisfies `q * |S| <= q^n`
    (i.e. `|S| <= q^{n-1}`, tight for ALL `n, q`!). -/
theorem hamming_independence_all_n_q (n q : Nat) (hn : 0 < n) (hq : 0 < q)
    (S : Fin (q ^ n) → Bool)
    (hIndep : ∀ u w, S u = true → S w = true → hammingGraphAdj n q u w = false) :
    q * cardBool (q ^ n) S ≤ q ^ n := by
  have h := hoffman_delsarte_independence (d := n * (q - 1)) (mu := n)
    (hammingGraphAdj n q) S
    (hammingGraphAdj_reg n q hq)
    (hammingGraphAdj_sym n q)
    (fun x _ => hammingGraph_spectral_gap n q hq x)
    hIndep
  have hdmu : n * (q - 1) + n = n * q := by
    cases q with
    | zero => omega
    | succ q' => simp [Nat.mul_succ]
  rw [hdmu, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h hn

/-! ### FAMILY 4C: Universal Bipartite-Spanning Signed-Interlacing on Hamming Graphs `H(n, G.N)` -/

theorem bipartite_pow_sub_hamming (G : BipartiteSignedGraph) (n : Nat) (u w : Fin (G.N ^ n)) :
    (G.pow n).adj ⟨u.val, (G.pow_N n).symm ▸ u.isLt⟩ ⟨w.val, (G.pow_N n).symm ▸ w.isLt⟩ = true →
    hammingGraphAdj n G.N u w = true := by
  induction n with
  | zero => intro h; cases h
  | succ n ih =>
    intro h
    have hpow : (G.pow (n + 1)).N = G.N ^ (n + 1) := G.pow_N (n + 1)
    have hpow_n : (G.pow n).N = G.N ^ n := G.pow_N n
    change BipartiteSignedGraph.prodAdj (G.pow n).adj G.adj _ _ = true at h
    unfold hammingGraphAdj
    unfold BipartiteSignedGraph.prodAdj at h ⊢
    by_cases hG : 0 < G.N
    · simp only [hG, ↓reduceDIte] at h ⊢
      have hu_lt : u.val < G.N ^ n * G.N := Nat.pow_succ G.N n ▸ u.isLt
      have hw_lt : w.val < G.N ^ n * G.N := Nat.pow_succ G.N n ▸ w.isLt
      have hu_lt' : u.val < G.N * G.N ^ n := Nat.mul_comm (G.N ^ n) G.N ▸ hu_lt
      have hw_lt' : w.val < G.N * G.N ^ n := Nat.mul_comm (G.N ^ n) G.N ▸ hw_lt
      let u1 : Fin (G.N ^ n) := ⟨u.val / G.N, nat_div_lt_of_lt_mul hu_lt'⟩
      let w1 : Fin (G.N ^ n) := ⟨w.val / G.N, nat_div_lt_of_lt_mul hw_lt'⟩
      let u2 : Fin G.N := ⟨u.val % G.N, Nat.mod_lt u.val hG⟩
      let w2 : Fin G.N := ⟨w.val % G.N, Nat.mod_lt w.val hG⟩
      cases hL : ((G.pow n).adj ⟨u1.val, hpow_n.symm ▸ u1.isLt⟩ ⟨w1.val, hpow_n.symm ▸ w1.isLt⟩ &&
                  (u.val % G.N == w.val % G.N))
      · change (((G.pow n).adj ⟨u1.val, hpow_n.symm ▸ u1.isLt⟩ ⟨w1.val, hpow_n.symm ▸ w1.isLt⟩ &&
                (u.val % G.N == w.val % G.N)) ||
               ((u.val / G.N == w.val / G.N) && G.adj u2 w2)) = true at h
        rw [hL, Bool.false_or] at h
        have hboth : (u.val / G.N == w.val / G.N) = true ∧ G.adj u2 w2 = true := by
          cases hA : (u.val / G.N == w.val / G.N) <;> cases hB : G.adj u2 w2 <;> simp_all
        have hne : u2.val ≠ w2.val := by
          intro eq
          have hfin : u2 = w2 := Fin.ext eq
          exact G.bipartite u2 w2 hboth.2 (congrArg G.side hfin)
        have hcomp : completeAdj G.N u2 w2 = true := by
          unfold completeAdj bne
          rw [nat_beq_eq_false hne]; rfl
        change ((hammingGraphAdj n G.N u1 w1 && (u.val % G.N == w.val % G.N)) ||
               ((u.val / G.N == w.val / G.N) && completeAdj G.N u2 w2)) = true
        rw [hboth.1, hcomp, Bool.true_and, Bool.or_true]
      · have hboth : (G.pow n).adj ⟨u1.val, hpow_n.symm ▸ u1.isLt⟩ ⟨w1.val, hpow_n.symm ▸ w1.isLt⟩ = true ∧
                     (u.val % G.N == w.val % G.N) = true := by
          cases hA : (G.pow n).adj ⟨u1.val, hpow_n.symm ▸ u1.isLt⟩ ⟨w1.val, hpow_n.symm ▸ w1.isLt⟩ <;>
          cases hB : (u.val % G.N == w.val % G.N) <;> simp_all
        have hih := ih u1 w1 hboth.1
        change ((hammingGraphAdj n G.N u1 w1 && (u.val % G.N == w.val % G.N)) ||
               ((u.val / G.N == w.val / G.N) && completeAdj G.N u2 w2)) = true
        rw [hih, hboth.2, Bool.true_and, Bool.true_or]
    · simp only [hG, ↓reduceDIte] at h; cases h

/-- UNIVERSAL SPANNING-SUBGRAPH SIGNED-INTERLACING ON HAMMING GRAPHS `H(n, G.N)`:
    Any balanced bipartite signed graph `(G, c)` on `q = G.N` vertices yields
    `Delta(H(n, q)[S])^2 >= c * n` for ALL `n >= 1` and ALL `|S| > q^n / 2`. -/
theorem hamming_bipartite_span_signed_interlacing
    (G : BipartiteSignedGraph) (hbal : 2 * cardBool G.N G.side = G.N)
    (n : Nat) (hn : 0 < n) (S : Fin (G.N ^ n) → Bool)
    (hHalf : G.N ^ n < 2 * cardBool (G.N ^ n) S) :
    ∃ u : Fin (G.N ^ n), S u = true ∧
      G.c * n ≤ degIn (G.N ^ n) (hammingGraphAdj n G.N) S u *
                degIn (G.N ^ n) (hammingGraphAdj n G.N) S u := by
  have hN : (G.pow n).N = G.N ^ n := G.pow_N n
  let S' : Fin (G.pow n).N → Bool := fun u => S ⟨u.val, hN ▸ u.isLt⟩
  have hcard_eq : cardBool (G.pow n).N S' = cardBool (G.N ^ n) S := by
    have hgen : ∀ (m : Nat) (hm : m = G.N ^ n) (p : Fin m → Bool),
        (∀ i : Fin m, p i = S ⟨i.val, hm ▸ i.isLt⟩) → cardBool m p = cardBool (G.N ^ n) S := by
      intro m hm p hp; subst hm; exact cardBool_congr hp
    exact hgen (G.pow n).N hN S' (fun _ => rfl)
  have hHalf' : (G.pow n).N < 2 * cardBool (G.pow n).N S' := by rw [hcard_eq, hN]; exact hHalf
  rcases BipartiteSignedGraph.bipartite_clifford_power_interlacing G hbal n hn S' hHalf' with ⟨u', hu', hdeg'⟩
  let u : Fin (G.N ^ n) := ⟨u'.val, hN ▸ u'.isLt⟩
  have hdeg_le : degIn (G.pow n).N (G.pow n).adj S' u' ≤ degIn (G.N ^ n) (hammingGraphAdj n G.N) S u := by
    unfold degIn
    have hgen : ∀ (m : Nat) (hm : m = G.N ^ n) (p : Fin m → Bool) (q : Fin (G.N ^ n) → Bool),
        (∀ i : Fin m, p i = true → q ⟨i.val, hm ▸ i.isLt⟩ = true) →
        cardBool m p ≤ cardBool (G.N ^ n) q := by
      intro m hm p q hpq; subst hm; exact cardBool_mono hpq
    apply hgen (G.pow n).N hN
    intro w hw
    have hboth : S' w = true ∧ (G.pow n).adj u' w = true := by
      cases h1 : S' w <;> cases h2 : (G.pow n).adj u' w <;> simp_all
    have hsub := bipartite_pow_sub_hamming G n u ⟨w.val, hN ▸ w.isLt⟩ hboth.2
    have hS : S ⟨w.val, hN ▸ w.isLt⟩ = true := hboth.1
    rw [hS, hsub]; rfl
  exact ⟨u, hu', Nat.le_trans hdeg' (Nat.mul_le_mul hdeg_le hdeg_le)⟩

/-- COROLLARY 4C (HAMMING `H(n, 2^(k+1))` SIGNED-INTERLACING FOR ALL `k, n >= 1`):
    Specializes to Huang's Theorem at `k = 0` (`H(n, 2) = Q_n`), `Delta^2 >= 2n` on `H(n, 4)`,
    `Delta^2 >= 4n` on `H(n, 8)`, and `Delta^2 >= 2^k * n` on ALL `H(n, 2^(k+1))`! -/
theorem hamming_even_power_signed_interlacing (k n : Nat) (hn : 0 < n)
    (S : Fin ((2 ^ (k + 1)) ^ n) → Bool)
    (hHalf : (2 ^ (k + 1)) ^ n < 2 * cardBool ((2 ^ (k + 1)) ^ n) S) :
    ∃ u : Fin ((2 ^ (k + 1)) ^ n), S u = true ∧
      2 ^ k * n ≤ degIn ((2 ^ (k + 1)) ^ n) (hammingGraphAdj n (2 ^ (k + 1))) S u *
                  degIn ((2 ^ (k + 1)) ^ n) (hammingGraphAdj n (2 ^ (k + 1))) S u := by
  have hGN : (sylvesterBipGraph k).N = 2 ^ (k + 1) := by
    change 2 ^ k + 2 ^ k = 2 ^ (k + 1)
    rw [Nat.pow_succ]; omega
  have hG := hamming_bipartite_span_signed_interlacing (sylvesterBipGraph k) bipartiteBlockGraph_balanced n hn
  rw [hGN] at hG
  exact hG S hHalf

end SignedInterlacing
