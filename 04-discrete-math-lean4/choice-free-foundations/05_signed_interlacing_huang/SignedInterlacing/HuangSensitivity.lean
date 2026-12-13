-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  SignedInterlacing/HuangSensitivity.lean

  HAO HUANG'S SENSITIVITY THEOREM (ANNALS OF MATHEMATICS, 2019) —
  100% CHOICE-FREE, `Init`-ONLY LEAN 4.34.1 (ZERO MATHLIB, ZERO REALS):
    1. Explicit inductive Huang signed hypercube matrix `huangMat n`
       with `huang_matrix_sq : A_n^2 = n * I_{2^n}`.
    2. `huang_hypercube_theorem_all_n`:
       For ALL `n : Nat` (n >= 1) and ALL `S subseteq Q_n` with `|S| > 2^(n - 1)`:
         `exists u in S, deg_{Q_n[S]}(u)^2 >= n`.
    3. `huang_sensitivity_full_degree` and FULL `huang_sensitivity_conjecture_all_n`:
       For ALL `n : Nat`, ALL Boolean functions `f : Q_n -> Bool`, and ALL
       monomials `T : Fin n -> Bool` with nonzero Walsh-Fourier coefficient
       `walshCoeff n f T != 0`:
         `exists u : Fin (2^n), |T| <= sens(f, u)^2`.
-/
import SignedInterlacing.BipartiteClifford

namespace SignedInterlacing

open OrdDom

/-! ### Part 1: Bit-Level Hypercube `Q_n` and Equivalence with `K_2^{square n}` -/

/-- The `i`-th bit (0-indexed from LSB) of natural number `u`. -/
def bitOf (u i : Nat) : Bool := (u / 2 ^ i) % 2 == 1

/-- Exact Hamming distance between two vertices of `Q_n`. -/
def hammingDist (n : Nat) (u w : Fin (2 ^ n)) : Nat :=
  cardBool n (fun i => bitOf u.val i.val != bitOf w.val i.val)

/-- Hypercube adjacency `Q_n`: adjacent iff Hamming distance equals 1. -/
def hypercubeAdj (n : Nat) (u w : Fin (2 ^ n)) : Bool :=
  hammingDist n u w == 1

/-- Base single-edge graph `K_2` as a balanced `BipartiteSignedGraph` with `c = 1`. -/
def K2Graph : BipartiteSignedGraph where
  N := 2
  adj := fun u w => u.val != w.val
  side := fun u => u.val == 1
  mat := fun u w => if u.val != w.val then 1 else 0
  c := 1
  adj_sym := fun u w => by
    match u, w with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
  bipartite := fun u w h => by
    match u, w with
    | ⟨0, _⟩, ⟨0, _⟩ => cases h
    | ⟨0, _⟩, ⟨1, _⟩ => intro e; cases e
    | ⟨1, _⟩, ⟨0, _⟩ => intro e; cases e
    | ⟨1, _⟩, ⟨1, _⟩ => cases h
  mat_sym := fun u w => by
    match u, w with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
  mat_supp := fun u w h => by
    match u, w with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => cases h
    | ⟨1, _⟩, ⟨0, _⟩ => cases h
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  mat_bound := fun u w => by
    match u, w with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp; constructor <;> omega
  energy := BipartiteSignedGraph.energy_of_sq_eq_scalar
    (fun u w => if u.val != w.val then 1 else 0)
    (fun u w => by
      match u, w with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl)
    (fun u w => by
      match u, w with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl)

theorem K2Graph_balanced : 2 * cardBool K2Graph.N K2Graph.side = K2Graph.N := by decide

theorem cardBool_shift (m : Nat) (p : Fin (m + 1) → Bool) :
    cardBool (m + 1) p = (if p ⟨0, Nat.succ_pos m⟩ then 1 else 0) + cardBool m (fun i => p i.succ) := by
  induction m with
  | zero => simp [cardBool]
  | succ m ihm =>
    change cardBool (m + 1) (fun i => p i.castSucc) + (if p (Fin.last (m + 1)) then 1 else 0) =
      (if p ⟨0, Nat.succ_pos (m + 1)⟩ then 1 else 0) +
      (cardBool m (fun i => p i.castSucc.succ) + (if p (Fin.last m).succ then 1 else 0))
    rw [ihm (fun i => p i.castSucc)]
    have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).castSucc = ⟨0, Nat.succ_pos (m + 1)⟩ := rfl
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have hcomm : ∀ i : Fin m, i.succ.castSucc = i.castSucc.succ := fun i => Fin.ext rfl
    have hcongr : cardBool m (fun i => p i.succ.castSucc) = cardBool m (fun i => p i.castSucc.succ) :=
      cardBool_congr (fun i => by rw [hcomm i])
    rw [h0, hlast, hcongr]; omega

theorem bitOf_zero (u : Nat) : bitOf u 0 = (u % 2 == 1) := by
  unfold bitOf; simp

theorem bitOf_succ (u i : Nat) : bitOf u (i + 1) = bitOf (u / 2) i := by
  unfold bitOf
  rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]

private theorem div2_lt_pow {n : Nat} (u : Fin (2 ^ (n + 1))) : u.val / 2 < 2 ^ n := by
  have h1 := u.isLt
  have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  omega

theorem hammingDist_zero_iff (n : Nat) (u w : Fin (2 ^ n)) :
    hammingDist n u w = 0 ↔ u = w := by
  induction n with
  | zero =>
    constructor
    · intro _; exact Fin.ext (by omega)
    · intro _; rfl
  | succ n ih =>
    let u' : Fin (2 ^ n) := ⟨u.val / 2, div2_lt_pow u⟩
    let w' : Fin (2 ^ n) := ⟨w.val / 2, div2_lt_pow w⟩
    have hsplit : hammingDist (n + 1) u w =
        (if bitOf u.val 0 != bitOf w.val 0 then 1 else 0) + hammingDist n u' w' := by
      unfold hammingDist
      rw [cardBool_shift n]
      congr 1
      apply cardBool_congr; intro i
      simp only [Fin.val_succ, bitOf_succ]; rfl
    rw [hsplit]
    constructor
    · intro h0
      have hlow : bitOf u.val 0 = bitOf w.val 0 := by
        cases hb1 : bitOf u.val 0 <;> cases hb2 : bitOf w.val 0 <;> simp_all
      have hhigh : hammingDist n u' w' = 0 := by omega
      have heq_high : u' = w' := (ih u' w').mp hhigh
      have hdiv_eq : u.val / 2 = w.val / 2 := congrArg Fin.val heq_high
      have hmod_eq : u.val % 2 = w.val % 2 := by
        rw [bitOf_zero, bitOf_zero] at hlow
        have hm1 : u.val % 2 < 2 := Nat.mod_lt _ (by decide)
        have hm2 : w.val % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases ha : u.val % 2 = 1 <;> by_cases hb : w.val % 2 = 1
        · omega
        · have hb0 : w.val % 2 = 0 := by omega
          rw [ha, hb0] at hlow; cases hlow
        · have ha0 : u.val % 2 = 0 := by omega
          rw [ha0, hb] at hlow; cases hlow
        · omega
      exact Fin.ext (by omega)
    · intro h; subst h
      have h1 : (if (bitOf u.val 0 != bitOf u.val 0) = true then 1 else 0) = 0 := by simp
      have h2 : hammingDist n u' u' = 0 := (ih u' u').mpr rfl
      have : w' = u' := rfl
      rw [this, h1, h2]

theorem hammingDist_succ (n : Nat) (u w : Fin (2 ^ (n + 1))) :
    hammingDist (n + 1) u w =
    hammingDist n ⟨u.val / 2, div2_lt_pow u⟩ ⟨w.val / 2, div2_lt_pow w⟩ +
    (if u.val % 2 != w.val % 2 then 1 else 0) := by
  unfold hammingDist
  rw [cardBool_shift n, Nat.add_comm]
  congr 1
  · apply cardBool_congr; intro i; simp only [Fin.val_succ, bitOf_succ]
  · rw [bitOf_zero, bitOf_zero]
    have hm1 : u.val % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm2 : w.val % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : u.val % 2 = 1 <;> by_cases h2 : w.val % 2 = 1
    · rw [h1, h2]; rfl
    · have h20 : w.val % 2 = 0 := by omega
      rw [h1, h20]; rfl
    · have h10 : u.val % 2 = 0 := by omega
      rw [h10, h2]; rfl
    · have h10 : u.val % 2 = 0 := by omega
      have h20 : w.val % 2 = 0 := by omega
      rw [h10, h20]; rfl

theorem K2Graph_pow_N (n : Nat) : (K2Graph.pow n).N = 2 ^ n := by
  rw [BipartiteSignedGraph.pow_N]; rfl

/-- Exact pointwise identity: `(K2Graph.pow n).adj` IS `hypercubeAdj n`! -/
theorem K2Graph_pow_adj_eq (n : Nat) (u w : Fin (2 ^ n)) :
    (K2Graph.pow n).adj ⟨u.val, (K2Graph_pow_N n).symm ▸ u.isLt⟩
                        ⟨w.val, (K2Graph_pow_N n).symm ▸ w.isLt⟩ =
    hypercubeAdj n u w := by
  induction n with
  | zero =>
    have hu : u = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hw : w = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hu; subst hw; rfl
  | succ n ih =>
    let u' : Fin (2 ^ n) := ⟨u.val / 2, div2_lt_pow u⟩
    let w' : Fin (2 ^ n) := ⟨w.val / 2, div2_lt_pow w⟩
    have hpow_step : (K2Graph.pow (n + 1)).adj
        ⟨u.val, (K2Graph_pow_N (n + 1)).symm ▸ u.isLt⟩
        ⟨w.val, (K2Graph_pow_N (n + 1)).symm ▸ w.isLt⟩ =
      (((K2Graph.pow n).adj ⟨u'.val, (K2Graph_pow_N n).symm ▸ u'.isLt⟩
                            ⟨w'.val, (K2Graph_pow_N n).symm ▸ w'.isLt⟩ && (u.val % 2 == w.val % 2)) ||
       ((u.val / 2 == w.val / 2) && (u.val % 2 != w.val % 2))) := by
      change BipartiteSignedGraph.prodAdj (K2Graph.pow n).adj K2Graph.adj _ _ = _
      unfold BipartiteSignedGraph.prodAdj
      simp only [K2Graph, Nat.zero_lt_two, ↓reduceDIte]
      rfl
    rw [hpow_step, ih u' w']
    unfold hypercubeAdj
    rw [hammingDist_succ n u w]
    by_cases hmod : u.val % 2 = w.val % 2
    · have hb1 : (u.val % 2 == w.val % 2) = true := by rw [hmod]; exact nat_beq_self _
      have hb2 : (u.val % 2 != w.val % 2) = false := by simp [bne, hb1]
      rw [hb1, hb2]; simp only [Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rfl
    · have hb1 : (u.val % 2 == w.val % 2) = false := nat_beq_eq_false hmod
      have hb2 : (u.val % 2 != w.val % 2) = true := by simp [bne, hb1]
      rw [hb1, hb2]
      simp only [Bool.and_false, Bool.false_or, Bool.and_true, ↓reduceIte]
      by_cases hdiv : u.val / 2 = w.val / 2
      · have hbd : (u.val / 2 == w.val / 2) = true := by rw [hdiv]; exact nat_beq_self _
        have huw : u' = w' := Fin.ext hdiv
        have hd0 : hammingDist n u' w' = 0 := (hammingDist_zero_iff n u' w').mpr huw
        rw [hbd]; change true = (hammingDist n u' w' + 1 == 1); rw [hd0]; rfl
      · have hne' : u' ≠ w' := fun h => hdiv (congrArg Fin.val h)
        have hd_ne0 : hammingDist n u' w' ≠ 0 := fun h0 => hne' ((hammingDist_zero_iff n u' w').mp h0)
        have hgt : hammingDist n u' w' + 1 ≠ 1 := by omega
        rw [nat_beq_eq_false hdiv, nat_beq_eq_false hgt]

/-! ### Part 2: Explicit Inductive Huang Matrix `A_n` with `A_n^2 = n * I` -/

private theorem sub_pow_lt {n : Nat} (u : Fin (2 ^ (n + 1))) (hu : ¬ u.val < 2 ^ n) :
    u.val - 2 ^ n < 2 ^ n := by
  have h1 := u.isLt
  have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  omega

/-- Explicit inductive Huang signed hypercube matrix:
    `A_0 = (0)`, `A_{n+1} = [[A_n, I], [I, -A_n]]`. -/
def huangMat : (n : Nat) → Fin (2 ^ n) → Fin (2 ^ n) → Int
  | 0, _, _ => 0
  | n + 1, u, w =>
    if hu : u.val < 2 ^ n then
      if hw : w.val < 2 ^ n then huangMat n ⟨u.val, hu⟩ ⟨w.val, hw⟩
      else if u.val + 2 ^ n = w.val then 1 else 0
    else
      if hw : w.val < 2 ^ n then if u.val = w.val + 2 ^ n then 1 else 0
      else -(huangMat n ⟨u.val - 2 ^ n, sub_pow_lt u hu⟩ ⟨w.val - 2 ^ n, sub_pow_lt w hw⟩)

/-- Fundamental Huang Matrix Identity: `A_n * A_n = n * I_{2^n}` for ALL `n : Nat`! -/
theorem huang_matrix_sq (n : Nat) (u w : Fin (2 ^ n)) :
    sumFin (R := Int) (2 ^ n) (fun t => huangMat n u t * huangMat n t w) =
    if u = w then (n : Int) else 0 := by
  induction n with
  | zero =>
    have hu : u = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hw : w = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hu; subst hw; rfl
  | succ n ih =>
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [sumFin_cast h2, sumFin_add_split (2 ^ n) (2 ^ n)]
    by_cases hu : u.val < 2 ^ n <;> by_cases hw : w.val < 2 ^ n
    · let u' : Fin (2 ^ n) := ⟨u.val, hu⟩
      let w' : Fin (2 ^ n) := ⟨w.val, hw⟩
      have h1 : sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨t.val, by omega⟩ * huangMat (n + 1) ⟨t.val, by omega⟩ w) =
          if u' = w' then (n : Int) else 0 := by
        rw [← ih u' w']
        apply sumFin_congr; intro t
        simp only [huangMat, hu, hw, t.isLt, ↓reduceDIte]; rfl
      have h2s : sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨2 ^ n + t.val, by omega⟩ * huangMat (n + 1) ⟨2 ^ n + t.val, by omega⟩ w) =
          if u' = w' then 1 else 0 := by
        have hcongr : sumFin (R := Int) (2 ^ n) (fun t =>
            huangMat (n + 1) u ⟨2 ^ n + t.val, by omega⟩ * huangMat (n + 1) ⟨2 ^ n + t.val, by omega⟩ w) =
            sumFin (R := Int) (2 ^ n) (fun t => if u' = t then (if t = w' then (1 : Int) else 0) else 0) := by
          apply sumFin_congr; intro t
          have hnot : ¬ (2 ^ n + t.val) < 2 ^ n := by omega
          simp only [huangMat, hu, hw, hnot, ↓reduceDIte]
          by_cases htu : u' = t <;> by_cases htw : t = w'
          · have h1e : u.val + 2 ^ n = 2 ^ n + t.val := by
              have := congrArg Fin.val htu; dsimp only [u'] at this; omega
            have h2e : 2 ^ n + t.val = w.val + 2 ^ n := by
              have := congrArg Fin.val htw; dsimp only [w'] at this; omega
            simp only [eq_true h1e, eq_true h2e, eq_true htu, eq_true htw, ↓reduceIte, Int.mul_one]
          · have h2n : 2 ^ n + t.val ≠ w.val + 2 ^ n := by
              intro e; exact htw (Fin.ext (by dsimp [w']; omega))
            simp only [h2n, htu, htw, ↓reduceIte, Int.mul_zero]
          · have h1n : u.val + 2 ^ n ≠ 2 ^ n + t.val := by
              intro e; exact htu (Fin.ext (by dsimp [u']; omega))
            simp only [h1n, htu, ↓reduceIte, Int.zero_mul]
          · have h1n : u.val + 2 ^ n ≠ 2 ^ n + t.val := by
              intro e; exact htu (Fin.ext (by dsimp [u']; omega))
            simp only [h1n, htu, ↓reduceIte, Int.zero_mul]
        rw [hcongr, sumFinInt_single_fn (2 ^ n) u' (fun t => if t = w' then 1 else 0)]
      change sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨t.val, by omega⟩ * huangMat (n + 1) ⟨t.val, by omega⟩ w) +
        sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨2 ^ n + t.val, by omega⟩ * huangMat (n + 1) ⟨2 ^ n + t.val, by omega⟩ w) = _
      rw [h1, h2s]
      by_cases h : u = w
      · have h' : u' = w' := Fin.ext (congrArg (fun x : Fin (2 ^ (n + 1)) => x.val) h)
        simp [h, h']
      · have h' : u' ≠ w' := fun e => h (Fin.ext (congrArg (fun x : Fin (2 ^ n) => x.val) e))
        simp [h, h']
    · let u' : Fin (2 ^ n) := ⟨u.val, hu⟩
      let w' : Fin (2 ^ n) := ⟨w.val - 2 ^ n, sub_pow_lt w hw⟩
      have h1 : sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨t.val, by omega⟩ * huangMat (n + 1) ⟨t.val, by omega⟩ w) =
          huangMat n u' w' := by
        have hcongr : sumFin (R := Int) (2 ^ n) (fun t =>
            huangMat (n + 1) u ⟨t.val, by omega⟩ * huangMat (n + 1) ⟨t.val, by omega⟩ w) =
            sumFin (R := Int) (2 ^ n) (fun t => if w' = t then huangMat n u' t else 0) := by
          apply sumFin_congr; intro t
          simp only [huangMat, hu, hw, t.isLt, ↓reduceDIte]
          by_cases hwt : w' = t
          · have heq : t.val + 2 ^ n = w.val := by
              have := congrArg Fin.val hwt; dsimp only [w'] at this; omega
            simp only [heq, hwt, ↓reduceIte, Int.mul_one]; rfl
          · have hne : t.val + 2 ^ n ≠ w.val := by
              intro e; exact hwt (Fin.ext (by dsimp [w']; omega))
            simp only [hne, hwt, ↓reduceIte, Int.mul_zero]
        rw [hcongr, sumFinInt_single_fn (2 ^ n) w' (fun t => huangMat n u' t)]
      have h2s : sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨2 ^ n + t.val, by omega⟩ * huangMat (n + 1) ⟨2 ^ n + t.val, by omega⟩ w) =
          -(huangMat n u' w') := by
        have hcongr : sumFin (R := Int) (2 ^ n) (fun t =>
            huangMat (n + 1) u ⟨2 ^ n + t.val, by omega⟩ * huangMat (n + 1) ⟨2 ^ n + t.val, by omega⟩ w) =
            sumFin (R := Int) (2 ^ n) (fun t => if u' = t then -(huangMat n t w') else 0) := by
          apply sumFin_congr; intro t
          have hnot : ¬ (2 ^ n + t.val) < 2 ^ n := by omega
          simp only [huangMat, hu, hw, hnot, ↓reduceDIte]
          have hsub : (⟨2 ^ n + t.val - 2 ^ n, sub_pow_lt ⟨2 ^ n + t.val, by omega⟩ hnot⟩ : Fin (2 ^ n)) = t :=
            Fin.ext (by dsimp; omega)
          rw [hsub]
          by_cases hut : u' = t
          · have heq : u.val + 2 ^ n = 2 ^ n + t.val := by
              have := congrArg Fin.val hut; dsimp only [u'] at this; omega
            simp only [heq, hut, ↓reduceIte, Int.one_mul]; rfl
          · have hne : u.val + 2 ^ n ≠ 2 ^ n + t.val := by
              intro e; exact hut (Fin.ext (by dsimp [u']; omega))
            simp only [hne, hut, ↓reduceIte, Int.zero_mul]
        rw [hcongr, sumFinInt_single_fn (2 ^ n) u' (fun t => -(huangMat n t w'))]
      change sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨t.val, by omega⟩ * huangMat (n + 1) ⟨t.val, by omega⟩ w) +
        sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨2 ^ n + t.val, by omega⟩ * huangMat (n + 1) ⟨2 ^ n + t.val, by omega⟩ w) = _
      have hne : u ≠ w := fun e => hw (e ▸ hu)
      rw [h1, h2s, ite_eq_right (fun h => absurd h hne)]; omega
    · let u' : Fin (2 ^ n) := ⟨u.val - 2 ^ n, sub_pow_lt u hu⟩
      let w' : Fin (2 ^ n) := ⟨w.val, hw⟩
      have h1 : sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨t.val, by omega⟩ * huangMat (n + 1) ⟨t.val, by omega⟩ w) =
          huangMat n u' w' := by
        have hcongr : sumFin (R := Int) (2 ^ n) (fun t =>
            huangMat (n + 1) u ⟨t.val, by omega⟩ * huangMat (n + 1) ⟨t.val, by omega⟩ w) =
            sumFin (R := Int) (2 ^ n) (fun t => if u' = t then huangMat n t w' else 0) := by
          apply sumFin_congr; intro t
          simp only [huangMat, hu, hw, t.isLt, ↓reduceDIte]
          by_cases hut : u' = t
          · have heq : u.val = t.val + 2 ^ n := by
              have := congrArg Fin.val hut; dsimp only [u'] at this; omega
            simp only [heq, hut, ↓reduceIte, Int.one_mul]; rfl
          · have hne : u.val ≠ t.val + 2 ^ n := by
              intro e; exact hut (Fin.ext (by dsimp [u']; omega))
            simp only [hne, hut, ↓reduceIte, Int.zero_mul]
        rw [hcongr, sumFinInt_single_fn (2 ^ n) u' (fun t => huangMat n t w')]
      have h2s : sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨2 ^ n + t.val, by omega⟩ * huangMat (n + 1) ⟨2 ^ n + t.val, by omega⟩ w) =
          -(huangMat n u' w') := by
        have hcongr : sumFin (R := Int) (2 ^ n) (fun t =>
            huangMat (n + 1) u ⟨2 ^ n + t.val, by omega⟩ * huangMat (n + 1) ⟨2 ^ n + t.val, by omega⟩ w) =
            sumFin (R := Int) (2 ^ n) (fun t => if w' = t then -(huangMat n u' t) else 0) := by
          apply sumFin_congr; intro t
          have hnot : ¬ (2 ^ n + t.val) < 2 ^ n := by omega
          simp only [huangMat, hu, hw, hnot, ↓reduceDIte]
          have hsub : (⟨2 ^ n + t.val - 2 ^ n, sub_pow_lt ⟨2 ^ n + t.val, by omega⟩ hnot⟩ : Fin (2 ^ n)) = t :=
            Fin.ext (by dsimp; omega)
          rw [hsub]
          by_cases hwt : w' = t
          · have heq : 2 ^ n + t.val = w.val + 2 ^ n := by
              have := congrArg Fin.val hwt; dsimp only [w'] at this; omega
            simp only [heq, hwt, ↓reduceIte, Int.mul_one]; rfl
          · have hne : 2 ^ n + t.val ≠ w.val + 2 ^ n := by
              intro e; exact hwt (Fin.ext (by dsimp [w']; omega))
            simp only [hne, hwt, ↓reduceIte, Int.mul_zero]
        rw [hcongr, sumFinInt_single_fn (2 ^ n) w' (fun t => -(huangMat n u' t))]
      change sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨t.val, by omega⟩ * huangMat (n + 1) ⟨t.val, by omega⟩ w) +
        sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨2 ^ n + t.val, by omega⟩ * huangMat (n + 1) ⟨2 ^ n + t.val, by omega⟩ w) = _
      have hne : u ≠ w := fun e => hu (e ▸ hw)
      rw [h1, h2s, ite_eq_right (fun h => absurd h hne)]; omega
    · let u' : Fin (2 ^ n) := ⟨u.val - 2 ^ n, sub_pow_lt u hu⟩
      let w' : Fin (2 ^ n) := ⟨w.val - 2 ^ n, sub_pow_lt w hw⟩
      have h1 : sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨t.val, by omega⟩ * huangMat (n + 1) ⟨t.val, by omega⟩ w) =
          if u' = w' then 1 else 0 := by
        have hcongr : sumFin (R := Int) (2 ^ n) (fun t =>
            huangMat (n + 1) u ⟨t.val, by omega⟩ * huangMat (n + 1) ⟨t.val, by omega⟩ w) =
            sumFin (R := Int) (2 ^ n) (fun t => if u' = t then (if t = w' then (1 : Int) else 0) else 0) := by
          apply sumFin_congr; intro t
          simp only [huangMat, hu, hw, t.isLt, ↓reduceDIte]
          by_cases hut : u' = t <;> by_cases htw : t = w'
          · have h1e : u.val = t.val + 2 ^ n := by
              have := congrArg Fin.val hut; dsimp only [u'] at this; omega
            have h2e : t.val + 2 ^ n = w.val := by
              have := congrArg Fin.val htw; dsimp only [w'] at this; omega
            simp only [eq_true h1e, eq_true h2e, eq_true hut, eq_true htw, ↓reduceIte, Int.mul_one]
          · have h2n : t.val + 2 ^ n ≠ w.val := by
              intro e; exact htw (Fin.ext (by dsimp [w']; omega))
            simp only [h2n, hut, htw, ↓reduceIte, Int.mul_zero]
          · have h1n : u.val ≠ t.val + 2 ^ n := by
              intro e; exact hut (Fin.ext (by dsimp [u']; omega))
            simp only [h1n, hut, ↓reduceIte, Int.zero_mul]
          · have h1n : u.val ≠ t.val + 2 ^ n := by
              intro e; exact hut (Fin.ext (by dsimp [u']; omega))
            simp only [h1n, hut, ↓reduceIte, Int.zero_mul]
        rw [hcongr, sumFinInt_single_fn (2 ^ n) u' (fun t => if t = w' then 1 else 0)]
      have h2s : sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨2 ^ n + t.val, by omega⟩ * huangMat (n + 1) ⟨2 ^ n + t.val, by omega⟩ w) =
          if u' = w' then (n : Int) else 0 := by
        rw [← ih u' w']
        apply sumFin_congr; intro t
        have hnot : ¬ (2 ^ n + t.val) < 2 ^ n := by omega
        simp only [huangMat, hu, hw, hnot, ↓reduceDIte, Int.neg_mul_neg]
        have hsub : (⟨2 ^ n + t.val - 2 ^ n, sub_pow_lt ⟨2 ^ n + t.val, by omega⟩ hnot⟩ : Fin (2 ^ n)) = t :=
          Fin.ext (by dsimp; omega)
        rw [hsub]
      change sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨t.val, by omega⟩ * huangMat (n + 1) ⟨t.val, by omega⟩ w) +
        sumFin (R := Int) (2 ^ n) (fun t =>
          huangMat (n + 1) u ⟨2 ^ n + t.val, by omega⟩ * huangMat (n + 1) ⟨2 ^ n + t.val, by omega⟩ w) = _
      rw [h1, h2s]
      by_cases h : u = w
      · have h' : u' = w' := Fin.ext (by
          have := congrArg (fun x : Fin (2 ^ (n + 1)) => x.val) h; dsimp [u', w']; omega)
        simp [h, h']; omega
      · have h' : u' ≠ w' := fun e => h (Fin.ext (by
          have := congrArg (fun x : Fin (2 ^ n) => x.val) e; dsimp [u', w'] at this; omega))
        simp [h, h']

/-! ### Part 3: Hao Huang's Hypercube Induced-Subgraph Theorem (ALL `n : Nat`!) -/

/-- HAO HUANG'S THEOREM (ANNALS OF MATHEMATICS, 2019) — UNIVERSAL FOR ALL `n : Nat`!
    For EVERY `n >= 1` and EVERY vertex subset `S subseteq V(Q_n)` with `|S| > 2^(n - 1)`,
    there exists a vertex `u in S` whose induced degree in `Q_n[S]` satisfies
      `deg_{Q_n[S]}(u)^2 >= n`!
    Proved 100% constructively over `Int` / `QuadInt n`, ZERO Mathlib, ZERO reals, ZERO choice! -/
theorem huang_hypercube_theorem_all_n (n : Nat) (hn : 0 < n) (S : Fin (2 ^ n) → Bool)
    (hCard : 2 ^ (n - 1) < cardBool (2 ^ n) S) :
    ∃ u : Fin (2 ^ n), S u = true ∧
      n ≤ degIn (2 ^ n) (hypercubeAdj n) S u * degIn (2 ^ n) (hypercubeAdj n) S u := by
  have hN : (K2Graph.pow n).N = 2 ^ n := K2Graph_pow_N n
  let S' : Fin (K2Graph.pow n).N → Bool := fun u => S ⟨u.val, hN ▸ u.isLt⟩
  have hcard_eq : cardBool (K2Graph.pow n).N S' = cardBool (2 ^ n) S := by
    have hgen : ∀ (m : Nat) (hm : m = 2 ^ n) (p : Fin m → Bool),
        (∀ i : Fin m, p i = S ⟨i.val, hm ▸ i.isLt⟩) → cardBool m p = cardBool (2 ^ n) S := by
      intro m hm p hp
      subst hm
      exact cardBool_congr hp
    exact hgen (K2Graph.pow n).N hN S' (fun _ => rfl)
  have hHalf : (K2Graph.pow n).N < 2 * cardBool (K2Graph.pow n).N S' := by
    rw [hcard_eq, hN]
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => exact absurd hn (Nat.lt_irrefl 0)
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    omega
  rcases BipartiteSignedGraph.bipartite_clifford_power_interlacing
      K2Graph K2Graph_balanced n hn S' hHalf with ⟨u', hu', hdeg'⟩
  let u : Fin (2 ^ n) := ⟨u'.val, hN ▸ u'.isLt⟩
  have hdeg_eq : degIn (K2Graph.pow n).N (K2Graph.pow n).adj S' u' =
                 degIn (2 ^ n) (hypercubeAdj n) S u := by
    unfold degIn
    have hgen : ∀ (m : Nat) (hm : m = 2 ^ n) (p : Fin m → Bool),
        (∀ w : Fin m, p w = (S ⟨w.val, hm ▸ w.isLt⟩ && hypercubeAdj n u ⟨w.val, hm ▸ w.isLt⟩)) →
        cardBool m p = cardBool (2 ^ n) (fun w => S w && hypercubeAdj n u w) := by
      intro m hm p hp
      subst hm
      exact cardBool_congr hp
    apply hgen (K2Graph.pow n).N hN
    intro w
    congr 1
    exact K2Graph_pow_adj_eq n u ⟨w.val, hN ▸ w.isLt⟩
  rw [hdeg_eq, show K2Graph.c = 1 from rfl, Nat.one_mul] at hdeg'
  exact ⟨u, hu', hdeg'⟩

/-! ### Part 4: Full Boolean Sensitivity Conjecture (`s(f)^2 >= deg(f)` for ALL `n : Nat`!) -/

/-- Helper: `u / 2^i < 2^(n - i)` for `u < 2^n` and `i < n`. -/
private theorem div_pow_lt_pow_sub {n : Nat} (u : Fin (2 ^ n)) (i : Fin n) :
    u.val / 2 ^ i.val < 2 ^ (n - i.val) := by
  have hpow : 2 ^ n = 2 ^ i.val * 2 ^ (n - i.val) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.isLt)]
  have hu : u.val < 2 ^ i.val * 2 ^ (n - i.val) := hpow ▸ u.isLt
  exact nat_div_lt_of_lt_mul hu

/-- Flip bit `i` of vertex `u : Fin (2 ^ n)` using pure `Nat` arithmetic. -/
def flipBit {n : Nat} (u : Fin (2 ^ n)) (i : Fin n) : Fin (2 ^ n) :=
  if h : bitOf u.val i.val then
    ⟨u.val - 2 ^ i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) u.isLt⟩
  else
    ⟨u.val + 2 ^ i.val, by
      unfold bitOf at h
      have hmod0 : (u.val / 2 ^ i.val) % 2 = 0 := by
        have hlt2 : (u.val / 2 ^ i.val) % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases h1 : (u.val / 2 ^ i.val) % 2 = 1
        · exact absurd (beq_iff_eq.mpr h1) h
        · omega
      have hpow_split : 2 ^ n = 2 ^ (n - i.val) * 2 ^ i.val := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt i.isLt)]
      have hpos : 0 < 2 ^ i.val := Nat.pow_pos (by decide)
      have hq_lt : u.val / 2 ^ i.val < 2 ^ (n - i.val) := div_pow_lt_pow_sub u i
      have heven : 2 ^ (n - i.val) % 2 = 0 := by
        cases hni : n - i.val with
        | zero => have := i.isLt; omega
        | succ k => rw [Nat.pow_succ]; omega
      have h1 : (u.val / 2 ^ i.val + 2) * 2 ^ i.val ≤ 2 ^ (n - i.val) * 2 ^ i.val :=
        Nat.mul_le_mul_right _ (by omega)
      have hdiv_mod : u.val = (u.val / 2 ^ i.val) * 2 ^ i.val + u.val % 2 ^ i.val := by
        have := Nat.div_add_mod u.val (2 ^ i.val)
        rw [Nat.mul_comm] at this; omega
      have hrem : u.val % 2 ^ i.val < 2 ^ i.val := Nat.mod_lt _ hpos
      rw [Nat.add_mul] at h1
      omega⟩

private theorem div_of_pow_mul (u i j : Nat) (hij : i < j) :
    u / 2 ^ i = (u / 2 ^ j) * 2 ^ (j - i) + (u % 2 ^ j) / 2 ^ i := by
  have hpow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hij)]
  have hpos_i : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hdm : u = 2 ^ i * ((u / 2 ^ j) * 2 ^ (j - i)) + u % 2 ^ j := by
    calc
      u = 2 ^ j * (u / 2 ^ j) + u % 2 ^ j := (Nat.div_add_mod u (2 ^ j)).symm
      _ = (2 ^ i * 2 ^ (j - i)) * (u / 2 ^ j) + u % 2 ^ j := by
          congr 1; exact congrArg (fun z => z * (u / 2 ^ j)) hpow
      _ = 2 ^ i * ((u / 2 ^ j) * 2 ^ (j - i)) + u % 2 ^ j := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (j - i)) (u / 2 ^ j)]
  calc
    u / 2 ^ i = (2 ^ i * ((u / 2 ^ j) * 2 ^ (j - i)) + u % 2 ^ j) / 2 ^ i := by rw [← hdm]
    _ = (u / 2 ^ j) * 2 ^ (j - i) + (u % 2 ^ j) / 2 ^ i := Nat.mul_add_div hpos_i _ _

/-- Bitwise specification of `flipBit`: flips bit `i`, preserves all bits `j != i`! -/
theorem bitOf_flipBit {n : Nat} (u : Fin (2 ^ n)) (i j : Fin n) :
    bitOf (flipBit u i).val j.val = (if j = i then !(bitOf u.val j.val) else bitOf u.val j.val) := by
  have hpos_i : 0 < 2 ^ i.val := Nat.pow_pos (by decide)
  have hpos_j : 0 < 2 ^ j.val := Nat.pow_pos (by decide)
  have hge1_of_odd : ∀ x : Nat, x % 2 = 1 → 1 ≤ x := by intro x hx; omega
  unfold flipBit
  by_cases hbi : bitOf u.val i.val = true
  · simp only [hbi, ↓reduceDIte]
    have hmod1 : (u.val / 2 ^ i.val) % 2 = 1 := beq_iff_eq.mp hbi
    have hge : 2 ^ i.val ≤ u.val := by
      have hdm := Nat.div_add_mod u.val (2 ^ i.val)
      have hq1 : 1 ≤ u.val / 2 ^ i.val := hge1_of_odd _ hmod1
      have h1 : 2 ^ i.val * 1 ≤ 2 ^ i.val * (u.val / 2 ^ i.val) := Nat.mul_le_mul_left _ hq1
      rw [Nat.mul_one] at h1; omega
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, hbi, Bool.not_true]
      unfold bitOf
      have hdiv : (u.val - 2 ^ j.val) / 2 ^ j.val = u.val / 2 ^ j.val - 1 := by
        have hdm := Nat.div_add_mod u.val (2 ^ j.val)
        have hq : 1 ≤ u.val / 2 ^ j.val := hge1_of_odd _ hmod1
        have hmul_sub : 2 ^ j.val * (u.val / 2 ^ j.val - 1) + 2 ^ j.val = 2 ^ j.val * (u.val / 2 ^ j.val) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : 2 ^ j.val ≤ 2 ^ j.val * (u.val / 2 ^ j.val) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have heq : u.val - 2 ^ j.val = 2 ^ j.val * (u.val / 2 ^ j.val - 1) + u.val % 2 ^ j.val := by omega
        rw [heq, Nat.mul_add_div hpos_j, Nat.div_eq_of_lt (Nat.mod_lt _ hpos_j), Nat.add_zero]
      rw [hdiv]
      have : (u.val / 2 ^ j.val - 1) % 2 = 0 := by omega
      rw [this]; rfl
    · simp only [hji, ↓reduceIte]
      by_cases hlt : j.val < i.val
      · have hpow : 2 ^ i.val = 2 ^ (j.val + 1) * 2 ^ (i.val - (j.val + 1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        have h2j : 2 ^ i.val = 2 ^ j.val * (2 * 2 ^ (i.val - (j.val + 1))) := by
          rw [hpow, Nat.pow_succ, Nat.mul_assoc]
        have hqge : 2 * 2 ^ (i.val - (j.val + 1)) ≤ u.val / 2 ^ j.val := by
          have hdm := Nat.div_add_mod u.val (2 ^ j.val)
          have hrem := Nat.mod_lt u.val hpos_j
          have h1 : 2 ^ j.val * (2 * 2 ^ (i.val - (j.val + 1))) < 2 ^ j.val * (u.val / 2 ^ j.val + 1) := by
            rw [Nat.mul_add, Nat.mul_one, ← h2j]; omega
          have h2 := nat_lt_of_mul_lt_mul_left h1; omega
        unfold bitOf
        have hdiv : (u.val - 2 ^ i.val) / 2 ^ j.val =
            u.val / 2 ^ j.val - 2 * 2 ^ (i.val - (j.val + 1)) := by
          have hdm := Nat.div_add_mod u.val (2 ^ j.val)
          have heq : u.val - 2 ^ i.val =
              2 ^ j.val * (u.val / 2 ^ j.val - 2 * 2 ^ (i.val - (j.val + 1))) + u.val % 2 ^ j.val := by
            rw [Nat.mul_sub_left_distrib, ← h2j]
            have : 2 ^ i.val ≤ 2 ^ j.val * (u.val / 2 ^ j.val) := by
              rw [h2j]; exact Nat.mul_le_mul_left _ hqge
            omega
          rw [heq, Nat.mul_add_div hpos_j, Nat.div_eq_of_lt (Nat.mod_lt _ hpos_j), Nat.add_zero]
        rw [hdiv]
        have heven : (u.val / 2 ^ j.val - 2 * 2 ^ (i.val - (j.val + 1))) % 2 = (u.val / 2 ^ j.val) % 2 := by omega
        rw [heven]
      · have hgt : i.val < j.val := by
          have hne : j.val ≠ i.val := fun e => hji (Fin.ext e)
          omega
        unfold bitOf
        have hdiv : (u.val - 2 ^ i.val) / 2 ^ j.val = u.val / 2 ^ j.val := by
          have hrem_ge : 2 ^ i.val ≤ u.val % 2 ^ j.val := by
            have hdiv_i := div_of_pow_mul u.val i.val j.val hgt
            have h2pow_even : 2 ^ (j.val - i.val) % 2 = 0 := by
              cases hk : j.val - i.val with
              | zero => omega
              | succ k => rw [Nat.pow_succ]; omega
            have hrem_div_odd : ((u.val % 2 ^ j.val) / 2 ^ i.val) % 2 = 1 := by
              rw [hdiv_i] at hmod1
              have hprod_even : ((u.val / 2 ^ j.val) * 2 ^ (j.val - i.val)) % 2 = 0 := by
                rw [Nat.mul_mod, h2pow_even, Nat.mul_zero]
              omega
            have hq1 : 1 ≤ (u.val % 2 ^ j.val) / 2 ^ i.val := hge1_of_odd _ hrem_div_odd
            have hdm_r := Nat.div_add_mod (u.val % 2 ^ j.val) (2 ^ i.val)
            have h1 : 2 ^ i.val * 1 ≤ 2 ^ i.val * ((u.val % 2 ^ j.val) / 2 ^ i.val) :=
              Nat.mul_le_mul_left _ hq1
            rw [Nat.mul_one] at h1; omega
          have hdm_j := Nat.div_add_mod u.val (2 ^ j.val)
          have heq : u.val - 2 ^ i.val = 2 ^ j.val * (u.val / 2 ^ j.val) + (u.val % 2 ^ j.val - 2 ^ i.val) := by omega
          have hlt_rem : u.val % 2 ^ j.val - 2 ^ i.val < 2 ^ j.val := by
            have := Nat.mod_lt u.val hpos_j; omega
          rw [heq, Nat.mul_add_div hpos_j, Nat.div_eq_of_lt hlt_rem, Nat.add_zero]
        rw [hdiv]
  · simp only [eq_false hbi, ↓reduceDIte]
    have hbiF : bitOf u.val i.val = false := by cases h : bitOf u.val i.val <;> simp_all
    have hmod0 : (u.val / 2 ^ i.val) % 2 = 0 := by
      unfold bitOf at hbiF
      have hlt2 : (u.val / 2 ^ i.val) % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h1 : (u.val / 2 ^ i.val) % 2 = 1
      · rw [h1] at hbiF; cases hbiF
      · omega
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, hbiF, Bool.not_false]
      unfold bitOf
      have hdiv : (u.val + 2 ^ j.val) / 2 ^ j.val = u.val / 2 ^ j.val + 1 := by
        rw [Nat.add_div_right _ hpos_j]
      rw [hdiv]
      have : (u.val / 2 ^ j.val + 1) % 2 = 1 := by omega
      rw [this]; rfl
    · simp only [hji, ↓reduceIte]
      by_cases hlt : j.val < i.val
      · have hpow : 2 ^ i.val = 2 ^ j.val * (2 * 2 ^ (i.val - (j.val + 1))) := by
          have : 2 ^ i.val = 2 ^ (j.val + 1) * 2 ^ (i.val - (j.val + 1)) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [this, Nat.pow_succ, Nat.mul_assoc]
        unfold bitOf
        have hdiv : (u.val + 2 ^ i.val) / 2 ^ j.val =
            u.val / 2 ^ j.val + 2 * 2 ^ (i.val - (j.val + 1)) := by
          rw [hpow, Nat.mul_comm (2 ^ j.val), Nat.add_mul_div_right _ _ hpos_j]
        rw [hdiv]
        have : (u.val / 2 ^ j.val + 2 * 2 ^ (i.val - (j.val + 1))) % 2 = (u.val / 2 ^ j.val) % 2 := by omega
        rw [this]
      · have hgt : i.val < j.val := by
          have hne : j.val ≠ i.val := fun e => hji (Fin.ext e)
          omega
        unfold bitOf
        have hdiv : (u.val + 2 ^ i.val) / 2 ^ j.val = u.val / 2 ^ j.val := by
          have hpow : 2 ^ j.val = 2 ^ i.val * 2 ^ (j.val - i.val) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hrem_lt : u.val % 2 ^ j.val + 2 ^ i.val < 2 ^ j.val := by
            have hdiv_i := div_of_pow_mul u.val i.val j.val hgt
            have h2pow_even : 2 ^ (j.val - i.val) % 2 = 0 := by
              cases hk : j.val - i.val with
              | zero => omega
              | succ k => rw [Nat.pow_succ]; omega
            have hrem_div_even : ((u.val % 2 ^ j.val) / 2 ^ i.val) % 2 = 0 := by
              rw [hdiv_i] at hmod0
              have hprod_even : ((u.val / 2 ^ j.val) * 2 ^ (j.val - i.val)) % 2 = 0 := by
                rw [Nat.mul_mod, h2pow_even, Nat.mul_zero]
              omega
            have hrem_q_lt : (u.val % 2 ^ j.val) / 2 ^ i.val < 2 ^ (j.val - i.val) := by
              have hltj : u.val % 2 ^ j.val < 2 ^ i.val * 2 ^ (j.val - i.val) :=
                hpow ▸ Nat.mod_lt u.val hpos_j
              exact nat_div_lt_of_lt_mul hltj
            have hq2 : (u.val % 2 ^ j.val) / 2 ^ i.val + 2 ≤ 2 ^ (j.val - i.val) := by omega
            have hdm_r := Nat.div_add_mod (u.val % 2 ^ j.val) (2 ^ i.val)
            have hrm := Nat.mod_lt (u.val % 2 ^ j.val) hpos_i
            have h1 : 2 ^ i.val * ((u.val % 2 ^ j.val) / 2 ^ i.val + 2) ≤ 2 ^ i.val * 2 ^ (j.val - i.val) :=
              Nat.mul_le_mul_left _ hq2
            rw [Nat.mul_add, ← hpow] at h1
            omega
          have hdm_j := Nat.div_add_mod u.val (2 ^ j.val)
          have heq : u.val + 2 ^ i.val = 2 ^ j.val * (u.val / 2 ^ j.val) + (u.val % 2 ^ j.val + 2 ^ i.val) := by omega
          rw [heq, Nat.mul_add_div hpos_j, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
        rw [hdiv]

theorem flipBit_inj {n : Nat} (u : Fin (2 ^ n)) {i j : Fin n}
    (h : flipBit u i = flipBit u j) : i = j := by
  by_cases hij : i = j
  · exact hij
  · have hb := congrArg (fun x : Fin (2 ^ n) => bitOf x.val i.val) h
    rw [bitOf_flipBit u i i, bitOf_flipBit u j i] at hb
    simp only [↓reduceIte, hij] at hb
    cases h1 : bitOf u.val i.val <;> simp [h1] at hb

theorem hammingDist_flipBit {n : Nat} (u : Fin (2 ^ n)) (i : Fin n) :
    hammingDist n u (flipBit u i) = 1 := by
  unfold hammingDist
  have hcongr : cardBool n (fun j => bitOf u.val j.val != bitOf (flipBit u i).val j.val) =
      cardBool n (fun j => j == i) := by
    apply cardBool_congr; intro j
    rw [bitOf_flipBit u i j]
    by_cases h : j = i
    · subst h; rw [fin_beq_self]; simp only [↓reduceIte]; cases bitOf u.val j.val <;> rfl
    · rw [fin_beq_eq_false h]; simp only [h, ↓reduceIte]; cases bitOf u.val j.val <;> rfl
  rw [hcongr]
  have h1 : (cardBool n (fun j => j == i) : Int) = 1 := by
    rw [← cardBool_sumInt]
    have h2 : sumFin (R := Int) n (fun j => if (j == i) = true then (1 : Int) else 0) =
        sumFin (R := Int) n (fun j => if i = j then (1 : Int) else 0) := by
      apply sumFin_congr; intro j
      by_cases h : i = j
      · subst h; rw [fin_beq_self]; simp only [↓reduceIte]
      · have h' : j ≠ i := fun e => h e.symm
        rw [fin_beq_eq_false h']; simp [h]
    rw [h2, sumFinInt_single_fn n i (fun _ => 1)]
  omega

/-- Every vertex at Hamming distance 1 from `u` is `flipBit u i` for some `i : Fin n`. -/
theorem exists_flipBit_of_hammingDist_one {n : Nat} {u w : Fin (2 ^ n)}
    (h : hammingDist n u w = 1) : ∃ i : Fin n, w = flipBit u i := by
  have hpos : 0 < cardBool n (fun j => bitOf u.val j.val != bitOf w.val j.val) := by
    unfold hammingDist at h; omega
  rcases exists_true_of_cardBool_pos hpos with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  apply (hammingDist_zero_iff n w (flipBit u i)).mp
  have hother : ∀ j : Fin n, j ≠ i → bitOf u.val j.val = bitOf w.val j.val := by
    intro j hji
    by_cases hbit : bitOf u.val j.val = bitOf w.val j.val
    · exact hbit
    · have hj : (bitOf u.val j.val != bitOf w.val j.val) = true := by
        cases h1 : bitOf u.val j.val <;> cases h2 : bitOf w.val j.val <;> simp_all
      have hge2 : 2 ≤ cardBool n (fun k => bitOf u.val k.val != bitOf w.val k.val) := by
        have hsum : (cardBool n (fun k => bitOf u.val k.val != bitOf w.val k.val) : Int) ≥ 2 := by
          rw [← cardBool_sumInt]
          cases n with
          | zero => exact Fin.elim0 i
          | succ n' =>
            rw [sumFin_split (R := Int) i]
            simp only [hi, ↓reduceIte]
            have hex : ∃ j' : Fin n', skipIdx i j' = j := by
              by_cases hlt : j.val < i.val
              · refine ⟨⟨j.val, by omega⟩, ?_⟩
                unfold skipIdx; simp [hlt]
              · have hgt : i.val < j.val := by
                  have : j.val ≠ i.val := fun e => hji (Fin.ext e)
                  omega
                refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, ?_⟩
                unfold skipIdx
                have hnot : ¬ j.val - 1 < i.val := by omega
                simp only [hnot, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
            rcases hex with ⟨j', rfl⟩
            have hge1 : 1 ≤ sumFin (R := Int) n' (fun k' =>
                if (bitOf u.val (skipIdx i k').val != bitOf w.val (skipIdx i k').val) = true then (1 : Int) else 0) := by
              cases n' with
              | zero => exact Fin.elim0 j'
              | succ n'' =>
                rw [sumFin_split (R := Int) j']
                simp only [hj, ↓reduceIte]
                have hnn : 0 ≤ sumFin (R := Int) n'' (fun k'' =>
                    if (bitOf u.val (skipIdx i (skipIdx j' k'')).val != bitOf w.val (skipIdx i (skipIdx j' k'')).val) = true
                    then (1 : Int) else 0) :=
                  sumFin_nonneg (R := Int) (fun _ => by split <;> decide)
                change 1 ≤ (1 : Int) + _
                omega
            change (1 : Int) + _ ≥ 2
            omega
        omega
      unfold hammingDist at h; omega
  unfold hammingDist
  have hcongr : cardBool n (fun j => bitOf w.val j.val != bitOf (flipBit u i).val j.val) =
      cardBool n (fun _ => false) := by
    apply cardBool_congr; intro j
    rw [bitOf_flipBit u i j]
    by_cases hji : j = i
    · subst hji
      cases h1 : bitOf u.val j.val <;> cases h2 : bitOf w.val j.val <;> simp_all
    · simp [hji, hother j hji]
  rw [hcongr]
  clear hcongr hother hi hpos h u w i
  induction n with
  | zero => rfl
  | succ k ih => simp [cardBool, ih]

/-- Parity of `u` on coordinate subset `T : Fin n → Bool`. -/
def parityOn : (n : Nat) → (Fin n → Bool) → Fin (2 ^ n) → Bool
  | 0, _, _ => false
  | n + 1, T, u =>
    let rest := parityOn n (fun i => T i.castSucc) ⟨u.val % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    if T (Fin.last n) then xor rest (bitOf u.val n) else rest

theorem bitOf_mod_pow (u i n : Nat) (h : i < n) : bitOf (u % 2 ^ n) i = bitOf u i := by
  unfold bitOf
  have hdiv := div_of_pow_mul u i n h
  have h2pow_even : 2 ^ (n - i) % 2 = 0 := by
    cases hk : n - i with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; omega
  have hprod_even : ((u / 2 ^ n) * 2 ^ (n - i)) % 2 = 0 := by
    rw [Nat.mul_mod, h2pow_even, Nat.mul_zero]
  rw [hdiv]
  have : ((u / 2 ^ n) * 2 ^ (n - i) + (u % 2 ^ n) / 2 ^ i) % 2 = ((u % 2 ^ n) / 2 ^ i) % 2 := by omega
  rw [this]

/-- Parity flips on `flipBit u i` iff `T i = true`! -/
theorem parityOn_flipBit (n : Nat) (T : Fin n → Bool) (u : Fin (2 ^ n)) (i : Fin n) :
    parityOn n T (flipBit u i) = if T i then !(parityOn n T u) else parityOn n T u := by
  suffices hgen : ∀ (m : Nat) (Tm : Fin m → Bool) (a b : Fin (2 ^ m)),
      (∀ k : Fin m, bitOf b.val k.val = if k.val = i.val then !(bitOf a.val k.val) else bitOf a.val k.val) →
      parityOn m Tm b =
        (if h : i.val < m then (if Tm ⟨i.val, h⟩ then !(parityOn m Tm a) else parityOn m Tm a)
         else parityOn m Tm a) by
    have h1 := hgen n T u (flipBit u i) (fun k => by
      rw [bitOf_flipBit u i k]
      by_cases hk : k = i
      · subst hk; simp
      · have hne : k.val ≠ i.val := fun e => hk (Fin.ext e)
        simp [hk, hne])
    simp only [i.isLt, ↓reduceDIte] at h1
    exact h1
  intro m
  induction m with
  | zero => intro _ _ _ _; simp [parityOn]
  | succ m ihm =>
    intro Tm a b hbits
    let a' : Fin (2 ^ m) := ⟨a.val % 2 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    let b' : Fin (2 ^ m) := ⟨b.val % 2 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have hbits' : ∀ k : Fin m, bitOf b'.val k.val =
        if k.val = i.val then !(bitOf a'.val k.val) else bitOf a'.val k.val := by
      intro k
      dsimp only [a', b']
      rw [bitOf_mod_pow _ _ _ k.isLt, bitOf_mod_pow _ _ _ k.isLt]
      exact hbits k.castSucc
    have hrec := ihm (fun k => Tm k.castSucc) a' b' hbits'
    have hlast_bit := hbits (Fin.last m)
    simp only [Fin.val_last] at hlast_bit
    simp only [parityOn]
    by_cases hlt : i.val < m
    · have hlt1 : i.val < m + 1 := by omega
      have hne : m ≠ i.val := by omega
      simp only [hlt, hlt1, hne, ↓reduceDIte, ↓reduceIte] at hrec hlast_bit ⊢
      rw [hrec, hlast_bit]
      have hT : Tm ⟨i.val, hlt1⟩ = Tm (⟨i.val, hlt⟩ : Fin m).castSucc := rfl
      rw [hT]
      cases Tm (Fin.last m) <;> cases Tm (⟨i.val, hlt⟩ : Fin m).castSucc <;>
      cases parityOn m (fun k => Tm k.castSucc) a' <;> cases bitOf a.val m <;> rfl
    · by_cases heq : i.val = m
      · have hlt1 : i.val < m + 1 := by omega
        have hrec' : parityOn m (fun k => Tm k.castSucc) b' = parityOn m (fun k => Tm k.castSucc) a' := by
          simp only [hlt, ↓reduceDIte] at hrec; exact hrec
        have hlast' : bitOf b.val m = !(bitOf a.val m) := by
          simp only [eq_true heq.symm, ↓reduceIte] at hlast_bit; exact hlast_bit
        simp only [hlt1, ↓reduceDIte]
        rw [hrec', hlast']
        have hT : Tm ⟨i.val, hlt1⟩ = Tm (Fin.last m) := congrArg Tm (Fin.ext heq)
        rw [hT]
        cases Tm (Fin.last m) <;> cases parityOn m (fun k => Tm k.castSucc) a' <;>
        cases bitOf a.val m <;> rfl
      · have hlt1 : ¬ i.val < m + 1 := by omega
        have hne : m ≠ i.val := by omega
        simp only [hlt, hlt1, hne, ↓reduceDIte, ↓reduceIte] at hrec hlast_bit ⊢
        rw [hrec, hlast_bit]

/-- Exact integer Walsh-Fourier coefficient `2^n * f_hat(T)` (zero division, zero floats!). -/
def walshCoeff (n : Nat) (f : Fin (2 ^ n) → Bool) (T : Fin n → Bool) : Int :=
  sumFin (R := Int) (2 ^ n) (fun u =>
    (if f u then (-1 : Int) else 1) * (if parityOn n T u then (-1 : Int) else 1))

/-- Local sensitivity of Boolean function `f : Q_n → Bool` at vertex `u`. -/
def sens (n : Nat) (f : Fin (2 ^ n) → Bool) (u : Fin (2 ^ n)) : Nat :=
  cardBool n (fun i => f u != f (flipBit u i))

/-- Induced degree in `Q_n[S]` equals the number of coordinate flips staying inside `S`. -/
theorem degIn_hypercube_eq_flips (n : Nat) (S : Fin (2 ^ n) → Bool) (u : Fin (2 ^ n)) :
    degIn (2 ^ n) (hypercubeAdj n) S u = cardBool n (fun i => S (flipBit u i)) := by
  unfold degIn
  apply Int.ofNat.inj
  change (cardBool (2 ^ n) (fun w => S w && hypercubeAdj n u w) : Int) =
         (cardBool n (fun i => S (flipBit u i)) : Int)
  rw [← cardBool_sumInt, ← cardBool_sumInt]
  have h1 : sumFin (R := Int) (2 ^ n) (fun w => if (S w && hypercubeAdj n u w) = true then (1 : Int) else 0) =
      sumFin (R := Int) (2 ^ n) (fun w =>
        sumFin (R := Int) n (fun i => if w = flipBit u i then (if S (flipBit u i) then (1 : Int) else 0) else 0)) := by
    apply sumFin_congr; intro w
    by_cases hdist : hammingDist n u w = 1
    · rcases exists_flipBit_of_hammingDist_one hdist with ⟨i0, rfl⟩
      have hadj : hypercubeAdj n u (flipBit u i0) = true := beq_iff_eq.mpr hdist
      rw [hadj, Bool.and_true]
      have hcongr : sumFin (R := Int) n (fun i =>
          if flipBit u i0 = flipBit u i then (if S (flipBit u i) then (1 : Int) else 0) else 0) =
          sumFin (R := Int) n (fun i =>
            if i0 = i then (if S (flipBit u i) then (1 : Int) else 0) else 0) := by
        apply sumFin_congr; intro i
        by_cases h : i0 = i
        · subst h; simp
        · have hne : flipBit u i0 ≠ flipBit u i := fun e => h (flipBit_inj u e)
          simp [h, hne]
      rw [hcongr, sumFinInt_single_fn n i0 (fun i => if S (flipBit u i) then (1 : Int) else 0)]
    · have hadj : hypercubeAdj n u w = false := beq_eq_false_iff_ne.mpr hdist
      rw [hadj, Bool.and_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      calc
        sumFin (R := Int) n (fun i => if w = flipBit u i then (if S (flipBit u i) then (1 : Int) else 0) else 0)
          = sumFin (R := Int) n (fun _ => (0 : Int)) := by
            apply sumFin_congr; intro i
            have hne : w ≠ flipBit u i := by
              intro e; subst e; exact hdist (hammingDist_flipBit u i)
            simp [hne]
        _ = 0 := sumFin_zero (R := Int) n
  rw [h1, sumFin_comm (R := Int)]
  apply sumFin_congr; intro i
  exact sumFin_single (R := Int) (2 ^ n) (flipBit u i) (if S (flipBit u i) then 1 else 0)

/-- HUANG'S SENSITIVITY THEOREM (FULL-DEGREE CASE, ALL `n : Nat`):
    If a Boolean function `f : Q_n → Bool` has nonzero top Walsh-Fourier coefficient
    (`walshCoeff n f (fun _ => true) != 0`), then `exists u, n <= sens(f, u)^2`! -/
theorem huang_sensitivity_full_degree (n : Nat) (f : Fin (2 ^ n) → Bool)
    (hTop : walshCoeff n f (fun _ => true) ≠ 0) :
    ∃ u : Fin (2 ^ n), n ≤ sens n f u * sens n f u := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨⟨0, Nat.zero_lt_one⟩, Nat.zero_le _⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let S : Fin (2 ^ n) → Bool := fun u => f u == parityOn n (fun _ => true) u
  have hwalsh : walshCoeff n f (fun _ => true) =
      (cardBool (2 ^ n) S : Int) - (cardBool (2 ^ n) (fun u => !(S u)) : Int) := by
    unfold walshCoeff
    rw [← cardBool_sumInt, ← cardBool_sumInt]
    have hsub : sumFin (R := Int) (2 ^ n) (fun u => if S u then (1 : Int) else 0) -
        sumFin (R := Int) (2 ^ n) (fun u => if !(S u) then (1 : Int) else 0) =
        sumFin (R := Int) (2 ^ n) (fun u => (if S u then (1 : Int) else 0) + -(if !(S u) then (1 : Int) else 0)) := by
      rw [sumFinInt_add, sumFinInt_neg]; omega
    rw [hsub]
    apply sumFin_congr; intro u
    dsimp only [S]
    have hpt : ∀ a b : Bool,
        (if a then (-1 : Int) else 1) * (if b then (-1 : Int) else 1) =
        (if (a == b) then (1 : Int) else 0) + -(if !(a == b) then (1 : Int) else 0) := by
      intro a b; cases a <;> cases b <;> rfl
    exact hpt _ _
  have hsum : cardBool (2 ^ n) S + cardBool (2 ^ n) (fun u => !(S u)) = 2 ^ n :=
    cardBool_add_compl (2 ^ n) S
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hcases : 2 ^ (n - 1) < cardBool (2 ^ n) S ∨ 2 ^ (n - 1) < cardBool (2 ^ n) (fun u => !(S u)) := by
    omega
  rcases hcases with hSbig | hScbig
  · rcases huang_hypercube_theorem_all_n n hn S hSbig with ⟨u, hu, hdeg⟩
    refine ⟨u, ?_⟩
    have hle : degIn (2 ^ n) (hypercubeAdj n) S u ≤ sens n f u := by
      rw [degIn_hypercube_eq_flips]
      unfold sens
      apply cardBool_mono; intro i hi
      dsimp only [S] at hu hi
      have hfu : f u = parityOn n (fun _ => true) u := beq_iff_eq.mp hu
      have hfi : f (flipBit u i) = parityOn n (fun _ => true) (flipBit u i) := beq_iff_eq.mp hi
      rw [hfu, hfi, parityOn_flipBit]
      simp only [↓reduceIte]
      cases parityOn n (fun _ => true) u <;> decide
    exact Nat.le_trans hdeg (Nat.mul_le_mul hle hle)
  · let Sc : Fin (2 ^ n) → Bool := fun u => !(S u)
    rcases huang_hypercube_theorem_all_n n hn Sc hScbig with ⟨u, hu, hdeg⟩
    refine ⟨u, ?_⟩
    have hle : degIn (2 ^ n) (hypercubeAdj n) Sc u ≤ sens n f u := by
      rw [degIn_hypercube_eq_flips]
      unfold sens
      apply cardBool_mono; intro i hi
      dsimp only [Sc, S] at hu hi
      have hfu : f u = !(parityOn n (fun _ => true) u) := by
        cases h1 : f u <;> cases h2 : parityOn n (fun _ => true) u <;> simp_all
      have hfi : f (flipBit u i) = !(parityOn n (fun _ => true) (flipBit u i)) := by
        cases h1 : f (flipBit u i) <;> cases h2 : parityOn n (fun _ => true) (flipBit u i) <;> simp_all
      rw [hfu, hfi, parityOn_flipBit]
      simp only [↓reduceIte]
      cases parityOn n (fun _ => true) u <;> decide
    exact Nat.le_trans hdeg (Nat.mul_le_mul hle hle)

/-! ### Subcube Bit-Insertion & Full Sensitivity Conjecture (ALL `n`, ALL `f`, ALL `T`) -/

/-- Insert bit `b` at coordinate `j : Fin (n + 1)` into `u : Fin (2 ^ n)`. -/
def insertBit {n : Nat} (j : Fin (n + 1)) (b : Bool) (u : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨(u.val / 2 ^ j.val) * 2 ^ (j.val + 1) + (if b then 2 ^ j.val else 0) + u.val % 2 ^ j.val, by
    have hpos : 0 < 2 ^ j.val := Nat.pow_pos (by decide)
    have hrem : u.val % 2 ^ j.val < 2 ^ j.val := Nat.mod_lt _ hpos
    have h1 : (u.val / 2 ^ j.val) * 2 ^ (j.val + 1) = 2 * ((u.val / 2 ^ j.val) * 2 ^ j.val) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have hq_bound : (u.val / 2 ^ j.val + 1) * 2 ^ j.val ≤ 2 ^ n := by
      have hpow : 2 ^ n = 2 ^ j.val * 2 ^ (n - j.val) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by have := j.isLt; omega)]
      have hqlt : u.val / 2 ^ j.val < 2 ^ (n - j.val) := by
        have hu : u.val < 2 ^ j.val * 2 ^ (n - j.val) := hpow ▸ u.isLt
        exact nat_div_lt_of_lt_mul hu
      have hm := Nat.mul_le_mul_right (2 ^ j.val) (show u.val / 2 ^ j.val + 1 ≤ 2 ^ (n - j.val) by omega)
      rw [Nat.mul_comm (2 ^ j.val)] at hpow
      omega
    have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [Nat.add_mul, Nat.one_mul] at hq_bound
    cases b <;> simp <;> omega⟩

theorem bitOf_insertBit {n : Nat} (j : Fin (n + 1)) (b : Bool) (u : Fin (2 ^ n)) (k : Fin (n + 1)) :
    bitOf (insertBit j b u).val k.val =
      if k.val < j.val then bitOf u.val k.val
      else if k.val = j.val then b
      else bitOf u.val (k.val - 1) := by
  have hpos_j : 0 < 2 ^ j.val := Nat.pow_pos (by decide)
  have hpos_k : 0 < 2 ^ k.val := Nat.pow_pos (by decide)
  have hrem_j : u.val % 2 ^ j.val < 2 ^ j.val := Nat.mod_lt _ hpos_j
  unfold insertBit; dsimp only
  let q := u.val / 2 ^ j.val
  let r := u.val % 2 ^ j.val
  let bv := if b then 2 ^ j.val else 0
  change bitOf (q * 2 ^ (j.val + 1) + bv + r) k.val = _
  by_cases hlt : k.val < j.val
  · simp only [hlt, ↓reduceIte]
    have hpow : 2 ^ j.val = 2 ^ k.val * (2 * 2 ^ (j.val - (k.val + 1))) := by
      have : 2 ^ j.val = 2 ^ (k.val + 1) * 2 ^ (j.val - (k.val + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [this, Nat.pow_succ, Nat.mul_assoc]
    have hdiv_r : (q * 2 ^ (j.val + 1) + bv + r) / 2 ^ k.val =
        (q * 2 + (if b then 1 else 0)) * (2 * 2 ^ (j.val - (k.val + 1))) + r / 2 ^ k.val := by
      have heq : q * 2 ^ (j.val + 1) + bv + r =
          2 ^ k.val * ((q * 2 + (if b then 1 else 0)) * (2 * 2 ^ (j.val - (k.val + 1)))) + r := by
        have h1 : q * 2 ^ (j.val + 1) + bv = (q * 2 + (if b then 1 else 0)) * 2 ^ j.val := by
          dsimp only [bv]
          have hq2 : q * 2 ^ (j.val + 1) = q * 2 * 2 ^ j.val := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ j.val) 2, Nat.mul_assoc]
          rw [hq2, Nat.add_mul]
          cases b <;> simp
        rw [h1, hpow, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ k.val), Nat.mul_assoc]
      rw [heq, Nat.mul_add_div hpos_k]
    have hmod1 : ((q * 2 + (if b then 1 else 0)) * (2 * 2 ^ (j.val - (k.val + 1))) + r / 2 ^ k.val) % 2 =
        (r / 2 ^ k.val) % 2 := by
      have : ((q * 2 + (if b then 1 else 0)) * (2 * 2 ^ (j.val - (k.val + 1)))) % 2 = 0 := by
        rw [Nat.mul_comm (2 : Nat), ← Nat.mul_assoc, Nat.mul_mod_left]
      omega
    have hbit_r : bitOf r k.val = bitOf u.val k.val := bitOf_mod_pow u.val k.val j.val hlt
    unfold bitOf at hbit_r ⊢
    rw [hdiv_r, hmod1, hbit_r]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : k.val = j.val
    · simp only [heq, ↓reduceIte]
      unfold bitOf
      have hdiv : (q * 2 ^ (j.val + 1) + bv + r) / 2 ^ j.val = q * 2 + (if b then 1 else 0) := by
        have h1 : q * 2 ^ (j.val + 1) + bv = 2 ^ j.val * (q * 2 + (if b then 1 else 0)) := by
          dsimp only [bv]
          rw [Nat.pow_succ, Nat.mul_add]
          have hm : q * (2 ^ j.val * 2) = 2 ^ j.val * (q * 2) := by
            rw [← Nat.mul_assoc, Nat.mul_comm q (2 ^ j.val), Nat.mul_assoc]
          cases b <;> simp [hm]
        rw [h1, Nat.mul_add_div hpos_j, Nat.div_eq_of_lt hrem_j, Nat.add_zero]
      rw [hdiv]
      cases b
      · have hm : (q * 2 + (if false = true then 1 else 0)) % 2 = 0 := by simp
        rw [hm]; rfl
      · have hm : (q * 2 + (if true = true then 1 else 0)) % 2 = 1 := by simp only [↓reduceIte]; omega
        rw [hm]; rfl
    · simp only [heq, ↓reduceIte]
      have hgt : j.val < k.val := by omega
      have hk1 : k.val = (j.val + 1) + (k.val - (j.val + 1)) := by omega
      have hpow : 2 ^ k.val = 2 ^ (j.val + 1) * 2 ^ (k.val - (j.val + 1)) := by
        rw [← Nat.pow_add, ← hk1]
      have hbr_lt : bv + r < 2 ^ (j.val + 1) := by
        dsimp only [bv]; rw [Nat.pow_succ]; cases b <;> simp <;> omega
      have hdiv : (q * 2 ^ (j.val + 1) + bv + r) / 2 ^ k.val = u.val / 2 ^ (k.val - 1) := by
        have hstep1 : (q * 2 ^ (j.val + 1) + (bv + r)) / 2 ^ (j.val + 1) = q := by
          rw [Nat.mul_comm q, Nat.mul_add_div (Nat.pow_pos (by decide)),
              Nat.div_eq_of_lt hbr_lt, Nat.add_zero]
        have hstep2 : (q * 2 ^ (j.val + 1) + bv + r) / 2 ^ k.val = q / 2 ^ (k.val - (j.val + 1)) := by
          rw [Nat.add_assoc, hpow, ← Nat.div_div_eq_div_mul, hstep1]
        have hstep3 : q / 2 ^ (k.val - (j.val + 1)) = u.val / 2 ^ (k.val - 1) := by
          dsimp only [q]
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
          congr 2; omega
        rw [hstep2, hstep3]
      unfold bitOf
      rw [hdiv]

theorem insertBit_flipBit {n : Nat} (j : Fin (n + 1)) (b : Bool) (u : Fin (2 ^ n)) (i : Fin n) :
    flipBit (insertBit j b u) (skipIdx j i) = insertBit j b (flipBit u i) := by
  apply (hammingDist_zero_iff (n + 1) _ _).mp
  unfold hammingDist
  have hcongr : cardBool (n + 1) (fun k =>
      bitOf (flipBit (insertBit j b u) (skipIdx j i)).val k.val !=
      bitOf (insertBit j b (flipBit u i)).val k.val) = cardBool (n + 1) (fun _ => false) := by
    apply cardBool_congr; intro k
    rw [bitOf_flipBit, bitOf_insertBit, bitOf_insertBit]
    by_cases hlt : k.val < j.val
    · simp only [hlt, ↓reduceIte]
      have hk_in : k.val < n := by have := j.isLt; omega
      rw [bitOf_flipBit u i ⟨k.val, hk_in⟩]
      by_cases hki : k = skipIdx j i
      · have heq : (⟨k.val, hk_in⟩ : Fin n) = i := by
          have hv := congrArg (fun x : Fin (n + 1) => x.val) hki
          unfold skipIdx at hv
          split at hv <;> simp at hv <;> exact Fin.ext (by dsimp; omega)
        simp only [eq_true hki, eq_true heq, ↓reduceIte]; simp
      · have hne : (⟨k.val, hk_in⟩ : Fin n) ≠ i := by
          intro e
          have hv : k.val = i.val := congrArg Fin.val e
          apply hki; apply Fin.ext
          unfold skipIdx; have hi : i.val < j.val := by omega
          simp [hi, hv]
        simp [hki, hne]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : k.val = j.val
      · have hkj : k = j := Fin.ext heq
        have hne : k ≠ skipIdx j i := fun e => skipIdx_ne j i (e.symm.trans hkj)
        simp [heq, hne]
      · simp only [heq, ↓reduceIte]
        have hk1_in : k.val - 1 < n := by have := k.isLt; omega
        rw [bitOf_flipBit u i ⟨k.val - 1, hk1_in⟩]
        by_cases hki : k = skipIdx j i
        · have heq' : (⟨k.val - 1, hk1_in⟩ : Fin n) = i := by
            have hv := congrArg (fun x : Fin (n + 1) => x.val) hki
            unfold skipIdx at hv
            split at hv <;> simp at hv <;> exact Fin.ext (by dsimp; omega)
          simp only [eq_true hki, eq_true heq', ↓reduceIte]; simp
        · have hne' : (⟨k.val - 1, hk1_in⟩ : Fin n) ≠ i := by
            intro e
            have hv : k.val - 1 = i.val := congrArg Fin.val e
            apply hki; apply Fin.ext
            unfold skipIdx
            have hni : ¬ i.val < j.val := by omega
            simp only [hni, ↓reduceIte]; omega
          simp [hki, hne']
  rw [hcongr]
  clear hcongr j b u i
  induction (n + 1) with
  | zero => rfl
  | succ k ih => simp [cardBool, ih]

/-- Parity on `insertBit j b u` when `T j = false` is independent of `b`! -/
theorem parityOn_insertBit {n : Nat} (T : Fin (n + 1) → Bool) (j : Fin (n + 1))
    (hTj : T j = false) (b : Bool) (u : Fin (2 ^ n)) :
    parityOn (n + 1) T (insertBit j b u) = parityOn n (fun i => T (skipIdx j i)) u := by
  have hxor : ∀ (m : Nat) (Tm : Fin m → Bool) (x : Fin (2 ^ m)),
      parityOn m Tm x = (cardBool m (fun k => Tm k && bitOf x.val k.val) % 2 == 1) := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro Tm x
      simp only [parityOn, cardBool]
      let x' : Fin (2 ^ m) := ⟨x.val % 2 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      rw [ihm (fun k => Tm k.castSucc) x']
      have hcard_eq : cardBool m (fun k => Tm k.castSucc && bitOf x'.val k.val) =
          cardBool m (fun k => Tm k.castSucc && bitOf x.val k.val) := by
        apply cardBool_congr; intro k
        dsimp only [x']
        rw [bitOf_mod_pow x.val k.val m k.isLt]
      rw [hcard_eq]
      have hlast : bitOf x.val (Fin.last m).val = bitOf x.val m := rfl
      have hc_mod : ∀ a : Nat, ((a % 2 == 1) ^^ true) = ((a + 1) % 2 == 1) := by
        intro a
        have hm : a % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases h1 : a % 2 = 1
        · have h2 : (a + 1) % 2 = 0 := by omega
          rw [h1, h2]; rfl
        · have h0 : a % 2 = 0 := by omega
          have h2 : (a + 1) % 2 = 1 := by omega
          rw [h0, h2]; rfl
      have hite : ∀ (t b : Bool) (a : Nat),
          (if t then (a % 2 == 1) ^^ b else (a % 2 == 1)) =
          ((a + if (t && b) = true then 1 else 0) % 2 == 1) := by
        intro t b a
        cases t <;> cases b <;> simp [hc_mod]
      exact hite (Tm (Fin.last m)) (bitOf x.val m) _
  rw [hxor (n + 1) T (insertBit j b u), hxor n (fun i => T (skipIdx j i)) u]
  congr 1; congr 1
  apply Int.ofNat.inj
  change (cardBool (n + 1) (fun k => T k && bitOf (insertBit j b u).val k.val) : Int) =
         (cardBool n (fun i => T (skipIdx j i) && bitOf u.val i.val) : Int)
  rw [← cardBool_sumInt, ← cardBool_sumInt, sumFin_split (R := Int) j]
  simp only [hTj, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  change (0 : Int) + _ = _
  rw [Int.zero_add]
  apply sumFin_congr; intro i
  rw [bitOf_insertBit j b u (skipIdx j i)]
  unfold skipIdx
  by_cases hi : i.val < j.val
  · simp [hi]
  · have h1 : ¬ (i.val + 1) < j.val := by omega
    have h2 : i.val + 1 ≠ j.val := by omega
    have h3 : i.val + 1 - 1 = i.val := by omega
    simp [hi, h1, h2, h3]

/-- Exact sum decomposition over `Q_{n+1}` along arbitrary bit `j : Fin (n + 1)`. -/
theorem sumFin_insertBit {n : Nat} (j : Fin (n + 1)) (g : Fin (2 ^ (n + 1)) → Int) :
    sumFin (R := Int) (2 ^ (n + 1)) g =
    sumFin (R := Int) (2 ^ n) (fun u => g (insertBit j false u)) +
    sumFin (R := Int) (2 ^ n) (fun u => g (insertBit j true u)) := by
  have hnj : n - j.val + j.val = n := Nat.sub_add_cancel (by have := j.isLt; omega)
  have h1 : 2 ^ (n + 1) = 2 ^ (n - j.val) * (2 ^ j.val + 2 ^ j.val) := by
    have ha : 2 ^ j.val + 2 ^ j.val = 2 ^ (j.val + 1) := by rw [Nat.pow_succ]; omega
    rw [ha, ← Nat.pow_add]; congr 1; omega
  have h2 : 2 ^ n = 2 ^ (n - j.val) * 2 ^ j.val := by
    rw [← Nat.pow_add, hnj]
  rw [sumFin_cast h1 g, sumFin_prod (R := Int)]
  rw [sumFin_cast h2 (fun u => g (insertBit j false u)), sumFin_prod (R := Int)]
  rw [sumFin_cast h2 (fun u => g (insertBit j true u)), sumFin_prod (R := Int)]
  rw [← sumFinInt_add]
  apply sumFin_congr; intro q
  rw [sumFin_add_split (R := Int) (2 ^ j.val) (2 ^ j.val)]
  congr 1
  · apply sumFin_congr; intro r
    congr 1; apply Fin.ext
    unfold insertBit pairIdx; dsimp only
    have hpos : 0 < 2 ^ j.val := Nat.pow_pos (by decide)
    have hdiv : (q.val * 2 ^ j.val + r.val) / 2 ^ j.val = q.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    have hmod : (q.val * 2 ^ j.val + r.val) % 2 ^ j.val = r.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hpow2 : 2 ^ (j.val + 1) = 2 ^ j.val + 2 ^ j.val := by rw [Nat.pow_succ]; omega
    rw [hdiv, hmod, hpow2]; simp
  · apply sumFin_congr; intro r
    congr 1; apply Fin.ext
    unfold insertBit pairIdx; dsimp only
    have hpos : 0 < 2 ^ j.val := Nat.pow_pos (by decide)
    have hdiv : (q.val * 2 ^ j.val + r.val) / 2 ^ j.val = q.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    have hmod : (q.val * 2 ^ j.val + r.val) % 2 ^ j.val = r.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hpow2 : 2 ^ (j.val + 1) = 2 ^ j.val + 2 ^ j.val := by rw [Nat.pow_succ]; omega
    rw [hdiv, hmod, hpow2]; simp; omega

/-- FULL HAO HUANG SENSITIVITY CONJECTURE (ANNALS OF MATHEMATICS, 2019) — ALL `n`, ALL `f`, ALL `T`!
    For EVERY `n : Nat`, EVERY Boolean function `f : Fin (2 ^ n) → Bool`, and EVERY
    coordinate subset `T : Fin n → Bool` with nonzero Walsh-Fourier coefficient
    (`walshCoeff n f T != 0`, i.e. `deg(f) >= |T|`), there exists an input `u : Fin (2 ^ n)`
    with local sensitivity satisfying:
      `sens(f, u)^2 >= |T|`! -/
theorem huang_sensitivity_conjecture_all_n :
    ∀ (n : Nat) (f : Fin (2 ^ n) → Bool) (T : Fin n → Bool),
      walshCoeff n f T ≠ 0 →
      ∃ u : Fin (2 ^ n), cardBool n T ≤ sens n f u * sens n f u
  | 0, _, _, _ => ⟨⟨0, Nat.zero_lt_one⟩, Nat.zero_le _⟩
  | n + 1, f, T, hW => by
    let notT : Fin (n + 1) → Bool := fun i => !(T i)
    by_cases hnone : cardBool (n + 1) notT = 0
    · have hall : ∀ i : Fin (n + 1), T i = true := by
        intro i
        cases hTi : T i
        · have hnot : notT i = true := by simp [notT, hTi]
          rcases enumTrue_surj (n + 1) notT i hnot with ⟨idx, _⟩
          have := idx.isLt; omega
        · rfl
      have hcard_eq : cardBool (n + 1) T = n + 1 := by
        have hcomp := cardBool_add_compl (n + 1) T
        change cardBool (n + 1) T + cardBool (n + 1) notT = n + 1 at hcomp
        omega
      have htop : walshCoeff (n + 1) f (fun _ => true) ≠ 0 := by
        have hEq : walshCoeff (n + 1) f (fun _ => true) = walshCoeff (n + 1) f T := by
          unfold walshCoeff
          apply sumFin_congr; intro u
          congr 1
          have hTeq : (fun _ : Fin (n + 1) => true) = T := by
            funext i; exact (hall i).symm
          rw [hTeq]
        rw [hEq]; exact hW
      rw [hcard_eq]
      exact huang_sensitivity_full_degree (n + 1) f htop
    · rcases exists_true_of_cardBool_pos (Nat.pos_of_ne_zero hnone) with ⟨j, hj⟩
      have hTj : T j = false := by
        dsimp only [notT] at hj
        cases h : T j <;> simp_all
      let T' : Fin n → Bool := fun i => T (skipIdx j i)
      let f0 : Fin (2 ^ n) → Bool := fun u => f (insertBit j false u)
      let f1 : Fin (2 ^ n) → Bool := fun u => f (insertBit j true u)
      have hsplit : walshCoeff (n + 1) f T = walshCoeff n f0 T' + walshCoeff n f1 T' := by
        unfold walshCoeff
        rw [sumFin_insertBit j]
        congr 1
        · apply sumFin_congr; intro u; rw [parityOn_insertBit T j hTj false u]
        · apply sumFin_congr; intro u; rw [parityOn_insertBit T j hTj true u]
      have hcardT : cardBool (n + 1) T = cardBool n T' := by
        apply Int.ofNat.inj
        change (cardBool (n + 1) T : Int) = (cardBool n T' : Int)
        rw [← cardBool_sumInt, ← cardBool_sumInt, sumFin_split (R := Int) j]
        simp only [hTj, Bool.false_eq_true, ↓reduceIte]
        change (0 : Int) + _ = _
        rw [Int.zero_add]
      have hlift : ∀ (b : Bool) (u : Fin (2 ^ n)),
          sens n (fun x => f (insertBit j b x)) u ≤ sens (n + 1) f (insertBit j b u) := by
        intro b u
        unfold sens
        have hint : (cardBool n (fun i => f (insertBit j b u) != f (insertBit j b (flipBit u i))) : Int) ≤
            (cardBool (n + 1) (fun k => f (insertBit j b u) != f (flipBit (insertBit j b u) k)) : Int) := by
          rw [← cardBool_sumInt, ← cardBool_sumInt, sumFin_split (R := Int) j]
          have h0nn : (0 : Int) ≤ (if (f (insertBit j b u) != f (flipBit (insertBit j b u) j)) = true then 1 else 0) := by
            split <;> decide
          have htail : sumFin (R := Int) n (fun i =>
              if (f (insertBit j b u) != f (flipBit (insertBit j b u) (skipIdx j i))) = true then (1 : Int) else 0) =
              sumFin (R := Int) n (fun i =>
              if (f (insertBit j b u) != f (insertBit j b (flipBit u i))) = true then (1 : Int) else 0) := by
            apply sumFin_congr; intro i
            rw [insertBit_flipBit j b u i]
          rw [htail]
          change _ ≤ _ + _
          omega
        exact Int.ofNat_le.mp hint
      by_cases h0 : walshCoeff n f0 T' ≠ 0
      · rcases huang_sensitivity_conjecture_all_n n f0 T' h0 with ⟨u, hu⟩
        refine ⟨insertBit j false u, ?_⟩
        rw [hcardT]
        have hs := hlift false u
        exact Nat.le_trans hu (Nat.mul_le_mul hs hs)
      · have h1 : walshCoeff n f1 T' ≠ 0 := by
          intro h1z
          have h0z : walshCoeff n f0 T' = 0 := by
            by_cases hc : walshCoeff n f0 T' = 0
            · exact hc
            · exact absurd hc h0
          rw [h0z, h1z, Int.add_zero] at hsplit
          exact hW hsplit
        rcases huang_sensitivity_conjecture_all_n n f1 T' h1 with ⟨u, hu⟩
        refine ⟨insertBit j true u, ?_⟩
        rw [hcardT]
        have hs := hlift true u
        exact Nat.le_trans hu (Nat.mul_le_mul hs hs)

end SignedInterlacing
