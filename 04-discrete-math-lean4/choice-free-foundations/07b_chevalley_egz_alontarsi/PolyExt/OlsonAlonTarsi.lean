-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import PolyExt.Nullstellensatz
import PolyExt.ChevalleyWarning

/-!
# Theorem 3: Universal Olson / Kemnitz-Type Zero-Sum Corollaries & Alon–Tarsi Theorem
(Init-Only, Choice-Free)

Part A — Zero-Sum Corollaries of Chevalley–Warning:
1. `olson_fp_vec_zero_sum` — Universal Olson / Davenport constant theorem in `F_p^d`:
   any `N > d * (p - 1)` vectors in `F_p^d` contain a nonempty zero-sum subset.
2. `olson_length_mod_p_zero_sum` — Any `N > (d + 1) * (p - 1)` vectors in `F_p^d` contain
   a nonempty zero-sum subset whose size is divisible by `p`.
3. `kemnitz_prime_3p_minus_2_zero_sum` — Any `3p - 2` lattice points in `Z^2` contain a subset
   of size `p` or `2p` summing to `(0, 0) (mod p)`.

Part B — Universal Alon–Tarsi Orientation–List-Coloring Theorem (1992):
4. `graphPoly_eq_sum_revSubdigraphs` — Exact polynomial expansion
   `P_D(x) = ∏_{(u,v) ∈ D} (x_u - x_v) = ∑_{H ⊆ D} (-1)^{|H|} ∏_v x_v^{d^+_{D_H}(v)}`.
5. `coeffMv_graphPoly_outDeg` — Exact Eulerian coefficient identity
   `coeff(P_D, d^+_D) = |EE(D)| - |EO(D)|` in every `CommRing R`.
6. `alon_tarsi_coloring_criterion_field` — Universal list-coloring criterion over any `Field K`.
7. `alon_tarsi_coloring_criterion` — Universal list-coloring criterion over `Nat` colors
   (`|EE(D)| ≠ |EO(D)|` → `(d^+_D + 1)`-list-colorable), proved via Euclid's prime generator.
8. `alon_tarsi_acyclic_list_colorable` — Acyclic / Eulerian-free orientations are `(d^+ + 1)`-choosable.
9. `alon_tarsi_even_cycle_2_choosable` — Every even cycle `C_{2m}` (`m ≥ 1`) is 2-list-colorable.
-/

namespace PolyExt

/-! ## Part A: Universal Olson & Kemnitz-Type Zero-Sum Theorems -/

section OlsonZeroSum

/-- **THEOREM 3A — Universal Olson Theorem in `F_p^d` (Davenport constant `d(p - 1) + 1`):**
For every prime `p`, every dimension `d : Nat`, and every sequence of `N` vectors
`v : Fin N → (Fin d → ZMod p)` with `d * (p - 1) < N`, there constructively exists
a nonempty duplicate-free index list `I : List (Fin N)` with `∑_{i ∈ I} v_i = 0` in `F_p^d`. -/
theorem olson_fp_vec_zero_sum {p d N : Nat} [NeZero p] (hp : IsPrime p)
    (v : Fin N → (Fin d → ZMod p)) (hN : d * (p - 1) < N) :
    ∃ I : List (Fin N), I.Nodup ∧ 0 < I.length ∧
      ∀ j : Fin d, listSum (I.map (fun i => v i j)) = 0 := by
  have hp2 := hp.1
  let f : Fin d → MvPoly (ZMod p) N := fun j =>
    sumFin (fun i : Fin N => MvPoly.constMv (v i j) * (MvPoly.varMv i) ^ (p - 1))
  let degs : Fin d → Nat := fun _ => p - 1
  have hdeg : ∀ j : Fin d, MvPoly.TotalDegLe (degs j) (f j) := by
    intro j
    apply MvPoly.totalDegLe_sumFin
    intro i
    have hvar : MvPoly.TotalDegLe ((p - 1) * 1) ((MvPoly.varMv (R := ZMod p) i) ^ (p - 1)) :=
      MvPoly.totalDegLe_pow (MvPoly.totalDegLe_varMv i) (p - 1)
    rw [Nat.mul_one] at hvar
    have hmul := MvPoly.totalDegLe_mul (MvPoly.totalDegLe_constMv 0 (v i j)) hvar
    simpa only [Nat.zero_add] using hmul
  have hsum_lt : sumFinNat degs < N := by
    rw [sumFinNat_const]; exact hN
  have hzero : ∀ j : Fin d, MvPoly.evalMv (fun _ => 0) (f j) = 0 := by
    intro j
    rw [MvPoly.evalMv_sumFin]
    apply sumFin_eq_zero
    intro i
    rw [MvPoly.evalMv_mul, MvPoly.evalMv_constMv, MvPoly.evalMv_pow, MvPoly.evalMv_varMv,
        CommRing.zero_npow (by omega), CommRing.mul_zero]
  obtain ⟨x, ⟨i0, hi0⟩, hx_zero⟩ :=
    chevalley_warning_nontrivial_zero hp f degs hdeg hsum_lt hzero
  let pred : Fin N → Bool := fun i => decide (x i ≠ 0)
  let I : List (Fin N) := (finList N).filter pred
  have hi0_mem : i0 ∈ I := by
    simp only [I, List.mem_filter, pred, decide_eq_true_eq]
    exact ⟨mem_finList i0, hi0⟩
  refine ⟨I, (finList_nodup N).filter _, List.length_pos_of_mem hi0_mem, ?_⟩
  intro j
  have hfj := hx_zero j
  rw [MvPoly.evalMv_sumFin, sumFin_eq_listSum] at hfj
  have hsplit := listSum_filter_add_not (finList N) pred
    (fun i => MvPoly.evalMv x (MvPoly.constMv (v i j) * (MvPoly.varMv i) ^ (p - 1)))
  rw [← hsplit] at hfj
  have h1 : listSum (I.map (fun i =>
              MvPoly.evalMv x (MvPoly.constMv (v i j) * (MvPoly.varMv i) ^ (p - 1)))) =
            listSum (I.map (fun i => v i j)) := by
    apply listSum_map_congr
    intro i hi
    have hxi : x i ≠ 0 := by
      simp only [I, List.mem_filter, pred, decide_eq_true_eq] at hi; exact hi.2
    rw [MvPoly.evalMv_mul, MvPoly.evalMv_constMv, MvPoly.evalMv_pow, MvPoly.evalMv_varMv,
        zmod_pow_pred_eq_one hp (x i) hxi, CommRing.mul_one]
  have h2 : listSum (((finList N).filter (fun i => !pred i)).map (fun i =>
              MvPoly.evalMv x (MvPoly.constMv (v i j) * (MvPoly.varMv i) ^ (p - 1)))) = 0 := by
    apply listSum_zero_of_all
    intro i hi
    have hxi : x i = 0 := by
      have h := (List.mem_filter.mp hi).2
      simp only [pred] at h
      cases hdec : decide (x i ≠ 0) with
      | true => simp [hdec] at h
      | false =>
        have hnot : ¬ (x i ≠ 0) := of_decide_eq_false hdec
        if h0 : x i = 0 then exact h0 else exact absurd h0 hnot
    rw [MvPoly.evalMv_mul, MvPoly.evalMv_constMv, MvPoly.evalMv_pow, MvPoly.evalMv_varMv,
        hxi, CommRing.zero_npow (by omega), CommRing.mul_zero]
  rw [h1, h2, CommRing.add_zero] at hfj
  exact hfj

/-- **THEOREM 3B — Universal Length-Restricted Olson Zero-Sum Theorem in `F_p^d`:**
For every prime `p`, every dimension `d : Nat`, and every sequence of `N` vectors
`v : Fin N → (Fin d → ZMod p)` with `(d + 1) * (p - 1) < N`, there constructively exists
a nonempty duplicate-free index list `I : List (Fin N)` with `p ∣ I.length` AND
`∑_{i ∈ I} v_i = 0` in `F_p^d`. -/
theorem olson_length_mod_p_zero_sum {p d N : Nat} [NeZero p] (hp : IsPrime p)
    (v : Fin N → (Fin d → ZMod p)) (hN : (d + 1) * (p - 1) < N) :
    ∃ I : List (Fin N), I.Nodup ∧ 0 < I.length ∧ p ∣ I.length ∧
      ∀ j : Fin d, listSum (I.map (fun i => v i j)) = 0 := by
  let vExt : Fin N → (Fin (d + 1) → ZMod p) := fun i => finCons (1 : ZMod p) (v i)
  obtain ⟨I, hI_nd, hI_pos, hI_zero⟩ := olson_fp_vec_zero_sum hp vExt hN
  refine ⟨I, hI_nd, hI_pos, ?_, fun j => hI_zero j.succ⟩
  have hlen0 : listSum (I.map (fun _ => (1 : ZMod p))) = 0 := hI_zero 0
  rw [listSum_map_one] at hlen0
  exact (ZMod.natCast_eq_zero_iff I.length).mp hlen0

/-- **Corollary 3B' — Universal 2D Kemnitz–Alon–Dubiner Chevalley–Warning Bound (`3p - 2`):**
For every prime `p` and every sequence of `3p - 2` integer lattice points in `Z^2`,
there constructively exists a duplicate-free subset `I` of size `p` or `2p` whose
coordinate sums are both divisible by `p`. -/
theorem kemnitz_prime_3p_minus_2_zero_sum {p : Nat} (hp : IsPrime p)
    (v : Fin (3 * p - 2) → Int × Int) :
    ∃ I : List (Fin (3 * p - 2)), I.Nodup ∧ (I.length = p ∨ I.length = 2 * p) ∧
      (p : Int) ∣ intListSum (I.map (fun i => (v i).1)) ∧
      (p : Int) ∣ intListSum (I.map (fun i => (v i).2)) := by
  have hp2 := hp.1
  letI : NeZero p := ⟨by omega⟩
  let vZ : Fin (3 * p - 2) → (Fin 2 → ZMod p) := fun i j =>
    if j.val = 0 then ZMod.ofInt p (v i).1 else ZMod.ofInt p (v i).2
  have hN : (2 + 1) * (p - 1) < 3 * p - 2 := by omega
  obtain ⟨I, hI_nd, hI_pos, hI_dvd, hI_zero⟩ := olson_length_mod_p_zero_sum hp vZ hN
  have hI_le : I.length ≤ 3 * p - 2 := by
    have hsub : ∀ x ∈ I, x ∈ finList (3 * p - 2) := fun x _ => mem_finList x
    have hle : I.length ≤ (finList (3 * p - 2)).length := by
      have hfilt := length_filter_mem_eq_of_nodup (finList_nodup (3 * p - 2)) hI_nd hsub
      rw [← hfilt]
      exact List.length_filter_le _ _
    rw [finList_length] at hle
    exact hle
  have hlen_or : I.length = p ∨ I.length = 2 * p := by
    obtain ⟨k, hk⟩ := hI_dvd
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ k =>
      cases k with
      | zero => left; rw [Nat.mul_one] at hk; exact hk
      | succ k =>
        cases k with
        | zero => right; rw [hk, Nat.mul_comm]
        | succ k =>
          have hge : p * (k + 3) ≥ 3 * p := by
            have : k + 3 ≥ 3 := by omega
            calc p * (k + 3) ≥ p * 3 := Nat.mul_le_mul_left p this
              _ = 3 * p := Nat.mul_comm p 3
          have hk' : I.length = p * (k + 3) := hk
          omega
  have hdvd1 : (p : Int) ∣ intListSum (I.map (fun i => (v i).1)) := by
    rw [← ZMod.ofInt_eq_zero_iff, ofInt_intListSum]
    exact hI_zero ⟨0, by omega⟩
  have hdvd2 : (p : Int) ∣ intListSum (I.map (fun i => (v i).2)) := by
    rw [← ZMod.ofInt_eq_zero_iff, ofInt_intListSum]
    exact hI_zero ⟨1, by omega⟩
  exact ⟨I, hI_nd, hlen_or, hdvd1, hdvd2⟩

end OlsonZeroSum

/-! ## Part B: Universal Alon–Tarsi Orientation–List-Coloring Theorem (1992) -/

section AlonTarsi

/-- Out-degree of vertex `w` in digraph `D`. -/
def outDeg {n : Nat} : List (Fin n × Fin n) → Fin n → Nat
  | [], _ => 0
  | (u, _) :: es, w => (if w = u then 1 else 0) + outDeg es w

/-- In-degree of vertex `w` in digraph `D`. -/
def inDeg {n : Nat} : List (Fin n × Fin n) → Fin n → Nat
  | [], _ => 0
  | (_, v) :: es, w => (if w = v then 1 else 0) + inDeg es w

theorem sumFinNat_outDeg {n : Nat} (D : List (Fin n × Fin n)) :
    sumFinNat (outDeg D) = D.length := by
  induction D with
  | nil =>
    rw [List.length_nil]
    exact (sumFinNat_eq_zero_iff (outDeg [])).mpr (fun _ => rfl)
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    show sumFinNat (fun w => (if w = u then 1 else 0) + outDeg es w) = es.length + 1
    rw [sumFinNat_add, sumFinNat_ite_eq u, ih, Nat.add_comm]

/-- A spanning subdigraph `H` is Eulerian iff every vertex has `outDeg H w = inDeg H w`. -/
def IsEulerian {n : Nat} (H : List (Fin n × Fin n)) : Prop :=
  ∀ w : Fin n, outDeg H w = inDeg H w

/-- Graph polynomial `P_D(x) = ∏_{(u,v) ∈ D} (x_u - x_v)` in `MvPoly R n`. -/
def graphPoly {R : Type u} [CommRing R] [DecidableEq R] {n : Nat}
    (D : List (Fin n × Fin n)) : MvPoly R n :=
  listProd (D.map (fun e => MvPoly.varMv e.1 - MvPoly.varMv e.2))

theorem totalDegLe_graphPoly {R : Type u} [CommRing R] [DecidableEq R] {n : Nat}
    (D : List (Fin n × Fin n)) :
    MvPoly.TotalDegLe D.length (graphPoly (R := R) D) := by
  have hsum : (D.map (fun _ => 1)).sum = D.length := by
    induction D with
    | nil => rfl
    | cons _ xs ih => simp [List.map_cons, List.sum_cons, ih]; omega
  rw [← hsum]
  exact MvPoly.totalDegLe_listProd (fun _ => 1)
    (fun e : Fin n × Fin n => MvPoly.varMv e.1 - MvPoly.varMv e.2)
    (fun e _ => MvPoly.totalDegLe_sub (MvPoly.totalDegLe_varMv e.1) (MvPoly.totalDegLe_varMv e.2))

/-- Enumerates all `2^|D|` pairs `(H, D_H)` where `H` is a spanning subdigraph of `D`
and `D_H` is the orientation obtained from `D` by reversing every edge of `H`. -/
def revSubdigraphs {n : Nat} :
    List (Fin n × Fin n) → List (List (Fin n × Fin n) × List (Fin n × Fin n))
  | [] => [([], [])]
  | (u, v) :: es =>
    let prev := revSubdigraphs es
    prev.map (fun p => (p.1, (u, v) :: p.2)) ++
    prev.map (fun p => ((u, v) :: p.1, (v, u) :: p.2))

/-- All `2^|D|` spanning subdigraphs `H ⊆ D`. -/
def allSubdigraphs {n : Nat} (D : List (Fin n × Fin n)) : List (List (Fin n × Fin n)) :=
  (revSubdigraphs D).map Prod.fst

/-- Even Eulerian spanning subdigraphs `EE(D)`. -/
def evenEulerian {n : Nat} (D : List (Fin n × Fin n)) : List (List (Fin n × Fin n)) :=
  letI : DecidablePred (IsEulerian (n := n)) :=
    fun H => decForallFin (fun w => outDeg H w = inDeg H w)
  (allSubdigraphs D).filter (fun H => decide (IsEulerian H ∧ H.length % 2 = 0))

/-- Odd Eulerian spanning subdigraphs `EO(D)`. -/
def oddEulerian {n : Nat} (D : List (Fin n × Fin n)) : List (List (Fin n × Fin n)) :=
  letI : DecidablePred (IsEulerian (n := n)) :=
    fun H => decForallFin (fun w => outDeg H w = inDeg H w)
  (allSubdigraphs D).filter (fun H => decide (IsEulerian H ∧ H.length % 2 = 1))

/-- **Exact Graph Polynomial Expansion Theorem:**
In EVERY commutative ring `R`, for EVERY digraph `D` on `n` vertices,
`P_D(x) = ∏_{(u,v) ∈ D} (x_u - x_v) = ∑_{(H, D_H) ∈ revSubdigraphs D} (-1)^|H| ∏_v x_v^{d^+_{D_H}(v)}`. -/
theorem graphPoly_eq_sum_revSubdigraphs {R : Type u} [CommRing R] [DecidableEq R] {n : Nat}
    (D : List (Fin n × Fin n)) :
    graphPoly (R := R) D =
    listSum ((revSubdigraphs D).map (fun p =>
      MvPoly.monomialMv (outDeg p.2) ((-1 : R) ^ p.1.length))) := by
  induction D with
  | nil =>
    simp only [graphPoly, List.map_nil, listProd_nil, revSubdigraphs, List.map_singleton,
               listSum_cons, listSum_nil, CommRing.add_zero, List.length_nil, CommRing.npow_zero]
    have h0 : outDeg ([] : List (Fin n × Fin n)) = fun _ => 0 := rfl
    rw [h0, MvPoly.monomialMv_zero_exp, MvPoly.constMv_one]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    simp only [graphPoly, List.map_cons, listProd_cons] at ih ⊢
    rw [ih, CommRing.sub_mul]
    simp only [revSubdigraphs, List.map_append, listSum_append, List.map_map]
    rw [CommRing.sub_eq_add_neg, ← listSum_map_mul_left, ← listSum_map_mul_left]
    congr 1
    · apply listSum_map_congr
      intro p _
      simp only [Function.comp_apply]
      rw [MvPoly.varMv_eq_monomialMv u, MvPoly.monomialMv_mul, CommRing.one_mul]
      rfl
    · have hneg : ∀ (l : List (List (Fin n × Fin n) × List (Fin n × Fin n)))
          (g : List (Fin n × Fin n) × List (Fin n × Fin n) → MvPoly R n),
          -(listSum (l.map g)) = listSum (l.map (fun p => -(g p))) := by
        intro l g
        induction l with
        | nil => exact CommRing.neg_zero
        | cons x xs ihs => simp [listSum_cons, CommRing.neg_add, ihs]
      rw [hneg]
      apply listSum_map_congr
      intro p _
      simp only [Function.comp_apply]
      rw [MvPoly.varMv_eq_monomialMv v, MvPoly.monomialMv_mul, CommRing.one_mul,
          MvPoly.neg_monomialMv, List.length_cons, CommRing.npow_succ, CommRing.mul_comm _ (-1),
          CommRing.neg_one_mul]
      rfl

/-- Exact degree-balance identity: reversing `H` inside `D` preserves out-degrees iff `H` is Eulerian. -/
theorem outDeg_rev_balance {n : Nat} (D : List (Fin n × Fin n)) :
    ∀ p ∈ revSubdigraphs D, ∀ w : Fin n,
      outDeg p.2 w + outDeg p.1 w = outDeg D w + inDeg p.1 w := by
  induction D with
  | nil =>
    intro p hp w
    simp only [revSubdigraphs, List.mem_singleton] at hp
    subst hp; rfl
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    intro p hp w
    simp only [revSubdigraphs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hbal := ih q hq w
      simp only [outDeg]
      omega
    · have hbal := ih q hq w
      simp only [outDeg, inDeg]
      omega

theorem outDeg_rev_eq_iff_eulerian {n : Nat} {D : List (Fin n × Fin n)}
    {p : List (Fin n × Fin n) × List (Fin n × Fin n)} (hp : p ∈ revSubdigraphs D) :
    outDeg p.2 = outDeg D ↔ IsEulerian p.1 := by
  constructor
  · intro heq w
    have hbal := outDeg_rev_balance D p hp w
    have hw := congrFun heq w
    omega
  · intro heul
    funext w
    have hbal := outDeg_rev_balance D p hp w
    have hw := heul w
    omega

/-- **Exact Alon–Tarsi Coefficient Theorem:**
In EVERY commutative ring `R` and for EVERY digraph `D` on `n` vertices,
the coefficient of `∏_v x_v^{d^+_D(v)}` in `P_D(x)` equals `|EE(D)| - |EO(D)|`. -/
theorem coeffMv_graphPoly_outDeg {R : Type u} [CommRing R] [DecidableEq R] {n : Nat}
    (D : List (Fin n × Fin n)) :
    MvPoly.coeffMv (graphPoly (R := R) D) (outDeg D) =
    natCast (evenEulerian D).length - natCast (oddEulerian D).length := by
  letI : DecidablePred (IsEulerian (n := n)) :=
    fun H => decForallFin (fun w => outDeg H w = inDeg H w)
  rw [graphPoly_eq_sum_revSubdigraphs, MvPoly.coeffMv_listSum]
  have h1 : listSum ((revSubdigraphs D).map (fun p =>
              MvPoly.coeffMv (MvPoly.monomialMv (outDeg p.2) ((-1 : R) ^ p.1.length)) (outDeg D))) =
            listSum ((allSubdigraphs D).map (fun H =>
              if IsEulerian H then (-1 : R) ^ H.length else 0)) := by
    unfold allSubdigraphs
    rw [List.map_map]
    apply listSum_map_congr
    intro p hp
    simp only [Function.comp_apply, MvPoly.coeffMv_monomialMv]
    if heul : IsEulerian p.1 then
      have heq : outDeg p.2 = outDeg D := (outDeg_rev_eq_iff_eulerian hp).mpr heul
      simp [heul, heq]
    else
      have hne : outDeg p.2 ≠ outDeg D := fun h => heul ((outDeg_rev_eq_iff_eulerian hp).mp h)
      simp [heul, hne]
  rw [h1]
  let pEven : List (Fin n × Fin n) → Bool := fun H => decide (IsEulerian H ∧ H.length % 2 = 0)
  let pOdd : List (Fin n × Fin n) → Bool := fun H => decide (IsEulerian H ∧ H.length % 2 = 1)
  have hsplit1 := listSum_filter_add_not (allSubdigraphs D) pEven
    (fun H => if IsEulerian H then (-1 : R) ^ H.length else 0)
  rw [← hsplit1]
  have hpartEven : listSum (((allSubdigraphs D).filter pEven).map
      (fun H => if IsEulerian H then (-1 : R) ^ H.length else 0)) =
      natCast (evenEulerian D).length := by
    have hcongr : (((allSubdigraphs D).filter pEven).map
        (fun H => if IsEulerian H then (-1 : R) ^ H.length else 0)) =
        ((allSubdigraphs D).filter pEven).map (fun _ => (1 : R)) := by
      apply List.map_congr_left
      intro H hH
      have hpE : pEven H = true := (List.mem_filter.mp hH).2
      have ⟨heul, hev⟩ : IsEulerian H ∧ H.length % 2 = 0 := by
        simp only [pEven, decide_eq_true_eq] at hpE; exact hpE
      simp [heul, CommRing.neg_one_npow_even hev]
    rw [hcongr, listSum_map_one]
    rfl
  let rest := (allSubdigraphs D).filter (fun H => !pEven H)
  have hsplit2 := listSum_filter_add_not rest pOdd
    (fun H => if IsEulerian H then (-1 : R) ^ H.length else 0)
  have hodd_filter_eq : rest.filter pOdd = oddEulerian D := by
    unfold rest oddEulerian
    rw [List.filter_filter]
    have hpred : (fun H => pOdd H && !pEven H) = pOdd := by
      funext H
      cases h1 : pOdd H with
      | false => rfl
      | true =>
        have ⟨heul, hodd⟩ : IsEulerian H ∧ H.length % 2 = 1 := by
          simp only [pOdd, decide_eq_true_eq] at h1; exact h1
        have hnotE : pEven H = false := by
          simp only [pEven, decide_eq_false_iff_not]; omega
        simp [hnotE]
    rw [hpred]
  have hpartOdd : listSum ((rest.filter pOdd).map
      (fun H => if IsEulerian H then (-1 : R) ^ H.length else 0)) =
      -(natCast (oddEulerian D).length : R) := by
    rw [hodd_filter_eq]
    have hcongr : ((oddEulerian D).map
        (fun H => if IsEulerian H then (-1 : R) ^ H.length else 0)) =
        (oddEulerian D).map (fun _ => (-1 : R)) := by
      apply List.map_congr_left
      intro H hH
      have hmem := (List.mem_filter.mp hH).2
      have ⟨heul, hodd⟩ : IsEulerian H ∧ H.length % 2 = 1 := by
        simp only [decide_eq_true_eq] at hmem; exact hmem
      simp [heul, CommRing.neg_one_npow_odd hodd]
    rw [hcongr, listSum_map_const, CommRing.nsmul_eq_natCast_mul,
        CommRing.mul_comm, CommRing.neg_one_mul]
  have hpartZero : listSum ((rest.filter (fun H => !pOdd H)).map
      (fun H => if IsEulerian H then (-1 : R) ^ H.length else 0)) = 0 := by
    apply listSum_zero_of_all
    intro H hH
    have h1 := (List.mem_filter.mp hH).1
    have hnotO := (List.mem_filter.mp hH).2
    have hnotE := (List.mem_filter.mp h1).2
    have hnot_eul : ¬ IsEulerian H := by
      intro heul
      have hmod : H.length % 2 = 0 ∨ H.length % 2 = 1 := by omega
      rcases hmod with hev | hodd
      · have hpE : pEven H = true := by simp [pEven, heul, hev]
        simp [hpE] at hnotE
      · have hpO : pOdd H = true := by simp [pOdd, heul, hodd]
        simp [hpO] at hnotO
    simp [hnot_eul]
  rw [hpartEven, ← hsplit2, hpartOdd, hpartZero, CommRing.add_zero]
  rfl

/-- **THEOREM 3C — Universal Alon–Tarsi List-Coloring Criterion (over ANY Field `K`):**
For ANY field `K`, ANY digraph `D` on `Fin n` whose Eulerian balance
`natCast |EE(D)| ≠ natCast |EO(D)|` in `K`, and ANY duplicate-free color lists `S v ⊆ K`
with `|S v| > outDeg D v`, there constructively exists a proper list-coloring `c : Fin n → K`. -/
theorem alon_tarsi_coloring_criterion_field {K : Type u} [Field K] [DecidableEq K] {n : Nat}
    (D : List (Fin n × Fin n))
    (hAT : (natCast (evenEulerian D).length : K) ≠ natCast (oddEulerian D).length)
    (S : Fin n → List K) (hnd : ∀ v, (S v).Nodup) (hlen : ∀ v, outDeg D v < (S v).length) :
    ∃ c : Fin n → K, (∀ v, c v ∈ S v) ∧ (∀ e ∈ D, c e.1 ≠ c e.2) := by
  have hdeg : MvPoly.TotalDegLe (sumFinNat (outDeg D)) (graphPoly (R := K) D) := by
    rw [sumFinNat_outDeg]
    exact totalDegLe_graphPoly D
  have hcoeff : MvPoly.coeffMv (graphPoly (R := K) D) (outDeg D) ≠ 0 := by
    rw [coeffMv_graphPoly_outDeg]
    intro h0
    exact hAT (CommRing.sub_eq_zero.mp h0)
  obtain ⟨c, hc_mem, hc_eval⟩ :=
    alon_combinatorial_nullstellensatz (graphPoly (R := K) D) (outDeg D) hdeg hcoeff S hnd hlen
  refine ⟨c, hc_mem, ?_⟩
  intro e he heq
  apply hc_eval
  rw [graphPoly, MvPoly.evalMv_listProd]
  apply listProd_eq_zero_of_mem
  have hmem := List.mem_map_of_mem (f := fun e' => MvPoly.evalMv c (MvPoly.varMv e'.1 - MvPoly.varMv e'.2)) he
  rw [MvPoly.evalMv_sub, MvPoly.evalMv_varMv, MvPoly.evalMv_varMv, heq, CommRing.sub_self] at hmem
  exact hmem

/-- Maximum element of a list of natural numbers (0 if empty). -/
def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

theorem le_listMaxNat {l : List Nat} {x : Nat} (hx : x ∈ l) : x ≤ listMaxNat l := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [listMaxNat]
    cases hx with
    | head => exact Nat.le_max_left _ _
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- **THEOREM 3D — Universal Alon–Tarsi Orientation–List-Coloring Theorem (over `Nat` Colors):**
For EVERY `n : Nat`, EVERY digraph `D` on `Fin n` with `|EE(D)| ≠ |EO(D)|`, and EVERY
assignment of duplicate-free color lists `L : Fin n → List Nat` with `|L v| > outDeg D v`,
there constructively exists a proper list-coloring `c : Fin n → Nat` (`c v ∈ L v` for all `v`,
and `c u ≠ c v` for every edge `(u, v) ∈ D`). -/
theorem alon_tarsi_coloring_criterion {n : Nat}
    (D : List (Fin n × Fin n))
    (hAT : (evenEulerian D).length ≠ (oddEulerian D).length)
    (L : Fin n → List Nat) (hnd : ∀ v, (L v).Nodup) (hlen : ∀ v, outDeg D v < (L v).length) :
    ∃ c : Fin n → Nat, (∀ v, c v ∈ L v) ∧ (∀ e ∈ D, c e.1 ≠ c e.2) := by
  let maxColor : Nat := listMaxNat ((finList n).map (fun v => listMaxNat (L v)))
  let M : Nat := max maxColor (max (evenEulerian D).length (oddEulerian D).length)
  obtain ⟨p, hp, hMp⟩ := exists_prime_gt M
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  letI : Field (ZMod p) := ZMod.mkField hp
  have hcolor_lt : ∀ v : Fin n, ∀ a ∈ L v, a < p := by
    intro v a ha
    have h1 : a ≤ listMaxNat (L v) := le_listMaxNat ha
    have h2 : listMaxNat (L v) ≤ maxColor :=
      le_listMaxNat (List.mem_map_of_mem (f := fun w => listMaxNat (L w)) (mem_finList v))
    have h3 : maxColor ≤ M := Nat.le_max_left _ _
    omega
  let S : Fin n → List (ZMod p) := fun v => (L v).map (ZMod.ofNat p)
  have hS_nd : ∀ v, (S v).Nodup := by
    intro v
    have hmap_nd : ∀ (l : List Nat), l.Nodup → (∀ a ∈ l, a < p) → (l.map (ZMod.ofNat p)).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a as ih =>
        intro hL_nd hlt_v
        have ⟨ha_notin, has⟩ := List.nodup_cons.mp hL_nd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih has (fun b hb => hlt_v b (List.Mem.tail _ hb))⟩
        intro hmem
        obtain ⟨b, hb, hba⟩ := List.mem_map.mp hmem
        have ha_lt : a < p := hlt_v a (List.Mem.head _)
        have hb_lt : b < p := hlt_v b (List.Mem.tail _ hb)
        have hv := congrArg ZMod.val hba
        simp only [ZMod.ofNat] at hv
        rw [Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt ha_lt] at hv
        subst hv
        exact ha_notin hb
    exact hmap_nd (L v) (hnd v) (hcolor_lt v)
  have hS_len : ∀ v, outDeg D v < (S v).length := by
    intro v; simp [S, hlen v]
  have hAT_p : (natCast (evenEulerian D).length : ZMod p) ≠ natCast (oddEulerian D).length := by
    intro heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.natCast_val, ZMod.natCast_val] at hv
    have he_lt : (evenEulerian D).length < p := by
      have h1 : (evenEulerian D).length ≤ max (evenEulerian D).length (oddEulerian D).length := Nat.le_max_left _ _
      have h2 : max (evenEulerian D).length (oddEulerian D).length ≤ M := Nat.le_max_right _ _
      omega
    have ho_lt : (oddEulerian D).length < p := by
      have h1 : (oddEulerian D).length ≤ max (evenEulerian D).length (oddEulerian D).length := Nat.le_max_right _ _
      have h2 : max (evenEulerian D).length (oddEulerian D).length ≤ M := Nat.le_max_right _ _
      omega
    rw [Nat.mod_eq_of_lt he_lt, Nat.mod_eq_of_lt ho_lt] at hv
    exact hAT hv
  obtain ⟨cZ, hcZ_mem, hcZ_prop⟩ :=
    alon_tarsi_coloring_criterion_field (K := ZMod p) D hAT_p S hS_nd hS_len
  refine ⟨fun v => (cZ v).val, ?_, ?_⟩
  · intro v
    obtain ⟨a, ha, hca⟩ := List.mem_map.mp (hcZ_mem v)
    have ha_lt : a < p := hcolor_lt v a ha
    have hv := congrArg ZMod.val hca
    simp only [ZMod.ofNat] at hv
    rw [Nat.mod_eq_of_lt ha_lt] at hv
    dsimp only
    rw [← hv]
    exact ha
  · intro e he heq
    exact hcZ_prop e he (ZMod.ext heq)

/-! ## Part C: Certified Corollaries (Acyclic Digraphs & All Even Cycles `C_{2m}`) -/

theorem allSubdigraphs_nil_mem {n : Nat} (D : List (Fin n × Fin n)) :
    ([] : List (Fin n × Fin n)) ∈ allSubdigraphs D := by
  induction D with
  | nil => exact List.Mem.head _
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    unfold allSubdigraphs at ih ⊢
    simp only [revSubdigraphs, List.map_append, List.map_map, List.mem_append]
    left
    exact ih

theorem allSubdigraphs_sublist {n : Nat} (D : List (Fin n × Fin n)) :
    ∀ H ∈ allSubdigraphs D, H.Sublist D := by
  induction D with
  | nil =>
    intro H hH
    simp only [allSubdigraphs, revSubdigraphs, List.map_singleton, List.mem_singleton] at hH
    subst hH
    exact List.Sublist.slnil
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    intro H hH
    simp only [allSubdigraphs, revSubdigraphs, List.map_append, List.map_map,
               List.mem_append, List.mem_map] at hH
    rcases hH with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact List.Sublist.cons (u, v) (ih p.1 (List.mem_map_of_mem hp))
    · exact List.Sublist.cons_cons (u, v) (ih p.1 (List.mem_map_of_mem hp))

theorem allSubdigraphs_nodup_of_nodup {n : Nat} {D : List (Fin n × Fin n)} (hD : D.Nodup) :
    (allSubdigraphs D).Nodup := by
  induction D with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    have ⟨he_notin, hes⟩ := List.nodup_cons.mp hD
    have hih := ih hes
    unfold allSubdigraphs at hih ⊢
    simp only [revSubdigraphs, List.map_append, List.map_map]
    have h1 : (revSubdigraphs es).map (Prod.fst ∘ fun p => (p.1, (u, v) :: p.2)) =
              (revSubdigraphs es).map Prod.fst := rfl
    have h2 : (revSubdigraphs es).map (Prod.fst ∘ fun p => ((u, v) :: p.1, (v, u) :: p.2)) =
              ((revSubdigraphs es).map Prod.fst).map ((u, v) :: ·) := by
      rw [List.map_map]; rfl
    rw [h1, h2, List.nodup_append]
    refine ⟨hih, hih.map _ (fun _ _ hne h => hne (List.cons.inj h).2), ?_⟩
    intro H1 hH1 H2 hH2 heq
    subst heq
    obtain ⟨H', _, hH'⟩ := List.mem_map.mp hH2
    have hmem : (u, v) ∈ H1 := by rw [← hH']; exact List.Mem.head _
    have hsub : H1.Sublist es := allSubdigraphs_sublist es H1 hH1
    exact he_notin (hsub.subset hmem)

/-- **Corollary 3E — Acyclic / Eulerian-Free Digraphs are `(outDeg D + 1)`-List-Colorable:**
If `D` is duplicate-free and contains no nonempty Eulerian spanning subdigraph, then
`|EE(D)| = 1` and `|EO(D)| = 0`, so `D` is `(outDeg D + 1)`-list-colorable. -/
theorem alon_tarsi_acyclic_list_colorable {n : Nat} (D : List (Fin n × Fin n))
    (hD : D.Nodup) (hno : ∀ H ∈ allSubdigraphs D, IsEulerian H → H = [])
    (L : Fin n → List Nat) (hnd : ∀ v, (L v).Nodup) (hlen : ∀ v, outDeg D v < (L v).length) :
    ∃ c : Fin n → Nat, (∀ v, c v ∈ L v) ∧ (∀ e ∈ D, c e.1 ≠ c e.2) := by
  letI : DecidablePred (IsEulerian (n := n)) :=
    fun H => decForallFin (fun w => outDeg H w = inDeg H w)
  have hev_eq : (evenEulerian D).length = 1 := by
    have hnd_e : (evenEulerian D).Nodup := (allSubdigraphs_nodup_of_nodup hD).filter _
    have hnd_1 : ([[]] : List (List (Fin n × Fin n))).Nodup :=
      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    have hmem : ∀ H, H ∈ evenEulerian D ↔ H ∈ ([[]] : List (List (Fin n × Fin n))) := by
      intro H
      simp only [evenEulerian, List.mem_filter, decide_eq_true_eq, List.mem_singleton]
      constructor
      · intro ⟨hsub, heul, _⟩; exact hno H hsub heul
      · intro h; subst h; exact ⟨allSubdigraphs_nil_mem D, fun _ => rfl, rfl⟩
    exact (perm_of_nodup_iff hnd_e hnd_1 hmem).length_eq
  have hodd_eq : (oddEulerian D).length = 0 := by
    cases h : oddEulerian D with
    | nil => rfl
    | cons H _ =>
      exfalso
      have hH : H ∈ oddEulerian D := by rw [h]; exact List.Mem.head _
      simp only [oddEulerian, List.mem_filter, decide_eq_true_eq] at hH
      have hnil := hno H hH.1 hH.2.1
      subst hnil
      simp at hH
  apply alon_tarsi_coloring_criterion D (by omega) L hnd hlen

/-- Directed even cycle `C_{2m}` on `Fin (2 * m)` with edges `i → (i + 1) mod (2m)`. -/
def evenCycleDigraph (m : Nat) (hm : 1 ≤ m) : List (Fin (2 * m) × Fin (2 * m)) :=
  (finList (2 * m)).map (fun i => (i, ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩))

theorem outDeg_evenCycleDigraph (m : Nat) (hm : 1 ≤ m) (w : Fin (2 * m)) :
    outDeg (evenCycleDigraph m hm) w = 1 := by
  have hgen : ∀ (l : List (Fin (2 * m))), l.Nodup →
      outDeg (l.map (fun i => (i, (⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m))))) w =
      if w ∈ l then 1 else 0 := by
    intro l hnd
    induction l with
    | nil => simp [outDeg]
    | cons a as ih =>
      have ⟨ha_notin, has⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, outDeg, ih has, List.mem_cons]
      if hw : w = a then
        subst hw
        simp [ha_notin]
      else
        simp [hw]
  rw [evenCycleDigraph, hgen (finList (2 * m)) (finList_nodup (2 * m))]
  simp [mem_finList w]

theorem outDeg_sublist_evenCycle (m : Nat) (hm : 1 ≤ m) {H : List (Fin (2 * m) × Fin (2 * m))}
    (hsub : H.Sublist (evenCycleDigraph m hm)) (i : Fin (2 * m)) :
    let e : Fin (2 * m) × Fin (2 * m) := (i, ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩)
    outDeg H i = (if e ∈ H then 1 else 0) ∧
    inDeg H e.2 = (if e ∈ H then 1 else 0) := by
  intro e
  have hD_nd : (evenCycleDigraph m hm).Nodup := by
    apply (finList_nodup (2 * m)).map
    intro a b hne heq
    exact hne (Prod.mk.inj heq).1
  have hH_nd : H.Nodup := hD_nd.sublist hsub
  have hmem_D : ∀ x ∈ H, x.2 = ⟨(x.1.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
    intro x hx
    obtain ⟨k, _, hk⟩ := List.mem_map.mp (hsub.subset hx)
    have h1 := (Prod.mk.inj hk).1
    have h2 := (Prod.mk.inj hk).2
    rw [← h2, ← h1]
  have hout : ∀ (l : List (Fin (2 * m) × Fin (2 * m))),
      l.Nodup → (∀ x ∈ l, x.2 = ⟨(x.1.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) →
      outDeg l i = if e ∈ l then 1 else 0 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro hnd hrel
      have ⟨hx_notin, hxs⟩ := List.nodup_cons.mp hnd
      rcases x with ⟨u, v⟩
      have hv_eq : v = ⟨(u.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := hrel (u, v) (List.Mem.head _)
      simp only [outDeg, ih hxs (fun y hy => hrel y (List.Mem.tail _ hy)), List.mem_cons]
      if hiu : i = u then
        subst hiu
        have he_eq : e = (i, v) := Prod.ext rfl hv_eq.symm
        simp [he_eq, hx_notin]
      else
        have he_ne : e ≠ (u, v) := fun h => hiu (Prod.mk.inj h).1
        simp [hiu, he_ne]
  have hin : ∀ (l : List (Fin (2 * m) × Fin (2 * m))),
      l.Nodup → (∀ x ∈ l, x.2 = ⟨(x.1.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) →
      inDeg l e.2 = if e ∈ l then 1 else 0 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro hnd hrel
      have ⟨hx_notin, hxs⟩ := List.nodup_cons.mp hnd
      rcases x with ⟨u, v⟩
      have hv_eq : v = ⟨(u.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := hrel (u, v) (List.Mem.head _)
      simp only [inDeg, ih hxs (fun y hy => hrel y (List.Mem.tail _ hy)), List.mem_cons]
      if he2v : e.2 = v then
        have hval_mod : (i.val + 1) % (2 * m) = (u.val + 1) % (2 * m) := by
          have := congrArg Fin.val he2v
          rw [hv_eq] at this
          exact this
        have hiu : i = u := by
          apply Fin.ext
          have hi_lt := i.isLt
          have hu_lt := u.isLt
          if hi_last : i.val + 1 = 2 * m then
            have hL : (i.val + 1) % (2 * m) = 0 := by rw [hi_last, Nat.mod_self]
            rw [hL] at hval_mod
            if hu_last : u.val + 1 = 2 * m then omega
            else
              have hR : (u.val + 1) % (2 * m) = u.val + 1 := Nat.mod_eq_of_lt (by omega)
              omega
          else
            have hL : (i.val + 1) % (2 * m) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hL] at hval_mod
            if hu_last : u.val + 1 = 2 * m then
              have hR : (u.val + 1) % (2 * m) = 0 := by rw [hu_last, Nat.mod_self]
              omega
            else
              have hR : (u.val + 1) % (2 * m) = u.val + 1 := Nat.mod_eq_of_lt (by omega)
              omega
        have he_eq : e = (u, v) := Prod.ext hiu he2v
        simp [he_eq, hx_notin]
      else
        have he_ne : e ≠ (u, v) := fun h => he2v (Prod.mk.inj h).2
        simp [he2v, he_ne]
  exact ⟨hout H hH_nd hmem_D, hin H hH_nd hmem_D⟩

theorem evenCycle_allSubdigraphs_full (m : Nat) (hm : 1 ≤ m) :
    evenCycleDigraph m hm ∈ allSubdigraphs (evenCycleDigraph m hm) := by
  have hgen : ∀ (D : List (Fin (2 * m) × Fin (2 * m))), D ∈ allSubdigraphs D := by
    intro D
    induction D with
    | nil => exact List.Mem.head _
    | cons e es ih =>
      rcases e with ⟨u, v⟩
      unfold allSubdigraphs at ih ⊢
      simp only [revSubdigraphs, List.map_append, List.map_map, List.mem_append, List.mem_map]
      right
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp ih
      refine ⟨p, hp, ?_⟩
      simp only [Function.comp_apply]
      rw [hpeq]
  exact hgen (evenCycleDigraph m hm)

/-- **THEOREM 3F — Universal Even-Cycle 2-Choosability (via Alon–Tarsi):**
For EVERY `m ≥ 1`, the even cycle `C_{2m}` has `|EE| = 2 ≠ 0 = |EO|` under its cyclic
orientation and is therefore 2-list-colorable: for ANY duplicate-free color lists
`L : Fin (2 * m) → List Nat` with `|L v| ≥ 2`, there constructively exists a proper
2-list-coloring `c : Fin (2 * m) → Nat`. -/
theorem alon_tarsi_even_cycle_2_choosable (m : Nat) (hm : 1 ≤ m)
    (L : Fin (2 * m) → List Nat) (hnd : ∀ v, (L v).Nodup) (hlen : ∀ v, 2 ≤ (L v).length) :
    ∃ c : Fin (2 * m) → Nat, (∀ v, c v ∈ L v) ∧
      (∀ e ∈ evenCycleDigraph m hm, c e.1 ≠ c e.2) := by
  let D := evenCycleDigraph m hm
  letI : DecidablePred (IsEulerian (n := 2 * m)) :=
    fun H => decForallFin (fun w => outDeg H w = inDeg H w)
  have hD_nd : D.Nodup := by
    apply (finList_nodup (2 * m)).map
    intro a b hne heq
    exact hne (Prod.mk.inj heq).1
  have hD_len : D.length = 2 * m := by
    simp [D, evenCycleDigraph, finList_length]
  have hD_eul : IsEulerian D := by
    intro w
    let prev : Fin (2 * m) := ⟨(w.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
    have hnext : (⟨(prev.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = w := by
      apply Fin.ext
      show (prev.val + 1) % (2 * m) = w.val
      have hw := w.isLt
      if hw0 : w.val = 0 then
        have hpv : prev.val = 2 * m - 1 := by
          simp only [prev, hw0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hpv]
        have hsum : 2 * m - 1 + 1 = 2 * m := by omega
        rw [hsum, Nat.mod_self, hw0]
      else
        have hpv : prev.val = w.val - 1 := by
          simp only [prev]
          have hsum : w.val + 2 * m - 1 = (w.val - 1) + 2 * m := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hpv]
        have hsum : w.val - 1 + 1 = w.val := by omega
        rw [hsum, Nat.mod_eq_of_lt hw]
    have hmem_prev : (prev, w) ∈ D := by
      rw [← hnext]
      exact List.mem_map_of_mem (mem_finList prev)
    have ⟨_, hin_eq⟩ := outDeg_sublist_evenCycle m hm (List.Sublist.refl D) prev
    rw [hnext] at hin_eq
    rw [outDeg_evenCycleDigraph m hm w, hin_eq]
    simp [hmem_prev]
  have heul_char : ∀ H ∈ allSubdigraphs D, IsEulerian H → H = [] ∨ H = D := by
    intro H hH heul
    have hsub : H.Sublist D := allSubdigraphs_sublist D H hH
    have hstep : ∀ i : Fin (2 * m),
        outDeg H ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = outDeg H i := by
      intro i
      have ⟨hout_i, hin_next⟩ := outDeg_sublist_evenCycle m hm hsub i
      rw [heul ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩, hin_next, hout_i]
    have hconst : ∀ k (hk : k < 2 * m), outDeg H ⟨k, hk⟩ = outDeg H ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hs := hstep ⟨k, by omega⟩
        have hmod : (k + 1) % (2 * m) = k + 1 := Nat.mod_eq_of_lt hk
        have hfin : (⟨(k + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨k + 1, hk⟩ :=
          Fin.ext hmod
        rw [hfin] at hs
        rw [hs, ih (by omega)]
    have h0_le : outDeg H ⟨0, by omega⟩ = 0 ∨ outDeg H ⟨0, by omega⟩ = 1 := by
      have ⟨hout0, _⟩ := outDeg_sublist_evenCycle m hm hsub ⟨0, by omega⟩
      rw [hout0]; split <;> simp
    rcases h0_le with h0 | h1
    · left
      have hlen0 : H.length = 0 := by
        rw [← sumFinNat_outDeg H, (sumFinNat_eq_zero_iff (outDeg H)).mpr]
        intro w
        have := hconst w.val w.isLt
        rw [h0] at this; exact this
      exact List.eq_nil_of_length_eq_zero hlen0
    · right
      have hlenD : H.length = D.length := by
        rw [← sumFinNat_outDeg H, hD_len]
        have heq1 : outDeg H = fun _ => 1 := by
          funext w
          have := hconst w.val w.isLt
          rw [h1] at this; exact this
        rw [heq1, sumFinNat_const, Nat.mul_one]
      exact hsub.eq_of_length hlenD
  have hD_ne_nil : D ≠ [] := by
    intro h; rw [h] at hD_len; simp at hD_len; omega
  have hev_eq : (evenEulerian D).length = 2 := by
    have hnd_e : (evenEulerian D).Nodup := (allSubdigraphs_nodup_of_nodup hD_nd).filter _
    have hnd_2 : ([[], D] : List (List (Fin (2 * m) × Fin (2 * m)))).Nodup := by
      simp [Ne.symm hD_ne_nil]
    have hmem : ∀ H, H ∈ evenEulerian D ↔ H ∈ [[], D] := by
      intro H
      simp only [evenEulerian, List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro ⟨hsub, heul, _⟩; exact heul_char H hsub heul
      · rintro (rfl | rfl)
        · exact ⟨allSubdigraphs_nil_mem D, fun _ => rfl, rfl⟩
        · exact ⟨evenCycle_allSubdigraphs_full m hm, hD_eul, by rw [hD_len]; omega⟩
    exact (perm_of_nodup_iff hnd_e hnd_2 hmem).length_eq
  have hodd_eq : (oddEulerian D).length = 0 := by
    cases h : oddEulerian D with
    | nil => rfl
    | cons H _ =>
      exfalso
      have hH : H ∈ oddEulerian D := by rw [h]; exact List.Mem.head _
      simp only [oddEulerian, List.mem_filter, decide_eq_true_eq] at hH
      rcases heul_char H hH.1 hH.2.1 with rfl | rfl
      · simp at hH
      · rw [hD_len] at hH; omega
  apply alon_tarsi_coloring_criterion D (by omega) L hnd
  intro v
  rw [outDeg_evenCycleDigraph m hm v]
  have := hlen v; omega

end AlonTarsi

end PolyExt
