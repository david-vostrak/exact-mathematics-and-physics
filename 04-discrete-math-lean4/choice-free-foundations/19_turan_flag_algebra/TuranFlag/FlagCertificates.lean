-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  TuranFlag/FlagCertificates.lean
  Concrete, 100% kernel-verified instantiations of the Choice-Free Razborov Flag-Algebra
  Positivity Soundness Kernel (TuranFlag.FlagAlgebra):
    1. Goodman Flag-Algebra Certificate proving c(K_3) >= 1/4 for ALL n : Nat
       via rank-1 2x2 LDL^T PSD Gram matrix Q_Goodman = [[1, -1], [-1, 1]].
    2. Exact N = 3 Unlabeled Averaging + Razborov Flag-Algebra Certificate proving
       pi(K_3) <= 1/2 (`4*(n-2)*|E(G)| <= n*(n-1)^2`) for ALL triangle-free graphs
       AND Goodman-Razborov linear triangle supersaturation for ALL graphs.
    3. Exact Sharp Mantel Flag-Algebra SOS Certificate proving `4*|E(G)| <= n^2`
       for ALL triangle-free graphs directly through `razborov_flag_cauchy_schwarz_soundness_fin`.
    4. Direct instantiation of `razborov_unlabeled_averaging_upper_soundness` on N = 3
       with a nontrivial local 2x2 LDL^T FlagSOSBlock.
-/
import TuranFlag.Basic
import TuranFlag.Mantel
import TuranFlag.Goodman
import TuranFlag.FlagAlgebra

namespace TuranFlag

/-! ### 0. Small Finite-Sum Unfolding and Integer Algebra Helpers -/

theorem finSumZ_one (f : Fin 1 → Int) : finSumZ f = f ⟨0, by omega⟩ := by
  change 0 + f ⟨0, by omega⟩ = f ⟨0, by omega⟩
  omega

theorem finSumZ_two (f : Fin 2 → Int) :
    finSumZ f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  change (0 + f ⟨0, by omega⟩) + f ⟨1, by omega⟩ = f ⟨0, by omega⟩ + f ⟨1, by omega⟩
  omega

theorem finSum_three (f : Fin 3 → Nat) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  change ((0 + f ⟨0, by omega⟩) + f ⟨1, by omega⟩) + f ⟨2, by omega⟩ =
    f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩
  omega

theorem finSum_succ_eq {n : Nat} (f : Fin (n + 1) → Nat) :
    finSum f = finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := rfl

theorem int_diff_sq_add_four_mul (a b : Int) :
    (a - b) * (a - b) + 4 * (a * b) = (a + b) * (a + b) := by
  have h1 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hc : b * a = a * b := Int.mul_comm b a
  rw [h1, h2, hc]
  omega

theorem int_poly_goodman_mantel (N : Int) :
    4 * (N * (N - 1) * (N - 2)) - N * (N - 1) * (N - 5) =
      3 * (N * (N - 1) * (N - 1)) := by
  have h1 : 4 * (N * (N - 1) * (N - 2)) = N * (N - 1) * (4 * (N - 2)) := by
    rw [← Int.mul_assoc, Int.mul_comm 4 (N * (N - 1)), Int.mul_assoc]
  have h2 : 3 * (N * (N - 1) * (N - 1)) = N * (N - 1) * (3 * (N - 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm 3 (N * (N - 1)), Int.mul_assoc]
  rw [h1, h2, ← Int.mul_sub]
  congr 1; omega

theorem int_mantel_sq_expand (N E d : Int) :
    (N * d + -(2 * E)) * (N * d + -(2 * E)) =
      N * N * (d * d) - 4 * N * E * d + 4 * (E * E) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have ha : (N * d) * (N * d) = N * N * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d N d, ← Int.mul_assoc]
  have hb : (N * d) * (-(2 * E)) = -(2 * N * E * d) := by
    rw [Int.mul_neg]
    congr 1
    calc N * d * (2 * E)
        = (2 * N) * (E * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm d 2 E, ← Int.mul_assoc,
                Int.mul_comm N 2, Int.mul_assoc, Int.mul_comm d E, ← Int.mul_assoc]
      _ = 2 * N * E * d := by rw [← Int.mul_assoc]
  have hc : (-(2 * E)) * (N * d) = -(2 * N * E * d) := by
    rw [Int.mul_comm, hb]
  have hd : (-(2 * E)) * (-(2 * E)) = 4 * (E * E) := by
    rw [Int.neg_mul_neg]
    calc (2 * E) * (2 * E)
        = (2 * 2) * (E * E) := by
            rw [Int.mul_assoc, Int.mul_left_comm E 2 E, ← Int.mul_assoc]
      _ = 4 * (E * E) := rfl
  rw [ha, hb, hc, hd]
  have h4 : 2 * N * E * d + 2 * N * E * d = 4 * N * E * d := by
    have : 2 * N + 2 * N = 4 * N := by omega
    calc 2 * N * E * d + 2 * N * E * d
        = (2 * N + 2 * N) * E * d := by rw [Int.add_mul, Int.add_mul]
      _ = 4 * N * E * d := by rw [this]
  omega

/-! ### 1. Concrete `2 × 2` Integer `LDL^T` PSD Gram Matrix `Q_Goodman = [[1, -1], [-1, 1]]` -/

/-- Exact rank-1 `LDL^T` Cholesky witness for `Q_Goodman = (1, -1)^T (1, -1) ⪰ 0`. -/
def choleskyGoodman : PSDCholesky 2 1 where
  weights := fun _ => 1
  weights_nonneg := fun _ => by decide
  factors := fun _ i => match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => -1

def QGoodman : Fin 2 → Fin 2 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 1

theorem QGoodman_eq_cholesky : ∀ i j : Fin 2, QGoodman i j = choleskyGoodman.entry i j := by
  intro i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl

/-- 1-vertex-type flags on `G : SimpleGraph n`:
    `f_0(v) = deg_G(v)` (edge flag) and `f_1(v) = deg_{G.compl}(v)` (non-edge flag). -/
def degFlags {n : Nat} (G : SimpleGraph n) : Fin 2 → Fin n → Int
  | ⟨0, _⟩, v => (G.deg v : Int)
  | ⟨1, _⟩, v => (G.compl.deg v : Int)

/-- The Razborov 1-type Flag-Algebra Cauchy-Schwarz SOS evaluation for `Q_Goodman`. -/
def goodmanFlagSOS {n : Nat} (G : SimpleGraph n) : Int :=
  finSumZ (fun v : Fin n =>
    finSumZ (fun i : Fin 2 => finSumZ (fun j : Fin 2 =>
      QGoodman i j * degFlags G i v * degFlags G j v)))

/-- Kernel-verified nonnegativity of `goodmanFlagSOS G` directly via Theorem 4. -/
theorem goodmanFlagSOS_nonneg {n : Nat} (G : SimpleGraph n) : 0 ≤ goodmanFlagSOS G :=
  razborov_flag_cauchy_schwarz_soundness_fin G (degFlags G) QGoodman choleskyGoodman
    QGoodman_eq_cholesky

/-- Explicit expansion of `goodmanFlagSOS G` into `∑_v (deg(v) - (n - 1 - deg(v)))^2`. -/
theorem goodmanFlagSOS_eq_sum_sq {n : Nat} (G : SimpleGraph n) :
    goodmanFlagSOS G =
      finSumZ (fun v : Fin n =>
        ((G.deg v : Int) - (G.compl.deg v : Int)) *
        ((G.deg v : Int) - (G.compl.deg v : Int))) := by
  unfold goodmanFlagSOS
  apply finSumZ_congr; intro v
  rw [quadratic_form_eq_sos choleskyGoodman QGoodman QGoodman_eq_cholesky (fun i => degFlags G i v)]
  rw [finSumZ_one, finSumZ_two]
  change 1 * ((1 * (G.deg v : Int) + (-1) * (G.compl.deg v : Int)) *
              (1 * (G.deg v : Int) + (-1) * (G.compl.deg v : Int))) = _
  have h1 : 1 * (G.deg v : Int) + (-1) * (G.compl.deg v : Int) =
            (G.deg v : Int) - (G.compl.deg v : Int) := by omega
  rw [h1, Int.one_mul]

/-- Exact algebraic identity relating `goodmanFlagSOS G` to the mixed-wedge degree sum. -/
theorem goodmanFlagSOS_add_four_mixed {n : Nat} (G : SimpleGraph n) :
    goodmanFlagSOS G + 4 * finSumZ (fun v : Fin n => (G.deg v : Int) * (G.compl.deg v : Int)) =
      (n : Int) * ((n : Int) - 1) * ((n : Int) - 1) := by
  match n with
  | 0 =>
    simp [goodmanFlagSOS, finSumZ]
  | m + 1 =>
    rw [goodmanFlagSOS_eq_sum_sq, ← finSumZ_mul_left, ← finSumZ_add]
    have hpt : ∀ v : Fin (m + 1),
        ((G.deg v : Int) - (G.compl.deg v : Int)) * ((G.deg v : Int) - (G.compl.deg v : Int)) +
        4 * ((G.deg v : Int) * (G.compl.deg v : Int)) =
        (((m + 1 : Nat) : Int) - 1) * (((m + 1 : Nat) : Int) - 1) := by
      intro v
      have hsum : G.deg v + G.compl.deg v = m := by
        have h := G.deg_add_deg_compl v; omega
      have hint : (G.deg v : Int) + (G.compl.deg v : Int) = ((m + 1 : Nat) : Int) - 1 := by omega
      rw [← hint]
      exact int_diff_sq_add_four_mul (G.deg v : Int) (G.compl.deg v : Int)
    rw [finSumZ_congr hpt, finSumZ_const, Int.mul_assoc]

/-! ### 2. Flag-Algebra Certificate 1: Goodman's Theorem `c(K_3) >= 1/4` (ALL `n : Nat`) -/

/-- Exact Razborov Flag-Algebra Certificate Identity for Goodman's Theorem:
    `24 * T(G) - n * (n - 1) * (n - 5) = 3 * goodmanFlagSOS G`. -/
theorem flag_certificate_goodman_identity (n : Nat) (G : SimpleGraph n) :
    24 * (G.numMonoTriangles : Int) - (n : Int) * ((n : Int) - 1) * ((n : Int) - 5) =
      3 * goodmanFlagSOS G := by
  match n with
  | 0 => simp [goodmanFlagSOS, finSumZ, SimpleGraph.numMonoTriangles, SimpleGraph.numTriangles, finSum]
  | 1 =>
    have htri0 : G.numMonoTriangles = 0 := by
      have hid := goodman_exact_identity_nat 1 G
      omega
    have hsos0 : goodmanFlagSOS G = 0 := by
      rw [goodmanFlagSOS_eq_sum_sq]
      have hz : ∀ v : Fin 1,
          ((G.deg v : Int) - (G.compl.deg v : Int)) *
          ((G.deg v : Int) - (G.compl.deg v : Int)) = 0 := by
        intro v
        have hd := G.deg_add_deg_compl v
        have h1 : G.deg v = 0 := by omega
        have h2 : G.compl.deg v = 0 := by omega
        simp [h1, h2]
      rw [finSumZ_congr hz, finSumZ_zero]
    rw [htri0, hsos0]
    simp
  | m + 2 =>
    have hid := goodman_exact_identity_nat (m + 2) G
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : m + 2 - 2 = m := by omega
    rw [hsub1, hsub2] at hid
    have hW_eq :
        finSumZ (fun v : Fin (m + 2) => (G.deg v : Int) * (G.compl.deg v : Int)) =
        (finSum (fun v : Fin (m + 2) => G.deg v * (m + 1 - G.deg v)) : Int) := by
      rw [← finSumZ_ofNat_eq]
      apply finSumZ_congr; intro v
      rw [G.deg_compl v, hsub1, Int.natCast_mul]
    have hsos := goodmanFlagSOS_add_four_mixed G
    rw [hW_eq] at hsos
    have hidZ :
        ((6 * G.numMonoTriangles +
          3 * finSum (fun v => G.deg v * (m + 1 - G.deg v)) : Nat) : Int) =
        (((m + 2) * (m + 1) * m : Nat) : Int) := congrArg Int.ofNat hid
    simp only [Int.natCast_add, Int.natCast_mul] at hidZ
    have hc1 : ((1 : Nat) : Int) = 1 := rfl
    have hc2 : ((2 : Nat) : Int) = 2 := rfl
    have hc3 : ((3 : Nat) : Int) = 3 := rfl
    have hc6 : ((6 : Nat) : Int) = 6 := rfl
    rw [hc1, hc2, hc3, hc6] at hidZ
    have hcast2 : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
    rw [hcast2] at hsos ⊢
    have halg :
        ((m : Int) + 2) * (((m : Int) + 2) - 1) * (((m : Int) + 2) - 5) =
        4 * (((m : Int) + 2) * ((m : Int) + 1) * (m : Int)) -
        3 * (((m : Int) + 2) * (((m : Int) + 2) - 1) * (((m : Int) + 2) - 1)) := by
      have hp := int_poly_goodman_mantel ((m : Int) + 2)
      have hA : ((m : Int) + 2) - 1 = (m : Int) + 1 := by omega
      have hB : ((m : Int) + 2) - 2 = (m : Int) := by omega
      rw [hA, hB] at hp
      rw [hA]
      omega
    rw [halg]
    omega

/--
  KERNEL-VERIFIED FLAG-ALGEBRA CERTIFICATE FOR GOODMAN (`c(K_3) >= 1/4`):
  Proved directly through `razborov_flag_cauchy_schwarz_soundness_fin` (`goodmanFlagSOS_nonneg`).
-/
theorem flag_certificate_goodman_ramsey_mult (n : Nat) (G : SimpleGraph n) :
    (n : Int) * ((n : Int) - 1) * ((n : Int) - 5) ≤ 24 * (G.numMonoTriangles : Int) := by
  have hid := flag_certificate_goodman_identity n G
  have hnn := goodmanFlagSOS_nonneg G
  omega

/-! ### 3. Bridging `subCount` Observables on `kSubsets` to Exact Graph Counts -/

/-- 2-vertex observable counting edges (`K_2`). -/
def obsK2 (H : SimpleGraph 2) : Int :=
  if H.adj ⟨0, by omega⟩ ⟨1, by omega⟩ then 1 else 0

/-- 3-vertex induced-edge-count observables `e_0, e_1, e_2, e_3` and `mono_3`. -/
def obsE0 (H : SimpleGraph 3) : Int := if H.numEdges = 0 then 1 else 0
def obsE1 (H : SimpleGraph 3) : Int := if H.numEdges = 1 then 1 else 0
def obsE2 (H : SimpleGraph 3) : Int := if H.numEdges = 2 then 1 else 0
def obsE3 (H : SimpleGraph 3) : Int := if H.numEdges = 3 then 1 else 0
def obsMono3 (H : SimpleGraph 3) : Int :=
  if H.numEdges = 0 ∨ H.numEdges = 3 then 1 else 0

/-- Exact `kSubsets n 1` sum equals `finSumZ` over `Fin n`. -/
theorem listSumZ_kSubsets_one {n : Nat} (f : Fin n → Int) :
    listSumZ (kSubsets n 1) (fun σ => f (σ ⟨0, by omega⟩)) = finSumZ f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [kSubsets, listSumZ_append, listSumZ_map, listSumZ, Int.add_zero]
    rw [ih (fun i : Fin n => f i.castSucc)]
    simp only [finSumZ, appendLast]
    rfl

/-- Exact bridge: `subCount obsK2 G = (G.numEdges : Int)` for ALL `n : Nat`. -/
theorem subCount_obsK2_eq_numEdges {n : Nat} (G : SimpleGraph n) :
    subCount obsK2 G = (G.numEdges : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold subCount
    simp only [kSubsets, listSumZ_append, listSumZ_map]
    have hfirst :
        listSumZ (kSubsets n 2) (fun σ => obsK2 (G.induced (fun i => (σ i).castSucc))) =
        ((G.induced Fin.castSucc).numEdges : Int) := ih (G.induced Fin.castSucc)
    have hsecond :
        listSumZ (kSubsets n 1) (fun σ => obsK2 (G.induced (appendLast σ))) =
        finSumZ (fun u : Fin n => if G.adj u.castSucc (Fin.last n) then 1 else 0) := by
      have hcongr : ∀ σ ∈ kSubsets n 1,
          obsK2 (G.induced (appendLast σ)) =
          if G.adj (σ ⟨0, by omega⟩).castSucc (Fin.last n) then 1 else 0 := by
        intro σ _
        unfold obsK2 SimpleGraph.induced appendLast
        rfl
      rw [listSumZ_congr hcongr]
      exact listSumZ_kSubsets_one (fun u : Fin n => if G.adj u.castSucc (Fin.last n) then 1 else 0)
    rw [hfirst, hsecond]
    have hnum_split :
        G.numEdges = (G.induced Fin.castSucc).numEdges +
          finSum (fun u : Fin n => if G.adj u.castSucc (Fin.last n) then 1 else 0) := by
      unfold SimpleGraph.numEdges
      rw [finSum_succ_eq]
      have hlast0 : finSum (fun v : Fin (n + 1) =>
          if (Fin.last n).val < v.val && G.adj (Fin.last n) v then 1 else 0) = 0 := by
        apply finSum_eq_zero_of_all_zero; intro v
        have hlt := v.isLt
        have hnot : ¬(n < v.val) := by omega
        simp [Fin.last, hnot]
      rw [hlast0, Nat.add_zero]
      have hinner : ∀ u : Fin n,
          finSum (fun v : Fin (n + 1) =>
            if u.castSucc.val < v.val && G.adj u.castSucc v then 1 else 0) =
          finSum (fun v : Fin n =>
            if u.val < v.val && (G.induced Fin.castSucc).adj u v then 1 else 0) +
          (if G.adj u.castSucc (Fin.last n) then 1 else 0) := by
        intro u
        rw [finSum_succ_eq]
        simp only [SimpleGraph.induced, Fin.val_castSucc, Fin.val_last]
        have hult : u.val < n := u.isLt
        simp [hult]
      rw [finSum_congr hinner, finSum_add]
    have hcast :
        finSumZ (fun u : Fin n => if G.adj u.castSucc (Fin.last n) then (1 : Int) else 0) =
        (finSum (fun u : Fin n => if G.adj u.castSucc (Fin.last n) then 1 else 0) : Int) := by
      rw [← finSumZ_ofNat_eq]
      apply finSumZ_congr; intro u
      cases G.adj u.castSucc (Fin.last n) <;> rfl
    rw [hcast, hnum_split, Int.natCast_add]

/-- On any 3-vertex graph `H`, `H.numEdges` equals the sum of its 3 undirected pairs. -/
theorem numEdges_three_eq (H : SimpleGraph 3) :
    H.numEdges =
      (if H.adj ⟨0, by omega⟩ ⟨1, by omega⟩ then 1 else 0) +
      (if H.adj ⟨0, by omega⟩ ⟨2, by omega⟩ then 1 else 0) +
      (if H.adj ⟨1, by omega⟩ ⟨2, by omega⟩ then 1 else 0) := by
  unfold SimpleGraph.numEdges
  rw [finSum_three, finSum_three, finSum_three, finSum_three]
  cases H.adj ⟨0, by omega⟩ ⟨1, by omega⟩ <;>
  cases H.adj ⟨0, by omega⟩ ⟨2, by omega⟩ <;>
  cases H.adj ⟨1, by omega⟩ ⟨2, by omega⟩ <;> simp

/-- Exact classification of every 3-vertex graph `H : SimpleGraph 3` by edge count `0, 1, 2, 3`. -/
theorem three_vertex_obs_identities (H : SimpleGraph 3) :
    obsE0 H + obsE1 H + obsE2 H + obsE3 H = 1 ∧
    subCount obsK2 H = obsE1 H + 2 * obsE2 H + 3 * obsE3 H ∧
    obsMono3 H = obsE0 H + obsE3 H := by
  rw [subCount_obsK2_eq_numEdges]
  have h3 := numEdges_three_eq H
  have hle : H.numEdges ≤ 3 := by
    rw [h3]
    cases H.adj ⟨0, by omega⟩ ⟨1, by omega⟩ <;>
    cases H.adj ⟨0, by omega⟩ ⟨2, by omega⟩ <;>
    cases H.adj ⟨1, by omega⟩ ⟨2, by omega⟩ <;> decide
  unfold obsE0 obsE1 obsE2 obsE3 obsMono3
  match he : H.numEdges with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 => omega

/-- Exact bridge: `subCount obsE3 G = (G.numTriangles : Int)` for ALL `n : Nat`. -/
theorem subCount_obsE3_eq_numTriangles {n : Nat} (G : SimpleGraph n) :
    subCount obsE3 G = (G.numTriangles : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold subCount
    simp only [kSubsets, listSumZ_append, listSumZ_map]
    have hfirst :
        listSumZ (kSubsets n 3) (fun σ => obsE3 (G.induced (fun i => (σ i).castSucc))) =
        ((G.induced Fin.castSucc).numTriangles : Int) := ih (G.induced Fin.castSucc)
    have hobs3_append : ∀ σ : Fin 2 → Fin n,
        obsE3 (G.induced (appendLast σ)) =
        if G.adj (σ ⟨0, by omega⟩).castSucc (σ ⟨1, by omega⟩).castSucc &&
           G.adj (σ ⟨1, by omega⟩).castSucc (Fin.last n) &&
           G.adj (σ ⟨0, by omega⟩).castSucc (Fin.last n) then 1 else 0 := by
      intro σ
      unfold obsE3
      rw [numEdges_three_eq]
      have h0 : appendLast σ ⟨0, by omega⟩ = (σ ⟨0, by omega⟩).castSucc := rfl
      have h1 : appendLast σ ⟨1, by omega⟩ = (σ ⟨1, by omega⟩).castSucc := rfl
      have h2 : appendLast σ ⟨2, by omega⟩ = Fin.last n := rfl
      simp only [SimpleGraph.induced, h0, h1, h2]
      cases G.adj (σ ⟨0, by omega⟩).castSucc (σ ⟨1, by omega⟩).castSucc <;>
      cases G.adj (σ ⟨1, by omega⟩).castSucc (Fin.last n) <;>
      cases G.adj (σ ⟨0, by omega⟩).castSucc (Fin.last n) <;> rfl
    let G' : SimpleGraph n := {
      adj := fun u v => G.adj u.castSucc v.castSucc &&
                        G.adj v.castSucc (Fin.last n) &&
                        G.adj u.castSucc (Fin.last n)
      loopless := fun v => by simp [G.loopless]
      symm := fun u v => by
        rw [G.symm u.castSucc v.castSucc]
        cases G.adj v.castSucc u.castSucc <;>
        cases G.adj v.castSucc (Fin.last n) <;>
        cases G.adj u.castSucc (Fin.last n) <;> rfl
    }
    have hsecond :
        listSumZ (kSubsets n 2) (fun σ => obsE3 (G.induced (appendLast σ))) =
        (G'.numEdges : Int) := by
      have hcongr : ∀ σ ∈ kSubsets n 2, obsE3 (G.induced (appendLast σ)) = obsK2 (G'.induced σ) := by
        intro σ _
        rw [hobs3_append σ]
        rfl
      rw [listSumZ_congr hcongr]
      exact subCount_obsK2_eq_numEdges G'
    rw [hfirst, hsecond]
    have htri_split : G.numTriangles = (G.induced Fin.castSucc).numTriangles + G'.numEdges := by
      unfold SimpleGraph.numTriangles SimpleGraph.numEdges
      rw [finSum_succ_eq]
      have hlast_u : finSum (fun v : Fin (n + 1) => finSum (fun w : Fin (n + 1) =>
          if (Fin.last n).val < v.val && v.val < w.val &&
             G.adj (Fin.last n) v && G.adj v w && G.adj (Fin.last n) w then 1 else 0)) = 0 := by
        apply finSum_eq_zero_of_all_zero; intro v
        apply finSum_eq_zero_of_all_zero; intro w
        have hlt := v.isLt
        have hnot : ¬(n < v.val) := by omega
        simp [Fin.last, hnot]
      rw [hlast_u, Nat.add_zero]
      have hmid : ∀ u : Fin n,
          finSum (fun v : Fin (n + 1) => finSum (fun w : Fin (n + 1) =>
            if u.castSucc.val < v.val && v.val < w.val &&
               G.adj u.castSucc v && G.adj v w && G.adj u.castSucc w then 1 else 0)) =
          finSum (fun v : Fin n => finSum (fun w : Fin n =>
            if u.val < v.val && v.val < w.val &&
               (G.induced Fin.castSucc).adj u v &&
               (G.induced Fin.castSucc).adj v w &&
               (G.induced Fin.castSucc).adj u w then 1 else 0)) +
          finSum (fun v : Fin n => if u.val < v.val && G'.adj u v then 1 else 0) := by
        intro u
        rw [finSum_succ_eq]
        have hlast_v : finSum (fun w : Fin (n + 1) =>
            if u.castSucc.val < (Fin.last n).val && (Fin.last n).val < w.val &&
               G.adj u.castSucc (Fin.last n) && G.adj (Fin.last n) w &&
               G.adj u.castSucc w then 1 else 0) = 0 := by
          apply finSum_eq_zero_of_all_zero; intro w
          have hlt := w.isLt
          have hnot : ¬(n < w.val) := by omega
          simp [Fin.last, hnot]
        rw [hlast_v, Nat.add_zero, ← finSum_add]
        apply finSum_congr; intro v
        rw [finSum_succ_eq]
        simp only [SimpleGraph.induced, Fin.val_castSucc, Fin.val_last]
        congr 1
        have hvlt : v.val < n := v.isLt
        simp only [hvlt, decide_true, Bool.and_true, G']
        simp [Bool.and_assoc]
      rw [finSum_congr hmid, finSum_add]
    rw [htri_split, Int.natCast_add]

theorem subCount_obsE0_eq_compl_numTriangles {n : Nat} (G : SimpleGraph n) :
    subCount obsE0 G = (G.compl.numTriangles : Int) := by
  have hcongr : ∀ σ ∈ kSubsets n 3, obsE0 (G.induced σ) = obsE3 (G.compl.induced σ) := by
    intro σ hmem
    have h01 : σ ⟨0, by omega⟩ ≠ σ ⟨1, by omega⟩ := kSubsets_injective hmem (by decide)
    have h02 : σ ⟨0, by omega⟩ ≠ σ ⟨2, by omega⟩ := kSubsets_injective hmem (by decide)
    have h12 : σ ⟨1, by omega⟩ ≠ σ ⟨2, by omega⟩ := kSubsets_injective hmem (by decide)
    unfold obsE0 obsE3
    rw [numEdges_three_eq, numEdges_three_eq]
    simp only [SimpleGraph.induced, SimpleGraph.compl, h01, h02, h12, ↓reduceIte]
    have hbool : ∀ a b c : Bool,
        (if ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)) = 0 then (1 : Int) else 0) =
        (if ((if !a then 1 else 0) + (if !b then 1 else 0) + (if !c then 1 else 0)) = 3 then 1 else 0) := by
      intro a b c; cases a <;> cases b <;> cases c <;> rfl
    exact hbool _ _ _
  unfold subCount
  rw [listSumZ_congr hcongr]
  exact subCount_obsE3_eq_numTriangles G.compl

theorem subCount_obsE1_nonneg {n : Nat} (G : SimpleGraph n) : 0 ≤ subCount obsE1 G := by
  unfold subCount
  apply listSumZ_nonneg
  intro σ _
  unfold obsE1
  by_cases h : (G.induced σ).numEdges = 1 <;> simp [h]

/-! ### 4. Flag-Algebra Certificate 2: Razborov's Exact `N = 3` Mantel Certificate (`pi(K_3) <= 1/2`) -/

/--
  EXACT RAZBOROV `N = 3` FLAG-ALGEBRA IDENTITY FOR ALL `n : Nat` AND ALL `G : SimpleGraph n`:
    `4 * (n - 2) * |E(G)| + goodmanFlagSOS G + 4 * e_1(G) = n * (n - 1)^2 + 12 * |K_3(G)|`,
  derived directly by combining `induced_subgraph_count_averaging` (`k = 2, N = 3`) with
  `flag_certificate_goodman_identity` (`Q_Goodman = [[1, -1], [-1, 1]]`).
-/
theorem flag_certificate_mantel_razborov_identity (n : Nat) (G : SimpleGraph n) :
    4 * ((n : Int) - 2) * (G.numEdges : Int) + goodmanFlagSOS G + 4 * subCount obsE1 G =
      (n : Int) * ((n : Int) - 1) * ((n : Int) - 1) + 12 * (G.numTriangles : Int) := by
  match n with
  | 0 =>
    simp [goodmanFlagSOS, finSumZ, subCount, kSubsets, listSumZ,
          SimpleGraph.numEdges, SimpleGraph.numTriangles, finSum]
  | 1 =>
    have hE0 : G.numEdges = 0 := by
      have h := G.two_mul_numEdges
      have h2 : G.twoE = 0 := by
        unfold SimpleGraph.twoE SimpleGraph.deg
        simp [finSum, G.loopless]
      omega
    have hT0 : G.numTriangles = 0 := by
      have h := G.six_mul_numTriangles
      have h2 : G.orderedTriangles = 0 := by
        unfold SimpleGraph.orderedTriangles
        simp [finSum, G.loopless]
      omega
    have hsos0 : goodmanFlagSOS G = 0 := by
      rw [goodmanFlagSOS_eq_sum_sq]
      have hz : ∀ v : Fin 1,
          ((G.deg v : Int) - (G.compl.deg v : Int)) *
          ((G.deg v : Int) - (G.compl.deg v : Int)) = 0 := by
        intro v
        have hd := G.deg_add_deg_compl v
        have h1 : G.deg v = 0 := by omega
        have h2 : G.compl.deg v = 0 := by omega
        simp [h1, h2]
      rw [finSumZ_congr hz, finSumZ_zero]
    have he10 : subCount obsE1 G = 0 := by
      unfold subCount
      rw [kSubsets_eq_nil_of_lt (by omega)]
      rfl
    rw [hE0, hT0, hsos0, he10]
    simp
  | 2 =>
    have hT0 : G.numTriangles = 0 := by
      have h := subCount_obsE3_eq_numTriangles G
      unfold subCount at h
      rw [kSubsets_eq_nil_of_lt (by omega)] at h
      simp [listSumZ] at h
      omega
    have he10 : subCount obsE1 G = 0 := by
      unfold subCount
      rw [kSubsets_eq_nil_of_lt (by omega)]
      rfl
    have hsos2 : goodmanFlagSOS G = 2 := by
      rw [goodmanFlagSOS_eq_sum_sq]
      have hpt : ∀ v : Fin 2,
          ((G.deg v : Int) - (G.compl.deg v : Int)) *
          ((G.deg v : Int) - (G.compl.deg v : Int)) = 1 := by
        intro v
        have hsum := G.deg_add_deg_compl v
        have hd0 : G.deg v = 0 ∨ G.deg v = 1 := by omega
        rcases hd0 with h0 | h1
        · have hc : G.compl.deg v = 1 := by omega
          simp [h0, hc]
        · have hc : G.compl.deg v = 0 := by omega
          simp [h1, hc]
      rw [finSumZ_congr hpt, finSumZ_const]
      decide
    rw [hT0, he10, hsos2]
    simp
  | m + 3 =>
    have havgK2 := induced_subgraph_count_averaging (n := m + 3) (N := 3) (k := 2) (by omega) obsK2 G
    rw [subCount_obsK2_eq_numEdges] at havgK2
    have hch1 : choose (m + 3 - 2) (3 - 2) = m + 1 := by
      have hsub1 : m + 3 - 2 = m + 1 := by omega
      have hsub2 : 3 - 2 = 1 := rfl
      rw [hsub1, hsub2, choose_one]
    rw [hch1] at havgK2
    have hK2_decomp :
        listSumZ (kSubsets (m + 3) 3) (fun ι => subCount obsK2 (G.induced ι)) =
        subCount obsE1 G + 2 * subCount obsE2 G + 3 * subCount obsE3 G := by
      have hpt : ∀ ι ∈ kSubsets (m + 3) 3,
          subCount obsK2 (G.induced ι) =
          obsE1 (G.induced ι) + 2 * obsE2 (G.induced ι) + 3 * obsE3 (G.induced ι) :=
        fun ι _ => (three_vertex_obs_identities (G.induced ι)).2.1
      rw [listSumZ_congr hpt, listSumZ_add, listSumZ_add, listSumZ_mul_left, listSumZ_mul_left]
      rfl
    have htot3 :
        subCount obsE0 G + subCount obsE1 G + subCount obsE2 G + subCount obsE3 G =
        (choose (m + 3) 3 : Int) := by
      unfold subCount
      rw [← listSumZ_add, ← listSumZ_add, ← listSumZ_add]
      have hpt : ∀ ι ∈ kSubsets (m + 3) 3,
          obsE0 (G.induced ι) + obsE1 (G.induced ι) + obsE2 (G.induced ι) + obsE3 (G.induced ι) = 1 :=
        fun ι _ => (three_vertex_obs_identities (G.induced ι)).1
      rw [listSumZ_congr hpt, listSumZ_const, kSubsets_length, Int.mul_one]
    have he0 := subCount_obsE0_eq_compl_numTriangles G
    have he3 := subCount_obsE3_eq_numTriangles G
    have hmono : subCount obsE0 G + subCount obsE3 G = (G.numMonoTriangles : Int) := by
      rw [he0, he3]
      unfold SimpleGraph.numMonoTriangles
      omega
    have hgood := flag_certificate_goodman_identity (m + 3) G
    have hch3_nat := six_mul_choose_three (m + 3)
    have hch3_int : 6 * (choose (m + 3) 3 : Int) =
        (((m + 3 : Nat) : Int)) * (((m + 3 : Nat) : Int) - 1) * (((m + 3 : Nat) : Int) - 2) := by
      have h0 : ((6 * choose (m + 3) 3 : Nat) : Int) =
                (((m + 3) * (m + 3 - 1) * (m + 3 - 2) : Nat) : Int) := congrArg Int.ofNat hch3_nat
      simp only [Int.natCast_mul] at h0
      have hc6 : ((6 : Nat) : Int) = 6 := rfl
      have hs1 : ((m + 3 - 1 : Nat) : Int) = ((m + 3 : Nat) : Int) - 1 := by omega
      have hs2 : ((m + 3 - 2 : Nat) : Int) = ((m + 3 : Nat) : Int) - 2 := by omega
      rw [hc6, hs1, hs2] at h0
      exact h0
    have hpoly := int_poly_goodman_mantel ((m + 3 : Nat) : Int)
    have hm1 : ((m + 1 : Nat) : Int) = ((m + 3 : Nat) : Int) - 2 := by omega
    rw [hK2_decomp, hm1] at havgK2
    have h4E : 4 * (((m + 3 : Nat) : Int) - 2) * (G.numEdges : Int) =
        4 * subCount obsE1 G + 8 * subCount obsE2 G + 12 * subCount obsE3 G := by
      have hmul : 4 * ((((m + 3 : Nat) : Int) - 2) * (G.numEdges : Int)) =
          4 * (subCount obsE1 G + 2 * subCount obsE2 G + 3 * subCount obsE3 G) :=
        congrArg (4 * ·) havgK2.symm
      rw [← Int.mul_assoc] at hmul
      omega
    rw [h4E, he3]
    omega

/--
  KERNEL-VERIFIED FLAG-ALGEBRA CERTIFICATE FOR MANTEL DENSITY (`pi(K_3) <= 1/2`):
  Proved directly through `razborov_flag_cauchy_schwarz_soundness_fin` (`goodmanFlagSOS_nonneg`)
  and `induced_subgraph_count_averaging` (`k = 2, N = 3`).
  For EVERY triangle-free graph `G` on `Fin n`:
    `4 * (n - 2) * |E(G)| <= n * (n - 1)^2` (so `|E(G)| / C(n, 2) <= (1/2) * (n-1)/(n-2)`).
-/
theorem flag_certificate_mantel_density_razborov (n : Nat) (G : SimpleGraph n)
    (htf : G.TriangleFree) :
    4 * ((n : Int) - 2) * (G.numEdges : Int) ≤ (n : Int) * ((n : Int) - 1) * ((n : Int) - 1) := by
  have hid := flag_certificate_mantel_razborov_identity n G
  have htri0 : G.numTriangles = 0 := G.numTriangles_eq_zero_of_triangleFree htf
  have hsos := goodmanFlagSOS_nonneg G
  have he1 := subCount_obsE1_nonneg G
  rw [htri0] at hid
  omega

/--
  KERNEL-VERIFIED FLAG-ALGEBRA LINEAR TRIANGLE SUPERSATURATION (Goodman-Razborov):
  For EVERY graph `G` on `Fin n`:
    `4 * (n - 2) * |E(G)| - n * (n - 1)^2 <= 12 * |K_3(G)|`.
-/
theorem flag_certificate_triangle_supersaturation (n : Nat) (G : SimpleGraph n) :
    4 * ((n : Int) - 2) * (G.numEdges : Int) - (n : Int) * ((n : Int) - 1) * ((n : Int) - 1) ≤
      12 * (G.numTriangles : Int) := by
  have hid := flag_certificate_mantel_razborov_identity n G
  have hsos := goodmanFlagSOS_nonneg G
  have he1 := subCount_obsE1_nonneg G
  omega

/-! ### 5. Flag-Algebra Certificate 3: Exact Sharp Mantel `4 * |E(G)| <= n^2` via Flag SOS -/

/-- Exact rank-1 `LDL^T` Cholesky witness for `Q_Mantel(n, E) = (n, -2E)^T (n, -2E) ⪰ 0`. -/
def choleskyMantel (n E : Nat) : PSDCholesky 2 1 where
  weights := fun _ => 1
  weights_nonneg := fun _ => by decide
  factors := fun _ i => match i with
    | ⟨0, _⟩ => (n : Int)
    | ⟨1, _⟩ => -(2 * (E : Int))

def QMantel (n E : Nat) : Fin 2 → Fin 2 → Int :=
  (choleskyMantel n E).entry

def degConstFlags {n : Nat} (G : SimpleGraph n) : Fin 2 → Fin n → Int
  | ⟨0, _⟩, v => (G.deg v : Int)
  | ⟨1, _⟩, _ => 1

/--
  KERNEL-VERIFIED FLAG-ALGEBRA SOS PROOF OF SHARP MANTEL (`4 * |E(G)| <= n^2`):
  Uses `razborov_flag_cauchy_schwarz_soundness_fin` with `Q_Mantel(n, |E(G)|) ⪰ 0`
  to prove `0 <= ∑_v (n * deg(v) - 2 * |E(G)|)^2 = n^2 * ∑ deg(v)^2 - 4 * n * |E(G)|^2`,
  directly yielding `4 * |E(G)| <= n^2` for ALL `n : Nat` and ALL triangle-free `G`.
-/
theorem flag_certificate_mantel_exact_sos (n : Nat) (G : SimpleGraph n)
    (htf : G.TriangleFree) :
    4 * G.numEdges ≤ n * n := by
  have hsos :
      0 ≤ finSumZ (fun v : Fin n =>
            finSumZ (fun i : Fin 2 => finSumZ (fun j : Fin 2 =>
              QMantel n G.numEdges i j * degConstFlags G i v * degConstFlags G j v))) :=
    razborov_flag_cauchy_schwarz_soundness_fin G (degConstFlags G) (QMantel n G.numEdges)
      (choleskyMantel n G.numEdges) (fun _ _ => rfl)
  have hexp :
      finSumZ (fun v : Fin n =>
        finSumZ (fun i : Fin 2 => finSumZ (fun j : Fin 2 =>
          QMantel n G.numEdges i j * degConstFlags G i v * degConstFlags G j v))) =
      (n : Int) * (n : Int) * (finSum (fun v => G.deg v * G.deg v) : Int) -
      4 * (n : Int) * ((G.numEdges : Int) * (G.numEdges : Int)) := by
    have hpt : ∀ v : Fin n,
        finSumZ (fun i : Fin 2 => finSumZ (fun j : Fin 2 =>
          QMantel n G.numEdges i j * degConstFlags G i v * degConstFlags G j v)) =
        (n : Int) * (n : Int) * ((G.deg v : Int) * (G.deg v : Int)) -
        4 * (n : Int) * (G.numEdges : Int) * (G.deg v : Int) +
        4 * ((G.numEdges : Int) * (G.numEdges : Int)) := by
      intro v
      rw [quadratic_form_eq_sos (choleskyMantel n G.numEdges) (QMantel n G.numEdges)
            (fun _ _ => rfl) (fun i => degConstFlags G i v)]
      rw [finSumZ_one, finSumZ_two]
      change 1 * (((n : Int) * (G.deg v : Int) + -(2 * (G.numEdges : Int)) * 1) *
                  ((n : Int) * (G.deg v : Int) + -(2 * (G.numEdges : Int)) * 1)) = _
      rw [Int.one_mul, Int.mul_one]
      exact int_mantel_sq_expand (n : Int) (G.numEdges : Int) (G.deg v : Int)
    rw [finSumZ_congr hpt, finSumZ_add, finSumZ_sub, finSumZ_mul_left, finSumZ_mul_left,
        finSumZ_const]
    have hsum_sq : finSumZ (fun v : Fin n => (G.deg v : Int) * (G.deg v : Int)) =
        (finSum (fun v => G.deg v * G.deg v) : Int) := by
      rw [← finSumZ_ofNat_eq]
      apply finSumZ_congr; intro v
      rw [Int.natCast_mul]
    have hsum_d : finSumZ (fun v : Fin n => (G.deg v : Int)) = 2 * (G.numEdges : Int) := by
      rw [finSumZ_ofNat_eq]
      have h : finSum (fun v : Fin n => G.deg v) = 2 * G.numEdges := G.two_mul_numEdges.symm
      rw [h]
      omega
    rw [hsum_sq, hsum_d]
    have hterm1 : 4 * (n : Int) * (G.numEdges : Int) * (2 * (G.numEdges : Int)) =
        8 * (n : Int) * ((G.numEdges : Int) * (G.numEdges : Int)) := by
      have halg : ∀ (N E : Int), 4 * N * E * (2 * E) = 8 * N * (E * E) := by
        intro N E
        calc 4 * N * E * (2 * E)
            = (4 * 2) * N * (E * E) := by
                rw [Int.mul_assoc (4 * N), Int.mul_left_comm E 2 E,
                    ← Int.mul_assoc (4 * N) 2 (E * E),
                    Int.mul_right_comm 4 N 2]
          _ = 8 * N * (E * E) := rfl
      exact halg (n : Int) (G.numEdges : Int)
    have hterm2 : (n : Int) * (4 * ((G.numEdges : Int) * (G.numEdges : Int))) =
        4 * (n : Int) * ((G.numEdges : Int) * (G.numEdges : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (n : Int) 4]
    have h8eq : 8 * (n : Int) * ((G.numEdges : Int) * (G.numEdges : Int)) =
        2 * (4 * (n : Int) * ((G.numEdges : Int) * (G.numEdges : Int))) := by
      have h24 : (8 : Int) = 2 * 4 := rfl
      rw [h24, Int.mul_assoc 2 4, Int.mul_assoc 2]
    rw [hterm1, hterm2, h8eq]
    omega
  rw [hexp] at hsos
  have hdeg_nat : 2 * finSum (fun v => G.deg v * G.deg v) ≤ n * (2 * G.numEdges) := by
    have h := two_mul_sum_deg_sq_le_of_triangleFree G htf
    rw [← G.two_mul_numEdges] at h
    exact h
  have hdeg_int : (finSum (fun v => G.deg v * G.deg v) : Int) ≤ (n : Int) * (G.numEdges : Int) := by
    have h1 : finSum (fun v => G.deg v * G.deg v) ≤ n * G.numEdges := by
      have : n * (2 * G.numEdges) = 2 * (n * G.numEdges) := by
        rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
      omega
    have h2 := Int.ofNat_le.mpr h1
    simpa [Int.natCast_mul] using h2
  have hnn_sq : 0 ≤ (n : Int) * (n : Int) := int_sq_nonneg (n : Int)
  have hbound : (n : Int) * (n : Int) * (finSum (fun v => G.deg v * G.deg v) : Int) ≤
      (n : Int) * (n : Int) * ((n : Int) * (G.numEdges : Int)) :=
    Int.mul_le_mul_of_nonneg_left hdeg_int hnn_sq
  have hmain : 4 * (n : Int) * ((G.numEdges : Int) * (G.numEdges : Int)) ≤
      (n : Int) * (n : Int) * ((n : Int) * (G.numEdges : Int)) := by omega
  cases hE : G.numEdges with
  | zero => exact Nat.zero_le _
  | succ k =>
    cases hn : n with
    | zero =>
      subst hn
      have : G.numEdges = 0 := by
        unfold SimpleGraph.numEdges; rfl
      omega
    | succ m =>
      have hpos : (0 : Int) < ((m + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) := by
        have h1 : (0 : Int) < ((m + 1 : Nat) : Int) := by omega
        have h2 : (0 : Int) < ((k + 1 : Nat) : Int) := by omega
        exact Int.mul_pos h1 h2
      rw [hE, hn] at hmain
      have hcancel : ∀ (N E : Int), 0 < N * E →
          4 * N * (E * E) ≤ N * N * (N * E) → 4 * E ≤ N * N := by
        intro N E hp hle
        have hL : 4 * N * (E * E) = (4 * E) * (N * E) := by
          rw [Int.mul_assoc 4 N, Int.mul_left_comm N E E, ← Int.mul_assoc 4 E (N * E)]
        rw [hL] at hle
        exact Int.le_of_mul_le_mul_right hle hp
      have h4le := hcancel ((m + 1 : Nat) : Int) ((k + 1 : Nat) : Int) hpos hmain
      have hnat : ((4 * (k + 1) : Nat) : Int) ≤ (((m + 1) * (m + 1) : Nat) : Int) := by
        simpa [Int.natCast_mul] using h4le
      exact Int.ofNat_le.mp hnat

/-! ### 6. Flag-Algebra Certificate 4: Direct Instantiation of `razborov_unlabeled_averaging_upper_soundness` on `N = 3` -/

/-- Local 3-vertex Flag-Algebra SOS block: `∑_{v : Fin 3} (deg_H(v) - 1)^2` via `Q_Goodman`. -/
def localN3Block (H : SimpleGraph 3) : FlagSOSBlock 3 where
  Theta := Fin 3
  m := 2
  r := 1
  embeddings := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
  flags := fun i v => match i with
    | ⟨0, _⟩ => (H.deg v : Int)
    | ⟨1, _⟩ => 1
  Q := QGoodman
  cholesky := choleskyGoodman
  Q_eq := QGoodman_eq_cholesky

/-- Direct instantiation of `razborov_unlabeled_averaging_upper_soundness` on `N = 3`
    with a nontrivial PSD-certified `FlagSOSBlock 3`:
    on every triangle-free 3-vertex submodel `H`, `2 * |E(H)| + localN3Block(H).eval ≤ 5`
    (exact equality on `P_3`), yielding `2 * (n - 2) * |E(G)| ≤ 5 * C(n, 3)` for all `n ≥ 3`. -/
theorem flag_certificate_local_N3_averaging_soundness (n : Nat)
    (G : SimpleGraph n) (htf : G.TriangleFree) :
    2 * (((n - 2 : Nat) : Int) * (G.numEdges : Int)) ≤ (choose n 3 : Int) * 5 := by
  have h := razborov_unlabeled_averaging_upper_soundness
    (n := n) (N := 3) (kObj := 2) (kRef := 2)
    (by omega) (by omega)
    (fun H => H.TriangleFree)
    (fun G ι hG => G.cliqueFree_induced ι hG)
    obsK2 obsK2
    2 0 5
    (fun H => [localN3Block H])
    (by
      intro H hHtf
      rw [subCount_obsK2_eq_numEdges]
      simp only [Int.zero_mul, Int.add_zero, listSumZ, FlagSOSBlock.eval, localN3Block,
                 QGoodman, finSumZ_two]
      have hE3 := numEdges_three_eq H
      have hdeg0 : H.deg ⟨0, by omega⟩ =
          (if H.adj ⟨0, by omega⟩ ⟨1, by omega⟩ then 1 else 0) +
          (if H.adj ⟨0, by omega⟩ ⟨2, by omega⟩ then 1 else 0) := by
        unfold SimpleGraph.deg; rw [finSum_three, H.loopless]; simp
      have hdeg1 : H.deg ⟨1, by omega⟩ =
          (if H.adj ⟨0, by omega⟩ ⟨1, by omega⟩ then 1 else 0) +
          (if H.adj ⟨1, by omega⟩ ⟨2, by omega⟩ then 1 else 0) := by
        unfold SimpleGraph.deg
        rw [finSum_three, H.loopless, H.symm ⟨1, by omega⟩ ⟨0, by omega⟩]
        simp
      have hdeg2 : H.deg ⟨2, by omega⟩ =
          (if H.adj ⟨0, by omega⟩ ⟨2, by omega⟩ then 1 else 0) +
          (if H.adj ⟨1, by omega⟩ ⟨2, by omega⟩ then 1 else 0) := by
        unfold SimpleGraph.deg
        rw [finSum_three, H.loopless,
            H.symm ⟨2, by omega⟩ ⟨0, by omega⟩, H.symm ⟨2, by omega⟩ ⟨1, by omega⟩]
        simp
      have hno3 : ¬(H.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true ∧
                    H.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = true ∧
                    H.adj ⟨0, by omega⟩ ⟨2, by omega⟩ = true) := by
        intro ⟨h01, h12, h02⟩
        have hiff := (H.triangleFree_iff).mp hHtf ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ h01 h12
        rw [h02] at hiff; cases hiff
      rw [hE3, hdeg0, hdeg1, hdeg2]
      cases h01 : H.adj ⟨0, by omega⟩ ⟨1, by omega⟩ <;>
      cases h12 : H.adj ⟨1, by omega⟩ ⟨2, by omega⟩ <;>
      cases h02 : H.adj ⟨0, by omega⟩ ⟨2, by omega⟩
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact absurd ⟨h01, h12, h02⟩ hno3)
    G htf
  rw [subCount_obsK2_eq_numEdges] at h
  have hch1 : choose (n - 2) (3 - 2) = n - 2 := by
    have : 3 - 2 = 1 := rfl
    rw [this, choose_one]
  rw [hch1] at h
  simp only [Int.zero_mul, Int.add_zero] at h
  exact h

end TuranFlag
