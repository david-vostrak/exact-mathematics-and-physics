-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  TuranFlag/FlagAlgebra.lean
  Pillar 4: Universal Choice-Free Razborov Flag-Algebra Cauchy-Schwarz Positivity
  Soundness Kernel (exact integer LDL^T Cholesky Gram form), Multi-Type SOS Soundness,
  Exact Discrete C(n, N) Induced-Submodel Averaging Chain Rule, and Unlabeled
  Flag-Algebra Soundness Corollary.
-/
import TuranFlag.Basic

namespace TuranFlag

/-! ### 1. Exact Integer LDL^T Cholesky Positive-Semidefinite Gram Matrix -/

/-- Exact integer `LDL^T` Cholesky decomposition of an `m × m` PSD Gram matrix of rank `≤ r`:
    `Q_{i, j} = ∑_{k : Fin r} w_k * v_{k, i} * v_{k, j}` with `w_k ≥ 0`. -/
structure PSDCholesky (m r : Nat) where
  weights : Fin r → Int
  weights_nonneg : ∀ k : Fin r, 0 ≤ weights k
  factors : Fin r → Fin m → Int

/-- Matrix entry `Q_{i, j}` reconstructed from its exact integer `LDL^T` certificate. -/
def PSDCholesky.entry {m r : Nat} (C : PSDCholesky m r) (i j : Fin m) : Int :=
  finSumZ (fun k : Fin r => C.weights k * C.factors k i * C.factors k j)

theorem PSDCholesky.entry_symm {m r : Nat} (C : PSDCholesky m r) (i j : Fin m) :
    C.entry i j = C.entry j i := by
  unfold PSDCholesky.entry
  apply finSumZ_congr; intro k
  rw [Int.mul_assoc, Int.mul_comm (C.factors k i) (C.factors k j), ← Int.mul_assoc]

/-- Exact quadratic-form factorization identity:
    `∑_{i, j} Q_{i, j} x_i x_j = ∑_k w_k (∑_i v_{k, i} x_i)^2`. -/
theorem quadratic_form_eq_sos {m r : Nat} (C : PSDCholesky m r)
    (Q : Fin m → Fin m → Int) (hQ : ∀ i j, Q i j = C.entry i j) (x : Fin m → Int) :
    finSumZ (fun i => finSumZ (fun j => Q i j * x i * x j)) =
      finSumZ (fun k : Fin r =>
        C.weights k *
        (finSumZ (fun i => C.factors k i * x i) * finSumZ (fun i => C.factors k i * x i))) := by
  have h1 :
      finSumZ (fun i => finSumZ (fun j => Q i j * x i * x j)) =
      finSumZ (fun i => finSumZ (fun j => finSumZ (fun k : Fin r =>
        C.weights k * (C.factors k i * x i) * (C.factors k j * x j)))) := by
    apply finSumZ_congr; intro i
    apply finSumZ_congr; intro j
    rw [hQ i j]
    unfold PSDCholesky.entry
    rw [← finSumZ_mul_right, ← finSumZ_mul_right]
    apply finSumZ_congr; intro k
    have halg :
        C.weights k * C.factors k i * C.factors k j * x i * x j =
        C.weights k * (C.factors k i * x i) * (C.factors k j * x j) := by
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm (C.factors k j) (x i) (x j)]
    exact halg
  rw [h1]
  have hswap1 :
      finSumZ (fun i => finSumZ (fun j => finSumZ (fun k : Fin r =>
        C.weights k * (C.factors k i * x i) * (C.factors k j * x j)))) =
      finSumZ (fun i => finSumZ (fun k : Fin r => finSumZ (fun j =>
        C.weights k * (C.factors k i * x i) * (C.factors k j * x j)))) := by
    apply finSumZ_congr; intro i
    exact finSumZ_comm _
  rw [hswap1, finSumZ_comm]
  apply finSumZ_congr; intro k
  have hinner : ∀ i : Fin m,
      finSumZ (fun j => C.weights k * (C.factors k i * x i) * (C.factors k j * x j)) =
      C.weights k * (C.factors k i * x i) * finSumZ (fun j => C.factors k j * x j) := by
    intro i
    exact finSumZ_mul_left _ _
  rw [finSumZ_congr hinner, finSumZ_mul_right, finSumZ_mul_left, Int.mul_assoc]

/-- Pointwise nonnegativity of any integer `LDL^T`-certified quadratic form. -/
theorem quadratic_form_nonneg {m r : Nat} (C : PSDCholesky m r)
    (Q : Fin m → Fin m → Int) (hQ : ∀ i j, Q i j = C.entry i j) (x : Fin m → Int) :
    0 ≤ finSumZ (fun i => finSumZ (fun j => Q i j * x i * x j)) := by
  rw [quadratic_form_eq_sos C Q hQ x]
  apply finSumZ_nonneg; intro k
  exact Int.mul_nonneg (C.weights_nonneg k) (int_sq_nonneg _)

/-! ### 2. Theorem 4A: Universal Razborov Flag-Algebra Cauchy-Schwarz Positivity Soundness Kernel -/

/--
  THEOREM 4 (Universal Choice-Free Razborov Flag-Algebra Cauchy-Schwarz Positivity Soundness Kernel):
  For ANY finite simple host graph `G` on `Fin n`, ANY finite type-embedding space `embeddings : List Theta`,
  ANY finite family of integer-valued typed flag evaluations `f : Fin m → Theta → Int`, and ANY
  integer symmetric PSD Gram matrix `Q` certified by an `LDL^T` decomposition `C : PSDCholesky m r`:
    `0 ≤ ∑_{θ ∈ embeddings} ∑_{i, j : Fin m} Q_{i, j} * f_i(θ) * f_j(θ)`.
-/
theorem razborov_flag_cauchy_schwarz_soundness
    {n m r : Nat} {Theta : Type} (_G : SimpleGraph n)
    (embeddings : List Theta)
    (f : Fin m → Theta → Int)
    (Q : Fin m → Fin m → Int)
    (C : PSDCholesky m r)
    (hQ : ∀ i j, Q i j = C.entry i j) :
    0 ≤ listSumZ embeddings (fun θ =>
          finSumZ (fun i => finSumZ (fun j => Q i j * f i θ * f j θ))) := by
  apply listSumZ_nonneg
  intro θ _
  exact quadratic_form_nonneg C Q hQ (fun i => f i θ)

/-- `Fin T`-indexed specialization of the Razborov Cauchy-Schwarz Positivity Soundness Kernel. -/
theorem razborov_flag_cauchy_schwarz_soundness_fin
    {n T m r : Nat} (_G : SimpleGraph n)
    (f : Fin m → Fin T → Int)
    (Q : Fin m → Fin m → Int)
    (C : PSDCholesky m r)
    (hQ : ∀ i j, Q i j = C.entry i j) :
    0 ≤ finSumZ (fun θ : Fin T =>
          finSumZ (fun i => finSumZ (fun j => Q i j * f i θ * f j θ))) := by
  apply finSumZ_nonneg; intro θ
  exact quadratic_form_nonneg C Q hQ (fun i => f i θ)

/-- A bundled single-type Razborov Cauchy-Schwarz SOS block on a host graph `G`. -/
structure FlagSOSBlock (n : Nat) where
  Theta : Type
  m : Nat
  r : Nat
  embeddings : List Theta
  flags : Fin m → Theta → Int
  Q : Fin m → Fin m → Int
  cholesky : PSDCholesky m r
  Q_eq : ∀ i j, Q i j = cholesky.entry i j

/-- Exact integer evaluation of a single-type Razborov SOS block. -/
def FlagSOSBlock.eval {n : Nat} (B : FlagSOSBlock n) : Int :=
  listSumZ B.embeddings (fun θ =>
    finSumZ (fun i => finSumZ (fun j => B.Q i j * B.flags i θ * B.flags j θ)))

theorem FlagSOSBlock.eval_nonneg {n : Nat} (G : SimpleGraph n) (B : FlagSOSBlock n) :
    0 ≤ B.eval :=
  razborov_flag_cauchy_schwarz_soundness G B.embeddings B.flags B.Q B.cholesky B.Q_eq

/-- Multi-type Razborov Flag-Algebra SOS Soundness:
    any finite sum of PSD-certified flag-type blocks `∑_σ ⟨Q_σ, F_σ F_σ^T⟩` is nonnegative. -/
theorem razborov_multi_type_sos_soundness {n : Nat} (G : SimpleGraph n)
    (blocks : List (FlagSOSBlock n)) :
    0 ≤ listSumZ blocks (fun B => B.eval) := by
  apply listSumZ_nonneg
  intro B _
  exact B.eval_nonneg G

/-! ### 3. Exact `k`-Subsets of `Fin n` and the Discrete Razborov Averaging Chain Rule -/

/-- Append `Fin.last n` to an embedding `ι : Fin k → Fin n`. -/
def appendLast {n k : Nat} (ι : Fin k → Fin n) : Fin (k + 1) → Fin (n + 1) :=
  fun i => if h : i.val < k then (ι ⟨i.val, h⟩).castSucc else Fin.last n

/-- Canonical enumeration of all `C(n, k)` strictly increasing `k`-subsets of `Fin n`. -/
def kSubsets : (n k : Nat) → List (Fin k → Fin n)
  | _, 0 => [Fin.elim0]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
    (kSubsets n (k + 1)).map (fun ι i => (ι i).castSucc) ++
    (kSubsets n k).map appendLast

theorem kSubsets_length (n k : Nat) : (kSubsets n k).length = choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [kSubsets, List.length_append, List.length_map, choose]
      rw [ih (k' + 1), ih k']

theorem kSubsets_eq_nil_of_lt {n k : Nat} (h : n < k) : kSubsets n k = [] := by
  have hlen : (kSubsets n k).length = 0 := by
    rw [kSubsets_length, choose_eq_zero_of_lt h]
  exact List.eq_nil_of_length_eq_zero hlen

/-- Every embedding in `kSubsets n k` is strictly monotone (hence injective). -/
theorem kSubsets_strictMono :
    ∀ (n k : Nat) (σ : Fin k → Fin n), σ ∈ kSubsets n k →
      ∀ i j : Fin k, i.val < j.val → (σ i).val < (σ j).val := by
  intro n
  induction n with
  | zero =>
    intro k σ hmem i j hij
    cases k with
    | zero => exact Fin.elim0 i
    | succ k' => simp [kSubsets] at hmem
  | succ n ih =>
    intro k σ hmem i j hij
    cases k with
    | zero => exact Fin.elim0 i
    | succ k' =>
      simp only [kSubsets, List.mem_append, List.mem_map] at hmem
      rcases hmem with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
      · exact ih (k' + 1) τ hτ i j hij
      · unfold appendLast
        have hjlt := j.isLt
        by_cases hj : j.val < k'
        · have hi : i.val < k' := by omega
          simp only [hi, hj, ↓reduceDIte, Fin.val_castSucc]
          exact ih k' τ hτ ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
        · have hi : i.val < k' := by omega
          simp only [hi, hj, ↓reduceDIte, Fin.val_castSucc, Fin.val_last]
          exact (τ ⟨i.val, hi⟩).isLt

theorem kSubsets_injective {n k : Nat} {σ : Fin k → Fin n} (hmem : σ ∈ kSubsets n k)
    {i j : Fin k} (hne : i ≠ j) : σ i ≠ σ j := by
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval with h | h
  · have hlt := kSubsets_strictMono n k σ hmem i j h
    intro heq; have := congrArg Fin.val heq; omega
  · have hlt := kSubsets_strictMono n k σ hmem j i h
    intro heq; have := congrArg Fin.val heq; omega

theorem appendLast_castSucc {n N k : Nat} (ι : Fin N → Fin n) (τ : Fin k → Fin N) :
    (fun j : Fin k => appendLast ι (τ j).castSucc) = (fun j : Fin k => (ι (τ j)).castSucc) := by
  funext j
  unfold appendLast
  have hlt : ((τ j).castSucc).val < N := (τ j).isLt
  simp only [hlt, ↓reduceDIte]
  rfl

theorem appendLast_comp_appendLast {n N k : Nat} (ι : Fin N → Fin n) (τ : Fin k → Fin N) :
    (fun j : Fin (k + 1) => appendLast ι (appendLast τ j)) =
    appendLast (fun j : Fin k => ι (τ j)) := by
  funext j
  unfold appendLast
  by_cases hj : j.val < k
  · simp only [hj, ↓reduceDIte]
    have hlt : ((τ ⟨j.val, hj⟩).castSucc).val < N := (τ ⟨j.val, hj⟩).isLt
    simp only [hlt, ↓reduceDIte]
    rfl
  · simp only [hj, ↓reduceDIte]
    have hnot : ¬((Fin.last N).val < N) := by simp [Fin.last]
    simp only [hnot, ↓reduceDIte]

/--
  EXACT DISCRETE AVERAGING CHAIN RULE OVER ALL `C(n, N)` `N`-SUBSETS:
  For EVERY `n N k : Nat` with `k ≤ N` and EVERY function `F : (Fin k → Fin n) → Int`:
    `∑_{ι ∈ kSubsets n N} ∑_{τ ∈ kSubsets N k} F (ι ∘ τ) = C(n - k, N - k) * ∑_{σ ∈ kSubsets n k} F σ`.
-/
theorem kSubsets_chain_rule :
    ∀ (n N k : Nat), k ≤ N → ∀ (F : (Fin k → Fin n) → Int),
      listSumZ (kSubsets n N) (fun ι =>
        listSumZ (kSubsets N k) (fun τ => F (fun j => ι (τ j)))) =
      (choose (n - k) (N - k) : Int) * listSumZ (kSubsets n k) F := by
  intro n
  induction n with
  | zero =>
    intro N k hkN F
    cases N with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [kSubsets, listSumZ, Int.add_zero, Nat.sub_zero, choose_zero]
      change F (fun j => Fin.elim0 (Fin.elim0 j)) = 1 * F Fin.elim0
      rw [Int.one_mul]
      congr 1
    | succ N' =>
      simp only [kSubsets, listSumZ]
      cases k with
      | zero =>
        simp [choose]
      | succ k' =>
        simp [kSubsets, listSumZ]
  | succ n ih =>
    intro N k hkN F
    cases N with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [kSubsets, listSumZ, Int.add_zero, Nat.sub_zero, choose_zero]
      change F (fun j => Fin.elim0 (Fin.elim0 j)) = 1 * F Fin.elim0
      rw [Int.one_mul]
      congr 1
    | succ N' =>
      cases k with
      | zero =>
        have hinner : ∀ ι : Fin (N' + 1) → Fin (n + 1),
            listSumZ (kSubsets (N' + 1) 0) (fun τ => F (fun j => ι (τ j))) = F Fin.elim0 := by
          intro ι
          simp only [kSubsets, listSumZ, Int.add_zero]
          congr 1; funext j; exact Fin.elim0 j
        rw [listSumZ_congr (fun ι _ => hinner ι), listSumZ_const, kSubsets_length]
        simp [kSubsets, listSumZ]
      | succ k' =>
        let F1 : (Fin (k' + 1) → Fin n) → Int := fun σ => F (fun j => (σ j).castSucc)
        let F2 : (Fin k' → Fin n) → Int := fun σ => F (appendLast σ)
        -- Expand outer kSubsets (n + 1) (N' + 1)
        simp only [kSubsets, listSumZ_append, listSumZ_map]
        -- First outer branch: N'+1 subsets of Fin n
        have hS1 :
            listSumZ (kSubsets n (N' + 1)) (fun ι =>
              listSumZ (kSubsets (N' + 1) (k' + 1)) (fun τ =>
                F (fun j => (ι (τ j)).castSucc))) =
            (choose (n - (k' + 1)) (N' + 1 - (k' + 1)) : Int) *
              listSumZ (kSubsets n (k' + 1)) F1 :=
          ih (N' + 1) (k' + 1) hkN F1
        -- Expand inner kSubsets (N' + 1) (k' + 1) on the second outer branch
        have hS2_split :
            listSumZ (kSubsets n N') (fun ι =>
              listSumZ (kSubsets (N' + 1) (k' + 1)) (fun τ =>
                F (fun j => appendLast ι (τ j)))) =
            listSumZ (kSubsets n N') (fun ι =>
              listSumZ (kSubsets N' (k' + 1)) (fun τ => F1 (fun j => ι (τ j)))) +
            listSumZ (kSubsets n N') (fun ι =>
              listSumZ (kSubsets N' k') (fun τ => F2 (fun j => ι (τ j)))) := by
          rw [← listSumZ_add]
          apply listSumZ_congr; intro ι _
          simp only [kSubsets, listSumZ_append, listSumZ_map]
          congr 1
          · apply listSumZ_congr; intro τ _
            dsimp only [F1]
            exact congrArg F (appendLast_castSucc ι τ)
          · apply listSumZ_congr; intro τ _
            dsimp only [F2]
            exact congrArg F (appendLast_comp_appendLast ι τ)
        have hS2_B :
            listSumZ (kSubsets n N') (fun ι =>
              listSumZ (kSubsets N' k') (fun τ => F2 (fun j => ι (τ j)))) =
            (choose (n - k') (N' - k') : Int) * listSumZ (kSubsets n k') F2 :=
          ih N' k' (by omega) F2
        -- Combine depending on whether k' = N' or k' < N'
        have hrhs_sub : n + 1 - (k' + 1) = n - k' := by omega
        have hrhs_sub2 : N' + 1 - (k' + 1) = N' - k' := by omega
        rw [hrhs_sub, hrhs_sub2, Int.mul_add]
        -- Goal LHS is S1 + S2; substitute hS1, hS2_split, hS2_B
        have hgoal_S1_eq :
            listSumZ (kSubsets n (N' + 1)) (fun ι =>
              listSumZ (kSubsets N' (k' + 1)) (fun τ => F (fun j => (ι (τ j).castSucc).castSucc)) +
              listSumZ (kSubsets N' k') (fun τ => F (fun j => (ι (appendLast τ j)).castSucc))) =
            (choose (n - (k' + 1)) (N' + 1 - (k' + 1)) : Int) *
              listSumZ (kSubsets n (k' + 1)) F1 := by
          rw [← hS1]
          apply listSumZ_congr; intro ι _
          simp only [kSubsets, listSumZ_append, listSumZ_map]
        have hgoal_S2_eq :
            listSumZ (kSubsets n N') (fun ι =>
              listSumZ (kSubsets N' (k' + 1)) (fun τ => F (fun j => appendLast ι (τ j).castSucc)) +
              listSumZ (kSubsets N' k') (fun τ => F (fun j => appendLast ι (appendLast τ j)))) =
            listSumZ (kSubsets n N') (fun ι =>
              listSumZ (kSubsets N' (k' + 1)) (fun τ => F1 (fun j => ι (τ j)))) +
            (choose (n - k') (N' - k') : Int) * listSumZ (kSubsets n k') F2 := by
          rw [← hS2_B, ← hS2_split]
          apply listSumZ_congr; intro ι _
          simp only [kSubsets, listSumZ_append, listSumZ_map]
        rw [hgoal_S1_eq, hgoal_S2_eq]
        by_cases heq : k' = N'
        · subst heq
          have hnil : kSubsets k' (k' + 1) = [] := kSubsets_eq_nil_of_lt (by omega)
          have hzero : listSumZ (kSubsets n k') (fun ι =>
              listSumZ (kSubsets k' (k' + 1)) (fun τ => F1 (fun j => ι (τ j)))) = 0 := by
            rw [hnil]; exact listSumZ_zero _
          have hsub0 : k' + 1 - (k' + 1) = 0 := by omega
          have hsub0' : k' - k' = 0 := by omega
          rw [hzero, hsub0, hsub0', choose_zero, choose_zero]
          dsimp only [F1, F2]
          omega
        · have hlt : k' + 1 ≤ N' := by omega
          have hS2_A :
              listSumZ (kSubsets n N') (fun ι =>
                listSumZ (kSubsets N' (k' + 1)) (fun τ => F1 (fun j => ι (τ j)))) =
              (choose (n - (k' + 1)) (N' - (k' + 1)) : Int) *
                listSumZ (kSubsets n (k' + 1)) F1 :=
            ih N' (k' + 1) hlt F1
          rw [hS2_A]
          by_cases hnk : n < k' + 1
          · have hnil : kSubsets n (k' + 1) = [] := kSubsets_eq_nil_of_lt hnk
            rw [hnil]
            dsimp only [F1, F2]
            simp [listSumZ]
          · have hpascal :
                choose (n - (k' + 1)) (N' + 1 - (k' + 1)) + choose (n - (k' + 1)) (N' - (k' + 1)) =
                choose (n - k') (N' - k') := by
              have ha : n - k' = (n - (k' + 1)) + 1 := by omega
              have hb : N' - k' = (N' - (k' + 1)) + 1 := by omega
              have hc : N' + 1 - (k' + 1) = (N' - (k' + 1)) + 1 := by omega
              rw [ha, hb, hc]
              rfl
            have hcomb :
                (choose (n - (k' + 1)) (N' + 1 - (k' + 1)) : Int) *
                  listSumZ (kSubsets n (k' + 1)) F1 +
                (choose (n - (k' + 1)) (N' - (k' + 1)) : Int) *
                  listSumZ (kSubsets n (k' + 1)) F1 =
                (choose (n - k') (N' - k') : Int) * listSumZ (kSubsets n (k' + 1)) F1 := by
              rw [← Int.add_mul, ← Int.natCast_add, hpascal]
            dsimp only [F1, F2] at hcomb ⊢
            omega

/-- Induced `k`-subgraph functional count `subCount P G = ∑_{σ ∈ kSubsets n k} P (G.induced σ)`. -/
def subCount {n k : Nat} (P : SimpleGraph k → Int) (G : SimpleGraph n) : Int :=
  listSumZ (kSubsets n k) (fun σ => P (G.induced σ))

/--
  EXACT DISCRETE SUBGRAPH AVERAGING IDENTITY:
  For EVERY `k ≤ N`, EVERY `k`-graph functional `P : SimpleGraph k → Int`, and EVERY `G : SimpleGraph n`:
    `∑_{ι ∈ kSubsets n N} subCount P (G.induced ι) = C(n - k, N - k) * subCount P G`.
-/
theorem induced_subgraph_count_averaging {n N k : Nat} (hkN : k ≤ N)
    (P : SimpleGraph k → Int) (G : SimpleGraph n) :
    listSumZ (kSubsets n N) (fun ι => subCount P (G.induced ι)) =
      (choose (n - k) (N - k) : Int) * subCount P G := by
  exact kSubsets_chain_rule n N k hkN (fun σ => P (G.induced σ))

/-! ### 4. Theorem 4B: Unlabeled Average / Flag-Product Soundness Corollary -/

/--
  THEOREM 4B (Universal Unlabeled Flag-Algebra Averaging Soundness Corollary):
  Suppose on every `N`-vertex induced submodel `H : SimpleGraph N` satisfying a hereditary
  constraint `Hereditary`, a linear combination of an objective observable `Obj` (of order `kObj ≤ N`)
  and a reference observable `Ref` (of order `kRef ≤ N`) plus a multi-type PSD Flag-Algebra SOS
  certificate `sosBlocks H` satisfies the local inequality:
    `a * subCount Obj H + c * subCount Ref H + ∑_{B ∈ sosBlocks H} B.eval ≤ b`
  (or the reverse lower-bound inequality).
  Then for EVERY finite graph `G : SimpleGraph n` satisfying `Hereditary`:
    `a * C(n - kObj, N - kObj) * subCount Obj G + c * C(n - kRef, N - kRef) * subCount Ref G
      ≤ b * C(n, N)`.
-/
theorem razborov_unlabeled_averaging_upper_soundness
    {n N kObj kRef : Nat}
    (hkObj : kObj ≤ N) (hkRef : kRef ≤ N)
    (Hereditary : ∀ {m : Nat}, SimpleGraph m → Prop)
    (hHer : ∀ {m1 m2 : Nat} (G : SimpleGraph m1) (ι : Fin m2 → Fin m1),
      Hereditary G → Hereditary (G.induced ι))
    (Obj : SimpleGraph kObj → Int) (Ref : SimpleGraph kRef → Int)
    (a c b : Int)
    (sosBlocks : SimpleGraph N → List (FlagSOSBlock N))
    (hLocal : ∀ H : SimpleGraph N, Hereditary H →
      a * subCount Obj H + c * subCount Ref H + listSumZ (sosBlocks H) (fun B => B.eval) ≤ b)
    (G : SimpleGraph n) (hG : Hereditary G) :
    a * ((choose (n - kObj) (N - kObj) : Int) * subCount Obj G) +
    c * ((choose (n - kRef) (N - kRef) : Int) * subCount Ref G) ≤
      (choose n N : Int) * b := by
  have hpt : ∀ ι ∈ kSubsets n N,
      a * subCount Obj (G.induced ι) + c * subCount Ref (G.induced ι) ≤ b := by
    intro ι _
    have hH := hHer G ι hG
    have hloc := hLocal (G.induced ι) hH
    have hsos : 0 ≤ listSumZ (sosBlocks (G.induced ι)) (fun B => B.eval) :=
      razborov_multi_type_sos_soundness (G.induced ι) (sosBlocks (G.induced ι))
    omega
  have hsum := listSumZ_le_listSumZ hpt
  rw [listSumZ_add, listSumZ_mul_left, listSumZ_mul_left, listSumZ_const, kSubsets_length] at hsum
  rw [induced_subgraph_count_averaging hkObj Obj G,
      induced_subgraph_count_averaging hkRef Ref G] at hsum
  exact hsum

/-- Lower-bound dual of the Unlabeled Flag-Algebra Averaging Soundness Corollary. -/
theorem razborov_unlabeled_averaging_lower_soundness
    {n N kObj kRef : Nat}
    (hkObj : kObj ≤ N) (hkRef : kRef ≤ N)
    (Hereditary : ∀ {m : Nat}, SimpleGraph m → Prop)
    (hHer : ∀ {m1 m2 : Nat} (G : SimpleGraph m1) (ι : Fin m2 → Fin m1),
      Hereditary G → Hereditary (G.induced ι))
    (Obj : SimpleGraph kObj → Int) (Ref : SimpleGraph kRef → Int)
    (a c b : Int)
    (sosBlocks : SimpleGraph N → List (FlagSOSBlock N))
    (hLocal : ∀ H : SimpleGraph N, Hereditary H →
      b + listSumZ (sosBlocks H) (fun B => B.eval) ≤
        a * subCount Obj H + c * subCount Ref H)
    (G : SimpleGraph n) (hG : Hereditary G) :
    (choose n N : Int) * b ≤
      a * ((choose (n - kObj) (N - kObj) : Int) * subCount Obj G) +
      c * ((choose (n - kRef) (N - kRef) : Int) * subCount Ref G) := by
  have hpt : ∀ ι ∈ kSubsets n N,
      b ≤ a * subCount Obj (G.induced ι) + c * subCount Ref (G.induced ι) := by
    intro ι _
    have hH := hHer G ι hG
    have hloc := hLocal (G.induced ι) hH
    have hsos : 0 ≤ listSumZ (sosBlocks (G.induced ι)) (fun B => B.eval) :=
      razborov_multi_type_sos_soundness (G.induced ι) (sosBlocks (G.induced ι))
    omega
  have hsum := listSumZ_le_listSumZ hpt
  rw [listSumZ_add, listSumZ_mul_left, listSumZ_mul_left, listSumZ_const, kSubsets_length] at hsum
  rw [induced_subgraph_count_averaging hkObj Obj G,
      induced_subgraph_count_averaging hkRef Ref G] at hsum
  exact hsum

end TuranFlag
