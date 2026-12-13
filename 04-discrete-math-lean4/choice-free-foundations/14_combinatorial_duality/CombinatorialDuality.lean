-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  CombinatorialDuality
  Root module uniting the Five Crown Jewels of Combinatorial Min-Max Duality
  in choice-free, `Init`-only Lean 4.34.1:
    1. Konig-Egervary Min-Max Theorem (all finite bipartite graphs)
    2. Hall's Marriage Theorem (sufficiency & necessity, all n, m)
    3. Mirsky's Theorem & Dilworth's Theorem (all finite posets)
    4. Exact Integer & Rational Birkhoff-von Neumann Theorem (all n >= 1)
    5. Exact Integer Ford-Fulkerson Max-Flow Min-Cut Theorem (all finite networks)
-/

import CombinatorialDuality.FinSet
import CombinatorialDuality.KonigEgervary
import CombinatorialDuality.HallMarriage
import CombinatorialDuality.MirskyDilworth
import CombinatorialDuality.BirkhoffVonNeumann
import CombinatorialDuality.MaxFlowMinCut

namespace CombinatorialDuality

/-- Unified Five Crown Jewels Min-Max Duality Theorem:
    All five classical min-max duality theorems hold simultaneously in universal,
    choice-free, `Init`-only Lean 4. -/
theorem five_crown_jewels_combinatorial_duality :
    (∀ (n m : Nat) (adj : Fin n → Fin m → Bool),
      ∃ (M : Matching n m adj) (C : VertexCover n m adj),
        M.size = C.size ∧
        (∀ M' : Matching n m adj, M'.size ≤ M.size) ∧
        (∀ C' : VertexCover n m adj, C.size ≤ C'.size)) ∧
    (∀ (n m : Nat) (adj : Fin n → Fin m → Bool),
      HallCondition n m adj ↔
        ∃ f : Fin n → Fin m,
          (∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) ∧ (∀ i, adj i (f i) = true)) ∧
    (∀ (n : Nat) (P : FinPoset n),
      (∃ (k : Nat) (C : Fin n → Bool) (col : Fin n → Nat),
        IsChain P C ∧ card C = k ∧ IsAntichainPartition P (fun _ => true) k col ∧
        (∀ C', IsChain P C' → card C' ≤ k) ∧
        (∀ k' col', IsAntichainPartition P (fun _ => true) k' col' → k ≤ k')) ∧
      (∃ (k : Nat) (A : Fin n → Bool) (col : Fin n → Nat),
        IsAntichain P A ∧ card A = k ∧ IsChainPartition P (fun _ => true) k col ∧
        (∀ A', IsAntichain P A' → card A' ≤ k) ∧
        (∀ k' col', IsChainPartition P (fun _ => true) k' col' → k ≤ k'))) ∧
    (∀ (n : Nat), 0 < n → ∀ (M : Fin n → Fin n → QNN),
      (∀ i, QNN.eqv (qFinSum n (fun j => M i j)) QNN.one) →
      (∀ j, QNN.eqv (qFinSum n (fun i => M i j)) QNN.one) →
      ∃ decomp : List (QNN × Perm n),
        (∀ p ∈ decomp, QNN.pos p.1) ∧
        QNN.eqv (qListSum (decomp.map Prod.fst)) QNN.one ∧
        decomp.length ≤ n * n ∧
        (∀ i j, QNN.eqv (M i j) (qPermMatrixSum decomp i j))) ∧
    (∀ (n : Nat) (s t : Fin n), s ≠ t → ∀ (cap : Fin n → Fin n → Nat),
      ∃ (F : Flow n s t cap) (K : STCut n s t),
        F.val = (K.cap cap : Int) ∧
        outFlow F.f s = K.cap cap ∧
        inFlow F.f s = 0 ∧
        (∀ F' : Flow n s t cap, F'.val ≤ F.val) ∧
        (∀ K' : STCut n s t, K.cap cap ≤ K'.cap cap)) :=
  ⟨konig_egervary_all_bipartite,
   hall_marriage_iff_all_n,
   fun n P => ⟨mirsky_theorem_all_posets n P, dilworth_theorem_all_posets n P⟩,
   birkhoff_von_neumann_exact_all_n,
   max_flow_min_cut_integer_all_networks⟩

end CombinatorialDuality
