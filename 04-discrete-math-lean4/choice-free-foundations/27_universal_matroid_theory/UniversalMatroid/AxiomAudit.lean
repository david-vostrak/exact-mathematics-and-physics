/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
SPDX-License-Identifier: Apache-2.0
-/

import UniversalMatroid

/-!
# Kernel Axiom Audit for Universal Matroid Theory

Verifies that every headline theorem across all five pillars depends exclusively on
the constructive Lean 4 kernel axioms (`propext`, `Quot.sound` at most) with zero
choice axioms, zero unproved obligations, and zero trusted compiler reductions.
-/

-- Pillar 1: Cryptomorphism (Core)
#print axioms UniversalMatroid.basis_equicardinal
#print axioms UniversalMatroid.matroid_basis_exchange
#print axioms UniversalMatroid.matroid_strong_basis_exchange
#print axioms UniversalMatroid.rk_empty
#print axioms UniversalMatroid.rk_le_card
#print axioms UniversalMatroid.rk_eq_card_iff_indep
#print axioms UniversalMatroid.rk_mono
#print axioms UniversalMatroid.rk_insert_le
#print axioms UniversalMatroid.matroid_rank_submodular
#print axioms UniversalMatroid.rk_matroidOfRank
#print axioms UniversalMatroid.isBasis_matroidOfBases_iff
#print axioms UniversalMatroid.subset_cl
#print axioms UniversalMatroid.cl_mono
#print axioms UniversalMatroid.rk_cl
#print axioms UniversalMatroid.cl_idem
#print axioms UniversalMatroid.mac_lane_steinitz_exchange
#print axioms UniversalMatroid.rk_circuit
#print axioms UniversalMatroid.unique_fundamental_circuit
#print axioms UniversalMatroid.circuit_elimination

-- Pillar 2: Rado-Edmonds Greedy Characterization
#print axioms UniversalMatroid.greedyBasis_isBasis
#print axioms UniversalMatroid.greedy_optimal_of_matroid
#print axioms UniversalMatroid.greedy_nonneg_optimal_of_matroid
#print axioms UniversalMatroid.greedy_pos_optimal_of_matroid
#print axioms UniversalMatroid.exists_023_counterexample_of_not_augment
#print axioms UniversalMatroid.matroid_of_greedy_optimal
#print axioms UniversalMatroid.rado_edmonds_greedy_iff_matroid
#print axioms UniversalMatroid.rado_edmonds_greedy_indep_iff_matroid

-- Pillar 3: Matroid Duality
#print axioms UniversalMatroid.dual_matroid_valid
#print axioms UniversalMatroid.dual_rank_formula
#print axioms UniversalMatroid.dual_rk_univ
#print axioms UniversalMatroid.dual_basis_iff
#print axioms UniversalMatroid.dual_dual_eq
#print axioms UniversalMatroid.circuit_cocircuit_not_card_one

-- Pillar 4: Graphic Matroids and Kruskal MST Optimality
#print axioms UniversalMatroid.graphicRank_submodular
#print axioms UniversalMatroid.graphicRank_eq_card_iff_isForest
#print axioms UniversalMatroid.graphic_matroid_valid
#print axioms UniversalMatroid.graphic_matroid_rank
#print axioms UniversalMatroid.isSpanningForest_iff
#print axioms UniversalMatroid.kruskalMax_isSpanningForest
#print axioms UniversalMatroid.kruskalMin_isSpanningForest
#print axioms UniversalMatroid.kruskal_max_mst_optimal
#print axioms UniversalMatroid.kruskal_min_mst_optimal

-- Pillar 5: Linear Matroids, Uniform Matroids, and Fano F_7
#print axioms UniversalMatroid.gaussKernel_some
#print axioms UniversalMatroid.gaussKernel_none
#print axioms UniversalMatroid.gaussKernel_isSome_of_lt
#print axioms UniversalMatroid.linear_matroid_valid
#print axioms UniversalMatroid.linearMatroid_rk_le_rows
#print axioms UniversalMatroid.uniform_matroid_rank
#print axioms UniversalMatroid.dual_uniform_matroid
#print axioms UniversalMatroid.fano_rank_eq_three
#print axioms UniversalMatroid.fano_dual_rank_eq_four
#print axioms UniversalMatroid.fano_num_bases
#print axioms UniversalMatroid.fano_seven_lines
