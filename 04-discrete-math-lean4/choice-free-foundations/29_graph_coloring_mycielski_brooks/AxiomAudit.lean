-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-
  Kernel axiom audit across all six constructive graph-coloring pillars.
  Verifies that every headline theorem and constructive witness relies solely
  on standard constructive Lean 4 Init axioms (`propext`, `Quot.sound` at most)
  with zero non-constructive choice, zero unproved placeholders, and zero native evaluation.
-/
import GraphColoring

-- Core foundations (Graph & Reachability)
#print axioms GraphColoring.properColoring_of_relabel
#print axioms GraphColoring.reach_iff_walk
#print axioms GraphColoring.bfsDist_some_of_reach
#print axioms GraphColoring.bfsDistNat_lt_of_reach_ne

-- Pillar 1: Greedy & Degeneracy Coloring
#print axioms GraphColoring.sequentialGreedyColor
#print axioms GraphColoring.degeneracyColoring
#print axioms GraphColoring.degeneracy_coloring_le_d_plus_one
#print axioms GraphColoring.greedyColoring
#print axioms GraphColoring.greedy_coloring_le_delta_plus_one
#print axioms GraphColoring.sequentialGreedyWithCherry

-- Pillar 2: Gallai-Roy-Hasse-Vitaver Theorem (acyclic & arbitrary orientations)
#print axioms GraphColoring.gallai_roy_acyclic_all_graphs
#print axioms GraphColoring.maximalAcyclicSub_acyclic
#print axioms GraphColoring.maximalAcyclicSub_maximal
#print axioms GraphColoring.gallai_roy_theorem_all_graphs
#print axioms GraphColoring.gallai_roy_not_avoid_long_path
#print axioms GraphColoring.gallai_roy_long_path_all_orientations

-- Pillar 3: Universal Mycielski Theorem (all k >= 2)
#print axioms GraphColoring.mycielski_triangle_free
#print axioms GraphColoring.mycielski_coloring_step
#print axioms GraphColoring.mycielski_no_k_coloring
#print axioms GraphColoring.mycielski_vertex_count_all_m
#print axioms GraphColoring.mycielski_triangle_free_all_k
#print axioms GraphColoring.mycielski_chromatic_lower_bound_all_k
#print axioms GraphColoring.mycielski_chromatic_upper_bound_all_k
#print axioms GraphColoring.mycielski_exact_chromatic_all_k

-- Pillar 4: Kempe-Chain Swap & Inductive 5-Coloring
#print axioms GraphColoring.kempe_swap_proper
#print axioms GraphColoring.extendColorAtVertex_proper
#print axioms GraphColoring.extend_five_coloring_kempe
#print axioms GraphColoring.five_color_of_planar_euler_property

-- Pillar 5: Constructive Bipartite / Odd-Cycle Dichotomy
#print axioms GraphColoring.odd_cycle_of_odd_closed_walk
#print axioms GraphColoring.bipartite_or_odd_cycle_constructive
#print axioms GraphColoring.two_coloring_walk_parity
#print axioms GraphColoring.bipartite_iff_no_odd_cycle_all_graphs

-- Pillar 6: Universal Constructive Brooks's Theorem
#print axioms GraphColoring.brooks_nonregular_connected
#print axioms GraphColoring.brooks_cherry_coloring
#print axioms GraphColoring.color_induced_with_missing_neighbor
#print axioms GraphColoring.brooks_cut_vertex_reduction
#print axioms GraphColoring.brooks_two_connected_has_cherry
#print axioms GraphColoring.brooks_theorem_all_graphs
