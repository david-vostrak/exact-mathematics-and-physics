/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

  ExtremalQuasirandom/AxiomAudit.lean
  Kernel Axiom Audit across all headline theorems of ExtremalQuasirandom:
  verifies ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`.
-/

import ExtremalQuasirandom

-- Foundation (Basic)
#print axioms ExtremalQuasirandom.cauchy_schwarz_int
#print axioms ExtremalQuasirandom.cauchy_schwarz_nat
#print axioms ExtremalQuasirandom.chebyshev_nat
#print axioms ExtremalQuasirandom.power_mean_nat
#print axioms ExtremalQuasirandom.choose_mul_fact
#print axioms ExtremalQuasirandom.SymGraph.tracePow_even_eq_sum_sq
#print axioms ExtremalQuasirandom.SymGraph.tracePow_four_eq_sum_codeg_sq
#print axioms ExtremalQuasirandom.SymGraph.walkCount_add

-- Choice-Free Rationals & Pure-Nat AM-GM (RatQ)
#print axioms ExtremalQuasirandom.Q.am_gm_prod_one_Q
#print axioms ExtremalQuasirandom.Q.prod_self_pow_mul_len_pow_ge_sum_pow

-- Theorem 1: Universal Kővári–Sós–Turán & PG(2, p) Polarity Sharpness
#print axioms ExtremalQuasirandom.kovari_sos_turan_all_nst
#print axioms ExtremalQuasirandom.kst_general_edge_bound_nat
#print axioms ExtremalQuasirandom.kst_general_edge_bound_pow_nat
#print axioms ExtremalQuasirandom.kst_k2t_free_edge_bound
#print axioms ExtremalQuasirandom.kst_c4_free_edge_bound
#print axioms ExtremalQuasirandom.polarityGraph_k22_free_all_primes
#print axioms ExtremalQuasirandom.polarityGraph_sharpness_p2
#print axioms ExtremalQuasirandom.polarityGraph_sharpness_p3
#print axioms ExtremalQuasirandom.polarityGraph_sharpness_p5

-- Theorem 2: Universal Positive Sidorenko Theory (Stars, K_{s,t}, Even Cycles, All Trees, All Paths)
#print axioms ExtremalQuasirandom.sidorenko_star
#print axioms ExtremalQuasirandom.homKst_eq_hom_count
#print axioms ExtremalQuasirandom.sidorenko_Kst
#print axioms ExtremalQuasirandom.sidorenko_even_path
#print axioms ExtremalQuasirandom.sidorenko_even_cycle
#print axioms ExtremalQuasirandom.sidorenko_all_trees
#print axioms ExtremalQuasirandom.sidorenko_path_all_k
#print axioms ExtremalQuasirandom.sidorenko_path_P3

-- Theorem 3: Universal Exact-Rational Chung–Graham–Wilson (CGW) Quasirandomness Equivalence
#print axioms ExtremalQuasirandom.codegree_variance_exact
#print axioms ExtremalQuasirandom.cgw_c4_to_codegree
#print axioms ExtremalQuasirandom.cgw_c4_to_degree_variance
#print axioms ExtremalQuasirandom.cgw_trace_B4_exact
#print axioms ExtremalQuasirandom.traceB4_le_three_combined_variance
#print axioms ExtremalQuasirandom.cgw_trace_B4_to_discrepancy
#print axioms ExtremalQuasirandom.cgw_c4_to_bipartite_discrepancy
#print axioms ExtremalQuasirandom.cgw_c4_to_discrepancy
#print axioms ExtremalQuasirandom.disc_polarization_exact
#print axioms ExtremalQuasirandom.cgw_bipartite_discrepancy_to_c4
#print axioms ExtremalQuasirandom.cgw_discrepancy_to_c4
