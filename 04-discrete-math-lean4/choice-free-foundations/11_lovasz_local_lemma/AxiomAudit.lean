-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import LovaszLocalLemma

/-!
# Axiom Audit for Choice-Free `Init`-Only Lovász Local Lemma Formalization

Prints the exact axiom footprint of every major theorem and constructive witness extractor
across all five pillars. Verified target: ZERO `Classical.choice`, ZERO `sorryAx`,
ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO Mathlib.
-/

open LovaszLocalLemma

#print axioms Q.one_add_inv_pow_lt_eHi
#print axioms Q.nat_lll_e_bound
#print axioms Q.nat_lll_quarter_bound
#print axioms Q.qsum_find_pos
#print axioms Q.qprod_subset_ge
#print axioms ProbSpace.findWitness
#print axioms bitCube_indep_of_disjoint
#print axioms bitCube_mutuallyIndep
#print axioms bitCube_prob_agree
#print axioms lll_inductive_core
#print axioms lll_conditional_bound
#print axioms asymmetric_lovasz_local_lemma
#print axioms asymmetric_lll_witness
#print axioms symmetric_lll_exact
#print axioms symmetric_lll_exact_witness
#print axioms symmetric_lll_e_approx
#print axioms symmetric_lll_e_approx_witness
#print axioms symmetric_lll_quarter
#print axioms symmetric_lll_quarter_witness
#print axioms symmetric_lll_inv_nat_witness
#print axioms lll_ksat_satisfiable
#print axioms lll_ksat_satisfiable_witness
#print axioms lll_ksat_satisfiable_e
#print axioms lll_ksat_satisfiable_quarter
#print axioms lll_hypergraph_two_colorable
#print axioms lll_hypergraph_two_colorable_witness
#print axioms lll_hypergraph_two_colorable_e
#print axioms lll_hypergraph_two_colorable_quarter
#print axioms clique_hypergraph_degree_bound
#print axioms lll_diagonal_ramsey_lower_bound
#print axioms lll_diagonal_ramsey_witness
#print axioms lll_diagonal_ramsey_e_bound
