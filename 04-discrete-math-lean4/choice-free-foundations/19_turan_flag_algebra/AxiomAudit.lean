-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AxiomAudit.lean
  Complete kernel axiom audit across all four pillars and concrete flag-algebra
  certificates. Every theorem below MUST depend ONLY on constructive Init axioms
  (at most `propext` and `Quot.sound` — ZERO `Classical.choice`, ZERO `sorryAx`,
  ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`).
-/
import TuranFlag

-- Pillar 0: Core Foundations
#print axioms TuranFlag.finSum_sq_le
#print axioms TuranFlag.SimpleGraph.two_mul_numEdges
#print axioms TuranFlag.SimpleGraph.six_mul_numTriangles
#print axioms TuranFlag.ordered_distinct_triples_count

-- Pillar 1: Universal Mantel's Theorem + Exact Sharpness + Moon-Moser Supersaturation
#print axioms TuranFlag.mantel_theorem_all_n
#print axioms TuranFlag.mantel_exact_floor_all_n
#print axioms TuranFlag.completeBalancedBipartite_triangleFree
#print axioms TuranFlag.completeBalancedBipartite_numEdges
#print axioms TuranFlag.completeBalancedBipartite_exact_sharpness
#print axioms TuranFlag.moon_moser_supersaturation_all_n

-- Pillar 2: Universal Full Turan's Theorem + Erdos (1970) Degree-Dominance + T(n, r) Sharpness
#print axioms TuranFlag.fin_pigeonhole
#print axioms TuranFlag.erdos_1970_degree_dominance
#print axioms TuranFlag.turan_exact_bound_all_n_r
#print axioms TuranFlag.turan_theorem_all_n_r
#print axioms TuranFlag.turanGraph_cliqueFree
#print axioms TuranFlag.turanGraph_sharp_when_dvd

-- Pillar 3: Universal Goodman's Theorem & Exact K_3 Ramsey Multiplicity + R(3, 3) = 6
#print axioms TuranFlag.goodman_exact_identity_nat
#print axioms TuranFlag.goodman_exact_choose3_identity
#print axioms TuranFlag.goodman_exact_div2_identity
#print axioms TuranFlag.goodman_exact_identity_int
#print axioms TuranFlag.goodman_ramsey_multiplicity_all_n
#print axioms TuranFlag.ramsey_3_3_at_least_two_triangles
#print axioms TuranFlag.c5_zero_mono_triangles

-- Pillar 4: Universal Razborov Flag-Algebra Cauchy-Schwarz Positivity & Averaging Soundness Kernel
#print axioms TuranFlag.PSDCholesky.entry_symm
#print axioms TuranFlag.quadratic_form_eq_sos
#print axioms TuranFlag.quadratic_form_nonneg
#print axioms TuranFlag.razborov_flag_cauchy_schwarz_soundness
#print axioms TuranFlag.razborov_flag_cauchy_schwarz_soundness_fin
#print axioms TuranFlag.razborov_multi_type_sos_soundness
#print axioms TuranFlag.kSubsets_length
#print axioms TuranFlag.kSubsets_strictMono
#print axioms TuranFlag.kSubsets_chain_rule
#print axioms TuranFlag.induced_subgraph_count_averaging
#print axioms TuranFlag.razborov_unlabeled_averaging_upper_soundness
#print axioms TuranFlag.razborov_unlabeled_averaging_lower_soundness

-- Pillar 4 Instantiations: Concrete Kernel-Verified Flag-Algebra Certificates
#print axioms TuranFlag.goodmanFlagSOS_nonneg
#print axioms TuranFlag.flag_certificate_goodman_identity
#print axioms TuranFlag.flag_certificate_goodman_ramsey_mult
#print axioms TuranFlag.flag_certificate_mantel_razborov_identity
#print axioms TuranFlag.flag_certificate_mantel_density_razborov
#print axioms TuranFlag.flag_certificate_triangle_supersaturation
#print axioms TuranFlag.flag_certificate_mantel_exact_sos
#print axioms TuranFlag.flag_certificate_local_N3_averaging_soundness
