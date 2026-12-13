-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AxiomAudit.lean
  Verifies that every theorem in CombinatorialDuality uses ZERO Mathlib,
  ZERO `Classical.choice`, ZERO `sorryAx`, and ZERO `Lean.ofReduceBool`/`native_decide`.
-/

import CombinatorialDuality

#print axioms CombinatorialDuality.konig_weak_duality
#print axioms CombinatorialDuality.konig_egervary_all_bipartite
#print axioms CombinatorialDuality.hall_marriage_theorem_all_n
#print axioms CombinatorialDuality.hall_marriage_iff_all_n
#print axioms CombinatorialDuality.doubly_stochastic_support_hall
#print axioms CombinatorialDuality.mirsky_weak_duality
#print axioms CombinatorialDuality.mirsky_theorem_all_posets
#print axioms CombinatorialDuality.dilworth_weak_duality
#print axioms CombinatorialDuality.dilworth_theorem_all_posets
#print axioms CombinatorialDuality.birkhoff_von_neumann_nat_all_n
#print axioms CombinatorialDuality.birkhoff_von_neumann_exact_all_n
#print axioms CombinatorialDuality.flow_cut_identity
#print axioms CombinatorialDuality.max_flow_min_cut_weak_duality
#print axioms CombinatorialDuality.max_flow_min_cut_integer_all_networks
#print axioms CombinatorialDuality.five_crown_jewels_combinatorial_duality
