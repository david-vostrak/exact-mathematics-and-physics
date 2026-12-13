-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  SignedInterlacing.lean

  Root library module & complete `#print axioms` audit for the
  Unified Choice-Free `Init`-Only Lean 4.34.1 Theory of Signed Spectral Interlacing.
-/
import SignedInterlacing.OrdDom
import SignedInterlacing.LinearAlgebra
import SignedInterlacing.UniversalInterlacing
import SignedInterlacing.BipartiteClifford
import SignedInterlacing.HuangSensitivity
import SignedInterlacing.UniversalFamilies

-- Full kernel axiom audit for every main theorem (ZERO Classical.choice, ZERO sorryAx, ZERO native_decide):
#print axioms SignedInterlacing.with_ordDom_sqrt
#print axioms SignedInterlacing.exists_nonzero_ker_of_lt
#print axioms SignedInterlacing.universal_signed_interlacing
#print axioms SignedInterlacing.universal_rayleigh_interlacing
#print axioms SignedInterlacing.cvetkovic_inertia_bound
#print axioms SignedInterlacing.cvetkovic_rayleigh_inertia_bound
#print axioms SignedInterlacing.hoffman_delsarte_induced_degree
#print axioms SignedInterlacing.hoffman_delsarte_independence
#print axioms SignedInterlacing.srg_spectral_gap_cert
#print axioms SignedInterlacing.srg_positive_subspace_rayleigh
#print axioms SignedInterlacing.BipartiteSignedGraph.bipartite_rayleigh_interlacing
#print axioms SignedInterlacing.BipartiteSignedGraph.bipartite_clifford_power_interlacing
#print axioms SignedInterlacing.huang_matrix_sq
#print axioms SignedInterlacing.huang_hypercube_theorem_all_n
#print axioms SignedInterlacing.huang_sensitivity_full_degree
#print axioms SignedInterlacing.huang_sensitivity_conjecture_all_n
#print axioms SignedInterlacing.sylvester_bipartite_power_interlacing
#print axioms SignedInterlacing.symmetric_design_power_interlacing
#print axioms SignedInterlacing.C6_power_interlacing
#print axioms SignedInterlacing.fano_heawood_power_interlacing
#print axioms SignedInterlacing.conference_crown_power_interlacing
#print axioms SignedInterlacing.crown6_power_interlacing
#print axioms SignedInterlacing.crown8_power_interlacing
#print axioms SignedInterlacing.hamming_hoffman_delsarte_all_n_q
#print axioms SignedInterlacing.hamming_independence_all_n_q
#print axioms SignedInterlacing.hamming_bipartite_span_signed_interlacing
#print axioms SignedInterlacing.hamming_even_power_signed_interlacing
