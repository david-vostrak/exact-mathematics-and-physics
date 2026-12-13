-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AxiomAuditP47.lean

  Exhaustive kernel axiom audit for the standalone Paper 47 Lean 4.34.1 extension
  (`GeneralTsallis2.lean`). Verifies zero `Classical.choice`, zero `sorryAx`,
  and zero `Lean.ofReduceBool`/`Lean.trustCompiler` (`native_decide`).
-/
import GeneralTsallis2

#print axioms Paper47.collI_diffConv_eq_addConv
#print axioms Paper47.collI_triple_diffConv_eq_autocorr
#print axioms Paper47.dirichlet1D_eq_gap
#print axioms Paper47.dirichlet2D_eq_gap
#print axioms Paper47.tsallis2_ruzsa_triangle_strengthened_general
#print axioms Paper47.collN_triple_le_pair
#print axioms Paper47.tsallis2_ruzsa_triangle_general
#print axioms Paper47.tsallis2_full_dirichlet_decomposition
#print axioms Paper47.sharp_ceiling_algebra
#print axioms Paper47.renyi2_quasi_triangle_general
#print axioms Paper47.renyi2_sharp_universal_ceiling_general
#print axioms Paper47.matrix_tsallis2_submodularity_exact
#print axioms Paper47.tsallis2_submodularity_general
#print axioms Paper47.z4_spectral_box_ineq
#print axioms Paper47.renyi2_triangle_z4_direct
