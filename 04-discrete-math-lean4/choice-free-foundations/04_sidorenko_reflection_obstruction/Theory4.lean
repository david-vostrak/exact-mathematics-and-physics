-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Theory4.lean
  Root library for the Universal Structural & Barrier Theory of
  Cauchy-Schwarz Reflection Cuts and Sidorenko Obstructions in Bipartite Graphs.
  100% Choice-Free Lean 4.34.1 (zero Mathlib, zero Classical.choice, zero sorry).
-/
import Theory4.Basic
import Theory4.CauchySchwarz
import Theory4.MobiusComplement
import Theory4.IncidenceGeometry

-- Axiom audit of all universal theorems:
#print axioms Theory4.no_reflection_cut_of_walk_to_image
#print axioms Theory4.no_reflection_cut_of_conn_off_fix
#print axioms Theory4.bipartite_no_part_swap_reflection_cut
#print axioms Theory4.odd_degree_no_indep_reflection_cut
#print axioms Theory4.int_cauchy_schwarz
#print axioms Theory4.reflection_cut_hom_cauchy_schwarz
#print axioms Theory4.Mm_aut_fix_subset_antipodal
#print axioms Theory4.mobius_complement_no_reflection_cut_all_m
#print axioms Theory4.linear_space_no_reflection_cut
#print axioms Theory4.gq_no_reflection_cut
