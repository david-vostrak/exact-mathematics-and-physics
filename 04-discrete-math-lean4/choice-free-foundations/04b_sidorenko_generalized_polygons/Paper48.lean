-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Paper48.lean
  Root library for the Choice-Free Lean 4 Extension of Paper 48:
  Universal Thick Generalized d-gon Reflection-Cut Obstruction Theorem.
  100% Choice-Free Lean 4.34.1 (zero Mathlib, zero Classical.choice, zero sorry).
-/
import Paper48.Basic
import Paper48.GeneralizedPolygon

#print axioms Paper48.no_reflection_cut_of_walk_to_image
#print axioms Paper48.bipartite_no_part_swap_reflection_cut
#print axioms Paper48.nbwalk_S_to_S_ge_d
#print axioms Paper48.gp_no_reflection_cut
#print axioms Paper48.projective_plane_gp_no_reflection_cut
#print axioms Paper48.gq_gp_no_reflection_cut
#print axioms Paper48.gh_no_reflection_cut
#print axioms Paper48.go_no_reflection_cut
