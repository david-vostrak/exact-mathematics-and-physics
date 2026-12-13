-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import UniversalExpander

/-!
# Choice-Free Axiom Audit for `UniversalExpander` (Universal Expander Theory)

Prints the exact kernel axioms depended on by all 17 headline universal theorems
across Theorems 1–5. Every theorem MUST depend ONLY on `[propext, Quot.sound]`
(ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`).
-/

-- Theorem 1: Sharpened Alon–Chung Expander Mixing Lemma + Hoffman–Alon Independent Set
#print axioms UniversalExpander.RegGraph.expander_mixing_lemma_sharp
#print axioms UniversalExpander.RegGraph.expander_mixing_lemma_opnorm
#print axioms UniversalExpander.RegGraph.expander_mixing_upper_same
#print axioms UniversalExpander.RegGraph.hoffman_alon_independent_set

-- Theorem 2: Both-Sided Discrete Cheeger Inequality (Alon–Milman / Dodziuk)
#print axioms UniversalExpander.RegGraph.cheeger_lower_bound_sharp
#print axioms UniversalExpander.RegGraph.cheeger_lower_bound
#print axioms UniversalExpander.RegGraph.cheeger_sweep_nonneg_half
#print axioms UniversalExpander.RegGraph.cheeger_sweep_upper_bound

-- Theorem 3: Nilli's Alon–Boppana Spectral Barrier Theorem (1991)
#print axioms UniversalExpander.RegGraph.nilli_alon_boppana_edge_barrier
#print axioms UniversalExpander.RegGraph.nilli_alon_boppana_diameter_barrier
#print axioms UniversalExpander.RegGraph.nilli_alon_boppana_vertex_barrier
#print axioms UniversalExpander.RegGraph.quadExt_upper_spectral_transfer
#print axioms UniversalExpander.RegGraph.nilli_alon_boppana_rational_barrier

-- Theorem 4: Tanner / Sipser–Spielman Expander Code Minimum-Distance Theorem
#print axioms UniversalExpander.RegGraph.sipser_spielman_distance_bound
#print axioms UniversalExpander.RegGraph.sipser_spielman_distance_bound_undirected
#print axioms UniversalExpander.RegGraph.sipser_spielman_repetition_tight

-- Theorem 5: Nonlinear CAT(0) Cheeger–Poincaré Bound & Strict Reverse Separation
#print axioms UniversalExpander.RegGraph.cat0_poincare_cheeger_sharp
#print axioms UniversalExpander.RegGraph.cat0_poincare_cheeger_bound
#print axioms UniversalExpander.RegGraph.spectral_gap_implies_linear_poincare
#print axioms UniversalExpander.RegGraph.cheeger_implies_linear_poincare
#print axioms UniversalExpander.RegGraph.gromov_flag_cone_lower_bound
#print axioms UniversalExpander.RegGraph.girth6_cone_cat0_lower_bound
#print axioms UniversalExpander.RegGraph.cat0_ramanujan_strict_separation
#print axioms UniversalExpander.RegGraph.cat0_ball_exclusion_lower_bound
