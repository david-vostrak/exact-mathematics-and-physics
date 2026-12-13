-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import DiscreteMath

-- Axiom footprint audit for ALL headline theorems in the Bonus #6 Lean 4 companion bundle.
-- Strict requirement: choice-free and constructive — ONLY {propext, Quot.sound} (zero axiom of choice, zero unproven gaps, zero native_decide / Lean.ofReduceBool)!

#print axioms DiscreteMath.RatCat0Core.ratLine_nondegenerate
#print axioms DiscreteMath.RatCat0Core.ratCat0_reshetnyak_weighted
#print axioms DiscreteMath.RatCat0Core.ratCat0_girth5_moore_exact_quadratic
#print axioms DiscreteMath.RatCat0Core.ratCat0_triangle_free_srg_exact_poincare

#print axioms DiscreteMath.MooreAndSrgCert.hs50_is_srg_50_7_0_1
#print axioms DiscreteMath.MooreAndSrgCert.ratCat0_hoffman_singleton_HS50_exact_poincare
#print axioms DiscreteMath.MooreAndSrgCert.hs50_exact_spectral_gap_5
#print axioms DiscreteMath.MooreAndSrgCert.hs50_cone_exact_algebraic_match
#print axioms DiscreteMath.MooreAndSrgCert.his100_is_srg_100_22_0_6
#print axioms DiscreteMath.MooreAndSrgCert.ratCat0_higman_sims_HiS100_exact_44_over_25
#print axioms DiscreteMath.MooreAndSrgCert.his100_exact_spectral_gap_20
#print axioms DiscreteMath.MooreAndSrgCert.his100_cone_exact_44_over_25_match

#print axioms DiscreteMath.TutteCagesCert.tc30_dist_profile
#print axioms DiscreteMath.TutteCagesCert.ratCat0_tutte_coxeter_TC30_poincare_upper
#print axioms DiscreteMath.TutteCagesCert.tc30_cone_exact_algebraic_match
#print axioms DiscreteMath.TutteCagesCert.t126_three_regular
#print axioms DiscreteMath.TutteCagesCert.ratCat0_tutte_12cage_T126_poincare_upper
#print axioms DiscreteMath.TutteCagesCert.t126_bose_mesner_sos_all_entries
#print axioms DiscreteMath.TutteCagesCert.t126_spectral_M_psd
#print axioms DiscreteMath.TutteCagesCert.tutte_12cage_cat0_strictly_beats_tree_constant_2
