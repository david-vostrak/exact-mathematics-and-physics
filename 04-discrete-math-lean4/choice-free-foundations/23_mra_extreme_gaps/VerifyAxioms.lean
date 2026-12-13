-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import MraExtremeGaps

-- Axiom audit for all core theorems in MraExtremeGaps:
-- Expected: strictly within {propext, Quot.sound} (0 Classical.choice, 0 sorryAx, 0 native_decide).
#print axioms MraExtremeGaps.kn_primal_gram_psd
#print axioms MraExtremeGaps.kn_dual_J_psd
#print axioms MraExtremeGaps.kn_simplex_feasible
#print axioms MraExtremeGaps.kn_max_l_cut_exact_gap_identity
#print axioms MraExtremeGaps.kn_max_l_cut_strict_gap
#print axioms MraExtremeGaps.kn_adv_tight_dual_psd
#print axioms MraExtremeGaps.kn_adv_nontight_L2_primal_psd
#print axioms MraExtremeGaps.kn_adv_nontight_L2_dual_psd
#print axioms MraExtremeGaps.kn_adv_nontight_L2_exact_gap
#print axioms MraExtremeGaps.complex_hermitian_single_edge_breakdown
#print axioms MraExtremeGaps.johnson_even_n_exact_gap_identity
#print axioms MraExtremeGaps.johnson_odd_n_saturation_identity
#print axioms MraExtremeGaps.kneser_vector_chromatic_saturation
#print axioms MraExtremeGaps.sos4_c3_L3_two_square_closure
#print axioms MraExtremeGaps.sos4_y3_R4_psd
#print axioms MraExtremeGaps.sos4_y3_bandeira_closure
#print axioms MraExtremeGaps.sos4_c3_maxcut_closure
#print axioms MraExtremeGaps.sos4_c5_maxcut_closure
#print axioms MraExtremeGaps.sos4_kn_max2cut_failure_all_odd
