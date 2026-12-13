/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
Released under Apache-2.0 license as described in the file LICENSE.
Authors: David Vostřák
-/
import RamseyBarrierBreak

/-!
# Complete Axiom Audit (`#print axioms` for all 149 public theorems)

Verifies that EVERY public theorem in `RamseyBarrierBreak` is strictly choice-free
(ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`).
-/

-- 1. RamseyBarrierBreak.ExactRat (15 public theorems)
#print axioms RamseyBarrierBreak.Q.den_int_pos
#print axioms RamseyBarrierBreak.Q.eqv_refl
#print axioms RamseyBarrierBreak.Q.eqv_symm
#print axioms RamseyBarrierBreak.Q.eqv_trans
#print axioms RamseyBarrierBreak.Q.le_refl
#print axioms RamseyBarrierBreak.Q.le_of_eqv
#print axioms RamseyBarrierBreak.Q.le_of_lt
#print axioms RamseyBarrierBreak.Q.le_trans
#print axioms RamseyBarrierBreak.Q.lt_of_lt_of_le
#print axioms RamseyBarrierBreak.Q.lt_of_le_of_lt
#print axioms RamseyBarrierBreak.Q.add_num_pos_of_pos
#print axioms RamseyBarrierBreak.Q.minimax_transfer_le
#print axioms RamseyBarrierBreak.Q.minimax_branch1_eq_at_alphaStar
#print axioms RamseyBarrierBreak.Q.minimax_branch2_eq_at_alphaStar
#print axioms RamseyBarrierBreak.Q.dual_slack_barrier_lift

-- 2. RamseyBarrierBreak.Prop31PairBarrier (10 public theorems)
#print axioms RamseyBarrierBreak.decodeRule_eval_eq
#print axioms RamseyBarrierBreak.checkPow2_sound
#print axioms RamseyBarrierBreak.prop31_all_256_rules_ge_8
#print axioms RamseyBarrierBreak.prop31_exact_6_affine_attainers
#print axioms RamseyBarrierBreak.prop31_attainer_count_eq_6
#print axioms RamseyBarrierBreak.prop31_affine_formulas
#print axioms RamseyBarrierBreak.prop31_pure_coboundary_mask
#print axioms RamseyBarrierBreak.prop31_pure_coboundary_is_16
#print axioms RamseyBarrierBreak.coboundary4_always_even
#print axioms RamseyBarrierBreak.thm32_coboundary_reduction_on_4set

-- 3. RamseyBarrierBreak.Even4Classification (45 public theorems)
#print axioms RamseyBarrierBreak.sumFinAux_congr
#print axioms RamseyBarrierBreak.sumFin_congr
#print axioms RamseyBarrierBreak.sumFinAux_add
#print axioms RamseyBarrierBreak.sumFin_add
#print axioms RamseyBarrierBreak.sumFinAux_const
#print axioms RamseyBarrierBreak.sumFin_const
#print axioms RamseyBarrierBreak.sumFinAux_mul_left
#print axioms RamseyBarrierBreak.sumFin_mul_left
#print axioms RamseyBarrierBreak.sumFinAux_le
#print axioms RamseyBarrierBreak.sumFin_le
#print axioms RamseyBarrierBreak.sumFinAux_comm
#print axioms RamseyBarrierBreak.sumFin_comm
#print axioms RamseyBarrierBreak.sumFinAux_single
#print axioms RamseyBarrierBreak.sumFin_single
#print axioms RamseyBarrierBreak.sumFin_indicator_le_one
#print axioms RamseyBarrierBreak.findFinAux_some
#print axioms RamseyBarrierBreak.findFinAux_none
#print axioms RamseyBarrierBreak.findFin_some
#print axioms RamseyBarrierBreak.findFin_none
#print axioms RamseyBarrierBreak.anyFin_eq_true
#print axioms RamseyBarrierBreak.allFin_eq_true
#print axioms RamseyBarrierBreak.cardSub_le_n
#print axioms RamseyBarrierBreak.cardSub_insert_of_false
#print axioms RamseyBarrierBreak.distinct3B_eq_true
#print axioms RamseyBarrierBreak.distinct4B_eq_true
#print axioms RamseyBarrierBreak.distinct5B_eq_true
#print axioms RamseyBarrierBreak.Uniform4Graph.symm02
#print axioms RamseyBarrierBreak.Uniform4Graph.symm03
#print axioms RamseyBarrierBreak.Uniform4Graph.symm13
#print axioms RamseyBarrierBreak.even4Graph_count5_odd
#print axioms RamseyBarrierBreak.n6_fano_primal_weight_identity
#print axioms RamseyBarrierBreak.overlap3_closure
#print axioms RamseyBarrierBreak.k5_free_one_five_even_le_eight
#print axioms RamseyBarrierBreak.canExtend_iff
#print axioms RamseyBarrierBreak.isClique_insert
#print axioms RamseyBarrierBreak.growClique_spec
#print axioms RamseyBarrierBreak.maximal_clique_no_3_neighbor
#print axioms RamseyBarrierBreak.five_vertex_link_no_exact_one_edge
#print axioms RamseyBarrierBreak.classify_one_five_even
#print axioms RamseyBarrierBreak.binom_9_4_eq_126
#print axioms RamseyBarrierBreak.binom_8_4_avoiding_v
#print axioms RamseyBarrierBreak.binom_9_6_eq_84
#print axioms RamseyBarrierBreak.four_compl3_avoiding_5
#print axioms RamseyBarrierBreak.n9_caseA_even4_ge_70
#print axioms RamseyBarrierBreak.n9_caseB_nonF0_ge_4

-- 4. RamseyBarrierBreak.TwoGraphGoodman (30 public theorems)
#print axioms RamseyBarrierBreak.skipFin_val
#print axioms RamseyBarrierBreak.skipFin_ne
#print axioms RamseyBarrierBreak.skipFin_lt_iff
#print axioms RamseyBarrierBreak.skipFin_inj
#print axioms RamseyBarrierBreak.sumFin_skip
#print axioms RamseyBarrierBreak.deg7_le_6
#print axioms RamseyBarrierBreak.binom_7_3_eq_35
#print axioms RamseyBarrierBreak.mono_plus_nonMono_7
#print axioms RamseyBarrierBreak.bichrom_wedges_at_u
#print axioms RamseyBarrierBreak.goodman_identity_7
#print axioms RamseyBarrierBreak.handshaking_even_7
#print axioms RamseyBarrierBreak.goodman_lower_bound_7
#print axioms RamseyBarrierBreak.goodman_eq_four_deg_seq
#print axioms RamseyBarrierBreak.twograph8_link_mono_iff
#print axioms RamseyBarrierBreak.four_mul_monoK4_8_eq_sum_links
#print axioms RamseyBarrierBreak.twograph8_goodman_ge_8
#print axioms RamseyBarrierBreak.monoK4OfG7_congr
#print axioms RamseyBarrierBreak.twograph8_mono_eq_monoK4OfG7
#print axioms RamseyBarrierBreak.monoK4OfG7_compl
#print axioms RamseyBarrierBreak.sumFin7_perm
#print axioms RamseyBarrierBreak.monoTri7_relabel
#print axioms RamseyBarrierBreak.monoK4OfG7_relabel
#print axioms RamseyBarrierBreak.fastMonoK4Canonical_eq
#print axioms RamseyBarrierBreak.check64_sound
#print axioms RamseyBarrierBreak.all_deg223333_canonical_ge_11
#print axioms RamseyBarrierBreak.monoK4OfG7_ge_11_of_goodman_eq_4
#print axioms RamseyBarrierBreak.twograph8_exact_min_ge_10
#print axioms RamseyBarrierBreak.twograph8_witness_attains_10
#print axioms RamseyBarrierBreak.monoK4Count8_sub8_le_monoK4Count9
#print axioms RamseyBarrierBreak.n9_caseA_complete_bounds

-- 5. RamseyBarrierBreak.BarrierBreakTransfer (49 public theorems)
#print axioms RamseyBarrierBreak.even4_delta_exact
#print axioms RamseyBarrierBreak.k4_delta_exact
#print axioms RamseyBarrierBreak.even4_cA_eq_70_126
#print axioms RamseyBarrierBreak.k4_cA_goodman_eq_8_126
#print axioms RamseyBarrierBreak.k4_cA_exact10_eq_10_126
#print axioms RamseyBarrierBreak.even4_cA_pos
#print axioms RamseyBarrierBreak.even4_delta_pos
#print axioms RamseyBarrierBreak.even4_d21_pos
#print axioms RamseyBarrierBreak.k4_cA_goodman_pos
#print axioms RamseyBarrierBreak.k4_cA_exact10_pos
#print axioms RamseyBarrierBreak.k4_delta_pos
#print axioms RamseyBarrierBreak.k4_d21_pos
#print axioms RamseyBarrierBreak.thm34_even4_minimax_eq
#print axioms RamseyBarrierBreak.thm34_even4_breaks_quarter
#print axioms RamseyBarrierBreak.thm34_even4_gt_02503
#print axioms RamseyBarrierBreak.thm34_k4_goodman_minimax_eq
#print axioms RamseyBarrierBreak.thm34_k4_goodman_breaks_sixteenth
#print axioms RamseyBarrierBreak.thm34_k4_exact10_minimax_eq
#print axioms RamseyBarrierBreak.thm34_k4_exact10_breaks_sixteenth
#print axioms RamseyBarrierBreak.thm34_k4_exact10_gt_goodman
#print axioms RamseyBarrierBreak.thm34_transfer_even4
#print axioms RamseyBarrierBreak.thm34_transfer_k4_goodman
#print axioms RamseyBarrierBreak.thm34_transfer_k4_exact10
#print axioms RamseyBarrierBreak.isCaseABool_eq_true_iff
#print axioms RamseyBarrierBreak.caseACount_le_length
#print axioms RamseyBarrierBreak.list_averaging_counts
#print axioms RamseyBarrierBreak.list_averaging_caseA_even4
#print axioms RamseyBarrierBreak.list_averaging_caseA_k4_goodman
#print axioms RamseyBarrierBreak.list_averaging_caseA_k4_exact10
#print axioms RamseyBarrierBreak.list_averaging_caseB_qOut
#print axioms RamseyBarrierBreak.finite_family_even4_barrier_break
#print axioms RamseyBarrierBreak.finite_family_k4_goodman_barrier_break
#print axioms RamseyBarrierBreak.finite_family_k4_exact10_barrier_break
#print axioms RamseyBarrierBreak.paley17_irrefl
#print axioms RamseyBarrierBreak.paley17_symm
#print axioms RamseyBarrierBreak.paley17_regular_8
#print axioms RamseyBarrierBreak.paley17_edges_eq_68
#print axioms RamseyBarrierBreak.paley17_triangles_eq_68
#print axioms RamseyBarrierBreak.paley17_k4_free
#print axioms RamseyBarrierBreak.paley17_compl_k4_free
#print axioms RamseyBarrierBreak.surj5_counts_exact
#print axioms RamseyBarrierBreak.paley17_blue_k5_hom_count_eq
#print axioms RamseyBarrierBreak.paley17_hom_density_eq_721_83521
#print axioms RamseyBarrierBreak.paley17_breaks_one_hundredth
#print axioms RamseyBarrierBreak.paley17_beats_009793
#print axioms RamseyBarrierBreak.paley17_bracket_with_n7_sdp
#print axioms RamseyBarrierBreak.blowup13_exact_recursion
#print axioms RamseyBarrierBreak.blowup13_brackets
#print axioms RamseyBarrierBreak.paper39_master_barrier_breaks
