-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import ThetaC10

/-!
# Choice-Free Exhaustive Axiom Audit (`VerifyAll.lean`)
Audits all 61 public theorems in `ThetaC10.Theta3Exact` and `ThetaC10.FiniteNTransfer`.
-/

#print axioms ThetaC10.VecBool.get_flip_same
#print axioms ThetaC10.VecBool.get_flip_ne
#print axioms ThetaC10.VecBool.flip_flip
#print axioms ThetaC10.VecBool.flip_comm
#print axioms ThetaC10.VecBool.flip_ne_self
#print axioms ThetaC10.VecBool.flip_inj_axis
#print axioms ThetaC10.VecBool.popcount_flip_false
#print axioms ThetaC10.VecBool.popcount_flip_true
#print axioms ThetaC10.VecBool.popcount_flip_mod2
#print axioms ThetaC10.VecBool.sumV_const
#print axioms ThetaC10.VecBool.sumV_add
#print axioms ThetaC10.VecBool.sumV_le
#print axioms ThetaC10.VecBool.sumV_congr
#print axioms ThetaC10.VecBool.sumV_mul_left
#print axioms ThetaC10.VecBool.sumV_flip
#print axioms ThetaC10.sumFin_const
#print axioms ThetaC10.sumFin_add
#print axioms ThetaC10.sumFin_le
#print axioms ThetaC10.sumFin_congr
#print axioms ThetaC10.sumFin_mul_left
#print axioms ThetaC10.sumFin_sumV_comm
#print axioms ThetaC10.sumFin_comm
#print axioms ThetaC10.sumFin_ne_const
#print axioms ThetaC10.filterFin_length
#print axioms ThetaC10.filterFin_mem_true
#print axioms ThetaC10.filterFin_nodup
#print axioms ThetaC10.nodup_getElem_ne
#print axioms ThetaC10.sumFin_le_pred_of_no_k
#print axioms ThetaC10.altLayer_edgeCountDir
#print axioms ThetaC10.P3.rev_disjoint
#print axioms ThetaC10.altLayer_theta3Free
#print axioms ThetaC10.c4Minus_count_le
#print axioms ThetaC10.theta3Free_edgeCountDir_upper
#print axioms ThetaC10.theta3_exact_limit
#print axioms ThetaC10.QNat.le_refl
#print axioms ThetaC10.QNat.le_trans
#print axioms ThetaC10.QNat.lt_of_le_of_lt
#print axioms ThetaC10.QNat.add_le_add
#print axioms ThetaC10.QNat.divNat_antitone
#print axioms ThetaC10.transfer_arith_flag_averaging
#print axioms ThetaC10.explicitThreshold_gt
#print axioms ThetaC10.sub_pos_of_threshold
#print axioms ThetaC10.transfer_arith_threshold_strict_lt
#print axioms ThetaC10.transfer_arith_all_n_strict_lt
#print axioms ThetaC10.transfer_arith_quad_all_n
#print axioms ThetaC10.transfer_arith_flag_averaging_quad
#print axioms ThetaC10.const_cmp_theta5_lt_one_third
#print axioms ThetaC10.const_cmp_theta5_gt_one_eighth
#print axioms ThetaC10.transfer_arith_theta5_below_one_third
#print axioms ThetaC10.c10Q4Threshold_eq
#print axioms ThetaC10.theta5Threshold_k2_eq
#print axioms ThetaC10.const_cmp_c10_q4_lt_one_third
#print axioms ThetaC10.const_cmp_c10_umbrella_lt_27_hundredths
#print axioms ThetaC10.const_cmp_c10_umbrella_lt_q4_bound
#print axioms ThetaC10.const_cmp_c10_umbrella_lt_one_third
#print axioms ThetaC10.transfer_arith_c10_below_one_third
#print axioms ThetaC10.transfer_arith_c10_quad_below_one_third
#print axioms ThetaC10.transfer_arith_theta5_k2_quad_below_one_third
#print axioms ThetaC10.transfer_arith_c10_quad_transfer
#print axioms ThetaC10.transfer_arith_theta5_k2_quad_transfer
#print axioms ThetaC10.const_cmp_stated_hierarchy
