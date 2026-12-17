-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import Top8Top9ColAW10
import TheoremDAccountingW10
import FlogW10
import AmGmW10
import GibbsW10
import EntropyW10
import FarkasTransferW10
import H21ConcreteW10

/-!
# Entropy Bridge (`W10`) — Exhaustive Kernel Axiom Audit Manifest
(All 177 public theorems across all 8 `Init`-only modules!)
-/

-- Module 1: Top8Top9ColAW10 (25 public theorems)
#print axioms Top8Top9ColAW10.sumRange_add
#print axioms Top8Top9ColAW10.sumRange_mul_left
#print axioms Top8Top9ColAW10.sumRange_const
#print axioms Top8Top9ColAW10.sumRange_le
#print axioms Top8Top9ColAW10.sumRange_congr
#print axioms Top8Top9ColAW10.sumRange_split
#print axioms Top8Top9ColAW10.sumRange_rev
#print axioms Top8Top9ColAW10.six_sum_sq_succ
#print axioms Top8Top9ColAW10.six_sum_sq
#print axioms Top8Top9ColAW10.nat_le_mul_div_add_pred
#print axioms Top8Top9ColAW10.nat_le_sub_add_right
#print axioms Top8Top9ColAW10.two_mul_half_sq_le
#print axioms Top8Top9ColAW10.lemma_F1_lower_term
#print axioms Top8Top9ColAW10.lemma_F1_lower
#print axioms Top8Top9ColAW10.upper_half_sq_diff
#print axioms Top8Top9ColAW10.lemma_F1_upper_term
#print axioms Top8Top9ColAW10.lemma_F1_full
#print axioms Top8Top9ColAW10.sumRat_den_pos
#print axioms Top8Top9ColAW10.bernoulli_prod_minus_ge
#print axioms Top8Top9ColAW10.prodPlus_mul_prodMinus_le
#print axioms Top8Top9ColAW10.bernoulli_rational_product_bound
#print axioms Top8Top9ColAW10.lemma_F2_top8_const30
#print axioms Top8Top9ColAW10.lemma_F3_top9_nat_exponent
#print axioms Top8Top9ColAW10.lemma_F3_top9_veronese_closure_witness
#print axioms Top8Top9ColAW10.lemma_F2_top8_k0_ge_6_witness

-- Module 2: TheoremDAccountingW10 (9 public theorems)
#print axioms TheoremDAccountingW10.kappa_log2_3_over_2_lower_cert
#print axioms TheoremDAccountingW10.kappa_log2_3_over_2_upper_cert
#print axioms TheoremDAccountingW10.theorem_D_monotone_in_kappa
#print axioms TheoremDAccountingW10.theorem_D_cstar_min_cert
#print axioms TheoremDAccountingW10.theorem_D_worked_exact_309_over_19
#print axioms TheoremDAccountingW10.theorem_D_worked_lt_1627_over_100
#print axioms TheoremDAccountingW10.theorem_D_complete_certified_bound
#print axioms TheoremDAccountingW10.theorem_D_descent_potential_budget
#print axioms TheoremDAccountingW10.theorem_D_descent_total_budget_le_phi0

-- Module 3: FlogW10 (27 public theorems)
#print axioms FlogW10.nat_lt_of_mul_lt_mul_left
#print axioms FlogW10.nat_lt_of_mul_lt_mul_right
#print axioms FlogW10.natLog2_spec
#print axioms FlogW10.pow2_pos
#print axioms FlogW10.not_pow2Le_and_pow2Gt
#print axioms FlogW10.negSucc_add_ofNat
#print axioms FlogW10.pow2Le_mono_j
#print axioms FlogW10.pow2_le_of_le_gt
#print axioms FlogW10.pow2Le_of_le_rhs
#print axioms FlogW10.pow2Le_of_ge_lhs
#print axioms FlogW10.int_ofNat_add_negSucc_ge
#print axioms FlogW10.int_eq_of_add_right
#print axioms FlogW10.int_ofNat_add_negSucc_lt
#print axioms FlogW10.int_negSucc_add_negSucc
#print axioms FlogW10.pow2Le_mul
#print axioms FlogW10.pow2Gt_mul
#print axioms FlogW10.flog_spec
#print axioms FlogW10.flog_unique
#print axioms FlogW10.flog_mono
#print axioms FlogW10.flog_self
#print axioms FlogW10.flog_nonneg
#print axioms FlogW10.flog_le_zero
#print axioms FlogW10.flog_scale_eq
#print axioms FlogW10.flog_mul_ge
#print axioms FlogW10.flog_mul_le
#print axioms FlogW10.flog_pow_ge
#print axioms FlogW10.flog_mul_M_band

-- Module 4: AmGmW10 (4 public theorems)
#print axioms AmGmW10.binomial_add_ge
#print axioms AmGmW10.bernoulli_sub_free
#print axioms AmGmW10.bernoulli_step
#print axioms AmGmW10.amgm_list

-- Module 5: GibbsW10 (33 public theorems)
#print axioms GibbsW10.sumInt_nil
#print axioms GibbsW10.sumInt_cons
#print axioms GibbsW10.sumInt_append
#print axioms GibbsW10.sumInt_map_add
#print axioms GibbsW10.sumInt_map_neg
#print axioms GibbsW10.sumInt_map_sub
#print axioms GibbsW10.sumInt_map_const
#print axioms GibbsW10.sumInt_map_mul_left
#print axioms GibbsW10.sumInt_map_congr
#print axioms GibbsW10.sumInt_map_le
#print axioms GibbsW10.sumInt_map_nonneg
#print axioms GibbsW10.sumNat_nil
#print axioms GibbsW10.sumNat_cons
#print axioms GibbsW10.sumNat_append
#print axioms GibbsW10.sumNat_map_add
#print axioms GibbsW10.sumNat_map_congr
#print axioms GibbsW10.sumNat_map_const
#print axioms GibbsW10.sumNat_map_mul_left
#print axioms GibbsW10.sumNat_map_le
#print axioms GibbsW10.commonDen_pos
#print axioms GibbsW10.dvd_commonDen_of_mem
#print axioms GibbsW10.numPowProd_pos
#print axioms GibbsW10.denPowProd_pos
#print axioms GibbsW10.expandedList_length
#print axioms GibbsW10.expandedList_sum
#print axioms GibbsW10.expandedList_prod_mul_den
#print axioms GibbsW10.sumFlog_le_flog_prod
#print axioms GibbsW10.gibbs_flog_div
#print axioms GibbsW10.gibbs_flog_commonDen
#print axioms GibbsW10.sumRatW_snd_eq_commonDen
#print axioms GibbsW10.sumRatW_fst_eq_weightedNumSum
#print axioms GibbsW10.gibbs_flog
#print axioms GibbsW10.gibbs_flog_unit

-- Module 6: EntropyW10 (41 public theorems)
#print axioms EntropyW10.countEq_nil
#print axioms EntropyW10.countEq_cons
#print axioms EntropyW10.countEq_pos_of_mem
#print axioms EntropyW10.countEq_le_length
#print axioms EntropyW10.countEq_le_of_imp
#print axioms EntropyW10.countEq_eq_of_iff
#print axioms EntropyW10.countEq_append
#print axioms EntropyW10.mem_dedup
#print axioms EntropyW10.distinct_dedup
#print axioms EntropyW10.dedup_pos_of_pos
#print axioms EntropyW10.sumNat_indicator_eq
#print axioms EntropyW10.sumNat_outcomes_eq_sum_classes
#print axioms EntropyW10.sumNat_countEq_eq_length
#print axioms EntropyW10.sumNat_countEq_pair_fst
#print axioms EntropyW10.sumNat_countEq_pair_snd
#print axioms EntropyW10.sumNat_distinct_subset_le
#print axioms EntropyW10.prodNat_pos
#print axioms EntropyW10.dvd_prodNat_of_mem
#print axioms EntropyW10.rangeCard_pos
#print axioms EntropyW10.S_nonneg
#print axioms EntropyW10.Scond_nonneg
#print axioms EntropyW10.SI_nonpos
#print axioms EntropyW10.chain_band
#print axioms EntropyW10.submod_band
#print axioms EntropyW10.S_mono_pair
#print axioms EntropyW10.S_le_log
#print axioms EntropyW10.cauchy_band
#print axioms EntropyW10.S_eq_of_iff
#print axioms EntropyW10.S_eq_of_inj
#print axioms EntropyW10.S_pair_comm
#print axioms EntropyW10.S_pair_assoc
#print axioms EntropyW10.S_det_add
#print axioms EntropyW10.S_const_eq_zero
#print axioms EntropyW10.S_subadd_band
#print axioms EntropyW10.Law.prod_length
#print axioms EntropyW10.countEq_prod_fst
#print axioms EntropyW10.countEq_prod_snd
#print axioms EntropyW10.countEq_prod_pair
#print axioms EntropyW10.S_prod_fst
#print axioms EntropyW10.S_prod_snd
#print axioms EntropyW10.S_prod_pair_band

-- Module 7: FarkasTransferW10 (19 public theorems)
#print axioms FarkasTransferW10.farkas_transfer_general
#print axioms FarkasTransferW10.farkas_transfer_concrete_entropy
#print axioms FarkasTransferW10.na_common_quotient
#print axioms FarkasTransferW10.na_inv_mul_cancel_left
#print axioms FarkasTransferW10.na_mul_inv_cancel_right
#print axioms FarkasTransferW10.ab_add_neg_cancel_left
#print axioms FarkasTransferW10.ab_add_neg_cancel_right
#print axioms FarkasTransferW10.h2Lemma_farkas_cert
#print axioms FarkasTransferW10.S_prod3_swap_u1_u2
#print axioms FarkasTransferW10.concrete_lemma_H2_1_on_Law
#print axioms FarkasTransferW10.h2Thm_farkas_cert
#print axioms FarkasTransferW10.concrete_theorem_H2_1_on_Law
#print axioms FarkasTransferW10.condSelfJoin_length
#print axioms FarkasTransferW10.condSelfJoin_mem_props
#print axioms FarkasTransferW10.countEq_condSelfJoin_fst
#print axioms FarkasTransferW10.countEq_condSelfJoin_snd
#print axioms FarkasTransferW10.countEq_condSelfJoin_id
#print axioms FarkasTransferW10.naC2A_farkas_cert
#print axioms FarkasTransferW10.concrete_C2A_nonabelian_on_Law

-- Module 8: H21ConcreteW10 (19 public theorems)
#print axioms H21ConcreteW10.condJoin_length
#print axioms H21ConcreteW10.h21Join_length
#print axioms H21ConcreteW10.condJoin_mem_props
#print axioms H21ConcreteW10.h21Join_mem_props
#print axioms H21ConcreteW10.sumNat_condJoin_swap
#print axioms H21ConcreteW10.sumInt_condJoin_swap
#print axioms H21ConcreteW10.countEq_h21Join_swap
#print axioms H21ConcreteW10.S_h21Join_swap_X1_Y1
#print axioms H21ConcreteW10.countEq_condJoin_fst
#print axioms H21ConcreteW10.countEq_condJoin_snd
#print axioms H21ConcreteW10.S_condJoin_fst
#print axioms H21ConcreteW10.S_h21Join_eq_X1_X2
#print axioms H21ConcreteW10.S_h21Join_eq_X1_Y1
#print axioms H21ConcreteW10.countEq_condJoin_pair_key
#print axioms H21ConcreteW10.countEq_h21Join_cond_indep
#print axioms H21ConcreteW10.Scond_h21Join_cond_indep
#print axioms H21ConcreteW10.h2Genuine_farkas_cert
#print axioms H21ConcreteW10.concrete_theorem_H2_1_genuine_on_Law
#print axioms H21ConcreteW10.concrete_theorem_H2_1_genuine_on_Law_17
