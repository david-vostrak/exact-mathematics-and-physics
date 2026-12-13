/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  AxiomAudit.lean
  Kernel axiom audit across every headline theorem of DiscreteProb.
  Verifies every theorem depends strictly on constructive Init axioms
  (at most propext and Quot.sound) with zero choice axioms, zero
  unproven stubs, and zero kernel-reduction bypasses.
-/
import DiscreteProb

-- Foundation: DiscreteProb.Q (3 probes)
#print axioms DiscreteProb.Q.finSum_weighted_cauchy_schwarz
#print axioms DiscreteProb.Q.finSum_cauchy_schwarz
#print axioms DiscreteProb.Q.finSum_titu

-- Pillar 1: DiscreteProb.Concentration (13 probes)
#print axioms DiscreteProb.ProbSpace.prob_union_bound
#print axioms DiscreteProb.ProbSpace.cauchy_schwarz_E
#print axioms DiscreteProb.ProbSpace.jensen_sq
#print axioms DiscreteProb.ProbSpace.popoviciu_ineq
#print axioms DiscreteProb.ProbSpace.holder_l1_l2_l4
#print axioms DiscreteProb.ProbSpace.markov_ineq
#print axioms DiscreteProb.ProbSpace.chebyshev_ineq
#print axioms DiscreteProb.ProbSpace.cantelli_one_sided_ineq
#print axioms DiscreteProb.ProbSpace.cantelli_sharpness
#print axioms DiscreteProb.ProbSpace.paley_zygmund_ineq
#print axioms DiscreteProb.ProbSpace.paley_zygmund_ineq_ge
#print axioms DiscreteProb.ProbSpace.second_moment_pos_prob
#print axioms DiscreteProb.ProbSpace.second_moment_ne_zero_prob

-- Pillar 2: DiscreteProb.Khintchine (8 probes)
#print axioms DiscreteProb.khintchine_coeff_eq
#print axioms DiscreteProb.khintchine_coeff_le
#print axioms DiscreteProb.binomial_even_avg
#print axioms DiscreteProb.E_uniformHypercube_eq_rademacherE
#print axioms DiscreteProb.khintchine_even_moment_all_nk
#print axioms DiscreteProb.rademacher_second_moment
#print axioms DiscreteProb.rademacher_subgaussian_tail_all_nk
#print axioms DiscreteProb.khintchine_l1_l2_sqrt_third

-- Pillar 3: DiscreteProb.EfronStein (7 probes)
#print axioms DiscreteProb.law_of_total_variance
#print axioms DiscreteProb.Var_prodE_le_prodE_Var
#print axioms DiscreteProb.efron_stein_all_n
#print axioms DiscreteProb.efron_stein_coord_resampling_eq
#print axioms DiscreteProb.efron_stein_resampling
#print axioms DiscreteProb.efron_stein_bounded_diff
#print axioms DiscreteProb.hypercube_poincare

-- Pillar 4: DiscreteProb.Divergence (14 probes)
#print axioms DiscreteProb.chi2_nonneg
#print axioms DiscreteProb.chi2_self
#print axioms DiscreteProb.chi2_eq_zero_iff
#print axioms DiscreteProb.tv_triangle
#print axioms DiscreteProb.leCam_le_chi2
#print axioms DiscreteProb.leCam_le_two_tv
#print axioms DiscreteProb.tv_sq_le_half_leCam
#print axioms DiscreteProb.tv_sq_le_quarter_chi2
#print axioms DiscreteProb.chi2_data_processing
#print axioms DiscreteProb.tv_data_processing
#print axioms DiscreteProb.leCam_data_processing
#print axioms DiscreteProb.chi2_joint_convex
#print axioms DiscreteProb.chi2_chain_rule
#print axioms DiscreteProb.chi2_tensorization_product

-- Pillar 5: DiscreteProb.Kraft (4 probes)
#print axioms DiscreteProb.kraft_inequality_dary_nat
#print axioms DiscreteProb.kraft_inequality_dary
#print axioms DiscreteProb.kraft_inequality_prefix_codes
#print axioms DiscreteProb.kraft_converse_exists_prefix_code
